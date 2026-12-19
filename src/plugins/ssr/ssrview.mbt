// Port of plugins/ssr/ssrview.ml (+ ssrview.mli): the view hint database
// ([AdaptorDb], filled by [Hint View]) and the application of views, in
// intro patterns ([tclIPAT_VIEWS]: [move=> /v1 /v2]) and to a given
// subject ([tclWITH_FWD_VIEWS]: [move/v: x]).
//
// Deviations:
// - [AdaptorDb] is the namespace type [AdaptorDb] ([AdaptorDb::get],
//   [AdaptorDb::declare]); its type [kind] is [AdaptorKind] (constructors
//   [Forward], [Backward], [Equivalence]; [Stdlib.compare] is the derived
//   [Compare], the constructor order); [AdaptorDb.declare] is
//   [AdaptorDb::declare_] ([declare] is reserved in MoonBit). [AdaptorMap]
//   is a sorted map. The
//   summary [view_adaptor_db] and the library object [VIEW_ADAPTOR_DB]
//   are top-level [let]s ([ssrv_term_view_adaptor_db], [ssrv_in_db]).
//   [subst_adaptor] aborts if [Detyping.subst_glob_constr] fails (the
//   [subst] function of a library object cannot raise; as
//   [Tacsubst.subst_glob_constr_and_expr]). [AdaptorKind]'s [VoCodec] impl
//   (the payload of [VIEW_ADAPTOR_DB] and the value of the [ssrviewpos]
//   arguments) is written here, in the style of the generated ones.
// - The [State] module is the [vstate] struct [VState] and private
//   functions [ssrv_vs_init], [ssrv_vs_push], ... ([vsINIT], [vsPUSH],
//   [vsCONSUME], [vsCONSUME_IF_PRESENT], [vsASSERT_EMPTY], [vsBOOTSTRAP]);
//   its [MakeState] instance is the top-level [let ssrv_vstate] (which
//   declares the [StateStore] field "ssrview"). The labelled arguments of
//   the continuations ([fun ~names t ~to_clear -> ...]) are positional.
// - The polymorphic variant [`Term (annotation, ist, glob) | `Tac tac]
//   returned by [is_tac_in_term] is the private enum [SsrvTermOrTac].
// - [tclIPAT_VIEWS ~views ?clear_if_id ~conclusion ()] is
//   [tcl_ipat_views(views~, conclusion~, clear_if_id~)] (no [unit]
//   argument; the optional argument last); [tclWITH_FWD_VIEWS] is
//   [tcl_with_fwd_views(simple_types~, subject~, views~, conclusion~)]; the
//   continuations [~conclusion:(fun ~to_clear -> ...)] take [to_clear]
//   positionally.
// - [Goal.enter_one ~__LOC__] passes "plugins/ssr/ssrview.ml NAME" as
//   location; [tclZERO ~info e] drops the (absent) exception info.
// - The private helpers are prefixed with [ssrv_] ([mkGHole] is
//   [ssrv_mk_g_hole], [tclINJ_CONSTR_IST] [ssrv_tcl_inj_constr_ist], ...).
// - Where OCaml evaluates the right operand of [<*>] (which may print a
//   debug message or raise) before the left one, the port binds it first.

///|
/// [AdaptorDb.kind]: the purpose of a view hint ([Hint View for move/],
/// [for apply/], [for apply//]).
#derive(Eq, Compare)
pub(all) enum AdaptorKind {
  Forward
  Backward
  Equivalence
}

///|
pub impl @clib.VoCodec for AdaptorKind with fn vo_encode(self, w) {
  match self {
    AdaptorKind::Forward => w.tag(0)
    AdaptorKind::Backward => w.tag(1)
    AdaptorKind::Equivalence => w.tag(2)
  }
}

///|
pub impl @clib.VoCodec for AdaptorKind with fn vo_decode(r) {
  match r.tag() {
    0 => AdaptorKind::Forward
    1 => AdaptorKind::Backward
    2 => AdaptorKind::Equivalence
    n => @clib.vo_bad_tag("AdaptorKind", n)
  }
}

///|
/// [AdaptorDb]: the view hint database (namespace of its functions).
pub enum AdaptorDb {}

///|
/// [term_view_adaptor_db]
let ssrv_term_view_adaptor_db : Ref[
  @sorted_map.SortedMap[AdaptorKind, @list.List[@pretyping.GlobConstr]],
] = @library.Summary::ref_(
  name="view_adaptor_db",
  @sorted_map.SortedMap::empty(),
)

///|
/// [AdaptorDb.get k]: the view hints of kind [k], most recent first.
pub fn AdaptorDb::get(k : AdaptorKind) -> @list.List[@pretyping.GlobConstr] {
  match ssrv_term_view_adaptor_db.val.get(k) {
    Some(l) => l
    None => @list.List([])
  }
}

///|
/// [cache_adaptor (k, t)]
fn ssrv_cache_adaptor(a : (AdaptorKind, @pretyping.GlobConstr)) -> Unit {
  let (k, t) = a
  let lk = AdaptorDb::get(k)
  if !lk.iter().any(t2 => @pretyping.glob_constr_eq(t, t2)) {
    ssrv_term_view_adaptor_db.val = ssrv_term_view_adaptor_db.val.insert(
      k,
      lk.prepend(t),
    )
  }
}

///|
/// [subst_adaptor (subst, (k, t as a))]
fn ssrv_subst_adaptor(
  subst : @kernel.Substitution,
  a : (AdaptorKind, @pretyping.GlobConstr),
) -> (AdaptorKind, @pretyping.GlobConstr) {
  let (k, t) = a
  let t_ = @pretyping.subst_glob_constr(@library.Global::env(), subst, t) catch {
    e =>
      abort(
        "Ssrview.subst_adaptor: substitution of a view hint failed: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
  if physical_equal(t_, t) {
    a
  } else {
    (k, t_)
  }
}

///|
/// [in_db]: the library object [VIEW_ADAPTOR_DB].
let ssrv_in_db : ((AdaptorKind, @pretyping.GlobConstr)) -> @library.Obj = @library.declare_object(
  @library.global_object_nodischarge(
    "VIEW_ADAPTOR_DB",
    cache=a => ssrv_cache_adaptor(a),
    subst=Some((s, a) => ssrv_subst_adaptor(s, a)),
  ),
)

///|
/// [AdaptorDb.declare kind terms]: adds the view hints [terms] of kind
/// [kind] (through library objects, the last term first).
pub fn AdaptorDb::declare_(
  kind : AdaptorKind,
  terms : @list.List[@pretyping.GlobConstr],
) -> Unit raise {
  terms.rev().each(term => @library.Lib::add_leaf(ssrv_in_db((kind, term))))
}

// Forward View application code

///|
/// [reduce_or l]
fn ssrv_reduce_or(l : @list.List[Bool]) -> @engine.Tactic[Bool] {
  @engine.tcl_unit(l.fold(init=false, (a, b) => a || b))
}

///|
/// [vstate]: the views being accumulated.
priv struct VState {
  /// [top] ([[]] if views are being applied to a term)
  subject_name : @list.List[String]
  /// [v2 (v1 top)]
  view : @kernel.Constr
  to_clear : @list.List[String]
}

///|
/// [include Ssrcommon.MakeState(struct type state = vstate option let init
/// = None let name = "ssrview" end)]
let ssrv_vstate : MakeState[VState?] = make_state({
  init: None,
  name: "ssrview",
})

///|
/// [vsINIT ~view ~subject_name ~to_clear]
fn ssrv_vs_init(
  view~ : @kernel.Constr,
  subject_name~ : @list.List[String],
  to_clear~ : @list.List[String],
) -> @engine.Tactic[Unit] {
  ssrv_vstate.tcl_set(Some({ subject_name, view, to_clear, }))
}

///|
/// [vsBOOTSTRAP]: initializes the state in which view data is accumulated
/// when views are applied to the first assumption in the goal.
let ssrv_vs_bootstrap : @engine.Tactic[Unit] = @engine.Goal::enter_one(
  loc="plugins/ssr/ssrview.ml vsBOOTSTRAP",
  gl => {
    let env = gl.env()
    let concl = gl.concl()
    // We keep the orig name for checks in "in" tcl
    let id = match @engine.kind_of_type(gl.sigma(), concl) {
      ProdType({ name: Name(id), .. }, _, _) if is_discharged_id(id) => id
      _ => mk_anon_id("view_subject", env.named_context_val())
    }
    let view = @engine.mk_var(id)
    @engine.tcl_then(
      tcl_intro_id(id),
      ssrv_vstate.tcl_set(
        Some({ subject_name: @list.List([id]), view, to_clear: @list.List([]), }),
      ),
    )
  },
)

///|
/// [vsPUSH k]
fn ssrv_vs_push(
  k : (@kernel.Constr) -> @engine.Tactic[(@kernel.Constr, @list.List[String])] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    ssrv_vstate.tcl_get(s => {
      match s {
        Some({ subject_name, view, to_clear, }) =>
          @engine.tcl_bind(k(view), p => {
            let (view, clr) = p
            ssrv_vstate.tcl_set(
              Some({ subject_name, view, to_clear: to_clear.concat(clr), }),
            )
          })
        None => @engine.tcl_then(ssrv_vs_bootstrap, ssrv_vs_push(k))
      }
    }),
  )
}

///|
/// [vsCONSUME k]
fn ssrv_vs_consume(
  k : (@list.List[String], @kernel.Constr, @list.List[String]) -> @engine.Tactic[
    Unit,
  ] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    ssrv_vstate.tcl_get(s => {
      match s {
        Some({ subject_name, view, to_clear, }) =>
          @engine.tcl_then(
            ssrv_vstate.tcl_set(None),
            k(subject_name, view, to_clear),
          )
        None => @engine.tcl_then(ssrv_vs_bootstrap, ssrv_vs_consume(k))
      }
    }),
  )
}

///|
/// [vsCONSUME_IF_PRESENT k]: the bool is the [||] of the bools returned by
/// the continuations.
fn ssrv_vs_consume_if_present(
  k : (@list.List[String], @kernel.Constr?, @list.List[String]) -> @engine.Tactic[
    Bool,
  ] raise,
) -> @engine.Tactic[Bool] {
  @engine.tcl_bind(
    @engine.tcl_independentl(
      ssrv_vstate.tcl_get1(s => {
        match s {
          Some({ subject_name, view, to_clear, }) =>
            @engine.tcl_then(
              ssrv_vstate.tcl_set(None),
              k(subject_name, Some(view), to_clear),
            )
          None => k(@list.List([]), None, @list.List([]))
        }
      }),
    ),
    l => ssrv_reduce_or(l),
  )
}

///|
/// [vsASSERT_EMPTY]
let ssrv_vs_assert_empty : @engine.Tactic[Unit] = ssrv_vstate.tcl_get(s => {
  match s {
    Some(_) => anomaly("vsASSERT_EMPTY: not empty")
    _ => @engine.tcl_unit(())
  }
})

///|
/// [intern_constr_expr { Genintern.genv; ltacvars = vars } sigma ce]
fn ssrv_intern_constr_expr(
  ist : @interp.GlobSign,
  sigma : @engine.EvarMap,
  ce : @interp.ConstrExpr,
) -> @pretyping.GlobConstr raise {
  let ltacvars = { ..@interp.empty_ltac_sign, ltac_vars: ist.ltacvars, }
  @interp.intern_gen(WithoutTypeConstraint, ist.genv, sigma, ce, ltacvars~)
}

///|
/// [`Term (annotation, ist, glob) | `Tac tac]
priv enum SsrvTermOrTac {
  Term((AstAnnotation, @ltac.InterpSign?, @pretyping.GlobConstr))
  Tac(@ltac.GlobTacticExpr)
}

///|
/// [is_tac_in_term ?extra_scope { annotation; body; glob_env; interp_env }]:
/// disambiguation of [/t]: [t] is [ltac:(tactic args)] or a term. To allow
/// for [t] being a notation, like [Notation foo x := ltac:(foo x)], we need
/// to internalize [t].
fn ssrv_is_tac_in_term(
  t : AstClosureTerm,
  extra_scope? : String,
) -> @engine.Tactic[SsrvTermOrTac] {
  let { annotation, body, glob_env, interp_env, } = t
  @engine.Goal::enter_one(loc="plugins/ssr/ssrview.ml is_tac_in_term", goal => {
    let genv = goal.env()
    let sigma = goal.sigma()
    let ist = option_assert_get(glob_env, @lib.str("not a term"))
    // We use the env of the goal, not the global one
    let ist : @interp.GlobSign = {
      ltacvars: ist.ast_ltacvars,
      extra: ist.ast_extra,
      intern_sign: ist.ast_intern_sign,
      genv,
      strict_check: true,
    }
    // We open extra_scope
    let body = match extra_scope {
      None => body
      Some(s) => @lib.CAst::make(CDelimiters(DelimUnboundedScope, s, body))
    }
    // We unravel notations
    let g = ssrv_intern_constr_expr(ist, sigma, body)
    let default = @engine.tcl_unit(Term((annotation, interp_env, g)))
    match g.get() {
      GGenarg(v) =>
        match v.prj(@ltac.wit_ltac_in_term) {
          None => default
          Some((_used_ntn_vars, v)) => @engine.tcl_unit(Tac(v))
        }
      _ => default
    }
  })
}

///|
/// [tclINJ_CONSTR_IST ist p]: to inject a constr into a glob_constr we use
/// an Ltac variable.
fn ssrv_tcl_inj_constr_ist(
  ist : @ltac.InterpSign,
  p : @kernel.Constr,
) -> @engine.Tactic[(@ltac.InterpSign, @pretyping.GlobConstrR)] {
  let fresh_id = mk_internal_id("ssr_inj_constr_in_glob")
  let ist = {
    ..ist,
    lfun: ist.lfun.insert(fresh_id, @ltac.Value::of_constr(p)),
  }
  @engine.tcl_unit((ist, GVar(fresh_id)))
}

///|
/// [mkGHole]
fn ssrv_mk_g_hole() -> @pretyping.GlobConstr {
  @lib.DAst::make(GHole(GInternalHole))
}

///|
/// [mkGHoles n]
fn ssrv_mk_g_holes(n : Int32) -> @list.List[@pretyping.GlobConstr] {
  if n > 0 {
    ssrv_mk_g_holes(n - 1).prepend(ssrv_mk_g_hole())
  } else {
    @list.List([])
  }
}

///|
/// [mkGApp f args]
fn ssrv_mk_g_app(
  f : @pretyping.GlobConstr,
  args : @list.List[@pretyping.GlobConstr],
) -> @pretyping.GlobConstr {
  if args.is_empty() {
    f
  } else {
    @lib.DAst::make(GApp(f, args))
  }
}

///|
/// [interp_glob ist glob]: from glob_constr to open_constr ===
/// (env, sigma, constr).
fn ssrv_interp_glob(
  ist : @ltac.InterpSign,
  glob : @pretyping.GlobConstr,
) -> @engine.Tactic[(@kernel.Env, @engine.EvarMap, @kernel.Constr)] {
  @engine.Goal::enter_one(loc="plugins/ssr/ssrview.ml interp_glob", goal => {
    let env = goal.env()
    let sigma = goal.sigma()
    debug_ssr(() => {
      @lib.str("interp-in: ") + @printing.pr_glob_constr_env(env, sigma, glob)
    })
    try {
      let (sigma, term) = @ltac.interp_open_constr(
        ist,
        env,
        sigma,
        (glob, None),
      )
      debug_ssr(() => {
        @lib.str("interp-out: ") + @printing.pr_econstr_env(env, sigma, term)
      })
      @engine.tcl_unit((env, sigma, term))
    } catch {
      e if @lib.CErrors::noncritical(e) => {
        debug_ssr(() => {
          @lib.str("interp-err: ") +
          @printing.pr_glob_constr_env(env, sigma, glob)
        })
        @engine.tcl_zero(e)
      }
      e => raise e
    }
  })
}

///|
/// [tclKeepOpenConstr (_env, sigma, t)]: commits the term to the monad.
fn ssrv_tcl_keep_open_constr(
  ot : (@kernel.Env, @engine.EvarMap, @kernel.Constr),
) -> @engine.Tactic[@kernel.Constr] {
  let (_env, sigma, t) = ot
  @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(t))
}

///|
/// [tclADD_CLEAR_IF_ID (env, ist, t) x]
fn[X] ssrv_tcl_add_clear_if_id(
  ot : (@kernel.Env, @engine.EvarMap, @kernel.Constr),
  x : X,
) -> @engine.Tactic[(X, @list.List[String])] raise {
  let (env, ist, t) = ot
  debug_ssr(() => {
    @lib.str("tclADD_CLEAR_IF_ID: ") + @printing.pr_econstr_env(env, ist, t)
  })
  let (hd, _args) = @engine.decompose_app_e(ist, t)
  match @engine.kind(ist, hd) {
    Var(id) if not_section_id(id) => @engine.tcl_unit((x, @list.List([id])))
    _ => @engine.tcl_unit((x, @list.List([])))
  }
}

///|
/// [tclPAIR p x]
fn[P, X] ssrv_tcl_pair(p : P, x : X) -> @engine.Tactic[(X, P)] {
  @engine.tcl_unit((x, p))
}

///|
/// [guess_max_implicits ist glob]: the ssr heuristic: estimate a bound on
/// the number of arguments of a raw constr. This is not perfect, because
/// the unifier may fail to typecheck the partial application, so we use a
/// minimum of 5. Also, we don't handle delayed or iterated coercions to
/// FUNCLASS, which is probably just as well since these can lead to
/// infinite arities.
fn ssrv_guess_max_implicits(
  ist : @ltac.InterpSign,
  glob : @pretyping.GlobConstr,
) -> @engine.Tactic[Int32] {
  @engine.tcl_orelse(
    @engine.tcl_bind(
      ssrv_interp_glob(ist, ssrv_mk_g_app(glob, ssrv_mk_g_holes(6))),
      ot => {
        let (env, sigma, term) = ot
        let term_ty = @pretyping.get_type_of(env, sigma, term)
        let (ctx, _) = @pretyping.whd_decompose_prod(env, sigma, term_ty)
        @engine.tcl_unit(ctx.length() + 6)
      },
    ),
    _ => @engine.tcl_unit(5),
  )
}

///|
/// [pad_to_inductive ist glob]
fn ssrv_pad_to_inductive(
  ist : @ltac.InterpSign,
  glob : @pretyping.GlobConstr,
) -> @engine.Tactic[(@pretyping.GlobConstr, @list.List[String])] {
  @engine.Goal::enter_one(loc="plugins/ssr/ssrview.ml pad_to_inductive", _ => {
    @engine.tcl_bind(ssrv_interp_glob(ist, glob), ot => {
      let (env, sigma, term) = ot
      let term_ty = @pretyping.get_type_of(env, sigma, term)
      let (ctx, i) = @pretyping.whd_decompose_prod(env, sigma, term_ty)
      let rel_ctx : @kernel.RelContext = {
        decls: ctx.map(p => @kernel.RelDecl::LocalAssum(p.0, p.1)),
      }
      if !is_app_ind(@engine.push_rel_context(rel_ctx, env), sigma, i) {
        @tactics.tcl_zeromsg(@lib.str("not an inductive"))
      } else {
        @engine.tcl_bind(
          @engine.tcl_unit(ssrv_mk_g_app(glob, ssrv_mk_g_holes(ctx.length()))),
          x => ssrv_tcl_add_clear_if_id(ot, x),
        )
      }
    })
  })
}

///|
/// [interp_view ~clear_if_id ist v p]: builds [v p]. There are two ways of
/// "applying" a view to term: 1- using a view hint if the view is an
/// instance of some (reflection) inductive predicate; 2- applying the view
/// if it coerces to a function, adding implicit arguments. They require
/// guessing the view hints and the number of implicits, respectively,
/// which we do by brute force.
fn ssrv_interp_view(
  clear_if_id~ : Bool,
  ist : @ltac.InterpSign,
  v : @pretyping.GlobConstr,
  p : @kernel.Constr,
) -> @engine.Tactic[(@kernel.Constr, @list.List[String])] {
  let is_specialize = (hd : @pretyping.GlobConstr) => {
    match hd.get() {
      GHole(_) => true
      _ => false
    }
  }
  // We cast the pile of views p into a term p_id
  @engine.tcl_bind(ssrv_tcl_inj_constr_ist(ist, p), ip => {
    let (ist, p_id) = ip
    let p_id = @lib.DAst::make(p_id)
    match v.get() {
      GApp(hd, rargs) if is_specialize(hd) => {
        debug_ssr(() => @lib.str("specialize"))
        @engine.tcl_bind(
          @engine.tcl_bind(ssrv_interp_glob(ist, ssrv_mk_g_app(p_id, rargs)), ot => {
            ssrv_tcl_keep_open_constr(ot)
          }),
          x => ssrv_tcl_pair(@list.List([]), x),
        )
      }
      _ => {
        debug_ssr(() => @lib.str("view"))
        // We find out how to build (v p) eventually using an adaptor
        let adaptors = AdaptorDb::get(Forward)
        @engine.tcl_bind(
          @engine.tcl_orelse(
            @engine.tcl_bind(ssrv_pad_to_inductive(ist, v), vc => {
              let (vpad, clr) = vc
              @engine.tcl_bind(
                tcl_firsta(
                  adaptors.map(a => {
                    ssrv_interp_glob(
                      ist,
                      ssrv_mk_g_app(a, @list.List([vpad, p_id])),
                    )
                  }),
                ),
                x => ssrv_tcl_pair(clr, x),
              )
            }),
            _ => {
              @engine.tcl_bind(ssrv_guess_max_implicits(ist, v), n => {
                @engine.tcl_bind(
                  tcl_firsti(
                    n => {
                      ssrv_interp_glob(
                        ist,
                        ssrv_mk_g_app(
                          v,
                          ssrv_mk_g_holes(n).concat(@list.List([p_id])),
                        ),
                      )
                    },
                    n,
                  ),
                  x => ssrv_tcl_add_clear_if_id(x, x),
                )
              })
            },
          ),
          oc => {
            let (ot, clr) = oc
            if clear_if_id {
              @engine.tcl_bind(ssrv_tcl_keep_open_constr(ot), x => {
                ssrv_tcl_pair(clr, x)
              })
            } else {
              @engine.tcl_bind(ssrv_tcl_keep_open_constr(ot), x => {
                ssrv_tcl_pair(@list.List([]), x)
              })
            }
          },
        )
      }
    }
  })
}

///|
/// [pile_up_view ~clear_if_id (annotation, ist, v)]: we store in the state
/// [(v top)], then [(v1 (v2 top))]...
fn ssrv_pile_up_view(
  clear_if_id~ : Bool,
  t : (AstAnnotation, @ltac.InterpSign?, @pretyping.GlobConstr),
) -> @engine.Tactic[Unit] raise {
  let (annotation, ist, v) = t
  let ist = option_assert_get(ist, @lib.str("not a term"))
  let clear_if_id = clear_if_id && annotation != AParens
  ssrv_vs_push(p => ssrv_interp_view(clear_if_id~, ist, v, p))
}

///|
/// [finalize_view s0 ?(simple_types=true) p]
fn ssrv_finalize_view(
  s0 : @engine.Goal,
  p : @kernel.Constr,
  simple_types~ : Bool = true,
) -> @engine.Tactic[@kernel.Constr] {
  @engine.Goal::enter_one(loc="plugins/ssr/ssrview.ml finalize_view", g => {
    let env = g.env()
    let sigma = g.sigma()
    let evars_of_p = @engine.evars_of_term(sigma, p)
    let filter = (x : Int32, _) => evars_of_p.contains(x)
    let sigma = sigma.push_shelf()
    let sigma = @pretyping.resolve_typeclasses(fail=false, filter~, env, sigma)
    let (_, sigma) = sigma.pop_shelf()
    let p = @engine.nf_evar(sigma, p)
    let get_body = (b : @engine.EvarBody) => {
      match b {
        EvarDefined(x) => x
        EvarEmpty => abort("Ssrview.finalize_view: undefined evar")
      }
    }
    let evars_of_econstr = (sigma : @engine.EvarMap, t : @kernel.Constr) => {
      @engine.undefined_evars_of_term(sigma, t)
    }
    let rigid_of = (s : @list.List[Int32]) => {
      s.fold(init=@list.List([]), (l, k) => {
        if sigma.is_defined(k) {
          let evi = sigma.find(k)
          let bo = get_body(@engine.evar_body(evi))
          l
          .concat(@list.List::from_iter(evars_of_econstr(sigma, bo).iter()))
          .prepend(k)
        } else {
          l
        }
      })
    }
    let env0 = s0.env()
    let sigma0 = s0.sigma()
    let und0 = {
      // Unassigned evars in the initial goal
      let g0info = sigma0.find(s0.goal())
      let g0 = @engine.evars_of_filtered_evar_info(sigma0, g0info)
      @list.List::from_iter(sigma0.undefined_map().keys()).filter(k => {
        g0.contains(k)
      })
    }
    let rigid = rigid_of(und0)
    let (p, to_prune, _ucst) = abs_evars(env0, sigma0, rigid~, (sigma, p))
    let p = if simple_types {
      abs_cterm(env0, sigma0, to_prune.length(), p)
    } else {
      p
    }
    debug_ssr(() => {
      @lib.str("view@finalized: ") + @printing.pr_econstr_env(env, sigma, p)
    })
    let sigma = to_prune.fold(init=sigma, (sigma, k) => sigma.remove(k))
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(p))
  })
}

///|
/// [pose_proof subject_name p]
fn ssrv_pose_proof(
  subject_name : @list.List[String],
  p : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.tcl_then(
    @engine.tcl_then(
      @tactics.generalize(@list.List([p])),
      match subject_name {
        More(id, ..) => tcl_rename_hd_prod(Name(id))
        _ => @engine.tcl_unit(())
      },
    ),
    @tactics.reduce_after_refine(),
  )
}

///|
/// The type of [apply_all_views_aux]'s [finalization] argument.
type SsrvFinalization = (
  @engine.Goal,
  (@list.List[String], @kernel.Constr?) -> @engine.Tactic[Bool] raise,
) -> @engine.Tactic[Bool]

///|
/// [apply_all_views_aux ~clear_if_id vs finalization conclusion s0]:
/// returns true if the last item was a tactic.
fn ssrv_apply_all_views_aux(
  clear_if_id~ : Bool,
  vs : @list.List[AstClosureTerm],
  finalization : SsrvFinalization,
  conclusion : (@list.List[String]) -> @engine.Tactic[Unit] raise,
  s0 : @engine.Goal,
) -> @engine.Tactic[Bool] raise {
  match vs {
    Empty =>
      finalization(s0, (name, p) => {
        @engine.tcl_then(
          match p {
            None => conclusion(@list.List([]))
            Some(p) => {
              let concl = conclusion(name)
              @engine.tcl_then(ssrv_pose_proof(name, p), concl)
            }
          },
          @engine.tcl_unit(false),
        )
      })
    More(v, tail=vs) => {
      debug_ssr(() => @lib.str("piling..."))
      @engine.tcl_bind(ssrv_is_tac_in_term(extra_scope="ssripat", v), r => {
        match r {
          Term(v) => {
            debug_ssr(() => @lib.str("..a term"))
            let rest = ssrv_apply_all_views_aux(
              clear_if_id~,
              vs,
              finalization,
              conclusion,
              s0,
            )
            @engine.tcl_then(ssrv_pile_up_view(clear_if_id~, v), rest)
          }
          Tac(tac) => {
            debug_ssr(() => @lib.str("..a tactic"))
            finalization(s0, (name, p) => {
              let last = if vs.is_empty() {
                debug_ssr(() => @lib.str("..was the last view"))
                @engine.tcl_then(conclusion(name), @engine.tcl_unit(true))
              } else {
                let rest = @engine.tcl_independentl(
                  {
                    debug_ssr(() => @lib.str("..was NOT the last view"))
                    @engine.Goal::enter_one(gl => {
                      ssrv_apply_all_views_aux(
                        clear_if_id~,
                        vs,
                        finalization,
                        conclusion,
                        gl,
                      )
                    })
                  },
                )
                @engine.tcl_bind(@engine.tcl_then(@tactics.clear(name), rest), l => {
                  ssrv_reduce_or(l)
                })
              }
              let evtac = @ltac.eval_tactic(tac)
              @engine.tcl_then(
                @engine.tcl_then(
                  match p {
                    None => @engine.tcl_unit(())
                    Some(p) => ssrv_pose_proof(name, p)
                  },
                  evtac,
                ),
                last,
              )
            })
          }
        }
      })
    }
  }
}

///|
/// [apply_all_views vs ~conclusion ~clear_if_id]
fn ssrv_apply_all_views(
  vs : @list.List[AstClosureTerm],
  conclusion~ : (@list.List[String]) -> @engine.Tactic[Unit] raise,
  clear_if_id~ : Bool,
) -> @engine.Tactic[Bool] {
  let finalization : SsrvFinalization = (s0, k) => {
    ssrv_vs_consume_if_present((names, t, to_clear) => {
      match t {
        None => k(@list.List([]), None)
        Some(t) =>
          @engine.tcl_bind(ssrv_finalize_view(s0, t), p => {
            k(names.concat(to_clear), Some(p))
          })
      }
    })
  }
  @engine.Goal::enter_one(gl => {
    ssrv_apply_all_views_aux(clear_if_id~, vs, finalization, conclusion, gl)
  })
}

///|
/// [apply_all_views_to subject ~simple_types vs ~conclusion]: we apply a
/// view to a term given by the user, e.g. [case/V: x]. [x] is [subject].
fn ssrv_apply_all_views_to(
  subject : @kernel.Constr,
  simple_types~ : Bool,
  vs : @list.List[AstClosureTerm],
  conclusion~ : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  fn process_all_vs(vs : @list.List[AstClosureTerm]) -> @engine.Tactic[Unit] {
    match vs {
      Empty => @engine.tcl_unit(())
      More(v, tail=vs) =>
        @engine.tcl_bind(ssrv_is_tac_in_term(v), r => {
          match r {
            Tac(_) => errorstrm(@lib.str("tactic view not supported"))
            Term(v) => {
              let rest = process_all_vs(vs)
              @engine.tcl_then(ssrv_pile_up_view(clear_if_id=false, v), rest)
            }
          }
        })
    }
  }

  @engine.tcl_then(
    @engine.tcl_then(
      ssrv_vs_assert_empty,
      ssrv_vs_init(
        subject_name=@list.List([]),
        to_clear=@list.List([]),
        view=subject,
      ),
    ),
    @engine.Goal::enter_one(s0 => {
      @engine.tcl_then(
        process_all_vs(vs),
        ssrv_vs_consume((_, t, _) => {
          @engine.tcl_bind(ssrv_finalize_view(s0, simple_types~, t), conclusion)
        }),
      )
    }),
  )
}

// Entry points

///|
/// [tclIPAT_VIEWS ~views ?(clear_if_id=false) ~conclusion ()]: applies
/// [views] to the top of the stack (intro pattern). If [clear_if_id] then
/// views that happen to be a variable are considered as to be cleared (see
/// the argument of [conclusion]). Returns true if the last view was a
/// tactic.
pub fn tcl_ipat_views(
  views~ : @list.List[AstClosureTerm],
  conclusion~ : (@list.List[String]) -> @engine.Tactic[Unit] raise,
  clear_if_id~ : Bool = false,
) -> @engine.Tactic[Bool] {
  let vs = views
  @engine.tcl_bind(
    @engine.tcl_independentl(
      @engine.tcl_bind(
        @engine.tcl_then(
          ssrv_vs_assert_empty,
          ssrv_apply_all_views(vs, conclusion~, clear_if_id~),
        ),
        was_tac => {
          @engine.tcl_then(ssrv_vs_assert_empty, @engine.tcl_unit(was_tac))
        },
      ),
    ),
    l => ssrv_reduce_or(l),
  )
}

///|
/// [tclWITH_FWD_VIEWS ~simple_types ~subject ~views ~conclusion]: applies
/// [views] to [subject] (as if it was the top of the stack), then calls
/// [conclusion] on the obtained term (something like [v2 (v1 subject)]).
/// The term passed to [conclusion] is abstracted over non-resolved evars:
/// if [simple_types] then all unnecessary dependencies among the
/// abstracted evars are pruned.
pub fn tcl_with_fwd_views(
  simple_types~ : Bool,
  subject~ : @kernel.Constr,
  views~ : @list.List[AstClosureTerm],
  conclusion~ : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    ssrv_apply_all_views_to(subject, simple_types~, views, conclusion~),
  )
}
