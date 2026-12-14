// Port of plugins/ssr/ssrequality.ml (+ ssrequality.mli): the ssreflect
// equational tactics: "simpl" switches ([simpltac]), "congr"
// ([newssrcongrtac]), "rewrite" (the rewrite rules and arguments,
// [mk_rwarg], the simplification / unfolding / folding steps, the rewriting
// of a redex by an equation or a setoid relation: [rwprocess_rule],
// [rwrxtac], [rwcltac], [pirrel_rewrite], [ssrrewritetac], [ipat_rewrite],
// [ssrinstancesofrule]) and "unlock" ([unlocktac]).
//
// The port is split in two files: ssrequality.mbt (option, rewrite
// argument types and values, "simpl", "congr") and _part2 (the rewrite
// machinery and "unlock").
//
// Deviations:
// - Names are the snake_case of the OCaml ones; private helpers are
//   prefixed with [ssreq_]. The types [ssrwkind], [ssrrule] and [ssrrwarg]
//   are [SsrWkind] (constructors [RWred], [RWdef], [RWeq]), [SsrRule] and
//   [SsrRwarg]. [tclMATCH_GOAL] is [ssreq_tcl_match_goal]; the inner and
//   outer [simpltac] of upstream are [ssreq_simpltac0] and [simpltac].
// - Optional arguments are MoonBit optional arguments placed last:
//   [ssrrewritetac(ist, rwargs, under?, map_redex?)], and the private
//   [rwcltac], [rwrxtac], [rwargtac], [pirrel_rewrite] likewise. The
//   labelled arguments of [map_redex] ([~before], [~after]) are positional:
//   [map_redex(env, sigma, before, after)]; it may raise.
// - [ssr_is_setoid env] returns a closure upstream (computing the setoid
//   relation once); [ssr_is_setoid(env, sigma, r, args)] takes all its
//   arguments, and [rwprocess_rule] uses the private closure-returning
//   [ssreq_ssr_is_setoid_fn env] as upstream. [lz_setoid_relation]'s cache
//   (compared with [==] on environments) is the top-level reference
//   [ssreq_last_srel] compared with [physical_equal].
// - The exception [PRtype_error] is the private suberror [PRtypeError];
//   [Pretype_errors.PretypeError] / [NoMatch] / [NoProgress] handlers look
//   through [@lib.LocatedError]. [Not_found] of [List.find_map_exn] is
//   [@clib.NotFound]; [List.combine] on lists of different lengths raises
//   [@clib.InvalidArgument("List.combine")]; [Array.sub] out of bounds
//   raises [@clib.InvalidArgument("Array.sub")].
// - [Proofview.Goal.enter_one ~__LOC__] is given the location string
//   "plugins/ssr/ssrequality.ml newssrcongrtac".
// - [Environ.QProjection.equal] / [QProjection.Repr.equal] are structural
//   equalities (as in the rest of the port).
// - [Detyping.detype Now ~flags:(PrintingFlags.Detype.current ())] is
//   [@pretyping.detype(Now, flags=DetypeFlags::current(), ...)].
// - The module-level effects: [ssroldreworder] (a summary reference),
//   [pattern_id] and [rule_id] (which register internal names) are
//   registering top-level [let]s, and the [let () = ...] declaring the
//   option [SsrOldRewriteGoalsOrder] is [init_ssrequality] (see
//   init_order.mbt).

///|
/// [ssroldreworder]: the value of the option [SsrOldRewriteGoalsOrder]
/// (a summary reference, registered at initialisation).
let ssroldreworder : Ref[Bool] = @library.Summary::ref_(
  name="SSR:oldreworder",
  false,
)

///|
/// The [let () = ...] of ssrequality.ml: declares the option
/// [SsrOldRewriteGoalsOrder].
pub fn init_ssrequality() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optkey: ["SsrOldRewriteGoalsOrder"],
    optread: () => ssroldreworder.val,
    optdepr: None,
    optwrite: b => ssroldreworder.val = b,
  }) catch {
    e =>
      abort(
        "Ssrequality: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

// The "simpl" tactic

// We must avoid zeta-converting any "let"s created by the "in" tactical.

///|
/// [tacred_simpl env]: the reduction function of [simpl beta match zeta
/// delta].
fn ssreq_tacred_simpl(
  env : @kernel.Env,
) -> ReductionFunction raise {
  let delta_but : @list.List[@pretyping.EvaluableRef] = @list.List([])
  let simpl_expr : @tactics.RedExprGen0[
    @kernel.Constr,
    @pretyping.EvaluableRef,
    @pretyping.ConstrPatternR[@pretyping.Empty],
    Int,
    @tactics.GlobRedFlag[@pretyping.EvaluableRef],
    @tactics.UserRedExpr[@pretyping.GLevel],
  ] = Simpl(
    @tactics.make_red_flag(
      @list.List([FBeta, FMatch, FZeta, FDeltaBut(delta_but)]),
    ),
    None,
  )
  let (esimpl, _) = @tactics.reduction_of_red_expr(env, simpl_expr)
  let esimpl = (e : @kernel.Env, sigma : @engine.EvarMap, c : @kernel.Constr) => {
    let (_, t) = esimpl(e, sigma, c)
    t
  }
  let simpl = (env : @kernel.Env, sigma : @engine.EvarMap, c : @kernel.Constr) => {
    esimpl(env, sigma, c)
  }
  simpl
}

///|
/// [safe_simpltac n]: [simpl] (if [n = -1], without zeta-converting the
/// let-ins) or the Ltac [ssrsimpl<n>].
fn ssreq_safe_simpltac(n : Int) -> @engine.Tactic[Unit] {
  if n == -1 {
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let concl = gl.concl()
      let cl = red_safe(ssreq_tacred_simpl(env), env, sigma, concl)
      convert_concl_no_check(cl)
    })
  } else {
    ssr_n_tac("simpl", n)
  }
}

///|
/// The inner [simpltac] of ssrequality.ml.
fn ssreq_simpltac0(s : SsrSimpl) -> @engine.Tactic[Unit] {
  match s {
    Simpl(n) => ssreq_safe_simpltac(n)
    Cut(n) => @tactics.tcl_try(donetac(n))
    SimplCut(n, m) =>
      @tactics.tcl_then(ssreq_safe_simpltac(m), @tactics.tcl_try(donetac(n)))
    Nop => @tactics.tcl_idtac()
  }
}

///|
/// [simpltac s]: the simplification switch [s] ([/=], [//], [//=], ...).
pub fn simpltac(s : SsrSimpl) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_ => ssreq_simpltac0(s))
}

// The "congr" tactic

///|
/// [interp_congrarg_at env sigma ist ~concl n rf ty m]: tries to refine the
/// goal with [nary_congruence n ... (rf _ .. _) ...], with [i] holes for
/// [i = 0, 1, ...] while [i + n <= m].
fn ssreq_interp_congrarg_at(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ist : Ist,
  concl~ : @kernel.Constr,
  n : Int,
  rf : @lib.DAst[@pretyping.GlobConstrR],
  ty : @lib.DAst[@pretyping.GlobConstrR],
  m : Int,
) -> (@engine.EvarMap, @kernel.Constr)? raise {
  debug_ssr(() => @lib.str("===interp_congrarg_at==="))
  let (congrn, _) : (@lib.DAst[@pretyping.GlobConstrR], Unit?) = mk_ssr_r_ref(
    "nary_congruence",
  )
  // OCaml evaluates [mkRHoles n @ [ty]] before [mkRnat n]
  let holes_ty = mk_r_holes(n).concat(@list.List::singleton(ty))
  let args1 = holes_ty.prepend(mk_rnat(n))
  let args2 = mk_r_holes(3 * n)
  fn loop_(i : Int) -> (@engine.EvarMap, @kernel.Constr)? raise {
    if i + n > m {
      return None
    }
    try {
      let rt = mk_r_app(
        congrn,
        args1.concat(args2.prepend(mk_r_app(rf, mk_r_holes(i)))),
      )
      debug_ssr(() => {
        @lib.str("rt=") + @printing.pr_glob_constr_env(env, sigma, rt)
      })
      Some(interp_refine(env, sigma, ist, concl~, rt))
    } catch {
      e if @lib.CErrors::noncritical(e) => loop_(i + 1)
      e => raise e
    }
  }

  loop_(0)
}

///|
/// [pattern_id] (= [mk_internal_id "pattern value"]): registers the
/// internal name (see init_order.mbt).
let pattern_id : String = mk_internal_id("pattern value")

///|
/// [congrtac ((n, t), ty) ist]: the congruence step on the function [t]
/// with [n] arguments (any number if [n <= 0]).
fn ssreq_congrtac(
  arg : ((Int, SsrTerm), @lib.DAst[@pretyping.GlobConstrR]),
  ist : Ist,
) -> @engine.Tactic[Unit] {
  let ((n, t), ty) = arg
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    debug_ssr(() => @lib.str("===congr==="))
    debug_ssr(() => {
      @lib.str("concl=") + @printing.pr_econstr_env(env, sigma, concl)
    })
    let (nsigma, _) as it = interp_term(env, sigma, ist, t)
    // [nsigma] is an extension of [sigma]
    let sigma = sigma.set_ustate(nsigma.ustate())
    let (f, _, _ucst) = abs_evars(env, sigma, it)
    let ist_ : Ist = {
      ..ist,
      lfun: @sorted_map.SortedMap::empty().insert(
        pattern_id,
        @ltac.Value::of_constr(f),
      ),
    }
    let rf = mk_rltac_var(pattern_id)
    let m = pf_nbargs(env, sigma, f)
    let cf = if n > 0 {
      match ssreq_interp_congrarg_at(env, sigma, ist_, concl~, n, rf, ty, m) {
        Some(cf) => cf
        None =>
          errorstrm(
            @lib.str("No ") +
            @lib.int(n) +
            @lib.str("-congruence with ") +
            pr_term(t),
          )
      }
    } else {
      fn loop_(i : Int) -> (@engine.EvarMap, @kernel.Constr) raise {
        if i > m {
          errorstrm(@lib.str("No congruence with ") + pr_term(t))
        } else {
          match
            ssreq_interp_congrarg_at(env, sigma, ist_, concl~, i, rf, ty, m) {
            Some(cf) => cf
            None => loop_(i + 1)
          }
        }
      }

      loop_(1)
    }
    @tactics.tcl_then(
      refine_with(cf),
      @tactics.tcl_try(@tactics.reflexivity()),
    )
  })
}

///|
/// [pf_typecheck t]: type-checks [t] in the goal, updating the evar map.
fn ssreq_pf_typecheck(t : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let (sigma, _) = @pretyping.type_of(gl.env(), gl.sigma(), t)
    @engine.PvUnsafe::tcl_evars(sigma)
  })
}

///|
/// [tclMATCH_GOAL env sigma c t_ok t_fail]: if the conclusion unifies with
/// [c], converts it to [c] and runs [t_ok], otherwise runs [t_fail].
fn ssreq_tcl_match_goal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t_ok : (@engine.EvarMap) -> @engine.Tactic[Unit] raise,
  t_fail : () -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = @ssrmatching.unify_HO(env, sigma, gl.concl(), c) catch {
      exn if @lib.CErrors::noncritical(exn) => return t_fail()
      exn => raise exn
    }
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @engine.tcl_then(
        convert_concl(check=true, @pretyping.nf_evar(sigma, c)),
        t_ok(sigma),
      ),
    )
  })
}

///|
/// [mk_evar env sigma ty]
fn ssreq_mk_evar(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let sigma = sigma.create_evar_defs()
  let (sigma, x) = @engine.new_evar(env, sigma, ty)
  (sigma, x)
}

///|
/// [newssrcongrtac arg ist]: the "congr" tactic, on an equality or (through
/// [ssr_congr_arrow]) an arrow.
pub fn newssrcongrtac(arg : (Int, SsrTerm), ist : Ist) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(
    @engine.Goal::enter_one(
      loc="plugins/ssr/ssrequality.ml newssrcongrtac",
      _g => tac_mk_ssr_const("ssr_congr_arrow"),
    ),
    arr => {
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let concl = gl.concl()
        debug_ssr(() => @lib.str("===newcongr==="))
        debug_ssr(() => {
          @lib.str("concl=") + @printing.pr_econstr_env(env, sigma, concl)
        })
        // utils
        let fs = (sigma : @engine.EvarMap, t : @kernel.Constr) => {
          @pretyping.nf_evar(sigma, t)
        }
        let ssr_congr = (lr : Array[@kernel.Constr]) => {
          @engine.mk_app_e(arr, lr)
        }
        let (sigma, eq) = @engine.fresh_global_e(
          env,
          sigma,
          @library.lib_ref("core.eq.type"),
        )
        // here the two cases: simple equality or arrow
        let (equality, _, eq_args, sigma_) = saturate(env, sigma, eq, 3)
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          ssreq_tcl_match_goal(
            env,
            sigma_,
            equality,
            sigma_ => {
              let x = ssreq_find_arg0(eq_args)
              let ty = fs(sigma_, x)
              let cavoid : (@engine.Generator[@engine.Fresh], @engine.Fresh)? = None
              ssreq_congrtac(
                (
                  arg,
                  @pretyping.detype(
                    Now,
                    flags=@pretyping.DetypeFlags::current(),
                    avoid?=cavoid,
                    env,
                    sigma_,
                    ty,
                  ),
                ),
                ist,
              )
            },
            () => {
              try {
                let (sigma, t_lhs) = @engine.new_Type(sigma)
                let (sigma, t_rhs) = @engine.new_Type(sigma)
                let (sigma, lhs) = ssreq_mk_evar(env, sigma, t_lhs)
                let (sigma, rhs) = ssreq_mk_evar(env, sigma, t_rhs)
                let arrow = @engine.mk_arrow(
                  lhs,
                  Relevant,
                  @engine.Vars::lift(1, rhs),
                )
                ssreq_tcl_match_goal(
                  env,
                  sigma,
                  arrow,
                  sigma => {
                    let lr = [fs(sigma, lhs), fs(sigma, rhs)]
                    let a = ssr_congr(lr)
                    @tactics.tcl_thenlist(
                      @list.List([
                        ssreq_pf_typecheck(a),
                        @tactics.apply(a),
                        ssreq_congrtac((arg, mk_r_type), ist),
                      ]),
                    )
                  },
                  () => {
                    @tactics.tcl_zeromsg(
                      @lib.str("Conclusion is not an equality nor an arrow"),
                    )
                  },
                )
              } catch {
                e if @lib.CErrors::noncritical(e) => @engine.tcl_zero(e)
                e => raise e
              }
            },
          ),
        )
      })
    },
  )
}

///|
/// [List.find_map_exn (fun (n, x, _) -> if n = 0 then Some x else None)]
fn ssreq_find_arg0(
  args : @list.List[(Int, @kernel.Constr, @kernel.Constr)],
) -> @kernel.Constr raise {
  for a in args {
    let (n, x, _) = a
    if n == 0 {
      return x
    }
  }
  raise @clib.NotFound
}

// Rewriting tactics (rewrite, unlock)

// Rewrite rules

///|
/// [ssrwkind]: the kind of a rewrite rule: a simplification switch, an
/// unfolding ([/t]) or an equation.
#derive(Eq)
pub(all) enum SsrWkind {
  RWred(SsrSimpl)
  RWdef
  RWeq
}

///|
/// [ssrrule]
pub type SsrRule = (SsrWkind, SsrTerm)

// Rewrite arguments

///|
/// [ssrrwarg]: a rewrite argument: direction and multiplier, clear and
/// occurrence switches, redex pattern, rule.
pub type SsrRwarg = (
  (SsrDir, SsrMult),
  ((SsrDocc, @ssrmatching.Rpattern?), SsrRule),
)

///|
/// [notimes]
pub let notimes : Int = 0

///|
/// [nomult] (= [1, Once])
pub let nomult : SsrMult = (1, Once)

///|
/// [mkocc occ] (= [None, occ])
pub fn mkocc(occ : SsrOcc) -> SsrDocc {
  (None, occ)
}

///|
/// [noclr] (= [mkocc None])
pub let noclr : SsrDocc = mkocc(None)

///|
/// [mkclr clr] (= [Some clr, None])
pub fn mkclr(clr : SsrClear) -> SsrDocc {
  (Some(clr), None)
}

///|
/// [nodocc] (= [mkclr []])
pub let nodocc : SsrDocc = mkclr(@list.List([]))

///|
/// [is_rw_cut rt]
fn ssreq_is_rw_cut(rt : SsrWkind) -> Bool {
  rt is RWred(Cut(_))
}

///|
/// [mk_rwarg (d, (n, _ as m)) ((clr, occ as docc), rx) (rt, _ as r)]: builds
/// a rewrite argument, checking the consistency of its switches.
pub fn mk_rwarg(
  dm : (SsrDir, (Int, SsrMmod)),
  doccrx : ((SsrClear?, SsrOcc), @ssrmatching.Rpattern?),
  r : (SsrWkind, SsrTerm),
) -> SsrRwarg raise {
  let (d, m) = dm
  let (n, _) = m
  let (docc, rx) = doccrx
  let (clr, occ) = docc
  let (rt, _) = r
  if rt != RWeq {
    if rt == RWred(Nop) &&
      !(m == nomult && occ is None && rx is None) &&
      (clr is None || clr is Some(Empty)) {
      anomaly("Improper rewrite clear switch")
    }
    if d == R2L && rt != RWdef {
      @lib.user_err(@lib.str("Right-to-left switch on simplification"))
    }
    if n != 1 && ssreq_is_rw_cut(rt) {
      @lib.user_err(@lib.str("Bad or useless multiplier"))
    }
    if occ is Some(_) && rx is None && rt != RWdef {
      @lib.user_err(@lib.str("Missing redex for simplification occurrence"))
    }
  }
  ((d, m), ((docc, rx), r))
}

///|
/// [norwmult] (= [L2R, nomult])
pub let norwmult : (SsrDir, SsrMult) = (L2R, nomult)

///|
/// [norwocc] (= [noclr, None])
pub let norwocc : ((SsrClear?, SsrOcc), @ssrmatching.Rpattern?) = (noclr, None)
