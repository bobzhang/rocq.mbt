// Port of tactics/auto.ml: the tactics [auto] and [trivial] (and their
// debug / info variants), and the hint-application functions shared with
// [eauto] and [class_tactics].
//
// Deviations:
// * Names. [conclPattern] is [concl_pattern]; the tactic value
//   [default_auto] is the function [default_auto()]. The functions not
//   exported by auto.mli carry the prefix [auto_] ([auto_exact],
//   [auto_search], [auto_auto] for [auto], ...); [exception SearchBound] is
//   the private suberror [AutoSearchBound].
// * Debug state. The tuple [(debug, debug_kind, depth, trace ref)] is the
//   private struct [AutoDbg]; the trace stores the printers
//   [(Env, EvarMap) -> Pp raise] of the successful steps. As in OCaml the
//   trace is a mutable reference that backtracking does not undo.
// * [Exninfo.info] arguments are dropped ([tclZERO ~info],
//   [tclZEROMSG ~info], [tclFAIL ~info]).
// * [Not_found] around the hint lookup ([try hintmap db with Not_found ->
//   []]) catches [@library.NotFound].
// * The printer of the warning [non-reference-hint-using] cannot raise (see
//   [@lib.CWarnings::create]): if [Printer.pr_leconstr_env] raises, the
//   term is printed with [@engine.Internal::print_constr_env].
// * The options [Debug Trivial], [Debug Auto], [Info Trivial], [Info Auto]
//   are declared in [fn init].

///|
/// [compute_secvars gl]
pub fn compute_secvars(gl : @engine.Goal) -> @kernel.Pred[String] {
  let env = gl.env()
  secvars_of_hyps(env.env_named_context)
}

// Tell auto not to reuse already instantiated metas in unification (for
// compatibility, since otherwise, apply succeeds more often).

///|
/// [auto_core_unif_flags_of st1 st2]
fn auto_core_unif_flags_of(
  st1 : @kernel.TransparentState,
  st2 : @kernel.TransparentState,
) -> @pretyping.CoreUnifyFlags {
  {
    modulo_conv_on_closed_terms: Some(st1),
    use_metas_eagerly_in_conv_on_closed_terms: true,
    use_evars_eagerly_in_conv_on_closed_terms: false,
    modulo_delta: st2,
    modulo_delta_types: @kernel.transparent_state_full,
    check_applied_meta_types: false,
    use_pattern_unification: false,
    use_meta_bound_pattern_unification: true,
    allowed_evars: @pretyping.AllowedEvars::all(),
    restrict_conv_on_strict_subterms: false, // Compat
    modulo_betaiota: false,
    modulo_eta: true,
  }
}

///|
/// [auto_unif_flags_of st1 st2]
fn auto_unif_flags_of(
  st1 : @kernel.TransparentState,
  st2 : @kernel.TransparentState,
) -> @pretyping.UnificationFlags {
  let flags = auto_core_unif_flags_of(st1, st2)
  {
    core_unify_flags: flags,
    merge_unify_flags: flags,
    subterm_unify_flags: {
      ..flags,
      modulo_delta: @kernel.transparent_state_empty,
    },
    allow_K_in_toplevel_higher_order_unification: false,
    resolve_evars: true,
  }
}

///|
/// [auto_unif_flags]
let auto_unif_flags : @pretyping.UnificationFlags = auto_unif_flags_of(
  @kernel.transparent_state_full, @kernel.transparent_state_empty,
)

///|
/// [unify_resolve flags h]: try unification with the precompiled clause,
/// then use registered Apply.
pub fn unify_resolve(
  flags : @pretyping.UnificationFlags,
  h : Hint,
) -> @engine.Tactic[Unit] {
  hint_res_pf(flags~, h)
}

///|
/// [unify_resolve_nodelta h]
fn auto_unify_resolve_nodelta(h : Hint) -> @engine.Tactic[Unit] {
  hint_res_pf(flags=auto_unif_flags, h)
}

///|
/// [exact h]
fn auto_exact(h : Hint) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, c) = fresh_hint(env, sigma, h)
    let (sigma, t) = @pretyping.type_of(env, sigma, c)
    let concl = gl.concl()
    if @engine.occur_existential(sigma, t) ||
      @engine.occur_existential(sigma, concl) {
      let sigma = @pretyping.w_unify(
          env,
          sigma,
          CONV,
          flags=auto_unif_flags,
          concl,
          t,
        ).1 catch {
          e =>
            if @lib.CErrors::noncritical(e) {
              return @engine.tcl_zero(e)
            } else {
              raise e
            }
        }
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_evarsadvance(sigma),
        exact_no_check(c),
      )
    } else {
      @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), exact_check(c))
    }
  })
}

// Util

///|
/// [conclPattern concl pat tac]: if the term [concl] matches the pattern
/// [pat] (in the sense of [Constr_matching.matches]), then replace the
/// [?1] [?2] metavariables in [tac] by the right values to build a
/// tactic. It fails with an error (caught by [tclFIRST]) otherwise.
pub fn concl_pattern(
  concl : @kernel.Constr,
  pat : @pretyping.ConstrPattern?,
  tac : GlobGenericTactic,
) -> @engine.Tactic[Unit] {
  fn constr_bindings(
    env : @kernel.Env,
    sigma : @engine.EvarMap,
  ) -> @engine.Tactic[@pretyping.PatvarMap] raise {
    match pat {
      None => @engine.tcl_unit(@sorted_map.SortedMap::empty())
      Some(pat) =>
        @engine.tcl_unit(@pretyping.matches(env, sigma, pat, concl)) catch {
          @pretyping.PatternMatchingFailure =>
            tcl_zeromsg(@lib.str("pattern-matching failed"))
          e => raise e
        }
    }
  }

  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    @engine.tcl_bind(constr_bindings(env, sigma), constr_bindings => {
      let tag = @pretyping.Geninterp::val_tag(
        @pretyping.Genarg::topwit(wit_constr),
      )
      let lfun = constr_bindings.map((_, c) => {
        @pretyping.Geninterp::val_inject(tag, c)
      })
      Gentactic::interp(lfun~, tac)
    })
  })
}

// ---------------------------------------------------------------------------
// A debugging / verbosity framework for trivial and auto

// The following options allow to trigger debugging/verbosity without having
// to adapt the scripts. Note: if Debug and Info are both activated, Debug
// take precedence.

///|
let auto_global_debug_trivial : Ref[Bool] = Ref(false)

///|
let auto_global_debug_auto : Ref[Bool] = Ref(false)

///|
let auto_global_info_trivial : Ref[Bool] = Ref(false)

///|
let auto_global_info_auto : Ref[Bool] = Ref(false)

///|
/// [add_option ls refe]
fn auto_add_option(ls : Array[String], refe : Ref[Bool]) -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ls,
    optread: () => refe.val,
    optwrite: b => refe.val = b,
  }) catch {
    e =>
      abort(
        "Auto: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
fn init_auto() -> Unit {
  auto_add_option(["Debug", "Trivial"], auto_global_debug_trivial)
  auto_add_option(["Debug", "Auto"], auto_global_debug_auto)
  auto_add_option(["Info", "Trivial"], auto_global_info_trivial)
  auto_add_option(["Info", "Auto"], auto_global_info_auto)
}

///|
/// [debug_kind]
priv enum AutoDebugKind {
  ReportForTrivial
  ReportForAuto
}

///|
/// [(debug, debug_kind, depth, trace)]: the debug state of trivial/auto.
priv struct AutoDbg {
  dbg : HintsDebug
  whatfor : AutoDebugKind
  depth : Int32
  trace : Ref[
    @list.List[(Int32, ((@kernel.Env, @engine.EvarMap) -> @lib.Pp raise)?)],
  ]
}

///|
/// [no_dbg]
fn auto_no_dbg(d : AutoDbg) -> AutoDbg {
  { dbg: Off, whatfor: d.whatfor, depth: 0, trace: Ref(@list.List([])), }
}

///|
/// [mk_trivial_dbg debug]
fn auto_mk_trivial_dbg(debug : HintsDebug) -> AutoDbg {
  let d : HintsDebug = if debug == Debug || auto_global_debug_trivial.val {
    Debug
  } else if debug == Info || auto_global_info_trivial.val {
    Info
  } else {
    Off
  }
  { dbg: d, whatfor: ReportForTrivial, depth: 0, trace: Ref(@list.List([])), }
}

///|
/// [mk_auto_dbg debug]
fn auto_mk_auto_dbg(debug : HintsDebug) -> AutoDbg {
  let d : HintsDebug = if debug == Debug || auto_global_debug_auto.val {
    Debug
  } else if debug == Info || auto_global_info_auto.val {
    Info
  } else {
    Off
  }
  { dbg: d, whatfor: ReportForAuto, depth: 0, trace: Ref(@list.List([])), }
}

///|
/// [incr_dbg]
fn auto_incr_dbg(d : AutoDbg) -> AutoDbg {
  { ..d, depth: d.depth + 1, }
}

///|
/// [tclLOG (dbg, _, depth, trace) pp tac]: a tracing tactic for
/// debug/info trivial/auto.
fn auto_tcl_log(
  d : AutoDbg,
  pp : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  match d.dbg {
    Off => tac
    Debug => {
      // For "debug (trivial/auto)", we directly output messages
      let s = String::make(d.depth + 1, '*')
      @engine.tcl_ifcatch(
        @engine.tcl_bind(tac, v => {
          @engine.tcl_bind(@engine.tcl_env(), env => {
            @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
              @lib.Feedback::msg_notice(
                @lib.str(s) +
                @lib.spc() +
                pp(env, sigma) +
                @lib.str(". (*success*)"),
              )
              @engine.tcl_unit(v)
            })
          })
        }),
        x => @engine.tcl_unit(x),
        e => {
          @engine.tcl_bind(@engine.tcl_env(), env => {
            @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
              @lib.Feedback::msg_notice(
                @lib.str(s) +
                @lib.spc() +
                pp(env, sigma) +
                @lib.str(". (*fail*)"),
              )
              @engine.tcl_zero(e)
            })
          })
        },
      )
    }
    Info => {
      // For "info (trivial/auto)", we store a log trace
      let trace = d.trace
      let depth = d.depth
      @engine.tcl_ifcatch(
        @engine.tcl_bind(tac, v => {
          trace.val = trace.val.prepend((depth, Some(pp)))
          @engine.tcl_unit(v)
        }),
        x => @engine.tcl_unit(x),
        e => {
          trace.val = trace.val.prepend((depth, None))
          @engine.tcl_zero(e)
        },
      )
    }
  }
}

///|
/// [cleanup_info_trace depth acc l]: for info, from the linear trace
/// information, we reconstitute the part of the proof tree we're interested
/// in. The last executed tactic comes first in the trace (and it should be
/// a successful one). [depth] is the root depth of the tree fragment we're
/// visiting.
fn auto_cleanup_info_trace(
  depth : Int32,
  acc : @list.List[(Int32, (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise)],
  l : @list.List[(Int32, ((@kernel.Env, @engine.EvarMap) -> @lib.Pp raise)?)],
) -> @list.List[(Int32, (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise)] {
  match l {
    Empty => acc
    More((d, Some(pp)), tail=l) =>
      auto_cleanup_info_trace(d, acc.prepend((d, pp)), l)
    l => auto_cleanup_info_trace(depth, acc, auto_erase_subtree(depth, l))
  }
}

///|
/// [erase_subtree depth l]
fn auto_erase_subtree(
  depth : Int32,
  l : @list.List[(Int32, ((@kernel.Env, @engine.EvarMap) -> @lib.Pp raise)?)],
) -> @list.List[(Int32, ((@kernel.Env, @engine.EvarMap) -> @lib.Pp raise)?)] {
  match l {
    Empty => @list.List([])
    More((d, _), tail=l) =>
      if d == depth {
        l
      } else {
        auto_erase_subtree(depth, l)
      }
  }
}

///|
/// [pr_info_atom env sigma (d, pp)]
fn auto_pr_info_atom(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : (Int32, (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise),
) -> @lib.Pp raise {
  let (d, pp) = x
  @lib.str(String::make(d, ' ')) + pp(env, sigma) + @lib.str(".")
}

///|
/// [pr_info_trace env sigma d]
fn auto_pr_info_trace(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  d : AutoDbg,
) -> Unit raise {
  match (d.dbg, d.trace.val) {
    (Info, More((d0, Some(pp)), tail=l)) => {
      let atoms = auto_cleanup_info_trace(d0, @list.List([(d0, pp)]), l)
      // [prlist_with_sep] prints the elements from left to right
      let pps = atoms.map(a => auto_pr_info_atom(env, sigma, a))
      @lib.Feedback::msg_notice(@lib.prlist_with_sep(@lib.fnl, x => x, pps))
    }
    _ => ()
  }
}

///|
/// [pr_info_nop]
fn auto_pr_info_nop(d : AutoDbg) -> Unit {
  match d.dbg {
    Info => @lib.Feedback::msg_notice(@lib.str("idtac."))
    _ => ()
  }
}

///|
/// [pr_dbg_header]
fn auto_pr_dbg_header(d : AutoDbg) -> Unit {
  match (d.dbg, d.whatfor) {
    (Off, _) => ()
    (Debug, ReportForTrivial) =>
      @lib.Feedback::msg_notice(@lib.str("(* debug trivial: *)"))
    (Debug, ReportForAuto) =>
      @lib.Feedback::msg_notice(@lib.str("(* debug auto: *)"))
    (Info, ReportForTrivial) =>
      @lib.Feedback::msg_notice(@lib.str("(* info trivial: *)"))
    (Info, ReportForAuto) =>
      @lib.Feedback::msg_notice(@lib.str("(* info auto: *)"))
  }
}

///|
/// [tclTRY_dbg d tac]
fn auto_tcl_try_dbg(
  d : AutoDbg,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  let delay = (f : () -> @engine.Tactic[Unit] raise) => {
    @engine.tcl_bind(@engine.tcl_unit(()), _ => f())
  }
  let tac = @engine.tcl_bind(
    delay(() => {
      auto_pr_dbg_header(d)
      tac
    }),
    _ => {
      @engine.tcl_bind(@engine.tcl_env(), env => {
        @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
          auto_pr_info_trace(env, sigma, d)
          @engine.tcl_unit(())
        })
      })
    },
  )
  let after = delay(() => {
    auto_pr_info_nop(d)
    @engine.tcl_unit(())
  })
  tcl_orelse0(tac, after)
}

// ---------------------------------------------------------------------------
// The Trivial tactic

// local_db is a Hint database containing the hypotheses of current goal

///|
/// [auto_flags_of_state st]
pub fn auto_flags_of_state(
  st : @kernel.TransparentState,
) -> @pretyping.UnificationFlags {
  auto_unif_flags_of(@kernel.transparent_state_full, st)
}

///|
/// [hintmap_of env sigma secvars hdc concl]
fn auto_hintmap_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  secvars : @kernel.Pred[String],
  hdc : (@kernel.GlobRef, Array[@kernel.Constr])?,
  concl : @kernel.Constr,
) -> (HintDb) -> @list.List[FullHint] raise {
  match hdc {
    None => db => db.map_none(secvars~)
    Some(hdc) =>
      if @engine.occur_existential(sigma, concl) {
        db => {
          match db.map_eauto(env, sigma, secvars~, hdc, concl) {
            ModeMatch(_, l) => l
            ModeMismatch => @list.List([])
          }
        }
      } else {
        db => db.map_auto(env, sigma, secvars~, hdc, concl)
      }
  }
}

///|
/// [exists_evaluable_reference env r]
fn auto_exists_evaluable_reference(
  env : @kernel.Env,
  r : @pretyping.EvaluableRef,
) -> Bool {
  match r {
    EvalConstRef(_) => true
    EvalProjectionRef(_) => true
    EvalVarRef(v) => env.lookup_named(v) is Some(_)
  }
}

///|
/// [dbg_intro dbg]
fn auto_dbg_intro(dbg : AutoDbg) -> @engine.Tactic[Unit] {
  auto_tcl_log(dbg, (_, _) => @lib.str("intro"), intro())
}

///|
/// [dbg_assumption dbg]
fn auto_dbg_assumption(dbg : AutoDbg) -> @engine.Tactic[Unit] {
  auto_tcl_log(dbg, (_, _) => @lib.str("assumption"), assumption())
}

///|
/// [intro_register dbg kont db]
fn auto_intro_register(
  dbg : AutoDbg,
  kont : (HintDb) -> @engine.Tactic[Unit] raise,
  db : HintDb,
) -> @engine.Tactic[Unit] {
  @engine.tcl_then(
    auto_dbg_intro(dbg),
    @engine.Goal::enter(gl => {
      let extend_local_db = (decl : @kernel.NamedDecl, db : HintDb) => {
        let env = gl.env()
        let sigma = gl.sigma()
        push_resolve_hyp(env, sigma, decl.id(), db)
      }
      on_last_decl(decl => kont(extend_local_db(decl, db)))
    }),
  )
}

///|
/// [List.map_append (fun db -> try hintmap db with Not_found -> [])
/// (local_db :: db_list)]
fn auto_lookup_hints(
  hintmap : (HintDb) -> @list.List[FullHint] raise,
  local_db : HintDb,
  db_list : @list.List[HintDb],
) -> @list.List[FullHint] raise {
  let res = []
  for db in db_list.prepend(local_db) {
    let l = hintmap(db) catch {
      @library.NotFound => @list.List([])
      e => raise e
    }
    for h in l {
      res.push(h)
    }
  }
  @list.List(res)
}

///|
/// [trivial_fail_db dbg db_list local_db]
fn auto_trivial_fail_db(
  dbg : AutoDbg,
  db_list : @list.List[HintDb],
  local_db : HintDb,
) -> @engine.Tactic[Unit] {
  @engine.tcl_independent(
    tcl_orelse0(
      auto_dbg_assumption(dbg),
      tcl_orelse0(
        auto_intro_register(
          dbg,
          db => auto_trivial_fail_db(dbg, db_list, db),
          local_db,
        ),
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          let concl = gl.concl()
          let secvars = compute_secvars(gl)
          let hdc = Some(decompose_app_bound(env, sigma, concl)) catch {
            Bound => None
          }
          let hintmap = auto_hintmap_of(env, sigma, secvars, hdc, concl)
          let hinttac = auto_tac_of_hint(dbg, db_list, local_db, concl)
          auto_lookup_hints(hintmap, local_db, db_list).filter_map(h => {
            if h.priority() == 0 {
              Some(tcl_complete(hinttac(h)))
            } else {
              None
            }
          })
          |> tcl_first
        }),
      ),
    ),
  )
}

///|
/// [tac_of_hint dbg db_list local_db concl]
fn auto_tac_of_hint(
  dbg : AutoDbg,
  db_list : @list.List[HintDb],
  local_db : HintDb,
  concl : @kernel.Constr,
) -> (FullHint) -> @engine.Tactic[Unit] {
  let tactic = (h : HintAst) => {
    match h {
      Res_pf(h) => auto_unify_resolve_nodelta(h)
      ERes_pf(_) => @engine.Goal::enter(_ => tcl_zeromsg(@lib.str("eres_pf")))
      Give_exact(h) => auto_exact(h)
      Res_pf_THEN_trivial_fail(h) =>
        tcl_then(
          auto_unify_resolve_nodelta(h),
          // With "(debug) trivial", we shouldn't end here, and with "debug
          // auto" we don't display the details of inner trivial
          auto_trivial_fail_db(auto_no_dbg(dbg), db_list, local_db),
        )
      Unfold_nth(c) =>
        @engine.Goal::enter(gl => {
          if auto_exists_evaluable_reference(gl.env(), c) {
            tcl_progress(
              reduce(
                Unfold(@list.List([(AllOccurrences, c)])),
                @pretyping.on_concl(),
              ),
            )
          } else {
            tcl_fail(@lib.str("Unbound reference"))
          }
        })
      Extern(p, tacast) => concl_pattern(concl, p, tacast)
    }
  }
  let pr_hint = (h : FullHint) => {
    (env : @kernel.Env, sigma : @engine.EvarMap) => {
      let origin = match h.database() {
        None => @lib.mt()
        Some(n) => @lib.str(" (in ") + @lib.str(n) + @lib.str(")")
      }
      h.print(env, sigma) + origin
    }
  }
  h => auto_tcl_log(dbg, pr_hint(h), h.run(tactic))
}

///|
/// [warn_non_reference_hint_using]
let auto_warn_non_reference_hint_using : @lib.WarnMsg[
  (@kernel.Env, @engine.EvarMap, @kernel.Constr),
] = @lib.CWarnings::create(
  name="non-reference-hint-using",
  category=@lib.CoreCategories::automation(),
  x => {
    let (env, sigma, c) = x
    let pc = @printing.pr_leconstr_env(env, sigma, c) catch {
      _ => @engine.Internal::print_constr_env(env, sigma, c)
    }
    @lib.str("Use of the non-reference term ") +
    pc +
    @lib.str(" in \"using\" clauses is ignored.")
  },
)

///|
/// [get_reference_hints env sigma lems]
pub fn get_reference_hints(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lems : @list.List[@proofs.DelayedOpenConstr],
) -> @list.List[@kernel.GlobRef] raise {
  let res = []
  for lem in lems {
    let (evd, lem) = lem(env, sigma)
    let lem0 = @engine.drop_extra_implicit_args(evd, lem)
    let gr = Some(@engine.dest_ref(evd, lem0).0) catch {
      @engine.DestKO => None
    }
    match gr {
      Some(gr) => res.push(gr)
      None => auto_warn_non_reference_hint_using.warn((env, evd, lem))
    }
  }
  @list.List(res)
}

///|
/// [gen_trivial ?debug lems dbnames] runs the tactic [trivial]. See
/// [gen_auto] for an explanation of the different options. The use of the
/// "core" database can be de-activated by passing "nocore" amongst the
/// databases.
pub fn gen_trivial(
  debug~ : HintsDebug = Off,
  lems : @list.List[@proofs.DelayedOpenConstr],
  dbnames : @list.List[String]?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let lems = get_reference_hints(env, sigma, lems)
    let db_list = match dbnames {
      Some(dbnames) => make_db_list(dbnames)
      None => current_pure_db()
    }
    let d = auto_mk_trivial_dbg(debug)
    let local_db = make_local_hint_db(env, sigma, false, lems)
    auto_tcl_try_dbg(d, auto_trivial_fail_db(d, db_list, local_db))
  })
}

// ---------------------------------------------------------------------------
// The classical Auto tactic

///|
/// [exception SearchBound]
priv suberror AutoSearchBound

///|
/// [make_local_db gl] of [search]
fn auto_make_local_db(
  gl : @engine.Goal,
  lems : @list.List[@kernel.GlobRef],
) -> HintDb raise {
  let env = gl.env()
  let sigma = gl.sigma()
  make_local_hint_db(env, sigma, false, lems)
}

///|
/// The inner recursive [search d n local_db] of [search]: [n] is the max
/// depth of search, [local_db] contains the local hypotheses.
fn auto_search_rec(
  d : AutoDbg,
  n : Int32,
  db_list : @list.List[HintDb],
  lems : @list.List[@kernel.GlobRef],
  local_db : HintDb,
) -> @engine.Tactic[Unit] {
  if n == 0 {
    @engine.tcl_zero(AutoSearchBound)
  } else {
    tcl_orelse0(
      auto_dbg_assumption(d),
      tcl_orelse0(
        auto_intro_register(
          d,
          db => auto_search_rec(d, n, db_list, lems, db),
          local_db,
        ),
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          let concl = gl.concl()
          let hyps = gl.hyps()
          let d1 = auto_incr_dbg(d)
          let secvars = compute_secvars(gl)
          let hdc = Some(decompose_app_bound(env, sigma, concl)) catch {
            Bound => None
          }
          let hintmap = auto_hintmap_of(env, sigma, secvars, hdc, concl)
          let hinttac = auto_tac_of_hint(d, db_list, local_db, concl)
          auto_lookup_hints(hintmap, local_db, db_list).map(h => {
            @engine.tcl_then(
              hinttac(h),
              @engine.Goal::enter(gl => {
                let hyps1 = gl.hyps()
                // update local_db if local hypotheses have changed
                let local_db1 = if physical_equal(hyps1, hyps) {
                  local_db
                } else {
                  auto_make_local_db(gl, lems)
                }
                auto_search_rec(d1, n - 1, db_list, lems, local_db1)
              }),
            )
          })
          |> tcl_first
        }),
      ),
    )
  }
}

///|
/// [search d n db_list lems]
fn auto_search(
  d : AutoDbg,
  n : Int32,
  db_list : @list.List[HintDb],
  lems : @list.List[@kernel.GlobRef],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    auto_search_rec(d, n, db_list, lems, auto_make_local_db(gl, lems))
  })
}

///|
/// [default_search_depth]: default maximum search depth used by [auto] and
/// [trivial].
pub let default_search_depth : Int32 = 5

///|
/// [gen_auto ?debug depth lemmas hints] runs the tactic [auto].
/// - [debug] controls whether to print a debug trace ([Off] by default).
///   [Off] prints nothing, [Info] prints successful steps, and [Debug]
///   prints all steps (including unsuccessful ones).
/// - [depth] is the maximum search depth. If [None],
///   [default_search_depth] is used.
/// - [lemmas] contains additional lemmas for [auto] to use.
/// - [hints] is a list of hint databases to use. If [None], _all_ existing
///   hint databases are used. By default the ["core"] hint database is
///   included: passing ["nocore"] will disable ["core"].
pub fn gen_auto(
  debug~ : HintsDebug = Off,
  n : Int32?,
  lems : @list.List[@proofs.DelayedOpenConstr],
  dbnames : @list.List[String]?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let lems = get_reference_hints(env, sigma, lems)
    let n = match n {
      None => default_search_depth
      Some(n) => n
    }
    let db_list = match dbnames {
      Some(dbnames) => make_db_list(dbnames)
      None => current_pure_db()
    }
    let d = auto_mk_auto_dbg(debug)
    auto_tcl_try_dbg(d, auto_search(d, n, db_list, lems))
  })
}

///|
/// [auto ?debug n lems dbnames]
fn auto_auto(
  debug~ : HintsDebug = Off,
  n : Int32,
  lems : @list.List[@proofs.DelayedOpenConstr],
  dbnames : @list.List[String],
) -> @engine.Tactic[Unit] {
  gen_auto(debug~, Some(n), lems, Some(dbnames))
}

///|
/// [default_auto] runs the tactic [auto] with the maximum search depth
/// [default_search_depth], the hint database ["core"] and no additional
/// lemma.
pub fn default_auto() -> @engine.Tactic[Unit] {
  auto_auto(default_search_depth, @list.List([]), @list.List([]))
}
