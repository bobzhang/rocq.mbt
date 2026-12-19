// Port of tactics/class_tactics.ml (part 2: the [Search] module, namespace
// [TcSearch]). See the header of class_tactics.mbt for the deviations.
//
// Further deviations of this part:
// * The local mutually recursive functions of [search_fixpoint]
//   ([fixpoint], [next], [kont]) and the recursive [search_tac] are
//   top-level private functions ([ctac_fixpoint], [ctac_fixpoint_kont],
//   [ctac_search_tac_rec]). In [hints_tac], [onetac] is inlined in the
//   self-recursive [aux].
// * The autogoal cache is a summary reference ("autogoal_cache") holding the
//   private record [CtacAutogoalCache].

///|
/// [solver]: the arguments of the closure are [(db, env, evd, depth,
/// unique, best_effort, goals)] (OCaml: [?db env evd ~depth ~unique
/// ~best_effort ~goals]).
pub(all) struct Solver {
  solver : (
    HintDb?,
    @kernel.Env,
    @engine.EvarMap,
    Int32?,
    Bool,
    Bool,
    @list.List[Int32],
  ) -> (Bool, @engine.EvarMap) raise
}

///|
/// [Search]
pub(all) struct TcSearch {}

///|
/// [autoinfo]
priv struct CtacAutoinfo {
  search_depth : @list.List[Int32]
  search_dep : Bool
  search_only_classes : Bool
  search_cut : HintsPath
  search_hints : HintDb
  search_best_effort : Bool
}

///|
/// The contents of [autogoal_cache].
priv struct CtacAutogoalCache {
  dir : @library.FullPath
  onlyc : Bool
  sign : @list.List[@kernel.NamedDecl]
  cached_modes : HintModes
  cached_hints : HintDb
  qvars : @kernel.QGraph
  deps : @sorted_map.SortedMap[Int32, @kernel.Constr]
}

///|
/// [autogoal_cache]: local hints.
let ctac_autogoal_cache : Ref[CtacAutogoalCache] = @library.Summary::ref_(
  name="autogoal_cache",
  {
    dir: @library.dummy_full_path,
    onlyc: true,
    sign: @list.List([]),
    cached_modes: HintModes::empty(),
    cached_hints: HintDb::empty(@kernel.transparent_state_full, true),
    qvars: @kernel.QGraph::initial(),
    deps: @sorted_map.SortedMap::empty(),
  },
)

///|
/// [defined_evars sigma sign]
fn ctac_defined_evars(
  sigma : @engine.EvarMap,
  sign : @list.List[@kernel.NamedDecl],
) -> @sorted_map.SortedMap[Int32, @kernel.Constr] {
  fn aux(
    acc : @sorted_map.SortedMap[Int32, @kernel.Constr],
    c : @kernel.Constr,
  ) -> @sorted_map.SortedMap[Int32, @kernel.Constr] {
    match c {
      Evar(evk, _) => {
        let acc = @kernel.fold_constr(aux, acc, c)
        if acc.contains(evk) {
          acc
        } else {
          match sigma.find_defined(evk) {
            None => acc
            Some(evi) =>
              match @engine.evar_body(evi) {
                EvarDefined(body) => aux(acc.insert(evk, body), body)
                EvarEmpty => abort("Match_failure: Class_tactics.defined_evars")
              }
          }
        }
      }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.fold_app_spine(c => c, aux, acc, c)
      _ => @kernel.fold_constr(aux, acc, c)
    }
  }

  fn fold(
    decl : @kernel.NamedDecl,
    acc : @sorted_map.SortedMap[Int32, @kernel.Constr],
  ) -> @sorted_map.SortedMap[Int32, @kernel.Constr] {
    match decl {
      NLocalAssum(_, _, ty) => aux(acc, ty)
      NLocalDef(_, _, v, ty) => aux(aux(acc, v), ty)
    }
  }

  sign.rev().fold(init=@sorted_map.SortedMap::empty(), (acc, d) => fold(d, acc))
}

///|
/// [same_defined_evars sigma deps]
fn ctac_same_defined_evars(
  sigma : @engine.EvarMap,
  deps : @sorted_map.SortedMap[Int32, @kernel.Constr],
) -> Bool {
  for evk, body in deps {
    let ok = match sigma.find_defined(evk) {
      None => false
      Some(evi) =>
        match @engine.evar_body(evi) {
          EvarDefined(body1) => physical_equal(body1, body)
          EvarEmpty => abort("Match_failure: Class_tactics.same_defined_evars")
        }
    }
    if !ok {
      return false
    }
  }
  true
}

///|
/// [make_autogoal_hints env sigma only_classes (modes, st)]
fn ctac_make_autogoal_hints(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  only_classes : Bool,
  mst : (HintModes, @kernel.TransparentState),
) -> HintDb raise {
  let (modes, _) = mst
  let sign = @engine.named_context(env)
  let qvars = sigma.elim_graph()
  let cache = ctac_autogoal_cache.val
  let cwd = @library.Lib::cwd()
  let eq = (c1 : @kernel.Constr, c2 : @kernel.Constr) => {
    @engine.eq_constr_e(sigma, c1, c2)
  }
  if @library.eq_full_path(cwd, cache.dir) &&
    cache.onlyc == only_classes &&
    physical_equal(qvars, cache.qvars) &&
    ctac_named_context_equal(sigma, eq, sign, cache.sign) &&
    physical_equal(cache.cached_modes, modes) &&
    ctac_same_defined_evars(sigma, cache.deps) {
    cache.cached_hints
  } else {
    let hints = ctac_make_hints(env, sigma, mst, only_classes)
    ctac_autogoal_cache.val = {
      dir: cwd,
      onlyc: only_classes,
      sign,
      cached_modes: modes,
      cached_hints: hints,
      qvars,
      deps: ctac_defined_evars(sigma, sign),
    }
    hints
  }
}

///|
/// [make_autogoal env sigma mst only_classes dep cut best_effort i]
fn ctac_make_autogoal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mst : (HintModes, @kernel.TransparentState),
  only_classes : Bool,
  dep : Bool,
  cut : HintsPath,
  best_effort : Bool,
  i : Int32,
) -> CtacAutoinfo raise {
  let hints = ctac_make_autogoal_hints(env, sigma, only_classes, mst)
  {
    search_hints: hints,
    search_depth: @list.List::singleton(i),
    search_dep: dep,
    search_only_classes: only_classes,
    search_cut: cut,
    search_best_effort: best_effort,
  }
}

///|
/// [Search.ReachedLimit]: in the proof engine failures are represented as
/// exceptions.
priv suberror CtacReachedLimit

///|
/// [Search.NoApplicableHint]
priv suberror CtacNoApplicableHint

///|
/// [Search.StuckGoal]
priv suberror CtacStuckGoal

///|
/// [Search.NonStuckFailure]
priv suberror CtacNonStuckFailure

///|
/// [merge_exceptions e e']: ReachedLimit has priority over NoApplicableHint
/// to handle iterative deepening: it should fail when no hints are
/// applicable, but go to a deeper depth otherwise.
fn ctac_merge_exceptions(e : Error, e1 : Error) -> Error {
  match (e, e1) {
    (CtacReachedLimit, _) => e
    (_, CtacReachedLimit) => e1
    (_, _) => e
  }
}

///|
/// [needs_backtrack env evd ~unique_instances ~indep concl]: determine if
/// backtracking is needed for this goal. We generally backtrack except in
/// the following (possibly overlapping) cases:
/// - [unique_instances] is [true]. This is the case when the goal's class
///   has [Unique Instances].
/// - [indep] is [true] and the current goal has no evars. [indep] is
///   generally [true] and only gets set to [false] if the current goal's
///   evar is mentioned in other goals. ([indep] is the negation of
///   [search_dep].)
/// - The current goal is a [Prop] and has no evars.
fn ctac_needs_backtrack(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  unique_instances~ : Bool,
  indep~ : Bool,
  concl : @kernel.Constr,
) -> Bool raise {
  if unique_instances {
    false
  } else if indep || ctac_is_prop(env, evd, concl) {
    @engine.occur_existential(evd, concl)
  } else {
    true
  }
}

///|
/// [pr_goals s]
fn ctac_pr_goals(s : @lib.Pp) -> @engine.Tactic[Unit] {
  if ctac_get_debug() > 1 {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
        let gls = gls.map(@engine.drop_state)
        let j = gls.length()
        let pr_goal = (gl : Int32) => ctac_pr_ev_with_id(sigma, gl)
        @lib.Feedback::msg_debug(
          s +
          @lib.int(j) +
          @lib.str(" goals:") +
          @lib.spc() +
          ctac_prlist_with_sep(@lib.fnl, pr_goal, gls),
        )
        @engine.tcl_unit(())
      })
    })
  } else {
    @engine.tcl_unit(())
  }
}

///|
/// [pr_internal_exception ie]
fn ctac_pr_internal_exception(ie : Error) -> @lib.Pp {
  match ie {
    CtacReachedLimit => @lib.str("Proof-search reached its limit.")
    CtacNoApplicableHint => @lib.str("Proof-search failed.")
    CtacStuckGoal | CtacNonStuckFailure => @lib.str("Proof-search got stuck.")
    e => @lib.CErrors::print(e)
  }
}

///|
fn init_class_tactics_part2() -> Unit {
  // XXX Is this handler needed for something?
  @lib.CErrors::register_handler(e => {
    match e {
      CtacNonStuckFailure => Some(@lib.str("NonStuckFailure"))
      CtacNoApplicableHint => Some(@lib.str("NoApplicableHint"))
      _ => None
    }
  })
}

///|
/// [goal_status]
#derive(Eq)
priv enum CtacGoalStatus {
  IsInitial
  IsStuckGoal
  IsNonStuckFailure
}

///|
/// [pr_goal_status]
fn ctac_pr_goal_status(s : CtacGoalStatus) -> @lib.Pp {
  match s {
    IsInitial => @lib.str("initial")
    IsStuckGoal => @lib.str("stuck")
    IsNonStuckFailure => @lib.str("stuck failure")
  }
}

///|
/// A goal of [search_fixpoint]: [(glid, ev, status, tac)].
type CtacSearchGoal = (Int32, Int32, CtacGoalStatus, @engine.Tactic[Unit])

///|
/// [pr_search_goal sigma (glid, ev, status, _)]
fn ctac_pr_search_goal(g : CtacSearchGoal) -> @lib.Pp {
  let (glid, ev, status, _) = g
  @lib.str("Goal ") +
  @lib.int(glid) +
  @lib.str(" evar: ") +
  ctac_evar_print(ev) +
  @lib.str(" status: ") +
  ctac_pr_goal_status(status)
}

///|
/// [pr_search_goals sigma]
fn ctac_pr_search_goals(l : @list.List[CtacSearchGoal]) -> @lib.Pp {
  @lib.prlist_with_sep(@lib.fnl, ctac_pr_search_goal, l)
}

///|
/// [kont] of [next] in [search_fixpoint]: the continuation on the result
/// of [tclCASE tac] for the goal [g].
fn ctac_fixpoint_kont(
  best_effort : Bool,
  allow_out_of_order : Bool,
  progress : Bool,
  g : CtacSearchGoal,
  tacs : @list.List[CtacSearchGoal],
  stuck : @list.List[CtacSearchGoal],
  fk : (Error) -> @engine.Tactic[Unit] raise,
  r : @engine.Case[Unit],
) -> @engine.Tactic[Unit] raise {
  let (glid, ev, _, tac) = g
  match r {
    Err(exn) if allow_out_of_order &&
      (exn is CtacNonStuckFailure || exn is CtacStuckGoal) => {
      ctac_ppdebug(1, () => {
        @lib.str("Goal ") +
        @lib.int(glid) +
        @lib.str(
          " is stuck or failed without being stuck, trying other tactics.",
        )
      })
      let status = match exn {
        CtacNonStuckFailure => IsNonStuckFailure
        CtacStuckGoal => IsStuckGoal
        _ => abort("Assert_failure: Class_tactics.search_fixpoint")
      }
      // Launches the search on the rest of the goals
      let rest = ctac_fixpoint(
        best_effort,
        allow_out_of_order,
        progress,
        tacs,
        stuck.prepend((glid, ev, status, tac)),
        fk,
      )
      // Puts the first goal last
      @engine.tcl_then(@engine.cycle(1), rest)
    }
    Err(ie) => {
      ctac_ppdebug(1, () => {
        @lib.str("Goal ") +
        @lib.int(glid) +
        @lib.str(" has no more solutions, returning exception: ") +
        ctac_pr_internal_exception(ie)
      })
      fk(ie)
    }
    Ok((_, fk1)) => {
      ctac_ppdebug(1, () => {
        @lib.str("Goal ") +
        @lib.int(glid) +
        @lib.str(" has a success, continuing resolution")
      })
      // We try to solve the rest of the constraints, and if that fails we
      // backtrack to the next result of tac, etc.... Ultimately if none of
      // the solutions for tac work, we will come back to the failure
      // continuation fk in one of the above cases
      ctac_fixpoint(best_effort, allow_out_of_order, true, tacs, stuck, e => {
        @engine.tcl_bind(@engine.tcl_case(fk1(e)), r => {
          ctac_fixpoint_kont(
            best_effort, allow_out_of_order, progress, g, tacs, stuck, fk, r,
          )
        })
      })
    }
  }
}

///|
/// [fixpoint progress tacs stuck fk] of [search_fixpoint].
fn ctac_fixpoint(
  best_effort : Bool,
  allow_out_of_order : Bool,
  progress : Bool,
  tacs : @list.List[CtacSearchGoal],
  stuck : @list.List[CtacSearchGoal],
  fk : (Error) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), _sigma => {
    ctac_ppdebug(1, () => {
      let stuck1 = stuck.filter(g => g.2 == IsStuckGoal)
      let failed = stuck.filter(g => g.2 != IsStuckGoal)
      @lib.str("Calling fixpoint on : ") +
      @lib.int(tacs.length()) +
      @lib.str(" initial goals") +
      @lib.str(", ") +
      @lib.int(stuck1.length()) +
      @lib.str(" stuck goals") +
      @lib.str(" and ") +
      @lib.int(failed.length()) +
      @lib.str(" non-stuck failures kept") +
      @lib.str(" with ") +
      @lib.str(if progress { "" } else { "no " }) +
      @lib.str("progress made in this run.") +
      @lib.fnl() +
      @lib.str("Stuck: ") +
      ctac_pr_search_goals(stuck1) +
      @lib.fnl() +
      @lib.str("Failed: ") +
      ctac_pr_search_goals(failed) +
      @lib.fnl() +
      @lib.str("Initial: ") +
      ctac_pr_search_goals(tacs)
    })
    let rest = match tacs {
      More(g, tail=tacs) => {
        // [next g tacs stuck]
        let (glid, _, status, tac) = g
        ctac_ppdebug(1, () => {
          @lib.str("considering goal ") +
          @lib.int(glid) +
          @lib.str(" of status ") +
          ctac_pr_goal_status(status)
        })
        @engine.tcl_bind(@engine.tcl_case(tac), r => {
          ctac_fixpoint_kont(
            best_effort, allow_out_of_order, progress, g, tacs, stuck, fk, r,
          )
        })
      }
      Empty =>
        // All remaining goals are stuck
        match stuck {
          Empty =>
            // We found a solution! Great, but in case it's not good for the
            // rest of the proof search, we might have other solutions
            // available through fk.
            @engine.tcl_or(@engine.tcl_unit(()), fk)
          stuck =>
            if progress {
              ctac_fixpoint(
                best_effort,
                allow_out_of_order,
                false,
                stuck,
                @list.List([]),
                fk,
              )
            } else {
              // No progress can be made on the stuck goals arising from this
              // resolution, try a different solution on the non-stuck goals,
              // if any.
              @engine.tcl_orelse(fk(CtacNoApplicableHint), e => {
                ctac_ppdebug(1, () => {
                  @lib.int(stuck.length()) +
                  @lib.str(
                    " remaining goals left, no progress, calling continuation failed",
                  )
                })
                // We keep the stuck goals to display to the user
                if best_effort {
                  let stuckgls = stuck.filter(g => {
                    match g.2 {
                      IsStuckGoal => true
                      IsNonStuckFailure => false
                      // There should remain no initial goals at this point
                      IsInitial =>
                        abort("Assert_failure: Class_tactics.search_fixpoint")
                    }
                  })
                  // We shelve the stuck goals but we keep the non-stuck
                  // failures in the goal list. This is for compat with Coq
                  // 8.12 but might not be the wisest choice in the long run.
                  let to_shelve = stuckgls.map(g => g.1)
                  ctac_ppdebug(1, () => {
                    @lib.str("Shelving subgoals: ") +
                    @lib.prlist_with_sep(@lib.spc, ctac_evar_print, to_shelve)
                  })
                  let shelve = @engine.PvUnsafe::tcl_newshelved(to_shelve)
                  @engine.tcl_then(
                    ctac_pr_goals(
                      @lib.str("best_effort is on and remaining goals are: "),
                    ),
                    shelve,
                  )
                } else {
                  @engine.tcl_zero(e)
                }
              })
            }
        }
    }
    @engine.tcl_then(@engine.tcl_checkinterrupt(), rest)
  })
}

///|
/// [search_fixpoint ~best_effort ~allow_out_of_order tacs]: for each
/// success of tac1 try tac2. If tac2 raises NonStuckFailure, try the next
/// success of tac1 until depleted. If tac1 finally fails, returns the
/// result of the first tac1 success, if any.
fn ctac_search_fixpoint(
  best_effort~ : Bool,
  allow_out_of_order~ : Bool,
  tacs : @list.List[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  @engine.tcl_then(
    ctac_pr_goals(@lib.str("Launching resolution fixpoint on ")),
    @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
      // We wrap all goals with their associated tactic. It might happen
      // that an initial goal is solved during the resolution of another
      // goal, hence the [tclUNIT] in case there is no goal for the tactic
      // to apply anymore.
      let gla = gls.to_array()
      let tacsa = tacs.to_array()
      if gla.length() != tacsa.length() {
        raise @clib.InvalidArgument("List.map2_i")
      }
      let wrapped : Array[CtacSearchGoal] = []
      for i in 0..<gla.length() {
        wrapped.push(
          (
            i + 1,
            @engine.drop_state(gla[i]),
            IsInitial,
            @engine.tcl_focus(nosuchgoal=@engine.tcl_unit(()), 1, 1, tacsa[i]),
          ),
        )
      }
      let after = ctac_pr_goals(@lib.str("Result goals after fixpoint: "))
      @engine.tcl_then(
        ctac_fixpoint(
          best_effort,
          allow_out_of_order,
          false,
          @list.List(wrapped),
          @list.List([]),
          e => @engine.tcl_zero(e),
        ),
        after,
      )
    }),
  )
}

///|
/// [hints_tac hints info kont]: the general hint application tactic.
/// tac1 + tac2 .... The choice of OR or ORELSE is determined depending on
/// the dependencies of the goal and the unique/Prop status.
fn ctac_hints_tac(
  hints : @list.List[HintDb],
  info : CtacAutoinfo,
  kont : (CtacAutoinfo) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let concl = gl.concl()
    let sigma = gl.sigma()
    let unique_instances = ctac_is_unique(env, sigma, concl)
    let indep = !info.search_dep
    let backtrack = ctac_needs_backtrack(
      env,
      sigma,
      unique_instances~,
      indep~,
      concl,
    )
    ctac_ppdebug(0, () => {
      ctac_pr_depth(info.search_depth) +
      @lib.str(": looking for ") +
      @printing.pr_econstr_env(gl.env(), sigma, concl) +
      (if backtrack {
        @lib.str(" with backtracking")
      } else {
        @lib.str(" without backtracking")
      })
    })
    let secvars = compute_secvars(gl)
    match
      ctac_e_possible_resolve(
        hints,
        info.search_hints,
        secvars,
        env,
        sigma,
        concl,
      ) {
      None => @engine.tcl_zero(CtacStuckGoal)
      Some((all_mode_match, poss)) => {
        // If no goal depends on the solution of this one or the instances
        // are irrelevant/assumed to be unique, then we don't need to
        // backtrack, as long as no evar appears in the goal This is an
        // overapproximation. Evars could appear in this goal only and not
        // any other
        let ortac = (
          t1 : @engine.Tactic[Unit],
          t2 : (Error) -> @engine.Tactic[Unit] raise,
        ) => {
          if backtrack {
            @engine.tcl_or(t1, t2)
          } else {
            @engine.tcl_orelse(t1, t2)
          }
        }
        let idx = Ref(1)
        let foundone = Ref(false)
        fn aux(
          e : Error,
          l : @list.List[CtacHintV],
        ) -> @engine.Tactic[Unit] raise {
          match l {
            More(hv, tail=tl) => {
              // [onetac e hv tl]
              let {
                hint_tac: tac,
                hint_extern,
                hint_name: name,
                hint_pp: pp,
                ..
              } = hv
              let derivs = path_derivate(env, info.search_cut, name)
              let pr_error = (ie : Error) => {
                ctac_ppdebug(1, () => {
                  let idx = if ie is CtacNoApplicableHint {
                    idx.val - 1
                  } else {
                    idx.val
                  }
                  let header = ctac_pr_depth(info.search_depth.prepend(idx)) +
                    @lib.str(": ") +
                    pp() +
                    (if foundone.val != true {
                      @lib.str(" on") +
                      @lib.spc() +
                      ctac_pr_ev(sigma, gl.goal())
                    } else {
                      @lib.mt()
                    })
                  header +
                  @lib.spc() +
                  @lib.str("failed with: ") +
                  ctac_pr_internal_exception(ie)
                })
              }
              fn tac_of(
                from_shelf : Bool,
                gls : @list.List[Int32],
                i : Int32,
                j : Int32,
              ) -> @engine.Tactic[Unit] {
                @engine.Goal::enter(gl1 => {
                  let env = gl1.env()
                  let sigma1 = gl1.sigma()
                  ctac_ppdebug(0, () => {
                    ctac_pr_depth(info.search_depth.prepend(i).prepend(j + 1)) +
                    @lib.str(" : ") +
                    ctac_pr_ev(sigma1, gl1.goal())
                  })
                  let eq = (c1 : @kernel.Constr, c2 : @kernel.Constr) => {
                    @engine.eq_constr_e(sigma1, c1, c2)
                  }
                  let hints1 = if (hint_extern || from_shelf) &&
                    !ctac_named_context_equal(sigma, eq, gl1.hyps(), gl.hyps()) {
                    let st = info.search_hints.transparent_state()
                    let modes = info.search_hints.modes()
                    ctac_make_autogoal_hints(
                      env,
                      sigma1,
                      info.search_only_classes,
                      (modes, st),
                    )
                  } else {
                    info.search_hints
                  }
                  let dep1 = info.search_dep ||
                    @engine.unifiable(sigma1, gl1.goal(), gls)
                  let info1 = {
                    search_depth: info.search_depth.prepend(i).prepend(j + 1),
                    search_dep: dep1,
                    search_only_classes: info.search_only_classes,
                    search_hints: hints1,
                    search_cut: derivs,
                    search_best_effort: info.search_best_effort,
                  }
                  kont(info1)
                })
              }

              fn result(
                shelf : @list.List[Int32],
                i : Int32,
                k : Int32?,
              ) -> @engine.Tactic[Unit] {
                foundone.val = true
                @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
                  let gls = gls.map(@engine.drop_state)
                  let j = gls.length()
                  ctac_ppdebug(0, () => {
                    ctac_pr_depth(info.search_depth.prepend(i)) +
                    @lib.str(": ") +
                    pp() +
                    @lib.str(" on") +
                    @lib.spc() +
                    ctac_pr_ev(sigma, gl.goal()) +
                    @lib.str(", ") +
                    @lib.int(j) +
                    @lib.str(" subgoal(s)") +
                    (match k {
                      Some(k) =>
                        @lib.str(" in addition to the first ") + @lib.int(k)
                      None => @lib.mt()
                    })
                  })
                  let res = if j == 0 {
                    @engine.tcl_unit(())
                  } else {
                    let k0 = match k {
                      Some(k) => k
                      None => 0
                    }
                    let l : Array[@engine.Tactic[Unit]] = []
                    for j1 in 0..<j {
                      l.push(tac_of(k is Some(_), gls, i, k0 + j1))
                    }
                    ctac_search_fixpoint(
                      best_effort=false,
                      allow_out_of_order=false,
                      @list.List(l),
                    )
                  }
                  fn finish(
                    nestedshelf : @list.List[Int32],
                    sigma : @engine.EvarMap,
                  ) -> @engine.Tactic[Unit] raise {
                    let filter = (ev : Int32) => {
                      match sigma.find_undefined_opt(ev) {
                        None => None
                        Some(evi) =>
                          if info.search_only_classes {
                            Some(
                              (ev, !@pretyping.is_class_evar(env, sigma, evi)),
                            )
                          } else {
                            Some((ev, true))
                          }
                      }
                    }
                    let remaining = shelf.filter_map(filter)
                    ctac_ppdebug(1, () => {
                      let prunsolved = (p : (Int32, Bool)) => {
                        @lib.int(p.0) + @lib.spc() + ctac_pr_ev(sigma, p.0)
                      }
                      let unsolved = ctac_prlist_with_sep(
                        @lib.spc, prunsolved, remaining,
                      )
                      ctac_pr_depth(info.search_depth.prepend(i)) +
                      @lib.str(": after ") +
                      pp() +
                      @lib.str(" finished, ") +
                      @lib.int(remaining.length()) +
                      @lib.str(" goals are shelved and unsolved ( ") +
                      unsolved +
                      @lib.str(")")
                    })
                    // Some existentials produced by the original tactic were
                    // not solved in the subgoals, turn them into subgoals
                    // now.
                    let shelved = remaining.filter(p => p.1).map(p => p.0)
                    let goals = remaining.filter(p => !p.1).map(p => p.0)
                    let shelved = shelved.concat(nestedshelf)
                    if !(shelved.is_empty() && goals.is_empty()) {
                      ctac_ppdebug(1, () => {
                        @lib.str("Adding shelved subgoals to the search: ") +
                        ctac_prlist_with_sep(
                          @lib.spc,
                          ev => ctac_pr_ev(sigma, ev),
                          goals,
                        ) +
                        @lib.str(" while shelving ") +
                        ctac_prlist_with_sep(
                          @lib.spc,
                          ev => ctac_pr_ev(sigma, ev),
                          shelved,
                        )
                      })
                    }
                    let rest = if goals.is_empty() {
                      @engine.tcl_unit(())
                    } else {
                      let make_unresolvables = @engine.tcl_bind(
                        @engine.tcl_evarmap(),
                        sigma => {
                          let sigma = @pretyping.make_unresolvables(
                            x => goals.contains(x),
                            sigma,
                          )
                          @engine.PvUnsafe::tcl_evars(sigma)
                        },
                      )
                      let goals = goals.map(@engine.with_empty_state)
                      @engine.tcl_bind(
                        @engine.with_shelf(
                          @engine.tcl_then(
                            make_unresolvables,
                            @engine.PvUnsafe::tcl_newgoals(goals),
                          ),
                        ),
                        s => {
                          let k0 = match k {
                            Some(k) => k
                            None => 0
                          }
                          result(s.0, i, Some(k0 + j))
                        },
                      )
                    }
                    @engine.tcl_then(@engine.shelve_goals(shelved), rest)
                  }

                  @engine.tcl_bind(@engine.with_shelf(res), r => {
                    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
                      finish(r.0, sigma)
                    })
                  })
                })
              }

              if path_matches_epsilon(derivs) {
                aux(e, tl)
              } else {
                let i = idx.val
                if hint_extern {
                  ctac_ppdebug(0, () => {
                    ctac_pr_depth(info.search_depth.prepend(i)) +
                    @lib.str(": running ") +
                    pp() +
                    @lib.str(" on") +
                    @lib.spc() +
                    ctac_pr_ev(sigma, gl.goal())
                  })
                }
                ortac(
                  @engine.tcl_bind(@engine.with_shelf(tac), s => {
                    idx.val = idx.val + 1
                    result(s.0, i, None)
                  }),
                  e1 => {
                    pr_error(e1)
                    aux(ctac_merge_exceptions(e, e1), tl)
                  },
                )
              }
            }
            Empty => {
              if foundone.val == false {
                ctac_ppdebug(0, () => {
                  ctac_pr_depth(info.search_depth) +
                  @lib.str(": no match for ") +
                  @printing.pr_econstr_env(gl.env(), sigma, concl) +
                  @lib.str(", ") +
                  @lib.int(poss.length()) +
                  @lib.str(" possibilities")
                })
              }
              match e {
                CtacReachedLimit => @engine.tcl_zero(CtacReachedLimit)
                CtacStuckGoal => @engine.tcl_zero(CtacStuckGoal)
                CtacNoApplicableHint =>
                  // If the constraint abides by the (non-trivial) modes but
                  // no solution could be found, we consider it a failed
                  // goal, and let proof search proceed on the rest of the
                  // constraints, thus giving a more precise error message.
                  if all_mode_match && info.search_best_effort {
                    @engine.tcl_zero(CtacNonStuckFailure)
                  } else {
                    @engine.tcl_zero(CtacNoApplicableHint)
                  }
                _ => @engine.tcl_zero(CtacNoApplicableHint)
              }
            }
          }
        }

        if backtrack {
          aux(CtacNoApplicableHint, poss)
        } else {
          @engine.tcl_once(aux(CtacNoApplicableHint, poss))
        }
      }
    }
  })
}

///|
/// [intro_tac info kont]
fn ctac_intro_tac(
  info : CtacAutoinfo,
  kont : (CtacAutoinfo) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let decl = match @engine.named_context(env) {
      Empty => abort("Assert_failure: Class_tactics.intro_tac")
      More(decl, ..) => decl
    }
    let ldb = ctac_make_resolve_hyp(
      env,
      sigma,
      info.search_hints.transparent_state(),
      info.search_only_classes,
      decl,
      info.search_hints,
    )
    let info1 = {
      ..info,
      search_hints: ldb,
      search_depth: info.search_depth.prepend(1).prepend(1),
    }
    kont(info1)
  })
}

///|
/// [intro info kont]
fn ctac_intro(
  info : CtacAutoinfo,
  kont : (CtacAutoinfo) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_then(intro(), ctac_intro_tac(info, kont))
}

///|
/// The recursive [search_tac hints limit depth info].
fn ctac_search_tac_rec(
  hints : @list.List[HintDb],
  limit : Int32,
  depth : Int32,
  info : CtacAutoinfo,
) -> @engine.Tactic[Unit] {
  let kont : (CtacAutoinfo) -> @engine.Tactic[Unit] raise = info => {
    @engine.tcl_bind(@engine.numgoals(), i => {
      ctac_ppdebug(1, () => {
        @lib.str("calling eauto recursively at depth ") +
        @lib.int(depth + 1) +
        @lib.str(" on ") +
        @lib.int(i) +
        @lib.str(" subgoals")
      })
      ctac_search_tac_rec(hints, limit, depth + 1, info)
    })
  }
  if depth == limit + 1 {
    @engine.tcl_zero(CtacReachedLimit)
  } else {
    @engine.tcl_or(ctac_hints_tac(hints, info, kont), e => {
      @engine.tcl_or(ctac_intro(info, kont), e1 => {
        @engine.tcl_zero(ctac_merge_exceptions(e, e1))
      })
    })
  }
}

///|
/// [search_tac mst only_classes best_effort dep hints depth]
fn ctac_search_tac(
  mst : (HintModes, @kernel.TransparentState),
  only_classes : Bool,
  best_effort : Bool,
  dep : Bool,
  hints : @list.List[HintDb],
  depth : Int32,
) -> @engine.Tactic[Unit] {
  fn tac(gls : @list.List[Int32], i : Int32) -> @engine.Tactic[Unit] {
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let i = i + 1
      let dep = dep || @engine.unifiable(sigma, gl.goal(), gls)
      let info = ctac_make_autogoal(
        env,
        sigma,
        mst,
        only_classes,
        dep,
        ctac_cut_of_hints(hints),
        best_effort,
        i,
      )
      ctac_search_tac_rec(hints, depth, 1, info)
    })
  }

  @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
    let gls = gls.map(@engine.drop_state)
    let j = gls.length()
    let l : Array[@engine.Tactic[Unit]] = []
    for i in 0..<j {
      l.push(tac(gls, i))
    }
    ctac_search_fixpoint(best_effort~, allow_out_of_order=true, @list.List(l))
  })
}

///|
/// [fix_iterative t]
fn ctac_fix_iterative(
  t : (Int32) -> @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  fn aux(depth : Int32) -> @engine.Tactic[Unit] {
    @engine.tcl_or(t(depth), e => {
      match e {
        CtacReachedLimit => aux(depth + 1)
        e => @engine.tcl_zero(e)
      }
    })
  }

  aux(1)
}

///|
/// [fix_iterative_limit limit t]
fn ctac_fix_iterative_limit(
  limit : Int32,
  t : (Int32) -> @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  fn aux(depth : Int32) -> @engine.Tactic[Unit] {
    if depth == limit + 1 {
      @engine.tcl_zero(CtacReachedLimit)
    } else {
      @engine.tcl_or(t(depth), e => {
        match e {
          CtacReachedLimit => aux(depth + 1)
          e => @engine.tcl_zero(e)
        }
      })
    }
  }

  aux(1)
}

///|
/// [eauto_tac_stuck mst ?unique ~only_classes ~best_effort ?strategy
/// ~depth ~dep hints]
fn ctac_eauto_tac_stuck(
  mst : (HintModes, @kernel.TransparentState),
  unique~ : Bool = false,
  only_classes~ : Bool,
  best_effort~ : Bool,
  strategy? : SearchStrategy,
  depth~ : Int32?,
  dep~ : Bool,
  hints : @list.List[HintDb],
) -> @engine.Tactic[Unit] {
  let tac = {
    let search = (d : Int32) => {
      ctac_search_tac(mst, only_classes, best_effort, dep, hints, d)
    }
    let dfs = match strategy {
      None => !ctac_get_typeclasses_iterative_deepening()
      Some(Dfs) => true
      Some(Bfs) => false
    }
    if dfs {
      let depth = match depth {
        None => -1
        Some(d) => d
      }
      search(depth)
    } else {
      match depth {
        None => ctac_fix_iterative(search)
        Some(l) => ctac_fix_iterative_limit(l, search)
      }
    }
  }
  let error : (Error) -> @engine.Tactic[Unit] raise = e => {
    match e {
      CtacReachedLimit => tcl_fail(@lib.str("Proof search reached its limit"))
      CtacNoApplicableHint =>
        tcl_fail(
          @lib.str("Proof search failed") +
          (if depth is None {
            @lib.mt()
          } else {
            @lib.str(" without reaching its limit")
          }),
        )
      @engine.MoreThanOneSuccess =>
        tcl_fail(
          @lib.str("Proof search failed: ") +
          @lib.str("more than one success found"),
        )
      e => @engine.tcl_zero(e)
    }
  }
  let tac = @engine.tcl_or(tac, error)
  let tac = if unique {
    @engine.tcl_exactly_once(@engine.MoreThanOneSuccess, tac)
  } else {
    tac
  }
  @engine.tcl_bind(@engine.with_shelf(@engine.numgoals()), r => {
    let (initshelf, i) = r
    ctac_ppdebug(1, () => {
      @lib.str("Starting resolution with ") +
      @lib.int(i) +
      @lib.str(" goal(s) under focus and ") +
      @lib.int(initshelf.length()) +
      @lib.str(" shelved goal(s)") +
      (if only_classes {
        @lib.str(" in only_classes mode")
      } else {
        @lib.str(" in regular mode")
      }) +
      (match depth {
        None => @lib.str(", unbounded")
        Some(i) => @lib.str(", with depth limit ") + @lib.int(i)
      })
    })
    @engine.tcl_then(tac, ctac_pr_goals(@lib.str("after eauto_tac_stuck: ")))
  })
}

///|
/// [Search.eauto_tac mst ?unique ~only_classes ~best_effort ?strategy ~depth
/// ~dep hints]:
/// - [mst]: the modes and transparent_state used when working with local
///   hypotheses;
/// - [unique]: should we force a unique solution;
/// - [only_classes]: should non-class goals be shelved and resolved at the
///   end;
/// - [best_effort]: if true, when considering a proof search problem where
///   some constraints obey mode declarations, we allow in some situations
///   to perform proof search on the rest of the goals and report these
///   remaining goals (if they remain unsolved) at the end;
/// - [strategy]: is a traversing-strategy specified?
/// - [depth]: bounded or unbounded search;
/// - [dep]: should the tactic be made backtracking on the initial goals,
///   whatever their internal dependencies are;
/// - [hints]: the list of hint databases to use.
/// Note: there might be stuck goals due to mode declarations remaining even
/// in case of success of the tactic.
pub fn TcSearch::eauto_tac(
  mst : (HintModes, @kernel.TransparentState),
  unique? : Bool,
  only_classes~ : Bool,
  best_effort~ : Bool,
  strategy? : SearchStrategy,
  depth~ : Int32?,
  dep~ : Bool,
  hints : @list.List[HintDb],
) -> @engine.Tactic[Unit] {
  ctac_eauto_tac_stuck(
    mst,
    unique?,
    only_classes~,
    best_effort~,
    strategy?,
    depth~,
    dep~,
    hints,
  )
}

///|
/// [preprocess_goals evm goals]
fn ctac_preprocess_goals(
  evm : @engine.EvarMap,
  goals : @sorted_set.SortedSet[Int32],
) -> (@engine.EvarMap, @list.List[Int32]) raise {
  let sorted_goals = if ctac_get_typeclasses_dependency_order() {
    ctac_top_sort(evm, goals)
  } else {
    @list.List(goals.to_array())
  }
  let evm = evm.set_typeclass_evars(@sorted_set.SortedSet::empty())
  let evm = evm.push_future_goals()
  (evm, sorted_goals)
}

///|
/// [run_on_goals env evm tac ~goals]
fn ctac_run_on_goals(
  env : @kernel.Env,
  evm : @engine.EvarMap,
  tac : @engine.Tactic[Unit],
  goals~ : @list.List[Int32],
) -> (Bool, @engine.EvarMap) raise {
  let goalsl = goals.map(@engine.with_empty_state)
  let tac = @engine.tcl_then(@engine.PvUnsafe::tcl_newgoals(goalsl), tac)
  let (_, pv) = @engine.proofview_init(evm, @list.List([]))
  // Instance may try to call this before a proof is set up! Thus,
  // give_me_the_proof will fail. Beware!
  let name = "instance"
  let poly = @engine.PolyFlags::default()
  let tac = if ctac_get_debug() > 1 {
    @engine.PvTrace::record_info_trace(tac)
  } else {
    tac
  }
  let (_, pv1, _, _, info) = @engine.apply(name~, poly~, env, tac, pv) catch {
    e =>
      match @lib.Loc::strip(e) {
        @engine.TacticFailure(_) => raise @library.NotFound
        _ => raise e
      }
  }
  ctac_ppdebug(1, () => {
    @lib.str("The tactic trace is: ") +
    @lib.hov(0, @engine.PvTrace::pr_info(env, evm, lvl=1, info))
  })
  let finished = @engine.finished(pv1)
  let evm1 = @engine.proofview_return(pv1)
  (finished, evm1)
}

///|
/// [post_process_goals ~goals ~nongoals ~sigma ~finished]
fn ctac_post_process_goals(
  goals~ : @sorted_set.SortedSet[Int32],
  nongoals~ : @sorted_set.SortedSet[Int32],
  sigma~ : @engine.EvarMap,
  finished~ : Bool,
) -> @engine.EvarMap raise {
  let (_, sigma) = sigma.pop_future_goals()
  let tc_evars = sigma.get_typeclass_evars()
  ctac_ppdebug(1, () => {
    @lib.str("Finished resolution with ") +
    @lib.str(if finished { "a complete" } else { "an incomplete" }) +
    @lib.str(" solution.") +
    @lib.fnl() +
    @lib.str("Old typeclass evars not concerned by this resolution = ") +
    @lib.hov(
      0,
      ctac_prlist_with_sep(
        @lib.spc,
        ev => ctac_pr_ev_with_id(sigma, ev),
        @list.List(tc_evars.to_array()),
      ),
    ) +
    @lib.fnl() +
    @lib.str("Shelf = ") +
    @lib.hov(
      0,
      ctac_prlist_with_sep(
        @lib.spc,
        ev => ctac_pr_ev_with_id(sigma, ev),
        @list.List(tc_evars.to_array()),
      ),
    )
  })
  let mut nongoals1 = tc_evars
  for ev in goals.union(nongoals) {
    match @engine.advance(sigma, ev) {
      Some(ev) => nongoals1 = nongoals1.insert(ev)
      None => ()
    }
  }
  let nongoals = nongoals1
  let sigma = sigma.set_typeclass_evars(nongoals)
  ctac_ppdebug(1, () => {
    @lib.str("New typeclass evars are: ") +
    @lib.hov(
      0,
      ctac_prlist_with_sep(
        @lib.spc,
        ev => ctac_pr_ev_with_id(sigma, ev),
        @list.List(nongoals.to_array()),
      ),
    )
  })
  sigma
}

///|
/// [Search.typeclasses_eauto env evd ~goals ?depth ~unique ~best_effort st
/// hints]: Typeclasses eauto is an eauto which tries to resolve only goals
/// of typeclass type, and assumes that the initially selected evars in evd
/// are independent of the rest of the evars.
fn ctac_search_typeclasses_eauto(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  goals~ : @list.List[Int32],
  depth? : Int32,
  unique~ : Bool,
  best_effort~ : Bool,
  st : (HintModes, @kernel.TransparentState),
  hints : @list.List[HintDb],
) -> (Bool, @engine.EvarMap) raise {
  let only_classes = true
  let dep = unique
  ctac_run_on_goals(
    env,
    evd,
    ctac_eauto_tac_stuck(
      st,
      unique~,
      only_classes~,
      best_effort~,
      depth~,
      dep~,
      hints,
    ),
    goals~,
  )
}

///|
/// [Search.typeclasses_resolve]
let ctac_typeclasses_resolve : Solver = {
  solver: (db, env, evd, depth, unique, best_effort, goals) => {
    let db = match db {
      None => searchtable_map(typeclasses_db)
      Some(db) => db
    }
    let st = db.transparent_state()
    let modes = db.modes()
    ctac_search_typeclasses_eauto(
      env,
      evd,
      goals~,
      depth?,
      best_effort~,
      unique~,
      (modes, st),
      @list.List::singleton(db),
    )
  },
}

///|
/// [typeclasses_eauto ?only_classes ?best_effort ?st ?strategy ~depth dbs]:
/// - [only_classes]: should non-class goals be shelved and resolved at the
///   end (default: false);
/// - [best_effort] (default: false): allow some unresolved goals to remain
///   in the result;
/// - [st] (default: full): the transparent_state used when working with
///   local hypotheses;
/// - [strategy] (default: governed by a global flag, which itself defaults
///   to depth-first search): is a traversing-strategy specified?
/// - [depth]: bounded or unbounded search;
/// - [dbs]: the list of hint databases to use.
pub fn typeclasses_eauto(
  only_classes~ : Bool = false,
  best_effort~ : Bool = false,
  st~ : @kernel.TransparentState = @kernel.transparent_state_full,
  strategy? : SearchStrategy,
  depth~ : Int32?,
  dbs : @list.List[String],
) -> @engine.Tactic[Unit] {
  // [searchtable_map] only raises [Not_found] (non-critical)
  let dbs = dbs.filter_map(db => {
    Some(searchtable_map(db)) catch {
      @library.NotFound => None
    }
  })
  let st = match dbs {
    More(x, ..) => x.transparent_state()
    _ => st
  }
  let modes = dbs.map(db => db.modes())
  let modes = modes.fold(init=HintModes::empty(), HintModes::union)
  let depth = match depth {
    None => ctac_get_typeclasses_depth()
    Some(l) => Some(l)
  }
  @engine.tcl_ignore(
    TcSearch::eauto_tac(
      (modes, st),
      only_classes~,
      strategy?,
      best_effort~,
      depth~,
      dep=true,
      dbs,
    ),
  )
  // Stuck goals can remain here, we could shelve them, but this way the
  // user can use `solve [typeclasses eauto]` to check there are no stuck
  // goals remaining, or use [typeclasses eauto; shelve] himself.
}
