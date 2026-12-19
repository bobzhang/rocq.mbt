// Port of tactics/tactics.ml, fourth part (lines 2201-2905 of the OCaml
// file): decomposing introductions (intro patterns), forward reasoning
// ([apply ... in ... as], [assert], [pose], [set], [remember]) and
// [specialize].
//
// Deviations:
// * The hooks [Tactics.general_rewrite_clause] and [Tactics.subst_one]
//   (set by Equality upstream) are direct calls to Equality's
//   [general_rewrite_clause] and [subst_one] (same package).
//   [intro_decomp_eq_function] stays a settable ref
//   ([declare_intro_decomp_eq], set by Equality's [fn init]); its default
//   raises [Failure "Not implemented"] as OCaml's [failwith].
// * [prepare_intros_opt] cannot fail except on the [assert false] of an
//   [IntroForthcoming] pattern: it is non-raising and aborts there.
// * [List.sep_last []] in [general_apply_in] raises [Failure "sep_last"]
//   (a catchable failure, as in OCaml).
// * The [Specialize] module is private ([tac2_specialize_*], hole record
//   [Tac2Hole]); [List.nth] failures in [evar_of_binder] are explicit
//   index checks.
// * [Vars.esubst Vars.lift_substituend] is [@kernel.esubst_constr] on a
//   [@kernel.Subs[Constr]].
// * Identifier sets are [@sorted_set.SortedSet[String]] (MoonBit's string
//   order); none of the uses here depends on the iteration order.

// Decomposing introductions ---------------------------------------------

///|
/// Continuation of the intro-pattern machinery: [tac thin bound patl].
type Tac2IpatCont = (
  @list.List[@lib.CAst[String]],
  Int32?,
  @proofs.IntroPatterns,
) -> @engine.Tactic[Unit] raise

///|
type Tac2IdTac = (String) -> @engine.Tactic[Unit] raise

///|
/// The function decomposing an equality hypothesis for the injection intro
/// pattern [[= ...]]: [f tac (eq, congr, t, (ty, lhs, rhs)) (c, t)] (set
/// by Equality with [declare_intro_decomp_eq]).
let tac2_intro_decomp_eq_function : Ref[
  (
    (Int32) -> @engine.Tactic[Unit] raise,
    (
      @kernel.Constr,
      @kernel.GlobRef,
      @kernel.Constr,
      (@kernel.Constr, @kernel.Constr, @kernel.Constr),
    ),
    (@kernel.Constr, @kernel.Constr),
  ) -> @engine.Tactic[Unit] raise,
] = Ref((_, _, _) => fail("Not implemented"))

///|
/// [declare_intro_decomp_eq f] installs the function used by the injection
/// intro pattern (Equality does it at initialisation).
pub fn declare_intro_decomp_eq(
  f : (
    (Int32) -> @engine.Tactic[Unit] raise,
    (
      @kernel.Constr,
      @kernel.GlobRef,
      @kernel.Constr,
      (@kernel.Constr, @kernel.Constr, @kernel.Constr),
    ),
    (@kernel.Constr, @kernel.Constr),
  ) -> @engine.Tactic[Unit] raise,
) -> Unit {
  tac2_intro_decomp_eq_function.val = f
}

///|
fn tac2_my_find_eq_data_decompose(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (
  @library.RocqEqData,
  @kernel.Instance,
  (@kernel.Constr, @kernel.Constr, @kernel.Constr),
)? raise {
  Some(find_eq_data_decompose(env, sigma, t)) catch {
    @pretyping.PatternMatchingFailure => None
    e => raise e
  }
}

///|
fn tac2_intro_decomp_eq(
  loc? : @lib.Loc,
  l : @proofs.IntroPatterns,
  thin : @list.List[@lib.CAst[String]],
  tac : Tac2IpatCont,
  id : String,
) -> @engine.Tactic[Unit] {
  ignore(loc)
  @engine.Goal::enter(gl => {
    let c = @engine.mk_var(id)
    let env = gl.env()
    let sigma = gl.sigma()
    let t = @pretyping.judge_of_variable(env, id).uj_type
    let (_, t) = @pretyping.reduce_to_atomic_ind(env, sigma, t)
    match tac2_my_find_eq_data_decompose(env, sigma, t) {
      Some((eq, u, eq_args)) => {
        let ind = match eq.eq {
          IndRef(ind) => ind
          _ => abort("Globnames.destIndRef")
        }
        (tac2_intro_decomp_eq_function.val)(
          n => tac(thin.prepend(@lib.CAst::make(id)), Some(n), l),
          (@engine.mk_ind_u(ind, u), eq.congr, t, eq_args),
          (c, t),
        )
      }
      None => tcl_zeromsg(@lib.str("Not a primitive equality here."))
    }
  })
}

///|
fn tac2_intro_or_and_pattern(
  loc? : @lib.Loc,
  with_evars : Bool,
  ll : @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr],
  thin : @list.List[@lib.CAst[String]],
  tac : Tac2IpatCont,
  id : String,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let c = @engine.mk_var(id)
    let env = gl.env()
    let sigma = gl.sigma()
    let t = @pretyping.judge_of_variable(env, id).uj_type
    let ind = @pretyping.eval_to_quantified_ind(env, sigma, t)
    let branchsigns = compute_constructor_signatures(env, rec_flag=false, ind)
    let nv_with_let = branchsigns.map(l => l.length())
    let ll = fix_empty_or_and_pattern(branchsigns.length(), ll)
    let ll = get_and_check_or_and_pattern(loc?, ll, branchsigns)
    let case_ = if with_evars { tac_simplest_ecase } else { simplest_case }
    if nv_with_let.length() != ll.length() {
      abort("Invalid_argument: Array.map2")
    }
    let tacs = []
    for i in 0..<nv_with_let.length() {
      tacs.push(tac(thin, Some(nv_with_let[i]), ll[i]))
    }
    tcl_thenlastn(tcl_then(case_(c), clear(@list.List([id]))), tacs)
  })
}

///|
fn tac2_rewrite_hyp_then(
  with_evars : Bool,
  thin : @list.List[@lib.CAst[String]],
  l2r : Bool,
  id : String,
  tac : (@list.List[@lib.CAst[String]]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  let rew_on = (l2r : Bool, cl : @pretyping.Clause) => {
    general_rewrite_clause(
      l2r,
      with_evars,
      (@engine.mk_var(id), NoBindings),
      cl,
    )
  }
  let subst_on = (l2r : Bool, x : String, rhs : @kernel.Constr) => {
    subst_one(true, x, (id, rhs, l2r))
  }
  let clear_var_and_eq = (id2 : String) => clear(@list.List([id2, id]))
  let early_clear = (id2 : String, thin : @list.List[@lib.CAst[String]]) => {
    thin.filter(lid => lid.v != id2)
  }
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let t = @pretyping.judge_of_variable(env, id).uj_type
    let t = @pretyping.whd_all(env, sigma, t)
    let (eqtac, thin) = match match_with_equality_type(env, sigma, t) {
      Some((_, More(_, tail=More(lhs, tail=More(rhs, tail=Empty))))) =>
        if l2r &&
          @engine.is_var(sigma, lhs) &&
          !@engine.occur_var(env, sigma, @engine.dest_var(sigma, lhs), rhs) {
          let id2 = @engine.dest_var(sigma, lhs)
          (subst_on(l2r, id2, rhs), early_clear(id2, thin))
        } else if !l2r &&
          @engine.is_var(sigma, rhs) &&
          !@engine.occur_var(env, sigma, @engine.dest_var(sigma, rhs), lhs) {
          let id2 = @engine.dest_var(sigma, rhs)
          (subst_on(l2r, id2, lhs), early_clear(id2, thin))
        } else {
          (
            tcl_then(
              rew_on(l2r, @pretyping.on_concl()),
              clear(@list.List([id])),
            ),
            thin,
          )
        }
      Some((_, More(c, tail=Empty))) => {
        let l2r = !l2r // equality of the form eq_true
        if @engine.is_var(sigma, c) {
          let id2 = @engine.dest_var(sigma, c)
          (
            tcl_then(
              rew_on(l2r, @pretyping.all_hyps_and_concl()),
              clear_var_and_eq(id2),
            ),
            early_clear(id2, thin),
          )
        } else {
          (
            tcl_then(
              rew_on(l2r, @pretyping.on_concl()),
              clear(@list.List([id])),
            ),
            thin,
          )
        }
      }
      _ =>
        (
          tcl_then(rew_on(l2r, @pretyping.on_concl()), clear(@list.List([id]))),
          thin,
        )
    }
    // Skip the side conditions of the rewriting step
    tcl_thenfirst(eqtac, tac(thin))
  })
}

///|
fn[C] tac2_collect_intro_names(
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
) -> (@sorted_set.SortedSet[String], @sorted_set.SortedSet[String]) {
  match l {
    More({ v: IntroForthcoming(_), .. }, tail=l) => tac2_collect_intro_names(l)
    More({ v: IntroNaming(IntroIdentifier(id)), .. }, tail=l) => {
      let (ids1, ids2) = tac2_collect_intro_names(l)
      (ids1.insert(id), ids2)
    }
    More({ v: IntroAction(IntroOrAndPattern(l)), .. }, tail=l2) => {
      let ll = match l {
        IntroAndPattern(l) => @list.List([l])
        IntroOrPattern(ll) => ll
      }
      ll.fold(
        init=(@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty()),
        (acc, l) => {
          let (ids1b, ids2b) = acc
          let (ids1, ids2) = tac2_collect_intro_names(l.concat(l2))
          (ids1.union(ids1b), ids2.union(ids2b))
        },
      )
    }
    More({ v: IntroAction(IntroInjection(l)), .. }, tail=l2) =>
      tac2_collect_intro_names(l.concat(l2))
    More({ v: IntroAction(IntroApplyOn(_, pat)), .. }, tail=l2) =>
      tac2_collect_intro_names(l2.prepend(pat))
    More({ v: IntroNaming(IntroFresh(id)), .. }, tail=l) => {
      let (ids1, ids2) = tac2_collect_intro_names(l)
      (ids1, ids2.insert(id))
    }
    More(
      {
        v: IntroNaming(IntroAnonymous)
        | IntroAction(IntroWildcard | IntroRewrite(_)),
        ..
      },
      tail=l,
    ) => tac2_collect_intro_names(l)
    Empty => (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty())
  }
}

///|
fn[C] tac2_explicit_intro_names(
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
) -> @sorted_set.SortedSet[String] {
  tac2_collect_intro_names(l).0
}

///|
fn[C] tac2_explicit_all_intro_names(
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
) -> @sorted_set.SortedSet[String] {
  let (ids1, ids2) = tac2_collect_intro_names(l)
  ids1.union(ids2)
}

///|
fn[C] tac2_check_name_unicity(
  env : @kernel.Env,
  ok : @list.List[String],
  seen : @list.List[String],
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
) -> Unit raise {
  match l {
    More({ v: IntroForthcoming(_), .. }, tail=l) =>
      tac2_check_name_unicity(env, ok, seen, l)
    More({ loc, v: IntroNaming(IntroIdentifier(id)), }, tail=l) => {
      let found = if ok.contains(id) {
        false
      } else {
        env.lookup_named(id) is Some(_)
      }
      if found {
        already_used(loc?, id)
      } else if seen.contains(id) {
        used_twice(loc?, id)
      } else {
        tac2_check_name_unicity(env, ok, seen.prepend(id), l)
      }
    }
    More({ v: IntroAction(IntroOrAndPattern(l)), .. }, tail=l2) => {
      let ll = match l {
        IntroAndPattern(l) => @list.List([l])
        IntroOrPattern(ll) => ll
      }
      for l in ll {
        tac2_check_name_unicity(env, ok, seen, l.concat(l2))
      }
    }
    More({ v: IntroAction(IntroInjection(l)), .. }, tail=l2) =>
      tac2_check_name_unicity(env, ok, seen, l.concat(l2))
    More({ v: IntroAction(IntroApplyOn(_, pat)), .. }, tail=l2) =>
      tac2_check_name_unicity(env, ok, seen, l2.prepend(pat))
    More(
      {
        v: IntroNaming(IntroAnonymous | IntroFresh(_))
        | IntroAction(IntroWildcard | IntroRewrite(_)),
        ..
      },
      tail=l,
    ) => tac2_check_name_unicity(env, ok, seen, l)
    Empty => ()
  }
}

///|
fn[C] tac2_make_naming(
  loc? : @lib.Loc,
  avoid : @sorted_set.SortedSet[String],
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
  pat : @engine.IntroPatternNamingExpr,
) -> TacNameFlag {
  match pat {
    IntroIdentifier(id) => NamingMustBe(@lib.CAst::make(id, loc?))
    IntroAnonymous => NamingAvoid(avoid.union(tac2_explicit_intro_names(l)))
    IntroFresh(id) =>
      NamingBasedOn(id, avoid.union(tac2_explicit_intro_names(l)))
  }
}

///|
fn[C] tac2_make_naming_action(
  avoid : @sorted_set.SortedSet[String],
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
  pat : @proofs.IntroPatternActionExpr[C],
) -> TacNameFlag {
  match pat {
    // In theory, we could use a tmp id like "wild_id" for all actions
    // but we prefer to avoid it to avoid this kind of "ugly" names
    IntroWildcard =>
      NamingBasedOn("_H", avoid.union(tac2_explicit_all_intro_names(l)))
    IntroApplyOn(_, { v: pat, loc, }) =>
      tac2_make_naming_pattern(loc?, avoid, l, pat)
    IntroOrAndPattern(_) | IntroInjection(_) | IntroRewrite(_) =>
      NamingAvoid(
        avoid.union(
          tac2_explicit_intro_names(
            l.prepend(@lib.CAst::make(IntroAction(pat))),
          ),
        ),
      )
  }
}

///|
fn[C] tac2_make_naming_pattern(
  loc? : @lib.Loc,
  avoid : @sorted_set.SortedSet[String],
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
  pat : @proofs.IntroPatternExpr[C],
) -> TacNameFlag {
  match pat {
    IntroNaming(pat) => tac2_make_naming(loc?, avoid, l, pat)
    IntroAction(pat) => tac2_make_naming_action(avoid, l, pat)
    IntroForthcoming(_) =>
      NamingAvoid(avoid.union(tac2_explicit_intro_names(l)))
  }
}

///|
fn tac2_prepare_naming(
  loc? : @lib.Loc,
  pat : @engine.IntroPatternNamingExpr,
) -> TacNameFlag {
  tac2_make_naming(
    loc?,
    @sorted_set.SortedSet::empty(),
    (@list.List([]) : @proofs.IntroPatterns),
    pat,
  )
}

///|
fn tac2_fit_bound(n : Int32, bound : Int32?) -> Bool {
  match bound {
    None => true
    Some(n2) => n == n2
  }
}

///|
fn tac2_exceed_bound(n : Int32, bound : Int32?) -> Bool {
  match bound {
    None => false
    Some(n2) => n >= n2
  }
}

// We delay thinning until the completion of the whole intros tactic to
// ensure that dependent hypotheses are cleared in the right dependency
// order (see BZ#1000); we use fresh names, not used in the tactic, for the
// hyps to clear.
//
// In [intro_patterns_core b avoid ids thin destopt bound n tac patl]:
// - [avoid]: names to avoid when creating an internal name
// - [ids]: collect introduced names for possible use by the [tac]
//   continuation
// - [thin]: collect names to erase at the end
// - [destopt]: position in the context where to introduce the hypotheses
// - [bound]: number of pending intros to do in the current or-and pattern
// - [n]: number of introduction done in the current or-and pattern
// - [tac]: continuation tactic
// - [patl]: introduction patterns to interpret

///|
fn tac2_intro_patterns_core(
  with_evars : Bool,
  avoid : @sorted_set.SortedSet[String],
  ids : @list.List[String],
  thin : @list.List[@lib.CAst[String]],
  destopt : @proofs.MoveLocation[String],
  bound : Int32?,
  n : Int32,
  tac : (@list.List[String], @list.List[@lib.CAst[String]]) -> @engine.Tactic[
    Unit,
  ] raise,
  patl : @proofs.IntroPatterns,
) -> @engine.Tactic[Unit] raise {
  match patl {
    Empty if tac2_fit_bound(n, bound) => tac(ids, thin)
    Empty =>
      // Behave as IntroAnonymous
      tac2_intro_patterns_core(
        with_evars,
        avoid,
        ids,
        thin,
        destopt,
        bound,
        n,
        tac,
        @list.List([@lib.CAst::make(IntroNaming(IntroAnonymous))]),
      )
    More({ loc, v: pat, }, tail=l) => {
      if tac2_exceed_bound(n, bound) {
        unexpected_extra_pattern(loc?, bound, pat)
      }
      match pat {
        IntroForthcoming(onlydeps) => {
          let naming = avoid.union(tac2_explicit_intro_names(l))
          tac_intro_forthcoming_then_gen(
            naming,
            destopt,
            dep=onlydeps,
            bound,
            n,
            ids => {
              tac2_intro_patterns_core(
                with_evars,
                avoid,
                ids,
                thin,
                destopt,
                bound,
                n + ids.length(),
                tac,
                l,
              )
            },
          )
        }
        IntroAction(pat) => {
          let naming = tac2_make_naming_action(avoid, l, pat)
          tac_intro_then_gen(naming, destopt, force=true, dep=false, id => {
            tac2_intro_pattern_action(
              loc?,
              with_evars,
              pat,
              thin,
              destopt,
              (thin, bound2, patl) => {
                tac2_intro_patterns_core(
                  with_evars,
                  avoid,
                  ids,
                  thin,
                  destopt,
                  bound2,
                  0,
                  (ids, thin) => {
                    tac2_intro_patterns_core(
                      with_evars,
                      avoid,
                      ids,
                      thin,
                      destopt,
                      bound,
                      n + 1,
                      tac,
                      l,
                    )
                  },
                  patl,
                )
              },
              id,
            )
          })
        }
        IntroNaming(pat) => {
          let naming = tac2_make_naming(avoid, l, pat)
          tac_intro_then_gen(naming, destopt, force=true, dep=false, id => {
            tac2_intro_patterns_core(
              with_evars,
              avoid,
              ids.prepend(id),
              thin,
              destopt,
              bound,
              n + 1,
              tac,
              l,
            )
          })
        }
      }
    }
  }
}

///|
fn tac2_intro_pattern_action(
  loc? : @lib.Loc,
  with_evars : Bool,
  pat : @proofs.IntroPatternActionExpr[@proofs.DelayedOpenConstr],
  thin : @list.List[@lib.CAst[String]],
  destopt : @proofs.MoveLocation[String],
  tac : Tac2IpatCont,
  id : String,
) -> @engine.Tactic[Unit] raise {
  match pat {
    IntroWildcard =>
      tac(thin.prepend(@lib.CAst::make(id, loc?)), None, @list.List([]))
    IntroOrAndPattern(ll) =>
      tac2_intro_or_and_pattern(loc?, with_evars, ll, thin, tac, id)
    IntroInjection(l2) => tac2_intro_decomp_eq(loc?, l2, thin, tac, id)
    IntroRewrite(l2r) =>
      tac2_rewrite_hyp_then(with_evars, thin, l2r, id, thin => {
        tac(thin, None, @list.List([]))
      })
    IntroApplyOn({ loc: loc2, v: f, }, { loc, v: pat, }) => {
      let naming = NamingMustBe(@lib.CAst::make(id, loc?))
      let tac_ipat = tac2_prepare_action(loc?, with_evars, destopt, pat)
      let f = @engine.tcl_bind(tactic_of_delayed(f), c => {
        @engine.tcl_unit((c, @proofs.Bindings::NoBindings))
      })
      tac2_apply_in_delayed_once(
        true,
        true,
        with_evars,
        naming,
        id,
        (None, @lib.CAst::make(f, loc?=loc2)),
        id => {
          // OCaml evaluates the list [tac_ipat id; tac thin None []] right
          // to left
          let t2 = tac(thin, None, @list.List([]))
          let t1 = tac_ipat(id)
          tcl_thenlist(@list.List([t1, t2]))
        },
      )
    }
  }
}

///|
fn tac2_prepare_action(
  loc? : @lib.Loc,
  with_evars : Bool,
  destopt : @proofs.MoveLocation[String],
  pat : @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
) -> Tac2IdTac raise {
  match pat {
    IntroNaming(_) => _ => @engine.tcl_unit(())
    IntroAction(ipat) => {
      let tac : Tac2IpatCont = (thin, bound, patl) => {
        tac2_intro_patterns_core(
          with_evars,
          @sorted_set.SortedSet::empty(),
          @list.List([]),
          thin,
          destopt,
          bound,
          0,
          (_, l) => tac2_clear_wildcards(l),
          patl,
        )
      }
      id => {
        tac2_intro_pattern_action(
          loc?,
          with_evars,
          ipat,
          @list.List([]),
          destopt,
          tac,
          id,
        )
      }
    }
    IntroForthcoming(_) => one_intro_pattern_expected(loc?)
  }
}

///|
fn tac2_intro_patterns_head_core(
  with_evars : Bool,
  destopt : @proofs.MoveLocation[String],
  bound : Int32?,
  pat : @proofs.IntroPatterns,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    tac2_check_name_unicity(env, @list.List([]), @list.List([]), pat)
    tac2_intro_patterns_core(
      with_evars,
      @sorted_set.SortedSet::empty(),
      @list.List([]),
      @list.List([]),
      destopt,
      bound,
      0,
      (_, l) => tac2_clear_wildcards(l),
      pat,
    )
  })
}

///|
/// [intro_patterns_bound_to with_evars n destopt patt]
pub fn intro_patterns_bound_to(
  with_evars : Bool,
  n : Int32,
  destopt : @proofs.MoveLocation[String],
  pat : @proofs.IntroPatterns,
) -> @engine.Tactic[Unit] {
  tac2_intro_patterns_head_core(with_evars, destopt, Some(n), pat)
}

///|
/// Variant of [intro_patterns] which moves introduced variables to location
/// [destopt].
pub fn intro_patterns_to(
  with_evars : Bool,
  destopt : @proofs.MoveLocation[String],
  pat : @proofs.IntroPatterns,
) -> @engine.Tactic[Unit] {
  tac2_intro_patterns_head_core(with_evars, destopt, None, pat)
}

///|
/// Variant of [intro_patterns_to] which introduces a single variable.
pub fn intro_pattern_to(
  with_evars : Bool,
  destopt : @proofs.MoveLocation[String],
  pat : @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
) -> @engine.Tactic[Unit] {
  intro_patterns_to(with_evars, destopt, @list.List([@lib.CAst::make(pat)]))
}

///|
/// [intro_patterns with_evars patt] introduces variables and processes them
/// according to the introduction patterns [patt].
pub fn intro_patterns(
  with_evars : Bool,
  pat : @proofs.IntroPatterns,
) -> @engine.Tactic[Unit] {
  intro_patterns_to(with_evars, MoveLast, pat)
}

///|
/// [intros_patterns with_evars patt] implements the user-level "intros"
/// tactic.
pub fn intros_patterns(
  with_evars : Bool,
  l : @proofs.IntroPatterns,
) -> @engine.Tactic[Unit] {
  match l {
    Empty => intros()
    l => intro_patterns_to(with_evars, MoveLast, l)
  }
}

// Forward reasoning ---------------------------------------------------------

///|
fn tac2_prepare_intros_opt(
  with_evars : Bool,
  dft : @engine.IntroPatternNamingExpr,
  destopt : @proofs.MoveLocation[String],
  ipat : @proofs.IntroPattern?,
) -> (TacNameFlag, (String) -> @engine.Tactic[Unit] raise) {
  let (naming, loc, ipat) : (
    TacNameFlag,
    @lib.Loc?,
    @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
  ) = match ipat {
    None => {
      let pat : @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr] = IntroNaming(
        dft,
      )
      (
        tac2_make_naming_pattern(
          @sorted_set.SortedSet::empty(),
          (@list.List([]) : @proofs.IntroPatterns),
          pat,
        ),
        None,
        pat,
      )
    }
    Some({ loc, v: IntroNaming(pat) as ipat, }) =>
      // "apply ... in H as id" needs to use id and H is kept iff id<>H
      (tac2_prepare_naming(loc?, pat), loc, ipat)
    Some({ loc, v: IntroAction(pat) as ipat, }) =>
      // "apply ... in H as pat" reuses H so that old H is always cleared
      (
        match dft {
          IntroIdentifier(_) => tac2_prepare_naming(loc?, dft)
          _ =>
            tac2_make_naming_action(
              @sorted_set.SortedSet::empty(),
              (@list.List([]) : @proofs.IntroPatterns),
              pat,
            )
        },
        loc,
        ipat,
      )
    Some({ v: IntroForthcoming(_), .. }) =>
      abort("assert false: prepare_intros_opt")
  }
  let tac = tac2_prepare_action(loc?, with_evars, destopt, ipat) catch {
    _ => abort("assert false: prepare_intros_opt")
  }
  (naming, tac)
}

///|
fn tac2_ipat_of_name(na : @kernel.Name) -> @proofs.IntroPattern? {
  match na {
    Anonymous => None
    Name(id) => Some(@lib.CAst::make(IntroNaming(IntroIdentifier(id))))
  }
}

///|
fn tac2_head_ident(sigma : @engine.EvarMap, c : @kernel.Constr) -> String? {
  let c = @engine.decompose_app_e(
      sigma,
      @engine.decompose_lambda_decls(sigma, c).1,
    ).0
  if @engine.is_var(sigma, c) {
    tac2_dest_var_opt(sigma, c)
  } else {
    None
  }
}

///|
fn tac2_general_apply_in(
  respect_opaque~ : Bool = false,
  with_delta : Bool,
  with_destruct : Bool,
  with_evars : Bool,
  id : String,
  lemmas : @list.List[
    (
      Bool?,
      @lib.CAst[
        @engine.Tactic[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
      ],
    ),
  ],
  ipat : @proofs.IntroPattern?,
  then_tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let destopt : @proofs.MoveLocation[String] = if with_evars {
      MoveLast // evars would depend on the whole context
    } else {
      let env = gl.env()
      let sigma = gl.sigma()
      tac_get_previous_hyp_position(env, sigma, id, gl.hyps())
    }
    let (naming, ipat_tac) = tac2_prepare_intros_opt(
      with_evars,
      IntroIdentifier(id),
      destopt,
      ipat,
    )
    let arr = lemmas.to_array()
    guard arr.length() > 0 else { fail("sep_last") }
    let last = arr[arr.length() - 1]
    // We chain apply_in_once, ending with an intro pattern
    let mut k : (String) -> @engine.Tactic[Unit] raise = id => {
      tac2_apply_in_delayed_once(
        respect_opaque~,
        with_delta,
        with_destruct,
        with_evars,
        naming,
        id,
        last,
        id => tcl_then(ipat_tac(id), then_tac),
      )
    }
    for i = arr.length() - 2; i >= 0; i = i - 1 {
      let lem = arr[i]
      let k0 = k
      k = id2 => {
        tac2_apply_in_delayed_once(
          respect_opaque~,
          with_delta,
          with_destruct,
          with_evars,
          NamingMustBe(@lib.CAst::make(id)),
          id2,
          lem,
          k0,
        )
      }
    }
    k(id)
  })
}

///|
/// Variant of [apply_with_bindings_gen] which works on a hypothesis instead
/// of the goal.
pub fn apply_in(
  simple : Bool,
  with_evars : Bool,
  id : String,
  lemmas : @list.List[
    (Bool?, @lib.CAst[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]),
  ],
  ipat : @proofs.IntroPattern?,
) -> @engine.Tactic[Unit] {
  let lemmas = lemmas.map(kl => {
    let (k, { loc, v: l, }) = kl
    (k, @lib.CAst::make(@engine.tcl_unit(l), loc?))
  })
  tac2_general_apply_in(
    simple,
    simple,
    with_evars,
    id,
    lemmas,
    ipat,
    tcl_idtac(),
  )
}

///|
/// Variant of [apply_in] in which the terms are produced by tactics.
pub fn apply_delayed_in(
  simple : Bool,
  with_evars : Bool,
  id : String,
  lemmas : @list.List[
    (
      Bool?,
      @lib.CAst[
        @engine.Tactic[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
      ],
    ),
  ],
  ipat : @proofs.IntroPattern?,
  then_tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  tac2_general_apply_in(
    respect_opaque=true,
    simple,
    simple,
    with_evars,
    id,
    lemmas,
    ipat,
    then_tac,
  )
}

// Tactics abstracting terms -------------------------------------------------

///|
fn tac2_decode_hyp(h : String?) -> @proofs.MoveLocation[String] {
  match h {
    None => MoveLast
    Some(id) => MoveAfter(id)
  }
}

///|
/// [letin_tac_gen with_eq (id,depdecls,lastlhyp,ccl,c) ty] transforms
/// [...x1:T1(c),...,x2:T2(c),... |- G(c)] into
/// [...x:T;Heqx:(x=c);x1:T1(x),...,x2:T2(x),... |- G(x)] if [with_eq] is
/// given or [...x:=c:T;x1:T1(x),...,x2:T2(x),... |- G(x)] otherwise.
fn tac2_letin_tac_gen(
  with_eq : (Bool, @proofs.IntroPatternNaming)?,
  abs : (
    String,
    @list.List[@kernel.NamedDecl],
    String?,
    @kernel.Constr,
    @kernel.Constr,
  ),
  ty : @kernel.Constr?,
) -> @engine.Tactic[Unit] {
  let (id, depdecls, lastlhyp, ccl, c) = abs
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let (sigma, t) = match ty {
      Some(t) => (sigma, t)
      None => {
        let t = tac_typ_of(env, sigma, c)
        @pretyping.refresh_universes(onlyalg=true, Some(false), env, sigma, t)
      }
    }
    let rel = @pretyping.relevance_of_term(env, sigma, c)
    let (sigma, (newcl, eq_tac)) = match with_eq {
      Some((lr, { loc, v: ido, })) => {
        let heq = match ido {
          IntroAnonymous =>
            tac_new_fresh_id(
              @sorted_set.SortedSet::singleton(id),
              @engine.add_prefix("Heq", id),
              gl,
            )
          IntroFresh(heq_base) =>
            tac_new_fresh_id(@sorted_set.SortedSet::singleton(id), heq_base, gl)
          IntroIdentifier(id) => id
        }
        let eqdata = @library.build_rocq_eq_data()
        let args = if lr {
          @list.List([@engine.mk_var(id), c])
        } else {
          @list.List([c, @engine.mk_var(id)])
        }
        let (sigma, eq) = sigma.fresh_global(env, eqdata.eq)
        let refl = @engine.mk_ref_e(eqdata.refl, @engine.dest_ref(sigma, eq).1)
        let (sigma, eq) = @pretyping.checked_applist(
          env,
          sigma,
          eq,
          @list.List([t]),
        )
        let eq = @engine.applist(eq, args)
        let refl = @engine.applist(refl, @list.List([t, @engine.mk_var(id)]))
        let r = @pretyping.relevance_of_term(env, sigma, refl)
        let term = @engine.mk_named_letin(
          sigma,
          id,
          rel,
          c,
          t,
          @engine.mk_letin({ name: Name(heq), relevance: r, }, refl, eq, ccl),
        )
        let ans = (
          term,
          tcl_thenlist(
            @list.List([
              tac_intro_gen(
                NamingMustBe(@lib.CAst::make(heq, loc?)),
                tac2_decode_hyp(lastlhyp),
                force=true,
                dep=false,
              ),
              clear_body(@list.List([heq, id])),
            ]),
          ),
        )
        (sigma, ans)
      }
      None =>
        (
          sigma,
          (
            @engine.mk_named_letin(sigma, id, rel, c, t, ccl),
            @engine.tcl_unit(()),
          ),
        )
    }
    tcl_thenlist(
      @list.List([
        @engine.PvUnsafe::tcl_evars(sigma),
        convert_concl(cast=false, check=false, newcl, DEFAULTcast),
        tac_intro_gen(
          NamingMustBe(@lib.CAst::make(id)),
          tac2_decode_hyp(lastlhyp),
          force=true,
          dep=false,
        ),
        tcl_map(d => convert_hyp(check=false, reorder=false, d), depdecls),
        eq_tac,
      ]),
    )
  })
}

///|
/// [pose_tac x t] adds a new hypothesis [x := t]. If [x] is [Anonymous] a
/// fresh name is automatically generated. Fails if there is already a
/// hypothesis named [x].
pub fn pose_tac(na : @kernel.Name, c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let hyps = env.named_context_val()
    let concl = gl.concl()
    let relevance = gl.relevance()
    let t = tac_typ_of(env, sigma, c)
    let rel = @pretyping.relevance_of_term(env, sigma, c)
    let (sigma, t) = @pretyping.refresh_universes(
      onlyalg=true,
      Some(false),
      env,
      sigma,
      t,
    )
    let id = match na {
      Name(id) => {
        if @engine.mem_named_context_val(id, hyps) {
          intro_already_declared(id)
        }
        id
      }
      Anonymous => {
        let id = @engine.id_of_name_using_hdchar(env, sigma, t, Anonymous)
        @engine.next_ident_away_in_goal(@library.Global::env(), id, hyps.ids())
      }
    }
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @proofs.refine(typecheck=false, sigma => {
        let nhyps = hyps.push(ProofVar, NLocalDef(id, rel, c, t))
        let (sigma, ev) = @engine.new_pure_evar(relevance~, nhyps, sigma, concl)
        let inst = @engine.identity_subst_val(hyps)
        let body = @engine.mk_evar(
          (ev, @clib.SList::cons(@engine.mk_rel(1), inst)),
        )
        (
          sigma,
          @engine.mk_letin({ name: Name(id), relevance: rel, }, c, t, body),
        )
      }),
    )
  })
}

///|
/// [letin_tac with_eq id c ty occs]
pub fn letin_tac(
  with_eq : (Bool, @proofs.IntroPatternNaming)?,
  id : @kernel.Name,
  c : @kernel.Constr,
  ty : @kernel.Constr?,
  occs : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let ccl = gl.concl()
    let abs = @pretyping.AbstractionRequest::AbstractExact(
      id, c, ty, occs, true,
    )
    let (id, _, depdecls, lastlhyp, ccl, res) = @pretyping.make_abstraction(
      env, sigma, ccl, abs,
    )
    // We keep the original term to match but record the potential
    // side-effects of unifying universes.
    let (sigma, c) = match res {
      None => (sigma, c)
      Some((sigma, _)) => (sigma, c)
    }
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      tac2_letin_tac_gen(with_eq, (id, depdecls, lastlhyp, ccl, c), ty),
    )
  })
}

///|
/// Common entry point for user-level "set", "pose", and "remember".
pub fn letin_pat_tac(
  with_evars : Bool,
  with_eq : (Bool, @proofs.IntroPatternNaming)?,
  id : @kernel.Name,
  c : (@engine.EvarMap?, @kernel.Constr),
  occs : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let ccl = gl.concl()
    let check : (@kernel.Constr) -> Bool raise = _ => true
    let abs = @pretyping.AbstractionRequest::AbstractPattern(
      false, check, id, c, occs,
    )
    let (id, _, depdecls, lastlhyp, ccl, res) = @pretyping.make_abstraction(
      env, sigma, ccl, abs,
    )
    let (sigma, c) = match res {
      None =>
        finish_evar_resolution(
          flags=tac_tactic_infer_flags(with_evars),
          env,
          sigma,
          c,
        )
      Some(res) => res
    }
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      tac2_letin_tac_gen(with_eq, (id, depdecls, lastlhyp, ccl, c), None),
    )
  })
}

///|
/// [forward before by_tac ipat t] performs a forward reasoning step
/// ("pose proof" if [by_tac] is [None], "assert"/"enough" otherwise).
pub fn forward(
  b : Bool,
  usetac : @engine.Tactic[Unit]??,
  ipat : @proofs.IntroPattern?,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  match usetac {
    None =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let t = @pretyping.get_type_of(env, sigma, c)
        let hd = tac2_head_ident(sigma, c)
        let assert_as = {
          let (naming, tac) = tac2_prepare_intros_opt(
            false,
            IntroAnonymous,
            MoveLast,
            ipat,
          )
          let repl = tac_do_replace(hd, naming)
          if repl {
            tac_assert_before_gen(true, naming, t)
          } else {
            tac_assert_before_then_gen(false, naming, t, tac)
          }
        }
        tcl_thenfirst(assert_as, exact_no_check(c))
      })
    Some(tac) => {
      let tac = match tac {
        None => tcl_idtac()
        Some(tac) => tcl_complete(tac)
      }
      let (naming, assert_tac) = tac2_prepare_intros_opt(
        false,
        IntroAnonymous,
        MoveLast,
        ipat,
      )
      if b {
        tcl_thenfirst(
          tac_assert_before_then_gen(false, naming, c, assert_tac),
          tac,
        )
      } else {
        tcl_thens3parts(
          tac_assert_after_then_gen(false, naming, c, assert_tac),
          [],
          tac,
          [tcl_idtac()],
        )
      }
    }
  }
}

///|
/// [pose_proof x t] adds a new hypothesis [x : T] proved by [t].
pub fn pose_proof(
  na : @kernel.Name,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  forward(true, None, tac2_ipat_of_name(na), c)
}

///|
/// [assert_by x T tac] adds a new hypothesis [x : T]. The tactic [tac] is
/// used to prove [T].
pub fn assert_by(
  na : @kernel.Name,
  t : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  forward(true, Some(Some(tac)), tac2_ipat_of_name(na), t)
}

///|
/// [enough_by x T tac] changes the goal to [T]. The tactic [tac] is used to
/// prove the original goal augmented with a hypothesis [x : T].
pub fn enough_by(
  na : @kernel.Name,
  t : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  forward(false, Some(Some(tac)), tac2_ipat_of_name(na), t)
}

// Instantiating some arguments (whatever their position) of an hypothesis
// or any term, leaving other arguments quantified. If operating on an
// hypothesis of the goal, the new hypothesis replaces it.
//
// (c,lbind) are supposed to be of the form ((H t1 t2 ... tm) ,
// someBindings) where t1..tn are user given args, to which someBinding must
// be combined.
//
// The goal is to pose a proof with body (fun y1...yp => H t1 t2 ... tm u1
// ... uq) where yi are the remaining arguments of H that lbind could not
// solve, ui are a mix of inferred args and yi. The overall effect is to
// remove from H as much quantification as possible given lbind.

///|
/// [Specialize.hole] (small code duplication with EClause upstream).
priv struct Tac2Hole {
  hole_evar : Int32
  hole_deps : Bool
  hole_name : @kernel.Name
}

///|
fn tac2_specialize_make_evar_clause(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @list.List[Tac2Hole] {
  fn clrec(
    holes : @list.List[Tac2Hole],
    n : Int32,
    t : @kernel.Constr,
  ) -> @list.List[Tac2Hole] {
    match @engine.kind(sigma, t) {
      Cast(t, _, _) => clrec(holes, n, t)
      Prod(na, _, t2) => {
        let dep = !@engine.Vars::noccurn(sigma, 1, t2)
        let hole = { hole_evar: n, hole_deps: dep, hole_name: na.name, }
        clrec(holes.prepend(hole), n + 1, t2)
      }
      LetIn(_, b, _, t) => clrec(holes, n, @engine.Vars::subst1(b, t))
      _ => holes
    }
  }

  let holes = clrec(@list.List([]), 0, t)
  holes.rev()
}

///|
fn tac2_specialize_evar_with_name(
  holes : @list.List[Tac2Hole],
  lid : @lib.CAst[String],
) -> Int32 raise {
  let id = lid.v
  let hole = holes.filter(h => {
    match h.hole_name {
      Anonymous => false
      Name(id2) => id == id2
    }
  })
  match hole {
    Empty => {
      let mvl = holes.filter_map(h => {
        match h.hole_name {
          Anonymous => None
          Name(id) => Some(id)
        }
      })
      explain_no_such_bound_variable(mvl, lid)
    }
    More(h, ..) => h.hole_evar
  }
}

///|
fn tac2_specialize_evar_of_binder(
  holes : @list.List[Tac2Hole],
  b : @proofs.QuantifiedHypothesis,
) -> Int32 raise {
  match b {
    NamedHyp(s) => tac2_specialize_evar_with_name(holes, s)
    AnonHyp(n) => {
      let nondeps = holes.filter(hole => !hole.hole_deps).to_array()
      if n - 1 < 0 || n - 1 >= nondeps.length() {
        @lib.CErrors::user_err(@lib.str("No such binder."))
      }
      nondeps[n - 1].hole_evar
    }
  }
}

///|
fn tac2_specialize_solve_evar_clause(
  sigma : @engine.EvarMap,
  unify : (@engine.EvarMap, Int32, @kernel.Constr) -> @engine.EvarMap raise,
  holes : @list.List[Tac2Hole],
  b : @proofs.Bindings[@kernel.Constr],
) -> @engine.EvarMap raise {
  match b {
    NoBindings => sigma
    ImplicitBindings(largs) => {
      let evs = holes.filter_map(h => {
        if h.hole_deps {
          Some(h.hole_evar)
        } else {
          None
        }
      })
      let len = evs.length()
      if len == largs.length() {
        let mut sigma = sigma
        for p in evs.zip(largs) {
          sigma = unify(sigma, p.0, p.1)
        }
        sigma
      } else {
        error_not_right_number_missing_arguments(len)
      }
    }
    ExplicitBindings(lbind) => {
      check_bindings(lbind)
      let mut sigma = sigma
      for b in lbind {
        let (binder, c) = b.v
        let ev = tac2_specialize_evar_of_binder(holes, binder)
        sigma = unify(sigma, ev, c)
      }
      sigma
    }
  }
}

///|
fn tac2_specialize_unify_bindings(
  sigma : @engine.EvarMap,
  unify : (@engine.EvarMap, Int32, @kernel.Constr) -> @engine.EvarMap raise,
  ty : @kernel.Constr,
  b : @proofs.Bindings[@kernel.Constr],
) -> @engine.EvarMap raise {
  let holes = tac2_specialize_make_evar_clause(sigma, ty)
  tac2_specialize_solve_evar_clause(sigma, unify, holes, b)
}

///|
/// [specialize (c, bindings) ipat]
pub fn specialize(
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
  ipat : @proofs.IntroPattern?,
) -> @engine.Tactic[Unit] {
  let (c, lbind) = cb
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let typ_of_c = @pretyping.get_type_of(env, sigma, c)
    let (sigma, term, typ) = match lbind {
      NoBindings => (sigma, c, typ_of_c)
      ExplicitBindings(_) | ImplicitBindings(_) => {
        let (ctx, ty) = @engine.decompose_prod_decls_e(sigma, typ_of_c)
        // Create a new context where variables mentioned further in the
        // telescope are turned into evars that live in the telescope
        // context. This allows instantiating each evar with the original
        // variable as a default value.
        fn instantiate(
          sigma : @engine.EvarMap,
          env : @kernel.Env,
          subst : @kernel.Subs[@kernel.Constr],
          accu : @list.List[(@kernel.Env, @kernel.Constr)],
          decls : @list.List[@kernel.RelDecl],
        ) -> (
          @engine.EvarMap,
          @kernel.Subs[@kernel.Constr],
          @kernel.RelContext,
          @list.List[(@kernel.Env, @kernel.Constr)],
        ) raise {
          match decls {
            Empty => (sigma, subst, @engine.rel_context(env), accu.rev())
            More(LocalAssum(na, t), tail=decls) => {
              let t = @kernel.esubst_constr(subst, t)
              let env = @engine.push_rel(LocalAssum(na, t), env)
              let typeclass_candidate = @pretyping.is_maybe_class_type(
                env, sigma, t,
              )
              let (sigma, ev) = @engine.new_evar(
                typeclass_candidate~,
                env,
                sigma,
                @engine.Vars::lift(1, t),
              )
              let subst = @kernel.subs_cons(ev, @kernel.subs_shft(1, subst))
              instantiate(sigma, env, subst, accu.prepend((env, ev)), decls)
            }
            More(LocalDef(na, b, t), tail=decls) => {
              let b = @kernel.esubst_constr(subst, b)
              let t = @kernel.esubst_constr(subst, t)
              let env = @engine.push_rel(LocalDef(na, b, t), env)
              let subst = @kernel.subs_lift(subst)
              instantiate(sigma, env, subst, accu, decls)
            }
          }
        }

        let (sigma, subst, nctx, holes) = instantiate(
          sigma,
          env,
          @kernel.subs_id(0),
          @list.List([]),
          ctx.decls.rev(),
        )
        let nty = @kernel.esubst_constr(subst, ty)
        // Solve holes with the provided bindings
        let holes_arr = holes.to_array()
        let unify = (sigma : @engine.EvarMap, n : Int32, c : @kernel.Constr) => {
          // [List.nth holes n]: Invalid_argument / Failure "nth"
          if n < 0 {
            raise @clib.InvalidArgument("List.nth")
          }
          if n >= holes_arr.length() {
            raise Failure("nth")
          }
          let (env, ev) = holes_arr[n]
          @pretyping.unify(env, sigma, CONV, ev, c)
        }
        let sigma = tac2_specialize_unify_bindings(
          sigma, unify, typ_of_c, lbind,
        )
        // Instantiate unsolved holes with their default value
        let mut sigma = sigma
        for h in holes {
          let (env, ev) = h
          if @engine.is_evar(sigma, ev) {
            sigma = @pretyping.unify(env, sigma, CONV, ev, @engine.mk_rel(1))
          }
        }
        // Requantify the proof term and its type
        let args = @list.List(ctx.instance(0))
        let nc = @engine.applist(
          c,
          args.map(c => @kernel.esubst_constr(subst, c)),
        )
        fn lift_set(
          s : @sorted_set.SortedSet[Int32],
        ) -> @sorted_set.SortedSet[Int32] {
          s.fold(init=@sorted_set.SortedSet::empty(), (accu, n) => {
            accu.insert(n - 1)
          })
        }

        fn rebuild(
          rels : @sorted_set.SortedSet[Int32],
          ctx : @list.List[@kernel.RelDecl],
          c : @kernel.Constr,
          ty : @kernel.Constr,
        ) -> (@kernel.Constr, @kernel.Constr) {
          match ctx {
            Empty => (c, ty)
            More(decl, tail=ctx) => {
              let (c, ty, rels) = if !decl.is_local_assum() || rels.contains(1) {
                // We always keep let bindings
                let rels = lift_set(rels.remove(1))
                let rels = match decl {
                  LocalAssum(_, t) => rels.union(@engine.free_rels(sigma, t))
                  LocalDef(_, b, t) =>
                    rels
                    .union(@engine.free_rels(sigma, b))
                    .union(@engine.free_rels(sigma, t))
                }
                (
                  @engine.mk_lambda_or_letin(decl, c),
                  @engine.mk_prod_or_letin(decl, ty),
                  rels,
                )
              } else {
                (
                  @engine.Vars::subst1(@kernel.mk_prop, c), // dummy
                  @engine.Vars::subst1(@kernel.mk_prop, ty),
                  lift_set(rels),
                )
              }
              rebuild(rels, ctx, c, ty)
            }
          }
        }

        let rels = @engine.free_rels(sigma, nc).union(
          @engine.free_rels(sigma, nty),
        )
        let (nc, nty) = rebuild(rels, nctx.decls, nc, nty)
        (sigma, nc, nty)
      }
    }
    let head = @engine.decompose_app_e(
        sigma,
        @engine.decompose_lambda_decls(sigma, c).1,
      ).0
    let tac = match @engine.kind(sigma, head) {
      Var(id) if @proofs.pf_ids_of_hyps(gl).contains(id) => {
        // Like assert (id:=id args) but with the concept of specialization
        let ipat = match ipat {
          None =>
            Some(
              @lib.CAst::make(
                @proofs.IntroPatternExpr::IntroNaming(
                  @engine.IntroPatternNamingExpr::IntroIdentifier(id),
                ),
              ),
            )
          _ => ipat
        }
        let (naming, tac) = tac2_prepare_intros_opt(
          false,
          IntroAnonymous,
          MoveLast,
          ipat,
        )
        let repl = tac_do_replace(Some(id), naming)
        // "specialize H ... as H", "specialize H ...": do not clear
        // (cleared implicitly at replacing time)
        // "specialize H ... as H'", "specialize H ... as ?H": keep a copy by
        // convention
        // "specialize H ... as any_other_pattern": clear
        let doclear = match ipat {
          Some({ v: IntroNaming(IntroIdentifier(_) | IntroFresh(_)), .. }) =>
            false
          _ => true
        }
        let tac = if doclear {
          (id2 : String) => tcl_then(clear(@list.List([id])), tac(id2))
        } else {
          tac
        }
        tcl_thenfirst(
          tac_assert_before_then_gen(repl, naming, typ, tac),
          exact_no_check(term),
        )
      }
      _ =>
        match ipat {
          None =>
            // Like generalize with extra support for "with" bindings even
            // though the "with" bindings forces full application
            tcl_thenlast(cut(typ), exact_no_check(term))
          Some(_) => {
            // Like pose proof with extra support for "with" bindings even
            // though the "with" bindings forces full application
            let (naming, tac) = tac2_prepare_intros_opt(
              false,
              IntroAnonymous,
              MoveLast,
              ipat,
            )
            tcl_thenfirst(
              tac_assert_before_then_gen(false, naming, typ, tac),
              exact_no_check(term),
            )
          }
        }
    }
    tcl_then(@engine.PvUnsafe::tcl_evars(sigma), tac)
  })
}
