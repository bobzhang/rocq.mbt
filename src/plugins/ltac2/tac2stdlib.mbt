// Port of plugins/ltac2/tac2stdlib.ml: the standard tactics of Ltac2
// ([Std] primitives) sharing their implementation with Ltac1, and the
// conversions from Ltac2 values to the data structures of tac2types.mbt.
//
// Deviations:
// * Only [intro_pattern] is public (as in the .mli); the other items are
//   private ([t2stdlib_] prefix): [t2stdlib_define] is the local [define]
//   (which shadows [Tac2externals.define] upstream).
// * The [let () = define ...] blocks are grouped, in source order, into the
//   functions [init_tac2stdlib_1] ... [init_tac2stdlib_8] (one per section
//   of the file).
// * [uthaw r f] delays the application of the Ltac2 closure [f] into the
//   tactic (as [Tac2val.purify_closure] does): the conversion functions of
//   [Tac2ffi] cannot raise, and the application of a closure built by the
//   interpreter has no effect before the tactic runs.
// * The [assert false] of the conversion functions abort.

///|
/// Make a representation with a dummy from function
fn[A] t2stdlib_make_to_repr(f : (Valexpr) -> A) -> FfiRepr[A] {
  make_repr(_ => abort("Tac2stdlib: no conversion to a value"), f)
}

///|
fn[A] t2stdlib_thaw(f : Thunk[A]) -> @engine.Tactic[A] raise {
  f(())
}

///|
fn[A] t2stdlib_uthaw(r : FfiRepr[A], f : Valexpr) -> @engine.Tactic[A] {
  @engine.tcl_bind(@engine.tcl_unit(()), _ => {
    to_fun1(of_unit, x => repr_to(r, x), f)(())
  })
}

///|
fn t2stdlib_to_name(c : Valexpr) -> @kernel.Name {
  match to_option(to_ident, c) {
    None => Anonymous
    Some(id) => Name(id)
  }
}

///|
let t2stdlib_name : FfiRepr[@kernel.Name] = t2stdlib_make_to_repr(
  t2stdlib_to_name,
)

///|
fn t2stdlib_to_occurrences(v : Valexpr) -> Occurrences {
  match v {
    ValInt(0) => AllOccurrences
    ValBlk(0, [vl]) => AllOccurrencesBut(to_list(to_int, vl))
    ValInt(1) => NoOccurrences
    ValBlk(1, [vl]) => OnlyOccurrences(to_list(to_int, vl))
    _ => abort("Tac2stdlib.to_occurrences: assertion failed")
  }
}

///|
let t2stdlib_occurrences : FfiRepr[Occurrences] = t2stdlib_make_to_repr(
  t2stdlib_to_occurrences,
)

///|
fn t2stdlib_to_hyp_location_flag(v : Valexpr) -> @pretyping.HypLocationFlag {
  match to_int(v) {
    0 => InHyp
    1 => InHypTypeOnly
    2 => InHypValueOnly
    _ => abort("Tac2stdlib.to_hyp_location_flag: assertion failed")
  }
}

///|
fn t2stdlib_to_clause(v : Valexpr) -> Clause {
  match to_tuple(v) {
    [hyps, concl] => {
      let cast = (v : Valexpr) => {
        match to_tuple(v) {
          [hyp, occ, flag] =>
            (
              to_ident(hyp),
              t2stdlib_to_occurrences(occ),
              t2stdlib_to_hyp_location_flag(flag),
            )
          _ => abort("Tac2stdlib.to_clause: assertion failed")
        }
      }
      let hyps = to_option(h => to_list(cast, h), hyps)
      { onhyps: hyps, concl_occs: t2stdlib_to_occurrences(concl), }
    }
    _ => abort("Tac2stdlib.to_clause: assertion failed")
  }
}

///|
let t2stdlib_clause : FfiRepr[Clause] = t2stdlib_make_to_repr(
  t2stdlib_to_clause,
)

///|
fn t2stdlib_to_red_strength(v : Valexpr) -> @tactics.Strength {
  match v {
    ValInt(0) => Norm
    ValInt(1) => Head
    _ => abort("Tac2stdlib.to_red_strength: assertion failed")
  }
}

///|
fn t2stdlib_to_red_flag(v : Valexpr) -> RedFlag {
  match to_tuple(v) {
    [strength, beta, iota, fix, cofix, zeta, delta, const_] =>
      {
        r_strength: t2stdlib_to_red_strength(strength),
        r_beta: to_bool(beta),
        r_match: to_bool(iota),
        r_fix: to_bool(fix),
        r_cofix: to_bool(cofix),
        r_zeta: to_bool(zeta),
        r_delta: to_bool(delta),
        r_const: to_list(to_reference, const_),
      }
    _ => abort("Tac2stdlib.to_red_flag: assertion failed")
  }
}

///|
let t2stdlib_red_flags : FfiRepr[RedFlag] = t2stdlib_make_to_repr(
  t2stdlib_to_red_flag,
)

///|
let t2stdlib_constr_with_occs : FfiRepr[(@kernel.Constr, Occurrences)] = pair(
  constr, t2stdlib_occurrences,
)

///|
let t2stdlib_reference_with_occs : FfiRepr[(@kernel.GlobRef, Occurrences)] = pair(
  reference, t2stdlib_occurrences,
)

///|
fn t2stdlib_to_red_context(v : Valexpr) -> RedContext {
  to_option(v => to_pair(to_pattern, t2stdlib_to_occurrences, v), v)
}

///|
let t2stdlib_red_context : FfiRepr[RedContext] = t2stdlib_make_to_repr(
  t2stdlib_to_red_context,
)

///|
fn t2stdlib_to_intro_pattern(v : Valexpr) -> IntroPattern {
  match to_block(v) {
    (0, [b]) => IntroForthcoming(to_bool(b))
    (1, [pat]) => IntroNaming(t2stdlib_to_intro_pattern_naming(pat))
    (2, [act]) => IntroAction(t2stdlib_to_intro_pattern_action(act))
    _ => abort("Tac2stdlib.to_intro_pattern: assertion failed")
  }
}

///|
fn t2stdlib_to_intro_pattern_naming(v : Valexpr) -> IntroPatternNaming {
  match v {
    ValBlk(0, [id]) => IntroIdentifier(to_ident(id))
    ValBlk(1, [id]) => IntroFresh(to_ident(id))
    ValInt(0) => IntroAnonymous
    _ => abort("Tac2stdlib.to_intro_pattern_naming: assertion failed")
  }
}

///|
fn t2stdlib_to_intro_pattern_action(v : Valexpr) -> IntroPatternAction {
  match v {
    ValInt(0) => IntroWildcard
    ValBlk(0, [op]) => IntroOrAndPattern(t2stdlib_to_or_and_intro_pattern(op))
    ValBlk(1, [inj]) => {
      let map = ipat => t2stdlib_to_intro_pattern(ipat)
      IntroInjection(to_list(map, inj))
    }
    ValBlk(2, [c, ipat]) => {
      let c = to_fun1(of_unit, to_constr, c)
      IntroApplyOn(c, t2stdlib_to_intro_pattern(ipat))
    }
    ValBlk(3, [b]) => IntroRewrite(to_bool(b))
    _ => abort("Tac2stdlib.to_intro_pattern_action: assertion failed")
  }
}

///|
fn t2stdlib_to_or_and_intro_pattern(v : Valexpr) -> OrAndIntroPattern {
  match to_block(v) {
    (0, [ill]) => IntroOrPattern(to_list(t2stdlib_to_intro_patterns, ill))
    (1, [il]) => IntroAndPattern(t2stdlib_to_intro_patterns(il))
    _ => abort("Tac2stdlib.to_or_and_intro_pattern: assertion failed")
  }
}

///|
fn t2stdlib_to_intro_patterns(il : Valexpr) -> @list.List[IntroPattern] {
  to_list(t2stdlib_to_intro_pattern, il)
}

///|
fn t2stdlib_of_intro_pattern(p : IntroPattern) -> Valexpr {
  match p {
    IntroForthcoming(b) => of_block((0, [of_bool(b)]))
    IntroNaming(pat) => of_block((1, [t2stdlib_of_intro_pattern_naming(pat)]))
    IntroAction(act) => of_block((2, [t2stdlib_of_intro_pattern_action(act)]))
  }
}

///|
fn t2stdlib_of_intro_pattern_naming(p : IntroPatternNaming) -> Valexpr {
  match p {
    IntroIdentifier(id) => of_block((0, [of_ident(id)]))
    IntroFresh(id) => of_block((1, [of_ident(id)]))
    IntroAnonymous => of_int(0)
  }
}

///|
fn t2stdlib_of_intro_pattern_action(p : IntroPatternAction) -> Valexpr {
  match p {
    IntroWildcard => of_int(0)
    IntroOrAndPattern(op) =>
      of_block((0, [t2stdlib_of_or_and_intro_pattern(op)]))
    IntroInjection(inj) =>
      of_block((1, [of_list(t2stdlib_of_intro_pattern, inj)]))
    IntroApplyOn(c, ipat) => {
      let c = repr_of(fun1(unit, constr), c)
      of_block((2, [c, t2stdlib_of_intro_pattern(ipat)]))
    }
    IntroRewrite(b) => of_block((3, [of_bool(b)]))
  }
}

///|
fn t2stdlib_of_or_and_intro_pattern(p : OrAndIntroPattern) -> Valexpr {
  match p {
    IntroOrPattern(ill) =>
      of_block((0, [of_list(t2stdlib_of_intro_patterns, ill)]))
    IntroAndPattern(il) => of_block((1, [t2stdlib_of_intro_patterns(il)]))
  }
}

///|
fn t2stdlib_of_intro_patterns(il : @list.List[IntroPattern]) -> Valexpr {
  of_list(t2stdlib_of_intro_pattern, il)
}

///|
/// [intro_pattern]
pub let intro_pattern : FfiRepr[IntroPattern] = make_repr(
  t2stdlib_of_intro_pattern, t2stdlib_to_intro_pattern,
)

///|
let t2stdlib_intro_patterns : FfiRepr[@list.List[IntroPattern]] = make_repr(
  t2stdlib_of_intro_patterns, t2stdlib_to_intro_patterns,
)

///|
fn t2stdlib_to_destruction_arg(v : Valexpr) -> DestructionArg {
  match to_block(v) {
    (0, [c]) => {
      let c = t2stdlib_uthaw(constr_with_bindings, c)
      ElimOnConstr(c)
    }
    (1, [id]) => ElimOnIdent(to_ident(id))
    (2, [n]) => ElimOnAnonHyp(to_int(n))
    _ => abort("Tac2stdlib.to_destruction_arg: assertion failed")
  }
}

///|
let t2stdlib_destruction_arg : FfiRepr[DestructionArg] = t2stdlib_make_to_repr(
  t2stdlib_to_destruction_arg,
)

///|
fn t2stdlib_to_induction_clause(v : Valexpr) -> InductionClause {
  match to_tuple(v) {
    [arg, eqn, as_, in_] => {
      let arg = t2stdlib_to_destruction_arg(arg)
      let eqn = to_option(t2stdlib_to_intro_pattern_naming, eqn)
      let as_ = to_option(t2stdlib_to_or_and_intro_pattern, as_)
      let in_ = to_option(t2stdlib_to_clause, in_)
      (arg, eqn, as_, in_)
    }
    _ => abort("Tac2stdlib.to_induction_clause: assertion failed")
  }
}

///|
let t2stdlib_induction_clause : FfiRepr[InductionClause] = t2stdlib_make_to_repr(
  t2stdlib_to_induction_clause,
)

///|
fn t2stdlib_to_assertion(v : Valexpr) -> Assertion {
  match to_block(v) {
    (0, [ipat, t, tac]) => {
      let to_tac = t => to_fun1(of_unit, to_unit, t)
      let ipat = to_option(t2stdlib_to_intro_pattern, ipat)
      let t = to_constr(t)
      let tac = to_option(to_tac, tac)
      AssertType(ipat, t, tac)
    }
    (1, [id, c]) => AssertValue(to_ident(id), to_constr(c))
    _ => abort("Tac2stdlib.to_assertion: assertion failed")
  }
}

///|
let t2stdlib_assertion : FfiRepr[Assertion] = t2stdlib_make_to_repr(
  t2stdlib_to_assertion,
)

///|
fn t2stdlib_to_multi(v : Valexpr) -> @tactics.Multi {
  match v {
    ValBlk(0, [n]) => Precisely(to_int(n))
    ValBlk(1, [n]) => UpTo(to_int(n))
    ValInt(0) => RepeatStar
    ValInt(1) => RepeatPlus
    _ => abort("Tac2stdlib.to_multi: assertion failed")
  }
}

///|
fn t2stdlib_to_rewriting(v : Valexpr) -> Rewriting {
  match to_tuple(v) {
    [orient, repeat, c] => {
      let orient = to_option(to_bool, orient)
      let repeat = t2stdlib_to_multi(repeat)
      let c = t2stdlib_uthaw(constr_with_bindings, c)
      (orient, repeat, c)
    }
    _ => abort("Tac2stdlib.to_rewriting: assertion failed")
  }
}

///|
let t2stdlib_rewriting : FfiRepr[Rewriting] = t2stdlib_make_to_repr(
  t2stdlib_to_rewriting,
)

///|
fn t2stdlib_to_debug(v : Valexpr) -> @tactics.HintsDebug {
  match to_int(v) {
    0 => @tactics.HintsDebug::Off
    1 => @tactics.HintsDebug::Info
    2 => @tactics.HintsDebug::Debug
    _ => abort("Tac2stdlib.to_debug: assertion failed")
  }
}

///|
let t2stdlib_debug : FfiRepr[@tactics.HintsDebug] = t2stdlib_make_to_repr(
  t2stdlib_to_debug,
)

///|
fn t2stdlib_to_strategy(v : Valexpr) -> @tactics.SearchStrategy {
  match to_int(v) {
    0 => Bfs
    1 => Dfs
    _ => abort("Tac2stdlib.to_strategy: assertion failed")
  }
}

///|
let t2stdlib_strategy : FfiRepr[@tactics.SearchStrategy] = t2stdlib_make_to_repr(
  t2stdlib_to_strategy,
)

///|
fn t2stdlib_to_inversion_kind(v : Valexpr) -> @tactics.InversionKind {
  match to_int(v) {
    0 => SimpleInversion
    1 => FullInversion
    2 => FullInversionClear
    _ => abort("Tac2stdlib.to_inversion_kind: assertion failed")
  }
}

///|
let t2stdlib_inversion_kind : FfiRepr[@tactics.InversionKind] = t2stdlib_make_to_repr(
  t2stdlib_to_inversion_kind,
)

///|
fn t2stdlib_to_rewrite_success(v : Valexpr) -> @tactics.ResultRewriteResultInfo {
  match to_tuple(v) {
    [rel, rhs, prf] =>
      {
        rew_rel: to_constr(rel),
        rew_to: to_constr(rhs),
        rew_prf: to_constr(prf),
      }
    _ => abort("Tac2stdlib.to_rewrite_success: assertion failed")
  }
}

///|
fn t2stdlib_to_rewrite_result(v : Valexpr) -> @tactics.RewriteResult {
  match v {
    ValBlk(0, [s]) =>
      @tactics.RewriteResult::success(t2stdlib_to_rewrite_success(s))
    ValInt(0) => @tactics.RewriteResult::identity()
    ValInt(1) => @tactics.RewriteResult::fail()
    _ => abort("Tac2stdlib.to_rewrite_result: assertion failed")
  }
}

///|
let t2stdlib_rewrite_result : FfiRepr[@tactics.RewriteResult] = t2stdlib_make_to_repr(
  t2stdlib_to_rewrite_result,
)

///|
fn t2stdlib_to_move_location(v : Valexpr) -> @proofs.MoveLocation[String] {
  match v {
    ValInt(0) => MoveFirst
    ValInt(1) => MoveLast
    ValBlk(0, [id]) => MoveAfter(to_ident(id))
    ValBlk(1, [id]) => MoveBefore(to_ident(id))
    _ => abort("Tac2stdlib.to_move_location: assertion failed")
  }
}

///|
let t2stdlib_move_location : FfiRepr[@proofs.MoveLocation[String]] = t2stdlib_make_to_repr(
  t2stdlib_to_move_location,
)

///|
fn t2stdlib_to_generalize_arg(
  v : Valexpr,
) -> (@kernel.Constr, Occurrences, @kernel.Name) {
  match to_tuple(v) {
    [c, occs, na] =>
      (to_constr(c), t2stdlib_to_occurrences(occs), t2stdlib_to_name(na))
    _ => abort("Tac2stdlib.to_generalize_arg: assertion failed")
  }
}

///|
let t2stdlib_generalize_arg : FfiRepr[
  (@kernel.Constr, Occurrences, @kernel.Name),
] = t2stdlib_make_to_repr(t2stdlib_to_generalize_arg)

// Standard tactics sharing their implementation with Ltac1

///|
fn[F] t2stdlib_define(s : String, spec : Spec[F], f : F) -> Unit {
  define_(
    { mltac_plugin: "rocq-runtime.plugins.ltac2", mltac_tactic: s, },
    spec,
    f,
  )
}

///|
fn t2stdlib_tac_enough(
  c : @kernel.Constr,
  tac : Thunk[Unit]??,
  ipat : IntroPattern?,
) -> @engine.Tactic[Unit] raise {
  let tac = match tac {
    None => None
    Some(o) =>
      Some(
        match o {
          None => None
          Some(f) => Some(t2stdlib_thaw(f))
        },
      )
  }
  forward(false, tac, ipat, c)
}

///|
fn t2stdlib_tac_pose(
  na : @kernel.Name,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @tactics.letin_tac(None, na, c, None, @pretyping.nowhere())
}

///|
fn t2stdlib_tac_set(
  ev : Bool,
  p : Thunk[(@kernel.Name, @kernel.Constr)],
  cl : Clause,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    @engine.tcl_bind(t2stdlib_thaw(p), nac => {
      let (na, c) = nac
      letin_pat_tac(ev, None, na, (Some(sigma), c), cl)
    })
  })
}

///|
fn t2stdlib_tac_remember(
  ev : Bool,
  na : @kernel.Name,
  c : Thunk[@kernel.Constr],
  eqpat : IntroPattern?,
  cl : Clause,
) -> @engine.Tactic[Unit] {
  let eqpat = eqpat.unwrap_or(IntroNaming(IntroAnonymous))
  match eqpat {
    IntroNaming(eqpat) =>
      @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
        @engine.tcl_bind(t2stdlib_thaw(c), c => {
          letin_pat_tac(ev, Some((true, eqpat)), na, (Some(sigma), c), cl)
        })
      })
    _ => @tactics.tcl_zeromsg(@lib.str("Invalid pattern for remember"))
  }
}

///|
/// Tactics from Tacexpr
fn init_tac2stdlib_1() -> Unit {
  t2stdlib_define(
    "tac_intros",
    arrow(bool, arrow(t2stdlib_intro_patterns, tac(unit))),
    ev => ipat => intros_patterns(ev, ipat),
  )
  t2stdlib_define(
    "tac_apply",
    arrow(
      bool,
      arrow(
        bool,
        arrow(
          list(thunk(constr_with_bindings)),
          arrow(option(pair(ident, option(intro_pattern))), tac(unit)),
        ),
      ),
    ),
    adv => ev => cb => cl => tactics_apply(adv, ev, cb, cl),
  )
  t2stdlib_define(
    "tac_elim",
    arrow(
      bool,
      arrow(
        constr_with_bindings,
        arrow(option(constr_with_bindings), tac(unit)),
      ),
    ),
    ev => c => copt => elim(ev, c, copt),
  )
  t2stdlib_define(
    "tac_case",
    arrow(bool, arrow(constr_with_bindings, tac(unit))),
    ev => c => general_case_analysis(ev, c),
  )
  t2stdlib_define(
    "tac_generalize",
    arrow(list(t2stdlib_generalize_arg), tac(unit)),
    pl => generalize(pl),
  )
  t2stdlib_define("tac_assert", arrow(t2stdlib_assertion, tac(unit)), a => {
    assert_(a)
  })
  t2stdlib_define(
    "tac_enough",
    arrow(
      constr,
      arrow(
        option(option(thunk(unit))),
        arrow(option(intro_pattern), tac(unit)),
      ),
    ),
    c => tac => ipat => t2stdlib_tac_enough(c, tac, ipat),
  )
  t2stdlib_define("tac_pose", arrow(t2stdlib_name, arrow(constr, tac(unit))), na => {
    c => t2stdlib_tac_pose(na, c)
  })
  t2stdlib_define(
    "tac_set",
    arrow(
      bool,
      arrow(
        thunk(pair(t2stdlib_name, constr)),
        arrow(t2stdlib_clause, tac(unit)),
      ),
    ),
    ev => p => cl => t2stdlib_tac_set(ev, p, cl),
  )
  t2stdlib_define(
    "tac_remember",
    arrow(
      bool,
      arrow(
        t2stdlib_name,
        arrow(
          thunk(constr),
          arrow(option(intro_pattern), arrow(t2stdlib_clause, tac(unit))),
        ),
      ),
    ),
    ev => na => c => eqpat => cl => t2stdlib_tac_remember(ev, na, c, eqpat, cl),
  )
  t2stdlib_define(
    "tac_destruct",
    arrow(
      bool,
      arrow(
        list(t2stdlib_induction_clause),
        arrow(option(constr_with_bindings), tac(unit)),
      ),
    ),
    ev => ic => using_ => induction_destruct(false, ev, ic, using_),
  )
  t2stdlib_define(
    "tac_induction",
    arrow(
      bool,
      arrow(
        list(t2stdlib_induction_clause),
        arrow(option(constr_with_bindings), tac(unit)),
      ),
    ),
    ev => ic => using_ => induction_destruct(true, ev, ic, using_),
  )
  t2stdlib_define("tac_exfalso", arrow(unit, tac(unit)), _ => @tactics.exfalso())
}

///|
/// Reductions
fn init_tac2stdlib_2() -> Unit {
  t2stdlib_define(
    "reduce_in",
    arrow(reduction, arrow(t2stdlib_clause, tac(unit))),
    red => cl => reduce_in(red, cl),
  )
  t2stdlib_define(
    "reduce_constr",
    arrow(reduction, arrow(constr, tac(constr))),
    red => c => reduce_constr(red, c),
  )
  t2stdlib_define("red", ret(reduction), @tactics.RedExprGen0::Red)
  t2stdlib_define("hnf", ret(reduction), @tactics.RedExprGen0::Hnf)
  t2stdlib_define(
    "simpl",
    arrow(t2stdlib_red_flags, arrow(t2stdlib_red_context, tac(reduction))),
    flags => where_ => simpl(flags, where_),
  )
  t2stdlib_define("cbv", arrow(t2stdlib_red_flags, tac(reduction)), flags => {
    cbv(flags)
  })
  t2stdlib_define("cbn", arrow(t2stdlib_red_flags, tac(reduction)), flags => {
    cbn(flags)
  })
  t2stdlib_define("lazy", arrow(t2stdlib_red_flags, tac(reduction)), flags => {
    lazy_(flags)
  })
  t2stdlib_define(
    "unfold",
    arrow(list(t2stdlib_reference_with_occs), tac(reduction)),
    occs => unfold(occs),
  )
  t2stdlib_define("fold", arrow(list(constr), ret(reduction)), cs => {
    @tactics.RedExprGen0::Fold(cs)
  })
  t2stdlib_define(
    "pattern",
    arrow(list(t2stdlib_constr_with_occs), ret(reduction)),
    where_ => tactics_pattern(where_),
  )
  t2stdlib_define("vm", arrow(t2stdlib_red_context, ret(reduction)), where_ => {
    vm(where_)
  })
  t2stdlib_define("native", arrow(t2stdlib_red_context, ret(reduction)), where_ => {
    native(where_)
  })
}

///|
/// Rewritings
fn init_tac2stdlib_3() -> Unit {
  t2stdlib_define(
    "tac_change",
    arrow(
      option(pattern),
      arrow(fun1(array(constr), constr), arrow(t2stdlib_clause, tac(unit))),
    ),
    pat => c => cl => change(pat, c, cl),
  )
  t2stdlib_define(
    "tac_rewrite",
    arrow(
      bool,
      arrow(
        list(t2stdlib_rewriting),
        arrow(t2stdlib_clause, arrow(option(thunk(unit)), tac(unit))),
      ),
    ),
    ev => rw => cl => by => rewrite(ev, rw, cl, by),
  )
  t2stdlib_define(
    "tac_setoid_rewrite",
    arrow(
      bool,
      arrow_conv(
        v => t2stdlib_uthaw(constr_with_bindings, v),
        arrow(t2stdlib_occurrences, arrow(option(ident), tac(unit))),
      ),
    ),
    orient => c => occs => id => setoid_rewrite(orient, c, occs, id),
  )
  t2stdlib_define(
    "tac_rewrite_strat",
    arrow(rewstrategy, arrow(option(ident), tac(unit))),
    strat => clause => rewrite_strat(strat, clause),
  )
  t2stdlib_define("rewstrat_id", ret(rewstrategy), @tactics.Strategies::id())
  t2stdlib_define(
    "rewstrat_fail",
    ret(rewstrategy),
    @tactics.Strategies::fail(),
  )
  t2stdlib_define(
    "rewstrat_refl",
    ret(rewstrategy),
    @tactics.Strategies::refl(),
  )
  t2stdlib_define("rewstrat_progress", arrow(rewstrategy, ret(rewstrategy)), s => {
    @tactics.Strategies::progress(s)
  })
  t2stdlib_define(
    "rewstrat_seq",
    arrow(rewstrategy, arrow(rewstrategy, ret(rewstrategy))),
    s1 => s2 => @tactics.Strategies::seq(s1, s2),
  )
  t2stdlib_define("rewstrat_seqs", arrow(list(rewstrategy), ret(rewstrategy)), l => {
    @tactics.Strategies::seqs(l)
  })
  t2stdlib_define(
    "rewstrat_choice",
    arrow(rewstrategy, arrow(rewstrategy, ret(rewstrategy))),
    s1 => s2 => @tactics.Strategies::choice(s1, s2),
  )
  t2stdlib_define(
    "rewstrat_choices",
    arrow(list(rewstrategy), ret(rewstrategy)),
    l => @tactics.Strategies::choices(l),
  )
  t2stdlib_define("rewstrat_try", arrow(rewstrategy, ret(rewstrategy)), s => {
    @tactics.Strategies::try_(s)
  })
  t2stdlib_define("rewstrat_fix", arrow(closure, tac(rewstrategy)), f => {
    RewriteStrats::fix(f)
  })
  t2stdlib_define("rewstrat_any", arrow(rewstrategy, ret(rewstrategy)), s => {
    @tactics.Strategies::any(s)
  })
  t2stdlib_define("rewstrat_repeat", arrow(rewstrategy, ret(rewstrategy)), s => {
    @tactics.Strategies::repeat(s)
  })
  t2stdlib_define(
    "rewstrat_one_subterm",
    arrow(rewstrategy, ret(rewstrategy)),
    s => @tactics.Strategies::one_subterm(s),
  )
  t2stdlib_define(
    "rewstrat_all_subterms",
    arrow(rewstrategy, ret(rewstrategy)),
    s => @tactics.Strategies::all_subterms(s),
  )
  t2stdlib_define("rewstrat_bottomup", arrow(rewstrategy, ret(rewstrategy)), s => {
    @tactics.Strategies::bottomup(s)
  })
  t2stdlib_define("rewstrat_topdown", arrow(rewstrategy, ret(rewstrategy)), s => {
    @tactics.Strategies::topdown(s)
  })
  t2stdlib_define("rewstrat_innermost", arrow(rewstrategy, ret(rewstrategy)), s => {
    @tactics.Strategies::innermost(s)
  })
  t2stdlib_define("rewstrat_outermost", arrow(rewstrategy, ret(rewstrategy)), s => {
    @tactics.Strategies::outermost(s)
  })
  t2stdlib_define("rewstrat_hints", arrow(ident, ret(rewstrategy)), i => {
    RewriteStrats::hints(i)
  })
  t2stdlib_define("rewstrat_old_hints", arrow(ident, ret(rewstrategy)), i => {
    RewriteStrats::old_hints(i)
  })
  t2stdlib_define(
    "rewstrat_one_lemma",
    arrow(preterm, arrow(bool, ret(rewstrategy))),
    c => l2r => RewriteStrats::one_lemma(c, l2r),
  )
  t2stdlib_define("rewstrat_lemmas", arrow(list(preterm), ret(rewstrategy)), cs => {
    RewriteStrats::lemmas(cs)
  })
  t2stdlib_define("rewstrat_fold", arrow(constr, ret(rewstrategy)), c => {
    @tactics.Strategies::fold(c)
  })
  t2stdlib_define("rewstrat_eval", arrow(reduction, ret(rewstrategy)), r => {
    @tactics.Strategies::reduce(r)
  })
  t2stdlib_define("rewstrat_matches", arrow(pattern, ret(rewstrategy)), p => {
    @tactics.Strategies::matches(p)
  })
  t2stdlib_define(
    "rewstrat_tactic",
    arrow(
      fun3(constr, constr, option(constr), t2stdlib_rewrite_result),
      ret(rewstrategy),
    ),
    f => wrap_tactic_call(f),
  )
  t2stdlib_define(
    "tac_inversion",
    arrow(
      t2stdlib_inversion_kind,
      arrow(
        t2stdlib_destruction_arg,
        arrow(option(intro_pattern), arrow(option(list(ident)), tac(unit))),
      ),
    ),
    knd => arg => pat => ids => inversion(knd, arg, pat, ids),
  )
}

///|
fn t2stdlib_tac_intro(
  id : String?,
  mv : @proofs.MoveLocation[String]?,
) -> @engine.Tactic[Unit] {
  let mv = mv.unwrap_or(MoveLast)
  @tactics.intro_move(id, mv)
}

///|
/// Tactics from coretactics
fn init_tac2stdlib_4() -> Unit {
  t2stdlib_define("tac_reflexivity", arrow(unit, tac(unit)), _ => {
    @tactics.intros_reflexivity()
  })
  t2stdlib_define(
    "tac_move",
    arrow(ident, arrow(t2stdlib_move_location, tac(unit))),
    id => mv => @tactics.move_hyp(id, mv),
  )
  t2stdlib_define(
    "tac_intro",
    arrow(option(ident), arrow(option(t2stdlib_move_location), tac(unit))),
    id => mv => t2stdlib_tac_intro(id, mv),
  )
  //
  // TACTIC EXTEND exact
  //   [ "exact" casted_constr(c) ] -> [ Tactics.exact_no_check c ]
  // END
  //
  t2stdlib_define("tac_assumption", arrow(unit, tac(unit)), _ => {
    @tactics.assumption()
  })
  t2stdlib_define("tac_eassumption", arrow(unit, tac(unit)), _ => {
    @tactics.e_assumption()
  })
  t2stdlib_define("tac_transitivity", arrow(constr, tac(unit)), c => {
    @tactics.intros_transitivity(Some(c))
  })
  t2stdlib_define("tac_etransitivity", arrow(unit, tac(unit)), _ => {
    @tactics.intros_transitivity(None)
  })
  t2stdlib_define("tac_cut", arrow(constr, tac(unit)), c => @tactics.cut(c))
  t2stdlib_define("tac_left", arrow(bool, arrow(bindings, tac(unit))), ev => {
    bnd => left_with_bindings(ev, bnd)
  })
  t2stdlib_define("tac_right", arrow(bool, arrow(bindings, tac(unit))), ev => {
    bnd => right_with_bindings(ev, bnd)
  })
  t2stdlib_define("tac_introsuntil", arrow(qhyp, tac(unit)), h => {
    @tactics.intros_until(h)
  })
  t2stdlib_define("tac_exactnocheck", arrow(constr, tac(unit)), c => {
    @tactics.exact_no_check(c)
  })
  t2stdlib_define("tac_vmcastnocheck", arrow(constr, tac(unit)), c => {
    @tactics.vm_cast_no_check(c)
  })
  t2stdlib_define("tac_nativecastnocheck", arrow(constr, tac(unit)), c => {
    @tactics.native_cast_no_check(c)
  })
  t2stdlib_define("tac_constructor", arrow(bool, tac(unit)), ev => {
    @tactics.any_constructor(ev, None)
  })
  t2stdlib_define(
    "tac_constructorn",
    arrow(bool, arrow(int, arrow(bindings, tac(unit)))),
    ev => n => bnd => constructor_tac(ev, None, n, bnd),
  )
  t2stdlib_define(
    "tac_specialize",
    arrow(constr_with_bindings, arrow(option(intro_pattern), tac(unit))),
    c => pat => specialize(c, pat),
  )
  t2stdlib_define("tac_symmetry", arrow(t2stdlib_clause, tac(unit)), cl => {
    symmetry(cl)
  })
  t2stdlib_define("tac_split", arrow(bool, arrow(bindings, tac(unit))), ev => {
    bnd => split_with_bindings(ev, bnd)
  })
  t2stdlib_define("tac_rename", arrow(list(pair(ident, ident)), tac(unit)), l => {
    @tactics.rename_hyp(l)
  })
  t2stdlib_define("tac_revert", arrow(list(ident), tac(unit)), l => {
    @tactics.revert(l)
  })
  t2stdlib_define("tac_admit", arrow(unit, tac(unit)), _ => @engine.give_up())
  t2stdlib_define("tac_fix", arrow(ident, arrow(int, tac(unit))), id => {
    n => @tactics.fix(id, n)
  })
  t2stdlib_define("tac_cofix", arrow(ident, tac(unit)), id => @tactics.cofix(id))
  t2stdlib_define("tac_clear", arrow(list(ident), tac(unit)), l => {
    @tactics.clear(l)
  })
  t2stdlib_define("tac_keep", arrow(list(ident), tac(unit)), l => {
    @tactics.keep(l)
  })
  t2stdlib_define("tac_clearbody", arrow(list(ident), tac(unit)), l => {
    @tactics.clear_body(l)
  })
}

///|
/// Tactics from extratactics
fn init_tac2stdlib_5() -> Unit {
  t2stdlib_define(
    "tac_discriminate",
    arrow(bool, arrow(option(t2stdlib_destruction_arg), tac(unit))),
    ev => arg => discriminate(ev, arg),
  )
  t2stdlib_define(
    "tac_injection",
    arrow(
      bool,
      arrow(
        option(t2stdlib_intro_patterns),
        arrow(option(t2stdlib_destruction_arg), tac(unit)),
      ),
    ),
    ev => ipat => arg => injection(ev, ipat, arg),
  )
  t2stdlib_define("tac_absurd", arrow(constr, tac(unit)), c => {
    @tactics.absurd(c)
  })
  t2stdlib_define(
    "tac_contradiction",
    arrow(option(constr_with_bindings), tac(unit)),
    c => contradiction(c),
  )
  t2stdlib_define(
    "tac_autorewrite",
    arrow(
      bool,
      arrow(
        option(thunk(unit)),
        arrow(list(ident), arrow(t2stdlib_clause, tac(unit))),
      ),
    ),
    all => by => ids => cl => autorewrite(all~, forward=true, by, ids, cl),
  )
  t2stdlib_define(
    "tac_autorewrite_backward",
    arrow(
      bool,
      arrow(
        option(thunk(unit)),
        arrow(list(ident), arrow(t2stdlib_clause, tac(unit))),
      ),
    ),
    all => by => ids => cl => autorewrite(all~, forward=false, by, ids, cl),
  )
  t2stdlib_define("tac_subst", arrow(list(ident), tac(unit)), l => {
    @tactics.subst(l)
  })
  t2stdlib_define("tac_substall", arrow(unit, tac(unit)), _ => {
    @engine.tcl_bind(@engine.tcl_unit(()), _ => @tactics.subst_all())
  })
}

///|
/// Auto
fn init_tac2stdlib_6() -> Unit {
  t2stdlib_define(
    "tac_trivial",
    arrow(
      t2stdlib_debug,
      arrow(list(reference), arrow(option(list(ident)), tac(unit))),
    ),
    debug => lems => dbs => trivial(debug, lems, dbs),
  )
  t2stdlib_define(
    "tac_eauto",
    arrow(
      t2stdlib_debug,
      arrow(
        option(int),
        arrow(list(reference), arrow(option(list(ident)), tac(unit))),
      ),
    ),
    debug => n => lems => dbs => eauto(debug, n, lems, dbs),
  )
  t2stdlib_define(
    "tac_auto",
    arrow(
      t2stdlib_debug,
      arrow(
        option(int),
        arrow(list(reference), arrow(option(list(ident)), tac(unit))),
      ),
    ),
    debug => n => lems => dbs => auto(debug, n, lems, dbs),
  )
  t2stdlib_define(
    "tac_typeclasses_eauto",
    arrow(
      option(t2stdlib_strategy),
      arrow(option(int), arrow(option(list(ident)), tac(unit))),
    ),
    strategy => depth => dbs => typeclasses_eauto(strategy, depth, dbs),
  )
  t2stdlib_define("tac_resolve_tc", arrow(constr, tac(unit)), c => {
    @tactics.resolve_tc(c)
  })
  t2stdlib_define("tac_unify", arrow(constr, arrow(constr, tac(unit))), x => {
    y => tactics_unify(x, y)
  })
}

///|
/// Tactics for [Ltac2/TransparentState.v].
fn init_tac2stdlib_7() -> Unit {
  t2stdlib_define(
    "empty_transparent_state",
    ret(transparent_state),
    @kernel.transparent_state_empty,
  )
  t2stdlib_define(
    "full_transparent_state",
    ret(transparent_state),
    @kernel.transparent_state_full,
  )
  t2stdlib_define(
    "current_transparent_state",
    arrow(unit, tac(transparent_state)),
    _ => current_transparent_state(),
  )
  t2stdlib_define(
    "union_transparent_state",
    arrow(transparent_state, arrow(transparent_state, ret(transparent_state))),
    ts1 => {
      ts2 => {
        tr_var: ts1.tr_var.union(ts2.tr_var),
        tr_cst: ts1.tr_cst.union(ts2.tr_cst),
        tr_prj: ts1.tr_prj.union(ts2.tr_prj),
      }
    },
  )
  t2stdlib_define(
    "inter_transparent_state",
    arrow(transparent_state, arrow(transparent_state, ret(transparent_state))),
    ts1 => {
      ts2 => {
        tr_var: ts1.tr_var.inter(ts2.tr_var),
        tr_cst: ts1.tr_cst.inter(ts2.tr_cst),
        tr_prj: ts1.tr_prj.inter(ts2.tr_prj),
      }
    },
  )
  t2stdlib_define(
    "diff_transparent_state",
    arrow(transparent_state, arrow(transparent_state, ret(transparent_state))),
    ts1 => {
      ts2 => {
        tr_var: ts1.tr_var.diff(ts2.tr_var),
        tr_cst: ts1.tr_cst.diff(ts2.tr_cst),
        tr_prj: ts1.tr_prj.diff(ts2.tr_prj),
      }
    },
  )
  t2stdlib_define(
    "add_constant_transparent_state",
    arrow(constant, arrow(transparent_state, ret(transparent_state))),
    c => {
      ts => {
        tr_var: ts.tr_var,
        tr_cst: ts.tr_cst.add(c.canonical),
        tr_prj: ts.tr_prj,
      }
    },
  )
  t2stdlib_define(
    "add_proj_transparent_state",
    arrow(projection, arrow(transparent_state, ret(transparent_state))),
    p => {
      ts => {
        tr_var: ts.tr_var,
        tr_cst: ts.tr_cst,
        tr_prj: ts.tr_prj.add(p.repr),
      }
    },
  )
  t2stdlib_define(
    "add_var_transparent_state",
    arrow(ident, arrow(transparent_state, ret(transparent_state))),
    v => {
      ts => { tr_var: ts.tr_var.add(v), tr_cst: ts.tr_cst, tr_prj: ts.tr_prj, }
    },
  )
  t2stdlib_define(
    "remove_constant_transparent_state",
    arrow(constant, arrow(transparent_state, ret(transparent_state))),
    c => {
      ts => {
        tr_var: ts.tr_var,
        tr_cst: ts.tr_cst.remove(c.canonical),
        tr_prj: ts.tr_prj,
      }
    },
  )
  t2stdlib_define(
    "remove_proj_transparent_state",
    arrow(projection, arrow(transparent_state, ret(transparent_state))),
    p => {
      ts => {
        tr_var: ts.tr_var,
        tr_cst: ts.tr_cst,
        tr_prj: ts.tr_prj.remove(p.repr),
      }
    },
  )
  t2stdlib_define(
    "remove_var_transparent_state",
    arrow(ident, arrow(transparent_state, ret(transparent_state))),
    v => {
      ts => {
        tr_var: ts.tr_var.remove(v),
        tr_cst: ts.tr_cst,
        tr_prj: ts.tr_prj,
      }
    },
  )
  t2stdlib_define(
    "mem_constant_transparent_state",
    arrow(constant, arrow(transparent_state, ret(bool))),
    c => ts => ts.tr_cst.mem(c.canonical),
  )
  t2stdlib_define(
    "mem_proj_transparent_state",
    arrow(projection, arrow(transparent_state, ret(bool))),
    p => ts => ts.tr_prj.mem(p.repr),
  )
  t2stdlib_define(
    "mem_var_transparent_state",
    arrow(ident, arrow(transparent_state, ret(bool))),
    v => ts => ts.tr_var.mem(v),
  )
  t2stdlib_define(
    "with_strategy",
    arrow(
      strategy_level,
      arrow(list(reference), arrow(thunk(valexpr), tac(valexpr))),
    ),
    lvl => ql => tac => with_strategy(lvl, ql, tac),
  )
}

// Tactics around Evarconv unification (in [Ltac2/Unification.v]).

///|
fn t2stdlib_to_conv_pb(v : Valexpr) -> @kernel.ConvPb {
  match to_int(v) {
    0 => CONV
    1 => CUMUL
    _ => abort("Tac2stdlib.to_conv_pb: assertion failed")
  }
}

///|
fn init_tac2stdlib_8() -> Unit {
  t2stdlib_define(
    "infer_conv",
    arrow_conv(
      t2stdlib_to_conv_pb,
      arrow(transparent_state, arrow(constr, arrow(constr, tac(bool)))),
    ),
    pb => {
      ts => {
        c1 => {
          c2 => {
            pf_apply((env, sigma) => {
              match @pretyping.infer_conv(pb~, ts~, env, sigma, c1, c2) {
                Some(sigma) =>
                  @engine.tcl_then(
                    @engine.PvUnsafe::tcl_evars(sigma),
                    @engine.tcl_unit(true),
                  )
                None => @engine.tcl_unit(false)
              }
            })
          }
        }
      }
    },
  )
  t2stdlib_define(
    "evarconv_unify",
    arrow(transparent_state, arrow(constr, arrow(constr, tac(unit)))),
    state => x => y => evarconv_unify(state, x, y),
  )
  t2stdlib_define(
    "congruence",
    arrow(option(int), arrow(option(list(constr)), tac(unit))),
    n => l => congruence(n, l),
  )
  t2stdlib_define(
    "simple_congruence",
    arrow(option(int), arrow(option(list(constr)), tac(unit))),
    n => l => simple_congruence(n, l),
  )
  t2stdlib_define("f_equal", arrow(unit, tac(unit)), _ => f_equal())
}
