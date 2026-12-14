// Port of plugins/ltac/tacsubst.ml: substitution of tactics at module
// closing time.
//
// Deviations:
// * Substitution functions cannot raise (they are the [subst_function]s of
//   library objects and the generic-argument substitutions of [Gensubst]):
//   an error raised by [Patternops.subst_uninstantiated_pattern] (in
//   [subst_glob_constr_or_pattern]) or by [Detyping.subst_glob_constr] (in
//   [subst_glob_constr_and_expr]) aborts, as in src/tactics/hints_part3.mbt.
// * The [tacexpr] positions of glob tactics ([TacAssert], [TacRewrite],
//   [Tacexp]) are the boxes [GTacexpr(_)] (see tacexpr.mbt).
// * [subst_genarg] traverses composite generic arguments with
//   [GenericArgument::view] and rebuilds them with [Genarg::list_of_genargs]
//   / [opt_of_genarg] / [pair_of_genargs] (OCaml: [in_gen]/[out_gen] with
//   the composite witnesses).
// * The registrations of the [let () = ...] block run in [fn init].
// * Private helpers carry the prefix [tsub_].
// * Sub-terms are substituted in the order OCaml evaluates them (constructor
//   arguments right to left, [let]s first): the order in which the
//   [Gensubst] functions run and the first abort raised.

// For generic arguments, we declare and store substitutions in a table.

///|
/// [subst_quantified_hypothesis _ x]
fn tsub_subst_quantified_hypothesis(
  _subst : @kernel.Substitution,
  x : @proofs.QuantifiedHypothesis,
) -> @proofs.QuantifiedHypothesis {
  x
}

///|
/// [subst_declared_or_quantified_hypothesis _ x]
fn tsub_subst_declared_or_quantified_hypothesis(
  _subst : @kernel.Substitution,
  x : @proofs.QuantifiedHypothesis,
) -> @proofs.QuantifiedHypothesis {
  x
}

///|
/// [subst_glob_constr_and_expr subst c]
pub fn subst_glob_constr_and_expr(
  subst : @kernel.Substitution,
  c : @interp.GlobConstrAndExpr,
) -> @interp.GlobConstrAndExpr {
  let (c, e) = c
  let c = @pretyping.subst_glob_constr(@library.Global::env(), subst, c) catch {
    e =>
      abort(
        "Tacsubst: substitution of a term failed: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
  (c, e)
}

///|
/// [subst_glob_constr] (shortening)
fn tsub_subst_glob_constr(
  subst : @kernel.Substitution,
  c : @interp.GlobConstrAndExpr,
) -> @interp.GlobConstrAndExpr {
  subst_glob_constr_and_expr(subst, c)
}

///|
/// [subst_binding subst]
fn tsub_subst_binding(
  subst : @kernel.Substitution,
  b : @lib.CAst[(@proofs.QuantifiedHypothesis, @interp.GlobConstrAndExpr)],
) -> @lib.CAst[(@proofs.QuantifiedHypothesis, @interp.GlobConstrAndExpr)] {
  b.map(bc => {
    let (b, c) = bc
    let c = tsub_subst_glob_constr(subst, c)
    (tsub_subst_quantified_hypothesis(subst, b), c)
  })
}

///|
/// [subst_bindings subst]
fn tsub_subst_bindings(
  subst : @kernel.Substitution,
  b : @proofs.Bindings[@interp.GlobConstrAndExpr],
) -> @proofs.Bindings[@interp.GlobConstrAndExpr] {
  match b {
    NoBindings => NoBindings
    ImplicitBindings(l) =>
      ImplicitBindings(l.map(c => tsub_subst_glob_constr(subst, c)))
    ExplicitBindings(l) =>
      ExplicitBindings(l.map(b => tsub_subst_binding(subst, b)))
  }
}

///|
/// [subst_glob_with_bindings subst c]
pub fn subst_glob_with_bindings(
  subst : @kernel.Substitution,
  c : @proofs.WithBindings[@interp.GlobConstrAndExpr],
) -> @proofs.WithBindings[@interp.GlobConstrAndExpr] {
  let (c, bl) = c
  let bl = tsub_subst_bindings(subst, bl)
  (tsub_subst_glob_constr(subst, c), bl)
}

///|
/// [subst_glob_with_bindings_arg subst (clear, c)]
fn tsub_subst_glob_with_bindings_arg(
  subst : @kernel.Substitution,
  cc : WithBindingsArg[@interp.GlobConstrAndExpr],
) -> WithBindingsArg[@interp.GlobConstrAndExpr] {
  let (clear, c) = cc
  (clear, subst_glob_with_bindings(subst, c))
}

///|
/// The glob intro patterns.
type TsubIntroPattern = @lib.CAst[
  @proofs.IntroPatternExpr[@interp.GlobConstrAndExpr],
]

///|
/// [subst_intro_pattern subst]
fn tsub_subst_intro_pattern(
  subst : @kernel.Substitution,
  p : TsubIntroPattern,
) -> TsubIntroPattern {
  p.map(x => {
    match x {
      IntroAction(p) => IntroAction(tsub_subst_intro_pattern_action(subst, p))
      IntroNaming(_) | IntroForthcoming(_) => x
    }
  })
}

///|
/// [subst_intro_pattern_action subst]
fn tsub_subst_intro_pattern_action(
  subst : @kernel.Substitution,
  p : @proofs.IntroPatternActionExpr[@interp.GlobConstrAndExpr],
) -> @proofs.IntroPatternActionExpr[@interp.GlobConstrAndExpr] {
  match p {
    IntroApplyOn(t, pat) => {
      let pat = tsub_subst_intro_pattern(subst, pat)
      IntroApplyOn(
        @lib.CAst::make(loc?=t.loc, tsub_subst_glob_constr(subst, t.v)),
        pat,
      )
    }
    IntroOrAndPattern(l) =>
      IntroOrAndPattern(tsub_subst_intro_or_and_pattern(subst, l))
    IntroInjection(l) =>
      IntroInjection(l.map(p => tsub_subst_intro_pattern(subst, p)))
    IntroWildcard | IntroRewrite(_) => p
  }
}

///|
/// [subst_intro_or_and_pattern subst]
fn tsub_subst_intro_or_and_pattern(
  subst : @kernel.Substitution,
  p : @proofs.OrAndIntroPatternExpr[@interp.GlobConstrAndExpr],
) -> @proofs.OrAndIntroPatternExpr[@interp.GlobConstrAndExpr] {
  match p {
    IntroAndPattern(l) =>
      IntroAndPattern(l.map(p => tsub_subst_intro_pattern(subst, p)))
    IntroOrPattern(ll) =>
      IntroOrPattern(
        ll.map(l => l.map(p => tsub_subst_intro_pattern(subst, p))),
      )
  }
}

///|
/// [subst_destruction_arg subst]
fn tsub_subst_destruction_arg(
  subst : @kernel.Substitution,
  x : @tactics.DestructionArg[@proofs.WithBindings[@interp.GlobConstrAndExpr]],
) -> @tactics.DestructionArg[@proofs.WithBindings[@interp.GlobConstrAndExpr]] {
  match x {
    (clear, ElimOnConstr(c)) =>
      (clear, ElimOnConstr(subst_glob_with_bindings(subst, c)))
    (_, ElimOnAnonHyp(_)) => x
    (_, ElimOnIdent(_)) => x
  }
}

///|
/// [subst_and_short_name f (c, n)]
fn[A, B, N] tsub_subst_and_short_name(f : (A) -> B, cn : (A, N?)) -> (B, N?) {
  // assert (n=None); since tacdef are strictly globalized
  (f(cn.0), None)
}

///|
/// [subst_located f] (= [Loc.map f])
fn[A, B] tsub_subst_located(f : (A) -> B, x : (@lib.Loc?, A)) -> (@lib.Loc?, B) {
  (x.0, f(x.1))
}

///|
/// [subst_reference subst]
fn tsub_subst_reference(subst : @kernel.Substitution, r : GRef) -> GRef {
  @pretyping.or_var_map(
    x => tsub_subst_located(kn => @kernel.subst_kn(subst, kn), x),
    r,
  )
}

// CSC: subst_global_reference is used "only" for RefArgType, that propagates
// to the syntactic non-terminals "global", used in commands such as Print.
// It is also used for non-evaluable references.

///|
/// [subst_global_reference subst]
fn tsub_subst_global_reference(
  subst : @kernel.Substitution,
  r : @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)],
) -> @pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)] {
  @pretyping.or_var_map(
    x => tsub_subst_located(gr => @library.subst_global_reference(subst, gr), x),
    r,
  )
}

///|
/// [subst_evaluable subst]
fn tsub_subst_evaluable(subst : @kernel.Substitution, c : GCst) -> GCst {
  let subst_eval_ref = (r : @pretyping.EvaluableRef) => {
    @pretyping.subst_evaluable_reference(subst, r)
  }
  @pretyping.or_var_map(x => tsub_subst_and_short_name(subst_eval_ref, x), c)
}

///|
/// [subst_constr_with_occurrences subst (l, c)]
fn tsub_subst_constr_with_occurrences(
  subst : @kernel.Substitution,
  lc : (@pretyping.OccurrencesGen[GOccvar], GTrm),
) -> (@pretyping.OccurrencesGen[GOccvar], GTrm) {
  (lc.0, tsub_subst_glob_constr(subst, lc.1))
}

///|
/// [subst_glob_constr_or_pattern subst (bvars, c, p)]
fn tsub_subst_glob_constr_or_pattern(
  subst : @kernel.Substitution,
  pc : GPat,
) -> GPat {
  let (bvars, c, p) = pc
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let p = @pretyping.subst_uninstantiated_pattern(env, sigma, subst, p) catch {
    e =>
      abort(
        "Tacsubst: substitution of a pattern failed: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
  (bvars, tsub_subst_glob_constr(subst, c), p)
}

///|
/// [subst_glob_red_expr subst r]
pub fn subst_glob_red_expr(
  subst : @kernel.Substitution,
  r : @tactics.GlobRedExpr,
) -> @tactics.GlobRedExpr {
  @tactics.map_red_expr_gen(
    c => tsub_subst_glob_constr(subst, c),
    c => tsub_subst_evaluable(subst, c),
    c => tsub_subst_glob_constr(subst, c),
    u => @tactics.subst_user_red_expr(subst, u),
    r,
  )
}

///|
/// [subst_raw_may_eval subst]
fn tsub_subst_raw_may_eval(
  subst : @kernel.Substitution,
  m : MayEval[
    GTrm,
    GCst,
    GTrm,
    GOccvar,
    @tactics.UserRedExpr[@pretyping.GLevel],
  ],
) -> MayEval[GTrm, GCst, GTrm, GOccvar, @tactics.UserRedExpr[@pretyping.GLevel]] {
  match m {
    ConstrEval(r, c) => {
      let c = tsub_subst_glob_constr(subst, c)
      ConstrEval(subst_glob_red_expr(subst, r), c)
    }
    ConstrContext(locid, c) =>
      ConstrContext(locid, tsub_subst_glob_constr(subst, c))
    ConstrTypeOf(c) => ConstrTypeOf(tsub_subst_glob_constr(subst, c))
    ConstrTerm(c) => ConstrTerm(tsub_subst_glob_constr(subst, c))
  }
}

///|
/// [subst_match_pattern subst]
fn tsub_subst_match_pattern(
  subst : @kernel.Substitution,
  m : MatchPattern[GPat],
) -> MatchPattern[GPat] {
  match m {
    Subterm(ido, pc) =>
      Subterm(ido, tsub_subst_glob_constr_or_pattern(subst, pc))
    Term(pc) => Term(tsub_subst_glob_constr_or_pattern(subst, pc))
  }
}

///|
/// [subst_match_goal_hyps subst]
fn tsub_subst_match_goal_hyps(
  subst : @kernel.Substitution,
  l : @list.List[MatchContextHyps[GPat]],
) -> @list.List[MatchContextHyps[GPat]] {
  match l {
    More(Hyp(locs, mp), tail=tl) => {
      // OCaml evaluates the operands of [::] right to left.
      let tl = tsub_subst_match_goal_hyps(subst, tl)
      tl.prepend(Hyp(locs, tsub_subst_match_pattern(subst, mp)))
    }
    More(Def(locs, mv, mp), tail=tl) => {
      let tl = tsub_subst_match_goal_hyps(subst, tl)
      let mp = tsub_subst_match_pattern(subst, mp)
      let mv = tsub_subst_match_pattern(subst, mv)
      tl.prepend(Def(locs, mv, mp))
    }
    Empty => @list.List([])
  }
}

///|
/// Option.map (subst_tactic subst) on a [tacexpr] box.
fn tsub_subst_tacexpr(subst : @kernel.Substitution, t : GTacexpr) -> GTacexpr {
  GTacexpr(subst_tactic(subst, t.0))
}

///|
/// [subst_atomic subst t]
fn tsub_subst_atomic(
  subst : @kernel.Substitution,
  t : GlobAtomicTacticExpr,
) -> GlobAtomicTacticExpr {
  match t {
    // Basic tactics
    TacIntroPattern(ev, l) =>
      TacIntroPattern(ev, l.map(p => tsub_subst_intro_pattern(subst, p)))
    TacApply(a, ev, cb, cl) => {
      let cl = cl.map(x => {
        (x.0, x.1.map(p => tsub_subst_intro_pattern(subst, p)))
      })
      TacApply(
        a,
        ev,
        cb.map(c => tsub_subst_glob_with_bindings_arg(subst, c)),
        cl,
      )
    }
    TacElim(ev, cb, cbo) => {
      let cbo = cbo.map(c => subst_glob_with_bindings(subst, c))
      TacElim(ev, tsub_subst_glob_with_bindings_arg(subst, cb), cbo)
    }
    TacCase(ev, cb) => TacCase(ev, tsub_subst_glob_with_bindings_arg(subst, cb))
    TacMutualFix(id, n, l) =>
      TacMutualFix(
        id,
        n,
        l.map(x => {
          let (id, n, c) = x
          (id, n, tsub_subst_glob_constr(subst, c))
        }),
      )
    TacMutualCofix(id, l) =>
      TacMutualCofix(id, l.map(x => (x.0, tsub_subst_glob_constr(subst, x.1))))
    TacAssert(ev, b, otac, na, c) => {
      let c = tsub_subst_glob_constr(subst, c)
      TacAssert(
        ev,
        b,
        otac.map(o => o.map(t => tsub_subst_tacexpr(subst, t))),
        na,
        c,
      )
    }
    TacGeneralize(cl) =>
      TacGeneralize(
        cl.map(x => (tsub_subst_constr_with_occurrences(subst, x.0), x.1)),
      )
    TacLetTac(ev, id, c, clp, b, eqpat) =>
      TacLetTac(ev, id, tsub_subst_glob_constr(subst, c), clp, b, eqpat)

    // Derived basic tactics
    TacInductionDestruct(isrec, ev, (l, el)) => {
      let l2 = l.map(x => {
        let (c, ids, cls) = x
        (tsub_subst_destruction_arg(subst, c), ids, cls)
      })
      let el2 = el.map(c => subst_glob_with_bindings(subst, c))
      TacInductionDestruct(isrec, ev, (l2, el2))
    }

    // Conversion
    TacReduce(r, cl) => TacReduce(subst_glob_red_expr(subst, r), cl)
    TacChange(check, op, c, cl) => {
      let c = tsub_subst_glob_constr(subst, c)
      TacChange(check, op.map(c => tsub_subst_glob_constr(subst, c)), c, cl)
    }

    // Equality and inversion
    TacRewrite(ev, l, cl, by) => {
      let by = by.map(t => tsub_subst_tacexpr(subst, t))
      TacRewrite(
        ev,
        l.map(x => {
          let (b, m, c) = x
          (b, m, tsub_subst_glob_with_bindings_arg(subst, c))
        }),
        cl,
        by,
      )
    }
    TacInversion(DepInversion(k, c, l), hyp) =>
      TacInversion(
        DepInversion(k, c.map(c => tsub_subst_glob_constr(subst, c)), l),
        hyp,
      )
    TacInversion(NonDepInversion(_), _) => t
    TacInversion(InversionUsing(c, cl), hyp) =>
      TacInversion(InversionUsing(tsub_subst_glob_constr(subst, c), cl), hyp)
  }
}

///|
/// [subst_tactic subst t]
pub fn subst_tactic(
  subst : @kernel.Substitution,
  t : GlobTacticExpr,
) -> GlobTacticExpr {
  t.map(x => tsub_subst_tactic_r(subst, x))
}

///|
/// The body of the [CAst.map] of [subst_tactic].
fn tsub_subst_tactic_r(
  subst : @kernel.Substitution,
  t : GlobTacticExprR,
) -> GlobTacticExprR {
  let sub = (t : GlobTacticExpr) => subst_tactic(subst, t)
  match t {
    TacAtom(t) => TacAtom(tsub_subst_atomic(subst, t))
    TacFun(tacfun) => TacFun(tsub_subst_tactic_fun(subst, tacfun))
    TacLetIn(r, l, u) => {
      let l = l.map(x => (x.0, tsub_subst_tacarg(subst, x.1)))
      TacLetIn(r, l, sub(u))
    }
    TacMatchGoal(lz, lr, lmr) =>
      TacMatchGoal(lz, lr, tsub_subst_match_rule(subst, lmr))
    TacMatch(lz, c, lmr) => {
      let lmr = tsub_subst_match_rule(subst, lmr)
      TacMatch(lz, sub(c), lmr)
    }
    TacId(_) | TacFail(_, _, _) => t
    TacProgress(tac) => TacProgress(sub(tac))
    TacAbstract(tac, s) => TacAbstract(sub(tac), s)
    TacThen(t1, t2) => {
      let t2 = sub(t2)
      TacThen(sub(t1), t2)
    }
    TacDispatch(tl) => TacDispatch(tl.map(sub))
    TacExtendTac(tf, t, tl) => {
      let tl = tl.map(sub)
      let t = sub(t)
      TacExtendTac(tf.map(sub), t, tl)
    }
    TacThens(t, tl) => {
      let tl = tl.map(sub)
      TacThens(sub(t), tl)
    }
    TacThens3parts(t1, tf, t2, tl) => {
      let tl = tl.map(sub)
      let t2 = sub(t2)
      let tf = tf.map(sub)
      TacThens3parts(sub(t1), tf, t2, tl)
    }
    TacDo(n, tac) => TacDo(n, sub(tac))
    TacTimeout(n, tac) => TacTimeout(n, sub(tac))
    TacTime(s, tac) => TacTime(s, sub(tac))
    TacTry(tac) => TacTry(sub(tac))
    TacRepeat(tac) => TacRepeat(sub(tac))
    TacOr(tac1, tac2) => {
      let tac2 = sub(tac2)
      TacOr(sub(tac1), tac2)
    }
    TacOnce(tac) => TacOnce(sub(tac))
    TacExactlyOnce(tac) => TacExactlyOnce(sub(tac))
    TacIfThenCatch(tac, tact, tace) => {
      let tace = sub(tace)
      let tact = sub(tact)
      TacIfThenCatch(sub(tac), tact, tace)
    }
    TacOrelse(tac1, tac2) => {
      let tac2 = sub(tac2)
      TacOrelse(sub(tac1), tac2)
    }
    TacFirst(l) => TacFirst(l.map(sub))
    TacSolve(l) => TacSolve(l.map(sub))
    TacArg(a) => TacArg(tsub_subst_tacarg(subst, a))
    TacSelect(s, tac) => TacSelect(s, sub(tac))

    // For extensions
    TacAlias(s, l) => {
      let s = @kernel.subst_kn(subst, s)
      TacAlias(s, l.map(a => tsub_subst_tacarg(subst, a)))
    }
    TacML(opn, l) => TacML(opn, l.map(a => tsub_subst_tacarg(subst, a)))
  }
}

///|
/// [subst_tactic_fun subst (var, body)]
fn tsub_subst_tactic_fun(
  subst : @kernel.Substitution,
  f : GenTacticFunAst[
    GTrm,
    GTrm,
    GPat,
    GTrm,
    GCst,
    GRef,
    GNam,
    GOccvar,
    GTacexpr,
    @pretyping.GLevel,
  ],
) -> GenTacticFunAst[
  GTrm,
  GTrm,
  GPat,
  GTrm,
  GCst,
  GRef,
  GNam,
  GOccvar,
  GTacexpr,
  @pretyping.GLevel,
] {
  (f.0, subst_tactic(subst, f.1))
}

///|
/// [subst_tacarg subst]
fn tsub_subst_tacarg(
  subst : @kernel.Substitution,
  a : GlobTacticArg,
) -> GlobTacticArg {
  match a {
    Reference(r) => Reference(tsub_subst_reference(subst, r))
    ConstrMayEval(c) => ConstrMayEval(tsub_subst_raw_may_eval(subst, c))
    TacCall(c) =>
      TacCall(
        @lib.CAst::make(
          loc?=c.loc,
          {
            let (f, l) = c.v
            let l = l.map(a => tsub_subst_tacarg(subst, a))
            (tsub_subst_reference(subst, f), l)
          },
        ),
      )
    TacFreshId(_) => a
    TacPretype(c) => TacPretype(tsub_subst_glob_constr(subst, c))
    TacNumgoals => TacNumgoals
    Tacexp(t) => Tacexp(tsub_subst_tacexpr(subst, t))
    TacGeneric(isquot, arg) => TacGeneric(isquot, subst_genarg(subst, arg))
  }
}

///|
/// [subst_match_rule subst]: reads the rules of a Match Context or a Match.
fn tsub_subst_match_rule(
  subst : @kernel.Substitution,
  l : @list.List[MatchRule[GPat, GlobTacticExpr]],
) -> @list.List[MatchRule[GPat, GlobTacticExpr]] {
  match l {
    More(All(tc), tail=tl) => {
      let tl = tsub_subst_match_rule(subst, tl)
      tl.prepend(All(subst_tactic(subst, tc)))
    }
    More(Pat(rl, mp, tc), tail=tl) => {
      let hyps = tsub_subst_match_goal_hyps(subst, rl)
      let pat = tsub_subst_match_pattern(subst, mp)
      let tl = tsub_subst_match_rule(subst, tl)
      tl.prepend(Pat(hyps, pat, subst_tactic(subst, tc)))
    }
    Empty => @list.List([])
  }
}

///|
/// [subst_genarg subst arg]
pub fn subst_genarg(
  subst : @kernel.Substitution,
  arg : @pretyping.GlobGenericArgument,
) -> @pretyping.GlobGenericArgument {
  match arg.view() {
    GAList(elt, x) =>
      @pretyping.Genarg::list_of_genargs(
        elt,
        x.map(x => subst_genarg(subst, x)),
      )
    GAOpt(elt, x) =>
      match x {
        None => @pretyping.Genarg::opt_of_genarg(elt, None)
        Some(x) =>
          @pretyping.Genarg::opt_of_genarg(elt, Some(subst_genarg(subst, x)))
      }
    GAPair(p, q) => {
      let p = subst_genarg(subst, p)
      let q = subst_genarg(subst, q)
      @pretyping.Genarg::pair_of_genargs(p, q)
    }
    GAExtra(_) => @pretyping.Gensubst::generic_substitute(subst, arg)
  }
}

// Registering

///|
fn init_tacsubst() -> Unit {
  @pretyping.Gensubst::register_subst0(@tactics.wit_int_or_var, (_, v) => v)
  @pretyping.Gensubst::register_subst0(@tactics.wit_nat_or_var, (_, v) => v)
  @pretyping.Gensubst::register_subst0(
    @tactics.wit_ref, tsub_subst_global_reference,
  )
  @pretyping.Gensubst::register_subst0(
    @tactics.wit_smart_global, tsub_subst_global_reference,
  )
  @pretyping.Gensubst::register_subst0(@tactics.wit_pre_ident, (_, v) => v)
  @pretyping.Gensubst::register_subst0(@tactics.wit_ident, (_, v) => v)
  @pretyping.Gensubst::register_subst0(@tactics.wit_hyp, (_, v) => v)
  @pretyping.Gensubst::register_subst0(
    wit_intropattern, tsub_subst_intro_pattern,
  )
  @pretyping.Gensubst::register_subst0(
    wit_simple_intropattern, tsub_subst_intro_pattern,
  )
  @pretyping.Gensubst::register_subst0(wit_tactic, subst_tactic)
  @pretyping.Gensubst::register_constr_subst(wit_ltac_in_term, (s, x) => {
    let (used_ntnvars, tac) = x
    (used_ntnvars, subst_tactic(s, tac))
  })
  @tactics.Gentactic::register_subst(wit_ltac, subst_tactic)
  @pretyping.Gensubst::register_subst0(
    @tactics.wit_constr, tsub_subst_glob_constr,
  )
  @pretyping.Gensubst::register_subst0(@tactics.wit_clause_dft_concl, (_, v) =>
    v)
  @pretyping.Gensubst::register_subst0(@tactics.wit_uconstr, (subst, c) => {
    tsub_subst_glob_constr(subst, c)
  })
  @pretyping.Gensubst::register_subst0(@tactics.wit_open_constr, (subst, c) => {
    tsub_subst_glob_constr(subst, c)
  })
  @pretyping.Gensubst::register_subst0(
    @tactics.wit_red_expr, subst_glob_red_expr,
  )
  @pretyping.Gensubst::register_subst0(
    wit_quant_hyp, tsub_subst_declared_or_quantified_hypothesis,
  )
  @pretyping.Gensubst::register_subst0(wit_bindings, tsub_subst_bindings)
  @pretyping.Gensubst::register_subst0(
    wit_constr_with_bindings, subst_glob_with_bindings,
  )
  @pretyping.Gensubst::register_subst0(
    wit_destruction_arg, tsub_subst_destruction_arg,
  )
}
