// Port of plugins/ltac2/tac2tactics.ml: local reimplementations of tactic
// variants from Rocq, converting the Ltac2 data structures of tac2types.mbt
// into the Tactypes / Locus / Genredexpr types of the lower layers.
//
// Deviations:
// * Names already exported by an earlier module of the package are
//   prefixed: [apply] is [tactics_apply] (Tac2val.apply), [pattern] is
//   [tactics_pattern] (Tac2ffi.pattern), [unify] is [tactics_unify]
//   (Tac2typing_env.unify).
// * The submodule [RewriteStrats] is the empty namespace [RewriteStrats]
//   with the static functions [RewriteStrats::fix], [::hints],
//   [::old_hints], [::one_lemma], [::lemmas].
// * The tactic value [f_equal] is a function of no argument.
// * [Rewrite.strategy] is [@tactics.Strategy], [Rewrite.Result.t] is
//   [@tactics.RewriteResult]; [Redexpr.red_expr] is [@tactics.RedExpr].
// * [Not_found] of [Evarutil.ext_rev_subst] (the reverse substitution given
//   to [Rewrite.Result.subst]) is the [None] of an option.
// * [assert false] aborts.

///|
fn[A] t2tactics_thaw(f : Thunk[A]) -> @engine.Tactic[A] raise {
  f(())
}

///|
fn t2tactics_tactic_infer_flags(with_evar : Bool) -> @pretyping.InferenceFlags {
  {
    use_coercions: true,
    use_typeclasses: @pretyping.UseTypeclasses::UseTC,
    solve_unification_constraints: true,
    fail_evar: !with_evar,
    expand_evars: true,
    program_mode: false,
    poly: @engine.PolyFlags::default(),
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
}

///|
/// FIXME: export a better interface in Tactics
fn[A] t2tactics_delayed_of_tactic(
  tac : @engine.Tactic[A],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, A) raise {
  let (_, pv) = @engine.proofview_init(sigma, @list.List([]))
  let (name, poly) = ("ltac2_delayed", @engine.PolyFlags::default())
  let (c, pv, _, _, _) = @engine.apply(name~, poly~, env, tac, pv)
  let (_, sigma) = @engine.proofview(pv)
  (sigma, c)
}

///|
fn[A] t2tactics_delayed_of_thunk(
  _r : FfiRepr[A],
  tac : Thunk[A],
) -> @proofs.DelayedOpen[A] {
  (env, sigma) => t2tactics_delayed_of_tactic(t2tactics_thaw(tac), env, sigma)
}

///|
fn t2tactics_mk_bindings(b : Bindings) -> @proofs.Bindings[@kernel.Constr] {
  match b {
    ImplicitBindings(l) => @proofs.Bindings::ImplicitBindings(l)
    ExplicitBindings(l) => {
      let l = l.map(x => @lib.CAst::make(x))
      @proofs.Bindings::ExplicitBindings(l)
    }
    NoBindings => @proofs.Bindings::NoBindings
  }
}

///|
fn t2tactics_mk_with_bindings(
  xb : ConstrWithBindings,
) -> @proofs.WithBindings[@kernel.Constr] {
  let (x, b) = xb
  (x, t2tactics_mk_bindings(b))
}

///|
/// [mk_intro_pattern] (Internal)
pub fn mk_intro_pattern(ipat : IntroPattern) -> @proofs.IntroPattern {
  match ipat {
    IntroForthcoming(b) => @lib.CAst::make(@proofs.IntroForthcoming(b))
    IntroNaming(ipat) =>
      @lib.CAst::make(
        @proofs.IntroNaming(t2tactics_mk_intro_pattern_naming(ipat)),
      )
    IntroAction(ipat) =>
      @lib.CAst::make(
        @proofs.IntroAction(t2tactics_mk_intro_pattern_action(ipat)),
      )
  }
}

///|
fn t2tactics_mk_intro_pattern_naming(
  ipat : IntroPatternNaming,
) -> @engine.IntroPatternNamingExpr {
  match ipat {
    IntroIdentifier(id) => @engine.IntroPatternNamingExpr::IntroIdentifier(id)
    IntroFresh(id) => @engine.IntroPatternNamingExpr::IntroFresh(id)
    IntroAnonymous => @engine.IntroPatternNamingExpr::IntroAnonymous
  }
}

///|
fn t2tactics_mk_intro_pattern_action(
  ipat : IntroPatternAction,
) -> @proofs.IntroPatternActionExpr[@proofs.DelayedOpenConstr] {
  match ipat {
    IntroWildcard => @proofs.IntroWildcard
    IntroOrAndPattern(ipat) =>
      @proofs.IntroOrAndPattern(t2tactics_mk_or_and_intro_pattern(ipat))
    IntroInjection(ipats) => @proofs.IntroInjection(ipats.map(mk_intro_pattern))
    IntroApplyOn(c, ipat) => {
      let c = @lib.CAst::make(t2tactics_delayed_of_thunk(constr, c))
      @proofs.IntroApplyOn(c, mk_intro_pattern(ipat))
    }
    IntroRewrite(b) => @proofs.IntroRewrite(b)
  }
}

///|
fn t2tactics_mk_or_and_intro_pattern(
  ipat : OrAndIntroPattern,
) -> @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr] {
  match ipat {
    IntroOrPattern(ipatss) =>
      @proofs.IntroOrPattern(ipatss.map(ipat => ipat.map(mk_intro_pattern)))
    IntroAndPattern(ipats) =>
      @proofs.IntroAndPattern(ipats.map(mk_intro_pattern))
  }
}

///|
fn t2tactics_mk_intro_patterns(
  ipat : @list.List[IntroPattern],
) -> @proofs.IntroPatterns {
  ipat.map(mk_intro_pattern)
}

///|
fn t2tactics_mk_occurrences(
  occs : Occurrences,
) -> @pretyping.OccurrencesGen[Int32] {
  match occs {
    AllOccurrences => @pretyping.OccurrencesGen::AllOccurrences
    AllOccurrencesBut(l) => @pretyping.OccurrencesGen::AllOccurrencesBut(l)
    NoOccurrences => @pretyping.OccurrencesGen::NoOccurrences
    OnlyOccurrences(l) => @pretyping.OccurrencesGen::OnlyOccurrences(l)
  }
}

///|
fn t2tactics_mk_occurrences_expr(
  occs : Occurrences,
) -> @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]] {
  let occs = t2tactics_mk_occurrences(occs)
  @pretyping.occurrences_map(l => l.map(i => @pretyping.OrVar::ArgArg(i)), occs)
}

///|
fn t2tactics_mk_hyp_location(
  h : HypLocation,
) -> (
  (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], String),
  @pretyping.HypLocationFlag,
) {
  let (id, occs, h) = h
  ((t2tactics_mk_occurrences_expr(occs), id), h)
}

///|
fn t2tactics_mk_clause(cl : Clause) -> @pretyping.Clause {
  {
    onhyps: cl.onhyps.map(l => l.map(t2tactics_mk_hyp_location)),
    concl_occs: t2tactics_mk_occurrences_expr(cl.concl_occs),
  }
}

///|
/// [intros_patterns ev ipat]
pub fn intros_patterns(
  ev : Bool,
  ipat : @list.List[IntroPattern],
) -> @engine.Tactic[Unit] {
  let ipat = t2tactics_mk_intro_patterns(ipat)
  @tactics.intros_patterns(ev, ipat)
}

///|
/// [apply adv ev cb cl]
pub fn tactics_apply(
  adv : Bool,
  ev : Bool,
  cb : @list.List[Thunk[ConstrWithBindings]],
  cl : (String, IntroPattern?)?,
) -> @engine.Tactic[Unit] raise {
  let map = (c : Thunk[ConstrWithBindings]) => {
    let c = @engine.tcl_bind(t2tactics_thaw(c), p => {
      @engine.tcl_unit(t2tactics_mk_with_bindings(p))
    })
    ((None : Bool?), @lib.CAst::make(c))
  }
  let cb = cb.map(map)
  match cl {
    None => @tactics.apply_with_delayed_bindings_gen(adv, ev, cb)
    Some((id, cl)) => {
      let cl = cl.map(mk_intro_pattern)
      @tactics.apply_delayed_in(adv, ev, id, cb, cl, @tactics.tcl_idtac())
    }
  }
}

///|
fn t2tactics_mk_destruction_arg(
  arg : DestructionArg,
) -> @tactics.CoreDestructionArg[@proofs.DelayedOpenConstrWithBindings] {
  match arg {
    ElimOnConstr(c) => {
      let c = @engine.tcl_bind(c, c => {
        @engine.tcl_unit(t2tactics_mk_with_bindings(c))
      })
      @tactics.CoreDestructionArg::ElimOnConstr((env, sigma) => {
        t2tactics_delayed_of_tactic(c, env, sigma)
      })
    }
    ElimOnIdent(id) =>
      @tactics.CoreDestructionArg::ElimOnIdent(@lib.CAst::make(id))
    ElimOnAnonHyp(n) => @tactics.CoreDestructionArg::ElimOnAnonHyp(n)
  }
}

///|
fn t2tactics_mk_induction_clause(
  ic : InductionClause,
) -> (
  @tactics.DestructionArg[@proofs.DelayedOpenConstrWithBindings],
  (@proofs.IntroPatternNaming?, @proofs.OrAndIntroPattern?),
  @pretyping.Clause?,
) {
  let (arg, eqn, as_, occ) = ic
  let eqn = eqn.map(ipat => {
    @lib.CAst::make(t2tactics_mk_intro_pattern_naming(ipat))
  })
  let as_ = as_.map(ipat => {
    @lib.CAst::make(t2tactics_mk_or_and_intro_pattern(ipat))
  })
  let occ = occ.map(t2tactics_mk_clause)
  ((None, t2tactics_mk_destruction_arg(arg)), (eqn, as_), occ)
}

///|
/// [induction_destruct isrec ev ic using]
pub fn induction_destruct(
  isrec : Bool,
  ev : Bool,
  ic : @list.List[InductionClause],
  using_ : ConstrWithBindings?,
) -> @engine.Tactic[Unit] {
  let ic = ic.map(t2tactics_mk_induction_clause)
  let using_ = using_.map(t2tactics_mk_with_bindings)
  @tactics.induction_destruct(isrec, ev, (ic, using_))
}

///|
/// [elim ev c copt]
pub fn elim(
  ev : Bool,
  c : ConstrWithBindings,
  copt : ConstrWithBindings?,
) -> @engine.Tactic[Unit] {
  let c = t2tactics_mk_with_bindings(c)
  let copt = copt.map(t2tactics_mk_with_bindings)
  @tactics.elim(ev, None, c, copt)
}

///|
/// [generalize pl]
pub fn generalize(
  pl : @list.List[(@kernel.Constr, Occurrences, @kernel.Name)],
) -> @engine.Tactic[Unit] {
  let mk_occ = occs => t2tactics_mk_occurrences(occs)
  let pl = pl.map(x => {
    let (c, occs, na) = x
    ((mk_occ(occs), c), na)
  })
  @tactics.new_generalize_gen(pl)
}

///|
/// [general_case_analysis ev c]
pub fn general_case_analysis(
  ev : Bool,
  c : ConstrWithBindings,
) -> @engine.Tactic[Unit] {
  let c = t2tactics_mk_with_bindings(c)
  @tactics.general_case_analysis(ev, None, c)
}

///|
/// [constructor_tac ev n i bnd]
pub fn constructor_tac(
  ev : Bool,
  n : Int32?,
  i : Int32,
  bnd : Bindings,
) -> @engine.Tactic[Unit] {
  let bnd = t2tactics_mk_bindings(bnd)
  @tactics.constructor_tac(ev, n, i, bnd)
}

///|
/// [left_with_bindings ev bnd]
pub fn left_with_bindings(ev : Bool, bnd : Bindings) -> @engine.Tactic[Unit] {
  let bnd = t2tactics_mk_bindings(bnd)
  @tactics.left_with_bindings(ev, bnd)
}

///|
/// [right_with_bindings ev bnd]
pub fn right_with_bindings(ev : Bool, bnd : Bindings) -> @engine.Tactic[Unit] {
  let bnd = t2tactics_mk_bindings(bnd)
  @tactics.right_with_bindings(ev, bnd)
}

///|
/// [split_with_bindings ev bnd]
pub fn split_with_bindings(ev : Bool, bnd : Bindings) -> @engine.Tactic[Unit] {
  let bnd = t2tactics_mk_bindings(bnd)
  @tactics.split_with_bindings(ev, @list.List([bnd]))
}

///|
/// [specialize c pat]
pub fn specialize(
  c : ConstrWithBindings,
  pat : IntroPattern?,
) -> @engine.Tactic[Unit] {
  let c = t2tactics_mk_with_bindings(c)
  let pat = pat.map(mk_intro_pattern)
  @tactics.specialize(c, pat)
}

///|
/// [change pat c cl]
pub fn change(
  pat : @pretyping.ConstrPattern?,
  c : Fun1[Array[@kernel.Constr], @kernel.Constr],
  cl : Clause,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_gl => {
    let c : @tactics.ChangeArg = (subst, env, sigma) => {
      let subst = @kernel.id_map_bindings(subst).map(x => x.1)
      @pretyping.Change::Changed(
        t2tactics_delayed_of_tactic(c(subst), env, sigma),
      )
    }
    let cl = t2tactics_mk_clause(cl)
    @tactics.change(check=true, pat, c, cl)
  })
}

///|
/// [rewrite ev rw cl by]
pub fn rewrite(
  ev : Bool,
  rw : @list.List[Rewriting],
  cl : Clause,
  by : Thunk[Unit]?,
) -> @engine.Tactic[Unit] raise {
  let map_rw = (r : Rewriting) => {
    let (orient, repeat, c) = r
    let c = @engine.tcl_bind(c, c => {
      @engine.tcl_unit(t2tactics_mk_with_bindings(c))
    })
    let d : @proofs.DelayedOpenConstrWithBindings = (env, sigma) => {
      t2tactics_delayed_of_tactic(c, env, sigma)
    }
    (orient.unwrap_or(true), repeat, (None : Bool?), d)
  }
  let rw = rw.map(map_rw)
  let cl = t2tactics_mk_clause(cl)
  let by = match by {
    None => None
    Some(tac) =>
      Some(
        (@tactics.tcl_complete(t2tactics_thaw(tac)), @tactics.Conditions::Naive),
      )
  }
  @tactics.general_multi_rewrite(ev, rw, cl, by)
}

///|
/// [setoid_rewrite orient c occs id]
pub fn setoid_rewrite(
  orient : Bool,
  c : @engine.Tactic[ConstrWithBindings],
  occs : Occurrences,
  id : String?,
) -> @engine.Tactic[Unit] raise {
  let c = @engine.tcl_bind(c, c => {
    @engine.tcl_unit(t2tactics_mk_with_bindings(c))
  })
  let occs = t2tactics_mk_occurrences(occs)
  @tactics.cl_rewrite_clause(
    (env, sigma) => t2tactics_delayed_of_tactic(c, env, sigma),
    orient,
    occs,
    id,
  )
}

///|
/// [rewrite_strat strat clause]
pub fn rewrite_strat(
  strat : @tactics.Strategy,
  clause : String?,
) -> @engine.Tactic[Unit] {
  @tactics.cl_rewrite_clause_strat(strat, clause)
}

///|
/// [module RewriteStrats]
pub enum RewriteStrats {}

///|
/// [RewriteStrats.fix f]
pub fn RewriteStrats::fix(
  f : Closure,
) -> @engine.Tactic[@tactics.Strategy] raise {
  let f = (s : @tactics.Strategy) => {
    @engine.tcl_map(
      v => to_rewstrategy(v),
      apply(f, @list.List([of_rewstrategy(s)])),
    )
  }
  @tactics.Strategies::fix_tac(f)
}

///|
/// [RewriteStrats.hints i]
pub fn RewriteStrats::hints(i : String) -> @tactics.Strategy {
  @tactics.Strategies::hints(i)
}

///|
/// [RewriteStrats.old_hints i]
pub fn RewriteStrats::old_hints(i : String) -> @tactics.Strategy raise {
  @tactics.Strategies::old_hints(i)
}

///|
/// [RewriteStrats.one_lemma c l2r]
pub fn RewriteStrats::one_lemma(
  c : @pretyping.ClosedGlobConstr,
  l2r : Bool,
) -> @tactics.Strategy raise {
  let c : @proofs.DelayedOpenConstr = (env, sigma) => {
    @pretyping.understand_uconstr(env, sigma, c)
  }
  @tactics.Strategies::one_lemma(
    c,
    l2r,
    None,
    @pretyping.OccurrencesGen::AllOccurrences,
  )
}

///|
/// [RewriteStrats.lemmas cs]
pub fn RewriteStrats::lemmas(
  cs : @list.List[@pretyping.ClosedGlobConstr],
) -> @tactics.Strategy {
  let mk_c = (c : @pretyping.ClosedGlobConstr) => {
    let d : @proofs.DelayedOpenConstr = (env, sigma) => {
      @pretyping.understand_uconstr(env, sigma, c)
    }
    (d, true, (None : @tactics.GlobGenericTactic?))
  }
  let cs = cs.map(mk_c)
  @tactics.Strategies::lemmas(cs)
}

///|
/// [symmetry cl]
pub fn symmetry(cl : Clause) -> @engine.Tactic[Unit] {
  let cl = t2tactics_mk_clause(cl)
  @tactics.intros_symmetry(cl)
}

///|
/// [forward fst tac ipat c]
pub fn forward(
  fst : Bool,
  tac : @engine.Tactic[Unit]??,
  ipat : IntroPattern?,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  let ipat = ipat.map(mk_intro_pattern)
  @tactics.forward(fst, tac, ipat, c)
}

///|
/// [assert_ a]
pub fn assert_(a : Assertion) -> @engine.Tactic[Unit] raise {
  match a {
    AssertValue(id, c) => {
      let ipat = @lib.CAst::make(
        @proofs.IntroNaming(@engine.IntroPatternNamingExpr::IntroIdentifier(id)),
      )
      @tactics.forward(true, None, Some(ipat), c)
    }
    AssertType(ipat, c, tac) => {
      let ipat = ipat.map(mk_intro_pattern)
      let tac = match tac {
        None => None
        Some(tac) => Some(t2tactics_thaw(tac))
      }
      @tactics.forward(true, Some(tac), ipat, c)
    }
  }
}

///|
/// [letin_pat_tac ev ipat na c cl]
pub fn letin_pat_tac(
  ev : Bool,
  ipat : (Bool, IntroPatternNaming)?,
  na : @kernel.Name,
  c : (@engine.EvarMap?, @kernel.Constr),
  cl : Clause,
) -> @engine.Tactic[Unit] {
  let ipat = ipat.map(x => {
    let (b, ipat) = x
    (b, @lib.CAst::make(t2tactics_mk_intro_pattern_naming(ipat)))
  })
  let cl = t2tactics_mk_clause(cl)
  @tactics.letin_pat_tac(ev, ipat, na, c, cl)
}

///|
/// Ltac interface treats differently global references than other term
/// arguments in reduction expressions. In Ltac1, this is done at parsing
/// time. Instead, we parse indifferently any pattern and dispatch when the
/// tactic is called.
fn t2tactics_map_pattern_with_occs(
  po : (@pretyping.ConstrPattern, Occurrences),
) -> (
  @pretyping.OccurrencesGen[Int32],
  @clib.Union[@pretyping.EvaluableRef, @pretyping.ConstrPattern],
) {
  let (pat, occ) = po
  match pat {
    PRef(ConstRef(cst)) =>
      (t2tactics_mk_occurrences(occ), Inl(@pretyping.EvalConstRef(cst)))
    PRef(VarRef(id)) =>
      (t2tactics_mk_occurrences(occ), Inl(@pretyping.EvalVarRef(id)))
    _ => (t2tactics_mk_occurrences(occ), Inr(pat))
  }
}

///|
fn t2tactics_get_evaluable_reference(
  r : @kernel.GlobRef,
) -> @engine.Tactic[@pretyping.EvaluableRef] {
  match r {
    VarRef(id) => @engine.tcl_unit(@pretyping.EvalVarRef(id))
    ConstRef(cst) => @engine.tcl_unit(@pretyping.EvalConstRef(cst))
    r => @engine.tcl_zero(@pretyping.NotEvaluableRef(r))
  }
}

///|
fn t2tactics_mk_flags(
  flags : RedFlag,
) -> @engine.Tactic[@tactics.GlobRedFlag[@pretyping.EvaluableRef]] {
  @engine.tcl_map(
    r_const => {
      r_strength: flags.r_strength,
      r_beta: flags.r_beta,
      r_match: flags.r_match,
      r_fix: flags.r_fix,
      r_cofix: flags.r_cofix,
      r_zeta: flags.r_zeta,
      r_delta: flags.r_delta,
      r_const,
    },
    @engine.tac_list_map(t2tactics_get_evaluable_reference, flags.r_const),
  )
}

///|
/// [reduce_in red cl]
pub fn reduce_in(red : @tactics.RedExpr, cl : Clause) -> @engine.Tactic[Unit] {
  let cl = t2tactics_mk_clause(cl)
  @tactics.reduce(red, cl)
}

///|
/// [reduce_constr red c]
pub fn reduce_constr(
  red : @tactics.RedExpr,
  c : @kernel.Constr,
) -> @engine.Tactic[@kernel.Constr] {
  pf_apply((env, sigma) => {
    let (redfun, _) = @tactics.reduction_of_red_expr(env, red)
    let (sigma, ans) = redfun(env, sigma, c)
    @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
      @engine.tcl_unit(ans)
    })
  })
}

///|
/// [simpl flags where]
pub fn simpl(
  flags : RedFlag,
  where_ : RedContext,
) -> @engine.Tactic[@tactics.RedExpr] {
  @engine.tcl_map(
    flags => {
      let where_ = where_.map(t2tactics_map_pattern_with_occs)
      @tactics.RedExprGen0::Simpl(flags, where_)
    },
    t2tactics_mk_flags(flags),
  )
}

///|
/// [cbv flags]
pub fn cbv(flags : RedFlag) -> @engine.Tactic[@tactics.RedExpr] {
  @engine.tcl_map(
    flags => @tactics.RedExprGen0::Cbv(flags),
    t2tactics_mk_flags(flags),
  )
}

///|
/// [cbn flags]
pub fn cbn(flags : RedFlag) -> @engine.Tactic[@tactics.RedExpr] {
  @engine.tcl_map(
    flags => @tactics.RedExprGen0::Cbn(flags),
    t2tactics_mk_flags(flags),
  )
}

///|
/// [lazy_ flags]
pub fn lazy_(flags : RedFlag) -> @engine.Tactic[@tactics.RedExpr] {
  @engine.tcl_map(
    flags => @tactics.RedExprGen0::Lazy(flags),
    t2tactics_mk_flags(flags),
  )
}

///|
/// [unfold occs]
pub fn unfold(
  occs : @list.List[(@kernel.GlobRef, Occurrences)],
) -> @engine.Tactic[@tactics.RedExpr] {
  let map = (x : (@kernel.GlobRef, Occurrences)) => {
    let (gr, occ) = x
    let occ = t2tactics_mk_occurrences(occ)
    @engine.tcl_bind(t2tactics_get_evaluable_reference(gr), gr => {
      @engine.tcl_unit((occ, gr))
    })
  }
  @engine.tcl_map(
    occs => @tactics.RedExprGen0::Unfold(occs),
    @engine.tac_list_map(map, occs),
  )
}

///|
/// [pattern where]
pub fn tactics_pattern(
  where_ : @list.List[(@kernel.Constr, Occurrences)],
) -> @tactics.RedExpr {
  let where_ = where_.map(x => {
    let (c, occ) = x
    (t2tactics_mk_occurrences(occ), c)
  })
  @tactics.RedExprGen0::Pattern(where_)
}

///|
/// [vm where]
pub fn vm(where_ : RedContext) -> @tactics.RedExpr {
  let where_ = where_.map(t2tactics_map_pattern_with_occs)
  @tactics.RedExprGen0::CbvVm(where_)
}

///|
/// [native where]
pub fn native(where_ : RedContext) -> @tactics.RedExpr {
  let where_ = where_.map(t2tactics_map_pattern_with_occs)
  @tactics.RedExprGen0::CbvNative(where_)
}

///|
fn t2tactics_on_destruction_arg(
  tac : (
    Bool,
    @tactics.DestructionArg[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]?,
  ) -> @engine.Tactic[Unit] raise,
  ev : Bool,
  arg : (Bool?, DestructionArg)?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    match arg {
      None => tac(ev, None)
      Some((clear, arg)) => {
        let arg : @engine.Tactic[
          (
            @engine.EvarMap?,
            @tactics.CoreDestructionArg[
              (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
            ],
          ),
        ] = match arg {
          ElimOnConstr(c) => {
            let env = gl.env()
            @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
              @engine.tcl_bind(c, cl => {
                let (c, lbind) = cl
                let lbind = t2tactics_mk_bindings(lbind)
                @engine.tcl_bind(@engine.tcl_evarmap(), sigma_ => {
                  let flags = t2tactics_tactic_infer_flags(ev)
                  let (sigma_, c) = @tactics.finish_evar_resolution(
                    flags~,
                    env,
                    sigma_,
                    (Some(sigma), c),
                  )
                  @engine.tcl_unit(
                    (
                      Some(sigma_),
                      @tactics.CoreDestructionArg::ElimOnConstr((c, lbind)),
                    ),
                  )
                })
              })
            })
          }
          ElimOnIdent(id) =>
            @engine.tcl_unit(
              (
                None,
                @tactics.CoreDestructionArg::ElimOnIdent(@lib.CAst::make(id)),
              ),
            )
          ElimOnAnonHyp(n) =>
            @engine.tcl_unit(
              (None, @tactics.CoreDestructionArg::ElimOnAnonHyp(n)),
            )
        }
        @engine.tcl_bind(arg, r => {
          let (sigma_, arg) = r
          let arg = Some((clear, arg))
          match sigma_ {
            None => tac(ev, arg)
            Some(sigma_) => @tactics.tcl_withholes(ev, tac(ev, arg), sigma_)
          }
        })
      }
    }
  })
}

///|
/// [discriminate ev arg]
pub fn discriminate(ev : Bool, arg : DestructionArg?) -> @engine.Tactic[Unit] {
  let arg = arg.map(arg => ((None : Bool?), arg))
  t2tactics_on_destruction_arg(
    (ev, arg) => @tactics.discr_tac(ev, arg),
    ev,
    arg,
  )
}

///|
/// [injection ev ipat arg]
pub fn injection(
  ev : Bool,
  ipat : @list.List[IntroPattern]?,
  arg : DestructionArg?,
) -> @engine.Tactic[Unit] {
  let arg = arg.map(arg => ((None : Bool?), arg))
  let ipat = ipat.map(t2tactics_mk_intro_patterns)
  let tac = (ev, arg) => @tactics.inj_clause(None, ipat, ev, arg)
  t2tactics_on_destruction_arg(tac, ev, arg)
}

///|
/// [autorewrite ~all ?forward by ids cl]
pub fn autorewrite(
  all~ : Bool,
  forward~ : Bool = true,
  by : Thunk[Unit]?,
  ids : @list.List[String],
  cl : Clause,
) -> @engine.Tactic[Unit] raise {
  let conds = if all { Some(@tactics.Conditions::AllMatches) } else { None }
  let cl = t2tactics_mk_clause(cl)
  match by {
    None => @tactics.auto_multi_rewrite(conds?, forward~, ids, cl)
    Some(by) => {
      let by = t2tactics_thaw(by)
      @tactics.auto_multi_rewrite_with(conds?, forward~, by, ids, cl)
    }
  }
}

// Auto

///|
fn t2tactics_delayed_of_globref(
  gr : @kernel.GlobRef,
) -> @proofs.DelayedOpenConstr {
  (env, sigma) => sigma.fresh_global(env, gr)
}

///|
/// [trivial debug lems dbs]
pub fn trivial(
  debug : @tactics.HintsDebug,
  lems : @list.List[@kernel.GlobRef],
  dbs : @list.List[String]?,
) -> @engine.Tactic[Unit] {
  let lems = lems.map(t2tactics_delayed_of_globref)
  @tactics.gen_trivial(debug~, lems, dbs)
}

///|
/// [auto debug n lems dbs]
pub fn auto(
  debug : @tactics.HintsDebug,
  n : Int32?,
  lems : @list.List[@kernel.GlobRef],
  dbs : @list.List[String]?,
) -> @engine.Tactic[Unit] {
  let lems = lems.map(t2tactics_delayed_of_globref)
  @tactics.gen_auto(debug~, n, lems, dbs)
}

///|
/// [eauto debug n lems dbs]
pub fn eauto(
  debug : @tactics.HintsDebug,
  n : Int32?,
  lems : @list.List[@kernel.GlobRef],
  dbs : @list.List[String]?,
) -> @engine.Tactic[Unit] raise {
  let lems = lems.map(t2tactics_delayed_of_globref)
  @tactics.gen_eauto(debug~, depth?=n, lems, dbs)
}

///|
/// [typeclasses_eauto strategy depth dbs]
pub fn typeclasses_eauto(
  strategy : @tactics.SearchStrategy?,
  depth : Int32?,
  dbs : @list.List[String]?,
) -> @engine.Tactic[Unit] {
  let (only_classes, dbs) = match dbs {
    None => (true, @list.List([@tactics.typeclasses_db]))
    Some(dbs) => (false, dbs)
  }
  @tactics.typeclasses_eauto(only_classes~, strategy?, depth~, dbs)
}

///|
/// [unify x y]
pub fn tactics_unify(
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @tactics.unify(x, y)
}

///|
/// [current_transparent_state ()]
pub fn current_transparent_state() -> @engine.Tactic[@kernel.TransparentState] {
  @engine.tcl_bind(@engine.tcl_env(), env => {
    let state = env.oracle().get_transp_state()
    @engine.tcl_unit(state)
  })
}

///|
/// [evarconv_unify state x y]
pub fn evarconv_unify(
  state : @kernel.TransparentState,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @tactics.evarconv_unify(state~, x, y)
}

///|
/// [with_strategy lvl ql tac]
pub fn[A] with_strategy(
  lvl : @kernel.OracleLevel,
  ql : @list.List[@kernel.GlobRef],
  tac : Thunk[A],
) -> @engine.Tactic[A] raise {
  @tactics.with_set_strategy(@list.List([(lvl, ql)]), t2tactics_thaw(tac))
}

// Inversion

///|
/// [inversion knd arg pat ids]
pub fn inversion(
  knd : @tactics.InversionKind,
  arg : DestructionArg,
  pat : IntroPattern?,
  ids : @list.List[String]?,
) -> @engine.Tactic[Unit] {
  let ids = match ids {
    None => @list.List([])
    Some(l) => l
  }
  let pat : @engine.Tactic[@proofs.OrAndIntroPattern?] = match pat {
    None => @engine.tcl_unit(None)
    Some(IntroAction(IntroOrAndPattern(p))) =>
      @engine.tcl_unit(
        Some(@lib.CAst::make(t2tactics_mk_or_and_intro_pattern(p))),
      )
    Some(_) =>
      @tactics.tcl_zeromsg(
        @lib.str("Inversion only accept disjunctive patterns"),
      )
  }
  @engine.tcl_bind(pat, pat => {
    let inversion = (
      _ : Bool,
      arg : @tactics.DestructionArg[
        (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
      ]?,
    ) => {
      match arg {
        None => abort("Tac2tactics.inversion: assertion failed")
        Some((_, ElimOnAnonHyp(n))) =>
          @tactics.inv_clause(
            knd,
            pat,
            ids,
            @proofs.QuantifiedHypothesis::AnonHyp(n),
          )
        Some((_, ElimOnIdent(id))) =>
          @tactics.inv_clause(
            knd,
            pat,
            ids,
            @proofs.QuantifiedHypothesis::NamedHyp(id),
          )
        Some((_, ElimOnConstr(c))) => {
          let anon = @lib.CAst::make(
            @proofs.IntroNaming(@engine.IntroPatternNamingExpr::IntroAnonymous),
          )
          @engine.tcl_bind(@tactics.specialize(c, Some(anon)), _ => {
            @tactics.on_last_hyp_id(id => {
              @tactics.inv_clause(
                knd,
                pat,
                ids,
                @proofs.QuantifiedHypothesis::NamedHyp(@lib.CAst::make(id)),
              )
            })
          })
        }
      }
    }
    t2tactics_on_destruction_arg(inversion, true, Some((None, arg)))
  })
}

///|
/// [contradiction c]
pub fn contradiction(c : ConstrWithBindings?) -> @engine.Tactic[Unit] {
  let c = c.map(t2tactics_mk_with_bindings)
  @tactics.contradiction(c)
}

///|
/// [congruence n l]
pub fn congruence(
  n : Int32?,
  l : @list.List[@kernel.Constr]?,
) -> @engine.Tactic[Unit] {
  @cc_core.congruence_tac(n, l.unwrap_or(@list.List([])))
}

///|
/// [simple_congruence n l]
pub fn simple_congruence(
  n : Int32?,
  l : @list.List[@kernel.Constr]?,
) -> @engine.Tactic[Unit] {
  @cc_core.simple_congruence_tac(n, l.unwrap_or(@list.List([])))
}

///|
/// [f_equal]
pub fn f_equal() -> @engine.Tactic[Unit] {
  @cc_core.f_equal()
}

// Strategy tactic call

///|
/// [wrap_tactic_call f]
pub fn wrap_tactic_call(
  f : (@kernel.Constr, @kernel.Constr, @kernel.Constr?) -> @engine.Tactic[
    @tactics.RewriteResult,
  ] raise,
) -> @tactics.Strategy {
  let wrapf = (
    env : @kernel.Env,
    carrier : @kernel.Constr,
    lhs : @kernel.Constr,
    rel : @kernel.Constr?,
  ) => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let ectx = @engine.ext_named_context_of_env(env, sigma)
      let subst = @engine.ext_csubst(ectx)
      let carriern = @engine.csubst_subst(sigma, subst, carrier)
      let lhsn = @engine.csubst_subst(sigma, subst, lhs)
      let reln = rel.map(c => @engine.csubst_subst(sigma, subst, c))
      let (sigma, unit) = sigma.fresh_global(
        env,
        @library.lib_ref("core.unit.type"),
      )
      let (sigma, unitval) = sigma.fresh_global(
        env,
        @library.lib_ref("core.unit.tt"),
      )
      let (sigma, goalev) = @engine.new_pure_evar(
        relevance=@kernel.Relevant,
        @engine.ext_named_context_val(ectx),
        sigma,
        unit,
      )
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_evars(sigma),
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_newgoals(
            @list.List([@engine.with_empty_state(goalev)]),
          ),
          @engine.tcl_bind(f(carriern, lhsn, reln), res => {
            @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
              if sigma.is_defined(goalev) {
                @tactics.tcl_zeromsg(
                  @lib.str(
                    "The tactic called by Ltac2.Rewrite.Strategy.tactic should not solve the goal, it is provided as read-only information.",
                  ),
                )
              } else {
                let rev_subst = (id : String) => {
                  Some(@engine.ext_rev_subst(ectx, id)) catch {
                    @library.NotFound => None
                  }
                }
                let res = @tactics.RewriteResult::subst(sigma, rev_subst, res)
                @engine.tcl_then(
                  @engine.PvUnsafe::tcl_evars(sigma.define_(goalev, unitval)),
                  @engine.tcl_unit(res),
                )
              }
            })
          }),
        ),
      )
    })
  }
  @tactics.Strategies::tactic_call(wrapf)
}
