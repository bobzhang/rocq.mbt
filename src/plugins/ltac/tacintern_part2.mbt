// Port of plugins/ltac/tacintern.ml (part 2): globalization of atomic
// tactics, tactic expressions and arguments, generic arguments, strategies,
// entry points and registrations. See tacintern.mbt for the deviations.

///|
/// [intern_atomic lf ist x]: globalizes atomic tactics.
fn tint_intern_atomic(
  lf : Ref[@sorted_set.SortedSet[String]],
  ist : @interp.GlobSign,
  x : RawAtomicTacticExpr,
) -> GlobAtomicTacticExpr raise {
  match x {
    // Basic tactics
    TacIntroPattern(ev, l) =>
      TacIntroPattern(ev, l.map(p => tint_intern_intro_pattern(lf, ist, p)))
    TacApply(a, ev, cb, inhyp) => {
      let inhyp = inhyp.map(x => tint_intern_in_hyp_as(ist, lf, x))
      let cb = cb.map(c => tint_intern_constr_with_bindings_arg(ist, c))
      TacApply(a, ev, cb, inhyp)
    }
    TacElim(ev, cb, cbo) => {
      let cbo = cbo.map(c => intern_constr_with_bindings(ist, c))
      TacElim(ev, tint_intern_constr_with_bindings_arg(ist, cb), cbo)
    }
    TacCase(ev, cb) =>
      TacCase(ev, tint_intern_constr_with_bindings_arg(ist, cb))
    TacMutualFix(id, n, l) => {
      let f = (x : (String, Int32, RTrm)) => {
        let (id, n, c) = x
        let c = tint_intern_type(ist, c)
        (tint_intern_ident(lf, ist, id), n, c)
      }
      let l = l.map(f)
      TacMutualFix(tint_intern_ident(lf, ist, id), n, l)
    }
    TacMutualCofix(id, l) => {
      let f = (x : (String, RTrm)) => {
        let (id, c) = x
        let c = tint_intern_type(ist, c)
        (tint_intern_ident(lf, ist, id), c)
      }
      let l = l.map(f)
      TacMutualCofix(tint_intern_ident(lf, ist, id), l)
    }
    TacAssert(ev, b, otac, ipat, c) => {
      let c = tint_intern_constr_gen(false, otac is Some(_), ist, c)
      let ipat = ipat.map(p => tint_intern_intro_pattern(lf, ist, p))
      let otac = otac.map(o => {
        o.map(t => GTacexpr(intern_pure_tactic(ist, t.0)))
      })
      TacAssert(ev, b, otac, ipat, c)
    }
    TacGeneralize(cl) =>
      TacGeneralize(
        cl.map(x => {
          let (c, na) = x
          let na = tint_intern_name(lf, ist, na)
          (tint_intern_constr_with_occurrences(ist, c), na)
        }),
      )
    TacLetTac(ev, na, c, cls, b, eqpat) => {
      let na = tint_intern_name(lf, ist, na)
      let eqpat = eqpat.map(p => {
        tint_intern_intro_pattern_naming_loc(lf, ist, p)
      })
      let cls = tint_intern_clause(ist, cls)
      TacLetTac(ev, na, intern_constr(ist, c), cls, b, eqpat)
    }

    // Derived basic tactics
    TacInductionDestruct(ev, isrec, (l, el)) => {
      let el = el.map(c => intern_constr_with_bindings(ist, c))
      let l = l.map(x => {
        let (c, (ipato, ipats), cls) = x
        let cls = cls.map(cl => tint_intern_clause(ist, cl))
        let ipats = ipats.map(p => {
          tint_intern_or_and_intro_pattern_loc(lf, ist, p)
        })
        let ipato = ipato.map(p => {
          tint_intern_intro_pattern_naming_loc(lf, ist, p)
        })
        (tint_intern_destruction_arg(ist, c), (ipato, ipats), cls)
      })
      TacInductionDestruct(ev, isrec, (l, el))
    }
    // Conversion
    TacReduce(r, cl) => {
      let cl = tint_intern_clause(ist, cl)
      TacReduce(intern_red_expr(ist, r), cl)
    }
    TacChange(check, None, c, cl) => {
      let is_onhyps = match cl.onhyps {
        None | Some(Empty) => true
        _ => false
      }
      let is_onconcl = match cl.concl_occs {
        AtLeastOneOccurrence | AllOccurrences | NoOccurrences => true
        _ => false
      }
      let cl = tint_intern_clause(ist, cl)
      let c = if is_onhyps && is_onconcl {
        tint_intern_type(ist, c)
      } else {
        intern_constr(ist, c)
      }
      TacChange(check, None, c, cl)
    }
    TacChange(check, Some(p), c, cl) => {
      let (metas, pat) = tint_intern_typed_pattern(ist, p)
      let ltacvars = ist.ltacvars.union(metas)
      let ist1 = { ..ist, ltacvars, }
      let cl = tint_intern_clause(ist, cl)
      TacChange(check, Some(pat), intern_constr(ist1, c), cl)
    }

    // Equality and inversion
    TacRewrite(ev, l, cl, by) => {
      let by = by.map(t => GTacexpr(intern_pure_tactic(ist, t.0)))
      let cl = tint_intern_clause(ist, cl)
      let l = l.map(x => {
        let (b, m, c) = x
        (b, m, tint_intern_constr_with_bindings_arg(ist, c))
      })
      TacRewrite(ev, l, cl, by)
    }
    TacInversion(inv, hyp) => {
      let hyp = tint_intern_quantified_hypothesis(ist, hyp)
      TacInversion(tint_intern_inversion_strength(lf, ist, inv), hyp)
    }
  }
}

///|
/// [intern_tactic onlytac ist tac]
fn tint_intern_tactic(
  onlytac : Bool,
  ist : @interp.GlobSign,
  tac : RawTacticExpr,
) -> GlobTacticExpr raise {
  tint_intern_tactic_seq(onlytac, ist, tac).1
}

///|
/// [intern_tactic_seq onlytac ist tac]
fn tint_intern_tactic_seq(
  onlytac : Bool,
  ist : @interp.GlobSign,
  tac : RawTacticExpr,
) -> (@sorted_set.SortedSet[String], GlobTacticExpr) raise {
  let { loc, v: tac, } = tac
  let mk = (t : GlobTacticExprR) => @lib.CAst::make(t, loc?)
  match tac {
    TacAtom(t) => {
      let lf = Ref(ist.ltacvars)
      let t = tint_intern_atomic(lf, ist, t)
      (lf.val, mk(TacAtom(t)))
    }
    TacFun(tacfun) =>
      (ist.ltacvars, mk(TacFun(tint_intern_tactic_fun(ist, tacfun))))
    TacLetIn(isrec, l, u) => {
      let ltacvars = tint_extract_let_names(l).union(ist.ltacvars)
      let ist1 = { ..ist, ltacvars, }
      let l = l.map(nb => {
        let (n, b) = nb
        (n, tint_intern_tacarg(false, if isrec { ist1 } else { ist }, b))
      })
      (
        ist.ltacvars,
        mk(TacLetIn(isrec, l, tint_intern_tactic(onlytac, ist1, u))),
      )
    }
    TacMatchGoal(lz, lr, lmr) =>
      (
        ist.ltacvars,
        mk(
          TacMatchGoal(
            lz,
            lr,
            tint_intern_match_rule(onlytac, ist, as_type=true, lmr),
          ),
        ),
      )
    TacMatch(lz, c, lmr) => {
      let lmr = tint_intern_match_rule(onlytac, ist, lmr)
      (ist.ltacvars, mk(TacMatch(lz, intern_tactic_or_tacarg(ist, c), lmr)))
    }
    TacId(l) => (ist.ltacvars, mk(TacId(tint_intern_message(ist, l))))
    TacFail(g, n, l) => {
      let l = tint_intern_message(ist, l)
      (ist.ltacvars, mk(TacFail(g, tint_intern_int_or_var(ist, n), l)))
    }
    TacProgress(tac) =>
      (ist.ltacvars, mk(TacProgress(intern_pure_tactic(ist, tac))))
    TacAbstract(tac, s) =>
      (ist.ltacvars, mk(TacAbstract(intern_pure_tactic(ist, tac), s)))
    TacThen(t1, t2) => {
      let (lfun1, t1) = tint_intern_tactic_seq(onlytac, ist, t1)
      let (lfun2, t2) = tint_intern_tactic_seq(
        onlytac,
        { ..ist, ltacvars: lfun1, },
        t2,
      )
      (lfun2, mk(TacThen(t1, t2)))
    }
    TacDispatch(tl) =>
      (ist.ltacvars, mk(TacDispatch(tl.map(t => intern_pure_tactic(ist, t)))))
    TacExtendTac(tf, t, tl) => {
      let tl = tl.map(t => intern_pure_tactic(ist, t))
      let t = intern_pure_tactic(ist, t)
      let tf = tf.map(t => intern_pure_tactic(ist, t))
      (ist.ltacvars, mk(TacExtendTac(tf, t, tl)))
    }
    TacThens3parts(t1, tf, t2, tl) => {
      let (lfun1, t1) = tint_intern_tactic_seq(onlytac, ist, t1)
      let ist1 = { ..ist, ltacvars: lfun1, }
      // Que faire en cas de (tac complexe avec Match et Thens; tac2) ??
      let tl = tl.map(t => intern_pure_tactic(ist1, t))
      let t2 = intern_pure_tactic(ist1, t2)
      let tf = tf.map(t => intern_pure_tactic(ist1, t))
      (lfun1, mk(TacThens3parts(t1, tf, t2, tl)))
    }
    TacThens(t, tl) => {
      let (lfun1, t) = tint_intern_tactic_seq(true, ist, t)
      let ist1 = { ..ist, ltacvars: lfun1, }
      // Que faire en cas de (tac complexe avec Match et Thens; tac2) ??
      (lfun1, mk(TacThens(t, tl.map(t => intern_pure_tactic(ist1, t)))))
    }
    TacDo(n, tac) => {
      let tac = intern_pure_tactic(ist, tac)
      (ist.ltacvars, mk(TacDo(tint_intern_int_or_var(ist, n), tac)))
    }
    TacTry(tac) => (ist.ltacvars, mk(TacTry(intern_pure_tactic(ist, tac))))
    TacRepeat(tac) =>
      (ist.ltacvars, mk(TacRepeat(intern_pure_tactic(ist, tac))))
    TacTimeout(n, tac) => {
      let tac = tint_intern_tactic(onlytac, ist, tac)
      (ist.ltacvars, mk(TacTimeout(tint_intern_int_or_var(ist, n), tac)))
    }
    TacTime(s, tac) =>
      (ist.ltacvars, mk(TacTime(s, tint_intern_tactic(onlytac, ist, tac))))
    TacOr(tac1, tac2) => {
      let tac2 = intern_pure_tactic(ist, tac2)
      (ist.ltacvars, mk(TacOr(intern_pure_tactic(ist, tac1), tac2)))
    }
    TacOnce(tac) => (ist.ltacvars, mk(TacOnce(intern_pure_tactic(ist, tac))))
    TacExactlyOnce(tac) =>
      (ist.ltacvars, mk(TacExactlyOnce(intern_pure_tactic(ist, tac))))
    TacIfThenCatch(tac, tact, tace) => {
      let tace = intern_pure_tactic(ist, tace)
      let tact = intern_pure_tactic(ist, tact)
      (
        ist.ltacvars,
        mk(TacIfThenCatch(intern_pure_tactic(ist, tac), tact, tace)),
      )
    }
    TacOrelse(tac1, tac2) => {
      let tac2 = intern_pure_tactic(ist, tac2)
      (ist.ltacvars, mk(TacOrelse(intern_pure_tactic(ist, tac1), tac2)))
    }
    TacFirst(l) =>
      (ist.ltacvars, mk(TacFirst(l.map(t => intern_pure_tactic(ist, t)))))
    TacSolve(l) =>
      (ist.ltacvars, mk(TacSolve(l.map(t => intern_pure_tactic(ist, t)))))
    TacArg(a) => (ist.ltacvars, tint_intern_tactic_as_arg(loc, onlytac, ist, a))
    TacSelect(sel, tac) =>
      (ist.ltacvars, mk(TacSelect(sel, intern_pure_tactic(ist, tac))))

    // For extensions
    TacAlias(s, l) => {
      let alias_ = interp_alias(s)
      match alias_.alias_deprecation {
        Some(o) =>
          tint_warn_deprecated_alias.emit(
            s,
            @lib.Deprecation::with_empty_qf(o),
            loc?,
          )
        None => ()
      }
      match alias_.alias_is_ml {
        Some(ml) => intern_check_ml_tac_alias(loc?, ml)
        None => ()
      }
      let l = l.map(a => tint_intern_tacarg(false, ist, a))
      (ist.ltacvars, mk(TacAlias(s, l)))
    }
    TacML(opn, l) => {
      let _ignore = interp_ml_tactic(opn)
      (
        ist.ltacvars,
        mk(TacML(opn, l.map(a => tint_intern_tacarg(false, ist, a)))),
      )
    }
  }
}

///|
/// [intern_tactic_as_arg loc onlytac ist a]
fn tint_intern_tactic_as_arg(
  loc : @lib.Loc?,
  onlytac : Bool,
  ist : @interp.GlobSign,
  a : RawTacticArg,
) -> GlobTacticExpr raise {
  match tint_intern_tacarg(onlytac, ist, a) {
    TacCall(_) | Reference(_) | TacGeneric(_, _) as a =>
      @lib.CAst::make(TacArg(a), loc?)
    Tacexp(a) => a.0
    ConstrMayEval(_) | TacFreshId(_) | TacPretype(_) | TacNumgoals as a =>
      if onlytac {
        tint_error_tactic_expected(loc)
      } else {
        @lib.CAst::make(TacArg(a), loc?)
      }
  }
}

///|
/// [intern_tactic_or_tacarg ist t]
pub fn intern_tactic_or_tacarg(
  ist : @interp.GlobSign,
  t : RawTacticExpr,
) -> GlobTacticExpr raise {
  tint_intern_tactic(false, ist, t)
}

///|
/// [intern_pure_tactic ist t]
pub fn intern_pure_tactic(
  ist : @interp.GlobSign,
  t : RawTacticExpr,
) -> GlobTacticExpr raise {
  tint_intern_tactic(true, ist, t)
}

///|
/// [intern_tactic_fun ist (var, body)]
fn tint_intern_tactic_fun(
  ist : @interp.GlobSign,
  f : GenTacticFunAst[
    RTrm,
    RTrm,
    RPat,
    RPat,
    RCst,
    RRef,
    RNam,
    ROccvar,
    RTacexpr,
    @pretyping.RLevel,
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
] raise {
  let (vars, body) = f
  let lfun = vars.fold(init=ist.ltacvars, tint_name_cons)
  (vars, intern_tactic_or_tacarg({ ..ist, ltacvars: lfun, }, body))
}

///|
/// [intern_tacarg onlytac ist a]
fn tint_intern_tacarg(
  onlytac : Bool,
  ist : @interp.GlobSign,
  a : RawTacticArg,
) -> GlobTacticArg raise {
  match a {
    Reference(r) => tint_intern_non_tactic_reference(ist, r)
    ConstrMayEval(c) => ConstrMayEval(tint_intern_constr_may_eval(ist, c))
    TacCall({ v: (f, Empty), .. }) =>
      tint_intern_isolated_tactic_reference(ist, f)
    TacCall({ loc, v: (f, l), }) => {
      let l = l.map(a => tint_intern_tacarg(false, ist, a))
      TacCall(
        @lib.CAst::make((tint_intern_applied_tactic_reference(ist, f), l), loc?),
      )
    }
    TacFreshId(x) => TacFreshId(x.map(s => tint_intern_string_or_var(ist, s)))
    TacPretype(c) => TacPretype(intern_constr(ist, c))
    TacNumgoals => TacNumgoals
    Tacexp(t) => Tacexp(GTacexpr(tint_intern_tactic(onlytac, ist, t.0)))
    TacGeneric(isquot, arg) => {
      let arg = intern_genarg(ist, arg)
      TacGeneric(isquot, arg)
    }
  }
}

///|
/// [intern_match_rule onlytac ist ?as_type rules]: reads the rules of a
/// Match Context or a Match.
fn tint_intern_match_rule(
  onlytac : Bool,
  ist : @interp.GlobSign,
  as_type~ : Bool = false,
  rules : @list.List[MatchRule[RPat, RawTacticExpr]],
) -> @list.List[MatchRule[GPat, GlobTacticExpr]] raise {
  match rules {
    More(All(tc), tail=tl) => {
      // [x :: rest]: [rest] is evaluated first
      let rest = tint_intern_match_rule(onlytac, ist, as_type~, tl)
      rest.prepend(All(tint_intern_tactic(onlytac, ist, tc)))
    }
    More(Pat(rl, mp, tc), tail=tl) => {
      let { ltacvars: lfun, .. } = ist
      let (lfun1, metas1, hyps) = tint_intern_match_goal_hyps(
        ist,
        as_type~,
        lfun,
        rl,
      )
      let (ido, metas2, pat) = tint_intern_pattern(ist, as_type~, lfun, mp)
      let ltacvars = tint_opt_cons(lfun1, ido).union(metas1)
      let ltacvars = ltacvars.union(metas2)
      let ist1 = { ..ist, ltacvars, }
      let rest = tint_intern_match_rule(onlytac, ist, as_type~, tl)
      rest.prepend(Pat(hyps, pat, tint_intern_tactic(onlytac, ist1, tc)))
    }
    Empty => @list.List([])
  }
}

///|
/// [intern_genarg ist arg]
pub fn intern_genarg(
  ist : @interp.GlobSign,
  arg : @pretyping.RawGenericArgument,
) -> @pretyping.GlobGenericArgument raise {
  match arg.view() {
    GAList(t, x) => {
      let l = x.map(x => intern_genarg(ist, x))
      @pretyping.Genarg::list_of_genargs(t, l)
    }
    GAOpt(t, x) =>
      match x {
        None => @pretyping.Genarg::opt_of_genarg(t, None)
        Some(x) => {
          let s = intern_genarg(ist, x)
          @pretyping.Genarg::opt_of_genarg(t, Some(s))
        }
      }
    GAPair(p, q) => {
      let p = intern_genarg(ist, p)
      let q = intern_genarg(ist, q)
      @pretyping.Genarg::pair_of_genargs(p, q)
    }
    GAExtra(_) => @interp.generic_intern(ist, arg).1
  }
}

///|
/// [used_all_ntnvars ntnvars]: ntnvars are also in ltacvars so using
/// [Genintern.with_used_ntnvars] may not see them even if they are used.
fn tint_used_all_ntnvars(
  ntnvars : @sorted_map.SortedMap[String, @interp.NtnvarStatus],
) -> @sorted_set.SortedSet[String] {
  let set_used = (status : @interp.NtnvarStatus) => {
    match status.ntnvar_used {
      Empty | More(true, ..) => ()
      More(false, tail=rest) => status.ntnvar_used = rest.prepend(true)
    }
  }
  let mut dom = @sorted_set.SortedSet::empty()
  for id, status in ntnvars {
    match status.ntnvar_typ {
      NtnInternTypeAny(_) => {
        set_used(status)
        dom = dom.insert(id)
      }
      NtnInternTypeOnlyBinder => ()
    }
  }
  dom
}

///|
/// [intern_ltac_in_term ?loc ist tac]
fn tint_intern_ltac_in_term(
  _loc : @lib.Loc?,
  ist : @interp.GlobSign,
  tac : RawTacticExpr,
) -> (@sorted_set.SortedSet[String], GlobTacticExpr) raise {
  let tac = intern_tactic_or_tacarg(ist, tac)
  (tint_used_all_ntnvars(ist.intern_sign.notation_variable_status), tac)
}

// Other entry points

///|
/// [glob_tactic t]
pub fn glob_tactic(t : RawTacticExpr) -> GlobTacticExpr raise {
  intern_pure_tactic(make_empty_glob_sign(strict=true), t)
}

///|
/// [glob_tactic_env l env binders t]
pub fn glob_tactic_env(
  l : @list.List[String],
  env : @kernel.Env,
  binders : @engine.UniverseBinders,
  t : RawTacticExpr,
) -> GlobTacticExpr raise {
  let ltacvars = l.fold(init=@sorted_set.SortedSet::empty(), (accu, x) => {
    accu.insert(x)
  })
  intern_pure_tactic(
    { ..@interp.empty_glob_sign(strict=true, env, binders), ltacvars, },
    t,
  )
}

///|
/// [aux stratvars s] of [intern_strategy].
fn tint_intern_strategy_aux(
  ist : @interp.GlobSign,
  stratvars : @sorted_set.SortedSet[String],
  s : RawStrategy,
) -> GlobStrategy raise {
  match s {
    StratVar(x) =>
      // We could make this whole branch assert false, since it's
      // unreachable except from plugins. But maybe it's useful if any
      // plug-in wants to craft a strategy by hand.
      if stratvars.contains(x.v) {
        StratVar(x.v)
      } else {
        @lib.user_err(
          loc?=x.loc,
          @lib.str("Unbound strategy") + @lib.spc() + @lib.str(x.v),
        )
      }
    StratConstr({ v: CRef(qid, None), .. }, true) if @library.idset_mem_qualid(
        qid, stratvars,
      ) => {
      let (_, x) = @library.repr_qualid(qid)
      StratVar(x)
    }
    StratConstr(c, b) => StratConstr(intern_constr(ist, c), b)
    StratFix(x, s) =>
      StratFix(x.v, tint_intern_strategy_aux(ist, stratvars.insert(x.v), s))
    StratId => StratId
    StratFail => StratFail
    StratRefl => StratRefl
    StratUnary(s, str) =>
      StratUnary(s, tint_intern_strategy_aux(ist, stratvars, str))
    StratBinary(s, str, str1) => {
      let str1 = tint_intern_strategy_aux(ist, stratvars, str1)
      StratBinary(s, tint_intern_strategy_aux(ist, stratvars, str), str1)
    }
    StratNAry(s, strs) =>
      StratNAry(s, strs.map(s => tint_intern_strategy_aux(ist, stratvars, s)))
    StratTerms(l) => StratTerms(l.map(c => intern_constr(ist, c)))
    StratHints(b, id) => StratHints(b, id)
    StratEval(r) => StratEval(intern_red_expr(ist, r))
    StratFold(c) => StratFold(intern_constr(ist, c))
    StratMatches(c) => {
      let (_, ip) = tint_intern_constr_pattern(
        ist,
        as_type=false,
        ltacvars=@sorted_set.SortedSet::empty(),
        c,
      )
      StratMatches(ip)
    }
    StratTactic(t) => {
      let it = intern_tactic_or_tacarg(ist, t)
      StratTactic(it)
    }
  }
}

///|
/// [intern_strategy ist s]
pub fn intern_strategy(
  ist : @interp.GlobSign,
  s : RawStrategy,
) -> GlobStrategy raise {
  tint_intern_strategy_aux(ist, @sorted_set.SortedSet::empty(), s)
}

// Registering

///|
/// [intern_ident' ist id]
fn tint_intern_ident1(
  ist : @interp.GlobSign,
  id : String,
) -> (@interp.GlobSign, String) {
  let lf = Ref(@sorted_set.SortedSet::empty())
  (ist, tint_intern_ident(lf, ist, id))
}

///|
/// [intern_ltac ist tac]
fn tint_intern_ltac(
  ist : @interp.GlobSign,
  tac : RawTacticExpr,
) -> GlobTacticExpr raise {
  intern_pure_tactic(ist, tac)
}

///|
/// [notation_subst ntnvars bindings (used_ntnvars, tac)]: substitution for
/// notations containing tactic-in-terms.
fn tint_notation_subst(
  ntnvars : @sorted_map.SortedMap[String, @interp.NtnvarStatus],
  bindings : (String) -> @pretyping.GlobConstr? raise,
  g : (@sorted_set.SortedSet[String], GlobTacticExpr),
) -> (@sorted_set.SortedSet[String], GlobTacticExpr) raise {
  let (used_ntnvars, tac) = g
  let mut accu : @list.List[(@lib.CAst[@kernel.Name], GlobTacticArg)] = @list.List([],
  )
  for id in @kernel.id_set_elements(used_ntnvars) {
    let b = bindings(id) catch {
      e if @lib.Loc::strip(e) is @library.GlobalizationError(_) => None
      e => raise e
    }
    match b {
      None => ()
      Some(c) => {
        let loc = @pretyping.loc_of_glob_constr(c)
        let c : GlobTacticArg = ConstrMayEval(ConstrTerm((c, None)))
        accu = accu.prepend((@lib.CAst::make(@kernel.Name::Name(id), loc?), c))
      }
    }
  }
  let bindings = accu
  // This is theoretically not correct due to potential variable capture,
  // but Ltac has no true variables so one cannot simply substitute
  if bindings.is_empty() {
    (@sorted_set.SortedSet::empty(), tac)
  } else {
    (
      tint_used_all_ntnvars(ntnvars),
      @lib.CAst::make(TacLetIn(false, bindings, tac)),
    )
  }
}

///|
fn init_tacintern_part2_1() -> Unit {
  let intern_intro_pattern = (
    ist : @interp.GlobSign,
    pat : @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]],
  ) => {
    let lf = Ref(@sorted_set.SortedSet::empty())
    let ans = tint_intern_intro_pattern(lf, ist, pat)
    let ist = { ..ist, ltacvars: lf.val, }
    (ist, ans)
  }
  @interp.register_intern0(wit_intropattern, (ist, p) => {
    intern_intro_pattern(ist, p)
  })
  @interp.register_intern0(wit_simple_intropattern, (ist, p) => {
    intern_intro_pattern(ist, p)
  })
}

///|
fn init_tacintern_part2_2() -> Unit {
  let intern_clause = (
    ist : @interp.GlobSign,
    cl : @pretyping.ClauseExpr[@lib.CAst[String]],
  ) => {
    let ans = tint_intern_clause(ist, cl)
    (ist, ans)
  }
  @interp.register_intern0(@tactics.wit_clause_dft_concl, (ist, cl) => {
    intern_clause(ist, cl)
  })
}

///|
fn init_tacintern_part2_3() -> Unit {
  @interp.register_intern0(@tactics.wit_int_or_var, (ist, x) => {
    (ist, tint_intern_int_or_var(ist, x))
  })
  @interp.register_intern0(@tactics.wit_nat_or_var, (ist, x) => {
    (ist, tint_intern_int_or_var(ist, x))
  })
  @interp.register_intern0(@tactics.wit_smart_global, (ist, x) => {
    (ist, tint_intern_smart_global(ist, x))
  })
  @interp.register_intern0(@tactics.wit_ref, (ist, x) => {
    (ist, tint_intern_global_reference(ist, x))
  })
  @interp.register_intern0(@tactics.wit_pre_ident, (ist, c) => (ist, c))
  @interp.register_intern0(@tactics.wit_ident, (ist, id) => {
    tint_intern_ident1(ist, id)
  })
  @interp.register_intern0(@tactics.wit_hyp, (ist, x) => {
    (ist, intern_hyp(ist, x))
  })
  @interp.register_intern0(wit_tactic, (ist, x) => {
    (ist, intern_tactic_or_tacarg(ist, x))
  })
  @interp.register_intern_constr(wit_ltac_in_term, (loc, ist, tac) => {
    tint_intern_ltac_in_term(loc, ist, tac)
  })
  @tactics.Gentactic::register_intern(wit_ltac, (ist, x) => {
    (ist, tint_intern_ltac(ist, x))
  })
  @interp.register_intern0(wit_quant_hyp, (ist, x) => {
    (ist, tint_intern_quantified_hypothesis(ist, x))
  })
  @interp.register_intern0(@tactics.wit_constr, (ist, c) => {
    (ist, intern_constr(ist, c))
  })
  @interp.register_intern0(@tactics.wit_uconstr, (ist, c) => {
    (ist, intern_constr(ist, c))
  })
  @interp.register_intern0(@tactics.wit_open_constr, (ist, c) => {
    (ist, intern_constr(ist, c))
  })
  @interp.register_intern0(@tactics.wit_red_expr, (ist, x) => {
    (ist, intern_red_expr(ist, x))
  })
  @interp.register_intern0(wit_bindings, (ist, x) => {
    (ist, tint_intern_bindings(ist, x))
  })
  @interp.register_intern0(wit_constr_with_bindings, (ist, x) => {
    (ist, intern_constr_with_bindings(ist, x))
  })
  @interp.register_intern0(wit_destruction_arg, (ist, x) => {
    (ist, tint_intern_destruction_arg(ist, x))
  })
}

///|
fn init_tacintern_part2_4() -> Unit {
  @interp.register_ntn_subst0(wit_ltac_in_term, (ntnvars, bindings, g) => {
    tint_notation_subst(ntnvars, bindings, g)
  })
}
