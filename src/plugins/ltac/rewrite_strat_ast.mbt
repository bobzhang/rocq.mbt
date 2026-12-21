// Port of plugins/ltac/rewriteStratAst.ml: the abstract syntax of rewriting
// strategies.
//
// Deviations:
// * The constructors of [unary_strategy] are prefixed ([USubterms],
//   [UTry], ...: [Try], [Any], [Progress], [Repeat] would clash with other
//   constructors of the package); [Compose] and [Choice] keep their names.
// * [map_strategy] and [pr_strategy] are error-polymorphic: their callbacks
//   may raise (the callbacks are applied in OCaml's evaluation order: in
//   [StratBinary] the right strategy is mapped first, as OCaml evaluates
//   constructor arguments right to left).
// * [strategy_of_ast]'s [StratVar] on an unbound identifier ([Id.Map.get],
//   which raises [Not_found] and is never caught) aborts. The function given
//   to [Strategies.fix] cannot raise: an error while building the body is
//   raised when the resulting strategy is applied, which is when OCaml
//   raises it ([fix] builds the body each time it is applied).

///|
/// [unary_strategy]
#derive(Eq, Debug)
pub(all) enum UnaryStrategy {
  USubterms
  USubterm
  UInnermost
  UOutermost
  UBottomup
  UTopdown
  UProgress
  UTry
  UAny
  URepeat
}

///|
/// [binary_strategy]
#derive(Eq, Debug)
pub(all) enum BinaryStrategy {
  Compose
}

///|
/// [nary_strategy]
#derive(Eq, Debug)
pub(all) enum NaryStrategy {
  Choice
}

///|
/// [('constr, 'constr_pattern, 'redexpr, 'id, 'tactic) strategy_ast]
pub(all) enum StrategyAst[C, P, R, I, T] {
  StratId
  StratFail
  StratRefl
  StratUnary(UnaryStrategy, StrategyAst[C, P, R, I, T])
  StratBinary(
    BinaryStrategy,
    StrategyAst[C, P, R, I, T],
    StrategyAst[C, P, R, I, T],
  )
  StratNAry(NaryStrategy, @list.List[StrategyAst[C, P, R, I, T]])
  StratConstr(C, Bool)
  StratTerms(@list.List[C])
  StratHints(Bool, String)
  StratEval(R)
  StratFold(C)
  StratVar(I)
  StratFix(I, StrategyAst[C, P, R, I, T])
  StratMatches(P)
  StratTactic(T)
}

///|
/// [map_strategy f g h i j]
pub fn[A, B, C, D, E, F, G, H, I, J] map_strategy(
  f : (A) -> B raise?,
  g : (C) -> D raise?,
  h : (E) -> F raise?,
  i : (G) -> H raise?,
  j : (I) -> J raise?,
  s : StrategyAst[A, C, E, G, I],
) -> StrategyAst[B, D, F, H, J] raise? {
  match s {
    StratId => StratId
    StratFail => StratFail
    StratRefl => StratRefl
    StratUnary(s, str) => StratUnary(s, map_strategy(f, g, h, i, j, str))
    StratBinary(s, str, str2) => {
      let str2 = map_strategy(f, g, h, i, j, str2)
      let str = map_strategy(f, g, h, i, j, str)
      StratBinary(s, str, str2)
    }
    StratNAry(s, strs) => {
      let res = []
      for x in strs {
        res.push(map_strategy(f, g, h, i, j, x))
      }
      StratNAry(s, @list.List(res))
    }
    StratConstr(c, b) => StratConstr(f(c), b)
    StratTerms(l) => {
      let res = []
      for x in l {
        res.push(f(x))
      }
      StratTerms(@list.List(res))
    }
    StratHints(b, id) => StratHints(b, id)
    StratEval(r) => StratEval(h(r))
    StratFold(c) => StratFold(f(c))
    StratVar(id) => StratVar(i(id))
    StratFix(id, s) => {
      let s = map_strategy(f, g, h, i, j, s)
      StratFix(i(id), s)
    }
    StratMatches(c) => StratMatches(g(c))
    StratTactic(t) => StratTactic(j(t))
  }
}

///|
fn pr_ustrategy(s : UnaryStrategy) -> @lib.Pp {
  match s {
    USubterms => @lib.str("subterms")
    USubterm => @lib.str("subterm")
    UInnermost => @lib.str("innermost")
    UOutermost => @lib.str("outermost")
    UBottomup => @lib.str("bottomup")
    UTopdown => @lib.str("topdown")
    UProgress => @lib.str("progress")
    UTry => @lib.str("try")
    UAny => @lib.str("any")
    URepeat => @lib.str("repeat")
  }
}

///|
fn rsa_paren(p : @lib.Pp) -> @lib.Pp {
  @lib.str("(") + p + @lib.str(")")
}

///|
fn[C, P, R, I, T] pr_strategy0(
  prc : (C) -> @lib.Pp raise?,
  prcp : (P) -> @lib.Pp raise?,
  prr : (R) -> @lib.Pp raise?,
  prid : (I) -> @lib.Pp raise?,
  prtac : (T) -> @lib.Pp raise?,
  s : StrategyAst[C, P, R, I, T],
) -> @lib.Pp raise? {
  match s {
    StratId => @lib.str("id")
    StratFail => @lib.str("fail")
    StratRefl => @lib.str("refl")
    str => rsa_paren(pr_strategy(prc, prcp, prr, prid, prtac, str))
  }
}

///|
fn[C, P, R, I, T] pr_strategy1(
  prc : (C) -> @lib.Pp raise?,
  prcp : (P) -> @lib.Pp raise?,
  prr : (R) -> @lib.Pp raise?,
  prid : (I) -> @lib.Pp raise?,
  prtac : (T) -> @lib.Pp raise?,
  s : StrategyAst[C, P, R, I, T],
) -> @lib.Pp raise? {
  match s {
    StratUnary(s, str) => {
      // OCaml evaluates the operands of [++] right to left
      let rest = pr_strategy1(prc, prcp, prr, prid, prtac, str)
      pr_ustrategy(s) + @lib.spc() + rest
    }
    StratNAry(Choice, strs) =>
      @lib.str("choice") +
      @lib.brk(1, 2) +
      prlist_with_sep_r(
        @lib.spc,
        str => @lib.hov(0, pr_strategy0(prc, prcp, prr, prid, prtac, str)),
        strs,
      )
    StratConstr(c, true) => prc(c)
    StratConstr(c, false) => {
      let pc = prc(c)
      @lib.str("<-") + @lib.spc() + pc
    }
    StratVar(id) => prid(id)
    StratTerms(cl) => {
      let p = pr_sequence_r(prc, cl)
      @lib.str("terms") + @lib.spc() + p
    }
    StratHints(old, id) => {
      let cmd = if old { "old_hints" } else { "hints" }
      @lib.str(cmd) + @lib.spc() + @lib.str(id)
    }
    StratEval(r) => {
      let p = prr(r)
      @lib.str("eval") + @lib.spc() + p
    }
    StratFold(c) => {
      let p = prc(c)
      @lib.str("fold") + @lib.spc() + p
    }
    StratMatches(p) => {
      let p = prcp(p)
      @lib.str("pattern") + @lib.spc() + p
    }
    StratTactic(t) => {
      let p = prtac(t)
      @lib.str("tactic") + @lib.spc() + p
    }
    str => pr_strategy0(prc, prcp, prr, prid, prtac, str)
  }
}

///|
fn[C, P, R, I, T] pr_strategy2(
  prc : (C) -> @lib.Pp raise?,
  prcp : (P) -> @lib.Pp raise?,
  prr : (R) -> @lib.Pp raise?,
  prid : (I) -> @lib.Pp raise?,
  prtac : (T) -> @lib.Pp raise?,
  s : StrategyAst[C, P, R, I, T],
) -> @lib.Pp raise? {
  match s {
    StratBinary(Compose, str1, str2) => {
      let p2 = @lib.hov(0, pr_strategy1(prc, prcp, prr, prid, prtac, str2))
      let p1 = pr_strategy2(prc, prcp, prr, prid, prtac, str1)
      p1 + @lib.str(";") + @lib.spc() + p2
    }
    str => @lib.hov(0, pr_strategy1(prc, prcp, prr, prid, prtac, str))
  }
}

///|
/// [pr_strategy prc prcp prr prid prtac]
pub fn[C, P, R, I, T] pr_strategy(
  prc : (C) -> @lib.Pp raise?,
  prcp : (P) -> @lib.Pp raise?,
  prr : (R) -> @lib.Pp raise?,
  prid : (I) -> @lib.Pp raise?,
  prtac : (T) -> @lib.Pp raise?,
  s : StrategyAst[C, P, R, I, T],
) -> @lib.Pp raise? {
  match s {
    StratFix(id, s) => {
      let ps = @lib.hov(0, pr_strategy1(prc, prcp, prr, prid, prtac, s))
      let pid = prid(id)
      @lib.str("fix") +
      @lib.spc() +
      pid +
      @lib.spc() +
      @lib.str(":=") +
      @lib.spc() +
      ps
    }
    str => pr_strategy2(prc, prcp, prr, prid, prtac, str)
  }
}

///|
/// The interpreted strategies given to [strategy_of_ast].
pub type InterpStrategyAst = StrategyAst[
  (@pretyping.GlobConstr, @proofs.DelayedOpenConstr),
  @pretyping.ConstrPattern,
  @proofs.DelayedOpen[@tactics.RedExpr],
  String,
  @engine.Tactic[Unit],
]

///|
fn rsa_strategy_of_ast(
  bindings : @sorted_map.SortedMap[String, @tactics.Strategy],
  s : InterpStrategyAst,
) -> @tactics.Strategy raise {
  match s {
    StratId => @tactics.Strategies::id()
    StratFail => @tactics.Strategies::fail()
    StratRefl => @tactics.Strategies::refl()
    StratUnary(f, s) => {
      let s2 = rsa_strategy_of_ast(bindings, s)
      let f2 : (@tactics.Strategy) -> @tactics.Strategy = match f {
        USubterms => @tactics.Strategies::all_subterms
        USubterm => @tactics.Strategies::one_subterm
        UInnermost => @tactics.Strategies::innermost
        UOutermost => @tactics.Strategies::outermost
        UBottomup => @tactics.Strategies::bottomup
        UTopdown => @tactics.Strategies::topdown
        UProgress => @tactics.Strategies::progress
        UTry => @tactics.Strategies::try_
        UAny => @tactics.Strategies::any
        URepeat => @tactics.Strategies::repeat
      }
      f2(s2)
    }
    StratBinary(f, s, t) => {
      let s2 = rsa_strategy_of_ast(bindings, s)
      let t2 = rsa_strategy_of_ast(bindings, t)
      match f {
        Compose => @tactics.Strategies::seq(s2, t2)
      }
    }
    StratNAry(Choice, strs) => {
      let res = []
      for x in strs {
        res.push(rsa_strategy_of_ast(bindings, x))
      }
      match res {
        [] => abort("Assert_failure: RewriteStratAst.strategy_of_ast")
        [s, .. strs] => {
          let mut acc = s
          for x in strs {
            acc = @tactics.Strategies::choice(acc, x)
          }
          acc
        }
      }
    }
    StratConstr((_, c), b) =>
      @tactics.Strategies::one_lemma(c, b, None, AllOccurrences)
    StratHints(old, id) =>
      if old {
        @tactics.Strategies::old_hints(id)
      } else {
        @tactics.Strategies::hints(id)
      }
    StratTerms(l) => @tactics.Strategies::lemmas(l.map(p => (p.1, true, None)))
    StratEval(r) =>
      @tactics.Strategies::with_env((env, sigma) => {
        let (sigma, r) = r(env, sigma)
        (sigma, @tactics.Strategies::reduce(r))
      })
    StratFold(c) => @tactics.Strategies::fold_glob(c.0)
    StratVar(id) =>
      match bindings.get(id) {
        Some(s) => s
        None => abort("Not_found: RewriteStratAst.strategy_of_ast")
      }
    StratFix(id, s) =>
      // [Strategies.fix] applies its function when the strategy is run and
      // runs the result at once: an error of [aux] is raised there, as in
      // OCaml.
      @tactics.Strategies::fix(self => {
        rsa_strategy_of_ast(bindings.insert(id, self), s) catch {
          e => { strategy: _ => raise e, }
        }
      })
    StratMatches(p) => @tactics.Strategies::matches(p)
    StratTactic(t) => @tactics.Strategies::ltac1_tactic_call(t)
  }
}

///|
/// [strategy_of_ast s]
pub fn strategy_of_ast(s : InterpStrategyAst) -> @tactics.Strategy raise {
  rsa_strategy_of_ast(@sorted_map.SortedMap::empty(), s)
}
