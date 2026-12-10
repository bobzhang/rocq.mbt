// Port of plugins/ltac/tactic_matching.ml: extends Matching with the main
// logic for Ltac's (lazy)match and (lazy)match goal.
//
// Deviations:
// * ['a t] is [TacMatchResult[A]]; [Id.Map.t] is
//   [@sorted_map.SortedMap[String, _]] (the iteration order of these maps is
//   not observable here).
// * The functor [PatternMatching (E : StaticEnvironment)] is a set of
//   top-level functions taking the static environment [E] as a
//   [TmatchEnv] argument.
// * The pattern-matching monad ['a m = { stream : 'r. ('a -> unit t -> 'r
//   tac) -> unit t -> 'r tac }] has a rank-2 field; here the answer type
//   ['r] is a type parameter of the record ([TmatchM[A, R]]): every use
//   instantiates it with the type of [run]'s result. The stream functions
//   [raise], as OCaml exceptions escape them (errors raised while building
//   the tactic, e.g. the user errors of ill-formed second-order patterns
//   raised by [Constr_matching.extended_matches]); this is why [match_term]
//   and [match_goal] are [raise]: as upstream, the first rule is matched
//   when the tactic is built.
// * The construction order follows OCaml's right-to-left evaluation of the
//   operands of [<*>] (e.g. in [hyp_match_body_and_type] the type pattern
//   is matched before the body pattern, and in [rule_match_goal] the
//   conclusion pattern after the hypothesis patterns are set up).
// * [Exninfo.reify ()]/[~info] are dropped ([Exninfo] is not ported);
//   [Not_coherent_metas] is the private suberror [TmatchNotCoherentMetas].

///|
/// ['a Tactic_matching.t]: the type of matching successes. It contains the
/// left-hand side of the corresponding matching rule, a matching
/// substitution, a context substitution mapping identifiers to contexts, and
/// a term substitution mapping the matched hypotheses.
pub(all) struct TacMatchResult[A] {
  subst : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap)
  context : @sorted_map.SortedMap[String, @pretyping.MatchingContext]
  terms : @sorted_map.SortedMap[String, @kernel.Constr]
  lhs : A
}

///|
/// The rules given to [match_term] / [match_goal].
pub type TacMatchRules = @list.List[
  MatchRule[
    (@pretyping.BindingBoundVars, @pretyping.ConstrPattern),
    GlobTacticExpr,
  ],
]

// Utilities ------------------------------------------------------------------

///|
/// [adjust]: some of the functions of [Matching] return the substitution
/// with a [patvar_map] instead of an [extended_patvar_map]; [adjust] coerces
/// substitutions of the former type to the latter.
fn tmatch_adjust(
  s : (@pretyping.BoundIdentMap, @pretyping.PatvarMap),
) -> (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap) {
  let (l, lc) = s
  (l, lc.map((_, c) => (@list.List([]), c)))
}

///|
/// [id_map_try_add id x m]: adds a binding if the identifier is [Some id].
fn[X] tmatch_id_map_try_add(
  id : String?,
  x : X,
  m : @sorted_map.SortedMap[String, X],
) -> @sorted_map.SortedMap[String, X] {
  match id {
    Some(id) => m.insert(id, x)
    None => m
  }
}

///|
/// [id_map_try_add_name id x m]: adds a binding if the name is [Name id].
fn[X] tmatch_id_map_try_add_name(
  id : @kernel.Name,
  x : X,
  m : @sorted_map.SortedMap[String, X],
) -> @sorted_map.SortedMap[String, X] {
  match id {
    Name(id) => m.insert(id, x)
    Anonymous => m
  }
}

///|
/// [id_map_right_biased_union m1 m2]: union of two maps; in case of
/// conflict, the binding of the right-hand argument shadows that of the
/// left-hand argument.
fn[X] tmatch_id_map_right_biased_union(
  m1 : @sorted_map.SortedMap[String, X],
  m2 : @sorted_map.SortedMap[String, X],
) -> @sorted_map.SortedMap[String, X] {
  if m1.is_empty() {
    m2 // Don't reconstruct the whole map
  } else {
    m2.fold(init=m1, (acc, k, v) => acc.insert(k, v))
  }
}

///|
/// [is_empty_subst (ln, lm)]
fn tmatch_is_empty_subst(
  s : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap),
) -> Bool {
  s.0.is_empty() && s.1.is_empty()
}

// Non-linear patterns ---------------------------------------------------------
//
// The patterns of Ltac are not necessarily linear. Non-linear patterns are
// partially handled by the Matching module, however goal patterns are not
// primitive to Matching, hence we must deal with non-linearity between
// hypotheses and conclusion. Subterms are considered equal up to the
// equality implemented in [equal_instances].

///|
/// [equal_instances env sigma (ctx', c') (ctx, c)]
fn tmatch_equal_instances(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  i1 : (@list.List[String], @kernel.Constr),
  i2 : (@list.List[String], @kernel.Constr),
) -> Bool {
  let (ctx_, c_) = i1
  let (ctx, c) = i2
  // How to compare instances? Do we want the terms to be convertible?
  // unifiable? Do we want the universe levels to be relevant?
  // (historically, conv_x is used)
  ctx == ctx_ && @pretyping.is_conv(env, sigma, c_, c)
}

///|
/// [exception Not_coherent_metas]
priv suberror TmatchNotCoherentMetas

///|
/// [verify_metas_coherence env sigma (ln1, lcm) (ln, lm)]: merges two
/// substitutions. Raises [Not_coherent_metas] when encountering two
/// instances of the same metavariable which are not equal according to
/// [equal_instances].
fn tmatch_verify_metas_coherence(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s1 : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap),
  s2 : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap),
) -> (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap) raise TmatchNotCoherentMetas {
  let (ln1, lcm) = s1
  let (ln, lm) = s2
  // [Id.Map.merge merge lcm lm]
  let merged_metas = lcm.fold(init=lm, (acc, id, c1) => {
    match lm.get(id) {
      None => acc.insert(id, c1)
      Some(c2) =>
        if tmatch_equal_instances(env, sigma, c1, c2) {
          acc.insert(id, c1)
        } else {
          raise TmatchNotCoherentMetas
        }
    }
  })
  // [ln +++ ln1] with [lfun1 +++ lfun2 = Id.Map.fold Id.Map.add lfun1 lfun2]
  // (ppedrot: Is that even correct?)
  let merged = ln.fold(init=ln1, (acc, k, v) => acc.insert(k, v))
  (merged, merged_metas)
}

///|
/// [matching_error]
fn tmatch_matching_error() -> Error {
  @lib.UserError(None, @lib.str("No matching clauses for match."))
}

///|
/// The static environment of the functor [PatternMatching]: they do not
/// change during matching.
priv struct TmatchEnv {
  env : @kernel.Env
  sigma : @engine.EvarMap
}

// The pattern-matching monad --------------------------------------------------
//
// To focus on the algorithmic portion of pattern-matching, the bookkeeping is
// relegated to a monad: the composition of the backtracking monad of the
// tactics with a "writer" effect.

///|
/// ['a m] (the answer type ['r] is the parameter [R]).
priv struct TmatchM[A, R] {
  stream : (
    (A, TacMatchResult[Unit]) -> @engine.Tactic[R] raise,
    TacMatchResult[Unit],
  ) -> @engine.Tactic[R] raise
}

///|
/// [empty_subst]
fn tmatch_empty_subst() -> (
  @pretyping.BoundIdentMap,
  @pretyping.ExtendedPatvarMap,
) {
  (@sorted_map.SortedMap::empty(), @sorted_map.SortedMap::empty())
}

///|
/// [subst_prod s1 s2]: composes two substitutions using
/// [verify_metas_coherence]. It must be a monoid with neutral element
/// [empty_subst]. Raises [Not_coherent_metas] when composition cannot be
/// achieved.
fn tmatch_subst_prod(
  e : TmatchEnv,
  s1 : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap),
  s2 : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap),
) -> (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap) raise TmatchNotCoherentMetas {
  if tmatch_is_empty_subst(s1) {
    s2
  } else if tmatch_is_empty_subst(s2) {
    s1
  } else {
    tmatch_verify_metas_coherence(e.env, e.sigma, s1, s2)
  }
}

///|
/// [merge m1 m2]: merges two writers (and ignores the first value
/// component).
fn[A, B] tmatch_merge(
  e : TmatchEnv,
  m1 : TacMatchResult[A],
  m2 : TacMatchResult[B],
) -> TacMatchResult[B]? {
  let subst = tmatch_subst_prod(e, m1.subst, m2.subst) catch {
    TmatchNotCoherentMetas => return None
  }
  Some({
    subst,
    // [context_subst_prod]
    context: tmatch_id_map_right_biased_union(m1.context, m2.context),
    // [term_subst_prod]
    terms: tmatch_id_map_right_biased_union(m1.terms, m2.terms),
    lhs: m2.lhs,
  })
}

///|
/// Monadic [return]: returns a single success with empty substitutions.
fn[A, R] tmatch_return(lhs : A) -> TmatchM[A, R] {
  { stream: (k, ctx) => k(lhs, ctx), }
}

///|
/// Monadic bind: each success of [x] is replaced by the successes of
/// [f x]. The substitutions of [x] and [f x] are composed, dropping the
/// apparent successes when the substitutions are not coherent.
fn[A, B, R] tmatch_bind(
  m : TmatchM[A, R],
  f : (A) -> TmatchM[B, R] raise,
) -> TmatchM[B, R] {
  { stream: (k, ctx) => (m.stream)((x, ctx) => (f(x).stream)(k, ctx), ctx), }
}

///|
/// [(<*>)]: a variant of bind when the first argument returns [unit].
fn[A, R] tmatch_seq(m : TmatchM[Unit, R], y : TmatchM[A, R]) -> TmatchM[A, R] {
  { stream: (k, ctx) => (m.stream)((_, ctx) => (y.stream)(k, ctx), ctx), }
}

///|
/// Failure of the pattern-matching monad: no success.
fn[A, R] tmatch_fail() -> TmatchM[A, R] {
  { stream: (_, _) => @engine.tcl_zero(tmatch_matching_error()), }
}

///|
/// [run m]
fn[A] tmatch_run(
  m : TmatchM[A, TacMatchResult[A]],
) -> @engine.Tactic[TacMatchResult[A]] raise {
  let ctx : TacMatchResult[Unit] = {
    subst: tmatch_empty_subst(),
    context: @sorted_map.SortedMap::empty(),
    terms: @sorted_map.SortedMap::empty(),
    lhs: (),
  }
  let eval : (A, TacMatchResult[Unit]) -> @engine.Tactic[TacMatchResult[A]] raise = (
    lhs,
    ctx,
  ) => {
    @engine.tcl_unit({
      subst: ctx.subst,
      context: ctx.context,
      terms: ctx.terms,
      lhs,
    })
  }
  (m.stream)(eval, ctx)
}

///|
/// [pick l e]: chooses in a list, in the same order as the list.
fn[A, R] tmatch_pick(l : @list.List[A], e : Error) -> TmatchM[A, R] {
  match l {
    Empty => { stream: (_, _) => @engine.tcl_zero(e), }
    More(x, tail=l) =>
      {
        stream: (k, ctx) => {
          @engine.tcl_or(k(x, ctx), e => (tmatch_pick(l, e).stream)(k, ctx))
        },
      }
  }
}

///|
/// [put subst context terms]: declares a substitution, a context
/// substitution and a term substitution.
fn[R] tmatch_put(
  e : TmatchEnv,
  subst : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap),
  context : @sorted_map.SortedMap[String, @pretyping.MatchingContext],
  terms : @sorted_map.SortedMap[String, @kernel.Constr],
) -> TmatchM[Unit, R] {
  let s : TacMatchResult[Unit] = { subst, context, terms, lhs: (), }
  {
    stream: (k, ctx) => {
      match tmatch_merge(e, s, ctx) {
        None => @engine.tcl_zero(tmatch_matching_error())
        Some(s) => k((), s)
      }
    },
  }
}

///|
/// [put_subst subst]: declares a substitution.
fn[R] tmatch_put_subst(
  e : TmatchEnv,
  subst : (@pretyping.BoundIdentMap, @pretyping.ExtendedPatvarMap),
) -> TmatchM[Unit, R] {
  tmatch_put(
    e,
    subst,
    @sorted_map.SortedMap::empty(),
    @sorted_map.SortedMap::empty(),
  )
}

///|
/// [put_terms terms]: declares a term substitution.
fn[R] tmatch_put_terms(
  e : TmatchEnv,
  terms : @sorted_map.SortedMap[String, @kernel.Constr],
) -> TmatchM[Unit, R] {
  tmatch_put(e, tmatch_empty_subst(), @sorted_map.SortedMap::empty(), terms)
}

// Pattern-matching ------------------------------------------------------------

///|
/// The [map s (e, info)] stream of [pattern_match_term] on a [Subterm]
/// pattern.
fn[A, R] tmatch_map_subterm(
  en : TmatchEnv,
  id_ctxt : String?,
  lhs : A,
  s : @clib.IStream[@pretyping.MatchingResult],
  e : Error,
) -> TmatchM[A, R] {
  {
    stream: (k, ctx) => {
      match s.peek() {
        INil => @engine.tcl_zero(e)
        ICons({ m_sub, m_ctx, }, s) => {
          let subst = tmatch_adjust(m_sub)
          let context = tmatch_id_map_try_add(
            id_ctxt,
            m_ctx,
            @sorted_map.SortedMap::empty(),
          )
          let terms = @sorted_map.SortedMap::empty()
          let nctx : TacMatchResult[Unit] = { subst, context, terms, lhs: (), }
          match tmatch_merge(en, ctx, nctx) {
            None => (tmatch_map_subterm(en, id_ctxt, lhs, s, e).stream)(k, ctx)
            Some(nctx) =>
              @engine.tcl_or(k(lhs, nctx), e => {
                (tmatch_map_subterm(en, id_ctxt, lhs, s, e).stream)(k, ctx)
              })
          }
        }
      }
    },
  }
}

///|
/// [pattern_match_term pat term lhs]: returns the possible matchings of
/// [term] with the pattern [pat => lhs].
fn[A, R] tmatch_pattern_match_term(
  e : TmatchEnv,
  pat : MatchPattern[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern)],
  term : @kernel.Constr,
  lhs : A,
) -> TmatchM[A, R] raise {
  match pat {
    Term(p) => {
      let s = @pretyping.extended_matches(e.env, e.sigma, p, term) catch {
        @pretyping.PatternMatchingFailure => return tmatch_fail()
        err => raise err
      }
      let r = tmatch_return(lhs)
      tmatch_seq(tmatch_put_subst(e, s), r)
    }
    Subterm(id_ctxt, p) =>
      tmatch_map_subterm(
        e,
        id_ctxt,
        lhs,
        @pretyping.match_subterm(e.env, e.sigma, p, term),
        tmatch_matching_error(),
      )
  }
}

///|
/// [rule_match_term term rule]: matches the term [term] with the matching
/// rule [rule].
fn[T, R] tmatch_rule_match_term(
  e : TmatchEnv,
  term : @kernel.Constr,
  rule : MatchRule[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern), T],
) -> TmatchM[T, R] raise {
  match rule {
    All(lhs) => tmatch_return(lhs) // [wildcard_match_term]
    Pat(Empty, pat, lhs) => tmatch_pattern_match_term(e, pat, term, lhs)
    // Rules with hypotheses, only work in match goal.
    Pat(_) => tmatch_fail()
  }
}

///|
/// [match_term e term rules]: matches the term [term] with the set of
/// matching rules [rules].
fn[T, R] tmatch_match_term(
  en : TmatchEnv,
  e : Error,
  term : @kernel.Constr,
  rules : @list.List[
    MatchRule[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern), T],
  ],
) -> TmatchM[T, R] {
  match rules {
    Empty => { stream: (_, _) => @engine.tcl_zero(e), }
    More(r, tail=rules) =>
      {
        stream: (k, ctx) => {
          let head = tmatch_rule_match_term(en, term, r)
          @engine.tcl_or((head.stream)(k, ctx), e => {
            (tmatch_match_term(en, e, term, rules).stream)(k, ctx)
          })
        },
      }
  }
}

///|
/// [hyp_match_type except hypname pat hyps]: matches a single hypothesis
/// pattern [hypname:pat] against the hypotheses in [hyps]. Tries the
/// hypotheses in order. For each success returns the name of the matched
/// hypothesis.
fn[R] tmatch_hyp_match_type(
  e : TmatchEnv,
  except : @sorted_set.SortedSet[String],
  hypname : @kernel.Name,
  pat : MatchPattern[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern)],
  hyps : @kernel.NamedContext,
) -> TmatchM[String, R] {
  tmatch_bind(tmatch_pick(hyps, tmatch_matching_error()), decl => {
    let id = decl.id()
    if except.contains(id) {
      tmatch_fail()
    } else {
      // [pattern_match_term pat (get_type decl) () <*> put_terms .. <*>
      // return id]: operands evaluated right to left
      let r = tmatch_return(id)
      let p = tmatch_put_terms(
        e,
        tmatch_id_map_try_add_name(
          hypname,
          @kernel.Constr::Var(id),
          @sorted_map.SortedMap::empty(),
        ),
      )
      let m = tmatch_pattern_match_term(e, pat, decl.get_type(), ())
      tmatch_seq(tmatch_seq(m, p), r)
    }
  })
}

///|
/// [hyp_match_body_and_type except hypname bodypat typepat hyps]: matches a
/// single hypothesis pattern [hypname := bodypat : typepat] against the
/// hypotheses in [hyps]. Tries the hypotheses in order. For each success
/// returns the name of the matched hypothesis.
fn[R] tmatch_hyp_match_body_and_type(
  e : TmatchEnv,
  except : @sorted_set.SortedSet[String],
  hypname : @kernel.Name,
  bodypat : MatchPattern[
    (@pretyping.BindingBoundVars, @pretyping.ConstrPattern),
  ],
  typepat : MatchPattern[
    (@pretyping.BindingBoundVars, @pretyping.ConstrPattern),
  ],
  hyps : @kernel.NamedContext,
) -> TmatchM[String, R] {
  tmatch_bind(tmatch_pick(hyps, tmatch_matching_error()), decl => {
    match decl {
      NLocalDef(id, _, body, hyp) =>
        if except.contains(id) {
          tmatch_fail()
        } else {
          // [pattern_match_term bodypat body () <*> pattern_match_term typepat
          // hyp () <*> put_terms .. <*> return id]: operands evaluated right
          // to left
          let r = tmatch_return(id)
          let p = tmatch_put_terms(
            e,
            tmatch_id_map_try_add_name(
              hypname,
              @kernel.Constr::Var(id),
              @sorted_map.SortedMap::empty(),
            ),
          )
          let mt = tmatch_pattern_match_term(e, typepat, hyp, ())
          let mb = tmatch_pattern_match_term(e, bodypat, body, ())
          tmatch_seq(tmatch_seq(tmatch_seq(mb, mt), p), r)
        }
      NLocalAssum(_) => tmatch_fail()
    }
  })
}

///|
/// [hyp_match except pat hyps]: dispatches to [hyp_match_type] or
/// [hyp_match_body_and_type] depending on whether [pat] is [Hyp _] or
/// [Def _].
fn[R] tmatch_hyp_match(
  e : TmatchEnv,
  except : @sorted_set.SortedSet[String],
  pat : MatchContextHyps[
    (@pretyping.BindingBoundVars, @pretyping.ConstrPattern),
  ],
  hyps : @kernel.NamedContext,
) -> TmatchM[String, R] {
  match pat {
    Hyp({ v: hypname, .. }, typepat) =>
      tmatch_hyp_match_type(e, except, hypname, typepat, hyps)
    Def({ v: hypname, .. }, bodypat, typepat) =>
      tmatch_hyp_match_body_and_type(e, except, hypname, bodypat, typepat, hyps)
  }
}

///|
/// [hyp_pattern_list_match except pats hyps lhs]: matches the list of
/// patterns [pats] against the hypotheses in [hyps], and eventually returns
/// [lhs].
fn[T, R] tmatch_hyp_pattern_list_match(
  e : TmatchEnv,
  except : @sorted_set.SortedSet[String],
  pats : @list.List[
    MatchContextHyps[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern)],
  ],
  hyps : @kernel.NamedContext,
  lhs : T,
) -> TmatchM[T, R] {
  match pats {
    More(pat, tail=pats) =>
      tmatch_bind(tmatch_hyp_match(e, except, pat, hyps), matched_hyp => {
        let except = except.insert(matched_hyp)
        tmatch_hyp_pattern_list_match(e, except, pats, hyps, lhs)
      })
    Empty => tmatch_return(lhs)
  }
}

///|
/// [rule_match_goal hyps concl rule]: matches the rule [rule] against the
/// goal [hyps|-concl].
fn[T, R] tmatch_rule_match_goal(
  e : TmatchEnv,
  hyps : @kernel.NamedContext,
  concl : @kernel.Constr,
  rule : MatchRule[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern), T],
) -> TmatchM[T, R] raise {
  match rule {
    All(lhs) => tmatch_return(lhs) // [wildcard_match_term]
    Pat(hyppats, conclpat, lhs) => {
      // the rules are applied from the topmost one (in the concrete
      // syntax) to the bottommost.
      let hyppats = hyppats.rev()
      // [pattern_match_term conclpat concl () <*> hyp_pattern_list_match ..]:
      // operands evaluated right to left
      let h = tmatch_hyp_pattern_list_match(
        e,
        @sorted_set.SortedSet::empty(),
        hyppats,
        hyps,
        lhs,
      )
      let c = tmatch_pattern_match_term(e, conclpat, concl, ())
      tmatch_seq(c, h)
    }
  }
}

///|
/// [match_goal e hyps concl rules]: matches the goal [hyps|-concl] with the
/// set of matching rules [rules].
fn[T, R] tmatch_match_goal(
  en : TmatchEnv,
  e : Error,
  hyps : @kernel.NamedContext,
  concl : @kernel.Constr,
  rules : @list.List[
    MatchRule[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern), T],
  ],
) -> TmatchM[T, R] {
  match rules {
    Empty => { stream: (_, _) => @engine.tcl_zero(e), }
    More(r, tail=rules) =>
      {
        stream: (k, ctx) => {
          let head = tmatch_rule_match_goal(en, hyps, concl, r)
          @engine.tcl_or((head.stream)(k, ctx), e => {
            (tmatch_match_goal(en, e, hyps, concl, rules).stream)(k, ctx)
          })
        },
      }
  }
}

///|
/// [match_term env sigma term rules]: matches the term [term] with the set
/// of matching rules [rules]. The environment [env] and the evar_map
/// [sigma] are not currently used, but avoid code duplication.
pub fn match_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
  rules : TacMatchRules,
) -> @engine.Tactic[TacMatchResult[GlobTacticExpr]] raise {
  let e : TmatchEnv = { env, sigma, }
  tmatch_run(tmatch_match_term(e, tmatch_matching_error(), term, rules))
}

///|
/// [match_goal env sigma hyps concl rules]: matches the goal [hyps|-concl]
/// with the set of matching rules [rules]. The environment [env] and the
/// evar_map [sigma] are used to check convertibility for pattern variables
/// shared between hypothesis patterns or the conclusion pattern.
pub fn match_goal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hyps : @kernel.NamedContext,
  concl : @kernel.Constr,
  rules : TacMatchRules,
) -> @engine.Tactic[TacMatchResult[GlobTacticExpr]] raise {
  let e : TmatchEnv = { env, sigma, }
  tmatch_run(tmatch_match_goal(e, tmatch_matching_error(), hyps, concl, rules))
}
