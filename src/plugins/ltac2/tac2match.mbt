// Port of plugins/ltac2/tac2match.ml: extends Matching with the main logic
// for Ltac2 match goal.
//
// Deviations:
// * [context = Constr_matching.context] is [@pretyping.MatchingContext];
//   [Ltac_pretype.patvar_map] is [@pretyping.PatvarMap]. The types
//   [match_pattern] (constructors [MatchPattern], [MatchContext]),
//   [match_context_hyps] and [match_rule] are [MatchPattern],
//   [MatchContextHyps] and [MatchRule].
// * The functor [PatternMatching (E : StaticEnvironment)] is a set of
//   private functions taking the static environment as a [T2matchEnv]
//   argument.
// * The pattern-matching monad ['a m = { stream : 'r. ('a -> result -> 'r
//   tac) -> result -> 'r tac }] has a rank-2 field: here the answer type
//   ['r] is a type parameter ([T2matchM[A, R]]), instantiated with the type
//   of [run]'s result. The stream functions [raise], as OCaml exceptions
//   escape them (errors of [Constr_matching.matches] other than
//   [PatternMatchingFailure]); [match_goal] raises, as upstream the
//   conclusion pattern is matched when the tactic is built.
// * The construction order follows OCaml's right-to-left evaluation of the
//   operands of [<*>].
// * [Exninfo] is tac2bt.mbt's emulation: [Proofview.tclZERO ~info] is
//   [tcl_zero_info], and the [iexn] received by the handlers of
//   [Proofview.tclOR] is recovered with [exninfo_capture].
// * [exception Not_coherent_metas] is the private suberror
//   [T2matchNotCoherentMetas]. [Id.Map.merge] is a fold (the order of the
//   convertibility tests is not observable).

///|
/// [match_pattern]
pub(all) enum MatchPattern {
  MatchPattern(@pretyping.ConstrPattern)
  MatchContext(@pretyping.ConstrPattern)
}

///|
/// [match_context_hyps]
pub type MatchContextHyps = (MatchPattern?, MatchPattern)

///|
/// [match_rule]
pub type MatchRule = (@list.List[MatchContextHyps], MatchPattern)

///|
/// [result]
priv struct T2matchResult {
  subst : @pretyping.PatvarMap
}

///|
/// [is_empty_subst]: tests whether the substitution [s] is empty.
fn t2match_is_empty_subst(s : @pretyping.PatvarMap) -> Bool {
  s.is_empty()
}

// Non-linear patterns ---------------------------------------------------------
//
// The patterns of Ltac are not necessarily linear. Non-linear pattern are
// partially handled by the Matching module, however goal patterns are not
// primitive to Matching, hence we must deal with non-linearity between
// hypotheses and conclusion. Subterms are considered equal up to the
// equality implemented in [equal_instances].

///|
/// [equal_instances env sigma c1 c2]
fn t2match_equal_instances(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Bool {
  // How to compare instances? Do we want the terms to be convertible?
  // unifiable? Do we want the universe levels to be relevant?
  // (historically, conv_x is used)
  @pretyping.is_conv(env, sigma, c1, c2)
}

///|
/// [exception Not_coherent_metas]
priv suberror T2matchNotCoherentMetas

///|
/// [verify_metas_coherence env sigma s1 s2]: merges two substitutions.
/// Raises [Not_coherent_metas] when encountering two instances of the same
/// metavariable which are not equal according to [equal_instances].
fn t2match_verify_metas_coherence(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s1 : @pretyping.PatvarMap,
  s2 : @pretyping.PatvarMap,
) -> @pretyping.PatvarMap raise T2matchNotCoherentMetas {
  s1.fold(init=s2, (acc, id, c1) => {
    match s2.get(id) {
      None => acc.insert(id, c1)
      Some(c2) =>
        if t2match_equal_instances(env, sigma, c1, c2) {
          acc.insert(id, c1)
        } else {
          raise T2matchNotCoherentMetas
        }
    }
  })
}

///|
/// [matching_error]
let t2match_matching_error : Error = @lib.UserError(
  None,
  @lib.str("No matching clauses for match."),
)

///|
/// [imatching_error]
fn t2match_imatching_error() -> IExn {
  (t2match_matching_error, exninfo_null)
}

///|
/// The static environment of the functor [PatternMatching]: they do not
/// change during matching.
priv struct T2matchEnv {
  env : @kernel.Env
  sigma : @engine.EvarMap
}

// The pattern-matching monad --------------------------------------------------
//
// To focus on the algorithmic portion of pattern-matching, the bookkeeping is
// relegated to a monad: the composition of the backtracking monad of
// [IStream.t] with a "writer" effect.

///|
/// ['a m] (the answer type ['r] is the parameter [R]).
priv struct T2matchM[A, R] {
  stream : ((A, T2matchResult) -> @engine.Tactic[R] raise, T2matchResult) -> @engine.Tactic[
    R,
  ] raise
}

///|
/// [empty_subst]: the empty substitution.
fn t2match_empty_subst() -> @pretyping.PatvarMap {
  @sorted_map.SortedMap::empty()
}

///|
/// [subst_prod s1 s2]: composes two substitutions using
/// [verify_metas_coherence]. It must be a monoid with neutral element
/// [empty_subst]. Raises [Not_coherent_metas] when composition cannot be
/// achieved.
fn t2match_subst_prod(
  e : T2matchEnv,
  s1 : @pretyping.PatvarMap,
  s2 : @pretyping.PatvarMap,
) -> @pretyping.PatvarMap raise T2matchNotCoherentMetas {
  if t2match_is_empty_subst(s1) {
    s2
  } else if t2match_is_empty_subst(s2) {
    s1
  } else {
    t2match_verify_metas_coherence(e.env, e.sigma, s1, s2)
  }
}

///|
/// [merge m1 m2]: merge two writers (and ignore the first value
/// component).
fn t2match_merge(
  e : T2matchEnv,
  m1 : T2matchResult,
  m2 : T2matchResult,
) -> T2matchResult? {
  let subst = t2match_subst_prod(e, m1.subst, m2.subst) catch {
    T2matchNotCoherentMetas => return None
  }
  Some({ subst, })
}

///|
/// Monadic [return]: returns a single success with empty substitutions.
fn[A, R] t2match_return(lhs : A) -> T2matchM[A, R] {
  { stream: (k, ctx) => k(lhs, ctx), }
}

///|
/// Monadic bind: each success of [x] is replaced by the successes of
/// [f x]. The substitutions of [x] and [f x] are composed, dropping the
/// apparent successes when the substitutions are not coherent.
fn[A, B, R] t2match_bind(
  m : T2matchM[A, R],
  f : (A) -> T2matchM[B, R] raise,
) -> T2matchM[B, R] {
  { stream: (k, ctx) => (m.stream)((x, ctx) => (f(x).stream)(k, ctx), ctx), }
}

///|
/// [(<*>)]: a variant of [(>>=)] when the first argument returns [unit].
fn[A, R] t2match_seq(
  m : T2matchM[Unit, R],
  y : T2matchM[A, R],
) -> T2matchM[A, R] {
  { stream: (k, ctx) => (m.stream)((_, ctx) => (y.stream)(k, ctx), ctx), }
}

///|
/// Failure of the pattern-matching monad: no success.
fn[A, R] t2match_fail() -> T2matchM[A, R] {
  {
    stream: (_, _) => {
      let info = exninfo_reify()
      tcl_zero_info(t2match_matching_error, info)
    },
  }
}

///|
/// [run m]
fn[A] t2match_run(
  m : T2matchM[A, (A, T2matchResult)],
) -> @engine.Tactic[(A, T2matchResult)] raise {
  let ctx : T2matchResult = { subst: t2match_empty_subst(), }
  let eval : (A, T2matchResult) -> @engine.Tactic[(A, T2matchResult)] raise = (
    x,
    ctx,
  ) => @engine.tcl_unit((x, ctx))
  (m.stream)(eval, ctx)
}

///|
/// [pick l (e, info)]: chooses in a list, in the same order as the list.
fn[A, R] t2match_pick_gen(l : @list.List[A], iexn : IExn) -> T2matchM[A, R] {
  match l {
    Empty => {
      let (e, info) = iexn
      { stream: (_, _) => tcl_zero_info(e, info), }
    }
    More(x, tail=l) =>
      {
        stream: (k, ctx) => {
          @engine.tcl_or(k(x, ctx), e => {
            (t2match_pick_gen(l, exninfo_capture(e)).stream)(k, ctx)
          })
        },
      }
  }
}

///|
/// [pick l]
fn[A, R] t2match_pick(l : @list.List[A]) -> T2matchM[A, R] {
  t2match_pick_gen(l, t2match_imatching_error())
}

///|
/// [put_subst subst]
fn[R] t2match_put_subst(
  e : T2matchEnv,
  subst : @pretyping.PatvarMap,
) -> T2matchM[Unit, R] {
  let s : T2matchResult = { subst, }
  {
    stream: (k, ctx) => {
      match t2match_merge(e, s, ctx) {
        None => {
          let info = exninfo_reify()
          tcl_zero_info(t2match_matching_error, info)
        }
        Some(s) => k((), s)
      }
    },
  }
}

// Pattern-matching ------------------------------------------------------------

///|
/// The [map s (e, info)] stream of [pattern_match_term] on a
/// [MatchContext] pattern.
fn[R] t2match_map_context(
  en : T2matchEnv,
  s : @clib.IStream[@pretyping.MatchingResult],
  iexn : IExn,
) -> T2matchM[@pretyping.MatchingContext?, R] {
  {
    stream: (k, ctx) => {
      match s.peek() {
        INil => {
          let (e, info) = iexn
          tcl_zero_info(e, info)
        }
        ICons({ m_sub: (_, subst), m_ctx, }, s) => {
          let nctx : T2matchResult = { subst, }
          match t2match_merge(en, ctx, nctx) {
            None => (t2match_map_context(en, s, iexn).stream)(k, ctx)
            Some(nctx) =>
              @engine.tcl_or(k(Some(m_ctx), nctx), e => {
                (t2match_map_context(en, s, exninfo_capture(e)).stream)(k, ctx)
              })
          }
        }
      }
    },
  }
}

///|
/// [pattern_match_term pat term]
fn[R] t2match_pattern_match_term(
  e : T2matchEnv,
  pat : MatchPattern,
  term : @kernel.Constr,
) -> T2matchM[@pretyping.MatchingContext?, R] raise {
  match pat {
    MatchPattern(p) => {
      let r = t2match_return(None)
      let s = @pretyping.matches(e.env, e.sigma, p, term) catch {
        @pretyping.PatternMatchingFailure => return t2match_fail()
        err => raise err
      }
      t2match_seq(t2match_put_subst(e, s), r)
    }
    MatchContext(p) =>
      t2match_map_context(
        e,
        @pretyping.match_subterm(
          e.env,
          e.sigma,
          (@sorted_set.SortedSet::empty(), p),
          term,
        ),
        t2match_imatching_error(),
      )
  }
}

///|
/// [hyp_match_type pat hyps]
fn[R] t2match_hyp_match_type(
  e : T2matchEnv,
  pat : MatchPattern,
  hyps : @list.List[@kernel.NamedDecl],
) -> T2matchM[
  (String, @pretyping.MatchingContext??, @pretyping.MatchingContext?),
  R,
] {
  t2match_bind(t2match_pick(hyps), decl => {
    let id = decl.id()
    t2match_bind(t2match_pattern_match_term(e, pat, decl.get_type()), ctx => {
      t2match_return((id, None, ctx))
    })
  })
}

///|
/// [hyp_match_body_and_type bodypat typepat hyps]
fn[R] t2match_hyp_match_body_and_type(
  e : T2matchEnv,
  bodypat : MatchPattern,
  typepat : MatchPattern,
  hyps : @list.List[@kernel.NamedDecl],
) -> T2matchM[
  (String, @pretyping.MatchingContext??, @pretyping.MatchingContext?),
  R,
] {
  t2match_bind(t2match_pick(hyps), decl => {
    match decl {
      NLocalDef(id, _, body, hyp) =>
        t2match_bind(t2match_pattern_match_term(e, bodypat, body), ctx_body => {
          t2match_bind(t2match_pattern_match_term(e, typepat, hyp), ctx_typ => {
            t2match_return((id, Some(ctx_body), ctx_typ))
          })
        })
      NLocalAssum(_) => t2match_fail()
    }
  })
}

///|
/// [hyp_match pat hyps]
fn[R] t2match_hyp_match(
  e : T2matchEnv,
  pat : MatchContextHyps,
  hyps : @list.List[@kernel.NamedDecl],
) -> T2matchM[
  (String, @pretyping.MatchingContext??, @pretyping.MatchingContext?),
  R,
] {
  match pat {
    (None, typepat) => t2match_hyp_match_type(e, typepat, hyps)
    (Some(bodypat), typepat) =>
      t2match_hyp_match_body_and_type(e, bodypat, typepat, hyps)
  }
}

///|
/// [CList.remove_first p l]: raises [Not_found] if no element satisfies
/// [p] (impossible here: the matched hypothesis comes from [hyps]).
fn t2match_remove_first(
  p : (@kernel.NamedDecl) -> Bool,
  l : @list.List[@kernel.NamedDecl],
) -> @list.List[@kernel.NamedDecl] raise {
  match l {
    Empty => raise @library.NotFound
    More(b, tail=l) =>
      if p(b) {
        l
      } else {
        t2match_remove_first(p, l).prepend(b)
      }
  }
}

///|
/// [hyp_pattern_list_match pats hyps accu]: matches the list of patterns
/// [pats] against the hypotheses in [hyps], and eventually returns [accu].
fn[R] t2match_hyp_pattern_list_match(
  e : T2matchEnv,
  pats : @list.List[MatchContextHyps],
  hyps : @list.List[@kernel.NamedDecl],
  accu : @list.List[
    (String, @pretyping.MatchingContext??, @pretyping.MatchingContext?),
  ],
) -> T2matchM[
  @list.List[
    (String, @pretyping.MatchingContext??, @pretyping.MatchingContext?),
  ],
  R,
] {
  match pats {
    More(pat, tail=pats) =>
      t2match_bind(t2match_hyp_match(e, pat, hyps), v => {
        let (matched_hyp, _, _) = v
        let select_matched_hyp = (decl : @kernel.NamedDecl) => {
          decl.id() == matched_hyp
        }
        let hyps = t2match_remove_first(select_matched_hyp, hyps)
        t2match_hyp_pattern_list_match(e, pats, hyps, accu.prepend(v))
      })
    Empty => t2match_return(accu)
  }
}

///|
/// [rule_match_goal hyps concl rule]
fn[R] t2match_rule_match_goal(
  e : T2matchEnv,
  hyps : @list.List[@kernel.NamedDecl],
  concl : @kernel.Constr,
  rule : MatchRule,
) -> T2matchM[
  (
    @list.List[
      (String, @pretyping.MatchingContext??, @pretyping.MatchingContext?),
    ],
    @pretyping.MatchingContext?,
  ),
  R,
] raise {
  let (hyppats, conclpat) = rule
  // the rules are applied from the topmost one (in the concrete syntax) to
  // the bottommost.
  let hyppats = hyppats.rev()
  t2match_bind(t2match_pattern_match_term(e, conclpat, concl), ctx_concl => {
    t2match_bind(
      t2match_hyp_pattern_list_match(e, hyppats, hyps, @list.List([])),
      hyps => t2match_return((hyps, ctx_concl)),
    )
  })
}

///|
/// [match_goal env sigma concl ~rev rule]: the list of hypotheses matching
/// (name + body context + context), the context of the conclusion and the
/// pattern variable substitution.
pub fn match_goal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
  rev~ : Bool,
  rule : MatchRule,
) -> @engine.Tactic[
  (
    @list.List[
      (String, @pretyping.MatchingContext??, @pretyping.MatchingContext?),
    ],
    @pretyping.MatchingContext?,
    @pretyping.PatvarMap,
  ),
] raise {
  let hyps = @engine.named_context(env)
  let hyps = if rev { hyps.rev() } else { hyps }
  let e : T2matchEnv = { env, sigma, }
  @engine.tcl_bind(t2match_run(t2match_rule_match_goal(e, hyps, concl, rule)), r => {
    let ((hyps, ctx_concl), subst) = r
    @engine.tcl_unit((hyps, ctx_concl, subst.subst))
  })
}
