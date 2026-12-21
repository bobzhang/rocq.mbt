// Port of plugins/ssrmatching/ssrmatching.ml, part 3: patterns (printing,
// extensions, interpretation, evaluation), the [ssrpattern] and
// [ssrinstancesoftpat] tactics and the [Internal] submodule. See
// ssrmatching.mbt for the deviations.

///|
/// [pr_in_pattern pr_ident pr_term (x, t)]
fn[X, T] pr_in_pattern(
  pr_ident : (X) -> @lib.Pp raise,
  pr_term : (T) -> @lib.Pp raise,
  xt : (X, T),
) -> @lib.Pp raise {
  let (x, t) = xt
  pr_ident(x) + @lib.str(" in ") + pr_term(t)
}

///|
/// [pr_pattern pr_ident pr_term p]
fn[X, T] pr_pattern(
  pr_ident : (X) -> @lib.Pp raise,
  pr_term : (T) -> @lib.Pp raise,
  p : SsrPattern[(X, T), T],
) -> @lib.Pp raise {
  match p {
    T(t) => pr_term(t)
    In_T(t) => @lib.str("in ") + pr_term(t)
    X_In_T(p) => pr_in_pattern(pr_ident, pr_term, p)
    In_X_In_T(p) => @lib.str("in ") + pr_in_pattern(pr_ident, pr_term, p)
    E_In_X_In_T(e, p) =>
      pr_term(e) + @lib.str(" in ") + pr_in_pattern(pr_ident, pr_term, p)
    E_As_X_In_T(e, p) =>
      pr_term(e) + @lib.str(" as ") + pr_in_pattern(pr_ident, pr_term, p)
  }
}

///|
/// [pr_hole pr_constr e]
fn pr_hole(
  pr_constr : (@kernel.Constr) -> @lib.Pp raise,
  e : @engine.EExistential,
) -> @lib.Pp raise {
  pr_constr(@engine.mk_evar(e))
}

///|
/// [pr_in_pattern_aux pr_constr { in_hole = x; in_patt = t }]
fn pr_in_pattern_aux(
  pr_constr : (@kernel.Constr) -> @lib.Pp raise,
  p : InPattern,
) -> @lib.Pp raise {
  pr_hole(pr_constr, p.in_hole) + @lib.str(" in ") + pr_constr(p.in_patt)
}

///|
/// [pr_pattern_aux pr_constr p]
fn pr_pattern_aux(
  pr_constr : (@kernel.Constr) -> @lib.Pp raise,
  p : SsrPattern[InPattern, @kernel.Constr],
) -> @lib.Pp raise {
  match p {
    T(t) => pr_constr(t)
    In_T(t) => @lib.str("in ") + pr_constr(t)
    X_In_T(p) => pr_in_pattern_aux(pr_constr, p)
    In_X_In_T(p) => @lib.str("in ") + pr_in_pattern_aux(pr_constr, p)
    E_In_X_In_T(e, p) =>
      pr_constr(e) + @lib.str(" in ") + pr_in_pattern_aux(pr_constr, p)
    E_As_X_In_T(e, p) =>
      pr_constr(e) + @lib.str(" as ") + pr_in_pattern_aux(pr_constr, p)
  }
}

///|
/// [pp_pattern env pattern]
pub fn pp_pattern(env : @kernel.Env, p : Pattern) -> @lib.Pp raise {
  let sigma = p.pat_sigma
  pr_pattern_aux(t => pr_econstr_pat(env, sigma, t), p.pat_pat)
}

///|
/// [pattern_extension]: a pattern whose terms are normalized, with the
/// extension of its base it needs. [pext_pattern] is the original pattern,
/// for printing.
struct PatternExtension {
  pext_pattern : Pattern
  pext_pat : SsrPattern[InPattern, @kernel.Constr]
  pext_ext : EvarMapExtension
}

///|
/// [pattern_extension ~env ~base p] is the pattern [p], whose evar map
/// extends [base], as an extension of [base] (see [evar_map_extension]).
pub fn pattern_extension(
  env~ : @kernel.Env,
  base~ : @engine.EvarMap,
  p : Pattern,
) -> PatternExtension raise {
  let sigma = p.pat_sigma
  let nf = (c : @kernel.Constr) => nf_evars_univs(sigma, c)
  let nf_in = (q : InPattern) => {
    let in_hole = match @engine.kind(sigma, nf(@engine.mk_evar(q.in_hole))) {
      Evar(e, args) => (e, args)
      _ => q.in_hole
    }
    { in_hole, in_func: nf(q.in_func), in_patt: nf(q.in_patt), }
  }
  let in_terms = (q : InPattern) => {
    @list.List([@engine.mk_evar(q.in_hole), q.in_func, q.in_patt])
  }
  let (pext_pat, terms) : (
    SsrPattern[InPattern, @kernel.Constr],
    @list.List[@kernel.Constr],
  ) = match p.pat_pat {
    T(t) => {
      let t = nf(t)
      (T(t), @list.List([t]))
    }
    In_T(t) => {
      let t = nf(t)
      (In_T(t), @list.List([t]))
    }
    X_In_T(q) => {
      let q = nf_in(q)
      (X_In_T(q), in_terms(q))
    }
    In_X_In_T(q) => {
      let q = nf_in(q)
      (In_X_In_T(q), in_terms(q))
    }
    E_In_X_In_T(e, q) => {
      let e = nf(e)
      let q = nf_in(q)
      (E_In_X_In_T(e, q), in_terms(q).prepend(e))
    }
    E_As_X_In_T(e, q) => {
      let e = nf(e)
      let q = nf_in(q)
      (E_As_X_In_T(e, q), in_terms(q).prepend(e))
    }
  }
  {
    pext_pattern: p,
    pext_pat,
    pext_ext: evar_map_extension(env~, base~, sigma)(terms),
  }
}

///|
/// [extend_pattern sigma pext] is the pattern of [pext] in [sigma] extended
/// by [pext] (using [extend_evar_map]).
pub fn extend_pattern(
  sigma : @engine.EvarMap,
  pext : PatternExtension,
) -> Pattern raise {
  { pat_sigma: extend_evar_map(sigma, pext.pext_ext), pat_pat: pext.pext_pat, }
}

///|
/// [pp_pattern_extension env pext]
pub fn pp_pattern_extension(
  env : @kernel.Env,
  pext : PatternExtension,
) -> @lib.Pp raise {
  pp_pattern(env, pext.pext_pattern)
}

///|
/// [pr_term t]
fn pr_term(t : Cpattern) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let kind = t.kind
  pr_guarded(
    (s, i) => guard_term(kind, s, i),
    c => pr_glob_constr_and_expr(env, sigma, c),
    t.pattern,
  )
}

///|
/// [prl_term t]
fn prl_term(t : Cpattern) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let kind = t.kind
  pr_guarded(
    (s, i) => guard_term(kind, s, i),
    c => prl_glob_constr_and_expr(env, sigma, c),
    t.pattern,
  )
}

///|
/// [pr_cpattern] (= [pr_term])
pub fn pr_cpattern(t : Cpattern) -> @lib.Pp raise {
  pr_term(t)
}

///|
/// The decoded form of an [rpattern]: [(Id.t * cpattern, cpattern)
/// ssrpattern].
type DPattern = SsrPattern[(String, Cpattern), Cpattern]

///|
/// [pr_pattern_w_ids = pr_pattern pr_id prl_term]
fn pr_pattern_w_ids(p : DPattern) -> @lib.Pp raise {
  pr_pattern(x => @printing.pr_id(x), prl_term, p)
}

///|
/// [mk_term k c ist] ([Internal.mk_term])
pub fn mk_term(
  k : SsrTermKind,
  c : @interp.ConstrExpr,
  ist : @ltac.InterpSign?,
) -> Cpattern {
  { kind: k, pattern: (mk_r_hole, Some(c)), interpretation: ist, }
}

///|
/// [mk_lterm c ist] ([Internal.mk_lterm])
pub fn mk_lterm(c : @interp.ConstrExpr, ist : @ltac.InterpSign?) -> Cpattern {
  mk_term(NoFlag, c, ist)
}

///|
/// [glob_ssrterm gs t]
fn glob_ssrterm(gs : @interp.GlobSign, t : Cpattern) -> Cpattern raise {
  match t {
    { kind, pattern: (_, Some(c)), interpretation: None, } => {
      let x = @ltac.intern_constr(gs, c)
      { kind, pattern: (x.0, Some(c)), interpretation: None, }
    }
    ct => ct
  }
}

///|
/// [combineCG t1 t2 f g] (ssrterm combinators)
fn combineCG(
  t1 : Cpattern,
  t2 : Cpattern,
  f : (@interp.ConstrExpr, @interp.ConstrExpr) -> @interp.ConstrExpr,
  g : (@lib.DAst[@pretyping.GlobConstrR], @lib.DAst[@pretyping.GlobConstrR]) -> @lib.DAst[
    @pretyping.GlobConstrR,
  ],
) -> Cpattern raise {
  let mk_ist = (i1 : @ltac.InterpSign?, i2 : @ltac.InterpSign?) => {
    match (i1, i2) {
      (None, Some(i)) => Some(i)
      (Some(i), None) => Some(i)
      (None, None) => None
      (Some(i), Some(j)) if physical_equal(i, j) => Some(i)
      _ => @lib.anomaly(@lib.str("combineCG: different ist"))
    }
  }
  match (t1, t2) {
    (
      { kind: x, pattern: (t1, None), interpretation: i1, },
      { pattern: (t2, None), interpretation: i2, .. },
    ) =>
      { kind: x, pattern: (g(t1, t2), None), interpretation: mk_ist(i1, i2), }
    (
      { kind: x, pattern: (_, Some(t1)), interpretation: i1, },
      { pattern: (_, Some(t2)), interpretation: i2, .. },
    ) =>
      {
        kind: x,
        pattern: (mk_r_hole, Some(f(t1, t2))),
        interpretation: mk_ist(i1, i2),
      }
    (_, { pattern: (_, None), .. }) =>
      @lib.anomaly(@lib.str("have: mixed C-G constr."))
    _ => @lib.anomaly(@lib.str("have: mixed G-C constr."))
  }
}

///|
/// [loc_ofCG t]
fn loc_ofCG(t : Cpattern) -> @lib.Loc? {
  match t.pattern {
    (s, None) => @pretyping.loc_of_glob_constr(s)
    (_, Some(s)) => @interp.constr_loc(s)
  }
}

///|
/// [glob_cpattern gs p] ([Internal.glob_cpattern]). This piece of code
/// asserts the following notations are reserved:
///   Reserved Notation "( a 'in' b )"        (at level 0).
///   Reserved Notation "( a 'as' b )"        (at level 0).
///   Reserved Notation "( a 'in' b 'in' c )" (at level 0).
///   Reserved Notation "( a 'as' b 'in' c )" (at level 0).
pub fn glob_cpattern(gs : @interp.GlobSign, p : Cpattern) -> Cpattern raise {
  pp(() => @lib.str("globbing pattern: ") + pr_term(p))
  let glob = (x : @interp.ConstrExpr) => {
    glob_ssrterm(gs, mk_lterm(x, None)).pattern
  }
  let encode = (
    k : SsrTermKind,
    s : String,
    l : @list.List[@lib.DAst[@pretyping.GlobConstrR]],
  ) => {
    let name = @kernel.Name::Name("_ssrpat_" + s)
    {
      kind: k,
      pattern: (
        mk_r_cast(
          mk_r_hole,
          mk_r_lambda(name, mk_r_hole, mk_r_app(mk_r_hole, l)),
        ),
        None,
      ),
      interpretation: None,
    }
  }
  let bind_in = (t1 : @interp.ConstrExpr, t2 : @interp.ConstrExpr) => {
    let mk_c_hole = mk_c_hole(None)
    let n = @kernel.Name::Name(dest_c_var(t1))
    glob(mk_c_cast(mk_c_hole, mk_c_lambda(n, mk_c_hole, t2))).0
  }
  let check_var = (t2 : @interp.ConstrExpr) => {
    if !is_c_var(t2) {
      loc_error(@interp.constr_loc(t2), "Only identifiers are allowed here")
    }
  }
  match p {
    { pattern: (_, None), .. } as x => x
    { kind: k, pattern: (v, Some(t)), .. } as orig => {
      if k == Cpattern {
        return glob_ssrterm(gs, {
          kind: InParens,
          pattern: (v, Some(t)),
          interpretation: None,
        })
      }
      match t.v {
        CNotation(
          _,
          { ntn_entry: InConstrEntry, ntn_key: "( _ in _ )", },
          More(
            NtnTypeArg(NtnTypeArgConstr(t1)),
            tail=More(NtnTypeArg(NtnTypeArgConstr(t2)), tail=Empty),
          ),
        ) =>
          (fn() raise {
            // [match glob t1, glob t2 with]: the scrutinee of a match on a
            // tuple is evaluated from the left (OCaml compiles it without
            // building the tuple), unlike a tuple expression
            let g1 = glob(t1)
            let g2 = glob(t2)
            match (g1, g2) {
              ((r1, None), (r2, None)) => encode(k, "In", @list.List([r1, r2]))
              ((r1, Some(_)), (r2, Some(_))) if is_c_var(t1) => {
                let b = bind_in(t1, t2)
                encode(k, "In", @list.List([r1, r2, b]))
              }
              ((r1, Some(_)), (r2, Some(_))) =>
                encode(k, "In", @list.List([r1, r2]))
              _ => @lib.anomaly(@lib.str("where are we?."))
            }
          })() catch {
            e if @lib.CErrors::noncritical(e) && is_c_var(t1) =>
              encode(k, "In", @list.List([bind_in(t1, t2)]))
            e => raise e
          }
        CNotation(
          _,
          { ntn_entry: InConstrEntry, ntn_key: "( _ in _ in _ )", },
          More(
            NtnTypeArg(NtnTypeArgConstr(t1)),
            tail=More(
              NtnTypeArg(NtnTypeArgConstr(t2)),
              tail=More(NtnTypeArg(NtnTypeArgConstr(t3)), tail=Empty),
            ),
          ),
        ) => {
          check_var(t2)
          // the list is evaluated from the right
          let b = bind_in(t2, t3)
          encode(k, "In", @list.List([glob(t1).0, b]))
        }
        CNotation(
          _,
          { ntn_entry: InConstrEntry, ntn_key: "( _ as _ )", },
          More(
            NtnTypeArg(NtnTypeArgConstr(t1)),
            tail=More(NtnTypeArg(NtnTypeArgConstr(t2)), tail=Empty),
          ),
        ) => {
          let g2 = glob(t2).0
          encode(k, "As", @list.List([glob(t1).0, g2]))
        }
        CNotation(
          _,
          { ntn_entry: InConstrEntry, ntn_key: "( _ as _ in _ )", },
          More(
            NtnTypeArg(NtnTypeArgConstr(t1)),
            tail=More(
              NtnTypeArg(NtnTypeArgConstr(t2)),
              tail=More(NtnTypeArg(NtnTypeArgConstr(t3)), tail=Empty),
            ),
          ),
        ) => {
          check_var(t2)
          let b = bind_in(t2, t3)
          encode(k, "As", @list.List([glob(t1).0, b]))
        }
        _ => glob_ssrterm(gs, orig)
      }
    }
  }
}

///|
/// [glob_in_pattern s (x, t)]
fn glob_in_pattern(
  s : @interp.GlobSign,
  xt : (Cpattern, Cpattern),
) -> (Cpattern, Cpattern) raise {
  (xt.0, glob_ssrterm(s, xt.1))
}

///|
/// [glob_rpattern s p] ([Internal.glob_rpattern])
pub fn glob_rpattern(s : @interp.GlobSign, p : Rpattern) -> Rpattern raise {
  match p {
    T(t) => T(glob_cpattern(s, t))
    In_T(t) => In_T(glob_ssrterm(s, t))
    X_In_T(p) => X_In_T(glob_in_pattern(s, p))
    In_X_In_T(p) => In_X_In_T(glob_in_pattern(s, p))
    E_In_X_In_T(e, p) => {
      // constructor arguments are evaluated from the right
      let p = glob_in_pattern(s, p)
      E_In_X_In_T(glob_ssrterm(s, e), p)
    }
    E_As_X_In_T(e, p) => {
      let p = glob_in_pattern(s, p)
      E_As_X_In_T(glob_ssrterm(s, e), p)
    }
  }
}

///|
/// [subst_ssrterm s t] ([Internal.subst_ssrterm])
pub fn subst_ssrterm(s : @kernel.Substitution, t : Cpattern) -> Cpattern {
  {
    kind: t.kind,
    pattern: @ltac.subst_glob_constr_and_expr(s, t.pattern),
    interpretation: t.interpretation,
  }
}

///|
/// [subst_in_pattern s (x, t)]
fn subst_in_pattern(
  s : @kernel.Substitution,
  xt : (Cpattern, Cpattern),
) -> (Cpattern, Cpattern) {
  (xt.0, subst_ssrterm(s, xt.1))
}

///|
/// [subst_rpattern s p] ([Internal.subst_rpattern])
pub fn subst_rpattern(s : @kernel.Substitution, p : Rpattern) -> Rpattern {
  match p {
    T(t) => T(subst_ssrterm(s, t))
    In_T(t) => In_T(subst_ssrterm(s, t))
    X_In_T(p) => X_In_T(subst_in_pattern(s, p))
    In_X_In_T(p) => In_X_In_T(subst_in_pattern(s, p))
    E_In_X_In_T(e, p) =>
      E_In_X_In_T(subst_ssrterm(s, e), subst_in_pattern(s, p))
    E_As_X_In_T(e, p) =>
      E_As_X_In_T(subst_ssrterm(s, e), subst_in_pattern(s, p))
  }
}

///|
/// The first [interp_ssrterm ist t] of ssrmatching.ml (shadowed upstream
/// by the 4-argument [interp_ssrterm]).
fn interp_ssrterm0(ist : @ltac.InterpSign, t : Cpattern) -> Cpattern {
  { kind: t.kind, pattern: t.pattern, interpretation: Some(ist), }
}

///|
/// [interp_inpattern s (x, t)]
fn interp_inpattern(
  s : @ltac.InterpSign,
  xt : (Cpattern, Cpattern),
) -> (Cpattern, Cpattern) {
  (interp_ssrterm0(s, xt.0), interp_ssrterm0(s, xt.1))
}

///|
/// The first [interp_rpattern s p] of ssrmatching.ml (shadowed upstream by
/// the pattern interpretation).
fn interp_rpattern_ist(s : @ltac.InterpSign, p : Rpattern) -> Rpattern {
  match p {
    T(t) => T(interp_ssrterm0(s, t))
    In_T(t) => In_T(interp_ssrterm0(s, t))
    X_In_T(p) => X_In_T(interp_inpattern(s, p))
    In_X_In_T(p) => In_X_In_T(interp_inpattern(s, p))
    E_In_X_In_T(e, p) =>
      E_In_X_In_T(interp_ssrterm0(s, e), interp_inpattern(s, p))
    E_As_X_In_T(e, p) =>
      E_As_X_In_T(interp_ssrterm0(s, e), interp_inpattern(s, p))
  }
}

///|
/// [Internal.interp_rpattern] (upstream's [interp_rpattern0 ist _ _ t])
pub fn internal_interp_rpattern(
  ist : @ltac.InterpSign,
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  t : Rpattern,
) -> Rpattern {
  interp_rpattern_ist(ist, t)
}

///|
/// [tag_of_cpattern p]
pub fn tag_of_cpattern(p : Cpattern) -> SsrTermKind {
  p.kind
}

///|
/// [loc_of_cpattern p] (= [loc_ofCG])
pub fn loc_of_cpattern(p : Cpattern) -> @lib.Loc? {
  loc_ofCG(p)
}

///|
/// [pr_rpattern = pr_pattern pr_cpattern pr_cpattern] (also
/// [Internal.pr_rpattern])
pub fn pr_rpattern(p : Rpattern) -> @lib.Pp raise {
  pr_pattern(pr_cpattern, pr_cpattern, p)
}

///|
/// [wit_rpatternty] (also [Internal.wit_rpatternty]): all the pattern
/// types reuse this dynamic toplevel tag ([wit_ssrpatternarg]).
pub let wit_rpatternty : @pretyping.GenargType[Rpattern, Rpattern, Rpattern] = add_genarg(
  "rpatternty",
  (_env, _sigma, p) => pr_pattern(pr_cpattern, pr_cpattern, p),
)

///|
/// [id_of_cpattern t]
fn id_of_cpattern(t : Cpattern) -> String? {
  let (c1, c2) = t.pattern
  match (c1.get(), c2) {
    (_, Some({ v: CRef(qid, _), .. })) if @library.qualid_is_ident(qid) =>
      Some(@library.qualid_basename(qid))
    (_, Some({ v: CAppExpl((qid, _), Empty), .. })) if @library.qualid_is_ident(
        qid,
      ) => Some(@library.qualid_basename(qid))
    (GRef(VarRef(x), _), None) => Some(x)
    _ => None
  }
}

///|
/// [id_of_Cterm t]
fn id_of_Cterm(t : Cpattern) -> String raise {
  match id_of_cpattern(t) {
    Some(x) => x
    None => loc_error(loc_of_cpattern(t), "Only identifiers are allowed here")
  }
}

///|
/// [pf_intern_term env sigma t]
fn pf_intern_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : Cpattern,
) -> @lib.DAst[@pretyping.GlobConstrR] raise {
  glob_constr(t.interpretation, env, sigma, t.pattern)
}

///|
/// [interp_ssrterm ist env sigma t] ([Internal.interp_ssrterm])
pub fn interp_ssrterm(
  ist : @ltac.InterpSign,
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  t : Cpattern,
) -> Cpattern {
  interp_ssrterm0(ist, t)
}

///|
/// [interp_term env sigma t]: interprets the term of [t] in its Ltac
/// interpretation signature.
pub fn interp_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : Cpattern,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match t {
    { pattern: c, interpretation: Some(ist), .. } =>
      @ltac.interp_open_constr(ist, env, sigma, c)
    _ => errorstrm(@lib.str("interpreting a term with no ist"))
  }
}

///|
/// [thin id sigma goal]
fn thin(
  id : String,
  sigma : @engine.EvarMap,
  goal : Int32,
) -> @engine.EvarMap raise {
  let ids = @sorted_set.SortedSet::singleton(id)
  let evi = sigma.find_undefined(goal)
  let env = @engine.evar_filtered_env(@library.Global::env(), evi)
  let cl = @engine.evar_concl(evi)
  let relevance = @engine.evar_relevance(evi)
  let ans = if !env.mem_named(id) {
    // Why can this get called with an unknown id?
    Some((sigma, env.named_context_val(), cl))
  } else {
    Some(
      @engine.clear_hyps_in_evi(env, sigma, env.named_context_val(), cl, ids),
    ) catch {
      e if @lib.Loc::strip(e) is @engine.ClearDependencyError(_) => None
      e => raise e
    }
  }
  match ans {
    None => sigma
    Some((sigma, hyps, concl)) => {
      let (sigma, evk) = @engine.new_pure_evar(
        src=(None, GoalEvar),
        typeclass_candidate=false,
        hyps,
        sigma,
        relevance~,
        concl,
      )
      let sigma = sigma.remove_future_goal(evk)
      let sigma = sigma.transfer_name(goal, evk)
      let proof = @engine.mk_evar(
        (evk, @engine.evar_identity_subst(sigma.find_undefined(evk))),
      )
      sigma.define_(goal, proof)
    }
  }
}

///|
/// [decode_pattern ?wit_ssrpatternarg env sigma0 red]
fn decode_pattern(
  wit_ssrpatternarg? : @pretyping.GenargType[Rpattern, Rpattern, Rpattern],
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  red : Rpattern,
) -> DPattern raise {
  pp(() => @lib.str("interpreting: ") + pr_rpattern(red))
  let xInT : (String, Cpattern) -> DPattern raise = (x, y) => X_In_T((x, y))
  let inXInT : (String, Cpattern) -> DPattern raise = (x, y) => {
    In_X_In_T((x, y))
  }
  let inT : (Cpattern) -> DPattern raise = x => In_T(x)
  let eInXInT : (Cpattern) -> (String, Cpattern) -> DPattern raise = e => {
    (x, t) => E_In_X_In_T(e, (x, t))
  }
  let eAsXInT : (Cpattern) -> (String, Cpattern) -> DPattern raise = e => {
    (x, t) => E_As_X_In_T(e, (x, t))
  }
  // [mkG ?(k=NoFlag) x ist]: [k] is explicit
  let mkG = (
    k : SsrTermKind,
    x : @lib.DAst[@pretyping.GlobConstrR],
    ist : @ltac.InterpSign?,
  ) => ({ kind: k, pattern: (x, None), interpretation: ist, } : Cpattern)
  // [decode t ?reccall f g]: [reccall] is explicit
  let decode = (
    t : Cpattern,
    reccall : ((Rpattern) -> DPattern raise)?,
    f : (String, Cpattern) -> DPattern raise,
    g : (Cpattern) -> DPattern raise,
  ) => {
    let ist = t.interpretation
    (fn() raise {
      let it = pf_intern_term(env, sigma0, t)
      match it.get() {
        GCast(t2, Some(DEFAULTcast), c) if is_g_hole(t2) && is_g_lambda(c) => {
          let (x, c) = dest_g_lambda(c)
          f(x, { kind: NoFlag, pattern: (c, None), interpretation: ist, })
        }
        GVar(id) if (match ist {
            Some(ist) => ist.lfun.contains(id)
            None => false
          }) &&
          reccall is Some(_) &&
          wit_ssrpatternarg is Some(_) => {
          let v = match ist {
            Some(ist) =>
              match ist.lfun.get(id) {
                Some(v) => v
                None => raise @clib.NotFound
              }
            None => abort("Ssrmatching.decode_pattern: Option.get")
          }
          match (reccall, wit_ssrpatternarg) {
            (Some(reccall), Some(wit)) =>
              reccall(@ltac.Value::cast(@pretyping.Genarg::topwit(wit), v))
            _ => abort("Ssrmatching.decode_pattern: Option.get")
          }
        }
        _ => g(t)
      }
    })() catch {
      e if @lib.CErrors::noncritical(e) => g(t)
      e => raise e
    }
  }
  let decodeG = (
    ist : @ltac.InterpSign?,
    t : @lib.DAst[@pretyping.GlobConstrR],
    f : (String, Cpattern) -> DPattern raise,
    g : (Cpattern) -> DPattern raise,
  ) => decode(mkG(NoFlag, t, ist), None, f, g)
  let bad_enc = (id : String) => {
    @lib.anomaly(
      @lib.str("bad encoding for pattern ") + @lib.str(id) + @lib.str("."),
    )
  }
  let t_ : (Cpattern) -> DPattern raise = x => T(x)
  fn decode_red(red : Rpattern) -> DPattern raise {
    match red {
      T({ kind: k, pattern: (t, None), interpretation: ist, }) =>
        match t.get() {
          GCast(c, Some(DEFAULTcast), t) if is_g_hole(c) &&
            ({
              let (id, _) = dest_g_lambda(t)
              id.length() > 8 && id.has_prefix("_ssrpat_")
            }) => {
            let (id, t) = dest_g_lambda(t)
            let len = id.length()
            match (id.exact_view(start=8, end=len).to_owned(), t.get()) {
              ("In", GApp(_, More(t, tail=Empty))) =>
                decodeG(ist, t, xInT, x => T(x))
              ("In", GApp(_, More(e, tail=More(t, tail=Empty)))) =>
                decodeG(ist, t, eInXInT(mkG(NoFlag, e, ist)), x => {
                  xInT(id_of_Cterm(mkG(NoFlag, e, ist)), x)
                })
              (
                "In",
                GApp(_, More(e, tail=More(t, tail=More(e_in_t, tail=Empty)))),
              ) =>
                decodeG(ist, t, eInXInT(mkG(NoFlag, e, ist)), _ => {
                  decodeG(ist, e_in_t, xInT, _ => {
                    abort("Ssrmatching.decode_pattern: assert false")
                  })
                })
              ("As", GApp(_, More(e, tail=More(t, tail=Empty)))) =>
                decodeG(ist, t, eAsXInT(mkG(NoFlag, e, ist)), _ => {
                  loc_error(
                    @pretyping.loc_of_glob_constr(t),
                    "Only patterns of the form X in T are allowed here",
                  )
                })
              _ => bad_enc(id)
            }
          }
          _ => decode(mkG(k, t, ist), Some(decode_red), xInT, t_)
        }
      T(t) => decode(t, Some(decode_red), xInT, t_)
      In_T(t) => decode(t, None, inXInT, inT)
      X_In_T((e, t)) =>
        decode(t, None, eInXInT(e), x => xInT(id_of_Cterm(e), x))
      In_X_In_T((e, t)) => inXInT(id_of_Cterm(e), t)
      E_In_X_In_T(e, (x, rp)) => eInXInT(e)(id_of_Cterm(x), rp)
      E_As_X_In_T(e, (x, rp)) => eAsXInT(e)(id_of_Cterm(x), rp)
    }
  }

  let red = decode_red(red)
  pp(() => @lib.str("decoded as: ") + pr_pattern_w_ids(red))
  red
}

///|
/// [add_pattern_type env sigma0 red (ty, ist)]
fn add_pattern_type(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  red : DPattern,
  tyist : (@interp.GlobConstrAndExpr, @ltac.InterpSign),
) -> DPattern raise {
  let (ty, ist) = tyist
  let ist_of = (x : Cpattern) => x.interpretation
  let mkG = (x : @lib.DAst[@pretyping.GlobConstrR], ist : @ltac.InterpSign?) => {
    ({ kind: NoFlag, pattern: (x, None), interpretation: ist, } : Cpattern)
  }
  let ty : Cpattern = { kind: NoFlag, pattern: ty, interpretation: Some(ist), }
  let mk_c_cast_at = (loc : @lib.Loc?) => {
    (t : @interp.ConstrExpr, ty : @interp.ConstrExpr) => {
      match loc {
        Some(loc) => mk_c_cast(loc~, t, ty)
        None => mk_c_cast(t, ty)
      }
    }
  }
  let red : DPattern = match red {
    T(t) => T(combineCG(t, ty, mk_c_cast_at(loc_ofCG(t)), mk_r_cast))
    X_In_T((x, t)) => {
      let gty = pf_intern_term(env, sigma0, ty)
      E_As_X_In_T(mkG(mk_r_cast(mk_r_hole, gty), ist_of(ty)), (x, t))
    }
    E_In_X_In_T(e, (x, t)) => {
      let ty = mkG(pf_intern_term(env, sigma0, ty), ist_of(ty))
      E_In_X_In_T(
        combineCG(e, ty, mk_c_cast_at(loc_ofCG(t)), mk_r_cast),
        (x, t),
      )
    }
    E_As_X_In_T(e, (x, t)) => {
      let ty = mkG(pf_intern_term(env, sigma0, ty), ist_of(ty))
      E_As_X_In_T(
        combineCG(e, ty, mk_c_cast_at(loc_ofCG(t)), mk_r_cast),
        (x, t),
      )
    }
    red => red
  }
  pp(() => @lib.str("typed as: ") + pr_pattern_w_ids(red))
  red
}

///|
/// [Context.Named.lookup id ctx]
fn named_lookup(
  id : String,
  ctx : @list.List[@kernel.NamedDecl],
) -> @kernel.NamedDecl raise {
  for d in ctx {
    if named_decl_id(d) == id {
      return d
    }
  }
  raise @clib.NotFound
}

///|
/// [Context.Named.Declaration.get_id d]
fn named_decl_id(d : @kernel.NamedDecl) -> String {
  match d {
    NLocalAssum(id, _, _) | NLocalDef(id, _, _, _) => id
  }
}

///|
/// [cleanup_XinE env sigma0 (h_k, _) x rp sigma]
fn cleanup_XinE(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  h : @engine.EExistential,
  x : String,
  rp : @kernel.Constr,
  sigma : @engine.EvarMap,
) -> @engine.EvarMap raise {
  let h_k = h.0
  // handle rename if x is already used
  let (to_clean, update) : (Ref[String?], (Int32) -> Unit raise) = {
    let ctx = @engine.named_context(env)
    let len = ctx.length()
    let name : Ref[String?] = Ref(None)
    (fn() raise {
      let _ = named_lookup(x, ctx)
      let update : (Int32) -> Unit raise = k => {
        if name.val is None {
          let evi = sigma.find(k)
          let nctx = @engine.evar_context(evi)
          let nlen = nctx.length()
          if nlen > len {
            name.val = Some(
              named_decl_id(
                nctx.nth(nlen - len - 1).unwrap_or_else(() => abort("List.nth")),
              ),
            )
          }
        }
      }
      (name, update)
    })() catch {
      e if @lib.Loc::strip(e) is @clib.NotFound => (Ref(Some(x)), _ => ())
      e => raise e
    }
  }
  let new_evars = {
    fn aux(
      acc : @list.List[Int32],
      t : @kernel.Constr,
    ) -> @list.List[Int32] raise {
      match @engine.kind(sigma, t) {
        Evar(k, _) =>
          if k == h_k || acc.contains(k) || sigma0.mem(k) {
            acc
          } else {
            update(k)
            acc.prepend(k)
          }
        _ => @engine.fold_e(sigma, aux, acc, t)
      }
    }

    aux(@list.List([]), rp)
  }
  new_evars.fold(init=sigma, (sigma, e) => {
    if sigma.is_defined(e) {
      // clear may be recursive
      sigma
    } else {
      match to_clean.val {
        None => sigma
        Some(name) => {
          pp(() => @printing.pr_id(name))
          thin(name, sigma, e)
        }
      }
    }
  })
}

///|
/// [mk_in_pattern env sigma0 (x, rp)]
fn mk_in_pattern(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  xrp : (String, Cpattern),
) -> (@engine.EvarMap, InPattern) raise {
  let (x, rp) = xrp
  let sigma = sigma0
  let ist = match rp.interpretation {
    None => @lib.user_err(@lib.str("interpreting a term with no ist"))
    Some(ist) => ist
  }
  let src : (@lib.Loc?, @engine.EvarKind) = (None, BinderType(Name(x)))
  let (sigma, (ty, s)) = @engine.new_type_evar(env, sigma, UnivFlexible(true))
  let na = @kernel.BinderAnnot::make(Name(x), @pretyping.relevance_of_sort(s))
  let nenv = @engine.push_rel(LocalAssum(na, ty), env)
  let (sigma, rp0) = @ltac.interp_open_constr(ist, nenv, sigma, rp.pattern)
  let (sigma, h) = @engine.new_evar(env, sigma, src~, ty)
  let h = @engine.dest_evar(sigma, h)
  let sigma = cleanup_XinE(env, sigma0, h, x, rp0, sigma)
  let rp = @engine.Vars::subst1(@engine.mk_evar(h), @engine.nf_evar(sigma, rp0))
  let in_pat = { in_hole: h, in_patt: rp, in_func: rp0, }
  (sigma, in_pat)
}

///|
/// [interp_pattern ?wit_ssrpatternarg env sigma0 red redty]
fn interp_pattern(
  wit_ssrpatternarg? : @pretyping.GenargType[Rpattern, Rpattern, Rpattern],
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  red : Rpattern,
  redty : (@interp.GlobConstrAndExpr, @ltac.InterpSign)?,
) -> Pattern raise {
  pp(() => @lib.str("interpreting: ") + pr_rpattern(red))
  let red = decode_pattern(wit_ssrpatternarg?, env, sigma0, red)
  let red = match redty {
    None => red
    Some(ty) => add_pattern_type(env, sigma0, red, ty)
  }
  match red {
    T(t) => {
      let (sigma, t) = interp_term(env, sigma0, t)
      { pat_sigma: sigma, pat_pat: T(t), }
    }
    In_T(t) => {
      let (sigma, t) = interp_term(env, sigma0, t)
      { pat_sigma: sigma, pat_pat: In_T(t), }
    }
    X_In_T(p) | In_X_In_T(p) | E_In_X_In_T(_, p) | E_As_X_In_T(_, p) => {
      let (sigma, in_pat) = mk_in_pattern(env, sigma0, p)
      let (sigma, p) : (@engine.EvarMap, SsrPattern[InPattern, @kernel.Constr]) = match
        red {
        X_In_T(_) => (sigma, X_In_T(in_pat))
        In_X_In_T(_) => (sigma, In_X_In_T(in_pat))
        E_In_X_In_T(e, _) => {
          let (sigma, e) = interp_term(env, sigma, e)
          (sigma, E_In_X_In_T(e, in_pat))
        }
        E_As_X_In_T(e, _) => {
          let (sigma, e) = interp_term(env, sigma, e)
          (sigma, E_As_X_In_T(e, in_pat))
        }
        T(_) | In_T(_) => abort("Ssrmatching.interp_pattern: assert false")
      }
      { pat_sigma: sigma, pat_pat: p, }
    }
  }
}

///|
/// [interp_cpattern env sigma cpat ty] "internalizes" and "interprets"
/// [cpat]; [ty] is an optional type for the redex of [cpat].
pub fn interp_cpattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  red : Cpattern,
  redty : (@interp.GlobConstrAndExpr, @ltac.InterpSign)?,
) -> Pattern raise {
  interp_pattern(env, sigma, T(red), redty)
}

///|
/// [interp_rpattern env sigma rpat] "internalizes" and "interprets" [rpat]
/// (upstream's [interp_rpattern ~wit_ssrpatternarg], with
/// [wit_ssrpatternarg = wit_rpatternty]).
pub fn interp_rpattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  red : Rpattern,
) -> Pattern raise {
  interp_pattern(wit_ssrpatternarg=wit_rpatternty, env, sigma, red, None)
}

///|
/// [id_of_pattern sigma p]
pub fn id_of_pattern(sigma : @engine.EvarMap, p : Pattern) -> String? {
  match p.pat_pat {
    T(t) =>
      match @engine.kind(sigma, t) {
        Var(id) => Some(id)
        _ => None
      }
    _ => None
  }
}

///|
/// [noindex]: the full occurrence set.
pub let noindex : Occ = Some((false, @list.List([])))

///|
/// [eval_pattern ?raise_NoMatch env sigma t pat occ subst] maps [t] calling
/// [subst] on every [occ] occurrence of [pat] (see ssrmatching.mli). The
/// universe state is threaded through all the matches, starting from the
/// one of the pattern, which extends the one of [sigma0].
pub fn eval_pattern(
  raise_NoMatch? : Bool,
  env0 : @kernel.Env,
  sigma0 : @engine.EvarMap,
  concl0 : @kernel.Constr,
  pattern : Pattern?,
  occ : Occ,
  do_subst : Subst,
) -> (@kernel.Constr, @engine.UState) raise {
  let rigid = (ev : Int32) => sigma0.mem(ev)
  let unify_HO = (
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    t1 : @kernel.Constr,
    t2 : @kernel.Constr,
  ) => {
    let flags = @pretyping.default_flags_of(@kernel.transparent_state_full)
    let flags = {
      ..flags,
      allowed_evars: @pretyping.AllowedEvars::from_pred(ev => !rigid(ev)),
    }
    unify_HO_gen(flags~, env, sigma, t1, t2)
  }
  let fs = (sigma : @engine.EvarMap, x : @kernel.Constr) => {
    @engine.nf_evar(sigma, x)
  }
  let pop_evar = (sigma : @engine.EvarMap, p0 : InPattern) => {
    let { in_hole: (e, args), in_patt: p, in_func: fp, } = p0
    let e_def = sigma.find(e)
    let e_body = match @engine.evar_body(e_def) {
      EvarDefined(c) => c
      _ =>
        errorstrm(
          @lib.str("Matching the pattern ") +
          @printing.pr_econstr_env(env0, sigma0, p) +
          @lib.str(" did not instantiate ?") +
          @lib.int(e) +
          @lib.spc() +
          @lib.str("Does the variable bound by the \"in\" construct occur ") +
          @lib.str("in the pattern?"),
        )
    }
    // This code is very suspect because the returned value is the same as
    // p up to evar expansion
    let fp = @engine.nf_evar(sigma, fp)
    let fp = @engine.Vars::subst1(@engine.mk_evar((e, args)), fp)
    (fp, e_body)
  }
  let mk_upat_for = (
    hack : Bool,
    rigid : (Int32) -> Bool,
    sigma_t : (@engine.EvarMap, @kernel.Constr),
  ) => {
    let (sigma, t) = sigma_t
    mk_tpattern_gen(
      hack~,
      rigid~,
      env0,
      t,
      L2R,
      fs(sigma, t),
      empty_tpatterns(sigma),
    )
  }
  match pattern {
    None => do_subst(env0, sigma0.ustate(), concl0, concl0, 1)
    Some({ pat_sigma: sigma, pat_pat: T(rp) | In_T(rp), }) => {
      let rp = fs(sigma, rp)
      let ise = sigma.create_evar_defs()
      let occ = match pattern {
        Some({ pat_pat: T(_), .. }) => occ
        _ => noindex
      }
      let rp = mk_upat_for(false, rigid, (ise, rp))
      let (find_T, end_T) = mk_tpattern_matcher(raise_NoMatch?, sigma0, occ, rp)
      let (concl, us) = find_T(env0, sigma.ustate(), concl0, 1, do_subst)
      let _ = end_T()
      (concl, us)
    }
    Some({ pat_sigma: sigma, pat_pat: X_In_T(p) | In_X_In_T(p), }) => {
      let p0 = p
      let { in_hole: hole, in_patt: p, .. } = p0
      let p = fs(sigma, p)
      let occ = match pattern {
        Some({ pat_pat: X_In_T(_), .. }) => occ
        _ => noindex
      }
      let hole = @engine.mk_evar(hole)
      let rp = mk_upat_for(true, rigid, (sigma, p))
      let (find_T, end_T) = mk_tpattern_matcher(sigma0, noindex, rp)
      // we start from sigma, so hole is considered a rigid head
      let holep = mk_upat_for(false, ev => sigma.mem(ev), (sigma, hole))
      let (find_X, end_X) = mk_tpattern_matcher(
        raise_NoMatch?,
        sigma,
        occ,
        holep,
      )
      let (concl, us) = find_T(env0, sigma.ustate(), concl0, 1, (
        env,
        us,
        c,
        _,
        h,
      ) => {
        let sigma = sigma.create_evar_defs()
        let sigma = sigma.set_ustate(us)
        let p_sigma = unify_HO(env, sigma, c, p)
        let (p, e_body) = pop_evar(p_sigma, p0)
        let (c, us) = find_X(env, p_sigma.ustate(), p, h, (env, us, _, c2, h2) => {
          do_subst(env, us, e_body, c2, h2)
        })
        (fs(p_sigma, c), us)
      })
      let _ = end_X()
      let _ = end_T()
      (concl, us)
    }
    Some({ pat_sigma: sigma, pat_pat: E_In_X_In_T(e, p), }) => {
      let p0 = p
      let { in_hole: hole, in_patt: p, .. } = p0
      let e = fs(sigma, e)
      let p = fs(sigma, p)
      let hole = @engine.mk_evar(hole)
      let rp = mk_upat_for(true, rigid, (sigma, p))
      let (find_T, end_T) = mk_tpattern_matcher(sigma0, noindex, rp)
      let holep = mk_upat_for(false, ev => sigma.mem(ev), (sigma, hole))
      let (find_X, end_X) = mk_tpattern_matcher(sigma, noindex, holep)
      let re = mk_upat_for(false, rigid, (sigma, e))
      let (find_E, end_E) = mk_tpattern_matcher(raise_NoMatch?, sigma0, occ, re)
      let (concl, us) = find_T(env0, sigma.ustate(), concl0, 1, (
        env,
        us,
        c,
        _,
        h,
      ) => {
        let sigma = sigma.create_evar_defs()
        let sigma = sigma.set_ustate(us)
        let p_sigma = unify_HO(env, sigma, c, p)
        let (p, e_body) = pop_evar(p_sigma, p0)
        let (c, us) = find_X(env, p_sigma.ustate(), p, h, (env, us, _, _, h) => {
          find_E(env, us, e_body, h, do_subst)
        })
        (fs(p_sigma, c), us)
      })
      let _ = end_E()
      let _ = end_X()
      let _ = end_T()
      (concl, us)
    }
    Some({ pat_sigma: sigma, pat_pat: E_As_X_In_T(e, p), }) => {
      let p0 = p
      let { in_hole: hole, in_patt: p, in_func: fp, } = p0
      let e = fs(sigma, e)
      let p = fs(sigma, p)
      let hole = @engine.mk_evar(hole)
      // The pattern [T{X := e}] is obtained by substitution rather than by
      // unifying the hole with [e]: the latter would unify the type of the
      // hole with the one of [e], creating a type evar whose sort is a new
      // universe that is never bounded from below, which could prevent
      // minimizing the universes of the goal ([e] is unified with the
      // instance of [X] below anyway).
      let rp = mk_upat_for(
        true,
        rigid,
        (sigma, fs(sigma, @engine.Vars::subst1(e, fp))),
      )
      let (find_TE, end_TE) = mk_tpattern_matcher(sigma0, noindex, rp)
      let holep = mk_upat_for(false, ev => sigma.mem(ev), (sigma, hole))
      let (find_X, end_X) = mk_tpattern_matcher(sigma, occ, holep)
      let (concl, us) = find_TE(env0, sigma.ustate(), concl0, 1, (
        env,
        us,
        c,
        _,
        h,
      ) => {
        let sigma = sigma.create_evar_defs()
        let sigma = sigma.set_ustate(us)
        let p_sigma = unify_HO(env, sigma, c, p)
        let (p, e_body) = pop_evar(p_sigma, p0)
        let (c, us) = find_X(env, p_sigma.ustate(), p, h, (env, us, _, _, h) => {
          let sigma = sigma.set_ustate(us)
          let e_sigma = unify_HO(env, sigma, e_body, e)
          let e_body = fs(e_sigma, e)
          do_subst(env, e_sigma.ustate(), e_body, e_body, h)
        })
        (fs(p_sigma, c), us)
      })
      let _ = end_X()
      let _ = end_TE()
      (concl, us)
    }
  }
}

///|
/// [redex_of_pattern p]: the redex of [p], if any.
pub fn redex_of_pattern(p : Pattern) -> (@engine.EvarMap, @kernel.Constr)? {
  let sigma = p.pat_sigma
  match p.pat_pat {
    In_T(_) | In_X_In_T(_) => None
    X_In_T({ in_hole: e, .. }) => Some((sigma, @engine.mk_evar(e)))
    T(e) | E_As_X_In_T(e, _) | E_In_X_In_T(e, _) => Some((sigma, e))
  }
}

///|
/// [redex_of_pattern_nf env p]
fn redex_of_pattern_nf(
  _env : @kernel.Env,
  p : Pattern,
) -> (@kernel.Constr, @engine.UState) raise {
  let (sigma, e) = match redex_of_pattern(p) {
    None => @lib.anomaly(@lib.str("pattern without redex."))
    Some((sigma, e)) => (sigma, e)
  }
  (@engine.nf_evar(sigma, e), sigma.ustate())
}

///|
/// [fill_occ_pattern ?raise_NoMatch env sigma t pat occ h] replaces all the
/// [occ] occurrences of [pat] in [t] with [Rel h] (see ssrmatching.mli).
pub fn fill_occ_pattern(
  raise_NoMatch? : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : @kernel.Constr,
  pat : Pattern,
  occ : Occ,
  h : Int32,
) -> ((@kernel.Constr, @engine.UState), @kernel.Constr) raise {
  let (do_make_rel, occ) = if occ == Some((true, @list.List([]))) {
    (false, Some((false, @list.List([1]))))
  } else {
    (true, occ)
  }
  let r : Ref[@kernel.Constr?] = Ref(None)
  let find_R : Subst = (_env, us, c, _, h2) => {
    do_once(r, () => c)
    (if do_make_rel { @engine.mk_rel(h2 + h - 1) } else { c }, us)
  }
  let (cl, us) = eval_pattern(
    raise_NoMatch?,
    env,
    sigma,
    cl,
    Some(pat),
    occ,
    find_R,
  )
  let e = match r.val {
    None => redex_of_pattern_nf(env, pat).0
    Some(x) => x
  }
  ((e, us), cl)
}

///|
/// [fill_rel_occ_pattern env sigma t pat occ]: [fill_occ_pattern] at
/// [Rel 1], falling back on the redex of the pattern when it does not
/// match.
pub fn fill_rel_occ_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : @kernel.Constr,
  pat : Pattern,
  occ : Occ,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  let ((e, us), cl) = fill_occ_pattern(
    raise_NoMatch=true,
    env,
    sigma,
    cl,
    pat,
    occ,
    1,
  ) catch {
    e if @lib.Loc::strip(e) is NoMatch => (redex_of_pattern_nf(env, pat), cl)
    e => raise e
  }
  // [us] extends the universe state of [pat], itself an extension of
  // [sigma]'s
  let sigma = sigma.set_ustate(us)
  (sigma, e, cl)
}

///|
/// [pf_fill_occ env concl occ sigma0 p (sigma, t) h]
fn pf_fill_occ(
  env : @kernel.Env,
  concl : @kernel.Constr,
  occ : Occ,
  sigma0 : @engine.EvarMap,
  p : @kernel.Constr,
  sigma_t : (@engine.EvarMap, @kernel.Constr),
  h : Int32,
) -> (Bool, @engine.EvarMap, @kernel.Constr, @kernel.Constr, @kernel.Constr) raise {
  let (sigma, t) = sigma_t
  let rigid = (ev : Int32) => sigma0.mem(ev)
  let u = mk_tpattern(
    rigid~,
    env,
    t,
    L2R,
    p,
    empty_tpatterns(sigma.create_evar_defs()),
  )
  let (find_U, end_U) = mk_tpattern_matcher(raise_NoMatch=true, sigma0, occ, u)
  let (concl, us) = find_U(env, sigma.ustate(), concl, h, (_, us, _, _, n) => {
    (@engine.mk_rel(n), us)
  })
  let (rdx, _, (c, sigma, p)) = end_U()
  (c, sigma.set_ustate(us), p, concl, rdx)
}

///|
/// [fill_occ_term env sigma0 cl occ (sigma, t)] returns [cl] where the
/// [occ] occurrences of [t] have been replaced by [Rel 1], and the instance
/// of [t].
pub fn fill_occ_term(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  cl : @kernel.Constr,
  occ : Occ,
  sigma_t : (@engine.EvarMap, @kernel.Constr),
) -> (@kernel.Constr, @engine.EvarMap, @kernel.Constr) raise {
  let (sigma, t) = sigma_t
  (fn() raise {
    let (changed, sigma2, t2, cl, _) = pf_fill_occ(
      env,
      cl,
      occ,
      sigma0,
      t,
      (sigma, t),
      1,
    )
    if changed {
      @lib.user_err(@lib.str("matching impacts evars"))
    } else {
      (cl, sigma2, t2)
    }
  })() catch {
    e if @lib.Loc::strip(e) is NoMatch =>
      (fn() raise {
        let (changed, sigma2, t2) = unif_end(
          env,
          sigma0,
          sigma.create_evar_defs(),
          t,
          _ => true,
        )
        if changed {
          raise NoMatch
        } else {
          (cl, sigma2, t2)
        }
      })() catch {
        e if @lib.CErrors::noncritical(e) =>
          errorstrm(
            @lib.str("partial term ") +
            pr_econstr_pat(env, sigma, t) +
            @lib.str(" does not match any subterm of the goal"),
          )
        e => raise e
      }
    e => raise e
  }
}

///|
/// [cpattern_of_id id]
pub fn cpattern_of_id(id : String) -> Cpattern {
  {
    kind: NoFlag,
    pattern: (@lib.DAst::make(GRef(VarRef(id), None)), None),
    interpretation: Some({
      lfun: @sorted_map.SortedMap::empty(),
      poly: @engine.PolyFlags::default(),
      extra: @ltac.TacStore::empty(),
    }),
  }
}

///|
/// [is_wildcard p]
pub fn is_wildcard(p : Cpattern) -> Bool {
  let (l, r) = p.pattern
  match (l.get(), r) {
    (_, Some({ v: CHole(_), .. })) | (GHole(_), None) => true
    _ => false
  }
}

// "ssrpattern"

///|
/// [ssrpatterntac arg]
fn ssrpatterntac(arg : Rpattern) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma0 = gl.sigma()
    let concl0 = gl.concl()
    let env = gl.env()
    let pat = interp_rpattern(env, sigma0, arg)
    let ((t, uc), concl_x) = fill_occ_pattern(
      env, sigma0, concl0, pat, noindex, 1,
    )
    let sigma = sigma0.set_ustate(uc)
    let (sigma, tty) = @pretyping.type_of(env, sigma, t)
    let concl = @engine.mk_letin(
      @kernel.BinderAnnot::make(
        Name("selected"),
        @engine.ERelevance::relevant(),
      ),
      t,
      tty,
      concl_x,
    )
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.convert_concl(cast=false, check=true, concl, DEFAULTcast),
    )
  })
}

///|
/// [let () = ...]: register the "ssrpattern" tactic (the ML tactic and the
/// Ltac definition [ssrpattern], declared as a cache object of the plugin).
/// Called from init_order.mbt. The plugin name is upstream's literal
/// ("rocq-runtime.plugins.ssrmatching", [ssrmatching_plugin_name]).
fn init_ssrmatching_2() -> Unit {
  let mltac : @ltac.MlTactic = (_, ist) => {
    let arg = {
      let v = match ist.lfun.get("pattern") {
        Some(v) => v
        None => raise @clib.NotFound
      }
      @ltac.Value::cast(@pretyping.Genarg::topwit(wit_rpatternty), v)
    }
    ssrpatterntac(arg)
  }
  let name : @ltac.MlTacticName = {
    mltac_plugin: ssrmatching_plugin_name,
    mltac_tactic: "ssrpattern",
  }
  @ltac.register_ml_tactic(name, [mltac])
  let tac : @ltac.GlobTacticExpr = @lib.CAst::make(
    TacFun(
      (
        @list.List([@kernel.Name::Name("pattern")]),
        @lib.CAst::make(
          TacML({ mltac_name: name, mltac_index: 0, }, @list.List([])),
        ),
      ),
    ),
  )
  let obj = () => @ltac.tacenv_register_ltac(true, false, "ssrpattern", tac)
  @vernac.Mltop::declare_cache_obj_full(
    @vernac.Mltop::interp_only_obj(obj),
    ssrmatching_plugin_name,
  )
}

///|
/// [ssrinstancesof arg]: the tactic [ssrinstancesoftpat].
pub fn ssrinstancesof(arg : Cpattern) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let concl = @engine.nf_evar(sigma, concl)
    let { pat_sigma: sigma0, pat_pat: cpat, } = interp_cpattern(
      env,
      sigma,
      arg,
      None,
    )
    let pat = match cpat {
      T(x) => x
      _ => errorstrm(@lib.str("Not supported"))
    }
    let rigid = (ev : Int32) => sigma.mem(ev)
    let tpat = mk_tpattern(rigid~, env, pat, L2R, pat, empty_tpatterns(sigma0))
    let find = find_all_instances(sigma, tpat)
    let print : Subst = (env, us, p, c, _) => {
      ppnl(
        @lib.hov(
          1,
          @lib.str("instance:") +
          @lib.spc() +
          @printing.pr_econstr_env(env, gl.sigma(), p) +
          @lib.spc() +
          @lib.str("matches:") +
          @lib.spc() +
          @printing.pr_econstr_env(env, gl.sigma(), c),
        ),
      )
      (c, us)
    }
    ppnl(@lib.str("BEGIN INSTANCES"))
    let (_, _) = find(env, sigma0.ustate(), concl, 1, print)
    ppnl(@lib.str("END INSTANCES"))
    @tactics.tcl_idtac()
  })
}

///|
/// [unify_HO env sigma t1 t2] (= [unify_HO_gen] without flags): higher
/// order unification followed by the resolution of the postponed
/// constraints.
pub fn unify_HO(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> @engine.EvarMap raise {
  unify_HO_gen(env, sigma0, t1, t2)
}

// Internal ------------------------------------------------------------------
// The [Internal] submodule of upstream is flattened into package-level
// functions of the same names: [wit_rpatternty], [glob_rpattern],
// [subst_rpattern], [pr_rpattern], [mk_lterm], [mk_term], [glob_cpattern],
// [subst_ssrterm], [interp_ssrterm] (the 4-argument one), [mk_rpattern];
// [Internal.interp_rpattern] is [internal_interp_rpattern] (the package
// level [interp_rpattern] interprets a pattern) and [Internal.pr_ssrterm]
// is [pr_ssrterm].

///|
/// [Internal.mk_rpattern]
pub fn mk_rpattern(x : Rpattern) -> Rpattern {
  x
}

///|
/// [Internal.pr_ssrterm] (= [pr_term])
pub fn pr_ssrterm(t : Cpattern) -> @lib.Pp raise {
  pr_term(t)
}
