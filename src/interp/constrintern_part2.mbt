// Port of interp/constrintern.ml (part 2): syntax extensions (instantiation
// of notations and abbreviations), discriminating between bound variables
// and global references, sorts and universe instances, references.
//
// Deviations: see constrintern.mbt.

// ---------------------------------------------------------------------------
// Syntax extensions

///|
/// [check_not_notation_variable f ntnvars]: check bug #4690.
fn cint_check_not_notation_variable(
  f : @pretyping.GlobConstr,
  ntnvars : CintNtnVars,
) -> Unit raise {
  match f.get() {
    GVar(id) if ntnvars.contains(id) =>
      @lib.user_err(
        @lib.str("Prefix @ is not applicable to notation variables."),
      )
    _ => ()
  }
}

///|
/// The substitution of a notation: each notation variable with its
/// argument and its type.
type CintNtnSubst = @sorted_map.SortedMap[
  String,
  (NotationArgTypeExpr, NotationVarType),
]

///|
/// The scopes of a notation variable
/// ([extended_subscopes * notation_var_binders]).
type CintNtnScopes = (ExtendedSubscopes, NotationVarBinders)

///|
/// [option_mem_assoc id binderopt]
fn cint_option_mem_assoc(
  id : String,
  binderopt : (String, @pretyping.ExtendedGlobLocalBinder)?,
) -> Bool {
  match binderopt {
    Some((id2, _)) => id == id2
    None => false
  }
}

///|
/// [find_fresh_name renaming subst avoid id]
fn cint_find_fresh_name(
  renaming : CintRenaming,
  subst : CintNtnSubst,
  avoid : @sorted_set.SortedSet[String],
  id : String,
) -> String {
  let fold_atom = (
    a : NotationArgKind[_, _, _],
    accu : @sorted_set.SortedSet[String],
  ) => {
    let ids = match a {
      NtnTypeArgConstr(c) => free_vars_of_constr_expr(c)
      NtnTypeArgPattern((c, _)) => free_vars_of_cases_pattern_expr(c)
      NtnTypeArgBinders(bl) => free_vars_of_local_binders(bl)
    }
    ids.union(accu)
  }
  let fvs1 = subst.fold(init=avoid, (accu, _, a) => {
    cint_fold_ntn_arg(fold_atom, a.0, accu)
  })
  let fvs2 = renaming.fold(init=fvs1, (accu, _, x) => accu.insert(x))
  // TODO binders
  @engine.next_ident_away_from(id, id => fvs2.contains(id))
}

///|
/// [fold_arg] of [find_fresh_name].
fn cint_fold_ntn_arg(
  fold_atom : (
    NotationArgKind[
      ConstrExpr,
      KindedCasesPatternExpr,
      @list.List[LocalBinderExpr],
    ],
    @sorted_set.SortedSet[String],
  ) -> @sorted_set.SortedSet[String],
  a : NotationArgTypeExpr,
  accu : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  match a {
    NtnTypeArg(a) => fold_atom(a, accu)
    NtnTypeArgList(l) | NtnTypeArgTuple(l) =>
      l
      .rev()
      .fold(init=accu, (accu, a) => cint_fold_ntn_arg(fold_atom, a, accu))
  }
}

///|
/// [is_patvar c]
fn cint_is_patvar(c : @pretyping.CasesPattern) -> Bool {
  c.get() is PatVar(_)
}

///|
/// [out_patvar]
fn cint_out_patvar(p : CasesPatternExpr) -> @lib.CAst[@kernel.Name] {
  let na : @kernel.Name = match p.v {
    CPatAtom(Some(qid)) if @library.qualid_is_ident(qid) =>
      Name(@library.qualid_basename(qid))
    CPatAtom(None) => Anonymous
    _ => abort("Constrintern.out_patvar")
  }
  @lib.CAst::make(na, loc?=p.loc)
}

///|
/// [canonize_type]
fn cint_canonize_type(t : @pretyping.GlobConstr?) -> @pretyping.GlobConstr? {
  match t {
    None => None
    Some(t2) =>
      match t2.get() {
        GHole(GBinderType(_)) => None
        _ => t
      }
  }
}

///|
/// [set_type ty1 ty2]
fn cint_set_type(
  ty1 : @pretyping.GlobConstr?,
  ty2 : @pretyping.GlobConstr?,
) -> @pretyping.GlobConstr? raise {
  match (cint_canonize_type(ty1), cint_canonize_type(ty2)) {
    // Not a meta-binding binder, we use the type given in the notation
    (_, None) => ty1
    // A meta-binding binder meta-bound to a possibly-typed pattern; the
    // binder is supposed to come w/o an explicit type in the notation
    (None, Some(_)) => ty2
    // An explicitly typed meta-binding binder, not supposed to be a
    // pattern; checked in interp_notation
    (Some(_), Some(t2)) =>
      @lib.user_err(
        loc?=t2.loc,
        @lib.str(
          "Unexpected type constraint in notation already providing a type constraint.",
        ),
      )
  }
}

///|
/// [cook_pattern ((disjpat, ids), id)]
fn cint_cook_pattern(
  p : CintPatBinder,
) -> (
  ((@list.List[String], @list.List[@pretyping.CasesPattern]), String)?,
  @kernel.Name,
) {
  let ((disjpat, ids), id) = p
  match disjpat {
    More(pat, tail=Empty) if pat.get() is PatVar(na) => (None, na)
    _ => (Some(((ids, disjpat), id)), Name(id))
  }
}

///|
/// [extract_pattern_from_binder b]
fn cint_extract_pattern_from_binder(
  b : @pretyping.ExtendedGlobLocalBinder,
) -> (
  ((@list.List[String], @list.List[@pretyping.CasesPattern]), String)?,
  @kernel.Name,
  @pretyping.BindingKind,
  @pretyping.GlobConstr,
) raise {
  match b.get() {
    GLocalDef(_) =>
      @lib.user_err(
        loc?=b.loc,
        @lib.str("Local definitions not supported here."),
      )
    GLocalAssum(na, _, bk, t) => (None, na, bk, t)
    GLocalPattern(patl, id, bk, ty) => {
      let (pat, na) = cint_cook_pattern((patl, id))
      (pat, na, bk, ty)
    }
  }
}

///|
/// [check_explicit]
fn cint_check_explicit(bk : @pretyping.BindingKind) -> Unit raise {
  match bk {
    Explicit => ()
    // shouldn't arrive
    MaxImplicit | NonMaxImplicit =>
      @lib.user_err(@lib.str("Implicit arguments not supported."))
  }
}

///|
fn cint_is_onlyident(k : NotationBinderKind) -> Bool {
  match k {
    AsIdent | AsName => true
    AsAnyPattern | AsStrictPattern => false
  }
}

///|
fn cint_only_ntn_binder_kind(k : NotationBinderSource) -> Bool {
  match k {
    NtnBinderParsedAsConstr(k) => cint_is_onlyident(k)
    NtnBinderParsedAsBinder => false
    NtnBinderParsedAsSomeBinderKind(k) => cint_is_onlyident(k)
  }
}

///|
fn cint_cases_pattern_of_id(lid : @lib.CAst[String]) -> CasesPatternExpr {
  @lib.CAst::make(
    CPatAtom(Some(@library.qualid_of_ident(loc?=lid.loc, lid.v))),
    loc?=lid.loc,
  )
}

///|
fn cint_cases_pattern_of_name(
  lna : @lib.CAst[@kernel.Name],
) -> CasesPatternExpr {
  let atom = match lna.v {
    Name(id) => Some(@library.qualid_of_ident(loc?=lna.loc, id))
    Anonymous => None
  }
  @lib.CAst::make(CPatAtom(atom), loc?=lna.loc)
}

///|
fn cint_cases_pattern_of_binder_as_constr(
  a : ConstrExpr,
  k : NotationBinderKind,
) -> CasesPatternExpr raise {
  match k {
    AsAnyPattern | AsStrictPattern => coerce_to_cases_pattern_expr(a)
    AsIdent => cint_cases_pattern_of_id(coerce_to_id(a))
    AsName => cint_cases_pattern_of_name(coerce_to_name(a))
  }
}

///|
/// [Id.Map.find id subst], raising [NotFound].
fn[V] cint_find(
  id : String,
  m : @sorted_map.SortedMap[String, V],
) -> V raise @library.NotFound {
  match m.get(id) {
    Some(v) => v
    None => raise @library.NotFound
  }
}

///|
/// [get_list f]
fn[A] cint_get_list(
  f : ((NotationArgTypeExpr, NotationVarType)) -> A raise,
  x : (NotationArgTypeExpr, NotationVarType),
) -> @list.List[A] raise {
  match x {
    (NtnTypeArgList(l), NtnTypeVarList(t)) => l.map(a => f((a, t)))
    _ => raise @library.NotFound
  }
}

///|
/// [get_term_opt]
fn cint_get_term_opt(
  x : (NotationArgTypeExpr, NotationVarType),
) -> (ConstrExpr, CintNtnScopes)? {
  match x {
    (NtnTypeArg(NtnTypeArgConstr(c)), NtnTypeVar(scopes, NtnTypeVarConstr(_))) =>
      Some((c, scopes))
    _ => None
  }
}

///|
/// [get_term]
fn cint_get_term(
  x : (NotationArgTypeExpr, NotationVarType),
) -> (ConstrExpr, CintNtnScopes) raise {
  match cint_get_term_opt(x) {
    None => raise @library.NotFound
    Some(v) => v
  }
}

///|
/// [get_pattern]
fn cint_get_pattern(
  x : (NotationArgTypeExpr, NotationVarType),
) -> (CasesPatternExpr, CintNtnScopes) raise {
  match x {
    (
      NtnTypeArg(NtnTypeArgPattern((c, bk))),
      NtnTypeVar(
        scopes,
        NtnTypeVarPattern(_)
        | NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
      ),
    ) => {
      cint_check_explicit(bk)
      (c, scopes)
    }
    _ => raise @library.NotFound
  }
}

///|
/// [get_binder_opt]
fn cint_get_binder_opt(
  x : (NotationArgTypeExpr, NotationVarType),
) -> ((CasesPatternExpr, @pretyping.BindingKind), (Bool, CintNtnScopes))? raise {
  match x {
    (
      NtnTypeArg(NtnTypeArgPattern((c, bk))),
      NtnTypeVar(
        scopes,
        NtnTypeVarPattern(
          NtnBinderParsedAsBinder
          | NtnBinderParsedAsSomeBinderKind(_) as k,
        ),
      ),
    ) => Some(((c, bk), (cint_only_ntn_binder_kind(k), scopes)))
    (
      NtnTypeArg(NtnTypeArgConstr(c)),
      NtnTypeVar(scopes, NtnTypeVarPattern(NtnBinderParsedAsConstr(k))),
    ) =>
      Some(
        (
          (cint_cases_pattern_of_binder_as_constr(c, k), Explicit),
          (cint_is_onlyident(k), scopes),
        ),
      )
    _ => None
  }
}

///|
/// [get_binder]
fn cint_get_binder(
  x : (NotationArgTypeExpr, NotationVarType),
) -> ((CasesPatternExpr, @pretyping.BindingKind), (Bool, CintNtnScopes)) raise {
  match cint_get_binder_opt(x) {
    None => raise @library.NotFound
    Some(v) => v
  }
}

///|
/// [get_binders]
fn cint_get_binders(
  x : (NotationArgTypeExpr, NotationVarType),
) -> (@list.List[LocalBinderExpr], CintNtnScopes) raise {
  match x {
    (NtnTypeArg(NtnTypeArgBinders(bl)), NtnTypeVar(scopes, NtnTypeVarBinders(_))
    ) => (bl, scopes)
    (
      NtnTypeArgList(l),
      NtnTypeVar(scopes, NtnTypeVarBinders(NtnBinderParsedAsConstr(k))),
    ) => {
      let bl = l.map(a => {
        match a {
          NtnTypeArg(NtnTypeArgConstr(a)) =>
            CLocalPattern(cint_cases_pattern_of_binder_as_constr(a, k))
          _ => abort("Ill-typed notation variable.")
        }
      })
      (bl, scopes)
    }
    _ => raise @library.NotFound
  }
}

///|
/// The [intern_pat] function passed to the notation instantiation
/// ([intern_cases_pattern_as_binder ~dump:true intern]).
type CintInternPat = (
  CintTestKind,
  CintNtnVars,
  InternEnv,
  @pretyping.BindingKind,
  CasesPatternExpr,
) -> (InternEnv, CintPatBinder, @pretyping.BindingKind, @pretyping.GlobConstr) raise

///|
/// [traverse_binder intern_pat ntnvars subst binderopt avoid (renaming,
/// env) na ty]
fn cint_traverse_binder(
  intern_pat : CintInternPat,
  ntnvars : CintNtnVars,
  subst : CintNtnSubst,
  binderopt : (String, @pretyping.ExtendedGlobLocalBinder)?,
  avoid : @sorted_set.SortedSet[String],
  e : (CintRenaming, InternEnv),
  na : @kernel.Name,
  ty : @pretyping.GlobConstr?,
) -> (
  (CintRenaming, InternEnv),
  ((@list.List[String], @list.List[@pretyping.CasesPattern]), String)?,
  @kernel.Name,
  @pretyping.BindingKind,
  @pretyping.GlobConstr?,
) raise {
  let (renaming, env) = e
  match na {
    Anonymous =>
      ((renaming, env), None, Anonymous, Explicit, cint_set_type(ty, None))
    Name(id) => {
      let test_kind : CintTestKind = (loc, g) => cint_test_kind_tolerant(loc, g)
      try {
        // We instantiate binder name with patterns which may be parsed as
        // terms
        let pat = coerce_to_cases_pattern_expr(
          cint_get_term(cint_find(id, subst)).0,
        )
        let (env, pat, bk, t) = intern_pat(
          test_kind,
          ntnvars,
          env,
          Explicit,
          pat,
        )
        let (pat, na) = cint_cook_pattern(pat)
        ((renaming, env), pat, na, bk, cint_set_type(ty, Some(t)))
      } catch {
        @library.NotFound =>
          try {
            // Trying to associate a pattern
            let ((pat, bk), (onlyident, ((_, scopes), _))) = cint_get_binder(
              cint_find(id, subst),
            )
            let env = cint_set_env_scopes(env, scopes)
            if onlyident {
              // Do not try to interpret a variable as a constructor
              let na = cint_out_patvar(pat)
              let env = cint_push_name_env(
                dump=true,
                ntnvars,
                @list.List([]),
                env,
                na,
              )
              let ty2 = @lib.DAst::make(
                @pretyping.GlobConstrR::GHole(GBinderType(na.v)),
              )
              ((renaming, env), None, na.v, bk, cint_set_type(ty, Some(ty2)))
            } else {
              // Interpret as a pattern
              let (env, pat, bk, t) = intern_pat(
                test_kind, ntnvars, env, bk, pat,
              )
              let (pat, na) = cint_cook_pattern(pat)
              ((renaming, env), pat, na, bk, cint_set_type(ty, Some(t)))
            }
          } catch {
            @library.NotFound =>
              if cint_option_mem_assoc(id, binderopt) {
                let binder = binderopt.unwrap().1
                let (pat, na, bk, t) = cint_extract_pattern_from_binder(binder)
                ((renaming, env), pat, na, bk, cint_set_type(ty, Some(t)))
              } else {
                // Binders not bound in the notation do not capture
                // variables outside the notation (i.e. in the substitution)
                let id2 = cint_find_fresh_name(renaming, subst, avoid, id)
                let renaming = renaming.insert(id, id2)
                (
                  (renaming, env),
                  None,
                  Name(id2),
                  Explicit,
                  cint_set_type(ty, None),
                )
              }
            e => raise e
          }
        e => raise e
      }
    }
  }
}

///|
/// [binder_action]
priv enum CintBinderAction {
  AddLetIn(@lib.CAst[@kernel.Name], ConstrExpr, ConstrExpr?)
  AddTermIter(CintNtnSubst)
  /// A binder to be internalized
  AddPreBinderIter(String, LocalBinderExpr)
  /// A binder already internalized - used for generalized binders
  AddBinderIter(String, @pretyping.ExtendedGlobLocalBinder)
  /// Insert a ".. term .." block
  AddNList
}

///|
fn[T] cint_error_cannot_coerce_wildcard_term(loc : @lib.Loc?) -> T raise {
  @lib.user_err(loc?, @lib.str("Cannot turn \"_\" into a term."))
}

///|
fn[T] cint_error_cannot_coerce_disjunctive_pattern_term(
  loc : @lib.Loc?,
) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str("Cannot turn a disjunctive pattern into a term."),
  )
}

///|
/// [term_of_pat] of [terms_of_binders].
fn cint_term_of_pat(pt : @pretyping.CasesPattern) -> ConstrExpr raise {
  let loc = pt.loc
  let r : ConstrExprR = match pt.get() {
    PatVar(Name(id)) => CRef(@library.qualid_of_ident(id), None)
    PatVar(Anonymous) => cint_error_cannot_coerce_wildcard_term(loc)
    PatCstr(c, l, _) => {
      let qid = @library.qualid_of_path(
        loc?,
        @library.Nametab::path_of_global(ConstructRef(c)),
      )
      let hole = @lib.CAst::make(CHole(None), loc?)
      let params = @list.List::repeat(
        @pretyping.inductive_nparams(@library.Global::env(), c.ind),
        hole,
      )
      CAppExpl((qid, None), params.concat(l.map(cint_term_of_pat)))
    }
  }
  @lib.CAst::make(r, loc?)
}

///|
/// [terms_of_binders bl]
fn cint_terms_of_binders(
  bl : @list.List[@pretyping.ExtendedGlobLocalBinder],
) -> @list.List[(ConstrExpr, CintNtnScopes)] raise {
  match bl {
    More(bnd, tail=l) => {
      let loc = bnd.loc
      match bnd.get() {
        GLocalAssum(Name(id), _, _, _) =>
          cint_terms_of_binders(l).prepend(
            (
              @lib.CAst::make(
                CRef(@library.qualid_of_ident(loc?, id), None),
                loc?,
              ),
              dummy_subscopes,
            ),
          )
        GLocalDef(Name(_), _, _, _) => cint_terms_of_binders(l)
        GLocalDef(Anonymous, _, _, _) | GLocalAssum(Anonymous, _, _, _) =>
          @lib.user_err(@lib.str("Cannot turn \"_\" into a term."))
        GLocalPattern((More(u, tail=Empty), _), _, _, _) => {
          let t = cint_term_of_pat(u)
          cint_terms_of_binders(l).prepend((t, dummy_subscopes))
        }
        GLocalPattern(_, _, _, _) =>
          cint_error_cannot_coerce_disjunctive_pattern_term(loc)
      }
    }
    Empty => @list.List([])
  }
}

///|
/// [flatten_generalized_binders_if_any y l]
fn cint_flatten_generalized_binders_if_any(
  y : String,
  l : @list.List[@pretyping.ExtendedGlobLocalBinder],
) -> @list.List[CintBinderAction] {
  match l.rev() {
    Empty => abort("Constrintern.flatten_generalized_binders_if_any")
    l =>
      // if l has more than one element, this means we had a generalized
      // binder
      l.map(a => {
        match a.get() {
          GLocalAssum(Name(id), _, _, _) if id == ldots_var => AddNList
          _ => AddBinderIter(y, a)
        }
      })
  }
}

///|
/// [flatten_binders bl]
fn cint_flatten_binders(
  bl : @list.List[LocalBinderExpr],
) -> @list.List[LocalBinderExpr] {
  bl.flat_map(b => {
    match b {
      CLocalAssum(nal, r, bk, t) =>
        nal.map(na => LocalBinderExpr::CLocalAssum(@list.List([na]), r, bk, t))
      a => @list.List([a])
    }
  })
}

///|
/// [adjust_env env nc]: we need to adjust scopes, binder blocks ... to the
/// env expected at the recursive occurrence; we do an
/// underapproximation...
fn cint_adjust_env(env : InternEnv, nc : NotationConstr) -> InternEnv {
  match nc {
    NProd(_, _, c) => cint_adjust_env(cint_switch_prod_binders(env), c)
    NLambda(_, _, c) => cint_adjust_env(cint_switch_lambda_binders(env), c)
    NLetIn(_, _, _, c) => cint_adjust_env(env, c)
    NVar(id) if id == ldots_var => env
    NCast(c, _, _) => cint_adjust_env(env, c)
    NApp(_) => cint_restart_no_binders(env)
    NVar(_)
    | NRef(_)
    | NHole(_)
    | NGenarg(_)
    | NCases(_)
    | NLetTuple(_)
    | NIf(_)
    | NRec(_)
    | NSort(_)
    | NProj(_)
    | NInt(_)
    | NFloat(_)
    | NString(_)
    | NArray(_)
    | NList(_)
    | NBinderList(_) => env // to be safe, but restart should be ok
  }
}

///|
/// The pending iteration of a recursive notation: the actions to apply,
/// the terminator and the iterator.
type CintIter = (@list.List[CintBinderAction], NotationConstr, NotationConstr)

///|
/// The substitution state of [instantiate_notation_constr]:
/// [(terms, binderopt, iteropt)].
type CintInstSubst = (
  CintNtnSubst,
  (String, @pretyping.ExtendedGlobLocalBinder)?,
  CintIter?,
)

///|
/// [subst_var loc intern_pat intern ntnvars subst (terms, binderopt,
/// _terminopt) (renaming, env) id]: subst remembers the delimiters stack in
/// the interpretation of the notations.
fn cint_subst_var(
  loc : @lib.Loc?,
  intern_pat : CintInternPat,
  intern : CintIntern,
  ntnvars : CintNtnVars,
  subst : CintNtnSubst,
  substs : CintInstSubst,
  e : (CintRenaming, InternEnv),
  id : String,
) -> @pretyping.GlobConstr raise {
  let (terms, binderopt, _) = substs
  let (renaming, env) = e
  try {
    let (a, ((_, scopes), _)) = cint_get_term(cint_find(id, terms))
    intern(cint_set_env_scopes(env, scopes), a)
  } catch {
    @library.NotFound =>
      try {
        let ((pat, bk), (onlyident, ((_, scopes), _))) = cint_get_binder(
          cint_find(id, subst),
        )
        let env = cint_set_env_scopes(env, scopes)
        let test_kind : CintTestKind = if onlyident {
          (loc, g) => cint_test_kind_ident_in_notation(loc, g)
        } else {
          (loc, g) => cint_test_kind_pattern_in_notation(loc, g)
        }
        let (_, ((disjpat, _), _), _, _) = intern_pat(
          test_kind, ntnvars, env, bk, pat,
        )
        // TODO: use cast?
        match disjpat {
          More(pat, tail=Empty) =>
            @pretyping.glob_constr_of_cases_pattern(@library.Global::env(), pat)
          _ =>
            @lib.user_err(
              @lib.str("Cannot turn a disjunctive pattern into a term."),
            )
        }
      } catch {
        @library.NotFound =>
          try {
            match binderopt {
              Some((x, binder)) if x == id => {
                let terms = cint_terms_of_binders(@list.List([binder]))
                guard terms.length() == 1 else {
                  abort("Constrintern.subst_var: assert")
                }
                intern(env, cint_hd(terms).0)
              }
              _ => raise @library.NotFound
            }
          } catch {
            @library.NotFound =>
              @lib.DAst::make(
                GVar(
                  match renaming.get(id) {
                    Some(id2) => id2
                    // Happens for local notation joint with
                    // inductive/fixpoint defs
                    None => id
                  },
                ),
                loc?,
              )
            e => raise e
          }
        e => raise e
      }
    e => raise e
  }
}

///|
/// The fixed parameters of [instantiate_notation_constr].
priv struct CintInstCtx {
  loc : @lib.Loc?
  intern : CintIntern
  intern_pat : CintInternPat
  ntnvars : CintNtnVars
  subst : CintNtnSubst
  avoid : @sorted_set.SortedSet[String]
}

///|
/// [aux_letin] of [instantiate_notation_constr]: apply the pending
/// sequence of letin, term iterator instances, binder iterator instances,
/// and eventually terminator.
fn cint_inst_aux_letin(
  ctx : CintInstCtx,
  terms : CintNtnSubst,
  renaming : CintRenaming,
  env : InternEnv,
  it : CintIter,
) -> @pretyping.GlobConstr raise {
  let loc = ctx.loc
  let (actions, terminator, iter) = it
  match actions {
    Empty =>
      cint_inst_aux(ctx, (terms, None, None), (renaming, env), terminator)
    More(AddPreBinderIter(y, binder), tail=rest) => {
      let (env, binders) = cint_intern_local_binder_aux(
        dump=true,
        ctx.intern,
        ctx.ntnvars,
        (cint_adjust_env(env, iter), @list.List([])),
        binder,
      )
      let binders = cint_flatten_generalized_binders_if_any(y, binders)
      cint_inst_aux_letin(
        ctx,
        terms,
        renaming,
        env,
        (binders.concat(rest), terminator, iter),
      )
    }
    More(AddBinderIter(y, binder), tail=rest) =>
      // [y] is the placeholder for the [binder] in [iter]
      cint_inst_aux(
        ctx,
        (terms, Some((y, binder)), Some((rest, terminator, iter))),
        (renaming, env),
        iter,
      )
    More(AddTermIter(nterms), tail=rest) =>
      // This time, the variable [y] is the placeholder for the [binder] in
      // [iter]
      cint_inst_aux(
        ctx,
        (nterms, None, Some((rest, terminator, iter))),
        (renaming, env),
        iter,
      )
    More(AddLetIn(na, c, t), tail=rest) => {
      let (env, (na, c, t)) = cint_intern_letin_binder(
        dump=true,
        ctx.intern,
        ctx.ntnvars,
        cint_adjust_env(env, iter),
        (na, c, t),
      )
      @lib.DAst::make(
        GLetIn(
          na,
          None,
          c,
          t,
          cint_inst_aux_letin(
            ctx,
            terms,
            renaming,
            env,
            (rest, terminator, iter),
          ),
        ),
        loc?,
      )
    }
    More(AddNList, tail=rest) =>
      @lib.DAst::make(
        GApp(
          @lib.DAst::make(GVar(ldots_var), loc?),
          @list.List([
            cint_inst_aux_letin(
              ctx,
              terms,
              renaming,
              env,
              (rest, terminator, iter),
            ),
          ]),
        ),
        loc?,
      )
  }
}

///|
/// [aux] of [instantiate_notation_constr].
fn cint_inst_aux(
  ctx : CintInstCtx,
  substs : CintInstSubst,
  e : (CintRenaming, InternEnv),
  c : NotationConstr,
) -> @pretyping.GlobConstr raise {
  let loc = ctx.loc
  let subst = ctx.subst
  let (terms, binderopt, iteropt) = substs
  let (renaming, env) = e
  let subinfos = (renaming, cint_reset_tmp_scope(env))
  match c {
    NVar(id) if id == ldots_var =>
      match iteropt {
        Some(it) => cint_inst_aux_letin(ctx, terms, renaming, env, it)
        None => abort("Constrintern.instantiate_notation_constr: Option.get")
      }
    NVar(id) =>
      cint_subst_var(
        loc,
        ctx.intern_pat,
        ctx.intern,
        ctx.ntnvars,
        subst,
        substs,
        (renaming, env),
        id,
      )
    NList(x, y, iter, terminator, revert) => {
      let l = try {
        // All elements of the list are in scopes [subscopes]
        let l = cint_get_list(a => cint_get_term(a), cint_find(x, subst))
        if revert {
          l.rev()
        } else {
          l
        }
      } catch {
        @library.NotFound =>
          try {
            let (bl, _) = cint_get_binders(cint_find(x, subst))
            let (_, bl2) = bl.fold(init=(env, @list.List([])), (acc, b) => {
              cint_intern_local_binder_aux(
                dump=true,
                ctx.intern,
                ctx.ntnvars,
                acc,
                b,
              )
            })
            cint_terms_of_binders(if revert { bl2 } else { bl2.rev() })
          } catch {
            @library.NotFound =>
              abort("Inconsistent substitution of recursive notation2.")
            e => raise e
          }
        e => raise e
      }
      let select_iter = (p : (ConstrExpr, CintNtnScopes)) => {
        let (a, scopes) = p
        match a.v {
          CRef(qid, None) if @library.qualid_is_ident(qid) &&
            @library.qualid_basename(qid) == ldots_var => AddNList
          _ =>
            AddTermIter(
              subst.insert(
                y,
                (
                  NtnTypeArg(NtnTypeArgConstr(a)),
                  NtnTypeVar(
                    scopes,
                    // Does not matter:
                    NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
                  ),
                ),
              ),
            )
        }
      }
      let l = l.map(select_iter)
      cint_inst_aux(
        ctx,
        (terms, None, Some((l, terminator, iter))),
        subinfos,
        NVar(ldots_var),
      )
    }
    NHole(knd) => {
      let knd : @engine.GlobEvarKind = match knd {
        GBinderType(Name(id) as na) => {
          let na = coerce_to_name(cint_get_term(cint_find(id, terms)).0).v catch {
              @library.NotFound =>
                match renaming.get(id) {
                  Some(id2) => Name(id2)
                  None => na
                }
              e => raise e
            }
          GBinderType(na)
        }
        _ => knd
      }
      @lib.DAst::make(GHole(knd), loc?)
    }
    NGenarg(arg) => {
      let glob_of_term = (v : (ConstrExpr, CintNtnScopes)) => {
        let (c, ((_, scopes), _)) = v
        let nenv = cint_set_env_scopes(env, scopes)
        (ctx.intern)(nenv, c)
      }
      let glob_of_binder = (
        v : ((CasesPatternExpr, @pretyping.BindingKind), (Bool, CintNtnScopes)),
      ) => {
        let ((c, _), (onlyident, ((_, subscopes), _))) = v
        let nenv = cint_set_env_scopes(cint_reset_tmp_scope(env), subscopes)
        let test_kind : CintTestKind = if onlyident {
          (loc, g) => cint_test_kind_ident_in_notation(loc, g)
        } else {
          (loc, g) => cint_test_kind_pattern_in_notation(loc, g)
        }
        let (_, ((disjpat, _), _), _, _) = (ctx.intern_pat)(
          test_kind,
          ctx.ntnvars,
          nenv,
          Explicit,
          c,
        )
        // TODO: use cast?
        match disjpat {
          More(pat, tail=Empty) =>
            @pretyping.glob_constr_of_cases_pattern(@library.Global::env(), pat)
          _ => cint_error_cannot_coerce_disjunctive_pattern_term(c.loc)
        }
      }
      let get_glob = (id : String) => {
        match subst.get(id) {
          None => None
          Some(a) =>
            match cint_get_term_opt(a) {
              Some(v) => Some(glob_of_term(v))
              None =>
                match cint_get_binder_opt(a) {
                  Some(v) => Some(glob_of_binder(v))
                  None => None
                }
            }
        }
      }
      let arg = generic_substitute_notation(ctx.ntnvars, get_glob, arg)
      @lib.DAst::make(GGenarg(arg), loc?)
    }
    NBinderList(x, y, iter, terminator, revert) =>
      try {
        // All elements of the list are in scopes [_subscopes]
        let (bl, _) = cint_get_binders(cint_find(x, subst))
        // We flatten binders so that we can interpret them at substitution
        // time
        let bl = cint_flatten_binders(bl)
        let bl = if revert { bl.rev() } else { bl }
        // We isolate let-ins which do not contribute to the repeated
        // pattern
        let l = bl.map(b => {
          match b {
            CLocalDef(na, _, c, t) => AddLetIn(na, c, t)
            binder => AddPreBinderIter(y, binder)
          }
        })
        // We stack the binders to iterate or let-ins to insert
        cint_inst_aux(
          ctx,
          (terms, None, Some((l, terminator, iter))),
          subinfos,
          NVar(ldots_var),
        )
      } catch {
        @library.NotFound =>
          abort("Inconsistent substitution of recursive notation.")
        e => raise e
      }
    NProd(Name(id), None, c2) if cint_option_mem_assoc(id, binderopt) => {
      let binder = binderopt.unwrap().1
      cint_expand_binders(
        loc,
        cint_mk_gprod,
        @list.List([binder]),
        cint_inst_aux(ctx, substs, (renaming, env), c2),
      )
    }
    NLambda(Name(id), None, c2) if cint_option_mem_assoc(id, binderopt) => {
      let binder = binderopt.unwrap().1
      cint_expand_binders(
        loc,
        cint_mk_glambda,
        @list.List([binder]),
        cint_inst_aux(ctx, substs, (renaming, env), c2),
      )
    }
    t =>
      glob_constr_of_notation_constr_with_binders(
        loc?,
        (e, na, ty) => {
          cint_traverse_binder(
            ctx.intern_pat,
            ctx.ntnvars,
            subst,
            binderopt,
            ctx.avoid,
            e,
            na,
            ty,
          )
        },
        (e, c) => cint_inst_aux(ctx, substs, e, c),
        h=cint_binder_status_fun(),
        subinfos,
        t,
      )
  }
}

///|
/// [instantiate_notation_constr loc intern intern_pat ntnvars subst infos
/// c]
fn cint_instantiate_notation_constr(
  loc : @lib.Loc?,
  intern : CintIntern,
  intern_pat : CintInternPat,
  ntnvars : CintNtnVars,
  subst : CintNtnSubst,
  infos : (CintRenaming, InternEnv),
  c : NotationConstr,
) -> @pretyping.GlobConstr raise {
  // when called while defining a notation, avoid capturing the private
  // binders of the expression by variables bound by the notation (see
  // #3892)
  let avoid = @sorted_set.SortedSet::from_iter(ntnvars.keys())
  let ctx = { loc, intern, intern_pat, ntnvars, subst, avoid, }
  cint_inst_aux(ctx, (subst, None, None), infos, c)
}

///|
/// [split_by_type ids subst]: turning substitution coming from parsing and
/// based on production into a substitution for interpretation and based on
/// binding/constr distinction.
fn cint_split_by_type(
  ids : @list.List[(String, NotationVarType)],
  subst : @list.List[NotationArgTypeExpr],
) -> CintNtnSubst {
  if ids.length() != subst.length() {
    abort("Constrintern.split_by_type: List.fold_left2")
  }
  let mut m : CintNtnSubst = @sorted_map.SortedMap::empty()
  for p in ids.zip(subst) {
    let ((id, typ), arg) = p
    m = m.insert(id, (arg, typ))
  }
  m
}

///|
/// The [intern_pat] closure used for notations
/// ([intern_cases_pattern_as_binder ~dump:true intern]).
fn cint_intern_pat_of(intern : CintIntern) -> CintInternPat {
  (test_kind, ntnvars, env, bk, p) => {
    cint_intern_cases_pattern_as_binder(
      dump=true,
      intern,
      test_kind,
      ntnvars,
      env,
      bk,
      p,
    )
  }
}

///|
/// [intern_notation intern env ntnvars loc ntn fullargs]
fn cint_intern_notation(
  intern : CintIntern,
  env : InternEnv,
  ntnvars : CintNtnVars,
  loc : @lib.Loc?,
  ntn : Notation,
  fullargs : NotationSubstitution,
) -> @pretyping.GlobConstr raise {
  // Adjust to parsing of { }
  let (ntn, fullargs) = contract_curly_brackets(ntn, fullargs)
  // Recover interpretation { }
  let ((ids, c), df) = interp_notation(loc?, ntn, env.scopes)
  dump_notation_location(ntn_loc(loc?, fullargs, ntn), ntn, df)
  // Dispatch parsing substitution to an interpretation substitution
  let subst = cint_split_by_type(ids, fullargs)
  // Instantiate the notation
  cint_instantiate_notation_constr(
    loc,
    intern,
    cint_intern_pat_of(intern),
    ntnvars,
    subst,
    (@sorted_map.SortedMap::empty(), env),
    c,
  )
}

// ---------------------------------------------------------------------------
// Discriminating between bound variables and global references

///|
/// [gvar (loc, id) us]
fn cint_gvar(
  loc : @lib.Loc?,
  id : String,
  us : @pretyping.GlobInstance?,
) -> @pretyping.GlobConstr raise {
  match us {
    None | Some({ qualities: Empty, univlevels: Empty, .. }) =>
      @lib.DAst::make(GVar(id), loc?)
    Some(_) =>
      @lib.user_err(
        loc?,
        @lib.str("Variable ") +
        @lib.str(id) +
        @lib.str(" cannot have a universe instance"),
      )
  }
}

///|
/// [intern_var env (ltacvars, ntnvars) namedctx loc id us]: raises
/// [NotFound] when [id] is not a local, ltac, notation, goal or section
/// variable.
fn cint_intern_var(
  env : InternEnv,
  lvar : (LtacSign, CintNtnVars),
  namedctx : @kernel.NamedContextVal,
  loc : @lib.Loc?,
  id : String,
  us : @pretyping.GlobInstance?,
) -> @pretyping.GlobConstr raise {
  let (ltacvars, ntnvars) = lvar
  // Is [id] a notation variable
  if ntnvars.contains(id) {
    if !env.impls.contains(id) {
      cint_set_notation_var_scope(loc, id, env, ntnvars)
    }
    cint_gvar(loc, id, us)
  } else {
    // Is [id] registered with implicit arguments
    match env.impls.get(id) {
      Some({ var_intern_typ: ty, var_uid: uid, .. }) => {
        dump_reference(loc?, uid, ty)
        cint_gvar(loc, id, us)
      }
      None =>
        // Is [id] bound in current term or is an ltac var bound to constr
        if env.ids.contains(id) || ltacvars.ltac_vars.contains(id) {
          cint_gvar(loc, id, us)
        } else if id == ldots_var {
          // Is [id] the special variable for recursive notations?
          if ntnvars.is_empty() {
            cint_error_ldots_var(loc)
          } else {
            cint_gvar(loc, id, us)
          }
        } else if ltacvars.ltac_bound.contains(id) {
          // Is [id] bound to a free name in ltac (this is an ltac error
          // message)
          @lib.user_err(
            loc?,
            @lib.str("variable ") +
            @lib.str(id) +
            @lib.str(" should be bound to a term."),
          )
        } else {
          // Is [id] a goal or section variable
          if namedctx.env_named_map.get(id) is None {
            raise @library.NotFound
          }
          try {
            // [id] a section variable
            // Redundant: could be done in intern_qualid
            let ref_ = @kernel.GlobRef::VarRef(id)
            dump_secvar(loc?, id) // this raises Not_found when not a section variable
            // Someday we should stop relying on Dumglob raising exceptions
            @lib.DAst::make(GRef(ref_, us), loc?)
          } catch {
            e =>
              if @lib.CErrors::noncritical(e) {
                // [id] a goal variable
                cint_gvar(loc, id, us)
              } else {
                raise e
              }
          }
        }
    }
  }
}

// ---------------------------------------------------------------------------
// Locating reference, possibly via an abbreviation

///|
/// [locate_reference qid]: [None] if it is an abbreviation not bound to a
/// name; raises [NotFound] if not existing.
pub fn locate_reference(qid : @library.Qualid) -> @kernel.GlobRef? raise {
  global_of_extended_global(@library.Nametab::locate_extended(qid))
}

///|
/// [is_global id]
pub fn is_global(id : String) -> Bool raise {
  try {
    let _ = locate_reference(@library.qualid_of_ident(id))
    true
  } catch {
    @library.NotFound => false
    e => raise e
  }
}

///|
/// [dump_extended_global loc xref]
fn cint_dump_extended_global(
  loc : @lib.Loc?,
  xref : @library.ExtendedGlobalReference,
) -> Unit raise {
  match xref {
    TrueGlobal(ref_) => add_glob(loc?, ref_)
    Abbrev(sp) => add_glob_kn(loc?, sp)
  }
}

///|
/// [intern_extended_global_of_qualid qid]
fn cint_intern_extended_global_of_qualid(
  qid : @library.Qualid,
) -> @library.ExtendedGlobalReference raise {
  let r = @library.Nametab::locate_extended(qid)
  cint_dump_extended_global(qid.loc, r)
  r
}

///|
/// [intern_reference qid]: [None] if it's an abbreviation not bound to a
/// name, raises an error if not existing.
pub fn intern_reference(qid : @library.Qualid) -> @kernel.GlobRef? raise {
  let r = cint_intern_extended_global_of_qualid(qid) catch {
    @library.NotFound => @library.Nametab::error_global_not_found(qid)
    e => raise e
  }
  global_of_extended_global(r)
}

///|
/// [intern_sort_name ~local_univs]
fn cint_intern_sort_name(
  local_univs : CintLocalUnivs,
  s : SortNameExpr,
) -> @pretyping.GlobSortName raise {
  match s {
    CSProp => GSProp
    CProp => GProp
    CSet => GSet
    CRawType(u) => GRawUniv(u)
    CType(qid) => {
      let is_id = @library.qualid_is_ident(qid)
      let local_ = if !is_id {
        None
      } else {
        local_univs.bound.ubinders.get(@library.qualid_basename(qid))
      }
      match local_ {
        Some(u) => GUniv(u)
        None =>
          GUniv(@kernel.Level::make(@library.Nametab::locate_universe(qid))) catch {
            @library.NotFound =>
              if is_id && local_univs.unb_univs {
                GLocalUniv(
                  @lib.CAst::make(@library.qualid_basename(qid), loc?=qid.loc),
                )
              } else {
                @lib.user_err(
                  loc?=qid.loc,
                  @lib.str("Undeclared universe ") +
                  @library.pr_qualid(qid) +
                  @lib.str("."),
                )
              }
            e => raise e
          }
      }
    }
  }
}

///|
/// [intern_quality ~local_univs]
fn cint_intern_quality(
  local_univs : CintLocalUnivs,
  q : QualityExpr,
) -> @pretyping.GlobQuality raise {
  match q {
    CQAnon(loc) => GLocalQVar(@lib.CAst::make(@kernel.Name::Anonymous, loc?))
    CRawQuality(QVar(q)) => GRawQVar(q)
    // intern on raw quality only used for funind hacks
    CRawQuality(_) => abort("Constrintern.intern_quality: raw quality")
    CQConstant(q) => GQuality(QConstant(q))
    CQVar(qid) => {
      let is_id = @library.qualid_is_ident(qid)
      let local_ = if !is_id {
        None
      } else {
        local_univs.bound.qbinders.get(@library.qualid_basename(qid))
      }
      match local_ {
        Some(u) => GQuality(QVar(u))
        None =>
          GQuality(@library.quality.locate(qid)) catch {
            @library.NotFound =>
              if is_id && local_univs.unb_univs {
                GLocalQVar(
                  @lib.CAst::make(
                    @kernel.Name::Name(@library.qualid_basename(qid)),
                    loc?=qid.loc,
                  ),
                )
              } else {
                @lib.user_err(
                  loc?=qid.loc,
                  @lib.str("Undeclared quality ") +
                  @library.pr_qualid(qid) +
                  @lib.str("."),
                )
              }
            e => raise e
          }
      }
    }
  }
}

///|
/// [Glob_ops.map_glob_sort_gen] with a raising function.
fn[A, B] cint_map_glob_sort_gen(
  f : (A) -> B raise,
  s : @pretyping.GlobSortGen[A],
) -> @pretyping.GlobSortGen[B] raise {
  match s {
    UAnonymous(rigid~) => UAnonymous(rigid~)
    UNamed(x) => UNamed(f(x))
  }
}

///|
/// [intern_sort ~local_univs (q, l)]
fn cint_intern_sort(
  local_univs : CintLocalUnivs,
  s : SortExpr,
) -> @pretyping.GlobSort raise {
  let (q, l) = s
  let q = match q {
    Some(q) => Some(cint_intern_quality(local_univs, q))
    None => None
  }
  (
    q,
    cint_map_glob_sort_gen(
      (l : @list.List[(SortNameExpr, Int32)]) => {
        l.map(p => (cint_intern_sort_name(local_univs, p.0), p.1))
      },
      l,
    ),
  )
}

///|
/// [intern_instance ~local_univs]
fn cint_intern_instance(
  local_univs : CintLocalUnivs,
  i : InstanceExpr?,
) -> @pretyping.GlobInstance? raise {
  match i {
    None => None
    Some(i) => {
      let qs = i.univannot_qualities.map(q => {
        cint_intern_quality(local_univs, q)
      })
      let us = i.univannot_levels.map(l => {
        cint_map_glob_sort_gen(s => cint_intern_sort_name(local_univs, s), l)
      })
      Some({
        qualities: qs,
        extensible_qualities: i.univannot_extensible_qualities,
        univlevels: us,
        extensible_univlevels: i.univannot_extensible_levels,
      })
    }
  }
}

///|
/// [intern_name_alias c]: [None] if not a reference or an abbreviation not
/// bound to a name.
pub fn intern_name_alias(
  c : ConstrExpr,
) -> (@kernel.GlobRef, @pretyping.GlobInstance?)? raise {
  match c.v {
    CRef(qid, u) => {
      let r = Some(cint_intern_extended_global_of_qualid(qid)) catch {
        @library.NotFound => None
        e => raise e
      }
      match r {
        None => None
        Some(r) =>
          match global_of_extended_global(r) {
            None => None
            Some(r) =>
              Some((r, cint_intern_instance(cint_empty_local_univs(), u)))
          }
      }
    }
    _ => None
  }
}

///|
/// [intern_field_ref qid]
fn cint_intern_field_ref(
  qid : @library.Qualid,
) -> (@kernel.GlobRef, @pretyping.Structure) raise {
  let r = try {
    match
      global_of_extended_global(cint_intern_extended_global_of_qualid(qid)) {
      None => None
      Some(ConstRef(c) as x) =>
        match
          @pretyping.Structure::find_from_projection(@library.Global::env(), c) {
          Some(s) => Some((x, s))
          None => raise @library.NotFound
        }
      Some(_) => raise @library.NotFound
    }
  } catch {
    @library.NotFound =>
      @lib.Loc::raise_with_loc(
        InternalizationError(NotAProjection(qid)),
        loc?=qid.loc,
      )
    e => raise e
  }
  match r {
    None =>
      @lib.Loc::raise_with_loc(
        InternalizationError(NotAProjection(qid)),
        loc?=qid.loc,
      )
    Some(x) => x
  }
}

// ---------------------------------------------------------------------------
// Interpreting references

///|
/// [find_appl_head_data genv env (_, ntnvars) c]
fn cint_find_appl_head_data(
  genv : @kernel.Env,
  env : InternEnv,
  lvar : (LtacSign, CintNtnVars),
  c : @pretyping.GlobConstr,
) -> (
  @lib.CAst[@kernel.GlobRef]?,
  @list.List[ImplicitsList],
  @list.List[Subscopes],
) {
  let ntnvars = lvar.1
  let loc = c.loc
  match c.get() {
    GVar(id) if !ntnvars.contains(id) =>
      match env.impls.get(id) {
        Some({ var_impls: impls, var_scopes: argsc, .. }) =>
          (
            Some(@lib.CAst::make(@kernel.GlobRef::VarRef(id), loc?)),
            make_implicits_list(impls),
            argsc,
          )
        None => (None, @list.List([]), @list.List([]))
      }
    GRef(ref_, _) => {
      let impls = implicits_of_global(ref_)
      let scopes = find_arguments_scope(genv, ref_)
      (Some(@lib.CAst::make(ref_, loc?)), impls, scopes)
    }
    GApp(r, l) =>
      match r.get() {
        GRef(ref_, _) => {
          let n = l.length()
          let impls = implicits_of_global(ref_)
          let scopes = find_arguments_scope(genv, ref_)
          (
            Some(@lib.CAst::make(ref_, loc?)),
            if n == 0 {
              @list.List([])
            } else {
              impls.map(i => drop_first_implicits(n, i))
            },
            cint_skipn_at_best(n, scopes),
          )
        }
        _ => (None, @list.List([]), @list.List([]))
      }
    GProj((cst, _), l, _) => {
      let ref_ = @kernel.GlobRef::ConstRef(cst)
      let n = l.length() + 1
      let impls = implicits_of_global(ref_)
      let scopes = find_arguments_scope(genv, ref_)
      (
        Some(@lib.CAst::make(@kernel.GlobRef::ConstRef(cst), loc?)),
        impls.map(i => drop_first_implicits(n, i)),
        cint_skipn_at_best(n, scopes),
      )
    }
    _ => (None, @list.List([]), @list.List([]))
  }
}

///|
fn[T] cint_error_not_enough_arguments(loc : @lib.Loc?) -> T raise {
  @lib.user_err(loc?, @lib.str("Abbreviation is not applied enough."))
}

///|
/// [check_no_explicitation l]
fn cint_check_no_explicitation(
  l : @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
) -> Unit raise {
  let l = l.filter(p => p.1 is Some(_))
  match l {
    Empty => ()
    More((_, None), tail=_) => abort("Constrintern.check_no_explicitation")
    More((_, Some({ loc, .. })), tail=_) =>
      @lib.user_err(
        loc?,
        @lib.str("Unexpected explicitation of the argument of an abbreviation."),
      )
  }
}

///|
/// [Structure.projection_nparams], raising [NotFound] (OCaml's
/// [Not_found]) if [cst] is not a projection.
fn cint_projection_nparams(
  cst : @kernel.Constant,
) -> Int32 raise @library.NotFound {
  match @pretyping.Structure::projection_nparams(@library.Global::env(), cst) {
    Some(n) => n
    None => raise @library.NotFound
  }
}

///|
/// [find_projection_data c]
fn cint_find_projection_data(
  c : @pretyping.GlobConstr,
) -> (
  @kernel.Constant,
  @pretyping.GlobInstance?,
  @list.List[@pretyping.GlobConstr],
  Int32,
)? raise @library.NotFound {
  match c.get() {
    GApp(r, l) =>
      match r.get() {
        GRef(ConstRef(cst), us) =>
          Some((cst, us, l, cint_projection_nparams(cst)))
        _ => None
      }
    GRef(ConstRef(cst), us) =>
      Some((cst, us, @list.List([]), cint_projection_nparams(cst)))
    _ => None
  }
}

///|
/// [glob_sort_of_level level gu]
fn cint_glob_sort_of_level(
  level : @pretyping.GlobLevel?,
  gu : @pretyping.GlobSortGen[@list.List[(@pretyping.GlobSortName, Int32)]],
) -> @pretyping.GlobSortGen[@list.List[(@pretyping.GlobSortName, Int32)]] {
  match level {
    None => gu
    Some(UAnonymous(rigid~)) => UAnonymous(rigid~)
    Some(UNamed(id)) => UNamed(@list.List([(id, 0)]))
  }
}

///|
/// [intern_qualid ?no_secvar qid intern env ntnvars us args]: is it a
/// global reference or a syntactic definition? Raises [NotFound] if [qid]
/// is not bound.
fn cint_intern_qualid(
  no_secvar~ : Bool = false,
  qid : @library.Qualid,
  intern : CintIntern,
  env : InternEnv,
  ntnvars : CintNtnVars,
  us : @pretyping.GlobInstance?,
  args : @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
) -> (
  @pretyping.GlobConstr,
  @kernel.GlobRef?,
  @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
) raise {
  let loc = qid.loc
  match cint_intern_extended_global_of_qualid(qid) {
    // Rule out section vars since these should have been found by
    // intern_var
    TrueGlobal(VarRef(_)) if no_secvar => raise @library.NotFound
    TrueGlobal(ref_) =>
      (@lib.DAst::make(GRef(ref_, us), loc?), Some(ref_), args)
    Abbrev(sp) => {
      let (ids, c) = Abbreviation::find_interp(sp)
      let nids = ids.length()
      if args.length() < nids {
        cint_error_not_enough_arguments(loc)
      }
      let (args1, args2) = cint_chop(nids, args).unwrap()
      cint_check_no_explicitation(args1)
      let subst = cint_split_by_type(
        ids,
        args1.map(a => NotationArgType::NtnTypeArg(NtnTypeArgConstr(a.0))),
      )
      let infos = (@sorted_map.SortedMap::empty(), env)
      let c = cint_instantiate_notation_constr(
        loc,
        intern,
        cint_intern_pat_of(intern),
        ntnvars,
        subst,
        infos,
        c,
      )
      let loc = c.loc
      let err = () => {
        @lib.user_err(
          loc?,
          @lib.str("Cannot apply a universe instance to notation ") +
          @library.pr_qualid(qid) +
          @lib.str(
            " : after expansion, it does not refer to a universe-instantiable term",
          ),
        )
      }
      let c = match (us, c.get()) {
        (None, _) => c
        (Some(_), GRef(ref_, None)) => @lib.DAst::make(GRef(ref_, us), loc?)
        (Some(_), GApp(r, arg)) => {
          let loc2 = r.loc
          match r.get() {
            GRef(ref_, None) =>
              @lib.DAst::make(
                GApp(@lib.DAst::make(GRef(ref_, us), loc?=loc2), arg),
                loc?,
              )
            _ => err()
          }
        }
        (Some({ extensible_univlevels: true, .. }), GSort(_)) =>
          @lib.user_err(
            loc?,
            @lib.str(
              "Extensible flag '+' in universe instances is not supported for sort abbreviations",
            ),
          )
        (Some({ qualities: qs, univlevels: us, .. }), GSort((gq, gu))) => {
          let q = match qs {
            Empty => None
            More(q, tail=Empty) => Some(q)
            _ =>
              @lib.user_err(
                loc?,
                @lib.str("Wrong sort instance length, should be <= 1"),
              )
          }
          let u = match us {
            Empty => None
            More(u, tail=Empty) => Some(u)
            _ =>
              @lib.user_err(
                loc?,
                @lib.str("Wrong universe instance length, should be <= 1"),
              )
          }
          let gs_has_fixed_level = match gu {
            UAnonymous(_) => false
            UNamed(_) => true
          }
          let gs_has_fixed_sort = match gq {
            Some(GLocalQVar(na)) => !(na.v is Anonymous)
            _ => true
          }
          if gs_has_fixed_sort && q is Some(_) {
            // TODO: add old_level and new_sort to the error message
            @lib.user_err(
              loc?,
              @lib.str("Cannot change sort quality of abbreviation ") +
              @library.pr_qualid(qid),
            )
          }
          if u is Some(_) && gs_has_fixed_level {
            // TODO: add old_level and new_sort to the error message
            @lib.user_err(
              loc?,
              @lib.str("Cannot change universe level of abbreviation ") +
              @library.pr_qualid(qid),
            )
          }
          @lib.DAst::make(GSort((q, cint_glob_sort_of_level(u, gu))), loc?)
        }
        (Some(_), _) => err()
      }
      (c, None, args2)
    }
  }
}

///|
/// [intern_qualid_for_pattern test_global intern_not qid pats]: raises
/// [NotFound] when [qid] is not a reference or an abbreviation for a
/// pattern.
fn cint_intern_qualid_for_pattern(
  test_global : (@kernel.GlobRef) -> Unit raise,
  intern_not : (CintNtnSubst, NotationConstr) -> CintRawPat raise,
  qid : @library.Qualid,
  pats : @list.List[CasesPatternExpr],
) -> (
  @kernel.GlobRef,
  Bool,
  @list.List[CintRawPat]?,
  @list.List[CasesPatternExpr],
) raise {
  match @library.Nametab::locate_extended_nowarn(qid) {
    TrueGlobal(g) as xref => {
      test_global(g)
      match @library.Nametab::is_warned_xref(xref) {
        Some(warn) =>
          @library.Nametab::warn_user_warn_xref(
            loc?=qid.loc,
            warn,
            TrueGlobal(g),
          )
        None => ()
      }
      cint_dump_extended_global(qid.loc, TrueGlobal(g))
      (g, false, Some(@list.List([])), pats)
    }
    Abbrev(kn) as xref => {
      let drop_vars = (vars : @list.List[(String, NotationVarType)]) => {
        let nvars = vars.length()
        if pats.length() < nvars {
          cint_error_not_enough_arguments(qid.loc)
        }
        cint_skipn(nvars, pats).unwrap()
      }
      let filter = (va : Interpretation) => {
        let (vars, a) = va
        match a {
          NRef(g, _) => {
            // Convention: do not deactivate implicit arguments and scopes
            // for further arguments
            test_global(g)
            Some((g, Some(@list.List([])), drop_vars(vars)))
          }
          // special case: abbreviation for @Cstr deactivates implicit
          // arguments
          NApp(NRef(g, _), Empty) => {
            test_global(g)
            Some((g, None, drop_vars(vars)))
          }
          NApp(NRef(g, _), args) => {
            // Convention: do not deactivate implicit arguments and scopes
            // for further arguments
            test_global(g)
            let nvars = vars.length()
            if pats.length() < nvars {
              cint_error_not_enough_arguments(qid.loc)
            }
            let (pats1, pats2) = cint_chop(nvars, pats).unwrap()
            let subst = cint_split_by_type(
              vars,
              pats1.map(c => {
                NotationArgType::NtnTypeArg(NtnTypeArgPattern((c, Explicit)))
              }),
            )
            let args = args.map(a => intern_not(subst, a))
            Some((g, Some(args), pats2))
          }
          _ => None
        }
      }
      match Abbreviation::find_opt(kn) {
        None => raise @library.NotFound
        Some(abbrev) =>
          match filter(Abbreviation::interp(abbrev)) {
            Some((g, pats1, pats2)) => {
              match @library.Nametab::is_warned_xref(xref) {
                Some(warn) =>
                  @library.Nametab::warn_user_warn_xref(
                    loc?=qid.loc,
                    warn,
                    Abbrev(kn),
                  )
                None => ()
              }
              cint_dump_extended_global(qid.loc, Abbrev(kn))
              (g, true, pats1, pats2)
            }
            None => raise @library.NotFound
          }
      }
    }
  }
}

///|
let cint_warn_nonprimitive_projection : @lib.WarnMsg[@library.Qualid] = @lib.CWarnings::create(
  name="nonprimitive-projection-syntax",
  category=@lib.CoreCategories::syntax(),
  default=Disabled,
  f => {
    @library.pr_qualid(f) +
    @lib.str(" used as a primitive projection but is not one.")
  },
)

///|
fn[T] cint_error_nonprojection_syntax(
  loc : @lib.Loc?,
  qid : @library.Qualid,
) -> T raise {
  @lib.user_err(
    loc?,
    @library.pr_qualid(qid) + @lib.str(" is not a projection."),
  )
}

///|
/// [check_applied_projection isproj realref qid]
fn cint_check_applied_projection(
  isproj : Bool,
  realref : @kernel.GlobRef?,
  qid : @library.Qualid,
) -> Unit raise {
  if isproj {
    let is_prim = match realref {
      None | Some(IndRef(_) | ConstructRef(_) | VarRef(_)) => false
      Some(ConstRef(c)) =>
        if @pretyping.PrimitiveProjections::mem(c) {
          true
        } else if @pretyping.Structure::is_projection(c) {
          false
        } else {
          cint_error_nonprojection_syntax(qid.loc, qid)
        }
      // TODO check projargs, note we will need implicit argument info
    }
    if !is_prim {
      cint_warn_nonprimitive_projection.warn(qid, loc?=qid.loc)
    }
  }
}

///|
/// [intern_applied_reference ~isproj intern env namedctx lvar us args qid]
fn cint_intern_applied_reference(
  isproj~ : Bool,
  intern : CintIntern,
  env : InternEnv,
  namedctx : @kernel.NamedContextVal,
  lvar : (LtacSign, CintNtnVars),
  us : InstanceExpr?,
  args : @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
  qid : @library.Qualid,
) -> (
  @pretyping.GlobConstr,
  @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
) raise {
  let ntnvars = lvar.1
  let loc = qid.loc
  let us = cint_intern_instance(env.local_univs, us)
  if @library.qualid_is_ident(qid) {
    try {
      let res = cint_intern_var(
        env,
        lvar,
        namedctx,
        loc,
        @library.qualid_basename(qid),
        us,
      )
      cint_check_applied_projection(isproj, None, qid)
      (res, args)
    } catch {
      @library.NotFound =>
        try {
          let (res, realref, args2) = cint_intern_qualid(
            no_secvar=true,
            qid,
            intern,
            env,
            ntnvars,
            us,
            args,
          )
          cint_check_applied_projection(isproj, realref, qid)
          (res, args2)
        } catch {
          @library.NotFound =>
            // Extra allowance for non globalizing functions
            if env.strict_check.unwrap_or(true) || args.any(p => p.1 is Some(_)) {
              @library.Nametab::error_global_not_found(qid)
            } else {
              // check_applied_projection ??
              (cint_gvar(loc, @library.qualid_basename(qid), us), args)
            }
          e => raise e
        }
      e => raise e
    }
  } else {
    try {
      let (res, realref, args2) = cint_intern_qualid(
        qid, intern, env, ntnvars, us, args,
      )
      cint_check_applied_projection(isproj, realref, qid)
      (res, args2)
    } catch {
      @library.NotFound => @library.Nametab::error_global_not_found(qid)
      e => raise e
    }
  }
}

///|
/// [interp_reference vars r]: expands abbreviations; raises an error if
/// not existing.
pub fn interp_reference(
  vars : LtacSign,
  r : @library.Qualid,
) -> @pretyping.GlobConstr raise {
  let (r, _) = cint_intern_applied_reference(
    isproj=false,
    (_, _) => cint_error_not_enough_arguments(None),
    {
      ids: @sorted_set.SortedSet::empty(),
      strict_check: Some(true),
      pattern_mode: false,
      local_univs: cint_empty_local_univs(), // <- doesn't matter here
      scopes: @list.List([]),
      impls: empty_internalization_env,
      binder_block_names: None,
      ntn_binding_ids: @sorted_set.SortedSet::empty(),
      only_in_constr: false,
    },
    @kernel.empty_named_context_val,
    (vars, @sorted_map.SortedMap::empty()),
    None,
    @list.List([]),
    r,
  )
  r
}
