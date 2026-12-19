// Port of interp/notation_ops.ml (part 3): pattern-matching a [glob_constr]
// (or a [cases_pattern]) against a [notation_constr].
//
// Deviations: see notation_ops.mbt. In addition:
// * [match_flags] is the private struct [NopsMatchFlags]; the
//   [PrintingFlags.Extern.FactorizeEqns.t] flags are
//   [@pretyping.FactorizeEqnsFlags].
// * The mutually recursive [match_], [match_in], [match_hd],
//   [match_binders], [match_extended_binders], [match_equations],
//   [match_disjunctive_equations] are top-level [nops_match_*] functions.
// * The matching functions raise any error ([raise]): [NoMatch] is caught
//   exactly where OCaml catches [No_match]; other errors (e.g.
//   [UnsoundRenaming] escaping from [unify_pat] / [unify_id], as in OCaml)
//   propagate.

///|
/// [exception No_match]: raised when a term does not match a notation.
pub(all) suberror NoMatch

///|
/// [Failure _] escaping from [List.chop] / [List.sep_first].
priv suberror NopsFailure {
  NopsFailure(String)
}

///|
/// [Failure "Not equal"] of [fold_cases_pattern_eq].
priv suberror NopsNotEqual

///|
/// [OnlyTrailingLetIns]
priv suberror NopsOnlyTrailingLetIns

///|
/// ['a with_vars]: when a term matching a rule is found, informs about the
/// set of actual binder names of this term and the pairs (x,y) of
/// (notation-unbound) binder name [x] of the pattern and corresponding
/// binder name [y] in the term.
pub type WithVars[A] = (
  @sorted_set.SortedSet[String],
  @list.List[(@kernel.Name, String)],
  A,
)

///|
/// An instance of a notation variable in a term.
pub type GlobConstrNotationArg = NotationArgType[
  WithVars[@pretyping.GlobConstr],
  WithVars[@list.List[@pretyping.CasesPattern]],
  WithVars[@list.List[@pretyping.ExtendedGlobLocalBinder]],
]

///|
/// ['a glob_constr_notation_substitution]: instances of notation
/// variables, with their type as interpreted in a term; also, when a
/// variable is used both as term and binder, it is represented as a
/// pattern.
pub type GlobConstrNotationSubstitution = @sorted_map.SortedMap[
  String,
  GlobConstrNotationArg,
]

///|
/// ['a glob_cases_pattern_notation_substitution]: instances of notation
/// variables, with their type as interpreted in a pattern.
pub type GlobCasesPatternNotationSubstitution = @sorted_map.SortedMap[
  String,
  NotationArgType[@pretyping.GlobConstr, @pretyping.CasesPattern, Unit],
]

///|
priv struct NopsMatchFlags {
  print_parentheses : Bool
  factorize_eqns : @pretyping.FactorizeEqnsFlags
}

///|
fn[A] nops_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise NopsFailure {
  if n < 0 || n > l.length() {
    raise NopsFailure("List.chop")
  }
  (l.take(n), l.drop(n))
}

///|
/// [List.fold_left2]: [Invalid_argument "List.fold_left2"] on lists of
/// different lengths.
fn[A, B, C] nops_fold_left2(
  f : (A, B, C) -> A raise,
  acc : A,
  l1 : @list.List[B],
  l2 : @list.List[C],
) -> A raise {
  match (l1, l2) {
    (Empty, Empty) => acc
    (More(a, tail=r1), More(b, tail=r2)) =>
      nops_fold_left2(f, f(acc, a, b), r1, r2)
    _ => raise @clib.InvalidArgument("List.fold_left2")
  }
}

///|
/// [List.fold_left2_set e f x l1 l2] with [e = No_match].
fn[A, B, C] nops_fold_left2_set(
  f : (A, B, C, @list.List[B], @list.List[C]) -> A raise,
  x : A,
  l1 : @list.List[B],
  l2 : @list.List[C],
) -> A raise {
  match l1 {
    More(a1, tail=l1r) => {
      fn find(seen : @list.List[C], l2 : @list.List[C]) -> A raise {
        match l2 {
          Empty => raise NoMatch
          More(a2, tail=l2r) =>
            try {
              let x2 = f(x, a1, a2, l1r, l2r)
              nops_fold_left2_set(f, x2, l1r, seen.rev().concat(l2r))
            } catch {
              NoMatch => find(seen.prepend(a2), l2r)
              e => raise e
            }
        }
      }

      find(@list.List([]), l2)
    }
    Empty => if l2.is_empty() { x } else { raise NoMatch }
  }
}

///|
fn nops_abstract_return_type_context_glob_constr(
  tml : @list.List[@pretyping.TomatchTuple],
  rtn : @pretyping.GlobConstr?,
) -> @pretyping.GlobConstr? {
  match rtn {
    None => None
    Some(rtn) => {
      let nal = tml.flat_map(t => {
        let (_, (na, t)) = t
        match t {
          Some({ v: (_, nal), .. }) => nal.concat(@list.List([na]))
          None => @list.List([na])
        }
      })
      Some(
        nal
        .rev()
        .fold(init=rtn, (c, na) => {
          @lib.DAst::make(
            @pretyping.GLambda(
              na,
              None,
              Explicit,
              @lib.DAst::make(@pretyping.GHole(GInternalHole)),
              c,
            ),
          )
        }),
      )
    }
  }
}

///|
fn nops_abstract_return_type_context_notation_constr(
  tml : @list.List[
    (
      NotationConstr,
      (@kernel.Name, (@kernel.Inductive, @list.List[@kernel.Name])?),
    ),
  ],
  rtn : NotationConstr?,
) -> NotationConstr? {
  match rtn {
    None => None
    Some(rtn) => {
      let nal = tml.flat_map(t => {
        let (_, (na, t)) = t
        match t {
          Some((_, nal)) => nal.concat(@list.List([na]))
          None => @list.List([na])
        }
      })
      Some(nal.rev().fold(init=rtn, (c, na) => NLambda(na, None, c)))
    }
  }
}

///|
fn nops_push_pattern_binders(
  vars : @sorted_set.SortedSet[String],
  pat : @pretyping.CasesPattern,
) -> @sorted_set.SortedSet[String] {
  match pat.get() {
    PatVar(na) => @engine.add_vname(vars, na)
    PatCstr(_, pl, na) =>
      pl.fold(init=@engine.add_vname(vars, na), nops_push_pattern_binders)
  }
}

///|
fn nops_push_context_binders(
  vars : @sorted_set.SortedSet[String],
  bl : @list.List[@pretyping.ExtendedGlobLocalBinder],
) -> @sorted_set.SortedSet[String] {
  match bl {
    Empty => vars
    More(b, tail=bl) => {
      let vars = match b.get() {
        GLocalAssum(na, _, _, _) => @engine.add_vname(vars, na)
        GLocalPattern((_, ids), _, _, _) =>
          ids.rev().fold(init=vars, (s, id) => s.insert(id))
        GLocalDef(na, _, _, _) => @engine.add_vname(vars, na)
      }
      nops_push_context_binders(vars, bl)
    }
  }
}

///|
fn nops_is_term_meta(t : NotationVarType) -> Bool {
  t is NtnTypeVar(_, NtnTypeVarConstr(_))
}

///|
fn nops_is_pattern_meta(
  strict~ : Bool,
  binder~ : Bool,
  isvar~ : Bool,
  t : NotationVarType,
) -> Bool {
  match t {
    NtnTypeVar(
      _,
      NtnTypeVarPattern(NtnBinderParsedAsConstr(AsAnyPattern | AsStrictPattern)),
    ) => true
    NtnTypeVar(
      _,
      NtnTypeVarPattern(NtnBinderParsedAsSomeBinderKind(AsStrictPattern)),
    ) => strict
    NtnTypeVar(_, NtnTypeVarPattern(NtnBinderParsedAsBinder)) => binder
    NtnTypeVar(
      _,
      NtnTypeVarPattern(NtnBinderParsedAsSomeBinderKind(AsAnyPattern)),
    ) => true
    NtnTypeVar(
      _,
      NtnTypeVarPattern(NtnBinderParsedAsSomeBinderKind(AsIdent | AsName)),
    ) => isvar
    NtnTypeVar(_, NtnTypeVarPattern(NtnBinderParsedAsConstr(AsIdent | AsName))) =>
      isvar
    NtnTypeVar(_, NtnTypeVarConstr(_) | NtnTypeVarBinders(_))
    | NtnTypeVarList(_)
    | NtnTypeVarTuple(_) => false
  }
}

///|
fn nops_is_binders_meta(t : NotationVarType) -> Bool {
  t is NtnTypeVar(_, NtnTypeVarBinders(_))
}

///|
fn nops_is_binders_meta_var(
  id : String,
  metas : @list.List[(String, NotationVarType)],
) -> Bool {
  match metas.lookup(id) {
    Some(t) => nops_is_binders_meta(t)
    None => false
  }
}

///|
fn nops_alpha_rename(
  renaming : @list.List[(String, String)],
  v : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise NoMatch {
  if renaming.is_empty() {
    // shortcut:
    v
  } else {
    @pretyping.rename_glob_vars(renaming, v) catch {
      UnsoundRenaming => raise NoMatch
    }
  }
}

///|
fn nops_static_binder_escape(
  staticbinders : @list.List[(@kernel.Name, String)],
  v : @pretyping.GlobConstr,
) -> Bool {
  staticbinders.any(p => {
    match p {
      (Name(id), _) => @pretyping.occur_glob_constr(id, v)
      (Anonymous, _) => false
    }
  })
}

///|
/// [add_term_env]: check that no capture of binding variables occurs (see
/// the OCaml comments on [staticbinders] and [renaming]).
fn nops_add_term_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  v : @pretyping.GlobConstr,
) -> GlobConstrNotationSubstitution raise NoMatch {
  if vr != ldots_var && nops_static_binder_escape(alp.staticbinders, v) {
    raise NoMatch
  }
  let v = nops_alpha_rename(alp.renaming, v)
  // TODO: handle the case of multiple occs in different scopes
  sigma.insert(
    vr,
    NtnTypeArg(NtnTypeArgConstr((alp.actualvars, alp.staticbinders, v))),
  )
}

///|
fn nops_add_termlist_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  vl : @list.List[@pretyping.GlobConstr],
) -> GlobConstrNotationSubstitution raise NoMatch {
  if vl.any(v => nops_static_binder_escape(alp.staticbinders, v)) {
    raise NoMatch
  }
  let vl = vl.map(v => nops_alpha_rename(alp.renaming, v))
  let vl = vl.map(c => {
    GlobConstrNotationArg::NtnTypeArg(
      NtnTypeArgConstr((alp.actualvars, alp.staticbinders, c)),
    )
  })
  sigma.insert(vr, NtnTypeArgList(vl))
}

///|
fn nops_add_pattern_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  v : @list.List[@pretyping.CasesPattern],
) -> GlobConstrNotationSubstitution {
  // TODO: handle the case of multiple occs in different scopes
  sigma.insert(
    vr,
    NtnTypeArg(NtnTypeArgPattern((alp.actualvars, alp.staticbinders, v))),
  )
}

///|
fn nops_add_binders_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  bl : @list.List[@pretyping.ExtendedGlobLocalBinder],
) -> GlobConstrNotationSubstitution {
  sigma.insert(
    vr,
    NtnTypeArg(NtnTypeArgBinders((alp.actualvars, alp.staticbinders, bl))),
  )
}

///|
fn nops_map_cases_pattern_name_left(
  f : (@kernel.Name) -> @kernel.Name raise,
  p : @pretyping.CasesPattern,
) -> @pretyping.CasesPattern raise {
  let r : @pretyping.CasesPatternR = match p.get() {
    PatVar(na) => PatVar(f(na))
    PatCstr(c, l, na) => {
      let l2 = l.map(p => nops_map_cases_pattern_name_left(f, p))
      PatCstr(c, l2, f(na))
    }
  }
  @lib.DAst::make(r, loc?=p.loc)
}

///|
fn nops_fold_cases_pattern_eq(
  f : (NopsAlpha, @kernel.Name, @kernel.Name) -> (NopsAlpha, @kernel.Name),
  x : NopsAlpha,
  p : @pretyping.CasesPattern,
  p2 : @pretyping.CasesPattern,
) -> (NopsAlpha, @pretyping.CasesPattern) raise NopsNotEqual {
  let loc = p.loc
  match (p.get(), p2.get()) {
    (PatVar(na), PatVar(na2)) => {
      let (x, na) = f(x, na, na2)
      (x, @lib.DAst::make(@pretyping.PatVar(na), loc?))
    }
    (PatCstr(c, l, na), PatCstr(c2, l2, na2)) if c == c2 => {
      let (x, l) = nops_fold_cases_pattern_list_eq(f, x, l, l2)
      let (x, na) = f(x, na, na2)
      (x, @lib.DAst::make(@pretyping.PatCstr(c, l, na), loc?))
    }
    _ => raise NopsNotEqual
  }
}

///|
fn nops_fold_cases_pattern_list_eq(
  f : (NopsAlpha, @kernel.Name, @kernel.Name) -> (NopsAlpha, @kernel.Name),
  x : NopsAlpha,
  pl : @list.List[@pretyping.CasesPattern],
  pl2 : @list.List[@pretyping.CasesPattern],
) -> (NopsAlpha, @list.List[@pretyping.CasesPattern]) raise NopsNotEqual {
  match (pl, pl2) {
    (Empty, Empty) => (x, @list.List([]))
    (More(p, tail=pl), More(p2, tail=pl2)) => {
      let (x, p) = nops_fold_cases_pattern_eq(f, x, p, p2)
      let (x, pl) = nops_fold_cases_pattern_list_eq(f, x, pl, pl2)
      (x, pl.prepend(p))
    }
    _ => abort("Assert_failure: Notation_ops.fold_cases_pattern_list_eq")
  }
}

///|
/// [cases_pattern_eq] (local to notation_ops.ml)
fn nops_cases_pattern_eq(
  p1 : @pretyping.CasesPattern,
  p2 : @pretyping.CasesPattern,
) -> Bool {
  match (p1.get(), p2.get()) {
    (PatVar(na1), PatVar(na2)) => na1 == na2
    (PatCstr(c1, pl1, na1), PatCstr(c2, pl2, na2)) =>
      c1 == c2 && nops_for_all2eq(nops_cases_pattern_eq, pl1, pl2) && na1 == na2
    _ => false
  }
}

///|
fn nops_pat_binder_of_term(
  t : @pretyping.GlobConstr,
) -> @pretyping.CasesPattern raise {
  let r : @pretyping.CasesPatternR = match t.get() {
    GVar(id) => PatVar(Name(id))
    GApp(t, l) =>
      match t.get() {
        GRef(ConstructRef(cstr), _) => {
          let nparams = @pretyping.inductive_nparams(
            @library.Global::env(),
            cstr.ind,
          )
          let (_, l) = nops_chop(nparams, l)
          PatCstr(cstr, l.map(nops_pat_binder_of_term), Anonymous)
        }
        _ => raise NoMatch
      }
    _ => raise NoMatch
  }
  @lib.DAst::make(r, loc?=t.loc)
}

///|
fn nops_unify_name_upto(
  alp : NopsAlpha,
  na : @kernel.Name,
  na2 : @kernel.Name,
) -> (NopsAlpha, @kernel.Name) {
  match (na, na2) {
    (Anonymous, na2) =>
      ({ ..alp, actualvars: @engine.add_vname(alp.actualvars, na2), }, na2)
    (na, Anonymous) =>
      ({ ..alp, actualvars: @engine.add_vname(alp.actualvars, na), }, na)
    (Name(id), Name(id2)) => {
      let vars = @engine.add_vname(alp.actualvars, na2)
      if id == id2 {
        ({ ..alp, actualvars: vars, }, na2)
      } else {
        (
          {
            actualvars: vars,
            staticbinders: alp.staticbinders,
            renaming: alp.renaming.prepend((id, id2)),
          },
          na2,
        )
      }
    }
  }
}

///|
fn nops_unify_pat_upto(
  alp : NopsAlpha,
  p : @pretyping.CasesPattern,
  p2 : @pretyping.CasesPattern,
) -> (NopsAlpha, @pretyping.CasesPattern) raise NoMatch {
  nops_fold_cases_pattern_eq(nops_unify_name_upto, alp, p, p2) catch {
    NopsNotEqual => raise NoMatch
  }
}

///|
fn nops_unify_term(
  renaming : @list.List[(String, String)],
  v : @pretyping.GlobConstr,
  v2 : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise NoMatch {
  match (v.get(), v2.get()) {
    (GHole(_), _) => v2
    (_, GHole(_)) => v
    _ => {
      let v = nops_alpha_rename(renaming, v)
      if @pretyping.glob_constr_eq(v, v2) {
        v
      } else {
        raise NoMatch
      }
    }
  }
}

///|
fn nops_unify_opt_term(
  alp : @list.List[(String, String)],
  v : @pretyping.GlobConstr?,
  v2 : @pretyping.GlobConstr?,
) -> @pretyping.GlobConstr? raise NoMatch {
  match (v, v2) {
    (Some(t), Some(t2)) => Some(nops_unify_term(alp, t, t2))
    (Some(_) as x, None) | (None, Some(_) as x) => x
    (None, None) => None
  }
}

///|
fn nops_unify_binding_kind(
  bk : @pretyping.BindingKind,
  bk2 : @pretyping.BindingKind,
) -> @pretyping.BindingKind raise NoMatch {
  if bk == bk2 {
    bk2
  } else {
    raise NoMatch
  }
}

///|
fn nops_unify_relevance_info(
  r : @pretyping.RelevanceInfo,
  r2 : @pretyping.RelevanceInfo,
) -> @pretyping.RelevanceInfo raise NoMatch {
  if @pretyping.relevance_info_eq(r, r2) {
    r
  } else {
    raise NoMatch
  }
}

///|
fn nops_unify_binder_upto(
  alp : NopsAlpha,
  b : @pretyping.ExtendedGlobLocalBinder,
  b2 : @pretyping.ExtendedGlobLocalBinder,
) -> (NopsAlpha, @pretyping.ExtendedGlobLocalBinder) raise {
  let loc = b.loc
  match (b.get(), b2.get()) {
    (GLocalAssum(na, r, bk, t), GLocalAssum(na2, r2, bk2, t2)) => {
      let (alp2, na) = nops_unify_name_upto(alp, na, na2)
      (
        alp2,
        @lib.DAst::make(
          @pretyping.GLocalAssum(
            na,
            nops_unify_relevance_info(r, r2),
            nops_unify_binding_kind(bk, bk2),
            nops_unify_term(alp.renaming, t, t2),
          ),
          loc?,
        ),
      )
    }
    (GLocalDef(na, r, c, t), GLocalDef(na2, r2, c2, t2)) => {
      let (alp2, na) = nops_unify_name_upto(alp, na, na2)
      (
        alp2,
        @lib.DAst::make(
          @pretyping.GLocalDef(
            na,
            nops_unify_relevance_info(r, r2),
            nops_unify_term(alp.renaming, c, c2),
            nops_unify_opt_term(alp.renaming, t, t2),
          ),
          loc?,
        ),
      )
    }
    (
      GLocalPattern((disjpat, ids), id, bk, t),
      GLocalPattern((disjpat2, _), _, bk2, t2),
    ) if disjpat.length() == disjpat2.length() => {
      let (alp2, p) = nops_fold_left2_map(
        (a, p, p2) => nops_unify_pat_upto(a, p, p2),
        alp,
        disjpat,
        disjpat2,
      )
      (
        alp2,
        @lib.DAst::make(
          @pretyping.GLocalPattern(
            (p, ids),
            id,
            nops_unify_binding_kind(bk, bk2),
            nops_unify_term(alp.renaming, t, t2),
          ),
          loc?,
        ),
      )
    }
    _ => raise NoMatch
  }
}

///|
/// [List.fold_left2_map]: [Invalid_argument "List.fold_left2"] on lists
/// of different lengths.
fn[E, A, B, C] nops_fold_left2_map(
  f : (E, A, B) -> (E, C) raise,
  e : E,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> (E, @list.List[C]) raise {
  let acc = []
  let mut e = e
  let mut l1 = l1
  let mut l2 = l2
  while true {
    match (l1, l2) {
      (Empty, Empty) => break
      (More(a, tail=r1), More(b, tail=r2)) => {
        let (e2, c) = f(e, a, b)
        e = e2
        acc.push(c)
        l1 = r1
        l2 = r2
      }
      _ => raise @clib.InvalidArgument("List.fold_left2")
    }
  }
  (e, @list.List(acc))
}

///|
fn nops_unify_terms(
  alp : @list.List[(String, String)],
  vl : @list.List[@pretyping.GlobConstr],
  vl2 : @list.List[@pretyping.GlobConstr],
) -> @list.List[@pretyping.GlobConstr] raise NoMatch {
  match (vl, vl2) {
    (Empty, Empty) => @list.List([])
    (More(v, tail=vl), More(v2, tail=vl2)) => {
      let t = nops_unify_term(alp, v, v2)
      nops_unify_terms(alp, vl, vl2).prepend(t)
    }
    _ => raise NoMatch
  }
}

///|
fn nops_unify_binders_upto(
  alp : NopsAlpha,
  bl : @list.List[@pretyping.ExtendedGlobLocalBinder],
  bl2 : @list.List[@pretyping.ExtendedGlobLocalBinder],
) -> (NopsAlpha, @list.List[@pretyping.ExtendedGlobLocalBinder]) raise {
  match (bl, bl2) {
    (Empty, Empty) => (alp, @list.List([]))
    (More(b, tail=bl), More(b2, tail=bl2)) => {
      let (alp, b) = nops_unify_binder_upto(alp, b, b2)
      let (alp, bl) = nops_unify_binders_upto(alp, bl, bl2)
      (alp, bl.prepend(b))
    }
    _ => raise NoMatch
  }
}

///|
fn nops_unify_id(
  renaming : @list.List[(String, String)],
  id : String,
  na2 : @kernel.Name,
) -> @kernel.Name raise {
  let id = @pretyping.rename_var(renaming, id)
  match na2 {
    Anonymous => Name(id)
    Name(id2) => if id == id2 { na2 } else { raise NoMatch }
  }
}

///|
fn nops_unify_pat(
  renaming : @list.List[(String, String)],
  p : @pretyping.CasesPattern,
  p2 : @pretyping.CasesPattern,
) -> @pretyping.CasesPattern raise {
  let ren : (@kernel.Name) -> @kernel.Name raise = na => {
    match na {
      Name(id) => @kernel.Name::Name(@pretyping.rename_var(renaming, id))
      Anonymous => na
    }
  }
  if nops_cases_pattern_eq(nops_map_cases_pattern_name_left(ren, p), p2) {
    p2
  } else {
    raise NoMatch
  }
}

///|
fn nops_unify_term_binder(
  renaming : @list.List[(String, String)],
  c : @pretyping.GlobConstr,
  b2 : @pretyping.ExtendedGlobLocalBinder,
) -> @pretyping.ExtendedGlobLocalBinder raise {
  let r : @pretyping.ExtendedGlobLocalBinderR = match (c.get(), b2.get()) {
    (GVar(id), GLocalAssum(na2, r2, bk2, t2)) =>
      GLocalAssum(nops_unify_id(renaming, id, na2), r2, bk2, t2)
    (_, GLocalPattern((More(p2, tail=Empty), ids), id, bk2, t2)) => {
      let p = nops_pat_binder_of_term(c)
      GLocalPattern(
        (@list.List([nops_unify_pat(renaming, p, p2)]), ids),
        id,
        bk2,
        t2,
      )
    }
    _ => raise NoMatch
  }
  @lib.DAst::make(r, loc?=b2.loc)
}

///|
fn nops_unify_terms_binders(
  renaming : @list.List[(String, String)],
  cl : @list.List[@pretyping.GlobConstr],
  bl2 : @list.List[@pretyping.ExtendedGlobLocalBinder],
) -> @list.List[@pretyping.ExtendedGlobLocalBinder] raise {
  match (cl, bl2) {
    (Empty, Empty) => @list.List([])
    (More(c, tail=cl2), More(b2, tail=bl2r)) =>
      match b2.get() {
        GLocalDef(_, _, _, _) =>
          nops_unify_terms_binders(renaming, cl, bl2r).prepend(b2)
        _ => {
          let b = nops_unify_term_binder(renaming, c, b2)
          nops_unify_terms_binders(renaming, cl2, bl2r).prepend(b)
        }
      }
    _ => raise NoMatch
  }
}

///|
/// [get_term (Id.Map.find var sigma)], [None] for [Not_found].
fn nops_find_term(
  sigma : GlobConstrNotationSubstitution,
  vr : String,
) -> WithVars[@pretyping.GlobConstr]? {
  match sigma.get(vr) {
    Some(NtnTypeArg(NtnTypeArgConstr(c))) => Some(c)
    _ => None
  }
}

///|
/// [get_list get_term (Id.Map.find var sigma)]
fn nops_find_termlist(
  sigma : GlobConstrNotationSubstitution,
  vr : String,
) -> @list.List[WithVars[@pretyping.GlobConstr]]? {
  match sigma.get(vr) {
    Some(NtnTypeArgList(l)) => {
      let acc = []
      for x in l {
        match x {
          NtnTypeArg(NtnTypeArgConstr(c)) => acc.push(c)
          _ => return None
        }
      }
      Some(@list.List(acc))
    }
    _ => None
  }
}

///|
fn nops_find_pattern(
  sigma : GlobConstrNotationSubstitution,
  vr : String,
) -> WithVars[@list.List[@pretyping.CasesPattern]]? {
  match sigma.get(vr) {
    Some(NtnTypeArg(NtnTypeArgPattern(b))) => Some(b)
    _ => None
  }
}

///|
fn nops_find_binders(
  sigma : GlobConstrNotationSubstitution,
  vr : String,
) -> WithVars[@list.List[@pretyping.ExtendedGlobLocalBinder]]? {
  match sigma.get(vr) {
    Some(NtnTypeArg(NtnTypeArgBinders(bl))) => Some(bl)
    _ => None
  }
}

///|
fn nops_bind_term_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  v : @pretyping.GlobConstr,
) -> GlobConstrNotationSubstitution raise NoMatch {
  match nops_find_term(sigma, vr) {
    // If already bound to a term, unify with the new term
    Some((vars, _, v2)) => {
      // Note: at Notation definition time, it should have been checked
      // that v and v' are in the same static context
      let v3 = nops_unify_term(alp.renaming, v, v2)
      if physical_equal(v3, v2) {
        sigma
      } else {
        let sigma = sigma.remove(vr)
        let alp2 = { ..alp, actualvars: vars.union(alp.actualvars), }
        nops_add_term_env(alp2, sigma, vr, v)
      }
    }
    None => nops_add_term_env(alp, sigma, vr, v)
  }
}

///|
fn nops_bind_termlist_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  vl : @list.List[@pretyping.GlobConstr],
) -> GlobConstrNotationSubstitution raise {
  match nops_find_termlist(sigma, vr) {
    // If already bound to a list of term, unify with the new terms
    Some(vl2) => {
      let (vars, varsl) = match vl2.map(x => x.0) {
        More(v, tail=r) => (v, r)
        Empty => raise NopsFailure("sep_first")
      }
      guard varsl.all(s => s.equal(vars)) else {
        abort("Assert_failure: Notation_ops.bind_termlist_env")
      }
      let vl2 = vl2.map(x => x.2)
      let vl = nops_unify_terms(alp.renaming, vl, vl2)
      let sigma = sigma.remove(vr)
      let alp2 = { ..alp, actualvars: vars.union(alp.actualvars), }
      nops_add_termlist_env(alp2, sigma, vr, vl)
    }
    None => nops_add_termlist_env(alp, sigma, vr, vl)
  }
}

///|
fn nops_bind_singleton_binders_as_term_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  c : @pretyping.GlobConstr,
) -> GlobConstrNotationSubstitution raise {
  match nops_find_binders(sigma, vr) {
    // If already bound to a binder, unify the term and the binder
    Some((vars, _, patl2)) => {
      let patl3 = nops_unify_terms_binders(alp.renaming, @list.List([c]), patl2)
      if physical_equal(patl2, patl3) {
        sigma
      } else {
        let sigma = sigma.remove(vr)
        let alp2 = { ..alp, actualvars: vars.union(alp.actualvars), }
        nops_add_binders_env(alp2, sigma, vr, patl3)
      }
    }
    // A term-as-binder occurs in the scope of a binder which is already
    // bound
    None => abort("Anomaly: Unbound term as binder.")
  }
}

///|
fn nops_bind_pattern_as_term_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  c : @pretyping.GlobConstr,
) -> GlobConstrNotationSubstitution raise {
  let env = @library.Global::env()
  let pat = @pretyping.cases_pattern_of_glob_constr(env, Anonymous, c) catch {
    @library.NotFound => raise NoMatch
  }
  match nops_find_pattern(sigma, vr) {
    // If already bound to a binder, unify the term and the binder
    Some((vars, _, disjpatl2)) => {
      // List.map2 (unify_pat alp) [pat] disjpatl2
      let disjpatl3 = match disjpatl2 {
        More(p2, tail=Empty) =>
          @list.List([nops_unify_pat(alp.renaming, pat, p2)])
        More(p2, tail=_) => {
          ignore(nops_unify_pat(alp.renaming, pat, p2))
          raise @clib.InvalidArgument("List.map2")
        }
        Empty => raise @clib.InvalidArgument("List.map2")
      }
      if physical_equal(disjpatl2, disjpatl3) {
        sigma
      } else {
        let sigma = sigma.remove(vr)
        let alp2 = { ..alp, actualvars: vars.union(alp.actualvars), }
        nops_add_pattern_env(alp2, sigma, vr, disjpatl3)
      }
    }
    None => nops_add_pattern_env(alp, sigma, vr, @list.List([pat]))
  }
}

///|
fn nops_bind_pattern_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  disjpat : @list.List[@pretyping.CasesPattern],
) -> (NopsAlpha, GlobConstrNotationSubstitution) raise {
  match nops_find_pattern(sigma, vr) {
    // If already bound to a binder possibly generating an alpha-renaming
    // from unifying the new binder
    Some((vars, _, disjpat2)) => {
      // if, maybe, there is eventually casts in patterns, the common types
      // have to exclude the spine of variable from the two locations they
      // occur
      let alp2 = { ..alp, actualvars: vars.union(alp.actualvars), }
      let (alp, disjpat) = nops_fold_left2_map(
        (a, p, p2) => nops_unify_pat_upto(a, p, p2),
        alp,
        disjpat,
        disjpat2,
      )
      let sigma = sigma.remove(vr)
      (alp, nops_add_pattern_env(alp2, sigma, vr, disjpat))
    }
    None => {
      // Note: all patterns of the disjunction are supposed to have the same
      // variables, thus one is enough
      let hd = match disjpat {
        More(p, tail=_) => p
        Empty => abort("Failure: hd")
      }
      let alp = {
        ..alp,
        actualvars: nops_push_pattern_binders(alp.actualvars, hd),
      }
      (alp, nops_add_pattern_env(alp, sigma, vr, disjpat))
    }
  }
}

///|
fn nops_bind_binders_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  bl : @list.List[@pretyping.ExtendedGlobLocalBinder],
) -> (NopsAlpha, GlobConstrNotationSubstitution) raise {
  let bl = bl.rev()
  match nops_find_binders(sigma, vr) {
    // If already bound to a list of binders possibly generating an
    // alpha-renaming from unifying the new binders
    Some((vars, _, bl2)) => {
      // The shared subterm can be under two different spines of variables
      // (themselves bound in the notation), so we take the union of both
      // locations
      let alp2 = { ..alp, actualvars: vars.union(alp.actualvars), }
      let (alp, bl) = nops_unify_binders_upto(alp, bl, bl2)
      let sigma = sigma.remove(vr)
      (alp, nops_add_binders_env(alp2, sigma, vr, bl))
    }
    None => {
      let alp = {
        ..alp,
        actualvars: nops_push_context_binders(alp.actualvars, bl),
      }
      (alp, nops_add_binders_env(alp, sigma, vr, bl))
    }
  }
}

///|
fn nops_bind_binders_as_termlist_env(
  alp : NopsAlpha,
  sigma : GlobConstrNotationSubstitution,
  vr : String,
  cl : @list.List[@pretyping.GlobConstr],
) -> GlobConstrNotationSubstitution raise {
  match nops_find_binders(sigma, vr) {
    // If already bound to a list of binders, unify the terms and binders
    Some((vars, _, bl2)) => {
      let bl = nops_unify_terms_binders(alp.renaming, cl, bl2)
      let alp = { ..alp, actualvars: vars.union(alp.actualvars), }
      let sigma = sigma.remove(vr)
      nops_add_binders_env(alp, sigma, vr, bl)
    }
    None =>
      abort(
        "Anomaly: There should be a binder list bindings this list of terms.",
      )
  }
}

///|
fn nops_match_fix_kind(
  fk1 : @pretyping.GlobFixKind,
  fk2 : @pretyping.GlobFixKind,
) -> Bool {
  match (fk1, fk2) {
    (GCoFix(n1), GCoFix(n2)) => n1 == n2
    (GFix(nl1, n1), GFix(nl2, n2)) => {
      let test_ = (n1 : Int32?, n2 : Int32?) => {
        match (n1, n2) {
          (_, None) => true
          (Some(id1), Some(id2)) => id1 == id2
          _ => false
        }
      }
      if n1 != n2 {
        return false
      }
      // CArray.for_all2: a length mismatch is [false].
      if nl1.length() != nl2.length() {
        return false
      }
      for i in 0..<nl1.length() {
        if !test_(nl1[i], nl2[i]) {
          return false
        }
      }
      true
    }
    _ => false
  }
}

///|
fn[S, A, B] nops_match_opt(
  f : (S, A, B) -> S raise,
  sigma : S,
  t1 : A?,
  t2 : B?,
) -> S raise {
  match (t1, t2) {
    (None, None) => sigma
    (Some(t1), Some(t2)) => f(sigma, t1, t2)
    _ => raise NoMatch
  }
}

///|
fn nops_is_meta_variable_name(
  na : @kernel.Name,
  metas : @list.List[(String, NotationVarType)],
) -> (String, NotationVarType)? {
  match na {
    Name(id) =>
      match metas.lookup(id) {
        Some(t) => Some((id, t))
        None => None
      }
    Anonymous => None
  }
}

///|
fn nops_is_meta_variable_pat(
  pat : @pretyping.CasesPatternR,
  metas : @list.List[(String, NotationVarType)],
) -> (String, NotationVarType)? {
  match pat {
    PatVar(Name(id)) =>
      match metas.lookup(id) {
        Some(t) => Some((id, t))
        None => None
      }
    _ => None
  }
}

///|
fn nops_is_meta_variable_term(
  term : NotationConstr,
  metas : @list.List[(String, NotationVarType)],
) -> (String, NotationVarType)? {
  match term {
    NVar(id) =>
      match metas.lookup(id) {
        Some(t) => Some((id, t))
        None => None
      }
    _ => None
  }
}

///|
fn nops_match_names_var(
  acc : (NopsAlpha, GlobConstrNotationSubstitution),
  na1 : @kernel.Name,
  id2 : String,
  typ : NotationVarType,
) -> (NopsAlpha, GlobConstrNotationSubstitution) raise {
  let (alp, sigma) = acc
  if nops_is_pattern_meta(strict=false, binder=true, isvar=true, typ) {
    nops_bind_pattern_env(
      alp,
      sigma,
      id2,
      @list.List([@lib.DAst::make(@pretyping.PatVar(na1))]),
    )
  } else {
    raise NoMatch
  }
}

///|
fn nops_match_names_non_var(
  acc : (NopsAlpha, GlobConstrNotationSubstitution),
  na1 : @kernel.Name,
  na2 : @kernel.Name,
) -> (NopsAlpha, GlobConstrNotationSubstitution) raise NoMatch {
  let (alp, sigma) = acc
  match (na1, na2) {
    (na1, Name(id2)) =>
      ({ ..alp, staticbinders: alp.staticbinders.prepend((na1, id2)), }, sigma)
    (Anonymous, Anonymous) => (alp, sigma)
    _ => raise NoMatch
  }
}

///|
fn nops_match_names(
  metas : @list.List[(String, NotationVarType)],
  acc : (NopsAlpha, GlobConstrNotationSubstitution),
  na1 : @kernel.Name,
  na2 : @kernel.Name,
) -> (NopsAlpha, GlobConstrNotationSubstitution) raise {
  match nops_is_meta_variable_name(na2, metas) {
    Some((id2, typ)) => nops_match_names_var(acc, na1, id2, typ)
    None => nops_match_names_non_var(acc, na1, na2)
  }
}

///|
fn nops_match_cases_pattern_binders(
  allow_catchall : Bool,
  metas : @list.List[(String, NotationVarType)],
  acc : (NopsAlpha, GlobConstrNotationSubstitution),
  pat1 : @pretyping.CasesPattern,
  pat2 : @pretyping.CasesPattern,
) -> (NopsAlpha, GlobConstrNotationSubstitution) raise {
  let (alp, sigma) = acc
  let pat = pat1.get()
  let pat2 = pat2.get()
  match nops_is_meta_variable_pat(pat2, metas) {
    Some((id2, typ)) =>
      if nops_is_pattern_meta(
          strict=!(pat is PatVar(_)),
          binder=false,
          isvar=pat is PatVar(_),
          typ,
        ) {
        nops_bind_pattern_env(alp, sigma, id2, @list.List([pat1]))
      } else if nops_is_binders_meta(typ) {
        match pat {
          PatVar(id1) => {
            let t1 = @lib.DAst::make(@pretyping.GHole(GBinderType(id1)))
            nops_bind_binders_env(
              alp,
              sigma,
              id2,
              @list.List([
                @lib.DAst::make(@pretyping.GLocalAssum(id1, None, Explicit, t1)),
              ]),
            )
          }
          _ => {
            // dummy data; should not be used anyway
            let id1 = @engine.next_ident_away(
              "x",
              @sorted_set.SortedSet::empty(),
            )
            let t1 = @lib.DAst::make(@pretyping.GHole(GBinderType(Name(id1))))
            let ids1 = @list.List([])
            nops_bind_binders_env(
              alp,
              sigma,
              id2,
              @list.List([
                @lib.DAst::make(
                  @pretyping.GLocalPattern(
                    (@list.List([pat1]), ids1),
                    id1,
                    Explicit,
                    t1,
                  ),
                ),
              ]),
            )
          }
        }
      } else {
        raise NoMatch
      }
    None =>
      match (pat, pat2) {
        (PatVar(na1), PatVar(na2)) => nops_match_names_non_var(acc, na1, na2)
        (_, PatVar(Anonymous)) if allow_catchall => acc
        (PatCstr(c1, patl1, na1), PatCstr(c2, patl2, na2)) if c1 == c2 &&
          patl1.length() == patl2.length() =>
          nops_fold_left2(
            (acc, p1, p2) => {
              nops_match_cases_pattern_binders(false, metas, acc, p1, p2)
            },
            nops_match_names(metas, acc, na1, na2),
            patl1,
            patl2,
          )
        _ => raise NoMatch
      }
  }
}

///|
/// [dummy_subscopes]
pub let dummy_subscopes : (ExtendedSubscopes, NotationVarBinders) = (
  (constr_some_level, @list.List([])),
  @sorted_set.SortedSet::empty(),
)

///|
fn nops_add_ldots_var(
  metas : @list.List[(String, NotationVarType)],
) -> @list.List[(String, NotationVarType)] {
  metas.prepend(
    (
      ldots_var,
      NtnTypeVar(
        dummy_subscopes,
        NtnTypeVarConstr(
          // Dummy:
          NtnConstrForConstrAndPatternForPattern,
        ),
      ),
    ),
  )
}

///|
fn nops_add_meta_binders(
  x : String,
  metas : @list.List[(String, NotationVarType)],
) -> @list.List[(String, NotationVarType)] {
  metas.prepend(
    (
      x,
      NtnTypeVar(
        // arbitrary:
        dummy_subscopes,
        NtnTypeVarBinders(NtnBinderParsedAsBinder),
      ),
    ),
  )
}

///|
/// This tells if letins in the middle of binders should be included in the
/// sequence of binders.
let nops_glue_inner_letin_with_decls : Bool = true

///|
/// This tells if trailing letins (with no further proper binders) should
/// be included in sequence of binders.
let nops_glue_trailing_letin_with_decls : Bool = false

///|
fn nops_get_term_or_abort(
  sigma : GlobConstrNotationSubstitution,
  vr : String,
) -> WithVars[@pretyping.GlobConstr] {
  match nops_find_term(sigma, vr) {
    Some(t) => t
    None => abort("Not_found: Notation_ops.get_term")
  }
}

///|
fn nops_match_binderlist(
  match_iter_fun : (
    NopsAlpha,
    @list.List[(String, NotationVarType)],
    GlobConstrNotationSubstitution,
    @pretyping.GlobConstr,
    NotationConstr,
  ) -> GlobConstrNotationSubstitution raise,
  match_termin_fun : (
    NopsAlpha,
    @list.List[(String, NotationVarType)],
    GlobConstrNotationSubstitution,
    @pretyping.GlobConstr,
    NotationConstr,
  ) -> GlobConstrNotationSubstitution raise,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobConstrNotationSubstitution,
  rest : @pretyping.GlobConstr,
  x : String,
  y : String,
  iter : NotationConstr,
  termin : NotationConstr,
  revert : Bool,
) -> GlobConstrNotationSubstitution raise {
  fn aux(
    trailing_letins : Bool,
    alp : NopsAlpha,
    sigma : GlobConstrNotationSubstitution,
    bl : @list.List[@pretyping.ExtendedGlobLocalBinder],
    rest : @pretyping.GlobConstr,
  ) -> (
    NopsAlpha,
    @list.List[@pretyping.ExtendedGlobLocalBinder],
    @pretyping.GlobConstr,
    GlobConstrNotationSubstitution,
  ) raise {
    let r = try {
      let metas = nops_add_ldots_var(nops_add_meta_binders(y, metas))
      let sigma = match_iter_fun(alp, metas, sigma, rest, iter)
      let (_, newstaticbinders, rest) = nops_get_term_or_abort(sigma, ldots_var)
      let b = match nops_find_binders(sigma, y) {
        Some((_, _, More(b, tail=Empty))) => b
        Some(_) => abort("Assert_failure: Notation_ops.match_binderlist")
        None => abort("Not_found: Notation_ops.get_binders")
      }
      let sigma = sigma.remove(ldots_var).remove(y)
      let alp2 = { ..alp, staticbinders: newstaticbinders, }
      Some(aux(false, alp2, sigma, bl.prepend(b), rest))
    } catch {
      NoMatch => None
      e => raise e
    }
    match r {
      Some(res) => res
      None =>
        match rest.get() {
          GLetIn(na, r, c, t, rest2) if nops_glue_inner_letin_with_decls => {
            let b = @lib.DAst::make(
              @pretyping.GLocalDef(na, r, c, t),
              loc?=rest.loc,
            )
            // collect let-in
            aux(true, alp, sigma, bl.prepend(b), rest2) catch {
              NopsOnlyTrailingLetIns if !(trailing_letins &&
                !nops_glue_trailing_letin_with_decls) =>
                // renounce to take into account trailing let-ins
                if !bl.is_empty() {
                  (alp, bl, rest, sigma)
                } else {
                  raise NoMatch
                }
              e => raise e
            }
          }
          _ => {
            if trailing_letins && !nops_glue_trailing_letin_with_decls {
              // Backtrack to when we tried to glue letins
              raise NopsOnlyTrailingLetIns
            }
            if !bl.is_empty() {
              (alp, bl, rest, sigma)
            } else {
              raise NoMatch
            }
          }
        }
    }
  }

  let (alp, bl, rest, sigma) = aux(false, alp, sigma, @list.List([]), rest)
  let bl = if revert { bl.rev() } else { bl }
  let (alp, sigma) = nops_bind_binders_env(alp, sigma, x, bl)
  match_termin_fun(alp, metas, sigma, rest, termin)
}

///|
fn nops_add_meta_term(
  x : String,
  metas : @list.List[(String, NotationVarType)],
) -> @list.List[(String, NotationVarType)] {
  metas.prepend(
    (
      x,
      NtnTypeVar(
        dummy_subscopes,
        NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
      ),
    ),
  )
}

///|
fn nops_match_termlist(
  flags : NopsMatchFlags,
  match_fun : (
    NopsAlpha,
    @list.List[(String, NotationVarType)],
    GlobConstrNotationSubstitution,
    @pretyping.GlobConstr,
    NotationConstr,
  ) -> GlobConstrNotationSubstitution raise,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobConstrNotationSubstitution,
  rest : @pretyping.GlobConstr,
  x : String,
  y : String,
  iter : NotationConstr,
  termin : NotationConstr,
  revert : Bool,
) -> GlobConstrNotationSubstitution raise {
  fn aux(
    alp : NopsAlpha,
    sigma : GlobConstrNotationSubstitution,
    acc : @list.List[@pretyping.GlobConstr],
    rest : @pretyping.GlobConstr,
  ) -> (
    NopsAlpha,
    @list.List[@pretyping.GlobConstr],
    GlobConstrNotationSubstitution,
  ) raise {
    try {
      let metas = nops_add_ldots_var(nops_add_meta_term(y, metas))
      let sigma = match_fun(alp, metas, sigma, rest, iter)
      let (_, newstaticbinders, rest) = nops_get_term_or_abort(sigma, ldots_var)
      let (vars, _, t) = nops_get_term_or_abort(sigma, y)
      let sigma = sigma.remove(ldots_var).remove(y)
      if flags.print_parentheses && !acc.is_empty() {
        raise NoMatch
      }
      // The union is overkill at the current time because each term
      // matches at worst the same binder metavariable of the same pattern
      let alp2 = {
        actualvars: vars.union(alp.actualvars),
        staticbinders: newstaticbinders,
        renaming: alp.renaming,
      }
      aux(alp2, sigma, acc.prepend(t), rest)
    } catch {
      NoMatch if !acc.is_empty() =>
        (alp, acc, match_fun(alp, metas, sigma, rest, termin))
      e => raise e
    }
  }

  let (alp, l, sigma) = aux(alp, sigma, @list.List([]), rest)
  let l = if revert { l } else { l.rev() }
  if nops_is_binders_meta_var(x, metas) {
    // This is a recursive pattern for both bindings and terms; it is
    // registered for binders
    nops_bind_binders_as_termlist_env(alp, sigma, x, l)
  } else {
    nops_bind_termlist_env(alp, sigma, x, l)
  }
}

///|
/// This is hack to avoid looping on a rule with rhs of the form
/// "?f (fun ?x => ?g)" (see the OCaml comment).
fn nops_does_not_come_from_already_eta_expanded_var(
  glob : @pretyping.GlobConstr,
) -> Bool {
  match glob.get() {
    GVar(_) => false
    _ => true
  }
}

///|
/// A criterion for well-typedness of the eta-expansion is that the head of
/// the pattern is rigid (see #15221).
fn nops_eta_well_typed(pat : NotationConstr) -> Bool {
  match pat {
    NVar(_) => false
    _ => true
  }
}

///|
/// The kind of expressions allowed to be both a term and a binding
/// variable.
fn nops_is_var_term(r : @pretyping.GlobConstrR) -> Bool {
  match r {
    GVar(_) => true
    GRef(VarRef(_), None) => true
    _ => false
  }
}

///|
fn nops_match_(
  inner : Bool,
  u : NopsMatchFlags,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobConstrNotationSubstitution,
  a1 : @pretyping.GlobConstr,
  a2 : NotationConstr,
) -> GlobConstrNotationSubstitution raise {
  let loc = a1.loc
  let r1 = a1.get()
  // Matching notation variable
  match nops_is_meta_variable_term(a2, metas) {
    Some((id2, typ)) =>
      if nops_is_term_meta(typ) {
        nops_bind_term_env(alp, sigma, id2, a1)
      } else if nops_is_pattern_meta(
          strict=true,
          binder=true,
          isvar=nops_is_var_term(r1),
          typ,
        ) {
        nops_bind_pattern_as_term_env(alp, sigma, id2, a1)
      } else if nops_is_binders_meta(typ) {
        nops_bind_singleton_binders_as_term_env(alp, sigma, id2, a1)
      } else {
        raise NoMatch
      }
    None => {
      let match_hd_ = (
        alp : NopsAlpha,
        metas : @list.List[(String, NotationVarType)],
        sigma : GlobConstrNotationSubstitution,
        a1 : @pretyping.GlobConstr,
        a2 : NotationConstr,
      ) => nops_match_hd(u, alp, metas, sigma, a1, a2)
      let mi = (
        sigma : GlobConstrNotationSubstitution,
        x : @pretyping.GlobConstr,
        y : NotationConstr,
      ) => nops_match_in(u, alp, metas, sigma, x, y)
      match (r1, a2) {
        // Matching recursive notations for terms
        (_, NList(x, y, iter, termin, revert)) =>
          nops_match_termlist(
            u, match_hd_, alp, metas, sigma, a1, x, y, iter, termin, revert,
          )
        // Matching recursive notations for binders: general case
        (_, NBinderList(x, y, iter, termin, revert)) =>
          // When revert=true, binders are considered "inner" and thus not
          // cumulative (see the OCaml comment)
          nops_match_binderlist(
            (alp, metas, sigma, a1, a2) => {
              nops_match_(revert, u, alp, metas, sigma, a1, a2)
            },
            match_hd_,
            alp,
            metas,
            sigma,
            a1,
            x,
            y,
            iter,
            termin,
            revert,
          )
        // Matching a static variable (not bound in the notation)
        (GVar(id1), NVar(id2)) if nops_alpha_var(id1, id2, alp.staticbinders) =>
          sigma
        // Matching compositionally
        (GRef(r1, u1), NRef(r2, u2)) if r1 == r2 &&
          nops_compare_glob_universe_instances_le(u1, u2) => sigma
        (GApp(f1, l1), NApp(f2, l2)) => {
          let n1 = l1.length()
          let n2 = l2.length()
          let (f1, l1, f2, l2) = if n1 < n2 {
            let (l21, l22) = nops_chop(n2 - n1, l2)
            (f1, l1, NApp(f2, l21), l22)
          } else if n1 > n2 {
            let (l11, l12) = nops_chop(n1 - n2, l1)
            (@lib.DAst::make(@pretyping.GApp(f1, l11), loc?), l12, f2, l2)
          } else {
            (f1, l1, f2, l2)
          }
          let may_use_eta = nops_does_not_come_from_already_eta_expanded_var(f1) &&
            nops_eta_well_typed(f2)
          nops_fold_left2(
            (sigma, x, y) => {
              nops_match_(may_use_eta, u, alp, metas, sigma, x, y)
            },
            nops_match_hd(u, alp, metas, sigma, f1, f2),
            l1,
            l2,
          )
        }
        (GProj((cst1, u1), l1, a1), NProj((cst2, u2), l2, a2)) if cst1 == cst2 &&
          nops_compare_glob_universe_instances_le(u1, u2) =>
          mi(nops_fold_left2(mi, sigma, l1, l2), a1, a2)
        (GApp(f1, l1), NProj((cst2, u2), l2, a2)) =>
          match f1.get() {
            GRef(r1, u1) if r1 == ConstRef(cst2) &&
              nops_compare_glob_universe_instances_le(u1, u2) &&
              l1.length() == l2.length() + 1 =>
              nops_fold_left2(mi, sigma, l1, l2.concat(@list.List([a2])))
            _ => raise NoMatch
          }
        (GLambda(na1, _, bk1, t1, b1), NLambda(na2, t2, b2)) =>
          nops_match_extended_binders(
            None,
            false,
            u,
            alp,
            metas,
            na1,
            na2,
            bk1,
            t1,
            nops_match_in_type(u, alp, metas, sigma, t1, t2),
            b1,
            b2,
          )
        (GProd(na1, _, bk1, t1, b1), NProd(na2, t2, b2)) =>
          nops_match_extended_binders(
            None,
            !inner,
            u,
            alp,
            metas,
            na1,
            na2,
            bk1,
            t1,
            nops_match_in_type(u, alp, metas, sigma, t1, t2),
            b1,
            b2,
          )
        (GLetIn(na1, _, b1, t1, c1), NLetIn(na2, b2, None, c2))
        | (GLetIn(na1, _, b1, None as t1, c1), NLetIn(na2, b2, _, c2)) => {
          let t = match t1 {
            Some(t) => t
            None => @lib.DAst::make(@pretyping.GHole(GBinderType(na1)))
          }
          nops_match_extended_binders(
            None,
            false,
            u,
            alp,
            metas,
            na1,
            na2,
            Explicit,
            t,
            mi(sigma, b1, b2),
            c1,
            c2,
          )
        }
        (GLetIn(na1, _, b1, Some(t1), c1), NLetIn(na2, b2, Some(t2), c2)) =>
          nops_match_extended_binders(
            None,
            false,
            u,
            alp,
            metas,
            na1,
            na2,
            Explicit,
            t1,
            mi(mi(sigma, b1, b2), t1, t2),
            c1,
            c2,
          )
        (GCases(sty1, rtno1, tml1, eqnl1), NCases(sty2, rtno2, tml2, eqnl2)) if sty1 ==
          sty2 &&
          tml1.length() == tml2.length() => {
          let rtno1p = nops_abstract_return_type_context_glob_constr(
            tml1, rtno1,
          )
          let rtno2p = nops_abstract_return_type_context_notation_constr(
            tml2, rtno2,
          )
          let sigma = match (rtno1p, rtno2p) {
            (None, None) => sigma
            (Some(x), Some(y)) => mi(sigma, x, y)
            _ => raise NoMatch
          }
          let sigma = nops_fold_left2(
            (s, t1 : @pretyping.TomatchTuple, t2 : (NotationConstr, _)) => {
              mi(s, t1.0, t2.0)
            },
            sigma,
            tml1,
            tml2,
          )
          // Try two different strategies for matching clauses
          nops_fold_left2_set(
            (sigma, e1, e2, _rest1, rest2) => {
              nops_match_equations(u, alp, metas, sigma, e1, e2, rest2)
            },
            sigma,
            eqnl1,
            eqnl2,
          ) catch {
            NoMatch =>
              nops_fold_left2_set(
                (sigma, e1, e2, _, _) => {
                  nops_match_disjunctive_equations(u, alp, metas, sigma, e1, e2)
                },
                sigma,
                @pretyping.factorize_eqns(flags=u.factorize_eqns, eqnl1),
                eqnl2.map(e => (@list.List([e.0]), e.1)),
              )
            e => raise e
          }
        }
        (
          GLetTuple(nal1, (na1, to1), b1, c1),
          NLetTuple(nal2, (na2, to2), b2, c2),
        ) if nal1.length() == nal2.length() => {
          let sigma = nops_match_opt(
            (sigma, x, y) => {
              nops_match_binders(u, alp, metas, na1, na2, sigma, x, y)
            },
            sigma,
            to1,
            to2,
          )
          let sigma = mi(sigma, b1, b2)
          let (alp, sigma) = nops_fold_left2(
            (acc, n1, n2) => nops_match_names(metas, acc, n1, n2),
            (alp, sigma),
            nal1,
            nal2,
          )
          nops_match_in(u, alp, metas, sigma, c1, c2)
        }
        (GIf(a1, (na1, to1), b1, c1), NIf(a2, (na2, to2), b2, c2)) => {
          let sigma = nops_match_opt(
            (sigma, x, y) => {
              nops_match_binders(u, alp, metas, na1, na2, sigma, x, y)
            },
            sigma,
            to1,
            to2,
          )
          nops_fold_left2(
            mi,
            sigma,
            @list.List([a1, b1, c1]),
            @list.List([a2, b2, c2]),
          )
        }
        (GRec(fk1, idl1, dll1, tl1, bl1), NRec(fk2, idl2, dll2, tl2, bl2)) if nops_match_fix_kind(
            fk1, fk2,
          ) &&
          idl1.length() == idl2.length() &&
          nops_array_for_all2(
            (
              l1 : @list.List[@pretyping.GlobDecl],
              l2 : @list.List[(@kernel.Name, NotationConstr?, NotationConstr)],
            ) => l1.length() == l2.length(),
            dll1,
            dll2,
          ) => {
          let mut alsig = (alp, sigma)
          if dll1.length() != dll2.length() {
            abort("Invalid_argument: Array.fold_left2")
          }
          for i in 0..<dll1.length() {
            alsig = nops_fold_left2(
              (
                acc : (NopsAlpha, GlobConstrNotationSubstitution),
                d1 : @pretyping.GlobDecl,
                d2 : (@kernel.Name, NotationConstr?, NotationConstr),
              ) => {
                let (alp, sigma) = acc
                let (na1, _, _, oc1, b1) = d1
                let (na2, oc2, b2) = d2
                let sigma = nops_match_in(
                  u,
                  alp,
                  metas,
                  nops_match_opt(
                    (s, x, y) => nops_match_in(u, alp, metas, s, x, y),
                    sigma,
                    oc1,
                    oc2,
                  ),
                  b1,
                  b2,
                )
                nops_match_names(metas, (alp, sigma), na1, na2)
              },
              alsig,
              dll1[i],
              dll2[i],
            )
          }
          let (alp, sigma) = alsig
          if tl1.length() != tl2.length() {
            abort("Invalid_argument: Array.fold_left2")
          }
          let mut sigma = sigma
          for i in 0..<tl1.length() {
            sigma = nops_match_in(u, alp, metas, sigma, tl1[i], tl2[i])
          }
          let mut alsig = (alp, sigma)
          for i = idl1.length() - 1; i >= 0; i = i - 1 {
            alsig = nops_match_names(metas, alsig, Name(idl1[i]), Name(idl2[i]))
          }
          let (alp, sigma) = alsig
          if bl1.length() != bl2.length() {
            abort("Invalid_argument: Array.fold_left2")
          }
          let mut sigma = sigma
          for i in 0..<bl1.length() {
            sigma = nops_match_in(u, alp, metas, sigma, bl1[i], bl2[i])
          }
          sigma
        }
        (GCast(c1, k1, t1), NCast(c2, k2, t2)) => {
          let sigma = mi(sigma, c1, c2)
          let keq = match (k1, k2) {
            (None, None) => true
            (Some(a), Some(b)) => @pretyping.cast_kind_eq(a, b)
            _ => false
          }
          if !keq {
            raise NoMatch
          }
          mi(sigma, t1, t2)
        }
        // [NSort (None, UAnonymous _)] from "Type" only matches anonymous
        // glob sorts.
        (GSort(s1), NSort(s2)) if @pretyping.glob_sort_eq(s1, s2) => sigma
        (GInt(i1), NInt(i2)) if i1 == i2 => sigma
        (GFloat(f1), NFloat(f2)) if @kernel.float64_equal(f1, f2) => sigma
        (GString(s1), NString(s2)) if s1 == s2 => sigma
        // Don't hide Metas, they bind in ltac
        (GPatVar(_), NHole(_)) => raise NoMatch
        (_, NHole(_)) => sigma
        // On the fly eta-expansion so as to use notations of the form
        // "exists x, P x" for "ex P" (see the OCaml comment)
        (_, NLambda(Name(id) as na, None | Some(NVar(_)) as t2, b2)) if inner => {
          let avoid = @pretyping.free_glob_vars(a1).union(
            // as in Namegen:
            @pretyping.glob_visible_short_qualid(a1),
          )
          let id2 = @engine.next_ident_away(id, avoid)
          let t1 = @lib.DAst::make(@pretyping.GHole(GBinderType(Name(id2))))
          let sigma = match t2 {
            None => sigma
            Some(NVar(idt2)) => nops_bind_term_env(alp, sigma, idt2, t1)
            _ => abort("Assert_failure: Notation_ops.match_")
          }
          let (alp, sigma) = if nops_is_binders_meta_var(id, metas) {
            nops_bind_binders_env(
              alp,
              sigma,
              id,
              @list.List([
                @lib.DAst::make(
                  @pretyping.GLocalAssum(Name(id2), None, Explicit, t1),
                ),
              ]),
            )
          } else {
            nops_match_names(metas, (alp, sigma), Name(id2), na)
          }
          nops_match_in(
            u,
            alp,
            metas,
            sigma,
            @pretyping.mk_gapp(
              a1,
              @list.List([@lib.DAst::make(@pretyping.GVar(id2))]),
            ),
            b2,
          )
        }
        (GArray(_, t, def, ty), NArray(nt, ndef, nty)) =>
          if t.length() == nt.length() {
            let sigma = mi(sigma, def, ndef)
            let mut sigma = mi(sigma, ty, nty)
            for i in 0..<t.length() {
              sigma = mi(sigma, t[i], nt[i])
            }
            sigma
          } else {
            raise NoMatch
          }
        _ => raise NoMatch
      }
    }
  }
}

///|
fn[A, B] nops_array_for_all2(
  f : (A, B) -> Bool,
  a1 : Array[A],
  a2 : Array[B],
) -> Bool {
  // CArray.for_all2: a length mismatch is [false].
  if a1.length() != a2.length() {
    return false
  }
  for i in 0..<a1.length() {
    if !f(a1[i], a2[i]) {
      return false
    }
  }
  true
}

///|
fn nops_match_in_type(
  u : NopsMatchFlags,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobConstrNotationSubstitution,
  t : @pretyping.GlobConstr,
  t2 : NotationConstr?,
) -> GlobConstrNotationSubstitution raise {
  match t2 {
    None => sigma
    Some(t2) => nops_match_in(u, alp, metas, sigma, t, t2)
  }
}

///|
fn nops_match_in(
  u : NopsMatchFlags,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobConstrNotationSubstitution,
  a1 : @pretyping.GlobConstr,
  a2 : NotationConstr,
) -> GlobConstrNotationSubstitution raise {
  nops_match_(true, u, alp, metas, sigma, a1, a2)
}

///|
fn nops_match_hd(
  u : NopsMatchFlags,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobConstrNotationSubstitution,
  a1 : @pretyping.GlobConstr,
  a2 : NotationConstr,
) -> GlobConstrNotationSubstitution raise {
  nops_match_(false, u, alp, metas, sigma, a1, a2)
}

///|
/// Match binders which cannot be substituted by a pattern.
fn nops_match_binders(
  u : NopsMatchFlags,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  na1 : @kernel.Name,
  na2 : @kernel.Name,
  sigma : GlobConstrNotationSubstitution,
  b1 : @pretyping.GlobConstr,
  b2 : NotationConstr,
) -> GlobConstrNotationSubstitution raise {
  let (alp, sigma) = nops_match_names(metas, (alp, sigma), na1, na2)
  nops_match_in(u, alp, metas, sigma, b1, b2)
}

///|
/// Match binders which can be substituted by a pattern: that is, try to
/// extract a pattern part in b2 that can be bound to na2.
fn nops_match_extended_binders(
  loc : @lib.Loc?,
  isprod : Bool,
  u : NopsMatchFlags,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  na1 : @kernel.Name,
  na2 : @kernel.Name,
  bk : @pretyping.BindingKind,
  t : @pretyping.GlobConstr,
  sigma : GlobConstrNotationSubstitution,
  b1 : @pretyping.GlobConstr,
  b2 : NotationConstr,
) -> GlobConstrNotationSubstitution raise {
  match nops_is_meta_variable_name(na2, metas) {
    Some((id2, typ)) => {
      // Matching individual binders as part of a recursive pattern
      let special = match (na1, b1.get()) {
        (Name(p), GCases(LetPatternStyle, None, More((e, _), tail=Empty), eqns)) if !eqns.is_empty() &&
          nops_is_gvar(p, e) &&
          (
            nops_is_binders_meta(typ) ||
            nops_is_pattern_meta(strict=true, binder=true, isvar=false, typ)
          ) => {
          let stored = @pretyping.factorize_eqns(flags=u.factorize_eqns, eqns)
          if stored.length() == 1 {
            Some((p, stored))
          } else {
            None
          }
        }
        _ => None
      }
      match special {
        Some((p, stored)) =>
          match stored {
            More({ v: (ids, disj_of_patl, b1), .. }, tail=Empty) => {
              let disjpat = disj_of_patl.map(l => {
                match l {
                  More(pat, tail=Empty) => pat
                  _ =>
                    abort("Assert_failure: Notation_ops.match_extended_binders")
                }
              })
              let disjpat = if @pretyping.occur_glob_constr(p, b1) {
                disjpat.map(pat => @pretyping.set_pat_alias(p, pat))
              } else {
                disjpat
              }
              let (alp, sigma) = if nops_is_binders_meta(typ) {
                nops_bind_binders_env(
                  alp,
                  sigma,
                  id2,
                  @list.List([
                    @lib.DAst::make(
                      @pretyping.GLocalPattern((disjpat, ids), p, bk, t),
                      loc?,
                    ),
                  ]),
                )
              } else {
                // bk, t?
                nops_bind_pattern_env(alp, sigma, id2, disjpat)
              }
              nops_match_in(u, alp, metas, sigma, b1, b2)
            }
            _ => abort("Assert_failure: Notation_ops.match_extended_binders")
          }
        None =>
          if nops_is_binders_meta(typ) {
            if isprod && na1 == Anonymous {
              // prefer using "A -> B" for anonymous forall
              raise NoMatch
            }
            let (alp, sigma) = nops_bind_binders_env(
              alp,
              sigma,
              id2,
              @list.List([
                @lib.DAst::make(@pretyping.GLocalAssum(na1, None, bk, t), loc?),
              ]),
            )
            nops_match_in(u, alp, metas, sigma, b1, b2)
          } else {
            let (alp, sigma) = nops_match_names_var((alp, sigma), na1, id2, typ)
            nops_match_in(u, alp, metas, sigma, b1, b2)
          }
      }
    }
    None => nops_match_binders(u, alp, metas, na1, na2, sigma, b1, b2)
  }
}

///|
fn nops_match_equations(
  u : NopsMatchFlags,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobConstrNotationSubstitution,
  eqn1 : @pretyping.CasesClause,
  eqn2 : (@list.List[@pretyping.CasesPattern], NotationConstr),
  rest2 : @list.List[(@list.List[@pretyping.CasesPattern], NotationConstr)],
) -> GlobConstrNotationSubstitution raise {
  let (ids, patl1, rhs1) = eqn1.v
  let (patl2, rhs2) = eqn2
  // patl1 and patl2 have the same length because they respectively
  // correspond to some tml1 and tml2 that have the same length
  let allow_catchall = rest2.is_empty() && ids.is_empty()
  let (alp, sigma) = nops_fold_left2(
    (acc, p1, p2) => {
      nops_match_cases_pattern_binders(allow_catchall, metas, acc, p1, p2)
    },
    (alp, sigma),
    patl1,
    patl2,
  )
  nops_match_in(u, alp, metas, sigma, rhs1, rhs2)
}

///|
fn nops_match_disjunctive_equations(
  u : NopsMatchFlags,
  alp : NopsAlpha,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobConstrNotationSubstitution,
  eqn1 : @pretyping.DisjunctiveCasesClause,
  eqn2 : (@list.List[@list.List[@pretyping.CasesPattern]], NotationConstr),
) -> GlobConstrNotationSubstitution raise {
  let (_, disjpatl1, rhs1) = eqn1.v
  let (disjpatl2, rhs2) = eqn2
  // patl1 and patl2 have the same length because they respectively
  // correspond to some tml1 and tml2 that have the same length
  let (alp, sigma) = nops_fold_left2_set(
    (alp_sigma, patl1, patl2, _, _) => {
      nops_fold_left2(
        (acc, p1, p2) => {
          nops_match_cases_pattern_binders(false, metas, acc, p1, p2)
        },
        alp_sigma,
        patl1,
        patl2,
      )
    },
    (alp, sigma),
    disjpatl1,
    disjpatl2,
  )
  nops_match_in(u, alp, metas, sigma, rhs1, rhs2)
}

///|
/// [match_notation_constr ~print_parentheses ~factorize_eqns c ~vars
/// (metas,pat)]: matches a [glob_constr] against a notation
/// interpretation; raises [NoMatch] if the matching fails.
pub fn match_notation_constr(
  print_parentheses~ : Bool,
  factorize_eqns~ : @pretyping.FactorizeEqnsFlags,
  c : @pretyping.GlobConstr,
  vars~ : @sorted_set.SortedSet[String],
  interp : Interpretation,
) -> GlobConstrNotationSubstitution raise {
  let (metas, pat) = interp
  let flags = { print_parentheses, factorize_eqns, }
  nops_match_(
    false,
    flags,
    {
      actualvars: vars,
      staticbinders: @list.List([]),
      renaming: @list.List([]),
    },
    metas,
    @sorted_map.SortedMap::empty(),
    c,
    pat,
  )
}

// ---------------------------------------------------------------------------
// Matching cases pattern

///|
fn nops_bind_env_cases_pattern(
  sigma : GlobCasesPatternNotationSubstitution,
  vr : String,
  v : @pretyping.CasesPattern,
) -> GlobCasesPatternNotationSubstitution raise NoMatch {
  match sigma.get(vr) {
    Some(NtnTypeArg(NtnTypeArgPattern(vvar))) =>
      if nops_cases_pattern_eq(v, vvar) {
        sigma
      } else {
        raise NoMatch
      }
    // TODO: handle the case of multiple occs in different scopes
    _ => sigma.insert(vr, NtnTypeArg(NtnTypeArgPattern(v)))
  }
}

///|
fn nops_get_pattern_or_abort(
  sigma : GlobCasesPatternNotationSubstitution,
  vr : String,
) -> @pretyping.CasesPattern {
  match sigma.get(vr) {
    Some(NtnTypeArg(NtnTypeArgPattern(p))) => p
    _ => abort("Not_found: Notation_ops.get_pattern")
  }
}

///|
fn nops_match_cases_pattern_list(
  match_fun : (
    @list.List[(String, NotationVarType)],
    GlobCasesPatternNotationSubstitution,
    @pretyping.CasesPattern,
    NotationConstr,
  ) -> GlobCasesPatternNotationSubstitution raise,
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobCasesPatternNotationSubstitution,
  rest : @pretyping.CasesPattern,
  x : String,
  y : String,
  iter : NotationConstr,
  termin : NotationConstr,
  revert : Bool,
) -> GlobCasesPatternNotationSubstitution raise {
  fn aux(
    sigma : GlobCasesPatternNotationSubstitution,
    acc : @list.List[@pretyping.CasesPattern],
    rest : @pretyping.CasesPattern,
  ) -> (
    @list.List[@pretyping.CasesPattern],
    GlobCasesPatternNotationSubstitution,
  ) raise {
    try {
      let metas = nops_add_ldots_var(nops_add_meta_term(y, metas))
      let sigma = match_fun(metas, sigma, rest, iter)
      let rest = nops_get_pattern_or_abort(sigma, ldots_var)
      let t = nops_get_pattern_or_abort(sigma, y)
      let sigma = sigma.remove(ldots_var).remove(y)
      aux(sigma, acc.prepend(t), rest)
    } catch {
      NoMatch if !acc.is_empty() => (acc, match_fun(metas, sigma, rest, termin))
      e => raise e
    }
  }

  let (l, sigma) = aux(sigma, @list.List([]), rest)
  let l = (if revert { l } else { l.rev() }).map(c => {
    NotationArgType::NtnTypeArg(NtnTypeArgPattern(c))
  })
  sigma.insert(x, NtnTypeArgList(l))
}

///|
fn nops_match_cases_pattern(
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobCasesPatternNotationSubstitution,
  a1 : @pretyping.CasesPattern,
  a2 : NotationConstr,
) -> (
  GlobCasesPatternNotationSubstitution,
  (Bool, Int32, @list.List[@pretyping.CasesPattern]),
) raise {
  match (a1.get(), a2) {
    (_, NVar(id2)) if metas.lookup(id2) is Some(_) =>
      (nops_bind_env_cases_pattern(sigma, id2, a1), (false, 0, @list.List([])))
    (PatVar(Anonymous), NHole(_)) => (sigma, (false, 0, @list.List([])))
    (PatCstr(r1, largs, Anonymous), NRef(ConstructRef(r2), None)) if r1 == r2 => {
      let l = @pretyping.add_patterns_for_params_remove_local_defs(
        @library.Global::env(),
        r1,
        largs,
      ) catch {
        @library.NotFound => raise NoMatch
      }
      (sigma, (false, 0, l))
    }
    (PatCstr(r1, args1, Anonymous), NApp(NRef(ConstructRef(r2), None), l2)) if r1 ==
      r2 => {
      let l1 = @pretyping.add_patterns_for_params_remove_local_defs(
        @library.Global::env(),
        r1,
        args1,
      ) catch {
        @library.NotFound => raise NoMatch
      }
      let le2 = l2.length()
      if le2 > l1.length() {
        raise NoMatch
      } else {
        let (l1p, more_args) = nops_chop(le2, l1)
        // Convention: notations to @f don't keep implicit arguments
        let no_implicit = le2 == 0
        (
          nops_fold_left2(
            (s, p, n) => nops_match_cases_pattern_no_more_args(metas, s, p, n),
            sigma,
            l1p,
            l2,
          ),
          (no_implicit, le2, more_args),
        )
      }
    }
    (_, NList(x, y, iter, termin, revert)) =>
      (
        nops_match_cases_pattern_list(
          nops_match_cases_pattern_no_more_args, metas, sigma, a1, x, y, iter, termin,
          revert,
        ),
        (false, 0, @list.List([])),
      )
    _ => raise NoMatch
  }
}

///|
fn nops_match_cases_pattern_no_more_args(
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobCasesPatternNotationSubstitution,
  a1 : @pretyping.CasesPattern,
  a2 : NotationConstr,
) -> GlobCasesPatternNotationSubstitution raise {
  match nops_match_cases_pattern(metas, sigma, a1, a2) {
    (out, (_, _, Empty)) => out
    _ => raise NoMatch
  }
}

///|
fn nops_match_ind_pattern(
  metas : @list.List[(String, NotationVarType)],
  sigma : GlobCasesPatternNotationSubstitution,
  ind : @kernel.Inductive,
  pats : @list.List[@pretyping.CasesPattern],
  a2 : NotationConstr,
) -> (
  GlobCasesPatternNotationSubstitution,
  (Bool, Int32, @list.List[@pretyping.CasesPattern]),
) raise {
  match a2 {
    NRef(IndRef(r2), None) if ind == r2 => (sigma, (false, 0, pats))
    NApp(NRef(IndRef(r2), None), l2) if ind == r2 => {
      let le2 = l2.length()
      if le2 == 0 || // Special case of a notation for a @Cstr
        le2 > pats.length() {
        raise NoMatch
      } else {
        let (l1p, more_args) = nops_chop(le2, pats)
        let no_implicit = le2 == 0
        (
          nops_fold_left2(
            (s, p, n) => nops_match_cases_pattern_no_more_args(metas, s, p, n),
            sigma,
            l1p,
            l2,
          ),
          (no_implicit, le2, more_args),
        )
      }
    }
    _ => raise NoMatch
  }
}

///|
/// [match_notation_constr_cases_pattern c (metas,pat)]: in a result
/// [subst,(b,n,more_args)], [b] tells when the notation is a notation for a
/// pattern of the form [@f] in which case implicit arguments are
/// deactivated by convention; [n] tells how many arguments are involved in
/// the notation and [more_args] are the extra arguments.
pub fn match_notation_constr_cases_pattern(
  c : @pretyping.CasesPattern,
  interp : Interpretation,
) -> (
  GlobCasesPatternNotationSubstitution,
  (Bool, Int32, @list.List[@pretyping.CasesPattern]),
) raise {
  let (metas, pat) = interp
  nops_match_cases_pattern(metas, @sorted_map.SortedMap::empty(), c, pat)
}

///|
/// [match_notation_constr_ind_pattern ind args (metas,pat)]
pub fn match_notation_constr_ind_pattern(
  ind : @kernel.Inductive,
  args : @list.List[@pretyping.CasesPattern],
  interp : Interpretation,
) -> (
  GlobCasesPatternNotationSubstitution,
  (Bool, Int32, @list.List[@pretyping.CasesPattern]),
) raise {
  let (metas, pat) = interp
  nops_match_ind_pattern(metas, @sorted_map.SortedMap::empty(), ind, args, pat)
}
