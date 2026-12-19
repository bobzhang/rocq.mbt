// Port of pretyping/glob_ops.ml: operations on untyped intermediate terms.
//
// Deviations:
// * [DAst.map] / [DAst.map_with_loc]: OCaml's are eager on [Value] nodes
//   and lazy on [Thunk] nodes (an exception of [f] then surfaces when the
//   thunk is forced). In src/lib a delayed node is a non-raising closure
//   [() -> A]: a [raise?] callback cannot be captured in it (it would make
//   [DAst::get] raising everywhere), so [@lib.DAst::map] keeps a
//   non-raising [f]. The maps below take functions that may raise, as in
//   OCaml, and use [dast_map_eager] / [dast_map_with_loc_eager] instead:
//   identical to OCaml on forced nodes; on a delayed node (only built by
//   printing paths) the node is forced and [f] applied when mapping, so an
//   error is raised by the map rather than by a later [DAst.get].
// * [Not_found] (raised by [cases_pattern_of_glob_constr],
//   [glob_constr_of_closed_cases_pattern],
//   [add_patterns_for_params_remove_local_defs]) is [@library.NotFound];
//   [ComplexSort] and [UnsoundRenaming] are suberrors; [assert false] is an
//   [abort].
// * [map_glob_constr_left_to_right_with_names] raises
//   [@engine.IsAnonymous] ([Name.get_id]) when its renaming returns
//   [Anonymous] for a [GCases] / [GRec] binder, so it is [raise] (not
//   [raise?]); [map_glob_constr_left_to_right] (identity renaming) stays
//   error-polymorphic.
// * [glob_rigid_univ] is a function (MoonBit values cannot be generic);
//   [glob_Univ_sort] etc. are [glob_univ_sort], [glob_type_sort],
//   [glob_sprop_sort], [glob_prop_sort], [glob_set_sort]; [mkGApp] is
//   [mk_gapp].
// * [GlobRef.CanOrd.equal] / [Construct.CanOrd.equal] / [Ind.CanOrd.equal]
//   are structural equalities (kernel names have no canonical part).

///|
/// [ComplexSort]: a sort containing a max, an increment, or a flexible
/// universe.
pub(all) suberror ComplexSort

///|
/// [UnsoundRenaming]
pub(all) suberror UnsoundRenaming

///|
/// Eager [DAst.map] (see the header).
fn[A, B] dast_map_eager(
  f : (A) -> B raise?,
  x : @lib.DAst[A],
) -> @lib.DAst[B] raise? {
  @lib.DAst::make(f(x.get()), loc?=x.loc)
}

///|
/// Eager [DAst.map_with_loc].
fn[A, B] dast_map_with_loc_eager(
  f : (@lib.Loc?, A) -> B raise?,
  x : @lib.DAst[A],
) -> @lib.DAst[B] raise? {
  @lib.DAst::make(f(x.loc, x.get()), loc?=x.loc)
}

///|
/// [cases_pattern_loc]
pub fn cases_pattern_loc(c : CasesPattern) -> @lib.Loc? {
  c.loc
}

///|
/// [alias_of_pat]
pub fn alias_of_pat(pat : CasesPattern) -> @kernel.Name {
  match pat.get() {
    PatVar(name) => name
    PatCstr(_, _, name) => name
  }
}

///|
/// [set_pat_alias]
pub fn set_pat_alias(id : String, pat : CasesPattern) -> CasesPattern {
  dast_map_eager(
    p => {
      match p {
        PatVar(Anonymous) => PatVar(Name(id))
        PatCstr(cstr, patl, Anonymous) => PatCstr(cstr, patl, Name(id))
        PatVar(Name(id2)) | PatCstr(_, _, Name(id2)) if id == id2 => p
        _ => abort("Assert_failure: Glob_ops.set_pat_alias")
      }
    },
    pat,
  )
}

///|
/// [cases_predicate_names]
pub fn cases_predicate_names(
  tml : @list.List[TomatchTuple],
) -> @list.List[@kernel.Name] {
  tml.flat_map(t => {
    match t {
      (_, (na, None)) => @list.List([na])
      (_, (na, Some({ v: (_, nal), .. }))) => nal.prepend(na)
    }
  })
}

///|
/// [mkGApp]: apply a list of arguments to a glob_constr.
pub fn mk_gapp(
  loc? : @lib.Loc,
  p : GlobConstr,
  l : @list.List[GlobConstr],
) -> GlobConstr {
  @lib.DAst::make(
    match p.get() {
      GApp(f, l2) => GApp(f, l2.concat(l))
      _ => GApp(p, l)
    },
    loc?,
  )
}

///|
fn map_glob_decl_left_to_right(
  f : (GlobConstr) -> GlobConstr raise?,
  d : GlobDecl,
) -> GlobDecl raise? {
  let (na, r, k, obd, ty) = d
  let comp1 = match obd {
    None => None
    Some(b) => Some(f(b))
  }
  let comp2 = f(ty)
  (na, r, k, comp1, comp2)
}

///|
/// [glob_quality_eq]
pub fn glob_quality_eq(g1 : GlobQuality, g2 : GlobQuality) -> Bool {
  match (g1, g2) {
    (GLocalQVar(na1), GLocalQVar(na2)) => na1.v == na2.v
    (GQuality(q1), GQuality(q2)) => q1 == q2
    (GRawQVar(q1), GRawQVar(q2)) => q1 == q2
    _ => false
  }
}

///|
fn glob_sort_name_eq(g1 : GlobSortName, g2 : GlobSortName) -> Bool {
  match (g1, g2) {
    (GSProp, GSProp) | (GProp, GProp) | (GSet, GSet) => true
    (GUniv(u1), GUniv(u2)) => u1 == u2
    (GLocalUniv(u1), GLocalUniv(u2)) => u1.v == u2.v
    (GRawUniv(u1), GRawUniv(u2)) => u1 == u2
    _ => false
  }
}

///|
/// [glob_rigid_univ]
pub fn[A] glob_rigid_univ() -> GlobSortGen[A] {
  UAnonymous(rigid=UnivRigid)
}

///|
/// [glob_Univ_sort]
pub let glob_univ_sort : GlobSort = (
  Some(GLocalQVar(@lib.CAst::make(@kernel.Name::Anonymous))),
  glob_rigid_univ(),
)

///|
/// [glob_Type_sort]
pub let glob_type_sort : GlobSort = (None, glob_rigid_univ())

///|
/// [glob_SProp_sort]
pub let glob_sprop_sort : GlobSort = (None, UNamed(@list.List([(GSProp, 0)])))

///|
/// [glob_Prop_sort]
pub let glob_prop_sort : GlobSort = (None, UNamed(@list.List([(GProp, 0)])))

///|
/// [glob_Set_sort]
pub let glob_set_sort : GlobSort = (None, UNamed(@list.List([(GSet, 0)])))

///|
/// [map_glob_sort_gen]
pub fn[A, B] map_glob_sort_gen(
  f : (A) -> B,
  g : GlobSortGen[A],
) -> GlobSortGen[B] {
  match g {
    UNamed(l) => UNamed(f(l))
    UAnonymous(rigid~) => UAnonymous(rigid~)
  }
}

///|
/// [glob_sort_gen_eq]
pub fn[A] glob_sort_gen_eq(
  f : (A, A) -> Bool,
  u1 : GlobSortGen[A],
  u2 : GlobSortGen[A],
) -> Bool {
  match (u1, u2) {
    (UAnonymous(rigid=r1), UAnonymous(rigid=r2)) => r1 == r2
    (UNamed(l1), UNamed(l2)) => f(l1, l2)
    _ => false
  }
}

///|
fn[A] list_equal(
  f : (A, A) -> Bool raise?,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool raise? {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(x, tail=l1), More(y, tail=l2)) => f(x, y) && list_equal(f, l1, l2)
    _ => false
  }
}

///|
fn[A] option_equal(f : (A, A) -> Bool raise?, o1 : A?, o2 : A?) -> Bool raise? {
  match (o1, o2) {
    (None, None) => true
    (Some(x), Some(y)) => f(x, y)
    _ => false
  }
}

///|
fn[A] array_equal(
  f : (A, A) -> Bool raise?,
  a1 : Array[A],
  a2 : Array[A],
) -> Bool raise? {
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
/// [glob_sort_eq]
pub fn glob_sort_eq(s1 : GlobSort, s2 : GlobSort) -> Bool {
  let (q1, l1) = s1
  let (q2, l2) = s2
  option_equal(glob_quality_eq, q1, q2) &&
  glob_sort_gen_eq(
    (a, b) => {
      list_equal(
        (x : (GlobSortName, Int32), y : (GlobSortName, Int32)) => {
          glob_sort_name_eq(x.0, y.0) && x.1 == y.1
        },
        a,
        b,
      )
    },
    l1,
    l2,
  )
}

///|
/// [glob_sort_quality]: expect a Prop/SProp/Set/Type universe; raise
/// [ComplexSort] if it contains a max, an increment, or a flexible
/// universe.
pub fn glob_sort_quality(
  s : GlobSort,
) -> @engine.QualityOrSet raise ComplexSort {
  if glob_sort_eq(s, glob_type_sort) {
    @engine.quality_or_set_qtype
  } else {
    match s {
      (None, UNamed(More((s, 0), tail=Empty))) =>
        match s {
          GSProp => @engine.quality_or_set_sprop
          GProp => @engine.quality_or_set_prop
          GSet => QSet
          GUniv(_) | GLocalUniv(_) | GRawUniv(_) => raise ComplexSort
        }
      _ => raise ComplexSort
    }
  }
}

///|
/// [fresh_glob_sort_in_quality]
pub fn fresh_glob_sort_in_quality(
  sigma : @engine.EvarMap,
  s : GlobSort,
) -> (@engine.EvarMap, @kernel.Sort) raise {
  sigma.fresh_sort_in_quality(glob_sort_quality(s))
}

///|
/// [glob_level_eq]
pub fn glob_level_eq(u1 : GlobLevel, u2 : GlobLevel) -> Bool {
  glob_sort_gen_eq(glob_sort_name_eq, u1, u2)
}

///|
fn instance_eq(i1 : GlobInstance, i2 : GlobInstance) -> Bool {
  list_equal(glob_quality_eq, i1.qualities, i2.qualities) &&
  list_equal(glob_level_eq, i1.univlevels, i2.univlevels) &&
  i1.extensible_qualities == i2.extensible_qualities &&
  i1.extensible_univlevels == i2.extensible_univlevels
}

///|
/// [binding_kind_eq]
pub fn binding_kind_eq(bk1 : BindingKind, bk2 : BindingKind) -> Bool {
  match (bk1, bk2) {
    (Explicit, Explicit) => true
    (NonMaxImplicit, NonMaxImplicit) => true
    (MaxImplicit, MaxImplicit) => true
    _ => false
  }
}

///|
fn glob_relevance_eq(a : GlobRelevance, b : GlobRelevance) -> Bool {
  match (a, b) {
    (GRelevant, GRelevant) | (GIrrelevant, GIrrelevant) => true
    (GRelevanceVar(q1), GRelevanceVar(q2)) => glob_quality_eq(q1, q2)
    _ => false
  }
}

///|
/// [relevance_info_eq]
pub fn relevance_info_eq(a : RelevanceInfo, b : RelevanceInfo) -> Bool {
  option_equal(glob_relevance_eq, a, b)
}

///|
fn case_style_eq(s1 : @kernel.CaseStyle, s2 : @kernel.CaseStyle) -> Bool {
  match (s1, s2) {
    (LetStyle, LetStyle) => true
    (IfStyle, IfStyle) => true
    (LetPatternStyle, LetPatternStyle) => true
    (MatchStyle, MatchStyle) => true
    _ => false
  }
}

///|
fn mk_cases_pattern_eq(
  g : (@kernel.Name, @kernel.Name) -> Bool raise?,
  p1 : CasesPattern,
  p2 : CasesPattern,
) -> Bool raise? {
  match (p1.get(), p2.get()) {
    (PatVar(na1), PatVar(na2)) => g(na1, na2)
    (PatCstr(c1, pl1, na1), PatCstr(c2, pl2, na2)) =>
      c1 == c2 &&
      list_equal((a, b) => mk_cases_pattern_eq(g, a, b), pl1, pl2) &&
      na1 == na2
    _ => false
  }
}

///|
/// [cast_kind_eq]
pub fn cast_kind_eq(t1 : @kernel.CastKind, t2 : @kernel.CastKind) -> Bool {
  match (t1, t2) {
    (DEFAULTcast, DEFAULTcast) | (VMcast, VMcast) | (NATIVEcast, NATIVEcast) =>
      true
    _ => false
  }
}

///|
fn matching_var_kind_eq(
  k1 : @engine.MatchingVarKind,
  k2 : @engine.MatchingVarKind,
) -> Bool {
  match (k1, k2) {
    (FirstOrderPatVar(ido1), FirstOrderPatVar(ido2)) => ido1 == ido2
    (SecondOrderPatVar(id1), SecondOrderPatVar(id2)) => id1 == id2
    _ => false
  }
}

///|
fn tomatch_tuple_eq(
  f : (GlobConstr, GlobConstr) -> Bool raise?,
  t1 : TomatchTuple,
  t2 : TomatchTuple,
) -> Bool raise? {
  let (c1, p1) = t1
  let (c2, p2) = t2
  let eqp = (
    a : @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])],
    b : @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])],
  ) => a.v.0 == b.v.0 && list_equal((x, y) => x == y, a.v.1, b.v.1)
  let eq_pred = (x : PredicatePattern, y : PredicatePattern) => {
    x.0 == y.0 && option_equal(eqp, x.1, y.1)
  }
  f(c1, c2) && eq_pred(p1, p2)
}

///|
fn cases_clause_eq(
  f : (GlobConstr, GlobConstr) -> Bool raise?,
  g : (@kernel.Name, @kernel.Name) -> Bool raise?,
  c1 : CasesClause,
  c2 : CasesClause,
) -> Bool raise? {
  // In principle, id1 and id2 canonically derive from p1 and p2.
  let (_, p1, b1) = c1.v
  let (_, p2, b2) = c2.v
  list_equal((a, b) => mk_cases_pattern_eq(g, a, b), p1, p2) && f(b1, b2)
}

///|
fn glob_decl_eq(
  f : (GlobConstr, GlobConstr) -> Bool raise?,
  d1 : GlobDecl,
  d2 : GlobDecl,
) -> Bool raise? {
  let (na1, r1, bk1, c1, t1) = d1
  let (na2, r2, bk2, c2, t2) = d2
  na1 == na2 &&
  relevance_info_eq(r1, r2) &&
  binding_kind_eq(bk1, bk2) &&
  option_equal(f, c1, c2) &&
  f(t1, t2)
}

///|
fn fix_kind_eq(k1 : GlobFixKind, k2 : GlobFixKind) -> Bool {
  match (k1, k2) {
    (GFix(a1, i1), GFix(a2, i2)) =>
      i1 == i2 &&
      array_equal((x, y) => option_equal((a, b) => a == b, x, y), a1, a2)
    (GCoFix(i1), GCoFix(i2)) => i1 == i2
    _ => false
  }
}

///|
fn evar_instance_eq(
  f : (GlobConstr, GlobConstr) -> Bool raise?,
  a : (@lib.CAst[String], GlobConstr),
  b : (@lib.CAst[String], GlobConstr),
) -> Bool raise? {
  a.0.v == b.0.v && f(a.1, b.1)
}

///|
/// [mk_glob_constr_eq f g c1 c2]: one-level equality, comparing subterms
/// with [f] and binders with [g].
pub fn mk_glob_constr_eq(
  f : (GlobConstr, GlobConstr) -> Bool raise?,
  g : (@kernel.Name, @kernel.Name, GlobConstr?, GlobConstr?) -> Bool raise?,
  c1 : GlobConstr,
  c2 : GlobConstr,
) -> Bool raise? {
  match (c1.get(), c2.get()) {
    (GRef(gr1, u1), GRef(gr2, u2)) =>
      gr1 == gr2 && option_equal(instance_eq, u1, u2)
    (GVar(id1), GVar(id2)) => id1 == id2
    (GEvar(id1, arg1), GEvar(id2, arg2)) =>
      id1.v == id2.v &&
      list_equal((a, b) => evar_instance_eq(f, a, b), arg1, arg2)
    (GPatVar(k1), GPatVar(k2)) => matching_var_kind_eq(k1, k2)
    (GApp(f1, arg1), GApp(f2, arg2)) => f(f1, f2) && list_equal(f, arg1, arg2)
    (GLambda(na1, r1, bk1, t1, b1), GLambda(na2, r2, bk2, t2, b2)) =>
      g(na1, na2, Some(t1), Some(t2)) &&
      relevance_info_eq(r1, r2) &&
      binding_kind_eq(bk1, bk2) &&
      f(t1, t2) &&
      f(b1, b2)
    (GProd(na1, r1, bk1, t1, b1), GProd(na2, r2, bk2, t2, b2)) =>
      g(na1, na2, Some(t1), Some(t2)) &&
      relevance_info_eq(r1, r2) &&
      binding_kind_eq(bk1, bk2) &&
      f(t1, t2) &&
      f(b1, b2)
    (GLetIn(na1, r1, b1, t1, c1), GLetIn(na2, r2, b2, t2, c2)) =>
      g(na1, na2, t1, t2) &&
      relevance_info_eq(r1, r2) &&
      f(b1, b2) &&
      option_equal(f, t1, t2) &&
      f(c1, c2)
    (GCases(st1, c1, tp1, cl1), GCases(st2, c2, tp2, cl2)) =>
      case_style_eq(st1, st2) &&
      option_equal(f, c1, c2) &&
      list_equal((a, b) => tomatch_tuple_eq(f, a, b), tp1, tp2) &&
      list_equal(
        (a, b) => {
          cases_clause_eq(f, (na1, na2) => g(na1, na2, None, None), a, b)
        },
        cl1,
        cl2,
      )
    (GLetTuple(na1, (n1, p1), c1, t1), GLetTuple(na2, (n2, p2), c2, t2)) =>
      list_equal((a, b) => g(a, b, None, None), na1, na2) &&
      g(n1, n2, None, None) &&
      option_equal(f, p1, p2) &&
      f(c1, c2) &&
      f(t1, t2)
    (GIf(m1, (pat1, p1), c1, t1), GIf(m2, (pat2, p2), c2, t2)) =>
      f(m1, m2) &&
      g(pat1, pat2, None, None) &&
      option_equal(f, p1, p2) &&
      f(c1, c2) &&
      f(t1, t2)
    (GRec(kn1, id1, decl1, t1, c1), GRec(kn2, id2, decl2, t2, c2)) =>
      fix_kind_eq(kn1, kn2) &&
      array_equal((a, b) => a == b, id1, id2) &&
      array_equal(
        (l1, l2) => list_equal((a, b) => glob_decl_eq(f, a, b), l1, l2),
        decl1,
        decl2,
      ) &&
      array_equal(f, c1, c2) &&
      array_equal(f, t1, t2)
    (GSort(s1), GSort(s2)) => glob_sort_eq(s1, s2)
    // this deserves a FIXME
    (GHole(_), GHole(_)) => true
    // Only thing sensible
    (GGenarg(gn1), GGenarg(gn2)) => physical_equal(gn1, gn2)
    (GCast(c1, k1, t1), GCast(c2, k2, t2)) =>
      f(c1, c2) && option_equal(cast_kind_eq, k1, k2) && f(t1, t2)
    (GProj((cst1, u1), args1, c1), GProj((cst2, u2), args2, c2)) =>
      cst1 == cst2 &&
      option_equal(instance_eq, u1, u2) &&
      list_equal(f, args1, args2) &&
      f(c1, c2)
    (GInt(i1), GInt(i2)) => i1 == i2
    (GFloat(f1), GFloat(f2)) => @kernel.float64_equal(f1, f2)
    (GString(s1), GString(s2)) => s1 == s2
    (GArray(u1, t1, def1, ty1), GArray(u2, t2, def2, ty2)) =>
      array_equal(f, t1, t2) &&
      f(def1, def2) &&
      f(ty1, ty2) &&
      option_equal(instance_eq, u1, u2)
    _ => false
  }
}

///|
/// [glob_constr_eq]
pub fn glob_constr_eq(c1 : GlobConstr, c2 : GlobConstr) -> Bool {
  mk_glob_constr_eq(glob_constr_eq, (na1, na2, _, _) => na1 == na2, c1, c2)
}

///|
/// [cases_pattern_eq]
pub fn cases_pattern_eq(c1 : CasesPattern, c2 : CasesPattern) -> Bool {
  mk_cases_pattern_eq((a, b) => a == b, c1, c2)
}

///|
fn[A] list_smart_map(
  f : (A) -> A raise?,
  l : @list.List[A],
) -> @list.List[A] raise? {
  match l {
    Empty => l
    More(x, tail=tl) => {
      let x2 = f(x)
      let tl2 = list_smart_map(f, tl)
      if physical_equal(x2, x) && physical_equal(tl2, tl) {
        l
      } else {
        tl2.prepend(x2)
      }
    }
  }
}

///|
fn map_case_pattern_binders(
  f : (@kernel.Name) -> @kernel.Name raise?,
  p : CasesPattern,
) -> CasesPattern raise? {
  dast_map_eager(
    x => {
      match x {
        PatVar(na) => {
          let r = f(na)
          if physical_equal(r, na) {
            x
          } else {
            PatVar(r)
          }
        }
        PatCstr(c, ps, na) => {
          let rna = f(na)
          let rps = list_smart_map(p => map_case_pattern_binders(f, p), ps)
          if physical_equal(rna, na) && physical_equal(rps, ps) {
            x
          } else {
            PatCstr(c, rps, rna)
          }
        }
      }
    },
    p,
  )
}

///|
/// [map_glob_constr_left_to_right_with_names f g c]: [Name.get_id] of an
/// anonymous name returned by [g] for a [GCases] / [GRec] binder raises
/// [@engine.IsAnonymous].
pub fn map_glob_constr_left_to_right_with_names(
  f : (GlobConstr) -> GlobConstr raise?,
  g : (@kernel.Name) -> @kernel.Name raise?,
  c : GlobConstr,
) -> GlobConstr raise {
  let f : (GlobConstr) -> GlobConstr raise = x => f(x)
  let g : (@kernel.Name) -> @kernel.Name raise = na => g(na)
  let get_id : (@kernel.Name) -> String raise = na => @engine.name_get_id(na)
  map_glob_constr_ltr_gen(f, g, get_id, c)
}

///|
/// The body of [map_glob_constr_left_to_right_with_names], with
/// [Name.get_id] as the parameter [get_id].
fn map_glob_constr_ltr_gen(
  f : (GlobConstr) -> GlobConstr raise?,
  g : (@kernel.Name) -> @kernel.Name raise?,
  get_id : (@kernel.Name) -> String raise?,
  c : GlobConstr,
) -> GlobConstr raise? {
  let fo = (o : GlobConstr?) => {
    match o {
      None => None
      Some(x) => Some(f(x))
    }
  }
  dast_map_eager(
    x => {
      match x {
        GApp(g0, args) => {
          let comp1 = f(g0)
          let comp2 = args.map(f)
          GApp(comp1, comp2)
        }
        GLambda(na, r, bk, ty, c) => {
          let comp1 = f(ty)
          let comp2 = f(c)
          GLambda(g(na), r, bk, comp1, comp2)
        }
        GProd(na, r, bk, ty, c) => {
          let comp1 = f(ty)
          let comp2 = f(c)
          GProd(g(na), r, bk, comp1, comp2)
        }
        GLetIn(na, r, b, t, c) => {
          let comp1 = f(b)
          let compt = fo(t)
          let comp2 = f(c)
          GLetIn(g(na), r, comp1, compt, comp2)
        }
        GCases(sty, rtntypopt, tml, pl) => {
          let comp1 = fo(rtntypopt)
          let comp2 = tml.map(t => {
            let (tm, (x, indxl)) = t
            let tm2 = f(tm)
            let x2 = g(x)
            let indxl2 = match indxl {
              None => None
              Some(c) => {
                let (ind, xl) = c.v
                Some(@lib.CAst::make((ind, xl.map(g)), loc?=c.loc))
              }
            }
            (tm2, (x2, indxl2))
          })
          let comp3 = pl.map(cl => {
            let (idl, p, c) = cl.v
            let idl2 = idl.map(id => get_id(g(Name(id))))
            let p2 = p.map(p => map_case_pattern_binders(g, p))
            let c2 = f(c)
            @lib.CAst::make((idl2, p2, c2), loc?=cl.loc)
          })
          GCases(sty, comp1, comp2, comp3)
        }
        GLetTuple(nal, (na, po), b, c) => {
          let comp1 = fo(po)
          let comp2 = f(b)
          let comp3 = f(c)
          GLetTuple(nal.map(g), (g(na), comp1), comp2, comp3)
        }
        GIf(c, (na, po), b1, b2) => {
          let comp1 = fo(po)
          let comp2 = f(b1)
          let comp3 = f(b2)
          GIf(f(c), (g(na), comp1), comp2, comp3)
        }
        GRec(fk, idl, bl, tyl, bv) => {
          let comp1 = bl.map(l => l.map(d => map_glob_decl_left_to_right(f, d)))
          let comp2 = tyl.map(f)
          let comp3 = bv.map(f)
          GRec(fk, idl.map(id => get_id(g(Name(id)))), comp1, comp2, comp3)
        }
        GCast(c, k, t) => {
          let c = f(c)
          let t = f(t)
          GCast(c, k, t)
        }
        GProj(p, args, c) => {
          let comp1 = args.map(f)
          let comp2 = f(c)
          GProj(p, comp1, comp2)
        }
        GArray(u, t, def, ty) => {
          let comp1 = t.map(f)
          let comp2 = f(def)
          let comp3 = f(ty)
          GArray(u, comp1, comp2, comp3)
        }
        GVar(_)
        | GSort(_)
        | GHole(_)
        | GGenarg(_)
        | GRef(_)
        | GEvar(_)
        | GPatVar(_)
        | GInt(_)
        | GFloat(_)
        | GString(_) => x
      }
    },
    c,
  )
}

///|
/// [map_glob_constr_left_to_right]: ensure traversal from left to right.
pub fn map_glob_constr_left_to_right(
  f : (GlobConstr) -> GlobConstr raise?,
  c : GlobConstr,
) -> GlobConstr raise? {
  // [g] is the identity: [Name.get_id] is applied to [Name id] only
  map_glob_constr_ltr_gen(
    f,
    na => na,
    na => {
      match na {
        Name(id) => id
        Anonymous => abort("unreachable")
      }
    },
    c,
  )
}

///|
/// [map_glob_constr]
pub fn map_glob_constr(
  f : (GlobConstr) -> GlobConstr raise?,
  c : GlobConstr,
) -> GlobConstr raise? {
  map_glob_constr_left_to_right(f, c)
}

///|
fn[A] fold_opt(
  f : (A, GlobConstr) -> A raise?,
  acc : A,
  o : GlobConstr?,
) -> A raise? {
  match o {
    None => acc
    Some(c) => f(acc, c)
  }
}

///|
/// [fold_glob_constr]
pub fn[A] fold_glob_constr(
  f : (A, GlobConstr) -> A raise?,
  acc : A,
  c : GlobConstr,
) -> A raise? {
  match c.get() {
    GVar(_) => acc
    GApp(c, args) => args.fold(init=f(acc, c), f)
    GLambda(_, _, _, b, c) | GProd(_, _, _, b, c) => f(f(acc, b), c)
    GLetIn(_, _, b, t, c) => f(fold_opt(f, f(acc, b), t), c)
    GCases(_, rtntypopt, tml, pl) => {
      let acc = fold_opt(f, acc, rtntypopt)
      let acc = tml.fold(init=acc, (acc, t) => f(acc, t.0))
      pl.fold(init=acc, (acc, cl) => f(acc, cl.v.2))
    }
    GLetTuple(_, rtntyp, b, c) => f(f(fold_opt(f, acc, rtntyp.1), b), c)
    GIf(c, rtntyp, b1, b2) => f(f(f(fold_opt(f, acc, rtntyp.1), c), b1), b2)
    GRec(_, _, bl, tyl, bv) => {
      let mut acc = acc
      for l in bl {
        acc = l.fold(init=acc, (acc, d) => {
          let (_, _, _, bbd, bty) = d
          f(fold_opt(f, acc, bbd), bty)
        })
      }
      for t in tyl {
        acc = f(acc, t)
      }
      for b in bv {
        acc = f(acc, b)
      }
      acc
    }
    GCast(c, _, t) => {
      let acc = f(acc, t)
      f(acc, c)
    }
    GProj(_, args, c) => f(args.fold(init=acc, f), c)
    GArray(_, t, def, ty) => {
      let mut acc = acc
      for x in t {
        acc = f(acc, x)
      }
      f(f(acc, def), ty)
    }
    GSort(_)
    | GHole(_)
    | GGenarg(_)
    | GRef(_)
    | GEvar(_)
    | GPatVar(_)
    | GInt(_)
    | GFloat(_)
    | GString(_) => acc
  }
}

///|
fn[A, B] fold_return_type_with_binders(
  f : (A, B, GlobConstr) -> B raise?,
  g : (String, A) -> A raise?,
  v : A,
  acc : B,
  rt : (@kernel.Name, GlobConstr?),
) -> B raise? {
  let (na, tyopt) = rt
  // eta expansion is important if g has effects, eg bound_glob_vars below,
  // see #11959
  match tyopt {
    None => acc
    Some(ty) => f(@engine.name_fold_right(g, na, v), acc, ty)
  }
}

///|
/// [fold_glob_constr_with_binders g f v acc c]: fold [f] over the immediate
/// subterms of [c], updating [v] with [g] for each binder.
pub fn[A, B] fold_glob_constr_with_binders(
  g : (String, A) -> A raise?,
  f : (A, B, GlobConstr) -> B raise?,
  v : A,
  acc : B,
  c : GlobConstr,
) -> B raise? {
  let fold_opt_v = (v : A, acc : B, o : GlobConstr?) => {
    match o {
      None => acc
      Some(c) => f(v, acc, c)
    }
  }
  match c.get() {
    GVar(_) => acc
    GApp(c, args) => args.fold(init=f(v, acc, c), (acc, a) => f(v, acc, a))
    GLambda(na, _, _, b, c) | GProd(na, _, _, b, c) =>
      f(@engine.name_fold_right(g, na, v), f(v, acc, b), c)
    GLetIn(na, _, b, t, c) =>
      f(@engine.name_fold_right(g, na, v), fold_opt_v(v, f(v, acc, b), t), c)
    GCases(_, rtntypopt, tml, pl) => {
      let fold_pattern = (acc : B, cl : CasesClause) => {
        let (idl, _, c) = cl.v
        let v2 = idl.rev().fold(init=v, (v, id) => g(id, v))
        f(v2, acc, c)
      }
      let fold_tomatch = (vacc : (A, B), t : TomatchTuple) => {
        let (v2, acc) = vacc
        let (tm, (na, onal)) = t
        let v3 = if rtntypopt is None {
          v2
        } else {
          let v4 = @engine.name_fold_right(g, na, v2)
          match onal {
            None => v4
            Some({ v: (_, nal), .. }) =>
              nal
              .rev()
              .fold(init=v4, (v, na) => @engine.name_fold_right(g, na, v))
          }
        }
        (v3, f(v, acc, tm))
      }
      let (v2, acc) = tml.fold(init=(v, acc), fold_tomatch)
      let acc = fold_opt_v(v2, acc, rtntypopt)
      pl.fold(init=acc, fold_pattern)
    }
    GLetTuple(nal, rtntyp, b, c) => {
      let v2 = nal
        .rev()
        .fold(init=v, (v, na) => @engine.name_fold_right(g, na, v))
      f(v2, f(v, fold_return_type_with_binders(f, g, v, acc, rtntyp), b), c)
    }
    GIf(c, rtntyp, b1, b2) =>
      f(
        v,
        f(v, f(v, fold_return_type_with_binders(f, g, v, acc, rtntyp), c), b1),
        b2,
      )
    GRec(_, idl, bll, tyl, bv) => {
      let mut v2 = v
      for i = idl.length() - 1; i >= 0; i = i - 1 {
        v2 = g(idl[i], v2)
      }
      let mut acc = acc
      for i in 0..<idl.length() {
        let (v3, acc2) = bll[i].fold(init=(v, acc), (vacc, d) => {
          let (v, acc) = vacc
          let (na, _, _, bbd, bty) = d
          (
            @engine.name_fold_right(g, na, v),
            f(v, fold_opt_v(v, acc, bbd), bty),
          )
        })
        acc = f(v2, f(v3, acc2, tyl[i]), bv[i])
      }
      acc
    }
    GCast(c, _, t) => {
      let acc = f(v, acc, t)
      f(v, acc, c)
    }
    GProj(_, args, c) => f(v, args.fold(init=acc, (acc, a) => f(v, acc, a)), c)
    GArray(_, t, def, ty) => {
      let mut acc = acc
      for x in t {
        acc = f(v, acc, x)
      }
      f(v, f(v, acc, def), ty)
    }
    GSort(_)
    | GHole(_)
    | GGenarg(_)
    | GRef(_)
    | GEvar(_)
    | GPatVar(_)
    | GInt(_)
    | GFloat(_)
    | GString(_) => acc
  }
}

///|
/// [iter_glob_constr]
pub fn iter_glob_constr(
  f : (GlobConstr) -> Unit raise?,
  c : GlobConstr,
) -> Unit raise? {
  fold_glob_constr((_, c) => f(c), (), c)
}

///|
fn occur_glob_constr_aux(
  id : String,
  barred : Bool,
  acc : Bool,
  c : GlobConstr,
) -> Bool {
  match c.get() {
    GVar(id2) => id == id2
    _ =>
      // [g] looks if [id] appears in a binding position, in which case, we
      // don't have to look in the corresponding subterm
      fold_glob_constr_with_binders(
        (id2, barred) => barred || id == id2,
        (barred, acc, c) => {
          acc || (!barred && occur_glob_constr_aux(id, false, acc, c))
        },
        barred,
        acc,
        c,
      )
  }
}

///|
/// [occur_glob_constr]
pub fn occur_glob_constr(id : String, c : GlobConstr) -> Bool {
  occur_glob_constr_aux(id, false, false, c)
}

///|
fn free_glob_vars_aux(
  bound : @sorted_set.SortedSet[String],
  vs : @sorted_set.SortedSet[String],
  c : GlobConstr,
) -> @sorted_set.SortedSet[String] {
  match c.get() {
    GVar(id) => if bound.contains(id) { vs } else { vs.insert(id) }
    _ =>
      fold_glob_constr_with_binders(
        (id, s : @sorted_set.SortedSet[String]) => s.insert(id),
        free_glob_vars_aux,
        bound,
        vs,
        c,
      )
  }
}

///|
/// [free_glob_vars]
pub fn free_glob_vars(rt : GlobConstr) -> @sorted_set.SortedSet[String] {
  free_glob_vars_aux(
    @sorted_set.SortedSet::empty(),
    @sorted_set.SortedSet::empty(),
    rt,
  )
}

///|
fn glob_visible_short_qualid_aux(
  acc : @sorted_set.SortedSet[String],
  c : GlobConstr,
) -> @sorted_set.SortedSet[String] raise {
  match c.get() {
    GRef(c, _) => {
      let qualid = @library.Nametab::shortest_qualid_of_global(
        force_short=true,
        @sorted_set.SortedSet::empty(),
        c,
      )
      let (dir, id) = @library.repr_qualid(qualid)
      if dir.is_empty() {
        acc.insert(id)
      } else {
        acc
      }
    }
    _ => fold_glob_constr(glob_visible_short_qualid_aux, acc, c)
  }
}

///|
/// [glob_visible_short_qualid]
pub fn glob_visible_short_qualid(
  c : GlobConstr,
) -> @sorted_set.SortedSet[String] raise {
  glob_visible_short_qualid_aux(@sorted_set.SortedSet::empty(), c)
}

///|
let warn_variable_collision_msg : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="variable-collision",
  category=@lib.CoreCategories::ltac(),
  name => {
    @lib.strbrk("Collision between bound variables of name ") + @lib.str(name)
  },
)

///|
/// [warn_variable_collision]
pub fn warn_variable_collision(
  loc? : @lib.Loc,
  id : String,
) -> Unit raise @lib.WarnError {
  warn_variable_collision_msg.warn(id, loc?)
}

///|
fn add_and_check_ident(
  id : String,
  set : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] raise @lib.WarnError {
  if set.contains(id) {
    warn_variable_collision(id)
  }
  set.insert(id)
}

///|
fn bound_glob_vars_aux(
  bound : Ref[@sorted_set.SortedSet[String]],
  c : GlobConstr,
) -> Unit raise @lib.WarnError {
  fold_glob_constr_with_binders(
    (id, _) => bound.val = add_and_check_ident(id, bound.val),
    (_, _, c) => bound_glob_vars_aux(bound, c),
    (),
    (),
    c,
  )
}

///|
/// [bound_glob_vars]
pub fn bound_glob_vars(
  rt : GlobConstr,
) -> @sorted_set.SortedSet[String] raise @lib.WarnError {
  let bound = Ref(@sorted_set.SortedSet::empty())
  bound_glob_vars_aux(bound, rt)
  bound.val
}

// Mapping of names in binders

///|
fn map_inpattern_binders(
  f : (@kernel.Name) -> @kernel.Name raise?,
  x : @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])],
) -> @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])] raise? {
  let (id, nal) = x.v
  let r = list_smart_map(f, nal)
  if physical_equal(r, nal) {
    x
  } else {
    @lib.CAst::make((id, r), loc?=x.loc)
  }
}

///|
fn map_tomatch_binders(
  f : (@kernel.Name) -> @kernel.Name raise?,
  x : TomatchTuple,
) -> TomatchTuple raise? {
  let (c, (na, inp)) = x
  let r = match inp {
    None => inp
    Some(p) => {
      let p2 = map_inpattern_binders(f, p)
      if physical_equal(p2, p) {
        inp
      } else {
        Some(p2)
      }
    }
  }
  if physical_equal(r, inp) {
    x
  } else {
    (c, (f(na), r))
  }
}

///|
fn map_cases_branch_binders(
  f : (@kernel.Name) -> @kernel.Name raise?,
  x : CasesClause,
) -> CasesClause raise? {
  // spiwack: not sure if I must do something with the list of idents.
  let (il, cll, rhs) = x.v
  let r = list_smart_map(cl => map_case_pattern_binders(f, cl), cll)
  if physical_equal(r, cll) {
    x
  } else {
    @lib.CAst::make((il, r, rhs), loc?=x.loc)
  }
}

///|
/// [map_pattern_binders f m c]: applies [f] to all the binding names in a
/// pattern-matching expression represented by its components [m] and [c].
pub fn map_pattern_binders(
  f : (@kernel.Name) -> @kernel.Name raise?,
  tomatch : @list.List[TomatchTuple],
  branches : @list.List[CasesClause],
) -> (@list.List[TomatchTuple], @list.List[CasesClause]) raise? {
  (
    list_smart_map(tm => map_tomatch_binders(f, tm), tomatch),
    list_smart_map(br => map_cases_branch_binders(f, br), branches),
  )
}

///|
/// [map_pattern f m c]: applies [f] to the return predicate and the
/// right-hand side of a pattern-matching expression.
pub fn map_pattern(
  f : (GlobConstr) -> GlobConstr raise?,
  tomatch : @list.List[TomatchTuple],
  branches : @list.List[CasesClause],
) -> (@list.List[TomatchTuple], @list.List[CasesClause]) raise? {
  (
    tomatch.map(tm => (f(tm.0), tm.1)),
    branches.map(br => {
      let (il, cll, rhs) = br.v
      @lib.CAst::make((il, cll, f(rhs)), loc?=br.loc)
    }),
  )
}

///|
/// [loc_of_glob_constr]
pub fn loc_of_glob_constr(c : GlobConstr) -> @lib.Loc? {
  c.loc
}

// Alpha-renaming

///|
fn collide_id(l : @list.List[(String, String)], id : String) -> Bool {
  l.any(p => id == p.0 || id == p.1)
}

///|
fn test_id(
  l : @list.List[(String, String)],
  id : String,
) -> Unit raise UnsoundRenaming {
  if collide_id(l, id) {
    raise UnsoundRenaming
  }
}

///|
fn test_na(
  l : @list.List[(String, String)],
  na : @kernel.Name,
) -> Unit raise UnsoundRenaming {
  match na {
    Name(id) => test_id(l, id)
    Anonymous => ()
  }
}

///|
fn remove_assoc(
  id : String,
  l : @list.List[(String, String)],
) -> @list.List[(String, String)] {
  match l {
    Empty => l
    More((a, b), tail=rest) =>
      if a == id {
        rest
      } else {
        remove_assoc(id, rest).prepend((a, b))
      }
  }
}

///|
fn update_subst(
  na : @kernel.Name,
  l : @list.List[(String, String)],
) -> (@kernel.Name, @list.List[(String, String)]) {
  let in_range = (id : String, l : @list.List[(String, String)]) => {
    l.any(p => id == p.1)
  }
  let l2 = match na {
    Name(id) => remove_assoc(id, l)
    Anonymous => l
  }
  match na {
    Name(id) =>
      if in_range(id, l2) {
        let id2 = @engine.next_ident_away_from(id, id2 => in_range(id2, l2))
        (Name(id2), l.prepend((id, id2)))
      } else {
        (na, l)
      }
    Anonymous => (na, l)
  }
}

///|
/// [rename_var]
pub fn rename_var(
  l : @list.List[(String, String)],
  id : String,
) -> String raise UnsoundRenaming {
  match l.lookup(id) {
    Some(id2) =>
      // Check that no other earlier binding hides the one found
      match l.find(p => p.1 == id2) {
        Some((id3, _)) => if id == id3 { id2 } else { raise UnsoundRenaming }
        None =>
          // [List.extract_first] raises Not_found, caught below
          if l.any(p => id == p.1) {
            raise UnsoundRenaming
          } else {
            id
          }
      }
    None => if l.any(p => id == p.1) { raise UnsoundRenaming } else { id }
  }
}

///|
/// [rename_glob_vars l c]: rename free variables using a renaming map;
/// fails with [UnsoundRenaming] if applying the renaming would introduce
/// collisions; inner alpha-conversion done only for forall, fun, let but
/// not for cases and fix.
pub fn rename_glob_vars(
  l : @list.List[(String, String)],
  c : GlobConstr,
) -> GlobConstr raise UnsoundRenaming {
  let ren = (x : GlobConstr) => rename_glob_vars(l, x)
  let ren_opt = (o : GlobConstr?) => {
    match o {
      None => None
      Some(x) => Some(ren(x))
    }
  }
  dast_map_eager(
    r => {
      match r {
        GVar(id) => {
          let id2 = rename_var(l, id)
          if physical_equal(id, id2) {
            r
          } else {
            GVar(id2)
          }
        }
        GRef(VarRef(id), _) =>
          if l.any(p => id == p.1) {
            raise UnsoundRenaming
          } else {
            r
          }
        GProd(na, r, bk, t, c) => {
          let (na2, l2) = update_subst(na, l)
          GProd(na2, r, bk, ren(t), rename_glob_vars(l2, c))
        }
        GLambda(na, r, bk, t, c) => {
          let (na2, l2) = update_subst(na, l)
          GLambda(na2, r, bk, ren(t), rename_glob_vars(l2, c))
        }
        GLetIn(na, r, b, t, c) => {
          let (na2, l2) = update_subst(na, l)
          GLetIn(na2, r, ren(b), ren_opt(t), rename_glob_vars(l2, c))
        }
        // Lazy strategy: we fail if a collision with renaming occurs, rather
        // than renaming further
        GCases(ci, po, tomatchl, cls) => {
          let test_pred_pat = (x : PredicatePattern) => {
            let (na, ino) = x
            test_na(l, na)
            match ino {
              None => ()
              Some({ v: (_, nal), .. }) => nal.each(na => test_na(l, na))
            }
          }
          let test_clause = (idl : @list.List[String]) => {
            idl.each(id => test_id(l, id))
          }
          let po = ren_opt(po)
          let tomatchl = tomatchl.map(t => {
            let (tm, x) = t
            test_pred_pat(x)
            (ren(tm), x)
          })
          let cls = cls.map(cl => {
            let (idl, p, c) = cl.v
            test_clause(idl)
            @lib.CAst::make((idl, p, ren(c)), loc?=cl.loc)
          })
          GCases(ci, po, tomatchl, cls)
        }
        GLetTuple(nal, (na, po), c, b) => {
          nal.prepend(na).each(na => test_na(l, na))
          GLetTuple(nal, (na, ren_opt(po)), ren(c), ren(b))
        }
        GIf(c, (na, po), b1, b2) => {
          test_na(l, na)
          GIf(ren(c), (na, ren_opt(po)), ren(b1), ren(b2))
        }
        GRec(k, idl, decls, bs, ts) => {
          idl.each(id => test_id(l, id))
          let decls = decls.map(dl => {
            dl.map(d => {
              let (na, r, k, bbd, bty) = d
              test_na(l, na)
              (na, r, k, ren_opt(bbd), ren(bty))
            })
          })
          GRec(k, idl, decls, bs.map(ren), ts.map(ren))
        }
        _ => map_glob_constr(ren, c).get()
      }
    },
    c,
  )
}

// Conversion from glob_constr to cases pattern, if possible

///|
fn is_gvar(id : String, c : GlobConstr) -> Bool {
  match c.get() {
    GVar(id2) => id == id2
    _ => false
  }
}

///|
/// [cases_pattern_of_glob_constr env na c]: conversion from glob_constr to
/// cases pattern, taking the current alias as parameter. Raises [NotFound]
/// if the translation is impossible.
pub fn cases_pattern_of_glob_constr(
  env : @kernel.Env,
  na : @kernel.Name,
  c : GlobConstr,
) -> CasesPattern raise @library.NotFound {
  dast_map_eager(
    x => {
      match x {
        GVar(id) =>
          match na {
            // Unable to manage the presence of both an alias and a variable
            Name(_) => raise @library.NotFound
            Anonymous => PatVar(Name(id))
          }
        GHole(_) => PatVar(na)
        // XXX does this really make sense?
        GGenarg(_) => PatVar(na)
        GRef(VarRef(id), _) => PatVar(Name(id))
        GRef(ConstructRef(cstr), _) => PatCstr(cstr, @list.List([]), na)
        GApp(c, l) =>
          match c.get() {
            GRef(ConstructRef(cstr), _) => {
              let nparams = inductive_nparams(env, cstr.ind)
              let l = l.drop(nparams)
              PatCstr(
                cstr,
                l.map(x => cases_pattern_of_glob_constr(env, Anonymous, x)),
                na,
              )
            }
            _ => raise @library.NotFound
          }
        // A canonical encoding of aliases
        GLetIn(Name(id) as na2, _, b, None, e) if is_gvar(id, e) &&
          na is Anonymous => cases_pattern_of_glob_constr(env, na2, b).get()
        _ => raise @library.NotFound
      }
    },
    c,
  )
}

///|
/// Keep only patterns which are not bound to local definitions.
fn drop_local_defs(
  params : @kernel.RelContext,
  decls : @kernel.RelContext,
  args : @list.List[CasesPattern],
) -> @list.List[CasesPattern] raise @library.NotFound {
  // [decls] oldest first, without the parameters
  let decls = @list.List(decls.oldest_first()).drop(params.length())
  fn aux(
    decls : @list.List[@kernel.RelDecl],
    args : @list.List[CasesPattern],
  ) -> @list.List[CasesPattern] raise @library.NotFound {
    match (decls, args) {
      (Empty, Empty) => @list.List([])
      (More(LocalDef(_), tail=decls), More(pat, tail=args)) =>
        match pat.get() {
          PatVar(Anonymous) => aux(decls, args)
          // The pattern is used, one cannot drop it
          _ => raise @library.NotFound
        }
      (More(LocalAssum(_), tail=decls), More(a, tail=args)) =>
        aux(decls, args).prepend(a)
      _ => abort("Assert_failure: Glob_ops.drop_local_defs")
    }
  }

  aux(decls, args)
}

///|
/// [add_patterns_for_params_remove_local_defs]
pub fn add_patterns_for_params_remove_local_defs(
  env : @kernel.Env,
  cstr : @kernel.Constructor,
  l : @list.List[CasesPattern],
) -> @list.List[CasesPattern] raise @library.NotFound {
  let (mib, mip) = @kernel.lookup_mind_specif(env, cstr.ind)
  let j = cstr.idx
  let nparams = mib.mind_nparams
  let l = if mip.mind_consnrealdecls[j - 1] == mip.mind_consnrealargs[j - 1] {
    // Optimisation
    l
  } else {
    let (ctx, _) = mip.mind_nf_lc[j - 1]
    drop_local_defs(mib.mind_params_ctxt, ctx, l)
  }
  let mut res = l
  for _ in 0..<nparams {
    res = res.prepend(@lib.DAst::make(PatVar(Anonymous)))
  }
  res
}

///|
fn add_alias(
  loc : @lib.Loc?,
  na : @kernel.Name,
  c : GlobConstrR,
) -> GlobConstrR {
  match na {
    Anonymous => c
    Name(id) =>
      GLetIn(
        na,
        None,
        @lib.DAst::make(c, loc?),
        None,
        @lib.DAst::make(GVar(id), loc?),
      )
  }
}

///|
/// Turn a closed cases pattern into a glob_constr.
fn glob_constr_of_cases_pattern_aux(
  env : @kernel.Env,
  isclosed : Bool,
  x : CasesPattern,
) -> GlobConstr raise @library.NotFound {
  dast_map_with_loc_eager(
    (loc, p) => {
      match p {
        PatCstr(cstr, Empty, na) =>
          add_alias(loc, na, GRef(ConstructRef(cstr), None))
        PatCstr(cstr, l, na) => {
          let ref_ = @lib.DAst::make(GRef(ConstructRef(cstr), None), loc?)
          let l = add_patterns_for_params_remove_local_defs(env, cstr, l)
          add_alias(
            loc,
            na,
            GApp(
              ref_,
              l.map(p => glob_constr_of_cases_pattern_aux(env, isclosed, p)),
            ),
          )
        }
        PatVar(Name(id)) if !isclosed => GVar(id)
        PatVar(Anonymous) if !isclosed =>
          GHole(
            GQuestionMark({
              ..@engine.default_question_mark,
              qm_obligation: Define(false),
            }),
          )
        _ => raise @library.NotFound
      }
    },
    x,
  )
}

///|
/// [glob_constr_of_closed_cases_pattern]
pub fn glob_constr_of_closed_cases_pattern(
  env : @kernel.Env,
  p : CasesPattern,
) -> (@kernel.Name, GlobConstr) raise @library.NotFound {
  match p.get() {
    PatCstr(cstr, l, na) => {
      let loc = p.loc
      (
        na,
        glob_constr_of_cases_pattern_aux(
          env,
          true,
          @lib.DAst::make(PatCstr(cstr, l, Anonymous), loc?),
        ),
      )
    }
    _ => raise @library.NotFound
  }
}

///|
/// [glob_constr_of_cases_pattern]: a canonical encoding of cases pattern
/// into constr such that composed with [cases_pattern_of_glob_constr
/// Anonymous] gives identity.
pub fn glob_constr_of_cases_pattern(
  env : @kernel.Env,
  p : CasesPattern,
) -> GlobConstr raise @library.NotFound {
  glob_constr_of_cases_pattern_aux(env, false, p)
}

///|
/// [kind_of_glob_kind]
pub fn kind_of_glob_kind(k : @engine.GlobEvarKind) -> @engine.EvarKind {
  match k {
    GImplicitArg(gr, p, b) => ImplicitArg(gr, p, b)
    GBinderType(na) => BinderType(na)
    GNamedHole(_, id) => NamedHole(id)
    GQuestionMark(qm) => QuestionMark(qm)
    GCasesType => CasesType(false)
    GInternalHole => InternalHole
    GImpossibleCase => ImpossibleCase
  }
}

///|
/// [naming_of_glob_kind]
pub fn naming_of_glob_kind(
  k : @engine.GlobEvarKind,
) -> @engine.IntroPatternNamingExpr {
  match k {
    GNamedHole(true, id) => IntroFresh(id)
    GNamedHole(false, id) => IntroIdentifier(id)
    _ => IntroAnonymous
  }
}

///|
/// [empty_lvar]
pub let empty_lvar : LtacVarMap = {
  ltac_constrs: @sorted_map.SortedMap::empty(),
  ltac_uconstrs: @sorted_map.SortedMap::empty(),
  ltac_idents: @sorted_map.SortedMap::empty(),
  ltac_genargs: @sorted_map.SortedMap::empty(),
}
