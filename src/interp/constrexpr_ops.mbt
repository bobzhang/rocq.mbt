// Port of interp/constrexpr_ops.ml: utilities on [constr_expr] (equalities,
// locations, smart constructors, destructors, folds and maps).
//
// Deviations:
// * Names: the camel-case OCaml names become snake case, as elsewhere in
//   the port ([Glob_ops.mkGApp] is [mk_gapp]): [expr_Type_sort] ->
//   [expr_type_sort], [expr_Univ_sort] -> [expr_univ_sort],
//   [expr_SProp_sort] -> [expr_sprop_sort], [expr_Prop_sort] ->
//   [expr_prop_sort], [expr_Set_sort] -> [expr_set_sort], [mkIdentC] ->
//   [mk_ident_c], [mkRefC] -> [mk_ref_c], [mkCastC] -> [mk_cast_c],
//   [mkLambdaC] -> [mk_lambda_c], [mkLetInC] -> [mk_let_in_c], [mkProdC] ->
//   [mk_prod_c], [mkAppC] -> [mk_app_c], [mkLambdaCN] -> [mk_lambda_cn],
//   [mkProdCN] -> [mk_prod_cn], [mkCLambdaN] -> [mk_clambda_n],
//   [mkCProdN] -> [mk_cprod_n], [mkCPatOr] -> [mk_cpat_or],
//   [mkAppPattern] -> [mk_app_pattern], [isCSort] -> [is_csort]. The
//   uncurried tuple arguments of [mkCastC], [mkLambdaC], [mkLetInC],
//   [mkProdC] and [mkAppC] are separate parameters.
// * The [EqGen] functor is a family of private functions [cops_gen_*]
//   taking the two "recursive" equalities ([ce] for terms, [cp] for
//   patterns) as arguments, used exactly where the functor body uses
//   [A.constr_expr_eq] / [A.cases_pattern_expr_eq] (the functor's own
//   [cases_pattern_expr_eq] shadows [A]'s after its definition).
//   [include Eq] only exports [constr_expr_eq] and [local_binder_eq]
//   through the .mli; [Eq.cases_pattern_expr_eq] is the private
//   [cops_cases_pattern_expr_eq]. [constr_expr_eq_gen] (the one-argument
//   version exported by the .mli) and the generic equalities are [raise?]
//   in their callbacks (PORTING.md "Higher-order functions").
// * [Notationextern.notation_eq] / [notation_with_optional_scope_eq] are
//   structural; the derived [Eq] of [Notation] /
//   [NotationWithOptionalScope] is used instead (no dependency on
//   notationextern.mbt).
// * [is_constructor] (private, defined below with smartlocate's
//   [global_of_extended_global]) returns [false] when
//   [Nametab.locate_extended] raises [@library.NotFound] ([Not_found]), as
//   OCaml does. It must not raise (it is called from the error-polymorphic
//   traversals): any other error of [locate_extended] (a deprecation warning
//   turned into an error) is an [abort]. The functions that call it,
//   directly or through [cases_pattern_fold_names] /
//   [fold_map_cases_pattern], are in constrexpr_ops_part2.mbt.
// * [assert false] (local binders with an empty name list, pattern
//   binders in [names_of_local_binders], binders in coerced notations,
//   [List.nth] failure in [expand_notation_string]) is [abort].
// * [List.sort] in [locs_of_notation] is a stable insertion sort.

// ---------------------------------------------------------------------------
// Generic helpers (Util)

///|
fn[A] cops_list_equal(
  f : (A, A) -> Bool raise?,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool raise? {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(x, tail=l1), More(y, tail=l2)) =>
      f(x, y) && cops_list_equal(f, l1, l2)
    _ => false
  }
}

///|
fn[A] cops_option_equal(
  f : (A, A) -> Bool raise?,
  o1 : A?,
  o2 : A?,
) -> Bool raise? {
  match (o1, o2) {
    (None, None) => true
    (Some(x), Some(y)) => f(x, y)
    _ => false
  }
}

///|
fn[A] cops_array_equal(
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
/// [List.fold_left_map]
fn[A, B, C] cops_list_fold_left_map(
  f : (A, B) -> (A, C) raise?,
  acc : A,
  l : @list.List[B],
) -> (A, @list.List[C]) raise? {
  let res = []
  let mut acc = acc
  for x in l {
    let (acc2, y) = f(acc, x)
    acc = acc2
    res.push(y)
  }
  (acc, @list.List(res))
}

///|
/// [Names.lident_eq]
fn cops_lident_eq(i1 : @lib.CAst[String], i2 : @lib.CAst[String]) -> Bool {
  i1.v == i2.v
}

///|
/// [CAst.eq Name.equal]
fn cops_lname_eq(
  n1 : @lib.CAst[@kernel.Name],
  n2 : @lib.CAst[@kernel.Name],
) -> Bool {
  n1.v == n2.v
}

// ---------------------------------------------------------------------------
// Universes

///|
/// [expr_Type_sort]
pub let expr_type_sort : SortExpr = (None, UAnonymous(rigid=UnivRigid))

///|
/// [expr_Univ_sort]
pub let expr_univ_sort : SortExpr = (
  Some(CQAnon(None)),
  UAnonymous(rigid=UnivRigid),
)

///|
/// [expr_SProp_sort]
pub let expr_sprop_sort : SortExpr = (None, UNamed(@list.List([(CSProp, 0)])))

///|
/// [expr_Prop_sort]
pub let expr_prop_sort : SortExpr = (None, UNamed(@list.List([(CProp, 0)])))

///|
/// [expr_Set_sort]
pub let expr_set_sort : SortExpr = (None, UNamed(@list.List([(CSet, 0)])))

///|
/// [sort_name_expr_eq]
pub fn sort_name_expr_eq(c1 : SortNameExpr, c2 : SortNameExpr) -> Bool {
  match (c1, c2) {
    (CSProp, CSProp) | (CProp, CProp) | (CSet, CSet) => true
    (CType(q1), CType(q2)) => @library.qualid_eq(q1, q2)
    (CRawType(u1), CRawType(u2)) => u1 == u2
    _ => false
  }
}

///|
/// [quality_expr_eq]
fn cops_quality_expr_eq(c1 : QualityExpr, c2 : QualityExpr) -> Bool {
  match (c1, c2) {
    (CQVar(q1), CQVar(q2)) => @library.qualid_eq(q1, q2)
    (CQAnon(_), CQAnon(_)) => true
    (CRawQuality(q1), CRawQuality(q2)) => q1 == q2
    (CQConstant(q1), CQConstant(q2)) => q1 == q2
    _ => false
  }
}

///|
/// [relevance_expr_eq]
fn cops_relevance_expr_eq(a : RelevanceExpr, b : RelevanceExpr) -> Bool {
  match (a, b) {
    (CRelevant, CRelevant) | (CIrrelevant, CIrrelevant) => true
    (CRelevanceVar(q1), CRelevanceVar(q2)) => cops_quality_expr_eq(q1, q2)
    _ => false
  }
}

///|
/// [relevance_info_expr_eq]
pub fn relevance_info_expr_eq(
  a : RelevanceInfoExpr,
  b : RelevanceInfoExpr,
) -> Bool {
  cops_option_equal(cops_relevance_expr_eq, a, b)
}

///|
/// [univ_level_expr_eq]
pub fn univ_level_expr_eq(u1 : UnivLevelExpr, u2 : UnivLevelExpr) -> Bool {
  @pretyping.glob_sort_gen_eq(sort_name_expr_eq, u1, u2)
}

///|
/// [sort_expr_eq]
pub fn sort_expr_eq(s1 : SortExpr, s2 : SortExpr) -> Bool {
  let (q1, l1) = s1
  let (q2, l2) = s2
  cops_option_equal(cops_quality_expr_eq, q1, q2) &&
  @pretyping.glob_sort_gen_eq(
    (x, y) => {
      cops_list_equal(
        (a : (SortNameExpr, Int32), b : (SortNameExpr, Int32)) => {
          sort_name_expr_eq(a.0, b.0) && a.1 == b.1
        },
        x,
        y,
      )
    },
    l1,
    l2,
  )
}

///|
/// [instance_expr_eq]
fn cops_instance_expr_eq(i1 : InstanceExpr, i2 : InstanceExpr) -> Bool {
  cops_list_equal(
    cops_quality_expr_eq,
    i1.univannot_qualities,
    i2.univannot_qualities,
  ) &&
  cops_list_equal(univ_level_expr_eq, i1.univannot_levels, i2.univannot_levels) &&
  i1.univannot_extensible_qualities == i2.univannot_extensible_qualities &&
  i1.univannot_extensible_levels == i2.univannot_extensible_levels
}

// ---------------------------------------------------------------------------
// For binders parsing

///|
/// [binder_kind_eq]
pub fn binder_kind_eq(b1 : BinderKind, b2 : BinderKind) -> Bool {
  match (b1, b2) {
    (Default(bk1), Default(bk2)) => @pretyping.binding_kind_eq(bk1, bk2)
    (Generalized(ck1, b1), Generalized(ck2, b2)) =>
      @pretyping.binding_kind_eq(ck1, ck2) && (if b1 { b2 } else { !b2 })
    _ => false
  }
}

///|
/// [default_binder_kind]
pub let default_binder_kind : BinderKind = Default(Explicit)

///|
/// [names_of_local_assums]
pub fn names_of_local_assums(
  bl : @list.List[LocalBinderExpr],
) -> @list.List[@lib.CAst[@kernel.Name]] {
  bl
  .map(b => {
    match b {
      CLocalAssum(l, _, _, _) => l
      _ => @list.List([])
    }
  })
  .flatten()
}

///|
/// [names_of_local_binders]
pub fn names_of_local_binders(
  bl : @list.List[LocalBinderExpr],
) -> @list.List[@lib.CAst[@kernel.Name]] {
  bl
  .map(b => {
    match b {
      CLocalAssum(l, _, _, _) => l
      CLocalDef(l, _, _, _) => @list.List::singleton(l)
      CLocalPattern(_) =>
        abort("Anomaly: names_of_local_binders: pattern binder (assert false)")
    }
  })
  .flatten()
}

// ---------------------------------------------------------------------------
// Functions on constr_expr

///|
/// [prim_token_eq]. Note: redundant Number representations, such as -0 and
/// +0 (and others), are considered different here.
fn cops_prim_token_eq(t1 : PrimToken, t2 : PrimToken) -> Bool {
  match (t1, t2) {
    (Number(n1), Number(n2)) => signed_equal(n1, n2)
    (String(s1), String(s2)) => s1 == s2
    _ => false
  }
}

///|
/// [explicitation_eq]
pub fn explicitation_eq(pos1 : Explicitation, pos2 : Explicitation) -> Bool {
  match (pos1, pos2) {
    (ExplByName(id1), ExplByName(id2)) => id1 == id2
    (ExplByPos(n1), ExplByPos(n2)) => n1 == n2
    _ => false
  }
}

// --- EqGen functor ([ce] = A.constr_expr_eq, [cp] = A.cases_pattern_expr_eq)

///|
/// [EqGen(A).local_binder_eq]
fn cops_gen_local_binder_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  l1 : LocalBinderExpr,
  l2 : LocalBinderExpr,
) -> Bool raise? {
  match (l1, l2) {
    (CLocalDef(n1, _, e1, t1), CLocalDef(n2, _, e2, t2)) =>
      cops_lname_eq(n1, n2) && ce(e1, e2) && cops_option_equal(ce, t1, t2)
    // Don't care about the metadata
    (CLocalAssum(n1, _, _, e1), CLocalAssum(n2, _, _, e2)) =>
      cops_list_equal(cops_lname_eq, n1, n2) && ce(e1, e2)
    _ => false
  }
}

///|
/// [EqGen(A).kinded_cases_pattern_expr_eq]
fn cops_gen_kinded_cases_pattern_expr_eq(
  cp : (CasesPatternExpr, CasesPatternExpr) -> Bool raise?,
  k1 : KindedCasesPatternExpr,
  k2 : KindedCasesPatternExpr,
) -> Bool raise? {
  let (p1, bk1) = k1
  let (p2, bk2) = k2
  cp(p1, p2) && @pretyping.binding_kind_eq(bk1, bk2)
}

///|
/// [EqGen(A).notation_arg_kind_eq]
fn cops_gen_notation_arg_kind_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  cp : (CasesPatternExpr, CasesPatternExpr) -> Bool raise?,
  a1 : NotationArgKind[
    ConstrExpr,
    KindedCasesPatternExpr,
    @list.List[LocalBinderExpr],
  ],
  a2 : NotationArgKind[
    ConstrExpr,
    KindedCasesPatternExpr,
    @list.List[LocalBinderExpr],
  ],
) -> Bool raise? {
  match (a1, a2) {
    (NtnTypeArgConstr(a1), NtnTypeArgConstr(a2)) => ce(a1, a2)
    (NtnTypeArgPattern(b1), NtnTypeArgPattern(b2)) =>
      cops_gen_kinded_cases_pattern_expr_eq(cp, b1, b2)
    (NtnTypeArgBinders(bll1), NtnTypeArgBinders(bll2)) =>
      cops_list_equal((x, y) => cops_gen_local_binder_eq(ce, x, y), bll1, bll2)
    _ => false
  }
}

///|
/// [EqGen(A).notation_arg_type_eq]
fn cops_gen_notation_arg_type_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  cp : (CasesPatternExpr, CasesPatternExpr) -> Bool raise?,
  a1 : NotationArgTypeExpr,
  a2 : NotationArgTypeExpr,
) -> Bool raise? {
  match (a1, a2) {
    (NtnTypeArg(v1), NtnTypeArg(v2)) =>
      cops_gen_notation_arg_kind_eq(ce, cp, v1, v2)
    (NtnTypeArgList(l1), NtnTypeArgList(l2)) =>
      cops_list_equal(
        (x, y) => cops_gen_notation_arg_type_eq(ce, cp, x, y),
        l1,
        l2,
      )
    (NtnTypeArgTuple(l1), NtnTypeArgTuple(l2)) =>
      cops_list_equal(
        (x, y) => cops_gen_notation_arg_type_eq(ce, cp, x, y),
        l1,
        l2,
      )
    _ => false
  }
}

///|
/// [EqGen(A).notation_substitution_eq]
fn cops_gen_notation_substitution_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  cp : (CasesPatternExpr, CasesPatternExpr) -> Bool raise?,
  s1 : NotationSubstitution,
  s2 : NotationSubstitution,
) -> Bool raise? {
  cops_list_equal((x, y) => cops_gen_notation_arg_type_eq(ce, cp, x, y), s1, s2)
}

///|
/// [EqGen(A).cases_pattern_expr_eq] (recursive on itself).
fn cops_gen_cases_pattern_expr_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  cp : (CasesPatternExpr, CasesPatternExpr) -> Bool raise?,
  p1 : CasesPatternExpr,
  p2 : CasesPatternExpr,
) -> Bool raise? {
  if physical_equal(p1.v, p2.v) {
    return true
  }
  match (p1.v, p2.v) {
    (CPatAlias(a1, i1), CPatAlias(a2, i2)) =>
      cops_lname_eq(i1, i2) && cops_gen_cases_pattern_expr_eq(ce, cp, a1, a2)
    (CPatCstr(c1, a1, b1), CPatCstr(c2, a2, b2)) =>
      @library.qualid_eq(c1, c2) &&
      cops_option_equal(
        (x, y) => {
          cops_list_equal(
            (p, q) => cops_gen_cases_pattern_expr_eq(ce, cp, p, q),
            x,
            y,
          )
        },
        a1,
        a2,
      ) &&
      cops_list_equal(
        (p, q) => cops_gen_cases_pattern_expr_eq(ce, cp, p, q),
        b1,
        b2,
      )
    (CPatAtom(r1), CPatAtom(r2)) =>
      cops_option_equal(@library.qualid_eq, r1, r2)
    (CPatOr(a1), CPatOr(a2)) =>
      cops_list_equal(
        (p, q) => cops_gen_cases_pattern_expr_eq(ce, cp, p, q),
        a1,
        a2,
      )
    (CPatNotation(inscope1, n1, s1, l1), CPatNotation(inscope2, n2, s2, l2)) =>
      inscope1 == inscope2 &&
      n1 == n2 &&
      cops_gen_notation_substitution_eq(ce, cp, s1, s2) &&
      cops_list_equal(
        (p, q) => cops_gen_cases_pattern_expr_eq(ce, cp, p, q),
        l1,
        l2,
      )
    (CPatPrim(i1), CPatPrim(i2)) => cops_prim_token_eq(i1, i2)
    (CPatRecord(l1), CPatRecord(l2)) =>
      cops_list_equal(
        (
          x : (@library.Qualid, CasesPatternExpr),
          y : (@library.Qualid, CasesPatternExpr),
        ) => {
          @library.qualid_eq(x.0, y.0) &&
          cops_gen_cases_pattern_expr_eq(ce, cp, x.1, y.1)
        },
        l1,
        l2,
      )
    (CPatDelimiters(depth1, s1, e1), CPatDelimiters(depth2, s2, e2)) =>
      depth1 == depth2 &&
      s1 == s2 &&
      cops_gen_cases_pattern_expr_eq(ce, cp, e1, e2)
    _ => false
  }
}

///|
/// [EqGen(A).args_eq]
fn cops_gen_args_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  x1 : (ConstrExpr, @lib.CAst[Explicitation]?),
  x2 : (ConstrExpr, @lib.CAst[Explicitation]?),
) -> Bool raise? {
  let (a1, e1) = x1
  let (a2, e2) = x2
  cops_option_equal(
    (p : @lib.CAst[Explicitation], q : @lib.CAst[Explicitation]) => {
      explicitation_eq(p.v, q.v)
    },
    e1,
    e2,
  ) &&
  ce(a1, a2)
}

///|
/// [EqGen(A).case_expr_eq]
fn cops_gen_case_expr_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  cp : (CasesPatternExpr, CasesPatternExpr) -> Bool raise?,
  x1 : CaseExpr,
  x2 : CaseExpr,
) -> Bool raise? {
  let (e1, n1, p1) = x1
  let (e2, n2, p2) = x2
  ce(e1, e2) &&
  cops_option_equal(cops_lname_eq, n1, n2) &&
  cops_option_equal(
    (p, q) => cops_gen_cases_pattern_expr_eq(ce, cp, p, q),
    p1,
    p2,
  )
}

///|
/// [EqGen(A).branch_expr_eq]
fn cops_gen_branch_expr_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  cp : (CasesPatternExpr, CasesPatternExpr) -> Bool raise?,
  b1 : BranchExpr,
  b2 : BranchExpr,
) -> Bool raise? {
  let (p1, e1) = b1.v
  let (p2, e2) = b2.v
  cops_list_equal(
    (x, y) => {
      cops_list_equal(
        (p, q) => cops_gen_cases_pattern_expr_eq(ce, cp, p, q),
        x,
        y,
      )
    },
    p1,
    p2,
  ) &&
  ce(e1, e2)
}

///|
/// [EqGen(A).recursion_order_expr_eq_r]
fn cops_gen_recursion_order_expr_eq_r(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  r1 : FixpointOrderExprR,
  r2 : FixpointOrderExprR,
) -> Bool raise? {
  match (r1, r2) {
    (CStructRec(i1), CStructRec(i2)) => cops_lident_eq(i1, i2)
    (CWfRec(_, e1), CWfRec(_, e2)) => ce(e1, e2)
    (CMeasureRec(i1, e1, o1), CMeasureRec(i2, e2, o2)) =>
      cops_option_equal(cops_lident_eq, i1, i2) &&
      ce(e1, e2) &&
      cops_option_equal(ce, o1, o2)
    _ => false
  }
}

///|
/// [EqGen(A).recursion_order_expr_eq]
fn cops_gen_recursion_order_expr_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  r1 : FixpointOrderExpr,
  r2 : FixpointOrderExpr,
) -> Bool raise? {
  cops_gen_recursion_order_expr_eq_r(ce, r1.v, r2.v)
}

///|
/// [EqGen(A).fix_expr_eq]
fn cops_gen_fix_expr_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  f1 : FixExpr,
  f2 : FixExpr,
) -> Bool raise? {
  let (id1, _, r1, bl1, a1, b1) = f1
  let (id2, _, r2, bl2, a2, b2) = f2
  cops_lident_eq(id1, id2) &&
  cops_option_equal(
    (x, y) => cops_gen_recursion_order_expr_eq(ce, x, y),
    r1,
    r2,
  ) &&
  cops_list_equal((x, y) => cops_gen_local_binder_eq(ce, x, y), bl1, bl2) &&
  ce(a1, a2) &&
  ce(b1, b2)
}

///|
/// [EqGen(A).cofix_expr_eq]
fn cops_gen_cofix_expr_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  f1 : CofixExpr,
  f2 : CofixExpr,
) -> Bool raise? {
  let (id1, _, bl1, a1, b1) = f1
  let (id2, _, bl2, a2, b2) = f2
  cops_lident_eq(id1, id2) &&
  cops_list_equal((x, y) => cops_gen_local_binder_eq(ce, x, y), bl1, bl2) &&
  ce(a1, a2) &&
  ce(b1, b2)
}

///|
/// [EqGen(A).instance_eq]
fn cops_gen_instance_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  i1 : (@lib.CAst[String], ConstrExpr),
  i2 : (@lib.CAst[String], ConstrExpr),
) -> Bool raise? {
  let (x1, c1) = i1
  let (x2, c2) = i2
  x1.v == x2.v && ce(c1, c2)
}

///|
/// [EqGen(A).constr_expr_eq] (not recursive: subterms are compared with
/// [ce]).
fn cops_gen_constr_expr_eq(
  ce : (ConstrExpr, ConstrExpr) -> Bool raise?,
  cp : (CasesPatternExpr, CasesPatternExpr) -> Bool raise?,
  e1 : ConstrExpr,
  e2 : ConstrExpr,
) -> Bool raise? {
  if physical_equal(e1.v, e2.v) {
    return true
  }
  match (e1.v, e2.v) {
    (CRef(r1, u1), CRef(r2, u2)) =>
      @library.qualid_eq(r1, r2) &&
      cops_option_equal(cops_instance_expr_eq, u1, u2)
    (CFix(id1, fl1), CFix(id2, fl2)) =>
      cops_lident_eq(id1, id2) &&
      cops_list_equal((x, y) => cops_gen_fix_expr_eq(ce, x, y), fl1, fl2)
    (CCoFix(id1, fl1), CCoFix(id2, fl2)) =>
      cops_lident_eq(id1, id2) &&
      cops_list_equal((x, y) => cops_gen_cofix_expr_eq(ce, x, y), fl1, fl2)
    (CProdN(bl1, a1), CProdN(bl2, a2)) =>
      cops_list_equal((x, y) => cops_gen_local_binder_eq(ce, x, y), bl1, bl2) &&
      ce(a1, a2)
    (CLambdaN(bl1, a1), CLambdaN(bl2, a2)) =>
      cops_list_equal((x, y) => cops_gen_local_binder_eq(ce, x, y), bl1, bl2) &&
      ce(a1, a2)
    (CLetIn(na1, a1, t1, b1), CLetIn(na2, a2, t2, b2)) =>
      cops_lname_eq(na1, na2) &&
      ce(a1, a2) &&
      cops_option_equal(ce, t1, t2) &&
      ce(b1, b2)
    (CAppExpl((r1, u1), al1), CAppExpl((r2, u2), al2)) =>
      @library.qualid_eq(r1, r2) &&
      cops_option_equal(cops_instance_expr_eq, u1, u2) &&
      cops_list_equal(ce, al1, al2)
    (CApp(e1, al1), CApp(e2, al2)) =>
      ce(e1, e2) &&
      cops_list_equal((x, y) => cops_gen_args_eq(ce, x, y), al1, al2)
    (CProj(e1, (p1, u1), al1, c1), CProj(e2, (p2, u2), al2, c2)) =>
      e1 == e2 &&
      @library.qualid_eq(p1, p2) &&
      cops_option_equal(cops_instance_expr_eq, u1, u2) &&
      cops_list_equal((x, y) => cops_gen_args_eq(ce, x, y), al1, al2) &&
      ce(c1, c2)
    (CRecord(def1, l1), CRecord(def2, l2)) =>
      cops_option_equal(ce, def1, def2) &&
      cops_list_equal(
        (x : (@library.Qualid, ConstrExpr), y : (@library.Qualid, ConstrExpr)) => {
          @library.qualid_eq(x.0, y.0) && ce(x.1, y.1)
        },
        l1,
        l2,
      )
    // Don't care about the case_style
    (CCases(_, r1, a1, brl1), CCases(_, r2, a2, brl2)) =>
      cops_option_equal(ce, r1, r2) &&
      cops_list_equal((x, y) => cops_gen_case_expr_eq(ce, cp, x, y), a1, a2) &&
      cops_list_equal(
        (x, y) => cops_gen_branch_expr_eq(ce, cp, x, y),
        brl1,
        brl2,
      )
    (CLetTuple(n1, (m1, e1), t1, b1), CLetTuple(n2, (m2, e2), t2, b2)) =>
      cops_list_equal(cops_lname_eq, n1, n2) &&
      cops_option_equal(cops_lname_eq, m1, m2) &&
      cops_option_equal(ce, e1, e2) &&
      ce(t1, t2) &&
      ce(b1, b2)
    (CIf(e1, (n1, r1), t1, f1), CIf(e2, (n2, r2), t2, f2)) =>
      ce(e1, e2) &&
      cops_option_equal(cops_lname_eq, n1, n2) &&
      cops_option_equal(ce, r1, r2) &&
      ce(t1, t2) &&
      ce(f1, f2)
    (CHole(_), CHole(_)) => true
    (CGenarg(_) | CGenargGlob(_), CGenarg(_) | CGenargGlob(_)) => true
    (CPatVar(i1), CPatVar(i2)) => i1 == i2
    (CEvar(id1, c1), CEvar(id2, c2)) =>
      id1.v == id2.v &&
      cops_list_equal((x, y) => cops_gen_instance_eq(ce, x, y), c1, c2)
    (CSort(s1), CSort(s2)) => sort_expr_eq(s1, s2)
    (CCast(c1, k1, t1), CCast(c2, k2, t2)) =>
      ce(c1, c2) &&
      cops_option_equal(@pretyping.cast_kind_eq, k1, k2) &&
      ce(t1, t2)
    (CNotation(inscope1, n1, s1), CNotation(inscope2, n2, s2)) =>
      inscope1 == inscope2 &&
      n1 == n2 &&
      cops_gen_notation_substitution_eq(ce, cp, s1, s2)
    (CPrim(i1), CPrim(i2)) => cops_prim_token_eq(i1, i2)
    (CGeneralization(bk1, e1), CGeneralization(bk2, e2)) =>
      @pretyping.binding_kind_eq(bk1, bk2) && ce(e1, e2)
    (CDelimiters(depth1, s1, e1), CDelimiters(depth2, s2, e2)) =>
      depth1 == depth2 && s1 == s2 && ce(e1, e2)
    (CArray(u1, t1, def1, ty1), CArray(u2, t2, def2, ty2)) =>
      cops_array_equal(ce, t1, t2) &&
      ce(def1, def2) &&
      ce(ty1, ty2) &&
      cops_option_equal(cops_instance_expr_eq, u1, u2)
    _ => false
  }
}

// --- [module Eq = EqGen(...)] and [include Eq]

///|
/// [constr_expr_eq]: equality on [constr_expr]. This is a syntactical one,
/// which is oblivious to some parsing details, including locations.
pub fn constr_expr_eq(e1 : ConstrExpr, e2 : ConstrExpr) -> Bool {
  cops_gen_constr_expr_eq(
    (a, b) => constr_expr_eq(a, b),
    (a, b) => cops_cases_pattern_expr_eq(a, b),
    e1,
    e2,
  )
}

///|
/// [Eq.cases_pattern_expr_eq] (hidden by the .mli).
fn cops_cases_pattern_expr_eq(
  p1 : CasesPatternExpr,
  p2 : CasesPatternExpr,
) -> Bool {
  cops_gen_cases_pattern_expr_eq(
    (a, b) => constr_expr_eq(a, b),
    (a, b) => cops_cases_pattern_expr_eq(a, b),
    p1,
    p2,
  )
}

///|
/// [local_binder_eq]: equality on [local_binder_expr]. Same properties as
/// [constr_expr_eq].
pub fn local_binder_eq(l1 : LocalBinderExpr, l2 : LocalBinderExpr) -> Bool {
  cops_gen_local_binder_eq((a, b) => constr_expr_eq(a, b), l1, l2)
}

///|
/// [cases_pattern_expr_eq_gen' eq_constr c]
fn cops_cases_pattern_expr_eq_gen_prime(
  eq_constr : (ConstrExpr, ConstrExpr) -> Bool raise?,
  c1 : CasesPatternExpr,
  c2 : CasesPatternExpr,
) -> Bool raise? {
  cops_gen_cases_pattern_expr_eq(
    eq_constr,
    (a, b) => {
      cops_gen_cases_pattern_expr_eq(
        eq_constr,
        (x, y) => cops_cases_pattern_expr_eq_gen_prime(eq_constr, x, y),
        a,
        b,
      )
    },
    c1,
    c2,
  )
}

///|
/// [constr_expr_eq_gen eq_constr]: [constr_expr_eq] where the immediate
/// subterms are compared with [eq_constr].
pub fn constr_expr_eq_gen(
  eq_constr : (ConstrExpr, ConstrExpr) -> Bool raise?,
  e1 : ConstrExpr,
  e2 : ConstrExpr,
) -> Bool raise? {
  cops_gen_constr_expr_eq(
    eq_constr,
    (a, b) => cops_cases_pattern_expr_eq_gen_prime(eq_constr, a, b),
    e1,
    e2,
  )
}

// ---------------------------------------------------------------------------
// Retrieving locations

///|
/// [constr_loc]
pub fn constr_loc(c : ConstrExpr) -> @lib.Loc? {
  c.loc
}

///|
/// [cases_pattern_expr_loc]
pub fn cases_pattern_expr_loc(cp : CasesPatternExpr) -> @lib.Loc? {
  cp.loc
}

///|
/// [local_binder_loc]
fn cops_local_binder_loc(b : LocalBinderExpr) -> @lib.Loc? raise {
  match b {
    CLocalAssum(More({ loc, .. }, tail=_), _, _, t)
    | CLocalDef({ loc, .. }, _, t, None) =>
      @lib.Loc::merge_opt(loc, constr_loc(t))
    CLocalDef({ loc, .. }, _, b, Some(t)) =>
      @lib.Loc::merge_opt(
        loc,
        @lib.Loc::merge_opt(constr_loc(b), constr_loc(t)),
      )
    CLocalAssum(Empty, _, _, _) =>
      abort("Anomaly: local_binder_loc: empty binder list (assert false)")
    CLocalPattern({ loc, .. }) => loc
  }
}

///|
/// [local_binders_loc]
pub fn local_binders_loc(bll : @list.List[LocalBinderExpr]) -> @lib.Loc? raise {
  match bll {
    Empty => None
    More(h, tail=_) =>
      @lib.Loc::merge_opt(
        cops_local_binder_loc(h),
        cops_local_binder_loc(bll.last().unwrap()),
      )
  }
}

// ---------------------------------------------------------------------------
// Folds and maps on notation arguments

///|
fn[A, B, C, D, E] cops_notation_arg_kind_fold(
  k1 : (A, B) -> A raise?,
  k2 : (A, C) -> A raise?,
  k3 : (A, D) -> A raise?,
  acc : A,
  x : NotationArgKind[B, (C, E), D],
) -> A raise? {
  match x {
    NtnTypeArgConstr(a) => k1(acc, a)
    NtnTypeArgPattern((pat, _)) => k2(acc, pat)
    NtnTypeArgBinders(binder) => k3(acc, binder)
  }
}

///|
/// [notation_arg_type_fold]
pub fn[A, B, C, D, E] notation_arg_type_fold(
  k1 : (A, B) -> A raise?,
  k2 : (A, C) -> A raise?,
  k3 : (A, D) -> A raise?,
  acc : A,
  x : NotationArgType[B, (C, E), D],
) -> A raise? {
  match x {
    NtnTypeArg(a) => cops_notation_arg_kind_fold(k1, k2, k3, acc, a)
    NtnTypeArgList(l) | NtnTypeArgTuple(l) =>
      l.fold(init=acc, (acc, x) => notation_arg_type_fold(k1, k2, k3, acc, x))
  }
}

///|
fn[A, B, C, D, E, F, G, H] cops_notation_arg_kind_fold_map(
  k1 : (A, B) -> (A, C) raise?,
  k2 : (A, D) -> (A, E) raise?,
  k3 : (A, F) -> (A, G) raise?,
  acc : A,
  x : NotationArgKind[B, (D, H), F],
) -> (A, NotationArgKind[C, (E, H), G]) raise? {
  match x {
    NtnTypeArgConstr(a) => {
      let (acc, a) = k1(acc, a)
      (acc, NtnTypeArgConstr(a))
    }
    NtnTypeArgPattern((pat, kd)) => {
      let (acc, pat) = k2(acc, pat)
      (acc, NtnTypeArgPattern((pat, kd)))
    }
    NtnTypeArgBinders(binder) => {
      let (acc, binder) = k3(acc, binder)
      (acc, NtnTypeArgBinders(binder))
    }
  }
}

///|
/// [notation_arg_type_fold_map]
pub fn[A, B, C, D, E, F, G, H] notation_arg_type_fold_map(
  k1 : (A, B) -> (A, C) raise?,
  k2 : (A, D) -> (A, E) raise?,
  k3 : (A, F) -> (A, G) raise?,
  acc : A,
  x : NotationArgType[B, (D, H), F],
) -> (A, NotationArgType[C, (E, H), G]) raise? {
  match x {
    NtnTypeArg(a) => {
      let (acc, a) = cops_notation_arg_kind_fold_map(k1, k2, k3, acc, a)
      (acc, NtnTypeArg(a))
    }
    NtnTypeArgList(l) => {
      let (acc, l) = cops_list_fold_left_map(
        (acc, x) => notation_arg_type_fold_map(k1, k2, k3, acc, x),
        acc,
        l,
      )
      (acc, NtnTypeArgList(l))
    }
    NtnTypeArgTuple(l) => {
      let (acc, l) = cops_list_fold_left_map(
        (acc, x) => notation_arg_type_fold_map(k1, k2, k3, acc, x),
        acc,
        l,
      )
      (acc, NtnTypeArgTuple(l))
    }
  }
}

///|
fn[A, B, C, D, E, F, G] cops_notation_arg_kind_map(
  k1 : (A) -> B raise?,
  k2 : (C) -> D raise?,
  k3 : (E) -> F raise?,
  x : NotationArgKind[A, (C, G), E],
) -> NotationArgKind[B, (D, G), F] raise? {
  match x {
    NtnTypeArgConstr(a) => NtnTypeArgConstr(k1(a))
    NtnTypeArgPattern((pat, kd)) => NtnTypeArgPattern((k2(pat), kd))
    NtnTypeArgBinders(binder) => NtnTypeArgBinders(k3(binder))
  }
}

///|
/// [notation_arg_type_map]
pub fn[A, B, C, D, E, F, G] notation_arg_type_map(
  k1 : (A) -> B raise?,
  k2 : (C) -> D raise?,
  k3 : (E) -> F raise?,
  x : NotationArgType[A, (C, G), E],
) -> NotationArgType[B, (D, G), F] raise? {
  match x {
    NtnTypeArg(a) => NtnTypeArg(cops_notation_arg_kind_map(k1, k2, k3, a))
    NtnTypeArgList(l) =>
      NtnTypeArgList(l.map(x => notation_arg_type_map(k1, k2, k3, x)))
    NtnTypeArgTuple(l) =>
      NtnTypeArgTuple(l.map(x => notation_arg_type_map(k1, k2, k3, x)))
  }
}

///|
/// [map_binder]: used in correctness and interface.
fn[A] cops_map_binder(
  g : (String, A) -> A raise?,
  e : A,
  nal : @list.List[@lib.CAst[@kernel.Name]],
) -> A raise? {
  nal.rev().fold(init=e, (e, na) => @engine.name_fold_right(g, na.v, e))
}

// ---------------------------------------------------------------------------
// Printers

///|
fn cops_pr_delimiter_depth(d : DelimiterDepth) -> @lib.Pp {
  match d {
    DelimOnlyTmpScope => @lib.str("%_")
    DelimUnboundedScope => @lib.str("%")
  }
}

///|
/// [pr_scope_delimiter]
pub fn pr_scope_delimiter(sd : ScopeDelimiter) -> @lib.Pp {
  let (d, sc) = sd
  cops_pr_delimiter_depth(d) + @lib.str(sc)
}

// ---------------------------------------------------------------------------
// Locations of notations

///|
/// Stable sort on the first component ([List.sort (fun l1 l2 -> fst l1 -
/// fst l2)]).
fn cops_sort_by_fst(
  l : @list.List[(Int32, Int32)],
) -> @list.List[(Int32, Int32)] {
  let a = l.to_array()
  for i in 1..<a.length() {
    let x = a[i]
    let mut j = i - 1
    while j >= 0 && a[j].0 > x.0 {
      a[j + 1] = a[j]
      j = j - 1
    }
    a[j + 1] = x
  }
  @list.List(a)
}

///|
fn cops_locs_of_notation_aux(
  el : Int32,
  pos : Int32,
  l : @list.List[(Int32, Int32)],
) -> @list.List[(Int32, Int32)] {
  match l {
    Empty =>
      if pos == el {
        @list.List([])
      } else {
        @list.List::singleton((pos, el))
      }
    More((ba, ea), tail=l) =>
      if pos == ba {
        cops_locs_of_notation_aux(el, ea, l)
      } else {
        cops_locs_of_notation_aux(el, ea, l).prepend((pos, ba))
      }
  }
}

///|
/// [locs_of_notation ?loc locs ntn]: the ranges of locs of the notation that
/// are not occupied by args and which are then occupied by proper symbols
/// of the notation (or spaces).
fn cops_locs_of_notation(
  loc? : @lib.Loc,
  locs : @list.List[@lib.Loc?],
  _ntn : Notation,
) -> @list.List[(Int32, Int32)] {
  let unloc = (loc : @lib.Loc?) => {
    match loc {
      None => (0, 0)
      Some(l) => @lib.Loc::unloc(l)
    }
  }
  let (bl, el) = unloc(loc)
  let locs = locs.map(unloc)
  cops_locs_of_notation_aux(el, bl, cops_sort_by_fst(locs))
}

///|
/// [ntn_loc ?loc subst ntn]
pub fn ntn_loc(
  loc? : @lib.Loc,
  subst : NotationSubstitution,
  ntn : Notation,
) -> @list.List[(Int32, Int32)] raise {
  // [local_binders_loc] raises: the first callback is typed as raising
  let k1 : (@list.List[@lib.Loc?], ConstrExpr) -> @list.List[@lib.Loc?] raise = (
    acc,
    c,
  ) => acc.prepend(constr_loc(c))
  let locs = subst.fold(init=@list.List([]), (acc, x) => {
    notation_arg_type_fold(
      k1,
      (acc, x) => acc.prepend(cases_pattern_expr_loc(x)),
      (acc, bl) => acc.prepend(local_binders_loc(bl)),
      acc,
      x,
    )
  })
  cops_locs_of_notation(loc?, locs, ntn)
}

///|
/// [error_invalid_pattern_notation ?loc ()]: for cases pattern parsing
/// errors.
pub fn[T] error_invalid_pattern_notation(
  loc? : @lib.Loc,
) -> T raise @lib.UserError {
  @lib.user_err(loc?, @lib.str("Invalid notation for pattern."))
}

// ---------------------------------------------------------------------------
// Constructors

///|
/// [mk_ntn]
pub fn mk_ntn(ntn_entry : NotationEntry, ntn_key : String) -> Notation {
  { ntn_entry, ntn_key, }
}

///|
/// [mk_ntn_in_constr]
pub fn mk_ntn_in_constr(ntn_key : String) -> Notation {
  mk_ntn(InConstrEntry, ntn_key)
}

///|
/// [mkIdentC]
pub fn mk_ident_c(id : String) -> ConstrExpr {
  @lib.CAst::make(CRef(@library.qualid_of_ident(id), None))
}

///|
/// [mkRefC]
pub fn mk_ref_c(r : @library.Qualid) -> ConstrExpr {
  @lib.CAst::make(CRef(r, None))
}

///|
/// [mkCastC (a,k,t)]
pub fn mk_cast_c(
  a : ConstrExpr,
  k : @kernel.CastKind?,
  t : ConstrExpr,
) -> ConstrExpr {
  @lib.CAst::make(CCast(a, k, t))
}

///|
/// [mkLambdaC (idl,bk,a,b)]
pub fn mk_lambda_c(
  idl : @list.List[@lib.CAst[@kernel.Name]],
  bk : BinderKind,
  a : ConstrExpr,
  b : ConstrExpr,
) -> ConstrExpr {
  @lib.CAst::make(
    CLambdaN(@list.List::singleton(CLocalAssum(idl, None, bk, a)), b),
  )
}

///|
/// [mkLetInC (id,a,t,b)]
pub fn mk_let_in_c(
  id : @lib.CAst[@kernel.Name],
  a : ConstrExpr,
  t : ConstrExpr?,
  b : ConstrExpr,
) -> ConstrExpr {
  @lib.CAst::make(CLetIn(id, a, t, b))
}

///|
/// [mkProdC (idl,bk,a,b)]
pub fn mk_prod_c(
  idl : @list.List[@lib.CAst[@kernel.Name]],
  bk : BinderKind,
  a : ConstrExpr,
  b : ConstrExpr,
) -> ConstrExpr {
  @lib.CAst::make(
    CProdN(@list.List::singleton(CLocalAssum(idl, None, bk, a)), b),
  )
}

///|
/// [mkAppC (f,l)]: basic form of application, collapsing nested
/// applications.
pub fn mk_app_c(f : ConstrExpr, l : @list.List[ConstrExpr]) -> ConstrExpr {
  let l : @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)] = l.map(x => {
    (x, None)
  })
  match f.v {
    CApp(g, l2) => @lib.CAst::make(CApp(g, l2.concat(l)))
    _ => @lib.CAst::make(CApp(f, l))
  }
}

///|
/// [mkProdCN ?loc bll c]: does not add a constructor for an empty binder
/// list.
pub fn mk_prod_cn(
  loc? : @lib.Loc,
  bll : @list.List[LocalBinderExpr],
  c : ConstrExpr,
) -> ConstrExpr {
  if bll.is_empty() {
    c
  } else {
    @lib.CAst::make(loc?, CProdN(bll, c))
  }
}

///|
/// [mkLambdaCN ?loc bll c]: does not add a constructor for an empty binder
/// list.
pub fn mk_lambda_cn(
  loc? : @lib.Loc,
  bll : @list.List[LocalBinderExpr],
  c : ConstrExpr,
) -> ConstrExpr {
  if bll.is_empty() {
    c
  } else {
    @lib.CAst::make(loc?, CLambdaN(bll, c))
  }
}

///|
/// [mkCProdN ?loc bll c]
pub fn mk_cprod_n(
  loc? : @lib.Loc,
  bll : @list.List[LocalBinderExpr],
  c : ConstrExpr,
) -> ConstrExpr {
  @lib.CAst::make(loc?, CProdN(bll, c))
}

///|
/// [mkCLambdaN ?loc bll c]
pub fn mk_clambda_n(
  loc? : @lib.Loc,
  bll : @list.List[LocalBinderExpr],
  c : ConstrExpr,
) -> ConstrExpr {
  @lib.CAst::make(loc?, CLambdaN(bll, c))
}

// ---------------------------------------------------------------------------
// Destructors

///|
/// [coerce_reference_to_id]
pub fn coerce_reference_to_id(
  qid : @library.Qualid,
) -> String raise @lib.UserError {
  if @library.qualid_is_ident(qid) {
    @library.qualid_basename(qid)
  } else {
    @lib.user_err(
      loc?=qid.loc,
      @lib.str("This expression should be a simple identifier."),
    )
  }
}

///|
/// [coerce_to_id]: destruct terms of the form [CRef (Ident _)].
pub fn coerce_to_id(c : ConstrExpr) -> @lib.CAst[String] raise @lib.UserError {
  match c {
    { loc, v: CRef(qid, None), } if @library.qualid_is_ident(qid) =>
      @lib.CAst::make(loc?, @library.qualid_basename(qid))
    { loc, .. } =>
      @lib.user_err(
        loc?,
        @lib.str("This expression should be a simple identifier."),
      )
  }
}

///|
/// [coerce_to_name]: destruct terms of the form [CRef (Ident _)] or
/// [CHole _].
pub fn coerce_to_name(
  c : ConstrExpr,
) -> @lib.CAst[@kernel.Name] raise @lib.UserError {
  match c {
    { loc, v: CRef(qid, None), } if @library.qualid_is_ident(qid) =>
      @lib.CAst::make(loc?, @kernel.Name::Name(@library.qualid_basename(qid)))
    { loc, v: CHole(None), } => @lib.CAst::make(loc?, @kernel.Name::Anonymous)
    { loc, .. } =>
      @lib.user_err(loc?, @lib.str("This expression should be a name."))
  }
}

///|
/// [mkCPatOr ?loc l]: interpretation of a list of patterns as a disjunctive
/// pattern (optimized).
pub fn mk_cpat_or(
  loc? : @lib.Loc,
  l : @list.List[CasesPatternExpr],
) -> CasesPatternExpr {
  match l {
    More(pat, tail=Empty) => pat
    disjpat => @lib.CAst::make(loc?, CPatOr(disjpat))
  }
}

///|
/// [mkAppPattern ?loc p lp]: apply a list of pattern arguments to a
/// pattern.
pub fn mk_app_pattern(
  loc? : @lib.Loc,
  p : CasesPatternExpr,
  lp : @list.List[CasesPatternExpr],
) -> CasesPatternExpr raise @lib.UserError {
  if lp.is_empty() {
    return p
  }
  let v : CasesPatternExprR = match p.v {
    CPatAtom(Some(r)) => CPatCstr(r, None, lp)
    CPatCstr(_, None, _) =>
      @lib.user_err(loc?=p.loc, @lib.str("Nested applications not supported."))
    CPatCstr(r, l1, l2) => CPatCstr(r, l1, l2.concat(lp))
    CPatNotation(inscope, n, s, l) => CPatNotation(inscope, n, s, l.concat(lp))
    _ =>
      @lib.user_err(loc?=p.loc, @lib.str("Such pattern cannot have arguments."))
  }
  @lib.CAst::make(loc?, v)
}

///|
fn[A, B, C, D, F, G, H] cops_notation_arg_kind_map_coerce(
  k1 : (A) -> (D, G) raise?,
  k2 : (B) -> D raise?,
  k3 : (C) -> F raise?,
  x : NotationArgKind[A, (B, G), C],
) -> NotationArgKind[H, (D, G), F] raise? {
  match x {
    NtnTypeArgConstr(a) => NtnTypeArgPattern(k1(a))
    NtnTypeArgPattern((pat, kd)) => NtnTypeArgPattern((k2(pat), kd))
    NtnTypeArgBinders(binder) => NtnTypeArgBinders(k3(binder))
  }
}

///|
fn[A, B, C, D, F, G, H] cops_notation_arg_type_map_coerce(
  k1 : (A) -> (D, G) raise?,
  k2 : (B) -> D raise?,
  k3 : (C) -> F raise?,
  x : NotationArgType[A, (B, G), C],
) -> NotationArgType[H, (D, G), F] raise? {
  match x {
    NtnTypeArg(a) =>
      NtnTypeArg(cops_notation_arg_kind_map_coerce(k1, k2, k3, a))
    NtnTypeArgList(l) =>
      NtnTypeArgList(
        l.map(x => cops_notation_arg_type_map_coerce(k1, k2, k3, x)),
      )
    NtnTypeArgTuple(l) =>
      NtnTypeArgTuple(
        l.map(x => cops_notation_arg_type_map_coerce(k1, k2, k3, x)),
      )
  }
}

///|
/// [coerce_to_cases_pattern_expr]
pub fn coerce_to_cases_pattern_expr(
  c : ConstrExpr,
) -> CasesPatternExpr raise @lib.UserError {
  c.map_with_loc((loc, v) => {
    match v {
      CRef(r, None) => CPatAtom(Some(r))
      CHole(None) => CPatAtom(None)
      CLetIn({ loc, v: Name(id), }, b, None, { v: CRef(qid, None), .. }) if @library.qualid_is_ident(
          qid,
        ) &&
        id == @library.qualid_basename(qid) =>
        CPatAlias(
          coerce_to_cases_pattern_expr(b),
          @lib.CAst::make(loc?, @kernel.Name::Name(id)),
        )
      CApp(p, args) if args.all(x => x.1 is None) =>
        mk_app_pattern(
          coerce_to_cases_pattern_expr(p),
          args.map(x => coerce_to_cases_pattern_expr(x.0)),
        ).v
      CAppExpl((r, _), args) =>
        CPatCstr(
          r,
          Some(args.map(x => coerce_to_cases_pattern_expr(x))),
          @list.List([]),
        )
      CNotation(inscope, ntn, subst) =>
        CPatNotation(
          inscope,
          ntn,
          subst.map(x => {
            cops_notation_arg_type_map_coerce(
              c => {
                (
                  coerce_to_cases_pattern_expr(c),
                  @pretyping.BindingKind::Explicit,
                )
              },
              c => c,
              _ => {
                abort(
                  "Anomaly: coerce_to_cases_pattern_expr: binders in notation (assert false)",
                )
              },
              x,
            )
          }),
          @list.List([]),
        )
      CPrim(p) => CPatPrim(p)
      CRecord(None, l) =>
        CPatRecord(l.map(x => (x.0, coerce_to_cases_pattern_expr(x.1))))
      CDelimiters(depth, s, p) =>
        CPatDelimiters(depth, s, coerce_to_cases_pattern_expr(p))
      CCast(p, Some(DEFAULTcast), t) =>
        CPatCast(coerce_to_cases_pattern_expr(p), t)
      CArray(_) =>
        @lib.user_err(loc?, @lib.str("Arrays in patterns not supported."))
      // CLambdaN, CProdN, CSort, other CLetIn, CGeneralization,
      // CRef(_, Some _), other CCast, CFix, CCoFix, other CApp, CProj,
      // CCases, CLetTuple, CIf, CPatVar, CEvar, CRecord(Some _, _),
      // CHole(Some _), CGenarg, CGenargGlob
      _ =>
        @lib.user_err(
          loc?,
          @lib.str("This expression should be coercible to a pattern."),
        )
    }
  })
}

///|
/// [isCSort]
pub fn is_csort(a : ConstrExpr) -> Bool {
  a.v is CSort(_)
}

// ---------------------------------------------------------------------------
// Contracting "{ _ }" in notations

///|
fn cops_wildcards(ntn : String, n : Int32) -> @list.List[Int32] {
  if n == ntn.length() {
    @list.List([])
  } else {
    let l = cops_spaces(ntn, n + 1)
    if ntn.get_char(n) == Some('_') {
      l.prepend(n)
    } else {
      l
    }
  }
}

///|
fn cops_spaces(ntn : String, n : Int32) -> @list.List[Int32] {
  if n == ntn.length() {
    @list.List([])
  } else if ntn.get_char(n) == Some(' ') {
    cops_wildcards(ntn, n + 1)
  } else {
    cops_spaces(ntn, n + 1)
  }
}

///|
fn cops_expand_notation_string(ntn : String, n : Int32) -> String {
  let pos = match cops_wildcards(ntn, 0).nth(n) {
    Some(p) => p
    None => abort("Anomaly: expand_notation_string: List.nth (assert false)")
  }
  let hd = if pos == 0 { "" } else { ntn.unsafe_substring(start=0, end=pos) }
  let tl = if pos == ntn.length() {
    ""
  } else {
    ntn.unsafe_substring(start=pos + 1, end=ntn.length())
  }
  hd + "{ _ }" + tl
}

///|
fn[A, B] cops_contract_squash(
  ntn_ : Ref[String],
  n : Int32,
  l : @list.List[NotationArgType[ConstrExpr, A, B]],
) -> @list.List[NotationArgType[ConstrExpr, A, B]] {
  match l {
    Empty => @list.List([])
    More(
      NtnTypeArg(
        NtnTypeArgConstr(
          {
            v: CNotation(
              None,
              { ntn_entry: InConstrEntry, ntn_key: "{ _ }", },
              More(NtnTypeArg(NtnTypeArgConstr(a)), tail=Empty),
            ),
            ..
          },
        ),
      ),
      tail=l,
    ) => {
      ntn_.val = cops_expand_notation_string(ntn_.val, n)
      cops_contract_squash(ntn_, n, l.prepend(NtnTypeArg(NtnTypeArgConstr(a))))
    }
    More(a, tail=l) => cops_contract_squash(ntn_, n + 1, l).prepend(a)
  }
}

///|
/// [contract_curly_brackets]: contracts the special case of "{ _ }" for
/// sumbool, sumor notations. Remark: expansion of squash at definition is
/// done in metasyntax.ml.
pub fn[A, B] contract_curly_brackets(
  ntn : Notation,
  subst : @list.List[NotationArgType[ConstrExpr, A, B]],
) -> (Notation, @list.List[NotationArgType[ConstrExpr, A, B]]) {
  match ntn.ntn_entry {
    InCustomEntry(_) => (ntn, subst)
    InConstrEntry => {
      let ntn_ = Ref(ntn.ntn_key)
      let subst = cops_contract_squash(ntn_, 0, subst)
      // side effect; don't inline
      (mk_ntn_in_constr(ntn_.val), subst)
    }
  }
}

///|
fn[A, B] cops_contract_squash_pat(
  ntn_ : Ref[String],
  n : Int32,
  l : @list.List[NotationArgType[A, KindedCasesPatternExpr, B]],
) -> @list.List[NotationArgType[A, KindedCasesPatternExpr, B]] {
  match l {
    Empty => @list.List([])
    More(
      NtnTypeArg(
        NtnTypeArgPattern(
          (
            {
              v: CPatNotation(
                None,
                { ntn_entry: InConstrEntry, ntn_key: "{ _ }", },
                More(NtnTypeArg(NtnTypeArgPattern(a)), tail=Empty),
                Empty,
              ),
              ..
            },
            Explicit,
          ),
        ),
      ),
      tail=l,
    ) => {
      ntn_.val = cops_expand_notation_string(ntn_.val, n)
      cops_contract_squash_pat(
        ntn_,
        n,
        l.prepend(NtnTypeArg(NtnTypeArgPattern(a))),
      )
    }
    More(a, tail=l) => cops_contract_squash_pat(ntn_, n + 1, l).prepend(a)
  }
}

///|
/// [contract_curly_brackets_pat]
pub fn[A, B] contract_curly_brackets_pat(
  ntn : Notation,
  subst : @list.List[NotationArgType[A, KindedCasesPatternExpr, B]],
) -> (Notation, @list.List[NotationArgType[A, KindedCasesPatternExpr, B]]) {
  match ntn.ntn_entry {
    InCustomEntry(_) => (ntn, subst)
    InConstrEntry => {
      let ntn_ = Ref(ntn.ntn_key)
      let subst = cops_contract_squash_pat(ntn_, 0, subst)
      // side effect; don't inline
      (mk_ntn_in_constr(ntn_.val), subst)
    }
  }
}

///|
/// [is_constructor id]: whether [id] denotes a constructor (possibly
/// through an abbreviation).
fn is_constructor(id : String) -> Bool {
  let r = @library.Nametab::locate_extended(@library.qualid_of_ident(id)) catch {
    @library.NotFound => return false
    e =>
      abort("is_constructor: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  match global_of_extended_global(r) {
    None => false
    Some(gref) => gref is ConstructRef(_)
  }
}
