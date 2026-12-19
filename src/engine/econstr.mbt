// Port of engine/eConstr.ml: evar-insensitive terms.
//
// As in OCaml, an [EConstr] is the kernel [Constr] (the abstraction barrier
// is by convention): the functions of this file observe terms through
// [kind(sigma, c)], which expands the defined evars at the head of [c]
// (see [whd_evar] in evd.mbt). Sorts, universe instances and relevances
// inside an [EConstr] may mention flexible universe/sort variables of the
// evar map; [ESorts::kind], [EInstance::kind] and [ERelevance::kind]
// normalise them.
//
// The OCaml modules [ERelevance], [ESorts], [EInstance], [Vars] and [Unsafe]
// become namespaces of static functions (empty structs); their types [t]
// are the kernel types themselves ([@kernel.Relevance], [@kernel.Sort],
// [@kernel.Instance]). OCaml's [Constr.kind_of_term] view is the kernel
// [Constr] enum itself, so [kind] returns a [Constr].

///|
/// EConstr.t
pub type EConstr = @kernel.Constr

///|
/// EConstr.types
pub type ETypes = @kernel.Constr

///|
/// EConstr.existential
pub type EExistential = (Int32, @clib.SList[@kernel.Constr])

///|
/// EConstr.rel_context (same representation as the kernel one)
pub type ERelContext = @kernel.RelContext

///|
/// EConstr.named_context
pub type ENamedContext = @list.List[@kernel.NamedDecl]

///|
/// Raised by the [dest_*] functions when the term has not the expected
/// shape (Constr.DestKO, defined in the kernel and re-exported here as
/// [@engine.DestKO]).
pub using @kernel {type DestKO}

// ERelevance ----------------------------------------------------------------

///|
/// EConstr.ERelevance (namespace; ERelevance.t is [@kernel.Relevance]).
pub(all) struct ERelevance {}

///|
pub fn ERelevance::make(r : @kernel.Relevance) -> @kernel.Relevance {
  r
}

///|
pub fn ERelevance::kind(
  sigma : EvarMap,
  r : @kernel.Relevance,
) -> @kernel.Relevance {
  sigma.ustate().nf_relevance(r)
}

///|
pub fn ERelevance::equal(
  sigma : EvarMap,
  r1 : @kernel.Relevance,
  r2 : @kernel.Relevance,
) -> Bool {
  ERelevance::kind(sigma, r1) == ERelevance::kind(sigma, r2)
}

///|
pub fn ERelevance::relevant() -> @kernel.Relevance {
  Relevant
}

///|
pub fn ERelevance::irrelevant() -> @kernel.Relevance {
  Irrelevant
}

///|
pub fn ERelevance::is_irrelevant(
  sigma : EvarMap,
  r : @kernel.Relevance,
) -> Bool {
  sigma.is_relevance_irrelevant(r)
}

// ESorts --------------------------------------------------------------------

///|
/// EConstr.ESorts (namespace; ESorts.t is [@kernel.Sort]).
pub(all) struct ESorts {}

///|
pub fn ESorts::make(s : @kernel.Sort) -> @kernel.Sort {
  s
}

///|
/// ESorts.kind: the sort normalised w.r.t. the evar map. The result may
/// change if the unification state of the evar map changes.
pub fn ESorts::kind(sigma : EvarMap, s : @kernel.Sort) -> @kernel.Sort {
  sigma.ustate().nf_sort(s)
}

///|
pub fn ESorts::equal(
  sigma : EvarMap,
  s1 : @kernel.Sort,
  s2 : @kernel.Sort,
) -> Bool {
  ESorts::kind(sigma, s1) == ESorts::kind(sigma, s2)
}

///|
pub fn ESorts::is_prop(sigma : EvarMap, s : @kernel.Sort) -> Bool {
  ESorts::kind(sigma, s).is_prop()
}

///|
pub fn ESorts::is_sprop(sigma : EvarMap, s : @kernel.Sort) -> Bool {
  ESorts::kind(sigma, s).is_sprop()
}

///|
pub fn ESorts::is_set(sigma : EvarMap, s : @kernel.Sort) -> Bool {
  ESorts::kind(sigma, s).is_set()
}

///|
pub fn ESorts::prop() -> @kernel.Sort {
  Prop
}

///|
pub fn ESorts::sprop() -> @kernel.Sort {
  SProp
}

///|
pub fn ESorts::set() -> @kernel.Sort {
  Set
}

///|
pub fn ESorts::type1() -> @kernel.Sort {
  @kernel.type1_sort
}

///|
pub fn ESorts::super_(sigma : EvarMap, s : @kernel.Sort) -> @kernel.Sort {
  ESorts::kind(sigma, s).super_()
}

///|
pub fn ESorts::relevance_of_sort(s : @kernel.Sort) -> @kernel.Relevance {
  s.relevance()
}

///|
pub fn ESorts::quality(sigma : EvarMap, s : @kernel.Sort) -> @kernel.Quality {
  ESorts::kind(sigma, s).quality()
}

///|
pub fn ESorts::quality_or_set(
  sigma : EvarMap,
  s : @kernel.Sort,
) -> QualityOrSet {
  if ESorts::is_set(sigma, s) {
    QSet
  } else {
    QualityOrSet::of_quality(ESorts::kind(sigma, s).quality())
  }
}

// EInstance -----------------------------------------------------------------

///|
/// EConstr.EInstance (namespace; EInstance.t is [@kernel.Instance]).
pub(all) struct EInstance {}

///|
pub fn EInstance::make(i : @kernel.Instance) -> @kernel.Instance {
  i
}

///|
pub fn EInstance::kind(
  sigma : EvarMap,
  i : @kernel.Instance,
) -> @kernel.Instance {
  if i.is_empty() {
    i
  } else {
    sigma.normalize_universe_instance(i)
  }
}

///|
pub fn EInstance::equal(
  sigma : EvarMap,
  i1 : @kernel.Instance,
  i2 : @kernel.Instance,
) -> Bool {
  EInstance::kind(sigma, i1) == EInstance::kind(sigma, i2)
}

///|
pub fn EInstance::empty() -> @kernel.Instance {
  @kernel.empty_instance
}

///|
pub fn EInstance::is_empty(i : @kernel.Instance) -> Bool {
  i.is_empty()
}

///|
pub fn EInstance::length(i : @kernel.Instance) -> (Int32, Int32) {
  i.length()
}

// Unsafe --------------------------------------------------------------------

///|
/// EConstr.Unsafe: identity coercions to kernel terms. Only sound when the
/// term does not contain defined evars or unnormalised universes, or when
/// the caller does not care.
pub(all) struct Unsafe {}

///|
pub fn Unsafe::to_constr(c : @kernel.Constr) -> @kernel.Constr {
  c
}

///|
pub fn Unsafe::to_constr_array(
  c : Array[@kernel.Constr],
) -> Array[@kernel.Constr] {
  c
}

///|
pub fn Unsafe::to_binder_annot(a : @kernel.BinderAnnot) -> @kernel.BinderAnnot {
  a
}

///|
pub fn Unsafe::to_rel_decl(d : @kernel.RelDecl) -> @kernel.RelDecl {
  d
}

///|
pub fn Unsafe::to_named_decl(d : @kernel.NamedDecl) -> @kernel.NamedDecl {
  d
}

///|
pub fn Unsafe::to_rel_context(c : @kernel.RelContext) -> @kernel.RelContext {
  c
}

///|
pub fn Unsafe::to_named_context(
  c : @list.List[@kernel.NamedDecl],
) -> @list.List[@kernel.NamedDecl] {
  c
}

///|
pub fn Unsafe::to_relevance(r : @kernel.Relevance) -> @kernel.Relevance {
  r
}

///|
pub fn Unsafe::to_sorts(s : @kernel.Sort) -> @kernel.Sort {
  s
}

///|
pub fn Unsafe::to_instance(u : @kernel.Instance) -> @kernel.Instance {
  u
}

///|
pub fn Unsafe::to_case_invert(iv : @kernel.CaseInvert) -> @kernel.CaseInvert {
  iv
}

// Kind and conversions ------------------------------------------------------

///|
/// EConstr.kind: the head of [c], with defined evars expanded (the subterms
/// are not normalised).
pub fn kind(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  whd_evar(sigma, c)
}

///|
/// EConstr.kind_upto
pub fn kind_upto(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  whd_evar(sigma, c)
}

///|
/// EConstr.of_kind
pub fn of_kind(k : @kernel.Constr) -> @kernel.Constr {
  // smart constructor invariant on applications (Constr.of_kind)
  match k {
    App(f, a) => @kernel.mk_app(f, a)
    _ => k
  }
}

///|
/// EConstr.of_constr
pub fn of_constr(c : @kernel.Constr) -> @kernel.Constr {
  c
}

///|
/// EConstr.of_constr_array
pub fn of_constr_array(c : Array[@kernel.Constr]) -> Array[@kernel.Constr] {
  c
}

///|
/// EConstr.of_existential
pub fn of_existential(e : EExistential) -> EExistential {
  e
}

///|
/// EConstr.of_named_decl
pub fn of_named_decl(d : @kernel.NamedDecl) -> @kernel.NamedDecl {
  d
}

///|
/// EConstr.of_rel_decl
pub fn of_rel_decl(d : @kernel.RelDecl) -> @kernel.RelDecl {
  d
}

///|
/// EConstr.of_named_context
pub fn of_named_context(
  c : @list.List[@kernel.NamedDecl],
) -> @list.List[@kernel.NamedDecl] {
  c
}

///|
/// EConstr.of_rel_context
pub fn of_rel_context(c : @kernel.RelContext) -> @kernel.RelContext {
  c
}

///|
/// EConstr.of_case_invert
pub fn of_case_invert(iv : @kernel.CaseInvert) -> @kernel.CaseInvert {
  iv
}

///|
/// EConstr.of_binder_annot
pub fn of_binder_annot(a : @kernel.BinderAnnot) -> @kernel.BinderAnnot {
  a
}

///|
/// EConstr.to_binder_annot
pub fn to_binder_annot(
  sigma : EvarMap,
  a : @kernel.BinderAnnot,
) -> @kernel.BinderAnnot {
  { name: a.name, relevance: ERelevance::kind(sigma, a.relevance), }
}

///|
/// EConstr.to_rel_decl
pub fn to_rel_decl(sigma : EvarMap, d : @kernel.RelDecl) -> @kernel.RelDecl {
  match d {
    LocalAssum(na, t) =>
      LocalAssum(to_binder_annot(sigma, na), to_constr(sigma, t))
    LocalDef(na, b, t) =>
      LocalDef(
        to_binder_annot(sigma, na),
        to_constr(sigma, b),
        to_constr(sigma, t),
      )
  }
}

///|
/// EConstr.to_rel_context
pub fn to_rel_context(
  sigma : EvarMap,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  { decls: ctx.decls.map(d => to_rel_decl(sigma, d)), }
}

///|
/// EConstr.to_named_decl
pub fn to_named_decl(
  sigma : EvarMap,
  d : @kernel.NamedDecl,
) -> @kernel.NamedDecl {
  match d {
    NLocalAssum(id, r, t) =>
      NLocalAssum(id, ERelevance::kind(sigma, r), to_constr(sigma, t))
    NLocalDef(id, r, b, t) =>
      NLocalDef(
        id,
        ERelevance::kind(sigma, r),
        to_constr(sigma, b),
        to_constr(sigma, t),
      )
  }
}

///|
/// EConstr.to_named_context
pub fn to_named_context(
  sigma : EvarMap,
  ctx : @list.List[@kernel.NamedDecl],
) -> @list.List[@kernel.NamedDecl] {
  ctx.map(d => to_named_decl(sigma, d))
}

///|
/// EConstr.kind_of_type
pub(all) enum KindOfType {
  SortType(@kernel.Sort)
  CastType(@kernel.Constr, @kernel.Constr)
  ProdType(@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr)
  LetInType(@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr, @kernel.Constr)
  AtomicType(@kernel.Constr, Array[@kernel.Constr])
}

///|
/// EConstr.kind_of_type
pub fn kind_of_type(
  sigma : EvarMap,
  t : @kernel.Constr,
) -> KindOfType raise Failure {
  match kind(sigma, t) {
    Sort(s) => SortType(s)
    Cast(c, _, t) => CastType(c, t)
    Prod(na, t1, c2) => ProdType(na, t1, c2)
    LetIn(na, b, t1, c2) => LetInType(na, b, t1, c2)
    App(c, l) => AtomicType(c, l)
    Rel(_)
    | Meta(_)
    | Var(_)
    | Evar(_, _)
    | Const(_, _)
    | Proj(_, _, _)
    | Case(_, _, _, _, _, _, _)
    | Fix(_)
    | CoFix(_)
    | Ind(_, _) as c => AtomicType(c, [])
    Lambda(_, _, _)
    | Construct(_, _)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_, _, _, _) => raise Failure("Not a type")
  }
}

// Binder annotations --------------------------------------------------------

///|
/// EConstr.annotR
pub fn annot_r(x : @kernel.Name) -> @kernel.BinderAnnot {
  { name: x, relevance: Relevant, }
}

///|
/// EConstr.nameR
pub fn name_r(id : String) -> @kernel.BinderAnnot {
  annot_r(Name(id))
}

///|
/// EConstr.anonR
pub let anon_r : @kernel.BinderAnnot = { name: Anonymous, relevance: Relevant, }

// Constructors --------------------------------------------------------------

///|
pub fn mk_rel(n : Int32) -> @kernel.Constr {
  Rel(n)
}

///|
pub fn mk_var(id : String) -> @kernel.Constr {
  Var(id)
}

///|
pub fn mk_meta(n : Int32) -> @kernel.Constr {
  Meta(n)
}

///|
pub fn mk_evar(e : EExistential) -> @kernel.Constr {
  Evar(e.0, e.1)
}

///|
pub fn mk_sort(s : @kernel.Sort) -> @kernel.Constr {
  Sort(s)
}

///|
pub let mk_sprop : @kernel.Constr = Sort(SProp)

///|
pub let mk_prop : @kernel.Constr = Sort(Prop)

///|
pub let mk_set : @kernel.Constr = Sort(Set)

///|
pub fn mk_type(u : @kernel.Universe) -> @kernel.Constr {
  Sort(@kernel.Sort::of_univ(u))
}

///|
pub fn mk_cast(
  b : @kernel.Constr,
  k : @kernel.CastKind,
  t : @kernel.Constr,
) -> @kernel.Constr {
  Cast(b, k, t)
}

///|
pub fn mk_prod(
  na : @kernel.BinderAnnot,
  t : @kernel.Constr,
  u : @kernel.Constr,
) -> @kernel.Constr {
  Prod(na, t, u)
}

///|
pub fn mk_lambda(
  na : @kernel.BinderAnnot,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  Lambda(na, t, c)
}

///|
pub fn mk_letin(
  na : @kernel.BinderAnnot,
  b : @kernel.Constr,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  LetIn(na, b, t, c)
}

///|
/// EConstr.mkApp (keeps the kernel smart-constructor invariants).
pub fn mk_app_e(
  f : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @kernel.Constr {
  @kernel.mk_app(f, args)
}

///|
pub fn mk_const_u(c : @kernel.Constant, u : @kernel.Instance) -> @kernel.Constr {
  Const(c, u)
}

///|
pub fn mk_ind_u(i : @kernel.Inductive, u : @kernel.Instance) -> @kernel.Constr {
  Ind(i, u)
}

///|
pub fn mk_construct_u(
  c : @kernel.Constructor,
  u : @kernel.Instance,
) -> @kernel.Constr {
  Construct(c, u)
}

///|
pub fn mk_construct_ui(
  ind : @kernel.Inductive,
  u : @kernel.Instance,
  i : Int32,
) -> @kernel.Constr {
  Construct({ ind, idx: i, }, u)
}

///|
pub fn mk_proj(
  p : @kernel.Projection,
  r : @kernel.Relevance,
  c : @kernel.Constr,
) -> @kernel.Constr {
  Proj(p, r, c)
}

///|
pub fn mk_fix(f : @kernel.Fixpoint) -> @kernel.Constr {
  Fix(f)
}

///|
pub fn mk_cofix(f : @kernel.CoFixpoint) -> @kernel.Constr {
  CoFix(f)
}

///|
pub fn mk_arrow(
  t1 : @kernel.Constr,
  r : @kernel.Relevance,
  t2 : @kernel.Constr,
) -> @kernel.Constr {
  Prod({ name: Anonymous, relevance: r, }, t1, t2)
}

///|
pub fn mk_arrow_r(t1 : @kernel.Constr, t2 : @kernel.Constr) -> @kernel.Constr {
  mk_arrow(t1, Relevant, t2)
}

///|
pub fn mk_ref_e(gr : @kernel.GlobRef, u : @kernel.Instance) -> @kernel.Constr {
  match gr {
    ConstRef(c) => Const(c, u)
    IndRef(ind) => Ind(ind, u)
    ConstructRef(c) => Construct(c, u)
    VarRef(x) => Var(x)
  }
}

///|
/// EConstr.type1
pub let type1_constr : @kernel.Constr = Sort(@kernel.type1_sort)

///|
/// EConstr.applist
pub fn applist(
  f : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr {
  @kernel.mk_app(f, args.to_array())
}

///|
/// EConstr.mkProd_or_LetIn
pub fn mk_prod_or_letin(
  decl : @kernel.RelDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    LocalAssum(na, t) => Prod(na, t, c)
    LocalDef(na, b, t) => LetIn(na, b, t, c)
  }
}

///|
/// EConstr.mkProd_wo_LetIn
pub fn mk_prod_wo_letin(
  decl : @kernel.RelDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    LocalAssum(na, t) => Prod(na, t, c)
    LocalDef(_, b, _) => @kernel.subst1(b, c)
  }
}

///|
/// EConstr.mkLambda_or_LetIn
pub fn mk_lambda_or_letin(
  decl : @kernel.RelDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    LocalAssum(na, t) => Lambda(na, t, c)
    LocalDef(na, b, t) => LetIn(na, b, t, c)
  }
}

///|
/// EConstr.mkLambda_wo_LetIn
pub fn mk_lambda_wo_letin(
  decl : @kernel.RelDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    LocalAssum(na, t) => Lambda(na, t, c)
    LocalDef(_, b, _) => @kernel.subst1(b, c)
  }
}

///|
/// EConstr.it_mkProd: the list is innermost binder first.
pub fn it_mk_prod(
  init : @kernel.Constr,
  l : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> @kernel.Constr {
  l.fold(init~, (c, p) => Prod(p.0, p.1, c))
}

///|
/// EConstr.it_mkLambda
pub fn it_mk_lambda(
  init : @kernel.Constr,
  l : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> @kernel.Constr {
  l.fold(init~, (c, p) => Lambda(p.0, p.1, c))
}

///|
/// EConstr.it_mkProd_or_LetIn
pub fn it_mk_prod_or_letin_e(
  t : @kernel.Constr,
  ctx : @kernel.RelContext,
) -> @kernel.Constr {
  ctx.decls.fold(init=t, (c, d) => mk_prod_or_letin(d, c))
}

///|
/// EConstr.it_mkLambda_or_LetIn
pub fn it_mk_lambda_or_letin_e(
  t : @kernel.Constr,
  ctx : @kernel.RelContext,
) -> @kernel.Constr {
  ctx.decls.fold(init=t, (c, d) => mk_lambda_or_letin(d, c))
}

///|
/// EConstr.it_mkProd_wo_LetIn
pub fn it_mk_prod_wo_letin(
  t : @kernel.Constr,
  ctx : @kernel.RelContext,
) -> @kernel.Constr {
  ctx.decls.fold(init=t, (c, d) => mk_prod_wo_letin(d, c))
}

///|
/// EConstr.it_mkLambda_wo_LetIn
pub fn it_mk_lambda_wo_letin(
  t : @kernel.Constr,
  ctx : @kernel.RelContext,
) -> @kernel.Constr {
  ctx.decls.fold(init=t, (c, d) => mk_lambda_wo_letin(d, c))
}

///|
/// EConstr.mkNamedProd
pub fn mk_named_prod(
  sigma : EvarMap,
  id : String,
  r : @kernel.Relevance,
  typ : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  Prod({ name: Name(id), relevance: r, }, typ, Vars::subst_var(sigma, id, c))
}

///|
/// EConstr.mkNamedLambda
pub fn mk_named_lambda(
  sigma : EvarMap,
  id : String,
  r : @kernel.Relevance,
  typ : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  Lambda({ name: Name(id), relevance: r, }, typ, Vars::subst_var(sigma, id, c))
}

///|
/// EConstr.mkNamedLetIn
pub fn mk_named_letin(
  sigma : EvarMap,
  id : String,
  r : @kernel.Relevance,
  c1 : @kernel.Constr,
  t : @kernel.Constr,
  c2 : @kernel.Constr,
) -> @kernel.Constr {
  LetIn(
    { name: Name(id), relevance: r, },
    c1,
    t,
    Vars::subst_var(sigma, id, c2),
  )
}

///|
/// EConstr.mkNamedProd_or_LetIn
pub fn mk_named_prod_or_letin(
  sigma : EvarMap,
  decl : @kernel.NamedDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    NLocalAssum(id, r, t) => mk_named_prod(sigma, id, r, t, c)
    NLocalDef(id, r, b, t) => mk_named_letin(sigma, id, r, b, t, c)
  }
}

///|
/// EConstr.mkNamedLambda_or_LetIn
pub fn mk_named_lambda_or_letin(
  sigma : EvarMap,
  decl : @kernel.NamedDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    NLocalAssum(id, r, t) => mk_named_lambda(sigma, id, r, t, c)
    NLocalDef(id, r, b, t) => mk_named_letin(sigma, id, r, b, t, c)
  }
}

///|
/// EConstr.mkNamedProd_wo_LetIn
pub fn mk_named_prod_wo_letin(
  sigma : EvarMap,
  decl : @kernel.NamedDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    NLocalAssum(id, r, t) => mk_named_prod(sigma, id, r, t, c)
    NLocalDef(_, _, b, _) => @kernel.subst1(b, c)
  }
}

///|
/// EConstr.it_mkNamedProd_or_LetIn: the context is most recent first.
pub fn it_mk_named_prod_or_letin(
  sigma : EvarMap,
  t : @kernel.Constr,
  ctx : @list.List[@kernel.NamedDecl],
) -> @kernel.Constr {
  ctx.fold(init=t, (c, d) => mk_named_prod_or_letin(sigma, d, c))
}

///|
/// EConstr.it_mkNamedLambda_or_LetIn
pub fn it_mk_named_lambda_or_letin(
  sigma : EvarMap,
  t : @kernel.Constr,
  ctx : @list.List[@kernel.NamedDecl],
) -> @kernel.Constr {
  ctx.fold(init=t, (c, d) => mk_named_lambda_or_letin(sigma, d, c))
}

///|
/// EConstr.it_mkNamedProd_wo_LetIn
pub fn it_mk_named_prod_wo_letin(
  sigma : EvarMap,
  t : @kernel.Constr,
  ctx : @list.List[@kernel.NamedDecl],
) -> @kernel.Constr {
  ctx.fold(init=t, (c, d) => mk_named_prod_wo_letin(sigma, d, c))
}

///|
/// EConstr.mkArity
pub fn mk_arity_e(ctx : @kernel.RelContext, s : @kernel.Sort) -> @kernel.Constr {
  it_mk_prod_or_letin_e(Sort(s), ctx)
}

// Recognisers ---------------------------------------------------------------

///|
pub fn is_rel(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Rel(_)
}

///|
pub fn is_var(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Var(_)
}

///|
pub fn is_ind(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Ind(_, _)
}

///|
pub fn is_evar(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Evar(_, _)
}

///|
pub fn is_meta(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Meta(_)
}

///|
pub fn is_sort_e(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Sort(_)
}

///|
pub fn is_cast(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Cast(_, _, _)
}

///|
pub fn is_app(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is App(_, _)
}

///|
pub fn is_lambda(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Lambda(_, _, _)
}

///|
pub fn is_letin(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is LetIn(_, _, _, _)
}

///|
pub fn is_prod(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Prod(_, _, _)
}

///|
pub fn is_const(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Const(_, _)
}

///|
pub fn is_construct(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Construct(_, _)
}

///|
pub fn is_fix(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Fix(_)
}

///|
pub fn is_cofix(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is CoFix(_)
}

///|
pub fn is_case(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Case(_, _, _, _, _, _, _)
}

///|
pub fn is_proj(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Proj(_, _, _)
}

///|
/// EConstr.isType: is [c] a [Type] sort (modulo casts)?
pub fn is_type(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  match kind(sigma, c) {
    Sort(s) => ESorts::kind(sigma, s) is Type(_)
    Cast(c, _, _) => is_type(sigma, c)
    _ => false
  }
}

///|
pub fn is_var_id_e(sigma : EvarMap, id : String, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Var(id2) && id == id2
}

///|
pub fn is_rel_n(sigma : EvarMap, n : Int32, c : @kernel.Constr) -> Bool {
  kind(sigma, c) is Rel(n2) && n == n2
}

///|
pub fn is_ref(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  match kind(sigma, c) {
    Const(_, _) | Ind(_, _) | Construct(_, _) | Var(_) => true
    _ => false
  }
}

///|
/// EConstr.isRefX. The OCaml version compares modulo the canonical names of
/// the environment; kernel names are compared structurally here.
pub fn is_ref_x(
  _env : @kernel.Env,
  sigma : EvarMap,
  x : @kernel.GlobRef,
  c : @kernel.Constr,
) -> Bool {
  match (x, kind(sigma, c)) {
    (ConstRef(c), Const(c2, _)) => c == c2
    (IndRef(i), Ind(i2, _)) => i == i2
    (ConstructRef(i), Construct(i2, _)) => i == i2
    (VarRef(id), Var(id2)) => id == id2
    _ => false
  }
}

///|
/// EConstr.is_lib_ref
pub fn is_lib_ref(
  env : @kernel.Env,
  sigma : EvarMap,
  x : String,
  c : @kernel.Constr,
) -> Bool {
  match @library.lib_ref_opt(x) {
    Some(x) => is_ref_x(env, sigma, x, c)
    None => false
  }
}

///|
/// EConstr.isArity
pub fn is_arity_e(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  match kind(sigma, c) {
    Prod(_, _, c) => is_arity_e(sigma, c)
    LetIn(_, _, _, c) => is_arity_e(sigma, c)
    Cast(c, _, _) => is_arity_e(sigma, c)
    Sort(_) => true
    _ => false
  }
}

// Destructors ---------------------------------------------------------------

///|
pub fn dest_rel(sigma : EvarMap, c : @kernel.Constr) -> Int32 raise DestKO {
  match kind(sigma, c) {
    Rel(p) => p
    _ => raise DestKO
  }
}

///|
pub fn dest_var(sigma : EvarMap, c : @kernel.Constr) -> String raise DestKO {
  match kind(sigma, c) {
    Var(p) => p
    _ => raise DestKO
  }
}

///|
pub fn dest_ind(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Inductive, @kernel.Instance) raise DestKO {
  match kind(sigma, c) {
    Ind(i, u) => (i, u)
    _ => raise DestKO
  }
}

///|
pub fn dest_evar(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> EExistential raise DestKO {
  match kind(sigma, c) {
    Evar(e, l) => (e, l)
    _ => raise DestKO
  }
}

///|
pub fn dest_meta(sigma : EvarMap, c : @kernel.Constr) -> Int32 raise DestKO {
  match kind(sigma, c) {
    Meta(p) => p
    _ => raise DestKO
  }
}

///|
pub fn dest_sort(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> @kernel.Sort raise DestKO {
  match kind(sigma, c) {
    Sort(s) => s
    _ => raise DestKO
  }
}

///|
pub fn dest_cast(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, @kernel.CastKind, @kernel.Constr) raise DestKO {
  match kind(sigma, c) {
    Cast(c, k, t) => (c, k, t)
    _ => raise DestKO
  }
}

///|
pub fn dest_app(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr]) raise DestKO {
  match kind(sigma, c) {
    App(f, a) => (f, a)
    _ => raise DestKO
  }
}

///|
pub fn dest_lambda(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr) raise DestKO {
  match kind(sigma, c) {
    Lambda(na, t, c) => (na, t, c)
    _ => raise DestKO
  }
}

///|
pub fn dest_letin(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr, @kernel.Constr) raise DestKO {
  match kind(sigma, c) {
    LetIn(na, b, t, c) => (na, b, t, c)
    _ => raise DestKO
  }
}

///|
pub fn dest_prod(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr) raise DestKO {
  match kind(sigma, c) {
    Prod(na, t, c) => (na, t, c)
    _ => raise DestKO
  }
}

///|
pub fn dest_const(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constant, @kernel.Instance) raise DestKO {
  match kind(sigma, c) {
    Const(c, u) => (c, u)
    _ => raise DestKO
  }
}

///|
pub fn dest_construct(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constructor, @kernel.Instance) raise DestKO {
  match kind(sigma, c) {
    Construct(c, u) => (c, u)
    _ => raise DestKO
  }
}

///|
pub fn dest_fix(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> @kernel.Fixpoint raise DestKO {
  match kind(sigma, c) {
    Fix(f) => f
    _ => raise DestKO
  }
}

///|
pub fn dest_cofix(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> @kernel.CoFixpoint raise DestKO {
  match kind(sigma, c) {
    CoFix(f) => f
    _ => raise DestKO
  }
}

///|
/// EConstr.destCase: returns the [Case] node itself.
pub fn dest_case(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise DestKO {
  match kind(sigma, c) {
    Case(_, _, _, _, _, _, _) as k => k
    _ => raise DestKO
  }
}

///|
pub fn dest_proj(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Projection, @kernel.Relevance, @kernel.Constr) raise DestKO {
  match kind(sigma, c) {
    Proj(p, r, c) => (p, r, c)
    _ => raise DestKO
  }
}

///|
pub fn dest_ref(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.GlobRef, @kernel.Instance) raise DestKO {
  match kind(sigma, c) {
    Var(x) => (VarRef(x), @kernel.empty_instance)
    Const(c, u) => (ConstRef(c), u)
    Ind(ind, u) => (IndRef(ind), u)
    Construct(c, u) => (ConstructRef(c), u)
    _ => raise DestKO
  }
}

///|
/// EConstr.destArity: aborts if not an arity.
pub fn dest_arity_e(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Sort) {
  let mut l = @kernel.empty_rel_context
  let mut c = c
  while true {
    match kind(sigma, c) {
      Prod(x, t, c2) => {
        l = l.push(LocalAssum(x, t))
        c = c2
      }
      LetIn(x, b, t, c2) => {
        l = l.push(LocalDef(x, b, t))
        c = c2
      }
      Cast(c2, _, _) => c = c2
      Sort(s) => return (l, s)
      _ => abort("Invalid argument: destArity: not an arity")
    }
  }
  abort("unreachable")
}

// Decompositions ------------------------------------------------------------

///|
/// EConstr.decompose_app
pub fn decompose_app_e(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr]) {
  match kind(sigma, c) {
    App(f, cl) => (f, cl)
    _ => (c, [])
  }
}

///|
/// EConstr.decompose_app_list
pub fn decompose_app_list(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) {
  let (f, cl) = decompose_app_e(sigma, c)
  (f, list_of_array(cl))
}

///|
/// EConstr.decompose_lambda: the binders are innermost first.
pub fn decompose_lambda_e(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  let mut l = @list.List([])
  let mut c = c
  while true {
    match kind(sigma, c) {
      Lambda(x, t, c2) => {
        l = l.prepend((x, t))
        c = c2
      }
      Cast(c2, _, _) => c = c2
      _ => break
    }
  }
  (l, c)
}

///|
/// EConstr.decompose_lambda_decls
pub fn decompose_lambda_decls(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) {
  let mut l = @kernel.empty_rel_context
  let mut c = c
  while true {
    match kind(sigma, c) {
      Lambda(x, t, c2) => {
        l = l.push(LocalAssum(x, t))
        c = c2
      }
      LetIn(x, b, t, c2) => {
        l = l.push(LocalDef(x, b, t))
        c = c2
      }
      Cast(c2, _, _) => c = c2
      _ => break
    }
  }
  (l, c)
}

///|
/// EConstr.decompose_lambda_n: aborts if not enough abstractions.
pub fn decompose_lambda_n(
  sigma : EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  if n < 0 {
    abort("Anomaly: decompose_lambda_n: integer parameter must be positive")
  }
  let mut l = @list.List([])
  let mut c = c
  let mut n = n
  while n != 0 {
    match kind(sigma, c) {
      Lambda(x, t, c2) => {
        l = l.prepend((x, t))
        c = c2
        n -= 1
      }
      Cast(c2, _, _) => c = c2
      _ => abort("Anomaly: decompose_lambda_n: not enough abstractions")
    }
  }
  (l, c)
}

///|
/// EConstr.decompose_lambda_n_assum: [n] counts the lambdas only.
pub fn decompose_lambda_n_assum(
  sigma : EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) {
  if n < 0 {
    abort(
      "Anomaly: decompose_lambda_n_assum: integer parameter must be positive.",
    )
  }
  let mut l = @kernel.empty_rel_context
  let mut c = c
  let mut n = n
  while n != 0 {
    match kind(sigma, c) {
      Lambda(x, t, c2) => {
        l = l.push(LocalAssum(x, t))
        c = c2
        n -= 1
      }
      LetIn(x, b, t, c2) => {
        l = l.push(LocalDef(x, b, t))
        c = c2
      }
      Cast(c2, _, _) => c = c2
      _ => abort("Anomaly: decompose_lambda_n_assum: not enough abstractions.")
    }
  }
  (l, c)
}

///|
/// EConstr.decompose_lambda_n_decls_opt: [n] counts lambdas and let-ins.
pub fn decompose_lambda_n_decls_opt(
  sigma : EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr)? {
  if n < 0 {
    abort(
      "Anomaly: decompose_lambda_n_decls_opt: integer parameter must be positive.",
    )
  }
  let mut l = @kernel.empty_rel_context
  let mut c = c
  let mut n = n
  while n != 0 {
    match kind(sigma, c) {
      Lambda(x, t, c2) => {
        l = l.push(LocalAssum(x, t))
        c = c2
        n -= 1
      }
      LetIn(x, b, t, c2) => {
        l = l.push(LocalDef(x, b, t))
        c = c2
        n -= 1
      }
      Cast(c2, _, _) => c = c2
      _ => return None
    }
  }
  Some((l, c))
}

///|
/// EConstr.decompose_lambda_n_decls: aborts if not enough abstractions.
pub fn decompose_lambda_n_decls_e(
  sigma : EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) {
  match decompose_lambda_n_decls_opt(sigma, n, c) {
    Some(r) => r
    None => abort("Anomaly: decompose_lambda_n_decls: not enough abstractions.")
  }
}

///|
/// EConstr.to_lambda
pub fn to_lambda(
  sigma : EvarMap,
  n : Int32,
  prod : @kernel.Constr,
) -> @kernel.Constr {
  if n == 0 {
    prod
  } else {
    match kind(sigma, prod) {
      Prod(na, ty, bd) => Lambda(na, ty, to_lambda(sigma, n - 1, bd))
      Cast(c, _, _) => to_lambda(sigma, n, c)
      _ => abort("Anomaly: Not enough products.")
    }
  }
}

///|
/// EConstr.decompose_prod: the binders are innermost first.
pub fn decompose_prod_e(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  let mut l = @list.List([])
  let mut c = c
  while true {
    match kind(sigma, c) {
      Prod(x, t, c2) => {
        l = l.prepend((x, t))
        c = c2
      }
      Cast(c2, _, _) => c = c2
      _ => break
    }
  }
  (l, c)
}

///|
/// EConstr.decompose_prod_n: aborts if not enough products.
pub fn decompose_prod_n(
  sigma : EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  if n < 0 {
    abort("Anomaly: decompose_prod_n: integer parameter must be positive")
  }
  let mut l = @list.List([])
  let mut c = c
  let mut n = n
  while n != 0 {
    match kind(sigma, c) {
      Prod(x, t, c2) => {
        l = l.prepend((x, t))
        c = c2
        n -= 1
      }
      Cast(c2, _, _) => c = c2
      _ => abort("Anomaly: decompose_prod_n: not enough products")
    }
  }
  (l, c)
}

///|
/// EConstr.decompose_prod_decls
pub fn decompose_prod_decls_e(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) {
  let mut l = @kernel.empty_rel_context
  let mut c = c
  while true {
    match kind(sigma, c) {
      Prod(x, t, c2) => {
        l = l.push(LocalAssum(x, t))
        c = c2
      }
      LetIn(x, b, t, c2) => {
        l = l.push(LocalDef(x, b, t))
        c = c2
      }
      Cast(c2, _, _) => c = c2
      _ => break
    }
  }
  (l, c)
}

///|
/// EConstr.decompose_prod_n_decls: aborts if not enough assumptions.
pub fn decompose_prod_n_decls_e(
  sigma : EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) {
  if n < 0 {
    abort(
      "Anomaly: decompose_prod_n_decls: integer parameter must be positive.",
    )
  }
  let mut l = @kernel.empty_rel_context
  let mut c = c
  let mut n = n
  while n != 0 {
    match kind(sigma, c) {
      Prod(x, t, c2) => {
        l = l.push(LocalAssum(x, t))
        c = c2
        n -= 1
      }
      LetIn(x, b, t, c2) => {
        l = l.push(LocalDef(x, b, t))
        c = c2
        n -= 1
      }
      Cast(c2, _, _) => c = c2
      _ => abort("Anomaly: decompose_prod_n_decls: not enough assumptions.")
    }
  }
  (l, c)
}

///|
/// EConstr.prod_decls
pub fn prod_decls(sigma : EvarMap, t : @kernel.Constr) -> @kernel.RelContext {
  decompose_prod_decls_e(sigma, t).0
}

///|
/// EConstr.existential_type
pub fn existential_type(sigma : EvarMap, ev : EExistential) -> @kernel.Constr {
  sigma.existential_type(ev)
}

// Equality ------------------------------------------------------------------

///|
/// Constr.kind_nocast_gen (with [kind] = [EConstr.kind sigma]): strips casts
/// and flattens nested applications.
fn kind_nocast(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  match kind(sigma, c) {
    Cast(c, _, _) => kind_nocast(sigma, c)
    App(h, outer) as k =>
      match kind_nocast(sigma, h) {
        App(h, inner) => App(h, inner + outer)
        _ => k
      }
    k => k
  }
}

///|
/// EConstr.eq_existential
pub fn eq_existential_e(
  sigma : EvarMap,
  eq : (@kernel.Constr, @kernel.Constr) -> Bool raise?,
  e1 : EExistential,
  e2 : EExistential,
) -> Bool raise? {
  if e1.0 == e2.0 {
    let args1 = expand_existential(sigma, e1)
    let args2 = expand_existential(sigma, e2)
    if args1.length() != args2.length() {
      return false
    }
    for i in 0..<args1.length() {
      if !eq(args1[i], args2[i]) {
        return false
      }
    }
    true
  } else {
    false
  }
}

///|
fn compare_gen(
  sigma : EvarMap,
  eq_inst : ((@kernel.GlobRef, Int32)?, @kernel.Instance, @kernel.Instance) -> Bool raise?,
  eq_sort : (@kernel.Sort, @kernel.Sort) -> Bool raise?,
  eq_evars : (EExistential, EExistential) -> Bool raise?,
  eq_constr : (Int32, @kernel.Constr, @kernel.Constr) -> Bool raise?,
  nargs : Int32,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Bool raise? {
  physical_equal(c1, c2) ||
  @kernel.compare_head_gen_leq_with(
    eq_inst,
    eq_sort,
    eq_evars,
    eq_constr,
    eq_constr,
    nargs,
    kind_nocast(sigma, c1),
    kind_nocast(sigma, c2),
  )
}

///|
/// EConstr.eq_constr: syntactic equality modulo evar expansion and
/// universe normalisation.
pub fn eq_constr_e(
  sigma : EvarMap,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Bool {
  fn eq(nargs : Int32, c1 : @kernel.Constr, c2 : @kernel.Constr) -> Bool {
    // (not in upstream: deep applications by a loop)
    @kernel.eq_app_spine(
      c => kind_nocast(sigma, c),
      c => kind_nocast(sigma, c),
      true,
      eq,
      (nargs, c1, c2) => {
        compare_gen(
          sigma,
          (_, i1, i2) => EInstance::equal(sigma, i1, i2),
          (s1, s2) => ESorts::equal(sigma, s1, s2),
          (e1, e2) => eq_existential_e(sigma, (a, b) => eq(0, a, b), e1, e2),
          eq,
          nargs,
          c1,
          c2,
        )
      },
      nargs,
      c1,
      c2,
    )
  }

  eq(0, c1, c2)
}

///|
/// EConstr.eq_constr_nounivs
pub fn eq_constr_nounivs(
  sigma : EvarMap,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Bool {
  fn eq(nargs : Int32, c1 : @kernel.Constr, c2 : @kernel.Constr) -> Bool {
    // (not in upstream: deep applications by a loop)
    @kernel.eq_app_spine(
      c => kind_nocast(sigma, c),
      c => kind_nocast(sigma, c),
      true,
      eq,
      (nargs, c1, c2) => {
        compare_gen(
          sigma,
          (_, _, _) => true,
          (_, _) => true,
          (e1, e2) => eq_existential_e(sigma, (a, b) => eq(0, a, b), e1, e2),
          eq,
          nargs,
          c1,
          c2,
        )
      },
      nargs,
      c1,
      c2,
    )
  }

  eq(0, c1, c2)
}

///|
/// EConstr.compare_constr: compares the heads with [cmp] on subterms.
pub fn compare_constr(
  sigma : EvarMap,
  cmp : (@kernel.Constr, @kernel.Constr) -> Bool raise?,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Bool raise? {
  let eq_inst : ((@kernel.GlobRef, Int32)?, @kernel.Instance, @kernel.Instance) -> Bool raise? = (
    _,
    i1,
    i2,
  ) => EInstance::equal(sigma, i1, i2)
  let eq_sort : (@kernel.Sort, @kernel.Sort) -> Bool raise? = (s1, s2) => {
    ESorts::equal(sigma, s1, s2)
  }
  compare_gen(
    sigma,
    eq_inst,
    eq_sort,
    (e1, e2) => eq_existential_e(sigma, cmp, e1, e2),
    (_, a, b) => cmp(a, b),
    0,
    c1,
    c2,
  )
}

///|
fn cmp_inductives(
  cv_pb : @kernel.ConvPb,
  mind : @kernel.MutualInductiveBody,
  ind : Int32,
  nargs : Int32,
  u1 : @kernel.Instance,
  u2 : @kernel.Instance,
  cstrs : UnivProblemSet,
) -> UnivProblemSet {
  match mind.mind_variance {
    None => enforce_eq_instances_univs(false, u1, u2, cstrs)
    Some(variances) => {
      let num_param_arity = @kernel.inductive_cumulativity_arguments(mind, ind)
      if num_param_arity != nargs {
        enforce_eq_instances_univs(false, u1, u2, cstrs)
      } else {
        compare_cumulative_instances(cv_pb, variances, u1, u2, cstrs)
      }
    }
  }
}

///|
fn cmp_constructors(
  mind : @kernel.MutualInductiveBody,
  ind : Int32,
  cns : Int32,
  nargs : Int32,
  u1 : @kernel.Instance,
  u2 : @kernel.Instance,
  cstrs : UnivProblemSet,
) -> UnivProblemSet {
  match mind.mind_variance {
    None => enforce_eq_instances_univs(false, u1, u2, cstrs)
    Some(_) => {
      let num_cnstr_args = @kernel.constructor_cumulativity_arguments(
        mind, ind, cns,
      )
      if num_cnstr_args != nargs {
        enforce_eq_instances_univs(false, u1, u2, cstrs)
      } else {
        let mut cstrs = enforce_eq_qualities(u1.quals, u2.quals, cstrs)
        guard u1.univs.length() == u2.univs.length() else {
          abort("cmp_constructors: instance length mismatch")
        }
        for i, l1 in u1.univs {
          cstrs = cstrs.add(UWeak(l1, u2.univs[i]))
        }
        cstrs
      }
    }
  }
}

///|
fn eq_universes(
  env : @kernel.Env,
  sigma : EvarMap,
  cstrs : Ref[UnivProblemSet],
  cv_pb : @kernel.ConvPb,
  refargs : (@kernel.GlobRef, Int32)?,
  l : @kernel.Instance,
  l2 : @kernel.Instance,
) -> Bool {
  if l.is_empty() {
    if !l2.is_empty() {
      abort("eq_universes: instance length mismatch")
    }
    return true
  }
  let l = EInstance::kind(sigma, l)
  let l2 = EInstance::kind(sigma, l2)
  match refargs {
    Some((ConstRef(c), 1)) if env.is_array_type(c) => {
      cstrs.val = compare_cumulative_instances(
        cv_pb,
        [VIrrelevant],
        l,
        l2,
        cstrs.val,
      )
      true
    }
    None | Some((ConstRef(_), _)) => {
      cstrs.val = enforce_eq_instances_univs(true, l, l2, cstrs.val)
      true
    }
    Some((VarRef(_), _)) => abort("eq_universes: variables have no instance")
    Some((IndRef(ind), nargs)) => {
      let mind = env.lookup_mind(ind.mind)
      cstrs.val = cmp_inductives(cv_pb, mind, ind.idx, nargs, l, l2, cstrs.val)
      true
    }
    Some((ConstructRef(c), nargs)) => {
      let mind = env.lookup_mind(c.ind.mind)
      cstrs.val = cmp_constructors(
        mind,
        c.ind.idx,
        c.idx,
        nargs,
        l,
        l2,
        cstrs.val,
      )
      true
    }
  }
}

///|
fn test_constr_universes(
  env : @kernel.Env,
  sigma : EvarMap,
  leq : Bool,
  nargs : Int32,
  m : @kernel.Constr,
  n : @kernel.Constr,
) -> UnivProblemSet? {
  if physical_equal(m, n) {
    return Some(univ_problem_set_empty)
  }
  let cstrs = Ref(univ_problem_set_empty)
  let cv_pb : @kernel.ConvPb = if leq { CUMUL } else { CONV }
  let eq_univs = (refargs, l, l2) => {
    eq_universes(env, sigma, cstrs, CONV, refargs, l, l2)
  }
  let leq_univs = (refargs, l, l2) => {
    eq_universes(env, sigma, cstrs, cv_pb, refargs, l, l2)
  }
  let eq_sorts = (s1 : @kernel.Sort, s2 : @kernel.Sort) => {
    let s1 = ESorts::kind(sigma, s1)
    let s2 = ESorts::kind(sigma, s2)
    if s1 != s2 {
      cstrs.val = cstrs.val.add(UEq(s1, s2))
    }
    true
  }
  let leq_sorts = (s1 : @kernel.Sort, s2 : @kernel.Sort) => {
    let s1 = ESorts::kind(sigma, s1)
    let s2 = ESorts::kind(sigma, s2)
    if s1 != s2 {
      cstrs.val = cstrs.val.add(ULe(s1, s2))
    }
    true
  }
  fn eq_constr2(nargs : Int32, m : @kernel.Constr, n : @kernel.Constr) -> Bool {
    // (not in upstream: deep applications by a loop)
    @kernel.eq_app_spine(
      c => kind_nocast(sigma, c),
      c => kind_nocast(sigma, c),
      true,
      eq_constr2,
      (nargs, m, n) => {
        @kernel.compare_head_gen_leq_with(
          eq_univs,
          eq_sorts,
          (e1, e2) => {
            eq_existential_e(sigma, (a, b) => eq_constr2(0, a, b), e1, e2)
          },
          eq_constr2,
          eq_constr2,
          nargs,
          kind_nocast(sigma, m),
          kind_nocast(sigma, n),
        )
      },
      nargs,
      m,
      n,
    )
  }

  let res = if leq {
    fn leq_constr2(
      nargs : Int32,
      m : @kernel.Constr,
      n : @kernel.Constr,
    ) -> Bool {
      physical_equal(m, n) ||
      @kernel.compare_head_gen_leq_with(
        leq_univs,
        leq_sorts,
        (e1, e2) => {
          eq_existential_e(sigma, (a, b) => eq_constr2(0, a, b), e1, e2)
        },
        eq_constr2,
        leq_constr2,
        nargs,
        kind_nocast(sigma, m),
        kind_nocast(sigma, n),
      )
    }

    leq_constr2(nargs, m, n)
  } else {
    @kernel.compare_head_gen_leq_with(
      eq_univs,
      eq_sorts,
      (e1, e2) => eq_existential_e(sigma, (a, b) => eq_constr2(0, a, b), e1, e2),
      eq_constr2,
      eq_constr2,
      nargs,
      kind_nocast(sigma, m),
      kind_nocast(sigma, n),
    )
  }
  if res {
    Some(cstrs.val)
  } else {
    None
  }
}

///|
/// EConstr.eq_constr_universes: syntactic equality up to universes; returns
/// the universe problems needed for the terms to be equal, or [None].
pub fn eq_constr_universes(
  env : @kernel.Env,
  sigma : EvarMap,
  nargs~ : Int32 = 0,
  m : @kernel.Constr,
  n : @kernel.Constr,
) -> UnivProblemSet? {
  test_constr_universes(env, sigma, false, nargs, m, n)
}

///|
/// EConstr.leq_constr_universes: cumulativity up to universes.
pub fn leq_constr_universes(
  env : @kernel.Env,
  sigma : EvarMap,
  nargs~ : Int32 = 0,
  m : @kernel.Constr,
  n : @kernel.Constr,
) -> UnivProblemSet? {
  test_constr_universes(env, sigma, true, nargs, m, n)
}

// Generic traversals --------------------------------------------------------

///|
fn map_instance(
  sigma : EvarMap,
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  evk : Int32,
  args : @clib.SList[@kernel.Constr],
) -> @clib.SList[@kernel.Constr] raise? {
  let evi = sigma.find(evk) catch {
    _ => abort("unknown evar in a term (ill-scoped term)")
  }
  let ctx = evar_filtered_context(evi).to_array()
  fn go(
    i : Int32,
    args : @clib.SList[@kernel.Constr],
  ) -> @clib.SList[@kernel.Constr] raise? {
    match (i < ctx.length(), args.view()) {
      (false, None) => @clib.SList::empty()
      (true, Some((Some(c), rem))) => {
        let c2 = f(c)
        let rem2 = go(i + 1, rem)
        if physical_equal(c2, c) && physical_equal(rem2, rem) {
          args
        } else if c2 is Var(id) && id == ctx[i].id() {
          @clib.SList::default(rem2)
        } else {
          @clib.SList::cons(c2, rem2)
        }
      }
      (true, Some((None, rem))) => {
        let c : @kernel.Constr = Var(ctx[i].id())
        let c2 = f(c)
        let rem2 = go(i + 1, rem)
        if physical_equal(c2, c) && physical_equal(rem2, rem) {
          args
        } else {
          @clib.SList::cons(c2, rem2)
        }
      }
      _ => abort("map_instance: instance mismatch")
    }
  }

  go(0, args)
}

///|
/// EConstr.map: maps [f] on the immediate subterms of the head-normalised
/// [c]; for an undefined evar, [f] is mapped on its (expanded) instance.
pub fn map_e(
  sigma : EvarMap,
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  c : @kernel.Constr,
) -> @kernel.Constr raise? {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) => {
      let args2 = map_instance(sigma, f, evk, args)
      if physical_equal(args2, args) {
        c
      } else {
        Evar(evk, args2)
      }
    }
    _ => @kernel.map_constr(f, c)
  }
}

///|
/// [let rec f c = map_e sigma f (whd c) in f c] (not in upstream, where
/// such functions recurse into every argument: the last argument of an
/// application is followed by a loop, so that deep terms do not exhaust a
/// small stack (a browser's); the steps are the same, in the same order)
pub fn map_e_whd(
  sigma : EvarMap,
  whd : (@kernel.Constr) -> @kernel.Constr raise?,
  c : @kernel.Constr,
) -> @kernel.Constr raise? {
  // the applications met, their head and arguments, and the maps of their
  // head and arguments but the last one
  let spine : Array[
    (
      @kernel.Constr,
      @kernel.Constr,
      Array[@kernel.Constr],
      @kernel.Constr,
      Array[@kernel.Constr],
    ),
  ] = []
  let leaf = for c = c {
    let w = whd_evar(sigma, whd(c))
    match w {
      App(h, args) if args.length() > 0 => {
        let h2 = map_e_whd(sigma, whd, h)
        let n = args.length()
        let args2 = []
        for i in 0..<(n - 1) {
          args2.push(map_e_whd(sigma, whd, args[i]))
        }
        spine.push((w, h, args, h2, args2))
        continue args[n - 1]
      }
      _ => break map_e(sigma, c => map_e_whd(sigma, whd, c), w)
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (w, h, args, h2, args2) = spine[i]
    let n = args.length()
    let mut same = physical_equal(h2, h) && physical_equal(r, args[n - 1])
    for j in 0..<(n - 1) {
      same = same && physical_equal(args2[j], args[j])
    }
    args2.push(r)
    r = if same { w } else { @kernel.mk_app(h2, args2) }
  }
  r
}

///|
/// EConstr.map_with_binders
pub fn[A] map_with_binders_e(
  sigma : EvarMap,
  g : (A) -> A raise?,
  f : (A, @kernel.Constr) -> @kernel.Constr raise?,
  l : A,
  c : @kernel.Constr,
) -> @kernel.Constr raise? {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) => {
      let args2 = map_instance(sigma, c => f(l, c), evk, args)
      if physical_equal(args2, args) {
        c
      } else {
        Evar(evk, args2)
      }
    }
    _ => @kernel.map_with_binders(g, f, l, c)
  }
}

///|
/// EConstr.map_existential
pub fn map_existential(
  sigma : EvarMap,
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  ev : EExistential,
) -> EExistential raise? {
  let (evk, args) = ev
  let args2 = map_instance(sigma, f, evk, args)
  if physical_equal(args2, args) {
    ev
  } else {
    (evk, args2)
  }
}

///|
/// EConstr.iter
pub fn iter_e(
  sigma : EvarMap,
  f : (@kernel.Constr) -> Unit raise?,
  c : @kernel.Constr,
) -> Unit raise? {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) =>
      for a in expand_existential0(sigma, (evk, args)) {
        f(a)
      }
    _ => @kernel.iter_constr(f, c)
  }
}

///|
/// EConstr.iter_with_binders
pub fn[A] iter_with_binders_e(
  sigma : EvarMap,
  g : (A) -> A raise?,
  f : (A, @kernel.Constr) -> Unit raise?,
  n : A,
  c : @kernel.Constr,
) -> Unit raise? {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) =>
      for a in expand_existential0(sigma, (evk, args)) {
        f(n, a)
      }
    _ => @kernel.iter_with_binders(g, f, n, c)
  }
}

///|
/// EConstr.fold
pub fn[A] fold_e(
  sigma : EvarMap,
  f : (A, @kernel.Constr) -> A raise?,
  acc : A,
  c : @kernel.Constr,
) -> A raise? {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) => {
      let mut acc = acc
      for a in expand_existential0(sigma, (evk, args)) {
        acc = f(acc, a)
      }
      acc
    }
    _ => @kernel.fold_constr(f, acc, c)
  }
}

///|
/// EConstr.fold_with_binders
pub fn[A, B] fold_with_binders_e(
  sigma : EvarMap,
  g : (A) -> A raise?,
  f : (A, B, @kernel.Constr) -> B raise?,
  e : A,
  acc : B,
  c : @kernel.Constr,
) -> B raise? {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) => {
      let mut acc = acc
      for a in expand_existential0(sigma, (evk, args)) {
        acc = f(e, acc, a)
      }
      acc
    }
    _ => @kernel.fold_with_binders(g, f, e, acc, c)
  }
}

///|
/// EConstr.map_branches
pub fn map_branches(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  br : Array[@kernel.CaseBranch],
) -> Array[@kernel.CaseBranch] raise? {
  // [Constr.map_branches]: [Array.map] of [map_under_context], then the
  // original array if every branch is physically unchanged
  let br2 = br.map(b => {
    let body = f(b.body)
    if physical_equal(body, b.body) {
      b
    } else {
      { names: b.names, body, }
    }
  })
  for i, b in br2 {
    if !physical_equal(b, br[i]) {
      return br2
    }
  }
  br
}

///|
/// EConstr.map_return_predicate
pub fn map_return_predicate(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  p : @kernel.CaseReturn,
) -> @kernel.CaseReturn raise? {
  let body = f(p.body)
  if physical_equal(body, p.body) {
    p
  } else {
    { ..p, body, }
  }
}

///|
fn add_universes_of_relevance(
  sigma : EvarMap,
  acc : (
    @sorted_set.SortedSet[@kernel.Quality],
    @sorted_set.SortedSet[@kernel.Level],
  ),
  r : @kernel.Relevance,
) -> (
  @sorted_set.SortedSet[@kernel.Quality],
  @sorted_set.SortedSet[@kernel.Level],
) {
  // NB this normalizes above_prop to Relevant which makes it disappear
  match ERelevance::kind(sigma, r) {
    Irrelevant | Relevant => acc
    RelevanceVar(q) => (acc.0.insert(QVar(q)), acc.1)
  }
}

///|
/// EConstr.universes_of_constr: the sort variables and universe levels of
/// the term, including those of the types of the undefined evars occurring
/// in it.
pub fn universes_of_constr_e(
  init~ : (
    @sorted_set.SortedSet[@kernel.Quality],
    @sorted_set.SortedSet[@kernel.Level],
  ) = (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty()),
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (
  @sorted_set.SortedSet[@kernel.Quality],
  @sorted_set.SortedSet[@kernel.Level],
) {
  let visit_instance = (
    acc : (
      @sorted_set.SortedSet[@kernel.Quality],
      @sorted_set.SortedSet[@kernel.Level],
    ),
    u : @kernel.Instance,
  ) => {
    let (qs, us) = EInstance::kind(sigma, u).levels()
    (acc.0.union(qs), acc.1.union(us))
  }
  let visit_sort = (
    acc : (
      @sorted_set.SortedSet[@kernel.Quality],
      @sorted_set.SortedSet[@kernel.Level],
    ),
    s : @kernel.Sort,
  ) => {
    let add_levels = (
      us : @sorted_set.SortedSet[@kernel.Level],
      u : @kernel.Universe,
    ) => {
      let mut us = us
      for l in u.levels() {
        us = us.insert(l)
      }
      us
    }
    match ESorts::kind(sigma, s) {
      Type(u) => (acc.0, add_levels(acc.1, u))
      GSort(q, u) => (acc.0.insert(QGlobal(q)), add_levels(acc.1, u))
      VSort(q, u) => (acc.0.insert(QVar(q)), add_levels(acc.1, u))
      SProp | Prop | Set => acc
    }
  }
  let rel = (acc, r) => add_universes_of_relevance(sigma, acc, r)
  let rel_annots = (acc, nas : Array[@kernel.BinderAnnot]) => {
    let mut acc = acc
    for na in nas {
      acc = rel(acc, na.relevance)
    }
    acc
  }
  fn aux(
    s : (
      @sorted_set.SortedSet[@kernel.Quality],
      @sorted_set.SortedSet[@kernel.Level],
    ),
    c : @kernel.Constr,
  ) -> (
    @sorted_set.SortedSet[@kernel.Quality],
    @sorted_set.SortedSet[@kernel.Level],
  ) {
    let kc = kind(sigma, c)
    // Vars.visit_kind_univs
    let s = match kc {
      Prod(na, _, _) | Lambda(na, _, _) | LetIn(na, _, _, _) =>
        rel(s, na.relevance)
      Case(_, _, _, ret, _, _, brs) => {
        let mut s = rel(s, ret.relevance)
        s = rel_annots(s, ret.names)
        for br in brs {
          s = rel_annots(s, br.names)
        }
        s
      }
      Proj(_, r, _) => rel(s, r)
      Fix({ decl, .. }) | CoFix({ decl, .. }) => rel_annots(s, decl.names)
      _ => s
    }
    let s = match kc {
      Const(_, u) | Ind(_, u) | Construct(_, u) => visit_instance(s, u)
      Sort(srt) => visit_sort(s, srt)
      Array(u, _, _, _) => visit_instance(s, u)
      Case(_, u, _, _, _, _, _) => visit_instance(s, u)
      _ => s
    }
    match kc {
      Evar(k, _) => {
        let concl = evar_concl(
          sigma.find_undefined(k) catch {
            _ => abort("unknown evar in a term (ill-scoped term)")
          },
        )
        fold_e(sigma, aux, aux(s, concl), kc)
      }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.fold_app_spine(c => kind(sigma, c), aux, s, kc)
      _ => fold_e(sigma, aux, s, kc)
    }
  }

  aux(init, c)
}

// Vars ----------------------------------------------------------------------

///|
/// EConstr.Vars.substituend: a term together with a cache of its lifts.
struct Substituend {
  sinfo : Bool // closed
  sit : @kernel.Constr
}

///|
/// EConstr.Vars (namespace). Substitutions are arrays (OCaml lists) whose
/// first element substitutes [Rel 1].
pub(all) struct Vars {}

///|
pub fn Vars::exliftn(el : @kernel.Lift, c : @kernel.Constr) -> @kernel.Constr {
  @kernel.exliftn(el, c)
}

///|
pub fn Vars::lift(n : Int32, c : @kernel.Constr) -> @kernel.Constr {
  @kernel.lift(n, c)
}

///|
pub fn Vars::liftn(n : Int32, m : Int32, c : @kernel.Constr) -> @kernel.Constr {
  @kernel.liftn(n, m, c)
}

///|
pub fn Vars::substnl(
  subst : Array[@kernel.Constr],
  n : Int32,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.substnl(subst, n, c)
}

///|
pub fn Vars::substl(
  subst : Array[@kernel.Constr],
  c : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.substl(subst, c)
}

///|
pub fn Vars::subst1(c : @kernel.Constr, r : @kernel.Constr) -> @kernel.Constr {
  @kernel.subst1(c, r)
}

///|
pub fn Vars::substnl_decl(
  subst : Array[@kernel.Constr],
  n : Int32,
  d : @kernel.RelDecl,
) -> @kernel.RelDecl {
  d.map(c => @kernel.substnl(subst, n, c))
}

///|
pub fn Vars::substl_decl(
  subst : Array[@kernel.Constr],
  d : @kernel.RelDecl,
) -> @kernel.RelDecl {
  Vars::substnl_decl(subst, 0, d)
}

///|
pub fn Vars::subst1_decl(
  c : @kernel.Constr,
  d : @kernel.RelDecl,
) -> @kernel.RelDecl {
  Vars::substnl_decl([c], 0, d)
}

///|
/// Vars.make_substituend
pub fn Vars::make_substituend(c : @kernel.Constr) -> Substituend {
  { sinfo: @kernel.closed0(c), sit: c, }
}

///|
/// Vars.lift_substituend
pub fn Vars::lift_substituend(n : Int32, s : Substituend) -> @kernel.Constr {
  if s.sinfo || n == 0 {
    s.sit
  } else {
    @kernel.lift(n, s.sit)
  }
}

///|
/// Vars.replace_vars: substitutes variables, also inside evar instances.
pub fn Vars::replace_vars(
  sigma : EvarMap,
  subst : @list.List[(String, @kernel.Constr)],
  c : @kernel.Constr,
) -> @kernel.Constr {
  replace_vars_evd(sigma, subst, c)
}

///|
/// Vars.subst_var: substitutes [Var id] by [Rel 1].
pub fn Vars::subst_var(
  sigma : EvarMap,
  id : String,
  t : @kernel.Constr,
) -> @kernel.Constr {
  replace_vars_evd(sigma, @list.List([(id, Rel(1))]), t)
}

///|
/// Vars.substn_vars: [substn_vars(p, [id1;...;idn], t)] substitutes
/// [Var idj] by [Rel (p+j-1)].
pub fn Vars::substn_vars(
  sigma : EvarMap,
  p : Int32,
  vars : Array[String],
  c : @kernel.Constr,
) -> @kernel.Constr {
  let subst : Array[(String, @kernel.Constr)] = []
  for i, var_ in vars {
    subst.push((var_, Rel(p + i)))
  }
  replace_vars_evd(sigma, list_of_array(subst), c)
}

///|
/// Vars.subst_vars
pub fn Vars::subst_vars(
  sigma : EvarMap,
  vars : Array[String],
  c : @kernel.Constr,
) -> @kernel.Constr {
  Vars::substn_vars(sigma, 1, vars, c)
}

///|
priv suberror LocalOccur

///|
/// Iterate [f] on the subterms of [c], seen through the evar map, calling
/// [on_rel(n, m)] on each [Rel(m)] under [n] extra binders.
fn occur_check(
  sigma : EvarMap,
  on_rel : (Int32, Int32) -> Bool,
  n : Int32,
  term : @kernel.Constr,
) -> Bool {
  // (not as upstream: the last argument of an application is followed by a
  // loop, so that deep terms do not exhaust a small stack)
  fn occur_rec(
    n : Int32,
    h : ExpandHandle,
    c : @kernel.Constr,
  ) -> Unit raise LocalOccur {
    for h = h, c = c {
      let (h, knd) = expand_kind(sigma, h, c)
      match knd {
        Rel(m) => {
          if on_rel(n, m) {
            raise LocalOccur
          }
          break
        }
        Evar(evk, l) => {
          let evi = sigma.find_undefined(evk) catch {
            _ => abort("unknown evar in a term (ill-scoped term)")
          }
          let l = expand_instance(skip=true, evi, h, l)
          l.skip_iter(c => occur_rec(n, h, c))
          break
        }
        App(hd, args) if args.length() > 0 => {
          occur_rec(n, h, hd)
          for a in args[:args.length() - 1] {
            occur_rec(n, h, a)
          }
          continue h, args[args.length() - 1]
        }
        _ => {
          let g : (Int32) -> Int32 raise LocalOccur = n => n + 1
          expand_iter_with_binders(sigma, g, occur_rec, n, h, knd)
          break
        }
      }
    }
  }
  try {
    occur_rec(n, expand_empty_handle, term)
    true
  } catch {
    LocalOccur => false
  }
}

///|
/// EConstr.Expand.iter_with_binders
pub fn[A] expand_iter_with_binders(
  sigma : EvarMap,
  g : (A) -> A raise?,
  f : (A, ExpandHandle, @kernel.Constr) -> Unit raise?,
  l : A,
  h : ExpandHandle,
  knd : @kernel.Constr,
) -> Unit raise? {
  fn iterate(n : Int32, l : A) -> A raise? {
    let mut l = l
    for _ in 0..<n {
      l = g(l)
    }
    l
  }
  match knd {
    Evar(evk, args) => {
      let evi = sigma.find_undefined(evk) catch {
        _ => abort("unknown evar in a term (ill-scoped term)")
      }
      let args = expand_instance(skip=false, evi, h, args)
      args.skip_iter(c => f(l, h, c))
    }
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_, _)
    | Ind(_, _)
    | Construct(_, _)
    | Int(_)
    | Float(_)
    | String(_) => ()
    Cast(c, _, t) => {
      f(l, h, c)
      f(l, h, t)
    }
    Prod(_, t, c) | Lambda(_, t, c) => {
      f(l, h, t)
      f(g(l), h.liftn(1), c)
    }
    LetIn(_, b, t, c) => {
      f(l, h, b)
      f(l, h, t)
      f(g(l), h.liftn(1), c)
    }
    App(c, args) => {
      f(l, h, c)
      for a in args {
        f(l, h, a)
      }
    }
    Case(_, _, pms, p, iv, c, bl) => {
      for a in pms {
        f(l, h, a)
      }
      let np = p.names.length()
      f(iterate(np, l), h.liftn(np), p.body)
      match iv {
        NoInvert => ()
        CaseInvert(ix) =>
          for a in ix {
            f(l, h, a)
          }
      }
      f(l, h, c)
      for b in bl {
        let nb = b.names.length()
        f(iterate(nb, l), h.liftn(nb), b.body)
      }
    }
    Proj(_, _, c) => f(l, h, c)
    Fix({ decl, .. }) | CoFix({ decl, .. }) => {
      for t in decl.types {
        f(l, h, t)
      }
      let n = decl.types.length()
      let l2 = iterate(n, l)
      let h2 = h.liftn(n)
      for b in decl.bodies {
        f(l2, h2, b)
      }
    }
    Array(_, t, def, ty) => {
      for a in t {
        f(l, h, a)
      }
      f(l, h, def)
      f(l, h, ty)
    }
  }
}

///|
/// Vars.noccurn: [Rel n] does not occur in [term] (seen through [sigma]).
pub fn Vars::noccurn(sigma : EvarMap, n : Int32, term : @kernel.Constr) -> Bool {
  occur_check(sigma, (n, m) => m == n, n, term)
}

///|
/// Vars.noccur_between: no [Rel p] with [n <= p < n+m] occurs in [term].
pub fn Vars::noccur_between(
  sigma : EvarMap,
  n : Int32,
  m : Int32,
  term : @kernel.Constr,
) -> Bool {
  occur_check(sigma, (n, p) => n <= p && p < n + m, n, term)
}

///|
/// Vars.closedn: all [Rel]s of [c] are bound or [<= n].
pub fn Vars::closedn(sigma : EvarMap, n : Int32, c : @kernel.Constr) -> Bool {
  occur_check(sigma, (n, m) => m > n, n, c)
}

///|
/// Vars.closed0
pub fn Vars::closed0(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  Vars::closedn(sigma, 0, c)
}

///|
pub fn Vars::subst_univs_level_constr(
  subst : @kernel.SortLevelSubst,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.subst_univs_level_constr(subst, c)
}

///|
pub fn Vars::subst_instance_context(
  u : @kernel.Instance,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  @kernel.subst_instance_context(u, ctx)
}

///|
pub fn Vars::subst_instance_constr(
  u : @kernel.Instance,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.subst_instance_constr(u, c)
}

///|
pub fn Vars::subst_instance_relevance(
  u : @kernel.Instance,
  r : @kernel.Relevance,
) -> @kernel.Relevance {
  @kernel.subst_instance_relevance(u, r)
}

///|
pub fn Vars::subst_of_rel_context_instance(
  ctx : @kernel.RelContext,
  subst : Array[@kernel.Constr],
) -> Array[@kernel.Constr] {
  @kernel.subst_of_rel_context_instance(ctx, subst)
}

///|
pub fn Vars::liftn_rel_context(
  n : Int32,
  k : Int32,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  let decls = ctx.to_array() // most recent first
  let len = decls.length()
  let out : Array[@kernel.RelDecl] = []
  for i = len - 1; i >= 0; i = i - 1 {
    // the i-th declaration (from the most recent) lives under len-1-i binders
    let depth = len - 1 - i
    out.push(decls[i].map(c => @kernel.liftn(n, k + depth, c)))
  }
  @kernel.RelContext::of_oldest_first(out)
}

///|
pub fn Vars::lift_rel_context(
  n : Int32,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  Vars::liftn_rel_context(n, 1, ctx)
}

///|
pub fn Vars::substnl_rel_context(
  subst : Array[@kernel.Constr],
  n : Int32,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  let decls = ctx.to_array()
  let len = decls.length()
  let out : Array[@kernel.RelDecl] = []
  for i = len - 1; i >= 0; i = i - 1 {
    let depth = len - 1 - i
    out.push(decls[i].map(c => @kernel.substnl(subst, n + depth, c)))
  }
  @kernel.RelContext::of_oldest_first(out)
}

///|
pub fn Vars::substl_rel_context(
  subst : Array[@kernel.Constr],
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  Vars::substnl_rel_context(subst, 0, ctx)
}

///|
pub fn Vars::smash_rel_context(ctx : @kernel.RelContext) -> @kernel.RelContext {
  @kernel.smash_rel_context(ctx)
}

// Environments --------------------------------------------------------------

///|
/// EConstr.push_rel
pub fn push_rel(d : @kernel.RelDecl, env : @kernel.Env) -> @kernel.Env {
  env.push_rel(d)
}

///|
/// EConstr.push_rel_context
pub fn push_rel_context(
  ctx : @kernel.RelContext,
  env : @kernel.Env,
) -> @kernel.Env {
  env.push_rel_context(ctx)
}

///|
/// EConstr.push_named
pub fn push_named(
  status : @kernel.VarStatus,
  d : @kernel.NamedDecl,
  env : @kernel.Env,
) -> @kernel.Env {
  env.push_named(status, d)
}

///|
/// EConstr.rel_context
pub fn rel_context(env : @kernel.Env) -> @kernel.RelContext {
  env.rel_context()
}

///|
/// EConstr.named_context
pub fn named_context(env : @kernel.Env) -> @list.List[@kernel.NamedDecl] {
  env.named_context()
}

///|
/// EConstr.lookup_rel: [None] where OCaml raises [Not_found].
pub fn lookup_rel(n : Int32, env : @kernel.Env) -> @kernel.RelDecl? {
  env.lookup_rel_opt(n)
}

///|
/// EConstr.lookup_named: [None] where OCaml raises [Not_found].
pub fn lookup_named(id : String, env : @kernel.Env) -> @kernel.NamedDecl? {
  env.lookup_named(id)
}

///|
/// EConstr.match_named_context_val
pub fn match_named_context_val(
  c : @kernel.NamedContextVal,
) -> (@kernel.VarStatus, @kernel.NamedDecl, @kernel.NamedContextVal)? {
  c.destruct()
}

///|
/// EConstr.identity_subst_val
pub fn identity_subst_val(
  ctx : @kernel.NamedContextVal,
) -> @clib.SList[@kernel.Constr] {
  @clib.SList::defaultn(ctx.length(), @clib.SList::empty())
}

///|
/// EConstr.constant_value_in
pub fn constant_value_in(
  env : @kernel.Env,
  sigma : EvarMap,
  cu : (@kernel.Constant, @kernel.Instance),
) -> @kernel.Constr raise {
  let (kn, u) = cu
  let u = EInstance::kind(sigma, u)
  let cb = lookup_constant(env, sigma, kn)
  match cb.const_body {
    Def(b) => @kernel.subst_instance_constr(u, b)
    OpaqueDef(_) => raise @kernel.NotEvaluableConst(IsOpaque)
    Undef(_) => raise @kernel.NotEvaluableConst(NoBody)
    Primitive(p) => raise @kernel.NotEvaluableConst(IsPrimitive(u, p))
    Symbol(b) =>
      match env.lookup_rewrite_rules(kn) {
        Some(r) => raise @kernel.NotEvaluableConst(HasRules(u, b, r))
        None => abort("constant_value_in: symbol without rules")
      }
  }
}

///|
/// EConstr.fresh_global
pub fn fresh_global_e(
  loc? : @lib.Loc,
  rigid~ : Rigid = univ_flexible,
  names? : @kernel.Instance,
  env : @kernel.Env,
  sigma : EvarMap,
  gr : @kernel.GlobRef,
) -> (EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(loc?, rigid~, names?, env, gr)
}

// Cases ---------------------------------------------------------------------

///|
/// EConstr.expand_case
pub fn expand_case_e(
  env : @kernel.Env,
  sigma : EvarMap,
  case_ : @kernel.Constr,
) -> @kernel.ExpandedCase {
  match kind(sigma, case_) {
    Case(ci, u, pms, p, iv, c, bl) =>
      @kernel.expand_case(env, ci, u, pms, p, iv, c, bl)
    _ => abort("expand_case: not a case")
  }
}

///|
/// EConstr.contract_case: rebuilds a [Case] node from its expanded form.
pub fn contract_case_e(
  env : @kernel.Env,
  sigma : EvarMap,
  ec : @kernel.ExpandedCase,
) -> @kernel.Constr {
  let ci = ec.ci
  let (mib, mip) = @kernel.lookup_mind_specif(env, ci.ind)
  let (arity, p) = match
    decompose_lambda_n_decls_opt(sigma, mip.mind_nrealdecls + 1, ec.ret) {
    Some(v) => v
    None =>
      abort(
        "Anomaly: contract_case: not enough abstractions in return predicate.",
      )
  }
  let (u, pms) = match arity.decls {
    More(LocalAssum(_, ty), ..) => {
      let (ind, args) = decompose_app_e(sigma, ty)
      let (ind, u) = dest_ind(sigma, ind) catch {
        _ => abort("contract_case: not an inductive")
      }
      if ind != ci.ind {
        abort("contract_case: inductive mismatch")
      }
      let dummy = Array::make(mip.mind_nrealdecls, mk_prop)
      let pms = args[0:mib.mind_nparams].map(c => @kernel.substl(dummy, c))
      (u, pms)
    }
    _ => abort("contract_case")
  }
  let names_of = (ctx : @kernel.RelContext) => {
    ctx.oldest_first().map(d => d.annot())
  }
  let ret : @kernel.CaseReturn = {
    names: names_of(arity),
    body: p,
    relevance: ec.ret_relevance,
  }
  let branches = ec.branches.mapi((i, br) => {
    let (ctx, br) = match
      decompose_lambda_n_decls_opt(sigma, mip.mind_consnrealdecls[i], br) {
      Some(v) => v
      None =>
        abort("Anomaly: contract_case: not enough abstractions in branch \{i}.")
    }
    ({ names: names_of(ctx), body: br, } : @kernel.CaseBranch)
  })
  Case(ci, u, pms, ret, ec.invert, ec.scrutinee, branches)
}

///|
/// EConstr.expand_branch: the typed context in which the branch lives.
pub fn expand_branch_e(
  env : @kernel.Env,
  _sigma : EvarMap,
  u : @kernel.Instance,
  pms : Array[@kernel.Constr],
  c : @kernel.Constructor,
  br : @kernel.CaseBranch,
) -> @kernel.RelContext {
  let (mib, mip) = @kernel.lookup_mind_specif(env, c.ind)
  let paramdecl = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
  let paramsubst = @kernel.subst_of_rel_context_instance(paramdecl, pms)
  let (ctx, _) = mip.mind_nf_lc[c.idx - 1]
  let n = mip.mind_consnrealdecls[c.idx - 1]
  let ctx : @kernel.RelContext = {
    decls: list_of_array(ctx.to_array()[0:n].iter().collect()),
  }
  @kernel.instantiate_context(u, paramsubst, br.names, ctx)
}
