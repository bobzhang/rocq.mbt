// Port of kernel/cooking.ml: kernel-level discharging of local declarations
// over global constants and inductive types.
//
// Cooking is made of 4 steps:
//   1. expansion of global constants by applying them to the section
//      subcontext they depend on
//   2. substitution of named universe variables by de Bruijn universe
//      variables
//   3. substitution of named term variables by de Bruijn term variables
//   4. generalization of terms over the section subcontext they depend on
//      (note that the generalization over universe variable is implicit)

///|
/// The generalization to be done on a specific judgment:
/// [a:T,b:U,c:V(a) ⊢ w(a,c):W(a,c)  ~~>  ⊢ λxz.w(a,c)[a,c:=x,z]:...]
/// An abstr_info is both the context x:T,z:V(x) to generalize (skipping y
/// which does not occur), and the substitution [a↦x,c↦z] where x and z are
/// canonical de Bruijn indices: only the instantiation [a,c] is kept.
pub(all) struct AbstrInfo {
  /// Context over which to generalize (e.g. x:T,z:V(x))
  abstr_ctx : NamedContext
  /// Universe context over which to generalize
  abstr_auctx : AbstractContext
  /// Universe substitution represented as an instance
  abstr_ausubst : Instance
}

///|
/// The instantiation to apply to generalized declarations so that they
/// behave as if not generalized (local definitions of the context are
/// dropped).
pub(all) struct AbstrInstInfo {
  /// The variables to reapply (excluding "let"s of the context), in reverse
  /// order
  abstr_rev_inst : Array[String]
  /// Abstracted universe variables to reapply
  abstr_uinst : Instance
}

///|
/// ['a entry_map]: per constant and per mutual inductive.
pub(all) struct EntryMap[A] {
  consts : @sorted_map.SortedMap[Constant, A]
  minds : @sorted_map.SortedMap[MutInd, A]
}

///|
pub fn[A] EntryMap::empty() -> EntryMap[A] {
  {
    consts: @sorted_map.SortedMap::empty(),
    minds: @sorted_map.SortedMap::empty(),
  }
}

///|
pub fn[A] EntryMap::is_empty(self : EntryMap[A]) -> Bool {
  self.consts.is_empty() && self.minds.is_empty()
}

///|
/// The collection of instantiations to apply to generalized declarations so
/// that they behave as if not generalized.
pub type ExpandInfo = EntryMap[AbstrInstInfo]

///|
/// The collection of instantiations to be done on generalized declarations
/// plus the generalization to be done on a specific judgment.
pub(all) struct CookingInfo {
  expand_info : ExpandInfo
  abstr_info : AbstrInfo
}

///|
pub let empty_cooking_info : CookingInfo = {
  expand_info: EntryMap::empty(),
  abstr_info: {
    abstr_ctx: @list.List([]),
    abstr_auctx: empty_abstract_context,
    abstr_ausubst: empty_instance,
  },
}

///|
#derive(Eq, Hash)
priv enum CookRef {
  CRConst(Constant)
  CRInd(Inductive)
  CRConstruct(Constructor)
}

///|
/// (universe instance, de Bruijn indices of the arguments, number of
/// arguments)
priv struct InternalAbstrInstInfo {
  uinst : Instance
  inst_rel : Array[Int32]
  inst_length : Int32
}

///|
pub struct CookingCache {
  priv cache : Map[CookRef, InternalAbstrInstInfo]
  info : CookingInfo
  priv mut rel_ctx : RelContext?
}

///|
fn instantiate_my_gr(gr : CookRef, u : Instance) -> Constr {
  match gr {
    CRConst(c) => Const(c, u)
    CRInd(i) => Ind(i, u)
    CRConstruct(c) => Construct(c, u)
  }
}

///|
/// [top_abst_subst] and [sub_abst_rev_inst] are both most recent first; the
/// result lists, oldest first, the de Bruijn indices (in [top_abst_subst])
/// of the variables of [sub_abst_rev_inst].
fn discharge_inst(
  top_abst_subst : NamedContext,
  sub_abst_rev_inst : Array[String],
) -> Array[Int32] {
  let relargs = []
  let mut k = 1
  let mut j = 0
  for decl in top_abst_subst {
    if j >= sub_abst_rev_inst.length() {
      break
    }
    if decl.id() == sub_abst_rev_inst[j] {
      relargs.push(k)
      j += 1
    }
    k += 1
  }
  guard! j == sub_abst_rev_inst.length()
  relargs.rev()
}

///|
fn find_var(k : Int32, id : String, subst : NamedContext) -> Int32? {
  let mut k = k
  for decl in subst {
    if decl.id() == id {
      return Some(k + 1)
    }
    k += 1
  }
  None
}

///|
fn share(
  cache : Map[CookRef, InternalAbstrInstInfo],
  top_abst_subst : NamedContext,
  r : CookRef,
  modlist : ExpandInfo,
) -> InternalAbstrInstInfo? {
  match cache.get(r) {
    Some(x) => Some(x)
    None => {
      let found = match r {
        CRInd(ind) => modlist.minds.get(ind.mind)
        CRConstruct(c) => modlist.minds.get(c.ind.mind)
        CRConst(cst) => modlist.consts.get(cst)
      }
      match found {
        None => None
        Some(info) => {
          let inst = {
            uinst: info.abstr_uinst,
            inst_rel: discharge_inst(top_abst_subst, info.abstr_rev_inst),
            inst_length: info.abstr_rev_inst.length(),
          }
          cache[r] = inst
          Some(inst)
        }
      }
    }
  }
}

///|
fn make_inst(k : Int32, abstr_inst_rel : Array[Int32]) -> Array[Constr] {
  abstr_inst_rel.map(n => Rel(k + n))
}

///|
/// Cooking.discharge_proj_repr
pub fn discharge_proj_repr(r : CookingInfo, p : ProjRepr) -> ProjRepr {
  let nnewpars = r.abstr_info.abstr_ctx.fold(init=0, (n, d) => {
    if d is NLocalAssum(_, _, _) {
      n + 1
    } else {
      n
    }
  })
  { ..p, npars: p.npars + nnewpars, }
}

///|
fn expand_constr(
  cache : Map[CookRef, InternalAbstrInstInfo],
  modlist : ExpandInfo,
  top_abst_subst : NamedContext,
  c : Constr,
) -> Constr {
  fn share_univs(k : Int32, r : CookRef, u : Instance) -> Constr? {
    match share(cache, top_abst_subst, r, modlist) {
      None => None
      Some(x) =>
        Some(
          mk_app(
            instantiate_my_gr(r, x.uinst.append(u)),
            make_inst(k, x.inst_rel),
          ),
        )
    }
  }

  fn substrec(k : Int32, c : Constr) -> Constr {
    match c {
      Case(ci, u, pms, p, iv, t, br) =>
        match share(cache, top_abst_subst, CRInd(ci.ind), modlist) {
          Some(x) => {
            let u = x.uinst.append(u)
            let pms = make_inst(k, x.inst_rel) + pms
            let ci = { ..ci, npar: ci.npar + x.inst_length, }
            map_with_binders(
              k => k + 1,
              substrec,
              k,
              Case(ci, u, pms, p, iv, t, br),
            )
          }
          None => map_with_binders(k => k + 1, substrec, k, c)
        }
      Ind(ind, u) =>
        match share_univs(k, CRInd(ind), u) {
          Some(t) => t
          None => map_with_binders(k => k + 1, substrec, k, c)
        }
      Construct(cstr, u) =>
        match share_univs(k, CRConstruct(cstr), u) {
          Some(t) => t
          None => map_with_binders(k => k + 1, substrec, k, c)
        }
      Const(cst, u) =>
        match share_univs(k, CRConst(cst), u) {
          Some(t) => t
          None => map_with_binders(k => k + 1, substrec, k, c)
        }
      Proj(p, r, c1) => {
        let p2 = match
          share(cache, top_abst_subst, CRInd(p.repr.ind), modlist) {
          Some(x) =>
            { ..p, repr: { ..p.repr, npars: p.repr.npars + x.inst_length, }, }
          None => p
        }
        Proj(p2, r, substrec(k, c1))
      }
      Var(id) =>
        match find_var(k, id, top_abst_subst) {
          Some(n) => Rel(n)
          None => c
        }
      // (not in upstream: deep applications by a loop)
      App(_) => map_app_spine(c, c => substrec(k, c))
      _ => map_with_binders(k => k + 1, substrec, k, c)
    }
  }

  if modlist.is_empty() && top_abst_subst.is_empty() {
    c
  } else {
    substrec(0, c)
  }
}

///|
/// Vars.subst_univs_level_constr
pub fn subst_univs_level_constr(subst : SortLevelSubst, c : Constr) -> Constr {
  if subst.is_empty() {
    return c
  }
  let f = (u : Instance) => subst_sort_level_instance(subst, u)
  fn aux(t : Constr) -> Constr {
    let t = map_constr_relevance(r => subst_sort_level_relevance(subst, r), t)
    match t {
      Const(c, u) => if u.is_empty() { t } else { Const(c, f(u)) }
      Ind(i, u) => if u.is_empty() { t } else { Ind(i, f(u)) }
      Construct(c, u) => if u.is_empty() { t } else { Construct(c, f(u)) }
      Sort(s) => Sort(subst_sort_level_sort(subst, s))
      Case(ci, u, pms, p, iv, c, br) =>
        if u.is_empty() {
          map_constr(aux, t)
        } else {
          map_constr(aux, Case(ci, f(u), pms, p, iv, c, br))
        }
      Array(u, elems, def, ty) => Array(f(u), elems.map(aux), aux(def), aux(ty))
      // (not in upstream: deep applications by a loop)
      App(_) => map_app_spine(t, aux)
      _ => map_constr(aux, t)
    }
  }

  aux(c)
}

///|
/// UVars.subst_univs_constraints
pub fn subst_univs_constraints(
  s : SortLevelSubst,
  csts : UnivConstraints,
) -> UnivConstraints {
  let mut out = @sorted_set.SortedSet::empty()
  for c in csts {
    let l = subst_univs_level_level(s, c.left)
    let r = subst_univs_level_level(s, c.right)
    if c.kind != Lt && l == r {
      continue
    }
    out = out.insert({ left: l, kind: c.kind, right: r, })
  }
  out
}

///|
/// UVars.subst_poly_constraints
pub fn subst_poly_constraints(
  s : SortLevelSubst,
  csts : PConstraints,
) -> PConstraints {
  let mut elims = @sorted_set.SortedSet::empty()
  for c in csts.elims {
    elims = elims.insert({
      left: subst_sort_level_quality(s, c.left),
      right: subst_sort_level_quality(s, c.right),
    })
  }
  { elims, univs: subst_univs_constraints(s, csts.univs), }
}

///|
/// UVars.AbstractContext.union
pub fn AbstractContext::union(
  self : AbstractContext,
  other : AbstractContext,
) -> AbstractContext {
  {
    names: {
      quals: self.names.quals + other.names.quals,
      univs: self.names.univs + other.names.univs,
    },
    constraints: self.constraints.union(other.constraints),
  }
}

///|
/// The main expanding/substitution functions, performing the three first
/// steps.
fn expand_subst0(
  cache : Map[CookRef, InternalAbstrInstInfo],
  expand_info : ExpandInfo,
  abstr_ctx : NamedContext,
  abstr_ausubst : Instance,
  c : Constr,
) -> Constr {
  let c = expand_constr(cache, expand_info, abstr_ctx, c)
  subst_univs_level_constr(make_instance_subst(abstr_ausubst), c)
}

///|
fn CookingCache::expand_subst(self : CookingCache, c : Constr) -> Constr {
  expand_subst0(
    self.cache,
    self.info.expand_info,
    self.info.abstr_info.abstr_ctx,
    self.info.abstr_info.abstr_ausubst,
    c,
  )
}

///|
/// Term.it_mkProd_wo_LetIn: let-ins are substituted.
fn it_mk_prod_wo_letin(c : Constr, ctx : RelContext) -> Constr {
  ctx.decls.fold(init=c, (c, d) => {
    match d {
      LocalAssum(na, t) => Prod(na, t, c)
      LocalDef(_, b, _) => subst1(b, c)
    }
  })
}

///|
/// Adding the final abstraction step, type case.
pub fn abstract_as_type(cache : CookingCache, t : Constr) -> Constr {
  it_mk_prod_wo_letin(
    cache.expand_subst(t),
    rel_context_of_cooking_cache(cache),
  )
}

///|
/// Adding the final abstraction step, term case.
pub fn abstract_as_body(cache : CookingCache, c : Constr) -> Constr {
  it_mk_lambda_or_letin(
    cache.expand_subst(c),
    rel_context_of_cooking_cache(cache),
  )
}

///|
/// Adding the final abstraction step, sort case (for universes).
pub fn abstract_as_sort(cache : CookingCache, s : Sort) -> Sort {
  match cache.expand_subst(Sort(s)) {
    Sort(s) => s
    _ => abort("abstract_as_sort")
  }
}

///|
/// Absorb a named context in the transformation which turns a judgment
/// [G, Δ ⊢ ΠΩ.J] into [⊢ ΠG.ΠΔ.((ΠΩ.J)[σ][τ])].
fn abstract_named_context(
  expand_info : ExpandInfo,
  abstr_ausubst : Instance,
  hyps : NamedContext,
) -> NamedContext {
  let usubst = make_instance_subst(abstr_ausubst)
  let mut abstr_ctx : NamedContext = @list.List([])
  for decl in hyps.to_array().rev() {
    let cache = Map([])
    let decl = match decl {
      NLocalDef(id, r, b, t) => {
        let r = subst_sort_level_relevance(usubst, r)
        let b = expand_subst0(cache, expand_info, abstr_ctx, abstr_ausubst, b)
        let t = expand_subst0(cache, expand_info, abstr_ctx, abstr_ausubst, t)
        NLocalDef(id, r, b, t)
      }
      NLocalAssum(id, r, t) => {
        let r = subst_sort_level_relevance(usubst, r)
        let t = expand_subst0(cache, expand_info, abstr_ctx, abstr_ausubst, t)
        NLocalAssum(id, r, t)
      }
    }
    abstr_ctx = abstr_ctx.prepend(decl)
  }
  abstr_ctx
}

///|
/// Context.Named.Declaration.to_rel_decl
pub fn NamedDecl::to_rel_decl(self : NamedDecl) -> RelDecl {
  match self {
    NLocalAssum(id, r, t) => LocalAssum({ name: Name(id), relevance: r, }, t)
    NLocalDef(id, r, b, t) => LocalDef({ name: Name(id), relevance: r, }, b, t)
  }
}

///|
pub fn create_cache(info : CookingInfo) -> CookingCache {
  { cache: Map([]), info, rel_ctx: None, }
}

///|
pub fn rel_context_of_cooking_cache(cache : CookingCache) -> RelContext {
  match cache.rel_ctx {
    Some(c) => c
    None => {
      let abstr_info = cache.info.abstr_info
      let named_ctx = abstract_named_context(
        cache.info.expand_info,
        abstr_info.abstr_ausubst,
        abstr_info.abstr_ctx,
      )
      let c = { decls: named_ctx.map(d => d.to_rel_decl()), }
      cache.rel_ctx = Some(c)
      c
    }
  }
}

///|
/// Context.Named.instance_list with the identity: the variables of the
/// assumptions of [hyps], oldest first.
fn named_instance_ids(hyps : NamedContext) -> Array[String] {
  let out = []
  for d in hyps {
    if d is NLocalAssum(id, _, _) {
      out.push(id)
    }
  }
  out.rev()
}

///|
/// Cooking.make_cooking_info: turn a named context [hyps] and a universe
/// context [uctx] into the information needed to generalize over them.
pub fn make_cooking_info(
  recursive~ : MutInd?,
  expand_info : ExpandInfo,
  hyps : NamedContext,
  uctx : UContext,
) -> (CookingInfo, AbstrInstInfo) {
  let abstr_rev_inst = named_instance_ids(hyps).rev()
  let (abstr_ausubst, abstr_auctx) = abstract_universes(uctx)
  let abstr_info = { abstr_ctx: hyps, abstr_auctx, abstr_ausubst, }
  let abstr_inst_info = { abstr_rev_inst, abstr_uinst: abstr_ausubst, }
  let info = { expand_info, abstr_info, }
  let info = match recursive {
    None => info
    Some(ind) =>
      {
        ..info,
        expand_info: {
          ..info.expand_info,
          minds: info.expand_info.minds.insert(ind, abstr_inst_info),
        },
      }
  }
  (info, abstr_inst_info)
}

///|
pub fn names_info(info : CookingInfo) -> @sorted_set.SortedSet[String] {
  info.abstr_info.abstr_ctx.fold(init=@sorted_set.SortedSet::empty(), (accu, d) => {
    accu.insert(d.id())
  })
}

///|
pub fn universe_context_of_cooking_info(info : CookingInfo) -> AbstractContext {
  info.abstr_info.abstr_auctx
}

///|
/// Context.Named.instance mkVar: the variables of the assumptions, oldest
/// first.
pub fn instance_of_cooking_info(info : CookingInfo) -> Array[Constr] {
  named_instance_ids(info.abstr_info.abstr_ctx).map(id => Var(id))
}

///|
pub fn instance_of_cooking_cache(cache : CookingCache) -> Array[Constr] {
  instance_of_cooking_info(cache.info)
}

///|
/// Cooking.discharge_abstract_universe_context: lift the abstract context
/// [auctx] (relative to [abstr]'s universes) over [abstr]'s universes.
fn discharge_abstract_universe_context(
  abstr : AbstrInfo,
  auctx : AbstractContext,
) -> (AbstrInfo, (Int32, Int32), AbstractContext) {
  let n = abstr.abstr_auctx.size()
  if n == (0, 0) {
    // Optimization: still need to take the union for the constraints
    // between globals
    (abstr, n, abstr.abstr_auctx.union(auctx))
  } else {
    let subst = abstr.abstr_ausubst
    let suff = make_abstract_instance(auctx)
    let ainst = subst.append(suff)
    let substf = make_instance_subst(ainst)
    let auctx = {
      ..auctx,
      constraints: subst_poly_constraints(substf, auctx.constraints),
    }
    let auctx2 = abstr.abstr_auctx.union(auctx)
    ({ ..abstr, abstr_ausubst: ainst, }, n, auctx2)
  }
}

///|
pub fn lift_mono_univs(
  info : CookingInfo,
  ctx : UContext,
) -> (CookingInfo, UContext) {
  // No monomorphic constants in a polymorphic section
  guard! info.abstr_info.abstr_auctx.is_empty()
  (info, ctx)
}

///|
/// Cooking.lift_poly_univs: the constant is quantified over [auctx]; it has
/// to be quantified further over the section universes.
pub fn lift_poly_univs(
  info : CookingInfo,
  auctx : AbstractContext,
) -> (CookingInfo, (Int32, Int32), AbstractContext) {
  let (abstr_info, n, auctx) = discharge_abstract_universe_context(
    info.abstr_info,
    auctx,
  )
  ({ ..info, abstr_info, }, n, auctx)
}

///|
pub fn[A] lift_private_mono_univs(info : CookingInfo, a : A) -> A {
  guard! info.abstr_info.abstr_auctx.is_empty()
  guard! info.abstr_info.abstr_ausubst.is_empty()
  a
}

///|
/// Cooking.lift_private_poly_univs: the private universes of a polymorphic
/// opaque proof.
pub fn lift_private_poly_univs(
  info : CookingInfo,
  ctx : ContextSet,
) -> ContextSet {
  {
    ..ctx,
    constraints: subst_univs_constraints(
      make_instance_subst(info.abstr_info.abstr_ausubst),
      ctx.constraints,
    ),
  }
}

///|
pub fn lift_quality(info : CookingInfo, q : Quality) -> Quality {
  subst_sort_level_quality(
    make_instance_subst(info.abstr_info.abstr_ausubst),
    q,
  )
}

///|
pub fn lift_relevance(info : CookingInfo, r : Relevance) -> Relevance {
  subst_sort_level_relevance(
    make_instance_subst(info.abstr_info.abstr_ausubst),
    r,
  )
}
