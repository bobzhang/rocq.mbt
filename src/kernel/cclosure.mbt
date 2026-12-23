// Port of kernel/cClosure.ml: the lazy reduction machine with sharing,
// used by conversion and by weak-head normalization.

///|
/// CClosure.mode
#derive(Eq, Debug)
pub(all) enum ReductionMode {
  Conversion
  Reduction
}

///|
/// CClosure.red_state: [Ntrl] neutral (cannot create a redex),
/// [Cstr] head normal form that may create a redex, [Red] may be reducible.
#derive(Eq, Debug)
pub(all) enum RedState {
  Ntrl
  Cstr
  Red
}

///|
fn neutr(s : RedState) -> RedState {
  match s {
    Ntrl => Ntrl
    Red | Cstr => Red
  }
}

///|
fn is_red(s : RedState) -> Bool {
  s is Red
}

///|
/// Names.tableKey applied to universe-instantiated constants.
#derive(Eq, Debug)
pub(all) enum TableKey {
  ConstKey(Constant, Instance)
  VarKey(String)
  RelKey(Int32)
}

///|
pub fn TableKey::hash_key(self : TableKey) -> Int32 {
  match self {
    ConstKey(c, _) => c.user_hash()
    VarKey(id) => Hash::hash(id) + 1
    RelKey(n) => n * 31 + 2
  }
}

///|
/// CClosure.fconstr: a mutable, annotated clone of terms.
pub(all) struct FConstr {
  mut mark : RedState
  mut term : FTerm
}

///|
/// CClosure.fterm
pub(all) enum FTerm {
  FRel(Int32)
  FAtom(Constr)
  FFlex(TableKey)
  FInd(Inductive, Instance)
  FConstruct(Constructor, Instance, Array[FConstr])
  FApp(FConstr, Array[FConstr])
  FProj(Projection, Relevance, FConstr)
  FFix(Fixpoint, USubs)
  FCoFix(CoFixpoint, USubs)
  FCaseT(
    CaseInfo,
    Instance,
    Array[Constr],
    CaseReturn,
    FConstr,
    Array[CaseBranch],
    USubs,
  )
  FCaseInvert(
    CaseInfo,
    Instance,
    Array[Constr],
    CaseReturn,
    Array[FConstr],
    FConstr,
    Array[CaseBranch],
    USubs,
  )
  FLambda(Int32, @list.List[(BinderAnnot, Constr)], Constr, USubs)
  FProd(BinderAnnot, FConstr, Constr, USubs)
  FLetIn(BinderAnnot, FConstr, FConstr, Constr, USubs)
  FEvar(Int32, Array[Constr], USubs, EvarRepack)
  FInt(Int64)
  FFloat(Double)
  FString(Bytes)
  FArray(Instance, Parray[FConstr], FConstr, Int32)
  FLIFT(Int32, FConstr)
  FCLOS(Constr, USubs)
  FIrrelevant
  FLOCKED
}

///|
pub type EvarRepack = (Int32, Array[Constr]) -> Constr

///|
/// CClosure.subs_content
pub(all) enum SubsContent {
  Regular(FConstr)
  HigherOrder(Int32, FConstr)
}

///|
/// CClosure.usubs: an explicit substitution and a universe instance.
pub(all) struct USubs {
  subs : Subs[SubsContent]
  univs : Instance
}

///|
pub fn FConstr::fterm_of(self : FConstr) -> FTerm {
  self.term
}

///|
pub fn FConstr::set_ntrl(self : FConstr) -> Unit {
  self.mark = Ntrl
}

///|
fn update(v1 : FConstr, mark : RedState, t : FTerm) -> Unit {
  v1.mark = mark
  v1.term = t
}

///|
/// CClosure.evar_expansion
pub(all) enum EvarExpansion {
  EvarDefined(Constr)
  EvarUndefined(Int32, Array[Constr])
}

///|
/// CClosure.evar_handler
pub(all) struct EvarHandler {
  evar_expand : (Int32, @clib.SList[Constr]) -> EvarExpansion
  evar_repack : (Int32, Array[Constr]) -> Constr
  evar_irrelevant : (Int32, @clib.SList[Constr]) -> Bool
  qvar_irrelevant : (QVar) -> Bool
  qual_equal : (Quality, Quality) -> Bool
  abstr_const : (Constant) -> ConstantBody
}

///|
pub fn default_evar_handler(env : Env) -> EvarHandler {
  {
    evar_expand: (_, _) => abort("evar_expand: no evars in the kernel"),
    evar_repack: (_, _) => abort("evar_repack: no evars in the kernel"),
    evar_irrelevant: (_, _) => abort("evar_irrelevant: no evars in the kernel"),
    qvar_irrelevant: q => {
      if !env.qualities().mem(QVar(q)) {
        abort("qvar_irrelevant: undeclared quality")
      }
      false
    },
    qual_equal: (a, b) => a == b,
    abstr_const: _ => abort("abstr_const: unknown constant"),
  }
}

///|
pub(all) struct InfosCache {
  i_env : Env
  i_sigma : EvarHandler
  i_share : Bool
  i_univs : UGraph
  i_mode : ReductionMode
}

///|
/// CClosure.clos_infos
pub(all) struct ClosInfos {
  i_flags : Reds
  i_relevances : @list.List[Relevance]
  i_cache : InfosCache
}

///|
pub fn ClosInfos::flags(self : ClosInfos) -> Reds {
  self.i_flags
}

///|
pub fn ClosInfos::env(self : ClosInfos) -> Env {
  self.i_cache.i_env
}

///|
pub fn ClosInfos::univs(self : ClosInfos) -> UGraph {
  self.i_cache.i_univs
}

///|
pub fn ClosInfos::push_relevance(
  self : ClosInfos,
  x : BinderAnnot,
) -> ClosInfos {
  { ..self, i_relevances: self.i_relevances.prepend(x.relevance), }
}

///|
pub fn ClosInfos::push_relevances(
  self : ClosInfos,
  nas : Array[BinderAnnot],
) -> ClosInfos {
  let mut l = self.i_relevances
  for x in nas {
    l = l.prepend(x.relevance)
  }
  { ..self, i_relevances: l, }
}

///|
pub fn ClosInfos::set_relevances(
  self : ClosInfos,
  r : @list.List[Relevance],
) -> ClosInfos {
  { ..self, i_relevances: r, }
}

///|
/// CClosure.stack_member
pub(all) enum StackMember {
  Zapp(Array[FConstr])
  ZcaseT(
    CaseInfo,
    Instance,
    Array[Constr],
    CaseReturn,
    Array[CaseBranch],
    USubs,
  )
  Zproj(ProjRepr, Relevance)
  Zfix(FConstr, Stack)
  Zprimitive(
    CPrimitive,
    (Constant, Instance),
    @list.List[FConstr],
    @list.List[(ArgKind, FConstr)],
  )
  Zshift(Int32)
  Zupdate(FConstr)
}

///|
pub type Stack = @list.List[StackMember]

///|
pub let empty_stack : Stack = @list.List([])

///|
pub fn append_stack(v : Array[FConstr], s : Stack) -> Stack {
  if v.length() == 0 {
    return s
  }
  match s {
    More(Zapp(l), tail=s) => s.prepend(Zapp(v + l))
    _ => s.prepend(Zapp(v))
  }
}

///|
fn zshift(n : Int32, s : Stack) -> Stack {
  if n == 0 {
    return s
  }
  match s {
    More(Zshift(k), tail=s) => s.prepend(Zshift(n + k))
    _ => s.prepend(Zshift(n))
  }
}

///|
pub fn stack_args_size(s : Stack) -> Int32 {
  match s {
    More(Zapp(v), tail=s) => v.length() + stack_args_size(s)
    More(Zshift(_), tail=s) => stack_args_size(s)
    More(Zupdate(_), tail=s) => stack_args_size(s)
    _ => 0
  }
}

///|
fn usubs_shft(n : Int32, e : USubs) -> USubs {
  { subs: subs_shft(n, e.subs), univs: e.univs, }
}

///|
fn usubs_lift(e : USubs) -> USubs {
  { subs: subs_lift(e.subs), univs: e.univs, }
}

///|
fn usubs_liftn(n : Int32, e : USubs) -> USubs {
  { subs: subs_liftn(n, e.subs), univs: e.univs, }
}

///|
/// CClosure.lft_fconstr: always creates a new cell.
fn lft_fconstr(n : Int32, ft : FConstr) -> FConstr {
  match ft.term {
    FInd(_, _)
    | FFlex(ConstKey(_, _) | VarKey(_))
    | FInt(_)
    | FFloat(_)
    | FString(_)
    | FIrrelevant => ft
    FConstruct(_, _, args) if args.length() == 0 => ft
    FRel(i) => { mark: ft.mark, term: FRel(i + n), }
    FLambda(k, tys, f, e) =>
      { mark: Cstr, term: FLambda(k, tys, f, usubs_shft(n, e)), }
    FFix(fx, e) => { mark: Cstr, term: FFix(fx, usubs_shft(n, e)), }
    FCoFix(cfx, e) => { mark: Cstr, term: FCoFix(cfx, usubs_shft(n, e)), }
    FLIFT(k, m) => lft_fconstr(n + k, m)
    FConstruct(c, u, args) =>
      { mark: Cstr, term: FConstruct(c, u, args.map(a => lft_fconstr(n, a))), }
    FArray(u, ar, ty, l) => { mark: Cstr, term: FArray(u, ar, ty, l + n), }
    FLOCKED => abort("lft_fconstr: locked")
    _ => { mark: ft.mark, term: FLIFT(n, ft), }
  }
}

///|
pub fn lift_fconstr(k : Int32, f : FConstr) -> FConstr {
  if k == 0 {
    f
  } else {
    lft_fconstr(k, f)
  }
}

///|
fn relift_fconstr(el : Lift, v : FConstr) -> FConstr {
  match v.term {
    FRel(i) => { mark: v.mark, term: FRel(reloc_rel(i, el)), }
    FFlex(RelKey(p)) => lift_fconstr(reloc_rel(p, el) - p, v)
    FApp(f, ve) =>
      {
        mark: v.mark,
        term: FApp(relift_fconstr(el, f), ve.map(x => relift_fconstr(el, x))),
      }
    FCaseT(ci, u, pms, p, c, ve, env) =>
      {
        mark: v.mark,
        term: FCaseT(
          ci,
          u,
          pms,
          p,
          relift_fconstr(el, c),
          ve,
          lift_subs(el, env),
        ),
      }
    FCaseInvert(ci, u, pms, p, indices, c, ve, env) =>
      {
        mark: v.mark,
        term: FCaseInvert(
          ci,
          u,
          pms,
          p,
          indices.map(x => relift_fconstr(el, x)),
          relift_fconstr(el, c),
          ve,
          lift_subs(el, env),
        ),
      }
    FFix(fx, e) => { mark: v.mark, term: FFix(fx, lift_subs(el, e)), }
    FCoFix(cfx, e) => { mark: v.mark, term: FCoFix(cfx, lift_subs(el, e)), }
    FProj(p, r, c) =>
      { mark: v.mark, term: FProj(p, r, relift_fconstr(el, c)), }
    FLambda(len, tys, f, e) =>
      { mark: v.mark, term: FLambda(len, tys, f, lift_subs(el, e)), }
    FProd(n, t, c, e) =>
      {
        mark: v.mark,
        term: FProd(n, relift_fconstr(el, t), c, lift_subs(el, e)),
      }
    FLetIn(n, b, t, f, e) =>
      {
        mark: v.mark,
        term: FLetIn(
          n,
          relift_fconstr(el, b),
          relift_fconstr(el, t),
          f,
          lift_subs(el, e),
        ),
      }
    FEvar(ev, args, env, repack) =>
      { mark: v.mark, term: FEvar(ev, args, lift_subs(el, env), repack), }
    FLIFT(lft, a) => relift_fconstr(el_shft(lft, el), a)
    FArray(u, t, ty, lft) => {
      let el = el_shft(lft, el)
      let t = t.map(x => relift_fconstr(el, x))
      let ty = relift_fconstr(el, ty)
      { mark: v.mark, term: FArray(u, t, ty, 0), }
    }
    FConstruct(c, u, args) =>
      {
        mark: v.mark,
        term: FConstruct(c, u, args.map(x => relift_fconstr(el, x))),
      }
    FCLOS(t, env) => { mark: v.mark, term: FCLOS(t, lift_subs(el, env)), }
    FFlex(ConstKey(_, _) | VarKey(_))
    | FInd(_, _)
    | FAtom(_)
    | FInt(_)
    | FFloat(_)
    | FString(_)
    | FIrrelevant => v
    FLOCKED => v
  }
}

///|
fn lift_subs(el : Lift, e : USubs) -> USubs {
  { subs: lift_subst(relift_subs_content, el, e.subs), univs: e.univs, }
}

///|
fn relift_subs_content(el : Lift, c : SubsContent) -> SubsContent {
  match c {
    Regular(v) => Regular(relift_fconstr(el, v))
    HigherOrder(n, v) => HigherOrder(n, relift_fconstr(el_liftn(n, el), v))
  }
}

///|
fn clos_rel(e : Subs[SubsContent], i : Int32) -> SubsContent {
  match expand_rel(i, e) {
    Ok((n, Regular(mt))) | Ok((n, HigherOrder(0, mt))) =>
      Regular(lift_fconstr(n, mt))
    Ok((n, HigherOrder(nargs, mt))) =>
      HigherOrder(nargs, relift_fconstr(el_liftn(nargs, el_shft(n, el_id)), mt))
    Err((k, None)) => Regular({ mark: Ntrl, term: FRel(k), })
    Err((k, Some(p))) =>
      Regular(lift_fconstr(k - p, { mark: Red, term: FFlex(RelKey(p)), }))
  }
}

///|
fn compact_stack(head : FConstr, stk : Stack) -> Stack {
  let mut depth = 0
  let mut s = stk
  while true {
    match s {
      More(Zshift(k), tail=rest) => {
        depth += k
        s = rest
      }
      More(Zupdate(m), tail=rest) => {
        let h2 = lft_fconstr(depth, head)
        update(m, h2.mark, h2.term)
        s = rest
      }
      _ => break
    }
  }
  zshift(depth, s)
}

///|
fn zupdate(info : ClosInfos, m : FConstr, s : Stack) -> Stack {
  if info.i_cache.i_share && is_red(m.mark) {
    let s2 = compact_stack(m, s)
    m.term = FLOCKED
    s2.prepend(Zupdate(m))
  } else {
    s
  }
}

///|
fn usubst_instance(e : USubs, u2 : Instance) -> Instance {
  if e.univs.is_empty() {
    u2
  } else {
    subst_instance_instance(e.univs, u2)
  }
}

///|
fn usubst_sort(e : USubs, s : Sort) -> Sort {
  if e.univs.is_empty() {
    s
  } else {
    subst_instance_sort(e.univs, s)
  }
}

///|
fn usubst_relevance(e : USubs, r : Relevance) -> Relevance {
  if e.univs.is_empty() {
    r
  } else {
    subst_instance_relevance(e.univs, r)
  }
}

///|
fn usubst_binder(e : USubs, x : BinderAnnot) -> BinderAnnot {
  let r = usubst_relevance(e, x.relevance)
  if physical_equal(r, x.relevance) || r == x.relevance {
    x
  } else {
    { name: x.name, relevance: r, }
  }
}

///|
/// Term.decompose_lambda
pub fn decompose_lambda(
  c : Constr,
) -> (@list.List[(BinderAnnot, Constr)], Constr) {
  let mut l = @list.List([])
  let mut c = c
  while true {
    match c {
      Lambda(na, t, b) => {
        l = l.prepend((na, t))
        c = b
      }
      Cast(t, _, _) => c = t
      _ => break
    }
  }
  (l, c)
}

///|
fn mk_lambda(env : USubs, t : Constr) -> FTerm {
  let (rvars, t2) = decompose_lambda(t)
  FLambda(rvars.length(), rvars.rev(), t2, env)
}

///|
fn dest_flambda(
  clos_fun : (USubs, Constr) -> FConstr,
  t : FConstr,
) -> (BinderAnnot, FConstr, FConstr) {
  match t.term {
    FLambda(_, More((na, ty), tail=Empty), b, e) =>
      (usubst_binder(e, na), clos_fun(e, ty), clos_fun(usubs_lift(e), b))
    FLambda(n, More((na, ty), tail=tys), b, e) =>
      (
        usubst_binder(e, na),
        clos_fun(e, ty),
        { mark: t.mark, term: FLambda(n - 1, tys, b, usubs_lift(e)), },
      )
    _ => abort("destFLambda")
  }
}

///|
/// CClosure.mk_clos: optimizes variable access.
pub fn mk_clos(e : USubs, t : Constr) -> FConstr {
  match t {
    Rel(i) =>
      match clos_rel(e.subs, i) {
        Regular(v) => v
        HigherOrder(_, _) => abort("Uncaught pattern variable")
      }
    Var(x) => { mark: Red, term: FFlex(VarKey(x)), }
    Const(c, u) =>
      { mark: Red, term: FFlex(ConstKey(c, usubst_instance(e, u))), }
    Sort(s) => { mark: Ntrl, term: FAtom(Sort(usubst_sort(e, s))), }
    Meta(_) => { mark: Ntrl, term: FAtom(t), }
    Ind(kn, u) => { mark: Ntrl, term: FInd(kn, usubst_instance(e, u)), }
    Construct(kn, u) =>
      { mark: Cstr, term: FConstruct(kn, usubst_instance(e, u), []), }
    Int(i) => { mark: Cstr, term: FInt(i), }
    Float(f) => { mark: Cstr, term: FFloat(f), }
    String(s) => { mark: Cstr, term: FString(s), }
    _ => { mark: Red, term: FCLOS(t, e), }
  }
}

///|
pub fn injectu(c : Constr, u : Instance) -> FConstr {
  mk_clos({ subs: subs_id(0), univs: u, }, c)
}

///|
pub fn inject(c : Constr) -> FConstr {
  injectu(c, empty_instance)
}

///|
fn mk_irrelevant() -> FConstr {
  { mark: Cstr, term: FIrrelevant, }
}

///|
pub fn ClosInfos::is_irrelevant(self : ClosInfos, r : Relevance) -> Bool {
  match self.i_cache.i_mode {
    Reduction => false
    Conversion =>
      match r {
        Irrelevant => true
        RelevanceVar(q) => (self.i_cache.i_sigma.qvar_irrelevant)(q)
        Relevant => false
      }
  }
}

///|
pub fn ClosInfos::eq_quality(
  self : ClosInfos,
  q1 : Quality,
  q2 : Quality,
) -> Bool {
  (self.i_cache.i_sigma.qual_equal)(q1, q2)
}

///|
/// CClosure.table_val
pub(all) enum TableVal {
  TDef(FConstr, Array[Bool])
  TUndef
  TPrimitive(CPrimitive)
  TSymbol(Instance, Bool, Array[MachineRewriteRule])
}

///|
/// [Names.eq_table_key (eq_pair eq_constant_key UVars.Instance.equal)]: the
/// equality of the keys of [CClosure.KeyTable] (constants compared with
/// [Constant.UserOrd.equal]).
pub fn TableKey::eq_key(k1 : TableKey, k2 : TableKey) -> Bool {
  physical_equal(k1, k2) ||
  (match (k1, k2) {
    (ConstKey(c1, u1), ConstKey(c2, u2)) => c1.user_equal(c2) && u1 == u2
    (VarKey(id1), VarKey(id2)) => id1 == id2
    (RelKey(n1), RelKey(n2)) => n1 == n2
    _ => false
  })
}

///|
/// CClosure.Table.t
pub struct ClosTab {
  tab : Map[Int32, Array[(TableKey, TableVal)]]
}

///|
pub fn create_tab() -> ClosTab {
  { tab: Map([]), }
}

///|
fn table_value_of(info : ClosInfos, r : TableKey) -> TableVal {
  let env = info.i_cache.i_env
  match r {
    RelKey(n) =>
      match env.lookup_rel_opt(n) {
        None => TUndef
        Some(d) =>
          if info.is_irrelevant(d.relevance()) {
            TDef(mk_irrelevant(), [])
          } else {
            match d {
              LocalAssum(_, _) => TUndef
              LocalDef(_, t, _) => TDef(inject(lift(n, t)), [])
            }
          }
      }
    VarKey(id) =>
      match env.lookup_named(id) {
        None => TUndef
        Some(def) =>
          if info.is_irrelevant(def.relevance()) {
            TDef(mk_irrelevant(), [])
          } else if info.i_flags.ts.is_transparent_variable(id) {
            match def {
              NLocalDef(_, _, c, _) => TDef(inject(c), [])
              NLocalAssum(_, _, _) => TUndef
            }
          } else {
            TUndef
          }
      }
    ConstKey(cst, u) => {
      let cb = match env.lookup_constant_opt(cst) {
        Some(cb) => cb
        None => (info.i_cache.i_sigma.abstr_const)(cst)
      }
      if info.is_irrelevant(subst_instance_relevance(u, cb.const_relevance)) {
        return TDef(mk_irrelevant(), [])
      }
      if !info.i_flags.ts.is_transparent_constant(cst) {
        return TUndef
      }
      match cb.const_body {
        Def(b) => TDef(injectu(b, u), [])
        OpaqueDef(_) | Undef(_) => TUndef
        Primitive(p) => TPrimitive(p)
        Symbol(b) =>
          match env.lookup_rewrite_rules(cst) {
            Some(r) => TSymbol(u, b, r)
            None => abort("symbol without rules")
          }
      }
    }
  }
}

///|
/// CClosure.Table.lookup
pub fn ClosTab::lookup(
  self : ClosTab,
  info : ClosInfos,
  r : TableKey,
) -> TableVal {
  let h = r.hash_key()
  match self.tab.get(h) {
    Some(bucket) =>
      for p in bucket {
        if p.0.eq_key(r) {
          return p.1
        }
      }
    None => ()
  }
  let v = table_value_of(info, r)
  match self.tab.get(h) {
    Some(bucket) => bucket.push((r, v))
    None => self.tab[h] = [(r, v)]
  }
  v
}

///|
fn mk_clos_vect(env : USubs, v : Array[Constr]) -> Array[FConstr] {
  v.map(x => mk_clos(env, x))
}

///|
/// A lazily computed constr, used for the substituends of [subst_constr].
priv struct LazyConstr {
  mut value : Constr?
  mut thunk : (() -> Constr)?
}

///|
fn LazyConstr::force(self : LazyConstr) -> Constr {
  match self.value {
    Some(v) => v
    None => {
      let v = self.thunk.unwrap()()
      self.value = Some(v)
      self.thunk = None
      v
    }
  }
}

///|
/// Constr-level substitution contents: [Inl (lazy substituend)] or
/// [Inr (nargs, term)] in the OCaml code.
priv enum CSubst {
  CReg(LazyConstr)
  CHO(Int32, Constr)
}

///|
priv struct CUSubs {
  subs : Subs[CSubst]
  univs : Instance
}

///|
fn ubinder(u : Instance, x : BinderAnnot) -> BinderAnnot {
  if u.is_empty() {
    return x
  }
  let r = subst_instance_relevance(u, x.relevance)
  if r == x.relevance {
    x
  } else {
    { name: x.name, relevance: r, }
  }
}

///|
fn uinstance(u : Instance, u2 : Instance) -> Instance {
  if u.is_empty() {
    u2
  } else {
    subst_instance_instance(u, u2)
  }
}

///|
fn cusubs_liftn(n : Int32, e : CUSubs) -> CUSubs {
  { subs: subs_liftn(n, e.subs), univs: e.univs, }
}

///|
fn cusubs_lift(e : CUSubs) -> CUSubs {
  { subs: subs_lift(e.subs), univs: e.univs, }
}

///|
fn subst_constr(e : CUSubs, c : Constr) -> Constr {
  // Not as upstream, which recurses into every argument: the last argument
  // of an application is followed by a loop, so that deep terms do not
  // exhaust a small stack (a browser's); the result is the same.
  let u = e.univs
  let spine : Array[(Constr, Array[Constr])] = []
  let leaf = for c = c {
    let c = if u.is_empty() {
      c
    } else {
      map_constr_relevance(r => subst_instance_relevance(u, r), c)
    }
    match c {
      App(f, args) if args.length() > 0 => {
        let n = args.length()
        let args2 = []
        for i in 0..<(n - 1) {
          args2.push(subst_constr(e, args[i]))
        }
        spine.push((f, args2))
        continue args[n - 1]
      }
      _ => break subst_constr_node(e, c)
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (f, args) = spine[i]
    args.push(r)
    r = subst_constr_app(e, f, args)
  }
  r
}

///|
/// [subst_constr] on an application of [f] to [args], substituted.
fn subst_constr_app(e : CUSubs, f : Constr, args : Array[Constr]) -> Constr {
  match f {
    Rel(i) =>
      match expand_rel(i, e.subs) {
        Ok((k, CReg(v))) => mk_app(lift(k, v.force()), args)
        Err((m, _)) => mk_app(Rel(m), args)
        Ok((k, CHO(nargs, term))) => {
          let term = liftn(k, nargs + 1, term)
          let subs2 = args[0:nargs].to_owned()
          subs2.rev_in_place()
          let head = substl(subs2, term)
          mk_app(head, args[nargs:].to_owned())
        }
      }
    _ => mk_app(subst_constr(e, f), args)
  }
}

///|
/// The cases of [subst_constr] on [c], whose relevances are substituted
/// (see there).
fn subst_constr_node(e : CUSubs, c : Constr) -> Constr {
  let u = e.univs
  match c {
    App(f, args) => {
      let args = args.map(a => subst_constr(e, a))
      match f {
        Rel(i) =>
          match expand_rel(i, e.subs) {
            Ok((k, CReg(v))) => mk_app(lift(k, v.force()), args)
            Err((m, _)) => mk_app(Rel(m), args)
            Ok((k, CHO(nargs, term))) => {
              let term = liftn(k, nargs + 1, term)
              let subs2 = args[0:nargs].to_owned()
              subs2.rev_in_place()
              let head = substl(subs2, term)
              mk_app(head, args[nargs:].to_owned())
            }
          }
        _ => mk_app(subst_constr(e, f), args)
      }
    }
    Rel(i) =>
      match expand_rel(i, e.subs) {
        Ok((k, CReg(v))) => lift(k, v.force())
        Ok((k, CHO(nargs, term))) => {
          guard! nargs == 0
          lift(k, term)
        }
        Err((m, _)) => Rel(m)
      }
    Const(_, _) | Ind(_, _) | Construct(_, _) | Sort(_) =>
      subst_instance_constr(u, c)
    Case(ci, u0, pms, p, iv, discr, br) => {
      let u1 = uinstance(u, u0)
      let c = if physical_equal(u1, u0) || u1 == u0 {
        c
      } else {
        Case(ci, u1, pms, p, iv, discr, br)
      }
      map_with_binders(cusubs_lift, subst_constr, e, c)
    }
    Array(u0, elems, def, ty) => {
      let u1 = uinstance(u, u0)
      let c = if physical_equal(u1, u0) || u1 == u0 {
        c
      } else {
        Array(u1, elems, def, ty)
      }
      map_with_binders(cusubs_lift, subst_constr, e, c)
    }
    _ => map_with_binders(cusubs_lift, subst_constr, e, c)
  }
}

///|
/// CClosure.to_constr: the inverse of mk_clos.
pub fn to_constr(lfts : Lift, v : FConstr) -> Constr {
  match v.term {
    FRel(i) => Rel(reloc_rel(i, lfts))
    FFlex(RelKey(p)) => Rel(reloc_rel(p, lfts))
    FFlex(VarKey(x)) => Var(x)
    FAtom(c) => exliftn(lfts, c)
    FFlex(ConstKey(c, u)) => Const(c, u)
    FInd(i, u) => Ind(i, u)
    FConstruct(c, u, args) =>
      mk_app(Construct(c, u), args.map(a => to_constr(lfts, a)))
    FCaseT(ci, u, pms, p, c, ve, env) =>
      to_constr_case(lfts, ci, u, pms, p, FNoInvert, c, ve, env)
    FCaseInvert(ci, u, pms, p, indices, c, ve, env) =>
      to_constr_case(lfts, ci, u, pms, p, FInv(indices), c, ve, env)
    FFix(fx, e) =>
      if is_subs_id(e.subs) && is_lift_id(lfts) {
        subst_instance_constr(e.univs, Fix(fx))
      } else {
        Fix({ ..fx, decl: to_constr_recdecl(lfts, fx.decl, e), })
      }
    FCoFix(cfx, e) =>
      if is_subs_id(e.subs) && is_lift_id(lfts) {
        subst_instance_constr(e.univs, CoFix(cfx))
      } else {
        CoFix({ ..cfx, decl: to_constr_recdecl(lfts, cfx.decl, e), })
      }
    FApp(f, ve) => mk_app(to_constr(lfts, f), ve.map(a => to_constr(lfts, a)))
    FProj(p, r, c) => Proj(p, r, to_constr(lfts, c))
    FLambda(len, tys, f, e) =>
      if is_subs_id(e.subs) && is_lift_id(lfts) {
        subst_instance_constr(e.univs, compose_lam(tys.rev(), f))
      } else {
        let subs = comp_subs_constr(lfts, e)
        let mut l = @list.List([])
        let mut i = 0
        for p in tys {
          l = l.prepend(
            (ubinder(subs.univs, p.0), subst_constr(cusubs_liftn(i, subs), p.1)),
          )
          i += 1
        }
        let f = subst_constr(cusubs_liftn(len, subs), f)
        compose_lam(l, f)
      }
    FProd(n, t, c, e) =>
      if is_subs_id(e.subs) && is_lift_id(lfts) {
        Prod(
          usubst_binder(e, n),
          to_constr(lfts, t),
          subst_instance_constr(e.univs, c),
        )
      } else {
        let subs2 = comp_subs_constr(lfts, e)
        Prod(
          ubinder(subs2.univs, n),
          to_constr(lfts, t),
          subst_constr(cusubs_lift(subs2), c),
        )
      }
    FLetIn(n, b, t, f, e) => {
      let subs = comp_subs_constr(el_lift(lfts), usubs_lift(e))
      LetIn(
        ubinder(subs.univs, n),
        to_constr(lfts, b),
        to_constr(lfts, t),
        subst_constr(subs, f),
      )
    }
    FEvar(ev, args, env, repack) => {
      let subs = comp_subs_constr(lfts, env)
      repack(ev, args.map(a => subst_constr(subs, a)))
    }
    FLIFT(k, a) => to_constr(el_shft(k, lfts), a)
    FInt(i) => Int(i)
    FFloat(f) => Float(f)
    FString(s) => String(s)
    FArray(u, t, ty, lft) => {
      let lfts = el_shft(lft, lfts)
      let def = to_constr(lfts, t.default())
      let n = t.length_int()
      let elems = Array::makei(n, i => to_constr(lfts, t.get(i.to_int64())))
      let ty = to_constr(lfts, ty)
      Array(u, elems, def, ty)
    }
    FCLOS(t, env) =>
      if is_subs_id(env.subs) && is_lift_id(lfts) {
        subst_instance_constr(env.univs, t)
      } else {
        subst_constr(comp_subs_constr(lfts, env), t)
      }
    FIrrelevant => Var("_IRRELEVANT_")
    FLOCKED => Var("_LOCKED_")
  }
}

///|
priv enum FInvert {
  FNoInvert
  FInv(Array[FConstr])
}

///|
fn to_constr_recdecl(lfts : Lift, d : RecDecl, e : USubs) -> RecDecl {
  let n = d.bodies.length()
  let subs_ty = comp_subs_constr(lfts, e)
  let subs_bd = comp_subs_constr(el_liftn(n, lfts), usubs_liftn(n, e))
  {
    names: d.names.map(na => ubinder(subs_ty.univs, na)),
    types: d.types.map(t => subst_constr(subs_ty, t)),
    bodies: d.bodies.map(b => subst_constr(subs_bd, b)),
  }
}

///|
fn to_constr_case(
  lfts : Lift,
  ci : CaseInfo,
  u : Instance,
  pms : Array[Constr],
  p : CaseReturn,
  iv : FInvert,
  c : FConstr,
  ve : Array[CaseBranch],
  env : USubs,
) -> Constr {
  let subs = comp_subs_constr(lfts, env)
  let r = if subs.univs.is_empty() {
    p.relevance
  } else {
    subst_instance_relevance(subs.univs, p.relevance)
  }
  let iv = match iv {
    FNoInvert => CaseInvert::NoInvert
    FInv(indices) => CaseInvert(indices.map(x => to_constr(lfts, x)))
  }
  if is_subs_id(env.subs) && is_lift_id(lfts) {
    let su = env.univs
    Case(
      ci,
      uinstance(subs.univs, u),
      smart_map_array(x => subst_instance_constr(su, x), pms),
      {
        let body = subst_instance_constr(su, p.body)
        if physical_equal(body, p.body) && physical_equal(r, p.relevance) {
          p
        } else {
          { names: p.names, body, relevance: r, }
        }
      },
      iv,
      to_constr(lfts, c),
      ve.map(br => {
        let body = subst_instance_constr(su, br.body)
        if physical_equal(body, br.body) {
          br
        } else {
          { names: br.names, body, }
        }
      }),
    )
  } else {
    fn f_names(nas : Array[BinderAnnot]) -> Array[BinderAnnot] {
      nas.map(na => ubinder(subs.univs, na))
    }

    Case(
      ci,
      uinstance(subs.univs, u),
      pms.map(x => subst_constr(subs, x)),
      {
        names: f_names(p.names),
        body: subst_constr(cusubs_liftn(p.names.length(), subs), p.body),
        relevance: r,
      },
      iv,
      to_constr(lfts, c),
      ve.map(br => {
        names: f_names(br.names),
        body: subst_constr(cusubs_liftn(br.names.length(), subs), br.body),
      }),
    )
  }
}

///|
fn lift_to_constr(el : Lift, c : SubsContent) -> CSubst {
  match c {
    Regular(v) => CReg({ value: None, thunk: Some(() => to_constr(el, v)), })
    HigherOrder(n, v) => CHO(n, to_constr(el_liftn(n, el), v))
  }
}

///|
fn comp_subs_constr(el : Lift, e : USubs) -> CUSubs {
  { subs: lift_subst(lift_to_constr, el, e.subs), univs: e.univs, }
}

///|
/// CClosure.term_of_fconstr
pub fn term_of_fconstr(c : FConstr) -> Constr {
  to_constr(el_id, c)
}

///|
fn lift_union(k : Int32, c : SubsContent) -> SubsContent {
  match c {
    Regular(v) => Regular(lift_fconstr(k, v))
    HigherOrder(n, v) =>
      HigherOrder(n, relift_fconstr(el_liftn(n, el_shft(k, el_id)), v))
  }
}

///|
fn resubst(subs : Subs[SubsContent], v : FConstr) -> FConstr {
  match v.term {
    FRel(i) =>
      match clos_rel(subs, i) {
        Regular(v) => v
        HigherOrder(_, _) => abort("Uncaught pattern variable")
      }
    FApp(f, ve) =>
      match f.term {
        FRel(i) => {
          let args = ve.map(x => resubst(subs, x))
          match clos_rel(subs, i) {
            Regular(t) => { mark: v.mark, term: FApp(t, args), }
            HigherOrder(nargs, term) => {
              let mut s2 : Subs[SubsContent] = subs_id(0)
              for k in 0..<nargs {
                s2 = subs_cons(Regular(args[k]), s2)
              }
              let head = resubst(s2, term)
              { mark: v.mark, term: FApp(head, args[nargs:].to_owned()), }
            }
          }
        }
        _ =>
          {
            mark: v.mark,
            term: FApp(resubst(subs, f), ve.map(x => resubst(subs, x))),
          }
      }
    FCaseT(ci, u, pms, p, c, ve, env) =>
      {
        mark: v.mark,
        term: FCaseT(
          ci,
          u,
          pms,
          p,
          resubst(subs, c),
          ve,
          comp_subs_resubst(subs, env),
        ),
      }
    FCaseInvert(ci, u, pms, p, indices, c, ve, env) => {
      let env = comp_subs_resubst(subs, env)
      let indices = indices.map(x => resubst(subs, x))
      {
        mark: v.mark,
        term: FCaseInvert(ci, u, pms, p, indices, resubst(subs, c), ve, env),
      }
    }
    FFix(fx, e) => { mark: v.mark, term: FFix(fx, comp_subs_resubst(subs, e)), }
    FCoFix(cfx, e) =>
      { mark: v.mark, term: FCoFix(cfx, comp_subs_resubst(subs, e)), }
    FProj(p, r, c) => { mark: v.mark, term: FProj(p, r, resubst(subs, c)), }
    FLambda(len, tys, f, e) =>
      { mark: v.mark, term: FLambda(len, tys, f, comp_subs_resubst(subs, e)), }
    FProd(n, t, c, e) =>
      {
        mark: v.mark,
        term: FProd(n, resubst(subs, t), c, comp_subs_resubst(subs, e)),
      }
    FLetIn(n, b, t, f, e) => {
      let e = comp_subs_resubst(subs, e)
      {
        mark: v.mark,
        term: FLetIn(n, resubst(subs, b), resubst(subs, t), f, e),
      }
    }
    FEvar(ev, args, env, repack) =>
      {
        mark: v.mark,
        term: FEvar(ev, args, comp_subs_resubst(subs, env), repack),
      }
    FLIFT(k, a) => resubst(subs_popn(k, subs), a)
    FArray(u, t, ty, lft) => {
      let subs = subs_popn(lft, subs)
      let t = t.map(x => resubst(subs, x))
      let ty = resubst(subs, ty)
      { mark: v.mark, term: FArray(u, t, ty, 0), }
    }
    FConstruct(c, u, args) =>
      { mark: v.mark, term: FConstruct(c, u, args.map(x => resubst(subs, x))), }
    FCLOS(t, env) =>
      { mark: v.mark, term: FCLOS(t, comp_subs_resubst(subs, env)), }
    FFlex(_) | FInd(_, _) | FAtom(_) | FInt(_) | FFloat(_) | FString(_) => v
    FIrrelevant | FLOCKED => v
  }
}

///|
fn resubst_union(subs : Subs[SubsContent], c : SubsContent) -> SubsContent {
  match c {
    Regular(v) => Regular(resubst(subs, v))
    HigherOrder(_, _) => abort("resubst_union")
  }
}

///|
fn comp_subs_resubst(subs : Subs[SubsContent], s : USubs) -> USubs {
  { subs: comp(resubst_union, lift_union, subs, s.subs), univs: s.univs, }
}

///|
fn mk_fapp(h : FConstr, args : Array[FConstr]) -> FConstr {
  if args.length() == 0 {
    return h
  }
  match h.term {
    FConstruct(c, u, args0) => {
      let args = if args0.length() == 0 { args } else { args0 + args }
      { mark: Cstr, term: FConstruct(c, u, args), }
    }
    _ => { mark: neutr(h.mark), term: FApp(h, args), }
  }
}

///|
/// CClosure.zip
pub fn zip(m : FConstr, stk : Stack) -> FConstr {
  let mut m = m
  let mut stk = stk
  while true {
    match stk {
      Empty => break
      More(Zapp(args), tail=s) => {
        m = mk_fapp(m, args)
        stk = s
      }
      More(ZcaseT(ci, u, pms, p, br, e), tail=s) => {
        m = { mark: neutr(m.mark), term: FCaseT(ci, u, pms, p, m, br, e), }
        stk = s
      }
      More(Zproj(p, r), tail=s) => {
        m = {
          mark: neutr(m.mark),
          term: FProj({ repr: p, unfolded: true, }, r, m),
        }
        stk = s
      }
      More(Zfix(fx, par), tail=s) => {
        let arg = m
        m = fx
        stk = par.concat(append_stack([arg], s))
      }
      More(Zshift(n), tail=s) => {
        m = lift_fconstr(n, m)
        stk = s
      }
      More(Zupdate(rf), tail=s) => {
        update(rf, m.mark, m.term)
        m = rf
        stk = s
      }
      More(Zprimitive(_, c, rargs, kargs), tail=s) => {
        let args = rargs.rev().to_array()
        args.push(m)
        for ka in kargs {
          args.push(ka.1)
        }
        let f = { mark: Red, term: FFlex(ConstKey(c.0, c.1)), }
        m = { mark: neutr(m.mark), term: FApp(f, args), }
        stk = s
      }
    }
  }
  m
}

///|
pub fn fapp_stack(m : FConstr, stk : Stack) -> FConstr {
  zip(m, stk)
}

///|
pub fn term_of_process(c : FConstr, stk : Stack) -> Constr {
  term_of_fconstr(zip(c, stk))
}

///|
fn strip_update_shift_absorb_app(
  head : FConstr,
  stk : Stack,
) -> (FConstr, Stack) {
  let mut h = head
  let mut s = stk
  while true {
    match s {
      More(Zshift(k), tail=rest) => {
        h = lift_fconstr(k, h)
        s = rest
      }
      More(Zapp(args), tail=rest) => {
        h = mk_fapp(h, args)
        s = rest
      }
      More(Zupdate(m), tail=rest) => {
        update(m, h.mark, h.term)
        h = m
        s = rest
      }
      _ => break
    }
  }
  (h, s)
}

///|
fn strip_update_shift_rec(h : FConstr, stk : Stack) -> (Int32, Stack) {
  match stk {
    More(Zapp(args) as z, tail=s) => {
      let (n, s) = strip_update_shift_rec(zip(h, @list.List([z])), s)
      (n, s.prepend(Zapp(args.map(a => lift_fconstr(n, a)))))
    }
    More(ZcaseT(ci, u, pms, p, br, e) as z, tail=s) => {
      let (n, s) = strip_update_shift_rec(zip(h, @list.List([z])), s)
      (n, s.prepend(ZcaseT(ci, u, pms, p, br, usubs_shft(n, e))))
    }
    More(Zproj(_, _) as z, tail=s) => {
      let (n, s) = strip_update_shift_rec(zip(h, @list.List([z])), s)
      (n, s.prepend(z))
    }
    More(Zshift(k), tail=s) => {
      let (n, s) = strip_update_shift_rec(lift_fconstr(k, h), s)
      (n + k, s)
    }
    More(Zupdate(m), tail=s) => {
      update(m, h.mark, h.term)
      strip_update_shift_rec(m, s)
    }
    More(Zprimitive(op, c, rargs, kargs) as z, tail=s) => {
      let (n, s) = strip_update_shift_rec(zip(h, @list.List([z])), s)
      let rargs = rargs.map(a => lift_fconstr(n, a))
      let kargs = kargs.map(ka => (ka.0, lift_fconstr(n, ka.1)))
      (n, s.prepend(Zprimitive(op, c, rargs, kargs)))
    }
    More(Zfix(_, _), tail=_) | Empty => (0, stk)
  }
}

///|
/// CClosure.strip_update_shift: used by the rewrite rule matcher.
fn strip_update_shift(head : FConstr, stk : Stack) -> (FConstr, Stack) {
  let (n, stk) = strip_update_shift_rec(head, stk)
  let h = head
  let h2 = match h.term {
    FInd(_, _)
    | FFlex(ConstKey(_, _) | VarKey(_))
    | FAtom(_)
    | FInt(_)
    | FFloat(_)
    | FString(_)
    | FIrrelevant => h
    FConstruct(_, _, _)
    | FRel(_)
    | FLambda(_, _, _, _)
    | FFlex(RelKey(_))
    | FLetIn(_, _, _, _, _)
    | FEvar(_, _, _, _)
    | FCaseInvert(_, _, _, _, _, _, _, _)
    | FFix(_, _)
    | FCoFix(_, _)
    | FProj(_, _, _) => lift_fconstr(n, h)
    FProd(na, ty, c, e) =>
      {
        mark: h.mark,
        term: FProd(na, lift_fconstr(n, ty), c, usubs_shft(n, e)),
      }
    FArray(u, t, ty, lft) => {
      let n = n + lft
      if n == 0 {
        h
      } else {
        let t = t.map(x => lft_fconstr(n, x))
        let ty = lft_fconstr(n, ty)
        { mark: h.mark, term: FArray(u, t, ty, 0), }
      }
    }
    FLOCKED
    | FCLOS(_, _)
    | FApp(_, _)
    | FCaseT(_, _, _, _, _, _, _)
    | FLIFT(_, _) => abort("strip_update_shift")
  }
  (h2, stk)
}

///|
fn strip_update_shift_app_red(
  head : FConstr,
  stk : Stack,
) -> (Int32, FConstr, Stack, Stack) {
  let mut rstk = @list.List([])
  let mut h = head
  let mut depth = 0
  let mut s = stk
  while true {
    match s {
      More(Zshift(k) as e, tail=rest) => {
        rstk = rstk.prepend(e)
        h = lift_fconstr(k, h)
        depth += k
        s = rest
      }
      More(Zapp(args) as e, tail=rest) => {
        rstk = rstk.prepend(e)
        h = mk_fapp(h, args)
        s = rest
      }
      More(Zupdate(m), tail=rest) => {
        update(m, h.mark, h.term)
        h = m
        s = rest
      }
      _ => break
    }
  }
  (depth, h, rstk.rev(), s)
}

///|
fn strip_update_shift_app(
  head : FConstr,
  stk : Stack,
) -> (Int32, FConstr, Stack, Stack) {
  guard! !is_red(head.mark)
  strip_update_shift_app_red(head, stk)
}

///|
fn get_nth_arg(
  head : FConstr,
  n : Int32,
  stk : Stack,
) -> ((Stack, FConstr)?, Stack) {
  guard! !is_red(head.mark)
  let mut rstk = @list.List([])
  let mut h = head
  let mut n = n
  let mut s = stk
  while true {
    match s {
      More(Zshift(k) as e, tail=rest) => {
        rstk = rstk.prepend(e)
        h = lift_fconstr(k, h)
        s = rest
      }
      More(Zapp(args), tail=rest) => {
        let q = args.length()
        if n >= q {
          rstk = rstk.prepend(Zapp(args))
          h = mk_fapp(h, args)
          n = n - q
          s = rest
        } else {
          let bef = args[0:n].to_owned()
          let aft = args[n + 1:].to_owned()
          let stk2 = (if n == 0 { rstk } else { rstk.prepend(Zapp(bef)) }).rev()
          return (Some((stk2, args[n])), append_stack(aft, rest))
        }
      }
      More(Zupdate(m), tail=rest) => {
        update(m, h.mark, h.term)
        h = m
        s = rest
      }
      _ => break
    }
  }
  (None, rstk.rev().concat(s))
}

///|
pub fn usubs_cons(x : FConstr, e : USubs) -> USubs {
  { subs: subs_cons(Regular(x), e.subs), univs: e.univs, }
}

///|
fn usubs_consn(v : Array[FConstr], i : Int32, n : Int32, e : USubs) -> USubs {
  let mut s = e.subs
  for k in i..<n {
    s = subs_cons(Regular(v[k]), s)
  }
  { subs: s, univs: e.univs, }
}

///|
fn usubs_consv(v : Array[FConstr], e : USubs) -> USubs {
  usubs_consn(v, 0, v.length(), e)
}

///|
/// Result of [get_args]: either the substitution after consuming the
/// arguments, or the (partially applied) lambda.
priv enum GetArgs {
  ArgsSubst(USubs)
  ArgsLam(FConstr)
}

///|
/// Beta reduction: look for an applied argument in the stack.
fn get_args(
  n : Int32,
  tys : @list.List[(BinderAnnot, Constr)],
  f : Constr,
  e : USubs,
  stk : Stack,
) -> (GetArgs, Stack) {
  match stk {
    More(Zupdate(r), tail=s) => {
      update(r, Cstr, FLambda(n, tys, f, e))
      get_args(n, tys, f, e, s)
    }
    More(Zshift(k), tail=s) => get_args(n, tys, f, usubs_shft(k, e), s)
    More(Zapp(l), tail=s) => {
      let na = l.length()
      if n == na {
        (ArgsSubst(usubs_consn(l, 0, na, e)), s)
      } else if n < na {
        let eargs = l[n:].to_owned()
        (ArgsSubst(usubs_consn(l, 0, n, e)), s.prepend(Zapp(eargs)))
      } else {
        let etys = tys.drop(na)
        get_args(n - na, etys, f, usubs_consn(l, 0, na, e), s)
      }
    }
    _ => (ArgsLam({ mark: Cstr, term: FLambda(n, tys, f, e), }), stk)
  }
}

///|
/// Eta expansion: add a reference to implicit surrounding lambda at end of
/// stack.
pub fn eta_expand_stack(
  info : ClosInfos,
  na : BinderAnnot,
  stk : Stack,
) -> Stack {
  match stk {
    More(e, tail=s) => eta_expand_stack(info, na, s).prepend(e)
    Empty => {
      let arg = if info.is_irrelevant(na.relevance) {
        mk_irrelevant()
      } else {
        { mark: Ntrl, term: FRel(1), }
      }
      @list.List([Zshift(1), Zapp([arg])])
    }
  }
}

///|
fn skip_native_args(
  rargs : @list.List[FConstr],
  nargs : @list.List[(ArgKind, FConstr)],
) -> (@list.List[FConstr], @list.List[(ArgKind, FConstr)]) {
  match nargs {
    More((kd, a), tail=nargs2) =>
      if kd == Kwhnf {
        (rargs, nargs)
      } else {
        skip_native_args(rargs.prepend(a), nargs2)
      }
    Empty => (rargs, nargs)
  }
}

///|
/// Get the arguments of a native operator.
fn get_native_args(
  op : CPrimitive,
  c : (Constant, Instance),
  stk : Stack,
) -> ((@list.List[FConstr], @list.List[(ArgKind, FConstr)]), Stack) {
  let mut rnargs : @list.List[(ArgKind, FConstr)] = @list.List([])
  let mut kargs = @list.List(op.kind())
  let mut h = { mark: Red, term: FFlex(ConstKey(c.0, c.1)), }
  let mut s = stk
  while true {
    match s {
      More(Zshift(k), tail=rest) => {
        rnargs = rnargs.map(p => (p.0, lift_fconstr(k, p.1)))
        h = lift_fconstr(k, h)
        s = rest
      }
      More(Zapp(args), tail=rest) => {
        let mut i = 0
        while i < args.length() {
          match kargs {
            More(kd, tail=ks) => {
              rnargs = rnargs.prepend((kd, args[i]))
              kargs = ks
              i += 1
            }
            Empty => break
          }
        }
        if kargs.is_empty() {
          let r = skip_native_args(@list.List([]), rnargs.rev())
          if i == args.length() {
            return (r, rest)
          } else {
            return (r, rest.prepend(Zapp(args[i:].to_owned())))
          }
        }
        h = { mark: h.mark, term: FApp(h, args), }
        s = rest
      }
      More(Zupdate(m), tail=rest) => {
        update(m, h.mark, h.term)
        h = m
        s = rest
      }
      _ => abort("get_native_args")
    }
  }
  abort("unreachable")
}

///|
fn get_native_args1(
  op : CPrimitive,
  c : (Constant, Instance),
  stk : Stack,
) -> (@list.List[FConstr], FConstr, @list.List[(ArgKind, FConstr)], Stack) {
  match get_native_args(op, c, stk) {
    ((rargs, More((kd, a), tail=nargs)), stk) => {
      guard! kd == Kwhnf
      (rargs, a, nargs, stk)
    }
    _ => abort("get_native_args1")
  }
}

///|
fn check_native_args(op : CPrimitive, stk : Stack) -> Bool {
  op.arity() <= stack_args_size(stk)
}

///|
fn try_drop_parameters(n : Int32, args : Array[FConstr]) -> Array[FConstr]? {
  let q = args.length()
  if n > q {
    None
  } else if q == 0 {
    Some([])
  } else {
    Some(args[n:].to_owned())
  }
}

///|
fn drop_parameters(n : Int32, args : Array[FConstr]) -> Array[FConstr] raise {
  match try_drop_parameters(n, args) {
    Some(a) => a
    None =>
      @lib.anomaly(
        @lib.str(
          "ill-typed term: found a match on a partially applied constructor.",
        ),
      )
  }
}

///|
fn inductive_subst(
  mib : MutualInductiveBody,
  u : Instance,
  pms : Array[FConstr],
) -> USubs {
  fn mk_pms(i : Int32, ctx : @list.List[RelDecl]) -> Subs[SubsContent] {
    match ctx {
      Empty => subs_id(0)
      More(LocalAssum(_, _), tail=ctx) => {
        let subs = mk_pms(i - 1, ctx)
        subs_cons(Regular(pms[i]), subs)
      }
      More(LocalDef(_, c, _), tail=ctx) => {
        let subs = mk_pms(i, ctx)
        subs_cons(Regular(mk_clos({ subs, univs: u, }, c)), subs)
      }
    }
  }

  { subs: mk_pms(pms.length() - 1, mib.mind_params_ctxt.decls), univs: u, }
}

///|
fn args_subst(
  ind_subst : USubs,
  ctx : RelContext,
  args : Array[FConstr],
  e : USubs,
) -> USubs {
  let mut args_subst = e
  let mut ind_subst = ind_subst
  let mut i = 0
  for d in ctx.decls.rev() {
    match d {
      LocalAssum(_, _) => {
        let c = args[i]
        args_subst = usubs_cons(c, args_subst)
        ind_subst = usubs_cons(c, ind_subst)
        i += 1
      }
      LocalDef(_, b, _) => {
        let c = mk_clos(ind_subst, b)
        args_subst = usubs_cons(c, args_subst)
        ind_subst = usubs_cons(c, ind_subst)
      }
    }
  }
  guard! i == args.length()
  args_subst
}

///|
/// CClosure.esubst_of_context
pub fn esubst_of_context(
  ctx : @list.List[Constr?],
  args : USubs,
  e : USubs,
) -> (Int32, USubs) {
  let mut lft = 0
  let mut e = e
  let mut args = args
  for c in ctx.rev() {
    match c {
      None => {
        lft += 1
        e = usubs_lift(e)
        args = usubs_lift(args)
      }
      Some(c) => {
        let c = mk_clos(args, c)
        e = usubs_cons(c, e)
        args = usubs_cons(c, args)
      }
    }
  }
  (lft, e)
}

///|
/// Iota-reduction: feed the arguments of the constructor to the branch.
fn get_branch(
  infos : ClosInfos,
  ci : CaseInfo,
  pms : Array[Constr],
  cstr : Constructor,
  u : Instance,
  args : Array[FConstr],
  br : Array[CaseBranch],
  e : USubs,
) -> (Constr, USubs) raise {
  let i = cstr.idx - 1
  let args = drop_parameters(ci.npar, args)
  let br_i = br[i].body
  if ci.cstr_ndecls[i] == ci.cstr_nargs[i] {
    (br_i, usubs_consv(args, e))
  } else {
    let env = infos.env()
    let ind = cstr.ind
    let mib = env.lookup_mind(ind.mind)
    let mip = mib.mind_packets[ind.idx]
    let (ctx, _) = mip.mind_nf_lc[i]
    let ctx = ctx.firstn(mip.mind_consnrealdecls[i])
    let ind_subst = inductive_subst(mib, u, pms.map(p => mk_clos(e, p)))
    (br_i, args_subst(ind_subst, ctx, args, e))
  }
}

///|
/// Iota reduction: expansion of a fixpoint.
fn contract_fix_vect(fix : FTerm) -> (USubs, Constr) {
  match fix {
    FFix(fx, env) => {
      let bds = fx.decl.bodies
      let mut s = env.subs
      for j in 0..<bds.length() {
        s = subs_cons(
          Regular({ mark: Cstr, term: FFix({ ..fx, index: j, }, env), }),
          s,
        )
      }
      ({ subs: s, univs: env.univs, }, bds[fx.index])
    }
    FCoFix(cfx, env) => {
      let bds = cfx.decl.bodies
      let mut s = env.subs
      for j in 0..<bds.length() {
        s = subs_cons(
          Regular({ mark: Cstr, term: FCoFix({ ..cfx, index: j, }, env), }),
          s,
        )
      }
      ({ subs: s, univs: env.univs, }, bds[cfx.index])
    }
    _ => abort("contract_fix_vect")
  }
}

///|
fn unfold_projection(
  info : ClosInfos,
  p : Projection,
  r : Relevance,
) -> StackMember? {
  if info.i_flags.red_projection(p) {
    Some(Zproj(p.repr, r))
  } else {
    None
  }
}

///|
fn skip_irrelevant_stack(info : ClosInfos, stk : Stack) -> Stack {
  match stk {
    Empty => stk
    More(Zshift(_) | Zapp(_), tail=s) => skip_irrelevant_stack(info, s)
    More(Zfix(_, _) | Zproj(_, _), tail=s) => skip_irrelevant_stack(info, s)
    More(ZcaseT(_, _, _, p, _, e), tail=s) => {
      let r = usubst_relevance(e, p.relevance)
      if info.is_irrelevant(r) {
        skip_irrelevant_stack(info, s)
      } else {
        stk
      }
    }
    More(Zprimitive(_, _, _, _), tail=_) => abort("skip_irrelevant_stack")
    More(Zupdate(m), tail=s) => {
      update(m, Cstr, FIrrelevant)
      skip_irrelevant_stack(info, s)
    }
  }
}

///|
fn is_irrelevant_constructor(
  infos : ClosInfos,
  c : Constructor,
  u : Instance,
) -> Bool {
  infos.is_irrelevant(
    subst_instance_relevance(u, infos.env().ind_relevance(c.ind)),
  )
}

///|
/// A machine that inspects the head of a term until it finds an atom or a
/// subterm that may produce a redex (abstraction, constructor, cofix, letin,
/// constant), or a neutral term (product, inductive).
///
/// Upstream's [knh] and [knht] call themselves and each other in tail
/// position (constant stack in OCaml); here [knh] is a loop and [knht_step]
/// returns the [knh] call it would make instead of making it.
fn knh(info : ClosInfos, m : FConstr, stk : Stack) -> (FConstr, Stack) {
  let mut m = m
  let mut stk = stk
  while true {
    match m.term {
      FLIFT(k, a) => {
        stk = zshift(k, stk)
        m = a
      }
      FCLOS(t, e) => {
        let (m2, s2, more) = knht_step(info, e, t, zupdate(info, m, stk))
        if !more {
          return (m2, s2)
        }
        m = m2
        stk = s2
      }
      FLOCKED => abort("knh: locked")
      FApp(a, b) => {
        stk = append_stack(b, zupdate(info, m, stk))
        m = a
      }
      FCaseT(ci, u, pms, p, t, br, e) => {
        let r2 = usubst_relevance(e, p.relevance)
        if info.is_irrelevant(r2) {
          return (mk_irrelevant(), skip_irrelevant_stack(info, stk))
        }
        stk = zupdate(info, m, stk).prepend(ZcaseT(ci, u, pms, p, br, e))
        m = t
      }
      FFix(fx, e) => {
        let n = fx.index
        if info.is_irrelevant(usubst_relevance(e, fx.decl.names[n].relevance)) {
          return (mk_irrelevant(), skip_irrelevant_stack(info, stk))
        }
        match get_nth_arg(m, fx.recindxs[n], stk) {
          (Some((pars, arg)), stk2) => {
            stk = stk2.prepend(Zfix(m, pars))
            m = arg
          }
          (None, stk2) => return (m, stk2)
        }
      }
      FProj(p, r, c) => {
        if info.is_irrelevant(r) {
          return (mk_irrelevant(), skip_irrelevant_stack(info, stk))
        }
        match unfold_projection(info, p, r) {
          None => return (m, stk)
          Some(s) => {
            stk = zupdate(info, m, stk).prepend(s)
            m = c
          }
        }
      }
      FConstruct(_, _, _) => return strip_update_shift_absorb_app(m, stk)
      FFlex(_)
      | FLetIn(_, _, _, _, _)
      | FEvar(_, _, _, _)
      | FCaseInvert(_, _, _, _, _, _, _, _)
      | FIrrelevant
      | FCoFix(_, _)
      | FLambda(_, _, _, _)
      | FRel(_)
      | FAtom(_)
      | FInd(_, _)
      | FProd(_, _, _, _)
      | FInt(_)
      | FFloat(_)
      | FString(_)
      | FArray(_, _, _, _) => return (m, stk)
    }
  }
  panic()
}

///|
/// The same for pure terms.
fn knht(
  info : ClosInfos,
  e : USubs,
  t : Constr,
  stk : Stack,
) -> (FConstr, Stack) {
  let (m, s, more) = knht_step(info, e, t, stk)
  if more {
    knh(info, m, s)
  } else {
    (m, s)
  }
}

///|
/// [knht] up to its first call of [knh]: [(m, stk, true)] stands for the
/// call [knh info m stk], [(m, stk, false)] for the result [(m, stk)].
fn knht_step(
  info : ClosInfos,
  e : USubs,
  t : Constr,
  stk : Stack,
) -> (FConstr, Stack, Bool) {
  let mut t = t
  let mut stk = stk
  while true {
    match t {
      Rel(n) =>
        match clos_rel(e.subs, n) {
          Regular(v) => return (v, stk, true)
          HigherOrder(_, _) => abort("Uncaught pattern variable")
        }
      App(f, args) =>
        match f {
          Rel(n) => {
            let args = mk_clos_vect(e, args)
            match clos_rel(e.subs, n) {
              Regular(t) => return (t, append_stack(args, stk), true)
              HigherOrder(nargs, term) => {
                let mut s2 : Subs[SubsContent] = subs_id(
                  info.i_relevances.length(),
                )
                for k in 0..<nargs {
                  s2 = subs_cons(Regular(args[k]), s2)
                }
                let head = resubst(s2, term)
                return (head, append_stack(args[nargs:].to_owned(), stk), true)
              }
            }
          }
          _ => {
            stk = append_stack(mk_clos_vect(e, args), stk)
            t = f
          }
        }
      Case(ci, u, pms, p, NoInvert, c, br) => {
        if info.is_irrelevant(usubst_relevance(e, p.relevance)) {
          return (mk_irrelevant(), skip_irrelevant_stack(info, stk), false)
        }
        stk = stk.prepend(ZcaseT(ci, u, pms, p, br, e))
        t = c
      }
      Case(ci, u, pms, p, CaseInvert(indices), c, br) => {
        if info.is_irrelevant(usubst_relevance(e, p.relevance)) {
          return (mk_irrelevant(), skip_irrelevant_stack(info, stk), false)
        }
        let term = FCaseInvert(
          ci,
          u,
          pms,
          p,
          indices.map(x => mk_clos(e, x)),
          mk_clos(e, c),
          br,
          e,
        )
        return ({ mark: Red, term, }, stk, false)
      }
      Fix(fx) => {
        let n = fx.index
        if info.is_irrelevant(usubst_relevance(e, fx.decl.names[n].relevance)) {
          return (mk_irrelevant(), skip_irrelevant_stack(info, stk), false)
        }
        return ({ mark: Cstr, term: FFix(fx, e), }, stk, true)
      }
      Cast(a, _, _) => t = a
      Proj(p, r, c) => {
        let r = usubst_relevance(e, r)
        if info.is_irrelevant(r) {
          return (mk_irrelevant(), skip_irrelevant_stack(info, stk), false)
        }
        match unfold_projection(info, p, r) {
          None =>
            return (
              { mark: Red, term: FProj(p, r, mk_clos(e, c)), },
              stk,
              false,
            )
          Some(s) => {
            stk = stk.prepend(s)
            t = c
          }
        }
      }
      Construct(_, _) => return (mk_clos(e, t), stk, true)
      Ind(_, _)
      | Const(_, _)
      | Var(_)
      | Meta(_)
      | Sort(_)
      | Int(_)
      | Float(_)
      | String(_) => return (mk_clos(e, t), stk, false)
      CoFix(cfx) => return ({ mark: Cstr, term: FCoFix(cfx, e), }, stk, false)
      Lambda(_, _, _) =>
        return ({ mark: Cstr, term: mk_lambda(e, t), }, stk, false)
      Prod(n, a, c) =>
        return (
          { mark: Ntrl, term: FProd(n, mk_clos(e, a), c, e), },
          stk,
          false,
        )
      LetIn(n, b, a, c) =>
        return (
          { mark: Red, term: FLetIn(n, mk_clos(e, b), mk_clos(e, a), c, e), },
          stk,
          false,
        )
      Evar(evk, args) => {
        let sigma = info.i_cache.i_sigma
        match (sigma.evar_expand)(evk, args) {
          EvarDefined(c) => t = c
          EvarUndefined(evk, args) => {
            guard! e.univs.is_empty()
            if info.i_cache.i_mode == Conversion &&
              (sigma.evar_irrelevant)(evk, @clib.SList::of_full_array(args)) {
              return (mk_irrelevant(), skip_irrelevant_stack(info, stk), false)
            }
            return (
              { mark: Ntrl, term: FEvar(evk, args, e, sigma.evar_repack), },
              stk,
              false,
            )
          }
        }
      }
      Array(u, a, def, ty) => {
        let u = usubst_instance(e, u)
        let len = a.length()
        let ty = mk_clos(e, ty)
        let a = Parray::init(
          len.to_int64(),
          i => mk_clos(e, a[i]),
          mk_clos(e, def),
        )
        return ({ mark: Cstr, term: FArray(u, a, ty, 0), }, stk, true)
      }
    }
  }
  panic()
}
