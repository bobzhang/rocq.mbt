// Port of kernel/inductive.ml: typing helpers for inductive types, the
// representation changes of Case nodes, and the guard conditions for
// fixpoints and cofixpoints.
//
// Exceptions: [Not_found] becomes an Option; anomalies and [assert false]
// become [abort]; the local exceptions [FixGuardError] / [CoFixGuardError]
// are private suberrors; type errors are raised through [TypeError].

// ===========================================================================
// Small private helpers (duplicated from other modules, prefixed [ind_])
// ===========================================================================

///|
/// Lazy.t: call-by-need suspension. Forcing a suspension while it is being
/// forced aborts (OCaml raises [CamlinternalLazy.Undefined]).
priv struct IndLazy[T] {
  mut value : T?
  mut thunk : (() -> T)?
}

///|
fn[T] IndLazy::from_val(v : T) -> IndLazy[T] {
  { value: Some(v), thunk: None }
}

///|
fn[T] IndLazy::delay(f : () -> T) -> IndLazy[T] {
  { value: None, thunk: Some(f) }
}

///|
fn[T] IndLazy::force(self : IndLazy[T]) -> T {
  match self.value {
    Some(v) => v
    None =>
      match self.thunk {
        Some(f) => {
          self.thunk = None
          let v = f()
          self.value = Some(v)
          v
        }
        None => abort("Lazy.force: undefined (recursive forcing)")
      }
  }
}

///|
/// Vars.noccur_with_meta: true iff no Rel in [n, n+m) occurs in [term],
/// ignoring arguments of metas and evar instances.
fn ind_noccur_with_meta(n : Int, m : Int, term : Constr) -> Bool {
  fn occur_rec(n : Int, c : Constr) -> Bool {
    let children = match c {
      Rel(p) => return n <= p && p < n + m
      App(f, _) =>
        match f {
          Cast(Meta(_), _, _) => false
          Meta(_) => false
          _ => true
        }
      Evar(_, _) => false
      _ => true
    }
    children &&
    fold_with_binders(k => k + 1, (k, acc, t) => acc || occur_rec(k, t), n, false, c)
  }

  !occur_rec(n, term)
}

///|
/// Term.decompose_lambda_decls (syntactic, strips casts).
fn ind_decompose_lambda_decls(c : Constr) -> (RelContext, Constr) {
  let mut ctx = empty_rel_context
  let mut c = c
  while true {
    match c {
      Lambda(x, t, b) => {
        ctx = ctx.push(LocalAssum(x, t))
        c = b
      }
      LetIn(x, b, t, k) => {
        ctx = ctx.push(LocalDef(x, b, t))
        c = k
      }
      Cast(t, _, _) => c = t
      _ => break
    }
  }
  (ctx, c)
}

///|
/// Term.decompose_lambda_n_decls_opt
fn ind_decompose_lambda_n_decls_opt(
  n : Int,
  c : Constr,
) -> (RelContext, Constr)? {
  let mut ctx = empty_rel_context
  let mut c = c
  let mut n = n
  while n > 0 {
    match c {
      Lambda(x, t, b) => {
        ctx = ctx.push(LocalAssum(x, t))
        c = b
      }
      LetIn(x, b, t, k) => {
        ctx = ctx.push(LocalDef(x, b, t))
        c = k
      }
      _ => return None
    }
    n -= 1
  }
  Some((ctx, c))
}

///|
/// Vars.subst_of_rel_context_instance_list: requires an exact match between
/// the assumptions of [ctx] and [args].
fn ind_subst_of_rel_context_instance_exact(
  ctx : RelContext,
  args : Array[Constr],
) -> Array[Constr] {
  if ctx.nhyps() != args.length() {
    abort("Instance and signature do not match.")
  }
  subst_of_rel_context_instance(ctx, args)
}

///|
/// Environ.ind_ignores_elim_constraints
fn ind_ignores_elim_constraints(env : Env, ind : Inductive) -> Bool {
  !env.lookup_mind(ind.mind).mind_typing_flags.check_eliminations
}

///|
fn[A] ind_list_sep_first(l : @list.List[A]) -> (A, @list.List[A]) {
  match l {
    More(x, tail=r) => (x, r)
    Empty => abort("List.sep_first")
  }
}

///|
/// CList.chop: fails if the list is too short.
fn[A] ind_list_chop(n : Int, l : @list.List[A]) -> (@list.List[A], @list.List[A]) {
  if n < 0 || l.length() < n {
    abort("List.chop")
  }
  (l.take(n), l.drop(n))
}

///|
fn[A] ind_list_firstn(n : Int, l : @list.List[A]) -> @list.List[A] {
  ind_list_chop(n, l).0
}

///|
fn[A] ind_list_nth(l : @list.List[A], n : Int) -> A {
  if n < 0 {
    abort("List.nth")
  }
  match l.nth(n) {
    Some(x) => x
    None => abort("List.nth")
  }
}

///|
fn[A] ind_array_chop(n : Int, a : Array[A]) -> (Array[A], Array[A]) {
  if n < 0 || a.length() < n {
    abort("List.chop")
  }
  (a[0:n].to_owned(), a[n:].to_owned())
}

///|
fn[A] ind_rtree_mk_rec(defs : Array[Rtree[A]]) -> Array[Rtree[A]] {
  Rtree::mk_rec(defs) catch {
    _ => abort("Rtree.mk_rec: non productive")
  }
}

// ===========================================================================
// Rtree.Automaton.compact (missing from rtree.mbt)
// ===========================================================================

///|
/// Rtree.Automaton.compact: minimises an automaton with Hopcroft's algorithm,
/// states being initially partitioned by their data (compared with [cmp]).
pub fn[A] Automaton::compact(
  self : Automaton[A],
  cmp : (A, A) -> Int,
) -> Automaton[A] {
  let states = self.states
  // Partition states by label, as an ordered map from labels to the list of
  // states (built by prepending, hence in decreasing order).
  let labels : Array[A] = []
  let members : Array[Array[Int]] = []
  for i, st in states {
    let lbl = st.0
    let mut found = -1
    for k, l in labels {
      if cmp(l, lbl) == 0 {
        found = k
        break
      }
    }
    if found < 0 {
      labels.push(lbl)
      members.push([i])
    } else {
      members[found].insert(0, i)
    }
  }
  let order = Array::makei(labels.length(), k => k)
  order.sort_by((a, b) => cmp(labels[a], labels[b]))
  let partitions = order.map(k => members[k])
  // Transitions, in the order OCaml builds its list (by prepending).
  let transitions : Array[@lib.Transition[(Int, Int)]] = []
  for src, st in states {
    for i, v in st.1 {
      for j, dst in v {
        transitions.push({ src, lbl: (i, j), dst })
      }
    }
  }
  transitions.rev_in_place()
  let classes = if transitions.length() == 0 {
    partitions
  } else {
    @lib.hopcroft_reduce(states=states.length(), partitions~, transitions~)
  }
  // Canonicalise transitions
  let map : Array[Int] = Array::make(states.length(), -1)
  for i, l in classes {
    for orig in l {
      map[orig] = i
    }
  }
  let nstates = classes.map(st => {
    guard st.length() > 0 else { abort("Automaton.compact: empty class") }
    let can = st[0]
    let (v, tr) = states[can]
    let ntr = tr.map(v => v.map(dst => {
      let d = map[dst]
      if d < 0 {
        abort("Automaton.compact: unmapped state")
      }
      d
    }))
    (v, ntr)
  })
  let ninit = map[self.init]
  if ninit < 0 {
    abort("Automaton.compact: unmapped initial state")
  }
  { init: ninit, states: nstates }
}

// ===========================================================================
// Extracting an inductive type from a construction
// ===========================================================================

///|
/// Inductive.lookup_mind_specif (aborts on an invalid index).
pub fn lookup_mind_specif(env : Env, ind : Inductive) -> MindSpecif {
  let mib = env.lookup_mind(ind.mind)
  if ind.idx < 0 || ind.idx >= mib.mind_packets.length() {
    abort("Inductive.lookup_mind_specif: invalid inductive index")
  }
  (mib, mib.mind_packets[ind.idx])
}

///|
/// Inductive.find_rectype: [None] plays the role of [Not_found].
pub fn find_rectype(
  env : Env,
  c : Constr,
  evars? : EvarHandler,
) -> ((Inductive, Instance), Array[Constr])? {
  let (t, l) = decompose_app(env.whd_all(evars?, c))
  match t {
    Ind(ind, u) => Some(((ind, u), l))
    _ => None
  }
}

///|
/// Inductive.find_inductive
pub fn find_inductive(
  env : Env,
  c : Constr,
  evars? : EvarHandler,
) -> ((Inductive, Instance), Array[Constr])? {
  let (t, l) = decompose_app(env.whd_all(evars?, c))
  match t {
    Ind(ind, u) if lookup_mind_specif(env, ind).0.mind_finite != CoFinite =>
      Some(((ind, u), l))
    _ => None
  }
}

///|
/// Inductive.find_coinductive
pub fn find_coinductive(
  env : Env,
  c : Constr,
  evars? : EvarHandler,
) -> ((Inductive, Instance), Array[Constr])? {
  let (t, l) = decompose_app(env.whd_all(evars?, c))
  match t {
    Ind(ind, u) if lookup_mind_specif(env, ind).0.mind_finite == CoFinite =>
      Some(((ind, u), l))
    _ => None
  }
}

///|
/// Inductive.inductive_params
pub fn inductive_params(spec : MindSpecif) -> Int {
  spec.0.mind_nparams
}

///|
/// Inductive.inductive_paramdecls
pub fn inductive_paramdecls(
  mib : MutualInductiveBody,
  u : Instance,
) -> RelContext {
  let u = get_template_instance(mib, u)
  subst_instance_context(u, mib.mind_params_ctxt)
}

///|
/// Inductive.inductive_nnonrecparams
pub fn inductive_nnonrecparams(mib : MutualInductiveBody) -> Int {
  mib.mind_nparams - mib.mind_nparams_rec
}

///|
/// Context.Rel.chop_nhyps: splits off the [n] most recent assumptions (with
/// the let-ins in between).
fn ind_chop_nhyps(n : Int, ctx : RelContext) -> (RelContext, RelContext) {
  let acc : Array[RelDecl] = []
  let mut n = n
  let mut l = ctx.decls
  while n != 0 {
    match l {
      More(h, tail=t) => {
        acc.push(h)
        if h is LocalAssum(_, _) {
          n -= 1
        }
        l = t
      }
      Empty => abort("chop_nhyps: not enough hypotheses")
    }
  }
  ({ decls: @list.List(acc) }, { decls: l })
}

///|
/// Inductive.inductive_nonrec_rec_paramdecls
pub fn inductive_nonrec_rec_paramdecls(
  mib : MutualInductiveBody,
  u : Instance,
) -> (RelContext, RelContext) {
  let nnonrecparamdecls = inductive_nnonrecparams(mib)
  let paramdecls = inductive_paramdecls(mib, u)
  ind_chop_nhyps(nnonrecparamdecls, paramdecls)
}

///|
/// Inductive.instantiate_inductive_constraints
pub fn instantiate_inductive_constraints(
  mib : MutualInductiveBody,
  u : Instance,
) -> PConstraints {
  inductive_polymorphic_context(mib).instantiate(u)
}

///|
/// Splits a fixpoint body between the context until the [recindx+1]-th
/// assumption, and the rest of the body. Inlines local definitions.
/// [None] plays the role of [Invalid_argument "split_struct_arg"].
fn split_struct_arg(
  evars : EvarHandler?,
  env : Env,
  recindx : Int,
  c : Constr,
) -> (RelContext, Constr)? {
  let mut env = env
  let mut n = recindx + 1
  let mut ctx = empty_rel_context
  let mut c = c
  while n != 0 {
    let rc = env.whd_all(evars?, c)
    match rc {
      Lambda(na, ty, bd) => {
        let d = LocalAssum(na, ty)
        env = env.push_rel(d)
        n -= 1
        ctx = ctx.push(d)
        c = bd
      }
      _ => return None
    }
  }
  Some((ctx, c))
}

// ===========================================================================
// Parameter instantiation
// ===========================================================================

///|
/// Inductive.instantiate_params
pub fn instantiate_params(
  t : Constr,
  u : Instance,
  args : Array[Constr],
  sign : RelContext,
) -> Constr {
  let fail = () => abort("instantiate_params: type, ctxt and args mismatch.")
  let mut k = 0
  let mut subs : @list.List[Constr] = @list.List([])
  let mut ty = t
  for decl in sign.oldest_first() {
    match (decl, ty) {
      (LocalAssum(_, _), Prod(_, _, t)) if k < args.length() => {
        subs = subs.prepend(args[k])
        k += 1
        ty = t
      }
      (LocalDef(_, b, _), LetIn(_, _, _, t)) => {
        subs = subs.prepend(substl(subs.to_array(), subst_instance_constr(u, b)))
        ty = t
      }
      _ => fail()
    }
  }
  if k != args.length() {
    fail()
  }
  substl(subs.to_array(), ty)
}

///|
fn full_constructor_instantiate(
  u : Instance,
  mib : MutualInductiveBody,
  params : Array[Constr],
  t : Constr,
) -> Constr {
  let u = get_template_instance(mib, u)
  let inst_ind = subst_instance_constr(u, t)
  instantiate_params(inst_ind, u, params, mib.mind_params_ctxt)
}

// ===========================================================================
// Template polymorphism
// ===========================================================================

///|
/// Inductive.template_univ
pub(all) enum TemplateUniv {
  TemplateProp
  TemplateAboveProp(QVar, Universe)
  TemplateUniv(Universe)
}

///|
/// Inductive.param_univs: for each parameter, a function from the default
/// sort (used in error messages) to the actual template universe.
pub type ParamUnivs = Array[(Sort) -> TemplateUniv raise TypeError]

///|
/// Inductive.template_subst
pub(all) struct TemplateSubst {
  qsubst : @sorted_map.SortedMap[Int, Quality]
  usubst : @sorted_map.SortedMap[Int, Universe]
}

///|
let empty_template_subst : TemplateSubst = {
  qsubst: @sorted_map.SortedMap::empty(),
  usubst: @sorted_map.SortedMap::empty(),
}

///|
fn template_univ_quality(t : TemplateUniv) -> Quality {
  match t {
    TemplateProp => qprop
    TemplateUniv(_) => qtype
    TemplateAboveProp(q, _) => QVar(q)
  }
}

///|
/// Inductive.max_template_quality (Template.max_template_quality): requires
/// [TemplateAboveProp] qualities to really be above Prop.
pub fn max_template_quality(a : Quality, b : Quality) -> Quality {
  match (a, b) {
    (QConstant(QSProp), _) | (_, QConstant(QSProp)) => abort("assert false")
    (QGlobal(_), _) | (_, QGlobal(_)) => abort("assert false")
    (QConstant(QProp), q) | (q, QConstant(QProp)) => q
    (QConstant(QType) as q, _) | (_, QConstant(QType) as q) => q
    (QVar(a1), QVar(b1)) => if a1 == b1 { a } else { qtype }
  }
}

///|
fn template_univ_universe(t : TemplateUniv) -> Universe {
  match t {
    TemplateProp => type0
    TemplateAboveProp(_, u) | TemplateUniv(u) => u
  }
}

///|
fn univ_bind_kind(u : Universe) -> Int? {
  match u.level() {
    None => None
    Some(l) => l.var_index()
  }
}

///|
/// Inductive.bind_kind (Template.bind_kind)
pub fn template_bind_kind(s : Sort) -> (Int?, Int?) {
  match s {
    SProp | Prop | Set => abort("assert false")
    Type(u) | GSort(_, u) => {
      let u = univ_bind_kind(u)
      guard u is Some(_) else { abort("assert false") }
      (None, u)
    }
    VSort(q, u) => {
      let q = q.var_index()
      let u = univ_bind_kind(u)
      if q is None && u is None {
        abort("assert false")
      }
      (q, u)
    }
  }
}

///|
/// Adds a binding for a parameter binding qbind and ubind to su.
fn cons_subst(bind : Sort, su : TemplateUniv, s : TemplateSubst) -> TemplateSubst {
  let (qbind, ubind) = template_bind_kind(bind)
  let qsubst = match qbind {
    None => s.qsubst
    Some(qbind) => {
      let sq = template_univ_quality(su)
      match s.qsubst.get(qbind) {
        None => s.qsubst.insert(qbind, sq)
        Some(q0) => s.qsubst.insert(qbind, max_template_quality(q0, sq))
      }
    }
  }
  let usubst = match ubind {
    None => s.usubst
    Some(ubind) => {
      let u = template_univ_universe(su)
      match s.usubst.get(ubind) {
        None => s.usubst.insert(ubind, u)
        Some(_) => abort("cons_subst found non linear template level.")
      }
    }
  }
  { qsubst, usubst }
}

///|
/// Adds the binding to the default universe to the substitution.
fn cons_default_subst(
  bind : Sort,
  defaults : Instance,
  s : TemplateSubst,
) -> TemplateSubst {
  let (qbind, ubind) = template_bind_kind(bind)
  let qsubst = match qbind {
    None => s.qsubst
    Some(qbind) => s.qsubst.insert(qbind, qtype)
  }
  let usubst = match ubind {
    None => s.usubst
    Some(ubind) => {
      let u = subst_instance_universe(defaults, Universe::make(LVar(ubind)))
      match s.usubst.get(ubind) {
        None => s.usubst.insert(ubind, u)
        Some(_) => abort("cons_default_subst found non linear template level.")
      }
    }
  }
  { qsubst, usubst }
}

///|
/// Binds expected levels of parameters to actual levels. [sign] is the
/// parameter context, oldest declaration first.
fn make_subst(
  defaults : Instance,
  sign : Array[RelDecl],
  exp : Array[Sort?],
  args : ParamUnivs,
) -> TemplateSubst raise TypeError {
  let mut subst = empty_template_subst
  let mut i = 0
  let mut j = 0
  let mut k = 0
  while true {
    if i < sign.length() && sign[i] is LocalDef(_, _, _) {
      i += 1
      continue
    }
    if i < sign.length() && j < exp.length() {
      match exp[j] {
        None => {
          if k < args.length() {
            k += 1
          }
          i += 1
          j += 1
          continue
        }
        Some(bind) =>
          match sign[i] {
            LocalAssum(_, t) => {
              if k < args.length() {
                // [default] is used in error messages (e.g. SProp given)
                let default = match dest_arity(t) {
                  Some((_, s)) => s
                  None => abort("destArity: not an arity")
                }
                let s = (args[k])(default)
                subst = cons_subst(bind, s, subst)
                k += 1
              } else {
                subst = cons_default_subst(bind, defaults, subst)
              }
              i += 1
              j += 1
              continue
            }
            LocalDef(_, _, _) => abort("unreachable")
          }
      }
    }
    if j >= exp.length() {
      // Uniform parameters are exhausted
      return subst
    }
    abort("make_subst: assert false")
  }
  subst
}

///|
fn template_subst_universe(s : TemplateSubst, u : Universe) -> Universe {
  let parts = u.exprs.map(e => {
    let (l, n) = e
    match l.var_index() {
      None => Universe::maken(l, n)
      Some(i) => {
        let mut u = match s.usubst.get(i) {
          Some(u) => u
          None => abort("template_subst_universe: unbound level")
        }
        for _ in 0..<n {
          u = u.super_()
        }
        u
      }
    }
  })
  if parts.length() == 0 {
    abort("assert false")
  }
  let mut acc = parts[0]
  for x in parts[1:] {
    acc = acc.sup(x)
  }
  acc
}

///|
/// Inductive.template_subst_sort (Template.template_subst_sort)
pub fn template_subst_sort(subst : TemplateSubst, s : Sort) -> Sort {
  match s {
    Prop | Set | SProp => s
    Type(u) | GSort(_, u) =>
      Sort::make(s.quality(), template_subst_universe(subst, u))
    VSort(q, u) => {
      let q = match q.var_index() {
        None => QVar(q)
        Some(i) =>
          match subst.qsubst.get(i) {
            Some(q) => q
            None => abort("template_subst_sort: unbound quality")
          }
      }
      // shortcut for impredicative quality
      if q == qprop {
        Prop
      } else {
        Sort::make(q, template_subst_universe(subst, u))
      }
    }
  }
}

///|
/// [ctx] oldest first; the result is a regular (most recent first) context.
fn template_subst_ctx(
  subst : TemplateSubst,
  ctx : Array[RelDecl],
  params : Array[Sort?],
) -> RelContext {
  let mut accu = empty_rel_context
  let mut j = 0
  for decl in ctx {
    match decl {
      LocalDef(_, _, _) => accu = accu.push(decl)
      LocalAssum(na, t) => {
        if j >= params.length() {
          abort("template_subst_ctx: assert false")
        }
        match params[j] {
          None => accu = accu.push(decl)
          Some(s) => {
            let decls = match dest_arity(t) {
              Some((decls, _)) => decls
              None => abort("destArity: not an arity")
            }
            let s = template_subst_sort(subst, s)
            accu = accu.push(LocalAssum(na, it_mk_prod_or_letin(Sort(s), decls)))
          }
        }
        j += 1
      }
    }
  }
  if j != params.length() {
    abort("template_subst_ctx: assert false")
  }
  accu
}

///|
/// Inductive.instantiate_template_constraints
pub fn instantiate_template_constraints(
  subst : TemplateSubst,
  templ : TemplateUniverses,
) -> PConstraints {
  let cstrs = templ.template_context.constraints
  let substq = (q : Quality) => match q {
    QConstant(_) | QGlobal(_) => q
    QVar(q1) =>
      match q1.var_index() {
        None => q
        Some(i) =>
          match subst.qsubst.get(i) {
            Some(q) => q
            None => abort("instantiate_template_constraints: unbound quality")
          }
      }
  }
  let mut elims = empty_pconstraints.elims
  for c in cstrs.elims {
    elims = elims.insert({ left: substq(c.left), right: substq(c.right) })
  }
  let mut univs = empty_pconstraints.univs
  for c in cstrs.univs {
    // v is not a local universe by the unbounded from below property
    let u = match c.left.var_index() {
      None => Universe::make(c.left)
      Some(i) =>
        match subst.usubst.get(i) {
          Some(u) => u
          None => abort("instantiate_template_constraints: unbound level")
        }
    }
    // if qsort, it is above prop
    for e in u.exprs {
      let (ul, n) = e
      match (n, c.kind) {
        (0, _) => univs = univs.insert({ left: ul, kind: c.kind, right: c.right })
        (1, Le) => univs = univs.insert({ left: ul, kind: Lt, right: c.right })
        (1, Eq | Lt) => abort("assert false")
        _ => abort("assert false")
      }
    }
  }
  { elims, univs }
}

///|
/// Inductive.instantiate_template_universes
pub fn instantiate_template_universes(
  mib : MutualInductiveBody,
  args : ParamUnivs,
) -> (PConstraints, RelContext, TemplateSubst) raise TypeError {
  let templ = match mib.mind_template {
    None => abort("instantiate_template_universes: not template")
    Some(t) => t
  }
  let ctx = mib.mind_params_ctxt.oldest_first()
  let subst = make_subst(
    templ.template_defaults,
    ctx,
    templ.template_param_arguments,
    args,
  )
  let ctx = template_subst_ctx(subst, ctx, templ.template_param_arguments)
  let cstrs = instantiate_template_constraints(subst, templ)
  (cstrs, ctx, subst)
}

// ===========================================================================
// Type of an inductive type
// ===========================================================================

///|
/// Inductive.relevance_of_ind_body
pub fn relevance_of_ind_body(mip : OneInductiveBody, u : Instance) -> Relevance {
  subst_instance_relevance(u, mip.mind_relevance)
}

///|
/// Inductive.relevance_of_inductive
pub fn relevance_of_inductive(env : Env, ind : Inductive, u : Instance) -> Relevance {
  let (_, mip) = lookup_mind_specif(env, ind)
  relevance_of_ind_body(mip, u)
}

///|
fn check_instance(mib : MutualInductiveBody, u : Instance) -> Unit {
  let ok = match mib.mind_universes {
    Monomorphic => u.is_empty()
    Polymorphic(uctx) => u.length() == uctx.size()
  }
  if !ok {
    abort("bad instance length on mutind.")
  }
}

///|
fn type_of_inductive_gen(
  spec : MindSpecif,
  u : Instance,
  paramtyps : ParamUnivs,
) -> (Constr, PConstraints) raise TypeError {
  let (mib, mip) = spec
  check_instance(mib, u)
  match mib.mind_template {
    None => {
      let cst = instantiate_inductive_constraints(mib, u)
      (subst_instance_constr(u, mip.mind_user_arity), cst)
    }
    Some(templ) => {
      let (cst, params, subst) = instantiate_template_universes(mib, paramtyps)
      let ctx = params.append(mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls))
      let s = template_subst_sort(subst, templ.template_concl)
      (mk_arity(ctx, s), cst)
    }
  }
}

///|
/// Inductive.type_of_inductive
pub fn type_of_inductive(spec : MindSpecif, u : Instance) -> Constr {
  constrained_type_of_inductive(spec, u).0
}

///|
/// Inductive.constrained_type_of_inductive
pub fn constrained_type_of_inductive(
  spec : MindSpecif,
  u : Instance,
) -> (Constr, PConstraints) {
  // no parameter functions are called with an empty list
  type_of_inductive_gen(spec, u, []) catch {
    _ => abort("constrained_type_of_inductive: unexpected error")
  }
}

///|
/// Inductive.type_of_inductive_knowing_parameters
pub fn type_of_inductive_knowing_parameters(
  spec : MindSpecif,
  u : Instance,
  param_univs : ParamUnivs,
) -> (Constr, PConstraints) raise TypeError {
  type_of_inductive_gen(spec, u, param_univs)
}

// ===========================================================================
// Type of a constructor
// ===========================================================================

///|
fn type_of_constructor_gen(
  cstr : Constructor,
  u : Instance,
  spec : MindSpecif,
  paramtyps : ParamUnivs,
) -> (Constr, PConstraints) raise TypeError {
  let (mib, mip) = spec
  check_instance(mib, u)
  let i = cstr.idx
  let nconstr = mip.mind_consnames.length()
  if i > nconstr {
    abort("Not enough constructors in the type.")
  }
  match mib.mind_template {
    None => {
      let cst = instantiate_inductive_constraints(mib, u)
      (subst_instance_constr(u, mip.mind_user_lc[i - 1]), cst)
    }
    Some(_) => {
      let (cst, params, _) = instantiate_template_universes(mib, paramtyps)
      let (_, typ) = decompose_prod_n_decls(
        mib.mind_params_ctxt.length(),
        mip.mind_user_lc[i - 1],
      )
      let typ = it_mk_prod_or_letin(typ, params)
      (typ, cst)
    }
  }
}

///|
/// Inductive.type_of_constructor
pub fn type_of_constructor(
  cstr : Constructor,
  u : Instance,
  spec : MindSpecif,
) -> Constr {
  constrained_type_of_constructor(cstr, u, spec).0
}

///|
/// Inductive.constrained_type_of_constructor
pub fn constrained_type_of_constructor(
  cstr : Constructor,
  u : Instance,
  spec : MindSpecif,
) -> (Constr, PConstraints) {
  type_of_constructor_gen(cstr, u, spec, []) catch {
    _ => abort("constrained_type_of_constructor: unexpected error")
  }
}

///|
/// Inductive.type_of_constructor_knowing_parameters
pub fn type_of_constructor_knowing_parameters(
  cstr : Constructor,
  u : Instance,
  spec : MindSpecif,
  param_univs : ParamUnivs,
) -> (Constr, PConstraints) raise TypeError {
  type_of_constructor_gen(cstr, u, spec, param_univs)
}

///|
/// Inductive.arities_of_constructors: constructor types in normal form.
pub fn arities_of_constructors(
  ind : Inductive,
  u : Instance,
  spec : MindSpecif,
) -> Array[Constr] {
  ignore(ind)
  let (mib, mip) = spec
  let u = get_template_instance(mib, u)
  mip.mind_nf_lc.map(p => {
    let (ctx, c) = p
    subst_instance_constr(u, it_mk_prod_or_letin(c, ctx))
  })
}

///|
/// Inductive.type_of_constructors: constructor types in user form.
pub fn type_of_constructors(
  ind : Inductive,
  u : Instance,
  spec : MindSpecif,
) -> Array[Constr] {
  ignore(ind)
  let (mib, mip) = spec
  let u = get_template_instance(mib, u)
  mip.mind_user_lc.map(c => subst_instance_constr(u, c))
}

///|
/// Inductive.abstract_constructor_type_relatively_to_inductive_types_context
pub fn abstract_constructor_type_relatively_to_inductive_types_context(
  ntyps : Int,
  mind : MutInd,
  t : Constr,
) -> Constr {
  fn replace_ind(k : Int, c : Constr) -> Constr {
    let (hd, args) = decompose_app(c)
    match hd {
      Ind(ind, _) if ind.mind == mind =>
        mk_app(Rel(ntyps + k - ind.idx), args.map(a => replace_ind(k, a)))
      _ => map_with_binders(k => k + 1, replace_ind, k, c)
    }
  }

  replace_ind(0, t)
}

// ===========================================================================
// Elimination functions
// ===========================================================================

///|
/// Inductive.raw_eliminates_to (QGraph.ElimTable.eliminates_to). Use
/// [QGraph::eliminates_to] for Inductive.eliminates_to.
pub fn raw_eliminates_to(q1 : Quality, q2 : Quality) -> Bool {
  eliminates_to_table(q1, q2)
}

///|
/// Inductive.squash
pub(all) enum Squash {
  SquashToSet
  SquashToQuality(Quality)
}

///|
/// Inductive.allow_elimination_actions
pub(all) struct AllowEliminationActions[A] {
  not_squashed : A
  squashed_to_set_below : A
  squashed_to_set_above : A
  squashed_to_quality : (Quality) -> A
}

///|
/// Inductive.is_squashed_gen
pub fn is_squashed_gen(
  g : QGraph,
  nf_quality : (Quality) -> Quality,
  spec : MindSpecif,
  u : Instance,
) -> Squash? {
  let (_, mip) = spec
  let s = mip.mind_sort
  match mip.mind_squashed {
    None => None
    Some(squash) => {
      let indq = nf_quality(subst_instance_quality(u, s.quality()))
      match squash {
        AlwaysSquashed =>
          match s {
            Set => Some(SquashToSet)
            _ => Some(SquashToQuality(indq))
          }
        SometimesSquashed(squash) =>
          // impredicative set squashes are always squashed, so here if
          // inds=Set it is a sort poly squash
          if squash.all(q => g.eliminates_to(
              indq,
              nf_quality(subst_instance_quality(u, q)),
            )) {
            None
          } else {
            Some(SquashToQuality(indq))
          }
      }
    }
  }
}

///|
/// Inductive.allowed_elimination_gen
pub fn[B] allowed_elimination_gen(
  g : QGraph,
  nf_quality : (Quality) -> Quality,
  actions : AllowEliminationActions[B],
  spec : MindSpecif,
  u : Instance,
  s : Sort,
) -> B {
  match is_squashed_gen(g, nf_quality, spec, u) {
    None => actions.not_squashed
    Some(SquashToSet) =>
      match s {
        SProp | Prop | Set => actions.squashed_to_set_below
        GSort(_, _) | VSort(_, _) | Type(_) => actions.squashed_to_set_above
      }
    Some(SquashToQuality(indq)) => (actions.squashed_to_quality)(indq)
  }
}

///|
/// Inductive.is_squashed
pub fn is_squashed(env : Env, spec : MindSpecif, u : Instance) -> Squash? {
  is_squashed_gen(env.qualities(), q => q, spec, u)
}

///|
/// Inductive.is_allowed_elimination_actions
pub fn is_allowed_elimination_actions(
  g : QGraph,
  s : Sort,
) -> AllowEliminationActions[Bool] {
  {
    not_squashed: true,
    squashed_to_set_below: true,
    squashed_to_set_above: false,
    squashed_to_quality: indq => g.eliminates_to(indq, s.quality()),
  }
}

///|
/// Inductive.is_allowed_elimination
pub fn is_allowed_elimination(
  env : Env,
  spec : MindSpecif,
  u : Instance,
  s : Sort,
) -> Bool {
  let g = env.qualities()
  allowed_elimination_gen(
    g,
    q => q,
    is_allowed_elimination_actions(g, s),
    spec,
    u,
    s,
  )
}

///|
/// Inductive.is_allowed_fixpoint: fixpoints on values in Prop are always
/// allowed (for the accessibility predicate for instance).
pub fn is_allowed_fixpoint(
  elim_to : (Quality, Quality) -> Bool,
  sind : Sort,
  star : Sort,
) -> Bool {
  elim_to(sind.quality(), qprop) || elim_to(sind.quality(), star.quality())
}

///|
/// Inductive.is_private
pub fn is_private(spec : MindSpecif) -> Bool {
  spec.0.mind_private == Some(true)
}

///|
/// Inductive.is_primitive_record
pub fn is_primitive_record(spec : MindSpecif) -> Bool {
  match spec.1.mind_record {
    PrimRecord(..) => true
    NotRecord | FakeRecord => false
  }
}

// ===========================================================================
// Changes of representation of Case nodes
// ===========================================================================

///|
/// Inductive.expanded_case: the case info, the expanded return clause and its
/// relevance, the inversion, the scrutinee, and the expanded branches.
pub(all) struct ExpandedCase {
  ci : CaseInfo
  ret : Constr
  ret_relevance : Relevance
  invert : CaseInvert
  scrutinee : Constr
  branches : Array[Constr]
}

///|
/// Inductive.expand_case_specif
pub fn expand_case_specif(
  mib : MutualInductiveBody,
  ci : CaseInfo,
  u : Instance,
  params : Array[Constr],
  p : CaseReturn,
  iv : CaseInvert,
  c : Constr,
  br : Array[CaseBranch],
) -> ExpandedCase {
  // Γ ⊢ c : I@{u} params args
  // Γ, indices, self : I@{u} params indices ⊢ p : Type
  let mip = mib.mind_packets[ci.ind.idx]
  let paramdecl = subst_instance_context(u, mib.mind_params_ctxt)
  let paramsubst = subst_of_rel_context_instance(paramdecl, params)
  // Expand the return clause
  let ep = {
    let realdecls = expand_arity(mib, mip, ci.ind, u, params, p.names)
    it_mk_lambda_or_letin(p.body, realdecls)
  }
  // Expand the branches
  if br.length() != mip.mind_nf_lc.length() {
    abort("Array.map2: length mismatch")
  }
  let ebr = Array::makei(br.length(), i => {
    let (ctx, _) = mip.mind_nf_lc[i]
    let ctx = ctx.firstn(mip.mind_consnrealdecls[i])
    let ctx = instantiate_context(u, paramsubst, br[i].names, ctx)
    it_mk_lambda_or_letin(br[i].body, ctx)
  })
  {
    ci,
    ret: ep,
    ret_relevance: p.relevance,
    invert: iv,
    scrutinee: c,
    branches: ebr,
  }
}

///|
/// Inductive.expand_case
pub fn expand_case(
  env : Env,
  ci : CaseInfo,
  u : Instance,
  params : Array[Constr],
  p : CaseReturn,
  iv : CaseInvert,
  c : Constr,
  br : Array[CaseBranch],
) -> ExpandedCase {
  let specif = env.lookup_mind(ci.ind.mind)
  expand_case_specif(specif, ci, u, params, p, iv, c, br)
}

///|
/// Inductive.contract_case: dual of [expand_case]; aborts if the return
/// clause or a branch has not the expected form. Returns the components of
/// a [Case] node.
pub fn contract_case(
  env : Env,
  ec : ExpandedCase,
) -> (
  CaseInfo,
  Instance,
  Array[Constr],
  CaseReturn,
  CaseInvert,
  Constr,
  Array[CaseBranch],
) {
  let ci = ec.ci
  let (mib, mip) = lookup_mind_specif(env, ci.ind)
  let (arity, p) = match
    ind_decompose_lambda_n_decls_opt(mip.mind_nrealdecls + 1, ec.ret) {
    Some(v) => v
    None =>
      abort("contract_case: not enough abstractions in return predicate.")
  }
  let (u, pms) = match arity.decls {
    More(LocalAssum(_, ty), ..) => {
      // Last binder is the self binder for the term being eliminated
      let (ind, args) = decompose_app(ty)
      let (ind, u) = match ind {
        Ind(ind, u) => (ind, u)
        _ => abort("destInd")
      }
      if ind != ci.ind {
        abort("contract_case: assert false")
      }
      let pms = args[0:mib.mind_nparams].to_owned()
      // Unlift the parameters from under the index binders
      let dummy = Array::make(mip.mind_nrealdecls, mk_prop)
      let pms = pms.map(c => substl(dummy, c))
      (u, pms)
    }
    _ => abort("contract_case: assert false")
  }
  let p = {
    names: arity.oldest_first().map(d => d.annot()),
    body: p,
    relevance: ec.ret_relevance,
  }
  let brs = ec.branches.mapi((i, br) => {
    let (ctx, br) = match
      ind_decompose_lambda_n_decls_opt(mip.mind_consnrealdecls[i], br) {
      Some(v) => v
      None =>
        abort("contract_case: not enough abstractions in branch \{i}.")
    }
    { names: ctx.oldest_first().map(d => d.annot()), body: br }
  })
  (ci, u, pms, p, ec.invert, ec.scrutinee, brs)
}

// ===========================================================================
// Type of case branches
// ===========================================================================

///|
/// Inductive.build_branches_type: [p] is the predicate, and the result gives
/// the expected type of each branch.
pub fn build_branches_type(
  ind : Inductive,
  u : Instance,
  spec : MindSpecif,
  params : Array[Constr],
  p : Constr,
) -> Array[Constr] {
  let (mib, mip) = spec
  mip.mind_nf_lc.mapi((i, lc) => {
    let (ctx, c) = lc
    let cty = it_mk_prod_or_letin(c, ctx)
    let typi = full_constructor_instantiate(u, mib, params, cty)
    let (cstrsign, ccl) = decompose_prod_decls(typi)
    let nargs = cstrsign.length()
    let (_, allargs) = decompose_app(ccl)
    let (lparams, vargs) = ind_array_chop(inductive_params(spec), allargs)
    let cargs = {
      let cstr = { ind, idx: i + 1 }
      let dep_cstr = mk_app(Construct(cstr, u), lparams + cstrsign.instance(0))
      vargs + [dep_cstr]
    }
    let base = betazeta_appvect(mip.mind_nrealdecls + 1, lift(nargs, p), cargs)
    it_mk_prod_or_letin(base, cstrsign)
  })
}

// ===========================================================================
// Checking the case annotation is relevant
// ===========================================================================

///|
/// Inductive.check_case_info
pub fn check_case_info(
  env : Env,
  indsp : Inductive,
  u : Instance,
  ci : CaseInfo,
) -> Unit raise TypeError {
  let spec = lookup_mind_specif(env, indsp)
  let (mib, mip) = spec
  if indsp != ci.ind ||
    mib.mind_nparams != ci.npar ||
    mip.mind_consnrealdecls != ci.cstr_ndecls ||
    mip.mind_consnrealargs != ci.cstr_nargs ||
    is_primitive_record(spec) {
    raise TypeError(env, WrongCaseInfo(indsp, u, ci))
  }
}

// ===========================================================================
// Contraction helpers
// ===========================================================================

///|
fn ind_apply_branch(
  cstr : Constructor,
  args : Array[Constr],
  ci : CaseInfo,
  lf : Array[Constr],
) -> Constr {
  let i = cstr.idx
  if args.length() < ci.npar {
    abort("List.skipn")
  }
  let args = args[ci.npar:].to_owned()
  let br = lf[i - 1]
  let (ctx, br) = decompose_lambda_n_decls(ci.cstr_ndecls[i - 1], br)
  let subst = ind_subst_of_rel_context_instance_exact(ctx, args)
  substl(subst, br)
}

///|
fn ind_contract_fix(fix : Fixpoint) -> Constr {
  let nbodies = fix.decl.bodies.length()
  let closure = Array::makei(nbodies, j => Constr::Fix({
    recindxs: fix.recindxs,
    index: nbodies - j - 1,
    decl: fix.decl,
  }))
  substl(closure, fix.decl.bodies[fix.index])
}

///|
fn ind_contract_cofix(cofix : CoFixpoint) -> Constr {
  let nbodies = cofix.decl.bodies.length()
  let closure = Array::makei(nbodies, j => Constr::CoFix({
    index: nbodies - j - 1,
    decl: cofix.decl,
  }))
  substl(closure, cofix.decl.bodies[cofix.index])
}

// ===========================================================================
// Guard conditions for fix and cofix-points: subterm information (WfPaths)
// ===========================================================================

///|
fn wf_lookup_subterms(env : Env, ind : Inductive) -> Automaton[Recarg] {
  let (_, mip) = lookup_mind_specif(env, ind)
  mip.mind_automaton
}

///|
fn wf_lookup_mutual_subterms(env : Env, mind : MutInd) -> Array[Automaton[Recarg]] {
  let mib = env.lookup_mind(mind)
  mib.mind_packets.map(mip => mip.mind_automaton)
}

///|
fn wf_meet_recarg(r1 : Recarg, r2 : Recarg) -> Recarg {
  match (r1, r2) {
    (Mrec(_), Mrec(_)) => {
      if !eq_recarg(r1, r2) {
        abort("meet_recarg: assert false")
      }
      r1
    }
    (Norec, Norec) => Norec
    (Norec, Mrec(_)) | (Mrec(_), Norec) => Norec
  }
}

///|
fn wf_inter(t1 : Automaton[Recarg], t2 : Automaton[Recarg]) -> Automaton[Recarg] {
  let automaton = Automaton::inter(wf_meet_recarg, t1, t2)
  if physical_equal(automaton, t1) {
    t1
  } else {
    automaton.compact(compare_recarg)
  }
}

///|
fn wf_restrict(t : Automaton[Recarg], p : WfPaths) -> Automaton[Recarg] {
  let p = Automaton::make(p)
  let p = p.compact(compare_recarg)
  let automaton = Automaton::inter(wf_meet_recarg, t, p)
  automaton.compact(compare_recarg)
}

///|
fn wf_dest_subterm(t : Automaton[Recarg], i : Int, j : Int) -> Automaton[Recarg] {
  let trans = t.transitions(t.initial())
  t.move_to(trans[i][j])
}

///|
fn wf_dest_subterms(t : Automaton[Recarg]) -> Array[Array[Automaton[Recarg]]] {
  let trans = t.transitions(t.initial())
  trans.map(v => v.map(tgt => t.move_to(tgt)))
}

///|
fn wf_dest_recarg(t : Automaton[Recarg]) -> Recarg {
  t.data(t.initial())
}

///|
fn wf_is_norec(t : Automaton[Recarg]) -> Bool {
  match wf_dest_recarg(t) {
    Norec => true
    Mrec(_) => false
  }
}

///|
fn wf_is_inductive(ind : Inductive, t : Automaton[Recarg]) -> Bool {
  match wf_dest_recarg(t) {
    Mrec(RecArgInd(i)) => ind == i
    Norec | Mrec(RecArgPrim(_)) => false
  }
}

///|
fn wf_is_primitive_positive_container(cst : KerName, t : Automaton[Recarg]) -> Bool {
  match wf_dest_recarg(t) {
    Mrec(RecArgPrim(c)) => cst == c
    Norec | Mrec(_) => false
  }
}

///|
fn wf_equal(t1 : Automaton[Recarg], t2 : Automaton[Recarg]) -> Bool {
  Automaton::equal(eq_recarg, t1, t2)
}

///|
fn wf_incl(t1 : Automaton[Recarg], t2 : Automaton[Recarg]) -> Bool {
  wf_equal(t1, t2) || wf_equal(t1, wf_inter(t1, t2))
}

///|
/// Inductive.is_primitive_positive_container: whether the constant is
/// registered as a primitive type that can be seen as a container where the
/// occurrences of its parameters are positive.
pub fn is_primitive_positive_container(env : Env, c : KerName) -> Bool {
  env.retroknowledge.retro_array == Some(c)
}

///|
/// The implicit universe used to abstract parameters of nested types.
let dummy_implicit_sort : Constr = mk_type(
  Universe::make(
    LGlobal({ uid: 0, library: { ids: ["implicit"] }, process: "" }),
  ),
)

///|
fn lambda_implicit(n : Int, a : Constr) -> Constr {
  let anon = { name: Anonymous, relevance: Relevant }
  let mut a = a
  for _ in 0..<n {
    a = Lambda(anon, dummy_implicit_sort, a)
  }
  a
}

///|
/// Inductive.abstract_mind_lc: removes the global parameters of the
/// inductive types in lc (for nested inductive types only).
pub fn abstract_mind_lc(
  env : Env,
  ntyps : Int,
  npars : Int,
  mind : MutInd,
  lc : Array[(RelContext, Constr)],
) -> Array[Constr] {
  ignore(env)
  let lc = lc.map(p => it_mk_prod_or_letin(p.1, p.0))
  fn replace_ind(k : Int, c : Constr) -> Constr {
    let (hd, args) = decompose_app(c)
    match hd {
      Ind(ind, _) if ind.mind == mind => {
        // drop_params
        let mut n = npars
        let mut a = 0
        while a < args.length() && n > 0 {
          n -= 1
          a += 1
        }
        let rest = args[a:].to_owned()
        lambda_implicit(
          n,
          mk_app(
            Rel(ntyps + n + k - ind.idx),
            smart_map_array(x => replace_ind(n + k, x), rest),
          ),
        )
      }
      _ => map_with_binders(k => k + 1, replace_ind, k, c)
    }
  }

  lc.map(c => replace_ind(0, c))
}

// ===========================================================================
// Subterm specification
// ===========================================================================

///|
priv enum Size {
  Large
  Strict
}

///|
/// Possible specifications for a term, from most to least acceptable:
/// - DeadCode: built by elimination over an empty type;
/// - Vars(l): as much of a subterm as the worst of these variables
///   (levels pointing to the redex stack);
/// - Subterm(size, tree, l): a [strict|large] subterm of the structural
///   argument; the tree is never Norec;
/// - NotSubterm: not a subterm in any kind.
priv enum SubtermSpec {
  DeadCode
  Vars(@sorted_set.SortedSet[Int])
  Subterm(Size, Automaton[Recarg], @sorted_set.SortedSet[Int])
  NotSubterm
}

///|
fn inter_size(s1 : Size, s2 : Size) -> Size {
  match s1 {
    Strict => s2
    Large => Large
  }
}

///|
/// Constructor for Subterm, which possibly downgrades to NotSubterm.
fn spec_of_tree(
  size : Size,
  vars : @sorted_set.SortedSet[Int],
  tree : Automaton[Recarg],
) -> SubtermSpec {
  if wf_is_norec(tree) {
    NotSubterm
  } else {
    Subterm(size, tree, vars)
  }
}

///|
fn spec_structural(tree : Automaton[Recarg]) -> SubtermSpec {
  spec_of_tree(Large, @sorted_set.SortedSet::empty(), tree)
}

///|
fn spec_strict_subterm(tree : Automaton[Recarg]) -> SubtermSpec {
  spec_of_tree(Strict, @sorted_set.SortedSet::empty(), tree)
}

///|
fn spec_internal(n : Int) -> SubtermSpec {
  if n < 1 {
    abort("Subterm.internal: assert false")
  }
  Vars(@sorted_set.SortedSet::singleton(n))
}

///|
fn spec_make_internal(n : Int, spec : IndLazy[SubtermSpec]) -> IndLazy[SubtermSpec] {
  IndLazy::delay(() => match spec.force() {
    NotSubterm => spec_internal(n)
    spec => spec
  })
}

///|
priv enum CheckSubtermResult {
  InvalidSubterm
  /// empty = NoNeedReduce
  NeedReduceVars(@sorted_set.SortedSet[Int])
}

///|
fn spec_check(t : SubtermSpec, tree : Automaton[Recarg]) -> CheckSubtermResult {
  match t {
    DeadCode => NeedReduceVars(@sorted_set.SortedSet::empty())
    Vars(l) => NeedReduceVars(l)
    Subterm(Strict, tree1, l) =>
      if wf_incl(tree, tree1) {
        NeedReduceVars(l)
      } else {
        InvalidSubterm
      }
    NotSubterm | Subterm(Large, _, _) => InvalidSubterm
  }
}

///|
fn inter_spec2(s1 : SubtermSpec, s2 : SubtermSpec) -> SubtermSpec {
  match (s1, s2) {
    (s, DeadCode) | (DeadCode, s) => s
    (NotSubterm, _) | (_, NotSubterm) => NotSubterm
    (Vars(l1), Vars(l2)) => Vars(l1.union(l2))
    (Subterm(s, tree, l1), Vars(l2)) | (Vars(l1), Subterm(s, tree, l2)) =>
      Subterm(s, tree, l1.union(l2))
    (Subterm(s1, tree1, l1), Subterm(s2, tree2, l2)) =>
      spec_of_tree(inter_size(s1, s2), l1.union(l2), wf_inter(tree1, tree2))
  }
}

///|
fn inter_spec(a : Array[SubtermSpec]) -> SubtermSpec {
  let mut acc = DeadCode
  for s in a {
    acc = inter_spec2(acc, s)
  }
  acc
}

///|
fn on_constructors(
  discr : IndLazy[SubtermSpec],
  i : Int,
  j : Int,
) -> IndLazy[SubtermSpec] {
  IndLazy::delay(() => match discr.force() {
    DeadCode | Vars(_) | NotSubterm as spec => spec
    Subterm(_, tree, vars) => {
      let subtree = wf_dest_subterm(tree, i, j)
      spec_of_tree(Strict, vars, subtree)
    }
  })
}

///|
fn on_branches(
  env : Env,
  ind : Inductive,
  discr : IndLazy[SubtermSpec],
) -> (Int) -> @list.List[IndLazy[SubtermSpec]] {
  let (_, mip) = lookup_mind_specif(env, ind)
  let sizes = mip.mind_consnrealargs
  i => @list.List(
    Array::makei(sizes[i], j => on_constructors(discr, i, j)),
  )
}

///|
fn on_projection(discr : SubtermSpec, n : Int) -> SubtermSpec {
  on_constructors(IndLazy::from_val(discr), 0, n).force()
}

///|
fn on_array(discr : SubtermSpec) -> SubtermSpec {
  on_constructors(IndLazy::from_val(discr), 0, 0).force()
}

// The following functions are almost duplicated from indtypes.ml, except
// that they carry here a poorer environment (containing less information).

///|
priv struct IEnv {
  env : Env
  ra_env : @list.List[(Recarg, WfPaths)]
}

///|
fn ienv_push_var(ienv : IEnv, x : BinderAnnot, a : Constr, ra : WfPaths) -> IEnv {
  {
    env: ienv.env.push_rel(LocalAssum(x, a)),
    ra_env: ienv.ra_env.prepend((Norec, ra)),
  }
}

///|
fn ienv_push_inductive(
  evars : EvarHandler?,
  ienv : IEnv,
  mind : MutInd,
  u : Instance,
  lpar : Array[Constr],
) -> IEnv {
  let mib = ienv.env.lookup_mind(mind)
  let ntypes = mind_ntypes(mib)
  let mut env = ienv.env
  for j, mip in mib.mind_packets {
    let lpar = lpar.map(c => lift(j, c))
    let ty = env.hnf_prod_applist(evars?, type_of_inductive((mib, mip), u), lpar)
    let decl = LocalAssum({ name: Anonymous, relevance: Relevant }, ty)
    env = env.push_rel(decl)
  }
  let calls : Array[WfPaths] = Rtree::mk_rec_calls(ntypes)
  let rc = calls.mapi((j, t) => (Mrec(RecArgInd({ mind, idx: j })), t))
  let ra_env = ienv.ra_env.map(p => (p.0, p.1.lift(ntypes)))
  // Array.rev_to_list rc @ ra_env
  let mut l = ra_env
  for x in rc {
    l = l.prepend(x)
  }
  { env, ra_env: l }
}

///|
fn ienv_decompose_prod(
  evars : EvarHandler?,
  ienv : IEnv,
  n : Int,
  c : Constr,
) -> (IEnv, Constr) {
  let mut ienv = ienv
  let mut n = n
  let mut c = c
  while n != 0 {
    let c1 = ienv.env.whd_all(evars?, c)
    match c1 {
      Prod(na, a, b) => {
        ienv = ienv_push_var(ienv, na, a, mk_norec())
        n -= 1
        c = b
      }
      _ => abort("ienv_decompose_prod: assert false")
    }
  }
  (ienv, c)
}

///|
/// [build_recargs] of [get_recargs_approx]
fn ra_build_recargs(
  evars : EvarHandler?,
  ienv : IEnv,
  tree : Automaton[Recarg],
  c : Constr,
) -> WfPaths {
  let (x, largs) = decompose_app(ienv.env.whd_all(evars?, c))
  match x {
    Prod(na, b, d) => {
      if largs.length() != 0 {
        abort("build_recargs: assert false")
      }
      ra_build_recargs(evars, ienv_push_var(ienv, na, b, mk_norec()), tree, d)
    }
    Rel(k) =>
      // Free variables are allowed and assigned Norec
      if k >= 1 {
        match ienv.ra_env.nth(k - 1) {
          Some((_, t)) => t
          None => mk_norec()
        }
      } else {
        mk_norec()
      }
    Ind(ind, u) =>
      // When the inferred tree allows it, we consider that we have a
      // potential nested inductive type
      if wf_is_inductive(ind, tree) {
        ra_build_recargs_nested(evars, ienv, tree, ind, u, largs)
      } else {
        mk_norec()
      }
    Const(c, _) =>
      if wf_is_primitive_positive_container(c, tree) {
        ra_build_recargs_nested_primitive(evars, ienv, tree, c, largs)
      } else {
        mk_norec()
      }
    _ => mk_norec()
  }
}

///|
fn ra_build_recargs_nested(
  evars : EvarHandler?,
  ienv : IEnv,
  tree : Automaton[Recarg],
  ind : Inductive,
  u : Instance,
  largs : Array[Constr],
) -> WfPaths {
  // If the inferred tree already disallows recursion, no need to go further
  if wf_is_norec(tree) {
    return mk_norec()
  }
  let env = ienv.env
  let mind = ind.mind
  let mib = env.lookup_mind(mind)
  let nonrecpar = mib.mind_nparams - mib.mind_nparams_rec
  let (lpar, _) = ind_array_chop(mib.mind_nparams_rec, largs)
  let auxntyp = mind_ntypes(mib)
  // Extends the environment with a variable corresponding to the inductive
  let ienv1 = ienv_push_inductive(evars, ienv, mind, u, lpar)
  let env1 = ienv1.env
  // Parameters expressed in env'
  let lpar1 = lpar.map(c => lift(auxntyp, c))
  // In case of mutual inductive types, we use the recargs tree which was
  // computed statically. This is fine because nested inductive types with
  // mutually recursive containers are not supported.
  let trees = if auxntyp == 1 {
    [tree]
  } else {
    wf_lookup_mutual_subterms(env, mind)
  }
  let irecargs = mib.mind_packets.mapi((j, mip) => {
    // The nested inductive type with parameters removed
    let auxlcvect = abstract_mind_lc(
      env,
      auxntyp,
      mib.mind_nparams_rec,
      mind,
      mip.mind_nf_lc,
    )
    let paths = auxlcvect.mapi((k, c) => {
      let c1 = env1.hnf_prod_applist(evars?, c, lpar1)
      // skip non-recursive parameters
      let (ienv2, c1) = ienv_decompose_prod(evars, ienv1, nonrecpar, c1)
      ra_build_recargs_constructors(evars, ienv2, trees[j], k, c1)
    })
    mk_paths(Mrec(RecArgInd({ mind, idx: j })), paths)
  })
  ind_rtree_mk_rec(irecargs)[ind.idx]
}

///|
fn ra_build_recargs_nested_primitive(
  evars : EvarHandler?,
  ienv : IEnv,
  tree : Automaton[Recarg],
  c : KerName,
  largs : Array[Constr],
) -> WfPaths {
  if wf_is_norec(tree) {
    return mk_norec()
  }
  // Primitive types are modelled by non-mutual inductive types
  let ntypes = 1
  let ra_env = ienv.ra_env.map(p => (p.0, p.1.lift(ntypes)))
  let ienv = { env: ienv.env, ra_env }
  let subs = wf_dest_subterms(tree)[0]
  if subs.length() != largs.length() {
    abort("List.map2: length mismatch")
  }
  let paths = subs.mapi((k, t) => ra_build_recargs(evars, ienv, t, largs[k]))
  let recargs = [mk_paths(Mrec(RecArgPrim(c)), [paths])]
  ind_rtree_mk_rec(recargs)[0]
}

///|
fn ra_build_recargs_constructors(
  evars : EvarHandler?,
  ienv : IEnv,
  trees : Automaton[Recarg],
  k : Int,
  c : Constr,
) -> Array[WfPaths] {
  let lrec : Array[WfPaths] = []
  let mut ienv = ienv
  let mut i = 0
  let mut c = c
  while true {
    let (x, largs) = decompose_app(ienv.env.whd_all(evars?, c))
    match x {
      Prod(na, b, d) => {
        if largs.length() != 0 {
          abort("build_recargs_constructors: assert false")
        }
        let recarg = ra_build_recargs(evars, ienv, wf_dest_subterm(trees, k, i), b)
        ienv = ienv_push_var(ienv, na, b, mk_norec())
        i += 1
        lrec.push(recarg)
        c = d
      }
      _ => break
    }
  }
  lrec
}

///|
/// [get_recargs_approx env tree ind args] builds an approximation of the
/// recargs tree for ind, knowing args. The argument tree is used to know when
/// candidate nested types should be traversed, pruning the tree otherwise.
fn get_recargs_approx(
  evars : EvarHandler?,
  env : Env,
  tree : Automaton[Recarg],
  ind : Inductive,
  u : Instance,
  args : Array[Constr],
) -> WfPaths {
  // starting with ra_env = [] seems safe because any unbounded Rel will be
  // assigned Norec
  ra_build_recargs_nested(
    evars,
    { env, ra_env: @list.List([]) },
    tree,
    ind,
    u,
    args,
  )
}

///|
fn prune_path(
  evars : EvarHandler?,
  env : Env,
  spec : SubtermSpec,
  ind : Inductive,
  u : Instance,
  args : Array[Constr],
) -> SubtermSpec {
  match spec {
    DeadCode | Vars(_) | NotSubterm => spec
    Subterm(size, tree, vars) => {
      let recargs = get_recargs_approx(evars, env, tree, ind, u, args)
      let tree = wf_restrict(tree, recargs)
      spec_of_tree(size, vars, tree)
    }
  }
}

// ===========================================================================
// Environment annotated with marks on recursive arguments
// ===========================================================================

///|
priv struct GuardEnv {
  env : Env
  /// dB of last fixpoint
  rel_min : Int
  /// dB of variables denoting subterms
  genv : @list.List[IndLazy[SubtermSpec]]
}

///|
fn make_renv(env : Env, recarg : Int, tree : Automaton[Recarg]) -> GuardEnv {
  {
    env,
    rel_min: recarg + 2, // recarg = 0 ==> Rel 1 -> recarg; Rel 2 -> fix
    genv: @list.List([IndLazy::from_val(spec_structural(tree))]),
  }
}

///|
fn push_var(
  renv : GuardEnv,
  x : BinderAnnot,
  ty : Constr,
  spec : IndLazy[SubtermSpec],
) -> GuardEnv {
  {
    env: renv.env.push_rel(LocalAssum(x, ty)),
    rel_min: renv.rel_min + 1,
    genv: renv.genv.prepend(spec),
  }
}

///|
fn push_let(
  renv : GuardEnv,
  x : BinderAnnot,
  c : Constr,
  ty : Constr,
  spec : IndLazy[SubtermSpec],
) -> GuardEnv {
  {
    env: renv.env.push_rel(LocalDef(x, c, ty)),
    rel_min: renv.rel_min + 1,
    genv: renv.genv.prepend(spec),
  }
}

///|
fn assign_var_spec(
  renv : GuardEnv,
  i : Int,
  spec : IndLazy[SubtermSpec],
) -> GuardEnv {
  let n = i - 1
  if n < 0 || n >= renv.genv.length() {
    abort("List.assign")
  }
  let genv = renv.genv.mapi((k, s) => if k == n { spec } else { s })
  { ..renv, genv, }
}

///|
fn push_var_renv(renv : GuardEnv, n : Int, x : BinderAnnot, ty : Constr) -> GuardEnv {
  let spec = IndLazy::from_val(spec_internal(n))
  push_var(renv, x, ty, spec)
}

///|
/// Fetch recursive information about a variable p.
fn subterm_var(p : Int, renv : GuardEnv) -> SubtermSpec {
  let found = if p >= 1 { renv.genv.nth(p - 1) } else { None }
  match found {
    Some(s) => s.force()
    None =>
      // Check still that the variable is well scoped
      if 1 <= p && p <= renv.env.nb_rel() {
        NotSubterm
      } else {
        abort("fixpoint: Index not found in current environment.")
      }
  }
}

///|
fn push_ctxt_renv(renv : GuardEnv, ctxt : RelContext) -> GuardEnv {
  let n = ctxt.length()
  let mut genv = renv.genv
  for _ in 0..<n {
    genv = genv.prepend(IndLazy::from_val(NotSubterm))
  }
  { env: renv.env.push_rel_context(ctxt), rel_min: renv.rel_min + n, genv }
}

///|
fn push_fix_renv(renv : GuardEnv, recdef : RecDecl) -> GuardEnv {
  let n = recdef.bodies.length()
  let mut genv = renv.genv
  for _ in 0..<n {
    genv = genv.prepend(IndLazy::from_val(NotSubterm))
  }
  { env: renv.env.push_rec_types(recdef), rel_min: renv.rel_min + n, genv }
}

///|
priv enum FixCheckResult {
  NeedReduce(Env, FixGuardError)
  NoNeedReduce
}

///|
/// Definition and manipulation of the stack.
priv enum StackElement {
  /// Arguments in the evaluation stack: [constr] is typed in [guard_env] and
  /// [int] is the number of binders added in the current env on top of
  /// [guard_env.env].
  SClosure(FixCheckResult, GuardEnv, Int, Constr)
  /// Arguments applied to a "match": only their spec traverse the match.
  SArg(IndLazy[SubtermSpec])
}

///|
/// The [|||] operator.
fn fcr_or(x : FixCheckResult, y : FixCheckResult) -> FixCheckResult {
  match x {
    NeedReduce(_, _) => x
    NoNeedReduce => y
  }
}

///|
fn needreduce_of_stack(stack : @list.List[StackElement]) -> FixCheckResult {
  match stack {
    Empty => NoNeedReduce
    More(SArg(_), tail=l) => needreduce_of_stack(l)
    More(SClosure(needreduce, _, _, _), tail=l) =>
      fcr_or(needreduce, needreduce_of_stack(l))
  }
}

///|
fn redex_level(rs : @list.List[FixCheckResult]) -> Int {
  rs.length()
}

///|
fn push_stack_closure(
  renv : GuardEnv,
  needreduce : FixCheckResult,
  c : Constr,
  stack : @list.List[StackElement],
) -> @list.List[StackElement] {
  stack.prepend(SClosure(needreduce, renv, 0, c))
}

///|
fn push_stack_closures(
  renv : GuardEnv,
  l : Array[Constr],
  stack : @list.List[StackElement],
) -> @list.List[StackElement] {
  let mut stack = stack
  for i = l.length() - 1; i >= 0; i = i - 1 {
    stack = push_stack_closure(renv, NoNeedReduce, l[i], stack)
  }
  stack
}

///|
fn push_stack_args(
  l : @list.List[IndLazy[SubtermSpec]],
  stack : @list.List[StackElement],
) -> @list.List[StackElement] {
  let a = l.to_array()
  let mut stack = stack
  for i = a.length() - 1; i >= 0; i = i - 1 {
    stack = stack.prepend(SArg(a[i]))
  }
  stack
}

///|
fn lift_stack(k : Int, stack : @list.List[StackElement]) -> @list.List[StackElement] {
  stack.map(x => match x {
    SClosure(needreduce, s, n, c) => SClosure(needreduce, s, n + k, c)
    x => x
  })
}

///|
fn lift1_stack(stack : @list.List[StackElement]) -> @list.List[StackElement] {
  lift_stack(1, stack)
}

// ===========================================================================
// Computing the recursive subterms of a term (propagation of size
// information through Cases)
// ===========================================================================

///|
fn check_inductive_codomain(evars : EvarHandler?, env : Env, p : Constr) -> Bool {
  let (absctx, ar) = env.whd_decompose_lambda_decls(evars?, p)
  let env = env.push_rel_context(absctx)
  let (arctx, s) = env.whd_decompose_prod_decls(evars?, ar)
  let env = env.push_rel_context(arctx)
  let (i, _) = decompose_app(env.whd_all(evars?, s))
  i is Ind(_, _)
}

///|
/// Check that the parameter arguments of an inductive type do not mention
/// some variable range. This is used as a fast-path when casting recursive
/// trees against a commutative cut: indices are irrelevant for the tree
/// computation in [get_recargs_approx].
fn has_constant_parameters(
  env : Env,
  nvars : Int,
  k : Int,
  ind : Inductive,
  args : Array[Constr],
) -> Bool {
  let mib = env.lookup_mind(ind.mind)
  let auxnpar = mib.mind_nparams_rec
  let (lpar, _) = ind_array_chop(auxnpar, args)
  lpar.iter().all(c => ind_noccur_with_meta(1 + k, nvars, c))
}

///|
/// [restrict_spec env spec p] restricts the size information in spec to what
/// is allowed to flow out of a match with predicate p in environment env.
fn restrict_spec(
  evars : EvarHandler?,
  env : Env,
  spec : SubtermSpec,
  p : Constr,
) -> SubtermSpec {
  match spec {
    NotSubterm | Vars(_) => return spec
    _ => ()
  }
  let (absctx, ar) = env.whd_decompose_lambda_decls(evars?, p)
  let absctxlen = absctx.length()
  // Optimization: if the predicate is not dependent, no restriction is
  // needed and we avoid building the recargs tree.
  if ind_noccur_with_meta(1, absctxlen, ar) {
    return spec
  }
  let env = env.push_rel_context(absctx)
  let (arctx, s) = env.whd_decompose_prod(evars?, ar)
  let env = env.push_rel_context(arctx)
  let (i, args) = decompose_app(env.whd_all(evars?, s))
  match i {
    Ind(ind, u) =>
      if has_constant_parameters(env, absctxlen, arctx.length(), ind, args) {
        spec
      } else {
        prune_path(evars, env, spec, ind, u, args)
      }
    _ => NotSubterm
  }
}

///|
/// [filter_stack_domain env p stack] restricts the size information in
/// stack to what is allowed to enter under a match with predicate p in
/// environment env.
fn filter_stack_domain(
  not_subterm : IndLazy[SubtermSpec],
  evars : EvarHandler?,
  env : Env,
  p : Constr,
  stack : @list.List[StackElement],
) -> @list.List[StackElement] {
  let (absctx, ar) = ind_decompose_lambda_decls(p)
  let absctxlen = absctx.length()
  // Optimization: if the predicate is not dependent, no restriction is
  // needed and we avoid building the recargs tree.
  if ind_noccur_with_meta(1, absctxlen, ar) {
    return stack
  }
  let mut env = env.push_rel_context(absctx)
  let out : Array[StackElement] = []
  let mut k = 0
  let mut ar = ar
  let mut stack = stack
  while true {
    match stack {
      Empty => break
      More(elt, tail=stack1) => {
        let t = env.whd_all(evars?, ar)
        match t {
          Prod(n, a, c0) => {
            let d = LocalAssum(n, a)
            let (ctx, a) = env.whd_decompose_prod(evars?, a)
            let env_a = env.push_rel_context(ctx)
            let (ty, args) = decompose_app(env_a.whd_all(evars?, a))
            let elt = match ty {
              Ind(ind, u) => {
                let spec = stack_element_specif(evars, elt)
                if has_constant_parameters(
                    env_a,
                    absctxlen,
                    k + ctx.length(),
                    ind,
                    args,
                  ) {
                  spec
                } else {
                  IndLazy::delay(() => prune_path(
                    evars,
                    env_a,
                    spec.force(),
                    ind,
                    u,
                    args,
                  ))
                }
              }
              _ => not_subterm
            }
            out.push(SArg(elt))
            env = env.push_rel(d)
            k += 1
            ar = c0
            stack = stack1
          }
          _ => {
            stack.each(_ => out.push(SArg(not_subterm)))
            break
          }
        }
      }
    }
  }
  @list.List(out)
}

///|
/// [subterm_specif renv t] computes the recursive structure of [t] and
/// compare its size with the size of the initial recursive argument of the
/// fixpoint we are checking. [renv] collects such information about
/// variables.
fn subterm_specif(
  evars : EvarHandler?,
  renv : GuardEnv,
  stack : @list.List[StackElement],
  t : Constr,
) -> SubtermSpec {
  // maybe reduction is not always necessary!
  let (f, l) = decompose_app(renv.env.whd_all(evars?, t))
  match f {
    Rel(k) => subterm_var(k, renv)
    Case(ci, u, pms, p, iv, c, lbr) => {
      // iv ignored: it's just a cache
      let ec = expand_case(renv.env, ci, u, pms, p, iv, c, lbr)
      let p = ec.ret
      let stack1 = push_stack_closures(renv, l, stack)
      let stack1 = filter_stack_domain(
        IndLazy::from_val(NotSubterm),
        evars,
        renv.env,
        p,
        stack1,
      )
      let cases_spec = on_branches(
        renv.env,
        ec.ci.ind,
        lazy_subterm_specif(evars, renv, @list.List([]), ec.scrutinee),
      )
      let stl = ec.branches.mapi((i, br1) => {
        let stack_br = push_stack_args(cases_spec(i), stack1)
        subterm_specif(evars, renv, stack_br, br1)
      })
      let spec = inter_spec(stl)
      restrict_spec(evars, renv.env, spec, p)
    }
    Fix(fix) => {
      // when proving that the fixpoint f(x)=e is less than n, it is enough
      // to prove that e is less than n assuming f is less than n
      // furthermore when f is applied to a term which is strictly less than
      // n, one may assume that x itself is strictly less than n
      let i = fix.index
      let recdef = fix.decl
      let typarray = recdef.types
      if !check_inductive_codomain(evars, renv.env, typarray[i]) {
        return NotSubterm
      }
      let (ctxt, clfix) = renv.env.whd_decompose_prod(evars?, typarray[i])
      let oind = {
        let env1 = renv.env.push_rel_context(ctxt)
        match find_inductive(env1, clfix, evars?) {
          Some((ind, _)) => Some(ind)
          None => None
        }
      }
      match oind {
        None => NotSubterm // happens if fix is polymorphic
        Some((ind, _)) => {
          let stack = push_stack_closures(renv, l, stack)
          let nbfix = typarray.length()
          let recargs = wf_lookup_subterms(renv.env, ind)
          // pushing the fixpoints
          let renv = push_fix_renv(renv, recdef)
          // Why Strict here ? To be general, it could also be Large...
          let renv = assign_var_spec(
            renv,
            nbfix - i,
            IndLazy::delay(() => spec_strict_subterm(recargs)),
          )
          let decr_arg = fix.recindxs[i]
          let the_body = recdef.bodies[i]
          let (sign, stripped_body) = match
            split_struct_arg(evars, renv.env, decr_arg, the_body) {
            Some(v) => v
            None => abort("split_struct_arg")
          }
          // pushing the fix parameters
          let renv = push_ctxt_renv(renv, sign)
          let renv = if stack.length() < decr_arg + 1 {
            renv
          } else {
            let decr_arg = ind_list_nth(stack, decr_arg)
            let arg_spec = stack_element_specif(evars, decr_arg)
            assign_var_spec(renv, 1, arg_spec)
          }
          subterm_specif(evars, renv, @list.List([]), stripped_body)
        }
      }
    }
    Lambda(x, a, b) => {
      if l.length() != 0 {
        abort("subterm_specif: assert false")
      }
      let (spec, stack1) = extract_stack(evars, stack)
      subterm_specif(evars, push_var(renv, x, a, spec), stack1, b)
    }
    // Evars are considered OK
    Evar(_, _) => DeadCode
    Proj(p, _, c) => {
      let subt = subterm_specif(evars, renv, @list.List([]), c)
      on_projection(subt, p.arg())
    }
    Const(c, u) => {
      let res : CPrimitive? = try {
        ignore(renv.env.constant_value_in(c, u))
        None
      } catch {
        NotEvaluableConst(IsPrimitive(_, op)) if l.length() >= op.arity() =>
          Some(op)
        _ => None
      }
      match res {
        Some(op) => primitive_specif(evars, renv, op, l)
        None => NotSubterm
      }
    }
    Meta(_) => abort("subterm_specif: assert false")
    Var(_)
    | Sort(_)
    | Cast(_, _, _)
    | Prod(_, _, _)
    | LetIn(_, _, _, _)
    | App(_, _)
    | Ind(_, _)
    | Construct(_, _)
    | CoFix(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_, _, _, _) => NotSubterm
    // Other terms are not subterms
  }
}

///|
fn lazy_subterm_specif(
  evars : EvarHandler?,
  renv : GuardEnv,
  stack : @list.List[StackElement],
  t : Constr,
) -> IndLazy[SubtermSpec] {
  IndLazy::delay(() => subterm_specif(evars, renv, stack, t))
}

///|
fn stack_element_specif(
  evars : EvarHandler?,
  elt : StackElement,
) -> IndLazy[SubtermSpec] {
  match elt {
    SClosure(_, h_renv, _, h) =>
      lazy_subterm_specif(evars, h_renv, @list.List([]), h)
    SArg(x) => x
  }
}

///|
fn extract_stack(
  evars : EvarHandler?,
  stack : @list.List[StackElement],
) -> (IndLazy[SubtermSpec], @list.List[StackElement]) {
  match stack {
    Empty => (IndLazy::from_val(NotSubterm), @list.List([]))
    More(elt, tail=l) => (stack_element_specif(evars, elt), l)
  }
}

///|
fn primitive_specif(
  evars : EvarHandler?,
  renv : GuardEnv,
  op : CPrimitive,
  args : Array[Constr],
) -> SubtermSpec {
  match op {
    Arrayget | Arraydefault => {
      // t.[i] and default t can be seen as strict subterms of t, with a
      // potentially nested rectree.
      // the result is a strict subterm of the second argument
      let arg = args[1]
      let subt = subterm_specif(evars, renv, @list.List([]), arg)
      on_array(subt)
    }
    _ => NotSubterm
  }
}

// ===========================================================================
// Guard condition for fixpoints
// ===========================================================================

///|
/// The local exception [FixGuardError] of inductive.ml.
priv suberror FixGuardExn {
  FixGuardExn(Env, FixGuardError)
}

///|
fn illegal_rec_call(renv : GuardEnv, fx : Int, elt : StackElement) -> FixGuardError {
  match elt {
    SClosure(_, arg_renv, _, arg) => {
      let genv = renv.genv
      let memo : Ref[(Array[Int], Array[Int])?] = { val: None }
      let le_lt_vars = () => match memo.val {
        Some(v) => v
        None => {
          let mut le : @list.List[Int] = @list.List([])
          let mut lt : @list.List[Int] = @list.List([])
          let mut i = 1
          for sbt in genv {
            match sbt.force() {
              Subterm(Strict, _, _) | DeadCode => lt = lt.prepend(i)
              Subterm(Large, _, _) => le = le.prepend(i)
              _ => ()
            }
            i += 1
          }
          let v = (le.to_array(), lt.to_array())
          memo.val = Some(v)
          v
        }
      }
      RecursionOnIllegalTerm(fx, (arg_renv.env, arg), le_lt_vars)
    }
    SArg(_) =>
      // Typically the case of a recursive call encapsulated under a
      // rewriting before been applied to the parameter of a constructor
      NotEnoughArgumentsForFixCall(fx)
  }
}

///|
fn set_need_reduce_one(
  env : Env,
  nr : Int,
  err : FixGuardError,
  rs : @list.List[FixCheckResult],
) -> @list.List[FixCheckResult] {
  let mr = rs.length()
  let pos = mr - nr
  if pos < 0 || pos >= mr {
    abort("set_need_reduce_one: List.chop / sep_first")
  }
  rs.mapi((k, x) => if k == pos { NeedReduce(env, err) } else { x })
}

///|
fn set_need_reduce(
  env : Env,
  l : @sorted_set.SortedSet[Int],
  err : FixGuardError,
  rs : @list.List[FixCheckResult],
) -> @list.List[FixCheckResult] {
  let mut rs = rs
  for n in l {
    rs = set_need_reduce_one(env, n, err, rs)
  }
  rs
}

///|
fn set_need_reduce_top(
  env : Env,
  err : FixGuardError,
  rs : @list.List[FixCheckResult],
) -> @list.List[FixCheckResult] {
  set_need_reduce_one(env, rs.length(), err, rs)
}

///|
/// The [aux] of [find_uniform_parameters].
fn uniform_aux(nbodies : Int, k : Int, nuniformparams : Int, c : Constr) -> Int {
  let (f, l) = decompose_app(c)
  match f {
    Rel(n) => {
      let mut nuniformparams = nuniformparams
      for c in l {
        nuniformparams = fold_with_binders(
          k => k + 1,
          (k, acc, c) => uniform_aux(nbodies, k, acc, c),
          k,
          nuniformparams,
          c,
        )
      }
      // A recursive reference to any one of the mutual fixpoints
      if n > k && n <= k + nbodies {
        // List.fold_left_until
        let mut j = 0
        for arg in l {
          if j >= nuniformparams {
            return nuniformparams
          }
          match arg {
            Rel(m) if m == k - j =>
              // a reference to the j-th parameter
              j = j + 1
            _ =>
              // not a parameter: this puts a bound on the size of an
              // extrudable prefix of uniform arguments
              return j
          }
        }
        j
      } else {
        nuniformparams
      }
    }
    _ =>
      fold_with_binders(
        k => k + 1,
        (k, acc, c) => uniform_aux(nbodies, k, acc, c),
        k,
        nuniformparams,
        c,
      )
  }
}

///|
fn find_uniform_parameters(
  illformed : (Int) -> Unit raise TypeError,
  evars : EvarHandler?,
  env : Env,
  recindx : Array[Int],
  nargs : Int,
  bodies : Array[Constr],
) -> Int raise TypeError {
  let nbodies = bodies.length()
  // Ensure that the structural argument is not uniform, so that it stays in
  // [non_absorbed_stack]
  let mut min_indx = nargs
  for r in recindx {
    if r < min_indx {
      min_indx = r
    }
  }
  if recindx.length() != bodies.length() {
    abort("Array.fold_left2_i: length mismatch")
  }
  let mut nuniformparams = min_indx
  for k, c in bodies {
    let c = match split_struct_arg(evars, env, recindx[k], c) {
      Some((_, c)) => c
      None => {
        // Typing invariants are checked later for inner fixpoints
        illformed(k)
        abort("illformed must raise")
      }
    }
    // Typing invariants say no recursive call happen in prefix ctx
    nuniformparams = uniform_aux(nbodies, recindx[k] + 1, nuniformparams, c)
  }
  nuniformparams
}

///|
/// Given a fixpoint [fix f x y z n {struct n} := phi(f x y u t, ..., f x y
/// u' t')] with [z] not uniform we build in context [x:A, y:B(x), z:C(x,y)]
/// a term [fix f z n := phi(f u t, ..., f u' t')].
fn drop_uniform_parameters(
  nuniformparams : Int,
  bodies : Array[Constr],
) -> Array[Constr] {
  let nbodies = bodies.length()
  fn aux(k : Int, c : Constr) -> Constr {
    let (f, l) = decompose_app(c)
    match f {
      Rel(n) => {
        let l = l.map(c => aux(k, c))
        // A recursive reference to any one of the mutual fixpoints
        if n > k && n <= k + nbodies {
          if l.length() < nuniformparams {
            abort("List.skipn")
          }
          let new_args = l[nuniformparams:].to_owned()
          mk_app(f, new_args)
        } else {
          mk_app(f, l)
        }
      }
      _ => map_with_binders(k => k + 1, aux, k, c)
    }
  }

  bodies.map(c => aux(0, c))
}

///|
fn filter_fix_stack_domain(
  evars : EvarHandler?,
  nr : Int,
  decrarg : Int,
  stack : @list.List[StackElement],
  nuniformparams : Int,
) -> @list.List[StackElement] {
  let out : Array[StackElement] = []
  let mut nuniformparams = nuniformparams
  let mut i = 0
  for a in stack {
    let uniform = if nuniformparams == 0 {
      false
    } else {
      nuniformparams -= 1
      true
    }
    let a = if uniform {
      a
    } else if i == decrarg {
      // We forget the needreduce status of the structural argument here,
      // since it's checked in [non_absorbed_stack].
      SArg(stack_element_specif(evars, a))
    } else {
      // deactivate the status of non-uniform parameters since we cannot
      // guarantee that they are preserve in the recursive calls
      SArg(IndLazy::from_val(spec_internal(nr)))
    }
    out.push(a)
    i += 1
  }
  @list.List(out)
}

///|
fn pop_argument(
  evars : EvarHandler?,
  needreduce : FixCheckResult,
  renv : GuardEnv,
  elt : StackElement,
  stack : @list.List[StackElement],
  x : BinderAnnot,
  a : Constr,
  b : Constr,
) -> (GuardEnv, @list.List[StackElement], Constr) {
  match (needreduce, elt) {
    (NoNeedReduce, SClosure(NoNeedReduce, _, n, c)) => {
      // Neither function nor args have rec calls on internally bound
      // variables
      let spec = stack_element_specif(evars, elt)
      // Thus, args do not a priori require to be rechecked, so we push a
      // let; maybe the body of the let will have to be locally expanded
      // though, see Rel case
      (push_let(renv, x, lift(n, c), a, spec), lift1_stack(stack), b)
    }
    (_, SClosure(_, _, n, c)) =>
      // Either function or args have rec call on internally bound variables
      (renv, stack, subst1(lift(n, c), b))
    (_, SArg(spec)) =>
      // Going down a case branch
      (push_var(renv, x, a, spec), lift1_stack(stack), b)
  }
}

///|
fn judgment_of_fixpoint(recdef : RecDecl) -> Array[Judgment] {
  if recdef.types.length() != recdef.bodies.length() {
    abort("Array.map2: length mismatch")
  }
  recdef.bodies.mapi((i, body) => { uj_val: body, uj_type: recdef.types[i] })
}

///|
fn reduce_and_contract_cofix(
  evars : EvarHandler?,
  env : Env,
  c : Constr,
) -> (Constr, Array[Constr]) {
  let mut c = c
  while true {
    let c1 = env.whd_all(evars?, c)
    let (hd, args) = decompose_app(c1)
    match hd {
      CoFix(cofix) => c = mk_app(ind_contract_cofix(cofix), args)
      _ => return (hd, args)
    }
  }
  abort("unreachable")
}

///|
priv struct FixCtx {
  evars : EvarHandler?
  recpos : Array[Int]
  trees : Array[Automaton[Recarg]]
}

///|
/// Checks if [t] only make valid recursive calls. [stack] is the list of
/// constructor's argument specification and arguments that will be applied
/// after reduction; [rs] is the stack of redexes traversed w/o having been
/// triggered.
fn check_rec_call_stack(
  cx : FixCtx,
  renv : GuardEnv,
  stack : @list.List[StackElement],
  rs : @list.List[FixCheckResult],
  t : Constr,
) -> @list.List[FixCheckResult] raise {
  let evars = cx.evars
  let nfi = cx.recpos.length()
  match t {
    App(f, args) => {
      let mut rs = rs
      let mut stack = stack
      for i = args.length() - 1; i >= 0; i = i - 1 {
        let a = args[i]
        let (needreduce, rs1) = check_rec_call(cx, renv, rs, a)
        rs = rs1
        stack = push_stack_closure(renv, needreduce, a, stack)
      }
      check_rec_call_stack(cx, renv, stack, rs, f)
    }
    Rel(p) => {
      let rs = if renv.rel_min <= p && p < renv.rel_min + nfi {
        // Test if [p] is a fixpoint (recursive call)
        // the position of the invoked fixpoint:
        let glob = renv.rel_min + nfi - 1 - p
        // the decreasing arg of the rec call:
        let np = cx.recpos[glob]
        if stack.length() <= np {
          set_need_reduce_top(renv.env, NotEnoughArgumentsForFixCall(glob), rs)
        } else {
          // Retrieve the expected tree for the argument
          // Check the decreasing arg is smaller
          let z = ind_list_nth(stack, np)
          match
            spec_check(stack_element_specif(evars, z).force(), cx.trees[glob]) {
            NeedReduceVars(l) =>
              set_need_reduce(renv.env, l, illegal_rec_call(renv, glob, z), rs)
            InvalidSubterm =>
              raise FixGuardExn(renv.env, illegal_rec_call(renv, glob, z))
          }
        }
      } else {
        rs
      }
      check_rec_call_state(cx, renv, NoNeedReduce, stack, rs, () => match
        renv.env.lookup_rel(p) {
        LocalAssum(_, _) => None
        LocalDef(_, c, _) => Some((lift(p, c), @list.List([])))
      })
    }
    Case(ci, u, pms, ret, iv, c_0, br) => {
      // iv ignored: it's just a cache
      let ec = expand_case(renv.env, ci, u, pms, ret, iv, c_0, br)
      let ci = ec.ci
      let p = ec.ret
      let c_0 = ec.scrutinee
      let brs = ec.branches
      let (needreduce_c_0, rs) = check_rec_call(cx, renv, rs, c_0)
      let rs = check_inert_subterm_rec_call(cx, renv, rs, p)
      // compute the recarg info for the arguments of each branch
      let rs1 = rs.prepend(NoNeedReduce)
      let nr = redex_level(rs1)
      let c_spec = spec_make_internal(
        nr,
        lazy_subterm_specif(evars, renv, @list.List([]), c_0),
      )
      let case_spec = on_branches(renv.env, ci.ind, c_spec)
      let stack1 = filter_stack_domain(
        IndLazy::from_val(spec_internal(nr)),
        evars,
        renv.env,
        p,
        stack,
      )
      let mut rs1 = rs1
      for k, br1 in brs {
        let stack_br = push_stack_args(case_spec(k), stack1)
        rs1 = check_rec_call_stack(cx, renv, stack_br, rs1, br1)
      }
      let (needreduce_br, rs) = ind_list_sep_first(rs1)
      check_rec_call_state(
        cx,
        renv,
        fcr_or(needreduce_br, needreduce_c_0),
        stack,
        rs,
        () => {
          // we try hard to reduce the match away by looking for a
          // constructor in c_0 (we unfold definitions too)
          let (hd, args) = reduce_and_contract_cofix(evars, renv.env, c_0)
          match hd {
            Construct(cstr, _) =>
              Some((ind_apply_branch(cstr, args, ci, brs), @list.List([])))
            CoFix(_)
            | Ind(_, _)
            | Lambda(_, _, _)
            | Prod(_, _, _)
            | LetIn(_, _, _, _)
            | Sort(_)
            | Int(_)
            | Float(_)
            | String(_)
            | Array(_, _, _, _) => abort("check_rec_call: assert false")
            Rel(_)
            | Var(_)
            | Const(_, _)
            | App(_, _)
            | Case(_, _, _, _, _, _, _)
            | Fix(_)
            | Proj(_, _, _)
            | Cast(_, _, _)
            | Meta(_)
            | Evar(_, _) => None
          }
        },
      )
    }
    // Enables to traverse Fixpoint definitions in a more intelligent way,
    // ie, the rule:
    // if - g = fix g (y1:T1)...(yp:Tp) {struct yp} := e &
    //    - f is guarded with respect to the set of pattern variables S
    //      in a1 ... am        &
    //    - f is guarded with respect to the set of pattern variables S
    //      in T1 ... Tp        &
    //    - ap is a sub-term of the formal argument of f &
    //    - f is guarded with respect to the set of pattern variables
    //      S+{yp} in e
    // then f is guarded with respect to S in (g a1 ... am).
    // Eduardo 7/9/98
    Fix(fix) => {
      let recindxs = fix.recindxs
      let i = fix.index
      let recdef = fix.decl
      let typarray = recdef.types
      let decr_arg = recindxs[i]
      let nbodies = recdef.bodies.length()
      let mut rs1 = rs.prepend(NoNeedReduce)
      for ty in typarray {
        rs1 = check_inert_subterm_rec_call(cx, renv, rs1, ty)
      }
      let renv1 = push_fix_renv(renv, recdef)
      let illformed = (k : Int) => error_ill_formed_rec_body(
        renv.env,
        FixGuardError(NotEnoughAbstractionInFixBody(recindxs[k])),
        recdef.names,
        k,
        renv.env.push_rec_types(recdef),
        judgment_of_fixpoint(recdef),
      )
      let nuniformparams = find_uniform_parameters(
        illformed,
        evars,
        renv1.env,
        recindxs,
        stack.length(),
        recdef.bodies,
      )
      let bodies = drop_uniform_parameters(nuniformparams, recdef.bodies)
      let fix_stack = filter_fix_stack_domain(
        evars,
        redex_level(rs),
        decr_arg,
        stack,
        nuniformparams,
      )
      let fix_stack = if stack.length() > decr_arg {
        ind_list_firstn(decr_arg + 1, fix_stack)
      } else {
        fix_stack
      }
      let stack_this = lift_stack(nbodies, fix_stack)
      let stack_others = lift_stack(
        nbodies,
        ind_list_firstn(nuniformparams, fix_stack),
      )
      // Check guard in the expanded fix
      if recindxs.length() != bodies.length() {
        abort("Array.fold_left2_i: length mismatch")
      }
      for j, body in bodies {
        let fix_stack = if i == j { stack_this } else { stack_others }
        rs1 = check_nested_fix_body(
          cx,
          renv1,
          recindxs[j] + 1,
          fix_stack,
          rs1,
          body,
        )
      }
      let (needreduce_fix, rs) = ind_list_sep_first(rs1)
      let (absorbed_stack, non_absorbed_stack) = ind_list_chop(
        nuniformparams,
        stack,
      )
      check_rec_call_state(
        cx,
        renv,
        needreduce_fix,
        non_absorbed_stack,
        rs,
        () => {
          // we try hard to reduce the fix away by looking for a constructor
          // in [decrArg] (we unfold definitions too)
          if stack.length() <= decr_arg {
            return None
          }
          match ind_list_nth(stack, decr_arg) {
            SArg(_) => None // A match on the way
            SClosure(_, _, n, rec_arg) => {
              let c = renv.env.whd_all(evars?, lift(n, rec_arg))
              let (hd, _) = decompose_app(c)
              match hd {
                Construct(_, _) => Some((ind_contract_fix(fix), absorbed_stack))
                CoFix(_)
                | Ind(_, _)
                | Lambda(_, _, _)
                | Prod(_, _, _)
                | LetIn(_, _, _, _)
                | Sort(_)
                | Int(_)
                | Float(_)
                | String(_)
                | Array(_, _, _, _) => abort("check_rec_call: assert false")
                Rel(_)
                | Var(_)
                | Const(_, _)
                | App(_, _)
                | Case(_, _, _, _, _, _, _)
                | Fix(_)
                | Proj(_, _, _)
                | Cast(_, _, _)
                | Meta(_)
                | Evar(_, _) => None
              }
            }
          }
        },
      )
    }
    Const(kn, u) =>
      check_rec_call_state(cx, renv, NoNeedReduce, stack, rs, () => if renv.env.evaluable_constant(
          kn,
        ) {
        match renv.env.constant_opt_value_in(kn, u) {
          Some(c) => Some((c, @list.List([])))
          None => abort("constant_value_in: evaluable constant has no value")
        }
      } else {
        None
      })
    Lambda(x, a, b) => {
      let (needreduce, rs) = check_rec_call(cx, renv, rs, a)
      match stack {
        More(elt, tail=stack) => {
          let (renv, stack, b) = pop_argument(
            evars, needreduce, renv, elt, stack, x, a, b,
          )
          check_rec_call_stack(cx, renv, stack, rs, b)
        }
        Empty =>
          check_rec_call_stack(
            cx,
            push_var_renv(renv, redex_level(rs), x, a),
            @list.List([]),
            rs,
            b,
          )
      }
    }
    Prod(x, a, u) => {
      // Note: we cannot ensure that the stack is empty because
      // non-accessible branches of "match" expressions can have arbitrary
      // types (see #17073)
      let rs = check_inert_subterm_rec_call(cx, renv, rs, a)
      // Note: can recursive calls on [x] be else than inert "dead code"?
      check_rec_call_stack(
        cx,
        push_var_renv(renv, redex_level(rs), x, a),
        @list.List([]),
        rs,
        u,
      )
    }
    CoFix(cofix) => {
      let recdef = cofix.decl
      let mut rs = rs
      for ty in recdef.types {
        rs = check_inert_subterm_rec_call(cx, renv, rs, ty)
      }
      let renv1 = push_fix_renv(renv, recdef)
      for body in recdef.bodies {
        let (needreduce1, rs1) = check_rec_call(cx, renv1, rs, body)
        rs = check_rec_call_state(cx, renv, needreduce1, stack, rs1, () => None)
      }
      rs
    }
    Ind(_, _) | Construct(_, _) =>
      check_rec_call_state(cx, renv, NoNeedReduce, stack, rs, () => None)
    Proj(p, _, c) => {
      let (needreduce1, rs) = check_rec_call(cx, renv, rs, c)
      check_rec_call_state(cx, renv, needreduce1, stack, rs, () => {
        // we try hard to reduce the proj away by looking for a constructor
        // in c (we unfold definitions too)
        let (hd, args) = reduce_and_contract_cofix(evars, renv.env, c)
        match hd {
          Construct(_, _) =>
            Some((args[p.npars() + p.arg()], @list.List([])))
          CoFix(_)
          | Ind(_, _)
          | Lambda(_, _, _)
          | Prod(_, _, _)
          | LetIn(_, _, _, _)
          | Sort(_)
          | Int(_)
          | Float(_)
          | String(_)
          | Array(_, _, _, _) => abort("check_rec_call: assert false")
          Rel(_)
          | Var(_)
          | Const(_, _)
          | App(_, _)
          | Case(_, _, _, _, _, _, _)
          | Fix(_)
          | Proj(_, _, _)
          | Cast(_, _, _)
          | Meta(_)
          | Evar(_, _) => None
        }
      })
    }
    Var(id) =>
      check_rec_call_state(cx, renv, NoNeedReduce, stack, rs, () => match
        renv.env.lookup_named(id) {
        Some(NLocalAssum(_, _, _)) => None
        Some(NLocalDef(_, _, c, _)) => Some((c, @list.List([])))
        None => abort("lookup_named: Not_found")
      })
    LetIn(x, c, t, b) => {
      let (needreduce_c, rs) = check_rec_call(cx, renv, rs, c)
      let (needreduce_t, rs) = check_rec_call(cx, renv, rs, t)
      match
        fcr_or(fcr_or(needreduce_of_stack(stack), needreduce_c), needreduce_t) {
        NoNeedReduce => {
          // Stack do not require to beta-reduce; let's look if the body of
          // the let needs
          let spec = lazy_subterm_specif(evars, renv, @list.List([]), c)
          let stack = lift1_stack(stack)
          check_rec_call_stack(cx, push_let(renv, x, c, t, spec), stack, rs, b)
        }
        NeedReduce(_, _) =>
          check_rec_call_stack(cx, renv, stack, rs, subst1(c, b))
      }
    }
    Cast(c, _, t) => {
      let rs = check_inert_subterm_rec_call(cx, renv, rs, t)
      let rs = check_rec_call_stack(cx, renv, stack, rs, c)
      rs
    }
    Sort(_) | Int(_) | Float(_) | String(_) =>
      // See [Prod]: we cannot ensure that the stack is empty
      rs
    Array(_, t, def, ty) => {
      // See [Prod]: we cannot ensure that the stack is empty
      let mut rs = rs
      for x in t {
        rs = check_inert_subterm_rec_call(cx, renv, rs, x)
      }
      let rs = check_inert_subterm_rec_call(cx, renv, rs, def)
      let rs = check_inert_subterm_rec_call(cx, renv, rs, ty)
      rs
    }
    // stack is not checked because it will depend on evar definition
    Evar(_, _) => rs // TODO: check if evar has a definition in ?evars
    Meta(_) => abort("check_rec_call: assert false")
  }
}

///|
fn check_nested_fix_body(
  cx : FixCtx,
  renv : GuardEnv,
  decr : Int,
  stack : @list.List[StackElement],
  rs : @list.List[FixCheckResult],
  body : Constr,
) -> @list.List[FixCheckResult] raise {
  if decr == 0 {
    return check_inert_subterm_rec_call(cx, renv, rs, body)
  }
  match renv.env.whd_all(evars?=cx.evars, body) {
    Lambda(x, a, body) => {
      let rs = check_inert_subterm_rec_call(cx, renv, rs, a)
      match stack {
        More(elt, tail=stack) => {
          let (renv1, stack1, body1) = pop_argument(
            cx.evars,
            NoNeedReduce,
            renv,
            elt,
            stack,
            x,
            a,
            body,
          )
          check_nested_fix_body(cx, renv1, decr - 1, stack1, rs, body1)
        }
        Empty => {
          let renv1 = push_var_renv(renv, redex_level(rs), x, a)
          check_nested_fix_body(cx, renv1, decr - 1, @list.List([]), rs, body)
        }
      }
    }
    // We know from find_uniform_parameters that they are wellformed
    _ => abort("check_nested_fix_body: assert false")
  }
}

///|
/// Test if either the head or the stack of a state needs the state to be
/// reduced before continuing checking.
fn check_rec_call_state(
  cx : FixCtx,
  renv : GuardEnv,
  needreduce_of_head : FixCheckResult,
  stack : @list.List[StackElement],
  rs : @list.List[FixCheckResult],
  expand_head : () -> (Constr, @list.List[StackElement])?,
) -> @list.List[FixCheckResult] raise {
  match fcr_or(needreduce_of_head, needreduce_of_stack(stack)) {
    NoNeedReduce => rs
    NeedReduce(_, _) as e =>
      // Expand if possible, otherwise, last chance, propagate need for
      // expansion, in the hope to be eventually erased
      match expand_head() {
        None => {
          let (_, tl) = ind_list_sep_first(rs)
          tl.prepend(e)
        }
        Some((c, stack1)) =>
          check_rec_call_stack(cx, renv, stack1.concat(stack), rs, c)
      }
  }
}

///|
/// Check rec calls of a term which does not interact with its immediate
/// context and which can be possibly erased at higher level of the redex
/// stack.
fn check_inert_subterm_rec_call(
  cx : FixCtx,
  renv : GuardEnv,
  rs : @list.List[FixCheckResult],
  c : Constr,
) -> @list.List[FixCheckResult] raise {
  let (need_reduce, rs) = check_rec_call(cx, renv, rs, c)
  check_rec_call_state(cx, renv, need_reduce, @list.List([]), rs, () => None)
}

///|
/// Either fails if a non guarded call occurs or tells if there is rec call
/// on a variable bound at the top of [c] and update the need for reduction in
/// the redex stack with rec calls on variables bound at higher levels of the
/// redex stack.
fn check_rec_call(
  cx : FixCtx,
  renv : GuardEnv,
  rs : @list.List[FixCheckResult],
  c : Constr,
) -> (FixCheckResult, @list.List[FixCheckResult]) raise {
  ind_list_sep_first(
    check_rec_call_stack(cx, renv, @list.List([]), rs.prepend(NoNeedReduce), c),
  )
}

///|
/// Check if [def] is a guarded fixpoint body with decreasing arg, given
/// [recpos], the decreasing arguments of each mutually defined fixpoint.
fn check_one_fix(
  evars : EvarHandler?,
  renv : GuardEnv,
  recpos : Array[Int],
  trees : Array[Automaton[Recarg]],
  def : Constr,
) -> Unit raise {
  let cx = { evars, recpos, trees }
  let (need_reduce, rs) = check_rec_call(cx, renv, @list.List([]), def)
  if !rs.is_empty() {
    abort("check_one_fix: assert false")
  }
  match need_reduce {
    NeedReduce(env, err) => raise FixGuardExn(env, err)
    NoNeedReduce => ()
  }
}

///|
fn raise_fix_guard_err(
  env : Env,
  recdef : RecDecl,
  i : Int,
  err_env : Env,
  err : FixGuardError,
) -> Unit raise TypeError {
  let fixenv = env.push_rec_types(recdef)
  let vdefj = judgment_of_fixpoint(recdef)
  error_ill_formed_rec_body(
    err_env,
    FixGuardError(err),
    recdef.names,
    i,
    fixenv,
    vdefj,
  )
}

///|
/// Inductive.inductive_of_mutfix: the inductive type of the structural
/// argument of each fixpoint, and the environment and body after the
/// structural argument.
pub fn inductive_of_mutfix(
  env : Env,
  fix : Fixpoint,
  evars? : EvarHandler,
) -> (Array[(Inductive, Instance)], Array[(Env, Constr)]) raise TypeError {
  let nvect = fix.recindxs
  let bodynum = fix.index
  let recdef = fix.decl
  let nbfix = recdef.bodies.length()
  if nbfix == 0 ||
    nvect.length() != nbfix ||
    recdef.types.length() != nbfix ||
    recdef.names.length() != nbfix ||
    bodynum < 0 ||
    bodynum >= nbfix {
    abort("Ill-formed fix term.")
  }
  let fixenv = env.push_rec_types(recdef)
  let raise_err = (err_env : Env, i : Int, err : FixGuardError) => raise_fix_guard_err(
    env, recdef, i, err_env, err,
  )
  let minds : Array[(Inductive, Instance)] = []
  let rdef : Array[(Env, Constr)] = []
  // Check the i-th definition with recarg
  for i, def in recdef.bodies {
    let recarg = nvect[i]
    let env = fixenv
    let (ctx, body) = match split_struct_arg(evars, env, recarg, def) {
      Some(v) => v
      None => {
        raise_err(env, i, NotEnoughAbstractionInFixBody(recarg))
        abort("unreachable")
      }
    }
    // check no recursive call appear in the first abstractions until recarg
    let initial_context = it_mk_lambda_or_letin(mk_prop, ctx) // dummy
    if !ind_noccur_with_meta(1, nbfix, initial_context) {
      raise_err(env, i, RecCallInFixBinderType)
    }
    let (decl, ctx_tail) = ind_list_sep_first(ctx.decls)
    // ctx has size [recarg+1], top entry is recarg
    let ty = decl.get_type()
    // get the inductive type of the fixpoint
    let mind = {
      let env = env.push_rel_context({ decls: ctx_tail })
      match find_inductive(env, ty, evars?) {
        Some((mind, _)) => mind
        None => {
          raise_err(env, i, RecursionNotOnInductiveType(ty))
          abort("unreachable")
        }
      }
    }
    let (mib, _) = lookup_mind_specif(env, mind.0)
    if mib.mind_finite != Finite {
      raise_err(env, i, RecursionNotOnInductiveType(ty))
    }
    minds.push(mind)
    rdef.push((env.push_rel_context(ctx), body))
  }
  (minds, rdef)
}

///|
/// Returns the pairs of (inductive sort * output sort) or None if any
/// elimination constraint was ignored. As in OCaml, the list is built by
/// prepending, so the last fixpoint comes first.
fn sorts_of_mutfix(
  env : Env,
  minds : Array[(Inductive, Instance)],
  names : Array[BinderAnnot],
) -> Array[(Sort, Sort)]? {
  // recursive sprop means non record with projections -> squashed
  if minds.iter().any(m => ind_ignores_elim_constraints(env, m.0)) {
    return None
  }
  let sorts : Array[(Sort, Sort)] = []
  for i, m in minds {
    let (ind, inst) = m
    let (mib, mip) = lookup_mind_specif(env, ind)
    let ind_sort = match mib.mind_template {
      None => subst_instance_sort(inst, mip.mind_sort)
      Some(templ) => {
        if !inst.is_empty() {
          abort("sorts_of_mutfix: assert false")
        }
        // suspect, this is always Type currently
        subst_instance_sort(templ.template_defaults, mip.mind_sort)
      }
    }
    let u = ind_sort.univ()
    // This is an approximation: a [Relevant] variable might be of sort
    // [Prop] or [Type]. As we only care about the quality, we have to be
    // conservative here, i.e., every relevant sort (so, [Prop] or above) can
    // be eliminated into any other relevant sort.
    let out_sort = match names[i].relevance {
      Irrelevant => SProp
      Relevant => Prop
      RelevanceVar(q) => VSort(q, u)
    }
    sorts.insert(0, (ind_sort, out_sort))
  }
  Some(sorts)
}

///|
/// Inductive.check_fix_pre_sorts: checks a fixpoint without checking sort
/// elimination constraints. Returns the list of each fixpoint's structural
/// argument's sort and output sort (in reverse order of the fixpoints, as in
/// OCaml), or None if any elimination constraint was ignored.
pub fn check_fix_pre_sorts(
  env : Env,
  fix : Fixpoint,
  evars? : EvarHandler,
) -> Array[(Sort, Sort)]? raise TypeError {
  let nvect = fix.recindxs
  let recdef = fix.decl
  let (minds, rdef) = inductive_of_mutfix(env, fix, evars?)
  let sorts_opt = sorts_of_mutfix(env, minds, recdef.names)
  let flags = env.typing_flags()
  if flags.check_guarded {
    let trees = minds.map(m => wf_lookup_subterms(env, m.0))
    for i in 0..<recdef.bodies.length() {
      let (fenv, body) = rdef[i]
      let renv = make_renv(fenv, nvect[i], trees[i])
      check_one_fix(evars, renv, nvect, trees, body) catch {
        FixGuardExn(err_env, err) =>
          raise_fix_guard_err(env, recdef, i, err_env, err)
        TypeError(e, k) => raise TypeError(e, k)
        _ => abort("check_fix: unexpected exception")
      }
    }
  }
  sorts_opt
}

///|
/// Inductive.check_fix: checks a fixpoint, along with sort elimination
/// constraints.
pub fn check_fix(
  env : Env,
  fix : Fixpoint,
  evars? : EvarHandler,
) -> Unit raise TypeError {
  let sorts_opts = check_fix_pre_sorts(env, fix, evars?)
  let g = env.qualities()
  let elim_to = (q1 : Quality, q2 : Quality) => g.eliminates_to(q1, q2)
  match sorts_opts {
    None => ()
    Some(sorts) =>
      for i, s in sorts {
        let (ind_sort, out_sort) = s
        if !is_allowed_fixpoint(elim_to, ind_sort, out_sort) {
          raise_fix_guard_err(
            env,
            fix.decl,
            i,
            env,
            FixpointOnNonEliminable(ind_sort, out_sort),
          )
        }
      }
  }
}

// ===========================================================================
// Co-fixpoints
// ===========================================================================

///|
/// The local exception [CoFixGuardError] of inductive.ml.
priv suberror CoFixGuardExn {
  CoFixGuardExn(Env, CoFixGuardError)
}

///|
fn codomain_is_coind(
  evars : EvarHandler?,
  env : Env,
  c : Constr,
) -> ((Inductive, Instance), Array[Constr]) raise CoFixGuardExn {
  let mut env = env
  let mut c = c
  while true {
    let b = env.whd_all(evars?, c)
    match b {
      Prod(x, a, b) => {
        env = env.push_rel(LocalAssum(x, a))
        c = b
      }
      _ =>
        match find_coinductive(env, b, evars?) {
          Some(r) => return r
          None => raise CoFixGuardExn(env, CodomainNotInductiveType(b))
        }
    }
  }
  abort("unreachable")
}

///|
fn cofix_check_rec_call(
  evars : EvarHandler?,
  nbfix : Int,
  env : Env,
  alreadygrd : Bool,
  n : Int,
  tree : Automaton[Recarg],
  t : Constr,
) -> Unit raise CoFixGuardExn {
  if ind_noccur_with_meta(n, nbfix, t) {
    return
  }
  let (c, args) = decompose_app(env.whd_all(evars?, t))
  match c {
    Rel(p) if n <= p && p < n + nbfix =>
      // recursive call: must be guarded and no nested recursive call allowed
      if !alreadygrd {
        raise CoFixGuardExn(env, UnguardedRecursiveCall(t))
      } else if !args.iter().all(a => ind_noccur_with_meta(n, nbfix, a)) {
        raise CoFixGuardExn(env, NestedRecursiveOccurrences)
      }
    Construct(cstr_kn, _) => {
      let i = cstr_kn.idx
      let m_i = cstr_kn.ind
      let (mib, _) = lookup_mind_specif(env, m_i)
      if args.length() < mib.mind_nparams {
        abort("List.skipn")
      }
      let realargs = args[mib.mind_nparams:].to_owned()
      for j, t in realargs {
        let rar = wf_dest_subterm(tree, i - 1, j)
        if wf_is_norec(rar) {
          if !ind_noccur_with_meta(n, nbfix, t) {
            raise CoFixGuardExn(env, RecCallInNonRecArgOfConstructor(t))
          }
        } else {
          cofix_check_rec_call(evars, nbfix, env, true, n, rar, t)
        }
      }
    }
    Lambda(x, a, b) => {
      if args.length() != 0 {
        abort("check_one_cofix: assert false")
      }
      if ind_noccur_with_meta(n, nbfix, a) {
        let env1 = env.push_rel(LocalAssum(x, a))
        cofix_check_rec_call(evars, nbfix, env1, alreadygrd, n + 1, tree, b)
      } else {
        raise CoFixGuardExn(env, RecCallInTypeOfAbstraction(a))
      }
    }
    CoFix(cofix) => {
      let i = cofix.index
      let recdef = cofix.decl
      let varit = recdef.types
      let vdefs = recdef.bodies
      if !args.iter().all(a => ind_noccur_with_meta(n, nbfix, a)) {
        raise CoFixGuardExn(env, UnguardedRecursiveCall(c))
      }
      if !varit.iter().all(a => ind_noccur_with_meta(n, nbfix, a)) {
        raise CoFixGuardExn(env, RecCallInTypeOfDef(c))
      }
      let nbfixinner = vdefs.length()
      let env1 = env.push_rec_types(recdef)
      for j, d in vdefs {
        if !(i == j || ind_noccur_with_meta(n + nbfixinner, nbfix, d)) {
          raise CoFixGuardExn(env, RecCallInNonMainMutual(c))
        }
      }
      cofix_check_rec_call(
        evars,
        nbfix,
        env1,
        alreadygrd,
        n + nbfixinner,
        tree,
        vdefs[i],
      )
    }
    Case(ci, u, pms, p, iv, tm, br) => {
      // iv ignored: just a cache
      let ec = expand_case(env, ci, u, pms, p, iv, tm, br)
      let p = ec.ret
      let tm = ec.scrutinee
      let vrest = ec.branches
      let tree = match
        restrict_spec(evars, env, spec_strict_subterm(tree), p) {
        Vars(_) | DeadCode => abort("check_one_cofix: assert false")
        Subterm(_, tree1, _) => tree1
        NotSubterm => raise CoFixGuardExn(env, ReturnPredicateNotCoInductive(c))
      }
      if ind_noccur_with_meta(n, nbfix, p) {
        if ind_noccur_with_meta(n, nbfix, tm) {
          if args.iter().all(a => ind_noccur_with_meta(n, nbfix, a)) {
            for b in vrest {
              cofix_check_rec_call(evars, nbfix, env, alreadygrd, n, tree, b)
            }
          } else {
            raise CoFixGuardExn(env, RecCallInCaseFun(c))
          }
        } else {
          raise CoFixGuardExn(env, RecCallInCaseArg(c))
        }
      } else {
        raise CoFixGuardExn(env, RecCallInCasePred(c))
      }
    }
    Meta(_) => abort("check_one_cofix: assert false")
    Evar(_, _) =>
      for a in args {
        cofix_check_rec_call(evars, nbfix, env, alreadygrd, n, tree, a)
      }
    Rel(_)
    | Var(_)
    | Sort(_)
    | Cast(_, _, _)
    | Prod(_, _, _)
    | LetIn(_, _, _, _)
    | App(_, _)
    | Const(_, _)
    | Ind(_, _)
    | Fix(_)
    | Proj(_, _, _)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_, _, _, _) => raise CoFixGuardExn(env, NotGuardedForm(t))
  }
}

///|
fn check_one_cofix(
  evars : EvarHandler?,
  env : Env,
  nbfix : Int,
  def : Constr,
  vlra : Automaton[Recarg],
) -> Unit raise CoFixGuardExn {
  cofix_check_rec_call(evars, nbfix, env, false, 1, vlra, def)
}

///|
/// Inductive.check_cofix: checks that the whole block of definitions
/// satisfies the guarded condition.
pub fn check_cofix(
  env : Env,
  cofix : CoFixpoint,
  evars? : EvarHandler,
) -> Unit raise TypeError {
  let recdef = cofix.decl
  let flags = env.typing_flags()
  if flags.check_guarded {
    let nbfix = recdef.bodies.length()
    for i in 0..<nbfix {
      let fixenv = env.push_rec_types(recdef)
      try {
        let ((mind, _), _) = codomain_is_coind(evars, env, recdef.types[i])
        let vlra = wf_lookup_subterms(env, mind)
        check_one_cofix(evars, fixenv, nbfix, recdef.bodies[i], vlra)
      } catch {
        CoFixGuardExn(errenv, err) =>
          error_ill_formed_rec_body(
            errenv,
            CoFixGuardError(err),
            recdef.names,
            i,
            fixenv,
            judgment_of_fixpoint(recdef),
          )
      }
    }
  }
}
