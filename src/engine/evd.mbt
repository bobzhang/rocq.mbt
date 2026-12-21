// Port of engine/evd.ml: the pervasive unification state (evar maps).
//
// Representation notes (deviations from OCaml):
// - [econstr] is the kernel [Constr] (see econstr.mbt); the abstraction
//   barrier is by convention.
// - The OCaml GADT [_ evar_info] indexed by [defined]/[undefined] is
//   collapsed into a single record [EvarInfo] whose [evar_body] is the enum
//   [EvarBody] (EvarEmpty | EvarDefined). The fields that only exist for
//   undefined evars in OCaml ([evar_concl], [evar_candidates],
//   [evar_abstract_arguments], of type [(_, 'a) when_undefined]) are plain
//   fields: once an evar is defined they keep the value they had when it was
//   defined, and must not be relied upon (in OCaml they are erased to
//   [Defined]). [any_evar_info] is just [EvarInfo].
// - Functions raising [Not_found] in OCaml on an unknown evar abort here (it
//   is an anomaly); [_opt] variants are provided where callers need them.
// - [Evd.Monad] is not ported: MoonBit code threads the evar map
//   explicitly.
// - [Store] is an extensible heterogeneous map built on [@clib.Dyn].

// Filters -------------------------------------------------------------------

///|
/// Evd.Filter.compact: run-length encoding of a filter.
#derive(Eq, Debug)
pub(all) enum FilterCompact {
  FEmpty
  FTCons(Int32, FilterCompact)
  FFCons(Int32, FilterCompact)
}

///|
fn filter_compact(l : ArrayView[Bool]) -> FilterCompact {
  match l {
    [] => FEmpty
    [true, .. rest] =>
      match filter_compact(rest) {
        FTCons(n, c) => FTCons(n + 1, c)
        c => FTCons(1, c)
      }
    [false, .. rest] =>
      match filter_compact(rest) {
        FFCons(n, c) => FFCons(n + 1, c)
        c => FFCons(1, c)
      }
  }
}

///|
/// Evd.Filter.t: evar filters, seen as bitmasks. We guarantee through the
/// interface that if a filter is [Some(_)] then it contains at least one
/// [false] somewhere.
struct Filter {
  data : Array[Bool]?
  compact : FilterCompact
}

///|
/// Filter.identity
pub let filter_identity : Filter = { data: None, compact: FEmpty, }

///|
/// Filter.equal
pub fn Filter::equal(self : Filter, other : Filter) -> Bool {
  match (self.data, other.data) {
    (None, None) => true
    (Some(_), None) | (None, Some(_)) => false
    (Some(l1), Some(l2)) => l1 == l2
  }
}

///|
fn filter_normalize(f : Array[Bool]) -> Filter {
  if f.iter().all(b => b) {
    filter_identity
  } else {
    { data: Some(f), compact: filter_compact(f[:]), }
  }
}

///|
/// Filter.filter_list: sizes must coincide.
pub fn[A] Filter::filter_list(
  self : Filter,
  l : @list.List[A],
) -> @list.List[A] {
  match self.data {
    None => l
    Some(f) => {
      let a = l.to_array()
      if a.length() != f.length() {
        abort("Invalid argument: List.filter_with")
      }
      let out : Array[A] = []
      for i, x in a {
        if f[i] {
          out.push(x)
        }
      }
      list_of_array(out)
    }
  }
}

///|
/// Filter.filter_array: sizes must coincide.
pub fn[A] Filter::filter_array(self : Filter, v : Array[A]) -> Array[A] {
  match self.data {
    None => v
    Some(f) => {
      if v.length() != f.length() {
        abort("Invalid argument: Array.filter_with")
      }
      let out : Array[A] = []
      for i, x in v {
        if f[i] {
          out.push(x)
        }
      }
      out
    }
  }
}

///|
/// Filter.filter_slist: sizes must coincide.
pub fn[A] Filter::filter_slist(
  self : Filter,
  l : @clib.SList[A],
) -> @clib.SList[A] {
  match self.data {
    None => l
    Some(f) => {
      let elts : Array[A?] = []
      let mut l = l
      for b in f {
        match l.view() {
          None => abort("Invalid argument: List.filter_with")
          Some((o, rest)) => {
            if b {
              elts.push(o)
            }
            l = rest
          }
        }
      }
      if l.view() is Some(_) {
        abort("Invalid argument: List.filter_with")
      }
      let mut res = @clib.SList::empty()
      for i = elts.length() - 1; i >= 0; i = i - 1 {
        res = @clib.SList::cons_opt(elts[i], res)
      }
      res
    }
  }
}

///|
/// Filter.extend: [extend_left(n, f)] extends [f] on the left with [n]-th
/// times [true] ([extend] is a MoonBit keyword).
pub fn Filter::extend_left(n : Int32, f : Filter) -> Filter {
  match f.data {
    None => filter_identity
    Some(f0) => {
      let compact = match f.compact {
        FEmpty => abort("Filter.extend")
        FTCons(m, c) => FTCons(n + m, c)
        c => FTCons(n, c)
      }
      let data : Array[Bool] = Array::make(n, true) + f0
      { data: Some(data), compact, }
    }
  }
}

///|
/// Filter.compose: horizontal composition: [compose(f1, f2)] only keeps parts
/// of [f2] where [f1] is set. In particular, [f1] and [f2] must have the same
/// length.
pub fn Filter::compose(f1 : Filter, f2 : Filter) -> Filter {
  match f1.data {
    None => f2
    Some(d1) =>
      match f2.data {
        None => filter_identity
        Some(d2) => {
          if d1.length() != d2.length() {
            abort("Invalid argument: List.filter_with")
          }
          let out : Array[Bool] = []
          for i, b in d1 {
            if b {
              out.push(d2[i])
            }
          }
          filter_normalize(out)
        }
      }
  }
}

///|
fn apply_subfilter_array(filter : Filter, subfilter : Array[Bool]) -> Filter {
  // In both cases we statically know that the argument will contain at least
  // one [false]
  match filter.data {
    None => { data: Some(subfilter), compact: filter_compact(subfilter[:]), }
    Some(f) => {
      let data : Array[Bool] = []
      let mut i = 0
      for b in f {
        if b {
          data.push(subfilter[i])
          i += 1
        } else {
          data.push(false)
        }
      }
      { data: Some(data), compact: filter_compact(data[:]), }
    }
  }
}

///|
/// Filter.apply_subfilter: [apply_subfilter(f1, f2)] applies filter [f2]
/// where [f1] is [true]. In particular, the length of [f2] is the number of
/// times [f1] is [true].
pub fn Filter::apply_subfilter(
  filter : Filter,
  subfilter : Array[Bool],
) -> Filter {
  apply_subfilter_array(filter, subfilter)
}

///|
/// Filter.restrict_upon: ad-hoc primitive.
pub fn Filter::restrict_upon(
  f : Filter,
  len : Int32,
  p : (Int32) -> Bool raise?,
) -> Filter? raise? {
  let newfilter = Array::makei(len, p)
  if newfilter.iter().all(b => b) {
    None
  } else {
    Some(apply_subfilter_array(f, newfilter))
  }
}

///|
/// Filter.map_along: apply the function on the filter and the list. Sizes
/// must coincide.
pub fn[A] Filter::map_along(
  f : (Bool, A) -> Bool raise?,
  flt : Filter,
  l : Array[A],
) -> Filter raise? {
  let ans = match flt.data {
    None => l.map(x => f(true, x))
    Some(d) => {
      if d.length() != l.length() {
        abort("Invalid argument: List.map2")
      }
      Array::makei(l.length(), i => f(d[i], l[i]))
    }
  }
  filter_normalize(ans)
}

///|
/// Filter.make: create out of a list.
pub fn Filter::make(l : Array[Bool]) -> Filter {
  filter_normalize(l)
}

///|
/// Filter.repr: observe as a bool list.
pub fn Filter::repr(self : Filter) -> Array[Bool]? {
  self.data
}

///|
/// Filter.unfold
pub fn Filter::unfold(self : Filter) -> FilterCompact? {
  match self.data {
    None => None
    Some(_) => Some(self.compact)
  }
}

///|
/// Evd.Abstraction.abstraction
#derive(Eq, Debug)
pub(all) enum Abstraction {
  Abstract
  Imitate
}

///|
/// Evd.Abstraction.identity
pub let abstraction_identity : @list.List[Abstraction] = @list.List([])

///|
/// Evd.Abstraction.abstract_last
pub fn abstraction_abstract_last(
  l : @list.List[Abstraction],
) -> @list.List[Abstraction] {
  l.prepend(Abstract)
}

// Store ---------------------------------------------------------------------

///|
let store_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// Evd.Store.field
pub type StoreField[A] = @clib.DynTag[A]

///|
/// Evd.Store.field: declares a new field of the store. Names must be unique.
pub fn[A] store_field(name : String) -> @clib.DynTag[A] {
  store_registry.create(name) catch {
    _ => abort("Store.field: field \{name} already declared")
  }
}

///|
/// Evd.Store.t: datatype used to store additional information in evar maps.
struct Store {
  map : @sorted_map.SortedMap[Int32, @clib.Dyn]
}

///|
/// Store.empty
pub let store_empty : Store = { map: @sorted_map.SortedMap::empty(), }

///|
/// Store.set
pub fn[A] Store::set(self : Store, field : @clib.DynTag[A], v : A) -> Store {
  { map: self.map.insert(field.id(), @clib.Dyn::inj(v, field)), }
}

///|
/// Store.get
pub fn[A] Store::get(self : Store, field : @clib.DynTag[A]) -> A? {
  match self.map.get(field.id()) {
    None => None
    Some(d) => d.prj(field)
  }
}

///|
/// Store.remove
pub fn[A] Store::remove(self : Store, field : @clib.DynTag[A]) -> Store {
  { map: self.map.remove(field.id()), }
}

///|
/// Store.merge: the bindings of the second store take precedence.
pub fn Store::merge(self : Store, other : Store) -> Store {
  let mut m = self.map
  for k, v in other.map {
    m = m.insert(k, v)
  }
  { map: m, }
}

///|
/// Store.is_empty
pub fn Store::is_empty(self : Store) -> Bool {
  self.map.is_empty()
}

// Evar infos ----------------------------------------------------------------

///|
/// Evd.evar_body
pub(all) enum EvarBody {
  EvarEmpty
  EvarDefined(@kernel.Constr)
}

///|
/// Evd.evar_info (the OCaml GADT is collapsed, see the header of this file).
pub(all) struct EvarInfo {
  /// Type of the evar (meaningful for undefined evars only).
  evar_concl : @kernel.Constr
  /// Context of the evar.
  evar_hyps : @kernel.NamedContextVal
  /// Optional content of the evar.
  evar_body : EvarBody
  /// Boolean mask over [evar_hyps]. When filtered out, the corresponding
  /// variable is not allowed to occur in the solution.
  evar_filter : Filter
  /// Telling if an hypothesis instance can be imitated or should stay
  /// abstract in HO unification problems (undefined evars only).
  evar_abstract_arguments : @list.List[Abstraction]
  evar_source : (@lib.Loc?, EvarKind)
  /// If not None, list of allowed instances (undefined evars only).
  evar_candidates : Array[@kernel.Constr]?
  /// Relevance of the conclusion of the evar.
  evar_relevance : @kernel.Relevance
}

///|
fn[T] instance_mismatch() -> T {
  abort("Anomaly: Signature and its instance do not match.")
}

///|
/// Evd.evar_concl: type of the evar.
pub fn evar_concl(evi : EvarInfo) -> @kernel.Constr {
  evi.evar_concl
}

///|
/// Evd.evar_filter
pub fn evar_filter(evi : EvarInfo) -> Filter {
  evi.evar_filter
}

///|
/// Evd.evar_body
pub fn evar_body(evi : EvarInfo) -> EvarBody {
  evi.evar_body
}

///|
/// Evd.evar_context: context of the evar.
pub fn evar_context(evi : EvarInfo) -> @list.List[@kernel.NamedDecl] {
  evi.evar_hyps.env_named_ctx
}

///|
/// Evd.evar_filtered_context
pub fn evar_filtered_context(evi : EvarInfo) -> @list.List[@kernel.NamedDecl] {
  evi.evar_filter.filter_list(evar_context(evi))
}

///|
/// Evd.evar_candidates
pub fn evar_candidates(evi : EvarInfo) -> Array[@kernel.Constr]? {
  evi.evar_candidates
}

///|
/// Evd.evar_abstract_arguments
pub fn evar_abstract_arguments(evi : EvarInfo) -> @list.List[Abstraction] {
  evi.evar_abstract_arguments
}

///|
/// Evd.evar_relevance
pub fn evar_relevance(evi : EvarInfo) -> @kernel.Relevance {
  evi.evar_relevance
}

///|
/// Evd.evar_hyps
pub fn evar_hyps(evi : EvarInfo) -> @kernel.NamedContextVal {
  evi.evar_hyps
}

///|
/// Evd.evar_source
pub fn evar_source(evi : EvarInfo) -> (@lib.Loc?, EvarKind) {
  evi.evar_source
}

///|
/// Evd.evar_filtered_hyps
pub fn evar_filtered_hyps(evi : EvarInfo) -> @kernel.NamedContextVal {
  match evi.evar_filter.repr() {
    None => evi.evar_hyps
    Some(filter) => {
      let kept : Array[(@kernel.VarStatus, @kernel.NamedDecl)] = []
      let mut ctxt = evi.evar_hyps
      for b in filter {
        match ctxt.destruct() {
          None => instance_mismatch()
          Some((status, decl, rest)) => {
            if b {
              kept.push((status, decl))
            }
            ctxt = rest
          }
        }
      }
      if ctxt.destruct() is Some(_) {
        instance_mismatch()
      }
      let mut hyps = @kernel.empty_named_context_val
      for i = kept.length() - 1; i >= 0; i = i - 1 {
        hyps = hyps.push(kept[i].0, kept[i].1)
      }
      hyps
    }
  }
}

///|
/// Evd.evar_env
pub fn evar_env(env : @kernel.Env, evi : EvarInfo) -> @kernel.Env {
  env.reset_with_named_context(evi.evar_hyps)
}

///|
/// Evd.evar_filtered_env
pub fn evar_filtered_env(env : @kernel.Env, evi : EvarInfo) -> @kernel.Env {
  env.reset_with_named_context(evar_filtered_hyps(evi))
}

///|
/// Evd.evar_identity_subst
pub fn evar_identity_subst(evi : EvarInfo) -> @clib.SList[@kernel.Constr] {
  let len = match evi.evar_filter.repr() {
    None => evi.evar_hyps.env_named_ctx.length()
    Some(f) => f.iter().filter(b => b).count()
  }
  @clib.SList::defaultn(len, @clib.SList::empty())
}

///|
/// Evd.map_evar_body
pub fn map_evar_body(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  b : EvarBody,
) -> EvarBody raise? {
  match b {
    EvarEmpty => EvarEmpty
    EvarDefined(d) => EvarDefined(f(d))
  }
}

///|
/// Evd.map_evar_info
pub fn map_evar_info(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  evi : EvarInfo,
) -> EvarInfo raise? {
  let defined = evi.evar_body is EvarDefined(_)
  {
    ..evi,
    evar_body: map_evar_body(f, evi.evar_body),
    evar_hyps: evi.evar_hyps.map((status, d) => (status, d.map(f))),
    evar_concl: if defined {
      evi.evar_concl
    } else {
      f(evi.evar_concl)
    },
    evar_candidates: if defined {
      evi.evar_candidates
    } else {
      evi.evar_candidates.map(c => c.map(f))
    },
  }
}

///|
/// Evd.NotInstantiatedEvar: raised by [existential_value].
pub(all) suberror NotInstantiatedEvar

///|
fn evar_instrec(
  items : Array[(Int32, @kernel.Constr)],
  pos : Int32,
  filter : FilterCompact,
  args : @clib.SList[@kernel.Constr],
) -> Unit {
  match filter {
    FEmpty => if !args.is_empty() { instance_mismatch() }
    FTCons(n, filter) => evar_instpush(items, pos, n, filter, args)
    FFCons(n, filter) => evar_instrec(items, pos + n, filter, args)
  }
}

///|
fn evar_instpush(
  items : Array[(Int32, @kernel.Constr)],
  pos : Int32,
  n : Int32,
  filter : FilterCompact,
  args : @clib.SList[@kernel.Constr],
) -> Unit {
  if n <= 0 {
    evar_instrec(items, pos, filter, args)
  } else {
    match args {
      Nil => abort("evar_instance_array")
      Cons(c, args) => {
        items.push((pos, c))
        evar_instpush(items, pos + 1, n - 1, filter, args)
      }
      Default(m, args) =>
        if m <= n {
          evar_instpush(items, pos + m, n - m, filter, args)
        } else {
          evar_instrec(
            items,
            pos + n,
            filter,
            @clib.SList::defaultn(m - n, args),
          )
        }
    }
  }
}

///|
/// Note: let-in contributes to the instance. [push] is applied from the last
/// argument to the first.
fn[B] evar_instance_array(
  empty : B,
  push : (String, @kernel.Constr, B) -> B,
  info : EvarInfo,
  args : @clib.SList[@kernel.Constr],
) -> B {
  let hyps = info.evar_hyps.env_named_ctx.to_array()
  let lookup = (pos : Int32) => {
    if pos >= hyps.length() {
      abort("lookup_named_ctxt_pos")
    }
    hyps[pos].id()
  }
  // Collect the (pos, constr) pairs of the explicit arguments, in order.
  let items : Array[(Int32, @kernel.Constr)] = []
  match info.evar_filter.unfold() {
    None => {
      let mut pos = 0
      let mut args = args
      while true {
        match args {
          Nil => break
          Cons(c, rest) => {
            items.push((pos, c))
            pos += 1
            args = rest
          }
          Default(n, rest) => {
            pos += n
            args = rest
          }
        }
      }
    }
    Some(filter) => evar_instrec(items, 0, filter, args)
  }
  let mut acc = empty
  for i = items.length() - 1; i >= 0; i = i - 1 {
    let (pos, c) = items[i]
    acc = push(lookup(pos), c, acc)
  }
  acc
}

///|
fn is_var_id(id : String, c : @kernel.Constr) -> Bool {
  c is Var(id2) && id2 == id
}

///|
fn make_evar_instance_array(
  info : EvarInfo,
  args : @clib.SList[@kernel.Constr],
) -> @list.List[(String, @kernel.Constr)] {
  if args.is_default() {
    @list.List([])
  } else {
    evar_instance_array(
      @list.List([]),
      (id, c, l) => if is_var_id(id, c) { l } else { l.prepend((id, c)) },
      info,
      args,
    )
  }
}

// Unification state ---------------------------------------------------------

///|
/// Evd.evar_constraint
pub type EvarConstraint = (
  @kernel.ConvPb,
  @kernel.Env,
  @kernel.Constr,
  @kernel.Constr,
)

///|
/// Evd.evar_flags
pub(all) struct EvarFlags {
  obligation_evars : @sorted_set.SortedSet[Int32]
  aliased_evars : @sorted_map.SortedMap[Int32, Int32]
  typeclass_evars : @sorted_set.SortedSet[Int32]
  impossible_case_evars : @sorted_set.SortedSet[Int32]
  rewrite_rule_evars : @sorted_set.SortedSet[Int32]
}

///|
let empty_evar_flags : EvarFlags = {
  obligation_evars: @sorted_set.SortedSet::empty(),
  aliased_evars: @sorted_map.SortedMap::empty(),
  typeclass_evars: @sorted_set.SortedSet::empty(),
  impossible_case_evars: @sorted_set.SortedSet::empty(),
  rewrite_rule_evars: @sorted_set.SortedSet::empty(),
}

///|
/// Evd.side_effects
struct SideEffects {
  /// If [seff_safeenv = Some(senv)], then [senv = Global.safe_env +
  /// seff_private]
  seff_safeenv : @kernel.SafeEnvironment?
  seff_labels : @sorted_set.SortedSet[String]
  seff_private : @kernel.PrivateConstants
  seff_univs : @sorted_map.SortedMap[@kernel.Constant, NamedUniversesEntry]
}

// Future goals --------------------------------------------------------------

///|
/// Evd.FutureGoals.t
struct FutureGoals {
  uid : Int32
  comb : @sorted_map.SortedMap[Int32, Int32]
  revmap : @sorted_map.SortedMap[Int32, Int32]
}

///|
let future_goals_empty : FutureGoals = {
  uid: 0,
  comb: @sorted_map.SortedMap::empty(),
  revmap: @sorted_map.SortedMap::empty(),
}

///|
/// FutureGoals.comb: keys are reversed, highest number is last introduced.
pub fn FutureGoals::comb(self : FutureGoals) -> Array[Int32] {
  // Int.Map.fold conses in increasing order: most recent first
  self.comb.values().collect().rev()
}

///|
/// FutureGoals.filter: applies a filter on the future goals.
pub fn FutureGoals::filter(
  self : FutureGoals,
  f : (Int32) -> Bool raise?,
) -> FutureGoals raise? {
  let mut comb = self.comb
  let mut revmap = self.revmap
  for index, evk in self.comb {
    if !f(evk) {
      comb = comb.remove(index)
      revmap = revmap.remove(evk)
    }
  }
  { comb, revmap, uid: self.uid, }
}

///|
/// FutureGoals.map_filter: applies a function on the future goals.
pub fn FutureGoals::map_filter(
  self : FutureGoals,
  f : (Int32) -> Int32? raise?,
) -> FutureGoals raise? {
  let mut comb = @sorted_map.SortedMap::empty()
  let mut revmap = @sorted_map.SortedMap::empty()
  for index, evk in self.comb {
    match f(evk) {
      None => ()
      Some(evk2) => {
        comb = comb.insert(index, evk2)
        revmap = revmap.insert(evk2, index)
      }
    }
  }
  { comb, revmap, uid: self.uid, }
}

///|
fn future_goals_add(
  evk : Int32,
  stack : @list.List[FutureGoals],
) -> @list.List[FutureGoals] {
  match stack {
    Empty => abort("Anomaly: future_goals stack should not be empty")
    More(fgl, tail=tl) => {
      let comb = fgl.comb.insert(fgl.uid, evk)
      let revmap = fgl.revmap.insert(evk, fgl.uid)
      let uid = fgl.uid + 1
      tl.prepend({ comb, revmap, uid, })
    }
  }
}

///|
fn future_goals_remove(
  e : Int32,
  stack : @list.List[FutureGoals],
) -> @list.List[FutureGoals] {
  stack.map(fgl => {
    match fgl.revmap.get(e) {
      Some(index) =>
        {
          comb: fgl.comb.remove(index),
          revmap: fgl.revmap.remove(e),
          uid: fgl.uid,
        }
      None => fgl
    }
  })
}

///|
fn future_goals_mem(e : Int32, stack : @list.List[FutureGoals]) -> Bool {
  stack.iter().any(fgl => fgl.revmap.contains(e))
}

///|
fn pr_evar(e : Int32) -> @lib.Pp {
  @lib.str("?X" + e.to_string())
}

///|
fn pr_evar_list(l : Array[Int32]) -> @lib.Pp {
  let mut pp = @lib.mt()
  for i, e in l {
    if i > 0 {
      pp = pp + @lib.spc()
    }
    pp = pp + pr_evar(e)
  }
  pp
}

///|
fn future_goals_pr_stack(stack : @list.List[FutureGoals]) -> @lib.Pp {
  if stack.is_empty() {
    @lib.str("(empty stack)")
  } else {
    let mut pp = @lib.mt()
    for i, fgl in stack.to_array() {
      if i > 0 {
        pp = pp + @lib.str("||")
      }
      pp = pp + pr_evar_list(fgl.comb())
    }
    pp
  }
}

// Evar maps -----------------------------------------------------------------

///|
/// Evd.evar_map: the unification state. A persistent record; all operations
/// return a new evar map.
struct EvarMap {
  // Existential variables
  defn_evars : @sorted_map.SortedMap[Int32, EvarInfo]
  undf_evars : @sorted_map.SortedMap[Int32, EvarInfo]
  evar_names : EvarNames
  /// The subset of undefined evars with a non-empty candidate list.
  candidate_evars : @sorted_set.SortedSet[Int32]
  // Universes
  universes : UState
  // Conversion problems
  conv_pbs : @list.List[EvarConstraint]
  last_mods : @sorted_set.SortedSet[Int32]
  evar_flags : EvarFlags
  // Interactive proofs
  effects : SideEffects
  /// list of newly created evars, to be eventually turned into goals if not
  /// solved.
  future_goals : @list.List[FutureGoals]
  given_up : @sorted_set.SortedSet[Int32]
  shelf : @list.List[@list.List[Int32]]
  extras : Store
}

///|
/// Evd.find: recover the data associated to an evar ([NotFound] if absent).
pub fn EvarMap::find(
  self : EvarMap,
  e : Int32,
) -> EvarInfo raise @library.NotFound {
  match self.find_opt(e) {
    Some(i) => i
    None => raise @library.NotFound
  }
}

///|
/// Evd.find, returning [None] where OCaml raises [Not_found].
pub fn EvarMap::find_opt(self : EvarMap, e : Int32) -> EvarInfo? {
  match self.undf_evars.get(e) {
    Some(i) => Some(i)
    None => self.defn_evars.get(e)
  }
}

///|
fn thin_val(
  l : @list.List[(String, @kernel.Constr)],
) -> Array[(String, @kernel.Constr)] {
  let out : Array[(String, @kernel.Constr)] = []
  for p in l {
    let (id, c) = p
    if is_var_id(id, c) {
      continue
    }
    out.push((id, c))
  }
  out
}

///|
fn find_var(
  id : String,
  subst : Array[(String, @kernel.Constr)],
) -> @kernel.Constr? {
  for p in subst {
    if p.0 == id {
      return Some(p.1)
    }
  }
  None
}

///|
/// Evd.replace_vars (MiniEConstr.replace_vars): substitute variables,
/// including in the (filtered) instances of evars.
pub fn replace_vars_evd(
  sigma : EvarMap,
  var_alist : @list.List[(String, @kernel.Constr)],
  x : @kernel.Constr,
) -> @kernel.Constr {
  let var_alist = thin_val(var_alist)
  if var_alist.length() == 0 {
    return x
  }
  fn substrec(n : Int32, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Var(id) =>
        match find_var(id, var_alist) {
          Some(v) => @kernel.lift(n, v)
          None => c
        }
      Evar(evk, args) => {
        let evi = sigma.find(evk) catch {
          _ => abort("unknown evar in a term (ill-scoped term)")
        }
        fn substrec_instance(
          n : Int32,
          ctx : @list.List[@kernel.NamedDecl],
          args : @clib.SList[@kernel.Constr],
        ) -> @clib.SList[@kernel.Constr] {
          match (ctx, args.view()) {
            (Empty, None) => @clib.SList::empty()
            (More(decl, tail=ctx), Some((c, args))) => {
              let c2 = match c {
                None =>
                  find_var(decl.id(), var_alist).map(v => @kernel.lift(n, v))
                Some(c) => {
                  let c2 = substrec(n, c)
                  if is_var_id(decl.id(), c2) {
                    None
                  } else {
                    Some(c2)
                  }
                }
              }
              @clib.SList::cons_opt(c2, substrec_instance(n, ctx, args))
            }
            _ => instance_mismatch()
          }
        }

        let args2 = substrec_instance(n, evar_filtered_context(evi), args)
        if physical_equal(args2, args) {
          c
        } else {
          Evar(evk, args2)
        }
      }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.map_app_spine(c, c => substrec(n, c))
      _ => @kernel.map_with_binders(k => k + 1, substrec, n, c)
    }
  }

  substrec(0, x)
}

///|
/// Evd.instantiate_evar_array
pub fn instantiate_evar_array(
  sigma : EvarMap,
  info : EvarInfo,
  c : @kernel.Constr,
  args : @clib.SList[@kernel.Constr],
) -> @kernel.Constr {
  let inst = make_evar_instance_array(info, args)
  match inst {
    Empty => c
    _ => replace_vars_evd(sigma, inst, c)
  }
}

///|
/// Evd.expand_existential: returns the full evar instance with implicit
/// default variables turned into explicit [Var] nodes.
pub fn expand_existential(
  sigma : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> Array[@kernel.Constr] {
  let (evk, args) = ev
  let evi = sigma.find(evk) catch {
    _ => abort("unknown evar in a term (ill-scoped term)")
  }
  let out : Array[@kernel.Constr] = []
  let mut ctx = evar_filtered_context(evi)
  let mut args = args
  while true {
    match (ctx, args.view()) {
      (Empty, None) => break
      (More(decl, tail=rest), Some((c, args2))) => {
        out.push(
          match c {
            Some(c) => c
            None => Var(decl.id())
          },
        )
        ctx = rest
        args = args2
      }
      _ => instance_mismatch()
    }
  }
  out
}

///|
/// Evd.expand_existential0
pub fn expand_existential0(
  sigma : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> Array[@kernel.Constr] {
  expand_existential(sigma, ev)
}

///|
/// Evd.add_name
pub fn EvarMap::add_name(
  self : EvarMap,
  evk : Int32,
  basename : String,
  parent? : Int32,
) -> EvarMap {
  { ..self, evar_names: self.evar_names.add(basename, evk, parent?), }
}

///|
/// Evd.transfer_name
pub fn EvarMap::transfer_name(
  self : EvarMap,
  evk : Int32,
  evk2 : Int32,
) -> EvarMap {
  { ..self, evar_names: self.evar_names.transfer_name(evk, evk2), }
}

///|
fn EvarMap::add_with_name(
  self : EvarMap,
  name? : (String, Bool),
  parent? : Int32,
  typeclass_candidate~ : Bool,
  rrpat~ : Bool,
  e : Int32,
  i : EvarInfo,
) -> EvarMap {
  let d = self
  match i.evar_body {
    EvarEmpty => {
      let evar_names = match name {
        Some((basename, fresh)) =>
          // If fresh (i.e. coming from ?[?ident] syntax), we first check for
          // conflicts.
          if fresh {
            d.evar_names.add_fresh(basename, e, parent?)
          } else {
            d.evar_names.add(basename, e, parent?)
          }
        None => d.evar_names
      }
      let evar_flags = if typeclass_candidate {
        {
          ..d.evar_flags,
          typeclass_evars: d.evar_flags.typeclass_evars.insert(e),
        }
      } else {
        d.evar_flags
      }
      let evar_flags = if rrpat {
        {
          ..evar_flags,
          rewrite_rule_evars: evar_flags.rewrite_rule_evars.insert(e),
        }
      } else {
        evar_flags
      }
      let evar_flags = match i.evar_source {
        (_, ImpossibleCase) =>
          {
            ..evar_flags,
            impossible_case_evars: evar_flags.impossible_case_evars.insert(e),
          }
        _ => evar_flags
      }
      let candidate_evars = match i.evar_candidates {
        None => d.candidate_evars.remove(e)
        Some(_) => d.candidate_evars.insert(e)
      }
      {
        ..d,
        undf_evars: d.undf_evars.insert(e, i),
        evar_names,
        evar_flags,
        candidate_evars,
      }
    }
    EvarDefined(_) => {
      let evar_names = d.evar_names.remove(e)
      { ..d, defn_evars: d.defn_evars.insert(e, i), evar_names, }
    }
  }
}

///|
/// Evd.add: [add(sigma, ev, info)] adds [ev] with evar info [info] in
/// sigma. Precondition: ev must not preexist in [sigma]. Low-level function
/// mainly used to update the evar_info associated to an evar, so we prevent
/// registering its typeclass status.
pub fn EvarMap::add(self : EvarMap, e : Int32, i : EvarInfo) -> EvarMap {
  self.add_with_name(typeclass_candidate=false, rrpat=false, e, i)
}

///|
/// Evd.get_typeclass_evars: the set of undefined typeclass evars.
pub fn EvarMap::get_typeclass_evars(
  self : EvarMap,
) -> @sorted_set.SortedSet[Int32] {
  self.evar_flags.typeclass_evars
}

///|
/// Evd.set_typeclass_evars: mark the given set of evars as available for
/// resolution (the previous marked set is replaced, not added to).
pub fn EvarMap::set_typeclass_evars(
  self : EvarMap,
  tcs : @sorted_set.SortedSet[Int32],
) -> EvarMap {
  let tcs = tcs.filter(evk => self.undf_evars.contains(evk))
  { ..self, evar_flags: { ..self.evar_flags, typeclass_evars: tcs, }, }
}

///|
/// Evd.is_typeclass_evar
pub fn EvarMap::is_typeclass_evar(self : EvarMap, evk : Int32) -> Bool {
  self.evar_flags.typeclass_evars.contains(evk)
}

///|
/// Evd.get_obligation_evars
pub fn EvarMap::get_obligation_evars(
  self : EvarMap,
) -> @sorted_set.SortedSet[Int32] {
  self.evar_flags.obligation_evars
}

///|
/// Evd.set_obligation_evar: declare an evar as an obligation.
pub fn EvarMap::set_obligation_evar(self : EvarMap, evk : Int32) -> EvarMap {
  {
    ..self,
    evar_flags: {
      ..self.evar_flags,
      obligation_evars: self.evar_flags.obligation_evars.insert(evk),
    },
  }
}

///|
/// Evd.is_obligation_evar
pub fn EvarMap::is_obligation_evar(self : EvarMap, evk : Int32) -> Bool {
  self.evar_flags.obligation_evars.contains(evk)
}

///|
/// Evd.get_impossible_case_evars
pub fn EvarMap::get_impossible_case_evars(
  self : EvarMap,
) -> @sorted_set.SortedSet[Int32] {
  self.evar_flags.impossible_case_evars
}

///|
/// Evd.is_rewrite_rule_evar
pub fn EvarMap::is_rewrite_rule_evar(self : EvarMap, evk : Int32) -> Bool {
  self.evar_flags.rewrite_rule_evars.contains(evk)
}

///|
/// Inheritance of flags: for evar-evar and restriction cases
fn inherit_evar_flags(
  evar_flags : EvarFlags,
  evk : Int32,
  evk2 : Int32,
) -> EvarFlags {
  if evar_flags.rewrite_rule_evars.contains(evk) {
    abort("Anomaly: Tried to define or restrict a rewrite rule evar.")
  }
  let move_flag = (s : @sorted_set.SortedSet[Int32]) => {
    if s.contains(evk) {
      s.remove(evk).insert(evk2)
    } else {
      s
    }
  }
  {
    obligation_evars: move_flag(evar_flags.obligation_evars),
    aliased_evars: evar_flags.aliased_evars.insert(evk, evk2),
    typeclass_evars: move_flag(evar_flags.typeclass_evars),
    impossible_case_evars: move_flag(evar_flags.impossible_case_evars),
    rewrite_rule_evars: evar_flags.rewrite_rule_evars,
  }
}

///|
/// Removal: in all other cases of definition
fn remove_evar_flags(evk : Int32, evar_flags : EvarFlags) -> EvarFlags {
  if evar_flags.rewrite_rule_evars.contains(evk) {
    abort("Anomaly: Tried to define or restrict a rewrite rule evar.")
  }
  {
    typeclass_evars: evar_flags.typeclass_evars.remove(evk),
    obligation_evars: evar_flags.obligation_evars.remove(evk),
    impossible_case_evars: evar_flags.impossible_case_evars.remove(evk),
    // Aliasing information is kept.
    aliased_evars: evar_flags.aliased_evars,
    // Cannot be a rewrite rule evar
    rewrite_rule_evars: evar_flags.rewrite_rule_evars,
  }
}

///|
/// Generator of existential names (summary "evar counter").
let evar_ctr_and_tag : (Ref[Int32], @clib.DynTag[Int32]) = @library.Summary::ref_tag(
  name="evar counter",
  0,
)

///|
/// Evd.evar_counter_summary_tag
pub let evar_counter_summary_tag : @clib.DynTag[Int32] = evar_ctr_and_tag.1

///|
fn new_untyped_evar() -> Int32 {
  let r = evar_ctr_and_tag.0
  r.val = r.val + 1
  r.val
}

///|
let default_source : (@lib.Loc?, EvarKind) = (None, InternalHole)

///|
/// Evd.remove: remove an evar from an evar map. Use with caution.
pub fn EvarMap::remove(self : EvarMap, e : Int32) -> EvarMap {
  {
    ..self,
    undf_evars: self.undf_evars.remove(e),
    defn_evars: self.defn_evars.remove(e),
    future_goals: future_goals_remove(e, self.future_goals),
    evar_flags: remove_evar_flags(e, self.evar_flags),
    candidate_evars: self.candidate_evars.remove(e),
  }
}

///|
/// Evd.find_defined
pub fn EvarMap::find_defined(self : EvarMap, e : Int32) -> EvarInfo? {
  self.defn_evars.get(e)
}

///|
/// Evd.find_undefined: same as [find] but restricted to undefined evars
/// ([NotFound] if absent).
pub fn EvarMap::find_undefined(
  self : EvarMap,
  e : Int32,
) -> EvarInfo raise @library.NotFound {
  match self.undf_evars.get(e) {
    Some(i) => i
    None => raise @library.NotFound
  }
}

///|
/// Evd.find_undefined, returning [None] where OCaml raises [Not_found].
pub fn EvarMap::find_undefined_opt(self : EvarMap, e : Int32) -> EvarInfo? {
  self.undf_evars.get(e)
}

///|
/// Evd.mem: whether an evar is present in an evarmap.
pub fn EvarMap::mem(self : EvarMap, e : Int32) -> Bool {
  self.undf_evars.contains(e) || self.defn_evars.contains(e)
}

///|
/// Evd.undefined_map: access the undefined evar mapping directly.
pub fn EvarMap::undefined_map(
  self : EvarMap,
) -> @sorted_map.SortedMap[Int32, EvarInfo] {
  self.undf_evars
}

///|
/// Evd.defined_map: access the defined evar mapping directly.
pub fn EvarMap::defined_map(
  self : EvarMap,
) -> @sorted_map.SortedMap[Int32, EvarInfo] {
  self.defn_evars
}

///|
/// Evd.drop_all_defined
pub fn EvarMap::drop_all_defined(self : EvarMap) -> EvarMap {
  { ..self, defn_evars: @sorted_map.SortedMap::empty(), }
}

///|
/// Evd.fold: apply a function to all evars and their associated info in an
/// evarmap (undefined first, then defined).
pub fn[A] EvarMap::fold(
  self : EvarMap,
  f : (Int32, EvarInfo, A) -> A raise?,
  a : A,
) -> A raise? {
  let mut acc = a
  for k, v in self.undf_evars {
    acc = f(k, v, acc)
  }
  for k, v in self.defn_evars {
    acc = f(k, v, acc)
  }
  acc
}

///|
/// Evd.fold_undefined
pub fn[A] EvarMap::fold_undefined(
  self : EvarMap,
  f : (Int32, EvarInfo, A) -> A raise?,
  a : A,
) -> A raise? {
  let mut acc = a
  for k, v in self.undf_evars {
    acc = f(k, v, acc)
  }
  acc
}

///|
/// Evd.raw_map: apply the given function to all evars in the map. The
/// function must preserve the kind of [evar_body].
pub fn EvarMap::raw_map(
  self : EvarMap,
  f : (Int32, EvarInfo) -> EvarInfo raise?,
) -> EvarMap raise? {
  {
    ..self,
    defn_evars: self.defn_evars.map(f),
    undf_evars: self.undf_evars.map(f),
  }
}

///|
/// Evd.raw_map_undefined
pub fn EvarMap::raw_map_undefined(
  self : EvarMap,
  f : (Int32, EvarInfo) -> EvarInfo raise?,
) -> EvarMap raise? {
  { ..self, undf_evars: self.undf_evars.map(f), }
}

///|
/// Evd.is_evar: alias for [mem].
pub fn EvarMap::is_evar(self : EvarMap, e : Int32) -> Bool {
  self.mem(e)
}

///|
/// Evd.is_defined: whether an evar is defined in an evarmap.
pub fn EvarMap::is_defined(self : EvarMap, e : Int32) -> Bool {
  self.defn_evars.contains(e)
}

///|
/// Evd.is_undefined: whether an evar is not defined in an evarmap.
pub fn EvarMap::is_undefined(self : EvarMap, e : Int32) -> Bool {
  self.undf_evars.contains(e)
}

///|
/// Evd.existential_opt_value: same as [existential_value] but returns an
/// option instead of raising an exception.
pub fn EvarMap::existential_opt_value(
  self : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> @kernel.Constr? {
  let (n, args) = ev
  match self.defn_evars.get(n) {
    None => None
    Some(info) =>
      match info.evar_body {
        EvarDefined(c) => Some(instantiate_evar_array(self, info, c, args))
        EvarEmpty => abort("existential_opt_value")
      }
  }
}

///|
/// Evd.existential_value: raises [NotInstantiatedEvar] if [ev] has no body.
pub fn EvarMap::existential_value(
  self : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> @kernel.Constr raise NotInstantiatedEvar {
  match self.existential_opt_value(ev) {
    None => raise NotInstantiatedEvar
    Some(v) => v
  }
}

///|
/// Evd.existential_opt_value0
pub fn EvarMap::existential_opt_value0(
  self : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> @kernel.Constr? {
  self.existential_opt_value(ev)
}

///|
/// Evd.existential_expand_value0
pub fn EvarMap::existential_expand_value0(
  self : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> @kernel.EvarExpansion {
  match self.existential_opt_value(ev) {
    None => EvarUndefined(ev.0, expand_existential(self, ev))
    Some(c) => EvarDefined(c)
  }
}

///|
/// Evd.mkLEvar (MiniEConstr.mkLEvar)
pub fn mk_levar(
  sigma : EvarMap,
  evk : Int32,
  args : Array[@kernel.Constr],
) -> @kernel.Constr {
  let evi = sigma.find(evk) catch {
    _ => abort("unknown evar in a term (ill-scoped term)")
  }
  let ctx = evar_filtered_context(evi).to_array()
  if ctx.length() != args.length() {
    abort("Invalid argument: List.fold_right2")
  }
  let mut acc = @clib.SList::empty()
  for i = args.length() - 1; i >= 0; i = i - 1 {
    acc = if is_var_id(ctx[i].id(), args[i]) {
      @clib.SList::default(acc)
    } else {
      @clib.SList::cons(args[i], acc)
    }
  }
  Evar(evk, acc)
}

///|
/// Evd.is_relevance_irrelevant: whether the relevance is irrelevant modulo
/// qstate.
pub fn EvarMap::is_relevance_irrelevant(
  self : EvarMap,
  r : @kernel.Relevance,
) -> Bool {
  self.universes.nf_relevance(r) is Irrelevant
}

///|
/// Evd.get_senv_side_effects
pub fn get_senv_side_effects(
  eff : SideEffects,
) -> @kernel.SafeEnvironment raise {
  match eff.seff_safeenv {
    Some(senv) => senv
    None => {
      let (_, senv) = @kernel.export_private_constants(
        eff.seff_private,
        @library.Global::safe_env(),
      )
      senv
    }
  }
}

///|
/// Evd.evar_handler. The OCaml [abstr_const] drops the opaque proof and the
/// VM code of the constant body; the kernel port has no VM code in
/// declarations (it is compiled on demand) and the opaque proof is kept as
/// is.
pub fn EvarMap::evar_handler(self : EvarMap) -> @kernel.EvarHandler {
  let sigma = self
  {
    evar_expand: (evk, args) => sigma.existential_expand_value0((evk, args)),
    evar_irrelevant: (evk, _) => {
      match sigma.find_opt(evk) {
        Some(evi) => sigma.is_relevance_irrelevant(evi.evar_relevance)
        None => false // Should be an anomaly
      }
    },
    evar_repack: (evk, args) => mk_levar(sigma, evk, args),
    qvar_irrelevant: q => sigma.is_relevance_irrelevant(RelevanceVar(q)),
    qual_equal: (q1, q2) => sigma.universes.check_eq_quality(q1, q2),
    abstr_const: cst => {
      // XXX: be more efficient
      let senv = get_senv_side_effects(sigma.effects) catch {
        _ => abort("evar_handler: cannot export side effects")
      }
      let env = @kernel.env_of_safe_env(senv)
      env.lookup_constant(cst)
    },
  }
}

///|
/// Evd.existential_type_opt
pub fn EvarMap::existential_type_opt(
  self : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> @kernel.Constr? {
  let (n, args) = ev
  match self.undf_evars.get(n) {
    None => None
    Some(info) =>
      Some(instantiate_evar_array(self, info, evar_concl(info), args))
  }
}

///|
/// Evd.existential_type
pub fn EvarMap::existential_type(
  self : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> @kernel.Constr {
  match self.existential_type_opt(ev) {
    Some(t) => t
    None => abort("Anomaly: Evar ?X\{ev.0} was not declared.")
  }
}

///|
/// Evd.add_univ_constraints: add universe constraints in an evar map.
pub fn EvarMap::add_univ_constraints(
  self : EvarMap,
  c : @kernel.UnivConstraints,
) -> EvarMap raise {
  { ..self, universes: self.universes.add_univ_constraints(c), }
}

///|
/// Evd.add_poly_constraints
pub fn EvarMap::add_poly_constraints(
  self : EvarMap,
  src? : ConstraintSource,
  c : @kernel.PConstraints,
) -> EvarMap raise {
  { ..self, universes: self.universes.add_poly_constraints(src?, c), }
}

///|
/// Evd.add_constraints: add the given universe unification constraints to
/// the evar map. Raises [UniversesDiffer] in case a first-order unification
/// fails, and [UniverseInconsistency].
pub fn EvarMap::add_constraints(
  self : EvarMap,
  c : UnivProblemSet,
) -> EvarMap raise {
  { ..self, universes: self.universes.add_constraints(c), }
}

///|
/// Evd.is_empty: evar_map are considered empty disregarding histories.
pub fn EvarMap::is_empty(self : EvarMap) -> Bool {
  self.defn_evars.is_empty() &&
  self.undf_evars.is_empty() &&
  self.conv_pbs.is_empty()
}

///|
/// Evd.cmap: map the function on all terms in the evar map.
pub fn EvarMap::cmap(
  self : EvarMap,
  f : (@kernel.Constr) -> @kernel.Constr raise?,
) -> EvarMap raise? {
  {
    ..self,
    defn_evars: self.defn_evars.map((_, evi) => map_evar_info(f, evi)),
    undf_evars: self.undf_evars.map((_, evi) => map_evar_info(f, evi)),
  }
}

///|
/// Evd.create_evar_defs (deprecated upstream).
pub fn EvarMap::create_evar_defs(self : EvarMap) -> EvarMap {
  {
    ..self,
    conv_pbs: @list.List([]),
    last_mods: @sorted_set.SortedSet::empty(),
  }
}

///|
/// Evd.empty_side_effects
pub let empty_side_effects : SideEffects = {
  seff_safeenv: None,
  seff_labels: @sorted_set.SortedSet::empty(),
  seff_private: @kernel.empty_private_constants(),
  seff_univs: @sorted_map.SortedMap::empty(),
}

///|
/// Evd.empty: the empty evar map.
pub let evd_empty : EvarMap = {
  defn_evars: @sorted_map.SortedMap::empty(),
  undf_evars: @sorted_map.SortedMap::empty(),
  universes: ustate_empty,
  conv_pbs: @list.List([]),
  last_mods: @sorted_set.SortedSet::empty(),
  evar_flags: empty_evar_flags,
  candidate_evars: @sorted_set.SortedSet::empty(),
  effects: empty_side_effects,
  evar_names: evar_names_empty, // id<->key for undefined evars
  future_goals: @list.List([future_goals_empty]),
  given_up: @sorted_set.SortedSet::empty(),
  shelf: @list.List([@list.List([])]),
  extras: store_empty,
}

///|
/// Evd.empty
pub fn EvarMap::empty() -> EvarMap {
  evd_empty
}

///|
/// Evd.from_env: the empty evar map with given universe context, taking its
/// initial universes from env.
pub fn EvarMap::from_env(e : @kernel.Env) -> EvarMap {
  { ..evd_empty, universes: UState::from_env(e), }
}

///|
/// Evd.from_ustate: the empty evar map with given universe unification
/// state.
pub fn EvarMap::from_ustate(uctx : UState) -> EvarMap {
  { ..evd_empty, universes: uctx, }
}

///|
/// Evd.from_ctx (deprecated upstream).
pub fn EvarMap::from_ctx(uctx : UState) -> EvarMap {
  EvarMap::from_ustate(uctx)
}

///|
/// Evd.from_auctx
pub fn EvarMap::from_auctx(
  of_template~ : Bool = false,
  e : @kernel.Env,
  names : @kernel.AbstractContext,
) -> EvarMap raise {
  { ..evd_empty, universes: UState::from_auctx(of_template~, e, names), }
}

///|
/// Evd.has_undefined
pub fn EvarMap::has_undefined(self : EvarMap) -> Bool {
  !self.undf_evars.is_empty()
}

///|
/// Evd.has_given_up
pub fn EvarMap::has_given_up(self : EvarMap) -> Bool {
  !self.given_up.is_empty()
}

///|
/// Evd.has_shelved
pub fn EvarMap::has_shelved(self : EvarMap) -> Bool {
  !self.shelf.iter().all(l => l.is_empty())
}

///|
/// Evd.merge_ustate: dangerous API, see [UState::merge].
pub fn EvarMap::merge_ustate(self : EvarMap, uctx2 : UState) -> EvarMap raise {
  { ..self, universes: self.universes.merge(uctx2), }
}

///|
/// Evd.set_ustate: with [ignore_namespace=true], the namespace of the fresh
/// universes of the new state is ignored.
pub fn EvarMap::set_ustate(
  self : EvarMap,
  ignore_namespace~ : Bool = false,
  uctx2 : UState,
) -> EvarMap {
  let uctx2 = if ignore_namespace {
    uctx2.set_supply_namespace(self.universes.supply_namespace())
  } else {
    uctx2
  }
  { ..self, universes: uctx2, }
}

///|
/// Evd.set_supply_namespace
pub fn EvarMap::set_supply_namespace(self : EvarMap, ns : String) -> EvarMap {
  { ..self, universes: self.universes.set_supply_namespace(ns), }
}

///|
/// Evd.add_conv_pb
pub fn EvarMap::add_conv_pb(
  self : EvarMap,
  tail~ : Bool = false,
  pb : EvarConstraint,
) -> EvarMap {
  if tail {
    { ..self, conv_pbs: self.conv_pbs.concat(@list.List([pb])), }
  } else {
    { ..self, conv_pbs: self.conv_pbs.prepend(pb), }
  }
}

///|
/// Evd.conv_pbs
pub fn EvarMap::conv_pbs(self : EvarMap) -> @list.List[EvarConstraint] {
  self.conv_pbs
}

///|
/// Evd.evar_ident
pub fn EvarMap::evar_ident(self : EvarMap, evk : Int32) -> @library.FullPath? {
  self.evar_names.name_of(evk)
}

///|
/// Evd.evar_has_name
pub fn EvarMap::evar_has_name(self : EvarMap, evk : Int32) -> Bool {
  self.evar_names.has_name(evk)
}

///|
/// Evd.evar_has_unambiguous_name
pub fn EvarMap::evar_has_unambiguous_name(self : EvarMap, evk : Int32) -> Bool {
  self.evar_names.has_unambiguous_name(evk)
}

///|
/// Evd.evar_key: [None] where OCaml raises [Not_found].
pub fn EvarMap::evar_key(
  self : EvarMap,
  name : @library.Qualid,
) -> Int32? raise @lib.UserError {
  self.evar_names.resolve(name)
}

///|
/// Evd.get_aliased_evars
pub fn EvarMap::get_aliased_evars(
  self : EvarMap,
) -> @sorted_map.SortedMap[Int32, Int32] {
  self.evar_flags.aliased_evars
}

///|
/// Evd.max_undefined_with_candidates
pub fn EvarMap::max_undefined_with_candidates(self : EvarMap) -> Int32? {
  self.candidate_evars.max_option()
}

///|
/// Evd.is_aliased_evar
pub fn EvarMap::is_aliased_evar(self : EvarMap, evk : Int32) -> Int32? {
  self.evar_flags.aliased_evars.get(evk)
}

///|
/// Evd.downcast: change the type of an undefined evar to a new type assumed
/// to be a subtype of its current type.
pub fn EvarMap::downcast_(
  self : EvarMap,
  evk : Int32,
  ccl : @kernel.Constr,
) -> EvarMap raise @library.NotFound {
  if self.is_rewrite_rule_evar(evk) {
    abort("Anomaly: Tried to define or restrict a rewrite rule evar.")
  }
  let evar_info = self.find_undefined(evk)
  {
    ..self,
    undf_evars: self.undf_evars.insert(evk, { ..evar_info, evar_concl: ccl, }),
  }
}

///|
fn mem_head_evar(
  c : @kernel.Constr,
  evars : @sorted_set.SortedSet[Int32],
) -> Bool {
  // Note: evar-sensitive code
  match c {
    Evar(evk, _) => evars.contains(evk)
    Case(_, _, _, _, _, c, _) => mem_head_evar(c, evars)
    App(c, _) => mem_head_evar(c, evars)
    Cast(c, _, _) => mem_head_evar(c, evars)
    Proj(_, _, c) => mem_head_evar(c, evars)
    _ => false
  }
}

///|
fn has_evar(evars : @sorted_set.SortedSet[Int32]?, pb : EvarConstraint) -> Bool {
  match evars {
    None => true
    Some(evars) => mem_head_evar(pb.2, evars) || mem_head_evar(pb.3, evars)
  }
}

///|
/// Evd.extract_conv_pbs: extracts conversion problems that satisfy predicate
/// [p]. Note: conv_pbs not satisying p are stored back in reverse order.
pub fn EvarMap::extract_conv_pbs(
  self : EvarMap,
  p : (EvarConstraint) -> Bool raise?,
) -> (EvarMap, @list.List[EvarConstraint]) raise? {
  let mut pbs = @list.List([])
  let mut pbs1 = @list.List([])
  for pb in self.conv_pbs {
    if p(pb) {
      pbs = pbs.prepend(pb)
    } else {
      pbs1 = pbs1.prepend(pb)
    }
  }
  ({ ..self, conv_pbs: pbs1, last_mods: @sorted_set.SortedSet::empty(), }, pbs)
}

///|
/// Evd.extract_changed_conv_pbs
pub fn EvarMap::extract_changed_conv_pbs(
  self : EvarMap,
) -> (EvarMap, @list.List[EvarConstraint]) {
  let lm = self.last_mods
  self.extract_conv_pbs(pb => has_evar(Some(lm), pb))
}

///|
/// Evd.extract_changed_conv_pbs_from
pub fn EvarMap::extract_changed_conv_pbs_from(
  self : EvarMap,
  evars : @sorted_set.SortedSet[Int32]?,
) -> (EvarMap, @list.List[EvarConstraint]) {
  self.extract_conv_pbs(pb => has_evar(evars, pb))
}

///|
/// Evd.extract_all_conv_pbs
pub fn EvarMap::extract_all_conv_pbs(
  self : EvarMap,
) -> (EvarMap, @list.List[EvarConstraint]) {
  self.extract_conv_pbs(_ => true)
}

///|
/// Evd.loc_of_conv_pb
pub fn EvarMap::loc_of_conv_pb(
  self : EvarMap,
  pb : EvarConstraint,
) -> @lib.Loc? raise @library.NotFound {
  match @kernel.decompose_app(pb.2).0 {
    Evar(evk1, _) => self.find(evk1).evar_source.0
    _ =>
      match @kernel.decompose_app(pb.3).0 {
        Evar(evk2, _) => self.find(evk2).evar_source.0
        _ => None
      }
  }
}

// Sort variables ------------------------------------------------------------

///|
/// Evd.ustate
pub fn EvarMap::ustate(self : EvarMap) -> UState {
  self.universes
}

///|
/// Evd.elim_graph
pub fn EvarMap::elim_graph(self : EvarMap) -> @kernel.QGraph {
  self.universes.elim_graph()
}

///|
/// Evd.universe_context_set
pub fn EvarMap::universe_context_set(self : EvarMap) -> @kernel.ContextSet {
  self.universes.universe_context_set()
}

///|
/// Evd.sort_context_set
pub fn EvarMap::sort_context_set(self : EvarMap) -> SortContextSet {
  self.universes.sort_context_set()
}

///|
/// Evd.to_universe_context: extracts the local universes and constraints of
/// [evm] and orders the universes.
pub fn EvarMap::to_universe_context(self : EvarMap) -> @kernel.UContext {
  self.universes.context()
}

///|
/// Evd.quality_printer
pub fn EvarMap::quality_printer(self : EvarMap) -> QualityPrinter {
  self.universes.quality_printer()
}

///|
/// Evd.sort_printer
pub fn EvarMap::sort_printer(self : EvarMap) -> SortPrinter {
  self.universes.sort_printer()
}

///|
/// Evd.univ_entry
pub fn EvarMap::univ_entry(
  self : EvarMap,
  poly~ : PolyFlags,
) -> NamedUniversesEntry {
  self.universes.univ_entry(poly~)
}

///|
/// Evd.check_univ_decl
pub fn EvarMap::check_univ_decl(
  self : EvarMap,
  poly~ : PolyFlags,
  decl : UniverseDecl,
) -> NamedUniversesEntry raise {
  self.universes.check_univ_decl(poly~, decl)
}

///|
/// Evd.check_univ_decl_early: an early check of compatibility of the
/// universe declaration before starting to build a declaration
/// interactively.
pub fn EvarMap::check_univ_decl_early(
  self : EvarMap,
  poly~ : PolyFlags,
  with_obls~ : Bool,
  udecl : UniverseDecl,
  terms : Array[@kernel.Constr],
) -> Unit raise {
  if with_obls &&
    !poly.univ_poly() &&
    (
      !udecl.univdecl_extensible_instance ||
      !udecl.univdecl_extensible_constraints
    ) {
    @lib.user_err(
      @lib.str(
        "Non extensible universe declaration not supported with monomorphic Program definitions.",
      ),
    )
  }
  let mut vars = @sorted_set.SortedSet::empty()
  for b in terms {
    vars = vars.union(@kernel.sort_and_universes_of_constr(b).1)
  }
  let uctx = self.universes
  let uctx = uctx.collapse_sort_variables(
    only_above_prop=!poly.collapse_sort_variables(),
  )
  let uctx = uctx.restrict(vars)
  ignore(uctx.check_univ_decl(poly~, udecl))
}

///|
/// Evd.restrict_ustate
pub fn EvarMap::restrict_ustate(
  self : EvarMap,
  vars : @sorted_set.SortedSet[@kernel.Level],
) -> EvarMap raise {
  { ..self, universes: self.universes.restrict(vars), }
}

///|
/// Evd.universe_subst
pub fn EvarMap::universe_subst(self : EvarMap) -> UnivFlex {
  self.universes.subst()
}

///|
/// Evd.merge_universe_context_set
pub fn EvarMap::merge_universe_context_set(
  self : EvarMap,
  loc? : @lib.Loc,
  sideff~ : Bool = false,
  rigid : Rigid,
  uctx2 : @kernel.ContextSet,
) -> EvarMap raise {
  {
    ..self,
    universes: self.universes.merge_universe_context_set(
      loc?,
      sideff~,
      rigid,
      uctx2,
    ),
  }
}

///|
/// Evd.merge_sort_context_set
pub fn EvarMap::merge_sort_context_set(
  self : EvarMap,
  loc? : @lib.Loc,
  sort_rigid~ : Bool = false,
  sideff~ : Bool = false,
  src? : ConstraintSource,
  rigid : Rigid,
  ctx2 : SortContextSet,
) -> EvarMap raise {
  {
    ..self,
    universes: self.universes.merge_sort_context_set(
      loc?,
      sort_rigid~,
      sideff~,
      rigid,
      src?,
      ctx2,
    ),
  }
}

///|
/// Evd.with_sort_context_set
pub fn[A] EvarMap::with_sort_context_set(
  self : EvarMap,
  loc? : @lib.Loc,
  sort_rigid~ : Bool = false,
  src? : ConstraintSource,
  rigid : Rigid,
  actx : (A, SortContextSet),
) -> (EvarMap, A) raise {
  (self.merge_sort_context_set(loc?, sort_rigid~, src?, rigid, actx.1), actx.0)
}

///|
/// Evd.new_univ_level_variable
pub fn EvarMap::new_univ_level_variable(
  self : EvarMap,
  loc? : @lib.Loc,
  name? : String,
  rigid : Rigid,
) -> (EvarMap, @kernel.Level) raise {
  let (uctx2, u) = self.universes.new_univ_level_variable(loc?, rigid, name)
  ({ ..self, universes: uctx2, }, u)
}

///|
/// Evd.new_univ_variable
pub fn EvarMap::new_univ_variable(
  self : EvarMap,
  loc? : @lib.Loc,
  name? : String,
  rigid : Rigid,
) -> (EvarMap, @kernel.Universe) raise {
  let (evd, u) = self.new_univ_level_variable(loc?, name?, rigid)
  (evd, @kernel.Universe::make(u))
}

///|
/// Evd.new_quality_variable
pub fn EvarMap::new_quality_variable(
  self : EvarMap,
  loc? : @lib.Loc,
  name? : String,
) -> (EvarMap, @kernel.QVar) raise {
  let (uctx, q) = self.universes.new_quality_variable(loc?, name?)
  ({ ..self, universes: uctx, }, q)
}

///|
/// Evd.new_sort_info
pub fn EvarMap::new_sort_info(
  self : EvarMap,
  loc? : @lib.Loc,
  sort_rigid~ : Bool = false,
  name? : String,
  rigid : Rigid,
) -> (EvarMap, @kernel.QVar, @kernel.Universe) raise {
  let (sigma, u) = self.new_univ_variable(loc?, rigid)
  let (uctx, q) = sigma.universes.new_quality_variable(sort_rigid~, name?)
  ({ ..sigma, universes: uctx, }, q, u)
}

///|
/// Evd.new_sort_variable
pub fn EvarMap::new_sort_variable(
  self : EvarMap,
  loc? : @lib.Loc,
  sort_rigid~ : Bool = false,
  name? : String,
  rigid : Rigid,
) -> (EvarMap, @kernel.Sort) raise {
  let (sigma, q, u) = self.new_sort_info(loc?, sort_rigid~, name?, rigid)
  (sigma, VSort(q, u))
}

///|
/// Evd.add_forgotten_univ
pub fn EvarMap::add_forgotten_univ(
  self : EvarMap,
  u : @kernel.Level,
) -> EvarMap raise {
  { ..self, universes: self.universes.add_forgotten_univ(u), }
}

///|
/// Evd.globalize_levels: see [UState::globalize_levels].
pub fn EvarMap::globalize_levels(
  self : EvarMap,
  ls : @sorted_set.SortedSet[@kernel.Level],
) -> (EvarMap, @sorted_map.SortedMap[@kernel.Level, @kernel.Level]) raise {
  let (universes, subst) = self.universes.globalize_levels(ls)
  ({ ..self, universes, }, subst)
}

///|
/// Evd.make_nonalgebraic_variable
pub fn EvarMap::make_nonalgebraic_variable(
  self : EvarMap,
  u : @kernel.Level,
) -> EvarMap {
  { ..self, universes: self.universes.make_nonalgebraic_variable(u), }
}

///|
/// Evd.lookup_constant (MiniEConstr.lookup_constant). FIXME upstream: do
/// this more cleanly.
pub fn lookup_constant(
  env : @kernel.Env,
  sigma : EvarMap,
  c : @kernel.Constant,
) -> @kernel.ConstantBody raise {
  match env.lookup_constant_opt(c) {
    Some(cb) => cb
    None =>
      if @kernel.is_empty_private_constants(sigma.effects.seff_private) {
        abort(
          "Anomaly: Constant " +
          c.to_string() +
          " does not appear in the environment.",
        )
      } else {
        let senv = get_senv_side_effects(sigma.effects)
        @kernel.env_of_safe_env(senv).lookup_constant(c)
      }
  }
}

///|
/// Evd.with_supply: see [UState::with_supply].
pub fn[A] EvarMap::with_supply(
  self : EvarMap,
  f : (Supply) -> (Supply, A) raise?,
) -> (EvarMap, A) raise? {
  let (universes, x) = self.universes.with_supply(f)
  ({ ..self, universes, }, x)
}

///|
/// Evd.fresh_sort_in_quality
pub fn EvarMap::fresh_sort_in_quality(
  self : EvarMap,
  loc? : @lib.Loc,
  rigid~ : Rigid = univ_flexible,
  s : QualityOrSet,
) -> (EvarMap, @kernel.Sort) raise {
  let (evd, s) = self.with_supply(supply => fresh_sort_in_quality(supply, s))
  evd.with_sort_context_set(loc?, rigid, src=Internal, s)
}

///|
/// Evd.fresh_sort_context_instance: rename the variables of the context into
/// fresh ones, added to the evar map, and return the renaming.
pub fn EvarMap::fresh_sort_context_instance(
  self : EvarMap,
  loc? : @lib.Loc,
  rigid~ : Rigid = univ_flexible,
  ctx : SortContextSet,
) -> (EvarMap, @kernel.SortLevelSubst) raise {
  let (evd, s) = self.with_supply(supply => {
    fresh_sort_context_instance(supply, ctx)
  })
  evd.with_sort_context_set(loc?, rigid, src=Internal, s)
}

///|
/// Evd.fresh_abstract_instance: a fresh instance of the abstract context,
/// whose variables and constraints are added to the evar map.
pub fn EvarMap::fresh_abstract_instance(
  self : EvarMap,
  loc? : @lib.Loc,
  rigid~ : Rigid = univ_flexible,
  auctx : @kernel.AbstractContext,
) -> (EvarMap, @kernel.Instance) raise {
  let (evd, u) = self.with_supply(supply => fresh_instance(supply, auctx))
  evd.with_sort_context_set(loc?, rigid, src=Internal, u)
}

///|
/// Evd.get_abstract
pub fn get_abstract(
  env : @kernel.Env,
  sigma : EvarMap,
  gr : @kernel.GlobRef,
) -> @kernel.AbstractContext raise {
  match gr {
    VarRef(_) => @kernel.empty_abstract_context
    ConstRef(c) => {
      let cb = lookup_constant(env, sigma, c)
      @kernel.constant_polymorphic_context(cb)
    }
    IndRef({ mind, .. }) | ConstructRef({ ind: { mind, .. }, .. }) => {
      let mib = env.lookup_mind(mind)
      @kernel.inductive_polymorphic_context(mib)
    }
  }
}

///|
fn EvarMap::fresh_instance_gr(
  self : EvarMap,
  loc? : @lib.Loc,
  names? : @kernel.Instance,
  env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> (EvarMap, (@kernel.Instance, SortContextSet)) raise {
  let auctx = get_abstract(env, self, gr)
  let names = names.map(x => (gr, x))
  self.with_supply(supply => fresh_instance_from(loc?, supply, auctx, names))
}

///|
/// Evd.fresh_constant_instance
pub fn EvarMap::fresh_constant_instance(
  self : EvarMap,
  loc? : @lib.Loc,
  rigid~ : Rigid = univ_flexible,
  env : @kernel.Env,
  c : @kernel.Constant,
) -> (EvarMap, (@kernel.Constant, @kernel.Instance)) raise {
  let (evd, (u, ctx)) = self.fresh_instance_gr(env, ConstRef(c))
  evd.with_sort_context_set(loc?, rigid, src=Internal, ((c, u), ctx))
}

///|
/// Evd.fresh_inductive_instance
pub fn EvarMap::fresh_inductive_instance(
  self : EvarMap,
  loc? : @lib.Loc,
  sort_rigid~ : Bool = false,
  rigid~ : Rigid = univ_flexible,
  env : @kernel.Env,
  i : @kernel.Inductive,
) -> (EvarMap, (@kernel.Inductive, @kernel.Instance)) raise {
  let (evd, i) = self.with_supply(supply => {
    fresh_inductive_instance(supply, env, i)
  })
  evd.with_sort_context_set(loc?, sort_rigid~, rigid, src=Internal, i)
}

///|
/// Evd.fresh_constructor_instance
pub fn EvarMap::fresh_constructor_instance(
  self : EvarMap,
  loc? : @lib.Loc,
  rigid~ : Rigid = univ_flexible,
  env : @kernel.Env,
  c : @kernel.Constructor,
) -> (EvarMap, (@kernel.Constructor, @kernel.Instance)) raise {
  let (evd, c) = self.with_supply(supply => {
    fresh_constructor_instance(supply, env, c)
  })
  evd.with_sort_context_set(loc?, rigid, src=Internal, c)
}

///|
/// Evd.fresh_array_instance
pub fn EvarMap::fresh_array_instance(
  self : EvarMap,
  loc? : @lib.Loc,
  rigid~ : Rigid = univ_flexible,
  env : @kernel.Env,
) -> (EvarMap, @kernel.Instance) raise {
  let (evd, u) = self.with_supply(supply => fresh_array_instance(supply, env))
  evd.with_sort_context_set(loc?, rigid, src=Internal, u)
}

///|
/// Evd.fresh_global
pub fn EvarMap::fresh_global(
  self : EvarMap,
  loc? : @lib.Loc,
  rigid~ : Rigid = univ_flexible,
  names? : @kernel.Instance,
  env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> (EvarMap, @kernel.Constr) raise {
  let (evd, (u, ctx)) = self.fresh_instance_gr(loc?, names?, env, gr)
  evd.with_sort_context_set(
    loc?,
    rigid,
    src=Internal,
    (@kernel.mk_ref(gr, u), ctx),
  )
}

///|
/// Evd.is_flexible_level
pub fn EvarMap::is_flexible_level(self : EvarMap, l : @kernel.Level) -> Bool {
  self.universes.subst().mem(l)
}

///|
/// Evd.normalize_universe_instance
pub fn EvarMap::normalize_universe_instance(
  self : EvarMap,
  l : @kernel.Instance,
) -> @kernel.Instance {
  self.universes.nf_instance(l)
}

///|
fn EvarMap::normalize_sort(self : EvarMap, s : @kernel.Sort) -> @kernel.Sort {
  self.universes.nf_sort(s)
}

///|
/// Evd.set_eq_sort. FIXME upstream: inefficient.
pub fn EvarMap::set_eq_sort(
  self : EvarMap,
  s1 : @kernel.Sort,
  s2 : @kernel.Sort,
) -> EvarMap raise {
  let s1 = self.normalize_sort(s1)
  let s2 = self.normalize_sort(s2)
  if s1 == s2 {
    self
  } else if self.universes.elim_graph().ignores_constraints() {
    self
  } else {
    self.add_constraints(UnivProblemSet::singleton(UEq(s1, s2)))
  }
}

///|
/// Evd.set_eq_level
pub fn EvarMap::set_eq_level(
  self : EvarMap,
  u1 : @kernel.Level,
  u2 : @kernel.Level,
) -> EvarMap raise {
  self.add_univ_constraints(
    @kernel.enforce_eq_level(u1, u2, @sorted_set.SortedSet::empty()),
  )
}

///|
/// Evd.set_leq_level
pub fn EvarMap::set_leq_level(
  self : EvarMap,
  u1 : @kernel.Level,
  u2 : @kernel.Level,
) -> EvarMap raise {
  self.add_univ_constraints(
    @kernel.enforce_leq_level(u1, u2, @sorted_set.SortedSet::empty()),
  )
}

///|
/// Evd.set_eq_instances
pub fn EvarMap::set_eq_instances(
  self : EvarMap,
  flex~ : Bool = false,
  u1 : @kernel.Instance,
  u2 : @kernel.Instance,
) -> EvarMap raise {
  self.add_constraints(
    enforce_eq_instances_univs(flex, u1, u2, univ_problem_set_empty),
  )
}

///|
/// Evd.set_leq_sort
pub fn EvarMap::set_leq_sort(
  self : EvarMap,
  s1 : @kernel.Sort,
  s2 : @kernel.Sort,
) -> EvarMap raise {
  let s1 = self.normalize_sort(s1)
  let s2 = self.normalize_sort(s2)
  if s1 == s2 {
    self
  } else {
    self.add_constraints(UnivProblemSet::singleton(ULe(s1, s2)))
  }
}

///|
/// Evd.set_eq_qualities
pub fn EvarMap::set_eq_qualities(
  self : EvarMap,
  q1 : @kernel.Quality,
  q2 : @kernel.Quality,
) -> EvarMap raise {
  self.add_constraints(UnivProblemSet::singleton(QEq(q1, q2)))
}

///|
/// Evd.set_above_prop
pub fn EvarMap::set_above_prop(
  self : EvarMap,
  q : @kernel.QVar,
  above : AboveProp,
) -> EvarMap raise {
  { ..self, universes: self.universes.set_above_prop(q, above), }
}

///|
/// Evd.set_elim_to
pub fn EvarMap::set_elim_to(
  self : EvarMap,
  q1 : @kernel.Quality,
  q2 : @kernel.Quality,
) -> EvarMap raise {
  self.add_constraints(UnivProblemSet::singleton(QElimTo(q1, q2)))
}

///|
/// Evd.check_eq
pub fn EvarMap::check_eq(
  self : EvarMap,
  s : @kernel.Sort,
  s2 : @kernel.Sort,
) -> Bool {
  let ustate = self.universes
  ustate
  .ugraph()
  .check_eq_sort((a, b) => a == b, ustate.nf_sort(s), ustate.nf_sort(s2))
}

///|
/// Evd.check_leq
pub fn EvarMap::check_leq(
  self : EvarMap,
  s : @kernel.Sort,
  s2 : @kernel.Sort,
) -> Bool {
  let ustate = self.universes
  ustate
  .ugraph()
  .check_leq_sort((a, b) => a == b, ustate.nf_sort(s), ustate.nf_sort(s2))
}

///|
/// Evd.check_univ_constraints
pub fn EvarMap::check_univ_constraints(
  self : EvarMap,
  csts : @kernel.UnivConstraints,
) -> Bool {
  self.universes.ugraph().check_constraints(csts)
}

///|
/// Evd.check_elim_constraints
pub fn EvarMap::check_elim_constraints(
  self : EvarMap,
  csts : @kernel.ElimConstraints,
) -> Bool {
  self.universes.check_elim_constraints(csts)
}

///|
/// Evd.check_poly_constraints
pub fn EvarMap::check_poly_constraints(
  self : EvarMap,
  csts : @kernel.PConstraints,
) -> Bool {
  self.check_elim_constraints(csts.elims) &&
  self.check_univ_constraints(csts.univs)
}

///|
/// Evd.check_quality_constraints
pub fn EvarMap::check_quality_constraints(
  self : EvarMap,
  qcst : Array[(@kernel.Quality, @kernel.Quality)],
) -> Bool {
  let mut s = univ_problem_set_empty
  for p in qcst {
    s = s.add(QEq(p.0, p.1))
  }
  self.universes.check_constraints(s)
}

///|
/// Evd.fix_undefined_variables
pub fn EvarMap::fix_undefined_variables(self : EvarMap) -> EvarMap {
  { ..self, universes: self.universes.fix_undefined_variables(), }
}

///|
/// Evd.nf_univ_variables
pub fn EvarMap::nf_univ_variables(self : EvarMap) -> EvarMap raise {
  { ..self, universes: self.universes.normalize_variables(), }
}

///|
/// Evd.collapse_sort_variables
pub fn EvarMap::collapse_sort_variables(
  self : EvarMap,
  except? : @sorted_set.SortedSet[@kernel.QVar],
  only_above_prop~ : Bool,
) -> EvarMap raise {
  {
    ..self,
    universes: self.universes.collapse_sort_variables(except?, only_above_prop~),
  }
}

///|
/// Evd.minimize_universes_no_collapse
pub fn EvarMap::minimize_universes_no_collapse(self : EvarMap) -> EvarMap raise {
  let uctx2 = self.universes.normalize_variables().minimize()
  { ..self, universes: uctx2, }
}

///|
/// Evd.minimize_universes: universe minimization.
pub fn EvarMap::minimize_universes(
  self : EvarMap,
  poly~ : PolyFlags = poly_flags_default,
) -> EvarMap raise {
  let uctx2 = self.universes.collapse_sort_variables(
    only_above_prop=!poly.collapse_sort_variables(),
  )
  { ..self, universes: uctx2, }.minimize_universes_no_collapse()
}

///|
/// Evd.universe_of_name: [None] if not a name for a universe in this map.
pub fn EvarMap::universe_of_name(self : EvarMap, s : String) -> @kernel.Level? {
  self.universes.universe_of_name(s)
}

///|
/// Evd.quality_of_name
pub fn EvarMap::quality_of_name(self : EvarMap, s : String) -> @kernel.QVar? {
  self.universes.quality_of_name(s)
}

///|
/// Evd.is_rigid_qvar
pub fn EvarMap::is_rigid_qvar(self : EvarMap, q : @kernel.QVar) -> Bool {
  self.universes.is_rigid_qvar(q)
}

///|
/// Evd.universe_binders
pub fn EvarMap::universe_binders(self : EvarMap) -> UniverseBinders {
  self.universes.universe_binders()
}

///|
/// Evd.universes
pub fn EvarMap::universes(self : EvarMap) -> @kernel.UGraph {
  self.universes.ugraph()
}

///|
/// Evd.update_sigma_univs
pub fn EvarMap::update_sigma_univs(
  self : EvarMap,
  ugraph : @kernel.UGraph,
) -> EvarMap raise {
  { ..self, universes: self.universes.update_sigma_univs(ugraph), }
}

// Side effects --------------------------------------------------------------

///|
fn concat_side_effects(eff1 : SideEffects, eff2 : SideEffects) -> SideEffects {
  let mut univs = eff2.seff_univs
  for k, v in eff1.seff_univs {
    univs = univs.insert(k, v)
  }
  {
    seff_safeenv: None,
    seff_labels: eff1.seff_labels.union(eff2.seff_labels),
    seff_private: @kernel.concat_private(eff1.seff_private, eff2.seff_private),
    seff_univs: univs,
  }
}

///|
/// Evd.emit_side_effects: push a side-effect into the evar map.
pub fn EvarMap::emit_side_effects(
  self : EvarMap,
  eff : SideEffects,
) -> EvarMap raise {
  let senv = get_senv_side_effects(eff)
  let (_, senv) = @kernel.export_private_constants(eff.seff_private, senv)
  let effects = concat_side_effects(eff, self.effects)
  let effects = { ..effects, seff_safeenv: Some(senv), }
  {
    ..self,
    effects,
    universes: self.universes.emit_side_effects(eff.seff_private),
  }
}

///|
/// Evd.set_side_effects: replaces the side-effects of the evarmap.
pub fn EvarMap::set_side_effects(self : EvarMap, eff : SideEffects) -> EvarMap {
  { ..self, effects: eff, }
}

///|
/// Evd.eval_side_effects: return the effects contained in the evar map.
pub fn EvarMap::eval_side_effects(self : EvarMap) -> SideEffects {
  self.effects
}

///|
/// Evd.push_side_effects
pub fn push_side_effects(
  ts? : @kernel.Oracle,
  name : String,
  de : @kernel.SideEffectDeclaration,
  ctx : @kernel.ContextSet,
  effs : SideEffects,
) -> (@kernel.Constant, SideEffects) raise {
  let senv = get_senv_side_effects(effs)
  let senv = match ts {
    None => senv
    Some(ts) => @kernel.set_oracle(ts, senv)
  }
  let ((kn, prv), senv) = @kernel.add_private_constant(name, ctx, de, senv)
  let seff_univs = if ctx.levels.is_empty() {
    effs.seff_univs
  } else {
    effs.seff_univs.insert(
      kn,
      (MonomorphicEntry(ctx, @sorted_map.SortedMap::empty()), empty_binders),
    )
  }
  let effs : SideEffects = {
    seff_private: @kernel.concat_private(prv, effs.seff_private),
    seff_labels: effs.seff_labels.insert(kn.get_label()),
    seff_univs,
    seff_safeenv: Some(senv),
  }
  (kn, effs)
}

///|
/// Evd.avoid_side_effect_label
pub fn EvarMap::avoid_side_effect_label(self : EvarMap, id : String) -> EvarMap {
  let eff = self.effects
  { ..self, effects: { ..eff, seff_labels: eff.seff_labels.insert(id), }, }
}

///|
/// Evd.seff_mem_label
pub fn seff_mem_label(id : String, effs : SideEffects) -> Bool {
  effs.seff_labels.contains(id)
}

///|
/// Evd.seff_private
pub fn seff_private(eff : SideEffects) -> @kernel.PrivateConstants {
  eff.seff_private
}

///|
/// Evd.seff_univs
pub fn seff_univs(
  effs : SideEffects,
) -> @sorted_map.SortedMap[@kernel.Constant, NamedUniversesEntry] {
  effs.seff_univs
}

// Future goals and shelf ----------------------------------------------------

///|
/// Evd.declare_future_goal: adds an existential variable to the list of
/// future goals. For internal uses only.
pub fn EvarMap::declare_future_goal(self : EvarMap, evk : Int32) -> EvarMap {
  { ..self, future_goals: future_goals_add(evk, self.future_goals), }
}

///|
/// Evd.push_future_goals
pub fn EvarMap::push_future_goals(self : EvarMap) -> EvarMap {
  { ..self, future_goals: self.future_goals.prepend(future_goals_empty), }
}

///|
/// Evd.pop_future_goals
pub fn EvarMap::pop_future_goals(self : EvarMap) -> (FutureGoals, EvarMap) {
  match self.future_goals {
    Empty => abort("Anomaly: future_goals stack should not be empty")
    More(hd, tail=tl) => (hd, { ..self, future_goals: tl, })
  }
}

///|
/// Evd.fold_future_goals
pub fn EvarMap::fold_future_goals(
  self : EvarMap,
  f : (EvarMap, Int32) -> EvarMap raise?,
) -> EvarMap raise? {
  let fg = match self.future_goals {
    More(hd, ..) => hd
    Empty => abort("hd")
  }
  let mut acc = self
  for evk in fg.comb() {
    acc = f(acc, evk)
  }
  acc
}

///|
/// Evd.remove_future_goal
pub fn EvarMap::remove_future_goal(self : EvarMap, evk : Int32) -> EvarMap {
  { ..self, future_goals: future_goals_remove(evk, self.future_goals), }
}

///|
/// Evd.pr_future_goals_stack
pub fn EvarMap::pr_future_goals_stack(self : EvarMap) -> @lib.Pp {
  future_goals_pr_stack(self.future_goals)
}

///|
/// Evd.give_up
pub fn EvarMap::give_up(self : EvarMap, ev : Int32) -> EvarMap {
  { ..self, given_up: self.given_up.insert(ev), }
}

///|
/// Evd.push_shelf
pub fn EvarMap::push_shelf(self : EvarMap) -> EvarMap {
  { ..self, shelf: self.shelf.prepend(@list.List([])), }
}

///|
/// Evd.pop_shelf
pub fn EvarMap::pop_shelf(self : EvarMap) -> (@list.List[Int32], EvarMap) {
  match self.shelf {
    Empty => abort("Anomaly: shelf stack should not be empty")
    More(hd, tail=tl) => (hd, { ..self, shelf: tl, })
  }
}

///|
/// Evd.filter_shelf
pub fn EvarMap::filter_shelf(
  self : EvarMap,
  f : (Int32) -> Bool raise?,
) -> EvarMap raise? {
  { ..self, shelf: self.shelf.map(l => l.filter(f)), }
}

///|
/// Evd.shelve
pub fn EvarMap::shelve(self : EvarMap, l : Array[Int32]) -> EvarMap {
  match self.shelf {
    Empty => abort("Anomaly: shelf stack should not be empty")
    More(hd, tail=tl) =>
      { ..self, shelf: tl.prepend(hd.concat(list_of_array(l))), }
  }
}

///|
/// Evd.unshelve
pub fn EvarMap::unshelve(self : EvarMap, l : Array[Int32]) -> EvarMap {
  { ..self, shelf: self.shelf.map(s => s.filter(ev => !l.contains(ev))), }
}

///|
/// Evd.given_up
pub fn EvarMap::given_up(self : EvarMap) -> @sorted_set.SortedSet[Int32] {
  self.given_up
}

///|
/// Evd.shelf: all evars in the shelf (not just the shallowest shelf).
pub fn EvarMap::shelf(self : EvarMap) -> Array[Int32] {
  let out : Array[Int32] = []
  for l in self.shelf {
    for e in l {
      out.push(e)
    }
  }
  out
}

///|
/// Evd.mem_shelf: [true] if the evar is in the shelf (not necessarily in the
/// shallowest shelf).
pub fn EvarMap::mem_shelf(self : EvarMap, e : Int32) -> Bool {
  self.shelf.iter().any(l => l.iter().any(e2 => e2 == e))
}

///|
/// Evd.pr_shelf
pub fn EvarMap::pr_shelf(self : EvarMap) -> @lib.Pp {
  if self.shelf.is_empty() {
    @lib.str("(empty stack)")
  } else {
    let mut pp = @lib.mt()
    for i, l in self.shelf.to_array() {
      if i > 0 {
        pp = pp + @lib.str("||")
      }
      pp = pp + pr_evar_list(l.to_array())
    }
    pp
  }
}

// New evars and definitions -------------------------------------------------

///|
/// Evd.new_pure_evar: low-level interface to create an evar.
/// - [src]: user-facing source for the evar
/// - [filter]: must be the same length as [sign]
/// - [name]: a name for the evar (and whether it must be made fresh)
/// - [sign]: the context of the evar
/// - [typ]: the type of conclusion of the evar
pub fn EvarMap::new_pure_evar(
  self : EvarMap,
  src~ : (@lib.Loc?, EvarKind) = default_source,
  filter~ : Filter = filter_identity,
  relevance~ : @kernel.Relevance,
  abstract_arguments~ : @list.List[Abstraction] = abstraction_identity,
  candidates? : Array[@kernel.Constr],
  name? : (String, Bool),
  parent? : Int32,
  typeclass_candidate~ : Bool = false,
  rrpat~ : Bool = false,
  sign : @kernel.NamedContextVal,
  typ : @kernel.Constr,
) -> (EvarMap, Int32) {
  let evi : EvarInfo = {
    evar_hyps: sign,
    evar_concl: typ,
    evar_body: EvarEmpty,
    evar_filter: filter,
    evar_abstract_arguments: abstract_arguments,
    evar_source: src,
    evar_candidates: candidates,
    evar_relevance: relevance,
  }
  let newevk = new_untyped_evar()
  let evd = self.add_with_name(
    name?,
    parent?,
    typeclass_candidate~,
    rrpat~,
    newevk,
    evi,
  )
  let evd = evd.declare_future_goal(newevk)
  (evd, newevk)
}

///|
fn define_aux(
  def : @sorted_map.SortedMap[Int32, EvarInfo],
  undef : @sorted_map.SortedMap[Int32, EvarInfo],
  evk : Int32,
  body : @kernel.Constr,
) -> (
  @sorted_map.SortedMap[Int32, EvarInfo],
  @sorted_map.SortedMap[Int32, EvarInfo],
) {
  let oldinfo = match undef.get(evk) {
    Some(i) => i
    None =>
      if def.contains(evk) {
        abort("Anomaly: Evd.define: cannot define an evar twice.")
      } else {
        abort("Anomaly: Evd.define: cannot define undeclared evar.")
      }
  }
  if !(oldinfo.evar_body is EvarEmpty) {
    abort("define_aux")
  }
  let newinfo = { ..oldinfo, evar_body: EvarDefined(body), }
  (def.insert(evk, newinfo), undef.remove(evk))
}

///|
/// define the existential of section path sp as the constr body
fn EvarMap::define_gen(
  self : EvarMap,
  evk : Int32,
  body : @kernel.Constr,
  evar_flags : EvarFlags,
) -> EvarMap {
  let evd = {
    ..self,
    future_goals: future_goals_remove(evk, self.future_goals),
  }
  let (defn_evars, undf_evars) = define_aux(
    evd.defn_evars,
    evd.undf_evars,
    evk,
    body,
  )
  let last_mods = match evd.conv_pbs {
    Empty => evd.last_mods
    _ => evd.last_mods.insert(evk)
  }
  let evar_names = evd.evar_names.remove(evk)
  let candidate_evars = evd.candidate_evars.remove(evk)
  {
    ..evd,
    defn_evars,
    undf_evars,
    last_mods,
    evar_names,
    evar_flags,
    candidate_evars,
  }
}

///|
/// Evd.define: set the body of an evar to the given constr. It is expected
/// that the evar is already present in the evarmap, that it is not defined
/// yet, and that all the evars of the constr are present in the evar map.
/// By default, the obligation and evar tag of the evar is removed.
pub fn EvarMap::define_(
  self : EvarMap,
  evk : Int32,
  body : @kernel.Constr,
) -> EvarMap {
  let evar_flags = remove_evar_flags(evk, self.evar_flags)
  self.define_gen(evk, body, evar_flags)
}

///|
/// Evd.define_with_evar: same as [define(ev, body)], except the body must be
/// an existential variable [ev2]. This additionally makes [ev2] inherit the
/// [obligation] and [typeclass] flags of [ev].
pub fn EvarMap::define_with_evar(
  self : EvarMap,
  evk : Int32,
  body : @kernel.Constr,
) -> EvarMap raise @kernel.DestKO {
  let evk2 = match body {
    Evar(e, _) => e
    _ => raise @kernel.DestKO
  }
  let evar_flags = inherit_evar_flags(self.evar_flags, evk, evk2)
  let evd = self.unshelve([evk])
  evd.define_gen(evk, body, evar_flags)
}

///|
/// Evd.restrict: restrict an undefined evar into a new evar by filtering
/// context and possibly limiting the instances to a set of candidates.
/// In case of restriction, we declare the aliasing and inherit the
/// obligation and typeclass flags.
pub fn EvarMap::restrict(
  self : EvarMap,
  evk : Int32,
  filter : Filter,
  candidates? : Array[@kernel.Constr],
  src? : (@lib.Loc?, EvarKind),
) -> (EvarMap, Int32) raise @library.NotFound {
  let evd = self
  let evk2 = new_untyped_evar()
  let evar_info = evd.find_undefined(evk)
  let len = evar_info.evar_hyps.length()
  let id_inst = filter.filter_slist(
    @clib.SList::defaultn(len, @clib.SList::empty()),
  )
  let evar_info2 = {
    ..evar_info,
    evar_filter: filter,
    evar_candidates: candidates,
    evar_source: match src {
      None => evar_info.evar_source
      Some(src) => src
    },
  }
  let last_mods = match evd.conv_pbs {
    Empty => evd.last_mods
    _ => evd.last_mods.insert(evk)
  }
  let evar_names = evd.evar_names.transfer_name(evk, evk2)
  let body = @kernel.Constr::Evar(evk2, id_inst)
  let (defn_evars, undf_evars) = define_aux(
    evd.defn_evars,
    evd.undf_evars,
    evk,
    body,
  )
  let evar_flags = inherit_evar_flags(evd.evar_flags, evk, evk2)
  let evar_flags = match src {
    Some((_, ImpossibleCase)) =>
      {
        ..evar_flags,
        impossible_case_evars: evar_flags.impossible_case_evars.insert(evk2),
      }
    _ => evar_flags
  }
  let candidate_evars = evd.candidate_evars.remove(evk)
  let candidate_evars = match candidates {
    None => candidate_evars
    Some(_) => candidate_evars.insert(evk2)
  }
  let evd = {
    ..evd,
    undf_evars: undf_evars.insert(evk2, evar_info2),
    defn_evars,
    last_mods,
    evar_names,
    evar_flags,
    candidate_evars,
  }
  // If evk was in the shelf or future goals, replace it with evk2
  let mut changed = false
  let shelf = evd.shelf.map(l => {
    l.map(ev => {
      if ev == evk {
        changed = true
        evk2
      } else {
        ev
      }
    })
  })
  let evd = if changed {
    { ..evd, shelf, }
  } else if future_goals_mem(evk, evd.future_goals) {
    // NB this moves the evar to the end of the future goals instead of
    // keeping its location as we do for shelf
    let future_goals = future_goals_add(
      evk2,
      future_goals_remove(evk, evd.future_goals),
    )
    { ..evd, future_goals, }
  } else {
    evd
  }
  (evd, evk2)
}

///|
/// Evd.update_source: to update the source a posteriori.
pub fn EvarMap::update_source(
  self : EvarMap,
  evk : Int32,
  src : (@lib.Loc?, EvarKind),
) -> EvarMap raise @library.NotFound {
  match self.undf_evars.get(evk) {
    Some(info) =>
      {
        ..self,
        undf_evars: self.undf_evars.insert(evk, { ..info, evar_source: src, }),
      }
    None => raise @library.NotFound
  }
}

///|
/// Evd.dependent_evar_ident
pub fn EvarMap::dependent_evar_ident(
  self : EvarMap,
  ev : Int32,
) -> String raise @library.NotFound {
  match self.find(ev).evar_source {
    (_, VarInstance(id)) => id
    _ => abort("Anomaly: Not an evar resulting of a dependent binding.")
  }
}

///|
/// Evd.get_extra_data
pub fn EvarMap::get_extra_data(self : EvarMap) -> Store {
  self.extras
}

///|
/// Evd.set_extra_data
pub fn EvarMap::set_extra_data(self : EvarMap, extras : Store) -> EvarMap {
  { ..self, extras, }
}

///|
/// Evd.unsolvability_explanation: failure explanation.
pub(all) enum UnsolvabilityExplanation {
  SeveralInstancesFound(Int32)
}

// Expand --------------------------------------------------------------------

///|
priv struct ExpandClos {
  /// Map each bound ident to its value and the depth it was introduced at
  evc_map : @sorted_map.SortedMap[String, (Int32, ExpandClos, @kernel.Constr)]
  /// number of binders crossed since last evar
  evc_lift : Int32
  /// stack of binders crossed at each evar
  evc_stack : @list.List[Int32]
  /// length of evc_stack
  evc_depth : Int32
  /// Cache get_lift on evc_stack
  evc_cache : Ref[@sorted_map.SortedMap[Int32, Int32]]?
}

///|
let empty_clos : ExpandClos = {
  evc_lift: 0,
  evc_depth: 0,
  evc_stack: @list.List([]),
  evc_map: @sorted_map.SortedMap::empty(),
  evc_cache: None,
}

///|
fn push_clos(
  info : EvarInfo,
  clos : ExpandClos,
  args : @clib.SList[@kernel.Constr],
) -> ExpandClos {
  let nmap = evar_instance_array(
    clos.evc_map,
    (id, c, map) => map.insert(id, (clos.evc_depth, clos, c)),
    info,
    args,
  )
  {
    evc_lift: 0,
    evc_map: nmap,
    evc_depth: clos.evc_depth + 1,
    evc_stack: clos.evc_stack.prepend(clos.evc_lift),
    evc_cache: Some(Ref(@sorted_map.SortedMap::empty())),
  }
}

///|
fn get_lift(n : Int32, lft : @list.List[Int32]) -> Int32 {
  let mut accu = 0
  let mut n = n
  let mut lft = lft
  while n != 0 {
    match lft {
      Empty => abort("get_lift")
      More(k, tail=rest) => {
        accu += k
        n -= 1
        lft = rest
      }
    }
  }
  accu
}

///|
fn find_clos(
  clos : ExpandClos,
  id : String,
) -> (Int32, ExpandClos, @kernel.Constr)? {
  match clos.evc_map.get(id) {
    None => None
    Some((depth, nclos, v)) => {
      let pos = clos.evc_depth - depth - 1
      let ans = match clos.evc_cache {
        None => abort("find_clos")
        Some(cache) =>
          match cache.val.get(pos) {
            None => {
              let ans = get_lift(pos, clos.evc_stack)
              cache.val = cache.val.insert(pos, ans)
              ans
            }
            Some(ans) => ans
          }
      }
      let k = clos.evc_lift + ans
      Some((k, nclos, v))
    }
  }
}

///|
/// Evd.Expand.handle
struct ExpandHandle {
  h_clos : ExpandClos
  h_lift : @kernel.Lift
}

///|
/// Expand.empty_handle
pub let expand_empty_handle : ExpandHandle = {
  h_clos: empty_clos,
  h_lift: @kernel.el_id,
}

///|
/// Expand.liftn_handle
pub fn ExpandHandle::liftn(self : ExpandHandle, n : Int32) -> ExpandHandle {
  {
    h_clos: { ..self.h_clos, evc_lift: self.h_clos.evc_lift + n, },
    h_lift: @kernel.el_liftn(n, self.h_lift),
  }
}

///|
/// Expand.kind: the head of [c] with the defined evars of the head
/// expanded. The subterms of the result are relative to the returned handle.
/// The kernel [Constr] is its own kind, so the head node itself is returned
/// ([c] itself, physically, when nothing was expanded).
pub fn expand_kind(
  sigma : EvarMap,
  h : ExpandHandle,
  c : @kernel.Constr,
) -> (ExpandHandle, @kernel.Constr) {
  match c {
    Rel(n) => (h, Rel(@kernel.reloc_rel(n, h.h_lift)))
    Var(id) =>
      match find_clos(h.h_clos, id) {
        None => (h, c)
        Some((k, clos, v)) => {
          let h = { h_clos: clos, h_lift: @kernel.el_shft(k, h.h_lift), }
          expand_kind(sigma, h, v)
        }
      }
    Evar(evk, args) =>
      match sigma.defn_evars.get(evk) {
        None => (h, c)
        Some(info) =>
          match info.evar_body {
            EvarDefined(body) => {
              let nclos = push_clos(info, h.h_clos, args)
              expand_kind(sigma, { h_lift: h.h_lift, h_clos: nclos, }, body)
            }
            EvarEmpty => abort("expand_kind")
          }
      }
    _ => (h, c)
  }
}

///|
fn expand0(
  sigma : EvarMap,
  h : ExpandHandle,
  c : @kernel.Constr,
) -> @kernel.Constr {
  fn aux(h : ExpandHandle, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Rel(n) => {
        let n2 = @kernel.reloc_rel(n, h.h_lift)
        if n == n2 {
          c
        } else {
          Rel(n2)
        }
      }
      Var(id) =>
        match find_clos(h.h_clos, id) {
          None => c
          Some((k, clos, v)) => {
            let h = { h_clos: clos, h_lift: @kernel.el_shft(k, h.h_lift), }
            aux(h, v)
          }
        }
      Evar(evk, args) => {
        // for efficiency do not expand evars, just their instance
        let evi = sigma.find(evk) catch {
          _ => abort("unknown evar in a term (ill-scoped term)")
        }
        let ctx = evar_filtered_context(evi).to_array()
        let vals : Array[(String, @kernel.Constr)] = []
        let mut args = args
        for decl in ctx {
          match args.view() {
            None => instance_mismatch()
            Some((Some(c), rest)) => {
              vals.push((decl.id(), aux(h, c)))
              args = rest
            }
            Some((None, rest)) => {
              vals.push((decl.id(), aux(h, Var(decl.id()))))
              args = rest
            }
          }
        }
        if args.view() is Some(_) {
          instance_mismatch()
        }
        let mut res = @clib.SList::empty()
        for i = vals.length() - 1; i >= 0; i = i - 1 {
          let (id, c) = vals[i]
          res = if is_var_id(id, c) {
            @clib.SList::default(res)
          } else {
            @clib.SList::cons(c, res)
          }
        }
        Evar(evk, res)
      }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.map_app_spine(c, c => aux(h, c))
      _ => @kernel.map_with_binders((h : ExpandHandle) => h.liftn(1), aux, h, c)
    }
  }

  aux(h, c)
}

///|
/// Expand.expand
pub fn expand_expand(
  sigma : EvarMap,
  h : ExpandHandle,
  c : @kernel.Constr,
) -> @kernel.Constr {
  if @kernel.is_lift_id(h.h_lift) && h.h_clos.evc_map.is_empty() {
    c
  } else {
    expand0(sigma, h, c)
  }
}

///|
/// Expand.expand_instance
pub fn expand_instance(
  skip~ : Bool,
  evi : EvarInfo,
  h : ExpandHandle,
  args : @clib.SList[@kernel.Constr],
) -> @clib.SList[@kernel.Constr] {
  if skip && h.h_clos.evc_map.is_empty() {
    return args
  }
  let ctx = evar_filtered_context(evi).to_array()
  let items : Array[(@kernel.NamedDecl, @kernel.Constr?)] = []
  let mut args = args
  for decl in ctx {
    match args.view() {
      None => instance_mismatch()
      Some((c, rest)) => {
        items.push((decl, c))
        args = rest
      }
    }
  }
  if args.view() is Some(_) {
    instance_mismatch()
  }
  let mut res = @clib.SList::empty()
  for i = items.length() - 1; i >= 0; i = i - 1 {
    let (decl, c) = items[i]
    let id = decl.id()
    res = match c {
      None =>
        if h.h_clos.evc_map.contains(id) {
          // Keep the non-default representation as kind will expand it
          @clib.SList::cons(@kernel.Constr::Var(id), res)
        } else if skip {
          @clib.SList::default(res)
        } else {
          @clib.SList::cons(@kernel.Constr::Var(id), res)
        }
      Some(c) =>
        // Same as above
        if skip && is_var_id(id, c) && !h.h_clos.evc_map.contains(id) {
          @clib.SList::default(res)
        } else {
          @clib.SList::cons(c, res)
        }
    }
  }
  res
}

// MiniEConstr ---------------------------------------------------------------

///|
/// MiniEConstr.whd_evar: the term with its head defined evars expanded.
pub fn whd_evar(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  match c {
    Evar(_, _) => {
      let (h, knd) = expand_kind(sigma, expand_empty_handle, c)
      if physical_equal(c, knd) {
        c
      } else {
        whd_kind(sigma, h, knd)
      }
    }
    App(f, args) if f is Evar(_, _) => {
      // Enforce smart constructor invariant on applications
      let (h, knd) = expand_kind(sigma, expand_empty_handle, f)
      if physical_equal(f, knd) {
        c
      } else {
        @kernel.mk_app(whd_kind(sigma, h, knd), args)
      }
    }
    Cast(c0, k, t) if c0 is Evar(_, _) => {
      // Enforce smart constructor invariant on casts.
      let (h, knd) = expand_kind(sigma, expand_empty_handle, c0)
      if physical_equal(c0, knd) {
        c
      } else {
        Cast(whd_kind(sigma, h, knd), k, t)
      }
    }
    _ => c
  }
}

///|
fn whd_kind(
  sigma : EvarMap,
  h : ExpandHandle,
  knd : @kernel.Constr,
) -> @kernel.Constr {
  // we need to force the head as Expand.expand does not expand evar subterms
  whd_evar(sigma, expand_expand(sigma, h, knd))
}

///|
/// A lazily computed substitution value (OCaml [Vars.substituend Lazy.t]).
priv struct LazySubst {
  mut value : @kernel.Constr?
  thunk : () -> @kernel.Constr
}

///|
fn LazySubst::force(self : LazySubst) -> @kernel.Constr {
  match self.value {
    Some(v) => v
    None => {
      let v = (self.thunk)()
      self.value = Some(v)
      v
    }
  }
}

///|
priv struct EvClos {
  /// Map each bound ident to its value and the depth it was introduced at
  evc_map : @sorted_map.SortedMap[String, (Int32, LazySubst)]
  /// number of binders crossed since last evar
  evc_lift : Int32
  /// stack of binders crossed at each evar
  evc_stack : @list.List[Int32]
  /// length of evc_stack
  evc_depth : Int32
  /// Cache get_lift on evc_stack
  evc_cache : Ref[@sorted_map.SortedMap[Int32, Int32]]
}

///|
/// MiniEConstr.to_constr_gen: returns whether an undefined evar was seen,
/// and the term with defined evars and universe variables substituted.
fn to_constr_gen(
  expand~ : Bool,
  ignore_missing~ : Bool,
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (Bool, @kernel.Constr) {
  let saw_evar = Ref(false)
  let lsubst = sigma.universe_subst()
  let univ_value = lsubst.normalize_univ_variable()
  let relevance_value = (r : @kernel.Relevance) => {
    sigma.universes.nf_relevance(r)
  }
  let qvar_value = (q : @kernel.QVar) => sigma.universes.nf_qvar(q)
  let next = (s : EvClos) => { ..s, evc_lift: s.evc_lift + 1, }
  let find = (clos : EvClos, id : String) => {
    match clos.evc_map.get(id) {
      None => None
      Some((depth, v)) => {
        let v = v.force()
        let pos = clos.evc_depth - depth - 1
        let ans = match clos.evc_cache.val.get(pos) {
          None => {
            let ans = get_lift(pos, clos.evc_stack)
            clos.evc_cache.val = clos.evc_cache.val.insert(pos, ans)
            ans
          }
          Some(ans) => ans
        }
        let k = clos.evc_lift + ans
        Some(@kernel.lift(k, v))
      }
    }
  }
  fn self_(clos : EvClos, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Var(id) =>
        match find(clos, id) {
          None => c
          Some(v) => v
        }
      Evar(evk, args) =>
        match sigma.defn_evars.get(evk) {
          None => {
            saw_evar.val = true
            match sigma.undf_evars.get(evk) {
              None =>
                if ignore_missing {
                  let args2 = args.smart_map(c => self_(clos, c))
                  if physical_equal(args2, args) {
                    c
                  } else {
                    Evar(evk, args2)
                  }
                } else {
                  abort("to_constr: Not_found (unknown evar ?X\{evk})")
                }
              Some(evi) => {
                let ctx = evar_filtered_context(evi).to_array()
                let vals : Array[@kernel.Constr?] = []
                let mut args1 = args
                for decl in ctx {
                  match args1.view() {
                    None => instance_mismatch()
                    Some((c, rest)) => {
                      let c = match c {
                        None => {
                          let c = find(clos, decl.id())
                          if expand {
                            match c {
                              None => Some(@kernel.Constr::Var(decl.id()))
                              Some(_) => c
                            }
                          } else {
                            c
                          }
                        }
                        Some(c) => Some(self_(clos, c))
                      }
                      vals.push(c)
                      args1 = rest
                    }
                  }
                }
                if args1.view() is Some(_) {
                  instance_mismatch()
                }
                let mut args2 = @clib.SList::empty()
                for i = vals.length() - 1; i >= 0; i = i - 1 {
                  args2 = @clib.SList::cons_opt(vals[i], args2)
                }
                if slist_physical_eq(args, args2) {
                  c
                } else {
                  Evar(evk, args2)
                }
              }
            }
          }
          Some(info) =>
            match info.evar_body {
              EvarDefined(body) => {
                let nmap = evar_instance_array(
                  clos.evc_map,
                  (id, c, map) => {
                    map.insert(
                      id,
                      (
                        clos.evc_depth,
                        { value: None, thunk: () => self_(clos, c), },
                      ),
                    )
                  },
                  info,
                  args,
                )
                let nclos : EvClos = {
                  evc_lift: 0,
                  evc_map: nmap,
                  evc_depth: clos.evc_depth + 1,
                  evc_stack: clos.evc_stack.prepend(clos.evc_lift),
                  evc_cache: Ref(@sorted_map.SortedMap::empty()),
                }
                self_(nclos, body)
              }
              EvarEmpty => abort("to_constr_gen")
            }
        }
      // (not in upstream: deep applications by a loop)
      App(_, args) if @kernel.is_app_spine(args) =>
        @kernel.map_app_spine(c, c => self_(clos, c))
      _ =>
        map_universes_opt_subst_with_binders(
          next, self_, relevance_value, qvar_value, univ_value, clos, c,
        )
    }
  }

  let clos : EvClos = {
    evc_lift: 0,
    evc_depth: 0,
    evc_stack: @list.List([]),
    evc_map: @sorted_map.SortedMap::empty(),
    evc_cache: Ref(@sorted_map.SortedMap::empty()),
  }
  let c = self_(clos, c)
  (saw_evar.val, c)
}

///|
/// Structural equality of instances whose elements are compared physically
/// (stands for the OCaml physical equality on the rebuilt instance).
fn slist_physical_eq(
  a : @clib.SList[@kernel.Constr],
  b : @clib.SList[@kernel.Constr],
) -> Bool {
  if physical_equal(a, b) {
    return true
  }
  match (a, b) {
    (Nil, Nil) => true
    (Cons(x, a), Cons(y, b)) => physical_equal(x, y) && slist_physical_eq(a, b)
    (Default(n, a), Default(m, b)) => n == m && slist_physical_eq(a, b)
    _ => false
  }
}

///|
fn check_evar(c : @kernel.Constr) -> Bool {
  let mut saw = false
  fn iter(c : @kernel.Constr) -> Unit {
    if saw {
      return
    }
    match c {
      Evar(_, _) => saw = true
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.fold_app_spine(c => c, (_, c) => iter(c), (), c)
      _ => @kernel.iter_constr(iter, c)
    }
  }

  iter(c)
  saw
}

///|
/// MiniEConstr.to_constr: grounds the term (defined evars and universe
/// variables are substituted). Aborts on undefined evars unless
/// [abort_on_undefined_evars] is false.
pub fn to_constr(
  abort_on_undefined_evars~ : Bool = true,
  sigma : EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let (saw_evar, c) = to_constr_gen(expand=true, ignore_missing=false, sigma, c)
  if abort_on_undefined_evars && saw_evar && check_evar(c) {
    abort("Anomaly: econstr: grounding a non evar-free term")
  } else {
    c
  }
}

///|
/// MiniEConstr.to_constr_opt
pub fn to_constr_opt(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr? {
  let (saw_evar, c) = to_constr_gen(
    expand=false,
    ignore_missing=false,
    sigma,
    c,
  )
  if saw_evar && check_evar(c) {
    None
  } else {
    Some(c)
  }
}

///|
/// MiniEConstr.nf_evar
pub fn nf_evar(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  to_constr_gen(expand=false, ignore_missing=true, sigma, c).1
}

// Evars of terms ------------------------------------------------------------

///|
/// Evd.evars_of_term: the set of undefined evars contained in the term,
/// including evars in instances of evars.
pub fn evars_of_term(
  evd : EvarMap,
  c : @kernel.Constr,
) -> @sorted_set.SortedSet[Int32] {
  fn evrec(
    acc : @sorted_set.SortedSet[Int32],
    c : @kernel.Constr,
  ) -> @sorted_set.SortedSet[Int32] {
    let c = whd_evar(evd, c)
    match c {
      Evar(n, l) => {
        let mut acc = acc
        l.skip_iter(c => acc = evrec(acc, c))
        acc.insert(n)
      }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.fold_app_spine(c => c, evrec, acc, c)
      _ => @kernel.fold_constr(evrec, acc, c)
    }
  }

  evrec(@sorted_set.SortedSet::empty(), c)
}

///|
/// Evd.evars_of_named_context
pub fn evars_of_named_context(
  evd : EvarMap,
  nc : @list.List[@kernel.NamedDecl],
) -> @sorted_set.SortedSet[Int32] {
  let mut s = @sorted_set.SortedSet::empty()
  for d in nc.to_array().rev() {
    match d {
      NLocalAssum(_, _, t) => s = s.union(evars_of_term(evd, t))
      NLocalDef(_, _, b, t) =>
        s = s.union(evars_of_term(evd, b)).union(evars_of_term(evd, t))
    }
  }
  s
}

///|
/// Evd.evars_of_filtered_evar_info
pub fn evars_of_filtered_evar_info(
  evd : EvarMap,
  evi : EvarInfo,
) -> @sorted_set.SortedSet[Int32] {
  let concl = match evi.evar_body {
    EvarEmpty => evars_of_term(evd, evi.evar_concl)
    EvarDefined(_) => @sorted_set.SortedSet::empty()
  }
  let body = match evi.evar_body {
    EvarEmpty => @sorted_set.SortedSet::empty()
    EvarDefined(b) => evars_of_term(evd, b)
  }
  concl.union(
    body.union(evars_of_named_context(evd, evar_filtered_context(evi))),
  )
}

///|
/// Evd.drop_new_defined: drop the defined evars in the second evar map which
/// did not exist in the first.
pub fn EvarMap::drop_new_defined(
  self : EvarMap,
  original~ : EvarMap,
) -> EvarMap {
  let sigma = self
  let to_keep = sigma.defn_evars.filter((ev, _) => {
    original.defn_evars.contains(ev) || original.undf_evars.contains(ev)
  })
  // FIXME upstream: do we really need to expand?
  let nfc = (c : @kernel.Constr) => {
    to_constr_gen(expand=true, ignore_missing=false, sigma, c).1
  }
  if !sigma.conv_pbs.is_empty() {
    abort("drop_new_defined: pending conversion problems")
  }
  let normalize_against = (
    orig : @sorted_map.SortedMap[Int32, EvarInfo],
    current : @sorted_map.SortedMap[Int32, EvarInfo],
  ) => {
    let mut res = current
    for ev, evi in current {
      match orig.get(ev) {
        Some(o) =>
          if !physical_equal(o, evi) {
            res = res.insert(ev, map_evar_info(nfc, evi))
          }
        None => res = res.insert(ev, map_evar_info(nfc, evi))
      }
    }
    res
  }
  let to_keep = normalize_against(original.defn_evars, to_keep)
  let undf_evars = normalize_against(original.undf_evars, sigma.undf_evars)
  { ..sigma, defn_evars: to_keep, undf_evars, }
}
