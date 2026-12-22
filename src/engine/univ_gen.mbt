// Port of engine/univGen.ml: generation of fresh universe levels, sort
// variables and universe instances.

///|
/// UnivGen.QualityOrSet.t: a quality, or [Set] (distinguished from [Type]).
#derive(Eq, Debug)
pub(all) enum QualityOrSet {
  Qual(@kernel.Quality)
  QSet
}

///|
pub impl Compare for QualityOrSet with fn compare(a, b) {
  match (a, b) {
    (Qual(a), Qual(b)) => Compare::compare(a, b)
    (QSet, QSet) => 0
    (Qual(_), QSet) => 1
    (QSet, Qual(_)) => -1
  }
}

///|
/// QualityOrSet.eliminates_to: Set is not considered to eliminate to Type.
pub fn QualityOrSet::eliminates_to(a : QualityOrSet, b : QualityOrSet) -> Bool {
  match (a, b) {
    (QSet, Qual(QConstant(QType))) => false
    _ => @kernel.raw_eliminates_to(a.quality(), b.quality())
  }
}

///|
/// QualityOrSet.of_quality
pub fn QualityOrSet::of_quality(q : @kernel.Quality) -> QualityOrSet {
  Qual(q)
}

///|
/// QualityOrSet.of_sort
pub fn QualityOrSet::of_sort(s : @kernel.Sort) -> QualityOrSet {
  match s {
    Set => QSet
    s => Qual(s.quality())
  }
}

///|
/// QualityOrSet.quality
pub fn QualityOrSet::quality(self : QualityOrSet) -> @kernel.Quality {
  match self {
    QSet => @kernel.qtype
    Qual(q) => q
  }
}

///|
/// QualityOrSet.qtype
pub let quality_or_set_qtype : QualityOrSet = Qual(@kernel.qtype)

///|
/// QualityOrSet.prop
pub let quality_or_set_prop : QualityOrSet = Qual(@kernel.qprop)

///|
/// QualityOrSet.sprop
pub let quality_or_set_sprop : QualityOrSet = Qual(@kernel.qsprop)

///|
/// QualityOrSet.is_type
pub fn QualityOrSet::is_type(self : QualityOrSet) -> Bool {
  self is Qual(QConstant(QType))
}

///|
/// QualityOrSet.is_set
pub fn QualityOrSet::is_set(self : QualityOrSet) -> Bool {
  self is QSet
}

///|
/// QualityOrSet.is_prop
pub fn QualityOrSet::is_prop(self : QualityOrSet) -> Bool {
  self is Qual(QConstant(QProp))
}

///|
/// QualityOrSet.is_sprop
pub fn QualityOrSet::is_sprop(self : QualityOrSet) -> Bool {
  self is Qual(QConstant(QSProp))
}

///|
/// QualityOrSet.pr
pub fn QualityOrSet::pr(self : QualityOrSet, prv : QualityPrinter) -> @lib.Pp {
  match self {
    QSet => @lib.str("Set")
    Qual(q) => pr_quality(prv, q)
  }
}

///|
/// QualityOrSet.raw_pr
pub fn QualityOrSet::raw_pr(self : QualityOrSet) -> @lib.Pp {
  self.pr(raw_quality_printer)
}

///|
/// QualityOrSet.all_constants
pub let quality_or_set_all_constants : Array[QualityOrSet] = [
  QSet,
  Qual(@kernel.qsprop),
  Qual(@kernel.qprop),
  Qual(@kernel.qtype),
]

///|
/// UnivGen.sort_context_set: [((qvars, levels), constraints)].
#derive(Eq, Debug)
pub(all) struct SortContextSet {
  qvars : @sorted_set.SortedSet[@kernel.QVar]
  levels : @sorted_set.SortedSet[@kernel.Level]
  csts : @kernel.PConstraints
}

///|
/// UnivGen.empty_sort_context
pub let empty_sort_context : SortContextSet = {
  qvars: @sorted_set.SortedSet::empty(),
  levels: @sorted_set.SortedSet::empty(),
  csts: @kernel.empty_pconstraints,
}

///|
/// UnivGen.is_empty_sort_context
pub fn SortContextSet::is_empty(self : SortContextSet) -> Bool {
  self.qvars.is_empty() && self.levels.is_empty() && self.csts.is_empty()
}

///|
/// UnivGen.sort_context_union
pub fn SortContextSet::union(
  self : SortContextSet,
  other : SortContextSet,
) -> SortContextSet {
  {
    qvars: self.qvars.union(other.qvars),
    levels: self.levels.union(other.levels),
    csts: self.csts.union(other.csts),
  }
}

///|
/// UnivGen.diff_sort_context
pub fn SortContextSet::diff(
  self : SortContextSet,
  other : SortContextSet,
) -> SortContextSet {
  {
    qvars: self.qvars.difference(other.qvars),
    levels: self.levels.difference(other.levels),
    csts: {
      elims: self.csts.elims.difference(other.csts.elims),
      univs: self.csts.univs.difference(other.csts.univs),
    },
  }
}

///|
/// UnivGen.pr_sort_context (engine/univGen.ml:94)
pub fn SortContextSet::pr(
  self : SortContextSet,
  printer : SortPrinter,
) -> @lib.Pp {
  if self.is_empty() {
    @lib.mt()
  } else {
    let vs = if self.qvars.is_empty() {
      @lib.mt()
    } else {
      // [Sorts.QVar.Set.pr] (kernel/sorts.ml:159), an ordered set
      @lib.hov(
        1,
        @lib.str("{") +
        @lib.prlist_with_sep(
          @lib.spc,
          printer.prq.prvar,
          @list.List(self.qvars.to_array()),
        ) +
        @lib.str("}"),
      ) +
      @lib.pr_semicolon()
    }
    // [PConstraints.pr] (kernel/pConstraints.ml:62)
    let sep = if self.csts.elims.is_empty() || self.csts.univs.is_empty() {
      @lib.mt()
    } else {
      @lib.pr_comma()
    }
    let csts = @lib.v(
      0,
      @kernel.pr_elim_constraints(
        q => pr_quality(printer.prq, q),
        self.csts.elims,
      ) +
      sep +
      @kernel.pr_univ_constraints(printer.pru, self.csts.univs),
    )
    @lib.hov(
      0,
      @lib.h(
        vs + @kernel.level_set_pr(printer.pru, self.levels) + @lib.str(" |"),
      ) +
      @lib.brk(1, 2) +
      @lib.h(csts),
    )
  }
}

///|
/// UnivGen.univ_length_mismatch
#derive(Debug)
pub(all) struct UnivLengthMismatch {
  gref : @kernel.GlobRef
  actual : (Int32, Int32)
  expect : (Int32, Int32)
}

///|
/// UnivGen.UniverseLengthMismatch
pub(all) suberror UniverseLengthMismatch {
  UniverseLengthMismatch(@lib.Loc?, UnivLengthMismatch)
}

///|
/// The printer registered with CErrors for [UniverseLengthMismatch].
pub fn pr_universe_length_mismatch(e : UnivLengthMismatch) -> @lib.Pp {
  let (aq, au) = e.actual
  let (eq, eu) = e.expect
  let (ppreal, ppexpected) = if aq == 0 && eq == 0 {
    (@lib.int(au), @lib.int(eu))
  } else {
    (
      @lib.str("(") +
      @lib.int(aq) +
      @lib.str(" | ") +
      @lib.int(au) +
      @lib.str(")"),
      @lib.str("(") +
      @lib.int(eq) +
      @lib.str(" | ") +
      @lib.int(eu) +
      @lib.str(")"),
    )
  }
  let prgr = @library.Nametab::pr_global_env(
    @sorted_set.SortedSet::empty(),
    e.gref,
  ) catch {
    _ => e.gref.print()
  }
  @lib.str("Universe instance length for ") +
  prgr +
  @lib.spc() +
  @lib.str("is ") +
  ppreal +
  @lib.spc() +
  @lib.str("but should be ") +
  ppexpected +
  @lib.str(".")
}

///|
fn init_univ_gen_handlers() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      UniverseLengthMismatch(_, m) => Some(pr_universe_length_mismatch(m))
      _ => None
    }
  })
}

///|
fn init_univ_gen() -> Unit {
  init_univ_gen_handlers()
}

///|
/// Generator of levels.
let univ_id_counter : Ref[Int32] = Ref(0)

///|
/// The last level number generated by [new_univ_global] (not upstream:
/// for tests running several compilations in one process, which reset it
/// as a fresh process does; see src/toplevel/ccompile_wbtest.mbt).
pub fn univ_id_counter_get() -> Int32 {
  univ_id_counter.val
}

///|
/// Reset the counter of [new_univ_global] (see [univ_id_counter_get]).
pub fn univ_id_counter_set(n : Int32) -> Unit {
  univ_id_counter.val = n
}

///|
fn new_univ_id() -> Int32 {
  univ_id_counter.val += 1
  univ_id_counter.val
}

///|
/// UnivGen.new_univ_global
pub fn new_univ_global() -> @kernel.UGlobal {
  let s = if @lib.Flags::async_proofs_is_worker() {
    @lib.async_proofs_worker_id.val
  } else {
    ""
  }
  @kernel.UGlobal::make(@library.Global::current_dirpath(), s, new_univ_id())
}

///|
/// UnivGen.Supply.t: next indices of the unification levels and sort
/// variables, and the namespace of their names. Names are only unique
/// relative to a given supply, typically the one of a [UState]: a supply must
/// stay fresh w.r.t. all the unification levels and sort variables it may be
/// mixed with.
#derive(Eq, Debug)
pub struct Supply {
  level : Int32
  sort : Int32
  ns : String
}

///|
/// UnivGen.Supply.empty
pub let supply_empty : Supply = { level: 1, sort: 1, ns: "", }

///|
/// UnivGen.Supply.empty
pub fn Supply::empty() -> Supply {
  supply_empty
}

///|
fn supply_process() -> String {
  if @lib.Flags::async_proofs_is_worker() {
    @lib.async_proofs_worker_id.val
  } else {
    ""
  }
}

///|
fn Supply::name(self : Supply) -> String {
  let p = supply_process()
  if self.ns == "" {
    p
  } else if p == "" {
    self.ns
  } else {
    p + ":" + self.ns
  }
}

///|
/// UnivGen.Supply.namespace
pub fn Supply::get_namespace(self : Supply) -> String {
  self.ns
}

///|
/// UnivGen.Supply.set_namespace: the names of the levels and variables
/// generated by the supply are in this namespace (by default, the empty one).
pub fn Supply::set_namespace(self : Supply, ns : String) -> Supply {
  { ..self, ns, }
}

///|
/// A worker performs several tasks, each one starting from a state of the
/// master: its indices must not restart with this state.
let worker_level : Ref[Int32] = Ref(1)

///|
let worker_sort : Ref[Int32] = Ref(1)

///|
/// Not in upstream: the task run next in this process is one of a new worker
/// (see src/stm/partac.mbt), whose indices start again. To be called when
/// [async_proofs_worker_id] is set to a name that was not used yet.
pub fn supply_new_worker() -> Unit {
  worker_level.val = 1
  worker_sort.val = 1
}

///|
fn supply_next_index(n : Int32, worker : Ref[Int32]) -> Int32 {
  if @lib.Flags::async_proofs_is_worker() {
    let n = if n > worker.val { n } else { worker.val }
    worker.val = n + 1
    n
  } else {
    n
  }
}

///|
/// UnivGen.Supply.fresh_level
pub fn Supply::fresh_level(self : Supply) -> (Supply, @kernel.Level) {
  let n = supply_next_index(self.level, worker_level)
  ({ ..self, level: n + 1, }, @kernel.Level::make_unif(self.name(), n))
}

///|
/// UnivGen.Supply.fresh_qvar
pub fn Supply::fresh_qvar(self : Supply) -> (Supply, @kernel.QVar) {
  let n = supply_next_index(self.sort, worker_sort)
  ({ ..self, sort: n + 1, }, @kernel.QVar::make_unif(self.name(), n))
}

///|
/// UnivGen.Supply.union: keeps the namespace of the first supply.
pub fn Supply::union(self : Supply, other : Supply) -> Supply {
  {
    level: if self.level > other.level {
      self.level
    } else {
      other.level
    },
    sort: if self.sort > other.sort {
      self.sort
    } else {
      other.sort
    },
    ns: self.ns,
  }
}

///|
fn Supply::add_level(self : Supply, l : @kernel.Level) -> Supply {
  match l.unif_repr() {
    Some((_, n)) =>
      if n >= self.level {
        { ..self, level: n + 1, }
      } else {
        self
      }
    None => self
  }
}

///|
fn Supply::add_qvar(self : Supply, q : @kernel.QVar) -> Supply {
  match q {
    QUnif(_, n) => if n >= self.sort { { ..self, sort: n + 1, } } else { self }
    _ => self
  }
}

///|
/// UnivGen.Supply.add_levels: make the supply fresh w.r.t. these levels.
pub fn Supply::add_levels(
  self : Supply,
  ls : @sorted_set.SortedSet[@kernel.Level],
) -> Supply {
  let mut s = self
  for l in ls {
    s = s.add_level(l)
  }
  s
}

///|
/// UnivGen.Supply.add_qvars
pub fn Supply::add_qvars(
  self : Supply,
  qs : @sorted_set.SortedSet[@kernel.QVar],
) -> Supply {
  let mut s = self
  for q in qs {
    s = s.add_qvar(q)
  }
  s
}

///|
/// UnivGen.globalize_context_set: unification levels cannot be declared in
/// the global environment. A monomorphic declaration replaces them with fresh
/// global levels: returns the substitution and applies it to the context.
pub fn globalize_context_set(
  subst~ : @sorted_map.SortedMap[@kernel.Level, @kernel.Level] = @sorted_map.SortedMap::empty(),
  ctx : @kernel.ContextSet,
) -> (@kernel.ContextSet, @sorted_map.SortedMap[@kernel.Level, @kernel.Level]) {
  let mut subst = subst
  for l in ctx.levels {
    if l.is_unif() && !subst.contains(l) {
      subst = subst.insert(l, @kernel.Level::make(new_univ_global()))
    }
  }
  // the unification levels of the constraints must be bound by the context
  // or [subst]
  let check = (l : @kernel.Level) => {
    if l.is_unif() && !subst.contains(l) {
      abort(
        "Anomaly: Unbound unification level " +
        l.to_string() +
        " in the constraints of a universe context.",
      )
    }
  }
  for c in ctx.constraints {
    check(c.left)
    check(c.right)
  }
  let mut ls = @sorted_set.SortedSet::empty()
  for l in ctx.levels {
    ls = ls.insert(subst.get(l).unwrap_or(l))
  }
  let csts = @kernel.subst_univs_constraints(
    @kernel.SortLevelSubst::of_levels(subst),
    ctx.constraints,
  )
  ({ levels: ls, constraints: csts, }, subst)
}

///|
/// UnivGen.globalize_section_context
pub fn globalize_section_context(
  subst~ : @sorted_map.SortedMap[@kernel.Level, @kernel.Level] = @sorted_map.SortedMap::empty(),
  uctx : @kernel.UContext,
) -> (@kernel.UContext, @sorted_map.SortedMap[@kernel.Level, @kernel.Level]) {
  let qs = uctx.instance.quals
  let us = uctx.instance.univs
  let mut levels = @sorted_set.SortedSet::empty()
  for u in us {
    levels = levels.insert(u)
  }
  let (ctx, subst) = globalize_context_set(subst~, {
    levels,
    constraints: uctx.constraints.univs,
  })
  let us = us.map(l => subst.get(l).unwrap_or(l))
  (
    @kernel.UContext::make(uctx.names, { quals: qs, univs: us, }, {
      elims: uctx.constraints.elims,
      univs: ctx.constraints,
    }),
    subst,
  )
}

///|
/// UnivGen.fresh_instance
pub fn fresh_instance(
  supply : Supply,
  auctx : @kernel.AbstractContext,
) -> (Supply, (@kernel.Instance, SortContextSet)) {
  let (qlen, ulen) = auctx.size()
  let mut supply = supply
  let qinst : Array[@kernel.QVar] = []
  for _ in 0..<qlen {
    let (s, q) = supply.fresh_qvar()
    supply = s
    qinst.push(q)
  }
  let uinst : Array[@kernel.Level] = []
  for _ in 0..<ulen {
    let (s, u) = supply.fresh_level()
    supply = s
    uinst.push(u)
  }
  let mut qctx = @sorted_set.SortedSet::empty()
  for q in qinst {
    qctx = qctx.insert(q)
  }
  let mut uctx = @sorted_set.SortedSet::empty()
  for u in uinst {
    uctx = uctx.insert(u)
  }
  let inst : @kernel.Instance = {
    quals: qinst.map(q => QVar(q)),
    univs: uinst,
  }
  (
    supply,
    (inst, { qvars: qctx, levels: uctx, csts: auctx.instantiate(inst), }),
  )
}

///|
/// UnivGen.existing_instance
pub fn existing_instance(
  loc? : @lib.Loc,
  gref~ : @kernel.GlobRef,
  auctx : @kernel.AbstractContext,
  inst : @kernel.Instance,
) -> (@kernel.Instance, SortContextSet) raise UniverseLengthMismatch {
  let actual = inst.length()
  let expect = auctx.size()
  if !@kernel.eq_sizes(actual, expect) {
    raise UniverseLengthMismatch(loc, { gref, actual, expect, })
  }
  (inst, { ..empty_sort_context, csts: auctx.instantiate(inst), })
}

///|
/// UnivGen.fresh_instance_from
pub fn fresh_instance_from(
  loc? : @lib.Loc,
  supply : Supply,
  ctx : @kernel.AbstractContext,
  names : (@kernel.GlobRef, @kernel.Instance)?,
) -> (Supply, (@kernel.Instance, SortContextSet)) raise UniverseLengthMismatch {
  match names {
    Some((gref, inst)) => (supply, existing_instance(loc?, gref~, ctx, inst))
    None => fresh_instance(supply, ctx)
  }
}

///|
fn fresh_global_instance_gen(
  loc? : @lib.Loc,
  names? : @kernel.Instance,
  supply : Supply,
  env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> (Supply, (@kernel.Instance, SortContextSet)) raise UniverseLengthMismatch {
  let auctx = env.universes_of_global(gr)
  let names = names.map(x => (gr, x))
  fresh_instance_from(loc?, supply, auctx, names)
}

///|
/// UnivGen.fresh_constant_instance
pub fn fresh_constant_instance(
  supply : Supply,
  env : @kernel.Env,
  c : @kernel.Constant,
) -> (Supply, ((@kernel.Constant, @kernel.Instance), SortContextSet)) {
  let (supply, (u, ctx)) = fresh_global_instance_gen(supply, env, ConstRef(c)) catch {
    _ => abort("fresh_constant_instance")
  }
  (supply, ((c, u), ctx))
}

///|
/// UnivGen.fresh_inductive_instance
pub fn fresh_inductive_instance(
  supply : Supply,
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> (Supply, ((@kernel.Inductive, @kernel.Instance), SortContextSet)) {
  let (supply, (u, ctx)) = fresh_global_instance_gen(supply, env, IndRef(ind)) catch {
    _ => abort("fresh_inductive_instance")
  }
  (supply, ((ind, u), ctx))
}

///|
/// UnivGen.fresh_constructor_instance
pub fn fresh_constructor_instance(
  supply : Supply,
  env : @kernel.Env,
  c : @kernel.Constructor,
) -> (Supply, ((@kernel.Constructor, @kernel.Instance), SortContextSet)) {
  let (supply, (u, ctx)) = fresh_global_instance_gen(
    supply,
    env,
    ConstructRef(c),
  ) catch {
    _ => abort("fresh_constructor_instance")
  }
  (supply, ((c, u), ctx))
}

///|
/// UnivGen.fresh_array_instance
pub fn fresh_array_instance(
  supply : Supply,
  _env : @kernel.Env,
) -> (Supply, (@kernel.Instance, SortContextSet)) {
  let auctx = @kernel.typ_univs(PT_array)
  fresh_instance(supply, auctx)
}

///|
/// UnivGen.fresh_global_instance
pub fn fresh_global_instance(
  loc? : @lib.Loc,
  names? : @kernel.Instance,
  supply : Supply,
  env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> (Supply, (@kernel.Constr, SortContextSet)) raise UniverseLengthMismatch {
  let (supply, (u, ctx)) = fresh_global_instance_gen(
    loc?,
    names?,
    supply,
    env,
    gr,
  )
  (supply, (@kernel.mk_ref(gr, u), ctx))
}

///|
/// UnivGen.constr_of_monomorphic_global: raises an error on polymorphic
/// constants/inductives (the constraints should be properly added to an evd,
/// see [Evd::fresh_global]).
pub fn constr_of_monomorphic_global(
  env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> @kernel.Constr raise @lib.UserError {
  if !env.is_polymorphic(gr) {
    let (_, (c, _)) = fresh_global_instance(Supply::empty(), env, gr) catch {
      _ => abort("constr_of_monomorphic_global")
    }
    c
  } else {
    let prgr = @library.Nametab::pr_global_env(
      @sorted_set.SortedSet::empty(),
      gr,
    ) catch {
      _ => gr.print()
    }
    @lib.user_err(
      @lib.str("globalization of polymorphic reference ") +
      prgr +
      @lib.str(" would forget universes."),
    )
  }
}

///|
/// UnivGen.fresh_sort_in_quality
pub fn fresh_sort_in_quality(
  supply : Supply,
  q : QualityOrSet,
) -> (Supply, (@kernel.Sort, SortContextSet)) {
  match q {
    Qual(QConstant(QSProp)) => (supply, (SProp, empty_sort_context))
    Qual(QConstant(QProp)) => (supply, (Prop, empty_sort_context))
    QSet => (supply, (Set, empty_sort_context))
    Qual(QGlobal(_) as q) => {
      let (supply, u) = supply.fresh_level()
      (
        supply,
        (
          @kernel.Sort::make(q, @kernel.Universe::make(u)),
          { ..empty_sort_context, levels: @sorted_set.SortedSet::singleton(u), },
        ),
      )
    }
    // Treat QVar as Type
    Qual(QConstant(QType)) | Qual(QVar(_)) => {
      let (supply, u) = supply.fresh_level()
      (
        supply,
        (
          @kernel.Sort::of_univ(@kernel.Universe::make(u)),
          { ..empty_sort_context, levels: @sorted_set.SortedSet::singleton(u), },
        ),
      )
    }
  }
}

///|
/// UnivGen.fresh_sort_context_instance
pub fn fresh_sort_context_instance(
  supply : Supply,
  ctx : SortContextSet,
) -> (Supply, (@kernel.SortLevelSubst, SortContextSet)) {
  let mut supply = supply
  let mut us = @sorted_set.SortedSet::empty()
  let mut usubst = @sorted_map.SortedMap::empty()
  for u in ctx.levels {
    let (s, u2) = supply.fresh_level()
    supply = s
    us = us.insert(u2)
    usubst = usubst.insert(u, u2)
  }
  let mut qs = @sorted_set.SortedSet::empty()
  let mut qsubst = @sorted_map.SortedMap::empty()
  for q in ctx.qvars {
    let (s, q2) = supply.fresh_qvar()
    supply = s
    qs = qs.insert(q2)
    qsubst = qsubst.insert(q, @kernel.Quality::QVar(q2))
  }
  let subst = @kernel.SortLevelSubst::make(qsubst, usubst)
  let csts = @kernel.subst_poly_constraints(subst, ctx.csts)
  (supply, (subst, { qvars: qs, levels: us, csts, }))
}
