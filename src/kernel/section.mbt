// Port of kernel/section.ml: the kernel representation of open sections.

///|
pub(all) enum SectionEntry {
  SecDefinition(Constant)
  SecInductive(MutInd)
}

///|
pub struct Section[A] {
  /// Section surrounding the current one
  prev : Section[A]?
  /// Global declarations introduced in the section
  entries : @list.List[SectionEntry]
  /// Declarations local to the section, intended to be interleaved with
  /// global declarations
  context : NamedContext
  /// Global universes introduced in the section
  mono_universes : ContextSet
  /// Universes local to the section
  poly_universes : UContext
  /// All polymorphic universes, including from previous sections.
  all_poly_univs : Instance
  /// Are there polymorphic universes or constraints, including in previous
  /// sections.
  has_poly_univs : Bool
  /// Tells how to re-instantiate global declarations when they are
  /// generalized
  expand_info_map : ExpandInfo
  cooking_info_map : EntryMap[CookingInfo]
  custom : A
}

///|
pub fn[A] Section::depth(self : Section[A]) -> Int32 {
  1 +
  (match self.prev {
    None => 0
    Some(prev) => prev.depth()
  })
}

///|
pub fn[A] Section::has_poly_univs(self : Section[A]) -> Bool {
  self.has_poly_univs
}

///|
pub fn[A] Section::all_poly_univs(self : Section[A]) -> Instance {
  self.all_poly_univs
}

///|
pub fn[A] Section::qvar_count(self : Section[A]) -> Int32 {
  self.all_poly_univs.length().0
}

///|
pub fn[A] Section::custom(self : Section[A]) -> A {
  self.custom
}

///|
pub fn[A] Section::context(self : Section[A]) -> NamedContext {
  self.context
}

///|
pub fn[A] Section::map_custom(
  self : Section[A],
  f : (A) -> A raise?,
) -> Section[A] raise? {
  { ..self, custom: f(self.custom), }
}

///|
fn[A] add_emap(e : SectionEntry, v : A, m : EntryMap[A]) -> EntryMap[A] {
  match e {
    SecDefinition(con) => { ..m, consts: m.consts.insert(con, v), }
    SecInductive(ind) => { ..m, minds: m.minds.insert(ind, v), }
  }
}

///|
pub fn[A] Section::push_local_universe_context(
  self : Section[A],
  ctx : UContext,
) -> Section[A] {
  if ctx.is_empty() {
    self
  } else {
    {
      ..self,
      poly_universes: self.poly_universes.union(ctx),
      all_poly_univs: self.all_poly_univs.append(ctx.instance),
      has_poly_univs: true,
    }
  }
}

///|
pub fn[A] Section::is_polymorphic_univ(self : Section[A], u : Level) -> Bool {
  self.all_poly_univs.univs.contains(u)
}

///|
pub fn[A] Section::push_level_constraints(
  self : Section[A],
  uctx : ContextSet,
) -> Section[A] raise @lib.UserError {
  if self.has_poly_univs &&
    uctx.constraints
    .iter()
    .any(c => {
      self.is_polymorphic_univ(c.left) || self.is_polymorphic_univ(c.right)
    }) {
    @lib.user_err(
      @lib.str(
        "Cannot add monomorphic constraints which refer to section polymorphic universes.",
      ),
    )
  }
  { ..self, mono_universes: uctx.union(self.mono_universes), }
}

///|
pub fn[A] open_section(custom~ : A, prev : Section[A]?) -> Section[A] {
  {
    prev,
    context: @list.List([]),
    mono_universes: empty_context_set,
    poly_universes: empty_ucontext,
    all_poly_univs: match prev {
      None => empty_instance
      Some(sec) => sec.all_poly_univs
    },
    has_poly_univs: match prev {
      None => false
      Some(sec) => sec.has_poly_univs
    },
    entries: @list.List([]),
    expand_info_map: EntryMap::empty(),
    cooking_info_map: EntryMap::empty(),
    custom,
  }
}

///|
pub fn[A] close_section(
  sec : Section[A],
) -> (Section[A]?, @list.List[SectionEntry], ContextSet, A) {
  (sec.prev, sec.entries, sec.mono_universes, sec.custom)
}

///|
pub fn[A] Section::push_local(self : Section[A], d : NamedDecl) -> Section[A] {
  { ..self, context: self.context.prepend(d), }
}

///|
/// Only keep the part that is used by the declaration.
fn extract_hyps(
  vars : NamedContext,
  used : @sorted_set.SortedSet[String],
) -> NamedContext {
  vars.filter(d => used.contains(d.id()))
}

///|
fn[A] segment_of_entry(
  env : Env,
  e : SectionEntry,
  uctx : UContext,
  sec : Section[A],
) -> (CookingInfo, AbstrInstInfo) {
  let hyps = match e {
    SecDefinition(con) => env.lookup_constant(con).const_hyps
    SecInductive(mind) => env.lookup_mind(mind).mind_hyps
  }
  let hyps = named_context_vars(hyps)
  // [sec.context] are the named hypotheses, [hyps] the subset that is
  // declared by the global
  let ctx = extract_hyps(sec.context, hyps)
  // Add recursive calls: projections are recursively referring to the mind
  // they belong to
  let recursive = match e {
    SecDefinition(_) => None
    SecInductive(ind) => Some(ind)
  }
  make_cooking_info(recursive~, sec.expand_info_map, ctx, uctx)
}

///|
pub fn[A] Section::push_global(
  self : Section[A],
  env : Env,
  poly~ : Bool,
  e : SectionEntry,
) -> Section[A] raise @lib.UserError {
  if self.has_poly_univs && !poly {
    @lib.user_err(
      @lib.str(
        "Cannot add a universe monomorphic declaration when section polymorphic universes are present.",
      ),
    )
  }
  let (cooking_info, abstr_inst_info) = segment_of_entry(
    env,
    e,
    self.poly_universes,
    self,
  )
  {
    ..self,
    entries: self.entries.prepend(e),
    expand_info_map: add_emap(e, abstr_inst_info, self.expand_info_map),
    cooking_info_map: add_emap(e, cooking_info, self.cooking_info_map),
  }
}

///|
/// [Section.segment_of_constant]; [None] is OCaml's [Not_found] (the
/// constant was not declared in this section).
pub fn[A] Section::segment_of_constant_opt(
  self : Section[A],
  con : Constant,
) -> CookingInfo? {
  self.cooking_info_map.consts.get(con)
}

///|
/// [Section.segment_of_inductive]; [None] is OCaml's [Not_found].
pub fn[A] Section::segment_of_inductive_opt(
  self : Section[A],
  mind : MutInd,
) -> CookingInfo? {
  self.cooking_info_map.minds.get(mind)
}

///|
/// [Section.segment_of_constant] where [Not_found] is not caught.
pub fn[A] Section::segment_of_constant(
  self : Section[A],
  con : Constant,
) -> CookingInfo {
  match self.cooking_info_map.consts.get(con) {
    Some(i) => i
    None => abort("segment_of_constant: not found")
  }
}

///|
/// [Section.segment_of_inductive] where [Not_found] is not caught.
pub fn[A] Section::segment_of_inductive(
  self : Section[A],
  mind : MutInd,
) -> CookingInfo {
  match self.cooking_info_map.minds.get(mind) {
    Some(i) => i
    None => abort("segment_of_inductive: not found")
  }
}

///|
pub fn[A] Section::is_in_section(self : Section[A], gr : GlobRef) -> Bool {
  match gr {
    VarRef(id) => self.context.iter().any(d => d.id() == id)
    ConstRef(con) => self.expand_info_map.consts.contains(con)
    IndRef(ind) => self.expand_info_map.minds.contains(ind.mind)
    ConstructRef(c) => self.expand_info_map.minds.contains(c.ind.mind)
  }
}
