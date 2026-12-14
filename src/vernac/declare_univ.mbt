// Port of vernac/declareUniv.ml (and .mli): declaration of global universe
// and sort names (commands `Universe`, `Sort`, `Constraint`), naming of the
// universes of monomorphic constants/inductives, and the summary of
// constraint sources.
//
// Deviations:
// - The exception [AlreadyDeclared of (string option * Id.t)] is the
//   suberror [AlreadyDeclared(String?, String)]; its printer is
//   registered in [fn init].
// - The private types [universe_source], [universe_name_decl],
//   [sort_source] and [sort_name_decl] are [DunvUniverseSource],
//   [DunvUniverseNameDecl], [DunvSortSource] and [DunvSortNameDecl]
//   (constructor names kept).
// - [Id.Map.fold] over the universe binders of [declare_univ_binders]
//   follows OCaml's [String.compare] order (MoonBit's [SortedMap[String]] is
//   length-first), so that names are pushed (and checked) in the same order.
// - [Sorts.ElimConstraint.t] has no kind component in the MoonBit kernel
//   (its only kind is [ElimTo]); the redundant-elimination warning prints the
//   kind as [Sorts.ElimConstraint.pr_kind ElimTo] does ("->").
// - [Option.get] on [None] (no section in [do_sort_poly], a level without a
//   name), [assert] failures and [CList] failures are aborts (anomalies).
// - The [lident list] and [sort_constraint_expr list] arguments of
//   [do_universe], [do_sort] and [do_constraint] are [Array]s of
//   [@lib.CAst[String]] / [@interp.SortConstraintExpr].
// - [constraint_sources] is [@list.List[(GlobRef, UnivConstraints)]], newest
//   first as upstream.

///|
/// DeclareUniv.AlreadyDeclared: [(object_kind, id)]. Also used by [Declare]
/// for constants, [DeclareInd] for inductives, etc.
pub(all) suberror AlreadyDeclared {
  AlreadyDeclared(String?, String)
}

///|
fn init {
  @lib.CErrors::register_handler(e => {
    match e {
      AlreadyDeclared(kind, id) =>
        Some(
          @lib.seq([
            @lib.pr_opt_no_spc(s => @lib.str(s) + @lib.spc(), kind),
            @lib.str(id),
            @lib.str(" already exists."),
          ]),
        )
      _ => None
    }
  })
}

///|
priv enum DunvUniverseSource {
  /// polymorphic universe, bound in a function (this will go away someday)
  BoundUniv
  /// global universe introduced by some global value
  QualifiedUniv(@kernel.DirPath)
  /// other global universe, todo merge with [QualifiedUniv []]
  UnqualifiedUniv
}

///|
type DunvUniverseNameDecl = (
  DunvUniverseSource,
  Array[(String, @kernel.UGlobal)],
)

///|
priv enum DunvSortSource {
  BoundQuality
  UnqualifiedQuality
}

///|
priv struct DunvSortNameDecl {
  /// global sort introduced by some global value
  sdecl_src : DunvSortSource
  sdecl_named : Array[(String, @kernel.Quality)]
}

///|
fn dunv_check_exists_universe(sp : @library.FullPath) -> Unit raise {
  if @library.Nametab::exists_universe(sp) {
    raise AlreadyDeclared(Some("Universe"), @library.basename(sp))
  } else {
    ()
  }
}

///|
fn dunv_qualify_univ(
  i : @library.Visibility,
  dp : @library.FullPath,
  src : DunvUniverseSource,
  id : String,
) -> (@library.Visibility, @library.FullPath) {
  match src {
    BoundUniv | UnqualifiedUniv => (i, @library.add_path_suffix(dp, id))
    QualifiedUniv(l) => {
      let path = @library.append_path(dp, l)
      (
        @library.map_visibility(n => n + l.ids.length(), i),
        @library.add_path_suffix(path, id),
      )
    }
  }
}

///|
fn dunv_do_univ_name(
  check~ : Bool,
  i : @library.Visibility,
  dp : @library.FullPath,
  src : DunvUniverseSource,
  idu : (String, @kernel.UGlobal),
) -> Unit raise {
  let (id, univ) = idu
  let (i, sp) = dunv_qualify_univ(i, dp, src, id)
  if check {
    dunv_check_exists_universe(sp)
  }
  @library.Nametab::push_universe(i, sp, univ)
}

///|
fn dunv_cache_univ_names(
  p : (@library.ObjectPrefix, DunvUniverseNameDecl),
) -> Unit raise {
  let (prefix, (src, univs)) = p
  let depth = @library.Lib::sections_depth()
  let dp = @library.path_pop_n_suffixes(depth, prefix.obj_path)
  for u in univs {
    dunv_do_univ_name(check=true, Until(1), dp, src, u)
  }
}

///|
fn dunv_load_univ_names(
  i : Int32,
  p : (@library.ObjectPrefix, DunvUniverseNameDecl),
) -> Unit raise {
  let (prefix, (src, univs)) = p
  for u in univs {
    dunv_do_univ_name(check=false, Until(i), prefix.obj_path, src, u)
  }
}

///|
fn dunv_open_univ_names(
  i : Int32,
  p : (@library.ObjectPrefix, DunvUniverseNameDecl),
) -> Unit raise {
  let (prefix, (src, univs)) = p
  for u in univs {
    dunv_do_univ_name(check=false, Exactly(i), prefix.obj_path, src, u)
  }
}

///|
fn dunv_discharge_univ_names(x : DunvUniverseNameDecl) -> DunvUniverseNameDecl? {
  match x.0 {
    BoundUniv => None
    QualifiedUniv(_) | UnqualifiedUniv => Some(x)
  }
}

///|
let dunv_input_univ_names_obj : (DunvUniverseNameDecl) -> @clib.Dyn = @library.declare_named_object_gen({
    ..@library.default_object("Global universe name state"),
    cache_function: dunv_cache_univ_names,
    load_function: dunv_load_univ_names,
    open_function: @library.filtered_open((i, p) => dunv_open_univ_names(i, p)),
    discharge_function: x => dunv_discharge_univ_names(x),
    classify_function: _ => Escape,
  },
)

///|
fn dunv_input_univ_names(
  src : DunvUniverseSource,
  l : Array[(String, @kernel.UGlobal)],
) -> Unit raise {
  if l.is_empty() {
    ()
  } else {
    @library.Lib::add_leaf(dunv_input_univ_names_obj((src, l)))
  }
}

///|
/// [invent_name prefix (named, cnt) u]: the first [u<i>] (i >= cnt) which is
/// neither in [named] nor an existing universe name under [prefix].
fn dunv_invent_name(
  prefix : @library.FullPath,
  aux : (@sorted_map.SortedMap[String, @kernel.Level], Int32),
  u : @kernel.Level,
) -> (String, (@sorted_map.SortedMap[String, @kernel.Level], Int32)) raise {
  let (named, cnt) = aux
  let mut i = cnt
  while true {
    let na = "u" + i.to_string()
    let sp = @library.add_path_suffix(prefix, na)
    if named.contains(na) || @library.Nametab::exists_universe(sp) {
      i = i + 1
    } else {
      return (na, (named.insert(na, u), i + 1))
    }
  }
  abort("unreachable")
}

///|
fn dunv_check_exists_sort(sp : @library.FullPath) -> Unit raise {
  if @library.quality.exists(sp) {
    raise AlreadyDeclared(Some("Sort"), @library.basename(sp))
  } else {
    ()
  }
}

///|
fn dunv_qualify_sort(
  i : @library.Visibility,
  dp : @library.FullPath,
  id : String,
) -> (@library.Visibility, @library.FullPath) {
  (i, @library.add_path_suffix(dp, id))
}

///|
fn dunv_do_sort_name(
  check~ : Bool,
  i : @library.Visibility,
  dp : @library.FullPath,
  idq : (String, @kernel.Quality),
) -> Unit raise {
  let (id, quality) = idq
  let (i, sp) = dunv_qualify_sort(i, dp, id)
  if check {
    dunv_check_exists_sort(sp)
  }
  @library.quality.push(i, sp, quality)
}

///|
fn dunv_cache_sort_names(
  p : (@library.ObjectPrefix, DunvSortNameDecl),
) -> Unit raise {
  let (prefix, decl) = p
  let depth = @library.Lib::sections_depth()
  let dp = @library.path_pop_n_suffixes(depth, prefix.obj_path)
  for q in decl.sdecl_named {
    dunv_do_sort_name(check=true, Until(1), dp, q)
  }
}

///|
fn dunv_load_sort_names(
  i : Int32,
  p : (@library.ObjectPrefix, DunvSortNameDecl),
) -> Unit raise {
  let (prefix, decl) = p
  for q in decl.sdecl_named {
    dunv_do_sort_name(check=false, Until(i), prefix.obj_path, q)
  }
}

///|
fn dunv_open_sort_names(
  i : Int32,
  p : (@library.ObjectPrefix, DunvSortNameDecl),
) -> Unit raise {
  let (prefix, decl) = p
  for q in decl.sdecl_named {
    dunv_do_sort_name(check=false, Exactly(i), prefix.obj_path, q)
  }
}

///|
fn dunv_discharge_sort_names(decl : DunvSortNameDecl) -> DunvSortNameDecl? {
  match decl.sdecl_src {
    BoundQuality => None
    UnqualifiedQuality => Some(decl)
  }
}

///|
let dunv_input_sort_names_obj : (DunvSortNameDecl) -> @clib.Dyn = @library.declare_named_object_gen({
    ..@library.default_object("Global sort name state"),
    cache_function: dunv_cache_sort_names,
    load_function: dunv_load_sort_names,
    open_function: @library.filtered_open((i, p) => dunv_open_sort_names(i, p)),
    discharge_function: x => dunv_discharge_sort_names(x),
    classify_function: _ => Escape,
  },
)

///|
fn dunv_input_sort_names(
  src : DunvSortSource,
  l : Array[(String, @kernel.Quality)],
) -> Unit raise {
  if l.is_empty() {
    ()
  } else {
    @library.Lib::add_leaf(
      dunv_input_sort_names_obj({ sdecl_src: src, sdecl_named: l, }),
    )
  }
}

///|
fn dunv_label_of(gr : @kernel.GlobRef) -> String raise {
  match gr {
    ConstRef(c) => c.get_label()
    IndRef(ind) => ind.mind.get_label()
    VarRef(id) => id
    ConstructRef(_) =>
      @lib.CErrors::anomaly(
        label="declare_univ_binders",
        @lib.str("declare_univ_binders on a constructor reference"),
      )
  }
}

///|
/// [Id.Map.bindings] in OCaml's [String.compare] order.
fn[V] dunv_id_map_bindings(
  m : @sorted_map.SortedMap[String, V],
) -> Array[(String, V)] {
  let l = m.to_array()
  l.sort_by((a, b) => @clib.CString::compare(a.0, b.0))
  l
}

///|
/// DeclareUniv.declare_univ_binders: internally used to declare names of
/// universes from monomorphic constants/inductives. Noop on polymorphic
/// references.
pub fn declare_univ_binders(
  gr : @kernel.GlobRef,
  entry : @engine.NamedUniversesEntry,
) -> Unit raise {
  let (univs, pl) = entry
  let l = dunv_label_of(gr)
  match univs {
    PolymorphicEntry(_) => ()
    MonomorphicEntry(ctx, _) => {
      let levels = ctx.levels
      let qs = pl.qbinders
      let pl = pl.ubinders
      if !qs.is_empty() {
        abort("Assertion failed: DeclareUniv.declare_univ_binders")
      }
      // First the explicitly named universes
      let mut named : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet::empty()
      let mut univs : @list.List[(String, @kernel.UGlobal)] = @list.List([])
      for b in dunv_id_map_bindings(pl) {
        let (id, univ) = b
        match univ.name() {
          None =>
            // having Prop/Set/Var as binders is nonsense, unification
            // levels are the ones that were not part of the entry
            if !univ.is_unif() {
              abort("Assertion failed: DeclareUniv.declare_univ_binders")
            }
          Some(gu) => univs = univs.prepend((id, gu))
        }
        named = named.insert(univ)
      }
      // then invent names for the rest
      let prefix = @library.add_path_suffix(
        @library.Lib::cwd_except_section(),
        l,
      )
      let mut aux = (pl, 0)
      for univ in levels.difference(named) {
        let (id, aux2) = dunv_invent_name(prefix, aux, univ)
        aux = aux2
        let gu = match univ.name() {
          Some(gu) => gu
          None => abort("Option.get")
        }
        univs = univs.prepend((id, gu))
      }
      dunv_input_univ_names(
        QualifiedUniv(@kernel.DirPath::make([l])),
        univs.to_array(),
      )
    }
  }
}

///|
/// DeclareUniv.name_mono_section_univs: internally used to name universes
/// associated with no particular constant in a section.
pub fn name_mono_section_univs(
  univs : @sorted_set.SortedSet[@kernel.Level],
) -> Unit raise {
  if univs.is_empty() {
    ()
  } else {
    let prefix = @library.Lib::cwd()
    let sections = @library.drop_dirpath_prefix(
      @library.dirpath_of_path(@library.Lib::cwd_except_section()),
      @library.dirpath_of_path(prefix),
    )
    let mut aux : (@sorted_map.SortedMap[String, @kernel.Level], Int32) = (
      @sorted_map.SortedMap::empty(),
      0,
    )
    let mut l : @list.List[(String, @kernel.UGlobal)] = @list.List([])
    for univ in univs {
      let (id, aux2) = dunv_invent_name(prefix, aux, univ)
      aux = aux2
      let gu = match univ.name() {
        Some(gu) => gu
        None => abort("Option.get")
      }
      l = l.prepend((id, gu))
    }
    dunv_input_univ_names(QualifiedUniv(sections), l.to_array())
  }
}

///|
/// DeclareUniv.do_universe: command [Universe].
pub fn do_universe(poly~ : Bool, l : Array[@lib.CAst[String]]) -> Unit raise {
  let in_section = @library.Lib::sections_are_opened()
  if poly && !in_section {
    @lib.CErrors::user_err(
      @lib.str("Cannot declare polymorphic universes outside sections."),
    )
  }
  let l = l.map(id => (id.v, @engine.new_univ_global()))
  let src = if poly { BoundUniv } else { UnqualifiedUniv }
  dunv_input_univ_names(src, l)
  if !poly {
    let mut levels : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet::empty()
    for p in l {
      levels = levels.insert(@kernel.Level::make(p.1))
    }
    @library.Global::push_context_set({
      levels,
      constraints: @sorted_set.SortedSet::empty(),
    })
  } else {
    let names = l.map(p => @kernel.Name::Name(p.0))
    let us = l.map(p => @kernel.Level::make(p.1))
    let ctx = @kernel.UContext::make(
      { quals: [], univs: names, },
      { quals: [], univs: us, },
      @kernel.empty_pconstraints,
    )
    @library.Global::push_section_context(ctx)
  }
}

///|
fn dunv_do_sort_mono(l : Array[@lib.CAst[String]]) -> Unit raise {
  let l = l.map(id => {
    let q = @library.Global::new_global_sort()
    (q, (id.v, @kernel.Quality::QGlobal(q)))
  })
  let src = UnqualifiedQuality
  dunv_input_sort_names(src, l.map(p => p.1))
}

///|
fn dunv_do_sort_poly(l : Array[@lib.CAst[String]]) -> Unit raise {
  let in_section = @library.Lib::sections_are_opened()
  if !in_section {
    @lib.CErrors::user_err(
      @lib.str("Cannot declare polymorphic sorts outside sections."),
    )
  }
  let n = match @kernel.sections_of_safe_env(@library.Global::safe_env()) {
    Some(sec) => sec.qvar_count()
    None => abort("Option.get")
  }
  let n = Ref(n)
  let new_sort = _id => {
    let x = n.val
    n.val = x + 1
    let q = @kernel.QVar::QSecvar(x)
    @kernel.Quality::QVar(q)
  }
  let l = l.map(id => (id.v, new_sort(id.v)))
  let src = BoundQuality
  dunv_input_sort_names(src, l)
  let names = l.map(p => @kernel.Name::Name(p.0))
  let qs = l.map(p => p.1)
  let ctx = @kernel.UContext::make(
    { quals: names, univs: [], },
    { quals: qs, univs: [], },
    @kernel.empty_pconstraints,
  )
  @library.Global::push_section_context(ctx)
}

///|
/// DeclareUniv.do_sort: command [Sort].
pub fn do_sort(poly~ : Bool, l : Array[@lib.CAst[String]]) -> Unit raise {
  if poly {
    dunv_do_sort_poly(l)
  } else {
    dunv_do_sort_mono(l)
  }
}

///|
let dunv_redundant_elim_warning : @lib.WarnMsg[@kernel.ElimConstraint] = @lib.CWarnings::create(
  name="redundant-elimination-constraint",
  q => {
    @lib.hov(
      1,
      @lib.str("Redundant elimination constraint: ") +
      @engine.pr_quality_with_global_universes(q.left) +
      @lib.spc() +
      // Sorts.ElimConstraint.pr_kind ElimTo
      @lib.str("->") +
      @lib.spc() +
      @engine.pr_quality_with_global_universes(q.right),
    )
  },
)

///|
/// DeclareUniv.do_constraint: command [Constraint].
pub fn do_constraint(
  poly~ : Bool,
  l : Array[@interp.SortConstraintExpr],
) -> Unit raise {
  let evd = @engine.EvarMap::from_env(@library.Global::env())
  let mut constraints = @kernel.empty_pconstraints
  for cst in l {
    match cst {
      UnivCst(cst) => {
        let cst = @interp.interp_univ_constraint(evd, cst)
        constraints = constraints.add_univ(cst)
      }
      ElimCst(cst) => {
        let cst = @interp.interp_elim_constraint(evd, cst)
        constraints = constraints.add_quality(cst)
      }
    }
  }
  let qcst = constraints.elims
  let ucst = constraints.univs
  let graph = @library.Global::elim_graph()
  let qcst = qcst.filter(q => {
    // this does not check redundancy of multiple new constraints
    let b = graph.check_constraint(q)
    if b {
      dunv_redundant_elim_warning.warn(q)
    }
    !b
  })
  if !poly {
    @library.Global::merge_elim_constraints(qcst)
    @library.Global::push_context_set({
      levels: @sorted_set.SortedSet::empty(),
      constraints: ucst,
    })
  } else {
    let uctx = @kernel.UContext::make(
      @kernel.empty_bound_names,
      @kernel.empty_instance,
      @kernel.PConstraints::make(qcst, ucst),
    )
    @library.Global::push_section_context(uctx)
  }
}

///|
let dunv_constraint_sources : Ref[
  @list.List[(@kernel.GlobRef, @sorted_set.SortedSet[@kernel.UnivConstraint])],
] = @library.Summary::ref_(name="univ constraint sources", @list.List([]))

///|
fn dunv_cache_constraint_source(
  x : (@kernel.GlobRef, @sorted_set.SortedSet[@kernel.UnivConstraint]),
) -> Unit {
  dunv_constraint_sources.val = dunv_constraint_sources.val.prepend(x)
}

///|
/// DeclareUniv.constraint_sources: the constraints associated to globrefs,
/// newest first.
pub fn constraint_sources() -> @list.List[
  (@kernel.GlobRef, @sorted_set.SortedSet[@kernel.UnivConstraint]),
] {
  dunv_constraint_sources.val
}

///|
let dunv_constraint_obj : (
  (@kernel.GlobRef, @sorted_set.SortedSet[@kernel.UnivConstraint]),
) -> @clib.Dyn = @library.declare_object({
  ..@library.default_object("univ constraint sources"),
  cache_function: x => dunv_cache_constraint_source(x),
  load_function: (_, c) => dunv_cache_constraint_source(c),
  discharge_function: x => Some(x),
  classify_function: _ => Escape,
})

///|
/// DeclareUniv.add_constraint_source.
// XXX this seems like it could be merged with declare_univ_binders
// main issue is the filtering or redundant constraints (needed for perf /
// smaller vo file sizes)
pub fn add_constraint_source(
  x : @kernel.GlobRef,
  ctx : @kernel.ContextSet,
) -> Unit raise {
  let csts = ctx.constraints
  if csts.is_empty() {
    ()
  } else {
    let v = (x, csts)
    @library.Lib::add_leaf(dunv_constraint_obj(v))
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(dunv_input_sort_names_obj)
  @clib.keep_alive(dunv_redundant_elim_warning)
}
