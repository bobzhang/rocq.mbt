// Port of vernac/search.ml (and search.mli): the search engine of the
// [Search], [SearchPattern] and [SearchRewrite] commands, and the
// [interface_search] of IDEs.
//
// Deviations:
// * [glob_search_item] is the abstract type [GlobSearchItem];
//   [glob_search_request] is [GlobSearchRequest]; [filter_function] and
//   [display_function] are [SearchFilterFunction] and
//   [SearchDisplayFunction] (raising closures: displaying prints global
//   references and terms, which may raise); [search_constraint] is
//   [SearchConstraint] with constructors [NamePattern], [TypePattern],
//   [SubTypePattern], [InModule], [IncludeBlacklist]; ['a coq_object] is
//   [CoqObject[A]].
// * [Str.regexp] (the regexps of [Name_Pattern]) is [SearchRegexp], a
//   private backtracking implementation of OCaml's [Str] syntax ([.], [*],
//   [+], [?], [[...]], [^], [$], [\|], [\(...\)], [\1]...[\9], [\b] and
//   [\] quoting) with [SearchRegexp::regexp] (= [Str.regexp], raising
//   [Failure] on a malformed expression) and [SearchRegexp::string_match]
//   (= [Str.string_match]). It works on Unicode characters where [Str]
//   works on bytes (only observable for non-ASCII identifiers matched by
//   [.] or character classes); word characters of [\b] are ASCII letters,
//   digits, [_] and the Latin-1 letters, as in [Str].
// * [SearchBlacklistArg] is the private enum [SearchBlacklistArg]
//   ([Pattern] / [Reference] are [BlacklistPattern] / [BlacklistReference])
//   and [SearchBlacklist] the table [search_blacklist] made by
//   [@library.make_table] (one [SortedSet] instead of the pair of sets; its
//   [elements] lists the patterns in [String.compare] order then the
//   references in [GlobRef.Set.elements] order, as upstream).
//   [Printer.pr_global] raising [Not_found] in the table printer aborts
//   (printers cannot raise).
// * [Heap.Functional(ConstrPriority)] is the private generic Braun heap
//   [SearchHeap], a port of clib/heap.ml's [Functional] with the compare
//   function passed explicitly.
// * [Decls.variable_kind] raising [Not_found] is caught as in OCaml;
//   [Decls.constant_kind], [Nametab] lookups and [pop_dirpath] propagate
//   their errors ([@library.NotFound], [Failure]) as upstream.

///|
/// [glob_search_item]
pub enum GlobSearchItem {
  GlobSearchSubPattern(
    GlobSearchWhere,
    Bool,
    @pretyping.ConstrPattern,
    @pretyping.SubtermCache?,
  )
  GlobSearchString(String)
  GlobSearchKind((Discharge, @interp.LogicalKind))
  GlobSearchFilter((@kernel.GlobRef) -> Bool raise)
}

///|
/// [make_search_item_sub_pattern where head pat]
pub fn make_search_item_sub_pattern(
  where_ : GlobSearchWhere,
  head : Bool,
  pat : @pretyping.ConstrPattern,
) -> GlobSearchItem {
  // only make a cache if we need one:
  let cache = if head { None } else { Some(@pretyping.make_subterm_cache()) }
  GlobSearchSubPattern(where_, head, pat, cache)
}

///|
/// [make_search_item_string s]
pub fn make_search_item_string(s : String) -> GlobSearchItem {
  GlobSearchString(s)
}

///|
/// [make_search_item_kind kind]
pub fn make_search_item_kind(
  kind : (Discharge, @interp.LogicalKind),
) -> GlobSearchItem {
  GlobSearchKind(kind)
}

///|
/// [make_search_item_filter filter]
pub fn make_search_item_filter(
  filter : (@kernel.GlobRef) -> Bool raise,
) -> GlobSearchItem {
  GlobSearchFilter(filter)
}

///|
/// [glob_search_request]
pub(all) enum GlobSearchRequest {
  GlobSearchLiteral(GlobSearchItem)
  GlobSearchDisjConj(@list.List[@list.List[(Bool, GlobSearchRequest)]])
}

///|
/// [filter_function]
pub type SearchFilterFunction = (
  @kernel.GlobRef,
  (Discharge, @interp.LogicalKind)?,
  @kernel.Env,
  @engine.EvarMap,
  @kernel.Constr,
) -> Bool raise

///|
/// [display_function]
pub type SearchDisplayFunction = (
  @kernel.GlobRef,
  (Discharge, @interp.LogicalKind)?,
  @kernel.Env,
  @engine.EvarMap,
  @kernel.Constr,
) -> Unit raise

// ---------------------------------------------------------------------------
// The search blacklist
// ---------------------------------------------------------------------------

///|
/// [SearchBlacklistArg.t]
#derive(Eq, Compare)
priv enum SearchBlacklistArg {
  BlacklistPattern(String)
  BlacklistReference(@kernel.GlobRef)
}

///|
fn search_blacklist_printer(v : SearchBlacklistArg) -> @lib.Pp {
  match v {
    BlacklistPattern(s) => @lib.quote(@lib.str(s))
    BlacklistReference(r) =>
      @printing.pr_global(r) catch {
        @library.NotFound => abort("Printer.pr_global: Not_found")
      }
  }
}

///|
fn search_blacklist_check_local_ref(
  local_ : @library.Locality,
  r : @kernel.GlobRef,
) -> Unit raise {
  match r {
    ConstRef(_) | ConstructRef(_) | IndRef(_) => ()
    VarRef(x) =>
      match local_ {
        Local => ()
        Export | SuperGlobal => {
          let local_ = if local_ is Export { "export" } else { "global" }
          @lib.user_err(
            @lib.str(x) +
            @lib.str(" cannot be added with locality ") +
            @lib.str(local_) +
            @lib.str("."),
          )
        }
      }
  }
}

///|
/// [SearchBlacklistArg.Set.elements]: the patterns ([String.Set], OCaml
/// order) then the references ([GlobRef.Set], an HMap: reverse order).
fn search_blacklist_elements(
  set : @sorted_set.SortedSet[SearchBlacklistArg],
) -> Array[SearchBlacklistArg] {
  let strs : Array[String] = []
  let refs : Array[SearchBlacklistArg] = []
  for v in set {
    match v {
      BlacklistPattern(s) => strs.push(s)
      BlacklistReference(_) => refs.push(v)
    }
  }
  strs.sort_by((a, b) => @clib.CString::compare(a, b))
  refs.rev_in_place()
  let res : Array[SearchBlacklistArg] = strs.map(s => BlacklistPattern(s))
  res.append(refs)
  res
}

///|
/// [SearchBlacklist = Goptions.MakeTable(SearchBlacklistArg)]
let search_blacklist : @library.Table[SearchBlacklistArg] = @library.make_table(
  {
    encode: (_env, v) => {
      match v {
        StringRefValue(s) => BlacklistPattern(s)
        QualidRefValue(qid) => {
          let r = @library.Nametab::global(qid)
          // Environ.QGlobRef.canonize is the identity
          BlacklistReference(r)
        }
      }
    },
    subst: (subs, v) => {
      match v {
        BlacklistPattern(_) => v
        BlacklistReference(r) => {
          let r_ = @library.subst_global_reference(subs, r)
          if physical_equal(r, r_) {
            v
          } else {
            BlacklistReference(r_)
          }
        }
      }
    },
    check_local: (local_, v) => {
      match v {
        BlacklistPattern(_) => ()
        BlacklistReference(r) => search_blacklist_check_local_ref(local_, r)
      }
    },
    discharge: v => v,
    printer: search_blacklist_printer,
    key: ["Search", "Blacklist"],
    title: "Current search blacklist : ",
    member_message: (s, b) => {
      @lib.str("Search blacklist does ") +
      (if b { @lib.mt() } else { @lib.str("not ") }) +
      @lib.str("include ") +
      search_blacklist_printer(s)
    },
  },
  elements=search_blacklist_elements,
)

///|
/// Option "Search Blacklist Locals".
let search_blacklist_locals : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Search", "Blacklist", "Locals"],
  value=true,
) catch {
  e =>
    abort(
      "Search: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

// The functions iter_constructors and iter_declarations implement the
// behavior needed for the Rocq searching commands. These functions take as
// first argument the procedure that will be called to treat each entry.
// This procedure receives the name of the object, the assumptions that will
// make it possible to print its type, and the constr term that represent its
// type.

///|
fn search_iter_constructors(
  indsp : @kernel.Inductive,
  u : @kernel.Instance,
  fn_ : SearchDisplayFunction,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  nconstr : Int32,
) -> Unit raise {
  for i in 1..<=nconstr {
    let typ = @kernel.type_of_constructor(
      { ind: indsp, idx: i, },
      u,
      @kernel.lookup_mind_specif(env, indsp),
    )
    fn_(ConstructRef({ ind: indsp, idx: i, }), None, env, sigma, typ)
  }
}

///|
/// [generic_search env sigma fn]: iterates over all hypothesis of the
/// environment and all known declarations.
pub fn generic_search(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  fn_ : SearchDisplayFunction,
) -> Unit raise {
  for d in env.named_context() {
    let id = d.id()
    let kind = Some((DoDischarge, @interp.variable_kind(id))) catch {
      @library.NotFound => None
    }
    fn_(VarRef(id), kind, env, sigma, d.get_type())
  }
  let search_constant = (c : @kernel.Constant, cb : @kernel.ConstantBody) => {
    let kind = @interp.constant_kind(env, c)
    fn_(ConstRef(c), Some((NoDischarge, kind)), env, sigma, cb.const_type)
  }
  let search_mind = (mind : @kernel.MutInd, mib : @kernel.MutualInductiveBody) => {
    for i, mip in mib.mind_packets {
      let ind : @kernel.Inductive = { mind, idx: i, }
      let u = @kernel.make_abstract_instance(
        @kernel.inductive_polymorphic_context(mib),
      )
      let typ = @kernel.type_of_inductive(
        @kernel.lookup_mind_specif(env, ind),
        u,
      )
      fn_(IndRef(ind), None, env, sigma, typ)
      let len = mip.mind_user_lc.length()
      search_iter_constructors(ind, u, fn_, env, sigma, len)
    }
  }
  env.fold_constants((c, cb, _) => search_constant(c, cb), ())
  env.fold_inductives((mind, mib, _) => search_mind(mind, mib), ())
}

// ---------------------------------------------------------------------------
// ConstrPriority: a preference on constrs. The priority is used to order
// search results and propose first results which are more likely to be
// relevant to the query.
// ---------------------------------------------------------------------------

///|
/// [ConstrPriority.t] (the priority is memoised here)
priv struct SearchConstrPriority {
  gref : @kernel.GlobRef
  qid : @library.Qualid
  kind : (Discharge, @interp.LogicalKind)?
  env : @kernel.Env
  sigma : @engine.EvarMap
  term : @kernel.Constr
  prio : Int32
}

///|
/// [ConstrPriority.size]: a measure of the size of a term
fn search_size(t : @kernel.Constr) -> Int32 {
  @kernel.fold_constr((s, t) => 1 + s + search_size(t), 0, t)
}

///|
/// [ConstrPriority.symbols]: the set of the "symbols" (definitions,
/// inductives, constructors) which appear in a term.
fn search_symbols(
  acc : @sorted_set.SortedSet[@kernel.GlobRef],
  t : @kernel.Constr,
) -> @sorted_set.SortedSet[@kernel.GlobRef] {
  match t {
    Const(c, _) => acc.insert(ConstRef(c))
    Ind(i, _) => acc.insert(IndRef(i))
    Construct(c, _) => acc.insert(ConstructRef(c))
    _ => @kernel.fold_constr(search_symbols, acc, t)
  }
}

///|
/// [ConstrPriority.num_symbols]
fn search_num_symbols(t : @kernel.Constr) -> Int32 {
  search_symbols(@sorted_set.SortedSet::empty(), t).length()
}

///|
/// [ConstrPriority.priority]
fn search_priority(_gref : @kernel.GlobRef, t : @kernel.Constr) -> Int32 {
  -(3 * search_num_symbols(t) + search_size(t))
}

///|
/// [ConstrPriority.compare]
fn search_priority_compare(
  v1 : SearchConstrPriority,
  v2 : SearchConstrPriority,
) -> Int32 {
  let c = v1.prio.compare(v2.prio)
  if c != 0 {
    c
  } else {
    @library.qualid_compare(v1.qid, v2.qid)
  }
}

///|
/// [Heap.Functional(X).t]: Braun trees, binary trees where
/// [size r <= size l <= size r + 1] for each node [Node (l, x, r)].
priv enum SearchHeap[T] {
  Leaf
  Node(SearchHeap[T], T, SearchHeap[T])
}

///|
fn[T] search_heap_add(
  cmp : (T, T) -> Int32,
  x : T,
  h : SearchHeap[T],
) -> SearchHeap[T] {
  match h {
    Leaf => Node(Leaf, x, Leaf)
    Node(l, y, r) =>
      if cmp(x, y) >= 0 {
        Node(search_heap_add(cmp, y, r), x, l)
      } else {
        Node(search_heap_add(cmp, x, r), y, l)
      }
  }
}

///|
fn[T] search_heap_extract(h : SearchHeap[T]) -> (T, SearchHeap[T]) {
  match h {
    Leaf => abort("Heap.extract")
    Node(Leaf, y, r) => {
      if !(r is Leaf) {
        abort("Heap.extract")
      }
      (y, Leaf)
    }
    Node(l, y, r) => {
      let (x, l) = search_heap_extract(l)
      (x, Node(r, y, l))
    }
  }
}

///|
fn[T] search_heap_is_above(
  cmp : (T, T) -> Int32,
  x : T,
  h : SearchHeap[T],
) -> Bool {
  match h {
    Leaf => true
    Node(_, y, _) => cmp(x, y) >= 0
  }
}

///|
fn[T] search_heap_replace_min(
  cmp : (T, T) -> Int32,
  x : T,
  h : SearchHeap[T],
) -> SearchHeap[T] {
  match h {
    Node(l, _, r) if search_heap_is_above(cmp, x, l) &&
      search_heap_is_above(cmp, x, r) => Node(l, x, r)
    Node(Node(_, lx, _) as l, _, r) if search_heap_is_above(cmp, lx, r) =>
      // lx <= x, rx necessarily
      Node(search_heap_replace_min(cmp, x, l), lx, r)
    Node(l, _, Node(_, rx, _) as r) =>
      // rx <= x, lx necessarily
      Node(l, rx, search_heap_replace_min(cmp, x, r))
    Leaf | Node(Leaf, _, _) | Node(_, _, Leaf) => abort("Heap.replace_min")
  }
}

///|
/// merges two Braun trees [l] and [r], with the assumption that
/// [size r <= size l <= size r + 1]
fn[T] search_heap_merge(
  cmp : (T, T) -> Int32,
  l : SearchHeap[T],
  r : SearchHeap[T],
) -> SearchHeap[T] {
  match (l, r) {
    (_, Leaf) => l
    (Node(ll, lx, lr), Node(_, ly, _)) =>
      if cmp(lx, ly) >= 0 {
        Node(r, lx, search_heap_merge(cmp, ll, lr))
      } else {
        let (x, l) = search_heap_extract(l)
        Node(search_heap_replace_min(cmp, x, r), ly, l)
      }
    (Leaf, _) => abort("Heap.merge") // contradicts the assumption
  }
}

///|
/// [prioritize_search iter fn]: iterates over the values of [iter] (seen as
/// a sequence of declarations), in a relevance order. This requires to
/// perform the entire iteration of [iter] before starting streaming.
pub fn prioritize_search(
  seq : (SearchDisplayFunction) -> Unit raise,
  fn_ : SearchDisplayFunction,
) -> Unit raise {
  let mut acc : SearchHeap[SearchConstrPriority] = Leaf
  let iter : SearchDisplayFunction = (gref, kind, env, sigma, t) => {
    let p = search_priority(gref, t)
    let qid = @library.Nametab::shortest_qualid_of_global(
      @sorted_set.SortedSet::empty(),
      gref,
    )
    acc = search_heap_add(
      search_priority_compare,
      { gref, qid, kind, env, sigma, term: t, prio: p, },
      acc,
    )
  }
  seq(iter)
  // iter_priority_queue
  let mut q = acc
  while q is Node(l, x, r) {
    fn_(x.gref, x.kind, x.env, x.sigma, x.term)
    q = search_heap_merge(search_priority_compare, l, r)
  }
}

// ---------------------------------------------------------------------------
// Filters
// ---------------------------------------------------------------------------

///|
/// This function tries to see whether the conclusion matches a pattern.
fn search_pattern_filter(
  pat : @pretyping.ConstrPattern,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> Bool raise {
  let typ = @engine.strip_outer_cast(sigma, typ)
  if @pretyping.is_matching(env, sigma, pat, typ) {
    true
  } else {
    match @engine.kind(sigma, typ) {
      Prod(_, _, typ) | LetIn(_, _, _, typ) =>
        search_pattern_filter(pat, env, sigma, typ)
      _ => false
    }
  }
}

///|
fn search_full_name_of_reference(
  ref_ : @kernel.GlobRef,
) -> String raise @library.NotFound {
  let (dir, id) = @library.repr_path(@library.Nametab::path_of_global(ref_))
  dir.to_string_ocaml() + "." + id
}

///|
fn search_is_local_ref(ref_ : @kernel.GlobRef) -> Bool {
  match ref_ {
    ConstRef(c) => is_local_constant(c)
    IndRef(_) | ConstructRef(_) | VarRef(_) => false
  }
}

///|
/// [blacklist_filter]: whether a reference is blacklisted.
pub fn blacklist_filter(
  ref_ : @kernel.GlobRef,
  _kind : (Discharge, @interp.LogicalKind)?,
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  _typ : @kernel.Constr,
) -> Bool raise {
  if (search_blacklist_locals.get)() && search_is_local_ref(ref_) {
    false
  } else {
    let name = search_full_name_of_reference(ref_)
    let is_not_bl = (str : String) => {
      !@clib.CString::string_contains(where_=name, what=str)
    }
    let bl = search_blacklist.v()
    !bl.contains(BlacklistReference(ref_)) &&
    bl.all(v => {
      match v {
        BlacklistPattern(s) => is_not_bl(s)
        BlacklistReference(_) => true
      }
    })
  }
}

///|
/// [module_filter mods]: whether a reference pertains or not to a set of
/// modules.
pub fn module_filter(
  mods : SearchRestriction[@list.List[@library.FullPath]],
) -> SearchFilterFunction {
  (ref_, _kind, _env, _sigma, _typ) => {
    let sp = @library.Nametab::path_of_global(ref_)
    let sl = @library.pop_dirpath(@library.dirpath_of_path(sp))
    let is_inside = (md : @library.FullPath) => {
      @library.is_dirpath_prefix_of(@library.dirpath_of_path(md), sl)
    }
    match mods {
      SearchOutside(mods) => mods.all(md => !is_inside(md))
      SearchInside(mods) => mods.is_empty() || mods.any(is_inside)
    }
  }
}

///|
fn search_name_of_reference(
  ref_ : @kernel.GlobRef,
) -> String raise @library.NotFound {
  @library.Nametab::basename_of_global(ref_)
}

///|
/// Option "Fuzzy Search".
let search_limit : @library.Getter[Int32] = @library.declare_int_option_and_ref(
  key=["Fuzzy", "Search"],
  value=2,
) catch {
  e =>
    abort(
      "Search: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
fn search_string_contains_upto(pattern~ : String, s : String) -> Bool {
  let limit = (search_limit.get)()
  // for small patterns, allowing edits produces bad results
  // [String.length]: the length in bytes
  if @clib.CString::byte_length(pattern) <= 4 || limit == 0 {
    @clib.CString::string_contains(where_=s, what=pattern)
  } else {
    let d = @clib.CString::edit_distance_substring(limit=limit + 1, pattern~, s)
    d <= limit
  }
}

///|
fn search_collect(
  env : @kernel.Env,
  hyps : @list.List[(@kernel.Env, @kernel.Constr)],
  typ : @kernel.Constr,
) -> (@list.List[(@kernel.Env, @kernel.Constr)], (@kernel.Env, @kernel.Constr)) {
  match typ {
    LetIn(na, b, t, c) =>
      search_collect(
        env.push_rel(LocalDef(na, b, t)),
        hyps.prepend((env, t)).prepend((env, b)),
        c,
      )
    Prod(na, t, c) =>
      search_collect(env.push_rel(LocalAssum(na, t)), hyps.prepend((env, t)), c)
    _ => (hyps, (env, typ))
  }
}

///|
/// [search_filter query]
pub fn search_filter(query : GlobSearchItem) -> SearchFilterFunction {
  (gr, kind, env, sigma, typ) => {
    match query {
      GlobSearchSubPattern(where_, head, pat, subterm_cache) => {
        let typl = match where_ {
          InHyp => search_collect(env, @list.List([]), typ).0
          InConcl => @list.List([search_collect(env, @list.List([]), typ).1])
          Anywhere =>
            if head {
              let (hyps, ccl) = search_collect(env, @list.List([]), typ)
              hyps.prepend(ccl)
            } else {
              @list.List([(env, typ)])
            }
        }
        let mut found = false
        for et in typl {
          let (env, typ) = et
          let b = if head {
            @pretyping.is_matching_head(env, sigma, pat, typ)
          } else {
            match subterm_cache {
              Some(cache) =>
                @pretyping.is_matching_appsubterm_cached(
                  cache, env, sigma, pat, typ,
                )
              None => abort("Option.get")
            }
          }
          if b {
            found = true
            break
          }
        }
        found
      }
      GlobSearchString(s) =>
        search_string_contains_upto(pattern=s, search_name_of_reference(gr))
      GlobSearchKind(k) =>
        match kind {
          None => false
          Some(k_) => k.0 == k_.0 && k.1 == k_.1
        }
      GlobSearchFilter(f) => f(gr)
    }
  }
}

// ---------------------------------------------------------------------------
// SearchPattern
// ---------------------------------------------------------------------------

///|
/// [search_pattern env sigma pat mods pr_search]
pub fn search_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : @pretyping.ConstrPattern,
  mods : SearchRestriction[@list.List[@library.FullPath]],
  pr_search : SearchDisplayFunction,
) -> Unit raise {
  let filter = (ref_, kind, env, sigma, typ) => {
    module_filter(mods)(ref_, kind, env, sigma, typ) &&
    search_pattern_filter(pat, env, sigma, typ) &&
    blacklist_filter(ref_, kind, env, sigma, typ)
  }
  let iter : SearchDisplayFunction = (ref_, kind, env, sigma, typ) => {
    if filter(ref_, kind, env, sigma, typ) {
      pr_search(ref_, kind, env, sigma, typ)
    }
  }
  generic_search(env, sigma, iter)
}

// ---------------------------------------------------------------------------
// SearchRewrite
// ---------------------------------------------------------------------------

///|
fn search_eq() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.type")
}

///|
fn search_rewrite_pat1(
  pat : @pretyping.ConstrPattern,
) -> @pretyping.ConstrPattern raise {
  PApp(PRef(search_eq()), [PMeta(None), pat, PMeta(None)])
}

///|
fn search_rewrite_pat2(
  pat : @pretyping.ConstrPattern,
) -> @pretyping.ConstrPattern raise {
  PApp(PRef(search_eq()), [PMeta(None), PMeta(None), pat])
}

///|
/// [search_rewrite env sigma pat mods pr_search]
pub fn search_rewrite(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : @pretyping.ConstrPattern,
  mods : SearchRestriction[@list.List[@library.FullPath]],
  pr_search : SearchDisplayFunction,
) -> Unit raise {
  let pat1 = search_rewrite_pat1(pat)
  let pat2 = search_rewrite_pat2(pat)
  let filter = (ref_, kind, env, sigma, typ) => {
    module_filter(mods)(ref_, kind, env, sigma, typ) &&
    (
      search_pattern_filter(pat1, env, sigma, typ) ||
      search_pattern_filter(pat2, env, sigma, typ)
    ) &&
    blacklist_filter(ref_, kind, env, sigma, typ)
  }
  let iter : SearchDisplayFunction = (ref_, kind, env, sigma, typ) => {
    if filter(ref_, kind, env, sigma, typ) {
      pr_search(ref_, kind, env, sigma, typ)
    }
  }
  generic_search(env, sigma, iter)
}

// ---------------------------------------------------------------------------
// Search
// ---------------------------------------------------------------------------

///|
fn search_aux(
  req : GlobSearchRequest,
  ref_ : @kernel.GlobRef,
  kind : (Discharge, @interp.LogicalKind)?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> Bool raise {
  match req {
    GlobSearchLiteral(i) => search_filter(i)(ref_, kind, env, sigma, typ)
    GlobSearchDisjConj(l) => {
      for conj in l {
        let mut all = true
        for bs in conj {
          if !search_aux_(bs, ref_, kind, env, sigma, typ) {
            all = false
            break
          }
        }
        if all {
          return true
        }
      }
      false
    }
  }
}

///|
fn search_aux_(
  bs : (Bool, GlobSearchRequest),
  ref_ : @kernel.GlobRef,
  kind : (Discharge, @interp.LogicalKind)?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> Bool raise {
  let (b, s) = bs
  let r = search_aux(s, ref_, kind, env, sigma, typ)
  if b {
    r
  } else {
    !r
  }
}

///|
/// [search env sigma items mods pr_search]
pub fn search(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  items : @list.List[(Bool, GlobSearchRequest)],
  mods : SearchRestriction[@list.List[@library.FullPath]],
  pr_search : SearchDisplayFunction,
) -> Unit raise {
  let filter = (ref_, kind, env, sigma, typ) => {
    if !(module_filter(mods)(ref_, kind, env, sigma, typ) &&
      blacklist_filter(ref_, kind, env, sigma, typ)) {
      return false
    }
    for item in items {
      if !search_aux_(item, ref_, kind, env, sigma, typ) {
        return false
      }
    }
    true
  }
  let iter : SearchDisplayFunction = (ref_, kind, env, sigma, typ) => {
    if filter(ref_, kind, env, sigma, typ) {
      pr_search(ref_, kind, env, sigma, typ)
    }
  }
  generic_search(env, sigma, iter)
}

// ---------------------------------------------------------------------------
// Interface search
// ---------------------------------------------------------------------------

///|
/// [search_constraint]
pub(all) enum SearchConstraint {
  /// Whether the name satisfies a regexp (uses Ocaml Str syntax)
  NamePattern(SearchRegexp)
  /// Whether the object type satisfies a pattern
  TypePattern(@pretyping.ConstrPattern)
  /// Whether some subtype of object type satisfies a pattern
  SubTypePattern(@pretyping.ConstrPattern)
  /// Whether the object pertains to a module
  InModule(@library.FullPath)
  /// Bypass the Search blacklist
  IncludeBlacklist
}

///|
/// ['a coq_object]
pub(all) struct CoqObject[A] {
  coq_object_prefix : @list.List[String]
  coq_object_qualid : @list.List[String]
  coq_object_object : A
}

///|
/// [interface_search env sigma flags]
pub fn interface_search(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : @list.List[(SearchConstraint, Bool)],
) -> @list.List[CoqObject[@kernel.Constr]] raise {
  // extract_flags
  let mut name : @list.List[(SearchRegexp, Bool)] = @list.List([])
  let mut tpe : @list.List[(@pretyping.ConstrPattern, Bool)] = @list.List([])
  let mut subtpe : @list.List[(@pretyping.ConstrPattern, Bool)] = @list.List([])
  let mut mods : @list.List[(@library.FullPath, Bool)] = @list.List([])
  let mut blacklist = false
  for fb in flags {
    let (f, b) = fb
    match f {
      NamePattern(regexp) => name = name.prepend((regexp, b))
      TypePattern(pat) => tpe = tpe.prepend((pat, b))
      SubTypePattern(pat) => subtpe = subtpe.prepend((pat, b))
      InModule(id) => mods = mods.prepend((id, b))
      IncludeBlacklist => blacklist = b
    }
  }
  let filter_function = (ref_, kind, env, sigma, constr) => {
    let id = @library.Nametab::basename_of_global(ref_)
    let path = @library.pop_dirpath(
      @library.dirpath_of_path(@library.Nametab::path_of_global(ref_)),
    )
    let toggle = (x : Bool, b : Bool) => if x { b } else { !b }
    let match_name = (rf : (SearchRegexp, Bool)) => {
      toggle(rf.0.string_match(id, 0), rf.1)
    }
    let match_type = (pf : (@pretyping.ConstrPattern, Bool)) => {
      toggle(@pretyping.is_matching(env, sigma, pf.0, constr), pf.1)
    }
    let match_subtype = (pf : (@pretyping.ConstrPattern, Bool)) => {
      toggle(
        @pretyping.is_matching_appsubterm(
          closed=false,
          env,
          sigma,
          pf.0,
          constr,
        ),
        pf.1,
      )
    }
    let match_module = (mf : (@library.FullPath, Bool)) => {
      toggle(
        @library.is_dirpath_prefix_of(@library.dirpath_of_path(mf.0), path),
        mf.1,
      )
    }
    name.all(match_name) &&
    tpe.all(match_type) &&
    subtpe.all(match_subtype) &&
    mods.all(match_module) &&
    (blacklist || blacklist_filter(ref_, kind, env, sigma, constr))
  }
  let mut ans : @list.List[CoqObject[@kernel.Constr]] = @list.List([])
  let print_function = (
    ref_ : @kernel.GlobRef,
    _env : @kernel.Env,
    _sigma : @engine.EvarMap,
    constr : @kernel.Constr,
  ) => {
    // DirPath.repr: innermost first
    let fullpath = @list.List(
      @library.Nametab::dirpath_of_global(ref_).ids.rev(),
    )
    let qualid = @library.Nametab::shortest_qualid_of_global(
      @sorted_set.SortedSet::empty(),
      ref_,
    )
    let (shortpath, basename) = @library.repr_qualid(qualid)
    let shortpath = @list.List(shortpath.ids.rev())
    // [shortpath] is a suffix of [fullpath] and we're looking for the
    // missing prefix
    let (prefix, qualid) = search_prefix(
      fullpath,
      shortpath,
      @list.List([basename]),
    )
    let answer = {
      coq_object_prefix: prefix,
      coq_object_qualid: qualid,
      coq_object_object: constr,
    }
    ans = ans.prepend(answer)
  }
  let iter : SearchDisplayFunction = (ref_, kind, env, sigma, typ) => {
    if filter_function(ref_, kind, env, sigma, typ) {
      print_function(ref_, env, sigma, typ)
    }
  }
  generic_search(env, sigma, iter)
  ans
}

///|
fn search_prefix(
  full : @list.List[String],
  short : @list.List[String],
  accu : @list.List[String],
) -> (@list.List[String], @list.List[String]) {
  match (full, short) {
    (_, Empty) => (full.rev(), accu)
    (More(_, tail=full), More(m, tail=short)) =>
      search_prefix(full, short, accu.prepend(m))
    _ => abort("Search.interface_search: assertion failed")
  }
}

// ---------------------------------------------------------------------------
// [Str] regular expressions (OCaml's str library syntax)
// ---------------------------------------------------------------------------

///|
/// The abstract syntax of a [Str] regular expression.
priv enum SearchRe {
  ReChar(Char)
  ReClass(Array[(Char, Char)], Bool) // ranges, complemented
  ReAny // [.]: any character but newline
  ReBol
  ReEol
  ReWordBoundary
  ReSeq(Array[SearchRe])
  ReAlt(Array[SearchRe])
  ReGroup(Int32, SearchRe)
  ReRefGroup(Int32)
  ReStar(SearchRe)
  RePlus(SearchRe)
  ReOpt(SearchRe)
}

///|
/// [Str.regexp]
pub struct SearchRegexp {
  priv re : SearchRe
  priv ngroups : Int32
}

///|
priv struct SearchReParser {
  s : Array[Char]
  mut ngroups : Int32
}

///|
/// [Str.regexp s]: compiles a regular expression in [Str] syntax.
pub fn SearchRegexp::regexp(s : String) -> SearchRegexp raise Failure {
  let p : SearchReParser = { s: s.to_array(), ngroups: 0, }
  let (r, j) = search_re_parse_alt(p, 0)
  if j < p.s.length() {
    // [\)] without matching [\(]
    raise Failure("\\) unmatched in regular expression")
  }
  { re: r, ngroups: p.ngroups, }
}

///|
/// regexp1: alternatives separated by [\|]
fn search_re_parse_alt(
  p : SearchReParser,
  i : Int32,
) -> (SearchRe, Int32) raise Failure {
  let alts : Array[SearchRe] = []
  let mut i = i
  while true {
    let (r, j) = search_re_parse_seq(p, i)
    alts.push(r)
    if j + 1 < p.s.length() && p.s[j] == '\\' && p.s[j + 1] == '|' {
      i = j + 2
    } else {
      i = j
      break
    }
  }
  if alts.length() == 1 {
    (alts[0], i)
  } else {
    (ReAlt(alts), i)
  }
}

///|
/// regexp2: a sequence, up to [\|], [\)] or the end
fn search_re_parse_seq(
  p : SearchReParser,
  i : Int32,
) -> (SearchRe, Int32) raise Failure {
  let seq : Array[SearchRe] = []
  let mut i = i
  let len = p.s.length()
  while i < len &&
        !(p.s[i] == '\\' &&
        i + 1 < len &&
        (p.s[i + 1] == '|' || p.s[i + 1] == ')')) {
    let (r, j) = search_re_parse_atom(p, i)
    // regexp3cont: postfix operators
    let mut r = r
    let mut j = j
    while j < len {
      match p.s[j] {
        '*' => r = ReStar(r)
        '+' => r = RePlus(r)
        '?' => r = ReOpt(r)
        _ => break
      }
      j = j + 1
    }
    seq.push(r)
    i = j
  }
  (ReSeq(seq), i)
}

///|
/// regexp4: an atom
fn search_re_parse_atom(
  p : SearchReParser,
  i : Int32,
) -> (SearchRe, Int32) raise Failure {
  let len = p.s.length()
  match p.s[i] {
    '.' => (ReAny, i + 1)
    '^' => (ReBol, i + 1)
    '$' => (ReEol, i + 1)
    '[' => search_re_parse_class(p, i + 1)
    '\\' =>
      if i + 1 >= len {
        (ReChar('\\'), i + 1)
      } else {
        let c = p.s[i + 1]
        match c {
          '(' => {
            p.ngroups = p.ngroups + 1
            let n = p.ngroups
            let (r, j) = search_re_parse_alt(p, i + 2)
            if j + 1 < len && p.s[j] == '\\' && p.s[j + 1] == ')' {
              (ReGroup(n, r), j + 2)
            } else {
              raise Failure("\\( group not closed by \\)")
            }
          }
          '1'..<='9' => (ReRefGroup(c.to_int() - '0'.to_int()), i + 2)
          'b' => (ReWordBoundary, i + 2)
          _ => (ReChar(c), i + 2)
        }
      }
    c => (ReChar(c), i + 1)
  }
}

///|
/// A character class, after its opening bracket.
fn search_re_parse_class(
  p : SearchReParser,
  i : Int32,
) -> (SearchRe, Int32) raise Failure {
  let len = p.s.length()
  let mut i = i
  let complement = i < len && p.s[i] == '^'
  if complement {
    i = i + 1
  }
  let ranges : Array[(Char, Char)] = []
  let mut first = true
  while true {
    if i >= len {
      raise Failure("[ class not closed by ]")
    }
    let c = p.s[i]
    if c == ']' && !first {
      i = i + 1
      break
    }
    first = false
    if i + 2 < len && p.s[i + 1] == '-' && p.s[i + 2] != ']' {
      ranges.push((c, p.s[i + 2]))
      i = i + 3
    } else {
      ranges.push((c, c))
      i = i + 1
    }
  }
  (ReClass(ranges, complement), i)
}

///|
fn search_re_is_word_char(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') ||
  c == '_' ||
  (
    c.to_int() >= 0xC0 &&
    c.to_int() <= 0xFF &&
    c.to_int() != 0xD7 &&
    c.to_int() != 0xF7
  )
}

///|
/// Backtracking matcher: does [re] match [s] at [i], with the rest of the
/// expression matching from the end position (continuation [k])?
fn search_re_match(
  re : SearchRe,
  s : Array[Char],
  i : Int32,
  groups : Array[(Int32, Int32)],
  k : (Int32) -> Bool,
) -> Bool {
  let len = s.length()
  match re {
    ReChar(c) => i < len && s[i] == c && k(i + 1)
    ReAny => i < len && s[i] != '\n' && k(i + 1)
    ReClass(ranges, complement) =>
      i < len &&
      ({
        let c = s[i]
        let mut inside = false
        for r in ranges {
          if c >= r.0 && c <= r.1 {
            inside = true
            break
          }
        }
        inside != complement
      }) &&
      k(i + 1)
    ReBol => (i == 0 || s[i - 1] == '\n') && k(i)
    ReEol => (i == len || s[i] == '\n') && k(i)
    ReWordBoundary => {
      let before = i > 0 && search_re_is_word_char(s[i - 1])
      let after = i < len && search_re_is_word_char(s[i])
      before != after && k(i)
    }
    ReSeq(rs) => search_re_match_seq(rs, 0, s, i, groups, k)
    ReAlt(rs) => {
      for r in rs {
        if search_re_match(r, s, i, groups, k) {
          return true
        }
      }
      false
    }
    ReGroup(n, r) =>
      search_re_match(r, s, i, groups, j => {
        let old = groups[n]
        groups[n] = (i, j)
        if k(j) {
          true
        } else {
          groups[n] = old
          false
        }
      })
    ReRefGroup(n) =>
      if n >= groups.length() {
        false
      } else {
        let (b, e) = groups[n]
        if b < 0 {
          false
        } else {
          let l = e - b
          if i + l > len {
            false
          } else {
            let mut ok = true
            for d in 0..<l {
              if s[b + d] != s[i + d] {
                ok = false
                break
              }
            }
            ok && k(i + l)
          }
        }
      }
    ReStar(r) => search_re_match_star(r, s, i, groups, k)
    RePlus(r) =>
      search_re_match(r, s, i, groups, j => {
        search_re_match_star(r, s, j, groups, k)
      })
    ReOpt(r) => search_re_match(r, s, i, groups, k) || k(i)
  }
}

///|
fn search_re_match_star(
  r : SearchRe,
  s : Array[Char],
  i : Int32,
  groups : Array[(Int32, Int32)],
  k : (Int32) -> Bool,
) -> Bool {
  // greedy; an iteration matching the empty string stops the loop
  search_re_match(r, s, i, groups, j => {
    j != i && search_re_match_star(r, s, j, groups, k)
  }) ||
  k(i)
}

///|
fn search_re_match_seq(
  rs : Array[SearchRe],
  idx : Int32,
  s : Array[Char],
  i : Int32,
  groups : Array[(Int32, Int32)],
  k : (Int32) -> Bool,
) -> Bool {
  if idx >= rs.length() {
    k(i)
  } else {
    search_re_match(rs[idx], s, i, groups, j => {
      search_re_match_seq(rs, idx + 1, s, j, groups, k)
    })
  }
}

///|
/// [Str.string_match r s start]: whether [r] matches a prefix of the
/// suffix of [s] starting at [start].
pub fn SearchRegexp::string_match(
  self : SearchRegexp,
  s : String,
  start : Int32,
) -> Bool {
  let chars = s.to_array()
  let groups : Array[(Int32, Int32)] = Array::make(self.ngroups + 1, (-1, -1))
  search_re_match(self.re, chars, start, groups, _ => true)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(search_blacklist)
  @clib.keep_alive(search_blacklist_locals)
  @clib.keep_alive(search_limit)
}
