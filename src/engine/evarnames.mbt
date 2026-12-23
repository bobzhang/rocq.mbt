// Port of engine/evarnames.ml: qualified evar names.

///|
let generate_goal_names_getter : Ref[@library.Getter[Bool]?] = Ref(None)

///|
/// Evarnames.generate_goal_names: whether the [Generate Goal Names] option is
/// enabled.
pub fn generate_goal_names() -> Bool {
  match generate_goal_names_getter.val {
    Some(g) => (g.get)()
    None => false
  }
}

///|
/// Declares the option (called by init_order.mbt).
fn init_evarnames() -> Unit {
  generate_goal_names_getter.val = Some(
    @library.declare_bool_option_and_ref(
      key=["Generate", "Goal", "Names"],
      value=false,
    ) catch {
      _ => abort("declaring Generate Goal Names")
    },
  )
}

///|
/// Internal representation of qualified evar names.
/// Example: "x.y.z" is represented as [{ basename: "z"; path: ["y"; "x"] }]
/// (innermost first, as OCaml's [DirPath.repr]).
priv struct EvarQualid {
  basename : String
  path : @list.List[String]
}

///|
fn EvarQualid::make(qid : @library.Qualid) -> EvarQualid {
  let (dp, id) = @library.repr_qualid(qid)
  // The kernel DirPath is outermost-first, the OCaml repr innermost-first.
  { basename: id, path: list_of_array(dp.ids.rev()), }
}

///|
fn EvarQualid::repr(self : EvarQualid) -> @library.FullPath {
  @library.make_path(
    @kernel.DirPath::make(self.path.to_array().rev()),
    self.basename,
  )
}

///|
/// A reversed trie for evar name resolution. For code deduplication reasons,
/// the root is also a node with an empty value.
///
/// Example: given evars "true.A" (?X1), "true.A" (?X2) and "false.A" (?X3),
/// the trie is [{ A -> { true (?X1, ?X2), false (?X3) } }]. A qualified name
/// is unambiguous iff its node has a single value.
priv struct NameResolution {
  value : @sorted_set.SortedSet[Int32]
  children : @sorted_map.SortedMap[String, NameResolution]
}

///|
let name_resolution_empty : NameResolution = {
  value: @sorted_set.SortedSet::empty(),
  children: @sorted_map.SortedMap::empty(),
}

///|
fn NameResolution::is_empty(self : NameResolution) -> Bool {
  self.value.is_empty() && self.children.is_empty()
}

///|
fn NameResolution::add_path(
  self : NameResolution,
  path : @list.List[String],
  ev : Int32,
) -> NameResolution {
  match path {
    More(segment, tail=rest) => {
      let child = match self.children.get(segment) {
        Some(child) => child.add_path(rest, ev)
        None =>
          {
            value: @sorted_set.SortedSet::singleton(ev),
            children: @sorted_map.SortedMap::empty(),
          }
      }
      { ..self, children: self.children.insert(segment, child), }
    }
    Empty => { ..self, value: self.value.insert(ev), }
  }
}

///|
/// Adds a new binding for the evar at the shortest unambiguous suffix of the
/// given qualified name, if possible. If there is no such suffix, creates an
/// ambiguous node.
fn NameResolution::add(
  self : NameResolution,
  q : EvarQualid,
  ev : Int32,
) -> NameResolution {
  self.add_path(q.path.prepend(q.basename), ev)
}

///|
fn NameResolution::transfer_path(
  self : NameResolution,
  path : @list.List[String],
  ev : Int32,
  ev2 : Int32,
) -> NameResolution {
  match path {
    More(segment, tail=rest) =>
      match self.children.get(segment) {
        Some(child) =>
          {
            ..self,
            children: self.children.insert(
              segment,
              child.transfer_path(rest, ev, ev2),
            ),
          }
        None => self
      }
    Empty => { ..self, value: self.value.remove(ev).insert(ev2), }
  }
}

///|
/// Transfers the qualified name of the first evar to the second evar.
fn NameResolution::transfer(
  self : NameResolution,
  q : EvarQualid,
  ev : Int32,
  ev2 : Int32,
) -> NameResolution {
  self.transfer_path(q.path.prepend(q.basename), ev, ev2)
}

///|
/// Returns the shortest unambiguous name of the given qualified name, or
/// [None] (OCaml: [Not_found]) if the evar is not present at a suffix of the
/// qualified name.
fn NameResolution::shortest_name(
  self : NameResolution,
  q : EvarQualid,
  ev : Int32,
) -> EvarQualid? {
  let acc : Array[String] = []
  let mut node = self
  let mut path = q.path.prepend(q.basename)
  while !node.value.contains(ev) {
    match path {
      More(segment, tail=rest) => {
        acc.push(segment)
        match node.children.get(segment) {
          Some(n) => node = n
          None => return None
        }
        path = rest
      }
      Empty => return None
    }
  }
  if acc.length() == 0 {
    abort("NameResolution.shortest_name")
  }
  let basename = acc[0]
  acc.remove(0) |> ignore
  Some({ basename, path: list_of_array(acc), })
}

///|
/// Returns the set of bindings for the given qualified name.
fn NameResolution::find(
  self : NameResolution,
  q : EvarQualid,
) -> @sorted_set.SortedSet[Int32] {
  let mut node = self
  for segment in q.path.prepend(q.basename) {
    match node.children.get(segment) {
      Some(n) => node = n
      None => return @sorted_set.SortedSet::empty()
    }
  }
  node.value
}

///|
fn NameResolution::remove_path(
  self : NameResolution,
  path : @list.List[String],
  ev : Int32,
) -> NameResolution? {
  match path {
    More(segment, tail=rest) => {
      let children = match self.children.get(segment) {
        Some(child) =>
          match child.remove_path(rest, ev) {
            Some(c) => self.children.insert(segment, c)
            None => self.children.remove(segment)
          }
        None => self.children.remove(segment)
      }
      let node = { ..self, children, }
      // Prune empty nodes.
      if node.is_empty() {
        None
      } else {
        Some(node)
      }
    }
    Empty => {
      let node = { ..self, value: self.value.remove(ev), }
      if node.is_empty() {
        None
      } else {
        Some(node)
      }
    }
  }
}

///|
/// Removes the qualified name of the given evar from name resolution.
fn NameResolution::remove(
  self : NameResolution,
  q : EvarQualid,
  ev : Int32,
) -> NameResolution {
  match self.remove_path(q.path.prepend(q.basename), ev) {
    Some(t) => t
    None => name_resolution_empty
  }
}

///|
/// Returns true if there exists a binding that has the given basename.
fn NameResolution::mem_basename(
  self : NameResolution,
  basename : String,
) -> Bool {
  self.children.contains(basename)
}

///|
/// Evarnames.t: an evar name map.
struct EvarNames {
  /// Map from evar to basename.
  basename_map : @sorted_map.SortedMap[Int32, String]
  /// Trie for resolving qualified names to evars.
  name_resolution : NameResolution
  /// Fresh basename generator (to support [refine ?[?A]])
  fresh_gen : Fresh
  /// Map from evar to its parent, if any.
  parent_map : @sorted_map.SortedMap[Int32, Int32]
  /// Map from an evar to its children that are pending. Essentially the
  /// reverse of [parent_map].
  children_map : @sorted_map.SortedMap[Int32, @sorted_set.SortedSet[Int32]]
  /// Set of evars marked for removal, and thus unfocusable, whose names are
  /// still used as the parent of an open goal.
  removed_evars : @sorted_set.SortedSet[Int32]
}

///|
/// Evarnames.empty
pub let evar_names_empty : EvarNames = {
  basename_map: @sorted_map.SortedMap::empty(),
  name_resolution: name_resolution_empty,
  fresh_gen: fresh_empty,
  parent_map: @sorted_map.SortedMap::empty(),
  children_map: @sorted_map.SortedMap::empty(),
  removed_evars: @sorted_set.SortedSet::empty(),
}

///|
/// Evarnames.empty
pub fn EvarNames::empty() -> EvarNames {
  evar_names_empty
}

///|
/// Returns the absolute path of [ev], obtained by following the
/// [parent_map].
fn EvarNames::path(self : EvarNames, ev : Int32) -> @list.List[String] {
  let acc : Array[String] = []
  let mut ev = ev
  while true {
    match self.parent_map.get(ev) {
      Some(parent) =>
        match self.basename_map.get(parent) {
          Some(parent_name) => {
            acc.push(parent_name)
            ev = parent
          }
          None => break
        }
      None => break
    }
  }
  list_of_array(acc)
}

///|
/// Return the absolute qualified name of [ev].
fn EvarNames::absolute_name(self : EvarNames, ev : Int32) -> EvarQualid? {
  match self.basename_map.get(ev) {
    Some(basename) => Some({ basename, path: self.path(ev), })
    None => None
  }
}

///|
/// Returns the shortest name that resolves to [ev], or [None] if [ev] does
/// not resolve to a name.
fn EvarNames::shortest_name(self : EvarNames, ev : Int32) -> EvarQualid? {
  match self.absolute_name(ev) {
    Some(name) =>
      match self.name_resolution.shortest_name(name, ev) {
        Some(n) => Some(n)
        None => abort("Evarnames.shortest_name: Not_found")
      }
    None => None
  }
}

///|
/// Returns the set of focusable evars that have the given qualid as name.
fn EvarNames::get_matching_evars(
  self : EvarNames,
  qualid : EvarQualid,
) -> @sorted_set.SortedSet[Int32] {
  let evs = self.name_resolution.find(qualid)
  // Do not consider removed evars as conflicts for name resolution purposes
  evs.difference(self.removed_evars)
}

///|
fn EvarNames::register_parent(
  self : EvarNames,
  ev : Int32,
  parent : Int32,
) -> EvarNames {
  let children = match self.children_map.get(parent) {
    Some(children) => children.insert(ev)
    None => @sorted_set.SortedSet::singleton(ev)
  }
  {
    ..self,
    parent_map: self.parent_map.insert(ev, parent),
    children_map: self.children_map.insert(parent, children),
  }
}

///|
/// Evarnames.add: adds a binding for the given undefined evar to the given
/// basename. The absolute path is obtained using the parent of the evar.
pub fn EvarNames::add(
  self : EvarNames,
  basename : String,
  ev : Int32,
  parent? : Int32,
) -> EvarNames {
  let evn = match parent {
    Some(parent) => self.register_parent(ev, parent)
    None => self
  }
  let qualid : EvarQualid = { basename, path: evn.path(ev), }
  {
    ..evn,
    basename_map: evn.basename_map.insert(ev, basename),
    name_resolution: evn.name_resolution.add(qualid, ev),
    fresh_gen: evn.fresh_gen.add(basename),
  }
}

///|
/// Evarnames.add_fresh: adds a (potentially fresh) binding for the given
/// undefined evar to the given basename by first checking for conflicts.
pub fn EvarNames::add_fresh(
  self : EvarNames,
  basename : String,
  ev : Int32,
  parent? : Int32,
) -> EvarNames {
  let evn = match parent {
    Some(parent) => self.register_parent(ev, parent)
    None => self
  }
  let qualid : EvarQualid = { basename, path: evn.path(ev), }
  let conflicts = evn.get_matching_evars(qualid)
  if conflicts.is_empty() {
    // No need to give the parent since it's already registered
    evn.add(basename, ev)
  } else {
    // Generate a fresh basename and try again.
    let (basename, fresh_gen) = evn.fresh_gen.fresh(basename)
    { ..evn, fresh_gen, }.add(basename, ev)
  }
}

///|
/// Evarnames.remove: removes the name of the given evar. This indicates that
/// the evar was defined, and therefore is no longer accessible by name.
pub fn EvarNames::remove(self : EvarNames, ev : Int32) -> EvarNames {
  let evn = self
  match evn.basename_map.get(ev) {
    None => evn
    Some(basename) => {
      // When defining an evar and making its name unresolvable, there are
      // two scenarios:
      // - The evar has no remaining children, in which case we can safely
      //   remove it from all maps since it is not used for name resolution.
      //   We also try to remove recursively its parent, since solving the
      //   evar might have closed the parent.
      // - The evar has some children which might rely on the parent's name
      //   for name resolution. In that case, we simply add it to
      //   [removed_evars], and removal will occur when all children will be
      //   solved.
      let children = evn.children_map
        .get(ev)
        .unwrap_or(@sorted_set.SortedSet::empty())
      if children.is_empty() {
        let parent = evn.parent_map.get(ev)
        let name_resolution = match evn.shortest_name(ev) {
          Some(name) => evn.name_resolution.remove(name, ev)
          None => abort("Evarnames.remove")
        }
        let evn2 : EvarNames = {
          basename_map: evn.basename_map.remove(ev),
          name_resolution,
          // If the basename still exists in the new trie, do not remove.
          fresh_gen: if name_resolution.mem_basename(basename) {
            evn.fresh_gen
          } else {
            evn.fresh_gen.remove(basename)
          },
          children_map: evn.children_map.remove(ev),
          parent_map: evn.parent_map.remove(ev),
          removed_evars: evn.removed_evars.remove(ev),
        }
        // If there is a parent, try to remove it recursively as well.
        match parent {
          Some(parent) => {
            let evn3 = evn2.remove(parent)
            // Rollback if removal failed.
            { ..evn3, removed_evars: evn3.removed_evars.remove(ev), }
          }
          None => evn2
        }
      } else {
        // Mark [ev] as deleted.
        { ..evn, removed_evars: evn.removed_evars.insert(ev), }
      }
    }
  }
}

///|
/// Evarnames.transfer_name: transfers the name of the first evar to the
/// second. We assume that [ev] is an open goal, hence undefined and has no
/// children.
pub fn EvarNames::transfer_name(
  self : EvarNames,
  ev : Int32,
  ev2 : Int32,
) -> EvarNames {
  let evn = self
  // Transfer the name.
  let (basename_map, name_resolution) = match evn.shortest_name(ev) {
    Some(name) =>
      (
        evn.basename_map.remove(ev).insert(ev2, name.basename),
        evn.name_resolution.transfer(name, ev, ev2),
      )
    // [ev] has no name.
    None => (evn.basename_map, evn.name_resolution)
  }
  // If [ev] has a parent, we update the parent's children.
  let (parent_map, children_map) = match evn.parent_map.get(ev) {
    Some(parent) => {
      let parent_map = evn.parent_map.remove(ev).insert(ev2, parent)
      let children_map = match evn.children_map.get(parent) {
        Some(children) =>
          evn.children_map.insert(parent, children.remove(ev).insert(ev2))
        None => abort("Evarnames.transfer_name: Not_found")
      }
      (parent_map, children_map)
    }
    None => (evn.parent_map, evn.children_map)
  }
  { ..evn, basename_map, name_resolution, parent_map, children_map, }
}

///|
priv enum SetKind {
  SetEmpty
  SetSingleton(Int32)
  SetOther
}

///|
fn classify_set(s : @sorted_set.SortedSet[Int32]) -> SetKind {
  match s.length() {
    0 => SetEmpty
    1 => SetSingleton(s.min())
    _ => SetOther
  }
}

///|
/// Evarnames.name_of: returns the qualified name associated to the evar, if
/// any.
pub fn EvarNames::name_of(self : EvarNames, ev : Int32) -> @library.FullPath? {
  match self.shortest_name(ev) {
    None => None
    Some(name) => {
      let conflicts = self.get_matching_evars(name)
      // TODO: we should the caller handle the conflict themselves instead of
      // generating nonsensical names in linear time.
      match classify_set(conflicts) {
        SetEmpty | SetSingleton(_) => Some(name.repr())
        SetOther => {
          let nconflicts = conflicts.length()
          // If the qualified name is ambiguous, we append a suffix
          // corresponding to the index in the list.
          let elts = conflicts.to_array()
          let idx = match elts.search(ev) {
            Some(i) => i
            None => abort("Evarnames.name_of: Not_found")
          }
          let i = nconflicts - idx - 1
          let basename = if i == -1 {
            name.basename
          } else {
            name.basename + i.to_string()
          }
          Some({ basename, path: name.path, }.repr())
        }
      }
    }
  }
}

///|
/// Evarnames.has_name: returns [true] if the evar has a name. Equivalent to
/// [name_of(ev) != None] but faster.
pub fn EvarNames::has_name(self : EvarNames, ev : Int32) -> Bool {
  !self.removed_evars.contains(ev) && self.basename_map.contains(ev)
}

///|
/// Evarnames.has_unambiguous_name
pub fn EvarNames::has_unambiguous_name(self : EvarNames, ev : Int32) -> Bool {
  match self.shortest_name(ev) {
    None => false
    Some(name) =>
      match classify_set(self.get_matching_evars(name)) {
        SetEmpty | SetOther => false
        SetSingleton(e) => e == ev
      }
  }
}

///|
/// Evarnames.resolve: resolves the given (partially) qualified name to an
/// evar. Returns [None] where OCaml raises [Not_found]; an ambiguous name is
/// a user error.
pub fn EvarNames::resolve(
  self : EvarNames,
  fp : @library.Qualid,
) -> Int32? raise @lib.UserError {
  let qualid = EvarQualid::make(fp)
  let evs = self.get_matching_evars(qualid)
  match classify_set(evs) {
    SetEmpty => None
    SetSingleton(ev) => Some(ev)
    SetOther =>
      @lib.user_err(
        loc?=fp.loc,
        @lib.str("Ambiguous evar name ") +
        @library.pr_qualid(fp) +
        @lib.str("."),
      )
  }
}
