// Port of clib/dyn.ml: dynamically typed values.
//
// OCaml relies on GADTs and [Obj.magic]; here a tag owns a private mutable
// slot and a dynamic value is a closure writing its payload into the slot of
// its tag, which gives a type-safe universal type.

///|
/// A registry of dynamic tags ([Dyn.Make ()] in OCaml).
pub struct DynRegistry {
  priv names : Map[String, Int32]
  priv by_id : Map[Int32, String]
  priv mut next : Int32
}

///|
pub fn DynRegistry::new() -> DynRegistry {
  { names: Map([]), by_id: Map([]), next: 0, }
}

///|
/// Type of dynamic tags for values of type [A].
pub struct DynTag[A] {
  priv id : Int32
  priv name : String
  priv slot : Ref[A?]
}

///|
/// Type of dynamic values.
pub struct Dyn {
  priv tag : Int32
  priv store : () -> Unit
}

///|
/// Raised by [DynRegistry::create] when the name is already registered.
pub(all) suberror DynAlreadyRegistered {
  DynAlreadyRegistered(String)
}

///|
/// [create(n)] returns a tag describing a type called [n].
pub fn[A] DynRegistry::create(
  self : DynRegistry,
  name : String,
) -> DynTag[A] raise DynAlreadyRegistered {
  if self.names.contains(name) {
    raise DynAlreadyRegistered(name)
  }
  let id = self.next
  self.next = id + 1
  self.names[name] = id
  self.by_id[id] = name
  { id, name, slot: Ref(None), }
}

///|
/// Name of the type represented by a tag.
pub fn[A] DynTag::repr(self : DynTag[A]) -> String {
  self.name
}

///|
/// Unique integer of a tag.
pub fn[A] DynTag::id(self : DynTag[A]) -> Int32 {
  self.id
}

///|
/// Tags are equal iff they are physically the same tag.
pub fn[A, B] DynTag::same(self : DynTag[A], other : DynTag[B]) -> Bool {
  self.id == other.id
}

///|
pub fn[A, B] DynTag::compare_tag(self : DynTag[A], other : DynTag[B]) -> Int32 {
  self.id.compare(other.id)
}

///|
/// List of (tag, name) pairs for every registered tag.
pub fn DynRegistry::dump(self : DynRegistry) -> Array[(Int32, String)] {
  let res = []
  for id, name in self.by_id {
    res.push((id, name))
  }
  res.sort_by((a, b) => a.0.compare(b.0))
  res
}

///|
/// Integer of the tag registered with the given name, if any.
pub fn DynRegistry::name(self : DynRegistry, n : String) -> Int32? {
  self.names.get(n)
}

///|
/// Inject a value.
pub fn[A] Dyn::inj(x : A, tag : DynTag[A]) -> Dyn {
  let slot = tag.slot
  { tag: tag.id, store: () => slot.val = Some(x), }
}

///|
/// Project a value, if it was injected with the same tag.
pub fn[A] Dyn::prj(self : Dyn, tag : DynTag[A]) -> A? {
  if self.tag != tag.id {
    return None
  }
  (self.store)()
  let r = tag.slot.val
  tag.slot.val = None
  r
}

///|
/// Integer of the tag of a dynamic value.
pub fn Dyn::tag_id(self : Dyn) -> Int32 {
  self.tag
}

///|
/// Create a dynamic type on the fly: returns injection, projection (aborting
/// on a tag mismatch) and tag.
pub fn[A] DynRegistry::make_dyn_tag(
  self : DynRegistry,
  name : String,
) -> ((A) -> Dyn, (Dyn) -> A, DynTag[A]) raise DynAlreadyRegistered {
  let tag : DynTag[A] = self.create(name)
  let inj = (x : A) => Dyn::inj(x, tag)
  let prj = (d : Dyn) => {
    match d.prj(tag) {
      Some(x) => x
      None => abort("Dyn.Easy.make_dyn: wrong tag")
    }
  }
  (inj, prj, tag)
}
