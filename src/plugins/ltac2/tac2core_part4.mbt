// Port of plugins/ltac2/tac2core.ml (continued): finite sets and maps
// ([Ltac2.FSet], [Ltac2.FMap]).
//
// Deviations (see also tac2core.mbt):
// * [module type MapType] is the record [MapType[A, S, M]]: the operations
//   of [S] (prefixed [s_]) and of [M] on [valexpr] values (prefixed [m_];
//   [M.Monad(Proofview.Monad)]'s [mapi] and [fold] are [m_mapi] and
//   [m_fold]) used by the externals, and [repr]. [valmap_eq] (the equality
//   of [valmap] with [valexpr M.t]) has no counterpart: [M] is the type of
//   the maps of [valexpr].
// * [MapTagDyn = Dyn.Make ()] is a private registry; a [map_tag] also
//   carries the [Dyn] tags of its sets and maps, so that [TaggedSet] /
//   [TaggedMap] can store them erased; [AnyMapTag] holds the operations of
//   [get_map tag] on erased values (each looks the tag up in [maps] when
//   it runs, as upstream).
// * The default maps keep the iteration orders of upstream: OCaml's
//   [String.compare] for identifiers and strings ([Id.Set]/[Id.Map],
//   [String.Set]/[String.Map]), and the reversed order of [HMap]'s
//   [elements] / [bindings] for constants ([Cset]/[Cmap]; their
//   [Monad.fold] / [mapi] go in the increasing order).

///|
/// [MapTagDyn = Dyn.Make ()]
let t2core_map_tag_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// The tags of the sets of the map tags.
let t2core_map_tag_set_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// The tags of the maps of the map tags.
let t2core_map_tag_map_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [module type MapType]: [S : CSig.USetS] on the elements [A] (sets of
/// type [S]), [M : CMap.UExtS with type key = S.elt] (maps of [valexpr],
/// of type [M]), and [repr : S.elt Tac2ffi.repr].
pub(all) struct MapType[A, S, M] {
  s_empty : S
  s_is_empty : (S) -> Bool
  s_mem : (A, S) -> Bool
  s_add : (A, S) -> S
  s_remove : (A, S) -> S
  s_union : (S, S) -> S
  s_inter : (S, S) -> S
  s_diff : (S, S) -> S
  s_equal : (S, S) -> Bool
  s_subset : (S, S) -> Bool
  s_cardinal : (S) -> Int
  s_elements : (S) -> @list.List[A]
  m_empty : M
  m_is_empty : (M) -> Bool
  m_mem : (A, M) -> Bool
  m_add : (A, Valexpr, M) -> M
  m_remove : (A, M) -> M
  m_find_opt : (A, M) -> Valexpr?
  m_mapi : ((A, Valexpr) -> @engine.Tactic[Valexpr] raise, M) -> @engine.Tactic[
    M,
  ] raise
  m_fold : ((A, Valexpr, Valexpr) -> @engine.Tactic[Valexpr] raise, M, Valexpr) -> @engine.Tactic[
    Valexpr,
  ] raise
  m_cardinal : (M) -> Int
  m_bindings : (M) -> @list.List[(A, Valexpr)]
  m_domain : (M) -> S
  repr : FfiRepr[A]
}

///|
/// [('a,'set,'map) map_tag = ('a * 'set * 'map) MapTagDyn.tag]
pub struct MapTag[A, S, M] {
  priv tag : @clib.DynTag[MapType[A, S, M]]
  priv set_tag : @clib.DynTag[S]
  priv map_tag : @clib.DynTag[M]
}

///|
/// [any_map_tag = Any : _ map_tag -> any_map_tag]: the operations of
/// [get_map tag] on erased sets and maps.
pub struct AnyMapTag {
  priv id : Int
  priv fset_empty : () -> Valexpr raise
  priv fset_is_empty : (@clib.Dyn) -> Bool raise
  priv fset_mem : (Valexpr, @clib.Dyn) -> Bool raise
  priv fset_add : (Valexpr, @clib.Dyn) -> Valexpr raise
  priv fset_remove : (Valexpr, @clib.Dyn) -> Valexpr raise
  priv fset_union : (@clib.Dyn, @clib.Dyn) -> Valexpr raise
  priv fset_inter : (@clib.Dyn, @clib.Dyn) -> Valexpr raise
  priv fset_diff : (@clib.Dyn, @clib.Dyn) -> Valexpr raise
  priv fset_equal : (@clib.Dyn, @clib.Dyn) -> Bool raise
  priv fset_subset : (@clib.Dyn, @clib.Dyn) -> Bool raise
  priv fset_cardinal : (@clib.Dyn) -> Int raise
  priv fset_elements : (@clib.Dyn) -> Valexpr raise
  priv fmap_empty : () -> Valexpr raise
  priv fmap_is_empty : (@clib.Dyn) -> Bool raise
  priv fmap_mem : (Valexpr, @clib.Dyn) -> Bool raise
  priv fmap_add : (Valexpr, Valexpr, @clib.Dyn) -> Valexpr raise
  priv fmap_remove : (Valexpr, @clib.Dyn) -> Valexpr raise
  priv fmap_find_opt : (Valexpr, @clib.Dyn) -> Valexpr? raise
  priv fmap_mapi : (Closure, @clib.Dyn) -> @engine.Tactic[Valexpr] raise
  priv fmap_fold : (Closure, @clib.Dyn, Valexpr) -> @engine.Tactic[Valexpr] raise
  priv fmap_cardinal : (@clib.Dyn) -> Int raise
  priv fmap_bindings : (@clib.Dyn) -> Valexpr raise
  priv fmap_domain : (@clib.Dyn) -> Valexpr raise
}

///|
/// [tagged_set = TaggedSet : (_,'set,_) map_tag * 'set -> tagged_set]
pub struct TaggedSet {
  priv tag : AnyMapTag
  priv set : @clib.Dyn
}

///|
/// [tagged_map = TaggedMap : (_,_,'map) map_tag * 'map -> tagged_map]
pub struct TaggedMap {
  priv tag : AnyMapTag
  priv map : @clib.Dyn
}

///|
/// [map_tag_eq t1 t2 <> None]
pub fn[A1, S1, M1, A2, S2, M2] map_tag_eq(
  t1 : MapTag[A1, S1, M1],
  t2 : MapTag[A2, S2, M2],
) -> Bool {
  t1.tag.same(t2.tag)
}

///|
/// [assert_map_tag_eq t1 t2]
fn t2core_assert_map_tag_eq(t1 : AnyMapTag, t2 : AnyMapTag) -> Unit {
  guard t1.id == t2.id else {
    abort("Tac2core.assert_map_tag_eq: assertion failed")
  }
}

///|
/// [map_tag_ext]
let t2core_map_tag_ext : @clib.DynTag[AnyMapTag] = val_create("fmap_tag")

///|
/// [map_tag_repr]
pub let map_tag_repr : FfiRepr[AnyMapTag] = repr_ext(t2core_map_tag_ext)

///|
/// [set_ext]
let t2core_set_ext : @clib.DynTag[TaggedSet] = val_create("fset")

///|
/// [set_repr]
pub let set_repr : FfiRepr[TaggedSet] = repr_ext(t2core_set_ext)

///|
/// [map_ext]
let t2core_map_ext : @clib.DynTag[TaggedMap] = val_create("fmap")

///|
/// [map_repr]
pub let core_map_repr : FfiRepr[TaggedMap] = repr_ext(t2core_map_ext)

///|
/// [maps]: the registered map types, by tag.
let t2core_maps : Map[Int, @clib.Dyn] = Map([])

///|
/// [get_map tag]: raises [@library.NotFound] when the tag is not
/// registered.
pub fn[A, S, M] get_map(
  tag : MapTag[A, S, M],
) -> MapType[A, S, M] raise @library.NotFound {
  match t2core_maps.get(tag.tag.id()) {
    Some(d) =>
      match d.prj(tag.tag) {
        Some(v) => v
        None => abort("Tac2core.get_map: assertion failed")
      }
    None => raise @library.NotFound
  }
}

///|
fn[A, S, M] t2core_prj_set(tag : MapTag[A, S, M], d : @clib.Dyn) -> S {
  match d.prj(tag.set_tag) {
    Some(s) => s
    None => abort("Tac2core: unexpected set")
  }
}

///|
fn[A, S, M] t2core_prj_map(tag : MapTag[A, S, M], d : @clib.Dyn) -> M {
  match d.prj(tag.map_tag) {
    Some(m) => m
    None => abort("Tac2core: unexpected map")
  }
}

///|
/// [Any tag]
pub fn[A, S, M] any_map_tag(tag : MapTag[A, S, M]) -> AnyMapTag {
  let set = (s : S) => tag_set(tag, s)
  let map = (m : M) => tag_map(tag, m)
  let s = (d : @clib.Dyn) => t2core_prj_set(tag, d)
  let m = (d : @clib.Dyn) => t2core_prj_map(tag, d)
  {
    id: tag.tag.id(),
    fset_empty: () => set(get_map(tag).s_empty),
    fset_is_empty: d => (get_map(tag).s_is_empty)(s(d)),
    fset_mem: (x, d) => {
      let v = get_map(tag)
      (v.s_mem)(repr_to(v.repr, x), s(d))
    },
    fset_add: (x, d) => {
      let v = get_map(tag)
      set((v.s_add)(repr_to(v.repr, x), s(d)))
    },
    fset_remove: (x, d) => {
      let v = get_map(tag)
      set((v.s_remove)(repr_to(v.repr, x), s(d)))
    },
    fset_union: (d1, d2) => set((get_map(tag).s_union)(s(d1), s(d2))),
    fset_inter: (d1, d2) => set((get_map(tag).s_inter)(s(d1), s(d2))),
    fset_diff: (d1, d2) => set((get_map(tag).s_diff)(s(d1), s(d2))),
    fset_equal: (d1, d2) => (get_map(tag).s_equal)(s(d1), s(d2)),
    fset_subset: (d1, d2) => (get_map(tag).s_subset)(s(d1), s(d2)),
    fset_cardinal: d => (get_map(tag).s_cardinal)(s(d)),
    fset_elements: d => {
      let v = get_map(tag)
      of_list(x => repr_of(v.repr, x), (v.s_elements)(s(d)))
    },
    fmap_empty: () => map(get_map(tag).m_empty),
    fmap_is_empty: d => (get_map(tag).m_is_empty)(m(d)),
    fmap_mem: (x, d) => {
      let v = get_map(tag)
      (v.m_mem)(repr_to(v.repr, x), m(d))
    },
    fmap_add: (x, w, d) => {
      let v = get_map(tag)
      map((v.m_add)(repr_to(v.repr, x), w, m(d)))
    },
    fmap_remove: (x, d) => {
      let v = get_map(tag)
      map((v.m_remove)(repr_to(v.repr, x), m(d)))
    },
    fmap_find_opt: (x, d) => {
      let v = get_map(tag)
      (v.m_find_opt)(repr_to(v.repr, x), m(d))
    },
    fmap_mapi: (f, d) => {
      let v = get_map(tag)
      @engine.tcl_bind(
        (v.m_mapi)((k, w) => apply(f, @list.List([repr_of(v.repr, k), w])), m(d)),
        m => t2core_return(map(m)),
      )
    },
    fmap_fold: (f, d, acc) => {
      let v = get_map(tag)
      (v.m_fold)(
        (k, w, acc) => apply(f, @list.List([repr_of(v.repr, k), w, acc])),
        m(d),
        acc,
      )
    },
    fmap_cardinal: d => (get_map(tag).m_cardinal)(m(d)),
    fmap_bindings: d => {
      let v = get_map(tag)
      of_list(
        p => of_pair(x => repr_of(v.repr, x), x => x, p),
        (v.m_bindings)(m(d)),
      )
    },
    fmap_domain: d => set((get_map(tag).m_domain)(m(d))),
  }
}

///|
/// [TaggedSet (tag, s)]
pub fn[A, S, M] tagged_set(tag : MapTag[A, S, M], s : S) -> TaggedSet {
  { tag: any_map_tag(tag), set: @clib.Dyn::inj(s, tag.set_tag) }
}

///|
/// [TaggedMap (tag, m)]
pub fn[A, S, M] tagged_map(tag : MapTag[A, S, M], m : M) -> TaggedMap {
  { tag: any_map_tag(tag), map: @clib.Dyn::inj(m, tag.map_tag) }
}

///|
/// The set of a [TaggedSet] of the tag [tag].
pub fn[A, S, M] TaggedSet::prj(self : TaggedSet, tag : MapTag[A, S, M]) -> S? {
  self.set.prj(tag.set_tag)
}

///|
/// The map of a [TaggedMap] of the tag [tag].
pub fn[A, S, M] TaggedMap::prj(self : TaggedMap, tag : MapTag[A, S, M]) -> M? {
  self.map.prj(tag.map_tag)
}

///|
/// [tag_set tag s]
pub fn[A, S, M] tag_set(tag : MapTag[A, S, M], s : S) -> Valexpr {
  repr_of(set_repr, tagged_set(tag, s))
}

///|
/// [tag_map tag m]
pub fn[A, S, M] tag_map(tag : MapTag[A, S, M], m : M) -> Valexpr {
  repr_of(core_map_repr, tagged_map(tag, m))
}

///|
/// [register_map ?plugin ~tag_name x]: registers a type on which we can use
/// finite sets and maps. [tag_name] is the name used for the external to
/// make the [Ltac2.FSet.Tags.tag] available.
pub fn[A, S, M] register_map(
  plugin? : String = t2core_ltac2_plugin,
  tag_name~ : String,
  x : MapType[A, S, M],
) -> MapTag[A, S, M] {
  let name = plugin + ":" + tag_name
  let tag : MapTag[A, S, M] = {
    tag: t2core_map_tag_dyn.create(name) catch {
      _ => abort("Dyn.create: tag " + name + " already declared")
    },
    set_tag: t2core_map_tag_set_dyn.create(name) catch {
      _ => abort("Dyn.create: tag " + name + " already declared")
    },
    map_tag: t2core_map_tag_map_dyn.create(name) catch {
      _ => abort("Dyn.create: tag " + name + " already declared")
    },
  }
  t2core_maps[tag.tag.id()] = @clib.Dyn::inj(x, tag.tag)
  t2core_define(plugin~, tag_name, ret(map_tag_repr), any_map_tag(tag))
  tag
}

///|
/// The [MapType] of sorted sets and maps of [K]: [set_order] / [map_order]
/// give the elements / bindings in the order of the trees of upstream (the
/// order of [Monad.fold] / [mapi], and of [elements] / [bindings] unless
/// [hmap], for which they are reversed).
fn[K : Compare] t2core_sorted_map_type(
  repr : FfiRepr[K],
  set_order : (@sorted_set.SortedSet[K]) -> @list.List[K],
  map_order : (@sorted_map.SortedMap[K, Valexpr]) -> @list.List[(K, Valexpr)],
  hmap~ : Bool,
) -> MapType[K, @sorted_set.SortedSet[K], @sorted_map.SortedMap[K, Valexpr]] {
  {
    s_empty: @sorted_set.SortedSet::empty(),
    s_is_empty: s => s.is_empty(),
    s_mem: (x, s) => s.contains(x),
    s_add: (x, s) => s.insert(x),
    s_remove: (x, s) => s.remove(x),
    s_union: (s1, s2) => s1.union(s2),
    s_inter: (s1, s2) => s1.intersection(s2),
    s_diff: (s1, s2) => s1.difference(s2),
    s_equal: (s1, s2) => s1.length() == s2.length() && s1.is_subset(s2),
    s_subset: (s1, s2) => s1.is_subset(s2),
    s_cardinal: s => s.length(),
    s_elements: s => if hmap { set_order(s).rev() } else { set_order(s) },
    m_empty: @sorted_map.SortedMap::empty(),
    m_is_empty: m => m.is_empty(),
    m_mem: (x, m) => m.contains(x),
    m_add: (x, v, m) => m.insert(x, v),
    m_remove: (x, m) => m.remove(x),
    m_find_opt: (x, m) => m.get(x),
    m_mapi: (f, m) => {
      fn go(
        l : @list.List[(K, Valexpr)],
        acc : @sorted_map.SortedMap[K, Valexpr],
      ) -> @engine.Tactic[@sorted_map.SortedMap[K, Valexpr]] raise {
        match l {
          Empty => t2core_return(acc)
          More((k, v), tail=rest) =>
            @engine.tcl_bind(f(k, v), v => go(rest, acc.insert(k, v)))
        }
      }

      go(map_order(m), @sorted_map.SortedMap::empty())
    },
    m_fold: (f, m, acc) => {
      fn go(
        l : @list.List[(K, Valexpr)],
        acc : Valexpr,
      ) -> @engine.Tactic[Valexpr] raise {
        match l {
          Empty => t2core_return(acc)
          More((k, v), tail=rest) =>
            @engine.tcl_bind(f(k, v, acc), acc => go(rest, acc))
        }
      }

      go(map_order(m), acc)
    },
    m_cardinal: m => m.length(),
    m_bindings: m => if hmap { map_order(m).rev() } else { map_order(m) },
    m_domain: m => @sorted_set.SortedSet::from_iter(m.keys()),
    repr,
  }
}

///|
/// The increasing order of a sorted set.
fn[K] t2core_set_order(s : @sorted_set.SortedSet[K]) -> @list.List[K] {
  @list.List(s.to_array())
}

///|
/// The increasing order of a sorted map.
fn[K] t2core_map_order(
  m : @sorted_map.SortedMap[K, Valexpr],
) -> @list.List[(K, Valexpr)] {
  @list.List(m.to_array())
}

///|
/// The order of OCaml's [String.compare] (unsigned byte-lexicographic) on
/// a set of byte strings.
fn t2core_string_set_order(
  s : @sorted_set.SortedSet[Bytes],
) -> @list.List[Bytes] {
  let a = s.to_array()
  a.sort_by((x, y) => x.lexical_compare(y))
  @list.List(a)
}

///|
/// The order of OCaml's [String.compare] (unsigned byte-lexicographic) on
/// a map of byte strings.
fn t2core_string_map_order(
  m : @sorted_map.SortedMap[Bytes, Valexpr],
) -> @list.List[(Bytes, Valexpr)] {
  let a = m.to_array()
  a.sort_by((x, y) => x.0.lexical_compare(y.0))
  @list.List(a)
}

///|
/// [Tac2ffi.string] on the byte strings of OCaml ([Bytes.to_string] /
/// [Bytes.of_string] copy the bytes, without any decoding).
let t2core_byte_string : FfiRepr[Bytes] = {
  r_of: b => of_bytes(t2core_ltac2_of_bytes(b)),
  r_to: v => t2core_bytes_of_ltac2(to_bytes(v)),
}

///|
/// [ident_map_tag]
pub let ident_map_tag : MapTag[
  String,
  @sorted_set.SortedSet[String],
  @sorted_map.SortedMap[String, Valexpr],
] = register_map(
  tag_name="fmap_ident_tag",
  t2core_sorted_map_type(
    ident,
    s => @list.List(@kernel.id_set_elements(s)),
    m => @list.List(@kernel.id_map_bindings(m)),
    hmap=false,
  ),
)

///|
/// [int_map_tag]
pub let int_map_tag : MapTag[
  Int,
  @sorted_set.SortedSet[Int],
  @sorted_map.SortedMap[Int, Valexpr],
] = register_map(
  tag_name="fmap_int_tag",
  t2core_sorted_map_type(int, t2core_set_order, t2core_map_order, hmap=false),
)

///|
/// [string_map_tag]
pub let string_map_tag : MapTag[
  Bytes,
  @sorted_set.SortedSet[Bytes],
  @sorted_map.SortedMap[Bytes, Valexpr],
] = register_map(
  tag_name="fmap_string_tag",
  t2core_sorted_map_type(
    t2core_byte_string,
    t2core_string_set_order,
    t2core_string_map_order,
    hmap=false,
  ),
)

///|
/// [inductive_map_tag]
pub let inductive_map_tag : MapTag[
  @kernel.Inductive,
  @sorted_set.SortedSet[@kernel.Inductive],
  @sorted_map.SortedMap[@kernel.Inductive, Valexpr],
] = register_map(
  tag_name="fmap_inductive_tag",
  t2core_sorted_map_type(
    inductive,
    t2core_set_order,
    t2core_map_order,
    hmap=false,
  ),
)

///|
/// [constructor_map_tag]
pub let constructor_map_tag : MapTag[
  @kernel.Constructor,
  @sorted_set.SortedSet[@kernel.Constructor],
  @sorted_map.SortedMap[@kernel.Constructor, Valexpr],
] = register_map(
  tag_name="fmap_constructor_tag",
  t2core_sorted_map_type(
    constructor,
    t2core_set_order,
    t2core_map_order,
    hmap=false,
  ),
)

///|
/// [constant_map_tag]
pub let constant_map_tag : MapTag[
  @kernel.KerPair,
  @sorted_set.SortedSet[@kernel.KerPair],
  @sorted_map.SortedMap[@kernel.KerPair, Valexpr],
] = register_map(
  tag_name="fmap_constant_tag",
  t2core_sorted_map_type(
    constant,
    t2core_set_order,
    t2core_map_order,
    hmap=true,
  ),
)

///|
/// The [fset_*] and [fmap_*] externals.
fn init_tac2core_4() -> Unit {
  t2core_define("fset_empty", arrow(map_tag_repr, ret(valexpr)), t => {
    (t.fset_empty)()
  })
  t2core_define("fset_is_empty", arrow(set_repr, ret(bool)), s => {
    (s.tag.fset_is_empty)(s.set)
  })
  t2core_define("fset_mem", arrow(valexpr, arrow(set_repr, ret(bool))), x => s => {
    (s.tag.fset_mem)(x, s.set)
  })
  t2core_define("fset_add", arrow(valexpr, arrow(set_repr, ret(valexpr))), x => s => {
    (s.tag.fset_add)(x, s.set)
  })
  t2core_define(
    "fset_remove",
    arrow(valexpr, arrow(set_repr, ret(valexpr))),
    x => s => (s.tag.fset_remove)(x, s.set),
  )
  t2core_define(
    "fset_union",
    arrow(set_repr, arrow(set_repr, ret(valexpr))),
    s1 => s2 => {
      t2core_assert_map_tag_eq(s1.tag, s2.tag)
      (s1.tag.fset_union)(s1.set, s2.set)
    },
  )
  t2core_define(
    "fset_inter",
    arrow(set_repr, arrow(set_repr, ret(valexpr))),
    s1 => s2 => {
      t2core_assert_map_tag_eq(s1.tag, s2.tag)
      (s1.tag.fset_inter)(s1.set, s2.set)
    },
  )
  t2core_define(
    "fset_diff",
    arrow(set_repr, arrow(set_repr, ret(valexpr))),
    s1 => s2 => {
      t2core_assert_map_tag_eq(s1.tag, s2.tag)
      (s1.tag.fset_diff)(s1.set, s2.set)
    },
  )
  t2core_define("fset_equal", arrow(set_repr, arrow(set_repr, ret(bool))), s1 => s2 => {
    t2core_assert_map_tag_eq(s1.tag, s2.tag)
    (s1.tag.fset_equal)(s1.set, s2.set)
  })
  t2core_define(
    "fset_subset",
    arrow(set_repr, arrow(set_repr, ret(bool))),
    s1 => s2 => {
      t2core_assert_map_tag_eq(s1.tag, s2.tag)
      (s1.tag.fset_subset)(s1.set, s2.set)
    },
  )
  t2core_define("fset_cardinal", arrow(set_repr, ret(int)), s => {
    (s.tag.fset_cardinal)(s.set)
  })
  t2core_define("fset_elements", arrow(set_repr, ret(valexpr)), s => {
    (s.tag.fset_elements)(s.set)
  })
  t2core_define("fmap_empty", arrow(map_tag_repr, ret(valexpr)), t => {
    (t.fmap_empty)()
  })
  t2core_define("fmap_is_empty", arrow(core_map_repr, ret(bool)), m => {
    (m.tag.fmap_is_empty)(m.map)
  })
  t2core_define("fmap_mem", arrow(valexpr, arrow(core_map_repr, ret(bool))), x => m => {
    (m.tag.fmap_mem)(x, m.map)
  })
  t2core_define(
    "fmap_add",
    arrow(valexpr, arrow(valexpr, arrow(core_map_repr, ret(valexpr)))),
    x => v => m => (m.tag.fmap_add)(x, v, m.map),
  )
  t2core_define(
    "fmap_remove",
    arrow(valexpr, arrow(core_map_repr, ret(valexpr))),
    x => m => (m.tag.fmap_remove)(x, m.map),
  )
  t2core_define(
    "fmap_find_opt",
    arrow(valexpr, arrow(core_map_repr, ret(option(valexpr)))),
    x => m => (m.tag.fmap_find_opt)(x, m.map),
  )
  t2core_define(
    "fmap_mapi",
    arrow(closure, arrow(core_map_repr, tac(valexpr))),
    f => m => (m.tag.fmap_mapi)(f, m.map),
  )
  t2core_define(
    "fmap_fold",
    arrow(closure, arrow(core_map_repr, arrow(valexpr, tac(valexpr)))),
    f => m => acc => (m.tag.fmap_fold)(f, m.map, acc),
  )
  t2core_define("fmap_cardinal", arrow(core_map_repr, ret(int)), m => {
    (m.tag.fmap_cardinal)(m.map)
  })
  t2core_define("fmap_bindings", arrow(core_map_repr, ret(valexpr)), m => {
    (m.tag.fmap_bindings)(m.map)
  })
  t2core_define("fmap_domain", arrow(core_map_repr, ret(valexpr)), m => {
    (m.tag.fmap_domain)(m.map)
  })
}
