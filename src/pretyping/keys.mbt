// Port of pretyping/keys.ml: keys for unification and indexing.
//
// Deviations:
// * [Keymap] (an [HMap]) is a sorted map whose key order is the HMap one
//   (OCaml's 63-bit [KeyOrdered.hash], then [KeyOrdered.compare]), so it
//   iterates as OCaml's [Keymap.fold].
// * [Environ.QGlobRef.canonize] is the identity (kernel names have no
//   separate canonical part).
// * [Not_found] inside [constr_key] (raised on metas and evars) is
//   expressed directly as [None].
// * The library object is declared at initialisation (top-level [let]).

///|
/// [key]
#derive(Debug)
pub(all) enum Key {
  KGlob(@kernel.GlobRef)
  KLam
  KLet
  KProd
  KSort
  KCase
  KFix
  KCoFix
  KRel
  KInt
  KFloat
  KString
  KArray
}

///|
/// [KeyOrdered.hash] (on non-[KGlob] keys, the constructor index).
fn key_tag(k : Key) -> Int {
  match k {
    KGlob(_) => 9
    KLam => 0
    KLet => 1
    KProd => 2
    KSort => 3
    KCase => 4
    KFix => 5
    KCoFix => 6
    KRel => 7
    KInt => 8
    KFloat => 9
    KString => 10
    KArray => 11
  }
}

///|
/// [KeyOrdered.hash]
pub impl Hash for Key with hash_combine(self, hasher) {
  match self {
    KGlob(gr) => {
      hasher.combine(9)
      hasher.combine(gr)
    }
    k => hasher.combine(key_tag(k))
  }
}

///|
/// [KeyOrdered.hash] (pretyping/keys.ml:36) with OCaml's 63-bit integers.
fn key_ocaml_hash(k : Key) -> Int64 {
  match k {
    KGlob(gr) => @clib.ocaml_int(9L + gr.ocaml_hash())
    k => key_tag(k).to_int64()
  }
}

///|
/// [KeyOrdered.compare] (pretyping/keys.ml:52).
fn key_ordered_compare(gr1 : Key, gr2 : Key) -> Int {
  match (gr1, gr2) {
    (KGlob(gr1), KGlob(gr2)) => @kernel.GlobRef::raw_compare(gr1, gr2)
    (_, KGlob(_)) => -1
    (KGlob(_), _) => 1
    (k, k2) => key_tag(k).compare(key_tag(k2))
  }
}

///|
/// The key order of [Keymap]/[Keyset] (HMaps, pretyping/keys.ml:67):
/// [KeyOrdered.hash], then [KeyOrdered.compare].
pub impl Compare for Key with compare(k1, k2) {
  let c = key_ocaml_hash(k1).compare(key_ocaml_hash(k2))
  if c != 0 {
    c
  } else {
    key_ordered_compare(k1, k2)
  }
}

///|
/// [KeyOrdered.equal]
pub impl Eq for Key with equal(k1, k2) {
  match (k1, k2) {
    (KGlob(gr1), KGlob(gr2)) => gr1 == gr2
    (_, KGlob(_)) => false
    (KGlob(_), _) => false
    (k, k2) => key_tag(k) == key_tag(k2)
  }
}

///|
/// Mapping structure for references to be considered equivalent.
let keys : Ref[@sorted_map.SortedMap[Key, @sorted_set.SortedSet[Key]]] = @library.Summary::ref_(
  name="Keys_decl",
  @sorted_map.SortedMap::empty(),
)

///|
fn add_kv(
  k : Key,
  v : Key,
  m : @sorted_map.SortedMap[Key, @sorted_set.SortedSet[Key]],
) -> @sorted_map.SortedMap[Key, @sorted_set.SortedSet[Key]] {
  match m.get(k) {
    Some(vs) => m.insert(k, vs.insert(v))
    None => m.insert(k, @sorted_set.SortedSet::singleton(v))
  }
}

///|
fn add_keys(k : Key, v : Key) -> Unit {
  keys.val = add_kv(k, v, add_kv(v, k, keys.val))
}

///|
/// [equiv_keys k k']
pub fn equiv_keys(k : Key, k2 : Key) -> Bool {
  physical_equal(k, k2) ||
  k == k2 ||
  (match keys.val.get(k) {
    Some(s) => s.contains(k2)
    None => false
  })
}

///|
/// [mkKGlob env gr]
pub fn mk_kglob(_env : @kernel.Env, gr : @kernel.GlobRef) -> Key {
  KGlob(gr)
}

///|
fn subst_key(subst : @kernel.Substitution, k : Key) -> Key {
  match k {
    KGlob(gr) =>
      mk_kglob(
        @library.Global::env(),
        @library.subst_global_reference(subst, gr),
      )
    _ => k
  }
}

///|
fn discharge_key(k : Key) -> Key? {
  match k {
    KGlob(VarRef(_) as g) if @library.Global::is_in_section(g) => None
    x => Some(x)
  }
}

///|
let in_keys : ((Key, Key)) -> @clib.Dyn = @library.declare_object(
  @library.superglobal_object(
    "KEYS",
    cache=o => add_keys(o.0, o.1),
    subst=Some((subst, o) => (subst_key(subst, o.0), subst_key(subst, o.1))),
    discharge=o => match (discharge_key(o.0), discharge_key(o.1)) {
      (Some(x), Some(y)) => Some((x, y))
      _ => None
    },
  ),
)

///|
/// [declare_equiv_keys ref ref']
pub fn declare_equiv_keys(ref_ : Key, ref2 : Key) -> Unit raise {
  @library.Lib::add_leaf(in_keys((ref_, ref2)))
}

///|
/// [constr_key env kind c]
pub fn constr_key(
  env : @kernel.Env,
  kind : (@kernel.Constr) -> @kernel.Constr,
  c : @kernel.Constr,
) -> Key? {
  fn aux(k : @kernel.Constr) -> Key? {
    match kind(k) {
      Const(c, _) => Some(mk_kglob(env, ConstRef(c)))
      Ind(i, _) => Some(mk_kglob(env, IndRef(i)))
      Construct(c, _) => Some(mk_kglob(env, ConstructRef(c)))
      Var(id) => Some(mk_kglob(env, VarRef(id)))
      App(f, _) => aux(f)
      Proj(p, _, _) =>
        Some(mk_kglob(env, ConstRef(env.projection_repr_constant(p.repr))))
      Cast(p, _, _) => aux(p)
      Lambda(_) => Some(KLam)
      Prod(_) => Some(KProd)
      Case(_) => Some(KCase)
      Fix(_) => Some(KFix)
      CoFix(_) => Some(KCoFix)
      Rel(_) => Some(KRel)
      Meta(_) => None
      Evar(_) => None
      Sort(_) => Some(KSort)
      LetIn(_) => Some(KLet)
      Int(_) => Some(KInt)
      Float(_) => Some(KFloat)
      String(_) => Some(KString)
      Array(_) => Some(KArray)
    }
  }

  aux(c)
}

///|
/// [pr_key pr_global k] (error-polymorphic in [pr_global], as the OCaml
/// printer propagates its exceptions).
pub fn pr_key(
  pr_global : (@kernel.GlobRef) -> @lib.Pp raise?,
  k : Key,
) -> @lib.Pp raise? {
  match k {
    KGlob(gr) => pr_global(gr)
    KLam => @lib.str("Lambda")
    KLet => @lib.str("Let")
    KProd => @lib.str("Product")
    KSort => @lib.str("Sort")
    KCase => @lib.str("Case")
    KFix => @lib.str("Fix")
    KCoFix => @lib.str("CoFix")
    KRel => @lib.str("Rel")
    KInt => @lib.str("Int")
    KFloat => @lib.str("Float")
    KString => @lib.str("String")
    KArray => @lib.str("Array")
  }
}

///|
/// [pr_keyset pr_global v] ([prlist_with_sep spc], printing the elements
/// from the first one).
fn pr_keyset(
  pr_global : (@kernel.GlobRef) -> @lib.Pp raise?,
  v : @sorted_set.SortedSet[Key],
) -> @lib.Pp raise? {
  // [Keyset.elements] lists the HMap in reverse iteration order
  let elts = v.to_array().rev()
  let docs = []
  for k in elts {
    docs.push(pr_key(pr_global, k))
  }
  @lib.prlist_with_sep(@lib.spc, d => d, @list.List(docs))
}

///|
fn pr_mapping(
  pr_global : (@kernel.GlobRef) -> @lib.Pp raise?,
  k : Key,
  v : @sorted_set.SortedSet[Key],
) -> @lib.Pp raise? {
  // OCaml evaluates the operands of [++] right to left
  let set = pr_keyset(pr_global, v)
  pr_key(pr_global, k) + @lib.str(" <-> ") + set
}

///|
/// [pr_keys pr_global]
pub fn pr_keys(
  pr_global : (@kernel.GlobRef) -> @lib.Pp raise?,
) -> @lib.Pp raise? {
  let mut acc = @lib.mt()
  for k, v in keys.val {
    acc = pr_mapping(pr_global, k, v) + @lib.fnl() + acc
  }
  acc
}

///|
/// Register the summary and the library object at initialisation.
fn init {
  @clib.keep_alive(keys)
  @clib.keep_alive(in_keys)
}
