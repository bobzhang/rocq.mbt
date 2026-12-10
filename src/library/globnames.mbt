// Port of library/globnames.ml: global references and extended references.
//
// Constants and mutual inductives are plain [KerName]s in this port (no
// user/canonical pair), so [canonical_gr] is the identity and the
// [GlobRef.UserOrd] ordering of OCaml is the derived ordering of
// [@kernel.GlobRef].

///|
/// Globnames.isVarRef
pub fn is_var_ref(r : @kernel.GlobRef) -> Bool {
  r is VarRef(_)
}

///|
/// Globnames.isConstRef
pub fn is_const_ref(r : @kernel.GlobRef) -> Bool {
  r is ConstRef(_)
}

///|
/// Globnames.isIndRef
pub fn is_ind_ref(r : @kernel.GlobRef) -> Bool {
  r is IndRef(_)
}

///|
/// Globnames.isConstructRef
pub fn is_construct_ref(r : @kernel.GlobRef) -> Bool {
  r is ConstructRef(_)
}

///|
/// Globnames.canonical_gr (identity: names have no user/canonical pair).
pub fn canonical_gr(r : @kernel.GlobRef) -> @kernel.GlobRef {
  r
}

///|
/// Globnames.destVarRef
pub fn dest_var_ref(r : @kernel.GlobRef) -> String raise Failure {
  match r {
    VarRef(id) => id
    _ => fail("destVarRef")
  }
}

///|
/// Globnames.destConstRef
pub fn dest_const_ref(r : @kernel.GlobRef) -> @kernel.KerName raise Failure {
  match r {
    ConstRef(c) => c
    _ => fail("destConstRef")
  }
}

///|
/// Globnames.destIndRef
pub fn dest_ind_ref(r : @kernel.GlobRef) -> @kernel.Inductive raise Failure {
  match r {
    IndRef(ind) => ind
    _ => fail("destIndRef")
  }
}

///|
/// Globnames.destConstructRef
pub fn dest_construct_ref(
  r : @kernel.GlobRef,
) -> @kernel.Constructor raise Failure {
  match r {
    ConstructRef(c) => c
    _ => fail("destConstructRef")
  }
}

///|
/// Globnames.subst_global_reference
pub fn subst_global_reference(
  subst : @kernel.Substitution,
  r : @kernel.GlobRef,
) -> @kernel.GlobRef {
  match r {
    VarRef(_) => r
    ConstRef(kn) => {
      let kn2 = @kernel.subst_constant(subst, kn)
      if kn2 == kn {
        r
      } else {
        ConstRef(kn2)
      }
    }
    IndRef(ind) => {
      let ind2 = @kernel.subst_ind(subst, ind)
      if ind2 == ind {
        r
      } else {
        IndRef(ind2)
      }
    }
    ConstructRef(c) => {
      let c2 = @kernel.subst_constructor(subst, c)
      if c2 == c {
        r
      } else {
        ConstructRef(c2)
      }
    }
  }
}

///|
/// Globnames.subst_global: also returns the delta-expansion of a substituted
/// constant, if any.
pub fn subst_global(
  subst : @kernel.Substitution,
  r : @kernel.GlobRef,
) -> (@kernel.GlobRef, @kernel.UnivAbstracted[@kernel.Constr]?) {
  match r {
    VarRef(_) => (r, None)
    ConstRef(kn) => {
      let (kn2, t) = @kernel.subst_con(subst, kn)
      if kn2 == kn && t is None {
        (r, None)
      } else {
        (ConstRef(kn2), t)
      }
    }
    IndRef(ind) => {
      let ind2 = @kernel.subst_ind(subst, ind)
      if ind2 == ind {
        (r, None)
      } else {
        (IndRef(ind2), None)
      }
    }
    ConstructRef(c) => {
      let c2 = @kernel.subst_constructor(subst, c)
      if c2 == c {
        (r, None)
      } else {
        (ConstructRef(c2), None)
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Extended global references

///|
/// Globnames.abbreviation
pub type Abbreviation = @kernel.KerName

///|
/// Globnames.CustomName: names of custom entries.
pub type CustomName = @kernel.KerName

///|
/// Globnames.extended_global_reference.
#derive(Eq, Hash, Debug)
pub(all) enum ExtendedGlobalReference {
  TrueGlobal(@kernel.GlobRef)
  Abbrev(@kernel.KerName)
}

///|
/// [ExtRefOrdered.compare] (library/globnames.ml:78): [TrueGlobal] before
/// [Abbrev], with [GlobRef.UserOrd.compare] and [KerName.compare].
pub fn ExtendedGlobalReference::raw_compare(
  x : ExtendedGlobalReference,
  y : ExtendedGlobalReference,
) -> Int {
  match (x, y) {
    (TrueGlobal(rx), TrueGlobal(ry)) => @kernel.GlobRef::raw_compare(rx, ry)
    (Abbrev(knx), Abbrev(kny)) => @kernel.KerName::raw_compare(knx, kny)
    (TrueGlobal(_), Abbrev(_)) => -1
    (Abbrev(_), TrueGlobal(_)) => 1
  }
}

///|
/// [ExtRefOrdered.hash] (library/globnames.ml:89) with OCaml's 63-bit
/// integers.
pub fn ExtendedGlobalReference::ocaml_hash(self : ExtendedGlobalReference) -> Int64 {
  let r = match self {
    TrueGlobal(gr) => @clib.Combine::combinesmall64(1L, gr.ocaml_hash())
    Abbrev(kn) => @clib.Combine::combinesmall64(2L, kn.ocaml_hash())
  }
  @clib.ocaml_int(r)
}

///|
/// The key order of [ExtRefMap]/[ExtRefSet] (HMaps, library/globnames.ml:95):
/// [ExtRefOrdered.hash], then [ExtRefOrdered.compare].
pub impl Compare for ExtendedGlobalReference with compare(x, y) {
  let c = x.ocaml_hash().compare(y.ocaml_hash())
  if c != 0 {
    c
  } else {
    ExtendedGlobalReference::raw_compare(x, y)
  }
}

///|
/// Globnames.abbreviation_eq
pub fn abbreviation_eq(a : @kernel.KerName, b : @kernel.KerName) -> Bool {
  a == b
}

///|
/// Globnames.ExtRefMap
pub type ExtRefMap[V] = @sorted_map.SortedMap[ExtendedGlobalReference, V]

///|
/// Globnames.ExtRefSet
pub type ExtRefSet = @sorted_set.SortedSet[ExtendedGlobalReference]

///|
/// Globnames.subst_extended_reference
pub fn subst_extended_reference(
  sub : @kernel.Substitution,
  r : ExtendedGlobalReference,
) -> ExtendedGlobalReference {
  match r {
    Abbrev(kn) => Abbrev(@kernel.subst_kn(sub, kn))
    TrueGlobal(gr) => TrueGlobal(subst_global_reference(sub, gr))
  }
}
