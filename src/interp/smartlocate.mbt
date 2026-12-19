// Port of interp/smartlocate.ml: high-level name globalization functions
// (references possibly given through an abbreviation or a notation).
//
// Deviations:
// * [Not_found]: [Nametab.locate_extended] and [Abbreviation.find_interp]
//   raise [@library.NotFound]; the private [global_of_extended_global_head]
//   / [global_of_extended_global_exn] raise it too, and
//   [locate_global_with_alias] lets the [NotFound] of [locate_extended]
//   escape (as documented in the .mli), the callers catching it exactly as
//   OCaml does. [global_of_extended_global] returns an [Option] (as in the
//   .mli).
// * [?head] is the optional argument [head~ : Bool = false].
// * [Globnames.destConstRef] / [destIndRef] / [destConstructRef] (anomalies
//   when applied to another kind of reference) are [abort]s.
// * [Exninfo] is dropped.

///|
fn sloc_head_of(c : NotationConstr) -> @kernel.GlobRef raise @library.NotFound {
  match c {
    NRef(ref_, None) => ref_
    NApp(rc, _) => sloc_head_of(rc)
    NCast(rc, _, _) => sloc_head_of(rc)
    NLetIn(_, _, _, rc) => sloc_head_of(rc)
    _ => raise @library.NotFound
  }
}

///|
/// [global_of_extended_global_head]
fn sloc_global_of_extended_global_head(
  r : @library.ExtendedGlobalReference,
) -> @kernel.GlobRef raise @library.NotFound {
  match r {
    TrueGlobal(ref_) => ref_
    Abbrev(kn) => {
      let (_, syn_def) = Abbreviation::find_interp(kn)
      sloc_head_of(syn_def)
    }
  }
}

///|
/// [global_of_extended_global_exn]
fn sloc_global_of_extended_global_exn(
  r : @library.ExtendedGlobalReference,
) -> @kernel.GlobRef raise @library.NotFound {
  match r {
    TrueGlobal(ref_) => ref_
    Abbrev(kn) =>
      match Abbreviation::find_interp(kn) {
        (Empty, NRef(ref_, None)) => ref_
        (Empty, NApp(NRef(ref_, None), Empty)) => ref_
        _ => raise @library.NotFound
      }
  }
}

///|
/// [locate_global_with_alias ?head qid]: extends [Nametab.locate] by
/// looking also at the abbreviations if they denote a reference; raises
/// [@library.NotFound] if not bound in the global env and a [UserError] if
/// bound to an abbreviation that does not denote a reference.
pub fn locate_global_with_alias(
  head~ : Bool = false,
  qid : @library.Qualid,
) -> @kernel.GlobRef raise {
  let ref_ = @library.Nametab::locate_extended(qid)
  try {
    if head {
      sloc_global_of_extended_global_head(ref_)
    } else {
      sloc_global_of_extended_global_exn(ref_)
    }
  } catch {
    @library.NotFound =>
      @lib.user_err(
        loc?=qid.loc,
        @library.pr_qualid(qid) +
        @lib.str(" is bound to a notation that does not denote a reference."),
      )
  }
}

///|
/// [global_of_extended_global x]: the global reference of an extended
/// reference; [None] if it is an abbreviation to a more complex term.
pub fn global_of_extended_global(
  x : @library.ExtendedGlobalReference,
) -> @kernel.GlobRef? {
  Some(sloc_global_of_extended_global_exn(x)) catch {
    @library.NotFound => None
  }
}

///|
/// [global_constant_with_alias qid]
pub fn global_constant_with_alias(
  qid : @library.Qualid,
) -> @kernel.Constant raise {
  try {
    match locate_global_with_alias(qid) {
      ConstRef(c) => c
      _ =>
        @lib.user_err(
          loc?=qid.loc,
          @library.pr_qualid(qid) +
          @lib.spc() +
          @lib.str("is not a reference to a constant."),
        )
    }
  } catch {
    @library.NotFound => @library.Nametab::error_global_not_found(qid)
    e => raise e
  }
}

///|
/// [global_inductive_with_alias qid]
pub fn global_inductive_with_alias(
  qid : @library.Qualid,
) -> @kernel.Inductive raise {
  try {
    match locate_global_with_alias(qid) {
      IndRef(ind) => ind
      _ =>
        @lib.user_err(
          loc?=qid.loc,
          @library.pr_qualid(qid) +
          @lib.spc() +
          @lib.str("is not an inductive type."),
        )
    }
  } catch {
    @library.NotFound => @library.Nametab::error_global_not_found(qid)
    e => raise e
  }
}

///|
/// [global_constructor_with_alias qid]
pub fn global_constructor_with_alias(
  qid : @library.Qualid,
) -> @kernel.Constructor raise {
  try {
    match locate_global_with_alias(qid) {
      ConstructRef(c) => c
      _ =>
        @lib.user_err(
          loc?=qid.loc,
          @library.pr_qualid(qid) +
          @lib.spc() +
          @lib.str("is not a constructor of an inductive type."),
        )
    }
  } catch {
    @library.NotFound => @library.Nametab::error_global_not_found(qid)
    e => raise e
  }
}

///|
/// [global_with_alias ?head qid]: may raise [@library.GlobalizationError]
/// for an unknown reference, or a [UserError] if bound to an abbreviation
/// that does not denote a reference.
pub fn global_with_alias(
  head~ : Bool = false,
  qid : @library.Qualid,
) -> @kernel.GlobRef raise {
  locate_global_with_alias(head~, qid) catch {
    @library.NotFound => @library.Nametab::error_global_not_found(qid)
    e => raise e
  }
}

///|
/// [smart_global ?head r]: the same for qualids or notations.
pub fn smart_global(
  head~ : Bool = false,
  r : OrByNotation[@library.Qualid],
) -> @kernel.GlobRef raise {
  let loc = r.loc
  match r.v {
    AN(r) => global_with_alias(head~, r)
    ByNotation((ntn, sc)) =>
      interp_notation_as_global_reference(loc?, head~, _ => true, ntn, sc)
  }
}

///|
fn[A] sloc_smart_global_kind(
  f : (@library.Qualid) -> A raise,
  dest : (@kernel.GlobRef) -> A,
  is_ : (@kernel.GlobRef) -> Bool,
  r : OrByNotation[@library.Qualid],
) -> A raise {
  let loc = r.loc
  match r.v {
    AN(r) => f(r)
    ByNotation((ntn, sc)) =>
      dest(interp_notation_as_global_reference(loc?, head=false, is_, ntn, sc))
  }
}

///|
/// [smart_global_constant]
pub fn smart_global_constant(
  r : OrByNotation[@library.Qualid],
) -> @kernel.Constant raise {
  sloc_smart_global_kind(
    qid => global_constant_with_alias(qid),
    gr => {
      match gr {
        ConstRef(c) => c
        _ => abort("Anomaly: destConstRef")
      }
    },
    gr => gr is ConstRef(_),
    r,
  )
}

///|
/// [smart_global_inductive]
pub fn smart_global_inductive(
  r : OrByNotation[@library.Qualid],
) -> @kernel.Inductive raise {
  sloc_smart_global_kind(
    qid => global_inductive_with_alias(qid),
    gr => {
      match gr {
        IndRef(i) => i
        _ => abort("Anomaly: destIndRef")
      }
    },
    gr => gr is IndRef(_),
    r,
  )
}

///|
/// [smart_global_constructor]
pub fn smart_global_constructor(
  r : OrByNotation[@library.Qualid],
) -> @kernel.Constructor raise {
  sloc_smart_global_kind(
    qid => global_constructor_with_alias(qid),
    gr => {
      match gr {
        ConstructRef(c) => c
        _ => abort("Anomaly: destConstructRef")
      }
    },
    gr => gr is ConstructRef(_),
    r,
  )
}
