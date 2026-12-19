// Port of engine/polyFlags.ml: universe polymorphism flags.

///|
/// PolyFlags.t
#derive(Eq, Debug)
pub struct PolyFlags {
  univ_poly : Bool
  collapse_sort_variables : Bool
  cumulative : Bool
}

///|
/// PolyFlags.make
pub fn PolyFlags::make(
  univ_poly~ : Bool,
  collapse_sort_variables~ : Bool,
  cumulative~ : Bool,
) -> PolyFlags raise @lib.UserError {
  if cumulative && !univ_poly {
    @lib.user_err(
      @lib.str(
        "Cannot have cumulative but not universe polymorphic constructions",
      ),
    )
  }
  if !collapse_sort_variables && !univ_poly {
    @lib.user_err(
      @lib.str(
        "Sort metavariables must be collapsed to Type in universe monomorphic constructions",
      ),
    )
  }
  { collapse_sort_variables, univ_poly, cumulative, }
}

///|
/// PolyFlags.default
pub let poly_flags_default : PolyFlags = {
  collapse_sort_variables: true,
  univ_poly: false,
  cumulative: false,
}

///|
/// PolyFlags.default
pub fn PolyFlags::default() -> PolyFlags {
  poly_flags_default
}

///|
/// PolyFlags.of_univ_poly
pub fn PolyFlags::of_univ_poly(b : Bool) -> PolyFlags {
  { ..poly_flags_default, univ_poly: b, }
}

///|
/// PolyFlags.collapse_sort_variables
pub fn PolyFlags::collapse_sort_variables(self : PolyFlags) -> Bool {
  self.collapse_sort_variables
}

///|
/// PolyFlags.univ_poly
pub fn PolyFlags::univ_poly(self : PolyFlags) -> Bool {
  self.univ_poly
}

///|
/// PolyFlags.cumulative
pub fn PolyFlags::cumulative(self : PolyFlags) -> Bool {
  self.cumulative
}

///|
/// PolyFlags.pr
pub fn PolyFlags::pr(self : PolyFlags) -> @lib.Pp {
  @lib.str("{ univ_poly = ") +
  @lib.bool(self.univ_poly) +
  @lib.spc() +
  @lib.str("; cumulative = ") +
  @lib.bool(self.cumulative) +
  @lib.spc() +
  @lib.str("; collapse_sort_variables = ") +
  @lib.bool(self.collapse_sort_variables) +
  @lib.spc() +
  @lib.str("}")
}

///|
/// PolyFlags.construction_kind
#derive(Eq, Debug)
pub(all) enum ConstructionKind {
  Assumption
  Definition
  Inductive
}
