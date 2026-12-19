// Port of lib/cAst.ml: values wrapped with optional source locations.

///|
/// ['a CAst.t]: a value with an optional location.
#derive(Eq, Compare, Hash, Debug)
pub struct CAst[A] {
  v : A
  loc : Loc?
}

///|
pub fn[A] CAst::make(v : A, loc? : Loc) -> CAst[A] {
  { v, loc, }
}

///|
pub fn[A, B] CAst::map(self : CAst[A], f : (A) -> B raise?) -> CAst[B] raise? {
  { v: f(self.v), loc: self.loc, }
}

///|
pub fn[A, B] CAst::map_with_loc(
  self : CAst[A],
  f : (Loc?, A) -> B raise?,
) -> CAst[B] raise? {
  { v: f(self.loc, self.v), loc: self.loc, }
}

///|
pub fn[A, B] CAst::map_from_loc(
  f : (Loc?, A) -> B raise?,
  l : (Loc?, A),
) -> CAst[B] raise? {
  { v: f(l.0, l.1), loc: l.0, }
}

///|
pub fn[A, B] CAst::with_val(self : CAst[A], f : (A) -> B raise?) -> B raise? {
  f(self.v)
}

///|
pub fn[A, B] CAst::with_loc_val(
  self : CAst[A],
  f : (Loc?, A) -> B raise?,
) -> B raise? {
  f(self.loc, self.v)
}

///|
/// Equality of the values, ignoring locations.
pub fn[A] CAst::eq_with(
  self : CAst[A],
  other : CAst[A],
  f : (A, A) -> Bool raise?,
) -> Bool raise? {
  f(self.v, other.v)
}

///|
/// Map preserving physical equality when [f] does.
pub fn[A] CAst::smart_map(
  self : CAst[A],
  f : (A) -> A raise?,
) -> CAst[A] raise? {
  let v = f(self.v)
  if physical_equal(v, self.v) {
    self
  } else {
    { v, loc: self.loc, }
  }
}
