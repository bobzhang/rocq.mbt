// Port of clib/cSig.mli: missing pervasive types.

///|
/// Union type.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Union[A, B] {
  Inl(A)
  Inr(B)
}

///|
/// Used for browsable-until structures.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Until[A] {
  Stop(A)
  Cont(A)
}

///|
pub fn[A, B, C, D] Union::map(
  self : Union[A, B],
  f : (A) -> C raise?,
  g : (B) -> D raise?,
) -> Union[C, D] raise? {
  match self {
    Inl(a) => Inl(f(a))
    Inr(b) => Inr(g(b))
  }
}

///|
/// Lifting equality onto union types.
pub fn[A, B] Union::equal_with(
  x : Union[A, B],
  y : Union[A, B],
  f : (A, A) -> Bool raise?,
  g : (B, B) -> Bool raise?,
) -> Bool raise? {
  match (x, y) {
    (Inl(x), Inl(y)) => f(x, y)
    (Inr(x), Inr(y)) => g(x, y)
    _ => false
  }
}

///|
pub fn[A, B, C] Union::fold_left(
  self : Union[A, B],
  f : (C, A) -> C raise?,
  g : (C, B) -> C raise?,
  a : C,
) -> C raise? {
  match self {
    Inl(y) => f(a, y)
    Inr(y) => g(a, y)
  }
}
