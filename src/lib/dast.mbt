// Port of lib/dAst.ml: located values that may be computed lazily.

///|
priv enum DAstState[A] {
  Forced(A)
  Delayed(() -> A)
}

///|
/// A possibly delayed value ([('a, 'b) DAst.thunk]).
pub struct DAstThunk[A] {
  priv state : Ref[DAstState[A]]
}

///|
/// A located, possibly delayed value ([('a, 'b) DAst.t]).
pub struct DAst[A] {
  v : DAstThunk[A]
  loc : Loc?
}

///|
pub fn[A] DAstThunk::value(x : A) -> DAstThunk[A] {
  { state: Ref(Forced(x)), }
}

///|
pub fn[A] DAstThunk::thunk(f : () -> A) -> DAstThunk[A] {
  { state: Ref(Delayed(f)), }
}

///|
pub fn[A] DAstThunk::get(self : DAstThunk[A]) -> A {
  match self.state.val {
    Forced(x) => x
    Delayed(f) => {
      let x = f()
      self.state.val = Forced(x)
      x
    }
  }
}

///|
pub fn[A] DAst::get(self : DAst[A]) -> A {
  self.v.get()
}

///|
pub fn[A] DAst::get_thunk(t : DAstThunk[A]) -> A {
  t.get()
}

///|
pub fn[A] DAst::make(v : A, loc? : Loc) -> DAst[A] {
  { v: DAstThunk::value(v), loc, }
}

///|
pub fn[A] DAst::delay(f : () -> A, loc? : Loc) -> DAst[A] {
  { v: DAstThunk::thunk(f), loc, }
}

///|
pub fn[A] DAst::force(self : DAst[A]) -> DAst[A] {
  { v: DAstThunk::value(self.get()), loc: self.loc, }
}

///|
/// Lazy map. Unlike the eager helpers ([with_val], ...), [f] cannot raise:
/// it is captured in a non-raising thunk (see src/pretyping/glob_ops.mbt
/// for the eager raising variants).
pub fn[A, B] DAst::map(self : DAst[A], f : (A) -> B) -> DAst[B] {
  let t = self.v
  { v: DAstThunk::thunk(() => f(t.get())), loc: self.loc, }
}

///|
pub fn[A, B] DAst::map_with_loc(self : DAst[A], f : (Loc?, A) -> B) -> DAst[B] {
  let t = self.v
  let loc = self.loc
  { v: DAstThunk::thunk(() => f(loc, t.get())), loc, }
}

///|
pub fn[A, B] DAst::map_from_loc(f : (Loc?, A) -> B, l : (Loc?, A)) -> DAst[B] {
  let (loc, x) = l
  { v: DAstThunk::thunk(() => f(loc, x)), loc, }
}

///|
pub fn[A, B] DAst::with_val(self : DAst[A], f : (A) -> B raise?) -> B raise? {
  f(self.get())
}

///|
pub fn[A, B] DAst::with_loc_val(self : DAst[A], f : (Loc?, A) -> B raise?) -> B raise? {
  f(self.loc, self.get())
}
