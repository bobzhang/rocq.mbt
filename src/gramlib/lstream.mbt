// Port of gramlib/lStream.ml: streams equipped with a (non-canonical)
// location function. These are the token streams consumed by the grammar
// engine.

///|
priv struct LCell[E, A] {
  mut data : LData[E, A]
}

///|
priv enum LData[E, A] {
  Nil
  Cons(A, Loc, LCell[E, A])
  Gen((E) -> (A, Loc)? raise)
}

///|
fn[E, A] LCell::make(f : (E) -> (A, Loc)? raise) -> LCell[E, A] {
  { data: Gen(f), }
}

///|
fn[E, A] LCell::force(self : LCell[E, A], e : E) -> Unit raise {
  match self.data {
    Nil => ()
    Cons(_, _, _) => ()
    Gen(f) as gen =>
      match f(e) {
        None => self.data = Nil
        Some((x, loc)) => {
          let next = { data: gen, }
          self.data = Cons(x, loc, next)
        }
      }
  }
}

///|
/// `('e, 'a) LStream.t`.
pub struct LStream[E, A] {
  priv mut strm : LCell[E, A]
  priv mut loc : Loc
  priv mut count : Int32
}

///|
/// `LStream.position`: a snapshot of the stream (offset, location of the
/// last consumed element, and the remaining stream).
pub struct LPosition[E, A] {
  priv offset : Int32
  priv cur : Loc
  priv strm : LCell[E, A]
}

///|
/// `LStream.from ?loc f`. The generator may raise (lexing errors).
pub fn[E, A] LStream::from(
  loc~ : Loc = Loc::initial(ToplevelInput),
  f : (E) -> (A, Loc)? raise,
) -> LStream[E, A] {
  { strm: LCell::make(f), loc, count: 0, }
}

///|
pub fn[E, A] LStream::count(self : LStream[E, A]) -> Int32 {
  self.count
}

///|
pub fn[E, A] LStream::current(self : LStream[E, A]) -> LPosition[E, A] {
  { offset: self.count, cur: self.loc, strm: self.strm, }
}

///|
/// Location of the last consumed element, or the initial location.
pub fn[E, A] LStream::current_loc(self : LStream[E, A]) -> Loc {
  self.loc
}

///|
/// Location of the furthest element already peeked.
pub fn[E, A] LStream::max_peek_loc(self : LStream[E, A]) -> Loc {
  let mut cur = self.loc
  let mut s = self.strm
  while true {
    match s.data {
      Nil | Gen(_) => break
      Cons(_, loc, next) => {
        cur = loc
        s = next
      }
    }
  }
  cur
}

///|
/// Location of an already-peeked element at relative position `n`.
pub fn[E, A] LStream::get_relative_loc(self : LStream[E, A], n : Int32) -> Loc {
  guard! n >= 0
  let mut n = n
  let mut s = self.strm
  while true {
    match s.data {
      Nil | Gen(_) => abort("LStream.get_relative_loc: not peeked")
      Cons(_, loc, next) => {
        if n == 0 {
          return loc
        }
        n -= 1
        s = next
      }
    }
  }
  panic()
}

///|
pub fn[E, A] LStream::peek(self : LStream[E, A], e : E) -> A? raise {
  let s = self.strm
  s.force(e)
  match s.data {
    Nil => None
    Cons(x, _, _) => Some(x)
    Gen(_) => panic()
  }
}

///|
/// The first `n` elements, without consuming them.
pub fn[E, A] LStream::npeek(
  self : LStream[E, A],
  e : E,
  n : Int32,
) -> Array[A] raise {
  let res = []
  let mut s = self.strm
  for _ in 0..<n {
    s.force(e)
    match s.data {
      Nil => break
      Cons(x, _, next) => {
        res.push(x)
        s = next
      }
      Gen(_) => panic()
    }
  }
  res
}

///|
/// `peek_nth e n strm`: the `n`th element (from 0) without consuming.
pub fn[E, A] LStream::peek_nth(
  self : LStream[E, A],
  e : E,
  n : Int32,
) -> A? raise {
  let l = self.npeek(e, n + 1)
  if n < l.length() {
    Some(l[n])
  } else {
    None
  }
}

///|
/// Consumes the next element if there is one.
pub fn[E, A] LStream::junk(self : LStream[E, A], e : E) -> Unit raise {
  let s = self.strm
  s.force(e)
  self.count += 1
  match s.data {
    Nil => ()
    Cons(_, loc, next) => {
      self.strm = next
      self.loc = loc
    }
    Gen(_) => panic()
  }
}

///|
pub fn[E, A] LStream::njunk(
  self : LStream[E, A],
  e : E,
  len : Int32,
) -> Unit raise {
  for _ in 0..<len {
    self.junk(e)
  }
}

///|
pub fn[E, A] LStream::next(self : LStream[E, A], e : E) -> A? raise {
  match self.peek(e) {
    None => None
    Some(v) => {
      self.junk(e)
      Some(v)
    }
  }
}

///|
pub fn[E, A] LPosition::offset(self : LPosition[E, A]) -> Int32 {
  self.offset
}

///|
pub fn[E, A] LPosition::current(self : LPosition[E, A]) -> Loc {
  self.cur
}

///|
/// Location of the element following the position (must have been peeked).
pub fn[E, A] LPosition::next(self : LPosition[E, A]) -> Loc {
  match self.strm.data {
    Cons(_, loc, _) => loc
    Nil | Gen(_) => abort("LStream.pos_next")
  }
}
