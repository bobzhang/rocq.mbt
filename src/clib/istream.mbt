// Port of clib/iStream.ml: purely functional (lazy, memoized) streams.

///|
/// View type to decompose and build streams.
pub enum IStreamNode[A] {
  INil
  ICons(A, IStream[A])
}

///|
priv enum IStreamCell[A] {
  Forced(IStreamNode[A])
  Delayed(() -> IStreamNode[A])
}

///|
/// Type of pure streams.
struct IStream[A] {
  cell : Ref[IStreamCell[A]]
}

///|
pub fn[A] IStream::empty() -> IStream[A] {
  { cell: Ref(Forced(INil)), }
}

///|
/// Append an element in front of a stream.
pub fn[A] IStream::cons(x : A, s : IStream[A]) -> IStream[A] {
  { cell: Ref(Forced(ICons(x, s))), }
}

///|
/// Internalize the laziness of a stream.
pub fn[A] IStream::thunk(f : () -> IStreamNode[A]) -> IStream[A] {
  { cell: Ref(Delayed(f)), }
}

///|
/// Return the head and the tail of a stream, if any.
pub fn[A] IStream::peek(self : IStream[A]) -> IStreamNode[A] {
  match self.cell.val {
    Forced(n) => n
    Delayed(f) => {
      let n = f()
      self.cell.val = Forced(n)
      n
    }
  }
}

///|
/// Whether a stream is empty.
pub fn[A] IStream::is_empty(self : IStream[A]) -> Bool {
  self.peek() is INil
}

///|
/// Append two streams (lazily).
pub fn[A] IStream::app(self : IStream[A], s2 : IStream[A]) -> IStream[A] {
  IStream::thunk(() => {
    match self.peek() {
      INil => s2.peek()
      ICons(x, tl) => ICons(x, tl.app(s2))
    }
  })
}

///|
/// Mapping of streams (lazily).
pub fn[A, B] IStream::map(self : IStream[A], f : (A) -> B) -> IStream[B] {
  IStream::thunk(() => {
    match self.peek() {
      INil => INil
      ICons(x, tl) => ICons(f(x), tl.map(f))
    }
  })
}

///|
/// Iteration over streams.
pub fn[A] IStream::iter(
  self : IStream[A],
  f : (A) -> Unit raise?,
) -> Unit raise? {
  let mut s = self
  while s.peek() is ICons(x, tl) {
    f(x)
    s = tl
  }
}

///|
/// Fold over streams.
pub fn[A, B] IStream::fold(
  self : IStream[B],
  f : (A, B) -> A raise?,
  init : A,
) -> A raise? {
  let mut acc = init
  let mut s = self
  while s.peek() is ICons(x, tl) {
    acc = f(acc, x)
    s = tl
  }
  acc
}

///|
/// Appends recursively a stream of streams.
pub fn[A] IStream::concat(s : IStream[IStream[A]]) -> IStream[A] {
  IStream::thunk(() => {
    match s.peek() {
      INil => INil
      ICons(s1, tl) => s1.app(IStream::concat(tl)).peek()
    }
  })
}

///|
/// Mixing [map] and [filter].
pub fn[A, B] IStream::map_filter(
  self : IStream[A],
  f : (A) -> B?,
) -> IStream[B] {
  IStream::thunk(() => {
    let mut s = self
    while true {
      match s.peek() {
        INil => break INil
        ICons(x, tl) =>
          match f(x) {
            None => s = tl
            Some(y) => break ICons(y, tl.map_filter(f))
          }
      }
    } nobreak {
      INil
    }
  })
}

///|
/// [concat_map(f, l)] is [concat(map(f, l))].
pub fn[A, B] IStream::concat_map(
  self : IStream[A],
  f : (A) -> IStream[B],
) -> IStream[B] {
  IStream::concat(self.map(f))
}

///|
/// Convert an array into a stream.
pub fn[A] IStream::of_array(l : ArrayView[A]) -> IStream[A] {
  let mut s = IStream::empty()
  for i = l.length() - 1; i >= 0; i = i - 1 {
    s = IStream::cons(l[i], s)
  }
  s
}

///|
/// Convert a stream into an array (forcing it).
pub fn[A] IStream::to_array(self : IStream[A]) -> Array[A] {
  let res = []
  self.iter(x => res.push(x))
  res
}

///|
/// Forces the whole stream.
pub fn[A] IStream::force(self : IStream[A]) -> IStream[A] {
  let mut s = self
  while s.peek() is ICons(_, tl) {
    s = tl
  }
  self
}
