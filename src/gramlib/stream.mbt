// Port of gramlib/stream.ml: lazy streams whose generator needs an
// environment of type `E`.
//
// Left out: `of_channel` / the `Sbuffio` constructor (no in_channel in
// MoonBit's core library).

///|
priv enum StreamData[E, A] {
  Sempty
  Scons(A, StreamData[E, A])
  Sgen(StreamGen[E, A])
}

///|
priv struct StreamGen[E, A] {
  mut curr : A?? // None: not yet computed; Some(x): cached result
  func : (E) -> A?
}

///|
/// `('e, 'a) Stream.t`.
pub struct Stream[E, A] {
  priv mut count : Int32
  priv mut data : StreamData[E, A]
}

///|
/// `Stream.from ?offset f`.
pub fn[E, A] Stream::from(offset~ : Int32 = 0, f : (E) -> A?) -> Stream[E, A] {
  { count: offset, data: Sgen({ curr: None, func: f, }), }
}

///|
/// `Stream.empty ()`.
pub fn[E, A] Stream::empty() -> Stream[E, A] {
  { count: 0, data: Sempty, }
}

///|
/// `Stream.of_string ?offset s`.
pub fn Stream::of_string(offset~ : Int32 = 0, s : String) -> Stream[Unit, Char] {
  let chars = s.to_array()
  let i = Ref(0)
  Stream::from(offset~, fn(_) {
    let c = i.val
    if c < chars.length() {
      i.val = c + 1
      Some(chars[c])
    } else {
      None
    }
  })
}

///|
/// `Stream.count`: number of discarded elements.
pub fn[E, A] Stream::count(self : Stream[E, A]) -> Int32 {
  self.count
}

///|
/// `Stream.peek`.
pub fn[E, A] Stream::peek(self : Stream[E, A], e : E) -> A? {
  match self.data {
    Sempty => None
    Scons(a, _) => Some(a)
    Sgen({ curr: Some(a), .. }) => a
    Sgen(g) => {
      let x = (g.func)(e)
      g.curr = Some(x)
      x
    }
  }
}

///|
/// `Stream.junk`.
pub fn[E, A] Stream::junk(self : Stream[E, A], e : E) -> Unit {
  match self.data {
    Scons(_, d) => {
      self.count += 1
      self.data = d
    }
    Sgen({ curr: Some(_), .. } as g) => {
      self.count += 1
      g.curr = None
    }
    Sempty => ()
    Sgen({ curr: None, .. }) =>
      match self.peek(e) {
        None => ()
        Some(_) => self.junk(e)
      }
  }
}

///|
fn[E, A] Stream::nget(
  self : Stream[E, A],
  e : E,
  n : Int32,
) -> (@list.List[A], StreamData[E, A], Int32) {
  if n <= 0 {
    (@list.List([]), self.data, 0)
  } else {
    match self.peek(e) {
      Some(a) => {
        self.junk(e)
        let (al, d, k) = self.nget(e, n - 1)
        (al.prepend(a), Scons(a, d), k + 1)
      }
      None => (@list.List([]), self.data, 0)
    }
  }
}

///|
/// `Stream.npeek e n s`: the first `n` elements (or fewer), not consumed.
pub fn[E, A] Stream::npeek(self : Stream[E, A], e : E, n : Int32) -> Array[A] {
  let (al, d, len) = self.nget(e, n)
  self.count = self.count - len
  self.data = d
  al.to_array()
}

///|
/// `Stream.nth e n s`: the `n`th (0-indexed) element without consuming.
pub fn[E, A] Stream::nth(self : Stream[E, A], e : E, n : Int32) -> A? {
  let l = self.npeek(e, n + 1)
  if n < l.length() {
    Some(l[n])
  } else {
    None
  }
}

///|
/// `Stream.njunk e n s`.
pub fn[E, A] Stream::njunk(self : Stream[E, A], e : E, n : Int32) -> Unit {
  for _ in 0..<n {
    self.junk(e)
  }
}

///|
/// `Stream.next e s`.
pub fn[E, A] Stream::next(self : Stream[E, A], e : E) -> A? {
  match self.peek(e) {
    Some(_) as a => {
      self.junk(e)
      a
    }
    None => None
  }
}

///|
/// `Stream.is_empty e s`.
pub fn[E, A] Stream::is_empty(self : Stream[E, A], e : E) -> Bool {
  self.peek(e) is None
}
