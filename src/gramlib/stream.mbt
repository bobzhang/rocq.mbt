// Port of gramlib/stream.ml: lazy streams whose generator needs an
// environment of type `E`.
//
// Deviations:
// * Left out: `of_channel` / the `Sbuffio` constructor (no in_channel in
//   MoonBit's core library).
// * Upstream character streams are streams of bytes (OCaml `char`), and
//   the lexer decodes UTF-8 itself; here they are streams of MoonBit `Char`s
//   (Unicode code points). So that `count` (hence every `Loc.t` built by the
//   lexer) is still a byte offset, as upstream, a stream carries the
//   `weight` of its elements: `count` advances by `weight(a)` when `a` is
//   junked (and `npeek` restores it by the same amount). Streams built by
//   `of_string` and `from_chars` (the `Stream.from` of a `char` stream)
//   weigh each `Char` by the length of its UTF-8 encoding; `from` and
//   `empty` streams weigh every element 1, as upstream (token streams and
//   other non-character streams are unchanged). Element indices (`npeek`,
//   `nth`, `njunk`) still count elements, i.e. characters: an upstream
//   `Stream.njunk () loc.bp s` that skips to a byte offset must skip the
//   characters encoded by those bytes.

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
  /// How much [count] advances when an element is junked (see the header).
  priv weight : (A) -> Int32
}

///|
fn[A] unit_weight(_ : A) -> Int32 {
  1
}

///|
/// `Stream.from ?offset f`.
pub fn[E, A] Stream::from(offset~ : Int32 = 0, f : (E) -> A?) -> Stream[E, A] {
  { count: offset, data: Sgen({ curr: None, func: f, }), weight: unit_weight, }
}

///|
/// `Stream.empty ()`.
pub fn[E, A] Stream::empty() -> Stream[E, A] {
  { count: 0, data: Sempty, weight: unit_weight, }
}

///|
/// The length of the UTF-8 encoding of [c] (3 for a lone surrogate, as in
/// its WTF-8 encoding).
fn utf8_length(c : Char) -> Int32 {
  let n = c.to_int()
  if n < 0x80 {
    1
  } else if n < 0x800 {
    2
  } else if n < 0x10000 {
    3
  } else {
    4
  }
}

///|
/// `Stream.from ?offset f` for a character stream: as [from], but [count]
/// counts the bytes of the UTF-8 encoding of the junked characters, as
/// upstream's byte streams do; [offset] is in bytes too. Use it wherever
/// upstream builds a [char] stream with [Stream.from].
pub fn[E] Stream::from_chars(
  offset~ : Int32 = 0,
  f : (E) -> Char?,
) -> Stream[E, Char] {
  { count: offset, data: Sgen({ curr: None, func: f, }), weight: utf8_length, }
}

///|
/// `Stream.of_string ?offset s`. As upstream, [count] is a byte offset
/// (in the UTF-8 encoding of [s]), starting at [offset] (in bytes too).
pub fn Stream::of_string(offset~ : Int32 = 0, s : String) -> Stream[Unit, Char] {
  let chars = s.to_array()
  let i = Ref(0)
  Stream::from_chars(offset~, fn(_) {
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
/// `Stream.count`: number of discarded elements (bytes for the character
/// streams of [of_string]; see the header).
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
    Scons(a, d) => {
      self.count += (self.weight)(a)
      self.data = d
    }
    Sgen({ curr: Some(a), .. } as g) => {
      // as upstream, junking a cached end of stream ([Some None]) still
      // counts 1
      self.count += match a {
        Some(a) => (self.weight)(a)
        None => 1
      }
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
/// Returns the elements, the data to restore and the total weight junked.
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
        (al.prepend(a), Scons(a, d), k + (self.weight)(a))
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
