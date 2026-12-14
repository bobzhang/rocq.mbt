// OCaml's [Hashtbl] (not an upstream module of coqdoc): the iteration
// order of a few tables of Index is observable (it decides the order of
// the index entries with the same name, and the order of the per-kind
// indexes), so they are reproduced exactly: the generic hash
// ([caml_hash], MurmurHash3-based, seed 0, as in a program run without
// [OCAMLRUNPARAM=R]) of strings and of constant constructors, buckets
// holding the most recent binding first, an initial size which is the
// power of 2 above the size given to [Hashtbl.create] (at least 16),
// doubling when the number of bindings exceeds twice the number of
// buckets (keeping the order of the bindings of each bucket), [iter] and
// [fold] visiting the buckets in order. The tables whose order is not
// observable use MoonBit maps.

///|
fn caml_hash_mix(h : UInt, d : UInt) -> UInt {
  let mut d = d * 0xcc9e2d51U
  d = (d << 15) | (d >> 17)
  d = d * 0x1b873593U
  let mut h = h ^ d
  h = (h << 13) | (h >> 19)
  h * 5U + 0xe6546b64U
}

///|
fn caml_hash_final(h : UInt) -> Int {
  let mut h = h ^ (h >> 16)
  h = h * 0x85ebca6bU
  h = h ^ (h >> 13)
  h = h * 0xc2b2ae35U
  h = h ^ (h >> 16)
  (h & 0x3FFFFFFFU).reinterpret_as_int()
}

///|
/// [Hashtbl.hash s] for a string (a byte string).
fn caml_hash_string(s : String) -> Int {
  let len = s.length()
  let b = (i : Int) => bch(s, i).to_int().reinterpret_as_uint()
  let mut h = 0U
  let mut i = 0
  while i + 4 <= len {
    let w = b(i) | (b(i + 1) << 8) | (b(i + 2) << 16) | (b(i + 3) << 24)
    h = caml_hash_mix(h, w)
    i += 4
  }
  match len & 3 {
    3 => h = caml_hash_mix(h, (b(i + 2) << 16) | (b(i + 1) << 8) | b(i))
    2 => h = caml_hash_mix(h, (b(i + 1) << 8) | b(i))
    1 => h = caml_hash_mix(h, b(i))
    _ => ()
  }
  h = h ^ len.reinterpret_as_uint()
  caml_hash_final(h)
}

///|
/// [Hashtbl.hash n] for an immediate value (an integer, a constant
/// constructor of index [n]): the tagged value [2n+1] is mixed.
fn caml_hash_int(n : Int) -> Int {
  let d = n.to_int64() * 2L + 1L
  let x = ((d >> 32) ^ (d >> 63) ^ d).to_int().reinterpret_as_uint()
  caml_hash_final(caml_hash_mix(0U, x))
}

///|
/// An OCaml hash table (see the header).
priv struct OHashtbl[K, V] {
  mut data : Array[Array[(K, V)]]
  mut size : Int
  hash : (K) -> Int
}

///|
/// [Hashtbl.create n]
fn[K, V] OHashtbl::create(n : Int, hash : (K) -> Int) -> OHashtbl[K, V] {
  let mut s = 16
  while s < n {
    s = s * 2
  }
  { data: Array::makei(s, _ => []), size: 0, hash }
}

///|
fn[K, V] OHashtbl::index(self : OHashtbl[K, V], k : K) -> Int {
  (self.hash)(k) & (self.data.length() - 1)
}

///|
fn[K, V] OHashtbl::resize(self : OHashtbl[K, V]) -> Unit {
  let n = self.data.length() * 2
  let ndata : Array[Array[(K, V)]] = Array::makei(n, _ => [])
  for bucket in self.data {
    for kv in bucket {
      ndata[(self.hash)(kv.0) & (n - 1)].push(kv)
    }
  }
  self.data = ndata
}

///|
/// [Hashtbl.add]
fn[K, V] OHashtbl::add(self : OHashtbl[K, V], k : K, v : V) -> Unit {
  let i = self.index(k)
  self.data[i].insert(0, (k, v))
  self.size += 1
  if self.size > 2 * self.data.length() {
    self.resize()
  }
}

///|
/// [Hashtbl.replace]
fn[K : Eq, V] OHashtbl::replace(self : OHashtbl[K, V], k : K, v : V) -> Unit {
  let i = self.index(k)
  let bucket = self.data[i]
  for j in 0..<bucket.length() {
    if bucket[j].0 == k {
      bucket[j] = (k, v)
      return
    }
  }
  self.add(k, v)
}

///|
/// [Hashtbl.find_opt]
fn[K : Eq, V] OHashtbl::find_opt(self : OHashtbl[K, V], k : K) -> V? {
  for kv in self.data[self.index(k)] {
    if kv.0 == k {
      return Some(kv.1)
    }
  }
  None
}

///|
/// [Hashtbl.iter]
fn[K, V] OHashtbl::iter(
  self : OHashtbl[K, V],
  f : (K, V) -> Unit raise?,
) -> Unit raise? {
  for bucket in self.data {
    for kv in bucket {
      f(kv.0, kv.1)
    }
  }
}

///|
/// [Hashtbl.fold]
fn[K, V, A] OHashtbl::fold(
  self : OHashtbl[K, V],
  f : (K, V, A) -> A,
  init : A,
) -> A {
  let mut acc = init
  for bucket in self.data {
    for kv in bucket {
      acc = f(kv.0, kv.1, acc)
    }
  }
  acc
}

///|
/// [Hashtbl.reset]
fn[K, V] OHashtbl::clear_to(self : OHashtbl[K, V], n : Int) -> Unit {
  let mut s = 16
  while s < n {
    s = s * 2
  }
  self.data = Array::makei(s, _ => [])
  self.size = 0
}
