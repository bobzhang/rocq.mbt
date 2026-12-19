// Port of clib/hashset.ml: hash sets whose hash function is supplied by
// the caller at each lookup (a specialised [Weak.Make]), used to store the
// canonical representatives of hash-consed values.
//
// Deviation from OCaml (see also PORTING.md): the OCaml table stores its
// elements in WEAK arrays, so a canonical value that is no longer used
// anywhere else is reclaimed by the GC and silently disappears from the
// table. MoonBit has no weak references, weak arrays or ephemerons (there
// is nothing of the kind in moonbitlang/core), so this table holds its
// elements STRONGLY: every value ever hash-consed stays alive as long as the
// table does. Memory consumption therefore only grows; [Hashset::clear]
// (and [clear_hashcons_tables] in hashcons.mbt for the global tables) drop
// all canonical representatives at once. Clearing is always sound: it only
// loses sharing with values hash-consed before the call, never correctness,
// since no code relies on hash-consing for anything but sharing.
//
// Because entries are never collected, the weak-specific bookkeeping of the
// OCaml implementation (bucket shrinking with a rover, the [limit] /
// [oversize] heuristics) is replaced by a plain load-factor based resize.
// The bucket index is [(h land max_int) mod size] as in OCaml.
//
// Hashes are MoonBit [Int]s (32 bits, wrapping) rather than OCaml's 63-bit
// native integers; the combinators of [Combine] use the same formulas and
// constants as OCaml.

///|
/// Hashset.statistics
#derive(Eq, Debug)
pub(all) struct HashsetStats {
  num_bindings : Int32
  num_buckets : Int32
  max_bucket_length : Int32
  bucket_histogram : Array[Int32]
}

///|
/// Hashset.Make(E).t: [eq] is the equality [E.eq] of the functor argument.
pub struct Hashset[T] {
  eq : (T, T) -> Bool
  mut table : Array[Array[T]]
  mut hashes : Array[Array[Int32]]
  mut count : Int32
}

///|
let hashset_max_int : Int32 = 0x7FFFFFFF

///|
fn hashset_get_index(len : Int32, h : Int32) -> Int32 {
  (h & hashset_max_int) % len
}

///|
/// Hashset.Make(E).create: a fresh hashset with initial size [sz] (at
/// least 7).
pub fn[T] Hashset::create(sz : Int32, eq : (T, T) -> Bool) -> Hashset[T] {
  let sz = if sz < 7 { 7 } else { sz }
  {
    eq,
    table: Array::makei(sz, _ => []),
    hashes: Array::makei(sz, _ => []),
    count: 0,
  }
}

///|
/// Hashset.Make(E).clear: drop every element (and so every canonical
/// representative) of the set.
pub fn[T] Hashset::clear(self : Hashset[T]) -> Unit {
  for i in 0..<self.table.length() {
    self.table[i] = []
    self.hashes[i] = []
  }
  self.count = 0
}

///|
/// Number of elements stored in the set.
pub fn[T] Hashset::count(self : Hashset[T]) -> Int32 {
  self.count
}

///|
fn next_sz(n : Int32) -> Int32 {
  3 * n / 2 + 3
}

///|
fn[T] Hashset::resize(self : Hashset[T]) -> Unit {
  let oldlen = self.table.length()
  let newlen = next_sz(oldlen)
  let table : Array[Array[T]] = Array::makei(newlen, _ => [])
  let hashes : Array[Array[Int32]] = Array::makei(newlen, _ => [])
  for i in 0..<oldlen {
    let bucket = self.table[i]
    let hbucket = self.hashes[i]
    for j in 0..<bucket.length() {
      let h = hbucket[j]
      let index = hashset_get_index(newlen, h)
      table[index].push(bucket[j])
      hashes[index].push(h)
    }
  }
  self.table = table
  self.hashes = hashes
}

///|
/// Hashset.Make(E).repr: [repr(h, d)] uses the hash [h] to look for [d] in
/// the set. If an element [eq] to [d] is present, it is returned (it is the
/// canonical representative); otherwise [d] is stored and returned, and will
/// be the canonical representative of its class from now on.
pub fn[T] Hashset::repr(self : Hashset[T], h : Int32, d : T) -> T {
  let index = hashset_get_index(self.table.length(), h)
  let bucket = self.table[index]
  let hbucket = self.hashes[index]
  for i in 0..<bucket.length() {
    if hbucket[i] == h {
      let v = bucket[i]
      if (self.eq)(v, d) {
        return v
      }
    }
  }
  bucket.push(d)
  hbucket.push(h)
  self.count += 1
  if self.count > 2 * self.table.length() {
    self.resize()
  }
  d
}

///|
/// Hashset.Make(E).stats
pub fn[T] Hashset::stats(self : Hashset[T]) -> HashsetStats {
  let mut max_length = 0
  for bucket in self.table {
    if bucket.length() > max_length {
      max_length = bucket.length()
    }
  }
  let histogram = Array::make(max_length + 1, 0)
  for bucket in self.table {
    histogram[bucket.length()] += 1
  }
  let mut num = 0
  let mut len = 0
  for i, k in histogram {
    num += k * i
    len += k
  }
  {
    num_bindings: num,
    num_buckets: len,
    max_bucket_length: histogram.length(),
    bucket_histogram: histogram,
  }
}

///|
/// Hashset.Combine: helpers to combine hash keys in a similar way as
/// [Hashtbl.hash] does. The constants [alpha] and [beta] are prime numbers
/// chosen empirically (same values as OCaml).
pub enum Combine {}

///|
let combine_alpha : Int32 = 65599

///|
let combine_beta : Int32 = 7

///|
/// Hashset.Combine.combine
pub fn Combine::combine(x : Int32, y : Int32) -> Int32 {
  x * combine_alpha + y
}

///|
/// Hashset.Combine.combine3
pub fn Combine::combine3(x : Int32, y : Int32, z : Int32) -> Int32 {
  Combine::combine(x, Combine::combine(y, z))
}

///|
/// Hashset.Combine.combine4
pub fn Combine::combine4(x : Int32, y : Int32, z : Int32, t : Int32) -> Int32 {
  Combine::combine(x, Combine::combine3(y, z, t))
}

///|
/// Hashset.Combine.combine5
pub fn Combine::combine5(
  x : Int32,
  y : Int32,
  z : Int32,
  t : Int32,
  u : Int32,
) -> Int32 {
  Combine::combine(x, Combine::combine4(y, z, t, u))
}

///|
/// Hashset.Combine.combinesmall
pub fn Combine::combinesmall(x : Int32, y : Int32) -> Int32 {
  combine_beta * x + y
}

// ------------------------------------------------------------------------
// OCaml-width hashes. OCaml computes [Hashset.Combine] on 63-bit native
// integers, and [HMap] (clib/hMap.ml) orders its buckets by that value
// ([Int.Map], signed comparison). The functions below compute the same
// values: arithmetic is done modulo 2^64 on [Int64] (which agrees with
// OCaml's arithmetic modulo 2^63 on the low 63 bits) and [ocaml_int]
// brings the result back to OCaml's signed 63-bit range.
// ------------------------------------------------------------------------

///|
/// The OCaml native-integer value of [x] taken modulo 2^63 (sign-extends
/// bit 62).
pub fn ocaml_int(x : Int64) -> Int64 {
  x << 1 >> 1
}

///|
/// Hashset.Combine.combine on OCaml-width integers (not normalised: apply
/// [ocaml_int] to the final result).
pub fn Combine::combine64(x : Int64, y : Int64) -> Int64 {
  x * 65599L + y
}

///|
/// Hashset.Combine.combine3 on OCaml-width integers.
pub fn Combine::combine3_64(x : Int64, y : Int64, z : Int64) -> Int64 {
  Combine::combine64(x, Combine::combine64(y, z))
}

///|
/// Hashset.Combine.combinesmall on OCaml-width integers.
pub fn Combine::combinesmall64(x : Int64, y : Int64) -> Int64 {
  7L * x + y
}
