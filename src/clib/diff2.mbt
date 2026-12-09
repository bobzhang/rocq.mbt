// Port of clib/diff2.ml (copied upstream from
// https://github.com/leque/ocaml-diff.git, renamed from "diff.ml";
// Copyright (C) 2016 OOHASHI Daichi, MIT licence).
//
// An implementation of Eugene Myers' O(ND) Difference Algorithm [1], a port
// of the util.lcs module of the Gauche Scheme interpreter.
//
//   [1] Eugene Myers, An O(ND) Difference Algorithm and Its Variations,
//       Algorithmica Vol. 1 No. 2, pp. 251-266, 1986.
//
// Deviations:
// * The polymorphic variants ['a common] / ['a edit] are the enum
//   [Diff2Edit[A]] ([Removed], [Added], [Common]); [lcs] returns the
//   common elements as tuples [(pos1, pos2, elem)] (the payload of
//   [`Common]).
// * The functor [Make (M : SeqType)] is [Diff2::make(seq)], where [seq] is a
//   record of the [get]/[length] functions of the sequence type
//   ([Diff2SeqType[T, E]]); the [S] operations are methods of the result.
// * [?(equal = (=))] is [equal~ : (E, E) -> Bool = (x, y) => x == y], so the
//   element type must implement [Eq].
// * [fold_left]/[iter] take error-polymorphic callbacks.
// * [assert (d <= mn)] aborts.

///|
/// [Diff2.edit]: an element of the diff of two sequences.
#derive(Eq, Debug)
pub(all) enum Diff2Edit[A] {
  /// [`Removed (pos, e)]: [e] is only in the first sequence, at [pos].
  Removed(Int32, A)
  /// [`Added (pos, e)]: [e] is only in the second sequence, at [pos].
  Added(Int32, A)
  /// [`Common (pos1, pos2, e)]: [e] is in both sequences.
  Common(Int32, Int32, A)
}

///|
/// [Diff2.SeqType]: the input signature of [Diff2.Make].
pub(all) struct Diff2SeqType[T, E] {
  /// [get t n] returns the [n]-th element of the sequence [t].
  get : (T, Int32) -> E
  /// [length t] returns the length of the sequence [t].
  length : (T) -> Int32
}

///|
/// [Diff2.S]: the result of [Diff2.Make].
pub struct Diff2[T, E] {
  priv seq : Diff2SeqType[T, E]
}

///|
/// [Diff2.Make (M)]
pub fn[T, E] Diff2::make(seq : Diff2SeqType[T, E]) -> Diff2[T, E] {
  { seq, }
}

///|
/// [lcs ~equal seq1 seq2] computes the longest common subsequence of [seq1]
/// and [seq2]. Elements are [(pos1, pos2, e)] where [e] is an element,
/// [pos1] its position in [seq1] and [pos2] its position in [seq2].
pub fn[T, E : Eq] Diff2::lcs(
  self : Diff2[T, E],
  equal~ : (E, E) -> Bool = (x, y) => x == y,
  a : T,
  b : T,
) -> @list.List[(Int32, Int32, E)] {
  let get_elt = self.seq.get
  let n = (self.seq.length)(a)
  let m = (self.seq.length)(b)
  let mn = m + n
  let sz = 2 * mn + 1
  let vd : Array[Int32] = Array::make(sz, 0)
  let vl : Array[Int32] = Array::make(sz, 0)
  let vr : Array[@list.List[(Int32, Int32, E)]] = Array::make(
    sz,
    @list.List([]),
  )
  fn finish() {
    let mut maxl = 0
    let mut r : @list.List[(Int32, Int32, E)] = @list.List([])
    for i = -mn; i <= mn; i = i + 1 {
      if vl[i + mn] > maxl {
        maxl = vl[i + mn]
        r = vr[i + mn]
      }
    }
    r.rev()
  }

  if mn == 0 {
    return @list.List([])
  }
  // For d <- 0 to mn Do
  for d = 0; ; d = d + 1 {
    if !(d <= mn) {
      abort("Diff2.lcs: assertion failed (d <= mn)")
    }
    // For k <- -d to d in steps of 2 Do
    for k = -d; k <= d; k = k + 2 {
      let (x0, l0, r0) = if k == -d ||
        (k != d && vd[k - 1 + mn] < vd[k + 1 + mn]) {
        (vd[k + 1 + mn], vl[k + 1 + mn], vr[k + 1 + mn])
      } else {
        (vd[k - 1 + mn] + 1, vl[k - 1 + mn], vr[k - 1 + mn])
      }
      let mut x = x0
      let mut y = x0 - k
      let mut l = l0
      let mut r = r0
      while x < n && y < m && equal(get_elt(a, x), get_elt(b, y)) {
        r = r.prepend((x, y, get_elt(a, x)))
        x = x + 1
        y = y + 1
        l = l + 1
      }
      vd[k + mn] = x
      vl[k + mn] = l
      vr[k + mn] = r
      if x >= n && y >= m {
        // Stop
        return finish()
      }
    }
  }
  panic()
}

///|
/// [fold_left ~equal ~f ~init seq1 seq2] is
/// [diff ~equal seq1 seq2 |> ListLabels.fold_left ~f ~init], without
/// creating an intermediate list.
pub fn[T, E : Eq, A] Diff2::fold_left(
  self : Diff2[T, E],
  equal~ : (E, E) -> Bool = (x, y) => x == y,
  f~ : (A, Diff2Edit[E]) -> A raise?,
  init~ : A,
  a : T,
  b : T,
) -> A raise? {
  let get_elt = self.seq.get
  let len_a = (self.seq.length)(a)
  let len_b = (self.seq.length)(b)
  let mut acc = init
  let mut apos = 0
  let mut bpos = 0
  for c in self.lcs(equal~, a, b) {
    let (aoff, boff, e) = c
    for i = apos; i < aoff; i = i + 1 {
      acc = f(acc, Removed(i, get_elt(a, i)))
    }
    for i = bpos; i < boff; i = i + 1 {
      acc = f(acc, Added(i, get_elt(b, i)))
    }
    acc = f(acc, Common(aoff, boff, e))
    apos = aoff + 1
    bpos = boff + 1
  }
  for i = apos; i < len_a; i = i + 1 {
    acc = f(acc, Removed(i, get_elt(a, i)))
  }
  for i = bpos; i < len_b; i = i + 1 {
    acc = f(acc, Added(i, get_elt(b, i)))
  }
  acc
}

///|
/// [diff ~equal seq1 seq2] computes the diff of [seq1] and [seq2]. As
/// upstream, the result is built by consing each edit onto the
/// accumulator, so the edits come last-first.
pub fn[T, E : Eq] Diff2::diff(
  self : Diff2[T, E],
  equal~ : (E, E) -> Bool = (x, y) => x == y,
  a : T,
  b : T,
) -> @list.List[Diff2Edit[E]] {
  self.fold_left(equal~, f=(xs, x) => xs.prepend(x), init=@list.List([]), a, b)
}

///|
/// [iter ~equal ~f seq1 seq2] is
/// [diff ~equal seq1 seq2 |> ListLabels.iter ~f], without creating an
/// intermediate list.
pub fn[T, E : Eq] Diff2::iter(
  self : Diff2[T, E],
  equal~ : (E, E) -> Bool = (x, y) => x == y,
  f~ : (Diff2Edit[E]) -> Unit raise?,
  a : T,
  b : T,
) -> Unit raise? {
  self.fold_left(equal~, f=(_, x) => f(x), init=(), a, b)
}
