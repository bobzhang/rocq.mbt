// Port of the Rocq-specific helpers of clib/cArray.ml (functions already
// provided by MoonBit's [Array] are not duplicated). Higher-order functions
// are error-polymorphic ([raise?]). Size mismatches abort, as OCaml raises
// [Invalid_argument].

///|
/// Namespace for the functions of the [CArray] module.
pub enum CArray {}

///|
/// CArray.compare: first the sizes, then the elements from the LAST one
/// down to the first (a lexicographic order on the reversed arrays). The
/// physical-equality shortcut of OCaml ([v1 == v2] gives [0] without
/// calling [cmp]) is not ported.
pub fn[A] CArray::compare(
  cmp : (A, A) -> Int32 raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[A],
) -> Int32 raise? {
  let len = v1.length()
  let c = len.compare(v2.length())
  if c != 0 {
    return c
  }
  for i = len - 1; i >= 0; i = i - 1 {
    let c = cmp(v1[i], v2[i])
    if c != 0 {
      return c
    }
  }
  0
}

///|
/// Lift an equality to arrays.
pub fn[A] CArray::equal(
  eq : (A, A) -> Bool raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[A],
) -> Bool raise? {
  if v1.length() != v2.length() {
    return false
  }
  for i in 0..<v1.length() {
    if !eq(v1[i], v2[i]) {
      return false
    }
  }
  true
}

///|
fn check_len(
  n1 : Int32,
  n2 : Int32,
  name : String,
) -> Unit raise InvalidArgument {
  if n1 != n2 {
    raise InvalidArgument(name)
  }
}

///|
/// [false] when the sizes differ.
pub fn[A, B] CArray::exists2(
  f : (A, B) -> Bool raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[B],
) -> Bool raise? {
  // CArray.exists2: [false] when the sizes differ; scans right to left.
  if v1.length() != v2.length() {
    return false
  }
  for i = v1.length() - 1; i >= 0; i = i - 1 {
    if f(v1[i], v2[i]) {
      return true
    }
  }
  false
}

///|
/// [false] when the sizes differ.
pub fn[A, B] CArray::for_all2(
  f : (A, B) -> Bool raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[B],
) -> Bool raise? {
  if v1.length() != v2.length() {
    return false
  }
  // Right to left, as CArray.for_all2.
  for i = v1.length() - 1; i >= 0; i = i - 1 {
    if !f(v1[i], v2[i]) {
      return false
    }
  }
  true
}

///|
/// [false] when the sizes differ.
pub fn[A, B, C] CArray::for_all3(
  f : (A, B, C) -> Bool raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[B],
  v3 : ArrayView[C],
) -> Bool raise? {
  if v1.length() != v2.length() || v1.length() != v3.length() {
    return false
  }
  // Right to left, as CArray.for_all3.
  for i = v1.length() - 1; i >= 0; i = i - 1 {
    if !f(v1[i], v2[i], v3[i]) {
      return false
    }
  }
  true
}

///|
/// [for_all_i(f, i0, v)]: [f(i0 + k, v[k])] holds for all [k].
pub fn[A] CArray::for_all_i(
  f : (Int32, A) -> Bool raise?,
  i0 : Int32,
  v : ArrayView[A],
) -> Bool raise? {
  for i in 0..<v.length() {
    if !f(i0 + i, v[i]) {
      return false
    }
  }
  true
}

///|
pub fn[A] CArray::findi(
  f : (Int32, A) -> Bool raise?,
  v : ArrayView[A],
) -> Int32? raise? {
  for i in 0..<v.length() {
    if f(i, v[i]) {
      return Some(i)
    }
  }
  None
}

///|
/// First result which is not [None].
pub fn[A, B, C] CArray::find2_map(
  f : (A, B) -> C? raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[B],
) -> C? raise {
  check_len(v1.length(), v2.length(), "Array.find2_map")
  for i in 0..<v1.length() {
    match f(v1[i], v2[i]) {
      Some(x) => return Some(x)
      None => ()
    }
  }
  None
}

///|
/// [chop(i, a)] returns [(a1, a2)] with [a = a1 + a2] and [a1.length() = i].
pub fn[A] CArray::chop(
  n : Int32,
  v : ArrayView[A],
) -> (Array[A], Array[A]) raise Failure {
  if n < 0 || n > v.length() {
    raise Failure("Array.chop")
  }
  (v[0:n].to_owned(), v[n:].to_owned())
}

///|
pub fn[A, B] CArray::fold_left_i(
  f : (Int32, A, B) -> A raise?,
  init : A,
  v : ArrayView[B],
) -> A raise? {
  let mut acc = init
  for i in 0..<v.length() {
    acc = f(i, acc, v[i])
  }
  acc
}

///|
pub fn[A, B] CArray::fold_right_i(
  f : (Int32, B, A) -> A raise?,
  v : ArrayView[B],
  init : A,
) -> A raise? {
  let mut acc = init
  for i = v.length() - 1; i >= 0; i = i - 1 {
    acc = f(i, v[i], acc)
  }
  acc
}

///|
pub fn[A, B, C] CArray::fold_left2(
  f : (A, B, C) -> A raise?,
  init : A,
  v1 : ArrayView[B],
  v2 : ArrayView[C],
) -> A raise {
  check_len(v1.length(), v2.length(), "Array.fold_left2")
  let mut acc = init
  for i in 0..<v1.length() {
    acc = f(acc, v1[i], v2[i])
  }
  acc
}

///|
pub fn[A, B, C] CArray::fold_left2_i(
  f : (Int32, A, B, C) -> A raise?,
  init : A,
  v1 : ArrayView[B],
  v2 : ArrayView[C],
) -> A raise {
  check_len(v1.length(), v2.length(), "Array.fold_left2_i")
  let mut acc = init
  for i in 0..<v1.length() {
    acc = f(i, acc, v1[i], v2[i])
  }
  acc
}

///|
pub fn[A, B, C] CArray::fold_right2(
  f : (A, B, C) -> C raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[B],
  init : C,
) -> C raise {
  check_len(v1.length(), v2.length(), "Array.fold_right2")
  let mut acc = init
  for i = v1.length() - 1; i >= 0; i = i - 1 {
    acc = f(v1[i], v2[i], acc)
  }
  acc
}

///|
/// Fold starting at index [n].
pub fn[A, B] CArray::fold_left_from(
  n : Int32,
  f : (A, B) -> A raise?,
  init : A,
  v : ArrayView[B],
) -> A raise? {
  let mut acc = init
  for i in n..<v.length() {
    acc = f(acc, v[i])
  }
  acc
}

///|
pub fn[A, B, C] CArray::map2_i(
  f : (Int32, A, B) -> C raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[B],
) -> Array[C] raise {
  check_len(v1.length(), v2.length(), "Array.map2_i")
  let res = []
  for i in 0..<v1.length() {
    res.push(f(i, v1[i], v2[i]))
  }
  res
}

///|
pub fn[A, B, C, D] CArray::map3(
  f : (A, B, C) -> D raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[B],
  v3 : ArrayView[C],
) -> Array[D] raise {
  check_len(v1.length(), v2.length(), "Array.map3")
  check_len(v1.length(), v3.length(), "Array.map3")
  let res = []
  for i in 0..<v1.length() {
    res.push(f(v1[i], v2[i], v3[i]))
  }
  res
}

///|
/// [fold_left_map(f, e0, [l1, ..., ln]) = (en, [k1, ..., kn])] where
/// [(ei, ki) = f(e(i-1), li)].
pub fn[A, B, C] CArray::fold_left_map(
  f : (A, B) -> (A, C) raise?,
  init : A,
  v : ArrayView[B],
) -> (A, Array[C]) raise? {
  let mut acc = init
  let res = []
  for x in v {
    let (a, c) = f(acc, x)
    acc = a
    res.push(c)
  }
  (acc, res)
}

///|
pub fn[A, B, C] CArray::fold_left_map_i(
  f : (Int32, A, B) -> (A, C) raise?,
  init : A,
  v : ArrayView[B],
) -> (A, Array[C]) raise? {
  let mut acc = init
  let res = []
  for i, x in v {
    let (a, c) = f(i, acc, x)
    acc = a
    res.push(c)
  }
  (acc, res)
}

///|
/// Same as [fold_left_map], folding on the right.
pub fn[A, B, C] CArray::fold_right_map(
  f : (A, C) -> (B, C) raise?,
  v : ArrayView[A],
  init : C,
) -> (Array[B], C) raise? {
  let n = v.length()
  let res : Array[B?] = Array::make(n, None)
  let mut acc = init
  for i = n - 1; i >= 0; i = i - 1 {
    let (b, c) = f(v[i], acc)
    res[i] = Some(b)
    acc = c
  }
  (res.map(x => x.unwrap()), acc)
}

///|
pub fn[A, B, C, D] CArray::fold_left2_map(
  f : (A, B, C) -> (A, D) raise?,
  init : A,
  v1 : ArrayView[B],
  v2 : ArrayView[C],
) -> (A, Array[D]) raise {
  check_len(v1.length(), v2.length(), "Array.fold_left2_map")
  let mut acc = init
  let res = []
  for i in 0..<v1.length() {
    let (a, d) = f(acc, v1[i], v2[i])
    acc = a
    res.push(d)
  }
  (acc, res)
}

///|
pub fn[A, B, C, D] CArray::fold_right2_map(
  f : (A, B, C) -> (D, C) raise?,
  v1 : ArrayView[A],
  v2 : ArrayView[B],
  init : C,
) -> (Array[D], C) raise {
  check_len(v1.length(), v2.length(), "Array.fold_right2_map")
  let n = v1.length()
  let res : Array[D?] = Array::make(n, None)
  let mut acc = init
  for i = n - 1; i >= 0; i = i - 1 {
    let (d, c) = f(v1[i], v2[i], acc)
    res[i] = Some(d)
    acc = c
  }
  (res.map(x => x.unwrap()), acc)
}

///|
/// Whether every element of the array is unique.
pub fn[A : Eq] CArray::distinct(v : ArrayView[A]) -> Bool {
  for i in 0..<v.length() {
    for j in (i + 1)..<v.length() {
      if v[i] == v[j] {
        return false
      }
    }
  }
  true
}

///|
pub fn[A] CArray::transpose(a : ArrayView[Array[A]]) -> Array[Array[A]] {
  if a.length() == 0 {
    return []
  }
  let n = a[0].length()
  Array::makei(n, j => Array::makei(a.length(), i => a[i][j]))
}

///|
/// [filter_with(b, a)] selects the elements of [a] whose corresponding
/// element in [b] is [true].
pub fn[A] CArray::filter_with(
  filter : ArrayView[Bool],
  v : ArrayView[A],
) -> Array[A] raise {
  check_len(filter.length(), v.length(), "Array.filter_with")
  let res = []
  for i in 0..<v.length() {
    if filter[i] {
      res.push(v[i])
    }
  }
  res
}

///|
/// [Array.Smart.map]: if no element is changed (physically) by [f], return
/// the array itself.
pub fn[A] CArray::smart_map(
  f : (A) -> A raise?,
  v : Array[A],
) -> Array[A] raise? {
  let len = v.length()
  let mut i = 0
  while i < len {
    let x = v[i]
    let y = f(x)
    if physical_equal(x, y) {
      i += 1
    } else {
      let ans = v.copy()
      ans[i] = y
      i += 1
      while i < len {
        let x = ans[i]
        let y = f(x)
        if !physical_equal(x, y) {
          ans[i] = y
        }
        i += 1
      }
      return ans
    }
  }
  v
}

///|
/// [Array.Smart.map_i].
pub fn[A] CArray::smart_map_i(
  f : (Int32, A) -> A raise?,
  v : Array[A],
) -> Array[A] raise? {
  let mut res = v
  for i in 0..<v.length() {
    let x = v[i]
    let y = f(i, x)
    if !physical_equal(x, y) {
      if physical_equal(res, v) {
        res = v.copy()
      }
      res[i] = y
    }
  }
  res
}

///|
/// [Array.Smart.map2]: [f] applied to both arrays, returning the second one
/// when nothing changed.
pub fn[A, B] CArray::smart_map2(
  f : (A, B) -> B raise?,
  v1 : Array[A],
  v2 : Array[B],
) -> Array[B] raise {
  check_len(v1.length(), v2.length(), "Array.Smart.map2")
  let mut res = v2
  for i in 0..<v2.length() {
    let x = v2[i]
    let y = f(v1[i], x)
    if !physical_equal(x, y) {
      if physical_equal(res, v2) {
        res = v2.copy()
      }
      res[i] = y
    }
  }
  res
}

///|
/// [Array.Smart.fold_left_map]: as [fold_left_map] but returns the original
/// array when no element changed.
pub fn[A, B] CArray::smart_fold_left_map(
  f : (A, B) -> (A, B) raise?,
  init : A,
  v : Array[B],
) -> (A, Array[B]) raise? {
  let mut acc = init
  let mut res = v
  for i in 0..<v.length() {
    let x = v[i]
    let (a, y) = f(acc, x)
    acc = a
    if !physical_equal(x, y) {
      if physical_equal(res, v) {
        res = v.copy()
      }
      res[i] = y
    }
  }
  (acc, res)
}

///|
/// [Array.Smart.fold_left2_map].
pub fn[A, B, C] CArray::smart_fold_left2_map(
  f : (A, B, C) -> (A, C) raise?,
  init : A,
  v1 : Array[B],
  v2 : Array[C],
) -> (A, Array[C]) raise {
  check_len(v1.length(), v2.length(), "Array.Smart.fold_left2_map")
  let mut acc = init
  let mut res = v2
  for i in 0..<v2.length() {
    let x = v2[i]
    let (a, y) = f(acc, v1[i], x)
    acc = a
    if !physical_equal(x, y) {
      if physical_equal(res, v2) {
        res = v2.copy()
      }
      res[i] = y
    }
  }
  (acc, res)
}
