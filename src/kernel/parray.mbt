// Port of kernel/parray.ml: persistent arrays with rerooting (Baker's trick).
// Indices are unsigned 63-bit integers represented as Int64.

///|
pub let parray_max_length : Int64 = 4194303L

///|
priv enum PKind[A] {
  PArr(Array[A], A)
  Updated(Int32, A, Parray[A])
}

///|
struct Parray[A] {
  mut kind : PKind[A]
}

///|
fn trunc_size(n : Int64) -> Int32 {
  if 0L <= n && n < parray_max_length {
    n.to_int()
  } else {
    parray_max_length.to_int()
  }
}

///|
pub fn[A] Parray::of_array(t : Array[A], def : A) -> Parray[A] {
  { kind: PArr(t, def), }
}

///|
fn[A] Parray::reroot(self : Parray[A]) -> Array[A] {
  // iterative rerooting: collect the chain, then reverse updates
  let chain : Array[Parray[A]] = []
  let mut t = self
  while true {
    match t.kind {
      PArr(_, _) => break
      Updated(_, _, p) => {
        chain.push(t)
        t = p
      }
    }
  }
  // t is the root holding the array
  let (a, def) = match t.kind {
    PArr(a, def) => (a, def)
    _ => abort("unreachable")
  }
  let mut root = t
  for k = chain.length() - 1; k >= 0; k = k - 1 {
    let node = chain[k]
    match node.kind {
      Updated(i, v, _) => {
        let v2 = a[i]
        a[i] = v
        node.kind = PArr(a, def)
        root.kind = Updated(i, v2, node)
        root = node
      }
      _ => abort("unreachable")
    }
  }
  a
}

///|
pub fn[A] Parray::length_int(self : Parray[A]) -> Int32 {
  self.reroot().length()
}

///|
pub fn[A] Parray::length(self : Parray[A]) -> Int64 {
  self.length_int().to_int64()
}

///|
pub fn[A] Parray::default(self : Parray[A]) -> A {
  let _ = self.reroot()
  match self.kind {
    PArr(_, def) => def
    _ => abort("unreachable")
  }
}

///|
pub fn[A] Parray::get(self : Parray[A], n : Int64) -> A {
  let a = self.reroot()
  if 0L <= n && n < a.length().to_int64() {
    a[n.to_int()]
  } else {
    self.default()
  }
}

///|
pub fn[A] Parray::set(self : Parray[A], n : Int64, e : A) -> Parray[A] {
  let a = self.reroot()
  if 0L <= n && n < a.length().to_int64() {
    let i = n.to_int()
    let v2 = a[i]
    a[i] = e
    let t = { kind: self.kind, }
    self.kind = Updated(i, v2, t)
    t
  } else {
    self
  }
}

///|
pub fn[A] Parray::make(n : Int64, def : A) -> Parray[A] {
  { kind: PArr(Array::make(trunc_size(n), def), def), }
}

///|
pub fn[A] Parray::init(
  n : Int64,
  f : (Int32) -> A raise?,
  def : A,
) -> Parray[A] raise? {
  { kind: PArr(Array::makei(trunc_size(n), f), def), }
}

///|
pub fn[A] Parray::copy(self : Parray[A]) -> Parray[A] {
  let a = self.reroot()
  { kind: PArr(a.copy(), self.default()), }
}

///|
pub fn[A, B] Parray::map(
  self : Parray[A],
  f : (A) -> B raise?,
) -> Parray[B] raise? {
  let a = self.reroot()
  let def = self.default()
  { kind: PArr(a.map(f), f(def)), }
}

///|
pub fn[A] Parray::to_array(self : Parray[A]) -> (Array[A], A) {
  let a = self.reroot()
  (a.copy(), self.default())
}

///|
pub fn[A, B] Parray::fold_left(
  self : Parray[A],
  f : (B, A) -> B raise?,
  init : B,
) -> B raise? {
  let a = self.reroot()
  let mut acc = init
  for x in a {
    acc = f(acc, x)
  }
  f(acc, self.default())
}
