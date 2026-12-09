// Port of clib/sList.ml: lists with compressed default (absent) elements.

///|
/// Invariant: no two consecutive [Default] nodes, and the integer is > 0.
#derive(Eq, Debug)
pub(all) enum SList[A] {
  Nil
  Cons(A, SList[A])
  Default(Int32, SList[A])
}

///|
pub fn[A] SList::empty() -> SList[A] {
  Nil
}

///|
pub fn[A] SList::cons(x : A, l : SList[A]) -> SList[A] {
  Cons(x, l)
}

///|
pub fn[A] SList::defaultn(n : Int32, l : SList[A]) -> SList[A] {
  if n == 0 {
    l
  } else {
    match l {
      Nil | Cons(_, _) => Default(n, l)
      Default(m, l) => Default(n + m, l)
    }
  }
}

///|
pub fn[A] SList::default(l : SList[A]) -> SList[A] {
  SList::defaultn(1, l)
}

///|
pub fn[A] SList::cons_opt(o : A?, l : SList[A]) -> SList[A] {
  match o {
    None => SList::default(l)
    Some(x) => Cons(x, l)
  }
}

///|
pub fn[A] SList::is_empty(self : SList[A]) -> Bool {
  self is Nil
}

///|
pub fn[A] SList::is_default(self : SList[A]) -> Bool {
  self is (Nil | Default(_, Nil))
}

///|
pub fn[A] SList::view(self : SList[A]) -> (A?, SList[A])? {
  match self {
    Nil => None
    Cons(x, l) => Some((Some(x), l))
    Default(1, l) => Some((None, l))
    Default(n, l) => Some((None, Default(n - 1, l)))
  }
}

///|
pub fn[A] SList::to_array(self : SList[A]) -> Array[A?] {
  let out = []
  let mut l = self
  while true {
    match l {
      Nil => break
      Cons(x, r) => {
        out.push(Some(x))
        l = r
      }
      Default(n, r) => {
        for _ in 0..<n {
          out.push(None)
        }
        l = r
      }
    }
  }
  out
}

///|
pub fn[A] SList::of_full_array(a : Array[A]) -> SList[A] {
  let mut l : SList[A] = Nil
  for i = a.length() - 1; i >= 0; i = i - 1 {
    l = Cons(a[i], l)
  }
  l
}

///|
pub fn[A] SList::length(self : SList[A]) -> Int32 {
  match self {
    Nil => 0
    Cons(_, l) => 1 + l.length()
    Default(k, l) => k + l.length()
  }
}

///|
pub fn[A] SList::equal(
  self : SList[A],
  other : SList[A],
  eq : (A, A) -> Bool raise?,
) -> Bool raise? {
  let a = self.to_array()
  let b = other.to_array()
  if a.length() != b.length() {
    return false
  }
  for i in 0..<a.length() {
    match (a[i], b[i]) {
      (None, None) => ()
      (Some(x), Some(y)) => if !eq(x, y) { return false }
      _ => return false
    }
  }
  true
}

///|
/// SList.Skip.iter
pub fn[A] SList::skip_iter(
  self : SList[A],
  f : (A) -> Unit raise?,
) -> Unit raise? {
  match self {
    Nil => ()
    Cons(x, l) => {
      f(x)
      l.skip_iter(f)
    }
    Default(_, l) => l.skip_iter(f)
  }
}

///|
/// SList.Skip.map
pub fn[A, B] SList::skip_map(
  self : SList[A],
  f : (A) -> B raise?,
) -> SList[B] raise? {
  match self {
    Nil => Nil
    Cons(x, l) => Cons(f(x), l.skip_map(f))
    Default(n, l) => Default(n, l.skip_map(f))
  }
}

///|
/// SList.Skip.fold
pub fn[A, B] SList::skip_fold(
  self : SList[A],
  init~ : B,
  f : (B, A) -> B raise?,
) -> B raise? {
  match self {
    Nil => init
    Cons(x, l) => l.skip_fold(init=f(init, x), f)
    Default(_, l) => l.skip_fold(init~, f)
  }
}

///|
pub fn[A] SList::skip_for_all(
  self : SList[A],
  f : (A) -> Bool raise?,
) -> Bool raise? {
  match self {
    Nil => true
    Cons(x, l) => f(x) && l.skip_for_all(f)
    Default(_, l) => l.skip_for_all(f)
  }
}

///|
pub fn[A] SList::skip_exists(
  self : SList[A],
  f : (A) -> Bool raise?,
) -> Bool raise? {
  match self {
    Nil => false
    Cons(x, l) => f(x) || l.skip_exists(f)
    Default(_, l) => l.skip_exists(f)
  }
}

///|
/// SList.Smart.map: preserves sharing when [f] returns physically equal values.
pub fn[A] SList::smart_map(
  self : SList[A],
  f : (A) -> A raise?,
) -> SList[A] raise? {
  match self {
    Nil => self
    Cons(x, r) => {
      let x2 = f(x)
      let r2 = r.smart_map(f)
      if physical_equal(x, x2) && physical_equal(r, r2) {
        self
      } else {
        Cons(x2, r2)
      }
    }
    Default(n, r) => {
      let r2 = r.smart_map(f)
      if physical_equal(r, r2) {
        self
      } else {
        Default(n, r2)
      }
    }
  }
}
