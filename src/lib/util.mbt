// Port of the parts of lib/util.ml that are not already provided by the
// MoonBit standard library.

///|
/// Namespace for the functions of the [Util] module.
pub enum Util {}

///|
pub fn[A, B, C] Util::on_fst(f : (A) -> C, p : (A, B)) -> (C, B) {
  (f(p.0), p.1)
}

///|
pub fn[A, B, C] Util::on_snd(f : (B) -> C, p : (A, B)) -> (A, C) {
  (p.0, f(p.1))
}

///|
pub fn[A, B] Util::map_pair(f : (A) -> B, p : (A, A)) -> (B, B) {
  (f(p.0), f(p.1))
}

///|
pub fn[Acc, A, B, C] Util::fold_fst(
  f : (Acc, A) -> (Acc, C),
  acc : Acc,
  p : (A, B),
) -> (Acc, (C, B)) {
  let (acc, a) = f(acc, p.0)
  (acc, (a, p.1))
}

///|
pub fn[Acc, A, B, C] Util::fold_snd(
  f : (Acc, B) -> (Acc, C),
  acc : Acc,
  p : (A, B),
) -> (Acc, (A, C)) {
  let (acc, b) = f(acc, p.1)
  (acc, (p.0, b))
}

///|
pub fn[A, B] Util::eq_pair(
  eq1 : (A, A) -> Bool,
  eq2 : (B, B) -> Bool,
  p1 : (A, B),
  p2 : (A, B),
) -> Bool {
  eq1(p1.0, p2.0) && eq2(p1.1, p2.1)
}

///|
pub fn[A, B, C, D] Util::on_pi1(f : (A) -> D, t : (A, B, C)) -> (D, B, C) {
  (f(t.0), t.1, t.2)
}

///|
pub fn[A, B, C, D] Util::on_pi2(f : (B) -> D, t : (A, B, C)) -> (A, D, C) {
  (t.0, f(t.1), t.2)
}

///|
pub fn[A, B, C, D] Util::on_pi3(f : (C) -> D, t : (A, B, C)) -> (A, B, D) {
  (t.0, t.1, f(t.2))
}

///|
pub fn[A, B, C] Util::pi1(t : (A, B, C)) -> A {
  t.0
}

///|
pub fn[A, B, C] Util::pi2(t : (A, B, C)) -> B {
  t.1
}

///|
pub fn[A, B, C] Util::pi3(t : (A, B, C)) -> C {
  t.2
}

///|
/// ASCII letter.
pub fn Util::is_letter(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}

///|
/// ASCII digit.
pub fn Util::is_digit(c : Char) -> Bool {
  c >= '0' && c <= '9'
}

///|
pub fn Util::is_ident_tail(c : Char) -> Bool {
  Util::is_letter(c) || Util::is_digit(c) || c == '\'' || c == '_'
}

///|
pub fn Util::is_blank(c : Char) -> Bool {
  c is (' ' | '\r' | '\t' | '\n')
}

///|
/// Replace every occurrence of "%s" in [s] by [t].
pub fn Util::subst_command_placeholder(s : String, t : String) -> String {
  let b = StringBuilder()
  let mut i = 0
  while i < s.length() {
    if s[i] == '%' && i + 1 < s.length() && s[i + 1] == 's' {
      b.write_string(t)
      i += 1
    } else {
      b.write_char(s[i].unsafe_to_char())
    }
    i += 1
  }
  b.to_string()
}

///|
/// Transpose a matrix given as an array of rows of equal length.
pub fn[A] Util::matrix_transpose(mat : Array[Array[A]]) -> Array[Array[A]] {
  if mat.is_empty() {
    return []
  }
  let ncols = mat[0].length()
  Array::makei(ncols, j => mat.map(row => row[j]))
}

///|
/// [iterate(f, n, x)] is [f(f(...f(x)))] ([n] times).
pub fn[A] Util::iterate(f : (A) -> A, n : Int32, x : A) -> A {
  let mut x = x
  for _ in 0..<n {
    x = f(x)
  }
  x
}

///|
/// [repeat(n, f, x)] calls [f(x)] [n] times.
pub fn[A] Util::repeat(n : Int32, f : (A) -> Unit, x : A) -> Unit {
  for _ in 0..<n {
    f(x)
  }
}

///|
pub fn[A] Util::app_opt(f : ((A) -> A)?, x : A) -> A {
  match f {
    Some(f) => f(x)
    None => x
  }
}

///|
/// Lexicographic combination of comparison results ([Util.Compare]).
pub fn Util::compare_chain(cmps : ArrayView[() -> Int32]) -> Int32 {
  for c in cmps {
    let r = c()
    if r != 0 {
      return r
    }
  }
  0
}
