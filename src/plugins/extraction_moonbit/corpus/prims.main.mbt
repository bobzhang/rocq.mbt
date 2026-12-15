fn n(x : @lib.Nat) -> Int {
  match x {
    @lib.Nat::O => 0
    @lib.Nat::S(p) => 1 + n(p)
  }
}

fn main {
  println(@lib.t_add)
  println(@lib.t_mul)
  println(@lib.t_sub)
  let ((a, b), c) = @lib.t_div
  println("\{a} \{b} \{c}")
  let ((a, b), c) = @lib.t_shift
  println("\{a} \{b} \{c}")
  let ((a, b), c) = @lib.t_cmp
  println("\{a} \{b} \{c}")
  println(@lib.t_float)
  println(@lib.t_sqrt)
  let (a, b) = @lib.t_fcmp
  println("\{a} \{b}")
  let (((a, b), c), d) = @lib.t_arr
  println("\{n(a)} \{n(b)} \{n(c)} \{d}")
  let (a, b) = @lib.t_lit
  println("\{n(a)} \{n(b)}")
}
