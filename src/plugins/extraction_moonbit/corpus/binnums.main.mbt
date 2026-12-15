fn main {
  println(@lib.t_fact)
  println(@lib.t_pow)
  let (((a, b), c), d) = @lib.t_div
  println("\{a} \{b} \{c} \{d}")
  let (((a, b), c), d) = @lib.t_div2
  println("\{a} \{b} \{c} \{d}")
  println(@lib.t_gcd)
  println(@lib.t_size)
  let ((a, b), c) = @lib.t_cmp
  println("\{a} \{b} \{c}")
}
