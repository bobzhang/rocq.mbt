fn main {
  let (a, b) = @lib.t_dep
  println("\{a} \{b}")
  println(@lib.t_sum)
}
