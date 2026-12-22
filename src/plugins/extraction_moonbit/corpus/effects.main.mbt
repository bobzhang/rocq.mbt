fn main {
  println(@lib.t_box is Some(true))
  println(@lib.t_erased(()))
  let (a, b) = @lib.t_absurd(())
  println("\{a} \{b}")
  let (a, b) = @lib.t_flip
  println("\{a} \{b}")
  let (a, b) = @lib.t_order(())
  println("\{a} \{b}")
  let (a, b) = @lib.t_types
  println("\{a} \{b}")
}
