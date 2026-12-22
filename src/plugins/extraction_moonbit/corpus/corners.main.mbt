///|
fn main {
  println(@lib.t_dead(true))
  println(@lib.t_repeat(()))
  println(@lib.t_alternate(()))
  println(@lib.t_poly(true).0)
  println(@lib.t_runtime)
  println(@lib.t_get)
  let (((a, b), c), d) = @lib.t_cases
  for x in [a, b, c, d] {
    println("\{x.0} \{x.1}")
  }
  println(@lib.t_id)
  println(@lib.t_param)
}
