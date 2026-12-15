fn show(l : @lib.List[BigInt]) -> String {
  match l {
    @lib.List::Nil => "[]"
    @lib.List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(@lib.t_add)
  println(@lib.t_mul)
  println(@lib.t_and)
  println(@lib.t_pt)
  println(show(@lib.t_shows))
  println(@lib.t_point)
}
