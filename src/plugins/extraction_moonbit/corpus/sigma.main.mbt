fn show(l : @lib.List[BigInt]) -> String {
  match l {
    @lib.List::Nil => "[]"
    @lib.List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(@lib.t_pred)
  println(@lib.t_double)
  println(show(@lib.t_vals))
  println(@lib.t_proj)
}
