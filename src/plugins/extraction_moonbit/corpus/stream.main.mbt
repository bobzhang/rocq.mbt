fn show(l : @lib.List[BigInt]) -> String {
  match l {
    @lib.List::Nil => "[]"
    @lib.List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(show(@lib.t_from))
  println(show(@lib.t_fib))
  println(@lib.t_fib150)
  println(show(@lib.t_ones))
}
