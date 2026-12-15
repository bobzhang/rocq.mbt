fn show(l : @lib.List[BigInt]) -> String {
  match l {
    @lib.List::Nil => "[]"
    @lib.List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(show(@lib.t_isort))
  println(show(@lib.t_msort))
  println(@lib.t_sum)
  println(show(@lib.t_rev))
  println(@lib.t_pow)
  println(@lib.t_len)
}
