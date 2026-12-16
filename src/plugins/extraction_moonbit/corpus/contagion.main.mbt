fn show(l : @lib.List[BigInt]) -> String {
  match l {
    @lib.List::Nil => "[]"
    @lib.List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(show(@lib.t_grow))
  println(@lib.t_len)
  let (a, b) = @lib.t_empty
  println("\{a} \{b}")
}
