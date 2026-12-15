fn show(l : @lib.List[BigInt]) -> String {
  match l {
    @lib.List::Nil => "[]"
    @lib.List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(@lib.t_size)
  println(@lib.t_sum)
  let ((a, b), c) = @lib.t_even
  println("\{a} \{b} \{c}")
  let (a, b) = @lib.t_local
  println("\{a} \{b}")
  println(show(@lib.t_count))
}
