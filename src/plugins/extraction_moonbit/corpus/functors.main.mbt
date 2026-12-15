fn show(l : @lib.List[BigInt]) -> String {
  match l {
    @lib.List::Nil => "[]"
    @lib.List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(show(@lib.t_sort))
  let (a, b) = @lib.t_both
  println(show(a) + " " + show(b))
  println(@lib.t_nested)
  println(@lib.t_lens)
  println(@lib.t_lat)
  println(@lib.t_w)
}
