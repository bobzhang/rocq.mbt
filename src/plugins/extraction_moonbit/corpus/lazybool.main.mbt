fn show(l : @lib.List[Bool]) -> String {
  match l {
    @lib.List::Nil => "[]"
    @lib.List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(@lib.t_and)
  println(@lib.t_or)
  println(@lib.t_both(false))
  println(@lib.t_match(true))
  println(@lib.t_partial)
  println(show(@lib.t_map))
}
