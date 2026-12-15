fn show(l : @lib.Datatypes_List[BigInt]) -> String {
  match l {
    @lib.Datatypes_List::Nil => "[]"
    @lib.Datatypes_List::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(@lib.separate_t_sum)
  println(@lib.separate_t_len)
  println(@lib.separate_t_shd)
  println(@lib.separate_t_fold)
  println(show(@lib.separate_t_list))
}
