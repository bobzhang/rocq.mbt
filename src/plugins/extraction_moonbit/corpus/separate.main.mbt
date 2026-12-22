fn show(l : @lib.Datatypes_list[BigInt]) -> String {
  match l {
    @lib.Datatypes_list::Nil => "[]"
    @lib.Datatypes_list::Cons(x, t) => x.to_string() + "::" + show(t)
  }
}

fn main {
  println(@lib.separate_t_sum)
  println(@lib.separate_t_len)
  println(@lib.separate_t_shd)
  println(@lib.separate_t_fold)
  println(show(@lib.separate_t_list))
  println(@lib.separate_t_names)
  println(@lib.separate__Sub_U_x)
  println(@lib.separate_t_capture)
  println(@lib.separate_t_hold)
}
