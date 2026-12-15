fn s(b : Bytes) -> String {
  let buf = StringBuilder()
  for x in b {
    buf.write_char(x.to_int().unsafe_to_char())
  }
  buf.to_string()
}

fn main {
  println(s(@lib.t_cat))
  println(@lib.t_len)
  println(s(@lib.t_sub))
  println(@lib.t_get)
  let ((a, b), c) = @lib.t_cmp
  println("\{a} \{b} \{c}")
  println(s(@lib.t_make))
  println(s(@lib.t_esc))
}
