fn main {
  let buf = StringBuilder()
  for x in @lib.t_show {
    buf.write_char(x.to_int().unsafe_to_char())
  }
  println(buf.to_string())
  let (((a, b), c), d) = @lib.ints
  println("\{a} \{b} \{c} \{d}")
  let (((a, b), c), d) = @lib.ints2
  println("\{a} \{b} \{c} \{d}")
}
