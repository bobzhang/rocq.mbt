fn show(l : @lib.Ints) -> Unit {
  let xs = []
  let mut l = l
  while l is I1(x, r) {
    xs.push(x.to_string())
    l = r
  }
  println(xs.join(" "))
}

fn main {
  show(@lib.t_signed)
  show(@lib.t_bits)
  show(@lib.t_fcmp)
  show(@lib.t_fl)
  show(@lib.t_ld)
  show(@lib.t_str)
}
