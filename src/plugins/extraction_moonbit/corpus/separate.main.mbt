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
  // the helpers for code written by hand: every number of arguments
  let mut ok = true
  for n in 0..<12 {
    let l = Array::makei(n, i => @lib.RocqObj::I(i))
    guard @lib.rocq_fields(@lib.rocq_con(n + 1, l)) is Some((t, r)) else { abort("con") }
    guard @lib.rocq_fields(@lib.rocq_tup(l)) is Some((u, q)) else { abort("tup") }
    ok = ok &&
      t == n + 1 &&
      u == 0 &&
      r.map(@lib.rocq_of_obj_I) == Array::makei(n, i => i) &&
      q.map(@lib.rocq_of_obj_I) == Array::makei(n, i => i)
  }
  println(ok)
  // partial and over-application of functions of one to three parameters
  let f3 = @lib.RocqObj::Fun3(fn(x, y, z) { @lib.rocq_con(0, [x, y, z]) })
  let f2 = @lib.RocqObj::Fun2(fn(x, y) { Fun(fn(z) { @lib.rocq_con(0, [x, y, z]) }) })
  let f1 = @lib.RocqObj::Fun(fn(x) { Fun2(fn(y, z) { @lib.rocq_con(0, [x, y, z]) }) })
  let (a, b, c) = (@lib.RocqObj::I(1), @lib.RocqObj::I(2), @lib.RocqObj::I(3))
  let out = []
  for f in [f1, f2, f3] {
    for r in [
        @lib.rocq_app3(f, a, b, c),
        @lib.rocq_app(@lib.rocq_app2(f, a, b), c),
        @lib.rocq_app2(@lib.rocq_app(f, a), b, c),
        @lib.rocq_app(@lib.rocq_app(@lib.rocq_app(f, a), b), c),
      ] {
      guard @lib.rocq_fields(r) is Some((_, l)) else { abort("app") }
      out.push(l.map(@lib.rocq_of_obj_I).map(i => i.to_string()).join(""))
    }
  }
  println(out.join(" "))
}
