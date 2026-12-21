fn show(l : @lib.List[BigInt]) -> String {
  match l {
    @lib.List::Nil => ""
    @lib.List::Cons(x, @lib.List::Nil) => x.to_string()
    @lib.List::Cons(x, t) => x.to_string() + " " + show(t)
  }
}

fn concat(l : @lib.List[@lib.List[BigInt]]) -> @lib.List[BigInt] {
  match l {
    @lib.List::Nil => @lib.List::Nil
    @lib.List::Cons(x, t) => {
      let r = concat(t)
      fn app(a : @lib.List[BigInt]) -> @lib.List[BigInt] {
        match a {
          @lib.List::Nil => r
          @lib.List::Cons(y, u) => @lib.List::Cons(y, app(u))
        }
      }
      app(x)
    }
  }
}

// g numbers its calls (from 1 in each test)
let cnt : Ref[BigInt] = Ref(0N)

fn g(_u : Unit) -> BigInt {
  cnt.val = cnt.val + 1N
  cnt.val
}

fn run(name : String, f : ((Unit) -> BigInt) -> @lib.List[BigInt]) -> Unit {
  cnt.val = 0N
  println(name + ": " + show(f(g)))
}

fn main {
  run("pair", @lib.t_pair)
  run("cons", @lib.t_cons)
  run("app", @lib.t_app)
  run("map", @lib.t_map)
  run("rec", @lib.t_rec)
  run("unknown", g => @lib.t_unknown(g, fn(a) {
    fn(b) { @lib.List::Cons(a, @lib.List::Cons(b, @lib.List::Nil)) }
  }))
  run("over", @lib.t_over)
  run("partial", g => concat(@lib.t_partial(g)))
  run("nested", @lib.t_nested)
  run("one", @lib.t_one)
  run("match", @lib.t_match)
}
