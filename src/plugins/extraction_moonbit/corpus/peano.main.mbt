fn n(x : @lib.Nat) -> Int {
  match x {
    @lib.Nat::O => 0
    @lib.Nat::S(p) => 1 + n(p)
  }
}

fn p(x : @lib.Positive) -> Int {
  match x {
    @lib.Positive::XH => 1
    @lib.Positive::XO(q) => 2 * p(q)
    @lib.Positive::XI(q) => 2 * p(q) + 1
  }
}

fn z(x : @lib.Z) -> Int {
  match x {
    @lib.Z::Z0 => 0
    @lib.Z::Zpos(q) => p(q)
    @lib.Z::Zneg(q) => -p(q)
  }
}

fn main {
  println(n(@lib.t_fact))
  println(p(@lib.t_pos))
  println(z(@lib.t_z))
  println(
    match @lib.t_cmp() {
      @lib.Comparison::Eq0 => "Eq"
      @lib.Comparison::Lt => "Lt"
      @lib.Comparison::Gt => "Gt"
    },
  )
  println(
    match @lib.t_opt {
      @lib.Option0::Some(x) => n(x).to_string()
      @lib.Option0::None => "None"
    },
  )
}
