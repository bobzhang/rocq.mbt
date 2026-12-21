// Tests of the Zarith subset: the results are those of OCaml's Zarith
// (Z.div / Z.rem truncate, Z.ediv / Z.erem are Euclidean, Z.fdiv / Z.cdiv
// round down / up, Z.gcd and Z.lcm are nonnegative; Q is normalised, with
// the special values 1/0, -1/0 and 0/0).

///|
fn zt(i : Int32) -> @bigint.BigInt {
  @zarith.z_of_int(i)
}

///|
fn zs(a : @bigint.BigInt) -> String {
  @zarith.z_to_string(a)
}

///|
test "Z: divisions" {
  let cases = [(7, 2), (-7, 2), (7, -2), (-7, -2)]
  let out = []
  for c in cases {
    let (a, b) = c
    let (q, r) = @zarith.z_div_rem(zt(a), zt(b))
    let (eq, er) = @zarith.z_ediv_rem(zt(a), zt(b))
    out.push(
      "\{a}/\{b}: div \{zs(q)} rem \{zs(r)} ediv \{zs(eq)} erem \{zs(er)} fdiv \{zs(@zarith.z_fdiv(zt(a), zt(b)))} cdiv \{zs(@zarith.z_cdiv(zt(a), zt(b)))}",
    )
  }
  inspect(
    out.join("\n"),
    content=(
      #|7/2: div 3 rem 1 ediv 3 erem 1 fdiv 3 cdiv 4
      #|-7/2: div -3 rem -1 ediv -4 erem 1 fdiv -4 cdiv -3
      #|7/-2: div -3 rem 1 ediv -3 erem 1 fdiv -4 cdiv -3
      #|-7/-2: div 3 rem -1 ediv 4 erem 1 fdiv 3 cdiv 4
    ),
  )
}

///|
test "Z: gcd, lcm, pow, printing" {
  debug_inspect(
    [
      zs(@zarith.z_gcd(zt(-12), zt(18))),
      zs(@zarith.z_gcd(zt(0), zt(-5))),
      zs(@zarith.z_lcm(zt(-4), zt(6))),
      zs(@zarith.z_lcm(zt(0), zt(6))),
      zs(@zarith.z_pow(zt(-3), 3)),
      zs(@zarith.z_of_string("-000123")),
    ],
    content=(
      #|["6", "5", "12", "0", "-27", "-123"]
    ),
  )
  let r : Result[@bigint.BigInt, Error] = Ok(@zarith.z_pow(zt(2), -1)) catch {
    e => Err(e)
  }
  inspect(r is Err(_), content="true")
  let o : Result[Int32, Error] = Ok(@zarith.z_to_int(@zarith.z_pow(zt(2), 40))) catch {
    e => Err(e)
  }
  inspect(o is Err(_), content="true")
}

///|
test "Q: normalisation, special values, comparisons, printing" {
  let q = @zarith.Q::make(zt(6), zt(-4))
  let inf = @zarith.Q::inf()
  let undef = @zarith.Q::undef()
  debug_inspect(
    [
      q.to_string(),
      @zarith.Q::make(zt(3), zt(0)).to_string(),
      @zarith.Q::make(zt(-3), zt(0)).to_string(),
      @zarith.Q::make(zt(0), zt(0)).to_string(),
      @zarith.Q::add(q, @zarith.Q::of_int(2)).to_string(),
      @zarith.Q::div(@zarith.Q::of_int(1), @zarith.Q::of_int(0)).to_string(),
      @zarith.Q::add(inf, @zarith.Q::minus_inf()).to_string(),
      @zarith.Q::of_string("-10/4").to_string(),
    ],
    content=(
      #|["-3/2", "+inf", "-inf", "undef", "1/2", "+inf", "undef", "-5/2"]
    ),
  )
  debug_inspect(
    (
      @zarith.Q::equal(undef, undef),
      @zarith.Q::compare(undef, @zarith.Q::minus_inf()),
      @zarith.Q::lt(q, inf),
      q.to_float(),
    ),
    content=(
      #|(false, -1, true, -1.5)
    ),
  )
}
