// Tests of sos_types.mbt, sos_lib.mbt, sos.mbt and sos_part2.mbt. The
// expected values are derived from the OCaml code (sos_types.ml,
// sos_lib.ml, sos.ml); the values of OCaml's [Hashtbl.hash] and the
// iteration orders of [func]s were computed with an independent
// implementation of runtime/hash.c ([Hashtbl.hash 0 = 129913994],
// [Hashtbl.hash 1 = 883721435], [Hashtbl.hash "" = 0] are the well-known
// values).

///|
fn sos_test_q(n : Int32, d : Int32) -> @zarith.Q {
  @zarith.Q::make(@zarith.z_of_int(n), @zarith.z_of_int(d))
}

///|
fn[A : Show] sos_test_list(l : @list.List[A]) -> String {
  let b = StringBuilder()
  b.write_string("[")
  let mut first = true
  for x in l {
    if !first {
      b.write_string("; ")
    }
    first = false
    b.write_string(x.to_string())
  }
  b.write_string("]")
  b.to_string()
}

///|
/// [sos_test_list] for elements printed with [Debug] (lists, tuples).
fn[A : @debug.Debug] sos_test_dlist(l : @list.List[A]) -> String {
  sos_test_list(l.map(x => @debug.to_string(x)))
}

///|
fn sos_test_x() -> Term {
  Var("x")
}

///|
/// The certificate returned by [real_positivnullstellensatz_general], as
/// text: the multipliers of the equations, then each cone product as
/// [term_of_sos] prints it.
fn sos_test_cert(
  r : (
    @list.List[Poly],
    @list.List[(Positivstellensatz, @list.List[(@zarith.Q, Poly)])],
  ),
) -> String raise {
  let (cfs, cone) = r
  sos_test_list(lmap(string_of_poly, cfs)) +
  " | " +
  sos_test_list(lmap(term_of_sos, cone))
}

///|
test "sos_hash is OCaml's Hashtbl.hash" {
  assert_eq(sos_hash(0), 129913994)
  assert_eq(sos_hash(1), 883721435)
  assert_eq(sos_hash(2), 648017920)
  assert_eq(sos_hash(""), 0)
  assert_eq(sos_hash("x"), 780510073)
  assert_eq(sos_hash("x1"), 129126246)
  assert_eq(sos_hash("abcde"), 335633756)
  assert_eq(sos_hash((1, 2)), 1014741498)
  assert_eq(sos_hash((0, 0, 0)), 808584706)
  assert_eq(sos_hash((1, 1, 1)), 863891386)
  // monomials: [Empty] is the immediate 0, [x |=> 1] is
  // [Leaf (hash "x", [("x", 1)])]
  assert_eq(sos_hash(monomial_1()), 129913994)
  assert_eq(sos_hash(monomial_var("x")), 53066488)
  assert_eq(sos_hash(monomial_var("y")), 475084587)
  assert_eq(sos_hash((-1, -2, 2)), 991018644)
  assert_eq(sos_hash(fpf_single("x", 2)), 60212315)
  // x * y is [Branch (1, 4, Leaf x, Leaf y)]
  let xy = monomial_mul(monomial_var("x"), monomial_var("y"))
  guard xy is Branch(1, 4, Leaf(_), Leaf(_)) else { fail("x * y") }
  assert_eq(sos_hash(xy), 640559005)
  // at most 10 meaningful values
  assert_eq(sos_hash(int_range(1, 20)), 822221246)
}

///|
test "sos_lib list utilities" {
  inspect(sos_test_list(int_range(1, 5)), content="[1; 2; 3; 4; 5]")
  inspect(sos_test_list(int_range(3, 2)), content="[]")
  // end_itlist f [1; 2; 3] = f 1 (f 2 3)
  assert_eq(end_itlist((x, y) => x - y, @list.List([1, 2, 3])), 2)
  let r = Ok(end_itlist((x : Int32, y) => x - y, @list.List([]))) catch {
    e => Err(e)
  }
  guard r is Err(Failure(msg)) && msg == "end_itlist" else {
    fail("end_itlist")
  }
  inspect(
    sos_test_list(
      allpairs((x, y) => x * 10 + y, @list.List([1, 2]), @list.List([3, 4])),
    ),
    content="[13; 14; 23; 24]",
  )
  assert_eq(implode(@list.List(["ab", "c", ""])), "abc")
  inspect(sos_test_list(explode("a b")), content="[a;  ; b]")
  assert_eq(funpow(3, x => x * 2, 1), 8)
  assert_eq(funpow(0, x => x * 2, 1), 1)
  // tryfind skips the elements on which [f] raises Failure
  assert_eq(
    tryfind(
      x => if x < 3 { raise Failure("small") } else { x * 100 },
      @list.List([1, 2, 3, 4]),
    ),
    300,
  )
  let r : Result[Int32, Error] = Ok(
    tryfind(_x => raise Failure("no"), @list.List([1, 2])),
  ) catch {
    e => Err(e)
  }
  guard r is Err(Failure(msg)) && msg == "tryfind" else { fail("tryfind") }
  // other errors are not caught
  let r : Result[Int32, Error] = Ok(
    tryfind(_x => raise @clib.NotFound, @list.List([1, 2])),
  ) catch {
    e => Err(e)
  }
  guard r is Err(@clib.NotFound) else { fail("tryfind NotFound") }
  // union l1 l2 = fold_right insert l1 l2
  inspect(
    sos_test_list(union(@list.List([1, 2, 5]), @list.List([2, 3]))),
    content="[1; 5; 2; 3]",
  )
  inspect(
    sos_test_list(subtract(@list.List([1, 2, 3, 2]), @list.List([2]))),
    content="[1; 3]",
  )
  inspect(
    sos_test_list(sort((x, y) => x < y, @list.List([3, 1, 2, 5, 4]))),
    content="[1; 2; 3; 4; 5]",
  )
  inspect(
    sos_test_list(setify(@list.List([3, 1, 3, 2, 1]))),
    content="[1; 2; 3]",
  )
  // OCaml's string order (not MoonBit's length-first one)
  inspect(
    sos_test_list(setify(@list.List(["b", "a", "ab", "b"]))),
    content="[a; ab; b]",
  )
  // lists: [] < x :: l, lexicographic
  debug_inspect(
    sos_test_dlist(
      setify(
        @list.List([
          @list.List([2]),
          @list.List([1, 2]),
          @list.List([]),
          @list.List([1]),
        ]),
      ),
    ),
    content=(
      #|"[<List: []>; <List: [1]>; <List: [1, 2]>; <List: [2]>]"
    ),
  )
  assert_true(increasing((x : Int32) => -x, 2, 1))
}

///|
test "sos_lib func" {
  let mut t : Func[Int32, Int32] = undefined()
  assert_true(is_undefined(t))
  for i in 1..<=5 {
    t = fpf_update(i, i * 10, t)
  }
  // the iteration order is the one of the Patricia tree on the hashes
  // (hash 1 = 883721435, 2 = 648017920, 3 = 152507349, 4 = 127382775,
  // 5 = 378313623)
  inspect(
    sos_test_list(
      foldl((a, x, _) => @list.List::cons(x, a), @list.List([]), t).rev(),
    ),
    content="[2; 3; 1; 5; 4]",
  )
  inspect(
    sos_test_list(foldr((x, _, a) => @list.List::cons(x, a), t, @list.List([]))),
    content="[2; 3; 1; 5; 4]",
  )
  inspect(choose(t), content="(2, 20)")
  inspect(
    sos_test_list(graph(t)),
    content="[(1, 10); (2, 20); (3, 30); (4, 40); (5, 50)]",
  )
  inspect(sos_test_list(dom(t)), content="[1; 2; 3; 4; 5]")
  assert_eq(apply(t, 3), 30)
  assert_eq(tryapplyd(t, 7, -1), -1)
  let r = Ok(apply(t, 7)) catch { e => Err(e) }
  guard r is Err(Failure(msg)) && msg == "apply" else { fail("apply") }
  // redefinition
  t = fpf_update(3, 33, t)
  assert_eq(apply(t, 3), 33)
  let t2 = undefine(3, t)
  assert_eq(tryapplyd(t2, 3, 0), 0)
  inspect(sos_test_list(dom(t2)), content="[1; 2; 4; 5]")
  // undefining an unbound key gives the same function
  inspect(
    sos_test_list(graph(undefine(9, t2))),
    content="[(1, 10); (2, 20); (4, 40); (5, 50)]",
  )
  let t3 = mapf(x => x + 1, t2)
  debug_inspect(
    sos_test_dlist(graph(t3)),
    content=(
      #|"[(1, 11); (2, 21); (4, 41); (5, 51)]"
    ),
  )
  // combine adds pointwise and drops the zeros
  let u = combine(
    (x, y) => x + y,
    x => x == 0,
    t2,
    fpf_update(1, -10, fpf_single(6, 60)),
  )
  debug_inspect(
    sos_test_dlist(graph(u)),
    content=(
      #|"[(2, 20); (4, 40); (5, 50); (6, 60)]"
    ),
  )
  let r = Ok(choose((undefined() : Func[Int32, Int32]))) catch { e => Err(e) }
  guard r is Err(Failure(msg)) && msg == "choose: completely undefined function" else {
    fail("choose")
  }
  // a function is canonical: the same bindings inserted in another order
  let mut t4 : Func[Int32, Int32] = undefined()
  for i in [5, 2, 4, 1] {
    t4 = fpf_update(i, i * 10, t4)
  }
  assert_eq(SosKey::sos_compare(t4, t2), 0)
}

///|
test "sos_lib deepen_until" {
  let tries = []
  let r = deepen_until(
    5,
    n => {
      tries.push(n)
      if n < 2 {
        raise Failure("too small")
      } else {
        n * 10
      }
    },
    0,
  )
  assert_eq(r, 20)
  debug_inspect(tries, content="[0, 1, 2]")
  let r = Ok(deepen_until(0, n => n, 0)) catch { e => Err(e) }
  guard r is Err(TooDeep) else { fail("limit 0") }
  let tries = []
  let r : Result[Unit, Error] = Ok(
    deepen_until(
      3,
      n => {
        tries.push(n)
        raise Failure("never")
      },
      1,
    ),
  ) catch {
    e => Err(e)
  }
  guard r is Err(TooDeep) else { fail("TooDeep") }
  debug_inspect(tries, content="[1, 2, 3]")
  // without limit
  let r = deepen_until(
    -1,
    n => if n < 7 { raise Failure("too small") } else { n },
    0,
  )
  assert_eq(r, 7)
}

///|
test "sos_lib parsers" {
  assert_true(isspace(" ") && isspace("\t") && !isspace("a"))
  assert_true(isnum("7") && !isnum("a") && !isnum("."))
  let p = many(some((c : String) => isnum(c)))
  let (ds, rest) = p(explode("123ab"))
  inspect(sos_test_list(ds), content="[1; 2; 3]")
  inspect(sos_test_list(rest), content="[a; b]")
  let (xs, _) = possibly(a("a"))(explode("b"))
  inspect(sos_test_list(xs), content="[]")
  let r = Ok(atleast(2, a("x"))(explode("xy"))) catch { e => Err(e) }
  guard r is Err(_) else { fail("atleast") }
  let (l, rest) = listof(some((c : String) => isnum(c)), a(","), "digit")(
    explode("1,2,3;"),
  )
  inspect(sos_test_list(l), content="[1; 2; 3]")
  inspect(sos_test_list(rest), content="[;]")
  let r = Ok(
    listof(some((c : String) => isnum(c)), a(","), "digit")(explode("1,x")),
  ) catch {
    e => Err(e)
  }
  guard r is Err(Failure(msg)) && msg == "digit expected" else {
    fail("listof")
  }
  inspect(mkparser(decimal, "1.5e2"), content="150")
  inspect(mkparser(decimal, "-0.25"), content="-1/4")
  inspect(mkparser(decimal, "+3"), content="3")
  inspect(mkparser(decimal, "2.5E-1"), content="1/4")
  let r = Ok(mkparser(decimal, "1.5x")) catch { e => Err(e) }
  guard r is Err(Failure(msg)) && msg == "mkparser: unparsed input" else {
    fail("mkparser")
  }
  let v = parse_csdpoutput("1 2.5 -1.0e-1 \n1 1 1 1 2.0\n")
  assert_eq(dim(v), 3)
  debug_inspect(
    sos_test_dlist(graph(v.1)),
    content=(
      #|"[(1, 1); (2, 5/2); (3, -1/10)]"
    ),
  )
}

///|
test "sos_types printers" {
  let t = Add(
    (
      Mul((Const(sos_test_q(1, 2)), Var("x0"))),
      Opp(Pow((Sub((Var("y"), Zero)), 3))),
    ),
  )
  inspect(t, content="((1/2)*(vx0))+(- (((vy)-(0))^(3)))")
  let p = Sum(
    Product(Axiom_le(0), Rational_lt(sos_test_q(3, 2))),
    Sum(
      Eqmul(Var("x"), Axiom_eq(1)),
      Sum(
        Square(Const(@zarith.Q::of_int(-2))),
        Sum(Monoid(@list.List([1, 2])), Axiom_lt(2)),
      ),
    ),
  )
  inspect(
    p,
    content="Ale(0) * lt(3/2) + vx * Aeq(1) + (-2)^2 + monoid + Alt(2)",
  )
  inspect(Rational_eq(@zarith.Q::zero()), content="eq(0)")
  inspect(Rational_le(@zarith.Q::one()), content="le(1)")
}

///|
test "sos polynomials" {
  let x = sos_test_x()
  let y = Var("y")
  let one = Const(@zarith.Q::one())
  inspect(string_of_poly(poly_of_term(Zero)), content="<<0>>")
  inspect(string_of_poly(poly_const(sos_test_q(-3, 2))), content="<<-3/2>>")
  let p = poly_of_term(Pow((Add((x, one)), 2)))
  inspect(string_of_poly(p), content="<<x^2 + 2*x + 1>>")
  inspect(
    string_of_poly(poly_pow(poly_of_term(Add((x, one))), 3)),
    content="<<x^3 + 3*x^2 + 3*x + 1>>",
  )
  inspect(
    string_of_poly(poly_of_term(Pow((Sub((x, y)), 2)))),
    content="<<x^2 - 2*x*y + y^2>>",
  )
  inspect(string_of_poly(poly_of_term(Sub((one, x)))), content="<<-x + 1>>")
  inspect(
    string_of_poly(
      poly_mul(
        poly_of_term(Mul((Const(sos_test_q(1, 2)), y))),
        poly_of_term(Add((x, y))),
      ),
    ),
    content="<<1/2*x*y + 1/2*y^2>>",
  )
  inspect(string_of_poly(poly_neg(p)), content="<<-x^2 - 2*x - 1>>")
  // x - x = 0
  inspect(string_of_poly(poly_of_term(Sub((x, x)))), content="<<0>>")
  inspect(string_of_poly(poly_pow(p, 0)), content="<<1>>")
  assert_true(poly_isconst(poly_const(@zarith.Q::of_int(3))))
  assert_true(poly_isconst(poly_of_term(Zero)))
  assert_false(poly_isconst(p))
  inspect(term_of_poly(p), content="((vx)^(2))+(((2)*(vx))+(1))")
  inspect(term_of_poly(poly_of_term(Zero)), content="0")
  inspect(
    term_of_poly(poly_of_term(Pow((Sub((x, y)), 2)))),
    content="((vx)^(2))+(((-2)*((vx)*(vy)))+((vy)^(2)))",
  )
  inspect(
    term_of_sos(
      (
        Axiom_lt(0),
        @list.List([(sos_test_q(1, 2), p), (@zarith.Q::one(), poly_of_term(y))]),
      ),
    ),
    content="Alt(0) * lt(1/2) * (((vx)^(2))+(((2)*(vx))+(1)))^2 + lt(1) * (vy)^2",
  )
  inspect(term_of_sos((Axiom_lt(0), @list.List([]))), content="Alt(0)")
  assert_eq(degree("x", p), 2)
  assert_eq(multidegree(poly_of_term(Pow((Sub((x, y)), 2)))), 2)
  inspect(
    sos_test_list(poly_variables(poly_of_term(Add((y, x))))),
    content="[x; y]",
  )
}

///|
test "sos decimalize and sdpa_of_problem" {
  assert_eq(decimalize(20, @zarith.Q::zero()), "0.0")
  assert_eq(decimalize(20, sos_test_q(1, 2)), "0.50000000000000000000")
  assert_eq(decimalize(20, @zarith.Q::one()), "0.10000000000000000000e1")
  assert_eq(decimalize(20, @zarith.Q::of_int(-2)), "-0.20000000000000000000e1")
  assert_eq(decimalize(20, sos_test_q(1, 3)), "0.33333333333333333333")
  assert_eq(decimalize(20, sos_test_q(2, 3)), "0.66666666666666666667")
  assert_eq(decimalize(20, sos_test_q(1, 20)), "0.50000000000000000000e-1")
  assert_eq(decimalize(5, @zarith.Q::of_int(1234567)), "0.12346e7")
  let obj = vector_of_list(@list.List([@zarith.Q::one(), sos_test_q(-1, 2)]))
  let m0 : Matrix = (
    (2, 2),
    fpf_update(
      (1, 1),
      @zarith.Q::one(),
      fpf_update(
        (1, 2),
        @zarith.Q::of_int(2),
        fpf_single((2, 1), @zarith.Q::of_int(2)),
      ),
    ),
  )
  let m1 : Matrix = ((2, 2), fpf_single((2, 2), sos_test_q(1, 2)))
  inspect(
    sdpa_of_problem("c", obj, @list.List([m0, m1])),
    content=(
      #|"c"
      #|1
      #|1
      #|2
      #|0.10000000000000000000e1 -0.50000000000000000000
      #|0 1 1 1 0.10000000000000000000e1
      #|0 1 1 2 0.20000000000000000000e1
      #|1 1 2 2 0.50000000000000000000
      #|
    ),
  )
  let bm0 = fpf_update(
    (1, 1, 1),
    @zarith.Q::one(),
    fpf_single((2, 2, 1), @zarith.Q::of_int(3)),
  )
  let bm1 = fpf_update(
    (1, 1, 2),
    sos_test_q(1, 4),
    fpf_single((2, 1, 1), @zarith.Q::of_int(-1)),
  )
  inspect(
    sdpa_of_blockproblem(
      "",
      2,
      @list.List([2, 1]),
      vector_of_list(@list.List([@zarith.Q::one()])),
      @list.List([bm0, bm1]),
    ),
    content=(
      #|""
      #|1
      #|2
      #|2 1
      #|0.10000000000000000000e1
      #|0 1 1 1 0.10000000000000000000e1
      #|1 1 1 2 0.25000000000000000000
      #|1 2 1 1 -0.10000000000000000000e1
      #|
    ),
  )
}

///|
test "sos diag and deration" {
  // [[2; 2]; [2; 3]] = 2 * (x + y)^2 + 1 * y^2
  let m : Matrix = (
    (2, 2),
    fpf_update(
      (1, 1),
      @zarith.Q::of_int(2),
      fpf_update(
        (1, 2),
        @zarith.Q::of_int(2),
        fpf_update(
          (2, 1),
          @zarith.Q::of_int(2),
          fpf_single((2, 2), @zarith.Q::of_int(3)),
        ),
      ),
    ),
  )
  let d = diag(m)
  debug_inspect(
    sos_test_dlist(lmap((cv : (@zarith.Q, Vector)) => (cv.0, graph(cv.1.1)), d)),
    content=(
      #|"[(2, <List: [(1, 1), (2, 1)]>); (1, <List: [(2, 1)]>)]"
    ),
  )
  let neg : Matrix = ((1, 1), fpf_single((1, 1), @zarith.Q::of_int(-1)))
  let r = Ok(diag(neg)) catch { e => Err(e) }
  guard r is Err(Failure(msg)) && msg == "diagonalize: not PSD" else {
    fail("diag")
  }
  let r = Ok(diag(((1, 2), undefined()))) catch { e => Err(e) }
  guard r is Err(Failure(msg)) && msg == "diagonalize: non-square matrix" else {
    fail("diag non-square")
  }
  // [(1/2, [2/3; 4/3])]: a = lcm(3, 3) / gcd(2, 4) = 3/2
  let v : Vector = (
    2,
    fpf_update(1, sos_test_q(2, 3), fpf_single(2, sos_test_q(4, 3))),
  )
  let (rat, d2) = deration(@list.List([(sos_test_q(1, 2), v)]))
  inspect(rat, content="2/9")
  debug_inspect(
    sos_test_dlist(
      lmap((cv : (@zarith.Q, Vector)) => (cv.0, graph(cv.1.1)), d2),
    ),
    content=(
      #|"[(1, <List: [(1, 1), (2, 2)]>)]"
    ),
  )
}

///|
test "sos real_positivnullstellensatz_general without CSDP" {
  // no free parameter: CSDP is not called
  let r = real_positivnullstellensatz_general(
    false,
    0,
    @list.List([]),
    @list.List([]),
    poly_const(@zarith.Q::of_int(2)),
  )
  inspect(sos_test_cert(r), content="[] | [lt(1) * lt(2) * (1)^2]")
  let r = Ok(
    real_positivnullstellensatz_general(
      false,
      0,
      @list.List([]),
      @list.List([]),
      poly_const(@zarith.Q::minus_one()),
    ),
  ) catch {
    e => Err(e)
  }
  guard r is Err(Failure(msg)) && msg == "diagonalize: not PSD" else {
    fail("not PSD")
  }
  // x = 0 |- x with d = 1: the multiplier of the equation is 1
  let x = poly_of_term(sos_test_x())
  let r = real_positivnullstellensatz_general(
    false,
    1,
    @list.List([x]),
    @list.List([]),
    x,
  )
  inspect(sos_test_cert(r), content="[<<1>>] | []")
  // the equation with only a constant term cannot be eliminated
  let r = Ok(
    real_positivnullstellensatz_general(
      false,
      0,
      @list.List([]),
      @list.List([]),
      poly_pow(x, 4),
    ),
  ) catch {
    e => Err(e)
  }
  guard r is Err(Failure(msg)) && msg == "choose_variable" else {
    fail("choose_variable")
  }
}

///|
test "sos without CSDP" {
  let saved = get_sos_file_system()
  defer set_sos_file_system(saved)
  set_sos_sys_command(_ => 127)
  let x = poly_of_term(sos_test_x())
  let pol = poly_add(poly_pow(x, 4), poly_const(@zarith.Q::one()))
  // default file system: Filename.temp_file fails
  set_sos_file_system(sos_no_file_system())
  let r = Ok(
    real_positivnullstellensatz_general(
      false,
      4,
      @list.List([]),
      @list.List([]),
      pol,
    ),
  ) catch {
    e => Err(e)
  }
  guard r is Err(SosSysError(msg)) &&
    msg == "/tmp/sos000000.dat-s: No such file or directory" else {
    fail("default file system")
  }
  let r = Ok(sumofsquares(pol)) catch { e => Err(e) }
  guard r is Err(SosSysError(_)) else {
    fail("sumofsquares, default file system")
  }
  // a file system but no csdp: the shell returns 127, the output file does
  // not exist
  let fs = sos_memory_file_system()
  set_sos_file_system(fs)
  let cmds = []
  set_sos_sys_command(cmd => {
    cmds.push(cmd)
    127
  })
  let r = Ok(
    real_positivnullstellensatz_general(
      false,
      4,
      @list.List([]),
      @list.List([]),
      pol,
    ),
  ) catch {
    e => Err(e)
  }
  guard r is Err(Failure(msg)) &&
    msg == "strings_of_file: can't open /tmp/sos000001.out" else {
    fail("no csdp")
  }
  debug_inspect(
    cmds,
    content=(
      #|["cd /tmp; csdp /tmp/sos000001.dat-s /tmp/sos000001.out> /dev/null"]
    ),
  )
  inspect((fs.read_file)("/tmp/param.csdp") == csdp_params, content="true")
  // the problem is still there (upstream removes the files after parsing
  // the output)
  inspect(
    (fs.read_file)("/tmp/sos000001.dat-s").has_prefix("\"\"\n1\n1\n3\n"),
    content="true",
  )
  // sumofsquares calls CSDP first through the Newton polytope (a linear
  // program)
  let r = Ok(sumofsquares(pol)) catch { e => Err(e) }
  guard r is Err(Failure(msg)) &&
    msg == "strings_of_file: can't open /tmp/sos000002.out" else {
    fail("sumofsquares, no csdp")
  }
  // csdpcert's real_nonlinear_prover: the Failure is caught by tryfind and
  // deepen_until, which ends with TooDeep (the certificate [S None])
  let r = Ok(
    deepen_until(
      4,
      d => {
        tryfind(
          _ => {
            real_positivnullstellensatz_general(
              false,
              d,
              @list.List([]),
              @list.List([]),
              pol,
            )
          },
          @list.List([()]),
        )
      },
      0,
    ),
  ) catch {
    e => Err(e)
  }
  guard r is Err(TooDeep) else { fail("TooDeep") }
  // with the default file system, the Sys_error escapes
  set_sos_file_system(sos_no_file_system())
  let r = Ok(
    deepen_until(
      4,
      d => {
        tryfind(
          _ => {
            real_positivnullstellensatz_general(
              false,
              d,
              @list.List([]),
              @list.List([]),
              pol,
            )
          },
          @list.List([()]),
        )
      },
      0,
    ),
  ) catch {
    e => Err(e)
  }
  guard r is Err(SosSysError(_)) else { fail("Sys_error") }
  set_sos_sys_command(_ => 127)
}

///|
test "sos with a simulated CSDP" {
  let saved = get_sos_file_system()
  defer set_sos_file_system(saved)
  let fs = sos_memory_file_system()
  set_sos_file_system(fs)
  // x^4 + 1 with d = 4: monomials [1; x; x^2], one free parameter of the
  // Gram matrix; the solver answers 0, i.e. diag(1, 0, 1)
  set_sos_sys_command(cmd => {
    let out = cmd.split(" ").to_array()[4].to_owned()
    let out = out.clamped_view(start=0, end=out.length() - 1).to_owned() // "...out>"
    (fs.write_file)(out, "0.0 \n1 1 1 1 1.0\n") catch {
      _ => ()
    }
    0
  })
  let x = poly_of_term(sos_test_x())
  let pol = poly_add(poly_pow(x, 4), poly_const(@zarith.Q::one()))
  let r = real_positivnullstellensatz_general(
    false,
    4,
    @list.List([]),
    @list.List([]),
    pol,
  )
  inspect(
    sos_test_cert(r),
    content="[] | [lt(1) * lt(1) * (1)^2 + lt(1) * ((vx)^(2))^2]",
  )
  // the input and output files were removed
  let r = Ok((fs.read_file)("/tmp/sos000001.dat-s")) catch { e => Err(e) }
  guard r is Err(SosSysError(_)) else { fail("removed") }
  let r = Ok((fs.read_file)("/tmp/sos000001.out")) catch { e => Err(e) }
  guard r is Err(SosSysError(_)) else { fail("removed") }
  set_sos_sys_command(_ => 127)
}

///|
/// Review fixes: [( -- )] from the [Int] min value, the evaluation order
/// of [increasing], [Q.pow2]/[Q.pow10] on the [Int] min value and
/// [Mutils.finally].
test "sos_lib int_range, increasing, NumQ.pow2, finally_" {
  // [min_int -- min_int] counts upward in OCaml: no wrap-around
  inspect(
    sos_test_list(int_range(-2147483648, -2147483648)),
    content="[-2147483648]",
  )
  inspect(
    sos_test_list(int_range(-2147483648, -2147483646)),
    content="[-2147483648; -2147483647; -2147483646]",
  )
  // [f x <? f y]: [f y] is evaluated first
  let seen = []
  assert_true(
    increasing(
      (x : Int32) => {
        seen.push(x)
        x
      },
      1,
      2,
    ),
  )
  assert_eq(seen, [2, 1])
  let r : Result[Bool, Error] = Ok(
    increasing(fn(x : Int32) -> Int32 raise { raise Failure("f \{x}") }, 1, 2),
  ) catch {
    e => Err(e)
  }
  guard r is Err(Failure(msg)) && msg == "f 2" else { fail("increasing") }
  // [abs min_int] is negative: [Z.pow] raises [Invalid_argument]
  inspect(NumQ::pow2(-3), content="1/8")
  let r : Result[@zarith.Q, Error] = Ok(NumQ::pow2(-2147483648)) catch {
    e => Err(e)
  }
  guard r is Err(@clib.InvalidArgument(msg)) &&
    msg == "Z.pow: exponent must be nonnegative" else {
    fail("pow2")
  }
  let r : Result[@zarith.Q, Error] = Ok(NumQ::pow10(-2147483648)) catch {
    e => Err(e)
  }
  guard r is Err(@clib.InvalidArgument(_)) else { fail("pow10") }
  // [finally f rst]: [rst] runs once on success, once on failure, and
  // twice when [f] succeeds and the first [rst ()] raises (that error is
  // re-raised)
  let calls = []
  assert_eq(finally_(() => 1, () => calls.push("rst")), 1)
  assert_eq(calls, ["rst"])
  calls.clear()
  let r : Result[Int32, Error] = Ok(
    finally_(() => raise Failure("f"), () => calls.push("rst")),
  ) catch {
    e => Err(e)
  }
  guard r is Err(Failure("f")) else { fail("finally_ f") }
  assert_eq(calls, ["rst"])
  calls.clear()
  let r : Result[Int32, Error] = Ok(
    finally_(() => 1, () => {
      calls.push("rst")
      raise Failure("rst \{calls.length()}")
    }),
  ) catch {
    e => Err(e)
  }
  guard r is Err(Failure(msg)) && msg == "rst 1" else { fail("finally_ rst") }
  assert_eq(calls, ["rst", "rst"])
}
