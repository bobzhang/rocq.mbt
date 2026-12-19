// Port of plugins/micromega/sos.ml (+ sos.mli): the nonlinear universal
// reals procedure using SOS decomposition of HOL Light (John Harrison),
// which calls the external SDP solver CSDP. Split into sos.mbt (numbers,
// vectors, matrices, polynomials, SDPA output, CSDP runs, linear programs,
// Newton polytopes, diagonalisation) and sos_part2.mbt (the
// Positivstellensatz search, the conversion back to terms and the sums of
// squares).
//
// Deviations:
// - [poly] is a public type alias ([Func[Monomial, @zarith.Q]], upstream:
//   abstract); [vector], [matrix], [monomial] are private aliases.
// - Operators get names: [( |--> )] is [fpf_update_nz]. Upstream defines
//   [sdpa_of_vector], [sdpa_of_matrix], [sdpa_of_problem] twice
//   (identically), [run_csdp] three times and [csdp] twice: the block
//   versions are [run_csdp_block] / [csdp_block], the two identical
//   non-block [run_csdp] are one function.
// - [Sys.command] (running CSDP) goes through the settable hook
//   [set_sos_sys_command]; the default returns 127, the status of the shell
//   when the command is not found. The files go through the file system of
//   sos_lib.mbt ([set_sos_file_system]). With the default (no files),
//   [Filename.temp_file] raises [SosSysError]; with a file system but no
//   CSDP, reading CSDP's output file raises [Failure("strings_of_file: can't
//   open /tmp/sosXXXXXX.out")], as upstream when [csdp] is not installed.
// - [int_of_float] on an infinite or NaN double (the [log] of a zero
//   maximal element in [scale_then]) is 0, as OCaml's native
//   [int_of_float] (the tagged conversion of the "integer indefinite"
//   value) on amd64 and arm64.
// - The unused upstream definitions [_sdpa_default_parameters],
//   [sdpa_alt_parameters], [_sdpa_params] and [_parse_sdpaoutput] (SDPA,
//   not CSDP), and [word] and [token] (only used by
//   [_parse_sdpaoutput]) are omitted.
// - [Format.print_string]/[print_newline] (debug output, when the private
//   flag [debugging] is set) are [println].

///|
/// [debugging]
let debugging : Ref[Bool] = Ref(false)

///|
/// [Sanity]
priv suberror Sanity

///|
fn sos_q0() -> @zarith.Q {
  @zarith.Q::zero()
}

///|
fn sos_q1() -> @zarith.Q {
  @zarith.Q::one()
}

///|
/// [( =/ )]
fn sos_qeq(x : @zarith.Q, y : @zarith.Q) -> Bool {
  @zarith.Q::equal(x, y)
}

///|
/// [( </ )]
fn sos_qlt(x : @zarith.Q, y : @zarith.Q) -> Bool {
  @zarith.Q::lt(x, y)
}

///|
/// [int_of_float] (see the header)
fn sos_int_of_float(x : Double) -> Int32 {
  if x.is_nan() || x.is_inf() {
    0
  } else {
    x.to_int()
  }
}

// ---------------------------------------------------------------------------
// Turn a rational into a decimal string with d sig digits.
// ---------------------------------------------------------------------------

///|
/// [normalize] of [decimalize]
fn decimalize_normalize(y : @zarith.Q) -> Int32 {
  if sos_qlt(y.abs(), sos_q1() / NumQ::ten()) {
    decimalize_normalize(NumQ::ten() * y) - 1
  } else if @zarith.Q::geq(y.abs(), sos_q1()) {
    decimalize_normalize(y / NumQ::ten()) + 1
  } else {
    0
  }
}

///|
/// [decimalize]: [x] as a decimal string with [d] significant digits
fn decimalize(d : Int32, x : @zarith.Q) -> String raise {
  if sos_qeq(x, sos_q0()) {
    "0.0"
  } else {
    let y = x.abs()
    let e = decimalize_normalize(y)
    let z = NumQ::pow10(-e) * y + sos_q1()
    let k = NumQ::round(NumQ::pow10(d) * z)
    (if sos_qlt(x, sos_q0()) { "-0." } else { "0." }) +
    implode(ltl(explode(k.to_string()))) +
    (if e == 0 { "" } else { "e" + e.to_string() })
  }
}

// ---------------------------------------------------------------------------
// Iterations over numbers, and lists indexed by numbers.
// ---------------------------------------------------------------------------

///|
/// [itern]
fn[A, B] itern(
  k : Int32,
  l : @list.List[A],
  f : (A, Int32, B) -> B raise?,
  a : B,
) -> B raise? {
  let mut k = k
  let mut l = l
  let mut a = a
  while l is More(h, tail=t) {
    a = f(h, k, a)
    k += 1
    l = t
  }
  a
}

///|
/// [iter]
fn[A] iter(mn : (Int32, Int32), f : (Int32, A) -> A raise?, a : A) -> A raise? {
  let (m, n) = mn
  let mut m = m
  let mut a = a
  while !(n < m) {
    a = f(m, a)
    m += 1
  }
  a
}

// ---------------------------------------------------------------------------
// The main types.
// ---------------------------------------------------------------------------

///|
/// [vector]
type Vector = (Int32, Func[Int32, @zarith.Q])

///|
/// [matrix]
type Matrix = ((Int32, Int32), Func[(Int32, Int32), @zarith.Q])

///|
/// [monomial]
type Monomial = Func[Vname, Int32]

///|
/// [Sos.poly]
pub type Poly = Func[Func[Vname, Int32], @zarith.Q]

// ---------------------------------------------------------------------------
// Assignment avoiding zeros.
// ---------------------------------------------------------------------------

///|
/// [( |--> )]: [(x |-> y) a] unless [y] is zero
fn[A : SosKey] fpf_update_nz(
  x : A,
  y : @zarith.Q,
  a : Func[A, @zarith.Q],
) -> Func[A, @zarith.Q] {
  if sos_qeq(y, sos_q0()) {
    a
  } else {
    fpf_update(x, y, a)
  }
}

// ---------------------------------------------------------------------------
// This can be generic.
// ---------------------------------------------------------------------------

///|
/// [element]
fn[D, K : SosKey] element(dv : (D, Func[K, @zarith.Q]), i : K) -> @zarith.Q {
  tryapplyd(dv.1, i, sos_q0())
}

///|
/// [mapa]
fn[D, K : SosKey] mapa(
  f : (@zarith.Q) -> @zarith.Q raise?,
  dv : (D, Func[K, @zarith.Q]),
) -> (D, Func[K, @zarith.Q]) raise? {
  let (d, v) = dv
  (d, foldl((a, i, c) => fpf_update_nz(i, f(c), a), undefined(), v))
}

///|
/// [is_zero]
fn[D, K] is_zero(dv : (D, Func[K, @zarith.Q])) -> Bool {
  dv.1 is Empty
}

// ---------------------------------------------------------------------------
// Vectors. Conventionally indexed 1..n.
// ---------------------------------------------------------------------------

///|
/// [vector_0]
fn vector_0(n : Int32) -> Vector {
  (n, undefined())
}

///|
/// [dim]
fn dim(v : Vector) -> Int32 {
  v.0
}

///|
/// [vector_const]
fn vector_const(c : @zarith.Q, n : Int32) -> Vector {
  if sos_qeq(c, sos_q0()) {
    vector_0(n)
  } else {
    (
      n,
      lfold_right((k, a) => fpf_update(k, c, a), int_range(1, n), undefined()),
    )
  }
}

///|
/// [vector_cmul]
fn vector_cmul(c : @zarith.Q, v : Vector) -> Vector {
  let n = dim(v)
  if sos_qeq(c, sos_q0()) {
    vector_0(n)
  } else {
    (n, mapf(x => c * x, v.1))
  }
}

///|
/// [vector_of_list]
fn vector_of_list(l : @list.List[@zarith.Q]) -> Vector raise {
  let n = llength(l)
  (
    n,
    lfold_right2(
      (k, c, a) => fpf_update(k, c, a),
      int_range(1, n),
      l,
      undefined(),
    ),
  )
}

// ---------------------------------------------------------------------------
// Matrices; again rows and columns indexed from 1.
// ---------------------------------------------------------------------------

///|
/// [matrix_0]
fn matrix_0(mn : (Int32, Int32)) -> Matrix {
  (mn, undefined())
}

///|
/// [dimensions]
fn dimensions(m : Matrix) -> (Int32, Int32) {
  m.0
}

///|
/// [matrix_cmul]
fn matrix_cmul(c : @zarith.Q, m : Matrix) -> Matrix {
  let (i, j) = dimensions(m)
  if sos_qeq(c, sos_q0()) {
    matrix_0((i, j))
  } else {
    ((i, j), mapf(x => c * x, m.1))
  }
}

///|
/// [matrix_neg]
fn matrix_neg(m : Matrix) -> Matrix {
  (dimensions(m), mapf(x => -x, m.1))
}

///|
/// [matrix_add]
fn matrix_add(m1 : Matrix, m2 : Matrix) -> Matrix raise {
  let d1 = dimensions(m1)
  let d2 = dimensions(m2)
  if d1 != d2 {
    raise Failure("matrix_add: incompatible dimensions")
  } else {
    (d1, combine((x, y) => x + y, x => sos_qeq(x, sos_q0()), m1.1, m2.1))
  }
}

///|
/// [row]
fn row(k : Int32, m : Matrix) -> Vector {
  let (_, j) = dimensions(m)
  (
    j,
    foldl(
      (a, ij : (Int32, Int32), c) => {
        if ij.0 == k {
          fpf_update(ij.1, c, a)
        } else {
          a
        }
      },
      undefined(),
      m.1,
    ),
  )
}

///|
/// [column]
fn column(k : Int32, m : Matrix) -> Vector {
  let (i, _) = dimensions(m)
  (
    i,
    foldl(
      (a, ij : (Int32, Int32), c) => {
        if ij.1 == k {
          fpf_update(ij.0, c, a)
        } else {
          a
        }
      },
      undefined(),
      m.1,
    ),
  )
}

///|
/// [diagonal]
fn diagonal(v : Vector) -> Matrix {
  let n = dim(v)
  ((n, n), foldl((a, i, c) => fpf_update((i, i), c, a), undefined(), v.1))
}

// ---------------------------------------------------------------------------
// Monomials.
// ---------------------------------------------------------------------------

///|
/// [monomial_1]
fn monomial_1() -> Monomial {
  undefined()
}

///|
/// [monomial_var]
fn monomial_var(x : Vname) -> Monomial {
  fpf_single(x, 1)
}

///|
/// [monomial_mul]
fn monomial_mul(m1 : Monomial, m2 : Monomial) -> Monomial {
  combine((x, y) => x + y, _ => false, m1, m2)
}

///|
/// [monomial_degree]
fn monomial_degree(x : Vname, m : Monomial) -> Int32 {
  tryapplyd(m, x, 0)
}

///|
/// [monomial_multidegree]
fn monomial_multidegree(m : Monomial) -> Int32 {
  foldl((a, _, k) => k + a, 0, m)
}

///|
/// [monomial_variables]
fn monomial_variables(m : Monomial) -> @list.List[Vname] {
  dom(m)
}

// ---------------------------------------------------------------------------
// Polynomials.
// ---------------------------------------------------------------------------

///|
/// [poly_0]
fn poly_0() -> Poly {
  undefined()
}

///|
/// [Sos.poly_isconst]
pub fn poly_isconst(p : Poly) -> Bool {
  foldl((a, m : Monomial, _) => is_undefined(m) && a, true, p)
}

///|
/// [poly_var]
fn poly_var(x : Vname) -> Poly {
  fpf_single(monomial_var(x), sos_q1())
}

///|
/// [Sos.poly_const]
pub fn poly_const(c : @zarith.Q) -> Poly {
  if sos_qeq(c, sos_q0()) {
    poly_0()
  } else {
    fpf_single(monomial_1(), c)
  }
}

///|
/// [poly_cmul]
fn poly_cmul(c : @zarith.Q, p : Poly) -> Poly {
  if sos_qeq(c, sos_q0()) {
    poly_0()
  } else {
    mapf(x => c * x, p)
  }
}

///|
/// [Sos.poly_neg]
pub fn poly_neg(p : Poly) -> Poly {
  mapf(x => -x, p)
}

///|
/// [poly_add]
fn poly_add(p1 : Poly, p2 : Poly) -> Poly {
  combine((x, y) => x + y, x => sos_qeq(x, sos_q0()), p1, p2)
}

///|
/// [poly_sub]
fn poly_sub(p1 : Poly, p2 : Poly) -> Poly {
  poly_add(p1, poly_neg(p2))
}

///|
/// [poly_cmmul]
fn poly_cmmul(cm : (@zarith.Q, Monomial), p : Poly) -> Poly {
  let (c, m) = cm
  if sos_qeq(c, sos_q0()) {
    poly_0()
  } else if is_undefined(m) {
    mapf(d => c * d, p)
  } else {
    foldl(
      (a, m2 : Monomial, d) => fpf_update(monomial_mul(m, m2), c * d, a),
      poly_0(),
      p,
    )
  }
}

///|
/// [Sos.poly_mul]
pub fn poly_mul(p1 : Poly, p2 : Poly) -> Poly {
  foldl((a, m, c) => poly_add(poly_cmmul((c, m), p2), a), poly_0(), p1)
}

///|
/// [poly_square]
fn poly_square(p : Poly) -> Poly {
  poly_mul(p, p)
}

///|
/// [Sos.poly_pow]
pub fn poly_pow(p : Poly, k : Int32) -> Poly {
  if k == 0 {
    poly_const(sos_q1())
  } else if k == 1 {
    p
  } else {
    let q = poly_square(poly_pow(p, k / 2))
    if k % 2 == 1 {
      poly_mul(p, q)
    } else {
      q
    }
  }
}

///|
/// [degree]
fn degree(x : Vname, p : Poly) -> Int32 {
  foldl((a, m, _) => sos_max_int(monomial_degree(x, m), a), 0, p)
}

///|
/// [multidegree]
fn multidegree(p : Poly) -> Int32 {
  foldl((a, m, _) => sos_max_int(monomial_multidegree(m), a), 0, p)
}

///|
/// [poly_variables]
fn poly_variables(p : Poly) -> @list.List[Vname] {
  foldr((m, _, acc) => union(monomial_variables(m), acc), p, @list.List([]))
}

// ---------------------------------------------------------------------------
// Order monomials for human presentation.
// ---------------------------------------------------------------------------

///|
/// [humanorder_varpow]
fn humanorder_varpow(xk1 : (Vname, Int32), xk2 : (Vname, Int32)) -> Bool {
  let (x1, k1) = xk1
  let (x2, k2) = xk2
  let c = @clib.CString::compare(x1, x2)
  c < 0 || (c == 0 && k1 > k2)
}

///|
/// [humanorder_monomial]
fn humanorder_monomial(m1 : Monomial, m2 : Monomial) -> Bool {
  fn ord(
    l1 : @list.List[(Vname, Int32)],
    l2 : @list.List[(Vname, Int32)],
  ) -> Bool {
    match (l1, l2) {
      (_, Empty) => true
      (Empty, _) => false
      (More(h1, tail=t1), More(h2, tail=t2)) =>
        humanorder_varpow(h1, h2) || (sos_eq(h1, h2) && ord(t1, t2))
    }
  }

  sos_eq(m1, m2) ||
  ord(sort(humanorder_varpow, graph(m1)), sort(humanorder_varpow, graph(m2)))
}

// ---------------------------------------------------------------------------
// Conversions to strings.
// ---------------------------------------------------------------------------

///|
/// [string_of_vname]
fn string_of_vname(v : Vname) -> String {
  v
}

///|
/// [string_of_varpow]
fn string_of_varpow(x : Vname, k : Int32) -> String {
  if k == 1 {
    string_of_vname(x)
  } else {
    string_of_vname(x) + "^" + k.to_string()
  }
}

///|
/// [string_of_monomial]
fn string_of_monomial(m : Monomial) -> String {
  if is_undefined(m) {
    "1"
  } else {
    let vps = lfold_right(
      (xk : (Vname, Int32), a) => {
        @list.List::cons(string_of_varpow(xk.0, xk.1), a)
      },
      sort(humanorder_varpow, graph(m)),
      @list.List([]),
    )
    sos_string_concat("*", vps)
  }
}

///|
/// [string_of_cmonomial]
fn string_of_cmonomial(cm : (@zarith.Q, Monomial)) -> String {
  let (c, m) = cm
  if is_undefined(m) {
    c.to_string()
  } else if sos_qeq(c, sos_q1()) {
    string_of_monomial(m)
  } else {
    c.to_string() + "*" + string_of_monomial(m)
  }
}

///|
/// [Sos.string_of_poly]
pub fn string_of_poly(p : Poly) -> String {
  if is_undefined(p) {
    "<<0>>"
  } else {
    let cms = sort(
      (mc1 : (Monomial, @zarith.Q), mc2 : (Monomial, @zarith.Q)) => {
        humanorder_monomial(mc1.0, mc2.0)
      },
      graph(p),
    )
    let s = lfold_left(
      (a, mc : (Monomial, @zarith.Q)) => {
        let (m, c) = mc
        if sos_qlt(c, sos_q0()) {
          a + " - " + string_of_cmonomial((-c, m))
        } else {
          a + " + " + string_of_cmonomial((c, m))
        }
      },
      "",
      cms,
    )
    let s1 = s.clamped_view(start=0, end=3).to_owned()
    let s2 = s.clamped_view(start=3, end=s.length()).to_owned()
    "<<" + (if s1 == " + " { s2 } else { "-" + s2 }) + ">>"
  }
}

// ---------------------------------------------------------------------------
// Conversion from  term.
// ---------------------------------------------------------------------------

///|
/// [Sos.poly_of_term]
pub fn poly_of_term(t : Term) -> Poly {
  match t {
    Zero => poly_0()
    Const(n) => poly_const(n)
    Var(x) => poly_var(x)
    Opp(t1) => poly_neg(poly_of_term(t1))
    Add((l, r)) => poly_add(poly_of_term(l), poly_of_term(r))
    Sub((l, r)) => poly_sub(poly_of_term(l), poly_of_term(r))
    Mul((l, r)) => poly_mul(poly_of_term(l), poly_of_term(r))
    Pow((t, n)) => poly_pow(poly_of_term(t), n)
  }
}

// ---------------------------------------------------------------------------
// String of vector (just a list of space-separated numbers).
// ---------------------------------------------------------------------------

///|
/// [sdpa_of_vector]
fn sdpa_of_vector(v : Vector) -> String raise {
  let n = dim(v)
  let strs = lmap(i => decimalize(20, element(v, i)), int_range(1, n))
  sos_string_concat(" ", strs) + "\n"
}

// ---------------------------------------------------------------------------
// String for a matrix numbered k, in SDPA sparse format.
// ---------------------------------------------------------------------------

///|
/// [sdpa_of_matrix]
fn sdpa_of_matrix(k : Int32, m : Matrix) -> String raise {
  let pfx = k.to_string() + " 1 "
  let ms = foldr(
    (ij : (Int32, Int32), c, a) => {
      if ij.0 > ij.1 {
        a
      } else {
        @list.List::cons((ij, c), a)
      }
    },
    m.1,
    @list.List([]),
  )
  let mss = sort(
    (x : ((Int32, Int32), @zarith.Q), y : ((Int32, Int32), @zarith.Q)) => {
      increasing((p : ((Int32, Int32), @zarith.Q)) => p.0, x, y)
    },
    ms,
  )
  lfold_right(
    (ijc : ((Int32, Int32), @zarith.Q), a) => {
      let ((i, j), c) = ijc
      pfx +
      i.to_string() +
      " " +
      j.to_string() +
      " " +
      decimalize(20, c) +
      "\n" +
      a
    },
    mss,
    "",
  )
}

// ---------------------------------------------------------------------------
// String in SDPA sparse format for standard SDP problem:
//
//    X = v_1 * [M_1] + ... + v_m * [M_m] - [M_0] must be PSD
//    Minimize obj_1 * v_1 + ... obj_m * v_m
// ---------------------------------------------------------------------------

///|
/// [sdpa_of_problem]
fn sdpa_of_problem(
  comment : String,
  obj : Vector,
  mats : @list.List[Matrix],
) -> String raise {
  let m = llength(mats) - 1
  let (n, _) = dimensions(lhd(mats))
  "\"" +
  comment +
  "\"\n" +
  m.to_string() +
  "\n" +
  "1\n" +
  n.to_string() +
  "\n" +
  sdpa_of_vector(obj) +
  lfold_right2(
    (k, m, a) => sdpa_of_matrix(k - 1, m) + a,
    int_range(1, llength(mats)),
    mats,
    "",
  )
}

// ---------------------------------------------------------------------------
// More parser basics.
// ---------------------------------------------------------------------------

///|
/// The parsers of the SOS code: on lists of characters.
type SosParser[A] = (@list.List[String]) -> (A, @list.List[String]) raise

///|
/// [decimal]
let decimal : SosParser[@zarith.Q] = {
  let numeral : SosParser[String] = some(c => isnum(c))
  let decimalint : SosParser[@zarith.Q] = parser_map(atleast(1, numeral), s => {
    @zarith.Q::of_string(implode(s))
  })
  let decimalfrac : SosParser[@zarith.Q] = parser_map(atleast(1, numeral), s => {
    @zarith.Q::of_string(implode(s)) / NumQ::pow10(llength(s))
  })
  let decimalsig : SosParser[@zarith.Q] = parser_map(
    parser_seq(
      decimalint,
      possibly(parser_map(parser_seq(a("."), decimalfrac), x => x.1)),
    ),
    hx => {
      match hx {
        (h, More(x, tail=Empty)) => h + x
        (h, _) => h
      }
    },
  )
  let signed = (prs : SosParser[@zarith.Q]) => {
    parser_or(
      parser_map(parser_seq(a("-"), prs), x => -x.1),
      parser_or(parser_map(parser_seq(a("+"), prs), x => x.1), prs),
    )
  }
  let exponent : SosParser[@zarith.Q] = parser_map(
    parser_seq(parser_or(a("e"), a("E")), signed(decimalint)),
    x => x.1,
  )
  parser_map(parser_seq(signed(decimalsig), possibly(exponent)), hx => {
    match hx {
      (h, More(x, tail=Empty)) => h * NumQ::power(10, x)
      (h, _) => h
    }
  })
}

///|
/// [mkparser]
fn[A] mkparser(p : SosParser[A], s : String) -> A raise {
  let (x, rst) = p(explode(s))
  if rst is Empty {
    x
  } else {
    raise Failure("mkparser: unparsed input")
  }
}

// ---------------------------------------------------------------------------
// Parse back a vector.
// ---------------------------------------------------------------------------

///|
/// [csdpoutput] of [parse_csdpoutput]
let csdpoutput : SosParser[Vector] = {
  let ignore : SosParser[Unit] = _ => ((), @list.List([]))
  parser_map(
    parser_seq(
      parser_map(
        parser_seq(
          decimal,
          many(parser_map(parser_seq(a(" "), decimal), x => x.1)),
        ),
        ht => @list.List::cons(ht.0, ht.1),
      ),
      parser_seq(parser_seq(a(" "), a("\n")), ignore),
    ),
    x => vector_of_list(x.0),
  )
}

///|
/// [parse_csdpoutput]
fn parse_csdpoutput(s : String) -> Vector raise {
  mkparser(csdpoutput, s)
}

// ---------------------------------------------------------------------------
// CSDP parameters; so far I'm sticking with the defaults.
// ---------------------------------------------------------------------------

///|
/// [csdp_default_parameters]
let csdp_default_parameters : String =
  #|axtol=1.0e-8
  #|atytol=1.0e-8
  #|objtol=1.0e-8
  #|pinftol=1.0e8
  #|dinftol=1.0e8
  #|maxiter=100
  #|minstepfrac=0.9
  #|maxstepfrac=0.97
  #|minstepp=1.0e-8
  #|minstepd=1.0e-8
  #|usexzgap=1
  #|tweakgap=0
  #|affine=0
  #|printlevel=1
  #|

///|
/// [csdp_params]
let csdp_params : String = csdp_default_parameters

// ---------------------------------------------------------------------------
// Now call CSDP on a problem and parse back the output.
// ---------------------------------------------------------------------------

///|
/// [Sys.command] (see the header)
let sos_sys_command : Ref[(String) -> Int32] = Ref(_ => 127)

///|
/// Not in upstream: sets the function running the shell commands of the
/// SOS code (OCaml's [Sys.command]: the command line, run by the shell, to
/// its exit status), which run CSDP. The default returns 127.
pub fn set_sos_sys_command(f : (String) -> Int32) -> Unit {
  sos_sys_command.val = f
}

///|
/// The input file, output file and command line of a run of CSDP, after
/// writing the problem (computed after creating the input file, as
/// upstream) and the parameters.
fn csdp_files(
  problem : () -> String raise,
  dbg : Bool,
) -> (String, String, String) raise {
  let input_file = sos_temp_file("sos", ".dat-s")
  let output_file = input_file
    .clamped_view(start=0, end=input_file.length() - 6)
    .to_owned() +
    ".out"
  let params_file = sos_filename_concat(temp_path(), "param.csdp")
  file_of_string(input_file, problem())
  file_of_string(params_file, csdp_params)
  let cmd = "cd " +
    temp_path() +
    "; csdp " +
    input_file +
    " " +
    output_file +
    (if dbg { "" } else { "> /dev/null" })
  (input_file, output_file, cmd)
}

///|
/// [run_csdp] (non-block)
fn run_csdp(
  dbg : Bool,
  obj : Vector,
  mats : @list.List[Matrix],
) -> (Int32, Vector) raise {
  let (input_file, output_file, cmd) = csdp_files(
    () => sdpa_of_problem("", obj, mats),
    dbg,
  )
  let rv = (sos_sys_command.val)(cmd)
  let op = string_of_file(output_file)
  let res = parse_csdpoutput(op)
  if !dbg {
    sos_sys_remove(input_file)
    sos_sys_remove(output_file)
  }
  (rv, res)
}

// ---------------------------------------------------------------------------
// Try some apparently sensible scaling first. Note that this is purely to
// get a cleaner translation to floating-point, and doesn't affect any of
// the results, in principle. In practice it seems a lot better when there
// are extreme numbers in the original problem.
// ---------------------------------------------------------------------------

///|
/// [common_denominator] of [scale_then]
fn[K] common_denominator(
  amat : Func[K, @zarith.Q],
  acc : @bigint.BigInt,
) -> @bigint.BigInt {
  foldl((a, _, c : @zarith.Q) => NumZ::lcm(c.den(), a), acc, amat)
}

///|
/// [maximal_element] of [scale_then]
fn[K] maximal_element(amat : Func[K, @zarith.Q], acc : @zarith.Q) -> @zarith.Q {
  foldl((maxa, _, c : @zarith.Q) => @zarith.Q::max(maxa, c.abs()), acc, amat)
}

///|
/// [scale_then]
fn[K] scale_then(
  solver : (Vector, @list.List[Func[K, @zarith.Q]]) -> Vector raise,
  obj : Vector,
  mats : @list.List[Func[K, @zarith.Q]],
) -> Vector raise {
  let cd1 = @zarith.Q::of_bigint(
    lfold_right(common_denominator, mats, @zarith.z_one()),
  )
  let cd2 = @zarith.Q::of_bigint(common_denominator(obj.1, @zarith.z_one()))
  let mats1 = lmap(m => mapf(x => cd1 * x, m), mats)
  let obj1 = vector_cmul(cd2, obj)
  let max1 = lfold_right(maximal_element, mats1, sos_q0())
  let max2 = maximal_element(obj1.1, sos_q0())
  let scal1 = NumQ::pow2(
    20 - sos_int_of_float(@math.ln(max1.to_float()) / @math.ln(2.0)),
  )
  let scal2 = NumQ::pow2(
    20 - sos_int_of_float(@math.ln(max2.to_float()) / @math.ln(2.0)),
  )
  let mats2 = lmap(m => mapf(x => x * scal1, m), mats1)
  let obj2 = vector_cmul(scal2, obj1)
  solver(obj2, mats2)
}

// ---------------------------------------------------------------------------
// Round a vector to "nice" rationals.
// ---------------------------------------------------------------------------

///|
/// [nice_rational]
fn nice_rational(n : @zarith.Q, x : @zarith.Q) -> @zarith.Q raise {
  NumQ::round(n * x) / n
}

///|
/// [nice_vector]
fn nice_vector(n : @zarith.Q, v : Vector) -> Vector raise {
  mapa(x => nice_rational(n, x), v)
}

// ---------------------------------------------------------------------------
// Reduce linear program to SDP (diagonal matrices) and test with CSDP. This
// one tests A [-1;x1;..;xn] >= 0 (i.e. left column is negated constants).
// ---------------------------------------------------------------------------

///|
/// [linear_program_basic]
fn linear_program_basic(a : Matrix) -> Bool raise {
  let (m, n) = dimensions(a)
  let mats = lmap(j => diagonal(column(j, a)), int_range(1, n))
  let obj = vector_const(sos_q1(), m)
  let (rv, _) = run_csdp(false, obj, mats)
  if rv == 1 || rv == 2 {
    false
  } else if rv == 0 {
    true
  } else {
    raise Failure("linear_program: An error occurred in the SDP solver")
  }
}

// ---------------------------------------------------------------------------
// Test whether a point is in the convex hull of others. Rather than use
// computational geometry, express as linear inequalities and call CSDP.
// This is a bit lazy of me, but it's easy and not such a bottleneck so far.
// ---------------------------------------------------------------------------

///|
/// [in_convex_hull]
fn in_convex_hull(
  pts : @list.List[@list.List[Int32]],
  pt : @list.List[Int32],
) -> Bool raise {
  let pts1 = @list.List::cons(
    @list.List::cons(1, pt),
    lmap(x => @list.List::cons(1, x), pts),
  )
  let pts2 = lmap(p => lappend(lmap(x => -x, p), p), pts1)
  let n = llength(pts) + 1
  let v = 2 * (llength(pt) + 1)
  let m = v + n - 1
  let mat = (
    (m, n),
    itern(
      1,
      pts2,
      (pts, j, acc) => {
        itern(
          1,
          pts,
          (x, i, acc) => fpf_update((i, j), @zarith.Q::of_int(x), acc),
          acc,
        )
      },
      iter(
        (1, n),
        (i, acc) => fpf_update((v + i, i + 1), sos_q1(), acc),
        undefined(),
      ),
    ),
  )
  linear_program_basic(mat)
}

// ---------------------------------------------------------------------------
// Filter down a set of points to a minimal set with the same convex hull.
// ---------------------------------------------------------------------------

///|
/// [augment1] of [minimal_convex_hull]
fn augment1(
  l : @list.List[@list.List[Int32]],
) -> @list.List[@list.List[Int32]] raise {
  match l {
    Empty => abort("assert false")
    More(m, tail=ms) =>
      if in_convex_hull(ms, m) {
        ms
      } else {
        lappend(ms, @list.List([m]))
      }
  }
}

///|
/// [minimal_convex_hull]
fn minimal_convex_hull(
  mons : @list.List[@list.List[Int32]],
) -> @list.List[@list.List[Int32]] raise {
  let augment = (m, ms) => funpow(3, augment1, @list.List::cons(m, ms))
  let hd = lhd(mons)
  let mons1 = lfold_right(augment, ltl(mons), @list.List([hd]))
  funpow(llength(mons1), augment1, mons1)
}

// ---------------------------------------------------------------------------
// Stuff for "equations" (generic A->num functions).
// ---------------------------------------------------------------------------

///|
/// [equation_cmul]
fn[K] equation_cmul(
  c : @zarith.Q,
  eq : Func[K, @zarith.Q],
) -> Func[K, @zarith.Q] {
  if sos_qeq(c, sos_q0()) {
    Func::Empty
  } else {
    mapf(d => c * d, eq)
  }
}

///|
/// [equation_add]
fn[K : SosKey] equation_add(
  eq1 : Func[K, @zarith.Q],
  eq2 : Func[K, @zarith.Q],
) -> Func[K, @zarith.Q] {
  combine((x, y) => x + y, x => sos_qeq(x, sos_q0()), eq1, eq2)
}

///|
/// [equation_eval]
fn[K : SosKey] equation_eval(
  assig : Func[K, @zarith.Q],
  eq : Func[K, @zarith.Q],
) -> @zarith.Q raise {
  foldl((a, v, c) => a + apply(assig, v) * c, sos_q0(), eq)
}

// ---------------------------------------------------------------------------
// Eliminate all variables, in an essentially arbitrary order.
// ---------------------------------------------------------------------------

///|
/// [eliminate_all_equations]
fn[K : SosKey] eliminate_all_equations(
  one : K,
  eqs : @list.List[Func[K, @zarith.Q]],
) -> (@list.List[K], Func[K, Func[K, @zarith.Q]]) raise {
  let choose_variable = (eq : Func[K, @zarith.Q]) => {
    let (v, _) = choose(eq)
    if sos_eq(v, one) {
      let eq1 = undefine(v, eq)
      if is_undefined(eq1) {
        raise Failure("choose_variable")
      } else {
        let (w, _) = choose(eq1)
        w
      }
    } else {
      v
    }
  }
  let mut dun : Func[K, Func[K, @zarith.Q]] = undefined()
  let mut eqs = eqs
  while eqs is More(eq, tail=oeqs) {
    if is_undefined(eq) {
      eqs = oeqs
    } else {
      let v = choose_variable(eq)
      let a = apply(eq, v)
      let eq1 = equation_cmul(@zarith.Q::minus_one() / a, undefine(v, eq))
      let elim = (e : Func[K, @zarith.Q]) => {
        let b = tryapplyd(e, v, sos_q0())
        if sos_qeq(b, sos_q0()) {
          e
        } else {
          equation_add(e, equation_cmul(-b / a, eq))
        }
      }
      dun = fpf_update(v, eq1, mapf(elim, dun))
      eqs = lmap(elim, oeqs)
    }
  }
  let assig = dun
  let vs = foldl(
    (acc, _, f) => lappend(subtract(dom(f), @list.List([one])), acc),
    @list.List([]),
    assig,
  )
  (setify(vs), assig)
}

// ---------------------------------------------------------------------------
// Hence produce the "relevant" monomials: those whose squares lie in the
// Newton polytope of the monomials in the input. (This is enough according
// to Reznik: "Extremal PSD forms with few terms", Duke Math. Journal,
// vol 45, pp. 363--374, 1978.
//
// These are ordered in sort of decreasing degree. In particular the
// constant monomial is last; this gives an order in diagonalization of the
// quadratic form that will tend to display constants.
// ---------------------------------------------------------------------------

///|
/// [newton_polytope]
fn newton_polytope(pol : Poly) -> @list.List[Monomial] raise {
  let vars = poly_variables(pol)
  let mons = lmap(m => lmap(x => monomial_degree(x, m), vars), dom(pol))
  let ds = lmap(x => (degree(x, pol) + 1) / 2, vars)
  let all = lfold_right(
    (n, acc) => allpairs((h, t) => @list.List::cons(h, t), int_range(0, n), acc),
    ds,
    @list.List([@list.List([])]),
  )
  let mons1 = minimal_convex_hull(mons)
  let all1 = lfilter(m => in_convex_hull(mons1, lmap(x => 2 * x, m)), all)
  lmap(
    m => {
      lfold_right2(
        (v, i, a) => if i == 0 { a } else { fpf_update(v, i, a) },
        vars,
        m,
        monomial_1(),
      )
    },
    all1.rev(),
  )
}

// ---------------------------------------------------------------------------
// Diagonalize (Cholesky/LDU) the matrix corresponding to a quadratic form.
// ---------------------------------------------------------------------------

///|
/// [diag]
fn diag(m : Matrix) -> @list.List[(@zarith.Q, Vector)] raise {
  let nn = dimensions(m)
  let n = nn.0
  if nn.1 != n {
    raise Failure("diagonalize: non-square matrix")
  }
  let out = []
  let mut i = 1
  let mut m = m
  while !is_zero(m) {
    let a11 = element(m, (i, i))
    if sos_qlt(a11, sos_q0()) {
      raise Failure("diagonalize: not PSD")
    } else if sos_qeq(a11, sos_q0()) {
      if is_zero(row(i, m)) {
        i += 1
      } else {
        raise Failure("diagonalize: not PSD")
      }
    } else {
      let v = row(i, m)
      let v1 = mapa(a1k => a1k / a11, v)
      let mi = m
      let m1 = (
        (n, n),
        iter(
          (i + 1, n),
          (j, acc) => {
            iter(
              (i + 1, n),
              (k, acc) => {
                fpf_update_nz(
                  (j, k),
                  element(mi, (j, k)) - element(v, j) * element(v1, k),
                  acc,
                )
              },
              acc,
            )
          },
          undefined(),
        ),
      )
      out.push((a11, v1))
      i += 1
      m = m1
    }
  }
  @list.List(out)
}

// ---------------------------------------------------------------------------
// Adjust a diagonalization to collect rationals at the start.
// ---------------------------------------------------------------------------

///|
/// [deration]
fn deration(
  d : @list.List[(@zarith.Q, Vector)],
) -> (@zarith.Q, @list.List[(@zarith.Q, Vector)]) {
  if d is Empty {
    (sos_q0(), d)
  } else {
    let adj = (cl : (@zarith.Q, Vector)) => {
      let (c, l) = cl
      let a = @zarith.Q::make(
        foldl(
          (a, _, c : @zarith.Q) => NumZ::lcm(a, c.den()),
          @zarith.z_one(),
          l.1,
        ),
        foldl(
          (a, _, c : @zarith.Q) => @zarith.z_gcd(a, c.num()),
          @zarith.z_zero(),
          l.1,
        ),
      )
      (c / (a * a), mapa(x => a * x, l))
    }
    let d1 = lmap(adj, d)
    let a = @zarith.Q::make(
      lfold_right(
        (x : (@zarith.Q, Vector), acc) => NumZ::lcm(x.0.den(), acc),
        d1,
        @zarith.z_one(),
      ),
      lfold_right(
        (x : (@zarith.Q, Vector), acc) => @zarith.z_gcd(x.0.num(), acc),
        d1,
        @zarith.z_zero(),
      ),
    )
    (sos_q1() / a, lmap((cl : (@zarith.Q, Vector)) => (a * cl.0, cl.1), d1))
  }
}

// ---------------------------------------------------------------------------
// Enumeration of monomials with given multidegree bound.
// ---------------------------------------------------------------------------

///|
/// [enumerate_monomials]
fn enumerate_monomials(
  d : Int32,
  vars : @list.List[Vname],
) -> @list.List[Monomial] raise {
  if d < 0 {
    @list.List([])
  } else if d == 0 {
    @list.List([undefined()])
  } else if vars is Empty {
    @list.List([monomial_1()])
  } else {
    let alts = lmap(
      k => {
        let oths = enumerate_monomials(d - k, ltl(vars))
        lmap(ks => if k == 0 { ks } else { fpf_update(lhd(vars), k, ks) }, oths)
      },
      int_range(0, d),
    )
    end_itlist(lappend, alts)
  }
}

// ---------------------------------------------------------------------------
// Enumerate products of distinct input polys with degree <= d.
// We ignore any constant input polynomials.
// Give the output polynomial and a record of how it was derived.
// ---------------------------------------------------------------------------

///|
/// [enumerate_products]
fn enumerate_products(
  d : Int32,
  pols : @list.List[(Poly, Positivstellensatz)],
) -> @list.List[(Poly, Positivstellensatz)] {
  if d == 0 {
    @list.List([(poly_const(sos_q1()), Rational_lt(sos_q1()))])
  } else if d < 0 {
    @list.List([])
  } else {
    match pols {
      Empty => @list.List([(poly_const(sos_q1()), Rational_lt(sos_q1()))])
      More((p, b), tail=ps) => {
        let e = multidegree(p)
        if e == 0 {
          enumerate_products(d, ps)
        } else {
          // [@]'s arguments are evaluated right to left (no effect here)
          let r = lmap(
            (qc : (Poly, Positivstellensatz)) => {
              (poly_mul(p, qc.0), Product(b, qc.1))
            },
            enumerate_products(d - e, ps),
          )
          lappend(enumerate_products(d, ps), r)
        }
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Multiply equation-parametrized poly by regular poly and add accumulator.
// ---------------------------------------------------------------------------

///|
/// [epoly_pmul]
fn[K : SosKey] epoly_pmul(
  p : Poly,
  q : Func[Monomial, Func[K, @zarith.Q]],
  acc : Func[Monomial, Func[K, @zarith.Q]],
) -> Func[Monomial, Func[K, @zarith.Q]] {
  foldl(
    (a, m1, c) => {
      foldl(
        (b, m2, e) => {
          let m = monomial_mul(m1, m2)
          let es = tryapplyd(b, m, undefined())
          fpf_update(m, equation_add(equation_cmul(c, e), es), b)
        },
        a,
        q,
      )
    },
    acc,
    p,
  )
}

// ---------------------------------------------------------------------------
// Convert regular polynomial. Note that we treat (0,0,0) as -1.
// ---------------------------------------------------------------------------

///|
/// [epoly_of_poly]
fn epoly_of_poly(
  p : Poly,
) -> Func[Monomial, Func[(Int32, Int32, Int32), @zarith.Q]] {
  foldl(
    (a, m, c : @zarith.Q) => fpf_update(m, fpf_single((0, 0, 0), -c), a),
    undefined(),
    p,
  )
}

// ---------------------------------------------------------------------------
// String for block diagonal matrix numbered k.
// ---------------------------------------------------------------------------

///|
/// [sdpa_of_blockdiagonal]
fn sdpa_of_blockdiagonal(
  k : Int32,
  m : Func[(Int32, Int32, Int32), @zarith.Q],
) -> String raise {
  let pfx = k.to_string() + " "
  let ents = foldl(
    (a, bij : (Int32, Int32, Int32), c) => {
      if bij.1 > bij.2 {
        a
      } else {
        @list.List::cons((bij, c), a)
      }
    },
    @list.List([]),
    m,
  )
  let entss = sort(
    (
      x : ((Int32, Int32, Int32), @zarith.Q),
      y : ((Int32, Int32, Int32), @zarith.Q),
    ) => increasing((p : ((Int32, Int32, Int32), @zarith.Q)) => p.0, x, y),
    ents,
  )
  lfold_right(
    (bijc : ((Int32, Int32, Int32), @zarith.Q), a) => {
      let ((b, i, j), c) = bijc
      pfx +
      b.to_string() +
      " " +
      i.to_string() +
      " " +
      j.to_string() +
      " " +
      decimalize(20, c) +
      "\n" +
      a
    },
    entss,
    "",
  )
}

// ---------------------------------------------------------------------------
// SDPA for problem using block diagonal (i.e. multiple SDPs)
// ---------------------------------------------------------------------------

///|
/// [sdpa_of_blockproblem]
fn sdpa_of_blockproblem(
  comment : String,
  nblocks : Int32,
  blocksizes : @list.List[Int32],
  obj : Vector,
  mats : @list.List[Func[(Int32, Int32, Int32), @zarith.Q]],
) -> String raise {
  let m = llength(mats) - 1
  "\"" +
  comment +
  "\"\n" +
  m.to_string() +
  "\n" +
  nblocks.to_string() +
  "\n" +
  sos_string_concat(" ", lmap((x : Int32) => x.to_string(), blocksizes)) +
  "\n" +
  sdpa_of_vector(obj) +
  lfold_right2(
    (k, m, a) => sdpa_of_blockdiagonal(k - 1, m) + a,
    int_range(1, llength(mats)),
    mats,
    "",
  )
}

// ---------------------------------------------------------------------------
// Hence run CSDP on a problem in block diagonal form.
// ---------------------------------------------------------------------------

///|
/// [run_csdp] (block version)
fn run_csdp_block(
  dbg : Bool,
  nblocks : Int32,
  blocksizes : @list.List[Int32],
  obj : Vector,
  mats : @list.List[Func[(Int32, Int32, Int32), @zarith.Q]],
) -> (Int32, Vector) raise {
  let (input_file, output_file, cmd) = csdp_files(
    () => sdpa_of_blockproblem("", nblocks, blocksizes, obj, mats),
    dbg,
  )
  let rv = (sos_sys_command.val)(cmd)
  let op = string_of_file(output_file)
  let res = parse_csdpoutput(op)
  if !dbg {
    sos_sys_remove(input_file)
    sos_sys_remove(output_file)
  }
  (rv, res)
}

///|
/// [csdp] (block version)
fn csdp_block(
  nblocks : Int32,
  blocksizes : @list.List[Int32],
  obj : Vector,
  mats : @list.List[Func[(Int32, Int32, Int32), @zarith.Q]],
) -> Vector raise {
  let (rv, res) = run_csdp_block(debugging.val, nblocks, blocksizes, obj, mats)
  if rv == 1 || rv == 2 {
    raise Failure("csdp: Problem is infeasible")
  } else if rv == 3 {
    ()
  } else if rv != 0 {
    raise Failure("csdp: error " + rv.to_string())
  }
  res
}

// ---------------------------------------------------------------------------
// 3D versions of matrix operations to consider blocks separately.
// ---------------------------------------------------------------------------

///|
/// [bmatrix_add]
fn bmatrix_add(
  m1 : Func[(Int32, Int32, Int32), @zarith.Q],
  m2 : Func[(Int32, Int32, Int32), @zarith.Q],
) -> Func[(Int32, Int32, Int32), @zarith.Q] {
  combine((x, y) => x + y, x => sos_qeq(x, sos_q0()), m1, m2)
}

///|
/// [bmatrix_cmul]
fn bmatrix_cmul(
  c : @zarith.Q,
  bm : Func[(Int32, Int32, Int32), @zarith.Q],
) -> Func[(Int32, Int32, Int32), @zarith.Q] {
  if sos_qeq(c, sos_q0()) {
    undefined()
  } else {
    mapf(x => c * x, bm)
  }
}

///|
/// [bmatrix_neg]
fn bmatrix_neg(
  bm : Func[(Int32, Int32, Int32), @zarith.Q],
) -> Func[(Int32, Int32, Int32), @zarith.Q] {
  bmatrix_cmul(@zarith.Q::minus_one(), bm)
}

// ---------------------------------------------------------------------------
// Smash a block matrix into components.
// ---------------------------------------------------------------------------

///|
/// [blocks]
fn blocks(
  blocksizes : @list.List[Int32],
  bm : Func[(Int32, Int32, Int32), @zarith.Q],
) -> @list.List[Matrix] raise {
  lmap(
    (bsb0 : (Int32, Int32)) => {
      let (bs, b0) = bsb0
      let m = foldl(
        (a, bij : (Int32, Int32, Int32), c) => {
          if bij.0 == b0 {
            fpf_update((bij.1, bij.2), c, a)
          } else {
            a
          }
        },
        undefined(),
        bm,
      )
      ((bs, bs), m)
    },
    lcombine(blocksizes, int_range(1, llength(blocksizes))),
  )
}

///|
/// OCaml's [max] on integers
fn sos_max_int(x : Int32, y : Int32) -> Int32 {
  if x >= y {
    x
  } else {
    y
  }
}
