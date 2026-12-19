// Tests for primnotations.mbt: Number / String Notation objects on small
// copies of the Corelib types (Decimal/Hexadecimal/Number uint, int,
// decimal, hexadecimal, number; positive and Z; option; byte), declared in
// the [InterpTest] library with names prefixed by [pnt_].

///|
let pnt_started : Ref[Bool] = Ref(false)

///|
fn pnt_ind(name : String) -> @kernel.Inductive {
  { mind: it_kn(name), idx: 0, }
}

///|
fn pnt_ty(name : String) -> @kernel.Constr {
  @kernel.mk_ind(pnt_ind(name))
}

///|
fn pnt_cstr(name : String, idx : Int32) -> @kernel.Constr {
  @kernel.mk_construct({ ind: pnt_ind(name), idx, })
}

///|
fn pnt_const(name : String) -> @kernel.Constr {
  @kernel.mk_const(it_kn(name))
}

///|
/// Argument of a constructor: the inductive being defined or a closed type.
enum PntArg {
  PntSelf
  PntOther(@kernel.Constr)
}

///|
/// [Inductive name : Set := c_1 : args_1 -> name | ...] (no parameters,
/// non-dependent arguments).
fn pnt_add_ind(
  name : String,
  cons : Array[(String, Array[PntArg])],
) -> Unit raise {
  let lc = cons.map(c => {
    let args = c.1
    let n = args.length()
    let mut t : @kernel.Constr = Rel(1 + n)
    for j = n - 1; j >= 0; j = j - 1 {
      let a : @kernel.Constr = match args[j] {
        PntSelf => Rel(1 + j)
        PntOther(t) => t
      }
      t = Prod(it_na("x"), a, t)
    }
    t
  })
  ignore(
    @library.Global::add_mind(
      name,
      it_simple_ind(name, [], cons.map(c => c.0), lc),
    ),
  )
  it_push(name, IndRef(pnt_ind(name)))
}

///|
fn pnt_add_def(name : String, body : @kernel.Constr) -> Unit raise {
  ignore(@library.Global::add_constant(name, it_def(body)))
  it_push(name, ConstRef(it_kn(name)))
}

///|
/// [match scrut return ret with | C_i x_1 .. x_{n_i} => b_i end] for an
/// inductive without parameters; [ret] is closed.
fn pnt_case(
  ind : String,
  ret : @kernel.Constr,
  scrut : @kernel.Constr,
  branches : Array[(Int32, @kernel.Constr)],
) -> @kernel.Constr {
  Case(
    {
      ind: pnt_ind(ind),
      npar: 0,
      cstr_ndecls: branches.map(b => b.0),
      cstr_nargs: branches.map(b => b.0),
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: ret, relevance: Relevant, },
    NoInvert,
    scrut,
    branches.map(b => {
      let names : Array[@kernel.BinderAnnot] = Array::make(b.0, it_na("y"))
      { names, body: b.1, }
    }),
  )
}

///|
/// [fix f (x_1 : T_1) .. (x_n : T_n) {struct x_1} : R := body] with closed
/// types; [body] is under [x_n; ..; x_1; f].
fn pnt_fix(
  args : Array[@kernel.Constr],
  ret : @kernel.Constr,
  body : @kernel.Constr,
) -> @kernel.Constr {
  let mut ty = ret
  let mut b = body
  for j = args.length() - 1; j >= 0; j = j - 1 {
    ty = Prod(it_na("x"), args[j], ty)
    b = Lambda(it_na("x"), args[j], b)
  }
  Fix({
    recindxs: [0],
    index: 0,
    decl: { names: [it_na("f")], types: [ty], bodies: [b], },
  })
}

///|
fn pnt_app(f : @kernel.Constr, args : Array[@kernel.Constr]) -> @kernel.Constr {
  @kernel.mk_app(f, args)
}

///|
fn pnt_succ_n(k : Int32, c : @kernel.Constr) -> @kernel.Constr {
  let mut c = c
  for _ in 0..<k {
    c = pnt_app(@kernel.mk_construct(it_s_c()), [c])
  }
  c
}

///|
fn pnt_int_ty() -> @interp.IntTy {
  {
    dec_uint: pnt_ind("pnt_duint"),
    dec_int: pnt_ind("pnt_dint"),
    hex_uint: pnt_ind("pnt_huint"),
    hex_int: pnt_ind("pnt_hint"),
    uint: pnt_ind("pnt_uint"),
    int: pnt_ind("pnt_int"),
  }
}

///|
fn pnt_number_ty() -> @interp.NumberTy {
  {
    int: pnt_int_ty(),
    decimal: pnt_ind("pnt_decimal"),
    hexadecimal: pnt_ind("pnt_hexadecimal"),
    number: pnt_ind("pnt_number"),
  }
}

///|
/// Declares the types and conversion functions used by the tests.
fn pnt_setup() -> @kernel.Env raise {
  let env = it_setup()
  if pnt_started.val {
    return env
  }
  pnt_started.val = true
  // Decimal.uint and Hexadecimal.uint
  let dcons = [("PntDNil", [])]
  for k in 0..<10 {
    dcons.push(("PntD\{k}", [PntSelf]))
  }
  pnt_add_ind("pnt_duint", dcons)
  let hcons = [("PntHNil", [])]
  for k in 0..<16 {
    hcons.push(("PntH\{k}", [PntSelf]))
  }
  pnt_add_ind("pnt_huint", hcons)
  // Decimal.int, Hexadecimal.int, Number.uint, Number.int
  pnt_add_ind("pnt_dint", [
    ("PntDPos", [PntOther(pnt_ty("pnt_duint"))]),
    ("PntDNeg", [PntOther(pnt_ty("pnt_duint"))]),
  ])
  pnt_add_ind("pnt_hint", [
    ("PntHPos", [PntOther(pnt_ty("pnt_huint"))]),
    ("PntHNeg", [PntOther(pnt_ty("pnt_huint"))]),
  ])
  pnt_add_ind("pnt_uint", [
    ("PntUIntDecimal", [PntOther(pnt_ty("pnt_duint"))]),
    ("PntUIntHexadecimal", [PntOther(pnt_ty("pnt_huint"))]),
  ])
  pnt_add_ind("pnt_int", [
    ("PntIntDecimal", [PntOther(pnt_ty("pnt_dint"))]),
    ("PntIntHexadecimal", [PntOther(pnt_ty("pnt_hint"))]),
  ])
  // Decimal.decimal, Hexadecimal.hexadecimal, Number.number
  let di = PntOther(pnt_ty("pnt_dint"))
  let du = PntOther(pnt_ty("pnt_duint"))
  let hi = PntOther(pnt_ty("pnt_hint"))
  let hu = PntOther(pnt_ty("pnt_huint"))
  pnt_add_ind("pnt_decimal", [
    ("PntDecimal", [di, du]),
    ("PntDecimalExp", [di, du, di]),
  ])
  pnt_add_ind("pnt_hexadecimal", [
    ("PntHexadecimal", [hi, hu]),
    ("PntHexadecimalExp", [hi, hu, di]),
  ])
  pnt_add_ind("pnt_number", [
    ("PntNDecimal", [PntOther(pnt_ty("pnt_decimal"))]),
    ("PntNHexadecimal", [PntOther(pnt_ty("pnt_hexadecimal"))]),
  ])
  // positive and Z
  pnt_add_ind("pnt_positive", [
    ("PntxI", [PntSelf]),
    ("PntxO", [PntSelf]),
    ("PntxH", []),
  ])
  pnt_add_ind("pnt_Z", [
    ("PntZ0", []),
    ("PntZpos", [PntOther(pnt_ty("pnt_positive"))]),
    ("PntZneg", [PntOther(pnt_ty("pnt_positive"))]),
  ])
  // Inductive option (A : Set) : Set := Some : A -> option A | None.
  ignore(
    @library.Global::add_mind(
      "pnt_option",
      it_simple_ind(
        "pnt_option",
        [LocalAssum(it_na("A"), @kernel.mk_set)],
        ["PntSome", "PntNone"],
        [Prod(it_na("a"), Rel(1), App(Rel(3), [Rel(2)])), App(Rel(2), [Rel(1)])],
      ),
    ),
  )
  it_push("pnt_option", IndRef(pnt_ind("pnt_option")))
  // byte (256 constant constructors)
  let bcons : Array[(String, Array[PntArg])] = []
  for k in 0..<256 {
    bcons.push(("pnt_x\{k}", []))
  }
  pnt_add_ind("pnt_byte", bcons)
  @library.register_ref(Export, "core.byte.type", IndRef(pnt_ind("pnt_byte")))
  @library.register_ref(Export, "core.list.type", IndRef(it_list_ind()))
  // identities
  for t in ["pnt_uint", "pnt_int", "pnt_number", "pnt_Z", "pnt_byte"] {
    pnt_add_def(t + "_id", Lambda(it_na("x"), pnt_ty(t), Rel(1)))
  }
  let list_byte = pnt_app(@kernel.mk_ind(it_list_ind()), [pnt_ty("pnt_byte")])
  pnt_add_def("pnt_list_byte_id", Lambda(it_na("x"), list_byte, Rel(1)))
  // fun x : uint => Some uint x
  pnt_add_def(
    "pnt_uint_some",
    Lambda(
      it_na("x"),
      pnt_ty("pnt_uint"),
      pnt_app(pnt_cstr("pnt_option", 1), [pnt_ty("pnt_uint"), Rel(1)]),
    ),
  )
  let nat = it_nat()
  let duint = pnt_ty("pnt_duint")
  // mult10 n = 10 * n
  pnt_add_def(
    "pnt_mult10",
    pnt_fix(
      [nat],
      nat,
      pnt_case("nat", nat, Rel(1), [
        (0, @kernel.mk_construct(it_o_c())),
        (1, pnt_succ_n(10, pnt_app(Rel(3), [Rel(1)]))),
      ]),
    ),
  )
  // dacc (d : duint) (acc : nat) : the value of the digits d after acc
  let dacc_branches = [(0, @kernel.Constr::Rel(1))]
  for k in 0..<10 {
    dacc_branches.push(
      (
        1,
        pnt_app(Rel(4), [
          Rel(1),
          pnt_succ_n(k, pnt_app(pnt_const("pnt_mult10"), [Rel(2)])),
        ]),
      ),
    )
  }
  pnt_add_def(
    "pnt_dacc",
    pnt_fix(
      [duint, nat],
      nat,
      pnt_case("pnt_duint", nat, Rel(2), dacc_branches),
    ),
  )
  // nat_of_uint_opt : uint -> option nat (None for hexadecimal numbers)
  let opt_nat = pnt_app(pnt_ty("pnt_option"), [nat])
  pnt_add_def(
    "pnt_nat_of_uint_opt",
    Lambda(
      it_na("u"),
      pnt_ty("pnt_uint"),
      pnt_case("pnt_uint", opt_nat, Rel(1), [
        (
          1,
          pnt_app(pnt_cstr("pnt_option", 1), [
            nat,
            pnt_app(pnt_const("pnt_dacc"), [
              Rel(1),
              @kernel.mk_construct(it_o_c()),
            ]),
          ]),
        ),
        (1, pnt_app(pnt_cstr("pnt_option", 2), [nat])),
      ]),
    ),
  )
  // little-endian successor
  let succ_branches = [
    (0, pnt_app(pnt_cstr("pnt_duint", 3), [pnt_cstr("pnt_duint", 1)])),
  ]
  for k in 0..<9 {
    succ_branches.push((1, pnt_app(pnt_cstr("pnt_duint", k + 3), [Rel(1)])))
  }
  succ_branches.push(
    (1, pnt_app(pnt_cstr("pnt_duint", 2), [pnt_app(Rel(3), [Rel(1)])])),
  )
  pnt_add_def(
    "pnt_lsucc",
    pnt_fix([duint], duint, pnt_case("pnt_duint", duint, Rel(1), succ_branches)),
  )
  // to_little (n : nat) (acc : duint)
  pnt_add_def(
    "pnt_to_little",
    pnt_fix(
      [nat, duint],
      duint,
      pnt_case("nat", duint, Rel(2), [
        (0, Rel(1)),
        (
          1,
          pnt_app(Rel(4), [Rel(1), pnt_app(pnt_const("pnt_lsucc"), [Rel(2)])]),
        ),
      ]),
    ),
  )
  // revapp (d d' : duint)
  let rev_branches = [(0, @kernel.Constr::Rel(1))]
  for k in 0..<10 {
    rev_branches.push(
      (
        1,
        pnt_app(Rel(4), [
          Rel(1),
          pnt_app(pnt_cstr("pnt_duint", k + 2), [Rel(2)]),
        ]),
      ),
    )
  }
  pnt_add_def(
    "pnt_revapp",
    pnt_fix(
      [duint, duint],
      duint,
      pnt_case("pnt_duint", duint, Rel(2), rev_branches),
    ),
  )
  // nat_to_uint n = UIntDecimal (rev (to_little n (D0 Nil)))
  pnt_add_def(
    "pnt_nat_to_uint",
    Lambda(
      it_na("n"),
      nat,
      pnt_app(pnt_cstr("pnt_uint", 1), [
        pnt_app(pnt_const("pnt_revapp"), [
          pnt_app(pnt_const("pnt_to_little"), [
            Rel(1),
            pnt_app(pnt_cstr("pnt_duint", 2), [pnt_cstr("pnt_duint", 1)]),
          ]),
          pnt_cstr("pnt_duint", 1),
        ]),
      ]),
    ),
  )
  @library.Global::env()
}

///|
/// A Number Notation object with the same conversion both ways.
fn pnt_numobj(
  kind : @interp.TargetKind,
  to_ty : String,
  of_ty : String,
  to_opt~ : @interp.OptionKind = OptDirect,
  warning~ : @interp.NumnotOption = Nop,
) -> @interp.PrimTokenInterpInfo {
  NumberNotation({
    to_kind: (kind, to_opt),
    to_ty: ConstRef(it_kn(to_ty)),
    to_post: [],
    of_kind: (kind, OptDirect),
    of_ty: ConstRef(it_kn(of_ty)),
    ty_name: @library.qualid_of_ident(to_ty),
    warning,
  })
}

///|
/// A compact printing of the glob terms produced by the notations.
fn pnt_show(g : @pretyping.GlobConstr) -> String {
  match g.get() {
    GRef(ConstructRef(c), _) => "\{c.ind.mind.label}#\{c.idx}"
    GRef(IndRef(i), _) => i.mind.label
    GRef(ConstRef(k), _) => k.label
    GApp(f, args) => {
      let b = StringBuilder()
      b.write_string("(")
      b.write_string(pnt_show(f))
      args.each(a => {
        b.write_string(" ")
        b.write_string(pnt_show(a))
      })
      b.write_string(")")
      b.to_string()
    }
    GInt(i) => "int:\{i}"
    GVar(id) => "var:" + id
    _ => "?"
  }
}

///|
fn pnt_num(s : String) -> @interp.PrimToken {
  Number(@interp.signed_of_string(s))
}

///|
fn pnt_interp(info : @interp.PrimTokenInterpInfo, s : String) -> String raise {
  pnt_show(@interp.do_interp(info, pnt_num(s)))
}

///|
/// [do_interp] then [do_uninterp], as a string.
fn pnt_roundtrip(
  info : @interp.PrimTokenInterpInfo,
  s : String,
) -> String raise {
  let g = @interp.do_interp(info, pnt_num(s))
  match @interp.do_uninterp(print_float=false, info, g) {
    Some(Number(n)) => @interp.signed_to_string(n)
    Some(String(s)) => "string:" + s
    None => "none"
  }
}

///|
fn pnt_is_user_error(f : () -> Unit raise) -> Bool {
  f() catch {
    @lib.UserError(_) => return true
    @lib.LocatedError(_, @lib.UserError(_)) => return true
    _ => return false
  }
  false
}

///|
test "primnotations: decimal and hexadecimal uint" {
  ignore(pnt_setup())
  let info = pnt_numobj(TargetUInt(pnt_int_ty()), "pnt_uint_id", "pnt_uint_id")
  assert_eq(
    pnt_interp(info, "123"),
    "(pnt_uint#1 (pnt_duint#3 (pnt_duint#4 (pnt_duint#5 pnt_duint#1))))",
  )
  assert_eq(
    pnt_interp(info, "0x1aF"),
    "(pnt_uint#2 (pnt_huint#3 (pnt_huint#12 (pnt_huint#17 pnt_huint#1))))",
  )
  assert_eq(pnt_roundtrip(info, "123"), "123")
  assert_eq(pnt_roundtrip(info, "1_000"), "1000")
  assert_eq(pnt_roundtrip(info, "0"), "0")
  assert_eq(pnt_roundtrip(info, "0x1aF"), "0x1af")
  // negative numbers and non-integers are not uints
  assert_true(pnt_is_user_error(() => ignore(pnt_interp(info, "-3"))))
  assert_true(pnt_is_user_error(() => ignore(pnt_interp(info, "1.5"))))
  // Nil alone is not printed as "0"
  let nil = @lib.DAst::make(
    @pretyping.GlobConstrR::GApp(
      @lib.DAst::make(
        GRef(ConstructRef({ ind: pnt_ind("pnt_uint"), idx: 1, }), None),
      ),
      @list.List([
        @lib.DAst::make(
          GRef(ConstructRef({ ind: pnt_ind("pnt_duint"), idx: 1, }), None),
        ),
      ]),
    ),
  )
  assert_eq(@interp.do_uninterp(print_float=false, info, nil), None)
  // terms that are not ground constructors are not uninterpreted
  let v = @lib.DAst::make(@pretyping.GlobConstrR::GVar("x"))
  assert_eq(@interp.do_uninterp(print_float=false, info, v), None)
}

///|
test "primnotations: decimal and hexadecimal int" {
  ignore(pnt_setup())
  let info = pnt_numobj(TargetInt(pnt_int_ty()), "pnt_int_id", "pnt_int_id")
  assert_eq(
    pnt_interp(info, "-42"),
    "(pnt_int#1 (pnt_dint#2 (pnt_duint#6 (pnt_duint#4 pnt_duint#1))))",
  )
  assert_eq(pnt_roundtrip(info, "-42"), "-42")
  assert_eq(pnt_roundtrip(info, "7"), "7")
  assert_eq(
    pnt_interp(info, "0xff"),
    "(pnt_int#2 (pnt_hint#1 (pnt_huint#17 (pnt_huint#17 pnt_huint#1))))",
  )
  assert_eq(pnt_roundtrip(info, "-0xff"), "-0xff")
  assert_true(pnt_is_user_error(() => ignore(pnt_interp(info, "1e3"))))
}

///|
test "primnotations: Z and positive" {
  ignore(pnt_setup())
  let info = pnt_numobj(
    TargetZ({ z_ty: pnt_ind("pnt_Z"), pos_ty: pnt_ind("pnt_positive"), }),
    "pnt_Z_id",
    "pnt_Z_id",
  )
  assert_eq(pnt_interp(info, "0"), "pnt_Z#1")
  // 6 = xO (xI xH)
  assert_eq(
    pnt_interp(info, "6"),
    "(pnt_Z#2 (pnt_positive#2 (pnt_positive#1 pnt_positive#3)))",
  )
  assert_eq(pnt_interp(info, "-1"), "(pnt_Z#3 pnt_positive#3)")
  for s in ["0", "1", "6", "-5", "1024", "123456789012345678901234567890"] {
    assert_eq(pnt_roundtrip(info, s), s)
  }
  // hexadecimal input is printed back in decimal
  assert_eq(pnt_roundtrip(info, "0x10"), "16")
}

///|
test "primnotations: decimal numbers" {
  ignore(pnt_setup())
  let info = pnt_numobj(
    TargetNumber(pnt_number_ty()),
    "pnt_number_id",
    "pnt_number_id",
  )
  // 1.5e-3 = NDecimal (DecimalExp (Pos (D1 Nil)) (D5 Nil) (Neg (D3 Nil)))
  assert_eq(
    pnt_interp(info, "1.5e-3"),
    "(pnt_number#1 (pnt_decimal#2 (pnt_dint#1 (pnt_duint#3 pnt_duint#1)) (pnt_duint#7 pnt_duint#1) (pnt_dint#2 (pnt_duint#5 pnt_duint#1))))",
  )
  assert_eq(
    pnt_interp(info, "12"),
    "(pnt_number#1 (pnt_decimal#1 (pnt_dint#1 (pnt_duint#3 (pnt_duint#4 pnt_duint#1))) pnt_duint#1))",
  )
  for s in ["12", "-1.5e-3", "0.25", "3e7", "0x1.8p3", "-0xa"] {
    assert_eq(pnt_roundtrip(info, s), s)
  }
}

///|
test "primnotations: option kind and nat" {
  ignore(pnt_setup())
  // Option: the interpreter returns [Some uint u]
  let info = pnt_numobj(
    TargetUInt(pnt_int_ty()),
    "pnt_uint_some",
    "pnt_uint_id",
    to_opt=OptOption,
  )
  assert_eq(pnt_interp(info, "9"), "(pnt_uint#1 (pnt_duint#11 pnt_duint#1))")
  // A number notation for nat: of_uint (with None for hexadecimal numbers)
  // and to_uint are computed by Tacred.compute.
  let nat_info = @interp.PrimTokenInterpInfo::NumberNotation({
    to_kind: (TargetUInt(pnt_int_ty()), OptOption),
    to_ty: ConstRef(it_kn("pnt_nat_of_uint_opt")),
    to_post: [],
    of_kind: (TargetUInt(pnt_int_ty()), OptDirect),
    of_ty: ConstRef(it_kn("pnt_nat_to_uint")),
    ty_name: @library.qualid_of_ident("nat"),
    warning: Nop,
  })
  let three = "(nat#2 (nat#2 (nat#2 nat#1)))"
  assert_eq(pnt_interp(nat_info, "3"), three)
  let g = @interp.do_interp(nat_info, pnt_num("12"))
  let mut n = 0
  let mut g = g
  while g.get() is GApp(_, More(x, ..)) {
    n = n + 1
    g = x
  }
  assert_eq(n, 12)
  for s in ["0", "7", "10", "25"] {
    assert_eq(pnt_roundtrip(nat_info, s), s)
  }
  // None for hexadecimal numbers: "Cannot interpret ..."
  assert_true(pnt_is_user_error(() => ignore(pnt_interp(nat_info, "0x3"))))
  assert_true(@interp.can_interp(nat_info, pnt_num("3")))
  assert_false(@interp.can_interp(nat_info, String("a")))
}

///|
test "primnotations: abstract large numbers" {
  ignore(pnt_setup())
  let info = pnt_numobj(
    TargetUInt(pnt_int_ty()),
    "pnt_uint_id",
    "pnt_uint_id",
    warning=Abstract(@interp.UnsignedNat::of_string("100")),
  )
  // small numbers are evaluated
  assert_eq(pnt_interp(info, "5"), "(pnt_uint#1 (pnt_duint#7 pnt_duint#1))")
  // large numbers are left as an application of the conversion function
  assert_eq(
    pnt_interp(info, "101"),
    "(pnt_uint_id (pnt_uint#1 (pnt_duint#3 (pnt_duint#2 (pnt_duint#3 pnt_duint#1)))))",
  )
}

///|
fn pnt_strobj(
  kind : @interp.StringTargetKind,
  ty : String,
) -> @interp.PrimTokenInterpInfo {
  StringNotation({
    to_kind: (kind, OptDirect),
    to_ty: ConstRef(it_kn(ty)),
    to_post: [],
    of_kind: (kind, OptDirect),
    of_ty: ConstRef(it_kn(ty)),
    ty_name: @library.qualid_of_ident(ty),
    warning: (),
  })
}

///|
fn pnt_str_roundtrip(
  info : @interp.PrimTokenInterpInfo,
  s : String,
) -> String raise {
  let g = @interp.do_interp(info, String(s))
  match @interp.do_uninterp(print_float=false, info, g) {
    Some(String(s)) => s
    Some(Number(_)) => "number"
    None => "none"
  }
}

///|
test "primnotations: string notations" {
  ignore(pnt_setup())
  let info = pnt_strobj(ListByte, "pnt_list_byte_id")
  assert_eq(
    pnt_show(@interp.do_interp(info, String("hi"))),
    "(list#2 pnt_byte pnt_byte#105 (list#2 pnt_byte pnt_byte#106 (list#1 pnt_byte)))",
  )
  assert_eq(pnt_str_roundtrip(info, "hi"), "hi")
  assert_eq(pnt_str_roundtrip(info, ""), "")
  // non-ASCII characters are encoded in UTF-8
  assert_eq(pnt_str_roundtrip(info, "\u{e9}t\u{e9}"), "\u{e9}t\u{e9}")
  // a list of bytes that is not UTF-8 is not printed as a string
  let byte_g = (k : Int32) => {
    @lib.DAst::make(
      @pretyping.GlobConstrR::GRef(
        ConstructRef({ ind: pnt_ind("pnt_byte"), idx: k + 1, }),
        None,
      ),
    )
  }
  let list_g = (k : Int32) => {
    @lib.DAst::make(
      @pretyping.GlobConstrR::GRef(
        ConstructRef({ ind: it_list_ind(), idx: k, }),
        None,
      ),
    )
  }
  let byte_ty = @lib.DAst::make(
    @pretyping.GlobConstrR::GRef(IndRef(pnt_ind("pnt_byte")), None),
  )
  let bad = @lib.DAst::make(
    @pretyping.GlobConstrR::GApp(
      list_g(2),
      @list.List([
        byte_ty,
        byte_g(255),
        @lib.DAst::make(GApp(list_g(1), @list.List([byte_ty]))),
      ]),
    ),
  )
  assert_eq(@interp.do_uninterp(print_float=false, info, bad), None)
  // byte
  let binfo = pnt_strobj(ByteTarget, "pnt_byte_id")
  assert_eq(pnt_show(@interp.do_interp(binfo, String("A"))), "pnt_byte#66")
  assert_eq(pnt_show(@interp.do_interp(binfo, String("065"))), "pnt_byte#66")
  assert_eq(pnt_str_roundtrip(binfo, "A"), "A")
  assert_eq(pnt_str_roundtrip(binfo, "007"), "007")
  assert_true(
    pnt_is_user_error(() => ignore(@interp.do_interp(binfo, String("abcd")))),
  )
  assert_true(
    pnt_is_user_error(() => ignore(@interp.do_interp(binfo, String("300")))),
  )
  assert_true(@interp.can_interp(binfo, String("A")))
  assert_false(@interp.can_interp(binfo, pnt_num("1")))
}

///|
test "primnotations: registered interpreters" {
  ignore(pnt_setup())
  let interp : @interp.PrimTokenInterpreter[@bigint.BigInt] = (loc, n) => {
    @lib.DAst::make(
      loc?,
      @pretyping.GlobConstrR::GInt(@interp.int63_of_pos_bigint(n)),
    )
  }
  let uninterp : @interp.PrimTokenUninterpreter[@bigint.BigInt] = g => {
    match g.get() {
      GInt(i) => Some(@bigint.BigInt::from_int64(i))
      _ => None
    }
  }
  let uid = @interp.register_bignumeral_interpretation(
    "pnt_big",
    (interp, uninterp),
  )
  assert_eq(uid.to_string(), "pnt_big")
  // registering the same functions again is allowed
  ignore(
    @interp.register_bignumeral_interpretation("pnt_big", (interp, uninterp)),
  )
  // other functions with the same uid are rejected
  let interp2 : @interp.PrimTokenInterpreter[@bigint.BigInt] = (loc, n) => {
    interp(loc, n)
  }
  assert_true(
    pnt_is_user_error(() => {
      ignore(
        @interp.register_bignumeral_interpretation(
          "pnt_big",
          (interp2, uninterp),
        ),
      )
    }),
  )
  ignore(
    @interp.register_bignumeral_interpretation(
      "pnt_big",
      (interp2, uninterp),
      allow_overwrite=true,
    ),
  )
  let info = @interp.PrimTokenInterpInfo::Uid(uid)
  assert_eq(pnt_interp(info, "12"), "int:12")
  assert_eq(pnt_roundtrip(info, "12"), "12")
  // a non-integer number or a string has no interpretation
  let not_found = (p : @interp.PrimToken) => {
    ignore(@interp.do_interp(info, p)) catch {
      @library.NotFound => return true
      _ => return false
    }
    false
  }
  assert_true(not_found(pnt_num("1.5")))
  assert_true(not_found(String("a")))
  assert_true(@interp.can_interp(info, pnt_num("1")))
  assert_false(@interp.can_interp(info, String("a")))
  // string interpreters
  let sid = @interp.register_string_interpretation(
    "pnt_str",
    (
      (loc, s) => @lib.DAst::make(loc?, @pretyping.GlobConstrR::GVar(s)),
      g => {
        match g.get() {
          GVar(s) => Some(s)
          _ => None
        }
      },
    ),
  )
  let sinfo = @interp.PrimTokenInterpInfo::Uid(sid)
  assert_eq(pnt_show(@interp.do_interp(sinfo, String("abc"))), "var:abc")
  assert_eq(
    @interp.do_uninterp(
      print_float=false,
      sinfo,
      @lib.DAst::make(@pretyping.GlobConstrR::GVar("z")),
    ),
    Some(String("z")),
  )
  assert_true(@interp.can_interp(sinfo, String("a")))
  assert_false(@interp.can_interp(sinfo, pnt_num("1")))
  // substitution leaves the notations unchanged under the empty substitution
  let ninfo = pnt_numobj(TargetUInt(pnt_int_ty()), "pnt_uint_id", "pnt_uint_id")
  assert_eq(
    @interp.subst_prim_token_interp_info(@kernel.empty_subst, ninfo),
    ninfo,
  )
}

///|
test "primnotations: int63_of_pos_bigint" {
  assert_eq(@interp.int63_of_pos_bigint(5N), 5L)
  assert_eq(
    @interp.int63_of_pos_bigint(4611686018427387905N),
    4611686018427387905L,
  )
  // Uint63.of_int64 keeps the low 63 bits
  assert_eq(
    @interp.int63_of_pos_bigint(9223372036854775807N),
    0x7FFFFFFFFFFFFFFFL,
  )
}
