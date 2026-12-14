///|
/// A toy value type for exercising red_prim.
enum PrimredTV {
  TInt(Int64)
  TFloat(Double)
  TStr(Bytes)
  TArr(Int32, @kernel.Parray[PrimredTV], PrimredTV)
  TBool(Bool)
  TCarry(Bool, PrimredTV)
  TPair(PrimredTV, PrimredTV)
  TTag(String)
  TTy
}

///|
fn PrimredTV::show(self : PrimredTV) -> String {
  match self {
    TInt(i) => "int(\{i})"
    TFloat(f) => "float(\{@kernel.float64_to_string(f)})"
    TStr(s) => "str(\{s.length()})"
    TArr(l, t, ty) => {
      let (a, d) = t.to_array()
      let items = a.map(x => x.show())
      "arr[\{l}](\{items.join(";")}|\{d.show()}:\{ty.show()})"
    }
    TBool(b) => "bool(\{b})"
    TCarry(c, v) =>
      if c {
        "C1(" + v.show() + ")"
      } else {
        "C0(" + v.show() + ")"
      }
    TPair(a, b) => "(\{a.show()}, \{b.show()})"
    TTag(s) => s
    TTy => "ty"
  }
}

///|
let primred_t_entries : @kernel.NativeEntries[PrimredTV] = {
  get_int: e => {
    match e {
      TInt(i) => Some(i)
      _ => None
    }
  },
  get_float: e => {
    match e {
      TFloat(f) => Some(f)
      _ => None
    }
  },
  get_string: e => {
    match e {
      TStr(s) => Some(s)
      _ => None
    }
  },
  get_parray: e => {
    match e {
      TArr(l, t, _) => Some((l, t))
      _ => None
    }
  },
  trivial_lift: l => l == 0,
  lift: (l, e) => {
    match e {
      TInt(i) => TInt(i + l.to_int64() * 1000L)
      _ => e
    }
  },
  mk_int: (_, i) => TInt(i),
  mk_float: (_, f) => TFloat(f),
  mk_string: (_, s) => TStr(s),
  mk_bool: (_, b) => TBool(b),
  mk_carry: (_, c, v) => TCarry(c, v),
  mk_int_pair: (_, a, b) => TPair(a, b),
  mk_float_int_pair: (_, a, b) => TPair(a, b),
  mk_lt: _ => TTag("Lt"),
  mk_eq: _ => TTag("Eq"),
  mk_gt: _ => TTag("Gt"),
  mk_flt: _ => TTag("FLt"),
  mk_feq: _ => TTag("FEq"),
  mk_fgt: _ => TTag("FGt"),
  mk_fnot_comparable: _ => TTag("FNotComparable"),
  mk_pnormal: _ => TTag("PNormal"),
  mk_nnormal: _ => TTag("NNormal"),
  mk_psubn: _ => TTag("PSubn"),
  mk_nsubn: _ => TTag("NSubn"),
  mk_pzero: _ => TTag("PZero"),
  mk_nzero: _ => TTag("NZero"),
  mk_pinf: _ => TTag("PInf"),
  mk_ninf: _ => TTag("NInf"),
  mk_nan: _ => TTag("NaN"),
  mk_array: (_, _, t, ty) => TArr(0, t, ty),
}

///|
fn primred_t_red(op : @kernel.CPrimitive, args : Array[PrimredTV]) -> String {
  match
    @kernel.red_prim(
      primred_t_entries,
      @kernel.Env::empty(),
      op,
      @kernel.empty_instance,
      args,
    ) {
    Some(v) => v.show()
    None => "KO"
  }
}

///|
test "red_prim int63" {
  let max = 0x7FFFFFFFFFFFFFFFL
  assert_eq(primred_t_red(Int63add, [TInt(max), TInt(2L)]), "int(1)")
  assert_eq(primred_t_red(Int63addc, [TInt(max), TInt(2L)]), "C1(int(1))")
  assert_eq(primred_t_red(Int63addc, [TInt(1L), TInt(2L)]), "C0(int(3))")
  assert_eq(primred_t_red(Int63subc, [TInt(1L), TInt(2L)]), "C1(int(\{max}))")
  assert_eq(primred_t_red(Int63addCarryC, [TInt(max), TInt(0L)]), "C1(int(0))")
  assert_eq(
    primred_t_red(Int63subCarryC, [TInt(1L), TInt(1L)]),
    "C1(int(\{max}))",
  )
  assert_eq(primred_t_red(Int63subCarryC, [TInt(2L), TInt(1L)]), "C0(int(0))")
  assert_eq(
    primred_t_red(Int63mulc, [TInt(max), TInt(max)]),
    "(int(\{max - 1L}), int(1))",
  )
  assert_eq(
    primred_t_red(Int63diveucl, [TInt(7L), TInt(2L)]),
    "(int(3), int(1))",
  )
  assert_eq(
    primred_t_red(Int63div21, [TInt(1L), TInt(0L), TInt(2L)]),
    "(int(\{1L << 62}), int(0))",
  )
  assert_eq(
    primred_t_red(Int63addMulDiv, [TInt(1L), TInt(1L), TInt(1L << 62)]),
    "int(3)",
  )
  assert_eq(primred_t_red(Int63compare, [TInt(max), TInt(0L)]), "Gt")
  assert_eq(primred_t_red(Int63compares, [TInt(max), TInt(0L)]), "Lt")
  assert_eq(primred_t_red(Int63compares, [TInt(3L), TInt(3L)]), "Eq")
  assert_eq(primred_t_red(Int63lts, [TInt(max), TInt(0L)]), "bool(true)")
  assert_eq(primred_t_red(Int63head0, [TInt(0L)]), "int(63)")
  assert_eq(primred_t_red(Int63mods, [TInt(max - 6L), TInt(2L)]), "int(\{max})")
  // non-value arguments, and missing arguments
  assert_eq(primred_t_red(Int63add, [TInt(1L), TTy]), "KO")
  assert_eq(primred_t_red(Int63add, [TInt(1L)]), "KO")
}

///|
test "red_prim float64" {
  let nan = 0x7FF8000000000000L.reinterpret_as_double()
  assert_eq(
    primred_t_red(Float64compare, [TFloat(nan), TFloat(1.0)]),
    "FNotComparable",
  )
  assert_eq(primred_t_red(Float64compare, [TFloat(0.0), TFloat(-0.0)]), "FEq")
  assert_eq(
    primred_t_red(Float64equal, [TFloat(0.0), TFloat(-0.0)]),
    "bool(false)",
  )
  assert_eq(
    primred_t_red(Float64equal, [TFloat(nan), TFloat(nan)]),
    "bool(true)",
  )
  assert_eq(primred_t_red(Float64eq, [TFloat(nan), TFloat(nan)]), "bool(false)")
  assert_eq(primred_t_red(Float64classify, [TFloat(-0.0)]), "NZero")
  assert_eq(primred_t_red(Float64classify, [TFloat(1.0e-310)]), "PSubn")
  assert_eq(
    primred_t_red(Float64frshiftexp, [TFloat(1.0)]),
    "(float(0.5), int(2102))",
  )
  assert_eq(
    primred_t_red(Float64ldshiftexp, [TFloat(0.5), TInt(2102L)]),
    "float(1)",
  )
  assert_eq(primred_t_red(Float64ofUint63, [TInt(3L)]), "float(3)")
  assert_eq(
    primred_t_red(Float64normfr_mantissa, [TFloat(0.5)]),
    "int(\{1L << 52})",
  )
  assert_eq(
    primred_t_red(Float64next_up, [TFloat(1.0)]),
    "float(1.0000000000000002)",
  )
  assert_eq(
    primred_t_red(Float64add, [TFloat(0.1), TFloat(0.2)]),
    "float(0.30000000000000004)",
  )
  assert_eq(primred_t_red(Float64sqrt, [TInt(4L)]), "KO")
}

///|
test "red_prim string" {
  assert_eq(primred_t_red(Stringmake, [TInt(3L), TInt(65L)]), "str(3)")
  assert_eq(primred_t_red(Stringlength, [TStr(b"abcd")]), "int(4)")
  assert_eq(primred_t_red(Stringget, [TStr(b"abcd"), TInt(1L)]), "int(98)")
  assert_eq(
    primred_t_red(Stringsub, [TStr(b"abcd"), TInt(1L), TInt(9L)]),
    "str(3)",
  )
  assert_eq(primred_t_red(Stringcat, [TStr(b"ab"), TStr(b"c")]), "str(3)")
  assert_eq(primred_t_red(Stringcompare, [TStr(b"b"), TStr(b"abc")]), "Gt")
}

///|
test "red_prim array" {
  let mk = (l : Int32) => {
    TArr(l, @kernel.Parray::of_array([TInt(1L), TInt(2L)], TInt(0L)), TTy)
  }
  assert_eq(
    primred_t_red(Arraymake, [TTy, TInt(2L), TInt(5L)]),
    "arr[0](int(5);int(5)|int(5):ty)",
  )
  assert_eq(primred_t_red(Arrayget, [TTy, mk(0), TInt(1L)]), "int(2)")
  assert_eq(primred_t_red(Arrayget, [TTy, mk(1), TInt(1L)]), "int(1002)")
  assert_eq(primred_t_red(Arrayget, [TTy, mk(0), TInt(7L)]), "int(0)")
  assert_eq(primred_t_red(Arraydefault, [TTy, mk(2)]), "int(2000)")
  assert_eq(primred_t_red(Arraylength, [TTy, mk(3)]), "int(2)")
  assert_eq(
    primred_t_red(Arrayset, [TTy, mk(0), TInt(0L), TInt(9L)]),
    "arr[0](int(9);int(2)|int(0):ty)",
  )
  assert_eq(
    primred_t_red(Arrayset, [TTy, mk(1), TInt(0L), TInt(9L)]),
    "arr[0](int(9);int(1002)|int(1000):ty)",
  )
  assert_eq(
    primred_t_red(Arraycopy, [TTy, mk(1)]),
    "arr[0](int(1001);int(1002)|int(1000):ty)",
  )
  // persistence: setting does not change the original
  let a = mk(0)
  let _ = primred_t_red(Arrayset, [TTy, a, TInt(0L), TInt(9L)])
  assert_eq(primred_t_red(Arrayget, [TTy, a, TInt(0L)]), "int(1)")
  assert_eq(primred_t_red(Arrayget, [TTy, TTy, TInt(0L)]), "KO")
}

///|
fn primred_t_kn(s : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile({ ids: ["Test"], }), s)
}

///|
test "add_retroknowledge" {
  let env = @kernel.Env::empty()
  let int_c = primred_t_kn("int")
  let env = @kernel.add_retroknowledge(env, Register_type(PT_int63, int_c))
  assert_eq(@kernel.get_int_type(env), int_c)
  // registering the same constant again is fine
  let env = @kernel.add_retroknowledge(env, Register_type(PT_int63, int_c))
  // a different one is not
  let r = try {
    let _ = @kernel.add_retroknowledge(
      env,
      Register_type(PT_int63, primred_t_kn("int2")),
    )
    false
  } catch {
    IncompatTypes(PT_int63, _, _) => true
    _ => false
  }
  assert_true(r)
  let bool_ind : @kernel.Inductive = { mind: primred_t_kn("bool"), idx: 0, }
  let env = @kernel.add_retroknowledge(env, Register_ind(PIT_bool, bool_ind))
  let (t, f) = @kernel.get_bool_constructors(env)
  assert_eq(t.idx, 1)
  assert_eq(f.idx, 2)
  assert_eq(t.ind, bool_ind)
  let other : @kernel.Inductive = { mind: primred_t_kn("bool2"), idx: 0, }
  let r = try {
    let _ = @kernel.add_retroknowledge(env, Register_ind(PIT_bool, other))
    false
  } catch {
    IncompatInd(PIT_bool, _, _) => true
    _ => false
  }
  assert_true(r)
  let cmp_ind : @kernel.Inductive = {
    mind: primred_t_kn("comparison"),
    idx: 0,
  }
  let env = @kernel.add_retroknowledge(env, Register_ind(PIT_cmp, cmp_ind))
  assert_eq(@kernel.get_cmp_type(env), primred_t_kn("comparison"))
  let fc_ind : @kernel.Inductive = {
    mind: primred_t_kn("float_class"),
    idx: 0,
  }
  let env = @kernel.add_retroknowledge(env, Register_ind(PIT_f_class, fc_ind))
  let cs = @kernel.get_f_class_constructors(env)
  assert_eq(cs.length(), 9)
  assert_eq(cs[8].idx, 9)
}
