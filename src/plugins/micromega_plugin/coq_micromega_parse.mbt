// Port of src/coq_micromega.ml of the rocq-micromega-plugin package
// (continued; a copy of src/plugins/micromega/coq_micromega_parse.mbt): parsing and
// dumping of numbers, expressions and constraints, the environment of
// atoms and the expression parsers. See coq_micromega.mbt for the
// deviations.

///|
/// [exception ParseError]
priv suberror ParseError

///|
fn is_parse_error(e : Error) -> Bool {
  @lib.Loc::strip(e) is ParseError
}

///|
/// [EConstr.eq_constr sigma]
fn mm_eq(
  sigma : @engine.EvarMap,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Bool {
  @engine.eq_constr_e(sigma, c1, c2)
}

///|
/// [mkApp (c (), args)]: [args] are built (by the caller) before [c] is
/// forced, as OCaml evaluates the tuple right to left.
fn mm_app(
  c : () -> @kernel.Constr raise,
  args : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  @kernel.mk_app(c(), args)
}

///|
/// [get_left_construct sigma term]
fn get_left_construct(
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> (Int32, Array[@kernel.Constr]) raise {
  match @engine.kind(sigma, term) {
    Construct(c, _) => (c.idx, [])
    App(l, rst) =>
      match @engine.kind(sigma, l) {
        Construct(c, _) => (c.idx, rst)
        _ => raise ParseError
      }
    _ => raise ParseError
  }
}

///|
/// [parse_nat]
fn parse_nat(
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> @micromega_core.Nat raise {
  let (i, c) = get_left_construct(sigma, term)
  match i {
    1 => O
    2 => S(parse_nat(sigma, mm_arg(c, 0)))
    _ => raise ParseError
  }
}

///|
/// [c.(i)] ([Invalid_argument "index out of bounds"] as OCaml).
fn mm_arg(c : Array[@kernel.Constr], i : Int32) -> @kernel.Constr raise {
  if i < 0 || i >= c.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  c[i]
}

///|
/// [dump_nat]
fn dump_nat(x : @micromega_core.Nat) -> @kernel.Constr raise {
  match x {
    O => rocq_O()
    S(p) => {
      let a = dump_nat(p)
      mm_app(rocq_S, [a])
    }
  }
}

///|
/// [parse_positive]
fn parse_positive(
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> @micromega_core.Positive raise {
  let (i, c) = get_left_construct(sigma, term)
  match i {
    1 => XI(parse_positive(sigma, mm_arg(c, 0)))
    2 => XO(parse_positive(sigma, mm_arg(c, 0)))
    3 => XH
    _ => raise ParseError
  }
}

///|
/// [dump_positive]
fn dump_positive(x : @micromega_core.Positive) -> @kernel.Constr raise {
  match x {
    XH => rocq_xH()
    XO(p) => {
      let a = dump_positive(p)
      mm_app(rocq_xO, [a])
    }
    XI(p) => {
      let a = dump_positive(p)
      mm_app(rocq_xI, [a])
    }
  }
}

///|
/// [parse_n]
fn parse_n(
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> @micromega_core.N raise {
  let (i, c) = get_left_construct(sigma, term)
  match i {
    1 => N0
    2 => Npos(parse_positive(sigma, mm_arg(c, 0)))
    _ => raise ParseError
  }
}

///|
/// [dump_n]
fn dump_n(x : @micromega_core.N) -> @kernel.Constr raise {
  match x {
    N0 => rocq_N0()
    Npos(p) => {
      let a = dump_positive(p)
      mm_app(rocq_Npos, [a])
    }
  }
}

///|
/// [is_declared_term env evd t]: [t] is an instance of the typeclass
/// [DeclConstant.GT term].
fn is_declared_term(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  match @engine.kind(evd, t) {
    Const(_) | Construct(_) => {
      // restrict typeclass resolution to trivial cases
      let typ = @pretyping.get_type_of(env, evd, t)
      let goal = mm_app(rocq_DeclaredConstant, [typ, t])
      ignore(@tactics.resolve_one_typeclass(env, evd, goal)) catch {
        e if @lib.Loc::strip(e) is @clib.NotFound => return false
        e => raise e
      }
      true
    }
    _ => false
  }
}

///|
/// [is_ground_term]
fn is_ground_term(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  term : @kernel.Constr,
) -> Bool raise {
  match @engine.kind(evd, term) {
    App(c, args) => {
      if !is_declared_term(env, evd, c) {
        return false
      }
      for a in args {
        if !is_ground_term(env, evd, a) {
          return false
        }
      }
      true
    }
    Const(_) | Construct(_) => is_declared_term(env, evd, term)
    _ => false
  }
}

///|
/// [parse_z]
fn parse_z(
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> @micromega_core.Z raise {
  let (i, c) = get_left_construct(sigma, term)
  match i {
    1 => Z0
    2 => Zpos(parse_positive(sigma, mm_arg(c, 0)))
    3 => Zneg(parse_positive(sigma, mm_arg(c, 0)))
    _ => raise ParseError
  }
}

///|
/// [dump_z]
fn dump_z(x : @micromega_core.Z) -> @kernel.Constr raise {
  match x {
    Z0 => rocq_ZERO()
    Zpos(p) => {
      let a = dump_positive(p)
      mm_app(rocq_POS, [a])
    }
    Zneg(p) => {
      let a = dump_positive(p)
      mm_app(rocq_NEG, [a])
    }
  }
}

///|
/// [dump_q]
fn dump_q(q : @micromega_core.Q) -> @kernel.Constr raise {
  let d = dump_positive(q.qden)
  let n = dump_z(q.qnum)
  mm_app(rocq_Qmake, [n, d])
}

///|
/// [parse_q]
fn parse_q(
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> @micromega_core.Q raise {
  match @engine.kind(sigma, term) {
    App(c, args) =>
      if mm_eq(sigma, c, rocq_Qmake()) {
        // record fields are evaluated right to left
        let qden = parse_positive(sigma, mm_arg(args, 1))
        let qnum = parse_z(sigma, mm_arg(args, 0))
        { qnum, qden, }
      } else {
        raise ParseError
      }
    _ => raise ParseError
  }
}

///|
/// [pp_Rcst]
fn pp_rcst(o : StringBuilder, cst : @micromega_core.Rcst) -> Unit {
  match cst {
    C0 => o.write_string("C0")
    C1 => o.write_string("C1")
    CQ(_) => o.write_string("CQ _")
    CZ(z) => @micromega_core.McPrinter::pp_z(o, z)
    CPlus(x, y) => {
      o.write_string("(")
      pp_rcst(o, x)
      o.write_string(" + ")
      pp_rcst(o, y)
      o.write_string(")")
    }
    CMinus(x, y) => {
      o.write_string("(")
      pp_rcst(o, x)
      o.write_string(" - ")
      pp_rcst(o, y)
      o.write_string(")")
    }
    CMult(x, y) => {
      o.write_string("(")
      pp_rcst(o, x)
      o.write_string(" * ")
      pp_rcst(o, y)
      o.write_string(")")
    }
    CPow(x, _) => {
      o.write_string("(")
      pp_rcst(o, x)
      o.write_string(" ^ _)")
    }
    CInv(t) => {
      o.write_string("(/ ")
      pp_rcst(o, t)
      o.write_string(")")
    }
    COpp(t) => {
      o.write_string("(- ")
      pp_rcst(o, t)
      o.write_string(")")
    }
  }
}

///|
/// [dump_Rcst]
fn dump_rcst(cst : @micromega_core.Rcst) -> @kernel.Constr raise {
  match cst {
    C0 => rocq_C0()
    C1 => rocq_C1()
    CQ(q) => {
      let a = dump_q(q)
      mm_app(rocq_CQ, [a])
    }
    CZ(z) => {
      let a = dump_z(z)
      mm_app(rocq_CZ, [a])
    }
    CPlus(x, y) => {
      let b = dump_rcst(y)
      let a = dump_rcst(x)
      mm_app(rocq_CPlus, [a, b])
    }
    CMinus(x, y) => {
      let b = dump_rcst(y)
      let a = dump_rcst(x)
      mm_app(rocq_CMinus, [a, b])
    }
    CMult(x, y) => {
      let b = dump_rcst(y)
      let a = dump_rcst(x)
      mm_app(rocq_CMult, [a, b])
    }
    CPow(x, y) => {
      let b = match y {
        Inl(z) => {
          let z = dump_z(z)
          let n = rocq_nat()
          let t = rocq_Z()
          mm_app(rocq_Inl, [t, n, z])
        }
        Inr(n) => {
          let n = dump_nat(n)
          let nt = rocq_nat()
          let t = rocq_Z()
          mm_app(rocq_Inr, [t, nt, n])
        }
      }
      let a = dump_rcst(x)
      mm_app(rocq_CPow, [a, b])
    }
    CInv(t) => {
      let a = dump_rcst(t)
      mm_app(rocq_CInv, [a])
    }
    COpp(t) => {
      let a = dump_rcst(t)
      mm_app(rocq_COpp, [a])
    }
  }
}

///|
/// [dump_list typ dump_elt l]
fn[A] dump_list(
  typ : @kernel.Constr,
  dump_elt : (A) -> @kernel.Constr raise,
  l : @list.List[A],
) -> @kernel.Constr raise {
  match l {
    Empty => mm_app(rocq_nil, [typ])
    More(e, tail=l) => {
      let r = dump_list(typ, dump_elt, l)
      let x = dump_elt(e)
      mm_app(rocq_cons, [typ, x, r])
    }
  }
}

///|
/// [undump_var]
fn undump_var(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @micromega_core.Positive raise {
  parse_positive(sigma, t)
}

///|
/// [dump_var]
fn dump_var(x : @micromega_core.Positive) -> @kernel.Constr raise {
  dump_positive(x)
}

///|
/// [is c c'] of the undump functions
fn mm_is(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  cp : () -> @kernel.Constr raise,
) -> Bool raise {
  mm_eq(sigma, c, cp())
}

///|
/// [undump_expr undump_constant sigma e]
fn[C] undump_expr(
  undump_constant : (@engine.EvarMap, @kernel.Constr) -> C raise,
  sigma : @engine.EvarMap,
  e : @kernel.Constr,
) -> @micromega_core.PExpr[C] raise {
  let xundump = e => undump_expr(undump_constant, sigma, e)
  match @engine.kind(sigma, e) {
    App(c, [_, n]) if mm_is(sigma, c, rocq_PEX) => PEX(undump_var(sigma, n))
    App(c, [_, z]) if mm_is(sigma, c, rocq_PEc) =>
      PEc(undump_constant(sigma, z))
    App(c, [_, e1, e2]) if mm_is(sigma, c, rocq_PEadd) => {
      let b = xundump(e2)
      PEadd(xundump(e1), b)
    }
    App(c, [_, e1, e2]) if mm_is(sigma, c, rocq_PEsub) => {
      let b = xundump(e2)
      PEsub(xundump(e1), b)
    }
    App(c, [_, e]) if mm_is(sigma, c, rocq_PEopp) => PEopp(xundump(e))
    App(c, [_, e1, e2]) if mm_is(sigma, c, rocq_PEmul) => {
      let b = xundump(e2)
      PEmul(xundump(e1), b)
    }
    App(c, [_, e, n]) if mm_is(sigma, c, rocq_PEpow) => {
      let b = parse_n(sigma, n)
      PEpow(xundump(e), b)
    }
    _ => raise ParseError
  }
}

///|
/// [dump_expr typ dump_z e]
fn[C] dump_expr(
  typ : @kernel.Constr,
  dump_z : (C) -> @kernel.Constr raise,
  e : @micromega_core.PExpr[C],
) -> @kernel.Constr raise {
  let dump = e => dump_expr(typ, dump_z, e)
  match e {
    PEX(n) => {
      let a = dump_var(n)
      mm_app(rocq_PEX, [typ, a])
    }
    PEc(z) => {
      let a = dump_z(z)
      mm_app(rocq_PEc, [typ, a])
    }
    PEadd(e1, e2) => {
      let b = dump(e2)
      let a = dump(e1)
      mm_app(rocq_PEadd, [typ, a, b])
    }
    PEsub(e1, e2) => {
      let b = dump(e2)
      let a = dump(e1)
      mm_app(rocq_PEsub, [typ, a, b])
    }
    PEopp(e) => {
      let a = dump(e)
      mm_app(rocq_PEopp, [typ, a])
    }
    PEmul(e1, e2) => {
      let b = dump(e2)
      let a = dump(e1)
      mm_app(rocq_PEmul, [typ, a, b])
    }
    PEpow(e, n) => {
      let b = dump_n(n)
      let a = dump(e)
      mm_app(rocq_PEpow, [typ, a, b])
    }
  }
}

///|
/// [dump_pol typ dump_c e]
fn[C] dump_pol(
  typ : @kernel.Constr,
  dump_c : (C) -> @kernel.Constr raise,
  e : @micromega_core.Pol[C],
) -> @kernel.Constr raise {
  match e {
    Pc(n) => {
      let a = dump_c(n)
      mm_app(rocq_Pc, [typ, a])
    }
    Pinj(p, pol) => {
      let b = dump_pol(typ, dump_c, pol)
      let a = dump_positive(p)
      mm_app(rocq_Pinj, [typ, a, b])
    }
    PX(pol1, p, pol2) => {
      let c = dump_pol(typ, dump_c, pol2)
      let b = dump_positive(p)
      let a = dump_pol(typ, dump_c, pol1)
      mm_app(rocq_PX, [typ, a, b, c])
    }
  }
}

///|
/// [pp_clause_tag]
fn[C] pp_clause_tag(o : StringBuilder, f : McClause[C]) -> Unit {
  f.each(x => {
    let (_, (t, _)) = x
    o.write_string("(_ @")
    @micromega_core.Tag::pp(o, t)
    o.write_string(")")
  })
}

///|
/// [pp_cnf_tag]
fn[C] pp_cnf_tag(o : StringBuilder, f : McCnf[C]) -> Unit {
  f.each(l => {
    o.write_string("[")
    pp_clause_tag(o, l)
    o.write_string("]")
  })
}

///|
/// [dump_psatz typ dump_z e]
fn[C] dump_psatz(
  typ : () -> @kernel.Constr raise,
  dump_z : (C) -> @kernel.Constr raise,
  e : @micromega_core.Psatz[C],
) -> @kernel.Constr raise {
  let z = typ()
  dump_cone(z, dump_z, e)
}

///|
/// [dump_cone] (local to [dump_psatz])
fn[C] dump_cone(
  z : @kernel.Constr,
  dump_z : (C) -> @kernel.Constr raise,
  e : @micromega_core.Psatz[C],
) -> @kernel.Constr raise {
  let cone = e => dump_cone(z, dump_z, e)
  match e {
    PsatzLet(e1, e2) => {
      let b = cone(e2)
      let a = cone(e1)
      mm_app(rocq_PsatzLet, [z, a, b])
    }
    PsatzIn(n) => {
      let a = dump_nat(n)
      mm_app(rocq_PsatzIn, [z, a])
    }
    PsatzMulC(e, c) => {
      let b = cone(c)
      let a = dump_pol(z, dump_z, e)
      mm_app(rocq_PsatzMultC, [z, a, b])
    }
    PsatzSquare(e) => {
      let a = dump_pol(z, dump_z, e)
      mm_app(rocq_PsatzSquare, [z, a])
    }
    PsatzAdd(e1, e2) => {
      let b = cone(e2)
      let a = cone(e1)
      mm_app(rocq_PsatzAdd, [z, a, b])
    }
    PsatzMulE(e1, e2) => {
      let b = cone(e2)
      let a = cone(e1)
      mm_app(rocq_PsatzMulE, [z, a, b])
    }
    PsatzC(p) => {
      let a = dump_z(p)
      mm_app(rocq_PsatzC, [z, a])
    }
    PsatzZ => mm_app(rocq_PsatzZ, [z])
  }
}

///|
/// [undump_op]
fn undump_op(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @micromega_core.Op2 raise {
  let (i, _) = get_left_construct(sigma, c)
  match i {
    1 => OpEq
    2 => OpNEq
    3 => OpLe
    4 => OpGe
    5 => OpLt
    6 => OpGt
    _ => raise ParseError
  }
}

///|
/// [dump_op]
fn dump_op(o : @micromega_core.Op2) -> @kernel.Constr raise {
  match o {
    OpEq => rocq_OpEq()
    OpNEq => rocq_OpNEq()
    OpLe => rocq_OpLe()
    OpGe => rocq_OpGe()
    OpGt => rocq_OpGt()
    OpLt => rocq_OpLt()
  }
}

///|
/// [undump_cstr undump_constant sigma c]
fn[C] undump_cstr(
  undump_constant : (@engine.EvarMap, @kernel.Constr) -> C raise,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @micromega_core.Formula[C] raise {
  match @engine.kind(sigma, c) {
    App(c, [_, e1, o, e2]) if mm_is(sigma, c, rocq_Build) => {
      // record fields are evaluated right to left
      let frhs = undump_expr(undump_constant, sigma, e2)
      let fop = undump_op(sigma, o)
      let flhs = undump_expr(undump_constant, sigma, e1)
      { flhs, fop, frhs, }
    }
    _ => raise ParseError
  }
}

///|
/// [dump_cstr typ dump_constant f]
fn[C] dump_cstr(
  typ : @kernel.Constr,
  dump_constant : (C) -> @kernel.Constr raise,
  f : @micromega_core.Formula[C],
) -> @kernel.Constr raise {
  let e2 = dump_expr(typ, dump_constant, f.frhs)
  let o = dump_op(f.fop)
  let e1 = dump_expr(typ, dump_constant, f.flhs)
  mm_app(rocq_Build, [typ, e1, o, e2])
}

///|
/// [assoc_const sigma x l]
fn[A] assoc_const(
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  l : @list.List[(() -> @kernel.Constr raise, A)],
) -> A raise {
  for p in l {
    if mm_eq(sigma, x, (p.0)()) {
      return p.1
    }
  }
  raise ParseError
}

///|
/// [zop_table_prop]
fn zop_table_prop() -> @list.List[
  (() -> @kernel.Constr raise, @micromega_core.Op2),
] {
  @list.List([
    (rocq_Zgt, OpGt),
    (rocq_Zge, OpGe),
    (rocq_Zlt, OpLt),
    (rocq_Zle, OpLe),
  ])
}

///|
/// [zop_table_bool]
fn zop_table_bool() -> @list.List[
  (() -> @kernel.Constr raise, @micromega_core.Op2),
] {
  @list.List([
    (rocq_Zgtb, OpGt),
    (rocq_Zgeb, OpGe),
    (rocq_Zltb, OpLt),
    (rocq_Zleb, OpLe),
    (rocq_Zeqb, OpEq),
  ])
}

///|
/// [rop_table_prop]
fn rop_table_prop() -> @list.List[
  (() -> @kernel.Constr raise, @micromega_core.Op2),
] {
  @list.List([
    (rocq_Rgt, OpGt),
    (rocq_Rge, OpGe),
    (rocq_Rlt, OpLt),
    (rocq_Rle, OpLe),
  ])
}

///|
/// [rop_table_bool]
fn rop_table_bool() -> @list.List[
  (() -> @kernel.Constr raise, @micromega_core.Op2),
] {
  @list.List([])
}

///|
/// [qop_table_prop]
fn qop_table_prop() -> @list.List[
  (() -> @kernel.Constr raise, @micromega_core.Op2),
] {
  @list.List([(rocq_Qlt, OpLt), (rocq_Qle, OpLe), (rocq_Qeq, OpEq)])
}

///|
/// [qop_table_bool]
fn qop_table_bool() -> @list.List[
  (() -> @kernel.Constr raise, @micromega_core.Op2),
] {
  @list.List([])
}

///|
/// [type gl = Environ.env * Evd.evar_map]
priv struct McGl {
  env : @kernel.Env
  sigma : @engine.EvarMap
}

///|
/// [is_convertible env sigma t1 t2]
fn is_convertible(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool raise {
  @pretyping.is_conv(env, sigma, t1, t2)
}

///|
/// [parse_operator table_prop table_bool has_equality typ gl k (op, args)]
fn parse_operator(
  table_prop : @list.List[(() -> @kernel.Constr raise, @micromega_core.Op2)],
  table_bool : @list.List[(() -> @kernel.Constr raise, @micromega_core.Op2)],
  has_equality : Bool,
  typ : () -> @kernel.Constr raise,
  gl : McGl,
  k : @micromega_core.Kind,
  op : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> (@micromega_core.Op2, @kernel.Constr, @kernel.Constr) raise {
  let sigma = gl.sigma
  match args {
    [a1, a2] => {
      let o = assoc_const(
        sigma,
        op,
        match k {
          IsProp => table_prop
          IsBool => table_bool
        },
      )
      (o, a1, a2)
    }
    [ty, _, _] =>
      if has_equality &&
        mm_eq(sigma, op, rocq_eq()) &&
        is_convertible(gl.env, sigma, ty, typ()) {
        (OpEq, args[1], args[2])
      } else {
        raise ParseError
      }
    _ => raise ParseError
  }
}

///|
/// [parse_zop]
fn parse_zop(
  gl : McGl,
  k : @micromega_core.Kind,
  op : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> (@micromega_core.Op2, @kernel.Constr, @kernel.Constr) raise {
  parse_operator(
    zop_table_prop(),
    zop_table_bool(),
    true,
    rocq_Z,
    gl,
    k,
    op,
    args,
  )
}

///|
/// [parse_rop]
fn parse_rop(
  gl : McGl,
  k : @micromega_core.Kind,
  op : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> (@micromega_core.Op2, @kernel.Constr, @kernel.Constr) raise {
  parse_operator(
    rop_table_prop(),
    @list.List([]),
    true,
    rocq_R,
    gl,
    k,
    op,
    args,
  )
}

///|
/// [parse_qop] (upstream passes [rocq_R] as the type, unused since
/// [has_equality] is false)
fn parse_qop(
  gl : McGl,
  k : @micromega_core.Kind,
  op : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> (@micromega_core.Op2, @kernel.Constr, @kernel.Constr) raise {
  parse_operator(
    qop_table_prop(),
    @list.List([]),
    false,
    rocq_R,
    gl,
    k,
    op,
    args,
  )
}

///|
/// ['a op]
priv enum McOp[A] {
  Binop(
    (@micromega_core.PExpr[A], @micromega_core.PExpr[A]) -> @micromega_core.PExpr[
      A,
    ],
  )
  Opp
  Power
  Ukn(String)
}

///|
/// [assoc_ops sigma x l]
fn[A] assoc_ops(
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  l : @list.List[(() -> @kernel.Constr raise, McOp[A])],
) -> McOp[A] raise {
  for p in l {
    if mm_eq(sigma, x, (p.0)()) {
      return p.1
    }
  }
  Ukn("Oups")
}

///|
/// [evd_add_constraints] ([%%if rocq = "9.0" || rocq = "9.1"] ...
/// [%%else] [Evd.add_constraints] for this version of Rocq)
fn evd_add_constraints(
  sigma : @engine.EvarMap,
  csts : @engine.UnivProblemSet,
) -> @engine.EvarMap raise {
  sigma.add_constraints(csts)
}

///|
/// [Env.t]: a mapping from terms to indexes (the list), and the goal's
/// environment and evar map (updated by unification of universes).
priv struct McEnv {
  vars : @list.List[(@kernel.Constr, @micromega_core.Kind)]
  gl : McGl
}

///|
/// [Env.empty]
fn McEnv::empty(gl : McGl) -> McEnv {
  { vars: @list.List([]), gl, }
}

///|
/// [Env.eq_constr gl x y]: an updated [gl] if [x] and [y] can be unified.
fn McEnv::eq_constr(
  gl : McGl,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> McGl? raise {
  match @engine.eq_constr_universes_proj(gl.env, gl.sigma, x, y) {
    Some(csts) => {
      let csts = csts.force()
      let sigma = evd_add_constraints(gl.sigma, csts) catch {
        e if @lib.Loc::strip(e) is @kernel.UniverseInconsistency(_) =>
          return None
        e => raise e
      }
      Some({ env: gl.env, sigma, })
    }
    None => None
  }
}

///|
/// [add] (local to [Env.compute_rank_add])
fn mm_env_add(
  gl : McGl,
  vars : @list.List[(@kernel.Constr, @micromega_core.Kind)],
  n : Int32,
  v : @kernel.Constr,
  is_prop : @micromega_core.Kind,
) -> (McGl, @list.List[(@kernel.Constr, @micromega_core.Kind)], Int32) raise {
  match vars {
    Empty => (gl, @list.List([(v, is_prop)]), n)
    More((e, b), tail=l) =>
      match McEnv::eq_constr(gl, e, v) {
        Some(glp) => (glp, vars, n)
        None => {
          let (gl, lp, n) = mm_env_add(gl, l, n + 1, v, is_prop)
          (gl, lp.prepend((e, b)), n)
        }
      }
  }
}

///|
/// [Env.compute_rank_add env v is_prop]
fn McEnv::compute_rank_add(
  env : McEnv,
  v : @kernel.Constr,
  is_prop : @micromega_core.Kind,
) -> (McEnv, @micromega_core.Positive) raise {
  let (glp, varsp, n) = mm_env_add(env.gl, env.vars, 1, v, is_prop)
  ({ vars: varsp, gl: glp, }, @micromega_core.CamlToCoq::positive(n))
}

///|
/// [Env.get_rank env v]
fn McEnv::get_rank(env : McEnv, v : @kernel.Constr) -> Int32 raise {
  let gl = env.gl
  let mut n = 1
  for e in env.vars {
    match McEnv::eq_constr(gl, e.0, v) {
      Some(_) => return n
      None => n = n + 1
    }
  }
  raise @clib.InvalidArgument("get_rank")
}

///|
/// [Env.elements]
fn McEnv::elements(
  env : McEnv,
) -> @list.List[(@kernel.Constr, @micromega_core.Kind)] {
  env.vars
}

///|
/// [Env.pp (genv, sigma) env]
fn McEnv::pp(
  gl : McGl,
  env : @list.List[(@kernel.Constr, @micromega_core.Kind)],
) -> @lib.Pp raise {
  let ppl = []
  for i, x in env.to_array() {
    ppl.push(
      @lib.str("x") +
      @lib.int(i + 1) +
      @lib.str(":") +
      @printing.pr_econstr_env(gl.env, gl.sigma, x.0),
    )
  }
  ppl.rev_fold(init=@lib.str("\n"), (p, e) => e + @lib.str(" ; ") + p)
}

///|
/// [parse_expr gl parse_constant parse_exp ops_spec env term]
fn[C] parse_expr(
  gl : McGl,
  parse_constant : (McGl, @kernel.Constr) -> C raise,
  parse_exp : (@micromega_core.PExpr[C], @kernel.Constr) -> @micromega_core.PExpr[
    C,
  ] raise,
  ops_spec : @list.List[(() -> @kernel.Constr raise, McOp[C])],
  env : McEnv,
  term : @kernel.Constr,
) -> (@micromega_core.PExpr[C], McEnv) raise {
  if debug {
    @lib.Feedback::msg_debug(
      @lib.str("parse_expr: ") +
      @printing.pr_leconstr_env(gl.env, gl.sigma, term),
    )
  }
  mm_parse_expr(gl, parse_constant, parse_exp, ops_spec, env, term)
}

///|
/// [parse_variable] (local to [parse_expr])
fn[C] mm_parse_variable(
  env : McEnv,
  term : @kernel.Constr,
) -> (@micromega_core.PExpr[C], McEnv) raise {
  let (env, n) = McEnv::compute_rank_add(env, term, IsBool)
  (PEX(n), env)
}

///|
/// [parse_expr] (local recursive function of [parse_expr])
fn[C] mm_parse_expr(
  gl : McGl,
  parse_constant : (McGl, @kernel.Constr) -> C raise,
  parse_exp : (@micromega_core.PExpr[C], @kernel.Constr) -> @micromega_core.PExpr[
    C,
  ] raise,
  ops_spec : @list.List[(() -> @kernel.Constr raise, McOp[C])],
  env : McEnv,
  term : @kernel.Constr,
) -> (@micromega_core.PExpr[C], McEnv) raise {
  let sigma = gl.sigma
  let rec_ = (env, t) => {
    mm_parse_expr(gl, parse_constant, parse_exp, ops_spec, env, t)
  }
  let combine = (
    env,
    op : (@micromega_core.PExpr[C], @micromega_core.PExpr[C]) -> @micromega_core.PExpr[
      C,
    ],
    t1,
    t2,
  ) => {
    let (expr1, env) = rec_(env, t1)
    let (expr2, env) = rec_(env, t2)
    (op(expr1, expr2), env)
  }
  let c = parse_constant(gl, term) catch {
    e if is_parse_error(e) =>
      return match @engine.kind(sigma, term) {
        App(t, args) =>
          match @engine.kind(sigma, t) {
            Const(_) =>
              match assoc_ops(sigma, t, ops_spec) {
                Binop(f) => combine(env, f, mm_arg(args, 0), mm_arg(args, 1))
                Opp => {
                  let (expr, env) = rec_(env, mm_arg(args, 0))
                  (PEopp(expr), env)
                }
                Power => {
                  let r = try {
                    let (expr, env) = rec_(env, mm_arg(args, 0))
                    let power = parse_exp(expr, mm_arg(args, 1))
                    (power, env)
                  } catch {
                    e if is_parse_error(e) => {
                      // if the exponent is a variable
                      let (env, n) = McEnv::compute_rank_add(env, term, IsBool)
                      (PEX(n), env)
                    }
                    e => raise e
                  }
                  r
                }
                Ukn(s) => {
                  if debug {
                    println("unknown op: \{s}")
                  }
                  let (env, n) = McEnv::compute_rank_add(env, term, IsBool)
                  (PEX(n), env)
                }
              }
            _ => mm_parse_variable(env, term)
          }
        _ => mm_parse_variable(env, term)
      }
    e => raise e
  }
  (PEc(c), env)
}

///|
/// [zop_spec]
fn zop_spec() -> @list.List[
  (() -> @kernel.Constr raise, McOp[@micromega_core.Z]),
] {
  @list.List([
    (rocq_Zplus, Binop((x, y) => PEadd(x, y))),
    (rocq_Zminus, Binop((x, y) => PEsub(x, y))),
    (rocq_Zmult, Binop((x, y) => PEmul(x, y))),
    (rocq_Zopp, Opp),
    (rocq_Zpower, Power),
  ])
}

///|
/// [qop_spec]
fn qop_spec() -> @list.List[
  (() -> @kernel.Constr raise, McOp[@micromega_core.Q]),
] {
  @list.List([
    (rocq_Qplus, Binop((x, y) => PEadd(x, y))),
    (rocq_Qminus, Binop((x, y) => PEsub(x, y))),
    (rocq_Qmult, Binop((x, y) => PEmul(x, y))),
    (rocq_Qopp, Opp),
    (rocq_Qpower, Power),
  ])
}

///|
/// [rop_spec]
fn rop_spec() -> @list.List[
  (() -> @kernel.Constr raise, McOp[@micromega_core.Rcst]),
] {
  @list.List([
    (rocq_Rplus, Binop((x, y) => PEadd(x, y))),
    (rocq_Rminus, Binop((x, y) => PEsub(x, y))),
    (rocq_Rmult, Binop((x, y) => PEmul(x, y))),
    (rocq_Ropp, Opp),
    (rocq_Rpower, Power),
  ])
}

///|
/// [parse_more_constant parse gl t]: the reification of [t]; a ground term
/// is first reduced to normal form.
fn[C] parse_more_constant(
  parse : (McGl, @kernel.Constr) -> C raise,
  gl : McGl,
  t : @kernel.Constr,
) -> C raise {
  parse(gl, t) catch {
    e if is_parse_error(e) => {
      if debug {
        @lib.Feedback::msg_debug(@lib.str("try harder"))
      }
      if is_ground_term(gl.env, gl.sigma, t) {
        parse(gl, @tactics.cbv_vm(gl.env, gl.sigma, t))
      } else {
        raise ParseError
      }
    }
    e => raise e
  }
}

///|
/// [zconstant]
fn zconstant(gl : McGl, t : @kernel.Constr) -> @micromega_core.Z raise {
  parse_z(gl.sigma, t)
}

///|
/// [qconstant]
fn qconstant(gl : McGl, t : @kernel.Constr) -> @micromega_core.Q raise {
  parse_q(gl.sigma, t)
}

///|
/// [nconstant]
fn nconstant(gl : McGl, t : @kernel.Constr) -> @micromega_core.Nat raise {
  parse_nat(gl.sigma, t)
}

///|
/// [parse_zexpr gl]
fn parse_zexpr(
  gl : McGl,
  env : McEnv,
  t : @kernel.Constr,
) -> (@micromega_core.PExpr[@micromega_core.Z], McEnv) raise {
  parse_expr(
    gl,
    zconstant,
    (expr, x) => {
      let z = parse_zconstant(gl, x)
      match z {
        Zneg(_) => PEc(Z0)
        _ => PEpow(expr, @micromega_core.Z::to_n(z))
      }
    },
    zop_spec(),
    env,
    t,
  )
}

///|
/// [parse_zconstant gl e]
fn parse_zconstant(gl : McGl, e : @kernel.Constr) -> @micromega_core.Z raise {
  let (e, _) = parse_zexpr(gl, McEnv::empty(gl), e)
  match @micromega_core.zeval_const(e) {
    None => raise ParseError
    Some(z) => z
  }
}

///|
/// [rconst_assoc]
fn rconst_assoc() -> @list.List[
  (
    () -> @kernel.Constr raise,
    (@micromega_core.Rcst, @micromega_core.Rcst) -> @micromega_core.Rcst,
  ),
] {
  @list.List([
    (rocq_Rplus, (x, y) => CPlus(x, y)),
    (rocq_Rminus, (x, y) => CMinus(x, y)),
    (rocq_Rmult, (x, y) => CMult(x, y)),
  ])
}

///|
/// [rconstant] (local recursive function)
fn mm_rconstant(gl : McGl, term : @kernel.Constr) -> @micromega_core.Rcst raise {
  let sigma = gl.sigma
  match @engine.kind(sigma, term) {
    Const(_) =>
      if mm_eq(sigma, term, rocq_R0()) {
        C0
      } else if mm_eq(sigma, term, rocq_R1()) {
        C1
      } else {
        raise ParseError
      }
    App(op, args) =>
      try {
        // the evaluation order is important in the following
        let f = assoc_const(sigma, op, rconst_assoc())
        let a = mm_rconstant(gl, mm_arg(args, 0))
        let b = mm_rconstant(gl, mm_arg(args, 1))
        f(a, b)
      } catch {
        e if is_parse_error(e) =>
          if mm_eq(sigma, op, rocq_Rinv()) {
            let arg = mm_rconstant(gl, mm_arg(args, 0))
            if @micromega_core.qeq_bool(@micromega_core.q_of_rcst(arg), {
                qnum: Z0,
                qden: XH,
              }) {
              raise ParseError // This is a division by zero -- no semantics
            } else {
              CInv(arg)
            }
          } else if mm_eq(sigma, op, rocq_Rpower()) {
            let n = parse_more_constant(nconstant, gl, mm_arg(args, 1))
            CPow(mm_rconstant(gl, mm_arg(args, 0)), Inr(n))
          } else if mm_eq(sigma, op, rocq_IQR()) {
            CQ(qconstant(gl, mm_arg(args, 0)))
          } else if mm_eq(sigma, op, rocq_IZR()) {
            CZ(parse_more_constant(zconstant, gl, mm_arg(args, 0)))
          } else {
            raise ParseError
          }
        e => raise e
      }
    _ => raise ParseError
  }
}

///|
/// [rconstant gl term]
fn rconstant(gl : McGl, term : @kernel.Constr) -> @micromega_core.Rcst raise {
  if debug {
    @lib.Feedback::msg_debug(
      @lib.str("rconstant: ") +
      @printing.pr_leconstr_env(gl.env, gl.sigma, term) +
      @lib.fnl(),
    )
  }
  let res = mm_rconstant(gl, term)
  if debug {
    let o = StringBuilder()
    pp_rcst(o, res)
    println("rconstant -> \{o.to_string()}")
  }
  res
}

///|
/// [parse_qexpr gl]
fn parse_qexpr(
  gl : McGl,
  env : McEnv,
  t : @kernel.Constr,
) -> (@micromega_core.PExpr[@micromega_core.Q], McEnv) raise {
  parse_expr(
    gl,
    qconstant,
    (expr, x) => {
      let exp = zconstant(gl, x)
      match exp {
        Zneg(_) =>
          match expr {
            PEc(q) => PEc(@micromega_core.qpower(q, exp))
            _ => raise ParseError
          }
        _ => {
          let exp = @micromega_core.Z::to_n(exp)
          PEpow(expr, exp)
        }
      }
    },
    qop_spec(),
    env,
    t,
  )
}

///|
/// [parse_rexpr gl]
fn parse_rexpr(
  gl : McGl,
  env : McEnv,
  t : @kernel.Constr,
) -> (@micromega_core.PExpr[@micromega_core.Rcst], McEnv) raise {
  parse_expr(
    gl,
    rconstant,
    (expr, x) => {
      let exp = @micromega_core.N::of_nat(parse_nat(gl.sigma, x))
      PEpow(expr, exp)
    },
    rop_spec(),
    env,
    t,
  )
}

///|
/// [parse_arith parse_op parse_expr k env cstr gl]
fn[C] parse_arith(
  parse_op : (McGl, @micromega_core.Kind, @kernel.Constr, Array[@kernel.Constr]) -> (
    @micromega_core.Op2,
    @kernel.Constr,
    @kernel.Constr,
  ) raise,
  parse_expr : (McGl, McEnv, @kernel.Constr) -> (
    @micromega_core.PExpr[C],
    McEnv,
  ) raise,
  k : @micromega_core.Kind,
  env : McEnv,
  cstr : @kernel.Constr,
  gl : McGl,
) -> (@micromega_core.Formula[C], McEnv) raise {
  if debug {
    @lib.Feedback::msg_debug(
      @lib.str("parse_arith: ") +
      @printing.pr_leconstr_env(gl.env, gl.sigma, cstr) +
      @lib.fnl(),
    )
  }
  match @engine.kind(gl.sigma, cstr) {
    App(op, args) => {
      let (op, lhs, rhs) = parse_op(gl, k, op, args)
      let (e1, env) = parse_expr(gl, env, lhs)
      let (e2, env) = parse_expr(gl, env, rhs)
      ({ flhs: e1, fop: op, frhs: e2, }, env)
    }
    _ => raise Failure("error : parse_arith(2)")
  }
}

///|
/// [parse_zarith]
fn parse_zarith(
  k : @micromega_core.Kind,
  env : McEnv,
  cstr : @kernel.Constr,
  gl : McGl,
) -> (@micromega_core.Formula[@micromega_core.Z], McEnv) raise {
  parse_arith(parse_zop, parse_zexpr, k, env, cstr, gl)
}

///|
/// [parse_qarith]
fn parse_qarith(
  k : @micromega_core.Kind,
  env : McEnv,
  cstr : @kernel.Constr,
  gl : McGl,
) -> (@micromega_core.Formula[@micromega_core.Q], McEnv) raise {
  parse_arith(parse_qop, parse_qexpr, k, env, cstr, gl)
}

///|
/// [parse_rarith]
fn parse_rarith(
  k : @micromega_core.Kind,
  env : McEnv,
  cstr : @kernel.Constr,
  gl : McGl,
) -> (@micromega_core.Formula[@micromega_core.Rcst], McEnv) raise {
  parse_arith(parse_rop, parse_rexpr, k, env, cstr, gl)
}
