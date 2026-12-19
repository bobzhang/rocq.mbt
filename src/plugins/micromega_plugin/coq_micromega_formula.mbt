// Port of src/coq_micromega.ml of the rocq-micromega-plugin package
// (continued; a copy of src/plugins/micromega/coq_micromega_formula.mbt): parsing and
// dumping of formulas, construction of the arithmetic goal
// ([make_goal_of_formula]), the varmap and proof-term dumpers, the
// domain specifications and [micromega_order_change]. See
// coq_micromega.mbt for the deviations.

///|
/// [mkformula_binary b g term f1 f2]
fn[C] mkformula_binary(
  b : @micromega_core.Kind,
  g : (McFormula[C], McFormula[C]) -> McFormula[C],
  term : @kernel.Constr,
  f1 : McFormula[C],
  f2 : McFormula[C],
) -> McFormula[C] {
  match (f1, f2) {
    (X(_, _), X(_, _)) => X(b, term)
    _ => g(f1, f2)
  }
}

///|
/// [is_prop env sigma term]
fn is_prop(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> Bool raise {
  let sort = @pretyping.get_sort_of(env, sigma, term)
  @engine.ESorts::is_prop(sigma, sort)
}

///|
/// [formula_op]
priv struct FormulaOp {
  op_impl : @kernel.Constr? // only for booleans
  op_and : @kernel.Constr
  op_or : @kernel.Constr
  op_iff : @kernel.Constr
  op_not : @kernel.Constr
  op_tt : @kernel.Constr
  op_ff : @kernel.Constr
}

///|
/// [prop_op ()] (record fields are evaluated right to left)
fn prop_op() -> FormulaOp raise {
  let op_ff = rocq_False()
  let op_tt = rocq_True()
  let op_not = rocq_not()
  let op_iff = rocq_iff()
  let op_or = rocq_or()
  let op_and = rocq_and()
  { op_impl: None, op_and, op_or, op_iff, op_not, op_tt, op_ff, }
}

///|
/// [bool_op ()]
fn bool_op() -> FormulaOp raise {
  let op_ff = rocq_false()
  let op_tt = rocq_true()
  let op_not = rocq_negb()
  let op_iff = rocq_eqb()
  let op_or = rocq_orb()
  let op_and = rocq_andb()
  let op_impl = Some(rocq_implb())
  { op_impl, op_and, op_or, op_iff, op_not, op_tt, op_ff, }
}

///|
/// [is_implb sigma l o]
fn is_implb(
  sigma : @engine.EvarMap,
  l : @kernel.Constr,
  o : @kernel.Constr?,
) -> Bool {
  match o {
    None => false
    Some(c) => mm_eq(sigma, l, c)
  }
}

///|
/// [parse_formula (genv, sigma) parse_atom env tg term]
fn[C] parse_formula(
  gl : McGl,
  parse_atom : (@micromega_core.Kind, McEnv, @kernel.Constr, McGl) -> (
    @micromega_core.Formula[C],
    McEnv,
  ) raise,
  env : McEnv,
  tg : Int32,
  term : @kernel.Constr,
) -> (McFormula[C], McEnv, Int32) raise {
  let prop_op = prop_op()
  let bool_op = bool_op()
  let eq = rocq_eq()
  let bool = rocq_bool()
  let ctx : FormulaCtx[C] = { gl, parse_atom, bool_op, eq, bool, }
  xparse_formula(ctx, prop_op, IsProp, env, tg, term)
}

///|
/// The context of [xparse_formula] (local to [parse_formula]).
priv struct FormulaCtx[C] {
  gl : McGl
  parse_atom : (@micromega_core.Kind, McEnv, @kernel.Constr, McGl) -> (
    @micromega_core.Formula[C],
    McEnv,
  ) raise
  bool_op : FormulaOp
  eq : @kernel.Constr
  bool : @kernel.Constr
}

///|
/// [parse_atom b env tg t] (local to [parse_formula])
fn[C] mm_parse_atom(
  ctx : FormulaCtx[C],
  b : @micromega_core.Kind,
  env : McEnv,
  tg : Int32,
  t : @kernel.Constr,
) -> (McFormula[C], McEnv, Int32) raise {
  let (at, env) = (ctx.parse_atom)(b, env, t, ctx.gl) catch {
    e if is_parse_error(e) => return (X(b, t), env, tg)
    e => raise e
  }
  (A(b, at, (tg, t)), env, @micromega_core.Tag::next(tg))
}

///|
/// [xparse_formula op k env tg term] (local to [parse_formula])
fn[C] xparse_formula(
  ctx : FormulaCtx[C],
  op : FormulaOp,
  k : @micromega_core.Kind,
  env : McEnv,
  tg : Int32,
  term : @kernel.Constr,
) -> (McFormula[C], McEnv, Int32) raise {
  let sigma = ctx.gl.sigma
  let binary = (
    op : FormulaOp,
    k : @micromega_core.Kind,
    a : @kernel.Constr,
    b : @kernel.Constr,
  ) => {
    let (f, env, tg) = xparse_formula(ctx, op, k, env, tg, a)
    let (g, env, tg) = xparse_formula(ctx, op, k, env, tg, b)
    (f, g, env, tg)
  }
  match @engine.kind(sigma, term) {
    App(l, rst) =>
      match rst {
        [a, b] if is_implb(sigma, l, op.op_impl) => {
          let (f, g, env, tg) = binary(op, k, a, b)
          (
            mkformula_binary(k, (f1, f2) => IMPL(k, f1, None, f2), term, f, g),
            env,
            tg,
          )
        }
        [a, b] if mm_eq(sigma, l, op.op_and) => {
          let (f, g, env, tg) = binary(op, k, a, b)
          (mkformula_binary(k, (f1, f2) => AND(k, f1, f2), term, f, g), env, tg)
        }
        [a, b] if mm_eq(sigma, l, op.op_or) => {
          let (f, g, env, tg) = binary(op, k, a, b)
          (mkformula_binary(k, (f1, f2) => OR(k, f1, f2), term, f, g), env, tg)
        }
        [a, b] if mm_eq(sigma, l, op.op_iff) => {
          let (f, g, env, tg) = binary(op, k, a, b)
          (mkformula_binary(k, (f1, f2) => IFF(k, f1, f2), term, f, g), env, tg)
        }
        [ty, a, b] if mm_eq(sigma, l, ctx.eq) &&
          is_convertible(ctx.gl.env, sigma, ty, ctx.bool) => {
          let (f, g, env, tg) = binary(ctx.bool_op, IsBool, a, b)
          (
            mkformula_binary(IsProp, (f1, f2) => EQ(f1, f2), term, f, g),
            env,
            tg,
          )
        }
        [a] if mm_eq(sigma, l, op.op_not) => {
          let (f, env, tg) = xparse_formula(ctx, op, k, env, tg, a)
          (NOT(k, f), env, tg)
        }
        _ => mm_parse_atom(ctx, k, env, tg, term)
      }
    Prod(typ, a, b) if kind_is_prop(k) &&
      (typ.name is Anonymous || @engine.Vars::noccurn(sigma, 1, b)) => {
      let (f, env, tg) = xparse_formula(ctx, op, k, env, tg, a)
      let (g, env, tg) = xparse_formula(ctx, op, k, env, tg, b)
      (
        mkformula_binary(
          IsProp,
          (f1, f2) => IMPL(IsProp, f1, None, f2),
          term,
          f,
          g,
        ),
        env,
        tg,
      )
    }
    _ =>
      if mm_eq(sigma, term, op.op_tt) {
        (TT(k), env, tg)
      } else if mm_eq(sigma, term, op.op_ff) {
        (FF(k), env, tg)
      } else {
        (X(k, term), env, tg)
      }
  }
}

///|
/// [undump_kind sigma k]
fn undump_kind(
  sigma : @engine.EvarMap,
  k : @kernel.Constr,
) -> @micromega_core.Kind raise {
  if mm_eq(sigma, k, rocq_IsProp()) {
    IsProp
  } else {
    IsBool
  }
}

///|
/// [dump_kind k]
fn dump_kind(k : @micromega_core.Kind) -> @kernel.Constr raise {
  match k {
    IsProp => rocq_IsProp()
    IsBool => rocq_IsBool()
  }
}

///|
/// [undump_formula undump_atom tg sigma f]
fn[C] undump_formula(
  undump_atom : (@engine.EvarMap, @kernel.Constr) -> @micromega_core.Formula[C] raise,
  tg : (Int32, @kernel.Constr),
  sigma : @engine.EvarMap,
  f : @kernel.Constr,
) -> McFormula[C] raise {
  let xundump = f => undump_formula(undump_atom, tg, sigma, f)
  let kind = k => undump_kind(sigma, k)
  match @engine.kind(sigma, f) {
    App(c, [_, _, _, _, k]) if mm_is(sigma, c, rocq_TT) => TT(kind(k))
    App(c, [_, _, _, _, k]) if mm_is(sigma, c, rocq_FF) => FF(kind(k))
    App(c, [_, _, _, _, k, f1, f2]) if mm_is(sigma, c, rocq_AND) => {
      let b = xundump(f2)
      let a = xundump(f1)
      AND(kind(k), a, b)
    }
    App(c, [_, _, _, _, k, f1, f2]) if mm_is(sigma, c, rocq_OR) => {
      let b = xundump(f2)
      let a = xundump(f1)
      OR(kind(k), a, b)
    }
    App(c, [_, _, _, _, k, f1, _, f2]) if mm_is(sigma, c, rocq_IMPL) => {
      let b = xundump(f2)
      let a = xundump(f1)
      IMPL(kind(k), a, None, b)
    }
    App(c, [_, _, _, _, k, f]) if mm_is(sigma, c, rocq_NOT) => {
      let a = xundump(f)
      NOT(kind(k), a)
    }
    App(c, [_, _, _, _, k, f1, f2]) if mm_is(sigma, c, rocq_IFF) => {
      let b = xundump(f2)
      let a = xundump(f1)
      IFF(kind(k), a, b)
    }
    App(c, [_, _, _, _, f1, f2]) if mm_is(sigma, c, rocq_EQ) => {
      let b = xundump(f2)
      let a = xundump(f1)
      EQ(a, b)
    }
    App(c, [_, _, _, _, k, x, _]) if mm_is(sigma, c, rocq_Atom) => {
      let a = undump_atom(sigma, x)
      A(kind(k), a, tg)
    }
    App(c, [_, _, _, _, k, x]) if mm_is(sigma, c, rocq_X) => X(kind(k), x)
    _ => raise ParseError
  }
}

///|
/// [dump_formula typ dump_atom f]
fn[C] dump_formula(
  typ : @kernel.Constr,
  dump_atom : (@micromega_core.Formula[C]) -> @kernel.Constr raise,
  f : McFormula[C],
) -> @kernel.Constr raise {
  // [app_ctor c args]: the arguments (built by the caller) first, then the
  // list [typ :: rocq_eKind () :: rocq_unit () :: rocq_unit () :: args]
  // (right to left), then [c ()]
  let app_ctor = (c : () -> @kernel.Constr raise, args : Array[@kernel.Constr]) => {
    let u2 = rocq_unit()
    let u1 = rocq_unit()
    let ek = rocq_eKind()
    mm_app(c, [typ, ek, u1, u2, ..args])
  }
  let xdump = f => dump_formula(typ, dump_atom, f)
  match f {
    TT(k) => app_ctor(rocq_TT, [dump_kind(k)])
    FF(k) => app_ctor(rocq_FF, [dump_kind(k)])
    AND(k, x, y) => {
      let b = xdump(y)
      let a = xdump(x)
      app_ctor(rocq_AND, [dump_kind(k), a, b])
    }
    OR(k, x, y) => {
      let b = xdump(y)
      let a = xdump(x)
      app_ctor(rocq_OR, [dump_kind(k), a, b])
    }
    IMPL(k, x, _, y) => {
      let b = xdump(y)
      let u = rocq_unit()
      let n = mm_app(rocq_None, [u])
      let a = xdump(x)
      app_ctor(rocq_IMPL, [dump_kind(k), a, n, b])
    }
    NOT(k, x) => {
      let a = xdump(x)
      app_ctor(rocq_NOT, [dump_kind(k), a])
    }
    IFF(k, x, y) => {
      let b = xdump(y)
      let a = xdump(x)
      app_ctor(rocq_IFF, [dump_kind(k), a, b])
    }
    EQ(x, y) => {
      let b = xdump(y)
      let a = xdump(x)
      app_ctor(rocq_EQ, [a, b])
    }
    A(k, x, _) => {
      let tt = rocq_tt()
      let a = dump_atom(x)
      app_ctor(rocq_Atom, [dump_kind(k), a, tt])
    }
    X(k, t) => app_ctor(rocq_X, [dump_kind(k), t])
  }
}

///|
/// [prop_env_of_formula gl form]
fn[C] prop_env_of_formula(gl : McGl, form : McFormula[C]) -> McEnv raise {
  fn doit(env : McEnv, f : McFormula[C]) -> McEnv raise {
    match f {
      TT(_) | FF(_) | A(_, _, _) => env
      X(b, t) => McEnv::compute_rank_add(env, t, b).0
      AND(_, f1, f2) | OR(_, f1, f2) | IMPL(_, f1, _, f2) | IFF(_, f1, f2) =>
        doit(doit(env, f1), f2)
      NOT(_, f) => doit(env, f)
      EQ(f1, f2) => doit(doit(env, f1), f2)
    }
  }

  doit(McEnv::empty(gl), form)
}

///|
/// [vars_of_expr] (local to [var_env_of_formula])
fn[C] vars_of_expr(
  e : @micromega_core.PExpr[C],
) -> @sorted_set.SortedSet[Int32] {
  match e {
    PEX(n) => @sorted_set.singleton(@micromega_core.CoqToCaml::positive(n))
    PEc(_) => @sorted_set.SortedSet::empty()
    PEadd(e1, e2) | PEmul(e1, e2) | PEsub(e1, e2) =>
      vars_of_expr(e1).union(vars_of_expr(e2))
    PEopp(e) | PEpow(e, _) => vars_of_expr(e)
  }
}

///|
/// [var_env_of_formula form]
fn[C] var_env_of_formula(form : McFormula[C]) -> @sorted_set.SortedSet[Int32] {
  match form {
    TT(_) | FF(_) | X(_) => @sorted_set.SortedSet::empty()
    A(_, a, _) => vars_of_expr(a.flhs).union(vars_of_expr(a.frhs))
    AND(_, f1, f2)
    | OR(_, f1, f2)
    | IMPL(_, f1, _, f2)
    | IFF(_, f1, f2)
    | EQ(f1, f2) => var_env_of_formula(f1).union(var_env_of_formula(f2))
    NOT(_, f) => var_env_of_formula(f)
  }
}

///|
/// ['cst dump_expr] ('cst is the type of the syntactic constants)
priv struct DumpExpr[C] {
  interp_typ : @kernel.Constr
  dump_cst : (C) -> @kernel.Constr raise
  dump_add : @kernel.Constr
  dump_sub : @kernel.Constr
  dump_opp : @kernel.Constr
  dump_mul : @kernel.Constr
  dump_pow : @kernel.Constr
  dump_pow_arg : (@micromega_core.N) -> @kernel.Constr raise
  dump_op_prop : @list.List[(@micromega_core.Op2, @kernel.Constr)]
  dump_op_bool : @list.List[(@micromega_core.Op2, @kernel.Constr)]
}

///|
/// [List.map (fun (x, y) -> (y, x ())) table]
fn mm_dump_ops(
  table : @list.List[(() -> @kernel.Constr raise, @micromega_core.Op2)],
) -> @list.List[(@micromega_core.Op2, @kernel.Constr)] raise {
  match table {
    Empty => @list.List([])
    More((x, y), tail=l) => {
      // List.map applies [f] to the head first
      let c = x()
      mm_dump_ops(l).prepend((y, c))
    }
  }
}

///|
/// [dump_zexpr ()]
fn dump_zexpr() -> DumpExpr[@micromega_core.Z] raise {
  let dump_op_bool = mm_dump_ops(zop_table_bool())
  let dump_op_prop = mm_dump_ops(zop_table_prop())
  let dump_pow = rocq_Zpower()
  let dump_mul = rocq_Zmult()
  let dump_opp = rocq_Zopp()
  let dump_sub = rocq_Zminus()
  let dump_add = rocq_Zplus()
  let interp_typ = rocq_Z()
  {
    interp_typ,
    dump_cst: dump_z,
    dump_add,
    dump_sub,
    dump_opp,
    dump_mul,
    dump_pow,
    dump_pow_arg: n => {
      dump_z(@micromega_core.CamlToCoq::z(@micromega_core.CoqToCaml::n(n)))
    },
    dump_op_prop,
    dump_op_bool,
  }
}

///|
/// [dump_qexpr ()]
fn dump_qexpr() -> DumpExpr[@micromega_core.Q] raise {
  let dump_op_bool = mm_dump_ops(qop_table_bool())
  let dump_op_prop = mm_dump_ops(qop_table_prop())
  let dump_pow = rocq_Qpower()
  let dump_mul = rocq_Qmult()
  let dump_opp = rocq_Qopp()
  let dump_sub = rocq_Qminus()
  let dump_add = rocq_Qplus()
  let interp_typ = rocq_Q()
  {
    interp_typ,
    dump_cst: dump_q,
    dump_add,
    dump_sub,
    dump_opp,
    dump_mul,
    dump_pow,
    dump_pow_arg: n => {
      dump_z(@micromega_core.CamlToCoq::z(@micromega_core.CoqToCaml::n(n)))
    },
    dump_op_prop,
    dump_op_bool,
  }
}

///|
/// [dump_Rcst_as_R cst]
fn dump_rcst_as_r(cst : @micromega_core.Rcst) -> @kernel.Constr raise {
  match cst {
    C0 => rocq_R0()
    C1 => rocq_R1()
    CQ(q) => {
      let a = dump_q(q)
      mm_app(rocq_IQR, [a])
    }
    CZ(z) => {
      let a = dump_z(z)
      mm_app(rocq_IZR, [a])
    }
    CPlus(x, y) => {
      let b = dump_rcst_as_r(y)
      let a = dump_rcst_as_r(x)
      mm_app(rocq_Rplus, [a, b])
    }
    CMinus(x, y) => {
      let b = dump_rcst_as_r(y)
      let a = dump_rcst_as_r(x)
      mm_app(rocq_Rminus, [a, b])
    }
    CMult(x, y) => {
      let b = dump_rcst_as_r(y)
      let a = dump_rcst_as_r(x)
      mm_app(rocq_Rmult, [a, b])
    }
    CPow(x, y) =>
      match y {
        Inl(z) => {
          let b = dump_z(z)
          let a = dump_rcst_as_r(x)
          mm_app(rocq_powerZR, [a, b])
        }
        Inr(n) => {
          let b = dump_nat(n)
          let a = dump_rcst_as_r(x)
          mm_app(rocq_Rpower, [a, b])
        }
      }
    CInv(t) => {
      let a = dump_rcst_as_r(t)
      mm_app(rocq_Rinv, [a])
    }
    COpp(t) => {
      let a = dump_rcst_as_r(t)
      mm_app(rocq_Ropp, [a])
    }
  }
}

///|
/// [dump_rexpr ()]
fn dump_rexpr() -> DumpExpr[@micromega_core.Rcst] raise {
  let dump_op_bool = mm_dump_ops(rop_table_bool())
  let dump_op_prop = mm_dump_ops(rop_table_prop())
  let dump_pow = rocq_Rpower()
  let dump_mul = rocq_Rmult()
  let dump_opp = rocq_Ropp()
  let dump_sub = rocq_Rminus()
  let dump_add = rocq_Rplus()
  let interp_typ = rocq_R()
  {
    interp_typ,
    dump_cst: dump_rcst_as_r,
    dump_add,
    dump_sub,
    dump_opp,
    dump_mul,
    dump_pow,
    dump_pow_arg: n => {
      dump_nat(@micromega_core.CamlToCoq::nat(@micromega_core.CoqToCaml::n(n)))
    },
    dump_op_prop,
    dump_op_bool,
  }
}

///|
/// [prodn n env b]
fn prodn(
  n : Int32,
  env : @list.List[(@kernel.Name, @kernel.Constr)],
  b : @kernel.Constr,
) -> @kernel.Constr {
  match (n, env) {
    (0, _) => b
    (n, More((v, t), tail=l)) =>
      prodn(
        n - 1,
        l,
        @engine.mk_prod(
          { name: v, relevance: @engine.ERelevance::relevant(), },
          t,
          b,
        ),
      )
    _ => abort("Assert_failure coq_micromega.ml: prodn")
  }
}

///|
/// [eKind k]
fn ekind(k : @micromega_core.Kind) -> @kernel.Constr raise {
  match k {
    IsProp => @engine.mk_prop
    IsBool => rocq_bool()
  }
}

///|
/// [List.assoc x l] on integers
fn mm_assoc_int(x : Int32, l : @list.List[(Int32, Int32)]) -> Int32 raise {
  for p in l {
    if p.0 == x {
      return p.1
    }
  }
  raise @clib.NotFound
}

///|
/// [make_goal_of_formula gl dexpr form]: a goal where all the variables and
/// propositions of the formula are quantified, the propositions and the
/// variables introduced (in order), the positions of the variables, and
/// the formula where the propositions are replaced by the variables
/// [__pi].
fn[C] make_goal_of_formula(
  gl : McGl,
  dexpr : DumpExpr[C],
  form : McFormula[C],
) -> (
  @kernel.Constr,
  @list.List[(String, @kernel.Constr)],
  @list.List[(String, Int32)],
  McFormula[C],
) raise {
  let vars_idx = @list.List(
    var_env_of_formula(form).to_array().mapi((i, v) => (v, i + 1)),
  )
  let props = prop_env_of_formula(gl, form)
  let fresh_var = (str : String, i : Int32) => str + i.to_string()
  let fresh_prop = (str : String, i : Int32) => str + i.to_string()
  let vars_n = vars_idx.map(p => (fresh_var("__x", p.1), dexpr.interp_typ))
  let props_n = @list.List(
    McEnv::elements(props)
    .to_array()
    .mapi((i, p) => (fresh_prop("__p", i + 1), p.1)),
  )
  let props_n = {
    let a = []
    for p in props_n {
      a.push((p.0, ekind(p.1)))
    }
    @list.List(a)
  }
  let var_name_pos = {
    let mut acc = @list.List([])
    for p in vars_idx.zip(vars_n) {
      let ((idx, _), (id, _)) = p
      acc = acc.prepend((id, idx))
    }
    acc
  }
  let gctx : GoalCtx[C] = { dexpr, vars_idx, props, }
  let nb_vars = vars_n.length()
  let nb_props = props_n.length()
  let subst_prop = (p : @kernel.Constr) => {
    let idx = McEnv::get_rank(props, p)
    @engine.mk_var("__p\{idx}")
  }
  // [Mc.mapX] cannot raise: the error of [subst_prop] is re-raised after
  let err : Ref[Error?] = Ref(None)
  let formp = @micromega_core.map_x(
    (_, p) => {
      subst_prop(p) catch {
        e => {
          if err.val is None {
            err.val = Some(e)
          }
          p
        }
      }
    },
    IsProp,
    form,
  )
  if err.val is Some(e) {
    raise e
  }
  let body = xdump_prop(gctx, vars_n.length(), 0, form)
  (
    prodn(
      nb_props,
      props_n.map(p => (@kernel.Name::Name(p.0), p.1)),
      prodn(nb_vars, vars_n.map(p => (@kernel.Name::Name(p.0), p.1)), body),
    ),
    props_n.rev(),
    var_name_pos,
    formp,
  )
}

///|
/// The context of the local functions of [make_goal_of_formula].
priv struct GoalCtx[C] {
  dexpr : DumpExpr[C]
  vars_idx : @list.List[(Int32, Int32)]
  props : McEnv
}

///|
/// [dump_expr i e] (local to [make_goal_of_formula])
fn[C] goal_dump_expr(
  g : GoalCtx[C],
  i : Int32,
  e : @micromega_core.PExpr[C],
) -> @kernel.Constr raise {
  let d = g.dexpr
  let rec_ = e => goal_dump_expr(g, i, e)
  match e {
    PEX(n) =>
      @engine.mk_rel(
        i + mm_assoc_int(@micromega_core.CoqToCaml::positive(n), g.vars_idx),
      )
    PEc(z) => (d.dump_cst)(z)
    PEadd(e1, e2) => {
      let b = rec_(e2)
      let a = rec_(e1)
      @kernel.mk_app(d.dump_add, [a, b])
    }
    PEsub(e1, e2) => {
      let b = rec_(e2)
      let a = rec_(e1)
      @kernel.mk_app(d.dump_sub, [a, b])
    }
    PEopp(e) => @kernel.mk_app(d.dump_opp, [rec_(e)])
    PEmul(e1, e2) => {
      let b = rec_(e2)
      let a = rec_(e1)
      @kernel.mk_app(d.dump_mul, [a, b])
    }
    PEpow(e, n) => {
      let b = (d.dump_pow_arg)(n)
      let a = rec_(e)
      @kernel.mk_app(d.dump_pow, [a, b])
    }
  }
}

///|
/// [List.assoc op table]
fn mm_assoc_op(
  op : @micromega_core.Op2,
  l : @list.List[(@micromega_core.Op2, @kernel.Constr)],
) -> @kernel.Constr? {
  for p in l {
    if p.0 == op {
      return Some(p.1)
    }
  }
  None
}

///|
/// [mkop_prop] / [mkop_bool] (local to [make_goal_of_formula])
fn[C] goal_mkop(
  g : GoalCtx[C],
  table : @list.List[(@micromega_core.Op2, @kernel.Constr)],
  op : @micromega_core.Op2,
  e1 : @kernel.Constr,
  e2 : @kernel.Constr,
) -> @kernel.Constr raise {
  match mm_assoc_op(op, table) {
    Some(c) => @kernel.mk_app(c, [e1, e2])
    None => mm_app(rocq_eq, [g.dexpr.interp_typ, e1, e2])
  }
}

///|
/// [dump_cstr_prop] / [dump_cstr_bool] (local to [make_goal_of_formula])
fn[C] goal_dump_cstr(
  g : GoalCtx[C],
  table : @list.List[(@micromega_core.Op2, @kernel.Constr)],
  i : Int32,
  f : @micromega_core.Formula[C],
) -> @kernel.Constr raise {
  // OCaml evaluates the arguments of [mkop] right to left
  let e2 = goal_dump_expr(g, i, f.frhs)
  let e1 = goal_dump_expr(g, i, f.flhs)
  goal_mkop(g, table, f.fop, e1, e2)
}

///|
/// [xdump_prop pi xi f] (local to [make_goal_of_formula])
fn[C] xdump_prop(
  g : GoalCtx[C],
  pi : Int32,
  xi : Int32,
  f : McFormula[C],
) -> @kernel.Constr raise {
  match f {
    TT(_) => rocq_True()
    FF(_) => rocq_False()
    AND(_, x, y) => {
      let b = xdump_prop(g, pi, xi, y)
      let a = xdump_prop(g, pi, xi, x)
      mm_app(rocq_and, [a, b])
    }
    OR(_, x, y) => {
      let b = xdump_prop(g, pi, xi, y)
      let a = xdump_prop(g, pi, xi, x)
      mm_app(rocq_or, [a, b])
    }
    IFF(_, x, y) => {
      let b = xdump_prop(g, pi, xi, y)
      let a = xdump_prop(g, pi, xi, x)
      mm_app(rocq_iff, [a, b])
    }
    IMPL(_, x, _, y) => {
      let b = xdump_prop(g, pi + 1, xi + 1, y)
      let a = xdump_prop(g, pi, xi, x)
      @engine.mk_arrow(a, @engine.ERelevance::relevant(), b)
    }
    NOT(_, x) => {
      let b = rocq_False()
      let a = xdump_prop(g, pi, xi, x)
      @engine.mk_arrow(a, @engine.ERelevance::relevant(), b)
    }
    EQ(x, y) => {
      let b = xdump_bool(g, pi, xi, y)
      let a = xdump_bool(g, pi, xi, x)
      let t = rocq_bool()
      mm_app(rocq_eq, [t, a, b])
    }
    A(_, x, _) => goal_dump_cstr(g, g.dexpr.dump_op_prop, xi, x)
    X(_, t) => {
      let idx = McEnv::get_rank(g.props, t)
      @engine.mk_rel(pi + idx)
    }
  }
}

///|
/// [xdump_bool pi xi f] (local to [make_goal_of_formula])
fn[C] xdump_bool(
  g : GoalCtx[C],
  pi : Int32,
  xi : Int32,
  f : McFormula[C],
) -> @kernel.Constr raise {
  match f {
    TT(_) => rocq_true()
    FF(_) => rocq_false()
    AND(_, x, y) => {
      let b = xdump_bool(g, pi, xi, y)
      let a = xdump_bool(g, pi, xi, x)
      mm_app(rocq_andb, [a, b])
    }
    OR(_, x, y) => {
      let b = xdump_bool(g, pi, xi, y)
      let a = xdump_bool(g, pi, xi, x)
      mm_app(rocq_orb, [a, b])
    }
    IFF(_, x, y) => {
      let b = xdump_bool(g, pi, xi, y)
      let a = xdump_bool(g, pi, xi, x)
      mm_app(rocq_eqb, [a, b])
    }
    IMPL(_, x, _, y) => {
      let b = xdump_bool(g, pi, xi, y)
      let a = xdump_bool(g, pi, xi, x)
      mm_app(rocq_implb, [a, b])
    }
    NOT(_, x) => {
      let a = xdump_bool(g, pi, xi, x)
      mm_app(rocq_negb, [a])
    }
    EQ(_, _) => abort("Assert_failure coq_micromega.ml: xdump_bool")
    A(_, x, _) => goal_dump_cstr(g, g.dexpr.dump_op_bool, xi, x)
    X(_, t) => {
      let idx = McEnv::get_rank(g.props, t)
      @engine.mk_rel(pi + idx)
    }
  }
}

///|
/// [set sigma l concl]: rebuild [concl] prefixed by the let-ins of [l]
/// (the first binding innermost).
fn set(
  sigma : @engine.EvarMap,
  l : @list.List[(String, @kernel.Constr, @kernel.Constr)],
  concl : @kernel.Constr,
) -> @kernel.Constr {
  let mut acc = concl
  for e in l {
    let (name, expr, typ) = e
    acc = @engine.mk_named_letin(
      sigma,
      name,
      @engine.ERelevance::relevant(),
      expr,
      typ,
      acc,
    )
  }
  acc
}

///|
/// [dump_varmap typ m]
fn dump_varmap(
  typ : @kernel.Constr,
  m : @micromega_core.VarMap[@kernel.Constr],
) -> @kernel.Constr raise {
  match m {
    Empty => mm_app(rocq_Empty, [typ])
    Elt(v) => mm_app(rocq_Elt, [typ, v])
    Branch(l, o, r) => {
      let b = dump_varmap(typ, r)
      let a = dump_varmap(typ, l)
      mm_app(rocq_Branch, [typ, a, o, b])
    }
  }
}

///|
/// [vm_of_list env]
fn vm_of_list(
  env : @list.List[(@kernel.Constr, Int32)],
) -> @micromega_core.VarMap[@kernel.Constr] {
  match env {
    Empty => Empty
    More((d, _), ..) =>
      env.fold(init=Empty, (vm, ci) => {
        @micromega_core.vm_add(
          d,
          @micromega_core.CamlToCoq::positive(ci.1),
          ci.0,
          vm,
        )
      })
  }
}

///|
/// [dump_proof_term] (the recursive function)
fn dump_proof_term_rec(t : @micromega_core.ZArithProof) -> @kernel.Constr raise {
  match t {
    DoneProof => rocq_doneProof()
    RatProof(cone, rst) => {
      let b = dump_proof_term_rec(rst)
      let a = dump_psatz(rocq_Z, dump_z, cone)
      mm_app(rocq_ratProof, [a, b])
    }
    CutProof(cone, prf) => {
      let b = dump_proof_term_rec(prf)
      let a = dump_psatz(rocq_Z, dump_z, cone)
      mm_app(rocq_cutProof, [a, b])
    }
    SplitProof(p, prf1, prf2) => {
      let c = dump_proof_term_rec(prf2)
      let b = dump_proof_term_rec(prf1)
      let a = dump_pol(rocq_Z(), dump_z, p)
      mm_app(rocq_splitProof, [a, b, c])
    }
    EnumProof(c1, c2, prfs) => {
      let c = dump_list(rocq_proofTerm(), dump_proof_term_rec, prfs)
      let b = dump_psatz(rocq_Z, dump_z, c2)
      let a = dump_psatz(rocq_Z, dump_z, c1)
      mm_app(rocq_enumProof, [a, b, c])
    }
    ExProof(p, prf) => {
      let b = dump_proof_term_rec(prf)
      let a = dump_positive(p)
      mm_app(rocq_ExProof, [a, b])
    }
  }
}

///|
/// [size_of_psatz]
fn[C] size_of_psatz(p : @micromega_core.Psatz[C]) -> Int32 {
  match p {
    PsatzIn(_) => 1
    PsatzSquare(_) => 1
    PsatzMulC(_, p) => 1 + size_of_psatz(p)
    PsatzLet(p1, p2) | PsatzMulE(p1, p2) | PsatzAdd(p1, p2) =>
      size_of_psatz(p1) + size_of_psatz(p2)
    PsatzC(_) => 1
    PsatzZ => 1
  }
}

///|
/// [size_of_pf]
fn size_of_pf(p : @micromega_core.ZArithProof) -> Int32 {
  match p {
    DoneProof => 1
    RatProof(p, a) => size_of_pf(a) + size_of_psatz(p)
    CutProof(p, a) => size_of_pf(a) + size_of_psatz(p)
    SplitProof(_, p1, p2) => size_of_pf(p1) + size_of_pf(p2)
    EnumProof(p1, p2, l) =>
      size_of_psatz(p1) +
      size_of_psatz(p2) +
      l.fold(init=0, (acc, p) => size_of_pf(p) + acc)
    ExProof(_, a) => size_of_pf(a) + 1
  }
}

///|
/// [dump_proof_term t]
fn dump_proof_term(t : @micromega_core.ZArithProof) -> @kernel.Constr raise {
  if debug {
    println("dump_proof_term \{size_of_pf(t)}")
  }
  dump_proof_term_rec(t)
}

///|
/// [pp_q o q]
fn pp_q(o : StringBuilder, q : @micromega_core.Q) -> Unit {
  @micromega_core.McPrinter::pp_z(o, q.qnum)
  o.write_string("/")
  @micromega_core.McPrinter::pp_positive(o, q.qden)
}

///|
/// [parse_hyps (genv, sigma) parse_arith env tg hyps]
fn[C] parse_hyps(
  gl : McGl,
  parse_arith : (@micromega_core.Kind, McEnv, @kernel.Constr, McGl) -> (
    @micromega_core.Formula[C],
    McEnv,
  ) raise,
  env : McEnv,
  tg : Int32,
  hyps : @list.List[@kernel.NamedDecl],
) -> (@list.List[(String, McFormula[C])], McEnv, Int32) raise {
  match hyps {
    Empty => (@list.List([]), env, tg)
    More(decl, tail=l) => {
      let i = decl.id()
      let t = decl.get_type()
      let (lhyps, env, tg) = parse_hyps(gl, parse_arith, env, tg, l)
      if is_prop(gl.env, gl.sigma, t) {
        let (c, env, tg) = parse_formula(gl, parse_arith, env, tg, t) catch {
          e if is_parse_error(e) => return (lhyps, env, tg)
          e => raise e
        }
        (lhyps.prepend((i, c)), env, tg)
      } else {
        (lhyps, env, tg)
      }
    }
  }
}

///|
/// [parse_goal gl parse_arith env hyps term]
fn[C] parse_goal(
  gl : McGl,
  parse_arith : (@micromega_core.Kind, McEnv, @kernel.Constr, McGl) -> (
    @micromega_core.Formula[C],
    McEnv,
  ) raise,
  env : McEnv,
  hyps : @list.List[@kernel.NamedDecl],
  term : @kernel.Constr,
) -> (@list.List[(String, McFormula[C])], McFormula[C], McEnv) raise {
  let (f, env, tg) = parse_formula(
    gl,
    parse_arith,
    env,
    @micromega_core.Tag::from(0),
    term,
  )
  let (lhyps, env, _) = parse_hyps(gl, parse_arith, env, tg, hyps)
  (lhyps, f, env)
}

///|
/// [('synt_c, 'prf) domain_spec]: the theory-dependent proof values.
priv struct DomainSpec[C, Prf] {
  /// the type of the interpretation domain - Z, Q, R
  typ : @kernel.Constr
  /// the type of the syntactic coeffs - Z, Q, Rcst
  coeff : @kernel.Constr
  dump_coeff : (C) -> @kernel.Constr raise
  undump_coeff : (@engine.EvarMap, @kernel.Constr) -> C raise
  proof_typ : @kernel.Constr
  dump_proof : (Prf) -> @kernel.Constr raise
  coeff_eq : (C, C) -> Bool
}

///|
/// [zz_domain_spec ()]
fn zz_domain_spec() -> DomainSpec[
  @micromega_core.Z,
  @micromega_core.ZArithProof,
] raise {
  let proof_typ = rocq_proofTerm()
  let coeff = rocq_Z()
  let typ = rocq_Z()
  {
    typ,
    coeff,
    dump_coeff: dump_z,
    undump_coeff: parse_z,
    proof_typ,
    dump_proof: dump_proof_term,
    coeff_eq: @micromega_core.Z::eqb,
  }
}

///|
/// [qq_domain_spec ()]
fn qq_domain_spec() -> DomainSpec[
  @micromega_core.Q,
  @micromega_core.Psatz[@micromega_core.Q],
] raise {
  let proof_typ = rocq_QWitness()
  let coeff = rocq_Q()
  let typ = rocq_Q()
  {
    typ,
    coeff,
    dump_coeff: dump_q,
    undump_coeff: parse_q,
    proof_typ,
    dump_proof: p => dump_psatz(rocq_Q, dump_q, p),
    coeff_eq: @micromega_core.qeq_bool,
  }
}

///|
/// [max_tag f]
fn[C] max_tag(f : McFormula[C]) -> Int32 {
  1 +
  @micromega_core.Tag::to_int(
    @micromega_core.fold_a(
      (t1, t2 : (Int32, @kernel.Constr)) => @micromega_core.Tag::max(t1, t2.0),
      IsProp,
      f,
      @micromega_core.Tag::from(0),
    ),
  )
}

///|
/// [micromega_order_change spec cert cert_typ env ff]: instantiate the
/// current goal with a Micromega formula, a varmap, and a witness.
fn[C, Prf] micromega_order_change(
  spec : DomainSpec[C, Prf],
  cert : @kernel.Constr,
  cert_typ : @kernel.Constr,
  env : @list.List[(@kernel.Constr, Int32)],
  ff : McFormula[C],
) -> @engine.Tactic[Unit] raise {
  let formula_typ = mm_app(rocq_Cstr, [spec.coeff])
  let ff = dump_formula(
    formula_typ,
    f => dump_cstr(spec.coeff, spec.dump_coeff, f),
    ff,
  )
  let vm = dump_varmap(spec.typ, vm_of_list(env))
  // todo : directly generate the proof term - or generalize before conversion?
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    // the list is built right to left
    let wit = ("__wit", cert, cert_typ)
    let varmap = ("__varmap", vm, mm_app(rocq_VarMap, [spec.typ]))
    let ip = rocq_IsProp()
    let fft = ("__ff", ff, mm_app(rocq_Formula, [formula_typ, ip]))
    @tactics.tcl_thenlist(
      @list.List([
        @tactics.change_concl(set(sigma, @list.List([fft, varmap, wit]), concl)),
      ]),
    )
  })
}
