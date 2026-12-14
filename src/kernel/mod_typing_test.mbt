///|
fn mt_mp(s : String) -> @kernel.ModPath {
  MPfile({ ids: [s], })
}

///|
fn mt_kn(mp : @kernel.ModPath, l : String) -> @kernel.Constr {
  @kernel.mk_const(@kernel.KerPair::make2(mp, l))
}

///|
fn mt_cb(
  ty : @kernel.Constr,
  body : @kernel.ConstantDef,
) -> @kernel.ConstantBody {
  {
    const_hyps: @list.List([]),
    const_univ_hyps: @kernel.empty_instance,
    const_aliasing: None,
    const_body: body,
    const_type: ty,
    const_relevance: Relevant,
    const_universes: Monomorphic,
    const_inline_code: false,
    const_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
    const_def_height: None,
  }
}

///|
fn mt_param(ty : @kernel.Constr) -> @kernel.StructureFieldBody {
  SFBconst(mt_cb(ty, Undef(None)))
}

///|
fn mt_def(
  ty : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.StructureFieldBody {
  SFBconst(mt_cb(ty, Def(c)))
}

///|
fn mt_state(env : @kernel.Env) -> @kernel.SubtypingState[@kernel.UGraph] {
  (env.universes(), @kernel.checked_universes)
}

///|
/// The body of constant [l] in a non-functor signature, if any.
fn mt_field_body(
  sign : @kernel.ModuleSignature,
  l : String,
) -> @kernel.ConstantDef? {
  guard sign is NoFunctor(struc) else { return None }
  for field in struc {
    if field is (l2, SFBconst(cb)) && l2 == l {
      return Some(cb.const_body)
    }
  }
  None
}

///|
/// A short description of a module typing error.
fn mt_error_kind(e : Error) -> String {
  match e {
    @kernel.ModuleTypingError(SignatureMismatch(_, l, why)) =>
      match why {
        NotConvertibleTypeField(_) => "type:" + l
        NotConvertibleBodyField(_) => "body:" + l
        _ => "mismatch:" + l
      }
    @kernel.ModuleTypingError(LabelMissing(l, _)) => "missing:" + l
    @kernel.ModuleTypingError(IncorrectWithConstraint(l, why)) =>
      match why {
        WithSignatureMismatch(NotConvertibleTypeField(_)) => "with-type:" + l
        WithSignatureMismatch(NotConvertibleBodyField(_)) => "with-body:" + l
        _ => "with:" + l
      }
    @kernel.ModuleTypingError(NoSuchLabel(l, _)) => "nolabel:" + l
    @kernel.ModuleTypingError(NotAFunctor) => "notafunctor"
    @kernel.ModuleTypingError(_) => "other"
    _ => "unexpected"
  }
}

///|
/// Environment: module M := struct p : Prop. q : Prop. s : Set end,
/// module type T := sig c : Prop end.
fn mt_env() -> @kernel.Env raise {
  let m = mt_mp("M")
  let mb = @kernel.make_module_body(
    NoFunctor([
      ("p", mt_param(@kernel.mk_prop)),
      ("q", mt_param(@kernel.mk_prop)),
      ("s", mt_param(@kernel.mk_set)),
    ]),
    @kernel.empty_delta_resolver(m),
  )
  let env = @kernel.add_module(m, mb, @kernel.Env::empty())
  let t = mt_mp("T")
  env.add_modtype(
    t,
    @kernel.make_module_type(
      NoFunctor([("c", mt_param(@kernel.mk_prop))]),
      @kernel.empty_delta_resolver(t),
    ),
  )
}

///|
test "finalize an interactive structure against a module type" {
  let env = mt_env()
  let n = mt_mp("N")
  let m = mt_mp("M")
  // Module N : T. Definition c : Prop := M.p. End N.
  let struc : @kernel.StructureBody = [
    ("c", mt_def(@kernel.mk_prop, mt_kn(m, "p"))),
    ("d", mt_param(@kernel.mk_set)),
  ]
  let reso = @kernel.empty_delta_resolver(n)
  let env1 = @kernel.add_structure(n, struc, reso, env)
  let (mb, _) = @kernel.finalize_module(
    mt_state(env1),
    env1,
    n,
    (NoFunctor(struc), reso),
    Some((([], MEident(mt_mp("T"))), None)),
  )
  // the signature is the one of T, the implementation is kept
  assert_true(mb.mod_type_alg == Some(MENoFunctor(MEident(mt_mp("T")))))
  assert_true(mt_field_body(mb.mod_type, "c") is Some(Undef(None)))
  assert_true(mt_field_body(mb.mod_type, "d") is None)
  assert_true(@kernel.mod_expr(mb) is Struct(_, [_, _]))
  // without signature: a FullStruct module
  let (mb2, _) = @kernel.finalize_module(
    mt_state(env1),
    env1,
    n,
    (NoFunctor(struc), reso),
    None,
  )
  assert_true(@kernel.mod_expr(mb2) is FullStruct)
  // Module N : T. Definition c : Set := M.s. End N. fails
  let bad : @kernel.StructureBody = [
    ("c", mt_def(@kernel.mk_set, mt_kn(m, "s"))),
  ]
  let env2 = @kernel.add_structure(n, bad, reso, env)
  let r = try
    @kernel.finalize_module(
      mt_state(env2),
      env2,
      n,
      (NoFunctor(bad), reso),
      Some((([], MEident(mt_mp("T"))), None)),
    )
    |> ignore
  catch {
    e => mt_error_kind(e)
  } noraise {
    _ => "ok"
  }
  assert_eq(r, "type:c")
}

///|
test "module alias" {
  let env = mt_env()
  let m = mt_mp("M")
  let n = mt_mp("N")
  let ((mb, delta), _) = @kernel.translate_module(
    mt_state(env),
    env,
    n,
    None,
    MExpr([], MEident(m), None),
  )
  assert_true(@kernel.mod_expr(mb) is Algebraic(MENoFunctor(MEident(_))))
  assert_true(mb.mod_type_alg is None)
  guard delta is Some(delta) else { fail("expected a global delta") }
  assert_true(@kernel.mp_is_alias(delta, n))
  assert_eq(
    @kernel.kn_of_delta(delta, @kernel.KerName::make(n, "p")),
    @kernel.KerName::make(m, "p"),
  )
  // the alias can be added: its fields are added under their user names,
  // with the fields of M as canonical names
  let env = @kernel.add_module(n, mb, env)
  assert_true(env.mem_constant(@kernel.KerPair::make2(n, "p")))
  assert_eq(
    env.lookup_constant_canonical(@kernel.KerPair::make2(n, "p")),
    @kernel.KerName::make(m, "p"),
  )
  // Module N' : T := M fails: M has no field c
  let r = try
    @kernel.translate_module(
      mt_state(env),
      env,
      mt_mp("N2"),
      None,
      MExpr([], MEident(m), Some(MEident(mt_mp("T")))),
    )
    |> ignore
  catch {
    e => mt_error_kind(e)
  } noraise {
    _ => "ok"
  }
  assert_eq(r, "missing:c")
}

///|
test "functor and application" {
  let env = mt_env()
  let dp : @kernel.DirPath = { ids: ["Top"], }
  let x = @kernel.MBId::make(dp, "X")
  let mpx = @kernel.mp_bound(x)
  let t = mt_mp("T")
  // Declare Module F : functor (X : T) -> sig b : Prop := X.c end
  // is built by hand as a module body: F := functor (X : T) -> struct
  // b : Prop := X.c end.
  let f = mt_mp("F")
  let (xt, _) = @kernel.translate_modtype(
    mt_state(env),
    env,
    mpx,
    None,
    ([], MEident(t)),
  )
  let fb = @kernel.make_module_body(
    MoreFunctor(
      x,
      xt,
      NoFunctor([("b", mt_def(@kernel.mk_prop, mt_kn(mpx, "c")))]),
    ),
    @kernel.empty_delta_resolver(f),
  )
  let env = @kernel.add_module(f, fb, env)
  // A := struct c : Prop := M.p end
  let a = mt_mp("A")
  let m = mt_mp("M")
  let ab = @kernel.make_module_body(
    NoFunctor([("c", mt_def(@kernel.mk_prop, mt_kn(m, "p")))]),
    @kernel.empty_delta_resolver(a),
  )
  let env = @kernel.add_module(a, ab, env)
  // Module R := F A.
  let r = mt_mp("R")
  let ((rb, _), _) = @kernel.translate_module(
    mt_state(env),
    env,
    r,
    None,
    MExpr([], MEapply(MEident(f), a), None),
  )
  // the argument is substituted for X in the result
  assert_true(
    mt_field_body(rb.mod_type, "b") is Some(Def(c)) && c == mt_kn(a, "c"),
  )
  assert_true(
    @kernel.mod_expr(rb) is Algebraic(MENoFunctor(MEapply(MEident(_), _))),
  )
  // F M fails: M has no field c
  let err = try
    @kernel.translate_module(
      mt_state(env),
      env,
      mt_mp("R2"),
      None,
      MExpr([], MEapply(MEident(f), m), None),
    )
    |> ignore
  catch {
    e => mt_error_kind(e)
  } noraise {
    _ => "ok"
  }
  assert_eq(err, "missing:c")
  // A A fails: A is not a functor
  let err = try
    @kernel.translate_module(
      mt_state(env),
      env,
      mt_mp("R3"),
      None,
      MExpr([], MEapply(MEident(a), a), None),
    )
    |> ignore
  catch {
    e => mt_error_kind(e)
  } noraise {
    _ => "ok"
  }
  assert_eq(err, "notafunctor")
  // Module type FT (Y : T) := T: a functor type
  let y = @kernel.MBId::make(dp, "Y")
  let (ft, _) = @kernel.translate_modtype(
    mt_state(env),
    env,
    mt_mp("FT"),
    None,
    ([(y, MEident(t), None)], MEident(t)),
  )
  assert_true(ft.mod_type is MoreFunctor(_, _, NoFunctor([("c", _)])))
  assert_true(ft.mod_type_alg is Some(MEMoreFunctor(MENoFunctor(MEident(_)))))
  // Module G (Y : T) := Y.
  let ((gb, gdelta), _) = @kernel.translate_module(
    mt_state(env),
    env,
    mt_mp("G"),
    None,
    MExpr([(y, MEident(t), None)], MEident(@kernel.mp_bound(y)), None),
  )
  assert_true(gb.mod_type is MoreFunctor(_))
  assert_true(gdelta is None)
}

///|
test "with Definition" {
  let env = mt_env()
  let m = mt_mp("M")
  let t = mt_mp("T")
  let u = mt_mp("U")
  // Module Type U := T with Definition c := M.p.
  let (mtb, _) = @kernel.translate_modtype(
    mt_state(env),
    env,
    u,
    None,
    ([], MEwith(MEident(t), WithDef(["c"], (mt_kn(m, "p"), None)))),
  )
  assert_true(
    mt_field_body(mtb.mod_type, "c") is Some(Def(c)) && c == mt_kn(m, "p"),
  )
  assert_true(mtb.mod_type_alg is Some(MENoFunctor(MEwith(MEident(_), _))))
  let with_err = (
    base : @kernel.ModuleStructEntry,
    wd : @kernel.WithDeclaration,
  ) => {
    try
      @kernel.translate_modtype(
        mt_state(env),
        env,
        u,
        None,
        ([], MEwith(base, wd)),
      )
      |> ignore
    catch {
      e => mt_error_kind(e)
    } noraise {
      _ => "ok"
    }
  }
  // the type of M.s is Set, not Prop
  assert_eq(
    with_err(MEident(t), WithDef(["c"], (mt_kn(m, "s"), None))),
    "with-type:c",
  )
  // no field e
  assert_eq(
    with_err(MEident(t), WithDef(["e"], (mt_kn(m, "p"), None))),
    "nolabel:e",
  )
  // a defined field can only be constrained with a convertible body
  let u1 : @kernel.ModuleStructEntry = MEwith(
    MEident(t),
    WithDef(["c"], (mt_kn(m, "p"), None)),
  )
  assert_eq(with_err(u1, WithDef(["c"], (mt_kn(m, "p"), None))), "ok")
  assert_eq(with_err(u1, WithDef(["c"], (mt_kn(m, "q"), None))), "with-body:c")
}

///|
test "with Module and Include" {
  let env = mt_env()
  let m = mt_mp("M")
  let t = mt_mp("T")
  // Module Type V := sig Declare Module X : T. end
  let v = mt_mp("V")
  let (xt, _) = @kernel.translate_modtype(
    mt_state(env),
    env,
    MPdot(v, "X"),
    None,
    ([], MEident(t)),
  )
  let env = env.add_modtype(
    v,
    @kernel.make_module_type(
      NoFunctor([("X", SFBmodule(@kernel.module_body_of_type(xt)))]),
      @kernel.empty_delta_resolver(v),
    ),
  )
  // A := struct c : Prop := M.p end
  let a = mt_mp("A")
  let ab = @kernel.make_module_body(
    NoFunctor([("c", mt_def(@kernel.mk_prop, mt_kn(m, "p")))]),
    @kernel.empty_delta_resolver(a),
  )
  let env = @kernel.add_module(a, ab, env)
  // Module Type W := V with Module X := A.
  let w = mt_mp("W")
  let (wtb, _) = @kernel.translate_modtype(
    mt_state(env),
    env,
    w,
    None,
    ([], MEwith(MEident(v), WithMod(["X"], a))),
  )
  guard wtb.mod_type is NoFunctor([("X", SFBmodule(xb))]) else {
    fail("unexpected signature")
  }
  // X is now known to be A
  assert_true(@kernel.mp_is_alias(wtb.mod_delta, MPdot(w, "X")))
  assert_true(@kernel.mod_expr(xb) is Algebraic(MENoFunctor(MEident(_))))
  // V with Module X := M fails: M has no field c
  let r = try
    @kernel.translate_modtype(
      mt_state(env),
      env,
      w,
      None,
      ([], MEwith(MEident(v), WithMod(["X"], m))),
    )
    |> ignore
  catch {
    e => mt_error_kind(e)
  } noraise {
    _ => "ok"
  }
  assert_eq(r, "missing:c")
  // Module I. Include A. End I.
  let i = mt_mp("I")
  let self_mb = @kernel.make_module_body(
    NoFunctor([]),
    @kernel.empty_delta_resolver(i),
  )
  let (str, reso, _) = @kernel.translate_mse_include(
    true,
    mt_state(env),
    env,
    i,
    self_mb,
    None,
    MEident(a),
  )
  assert_true(str is [("c", SFBconst(_))])
  assert_false(@kernel.mp_is_alias(reso, i))
  // Module Type J. Include T. End J.
  let j = mt_mp("J")
  let (str, _, _) = @kernel.translate_mse_include(
    false,
    mt_state(env),
    env,
    j,
    self_mb,
    None,
    MEident(t),
  )
  assert_true(str is [("c", SFBconst(_))])
}
