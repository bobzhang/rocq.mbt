///|
fn st_mp(s : String) -> @kernel.ModPath {
  MPfile({ ids: [s], })
}

///|
fn st_cb(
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
fn st_param(ty : @kernel.Constr) -> @kernel.StructureFieldBody {
  SFBconst(st_cb(ty, Undef(None)))
}

///|
fn st_def(
  ty : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.StructureFieldBody {
  SFBconst(st_cb(ty, Def(c)))
}

///|
fn st_modtype(
  mp : @kernel.ModPath,
  struc : @kernel.StructureBody,
) -> @kernel.ModuleTypeBody {
  @kernel.make_module_type(NoFunctor(struc), @kernel.empty_delta_resolver(mp))
}

///|
fn st_check(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  mp_sig : @kernel.ModPath,
  mtb : @kernel.ModuleTypeBody,
) -> Unit raise {
  ignore(
    @kernel.check_subtypes(
      (env.universes(), @kernel.checked_universes),
      env,
      mp,
      mp_sig,
      mtb,
    ),
  )
}

///|
/// The kind of the module typing error raised by [st_check], if any.
fn st_check_error(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  mp_sig : @kernel.ModPath,
  mtb : @kernel.ModuleTypeBody,
) -> String {
  try st_check(env, mp, mp_sig, mtb) catch {
    @kernel.ModuleTypingError(SignatureMismatch(_, l, why)) =>
      match why {
        NotConvertibleTypeField(_) => "type:" + l
        NotConvertibleBodyField(_) => "body:" + l
        DefinitionFieldExpected => "definition:" + l
        _ => "mismatch:" + l
      }
    @kernel.ModuleTypingError(LabelMissing(l, _)) => "missing:" + l
    @kernel.ModuleTypingError(_) => "other"
    _ => "unexpected"
  } noraise {
    _ => "ok"
  }
}

///|
test "add_module adds the fields of a structure" {
  let m = st_mp("M")
  let mb = @kernel.make_module_body(
    NoFunctor([("c", st_param(@kernel.mk_prop))]),
    @kernel.empty_delta_resolver(m),
  )
  let env = @kernel.add_module(m, mb, @kernel.Env::empty())
  assert_true(env.mem_constant(@kernel.KerPair::make2(m, "c")))
  assert_true(env.lookup_module(m) is Some(_))
  // a module alias N := M: the fields of N are canonically those of M
  let n = st_mp("N")
  let nb = @kernel.strengthen_and_subst_module_body(m, mb, n, false)
  assert_true(@kernel.mp_is_alias(@kernel.get_global_delta(nb), n))
  assert_eq(
    @kernel.kn_of_delta(nb.mod_delta, @kernel.KerName::make(n, "c")),
    @kernel.KerName::make(m, "c"),
  )
  // the fields of the alias are added under their user names, with the
  // fields of M as canonical names (Cmap_env is ordered by user names)
  let env = @kernel.add_module(n, nb, env)
  assert_true(env.mem_constant(@kernel.KerPair::make2(n, "c")))
  assert_eq(
    env.lookup_constant_canonical(@kernel.KerPair::make2(n, "c")),
    @kernel.KerName::make(m, "c"),
  )
}

///|
test "strengthen makes parameters transparent aliases" {
  let m = st_mp("M")
  let mb = @kernel.make_module_body(
    NoFunctor([("c", st_param(@kernel.mk_prop))]),
    @kernel.empty_delta_resolver(m),
  )
  let mtb = @kernel.strengthen(@kernel.module_type_of_module(mb), m)
  match mtb.mod_type {
    NoFunctor([(_, SFBconst(cb))]) => {
      assert_true(
        cb.const_body == Def(@kernel.mk_const(@kernel.KerPair::make2(m, "c"))),
      )
      assert_true(cb.const_aliasing == Some(@kernel.KerName::make(m, "c")))
    }
    _ => fail("unexpected strengthened signature")
  }
}

///|
test "subtyping of a trivial signature" {
  let m = st_mp("M")
  let mb = @kernel.make_module_body(
    NoFunctor([
      ("c", st_param(@kernel.mk_prop)),
      ("d", st_param(@kernel.mk_set)),
    ]),
    @kernel.empty_delta_resolver(m),
  )
  let env = @kernel.add_module(m, mb, @kernel.Env::empty())
  let t = st_mp("T")
  // sig c : Prop end
  assert_eq(
    st_check_error(env, m, t, st_modtype(t, [("c", st_param(@kernel.mk_prop))])),
    "ok",
  )
  // the empty signature
  assert_eq(st_check_error(env, m, t, st_modtype(t, [])), "ok")
  // sig d : Prop end fails (Set is not a subtype of Prop)
  assert_eq(
    st_check_error(env, m, t, st_modtype(t, [("d", st_param(@kernel.mk_prop))])),
    "type:d",
  )
  // sig e : Prop end fails: no field e
  assert_eq(
    st_check_error(env, m, t, st_modtype(t, [("e", st_param(@kernel.mk_prop))])),
    "missing:e",
  )
  // sig c : Prop := M.c end holds thanks to strengthening
  let mc = @kernel.mk_const(@kernel.KerPair::make2(m, "c"))
  assert_eq(
    st_check_error(
      env,
      m,
      t,
      st_modtype(t, [("c", st_def(@kernel.mk_prop, mc))]),
    ),
    "ok",
  )
  // sig d : Set := M.c end fails on the body
  assert_eq(
    st_check_error(
      env,
      m,
      t,
      st_modtype(t, [("d", st_def(@kernel.mk_set, mc))]),
    ),
    "body:d",
  )
}

///|
test "subtyping of functors" {
  let dp : @kernel.DirPath = { ids: ["Top"], }
  let x = @kernel.MBId::make(dp, "X")
  let y = @kernel.MBId::make(dp, "Y")
  let param_struc : @kernel.StructureBody = [
    ("a", st_param(@kernel.mk_prop)),
    ("a2", st_param(@kernel.mk_prop)),
  ]
  let mpx = @kernel.mp_bound(x)
  let mpy = @kernel.mp_bound(y)
  // F := functor (X : T) -> struct b : Prop := X.a end
  let f = st_mp("F")
  let fb = @kernel.make_module_body(
    MoreFunctor(
      x,
      st_modtype(mpx, param_struc),
      NoFunctor([
        (
          "b",
          st_def(
            @kernel.mk_prop,
            @kernel.mk_const(@kernel.KerPair::make2(mpx, "a")),
          ),
        ),
      ]),
    ),
    @kernel.empty_delta_resolver(f),
  )
  let env = @kernel.add_module(f, fb, @kernel.Env::empty())
  let t1 = st_mp("T1")
  let sig_with = (l : String) => {
    @kernel.make_module_type(
      MoreFunctor(
        y,
        st_modtype(mpy, param_struc),
        NoFunctor([
          (
            "b",
            st_def(
              @kernel.mk_prop,
              @kernel.mk_const(@kernel.KerPair::make2(mpy, l)),
            ),
          ),
        ]),
      ),
      @kernel.empty_delta_resolver(t1),
    )
  }
  // functor (Y : T) -> sig b : Prop := Y.a end
  assert_eq(st_check_error(env, f, t1, sig_with("a")), "ok")
  // functor (Y : T) -> sig b : Prop := Y.a2 end
  assert_eq(st_check_error(env, f, t1, sig_with("a2")), "body:b")
  // a non-functor signature is incompatible
  assert_eq(st_check_error(env, f, t1, st_modtype(t1, [])), "other")
}

///|
test "subst_structure on module fields" {
  let a = st_mp("A")
  let b = st_mp("B")
  let s = @kernel.map_mp(a, b, @kernel.empty_delta_resolver(b))
  let struc : @kernel.StructureBody = [
    (
      "c",
      st_def(@kernel.mk_prop, @kernel.mk_const(@kernel.KerPair::make2(a, "d"))),
    ),
  ]
  match @kernel.modops_subst_structure(s, a, struc) {
    [(_, SFBconst(cb))] =>
      assert_true(
        cb.const_body == Def(@kernel.mk_const(@kernel.KerPair::make2(b, "d"))),
      )
    _ => fail("unexpected structure")
  }
}
