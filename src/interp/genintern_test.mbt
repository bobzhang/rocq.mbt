// Tests for genintern.mbt (port of interp/genintern.ml).

///|
let gint_t_wit : @pretyping.GenargType[Int, String, Unit] = @pretyping.Genarg::make0(
  "gint_test_arg",
)

///|
let gint_t_registered : Ref[Bool] = Ref(false)

///|
fn gint_t_setup() -> @interp.GlobSign raise {
  let env = it_setup()
  if !gint_t_registered.val {
    gint_t_registered.val = true
    @interp.register_intern0(gint_t_wit, (ist, n) => {
      if n < 0 {
        @lib.user_err(@lib.str("negative"))
      }
      (ist, "v" + n.to_string())
    })
  }
  @interp.empty_glob_sign(strict=true, env, @engine.empty_binders)
}

///|
test "genintern: generic_intern dispatches to the registered function" {
  let ist = gint_t_setup()
  let raw = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::rawwit(gint_t_wit),
    3,
  )
  let (ist2, glb) = @interp.generic_intern(ist, raw)
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::glbwit(gint_t_wit), glb),
    "v3",
  )
  assert_true(ist2.strict_check)
  // typed access
  let (_, s) = (@interp.intern(gint_t_wit))(ist, 42)
  assert_eq(s, "v42")
  // errors of the intern function propagate
  let r = try {
    ignore(
      @interp.generic_intern(
        ist,
        @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(gint_t_wit), -1),
      ),
    )
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(r)
}

///|
let gint_t_uniform : @pretyping.GenConstrTag[Int, Int] = @interp.create_uniform_genconstr(
  "gint_test_uniform",
)

///|
test "genintern: uniform genconstr and generic_intern_constr" {
  let ist = gint_t_setup()
  let (g, info) = @interp.generic_intern_constr(
    ist,
    @pretyping.GenConstr::raw(gint_t_uniform, 7),
  )
  assert_false(info.passthrough_impls)
  match g.get() {
    GGenarg(glb) => assert_eq(glb.prj(gint_t_uniform), Some(7))
    _ => fail("expected GGenarg")
  }
  // no pattern internalization registered: user error
  let r = try {
    ignore(
      @interp.generic_intern_pat(
        ist,
        @pretyping.GenConstr::raw(gint_t_uniform, 7),
      ),
    )
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(r)
}

///|
test "genintern: notation substitution" {
  let tag : @pretyping.GenConstrTag[Int, Int] = @pretyping.GenConstr::create(
    "gint_test_ntn",
  )
  @interp.register_ntn_subst0(tag, (_, _, n) => n + 1)
  let env : (String) -> @pretyping.GlobConstr? raise = _ => None
  let g = @interp.generic_substitute_notation(
    @sorted_map.SortedMap::empty(),
    env,
    @pretyping.GenConstr::glb(tag, 1),
  )
  assert_eq(g.prj(tag), Some(2))
  let f = @interp.substitute_notation(tag)
  assert_eq(f(@sorted_map.SortedMap::empty(), env, 10), 11)
}

///|
test "genintern: with_used_ntnvars" {
  let mk = () => @interp.NtnvarStatus::{
    ntnvar_used: @list.List([]),
    ntnvar_used_as_binder: false,
    ntnvar_scopes: None,
    ntnvar_binding_ids: None,
    ntnvar_is_only_in_constr: false,
    ntnvar_typ: NtnInternTypeAny(None),
  }
  let x = mk()
  let y = mk()
  let vars = @sorted_map.SortedMap([("x", x), ("y", y)])
  let (used, v) = @interp.with_used_ntnvars(vars, () => {
    x.ntnvar_used = match x.ntnvar_used {
      More(_, tail=rest) => rest.prepend(true)
      Empty => fail("unexpected")
    }
    5
  })
  assert_eq(v, 5)
  assert_eq(used.to_array(), ["x"])
  assert_eq(x.ntnvar_used.to_array(), [])
  assert_eq(y.ntnvar_used.to_array(), [])
  // the marks are popped when [f] raises
  let r = try {
    let _ : (@sorted_set.SortedSet[String], Int) = @interp.with_used_ntnvars(
      vars,
      () => @lib.user_err(@lib.str("boom")),
    )
    false
  } catch {
    @lib.UserError(_) => true
  }
  assert_true(r)
  assert_eq(x.ntnvar_used.to_array(), [])
}

///|
test "genintern: store" {
  let f : @interp.StoreField[Int] = @interp.Store::field("gint_test_field")
  let s = @interp.Store::empty()
  assert_true(s.is_empty())
  let s = s.set(f, 3)
  assert_eq(s.get(f), Some(3))
  assert_true(s.remove(f).is_empty())
}
