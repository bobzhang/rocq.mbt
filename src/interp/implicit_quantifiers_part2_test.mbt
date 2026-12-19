// Tests for implicit_quantifiers_part2.mbt ([implicit_application],
// [implicit_quantifiers_free_vars_of_constr_expr]).

///|
let iqpt_started : Ref[Bool] = Ref(false)

///|
/// Declares [Inductive IqtBox (A : Set) : Set := iqt_mk : A -> IqtBox A]
/// and makes it a type class.
fn iqpt_setup() -> @kernel.Env raise {
  let env = it_setup()
  if !iqpt_started.val {
    iqpt_started.val = true
    ignore(
      @library.Global::add_mind(
        "IqtBox",
        it_simple_ind(
          "IqtBox",
          [LocalAssum(it_na("A"), @kernel.mk_set)],
          ["iqt_mk"],
          [Prod(it_na("a"), Rel(1), App(Rel(3), [Rel(2)]))],
        ),
      ),
    )
    let ind : @kernel.Inductive = { mind: it_kn("IqtBox"), idx: 0, }
    it_push("IqtBox", IndRef(ind))
    let env = @library.Global::env()
    let (mib, _) = @kernel.lookup_mind_specif(env, ind)
    @pretyping.load_class(env, {
      cl_univs: @kernel.empty_abstract_context,
      cl_impl: IndRef(ind),
      cl_context: mib.mind_params_ctxt,
      cl_trivial: false,
      cl_props: @kernel.RelContext::of_oldest_first([]),
      cl_projs: @list.List([]),
      cl_strict: false,
      cl_unique: false,
    })
    @interp.declare_generalizable(
      local_=true,
      Some(@list.List([@lib.CAst::make("iqptB")])),
    )
  }
  ignore(env)
  @library.Global::env()
}

///|
test "implicit_quantifiers: free_vars_of_constr_expr" {
  ignore(iqpt_setup())
  // fun (x : iqptB) => S (x iqptB0) : iqptB, iqptB0 free and generalizable.
  let t = @interp.mk_clambda_n(
    @list.List([copst_assum(["x"], Default(Explicit), copst_id("iqptB"))]),
    @interp.mk_app_c(
      copst_id("S"),
      @list.List([
        @interp.mk_app_c(copst_id("x"), @list.List([copst_id("iqptB0")])),
      ]),
    ),
  )
  let l = @interp.implicit_quantifiers_free_vars_of_constr_expr(
    t,
    @list.List([]),
  )
  assert_eq(l.to_array(), ["iqptB0", "iqptB"])
  let l2 = @interp.implicit_quantifiers_free_vars_of_constr_expr(
    t,
    @list.List([]),
    bound=@sorted_set.SortedSet(["iqptB"]),
  )
  assert_eq(l2.to_array(), ["iqptB0"])
  // Not generalizable: error located at the variable.
  let bad = @interp.mk_app_c(
    copst_id("S"),
    @list.List([copst_id_at("iqptq", 3, 8)]),
  )
  let r = try {
    ignore(
      @interp.implicit_quantifiers_free_vars_of_constr_expr(bad, @list.List([])),
    )
    false
  } catch {
    @lib.UserError(loc, _) => loc.map(@lib.Loc::unloc) == Some((3, 8))
    _ => false
  }
  assert_true(r)
}

///|
test "implicit_quantifiers: implicit_application" {
  ignore(iqpt_setup())
  let env0 : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  // Not a class: unchanged.
  let nat = copst_id("nat")
  let (t, avoid) = @interp.implicit_application(env0, nat)
  assert_true(physical_equal(t, nat))
  assert_true(avoid.is_empty())
  // A class without arguments: the parameter is generalized.
  let (t, avoid) = @interp.implicit_application(env0, copst_id("IqtBox"))
  match t.v {
    CAppExpl((q, None), More(a, tail=Empty)) => {
      assert_eq(@library.qualid_basename(q), "IqtBox")
      assert_true(@interp.constr_expr_eq(a, copst_id("A")))
    }
    _ => fail("expected CAppExpl")
  }
  assert_eq(avoid.to_array(), ["A"])
  // An avoided name gets a fresh one.
  let (t, _) = @interp.implicit_application(
    @sorted_set.SortedSet(["A"]),
    copst_id("IqtBox"),
  )
  match t.v {
    CAppExpl(_, More(a, tail=Empty)) =>
      assert_true(@interp.constr_expr_eq(a, copst_id("A0")))
    _ => fail("expected CAppExpl")
  }
  // An explicit argument is used.
  let (t, _) = @interp.implicit_application(
    env0,
    @interp.mk_app_c(copst_id("IqtBox"), @list.List([nat])),
  )
  match t.v {
    CAppExpl(_, More(a, tail=Empty)) =>
      assert_true(@interp.constr_expr_eq(a, nat))
    _ => fail("expected CAppExpl")
  }
  // A named argument.
  let named = @lib.CAst::make(
    @interp.ConstrExprR::CApp(
      copst_id("IqtBox"),
      @list.List([
        (nat, Some(@lib.CAst::make(@interp.Explicitation::ExplByName("A")))),
      ]),
    ),
  )
  let (t, _) = @interp.implicit_application(env0, named)
  match t.v {
    CAppExpl(_, More(a, tail=Empty)) =>
      assert_true(@interp.constr_expr_eq(a, nat))
    _ => fail("expected CAppExpl")
  }
  // Wrong argument name / too many arguments.
  let wrong = @lib.CAst::make(
    @interp.ConstrExprR::CApp(
      copst_id("IqtBox"),
      @list.List([
        (nat, Some(@lib.CAst::make(@interp.Explicitation::ExplByName("Z")))),
      ]),
    ),
  )
  assert_true(
    iqt_is_user_error(() => ignore(@interp.implicit_application(env0, wrong))),
  )
  assert_true(
    iqt_is_user_error(() => {
      ignore(
        @interp.implicit_application(
          env0,
          @interp.mk_app_c(copst_id("IqtBox"), @list.List([nat, nat])),
        ),
      )
    }),
  )
  // A class name bound in the environment is not a class application.
  let (t, _) = @interp.implicit_application(
    @sorted_set.SortedSet(["IqtBox"]),
    copst_id("IqtBox"),
  )
  assert_true(t.v is CRef(_))
}
