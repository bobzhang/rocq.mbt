// Tests for implicit_quantifiers.mbt (interp/implicit_quantifiers.ml):
// generalizable identifiers, generalizable variables of glob terms,
// fresh names, implicits of glob terms. [implicit_application] and
// [implicit_quantifiers_free_vars_of_constr_expr] are tested in
// implicit_quantifiers_part2_test.mbt.

///|
fn iqt_lid(s : String) -> @lib.CAst[String] {
  @lib.CAst::make(s)
}

///|
fn iqt_gvar(s : String) -> @pretyping.GlobConstr {
  @lib.DAst::make(GVar(s))
}

///|
fn iqt_is_user_error(f : () -> Unit raise) -> Bool {
  try {
    f()
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
}

///|
test "implicit_quantifiers: declare_generalizable" {
  ignore(it_setup())
  // Identifiers with trailing digits, quotes or _ are refused.
  assert_true(
    iqt_is_user_error(() => {
      @interp.declare_generalizable(
        local_=true,
        Some(@list.List([iqt_lid("iqtx1")])),
      )
    }),
  )
  @interp.declare_generalizable(
    local_=true,
    Some(@list.List([iqt_lid("iqtgen")])),
  )
  // Declaring twice is an error.
  assert_true(
    iqt_is_user_error(() => {
      @interp.declare_generalizable(
        local_=true,
        Some(@list.List([iqt_lid("iqtgen")])),
      )
    }),
  )
}

///|
test "implicit_quantifiers: generalizable_vars_of_glob_constr" {
  ignore(it_setup())
  @interp.declare_generalizable(
    local_=true,
    Some(@list.List([iqt_lid("iqtA")])),
  )
  // fun (iqtx : iqtA) => S (iqtx iqtA') : iqtx is bound, S is global,
  // iqtA and iqtA' (same root) are free and generalizable.
  let t : @pretyping.GlobConstr = @lib.DAst::make(
    GLambda(
      Name("iqtx"),
      None,
      Explicit,
      iqt_gvar("iqtA"),
      @lib.DAst::make(
        GApp(
          iqt_gvar("S"),
          @list.List([
            @lib.DAst::make(
              GApp(iqt_gvar("iqtx"), @list.List([iqt_gvar("iqtA'")])),
            ),
            iqt_gvar("iqtA"),
          ]),
        ),
      ),
    ),
  )
  let vars = @interp.generalizable_vars_of_glob_constr(t)
  assert_eq(vars.map(x => x.v).to_array(), ["iqtA", "iqtA'"])
  // Bound variables are not free.
  let vars2 = @interp.generalizable_vars_of_glob_constr(
    bound=@sorted_set.SortedSet(["iqtA"]),
    t,
  )
  assert_eq(vars2.map(x => x.v).to_array(), ["iqtA'"])
  // A free variable that is not generalizable is an error, unless allowed.
  let t2 = @lib.DAst::make(
    @pretyping.GlobConstrR::GApp(
      iqt_gvar("iqtA"),
      @list.List([iqt_gvar("iqty")]),
    ),
  )
  assert_true(
    iqt_is_user_error(() => {
      ignore(@interp.generalizable_vars_of_glob_constr(t2))
    }),
  )
  let vars3 = @interp.generalizable_vars_of_glob_constr(
    allowed=@sorted_set.SortedSet(["iqty"]),
    t2,
  )
  assert_eq(vars3.map(x => x.v).to_array(), ["iqtA", "iqty"])
}

///|
test "implicit_quantifiers: make_fresh" {
  let env = it_setup()
  // A name that is free is kept.
  assert_eq(
    @interp.make_fresh(@sorted_set.SortedSet::empty(), env, "iqtz"),
    "iqtz",
  )
  // A global name or an avoided name gets a subscript.
  assert_eq(@interp.make_fresh(@sorted_set.SortedSet::empty(), env, "S"), "S0")
  assert_eq(
    @interp.make_fresh(@sorted_set.SortedSet(["iqtz", "iqtz0"]), env, "iqtz"),
    "iqtz1",
  )
}

///|
test "implicit_quantifiers: implicits_of_glob_constr" {
  ignore(it_setup())
  let nat = iqt_gvar("nat")
  let t : @pretyping.GlobConstr = @lib.DAst::make(
    GProd(
      Name("a"),
      None,
      MaxImplicit,
      nat,
      @lib.DAst::make(
        GProd(
          Name("b"),
          None,
          NonMaxImplicit,
          nat,
          @lib.DAst::make(GProd(Name("c"), None, Explicit, nat, nat)),
        ),
      ),
    ),
  )
  let imps = @interp.implicits_of_glob_constr(t)
  assert_eq(imps.map(x => x.v).to_array(), [
    Some((Name("a"), true)),
    Some((Name("b"), false)),
    None,
  ])
  // Without products: no implicits (and a warning).
  assert_eq(
    @interp.implicits_of_glob_constr(with_products=false, t).length(),
    0,
  )
  // Lambdas carry the location of their type.
  let lam : @pretyping.GlobConstr = @lib.DAst::make(
    GLambda(
      Name("x"),
      None,
      MaxImplicit,
      @lib.DAst::make(loc=@lib.Loc::make_loc(2, 5), GVar("nat")),
      @lib.DAst::make(
        GLetIn(
          Name("y"),
          None,
          nat,
          None,
          @lib.DAst::make(GLambda(Anonymous, None, Explicit, nat, nat)),
        ),
      ),
    ),
  )
  let imps2 = @interp.implicits_of_glob_constr(lam)
  assert_eq(imps2.length(), 2)
  assert_eq(imps2.head().unwrap().loc.map(@lib.Loc::unloc), Some((2, 5)))
  assert_eq(imps2.nth(1).unwrap().v, None)
}
