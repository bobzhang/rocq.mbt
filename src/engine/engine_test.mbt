// Tests for the engine package: Evd, EConstr, UState, UnivGen, Nameops.

///|
fn et_set_ctx(id : String) -> @kernel.NamedContextVal {
  @kernel.empty_named_context_val.push(
    ProofVar,
    NLocalAssum(id, Relevant, @kernel.Constr::Sort(Set)),
  )
}

///|
test "evd: new_evar, define, is_defined, undefined_map" {
  let sigma = @engine.EvarMap::empty()
  assert_true(sigma.is_empty())
  let (sigma, e) = sigma.new_pure_evar(
    relevance=Relevant,
    @kernel.empty_named_context_val,
    @kernel.Constr::Sort(Set),
  )
  assert_true(sigma.mem(e))
  assert_true(sigma.is_undefined(e))
  assert_false(sigma.is_defined(e))
  assert_true(sigma.has_undefined())
  assert_true(sigma.undefined_map().contains(e))
  assert_eq(sigma.find(e).evar_concl, @kernel.Constr::Sort(Set))
  // The evar is a future goal.
  let (fgl, _) = sigma.pop_future_goals()
  assert_eq(fgl.comb(), [e])
  // Define it.
  let sigma2 = sigma.define_(e, @kernel.Constr::Sort(Prop))
  assert_true(sigma2.is_defined(e))
  assert_false(sigma2.is_undefined(e))
  assert_false(sigma2.undefined_map().contains(e))
  assert_true(sigma2.defined_map().contains(e))
  assert_false(sigma2.has_undefined())
  let (fgl2, _) = sigma2.pop_future_goals()
  assert_eq(fgl2.comb(), [])
  // The original map is untouched (persistence).
  assert_true(sigma.is_undefined(e))
}

///|
test "evd: existential_value" {
  let (sigma, e) = @engine.EvarMap::empty().new_pure_evar(
    relevance=Relevant,
    et_set_ctx("x"),
    @kernel.Constr::Sort(Set),
  )
  let ev : (Int32, @clib.SList[@kernel.Constr]) = (
    e,
    @clib.SList::cons(@kernel.Constr::Sort(Prop), @clib.SList::empty()),
  )
  // Undefined: no value.
  assert_eq(sigma.existential_opt_value(ev), None)
  let raised = try {
    ignore(sigma.existential_value(ev))
    false
  } catch {
    NotInstantiatedEvar => true
  }
  assert_true(raised)
  // existential_type instantiates the context.
  assert_eq(sigma.existential_type(ev), @kernel.Constr::Sort(Set))
  // Define ?e := x; then ?e@{x := Prop} has value Prop.
  let sigma = sigma.define_(e, @kernel.Constr::Var("x"))
  assert_eq(sigma.existential_value(ev), @kernel.Constr::Sort(Prop))
  // With the identity instance, the value is the variable itself.
  let id_ev : (Int32, @clib.SList[@kernel.Constr]) = (
    e,
    @engine.evar_identity_subst(sigma.find(e)),
  )
  assert_eq(sigma.existential_value(id_ev), @kernel.Constr::Var("x"))
}

///|
test "evd: evar naming lookup" {
  let (sigma, e) = @engine.EvarMap::empty().new_pure_evar(
    relevance=Relevant,
    name=("foo", false),
    @kernel.empty_named_context_val,
    @kernel.Constr::Sort(Set),
  )
  assert_true(sigma.evar_has_name(e))
  assert_true(sigma.evar_has_unambiguous_name(e))
  match sigma.evar_ident(e) {
    Some(path) => assert_eq(path.basename(), "foo")
    None => fail("evar should be named")
  }
  assert_eq(sigma.evar_key(@library.qualid_of_ident("foo")), Some(e))
  assert_eq(sigma.evar_key(@library.qualid_of_ident("bar")), None)
  // A second fresh evar asking for the same name gets another one.
  let (sigma, e2) = sigma.new_pure_evar(
    relevance=Relevant,
    name=("foo", true),
    @kernel.empty_named_context_val,
    @kernel.Constr::Sort(Set),
  )
  assert_true(sigma.evar_has_name(e2))
  assert_eq(sigma.evar_key(@library.qualid_of_ident("foo")), Some(e))
  // Defining an evar forgets its name.
  let sigma = sigma.define_(e, @kernel.Constr::Sort(Prop))
  assert_false(sigma.evar_has_name(e))
  assert_eq(sigma.evar_key(@library.qualid_of_ident("foo")), None)
}

///|
test "evd: restrict and define_with_evar" {
  let (sigma, e) = @engine.EvarMap::empty().new_pure_evar(
    relevance=Relevant,
    et_set_ctx("x"),
    @kernel.Constr::Sort(Set),
  )
  let filter = @engine.Filter::make([false])
  let (sigma, e2) = sigma.restrict(e, filter)
  assert_true(sigma.is_defined(e))
  assert_true(sigma.is_undefined(e2))
  assert_eq(sigma.is_aliased_evar(e), Some(e2))
  assert_eq(@engine.evar_filtered_context(sigma.find(e2)).length(), 0)
  // ?e@{x := Prop} now expands to ?e2 with an empty instance.
  let c = @kernel.Constr::Evar(
    e,
    @clib.SList::cons(@kernel.Constr::Sort(Prop), @clib.SList::empty()),
  )
  match @engine.kind(sigma, c) {
    Evar(k, args) => {
      assert_eq(k, e2)
      assert_true(args.is_empty())
    }
    _ => fail("expected an evar")
  }
}

///|
test "econstr: kind normalises through a defined evar" {
  let (sigma, e) = @engine.EvarMap::empty().new_pure_evar(
    relevance=Relevant,
    et_set_ctx("x"),
    @kernel.Constr::Sort(Set),
  )
  let c = @kernel.Constr::Evar(
    e,
    @clib.SList::cons(@kernel.Constr::Sort(Prop), @clib.SList::empty()),
  )
  // Undefined: kind is the evar itself.
  assert_true(@engine.is_evar(sigma, c))
  // ?e := fun (y : Set) => x
  let body = @kernel.Constr::Lambda(@engine.name_r("y"), Sort(Set), Var("x"))
  let sigma = sigma.define_(e, body)
  let k = @engine.kind(sigma, c)
  assert_eq(
    k,
    @kernel.Constr::Lambda(@engine.name_r("y"), Sort(Set), Sort(Prop)),
  )
  assert_true(@engine.is_lambda(sigma, c))
  assert_false(@engine.is_evar(sigma, c))
  // Application of an evar head: the smart constructor beta-flattens.
  let app = @kernel.Constr::App(c, [@kernel.Constr::Sort(Set)])
  match @engine.kind(sigma, app) {
    App(f, args) => {
      assert_true(f is Lambda(_, _, _))
      assert_eq(args.length(), 1)
    }
    _ => fail("expected an application")
  }
  // Full normalisation.
  assert_eq(@engine.to_constr(sigma, c), k)
  assert_eq(@engine.nf_evar(sigma, c), k)
  // Equality modulo evars.
  assert_true(@engine.eq_constr_e(sigma, c, k))
  assert_false(@kernel.eq_constr(c, k))
  // Evars of a term only list undefined evars.
  assert_true(@engine.evars_of_term(sigma, c).is_empty())
  // dest_* see through the evar.
  let (na, _, _) = @engine.dest_lambda(sigma, c)
  assert_eq(na.name, Name("y"))
}

///|
test "econstr: decompose_prod and Vars" {
  let sigma = @engine.EvarMap::empty()
  // forall (A : Set) (a : A), A
  let t = @engine.mk_prod(
    @engine.name_r("A"),
    @kernel.Constr::Sort(Set),
    @engine.mk_prod(@engine.name_r("a"), Rel(1), Rel(2)),
  )
  let (ctx, concl) = @engine.decompose_prod_e(sigma, t)
  assert_eq(ctx.length(), 2)
  assert_eq(concl, @kernel.Constr::Rel(2))
  let (decls, _) = @engine.decompose_prod_decls_e(sigma, t)
  assert_eq(decls.length(), 2)
  assert_eq(@engine.it_mk_prod_or_letin_e(concl, decls), t)
  assert_true(@engine.Vars::closed0(sigma, t))
  assert_false(@engine.Vars::noccurn(sigma, 1, @kernel.Constr::Rel(1)))
  assert_true(@engine.Vars::noccurn(sigma, 2, @kernel.Constr::Rel(1)))
  // mkNamedProd abstracts the variable.
  let p = @engine.mk_named_prod(
    sigma,
    "x",
    Relevant,
    @kernel.Constr::Sort(Set),
    @kernel.Constr::Var("x"),
  )
  assert_eq(p, @kernel.Constr::Prod(@engine.name_r("x"), Sort(Set), Rel(1)))
}

///|
test "ustate: new universe variables and constraints" {
  let uctx = @engine.UState::empty()
  let (uctx, u) = uctx.new_univ_level_variable(@engine.univ_rigid, Some("u"))
  let (uctx, v) = uctx.new_univ_level_variable(@engine.univ_rigid, None)
  assert_true(u != v)
  assert_eq(uctx.universe_of_name("u"), Some(u))
  assert_true(uctx.universe_context_set().levels.contains(u))
  assert_true(uctx.universe_context_set().levels.contains(v))
  let su = @kernel.Sort::of_univ(@kernel.Universe::make(u))
  let sv = @kernel.Sort::of_univ(@kernel.Universe::make(v))
  let uctx = uctx.add_constraints(
    @engine.UnivProblemSet::singleton(ULe(su, sv)),
  )
  assert_true(
    uctx
    .ugraph()
    .check_leq(@kernel.Universe::make(u), @kernel.Universe::make(v)),
  )
  assert_false(
    uctx
    .ugraph()
    .check_leq(@kernel.Universe::make(v), @kernel.Universe::make(u)),
  )
}

///|
test "ustate: minimisation of a flexible universe" {
  let uctx = @engine.UState::empty()
  let (uctx, v) = uctx.new_univ_level_variable(@engine.univ_rigid, None)
  let (uctx, u) = uctx.new_univ_level_variable(@engine.univ_flexible, None)
  assert_true(uctx.subst().mem(u))
  assert_false(uctx.subst().mem(v))
  let su = @kernel.Sort::of_univ(@kernel.Universe::make(u))
  let sv = @kernel.Sort::of_univ(@kernel.Universe::make(v))
  // v <= u, u flexible: minimisation sets u := v.
  let uctx = uctx.add_constraints(
    @engine.UnivProblemSet::singleton(ULe(sv, su)),
  )
  let uctx = uctx.minimize()
  assert_eq(
    uctx.nf_universe(@kernel.Universe::make(u)),
    @kernel.Universe::make(v),
  )
  assert_false(uctx.universe_context_set().levels.contains(u))
}

///|
test "ustate: check_univ_decl" {
  let uctx = @engine.UState::empty()
  let (uctx, u) = uctx.new_univ_level_variable(@engine.univ_rigid, Some("u"))
  let poly = @engine.PolyFlags::of_univ_poly(true)
  let decl : @engine.UniverseDecl = {
    ..@engine.default_univ_decl,
    univdecl_instance: [u],
    univdecl_extensible_instance: false,
  }
  let (entry, _) = uctx.check_univ_decl(poly~, decl)
  match entry {
    PolymorphicEntry(uc) => assert_eq(uc.size(), (0, 1))
    _ => fail("expected a polymorphic entry")
  }
  // Monomorphic: the universe is globalised and kept in the context set.
  let (mentry, binders) = uctx.check_univ_decl(
    poly=@engine.PolyFlags::of_univ_poly(false),
    @engine.default_univ_decl,
  )
  match mentry {
    MonomorphicEntry(ctx, subst) =>
      match subst.get(u) {
        Some(g) => {
          assert_true(ctx.levels.contains(g))
          assert_eq(binders.ubinders.get("u"), Some(g))
        }
        None => fail("expected [u] to be globalised")
      }
    _ => fail("expected a monomorphic entry")
  }
  // A non-extensible empty declaration does not bind [u]: error.
  let bad : @engine.UniverseDecl = {
    ..@engine.default_univ_decl,
    univdecl_instance: [],
    univdecl_extensible_instance: false,
  }
  let failed = try {
    ignore(uctx.check_univ_decl(poly~, bad))
    false
  } catch {
    _ => true
  }
  assert_true(failed)
}

///|
test "univgen: fresh instances" {
  let names : @kernel.BoundNames = { quals: [], univs: [Name("u"), Name("v")], }
  // A named universe context, abstracted as UVars.abstract_universes does.
  let dp = @kernel.DirPath::make(["EngineTest"])
  let u = @kernel.Level::make(@kernel.UGlobal::make(dp, "", 1))
  let v = @kernel.Level::make(@kernel.UGlobal::make(dp, "", 2))
  let inst : @kernel.Instance = { quals: [], univs: [u, v], }
  let csts : @kernel.PConstraints = {
    elims: @sorted_set.SortedSet::empty(),
    univs: @kernel.enforce_leq_level(u, v, @sorted_set.SortedSet::empty()),
  }
  let (inst2, auctx) = @kernel.abstract_universes(
    @kernel.UContext::make(names, inst, csts),
  )
  assert_eq(inst2, inst)
  assert_eq(
    auctx.constraints.univs.to_array(),
    @kernel.enforce_leq_level(
      @kernel.Level::make_var(0),
      @kernel.Level::make_var(1),
      @sorted_set.SortedSet::empty(),
    ).to_array(),
  )
  let (supply, (i1, ctx1)) = @engine.fresh_instance(@engine.supply_empty, auctx)
  let (_, (i2, _)) = @engine.fresh_instance(supply, auctx)
  assert_eq(i1.length(), (0, 2))
  assert_true(i1.univs[0] != i1.univs[1])
  assert_true(i1 != i2)
  assert_eq(ctx1.levels.length(), 2)
  assert_true(ctx1.levels.contains(i1.univs[0]))
  // The constraint is instantiated on the fresh levels.
  assert_true(ctx1.csts.univs.length() >= 1)
}

///|
test "nameops: Fresh.next/fresh and add_suffix" {
  assert_eq(@engine.add_suffix("x", "_eq"), "x_eq")
  let avoid = @engine.Fresh::empty()
  assert_eq(avoid.next("x"), "x")
  let avoid = avoid.add("x")
  let x0 = avoid.next("x")
  assert_true(x0 != "x")
  assert_false(avoid.mem(x0))
  let (y, avoid) = avoid.fresh("x")
  assert_eq(y, x0)
  assert_true(avoid.mem(y))
  let (z, avoid) = avoid.fresh("x")
  assert_true(z != y && z != "x")
  assert_true(avoid.mem(z))
}
