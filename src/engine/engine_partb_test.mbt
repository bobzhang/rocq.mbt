// Tests for the engine package, part B: Termops, Namegen, Evarutil,
// Logic_monad / Proofview, Profile_tactic, and more tests of part A.

///|
fn pb_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn pb_anon() -> @kernel.BinderAnnot {
  { name: Anonymous, relevance: Relevant, }
}

///|
fn pb_env() -> @kernel.Env {
  @kernel.env_of_safe_env(@kernel.empty_environment())
}

///|
/// An environment with the section-free hypothesis [x : Set].
fn pb_env_x() -> @kernel.Env {
  pb_env().push_named(ProofVar, NLocalAssum("x", Relevant, Sort(Set)))
}

///|
fn pb_set(l : Array[String]) -> @sorted_set.SortedSet[String] {
  l.fold(init=@sorted_set.SortedSet::empty(), (s, x) => s.insert(x))
}

///|
suberror PbNext

///|
suberror PbFail {
  PbFail(Int32)
}

///|
fn pb_penv() -> @engine.PEnv {
  { trace: false, name: "test", poly: @engine.poly_flags_default, }
}

///|
/// All the successes of a tactic (the next success being requested with
/// the error [PbNext]), and the final error.
fn[A] pb_all(
  t : @engine.Tactic[A],
  pv : @engine.Proofview,
  env : @kernel.Env,
) -> (Array[A], Error) raise {
  let out = []
  let mut l = @engine.logical_run(@engine.p_param, t, pb_penv(), (pv, env))
  while true {
    match l {
      Nil(e) => return (out, e)
      Cons((x, _, _, _), next) => {
        out.push(x)
        l = next(PbNext)
      }
    }
  }
  abort("unreachable")
}

///|
/// A proofview with two goals [Set] and [Prop] in [pb_env_x()].
fn pb_pv2() -> (@engine.Proofview, @kernel.Env) raise {
  let env = pb_env_x()
  let (_, pv) = @engine.proofview_init(
    @engine.EvarMap::from_env(env),
    @list.List([(env, Sort(Set)), (env, Sort(Prop))]),
  )
  (pv, env)
}

///|
fn[A] pb_run(
  t : @engine.Tactic[A],
  pv : @engine.Proofview,
  env : @kernel.Env,
) -> (A, @engine.Proofview) raise {
  let (r, pv, _, _, _) = @engine.apply(
    name="test",
    poly=@engine.poly_flags_default,
    env,
    t,
    pv,
  )
  (r, pv)
}

// Termops ------------------------------------------------------------------------------

///|
test "termops: dependent, occur_var and free_rels" {
  let sigma = @engine.EvarMap::empty()
  let env = pb_env_x()
  let x = @kernel.Constr::Var("x")
  let t = @kernel.Constr::Lambda(pb_na("y"), Sort(Set), App(x, [Rel(1)]))
  assert_true(@engine.dependent(sigma, x, t))
  assert_false(@engine.dependent(sigma, Var("z"), t))
  // Rel(1) under the binder is the lifted Rel(2): Rel(1) itself does not
  // occur.
  assert_false(@engine.dependent(sigma, Rel(1), t))
  assert_true(
    @engine.dependent(sigma, Rel(1), Lambda(pb_na("y"), Sort(Set), Rel(2))),
  )
  // partial applications are matched
  let f = @kernel.Constr::Var("f")
  assert_true(@engine.dependent(sigma, App(f, [x]), App(f, [x, Var("w")])))
  assert_true(@engine.occur_var(env, sigma, "x", t))
  assert_false(@engine.occur_var(env, sigma, "w", t))
  assert_true(@engine.local_occur_var(sigma, "x", t))
  assert_eq(@engine.collect_vars(sigma, t).to_array(), ["x"])
  let fr = @engine.free_rels(
    sigma,
    Lambda(pb_na("y"), Rel(3), App(Rel(1), [Rel(2), Rel(5)])),
  )
  assert_eq(fr.to_array(), [1, 3, 4])
  assert_eq(
    @engine.count_occurrences(sigma, x, App(f, [x, x, Lambda(pb_anon(), x, x)])),
    4,
  )
}

///|
test "termops: replace_term and subst_term" {
  let sigma = @engine.EvarMap::empty()
  let x = @kernel.Constr::Var("x")
  let f = @kernel.Constr::Var("f")
  let t = @kernel.Constr::Lambda(pb_na("y"), Sort(Set), App(f, [x, Rel(1)]))
  // x is replaced by Rel 1, lifted under the binder.
  assert_eq(
    @engine.subst_term(sigma, x, t),
    Lambda(pb_na("y"), Sort(Set), App(f, [Rel(2), Rel(1)])),
  )
  assert_eq(
    @engine.replace_term(sigma, x, Var("z"), t),
    Lambda(pb_na("y"), Sort(Set), App(f, [Var("z"), Rel(1)])),
  )
  // prefix applications are replaced atomically
  assert_eq(
    @engine.replace_term(sigma, App(f, [x]), Var("g"), App(f, [x, Var("w")])),
    App(Var("g"), [Var("w")]),
  )
}

///|
test "termops: products, lambdas and eta" {
  let sigma = @engine.EvarMap::empty()
  let s = @kernel.Constr::Sort(Set)
  let p = @kernel.Constr::Prod(pb_na("a"), s, Prod(pb_na("b"), s, Rel(2)))
  assert_eq(@engine.nb_prod(sigma, p), 2)
  assert_eq(
    @engine.nb_lam(
      sigma,
      Lambda(pb_na("a"), s, Cast(Lambda(pb_na("b"), s, Rel(1)), DEFAULTcast, s)),
    ),
    2,
  )
  assert_eq(@engine.prod_applist(sigma, p, [Var("u"), Var("v")]), Var("u"))
  assert_eq(
    @engine.nb_prod_modulo_zeta(
      sigma,
      LetIn(
        pb_na("d"),
        s,
        Sort(Type(@kernel.type1)),
        Prod(pb_anon(), Rel(1), Rel(2)),
      ),
    ),
    1,
  )
  // fun x => f x  ~>  f
  let f = @kernel.Constr::Var("f")
  assert_eq(
    @engine.eta_reduce_head(sigma, Lambda(pb_na("x"), s, App(f, [Rel(1)]))),
    f,
  )
  // fun x => x x is not an eta-redex
  let t = @kernel.Constr::Lambda(pb_na("x"), s, App(Rel(1), [Rel(1)]))
  assert_eq(@engine.eta_reduce_head(sigma, t), t)
  assert_eq(
    @engine.strip_outer_cast(sigma, Cast(Cast(f, DEFAULTcast, s), VMcast, s)),
    f,
  )
  // it_mkLambda_or_LetIn over a context (outermost declaration first)
  let ctx : @kernel.RelContext = {
    decls: @list.List([LocalAssum(pb_na("b"), s), LocalAssum(pb_na("a"), s)]),
  }
  assert_eq(
    @engine.it_mk_lambda_or_letin_e(Rel(1), ctx),
    Lambda(pb_na("a"), s, Lambda(pb_na("b"), s, Rel(1))),
  )
  // decompose_app (part A)
  assert_eq(
    @engine.decompose_app_e(
      sigma,
      @engine.mk_app_e(@engine.mk_app_e(f, [Var("a")]), [Var("b")]),
    ),
    (f, [Var("a"), Var("b")]),
  )
  // ConstrData ignores casts and binder names
  assert_true(
    @engine.ConstrData::equal(
      Lambda(pb_na("x"), s, Cast(Rel(1), DEFAULTcast, s)),
      Lambda(pb_na("y"), s, Rel(1)),
    ),
  )
  assert_eq(
    @engine.ConstrData::hash(
      Lambda(pb_na("x"), s, Cast(Rel(1), DEFAULTcast, s)),
    ),
    @engine.ConstrData::hash(Lambda(pb_na("y"), s, Rel(1))),
  )
  assert_true(@engine.ConstrData::compare(Rel(1), Rel(2)) < 0)
}

///|
test "termops: names and section variables" {
  let env = pb_env_x().push_rel(LocalAssum(pb_na("y"), Sort(Set)))
  assert_eq(@engine.ids_of_context(env).to_array(), ["y", "x"])
  assert_eq(@engine.names_of_rel_context(env).to_array(), [Name("y")])
  assert_eq(
    @engine.lookup_rel_of_name("y", @engine.names_of_rel_context(env)),
    1,
  )
  assert_false(@engine.is_section_variable_env(env, "x"))
  assert_true(@engine.is_section_variable(env, "x"))
  let env2 = @engine.clear_named_body("x", env)
  assert_true(env2.lookup_named("x") is Some(_))
}

///|
test "termops: printers through the debug printer" {
  let sigma = @engine.EvarMap::empty()
  let (sigma, e) = sigma.new_pure_evar(
    relevance=Relevant,
    @kernel.empty_named_context_val,
    Sort(Set),
  )
  let s = @lib.string_of_ppcmds(@engine.pr_evar_map(None, pb_env(), sigma))
  assert_true(s.contains("Set"))
  assert_true(@engine.evar_suggested_name(pb_env(), sigma, e).length() > 0)
}

// Namegen ------------------------------------------------------------------------------

///|
test "namegen: next_ident_away and next_name_away" {
  assert_eq(@engine.next_ident_away("x", pb_set([])), "x")
  assert_eq(@engine.next_ident_away("x", pb_set(["x"])), "x0")
  assert_eq(@engine.next_ident_away("x", pb_set(["x", "x0", "x1"])), "x2")
  // the subscript is restarted (from 0, as Nameops.forget_subscript)
  assert_eq(@engine.next_ident_away("x5", pb_set(["x5"])), "x0")
  assert_eq(@engine.next_ident_away("x5", pb_set(["x5", "x0"])), "x1")
  assert_eq(@engine.next_name_away(Anonymous, pb_set([])), "H")
  assert_eq(@engine.next_name_away(Anonymous, pb_set(["H"])), "H0")
  assert_eq(@engine.next_name_away(Name("y"), pb_set(["y"])), "y0")
  assert_eq(
    @engine.next_name_away_with_default("z", Anonymous, pb_set(["z", "z0"])),
    "z1",
  )
  assert_eq(@engine.next_ident_away_in_goal(pb_env(), "h", pb_set(["h"])), "h0")
  // Generators
  let (id, avoid) = @engine.Generator::idset().next_name_away(
    Name("a"),
    pb_set(["a"]),
  )
  assert_eq(id, "a0")
  assert_true(avoid.contains("a0"))
  let (id2, _) = @engine.Generator::fresh().next_name_away(
    Name("a"),
    @engine.Fresh::of_set(pb_set(["a", "a0"])),
  )
  assert_eq(id2, "a1")
}

///|
test "namegen: hdchar of various terms" {
  let sigma = @engine.EvarMap::empty()
  let env = pb_env()
  assert_eq(@engine.hdchar(env, sigma, Sort(Prop)), "P")
  assert_eq(@engine.hdchar(env, sigma, Sort(Set)), "S")
  assert_eq(@engine.hdchar(env, sigma, Sort(Type(@kernel.type1))), "T")
  assert_eq(@engine.hdchar(env, sigma, Var("Foo")), "f")
  assert_eq(@engine.hdchar(env, sigma, App(Var("List"), [Sort(Set)])), "l")
  // a product whose head is its own bound variable
  assert_eq(
    @engine.hdchar(env, sigma, Prod(pb_na("A"), Sort(Set), Rel(1))),
    "p",
  )
  assert_eq(@engine.hdchar(env, sigma, Int(3L)), "i")
  assert_eq(@engine.lowercase_first_char("Nat"), "n")
  assert_eq(@engine.lowercase_first_char("_Nat"), "_n")
  assert_eq(@engine.lowercase_first_char("__"), "x")
  assert_eq(
    @engine.id_of_name_using_hdchar(env, sigma, Sort(Set), Anonymous),
    "S",
  )
  assert_eq(
    @engine.id_of_name_using_hdchar(env, sigma, Sort(Set), Name("q")),
    "q",
  )
  // named contexts and displayed names
  let env2 = pb_env().push_rel(LocalAssum(pb_anon(), Sort(Set)))
  let env3 = @engine.make_all_name_different(env2, sigma)
  assert_eq(@engine.names_of_rel_context(env3).to_array(), [Name("S")])
  let (na, _) = @engine.compute_displayed_name_in(
    @engine.Generator::idset(),
    env,
    sigma,
    @engine.RenamingForGoal,
    pb_set([]),
    Name("x"),
    Sort(Set),
  )
  assert_eq(na, Anonymous)
  let (na, _) = @engine.compute_displayed_name_in(
    @engine.Generator::idset(),
    env,
    sigma,
    @engine.RenamingForGoal,
    pb_set(["x"]),
    Name("x"),
    Rel(1),
  )
  assert_eq(na, Name("x0"))
}

// Evarutil ----------------------------------------------------------------------------

///|
test "evarutil: new_evar in an env with named and rel contexts" {
  let env = pb_env_x().push_rel(LocalAssum(pb_na("y"), Sort(Set)))
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, ev) = @engine.new_evar(env, sigma, Sort(Set))
  guard ev is Evar(evk, inst) else { fail("not an evar") }
  // the rel variable y becomes a named hypothesis
  let evi = sigma.find(evk)
  assert_eq(@engine.evar_hyps(evi).ids().to_array(), ["x", "y"])
  // instance: y := Rel 1, x := x (default)
  assert_eq(inst.to_array(), [Some(@kernel.Constr::Rel(1)), None])
  assert_eq(@engine.expand_existential(sigma, (evk, inst)), [Rel(1), Var("x")])
  assert_false(@engine.is_ground_term(sigma, ev))
  assert_true(@engine.has_undefined_evars(sigma, App(Var("f"), [ev])))
  assert_eq(@engine.undefined_evars_of_term(sigma, ev).to_array(), [evk])
  assert_true(
    @engine.occur_evar_upto(sigma, evk, Lambda(pb_anon(), ev, Rel(1))),
  )
  assert_eq(@engine.advance(sigma, evk), Some(evk))
  // define it as y: the normal form of the evar in the env is Rel 1
  let sigma = sigma.define_(evk, Var("y"))
  assert_eq(@engine.nf_evar(sigma, ev), Rel(1))
  assert_true(@engine.is_ground_term(sigma, ev))
  assert_eq(@engine.advance(sigma, evk), None)
  assert_true(@engine.undefined_evars_of_term(sigma, ev).is_empty())
}

///|
test "evarutil: clear_hyps_in_evi" {
  let env = pb_env_x().push_named(
    ProofVar,
    NLocalAssum("z", Relevant, Sort(Prop)),
  )
  let sigma = @engine.EvarMap::from_env(env)
  let hyps = env.named_context_val()
  // z does not occur: it can be cleared
  let (_, nhyps, concl) = @engine.clear_hyps_in_evi(
    env,
    sigma,
    hyps,
    Var("x"),
    pb_set(["z"]),
  )
  assert_eq(nhyps.ids().to_array(), ["x"])
  assert_eq(concl, Var("x"))
  // x occurs in the conclusion: error
  let r = try {
    @engine.clear_hyps_in_evi(env, sigma, hyps, Var("x"), pb_set(["x"]))
    |> ignore
    None
  } catch {
    @engine.ClearDependencyError(id, @engine.OccurHypInSimpleClause(None), _) =>
      Some(id)
    _ => None
  }
  assert_eq(r, Some("x"))
  // clearing x inside an evar of the conclusion restricts the evar
  let (sigma, ev) = @engine.new_evar(env, sigma, Sort(Set))
  guard ev is Evar(evk, _) else { fail("not an evar") }
  let (sigma2, _, concl2) = @engine.clear_hyps_in_evi(
    env,
    sigma,
    hyps,
    ev,
    pb_set(["z"]),
  )
  guard concl2 is Evar(evk2, _) else { fail("not an evar") }
  assert_true(evk2 != evk)
  assert_eq(@engine.evar_filtered_hyps(sigma2.find(evk2)).ids().to_array(), [
    "x",
  ])
  assert_eq(@engine.advance(sigma2, evk), Some(evk2))
  assert_eq(
    @engine.reachable_from_evars(sigma2, @sorted_set.SortedSet::singleton(evk)).to_array(),
    [evk, evk2],
  )
}

///|
test "evarutil: metas, whd_head_evar, unification problems" {
  let m1 = @engine.new_meta()
  let m2 = @engine.new_meta()
  assert_eq(m2, m1 + 1)
  let sigma = @engine.EvarMap::empty()
  let f = @kernel.Constr::Var("f")
  assert_eq(
    @engine.whd_head_evar(
      sigma,
      App(Cast(App(f, [Var("a")]), DEFAULTcast, Sort(Set)), [Var("b")]),
    ),
    App(f, [Var("a"), Var("b")]),
  )
  let env = pb_env()
  let pb : @engine.UnificationPb = (CONV, env, Var("a"), Var("b"))
  let sigma = @engine.add_unification_pb(pb, sigma)
  let sigma = @engine.add_unification_pb(pb, sigma)
  assert_eq(sigma.conv_pbs().length(), 1)
  assert_true(@engine.has_undefined_evars_or_metas(sigma, @engine.mk_meta(m1)))
  assert_eq(@engine.next_evar_name(@engine.IntroFresh("h")), Some(("h", true)))
  assert_eq(@engine.next_evar_name(@engine.IntroAnonymous), None)
}

// Part A strengthening -----------------------------------------------------------------

///|
test "econstr: eq/leq_constr_universes generate constraints" {
  let env = pb_env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, s1) = sigma.new_sort_variable(@engine.univ_flexible)
  let (sigma, s2) = sigma.new_sort_variable(@engine.univ_flexible)
  let t1 = @kernel.Constr::Sort(s1)
  let t2 = @kernel.Constr::Sort(s2)
  // syntactically equal: no constraints
  assert_eq(
    @engine.eq_constr_universes(env, sigma, t1, t1).map(c => c.is_empty()),
    Some(true),
  )
  match @engine.eq_constr_universes(env, sigma, t1, t2) {
    Some(cstrs) => assert_true(cstrs.elements().iter().any(c => c is UEq(_, _)))
    None => fail("expected constraints")
  }
  match
    @engine.leq_constr_universes(
      env,
      sigma,
      Prod(pb_anon(), Sort(Set), t1),
      Prod(pb_anon(), Sort(Set), t2),
    ) {
    Some(cstrs) => assert_true(cstrs.elements().iter().any(c => c is ULe(_, _)))
    None => fail("expected constraints")
  }
  // different heads: no unification
  assert_eq(
    @engine.eq_constr_universes(env, sigma, Var("a"), Var("b")).map(_ => ()),
    None,
  )
  // the constraints can be added
  let cstrs = @engine.eq_constr_universes(env, sigma, t1, t2).unwrap()
  let _ = sigma.add_constraints(cstrs)
}

///|
test "evd: Filter and restrict" {
  let filter = @engine.Filter::make([true, false])
  assert_eq(filter.filter_list(@list.List(["a", "b"])).to_array(), ["a"])
  let env = pb_env_x().push_named(
    ProofVar,
    NLocalAssum("z", Relevant, Sort(Prop)),
  )
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, ev) = @engine.new_evar(env, sigma, Sort(Set))
  guard ev is Evar(evk, _) else { fail("not an evar") }
  // the context is [z; x] (most recent first): keep x only
  let (sigma, evk2) = @engine.restrict_evar(
    sigma,
    evk,
    @engine.Filter::make([false, true]),
    None,
  )
  assert_eq(@engine.evar_filtered_hyps(sigma.find(evk2)).ids().to_array(), ["x"])
  assert_true(sigma.is_defined(evk))
  // the candidates using a cleared variable are dropped
  let (sigma, ev3) = @engine.new_evar(env, sigma, Sort(Set), candidates=[
    Var("z"),
  ])
  guard ev3 is Evar(evk3, _) else { fail("not an evar") }
  let r = try {
    @engine.restrict_evar(
      sigma,
      evk3,
      @engine.Filter::make([false, true]),
      Some([Var("z")]),
    )
    |> ignore
    false
  } catch {
    @engine.ClearDependencyError(_, @engine.NoCandidatesLeft(_), _) => true
    _ => false
  }
  assert_true(r)
}

// Proofview -------------------------------------------------------------------------------

///|
test "proofview: monad laws and backtracking" {
  let (pv, env) = pb_pv2()
  // left unit
  let (r, _) = pb_run(
    @engine.tcl_bind(@engine.tcl_unit(1), x => @engine.tcl_unit(x + 1)),
    pv,
    env,
  )
  assert_eq(r, 2)
  // tclOR (tclZERO e) t = t e
  let t = @engine.tcl_or(@engine.tcl_zero(PbFail(1)), e => {
    match e {
      PbFail(n) => @engine.tcl_unit(n + 10)
      _ => @engine.tcl_unit(0)
    }
  })
  let (r, _) = pb_run(t, pv, env)
  assert_eq(r, 11)
  // multiple successes, enumerated lazily
  let t3 = @engine.tcl_or(@engine.tcl_unit(1), _ => {
    @engine.tcl_or(@engine.tcl_unit(2), _ => @engine.tcl_unit(3))
  })
  let (all, last) = pb_all(t3, pv, env)
  assert_eq(all, [1, 2, 3])
  assert_true(last is PbNext)
  // once
  let (all, _) = pb_all(@engine.tcl_once(t3), pv, env)
  assert_eq(all, [1])
  // bind distributes over plus; failures backtrack into t3
  let t4 = @engine.tcl_bind(t3, x => {
    if x < 3 {
      @engine.tcl_zero(PbFail(x))
    } else {
      @engine.tcl_unit(x * 10)
    }
  })
  let (r, _) = pb_run(t4, pv, env)
  assert_eq(r, 30)
  // tclORELSE is not a backtracking point
  let t5 = @engine.tcl_orelse(t3, _ => @engine.tcl_unit(100))
  let (all, _) = pb_all(t5, pv, env)
  assert_eq(all, [1, 2, 3])
  let t6 = @engine.tcl_orelse(@engine.tcl_zero(PbFail(0)), _ => {
    @engine.tcl_unit(100)
  })
  let (all, _) = pb_all(t6, pv, env)
  assert_eq(all, [100])
  // exactly_once
  let r = try {
    pb_run(@engine.tcl_exactly_once(PbFail(0), t3), pv, env) |> ignore
    false
  } catch {
    @engine.TacticFailure(@engine.MoreThanOneSuccess) => true
    _ => false
  }
  assert_true(r)
  let (r, _) = pb_run(
    @engine.tcl_exactly_once(PbFail(0), @engine.tcl_unit(7)),
    pv,
    env,
  )
  assert_eq(r, 7)
  // tclCASE and tclBREAK
  let (c, _) = pb_run(@engine.tcl_case(t3), pv, env)
  match c {
    Ok((x, k)) => {
      assert_eq(x, 1)
      let (all, _) = pb_all(k(PbNext), pv, env)
      assert_eq(all, [2, 3])
    }
    Err(_) => fail("tclCASE")
  }
  let tb = @engine.tcl_break(
    e => if e is PbNext { Some(PbFail(9)) } else { None },
    t3,
  )
  let (all, last) = pb_all(tb, pv, env)
  assert_eq(all, [1])
  assert_true(last is PbFail(9))
  // tclIFCATCH
  let (all, _) = pb_all(
    @engine.tcl_ifcatch(t3, x => @engine.tcl_unit(x * 2), _ => {
      @engine.tcl_unit(0)
    }),
    pv,
    env,
  )
  assert_eq(all, [2, 4, 6])
}

///|
test "proofview: state is backtracked" {
  let (pv, env) = pb_pv2()
  // the first branch shelves the goals, then fails: the second branch sees
  // the original goals
  let t = @engine.tcl_or(
    @engine.tcl_then(@engine.shelve(), @engine.tcl_zero(PbFail(0))),
    _ => @engine.numgoals(),
  )
  let (n, _) = pb_run(t, pv, env)
  assert_eq(n, 2)
}

///|
test "proofview: dispatch, focus, shelve and goal manipulation" {
  let (pv, env) = pb_pv2()
  let (n, _) = pb_run(@engine.numgoals(), pv, env)
  assert_eq(n, 2)
  let seen : Array[String] = []
  let record = (tag : String) => {
    @engine.Goal::enter(gl => {
      seen.push(
        tag +
        ":" +
        @lib.string_of_ppcmds(@kernel.Constr::debug_print(gl.concl())),
      )
      @engine.tcl_unit(())
    })
  }
  let _ = pb_run(
    @engine.tcl_dispatch(@list.List([record("a"), record("b")])),
    pv,
    env,
  )
  assert_eq(seen, ["a:Set", "b:Prop"])
  // size mismatch
  let r = try {
    pb_run(@engine.tcl_dispatch(@list.List([record("c")])), pv, env) |> ignore
    false
  } catch {
    @engine.TacticFailure(@engine.SizeMismatch(2, 1)) => true
    _ => false
  }
  assert_true(r)
  // tclEXTEND
  seen.clear()
  let _ = pb_run(
    @engine.tcl_extend(@list.List([]), record("r"), @list.List([])),
    pv,
    env,
  )
  assert_eq(seen, ["r:Set", "r:Prop"])
  // focus on the second goal
  seen.clear()
  let (n, pv2) = pb_run(
    @engine.tcl_focus(2, 2, @engine.tcl_then(record("f"), @engine.numgoals())),
    pv,
    env,
  )
  assert_eq(n, 1)
  assert_eq(seen, ["f:Prop"])
  assert_eq(pv2.comb.length(), 2)
  // invalid range
  let r = try {
    pb_run(@engine.tcl_focus(3, 3, @engine.numgoals()), pv, env) |> ignore
    false
  } catch {
    @engine.TacticFailure(@engine.NoSuchGoals(1)) => true
    _ => false
  }
  assert_true(r)
  // shelve / unshelve
  let (_, pv3) = pb_run(@engine.shelve(), pv, env)
  assert_eq(pv3.comb.length(), 0)
  let shelf = pv3.solution.shelf()
  assert_eq(shelf.length(), 2)
  let pv4 = @engine.unshelve(@list.List(shelf), pv3)
  assert_eq(pv4.comb.length(), 2)
  // cycle / swap / revgoals
  let goals = @engine.proofview(pv).0.to_array()
  let (_, pv5) = pb_run(@engine.cycle(1), pv, env)
  assert_eq(@engine.proofview(pv5).0.to_array(), [goals[1], goals[0]])
  let (_, pv6) = pb_run(@engine.swap(1, 2), pv, env)
  assert_eq(@engine.proofview(pv6).0.to_array(), [goals[1], goals[0]])
  let (_, pv7) = pb_run(@engine.revgoals(), pv, env)
  assert_eq(@engine.proofview(pv7).0.to_array(), [goals[1], goals[0]])
  // give_up reports an unsafe status
  let (_, pv8, _, status, _) = @engine.apply(
    name="test",
    poly=@engine.poly_flags_default,
    env,
    @engine.give_up(),
    pv,
  )
  assert_false(status)
  assert_true(@engine.finished(pv8))
}

///|
test "proofview: solving goals and errors in Goal.enter" {
  let (pv, env) = pb_pv2()
  // solve the first goal by defining its evar
  let solve_set = @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    if gl.concl() == Sort(Set) {
      @engine.PvUnsafe::tcl_evars(sigma.define_(gl.goal(), Var("x")))
    } else {
      @engine.tcl_unit(())
    }
  })
  let (_, pv2) = pb_run(solve_set, pv, env)
  assert_eq(pv2.comb.length(), 1)
  // an error raised by the goal function is a tactic failure, caught by
  // tclORELSE
  let boom = @engine.Goal::enter(_ => {
    raise @lib.UserError(None, @lib.str("boom"))
  })
  let (r, _) = pb_run(
    @engine.tcl_orelse(@engine.tcl_then(boom, @engine.tcl_unit(0)), e => {
      match e {
        @lib.UserError(_) => @engine.tcl_unit(1)
        _ => @engine.tcl_unit(2)
      }
    }),
    pv,
    env,
  )
  assert_eq(r, 1)
  // tclPROGRESS
  let r = try {
    pb_run(@engine.tcl_progress(@engine.tcl_unit(())), pv, env) |> ignore
    false
  } catch {
    @engine.TacticFailure(@lib.UserError(_)) => true
    _ => false
  }
  assert_true(r)
  let (_, pv3) = pb_run(@engine.tcl_progress(solve_set), pv, env)
  assert_eq(pv3.comb.length(), 1)
  // tclINDEPENDENT on two goals
  let count = Ref(0)
  let _ = pb_run(
    @engine.tcl_independent(
      @engine.Goal::enter(_ => {
        count.val += 1
        @engine.tcl_unit(())
      }),
    ),
    pv,
    env,
  )
  assert_eq(count.val, 2)
  // with_shelf returns the shelved goals
  let ((gls, _), _) = pb_run(@engine.with_shelf(@engine.shelve()), pv, env)
  assert_eq(gls.length(), 2)
  // timeout runs the tactic to completion
  let (r, _) = pb_run(@engine.tcl_timeout(1, @engine.tcl_unit(5)), pv, env)
  assert_eq(r, 5)
}

///|
test "proofview: info trace" {
  let (pv, env) = pb_pv2()
  let t = @engine.PvTrace::record_info_trace(
    @engine.PvTrace::name_tactic(
      () => @lib.str("foo"),
      @engine.tcl_then(
        @engine.PvTrace::log(() => @lib.str("hello")),
        @engine.tcl_unit(()),
      ),
    ),
  )
  let (_, _, _, _, info) = @engine.apply(
    name="test",
    poly=@engine.poly_flags_default,
    env,
    t,
    pv,
  )
  let s = @lib.string_of_ppcmds(
    @engine.PvTrace::pr_info(env, pv.solution, info),
  )
  assert_eq(s, "foo")
  let s1 = @lib.string_of_ppcmds(
    @engine.PvTrace::pr_info(env, pv.solution, lvl=1, info),
  )
  assert_eq(s1, "(* hello *)")
}

// Profile_tactic -------------------------------------------------------------------------------

///|
test "profile_tactic: profiling a tactic sends results" {
  let (pv, env) = pb_pv2()
  let received : Array[String] = []
  let _ = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Custom(_, "ltacprof_results", xml) => received.push(xml)
      _ => ()
    }
  })
  @engine.reset_profile()
  @engine.set_profiling(true)
  let t = @engine.do_profile_gen(
    x => Some(@lib.str(x)),
    "mytac",
    @engine.tcl_unit(3),
  )
  let (r, _) = pb_run(t, pv, env)
  @engine.set_profiling(false)
  assert_eq(r, 3)
  assert_eq(received.length(), 1)
  assert_true(received[0].contains("ltacprof_tactic"))
  assert_true(received[0].contains("mytac"))
  // profiling off: no results
  let _ = pb_run(t, pv, env)
  assert_eq(received.length(), 1)
  assert_eq(@engine.get_local_profiling_results().name, "root")
}
