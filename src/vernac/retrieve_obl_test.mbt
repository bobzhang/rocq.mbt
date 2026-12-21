// Tests for retrieve_obl.mbt (vernac/retrieveObl.ml).

///|
fn robl_t_qm(
  o : @engine.ObligationDefinitionStatus,
) -> (@lib.Loc?, @engine.EvarKind) {
  (
    None,
    QuestionMark({
      qm_obligation: o,
      qm_name: Anonymous,
      qm_record_field: None,
    }),
  )
}

///|
fn robl_t_implicit(kn : @kernel.Constant) -> (@lib.Loc?, @engine.EvarKind) {
  (None, ImplicitArg(ConstRef(kn), (1, "A"), true))
}

///|
fn robl_t_evar(c : @kernel.Constr) -> Int32 {
  match c {
    Evar(ev, _) => ev
    _ => abort("not an evar")
  }
}

///|
fn robl_t_status(s : @engine.ObligationDefinitionStatus) -> String {
  match s {
    Define(b) => "Define " + b.to_string()
    Expand => "Expand"
  }
}

///|
fn robl_t_kind(k : @engine.EvarKind) -> String {
  match k {
    QuestionMark(_) => "QuestionMark"
    ImplicitArg(_, (i, id), _) => "ImplicitArg " + i.to_string() + " " + id
    _ => "other"
  }
}

///|
/// One line per obligation: name, deps, (force, status), kind, and whether
/// its type equals [expected].
fn robl_t_show(obls : @vernac.ObligationInfo) -> Array[String] {
  obls.map(o => {
    let (name, _, (_, k), (force, status), deps, tac) = o
    name +
    " deps=" +
    "[" +
    deps.to_array().map(i => i.to_string()).join(", ") +
    "]" +
    " force=" +
    force.to_string() +
    " " +
    robl_t_status(status) +
    " src=" +
    robl_t_kind(k) +
    " tac=" +
    (tac is None).to_string()
  })
}

///|
test "retrieve_obl: obligations are sorted by dependencies and named" {
  let dp = dunv_t_fresh("RoblA")
  let env = @library.Global::env()
  let kn = @kernel.KerPair::make2(MPfile(dp), "f")
  let sigma = @engine.EvarMap::from_env(env)
  // ?X : Set, ?Y : ?X (an obligation), ?Z : Set; then ?X := ?Z, so that ?Y,
  // created before ?Z, depends on it.
  let (sigma, x) = @engine.new_evar(env, sigma, @kernel.mk_set)
  let (sigma, y) = @engine.new_evar(env, sigma, x, src=robl_t_qm(Define(false)))
  let (sigma, z) = @engine.new_evar(
    env,
    sigma,
    @kernel.mk_set,
    src=robl_t_implicit(kn),
  )
  let sigma = sigma.set_obligation_evar(robl_t_evar(y))
  let sigma = sigma.define_(robl_t_evar(x), z)
  // the term ?Y : ?X
  let (obls, (evnames, evmap), body, typ) = @vernac.retrieve_obligations(
    env, "f", sigma, 0, y, x,
  )
  assert_eq(robl_t_show(obls), [
    "f_obligation_1 deps=[] force=false Define false src=ImplicitArg 1 A tac=true",
    "f_obligation_2 deps=[0] force=false Define false src=QuestionMark tac=true",
  ])
  // types: ?Z : Set, ?Y : f_obligation_1
  assert_true(@kernel.eq_constr(obls[0].1, @kernel.mk_set))
  assert_true(@kernel.eq_constr(obls[1].1, Var("f_obligation_1")))
  // the term and its type refer to the obligations by name
  assert_true(@kernel.eq_constr(body, Var("f_obligation_2")))
  assert_true(@kernel.eq_constr(typ, Var("f_obligation_1")))
  assert_eq(evnames, [
    (robl_t_evar(y), "f_obligation_2"),
    (robl_t_evar(z), "f_obligation_1"),
  ])
  // the lifter substitutes with the given function
  let lifted = evmap(id => Var("lifted_" + id), App(Rel(1), [y, z]))
  assert_true(
    @kernel.eq_constr(
      lifted,
      App(Rel(1), [Var("lifted_f_obligation_2"), Var("lifted_f_obligation_1")]),
    ),
  )
  // an explicit default status applies to non-QuestionMark evars only
  let (obls, _, _, _) = @vernac.retrieve_obligations(
    env,
    "g",
    sigma,
    0,
    y,
    x,
    status=Expand,
  )
  assert_eq(robl_t_show(obls), [
    "g_obligation_1 deps=[] force=false Expand src=ImplicitArg 1 A tac=true", "g_obligation_2 deps=[0] force=false Define false src=QuestionMark tac=true",
  ])
  // opaque obligations by default
  @pretyping.set_proofs_transparency(false)
  let (obls, _, _, _) = @vernac.retrieve_obligations(env, "h", sigma, 0, y, x)
  @pretyping.set_proofs_transparency(true)
  assert_eq(
    robl_t_show(obls)[0],
    "h_obligation_1 deps=[] force=false Define true src=ImplicitArg 1 A tac=true",
  )
  // restricting to some evars
  let (obls, (evnames, _), _, _) = @vernac.retrieve_obligations(
    env,
    "k",
    sigma,
    0,
    z,
    @kernel.mk_set,
    deps=@sorted_set.SortedSet::singleton(robl_t_evar(z)),
  )
  assert_eq(robl_t_show(obls), [
    "k_obligation_1 deps=[] force=false Define false src=ImplicitArg 1 A tac=true",
  ])
  assert_eq(evnames, [(robl_t_evar(z), "k_obligation_1")])
}

///|
test "retrieve_obl: hypotheses, applied obligations and recursive calls" {
  let dp = dunv_t_fresh("RoblB")
  let env = @library.Global::env()
  let kn = @kernel.KerPair::make2(MPfile(dp), "f")
  let sigma = @engine.EvarMap::from_env(env)
  // ?W : Set in the context [h : Set]
  let env_h = env.push_named(
    ProofVar,
    NLocalAssum("h", Relevant, @kernel.mk_set),
  )
  let (sigma, w) = @engine.new_evar(
    env_h,
    sigma,
    Var("h"),
    src=robl_t_implicit(kn),
  )
  let wk = robl_t_evar(w)
  let na : @kernel.BinderAnnot = { name: Name("g"), relevance: Relevant, }
  // fun g : Set => ?W@{h := g}
  let inst = @clib.SList::of_full_array([@kernel.Constr::Rel(1)])
  let t = @kernel.Constr::Lambda(na, @kernel.mk_set, Evar(wk, inst))
  let (obls, _, body, _) = @vernac.retrieve_obligations(
    env,
    "f",
    sigma,
    0,
    t,
    @kernel.mk_set,
    status=Define(true),
  )
  assert_eq(robl_t_show(obls), [
    "f_obligation_1 deps=[] force=false Define true src=ImplicitArg 1 A tac=true",
  ])
  // forall h : Set, h
  let hna : @kernel.BinderAnnot = { name: Name("h"), relevance: Relevant, }
  assert_true(@kernel.eq_constr(obls[0].1, Prod(hna, @kernel.mk_set, Rel(1))))
  assert_true(
    @kernel.eq_constr(
      body,
      Lambda(na, @kernel.mk_set, App(Var("f_obligation_1"), [Rel(1)])),
    ),
  )
  // under a fixpoint, an obligation applied to the recursive variable is
  // made transparent (forced to [Define false])
  let fna : @kernel.BinderAnnot = { name: Name("rec"), relevance: Relevant, }
  let inst2 = @clib.SList::of_full_array([@kernel.Constr::Rel(2)])
  let fix : @kernel.Constr = Fix({
    recindxs: [0],
    index: 0,
    decl: { names: [fna], types: [@kernel.mk_set], bodies: [Evar(wk, inst2)], },
  })
  let t = @kernel.Constr::Lambda(na, @kernel.mk_set, fix)
  let (obls, _, body, _) = @vernac.retrieve_obligations(
    env,
    "f",
    sigma,
    0,
    t,
    @kernel.mk_set,
    status=Define(true),
  )
  assert_eq(robl_t_show(obls), [
    "f_obligation_1 deps=[] force=true Define false src=ImplicitArg 1 A tac=true",
  ])
  let fix2 : @kernel.Constr = Fix({
    recindxs: [0],
    index: 0,
    decl: {
      names: [fna],
      types: [@kernel.mk_set],
      bodies: [App(Var("f_obligation_1"), [Rel(2)])],
    },
  })
  assert_true(@kernel.eq_constr(body, Lambda(na, @kernel.mk_set, fix2)))
  // a non-[Define true] status is never forced
  let (obls, _, _, _) = @vernac.retrieve_obligations(
    env,
    "f",
    sigma,
    0,
    t,
    @kernel.mk_set,
    status=Expand,
  )
  assert_eq(robl_t_show(obls), [
    "f_obligation_1 deps=[] force=false Expand src=ImplicitArg 1 A tac=true",
  ])
  // fs = 1: the product over [h] is chopped only if [h] does not occur;
  // here it does, so the chop fails and [Define true] is forced to
  // [Define false]
  let (obls, _, body, _) = @vernac.retrieve_obligations(
    env,
    "f",
    sigma,
    1,
    t,
    @kernel.mk_set,
    status=Define(true),
  )
  assert_eq(robl_t_show(obls), [
    "f_obligation_1 deps=[] force=true Define false src=ImplicitArg 1 A tac=true",
  ])
  assert_true(@kernel.eq_constr(body, Lambda(na, @kernel.mk_set, fix2)))
}

///|
test "retrieve_obl: chopping recursive prototypes" {
  let dp = dunv_t_fresh("RoblC")
  let env = @library.Global::env()
  let kn = @kernel.KerPair::make2(MPfile(dp), "f")
  let sigma = @engine.EvarMap::from_env(env)
  // ?V : Set in the context [h : Set] (h does not occur)
  let env_h = env.push_named(
    ProofVar,
    NLocalAssum("h", Relevant, @kernel.mk_set),
  )
  let (sigma, v) = @engine.new_evar(
    env_h,
    sigma,
    @kernel.mk_set,
    src=robl_t_implicit(kn),
  )
  let vk = robl_t_evar(v)
  let inst = @clib.SList::of_full_array([@kernel.Constr::Rel(1)])
  let na : @kernel.BinderAnnot = { name: Name("g"), relevance: Relevant, }
  let t = @kernel.Constr::Lambda(na, @kernel.mk_set, Evar(vk, inst))
  let (obls, _, body, _) = @vernac.retrieve_obligations(
    env,
    "f",
    sigma,
    1,
    t,
    @kernel.mk_set,
    status=Define(true),
  )
  // the type is Set (the product over h is chopped) and the obligation is
  // not applied to h
  assert_eq(robl_t_show(obls), [
    "f_obligation_1 deps=[] force=false Define true src=ImplicitArg 1 A tac=true",
  ])
  assert_true(@kernel.eq_constr(obls[0].1, @kernel.mk_set))
  assert_true(
    @kernel.eq_constr(body, Lambda(na, @kernel.mk_set, Var("f_obligation_1"))),
  )
}

///|
test "retrieve_obl: check_evars" {
  let dp = dunv_t_fresh("RoblD")
  let env = @library.Global::env()
  let kn = @kernel.KerPair::make2(MPfile(dp), "f")
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, y) = @engine.new_evar(
    env,
    sigma,
    @kernel.mk_set,
    src=robl_t_qm(Define(false)),
  )
  let sigma = sigma.set_obligation_evar(robl_t_evar(y))
  // only obligation evars: fine
  @vernac.check_evars(env, sigma)
  let (sigma, z) = @engine.new_evar(
    env,
    sigma,
    @kernel.mk_set,
    src=robl_t_implicit(kn),
  )
  let msg = try {
    @vernac.check_evars(env, sigma)
    "no error"
  } catch {
    @pretyping.PretypeError(_, _, UnsolvableImplicit(k, None)) =>
      if k == robl_t_evar(z) {
        "unsolvable"
      } else {
        "wrong evar"
      }
    _ => "other error"
  }
  assert_eq(msg, "unsolvable")
}
