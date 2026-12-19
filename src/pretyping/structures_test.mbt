// Tests for structures.mbt / structures_part2.mbt.
//
// Library:
//   Inductive nat : Set := O | S (n : nat).
//   Inductive R : Set := mkR (x : nat) (y : nat).       (a structure)
//   Parameter px : R -> nat.  Parameter py : R -> nat.  (its projections)
//   Definition inst := mkR (S O) O.                     (canonical instance)

///|
fn str_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn str_t_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(@kernel.DirPath::make(["StructuresTest"])), l)
}

///|
fn str_t_ind(l : String) -> @kernel.Inductive {
  { mind: str_t_kn(l), idx: 0, }
}

///|
fn str_t_entry(
  name : String,
  consnames : Array[String],
  lc : Array[@kernel.Constr],
) -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: name,
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: consnames,
        mind_entry_lc: lc,
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
}

///|
fn str_t_o() -> @kernel.Constr {
  @kernel.mk_construct({ ind: str_t_ind("nat"), idx: 1, })
}

///|
fn str_t_s_ref() -> @kernel.GlobRef {
  ConstructRef({ ind: str_t_ind("nat"), idx: 2, })
}

///|
fn str_t_o_ref() -> @kernel.GlobRef {
  ConstructRef({ ind: str_t_ind("nat"), idx: 1, })
}

///|
fn str_t_env() -> @kernel.Env raise {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(
    @kernel.DirPath::make(["StructuresTest"]),
    senv,
  )
  let (_, senv) = @kernel.add_mind(
    "nat",
    str_t_entry("nat", ["O", "S"], [Rel(1), Prod(str_t_na("n"), Rel(1), Rel(2))]),
    senv,
  )
  let nat = @kernel.mk_ind(str_t_ind("nat"))
  let (_, senv) = @kernel.add_mind(
    "R",
    str_t_entry("R", ["mkR"], [
      Prod(str_t_na("x"), nat, Prod(str_t_na("y"), nat, Rel(3))),
    ]),
    senv,
  )
  let r = @kernel.mk_ind(str_t_ind("R"))
  let param = (ty : @kernel.Constr) => {
    @kernel.ConstantEntry::ParameterEntry({
      parameter_entry_secctx: None,
      parameter_entry_type: ty,
      parameter_entry_universes: Monomorphic_entry,
      parameter_entry_inline_code: None,
    })
  }
  let (_, senv) = @kernel.add_constant(
    "px",
    param(Prod(str_t_na("r"), r, nat)),
    senv,
  )
  let (_, senv) = @kernel.add_constant(
    "py",
    param(Prod(str_t_na("r"), r, nat)),
    senv,
  )
  let mk_r = @kernel.mk_construct({ ind: str_t_ind("R"), idx: 1, })
  let s = @kernel.mk_construct({ ind: str_t_ind("nat"), idx: 2, })
  let (_, senv) = @kernel.add_constant(
    "inst",
    DefinitionEntry({
      definition_entry_body: @kernel.mk_app(mk_r, [
        @kernel.mk_app(s, [str_t_o()]),
        str_t_o(),
      ]),
      definition_entry_secctx: None,
      definition_entry_type: None,
      definition_entry_universes: Monomorphic_entry,
      definition_entry_inline_code: false,
    }),
    senv,
  )
  @kernel.env_of_safe_env(senv)
}

///|
fn str_t_proj(name : String) -> @pretyping.StructureProjection {
  {
    proj_name: Name(name),
    proj_true: true,
    proj_canonical: true,
    proj_body: Some(str_t_kn("p" + name)),
  }
}

///|
test "structures: register a structure and a canonical instance" {
  let env = str_t_env()
  let sigma = @engine.EvarMap::from_env(env)
  let r_ind = str_t_ind("R")
  let px = str_t_kn("px")
  let py = str_t_kn("py")
  let inst : @kernel.GlobRef = ConstRef(str_t_kn("inst"))
  // The structure.
  assert_false(@pretyping.Structure::mem(env, r_ind))
  let s = @pretyping.Structure::make(
    env,
    r_ind,
    @list.List([str_t_proj("x"), str_t_proj("y")]),
  )
  assert_eq(s.nparams, 0)
  @pretyping.Structure::register(s)
  assert_true(@pretyping.Structure::mem(env, r_ind))
  assert_eq(@pretyping.Structure::find(env, r_ind), Some(s))
  assert_eq(
    @pretyping.Structure::find_projections(env, r_ind).map(l => l.to_array()),
    Some([Some(px), Some(py)]),
  )
  assert_eq(@pretyping.Structure::find_from_projection(env, py), Some(s))
  assert_eq(@pretyping.Structure::projection_number(env, py), Some(1))
  assert_eq(@pretyping.Structure::projection_nparams(env, px), Some(0))
  assert_true(@pretyping.Structure::is_projection(px))
  assert_false(@pretyping.Structure::is_projection(str_t_kn("inst")))
  // A canonical instance.
  assert_false(@pretyping.CSTable::is_canonical_projection(env, px))
  let o = @pretyping.StructureInstance::make(env, sigma, inst)
  assert_eq(o.repr(), inst)
  @pretyping.StructureInstance::register(warn=false, env, sigma, o)
  assert_true(@pretyping.CSTable::is_canonical_projection(env, px))
  assert_true(@pretyping.CSTable::is_canonical_projection(env, py))
  let s_pat : @pretyping.ValuePattern = Const_cs(str_t_s_ref())
  let o_pat : @pretyping.ValuePattern = Const_cs(str_t_o_ref())
  assert_eq(
    @pretyping.CSTable::entries_for(env, projection=ConstRef(px)).to_array(),
    [{ projection: ConstRef(px), value: s_pat, solution: inst, }],
  )
  assert_eq(@pretyping.CSTable::entries().length(), 2)
  // Registering again is redundant and changes nothing.
  @pretyping.StructureInstance::register(warn=false, env, sigma, o)
  assert_eq(@pretyping.CSTable::entries().length(), 2)
  // Canonical solutions.
  guard @pretyping.CanonicalSolution::find(env, sigma, (ConstRef(px), s_pat))
    is Some((_, sol)) else {
    fail("no canonical solution for px")
  }
  assert_eq(sol.constant, @kernel.mk_const(str_t_kn("inst")))
  assert_eq(sol.nparams, 0)
  assert_true(sol.params.is_empty())
  assert_true(sol.abstractions_ty.is_empty())
  assert_eq(
    sol.body,
    @kernel.mk_app(@kernel.mk_construct({ ind: str_t_ind("nat"), idx: 2, }), [
      str_t_o(),
    ]),
  )
  assert_eq(sol.cvalue_arguments.to_array(), [str_t_o()])
  assert_eq(sol.cvalue_abstraction, None)
  assert_true(
    @pretyping.CanonicalSolution::find(env, sigma, (ConstRef(py), o_pat))
    is Some(_),
  )
  assert_true(
    @pretyping.CanonicalSolution::find(env, sigma, (ConstRef(px), o_pat))
    is None,
  )
  assert_true(
    @pretyping.CanonicalSolution::find(env, sigma, (ConstRef(px), Prod_cs))
    is None,
  )
  // Open canonical projections.
  let env1 = env.push_rel(LocalAssum(str_t_na("r"), @kernel.mk_ind(r_ind)))
  let sigma1 = @engine.EvarMap::from_env(env1)
  assert_true(
    @pretyping.CanonicalSolution::is_open_canonical_projection(
      env1,
      sigma1,
      @kernel.mk_app(@kernel.mk_const(px), [Rel(1)]),
    ),
  )
  assert_false(
    @pretyping.CanonicalSolution::is_open_canonical_projection(
      env,
      sigma,
      @kernel.mk_app(@kernel.mk_const(px), [@kernel.mk_const(str_t_kn("inst"))]),
    ),
  )
  // Errors: an inductive is not a canonical instance.
  let refused = try {
    ignore(@pretyping.StructureInstance::make(env, sigma, IndRef(r_ind)))
    false
  } catch {
    _ => true
  }
  assert_true(refused)
}

///|
test "structures: value patterns" {
  let sigma = @engine.EvarMap::empty()
  let (p, n, args) = @pretyping.ValuePattern::of_constr(sigma, Rel(3))
  assert_eq(p, Default_cs)
  assert_eq(n, Some(3))
  assert_true(args.is_empty())
  let t = @kernel.mk_app(
    @kernel.mk_construct({ ind: str_t_ind("nat"), idx: 2, }),
    [str_t_o()],
  )
  let (p, n, args) = @pretyping.ValuePattern::of_constr(sigma, t)
  assert_eq(p, Const_cs(str_t_s_ref()))
  assert_eq(n, None)
  assert_eq(args.to_array(), [str_t_o()])
  let prod : @kernel.Constr = Prod(str_t_na("x"), @kernel.mk_set, Rel(1))
  assert_eq(@pretyping.ValuePattern::of_constr(sigma, prod).0, Prod_cs)
  assert_true(
    @pretyping.ValuePattern::of_constr(sigma, @kernel.mk_set).0 is Sort_cs(_),
  )
  let no_head = try {
    ignore(@pretyping.ValuePattern::of_constr(sigma, Int(3L)))
    false
  } catch {
    @engine.DestKO => true
  }
  assert_true(no_head)
  let env = str_t_env()
  assert_true(@pretyping.ValuePattern::equal(env, Prod_cs, Prod_cs))
  assert_false(@pretyping.ValuePattern::equal(env, Prod_cs, Default_cs))
  // OCaml order: constant constructors first, then blocks by tag.
  let pats : Array[@pretyping.ValuePattern] = [
    Const_cs(str_t_o_ref()),
    Default_cs,
    Prod_cs,
  ]
  pats.sort()
  assert_eq(pats, [Prod_cs, Default_cs, Const_cs(str_t_o_ref())])
  assert_eq(
    @lib.string_of_ppcmds(@pretyping.ValuePattern::print(Prod_cs)),
    "forall _, _",
  )
}
