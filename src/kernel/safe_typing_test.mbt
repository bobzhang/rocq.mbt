// Tests for safe_typing*.mbt: building a library through the safe
// environment API (constants, delayed opaque proofs, inductive types,
// sections, modules, functors), exporting it and importing it elsewhere.

///|
fn sft_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn sft_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["SafeLib"])
}

///|
fn sft_kn(l : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(sft_dp()), l)
}

///|
fn sft_const(kn : @kernel.Constant) -> @kernel.Constr {
  @kernel.mk_const(kn)
}

///|
fn sft_nat() -> @kernel.Constr {
  @kernel.mk_ind({ mind: sft_kn("nat"), idx: 0, })
}

///|
fn sft_cstr(i : Int32) -> @kernel.Constr {
  @kernel.mk_construct({ ind: { mind: sft_kn("nat"), idx: 0, }, idx: i, })
}

///|
fn sft_def(
  body : @kernel.Constr,
  ty? : @kernel.Constr,
) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: ty,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
fn sft_param(ty : @kernel.Constr) -> @kernel.ConstantEntry {
  ParameterEntry({
    parameter_entry_secctx: None,
    parameter_entry_type: ty,
    parameter_entry_universes: Monomorphic_entry,
    parameter_entry_inline_code: None,
  })
}

///|
fn sft_opaque(
  ty : @kernel.Constr,
  secctx~ : Array[String] = [],
) -> @kernel.ConstantEntry {
  OpaqueEntry({
    opaque_entry_body: (),
    opaque_entry_secctx: @sorted_set.SortedSet(secctx),
    opaque_entry_type: ty,
    opaque_entry_universes: Monomorphic_entry,
  })
}

///|
/// Inductive nat : Set := O : nat | S : nat -> nat.
fn sft_nat_entry() -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: "nat",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["O", "S"],
        mind_entry_lc: [Rel(1), Prod(sft_na("n"), Rel(1), Rel(2))],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
}

///|
/// fix plus (n m : nat) {struct n} : nat :=
///   match n with O => m | S p => S (plus p m) end
fn sft_plus() -> @kernel.Constr {
  let nat = sft_nat()
  let case_ = @kernel.Constr::Case(
    {
      ind: { mind: sft_kn("nat"), idx: 0, },
      npar: 0,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: nat, relevance: Relevant, },
    NoInvert,
    Rel(2),
    [
      { names: [], body: Rel(1), },
      {
        names: [sft_na("p")],
        body: App(sft_cstr(2), [App(Rel(4), [Rel(1), Rel(2)])]),
      },
    ],
  )
  Fix({
    recindxs: [0],
    index: 0,
    decl: {
      names: [sft_na("plus")],
      types: [Prod(sft_na("n"), nat, Prod(sft_na("m"), nat, nat))],
      bodies: [Lambda(sft_na("n"), nat, Lambda(sft_na("m"), nat, case_))],
    },
  })
}

///|
fn sft_no_eff(
  body : @kernel.Constr,
) -> @kernel.ProofOutput[@kernel.PrivateConstants] {
  ((body, @kernel.empty_context_set), @kernel.empty_private_constants())
}

///|
fn sft_type_of(
  senv : @kernel.SafeEnvironment,
  kn : @kernel.Constant,
) -> @kernel.Constr {
  @kernel.env_of_safe_env(senv).lookup_constant(kn).const_type
}

///|
/// The library used by most tests: constants, an opaque proof, nat and
/// plus.
fn sft_library() -> (@kernel.SafeEnvironment, @kernel.ModPath) raise {
  let senv = @kernel.empty_environment()
  let (mp, senv) = @kernel.start_library(sft_dp(), senv)
  // Definition id_set := fun (A : Set) (x : A) => x.
  let id_body = @kernel.Constr::Lambda(
    sft_na("A"),
    @kernel.mk_set,
    Lambda(sft_na("x"), Rel(1), Rel(1)),
  )
  let (_, senv) = @kernel.add_constant("id_set", sft_def(id_body), senv)
  // Axiom P : Prop.
  let (p, senv) = @kernel.add_constant("P", sft_param(@kernel.mk_prop), senv)
  // Inductive nat; Definition plus := fix ...
  let ((nat, why), senv) = @kernel.add_mind("nat", sft_nat_entry(), senv)
  assert_eq(nat, sft_kn("nat"))
  assert_true(why is None)
  let (_, senv) = @kernel.add_constant("plus", sft_def(sft_plus()), senv)
  // Lemma pp : P -> P. Proof. exact (fun x => x). Qed. (delayed)
  let (pp, senv) = @kernel.add_constant(
    "pp",
    sft_opaque(Prod(sft_na("x"), sft_const(p), sft_const(p))),
    senv,
  )
  let h = @kernel.opaque_handle_of_constant(pp, senv).unwrap()
  assert_false(@kernel.is_filled_opaque(h, senv))
  assert_false(@kernel.is_joined_environment(senv))
  let cert = @kernel.check_opaque(
    admit=false,
    senv,
    h,
    sft_no_eff(Lambda(sft_na("x"), sft_const(p), Rel(1))),
  )
  let senv = @kernel.fill_opaque(cert, senv)
  assert_true(@kernel.is_filled_opaque(h, senv))
  assert_true(@kernel.is_joined_environment(senv))
  (senv, mp)
}

///|
test "safe_typing: constants, opaque certificate, inductive and fixpoint" {
  let (senv, mp) = sft_library()
  assert_eq(mp, MPfile(sft_dp()))
  assert_true(@kernel.is_curmod_library(senv))
  let env = @kernel.env_of_safe_env(senv)
  assert_true(
    @kernel.eq_constr(
      sft_type_of(senv, sft_kn("id_set")),
      Prod(sft_na("A"), @kernel.mk_set, Prod(sft_na("x"), Rel(1), Rel(2))),
    ),
  )
  assert_true(env.lookup_constant(sft_kn("P")).const_body is Undef(None))
  // the opaque proof was filled through the certificate
  match env.lookup_constant(sft_kn("pp")).const_body {
    OpaqueDef(o) =>
      assert_true(
        o
        .local_body()
        .map(b => {
          @kernel.eq_constr(
            b,
            Lambda(sft_na("x"), sft_const(sft_kn("P")), Rel(1)),
          )
        }) ==
        Some(true),
      )
    _ => fail("pp should be opaque")
  }
  // plus 1 1 = 2
  let nat = sft_nat()
  let one = @kernel.Constr::App(sft_cstr(2), [sft_cstr(1)])
  let two = @kernel.Constr::App(sft_cstr(2), [one])
  let plus11 = @kernel.Constr::App(sft_const(sft_kn("plus")), [one, one])
  let j = @kernel.typing(senv, plus11)
  assert_true(@kernel.eq_constr(j.jdg_type, nat))
  assert_true(@kernel.conv(env, plus11, two))
  // labels are unique
  assert_true(@kernel.exists_objlabel("S", senv))
  let dup = try {
    ignore(@kernel.add_constant("plus", sft_def(sft_cstr(1)), senv))
    false
  } catch {
    @kernel.ModuleTypingError(LabelAlreadyDeclared("plus")) => true
    _ => false
  }
  assert_true(dup)
}

///|
test "safe_typing: a wrong opaque proof is rejected" {
  let senv = @kernel.empty_environment()
  let (_, senv) = @kernel.start_library(sft_dp(), senv)
  let (p, senv) = @kernel.add_constant("P", sft_param(@kernel.mk_prop), senv)
  let (q, senv) = @kernel.add_constant("Q", sft_param(@kernel.mk_prop), senv)
  let (pq, senv) = @kernel.add_constant(
    "pq",
    sft_opaque(Prod(sft_na("x"), sft_const(p), sft_const(q))),
    senv,
  )
  let h = @kernel.opaque_handle_of_constant(pq, senv).unwrap()
  let bad = try {
    ignore(
      @kernel.check_opaque(
        admit=false,
        senv,
        h,
        sft_no_eff(Lambda(sft_na("x"), sft_const(p), Rel(1))),
      ),
    )
    false
  } catch {
    _ => true
  }
  assert_true(bad)
  // admitted proofs are not type-checked
  let cert = @kernel.check_opaque(
    admit=true,
    senv,
    h,
    sft_no_eff(Lambda(sft_na("x"), sft_const(p), Rel(1))),
  )
  let (_, _, admitted) = @kernel.repr_certificate(cert)
  assert_true(admitted)
  let senv = @kernel.fill_opaque(cert, senv)
  assert_true(@kernel.is_filled_opaque(h, senv))
}

///|
test "safe_typing: section variables are discharged at section closing" {
  let (senv, _) = sft_library()
  let senv = @kernel.safe_open_section(senv)
  assert_true(@kernel.sections_are_opened(senv))
  // Variable A : Set.
  let senv = @kernel.push_named_assum(("A", @kernel.mk_set), senv)
  // Definition idA := fun x : A => x.
  let (ida, senv) = @kernel.add_constant(
    "idA",
    sft_def(Lambda(sft_na("x"), Var("A"), Rel(1))),
    senv,
  )
  assert_true(
    @kernel.eq_constr(
      sft_type_of(senv, ida),
      Prod(sft_na("x"), Var("A"), Var("A")),
    ),
  )
  // Definition useA := idA (uses the section variable through idA)
  let (usea, senv) = @kernel.add_constant("useA", sft_def(sft_const(ida)), senv)
  // Lemma oA : A -> A. (delayed, filled after the section is closed)
  let (oa, senv) = @kernel.add_constant(
    "oA",
    sft_opaque(Prod(sft_na("x"), Var("A"), Var("A")), secctx=["A"]),
    senv,
  )
  let h = @kernel.opaque_handle_of_constant(oa, senv).unwrap()
  // changing the theory inside a section is forbidden
  let forbidden = try {
    ignore(@kernel.set_impredicative_set(true, senv))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(forbidden)
  let cert = @kernel.check_opaque(
    admit=false,
    senv,
    h,
    sft_no_eff(Lambda(sft_na("x"), Var("A"), Rel(1))),
  )
  let senv = @kernel.safe_close_section(senv)
  assert_false(@kernel.sections_are_opened(senv))
  let env = @kernel.env_of_safe_env(senv)
  assert_true(env.lookup_named("A") is None)
  // idA : forall A : Set, A -> A
  let gen = @kernel.Constr::Prod(
    sft_na("A"),
    @kernel.mk_set,
    Prod(sft_na("x"), Rel(1), Rel(2)),
  )
  assert_true(@kernel.eq_constr(sft_type_of(senv, ida), gen))
  assert_true(@kernel.eq_constr(sft_type_of(senv, usea), gen))
  // useA := fun A => idA A
  match env.lookup_constant(usea).const_body {
    Def(b) =>
      assert_true(
        @kernel.eq_constr(
          b,
          Lambda(sft_na("A"), @kernel.mk_set, App(sft_const(ida), [Rel(1)])),
        ),
      )
    _ => fail("useA should be a definition")
  }
  assert_true(@kernel.eq_constr(sft_type_of(senv, oa), gen))
  // filling the hole after the section: the discharged proof is updated
  let senv = @kernel.fill_opaque(cert, senv)
  match @kernel.env_of_safe_env(senv).lookup_constant(oa).const_body {
    OpaqueDef(o) =>
      assert_true(
        o
        .local_body()
        .map(b => {
          @kernel.eq_constr(
            b,
            Lambda(
              sft_na("A"),
              @kernel.mk_set,
              Lambda(sft_na("x"), Rel(1), Rel(1)),
            ),
          )
        }) ==
        Some(true),
      )
    _ => fail("oA should be opaque")
  }
}

///|
test "safe_typing: private constants" {
  let (senv0, _) = sft_library()
  // aux := O : nat, as a side effect of a proof
  let decl : @kernel.SideEffectDeclaration = DefinitionEff({
    definition_entry_body: sft_cstr(1),
    definition_entry_secctx: None,
    definition_entry_type: Some(sft_nat()),
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
  let ((aux, eff), senv) = @kernel.add_private_constant(
    "aux", @kernel.empty_context_set, decl, senv0,
  )
  assert_eq(@kernel.length_private(eff), 1)
  assert_true(@kernel.env_of_safe_env(senv).mem_constant(aux))
  // Inlining in the environment where aux is not declared
  let (body, _) = @kernel.inline_private_constants(
    @kernel.env_of_safe_env(senv0),
    ((sft_const(aux), @kernel.empty_context_set), eff),
  )
  assert_true(
    @kernel.eq_constr(
      body,
      LetIn(sft_na("aux"), sft_cstr(1), sft_nat(), Rel(1)),
    ),
  )
  // Exporting into the original environment declares it for good
  let (exported, senv1) = @kernel.export_private_constants(eff, senv0)
  assert_eq(exported.length(), 1)
  assert_eq(exported[0].0, aux)
  assert_true(exported[0].1 is None)
  assert_true(@kernel.env_of_safe_env(senv1).mem_constant(aux))
}

///|
test "safe_typing: modules, module types and functors" {
  let (senv, mp) = sft_library()
  let nat = sft_nat()
  // Module M. Definition c := O. End M.
  let (m, senv) = @kernel.start_module("M", senv)
  assert_eq(m, MPdot(mp, "M"))
  assert_eq(@kernel.module_is_modtype(senv), [false])
  let (c, senv) = @kernel.add_constant("c", sft_def(sft_cstr(1), ty=nat), senv)
  assert_eq(c, @kernel.KerPair::make2(m, "c"))
  let ((m2, mbids, _), senv) = @kernel.end_module("M", None, senv)
  assert_eq(m2, m)
  assert_eq(mbids.length(), 0)
  assert_true(@kernel.env_of_safe_env(senv).mem_constant(c))
  // Module Type T. Parameter c : nat. End T.
  let (t, senv) = @kernel.start_modtype("T", senv)
  assert_eq(@kernel.module_is_modtype(senv), [true])
  let (_, senv) = @kernel.add_constant("c", sft_param(nat), senv)
  let ((t2, _), senv) = @kernel.end_modtype("T", senv)
  assert_eq(t2, t)
  assert_true(@kernel.env_of_safe_env(senv).lookup_modtype(t) is Some(_))
  // Module N : T := M.
  let ((n, _), senv) = @kernel.safe_add_module(
    "N",
    MExpr([], MEident(m), Some(MEident(t))),
    None,
    senv,
  )
  assert_true(
    @kernel.eq_constr(sft_type_of(senv, @kernel.KerPair::make2(n, "c")), nat),
  )
  // Module F (X : T). Definition d := S X.c. End F.
  let (f, senv) = @kernel.start_module("F", senv)
  let x = @kernel.MBId::make(sft_dp(), "X")
  let (_, senv) = @kernel.safe_add_module_parameter(x, MEident(t), None, senv)
  assert_eq(@kernel.module_num_parameters(senv), [1])
  let xc = sft_const(@kernel.KerPair::make2(MPbound(x), "c"))
  let (_, senv) = @kernel.add_constant(
    "d",
    sft_def(App(sft_cstr(2), [xc]), ty=nat),
    senv,
  )
  let ((_, fparams, _), senv) = @kernel.end_module("F", None, senv)
  assert_eq(fparams, [x])
  // Module FM := F M.
  let ((fm, _), senv) = @kernel.safe_add_module(
    "FM",
    MExpr([], MEapply(MEident(f), m), None),
    None,
    senv,
  )
  let env = @kernel.env_of_safe_env(senv)
  let fmd = @kernel.KerPair::make2(fm, "d")
  assert_true(@kernel.eq_constr(sft_type_of(senv, fmd), nat))
  assert_true(
    @kernel.conv(env, sft_const(fmd), App(sft_cstr(2), [sft_cstr(1)])),
  )
  // a functor application with an ill-typed argument is rejected
  let bad = try {
    ignore(
      @kernel.safe_add_module(
        "FB",
        MExpr([], MEapply(MEident(f), f), None),
        None,
        senv,
      ),
    )
    false
  } catch {
    _ => true
  }
  assert_true(bad)
}

///|
test "safe_typing: export a library and import it elsewhere" {
  let (senv, mp) = sft_library()
  let (_, senv) = @kernel.start_module("M", senv)
  let (_, senv) = @kernel.add_constant("c", sft_def(sft_cstr(1)), senv)
  let (_, senv) = @kernel.end_module("M", None, senv)
  let (mp2, lib) = @kernel.safe_export(senv, sft_dp())
  assert_eq(mp2, mp)
  assert_eq(@kernel.dirpath_of_library(lib), sft_dp())
  // Import into a fresh environment
  let fresh = @kernel.empty_environment()
  let (imp, fresh) = @kernel.safe_import(lib, Dvo_or_vi("safe-lib-1"), fresh)
  assert_eq(imp, mp)
  let (_, fresh) = @kernel.start_library(
    @kernel.DirPath::make(["Client"]),
    fresh,
  )
  let env = @kernel.env_of_safe_env(fresh)
  assert_true(
    @kernel.eq_constr(
      env.lookup_constant(sft_kn("plus")).const_type,
      Prod(sft_na("n"), sft_nat(), Prod(sft_na("m"), sft_nat(), sft_nat())),
    ),
  )
  assert_true(
    env.lookup_constant(@kernel.KerPair::make2(MPdot(mp, "M"), "c")).const_body
    is Def(_),
  )
  match env.lookup_constant(sft_kn("pp")).const_body {
    OpaqueDef(o) => assert_true(o.local_body() is Some(_))
    _ => fail("pp should be opaque")
  }
  // The imported constants can be used
  let (_, fresh) = @kernel.add_constant(
    "two",
    sft_def(App(sft_const(sft_kn("plus")), [sft_cstr(1), sft_cstr(1)])),
    fresh,
  )
  // A library depending on SafeLib
  let (_, lib2) = @kernel.safe_export(fresh, @kernel.DirPath::make(["Client"]))
  assert_eq(@kernel.deps_of_library(lib2).length(), 1)
  // ... cannot be loaded without SafeLib
  let missing = try {
    ignore(
      @kernel.safe_import(
        lib2,
        Dvo_or_vi("client-1"),
        @kernel.empty_environment(),
      ),
    )
    false
  } catch {
    @lib.UserError(_, pp) =>
      @lib.string_of_ppcmds(pp).has_prefix("Reference to unknown module")
    _ => false
  }
  assert_true(missing)
  // ... nor with a different digest of SafeLib
  let (_, other) = @kernel.safe_import(
    lib,
    Dvo_or_vi("safe-lib-2"),
    @kernel.empty_environment(),
  )
  let inconsistent = try {
    ignore(@kernel.safe_import(lib2, Dvo_or_vi("client-1"), other))
    false
  } catch {
    @lib.UserError(_, pp) =>
      @lib.string_of_ppcmds(pp).has_prefix("Inconsistent assumptions")
    _ => false
  }
  assert_true(inconsistent)
  // ... but can be with the right one
  let (_, ok) = @kernel.safe_import(
    lib,
    Dvo_or_vi("safe-lib-1"),
    @kernel.empty_environment(),
  )
  let (_, ok) = @kernel.safe_import(lib2, Dvo_or_vi("client-1"), ok)
  assert_true(
    @kernel.env_of_safe_env(ok).mem_constant(
      @kernel.KerPair::make2(MPfile(@kernel.DirPath::make(["Client"])), "two"),
    ),
  )
}

///|
/// Named universe levels of the section tests (as declared by
/// [Universe u v.] in a polymorphic section).
fn sft_named_level(uid : Int32) -> @kernel.Level {
  @kernel.Level::make(@kernel.UGlobal::make(sft_dp(), "", uid))
}

///|
fn sft_poly_def(
  body : @kernel.Constr,
  ty : @kernel.Constr,
  auctx : @kernel.AbstractContext,
) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: Some(ty),
    definition_entry_universes: Polymorphic_entry(auctx),
    definition_entry_inline_code: false,
  })
}

///|
fn sft_type_u(l : @kernel.Level) -> @kernel.Constr {
  @kernel.mk_type(@kernel.Universe::make(l))
}

///|
test "safe_typing: section universes are abstracted at section closing" {
  let (senv, _) = sft_library()
  let senv = @kernel.safe_open_section(senv)
  // Universes u v. Constraint u < v.
  let u = sft_named_level(1)
  let v = sft_named_level(2)
  let lt : @kernel.UnivConstraint = { left: u, kind: Lt, right: v, }
  let uctx = @kernel.UContext::make(
    { quals: [], univs: [Name("u"), Name("v")], },
    { quals: [], univs: [u, v], },
    {
      elims: @sorted_set.SortedSet::empty(),
      univs: @sorted_set.SortedSet::singleton(lt),
    },
  )
  let senv = @kernel.push_section_context(uctx, senv)
  // Polymorphic Definition idT : Type@{u} -> Type@{u} := fun A => A.
  let ty_u = sft_type_u(u)
  let (idt, senv) = @kernel.add_constant(
    "idT",
    sft_poly_def(
      Lambda(sft_na("A"), ty_u, Rel(1)),
      Prod(sft_na("A"), ty_u, ty_u),
      @kernel.empty_abstract_context,
    ),
    senv,
  )
  // Polymorphic Definition useT := idT.
  let (uset, senv) = @kernel.add_constant(
    "useT",
    sft_poly_def(
      sft_const(idt),
      Prod(sft_na("A"), ty_u, ty_u),
      @kernel.empty_abstract_context,
    ),
    senv,
  )
  // Polymorphic Definition k@{w} : Type@{w} -> Type@{u} -> Type@{w} :=
  //   fun A B => A.   (with its own universe w, bound as Var 0)
  let w = @kernel.Level::make_var(0)
  let k_auctx : @kernel.AbstractContext = {
    names: { quals: [], univs: [Name("w")], },
    constraints: @kernel.empty_pconstraints,
  }
  let (k, senv) = @kernel.add_constant(
    "k",
    sft_poly_def(
      Lambda(sft_na("A"), sft_type_u(w), Lambda(sft_na("B"), ty_u, Rel(2))),
      Prod(sft_na("A"), sft_type_u(w), Prod(sft_na("B"), ty_u, sft_type_u(w))),
      k_auctx,
    ),
    senv,
  )
  // Polymorphic Inductive box (A : Type@{u}) : Type@{u} := mk : A -> box A.
  let box_entry : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([
      LocalAssum(sft_na("A"), ty_u),
    ]),
    mind_entry_inds: [
      {
        mind_entry_typename: "box",
        mind_entry_arity: ty_u,
        mind_entry_consnames: ["mk"],
        mind_entry_lc: [Prod(sft_na("a"), Rel(1), App(Rel(3), [Rel(2)]))],
      },
    ],
    mind_entry_universes: Polymorphic_ind_entry(@kernel.empty_abstract_context),
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let ((box_, _), senv) = @kernel.add_mind("box", box_entry, senv)
  let senv = @kernel.safe_close_section(senv)
  let env = @kernel.env_of_safe_env(senv)
  // The section universes u, v became the bound variables 0, 1; the
  // section constraint is abstracted along.
  let var0 = @kernel.Level::make_var(0)
  let var1 = @kernel.Level::make_var(1)
  let var_lt : @kernel.UnivConstraint = { left: var0, kind: Lt, right: var1, }
  let sec_auctx : @kernel.AbstractContext = {
    names: { quals: [], univs: [Name("u"), Name("v")], },
    constraints: {
      elims: @sorted_set.SortedSet::empty(),
      univs: @sorted_set.SortedSet::singleton(var_lt),
    },
  }
  let idt_cb = env.lookup_constant(idt)
  assert_eq(idt_cb.const_universes, Polymorphic(sec_auctx))
  let ty_v0 = sft_type_u(var0)
  assert_true(
    @kernel.eq_constr(idt_cb.const_type, Prod(sft_na("A"), ty_v0, ty_v0)),
  )
  match idt_cb.const_body {
    Def(b) =>
      assert_true(@kernel.eq_constr(b, Lambda(sft_na("A"), ty_v0, Rel(1))))
    _ => fail("idT should be a definition")
  }
  // useT := idT@{Var0 Var1}: the reference to idT is applied to the
  // section instance, abstracted.
  let uset_cb = env.lookup_constant(uset)
  assert_eq(uset_cb.const_universes, Polymorphic(sec_auctx))
  match uset_cb.const_body {
    Def(b) =>
      assert_true(
        @kernel.eq_constr(b, Const(idt, { quals: [], univs: [var0, var1], })),
      )
    _ => fail("useT should be a definition")
  }
  // k: the section universes come first, its own universe w is lifted to
  // Var 2.
  let k_cb = env.lookup_constant(k)
  assert_eq(
    k_cb.const_universes,
    Polymorphic({
      names: { quals: [], univs: [Name("u"), Name("v"), Name("w")], },
      constraints: sec_auctx.constraints,
    }),
  )
  let ty_v2 = sft_type_u(@kernel.Level::make_var(2))
  match k_cb.const_body {
    Def(b) =>
      assert_true(
        @kernel.eq_constr(
          b,
          Lambda(sft_na("A"), ty_v2, Lambda(sft_na("B"), ty_v0, Rel(2))),
        ),
      )
    _ => fail("k should be a definition")
  }
  // box: the parameter and arity live in Type@{Var0}.
  let mib = env.lookup_mind(box_)
  assert_eq(mib.mind_universes, Polymorphic(sec_auctx))
  match mib.mind_params_ctxt.oldest_first() {
    [LocalAssum(_, t)] => assert_true(@kernel.eq_constr(t, ty_v0))
    _ => fail("box should have one parameter")
  }
  assert_true(
    @kernel.eq_constr(
      mib.mind_packets[0].mind_user_arity,
      Prod(sft_na("A"), ty_v0, ty_v0),
    ),
  )
}

///|
test "safe_typing: functor instance of an opaque proof filled afterwards" {
  // delayed proofs may stay unfilled at the end of a module (-async-proofs)
  let delayed0 = @kernel.allow_delayed_constants.val
  @kernel.allow_delayed_constants.val = true
  defer {
    @kernel.allow_delayed_constants.val = delayed0
  }
  let (senv, mp) = sft_library()
  let nat = sft_nat()
  // Module Type T. Parameter c : nat. End T.
  let (t, senv) = @kernel.start_modtype("T", senv)
  let (_, senv) = @kernel.add_constant("c", sft_param(nat), senv)
  let (_, senv) = @kernel.end_modtype("T", senv)
  // Module M. Definition c := O. End M.
  let (m, senv) = @kernel.start_module("M", senv)
  let (_, senv) = @kernel.add_constant("c", sft_def(sft_cstr(1), ty=nat), senv)
  let (_, senv) = @kernel.end_module("M", None, senv)
  // Module F (X : T). Lemma e : nat. Proof. exact X.c. Qed. End F.
  // with the proof delayed: not filled when F is applied
  let (f, senv) = @kernel.start_module("F", senv)
  let x = @kernel.MBId::make(sft_dp(), "X")
  let (_, senv) = @kernel.safe_add_module_parameter(x, MEident(t), None, senv)
  let (e, senv) = @kernel.add_constant("e", sft_opaque(nat), senv)
  let h = @kernel.opaque_handle_of_constant(e, senv).unwrap()
  let xc = sft_const(@kernel.KerPair::make2(MPbound(x), "c"))
  let cert = @kernel.check_opaque(admit=false, senv, h, sft_no_eff(xc))
  let (_, senv) = @kernel.end_module("F", None, senv)
  // Module FM := F M.
  let ((fm, _), senv) = @kernel.safe_add_module(
    "FM",
    MExpr([], MEapply(MEident(f), m), None),
    None,
    senv,
  )
  assert_eq(fm, MPdot(mp, "FM"))
  assert_false(@kernel.is_filled_opaque(h, senv))
  let senv = @kernel.fill_opaque(cert, senv)
  let env = @kernel.env_of_safe_env(senv)
  let mc = sft_const(@kernel.KerPair::make2(m, "c"))
  let o = match
    env.lookup_constant(@kernel.KerPair::make2(fm, "e")).const_body {
    OpaqueDef(o) => o
    _ => fail("FM.e should be opaque")
  }
  // the body of the instance is substituted ...
  guard o.local_body() is Some(b) else { fail("FM.e should have a body") }
  assert_true(@kernel.eq_constr(b, mc))
  assert_true(@kernel.eq_constr(@kernel.infer(env, b).uj_type, nat))
  // ... and so is the proof of a compiled library: the entry of the
  // handle in the opaque table with the substitution
  let o2 : @kernel.OpaqueProof = @clib.vo_of_bytes(@clib.vo_to_bytes(o))
  guard o2.repr is Indirect(substs) else { fail("FM.e should be indirect") }
  assert_false(substs.is_empty())
  assert_eq(o2.handle, o.handle)
  let fetched = o2.force((_, i) => {
    assert_eq(i, h)
    Some(xc)
  })
  guard fetched is Some(b2) else { fail("FM.e should have a body") }
  assert_true(@kernel.eq_constr(b2, mc))
}

///|
test "subst_opaque: private universes of an unfilled proof, set by filling" {
  let dp = sft_dp()
  let o = @kernel.OpaqueProof::make(
    None,
    (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty()),
    Some((dp, 0)),
  )
  o.repr = Here(None, true)
  let x = @kernel.MBId::make(dp, "X")
  let subst = @kernel.map_mbid(
    x,
    MPfile(dp),
    @kernel.DeltaResolver::empty(MPfile(dp)),
  )
  let so = @kernel.subst_opaque(subst, o)
  assert_true(so.repr is Delayed(_, _))
  // [fill_opaque] writes the base record
  let lvl = @kernel.Level::set()
  o.repr = Here(Some(@kernel.mk_set), true)
  o.private_univs = (
    @sorted_set.SortedSet::singleton(lvl),
    @sorted_set.SortedSet::empty(),
  )
  assert_true(so.get_private_univs().0.contains(lvl))
  assert_true(so.local_body() is Some(_))
}
