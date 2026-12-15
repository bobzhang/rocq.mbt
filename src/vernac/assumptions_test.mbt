// Tests for assumptions.mbt: [Assumptions.assumptions] on a small library,
// printed with [Printer.pr_assumptionset] (the output of [Print
// Assumptions]). The library [AsmTest] declares:
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive Empty0 : Prop := .
//   Axiom ax : nat.
//   Definition d : nat := S ax.
//   Lemma th : nat. Proof. exact ax. Qed.           (filled opaque proof)
//   Lemma th_delayed : nat.                         (proof never filled)
//   Definition both : nat := (fun _ : nat => d) th.
//   Axiom f_ax : Empty0.
//   Definition from_false : nat := match f_ax return nat with end.
//   #[bypass_check(positivity)] Inductive unit_np : Set := tt_np.
//   Definition closed : nat := S O.

///|
fn asm_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn asm_t_ind_entry(
  name : String,
  arity : @kernel.Constr,
  cons : Array[String],
  lc : Array[@kernel.Constr],
  finite~ : @kernel.RecursivityKind = Finite,
) -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: None,
    mind_entry_finite: finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: name,
        mind_entry_arity: arity,
        mind_entry_consnames: cons,
        mind_entry_lc: lc,
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
}

///|
fn asm_t_def(body : @kernel.Constr) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
fn asm_t_param(ty : @kernel.Constr) -> @kernel.ConstantEntry {
  ParameterEntry({
    parameter_entry_secctx: None,
    parameter_entry_type: ty,
    parameter_entry_universes: Monomorphic_entry,
    parameter_entry_inline_code: None,
  })
}

///|
fn asm_t_opaque(ty : @kernel.Constr) -> @kernel.ConstantEntry {
  OpaqueEntry({
    opaque_entry_body: (),
    opaque_entry_secctx: @sorted_set.SortedSet::empty(),
    opaque_entry_type: ty,
    opaque_entry_universes: Monomorphic_entry,
  })
}

///|
/// Start a fresh compilation unit [name].
fn asm_t_fresh(name : String) -> @kernel.DirPath raise {
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  dp
}

///|
fn asm_t_push(
  dp : @kernel.DirPath,
  name : String,
  gr : @kernel.GlobRef,
) -> Unit raise {
  @library.Nametab::push(Until(1), @library.make_path(dp, name), gr)
}

///|
/// Opaque proofs are stored eagerly: an unfilled proof cannot be read.
let asm_t_accessor : @library.IndirectAccessor = {
  access_proof: o => {
    o
    .local_body()
    .map(c => {
      (
        c,
        @kernel.DelayedUniverses::PrivateMonomorphic(@kernel.empty_context_set),
      )
    })
  },
  access_unchecked: _ => false,
}

///|
/// The same accessor, but every opaque table is "unchecked".
let asm_t_unchecked_accessor : @library.IndirectAccessor = {
  access_proof: asm_t_accessor.access_proof,
  access_unchecked: _ => true,
}

///|
fn asm_t_print(
  theory : @printing.TheoryAssumptions,
  m : @sorted_map.SortedMap[@printing.ContextObject, @kernel.Constr],
) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @lib.string_of_ppcmds(@printing.pr_assumptionset(env, sigma, theory, m))
}

///|
fn asm_t_print_assumptions(
  add_opaque~ : Bool = false,
  add_transparent~ : Bool = false,
  access~ : @library.IndirectAccessor = asm_t_accessor,
  grs : Array[@kernel.GlobRef],
) -> String raise {
  let (theory, m) = @vernac.assumptions(
    add_opaque~,
    add_transparent~,
    access,
    @kernel.transparent_state_full,
    @list.List(grs),
  )
  asm_t_print(theory, m)
}

///|
/// Declares the library [AsmTest] described above; returns its dirpath.
fn asm_t_setup() -> @kernel.DirPath raise {
  let dp = asm_t_fresh("AsmTest")
  let kn = (s : String) => @kernel.KerPair::make2(MPfile(dp), s)
  let (nat_kn, _) = @library.Global::add_mind(
    "nat",
    asm_t_ind_entry("nat", @kernel.mk_set, ["O", "S"], [
      Rel(1),
      Prod(asm_t_na("n"), Rel(1), Rel(2)),
    ]),
  )
  let nat_ind : @kernel.Inductive = { mind: nat_kn, idx: 0, }
  let nat = @kernel.mk_ind(nat_ind)
  let s = @kernel.mk_construct({ ind: nat_ind, idx: 2, })
  asm_t_push(dp, "nat", IndRef(nat_ind))
  asm_t_push(dp, "O", ConstructRef({ ind: nat_ind, idx: 1, }))
  asm_t_push(dp, "S", ConstructRef({ ind: nat_ind, idx: 2, }))
  let (empty_kn, _) = @library.Global::add_mind(
    "Empty0",
    asm_t_ind_entry("Empty0", @kernel.mk_prop, [], []),
  )
  let empty_ind : @kernel.Inductive = { mind: empty_kn, idx: 0, }
  asm_t_push(dp, "Empty0", IndRef(empty_ind))
  let ax = @library.Global::add_constant("ax", asm_t_param(nat))
  asm_t_push(dp, "ax", ConstRef(ax))
  let d = @library.Global::add_constant(
    "d",
    asm_t_def(@kernel.mk_app(s, [@kernel.mk_const(ax)])),
  )
  asm_t_push(dp, "d", ConstRef(d))
  // th: an opaque proof, filled through the kernel certificate
  let th = @library.Global::add_constant("th", asm_t_opaque(nat))
  asm_t_push(dp, "th", ConstRef(th))
  let h = @kernel.opaque_handle_of_constant(th, @library.Global::safe_env()).unwrap()
  let cert = @kernel.check_opaque(
    admit=false,
    @library.Global::safe_env(),
    h,
    (
      (@kernel.mk_const(ax), @kernel.empty_context_set),
      @kernel.empty_private_constants(),
    ),
  )
  @library.Global::fill_opaque(cert)
  // th_delayed: never filled
  let th_delayed = @library.Global::add_constant(
    "th_delayed",
    asm_t_opaque(nat),
  )
  asm_t_push(dp, "th_delayed", ConstRef(th_delayed))
  let both = @library.Global::add_constant(
    "both",
    asm_t_def(
      @kernel.mk_app(Lambda(asm_t_na("x"), nat, @kernel.mk_const(d)), [
        @kernel.mk_const(th),
      ]),
    ),
  )
  asm_t_push(dp, "both", ConstRef(both))
  let f_ax = @library.Global::add_constant(
    "f_ax",
    asm_t_param(@kernel.mk_ind(empty_ind)),
  )
  asm_t_push(dp, "f_ax", ConstRef(f_ax))
  let from_false = @library.Global::add_constant(
    "from_false",
    asm_t_def(
      Case(
        {
          ind: empty_ind,
          npar: 0,
          cstr_ndecls: [],
          cstr_nargs: [],
          style: MatchStyle,
        },
        @kernel.empty_instance,
        [],
        { names: [@kernel.anon_relevant()], body: nat, relevance: Relevant, },
        NoInvert,
        @kernel.mk_const(f_ax),
        [],
      ),
    ),
  )
  asm_t_push(dp, "from_false", ConstRef(from_false))
  let flags = @library.Global::typing_flags()
  let (unit_np, _) = @library.Global::add_mind(
    typing_flags={ ..flags, check_positive: false, },
    "unit_np",
    asm_t_ind_entry("unit_np", @kernel.mk_set, ["tt_np"], [Rel(1)]),
  )
  asm_t_push(dp, "unit_np", IndRef({ mind: unit_np, idx: 0, }))
  asm_t_push(
    dp,
    "tt_np",
    ConstructRef({ ind: { mind: unit_np, idx: 0, }, idx: 1, }),
  )
  let closed = @library.Global::add_constant(
    "closed",
    asm_t_def(
      @kernel.mk_app(s, [@kernel.mk_construct({ ind: nat_ind, idx: 1, })]),
    ),
  )
  asm_t_push(dp, "closed", ConstRef(closed))
  ignore(kn)
  dp
}

///|
test "assumptions: axioms, opaque and transparent constants" {
  let dp = asm_t_setup()
  let c = (s : String) => {
    @kernel.GlobRef::ConstRef(@kernel.KerPair::make2(MPfile(dp), s))
  }
  // Print Assumptions closed.
  assert_eq(
    asm_t_print_assumptions([c("closed")]),
    "Closed under the global context",
  )
  // Print Assumptions d.
  assert_eq(asm_t_print_assumptions([c("d")]), "Axioms:\nax : nat")
  // the axiom itself
  assert_eq(asm_t_print_assumptions([c("ax")]), "Axioms:\nax : nat")
  // Print Assumptions both: th is opaque, its body is traversed.
  assert_eq(asm_t_print_assumptions([c("both")]), "Axioms:\nax : nat")
  // Print Opaque Dependencies both.
  assert_eq(
    asm_t_print_assumptions(add_opaque=true, [c("both")]),
    "Axioms:\nax : nat\nOpaque constants:\nth :\nnat",
  )
  // Print All Dependencies both.
  assert_eq(
    asm_t_print_assumptions(add_opaque=true, add_transparent=true, [c("both")]),
    "Transparent constants:\nd :\nnat\nboth :\nnat\nAxioms:\nax : nat\nOpaque constants:\nth :\nnat",
  )
  // Print Transparent Dependencies both.
  assert_eq(
    asm_t_print_assumptions(add_transparent=true, [c("both")]),
    "Transparent constants:\nth :\nnat\nd :\nnat\nboth :\nnat\nAxioms:\nax : nat",
  )
  // An opaque proof from an unchecked table.
  assert_eq(
    asm_t_print_assumptions(access=asm_t_unchecked_accessor, [c("th")]),
    "Axioms:\nax : nat\nth has an opaque proof not checked by the kernel.",
  )
  // An opaque proof whose body cannot be read (a warning is emitted).
  assert_eq(
    asm_t_print_assumptions([c("th_delayed")]),
    "Opaque proofs that could not be accessed:\nth_delayed : nat",
  )
  // An axiom used in a match on an empty type.
  assert_eq(
    asm_t_print_assumptions([c("from_false")]),
    "Axioms:\nf_ax : Empty0\nused in from_false to prove\n nat",
  )
  // An inductive type declared without the positivity check.
  let unit_np : @kernel.MutInd = @kernel.KerPair::make2(MPfile(dp), "unit_np")
  assert_eq(
    asm_t_print_assumptions([
      ConstructRef({ ind: { mind: unit_np, idx: 0, }, idx: 1, }),
    ]),
    "Axioms:\nunit_np is assumed to be positive.",
  )
  // Several references at once.
  assert_eq(
    asm_t_print_assumptions([c("d"), c("th_delayed"), c("from_false")]),
    "Axioms:\nf_ax : Empty0\nused in from_false to prove\n nat\nax : nat\nOpaque proofs that could not be accessed:\nth_delayed : nat",
  )
}

///|
test "assumptions: the dependency graph of traverse" {
  let dp = asm_t_setup()
  let c = (s : String) => {
    @kernel.GlobRef::ConstRef(@kernel.KerPair::make2(MPfile(dp), s))
  }
  let nat_ind : @kernel.Inductive = {
    mind: @kernel.KerPair::make2(MPfile(dp), "nat"),
    idx: 0,
  }
  let (curr, graph, ax2ty) = @vernac.traverse(
    asm_t_accessor,
    @list.List([c("both")]),
  )
  // the references directly used by [both]
  assert_eq(curr.to_array(), [c("both")])
  // [both] depends on [d] and [th] (and [nat] through its type)
  guard graph.get(c("both")) is Some(Some(deps)) else { fail("no both") }
  assert_eq(deps.to_array(), [c("d"), c("th"), IndRef(nat_ind)])
  guard graph.get(c("d")) is Some(Some(deps)) else { fail("no d") }
  assert_eq(deps.to_array(), [
    c("ax"),
    IndRef(nat_ind),
    ConstructRef({ ind: nat_ind, idx: 2, }),
  ])
  guard graph.get(c("th")) is Some(Some(deps)) else { fail("no th") }
  assert_eq(deps.to_array(), [c("ax"), IndRef(nat_ind)])
  // axioms have no contents
  assert_eq(graph.get(c("ax")), Some(None))
  // the inductive and its constructors share their (empty) dependencies
  assert_eq(
    graph.get(IndRef(nat_ind)),
    Some(Some(@sorted_set.SortedSet::empty())),
  )
  assert_eq(
    graph.get(ConstructRef({ ind: nat_ind, idx: 1, })),
    Some(Some(@sorted_set.SortedSet::empty())),
  )
  assert_true(ax2ty.is_empty())
  // a match on an empty type records the type it proves
  let (_, _, ax2ty) = @vernac.traverse(
    asm_t_accessor,
    @list.List([c("from_false")]),
  )
  guard ax2ty.get(c("f_ax")) is Some(More((gr, ctx, ty), tail=Empty)) else {
    fail("no use of f_ax")
  }
  assert_eq(gr, c("from_false"))
  assert_eq(ctx.length(), 0)
  assert_true(@kernel.eq_constr(ty, @kernel.mk_ind(nat_ind)))
}

///|
test "assumptions: section variables" {
  let dp = asm_t_fresh("AsmSecTest")
  let (nat_kn, _) = @library.Global::add_mind(
    "nat",
    asm_t_ind_entry("nat", @kernel.mk_set, ["O", "S"], [
      Rel(1),
      Prod(asm_t_na("n"), Rel(1), Rel(2)),
    ]),
  )
  let nat_ind : @kernel.Inductive = { mind: nat_kn, idx: 0, }
  let nat = @kernel.mk_ind(nat_ind)
  asm_t_push(dp, "nat", IndRef(nat_ind))
  @library.LibInterp::open_section("Sec")
  // Variable v : nat.  Let w : nat := S v.
  @library.Global::push_named_assum(("v", nat))
  @library.Global::push_named_def(
    (
      "w",
      {
        secdef_body: @kernel.mk_app(
          @kernel.mk_construct({ ind: nat_ind, idx: 2, }),
          [Var("v")],
        ),
        secdef_type: None,
      },
    ),
  )
  // Definition dv : nat := S w.
  let dv = @library.Global::add_constant(
    "dv",
    asm_t_def(
      @kernel.mk_app(@kernel.mk_construct({ ind: nat_ind, idx: 2, }), [Var("w")]),
    ),
  )
  // Print Assumptions dv: the Let is not an assumption, the variable is.
  assert_eq(
    asm_t_print_assumptions([ConstRef(dv)]),
    "Section Variables:\nv\n: nat",
  )
  assert_eq(
    asm_t_print_assumptions([VarRef("v")]),
    "Section Variables:\nv\n: nat",
  )
  assert_eq(
    asm_t_print_assumptions([VarRef("w")]),
    "Section Variables:\nv\n: nat",
  )
  ignore(@library.LibInterp::close_section())
  // After the section, dv is closed over v.
  assert_eq(
    asm_t_print_assumptions([ConstRef(dv)]),
    "Closed under the global context",
  )
}
