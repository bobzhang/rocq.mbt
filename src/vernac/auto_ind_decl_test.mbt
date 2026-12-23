// Tests for auto_ind_decl.mbt / auto_ind_decl_part2.mbt: the boolean
// equality scheme ("beq"), and the Boolean->Leibniz / Leibniz->Boolean /
// decidable equality schemes built with tactics. [aidt_setup name] starts
// the compilation unit [name], declares the arrow notation (as
// [cit_setup], com_inductive_test.mbt) and declares, with the usual Rocqlib
// registrations (the inductive types are declared with their default
// elimination schemes, through
// [DeclareInd.declare_mutual_inductive_with_eliminations]):
//   Inductive bool : Set := true | false.
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive eq (A : Set) (x : A) : A -> Prop := eq_refl : eq A x x.
//   Inductive and (A B : Prop) : Prop := conj : A -> B -> and A B.
//   Inductive True : Prop := I.
//   Inductive False : Prop := .
//   Create HintDb core.
//   #[global] Hint Resolve I conj eq_refl left right : core.
//   Definition not (A : Prop) := A -> False.
//   Definition eq_sym, eq_trans, f_equal (on [eq] above), with the
//   registrations core.eq.{ind,rect,rec,sym,trans,congr} and
//   core.False.{ind,rect}.
//   Scheme Rewriting for eq.
//   Inductive sumbool (A B : Prop) : Set := left : A -> .. | right : B -> ..
//   Definition andb (a b : bool) : bool := match a with true => b | false => false end.
//   Axiom andb_prop : forall a b, andb a b = true -> a = true /\ b = true.
//   Axiom andb_true_intro : forall a b, a = true /\ b = true -> andb a b = true.

///|
fn aidt_anon() -> @kernel.BinderAnnot {
  { name: Anonymous, relevance: Relevant, }
}

///|
fn aidt_ind(
  dp : @kernel.DirPath,
  name : String,
  params : Array[@kernel.RelDecl],
  arity : @kernel.Constr,
  cons : Array[String],
  lc : Array[@kernel.Constr],
  finite~ : @kernel.RecursivityKind = Finite,
) -> @kernel.Inductive raise {
  let e : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first(params),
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
  // declared as the vernacular does, with the default schemes
  ignore(dp)
  let kn = @vernac.declare_mutual_inductive_with_eliminations(
    poly=aidt_mono,
    e,
    (
      MonomorphicEntry(
        @kernel.empty_context_set,
        @sorted_map.SortedMap::empty(),
      ),
      @engine.empty_binders,
    ),
    @list.List([]),
  )
  { mind: kn, idx: 0, }
}

///|
/// A [Definition] with a body, declared as [Vernacentries.vernac_definition]
/// does.
fn aidt_def(s : String) -> Unit raise {
  guard cit_parse(s).v.expr
    is VernacSynPure(
      VernacDefinition(
        (_, kind),
        ({ v: Name(name), .. }, udecl),
        DefineBody(bl, None, c, typ),
      ),
    ) else {
    fail("\{s}: not a definition with a body")
  }
  @vernac.do_definition(
    name~,
    sealed_=false,
    poly=aidt_mono,
    kind~,
    udecl,
    bl,
    None,
    c,
    typ,
  )
}

///|
fn aidt_reg(s : String, gr : @kernel.GlobRef) -> Unit raise {
  @library.register_ref(SuperGlobal, s, gr)
}

///|
/// The objects of the prelude described above.
struct AidtPrelude {
  dp : @kernel.DirPath
  bool_ind : @kernel.Inductive
  nat_ind : @kernel.Inductive
}

///|
fn AidtPrelude::bool(self : AidtPrelude) -> @kernel.Constr {
  @kernel.mk_ind(self.bool_ind)
}

///|
fn AidtPrelude::tt(self : AidtPrelude) -> @kernel.Constr {
  @kernel.mk_construct({ ind: self.bool_ind, idx: 1, })
}

///|
fn AidtPrelude::ff(self : AidtPrelude) -> @kernel.Constr {
  @kernel.mk_construct({ ind: self.bool_ind, idx: 2, })
}

///|
fn AidtPrelude::num(self : AidtPrelude, n : Int32) -> @kernel.Constr {
  let mut c = @kernel.mk_construct({ ind: self.nat_ind, idx: 1, })
  for _ in 0..<n {
    c = @kernel.mk_app(@kernel.mk_construct({ ind: self.nat_ind, idx: 2, }), [c])
  }
  c
}

///|
fn aidt_setup(name : String) -> AidtPrelude raise {
  let dp = asm_t_fresh(name)
  // as Coqinit does by default
  @library.Global::set_indices_matter(false)
  // the arrow notation of Corelib's Init/Notations.v
  cit_arrow_notation()
  // Create HintDb core. (Logic.v)
  if !@tactics.current_db_names().contains("core") {
    @tactics.create_hint_db(
      false, "core", @kernel.transparent_state_full, false,
    )
  }
  let set = @kernel.mk_set
  let prop = @kernel.mk_prop
  // bool
  let bool_ind = aidt_ind(dp, "bool", [], set, ["true", "false"], [
    Rel(1),
    Rel(1),
  ])
  let bool = @kernel.mk_ind(bool_ind)
  let tt = @kernel.mk_construct({ ind: bool_ind, idx: 1, })
  let ff = @kernel.mk_construct({ ind: bool_ind, idx: 2, })
  aidt_reg("core.bool.type", IndRef(bool_ind))
  aidt_reg("core.bool.true", ConstructRef({ ind: bool_ind, idx: 1, }))
  aidt_reg("core.bool.false", ConstructRef({ ind: bool_ind, idx: 2, }))
  // nat
  let nat_ind = aidt_ind(dp, "nat", [], set, ["O", "S"], [
    Rel(1),
    Prod(asm_t_na("n"), Rel(1), Rel(2)),
  ])
  aidt_reg("core.nat.type", IndRef(nat_ind))
  // eq (A : Set) (x : A) : A -> Prop
  let eq_ind = aidt_ind(
    dp,
    "eq",
    [LocalAssum(asm_t_na("A"), set), LocalAssum(asm_t_na("x"), Rel(1))],
    Prod(aidt_anon(), Rel(2), prop),
    ["eq_refl"],
    [App(Rel(3), [Rel(2), Rel(1), Rel(1)])],
  )
  let eq = @kernel.mk_ind(eq_ind)
  aidt_reg("core.eq.type", IndRef(eq_ind))
  aidt_reg("core.eq.refl", ConstructRef({ ind: eq_ind, idx: 1, }))
  // and (A B : Prop) : Prop
  let and_ind = aidt_ind(
    dp,
    "and",
    [LocalAssum(asm_t_na("A"), prop), LocalAssum(asm_t_na("B"), prop)],
    prop,
    ["conj"],
    [
      Prod(
        aidt_anon(),
        Rel(2),
        Prod(aidt_anon(), Rel(2), App(Rel(5), [Rel(4), Rel(3)])),
      ),
    ],
  )
  let and_ = @kernel.mk_ind(and_ind)
  aidt_reg("core.and.type", IndRef(and_ind))
  aidt_reg("core.and.conj", ConstructRef({ ind: and_ind, idx: 1, }))
  // True, False, not
  let true_ind = aidt_ind(dp, "True", [], prop, ["I"], [Rel(1)])
  aidt_reg("core.True.type", IndRef(true_ind))
  aidt_reg("core.True.I", ConstructRef({ ind: true_ind, idx: 1, }))
  let false_ind = aidt_ind(dp, "False", [], prop, [], [])
  aidt_reg("core.False.type", IndRef(false_ind))
  let not_kn = @library.Global::add_constant(
    "not",
    asm_t_def(
      Lambda(
        asm_t_na("A"),
        prop,
        Prod(aidt_anon(), Rel(1), @kernel.mk_ind(false_ind)),
      ),
    ),
  )
  asm_t_push(dp, "not", ConstRef(not_kn))
  aidt_reg("core.not.type", ConstRef(not_kn))
  // the eliminators and lemmas on eq used by the tactics
  aidt_reg("core.eq.ind", cit_global("eq_ind"))
  aidt_reg("core.eq.rect", cit_global("eq_rect"))
  aidt_reg("core.eq.rec", cit_global("eq_rec"))
  aidt_reg("core.False.ind", cit_global("False_ind"))
  aidt_reg("core.False.rect", cit_global("False_rect"))
  aidt_def(
    "Definition eq_sym (A : Set) (x y : A) (H : eq A x y) : eq A y x := eq_ind A x (fun y0 => eq A y0 x) (eq_refl A x) y H.",
  )
  aidt_reg("core.eq.sym", cit_global("eq_sym"))
  aidt_def(
    "Definition eq_trans (A : Set) (x y z : A) (H1 : eq A x y) (H2 : eq A y z) : eq A x z := eq_ind A y (fun z0 => eq A x z0) H1 z H2.",
  )
  aidt_reg("core.eq.trans", cit_global("eq_trans"))
  aidt_def(
    "Definition f_equal (A B : Set) (f : A -> B) (x y : A) (H : eq A x y) : eq B (f x) (f y) := eq_ind A x (fun y0 => eq B (f x) (f y0)) (eq_refl B (f x)) y H.",
  )
  aidt_reg("core.eq.congr", cit_global("f_equal"))
  // Scheme Rewriting for eq.
  @vernac.declare_rewriting_schemes(poly=aidt_mono, eq_ind)
  // sumbool (A B : Prop) : Set
  let sumbool_ind = aidt_ind(
    dp,
    "sumbool",
    [LocalAssum(asm_t_na("A"), prop), LocalAssum(asm_t_na("B"), prop)],
    set,
    ["left", "right"],
    [
      Prod(aidt_anon(), Rel(2), App(Rel(4), [Rel(3), Rel(2)])),
      Prod(aidt_anon(), Rel(1), App(Rel(4), [Rel(3), Rel(2)])),
    ],
  )
  aidt_reg("core.sumbool.type", IndRef(sumbool_ind))
  aidt_reg("core.sumbool.left", ConstructRef({ ind: sumbool_ind, idx: 1, }))
  aidt_reg("core.sumbool.right", ConstructRef({ ind: sumbool_ind, idx: 2, }))
  // #[global] Hint Resolve I conj eq_refl left right : core.
  let info : @pretyping.HintInfo = @tactics.empty_hint_info()
  @tactics.add_hints(
    locality=SuperGlobal,
    @list.List(["core"]),
    HintsResolveEntry(
      @list.List([
        (info, false, ConstructRef({ ind: true_ind, idx: 1, })),
        (info, false, ConstructRef({ ind: and_ind, idx: 1, })),
        (info, false, ConstructRef({ ind: eq_ind, idx: 1, })),
        (info, false, ConstructRef({ ind: sumbool_ind, idx: 1, })),
        (info, false, ConstructRef({ ind: sumbool_ind, idx: 2, })),
      ]),
    ),
  )
  // andb (a b : bool) : bool (under [a; b]: Rel 2 = a, Rel 1 = b)
  let andb_body : @kernel.Constr = Lambda(
    asm_t_na("a"),
    bool,
    Lambda(
      asm_t_na("b"),
      bool,
      Case(
        {
          ind: bool_ind,
          npar: 0,
          cstr_ndecls: [0, 0],
          cstr_nargs: [0, 0],
          style: IfStyle,
        },
        @kernel.empty_instance,
        [],
        { names: [aidt_anon()], body: bool, relevance: Relevant, },
        NoInvert,
        Rel(2),
        [{ names: [], body: Rel(1), }, { names: [], body: ff, }],
      ),
    ),
  )
  let andb_kn = @library.Global::add_constant("andb", asm_t_def(andb_body))
  asm_t_push(dp, "andb", ConstRef(andb_kn))
  aidt_reg("core.bool.andb", ConstRef(andb_kn))
  let andb = @kernel.mk_const(andb_kn)
  let eqb = (x : @kernel.Constr, y : @kernel.Constr) => {
    @kernel.mk_app(eq, [bool, x, y])
  }
  // andb_prop : forall a b, andb a b = true -> a = true /\ b = true
  let andb_prop_kn = @library.Global::add_constant(
    "andb_prop",
    asm_t_param(
      Prod(
        asm_t_na("a"),
        bool,
        Prod(
          asm_t_na("b"),
          bool,
          Prod(
            aidt_anon(),
            eqb(@kernel.mk_app(andb, [Rel(2), Rel(1)]), tt),
            @kernel.mk_app(and_, [eqb(Rel(3), tt), eqb(Rel(2), tt)]),
          ),
        ),
      ),
    ),
  )
  asm_t_push(dp, "andb_prop", ConstRef(andb_prop_kn))
  aidt_reg("core.bool.andb_prop", ConstRef(andb_prop_kn))
  // andb_true_intro : forall a b, a = true /\ b = true -> andb a b = true
  let andb_true_intro_kn = @library.Global::add_constant(
    "andb_true_intro",
    asm_t_param(
      Prod(
        asm_t_na("a"),
        bool,
        Prod(
          asm_t_na("b"),
          bool,
          Prod(
            aidt_anon(),
            @kernel.mk_app(and_, [eqb(Rel(2), tt), eqb(Rel(1), tt)]),
            eqb(@kernel.mk_app(andb, [Rel(3), Rel(2)]), tt),
          ),
        ),
      ),
    ),
  )
  asm_t_push(dp, "andb_true_intro", ConstRef(andb_true_intro_kn))
  aidt_reg("core.bool.andb_true_intro", ConstRef(andb_true_intro_kn))
  { dp, bool_ind, nat_ind, }
}

///|
let aidt_mono : @engine.PolyFlags = @engine.PolyFlags::of_univ_poly(false)

///|
/// Generates the scheme [kind] for the (one-inductive) block [mind] and
/// returns the constant it defines for [mind].
fn aidt_scheme(
  kind : @tactics.SchemeKind[@tactics.Mutual],
  mind : @kernel.Constant,
) -> @kernel.Constant raise {
  @tactics.define_mutual_scheme(poly=aidt_mono, kind, @list.List([]), mind)
  match @tactics.lookup_scheme(kind, { mind, idx: 0, }) {
    Some(ConstRef(kn)) => kn
    _ => fail("scheme " + @tactics.scheme_kind_name(kind) + " not registered")
  }
}

///|
fn aidt_pr(c : @kernel.Constr) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @lib.string_of_ppcmds(@printing.pr_lconstr_env(env, sigma, c))
}

///|
/// The type of the constant [kn], printed.
fn aidt_type(kn : @kernel.Constant) -> String raise {
  let env = @library.Global::env()
  aidt_pr(env.lookup_constant(kn).const_type)
}

///|
/// The weak-head normal form of [f args].
fn aidt_eval(
  kn : @kernel.Constant,
  args : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  let env = @library.Global::env()
  env.whd_all(@kernel.mk_app(@kernel.mk_const(kn), args))
}

///|
/// The error raised by [f], as a short tag.
fn aidt_err(f : () -> Unit raise) -> String {
  try f() catch {
    e =>
      match @lib.Loc::strip(e) {
        @vernac.NoDecidabilityCoInductive => "NoDecidabilityCoInductive"
        @vernac.InductiveWithProduct => "InductiveWithProduct"
        @vernac.InductiveWithSort => "InductiveWithSort"
        @vernac.NonSingletonProp(_) => "NonSingletonProp"
        @vernac.DecidabilityIndicesNotSupported =>
          "DecidabilityIndicesNotSupported"
        @vernac.DecidabilityMutualNotSupported =>
          "DecidabilityMutualNotSupported"
        @vernac.ParameterWithoutEquality(_) => "ParameterWithoutEquality"
        @vernac.EqUnknown(s) => "EqUnknown " + s
        @vernac.UndefinedCst(s) => "UndefinedCst " + s
        e => "other: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
      }
  } noraise {
    _ => "no error"
  }
}

///|
test "beq scheme of bool: type, name and computation" {
  let p = aidt_setup("AidTestBool")
  let beq = aidt_scheme(@vernac.beq_scheme_kind, p.bool_ind.mind)
  inspect(beq.get_label(), content="bool_beq")
  inspect(aidt_type(beq), content="bool -> bool -> bool")
  assert_eq(aidt_eval(beq, [p.tt(), p.tt()]), p.tt())
  assert_eq(aidt_eval(beq, [p.ff(), p.ff()]), p.tt())
  assert_eq(aidt_eval(beq, [p.tt(), p.ff()]), p.ff())
  assert_eq(aidt_eval(beq, [p.ff(), p.tt()]), p.ff())
  // the scheme is registered (a second definition would redeclare
  // bool_beq, as upstream)
  assert_true(
    @tactics.lookup_scheme(@vernac.beq_scheme_kind, p.bool_ind)
    is Some(ConstRef(kn)) &&
    kn == beq,
  )
}

///|
test "beq scheme of nat: a fixpoint" {
  let p = aidt_setup("AidTestNat")
  let beq = aidt_scheme(@vernac.beq_scheme_kind, p.nat_ind.mind)
  inspect(beq.get_label(), content="nat_beq")
  inspect(aidt_type(beq), content="nat -> nat -> bool")
  let body = @library.Global::env().constant_opt_value_in(
    beq, @kernel.empty_instance,
  )
  match body {
    Some(Fix(_)) => ()
    Some(c) => fail("nat_beq is not a fixpoint: " + aidt_pr(c))
    None => fail("nat_beq has no body")
  }
  assert_eq(aidt_eval(beq, [p.num(0), p.num(0)]), p.tt())
  assert_eq(aidt_eval(beq, [p.num(3), p.num(3)]), p.tt())
  assert_eq(aidt_eval(beq, [p.num(1), p.num(0)]), p.ff())
  assert_eq(aidt_eval(beq, [p.num(0), p.num(2)]), p.ff())
  assert_eq(aidt_eval(beq, [p.num(2), p.num(3)]), p.ff())
}

///|
test "beq scheme of a parameterised inductive takes the equalities of the parameters" {
  let p = aidt_setup("AidTestOpt")
  // Inductive opt (A : Set) : Set := none | some : A -> opt A.
  let opt_ind = aidt_ind(
    p.dp,
    "opt",
    [LocalAssum(asm_t_na("A"), @kernel.mk_set)],
    @kernel.mk_set,
    ["none", "some"],
    [App(Rel(2), [Rel(1)]), Prod(asm_t_na("a"), Rel(1), App(Rel(3), [Rel(2)]))],
  )
  let beq = aidt_scheme(@vernac.beq_scheme_kind, opt_ind.mind)
  inspect(beq.get_label(), content="opt_beq")
  inspect(
    aidt_type(beq),
    content="forall A : Set, (A -> A -> bool) -> opt A -> opt A -> bool",
  )
  // opt_beq bool bool_beq (some true) (some true) = true
  let bool_beq = aidt_scheme(@vernac.beq_scheme_kind, p.bool_ind.mind)
  let some = (c : @kernel.Constr) => {
    @kernel.mk_app(@kernel.mk_construct({ ind: opt_ind, idx: 2, }), [
      p.bool(),
      c,
    ])
  }
  let none = @kernel.mk_app(@kernel.mk_construct({ ind: opt_ind, idx: 1, }), [
    p.bool(),
  ])
  let eqb = @kernel.mk_const(bool_beq)
  assert_eq(aidt_eval(beq, [p.bool(), eqb, some(p.tt()), some(p.tt())]), p.tt())
  assert_eq(aidt_eval(beq, [p.bool(), eqb, some(p.tt()), some(p.ff())]), p.ff())
  assert_eq(aidt_eval(beq, [p.bool(), eqb, none, none]), p.tt())
  assert_eq(aidt_eval(beq, [p.bool(), eqb, none, some(p.ff())]), p.ff())
}

///|
test "beq scheme errors" {
  let p = aidt_setup("AidTestErr")
  // CoInductive str : Set := cons : bool -> str -> str.
  let str_ind = aidt_ind(
    p.dp,
    "str",
    [],
    @kernel.mk_set,
    ["scons"],
    [Prod(asm_t_na("h"), p.bool(), Prod(asm_t_na("t"), Rel(2), Rel(3)))],
    finite=CoFinite,
  )
  inspect(
    aidt_err(() => ignore(aidt_scheme(@vernac.beq_scheme_kind, str_ind.mind))),
    content="NoDecidabilityCoInductive",
  )
  // Inductive fn_ : Set := mk : (bool -> bool) -> fn_.
  let fn_ind = aidt_ind(p.dp, "fn_", [], @kernel.mk_set, ["mk"], [
    Prod(aidt_anon(), Prod(aidt_anon(), p.bool(), p.bool()), Rel(2)),
  ])
  inspect(
    aidt_err(() => ignore(aidt_scheme(@vernac.beq_scheme_kind, fn_ind.mind))),
    content="InductiveWithProduct",
  )
  // Inductive two : Prop := A | B.
  let two_ind = aidt_ind(p.dp, "two", [], @kernel.mk_prop, ["A", "B"], [
    Rel(1),
    Rel(1),
  ])
  inspect(
    aidt_err(() => ignore(aidt_scheme(@vernac.beq_scheme_kind, two_ind.mind))),
    content="NonSingletonProp",
  )
  // Inductive ix : bool -> Set := ix0 : ix true.
  let ix_ind = aidt_ind(
    p.dp,
    "ix",
    [],
    Prod(aidt_anon(), p.bool(), @kernel.mk_set),
    ["ix0"],
    [App(Rel(1), [p.tt()])],
  )
  inspect(
    aidt_err(() => ignore(aidt_scheme(@vernac.eq_dec_scheme_kind, ix_ind.mind))),
    content="DecidabilityIndicesNotSupported",
  )
}

///|
test "decidable equality of bool, with its Boolean<->Leibniz lemmas" {
  let p = aidt_setup("AidTestDec")
  let dec = aidt_scheme(@vernac.eq_dec_scheme_kind, p.bool_ind.mind)
  inspect(
    aidt_type(dec),
    content="forall x y : bool, sumbool (eq bool x y) (not (eq bool x y))",
  )
  // the shape of the types is the one of test-suite/output/SchemeNames.out
  // (internal_fooSet_dec_bl); the beq scheme, declared here as a
  // dependency of eq_dec, is internal
  let bl = aidt_scheme(@vernac.bl_scheme_kind, p.bool_ind.mind)
  inspect(
    aidt_type(bl),
    content=(
      #|forall x : bool,
      #|(fun x0 : bool =>
      #| forall y : bool, eq bool (internal_bool_beq x0 y) true -> eq bool x0 y) x
    ),
  )
  let lb = aidt_scheme(@vernac.lb_scheme_kind, p.bool_ind.mind)
  inspect(
    aidt_type(lb),
    content=(
      #|forall x : bool,
      #|(fun x0 : bool =>
      #| forall y : bool, eq bool x0 y -> eq bool (internal_bool_beq x0 y) true) x
    ),
  )
  // the decision procedure computes
  let left = (c : @kernel.Constr) => {
    match c {
      App(Construct(cstr, _), _) => cstr.idx == 1
      _ => false
    }
  }
  assert_true(left(aidt_eval(dec, [p.tt(), p.tt()])))
  assert_false(left(aidt_eval(dec, [p.tt(), p.ff()])))
}
