// Tests of the printing pipeline (externalisation by src/interp, then
// [Ppconstr] through the [Printer] entry points), compared with the output
// of upstream Rocq at the default width (78). Names declared here are
// prefixed by [pt] (the global environment and the notation tables are
// shared by all the tests of the package).
//
// [pt_setup ()] declares, on top of [it_setup ()]:
//   Definition pt_add : nat -> nat -> nat := fun n m => n.
//   Definition pt_mul : nat -> nat -> nat := fun n m => n.
//   Definition pt_eqn : nat -> nat -> Prop :=
//     fun n m => forall P : nat -> Prop, P n -> P m.
//   Definition pt_id : forall {A : Set} (x : A), A := fun A x => x.
//   Notation "A -> B" := (forall (_ : A), B)   (level 99, right assoc.)
//   Notation "x = y" := (pt_eqn x y)            (level 70, no assoc.)
//   Notation "x + y" := (pt_add x y) : pt_nat_scope  (level 50, left assoc.)
//   Notation "x * y" := (pt_mul x y) : pt_nat_scope  (level 40, left assoc.)
//   Open Scope pt_nat_scope.
// with the printing rules computed by [Metasyntax.make_pp_rule] for these
// notations. (Upstream, the arrow notation lives in [type_scope]; here it
// is a lonely notation, which does not change how it prints.)

///|
let pt_started : Ref[Bool] = Ref(false)

///|
fn pt_g(g : @pretyping.GlobConstrR) -> @pretyping.GlobConstr {
  @lib.DAst::make(g)
}

///|
fn pt_gref(gr : @kernel.GlobRef) -> @pretyping.GlobConstr {
  pt_g(GRef(gr, None))
}

///|
fn pt_gvar(id : String) -> @pretyping.GlobConstr {
  pt_g(GVar(id))
}

///|
fn pt_gapp(
  f : @pretyping.GlobConstr,
  args : Array[@pretyping.GlobConstr],
) -> @pretyping.GlobConstr {
  pt_g(GApp(f, @list.List(args)))
}

///|
fn pt_s() -> @kernel.Constr {
  @kernel.mk_construct(it_s_c())
}

///|
fn pt_o() -> @kernel.Constr {
  @kernel.mk_construct(it_o_c())
}

///|
fn pt_const(s : String) -> @kernel.Constr {
  @kernel.mk_const(it_kn(s))
}

///|
fn pt_mvar(
  lev : @interp.EntryRelativeLevel,
  side : @interp.Side?,
) -> @printing.Unparsing {
  UnpMetaVar({
    notation_subentry: InConstrEntry,
    notation_relative_level: lev,
    notation_position: side,
  })
}

///|
/// Declares the infix notation [x sym y] (interpretation [g], with
/// variables [x] and [y]) at [level], with the printing rule computed by
/// [Metasyntax.make_hunks] for an operator: [x " sym" brk(1,0) y] in a
/// [hov 0] box.
fn pt_declare_infix(
  sym : String,
  x : String,
  y : String,
  g : @pretyping.GlobConstr,
  level : Int32,
  left : @interp.EntryRelativeLevel,
  right : @interp.EntryRelativeLevel,
  scope : String?,
) -> Unit raise {
  let raw = x + " " + sym + " " + y
  let ntn = @interp.make_notation_key(
    InConstrEntry,
    @interp.decompose_raw_notation(raw).symbols,
  )
  let vars = [x, y]
  let mut m = @sorted_map.SortedMap::empty()
  for v in vars {
    m = m.insert(
      v,
      @interp.NotationVarInternalizationType::NtnInternTypeAny(None),
    )
  }
  let nenv : @interp.NotationInterpEnv = {
    ninterp_var_type: m,
    ninterp_raw_types: @list.List(vars.map(v => NtnRawTypeVar(NtnRawLeaf(v)))),
  }
  let (nc, _) = @interp.notation_constr_of_glob_constr(nenv, g)
  let typ : @interp.NotationVarType = NtnTypeVar(
    @interp.dummy_subscopes,
    NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
  )
  let pat : @interp.Interpretation = (@list.List(vars.map(v => (v, typ))), nc)
  @interp.declare_notation_level(
    ntn,
    (
      { notation_entry: InConstrEntry, notation_level: level, },
      @list.List([left, right]),
    ),
  )
  let which : @interp.NotationWithOptionalScope = match scope {
    None => LastLonelyNotation
    Some(sc) => NotationInScope(sc)
  }
  @interp.declare_notation(
    (which, ntn),
    pat,
    ((it_dp(), @kernel.DirPath::empty(), None), raw),
    use_=ParsingAndPrinting,
    None,
    None,
  )
  @printing.declare_generic_notation_printing_rules(ntn, {
    notation_printing_reserved: false,
    notation_printing_rules: {
      notation_printing_unparsing: @list.List([
        UnpBox(
          PpHOVB(0),
          @list.List([
            (None, pt_mvar(left, Some(Left))),
            (None, UnpTerminal(" " + sym)),
            (None, UnpCut(PpBrk(1, 0))),
            (None, pt_mvar(right, Some(Right))),
          ]),
        ),
      ]),
      notation_printing_level: level,
    },
  })
}

///|
fn pt_setup() -> @kernel.Env raise {
  ignore(it_setup())
  if !pt_started.val {
    pt_started.val = true
    let nat = it_nat()
    let first = @kernel.Constr::Lambda(
      it_na("n"),
      nat,
      Lambda(it_na("m"), nat, Rel(2)),
    )
    ignore(@library.Global::add_constant("pt_add", it_def(first)))
    it_push("pt_add", ConstRef(it_kn("pt_add")))
    ignore(@library.Global::add_constant("pt_mul", it_def(first)))
    it_push("pt_mul", ConstRef(it_kn("pt_mul")))
    // fun n m => forall P : nat -> Prop, P n -> P m
    let eqn = @kernel.Constr::Lambda(
      it_na("n"),
      nat,
      Lambda(
        it_na("m"),
        nat,
        Prod(
          it_na("P"),
          Prod(it_na("k"), nat, @kernel.mk_prop),
          Prod(
            { name: Anonymous, relevance: Relevant, },
            App(Rel(1), [Rel(3)]),
            App(Rel(2), [Rel(3)]),
          ),
        ),
      ),
    )
    ignore(@library.Global::add_constant("pt_eqn", it_def(eqn)))
    it_push("pt_eqn", ConstRef(it_kn("pt_eqn")))
    // pt_id, with A maximally implicit
    let id_body = @kernel.Constr::Lambda(
      it_na("A"),
      @kernel.mk_set,
      Lambda(it_na("x"), Rel(1), Rel(1)),
    )
    ignore(@library.Global::add_constant("pt_id", it_def(id_body)))
    it_push("pt_id", ConstRef(it_kn("pt_id")))
    let l : @interp.ManualImplicits = @list.List([
      @lib.CAst::make(Some((@kernel.Name::Name("A"), true))),
      @lib.CAst::make(None),
    ])
    @interp.declare_manual_implicits(false, ConstRef(it_kn("pt_id")), l)
    // Notations
    pt_declare_infix(
      "->",
      "A",
      "B",
      pt_g(GProd(Anonymous, None, Explicit, pt_gvar("A"), pt_gvar("B"))),
      99,
      LevelLt(99),
      LevelLe(200),
      None,
    )
    pt_declare_infix(
      "=",
      "x",
      "y",
      pt_gapp(pt_gref(ConstRef(it_kn("pt_eqn"))), [pt_gvar("x"), pt_gvar("y")]),
      70,
      LevelLt(70),
      LevelLt(70),
      None,
    )
    @interp.declare_scope("pt_nat_scope")
    pt_declare_infix(
      "+",
      "x",
      "y",
      pt_gapp(pt_gref(ConstRef(it_kn("pt_add"))), [pt_gvar("x"), pt_gvar("y")]),
      50,
      LevelLe(50),
      LevelLt(50),
      Some("pt_nat_scope"),
    )
    pt_declare_infix(
      "*",
      "x",
      "y",
      pt_gapp(pt_gref(ConstRef(it_kn("pt_mul"))), [pt_gvar("x"), pt_gvar("y")]),
      40,
      LevelLe(40),
      LevelLt(40),
      Some("pt_nat_scope"),
    )
    @interp.open_scope("pt_nat_scope")
  }
  @library.Global::env()
}

///|
/// [Printer.pr_constr_env] (as [Check] prints a term), as a string.
fn pt_pr(
  flags? : @pretyping.PrintingFlags,
  env : @kernel.Env,
  c : @kernel.Constr,
) -> String raise {
  @lib.string_of_ppcmds(
    @printing.pr_lconstr_env(flags?, env, @engine.EvarMap::from_env(env), c),
  )
}

///|
/// [Printer.pr_ltype_env]
fn pt_pr_type(env : @kernel.Env, c : @kernel.Constr) -> String raise {
  @lib.string_of_ppcmds(
    @printing.pr_ltype_env(env, @engine.EvarMap::from_env(env), c),
  )
}

///|
/// [Printer.pr_lglob_constr_env]
fn pt_pr_glob(env : @kernel.Env, g : @pretyping.GlobConstr) -> String raise {
  @lib.string_of_ppcmds(
    @printing.pr_lglob_constr_env(env, @engine.EvarMap::from_env(env), g),
  )
}

///|
fn pt_flags_with(
  f : (@pretyping.ExternFlags) -> @pretyping.ExternFlags,
) -> @pretyping.PrintingFlags {
  let flags = @pretyping.PrintingFlags::current()
  { ..flags, extern_: f(flags.extern_), }
}

///|
test "printer: applications" {
  let env = pt_setup()
  let c = @kernel.mk_app(pt_s(), [@kernel.mk_app(pt_s(), [pt_o()])])
  assert_eq(pt_pr(env, c), "S (S O)")
  let c = @kernel.mk_app(@kernel.mk_const(it_plus_one_kn()), [
    @kernel.mk_app(pt_s(), [pt_o()]),
  ])
  assert_eq(pt_pr(env, c), "plus_one (S O)")
}

///|
test "printer: fun, forall and arrows" {
  let env = pt_setup()
  let nat = it_nat()
  // fun (x : nat) (y : nat) => S x
  let c = @kernel.Constr::Lambda(
    it_na("x"),
    nat,
    Lambda(it_na("y"), nat, @kernel.mk_app(pt_s(), [Rel(2)])),
  )
  assert_eq(pt_pr(env, c), "fun x _ : nat => S x")
  // fun (x : nat) (b : bool) => x
  let c = @kernel.Constr::Lambda(
    it_na("x"),
    nat,
    Lambda(it_na("b"), @kernel.mk_ind(it_bool_ind()), Rel(2)),
  )
  assert_eq(pt_pr(env, c), "fun (x : nat) (_ : bool) => x")
  // forall (A : Set) (a : A), A
  let c = @kernel.Constr::Prod(
    it_na("A"),
    @kernel.mk_set,
    Prod(it_na("a"), Rel(1), Rel(2)),
  )
  assert_eq(pt_pr_type(env, c), "forall A : Set, A -> A")
  // forall (A B : Set), A -> B
  let c = @kernel.Constr::Prod(
    it_na("A"),
    @kernel.mk_set,
    Prod(it_na("B"), @kernel.mk_set, Prod(it_na("a"), Rel(2), Rel(2))),
  )
  assert_eq(pt_pr_type(env, c), "forall A B : Set, A -> B")
  // nat -> nat -> nat (right associative)
  let c = @kernel.Constr::Prod(it_na("n"), nat, Prod(it_na("m"), nat, nat))
  assert_eq(pt_pr_type(env, c), "nat -> nat -> nat")
  // (nat -> nat) -> nat
  let c = @kernel.Constr::Prod(it_na("f"), Prod(it_na("n"), nat, nat), nat)
  assert_eq(pt_pr_type(env, c), "(nat -> nat) -> nat")
  // a dependent product followed by an arrow: forall n : nat, nat -> nat
  // (the name is kept as n occurs... it does not: printed as an arrow)
  let c = @kernel.Constr::Prod(
    it_na("n"),
    nat,
    Prod(it_na("m"), @kernel.mk_app(pt_const("pt_eqn"), [Rel(1), Rel(1)]), nat),
  )
  assert_eq(pt_pr_type(env, c), "forall n : nat, n = n -> nat")
  // Printing Notations off: the arrow is printed as a product
  let flags = pt_flags_with(e => { ..e, notations: false, })
  let c = @kernel.Constr::Prod(it_na("n"), nat, nat)
  assert_eq(pt_pr(flags~, env, c), "forall _ : nat, nat")
}

///|
test "printer: let-in, match and fix" {
  let env = pt_setup()
  // let x : nat := O in S x
  let g = pt_g(
    GLetIn(
      Name("x"),
      None,
      pt_gref(ConstructRef(it_o_c())),
      Some(pt_gref(IndRef(it_nat_ind()))),
      pt_gapp(pt_gref(ConstructRef(it_s_c())), [pt_gvar("x")]),
    ),
  )
  assert_eq(pt_pr_glob(env, g), "let x : nat := O in S x")
  // a kernel let-in
  let c = @kernel.Constr::LetIn(
    it_na("x"),
    pt_o(),
    it_nat(),
    @kernel.mk_app(pt_s(), [Rel(1)]),
  )
  assert_eq(pt_pr(env, c), "let x := O in S x")
  // fun n : nat => match n with O => O | S m => m end
  let pat_o = @lib.DAst::make(
    @pretyping.CasesPatternR::PatCstr(it_o_c(), @list.List([]), Anonymous),
  )
  let pat_s = @lib.DAst::make(
    @pretyping.CasesPatternR::PatCstr(
      it_s_c(),
      @list.List([@lib.DAst::make(@pretyping.CasesPatternR::PatVar(Name("m")))]),
      Anonymous,
    ),
  )
  let eqns = (rhs_s : @pretyping.GlobConstr) => {
    (
      @list.List([
        @lib.CAst::make(
          (@list.List([]), @list.List([pat_o]), pt_gref(ConstructRef(it_o_c()))),
        ),
        @lib.CAst::make((@list.List(["m"]), @list.List([pat_s]), rhs_s)),
      ]) : @list.List[@pretyping.CasesClause])
  }
  let mtch = (rhs_s : @pretyping.GlobConstr) => {
    pt_g(
      GCases(
        MatchStyle,
        None,
        @list.List([(pt_gvar("n"), (Anonymous, None))]),
        eqns(rhs_s),
      ),
    )
  }
  let g = pt_g(
    GLambda(
      Name("n"),
      None,
      Explicit,
      pt_gref(IndRef(it_nat_ind())),
      mtch(pt_gvar("m")),
    ),
  )
  assert_eq(
    pt_pr_glob(env, g),
    "fun n : nat => match n with\n               | O => O\n               | S m => m\n               end",
  )
  // fix f (n : nat) : nat := match n with O => O | S m => f m end
  let g = pt_g(
    GRec(
      GFix([Some(0)], 0),
      ["f"],
      [
        @list.List([
          (
            @kernel.Name::Name("n"),
            None,
            @pretyping.BindingKind::Explicit,
            None,
            pt_gref(IndRef(it_nat_ind())),
          ),
        ]),
      ],
      [pt_gref(IndRef(it_nat_ind()))],
      [mtch(pt_gapp(pt_gvar("f"), [pt_gvar("m")]))],
    ),
  )
  assert_eq(
    pt_pr_glob(env, g),
    "fix f (n : nat) : nat := match n with\n                         | O => O\n                         | S m => f m\n                         end",
  )
}

///|
test "printer: sorts and casts" {
  let env = pt_setup()
  assert_eq(pt_pr(env, @kernel.mk_prop), "Prop")
  assert_eq(pt_pr(env, @kernel.mk_set), "Set")
  assert_eq(pt_pr(env, @kernel.mk_type(@kernel.type1)), "Type")
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_sort(sigma, @kernel.Sort::Prop)),
    "Prop",
  )
  assert_eq(
    @lib.string_of_ppcmds(
      @printing.pr_sort(
        universes=true,
        sigma,
        @kernel.Sort::Type(@kernel.type1),
      ),
    ),
    "Type@{Set+1}",
  )
  // casts
  let c = @kernel.Constr::Cast(pt_o(), DEFAULTcast, it_nat())
  assert_eq(pt_pr(env, c), "O : nat")
  let c = @kernel.mk_app(pt_s(), [
    @kernel.Constr::Cast(pt_o(), VMcast, it_nat()),
  ])
  assert_eq(pt_pr(env, c), "S (O <: nat)")
  let c = @kernel.mk_app(pt_s(), [
    @kernel.Constr::Cast(pt_o(), NATIVEcast, it_nat()),
  ])
  assert_eq(pt_pr(env, c), "S (O <<: nat)")
}

///|
test "printer: implicit arguments" {
  let env = pt_setup()
  let c = @kernel.mk_app(pt_const("pt_id"), [it_nat(), pt_o()])
  assert_eq(pt_pr(env, c), "pt_id O")
  // Printing Implicit
  let flags = pt_flags_with(e => { ..e, implicits: true, })
  assert_eq(pt_pr(flags~, env, c), "@pt_id nat O")
  // the constant alone
  assert_eq(pt_pr(env, pt_const("pt_id")), "@pt_id")
  // in an argument position
  let c = @kernel.mk_app(pt_s(), [c])
  assert_eq(pt_pr(env, c), "S (pt_id O)")
  assert_eq(pt_pr(flags~, env, c), "S (@pt_id nat O)")
}

///|
test "printer: notations and parenthesisation" {
  let env = pt_setup()
  let add = (a : @kernel.Constr, b : @kernel.Constr) => {
    @kernel.mk_app(pt_const("pt_add"), [a, b])
  }
  let mul = (a : @kernel.Constr, b : @kernel.Constr) => {
    @kernel.mk_app(pt_const("pt_mul"), [a, b])
  }
  let o = pt_o()
  // primitive tokens are disabled, in case a number notation is in scope
  let flags = pt_flags_with(e => { ..e, raw_literals: true, })
  assert_eq(pt_pr(flags~, env, add(o, o)), "O + O")
  assert_eq(pt_pr(flags~, env, add(add(o, o), o)), "O + O + O")
  assert_eq(pt_pr(flags~, env, add(o, add(o, o))), "O + (O + O)")
  assert_eq(pt_pr(flags~, env, add(mul(o, o), o)), "O * O + O")
  assert_eq(pt_pr(flags~, env, mul(add(o, o), o)), "(O + O) * O")
  assert_eq(pt_pr(flags~, env, mul(o, add(o, o))), "O * (O + O)")
  // an application binds tighter than the notations
  let so = @kernel.mk_app(pt_s(), [o])
  assert_eq(pt_pr(flags~, env, add(so, so)), "S O + S O")
  assert_eq(
    pt_pr(flags~, env, @kernel.mk_app(pt_s(), [add(o, o)])),
    "S (O + O)",
  )
  // = (level 70, non associative) over + (level 50)
  let eqn = (a : @kernel.Constr, b : @kernel.Constr) => {
    @kernel.mk_app(pt_const("pt_eqn"), [a, b])
  }
  assert_eq(pt_pr(flags~, env, eqn(add(o, so), o)), "O + S O = O")
  // a long notation is broken after the operator
  let mut c = so
  for _ in 0..<13 {
    c = add(c, so)
  }
  assert_eq(
    pt_pr(flags~, env, c),
    "S O + S O + S O + S O + S O + S O + S O + S O + S O + S O + S O + S O + S O +\nS O",
  )
  // Printing Notations off
  let flags_nn = pt_flags_with(e => {
    ..e,
    notations: false,
    raw_literals: true,
  })
  assert_eq(pt_pr(flags=flags_nn, env, add(o, o)), "pt_add O O")
  // Printing Parentheses
  let flags_par = pt_flags_with(e => {
    ..e,
    parentheses: true,
    raw_literals: true,
  })
  assert_eq(pt_pr(flags=flags_par, env, add(add(o, o), o)), "(O + O) + O")
}

///|
fn pt_nat_of_glob(g : @pretyping.GlobConstr) -> Int32? {
  match g.get() {
    GRef(ConstructRef(c), _) if c == it_o_c() => Some(0)
    GApp(f, More(x, tail=Empty)) =>
      match f.get() {
        GRef(ConstructRef(c), _) if c == it_s_c() =>
          pt_nat_of_glob(x).map(n => n + 1)
        _ => None
      }
    _ => None
  }
}

///|
test "printer: number notation" {
  let env = pt_setup()
  @interp.declare_scope("pt_num_scope")
  let interp : @interp.PrimTokenInterpreter[@bigint.BigInt] = (loc, n) => {
    let mut g = @lib.DAst::make(
      loc?,
      @pretyping.GlobConstrR::GRef(ConstructRef(it_o_c()), None),
    )
    for _ in 0..<n.to_int() {
      g = pt_gapp(pt_gref(ConstructRef(it_s_c())), [g])
    }
    g
  }
  let uninterp : @interp.PrimTokenUninterpreter[@bigint.BigInt] = g => {
    pt_nat_of_glob(g).map(n => @bigint.BigInt::from_int(n))
  }
  let uid = @interp.register_bignumeral_interpretation(
    "pt_nat_uid",
    (interp, uninterp),
  )
  @interp.enable_prim_token_interpretation({
    pt_local: false,
    pt_scope: "pt_num_scope",
    pt_interp_info: Uid(uid),
    pt_required: (@library.make_path(it_dp(), "nat"), @list.List([])),
    pt_refs: @list.List([ConstructRef(it_o_c()), ConstructRef(it_s_c())]),
    pt_in_match: true,
  })
  @interp.open_scope("pt_num_scope")
  let two = @kernel.mk_app(pt_s(), [@kernel.mk_app(pt_s(), [pt_o()])])
  let r = {
    defer @interp.close_scope("pt_num_scope")
    let s1 = pt_pr(env, two)
    let s2 = pt_pr(
      env,
      @kernel.mk_app(pt_const("pt_add"), [two, @kernel.mk_app(pt_s(), [pt_o()])]),
    )
    let s3 = pt_pr(env, @kernel.mk_app(pt_const("plus_one"), [two]))
    (s1, s2, s3)
  }
  assert_eq(r, ("2", "2 + 1", "plus_one 2"))
  // Printing Raw Literals
  let flags = pt_flags_with(e => { ..e, raw_literals: true, })
  assert_eq(pt_pr(flags~, env, two), "S (S O)")
}

///|
/// The display of the goals of [proof], as [Show.] does
/// ([Vernacgoal.pr_open_subgoals] for focused goals, no shelved or
/// unfocused goals, goals without names).
fn pt_show(proof : @proofs.Proof) -> String raise {
  let data = proof.data()
  let sigma = data.sigma
  let goals = data.goals.to_array()
  let pr_goal = (g : Int32) => {
    let (env, concl) = @printing.debug_goal_repr(sigma, g)
    let pconcl = @printing.pr_letype_env(
      goal_concl_style=true,
      env,
      sigma,
      concl,
    )
    let goal = @printing.pr_context_of(env, sigma) +
      @lib.cut() +
      @lib.str("============================") +
      @lib.cut() +
      @lib.hov(0, pconcl)
    @lib.str("  ") + @lib.v(0, goal)
  }
  let n = goals.length()
  let pp = @lib.hov(
      0,
      @lib.int(n) +
      @lib.str(" ") +
      @lib.str(if n == 1 { "goal" } else { "goals" }),
    ) +
    @lib.cut() +
    pr_goal(goals[0])
  @lib.string_of_ppcmds(@lib.v(0, pp))
}

///|
test "printer: goal display" {
  let env = pt_setup()
  let nat = it_nat()
  let eqn = (a : @kernel.Constr, b : @kernel.Constr) => {
    @kernel.mk_app(pt_const("pt_eqn"), [a, b])
  }
  // n : nat |- n = n
  let genv = env.push_named(ProofVar, NLocalAssum("n", Relevant, nat))
  let sigma = @engine.EvarMap::from_env(genv)
  let proof = @proofs.Proof::start(
    name="pt_goal1",
    poly=@engine.PolyFlags::default(),
    sigma,
    @list.List([(genv, eqn(Var("n"), Var("n")))]),
  )
  assert_eq(
    pt_show(proof),
    "1 goal\n  \n  n : nat\n  ============================\n  n = n",
  )
  // n, m : nat; h : n = m |- forall k : nat, m = n -> k = k
  let genv = env
    .push_named(ProofVar, NLocalAssum("n", Relevant, nat))
    .push_named(ProofVar, NLocalAssum("m", Relevant, nat))
    .push_named(ProofVar, NLocalAssum("h", Relevant, eqn(Var("n"), Var("m"))))
  let sigma = @engine.EvarMap::from_env(genv)
  let concl = @kernel.Constr::Prod(
    it_na("k"),
    nat,
    Prod(it_na("e"), eqn(Var("m"), Var("n")), eqn(Rel(2), Rel(2))),
  )
  let proof = @proofs.Proof::start(
    name="pt_goal2",
    poly=@engine.PolyFlags::default(),
    sigma,
    @list.List([(genv, concl)]),
  )
  assert_eq(
    pt_show(proof),
    "1 goal\n  \n  n, m : nat\n  h : n = m\n  ============================\n  forall k : nat, m = n -> k = k",
  )
}

///|
test "printer: contexts" {
  let env = pt_setup()
  let nat = it_nat()
  // a local definition and a rel context
  let genv = env
    .push_named(ProofVar, NLocalDef("x", Relevant, pt_o(), nat))
    .push_named(ProofVar, NLocalAssum("y", Relevant, nat))
  let sigma = @engine.EvarMap::from_env(genv)
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_named_context_of(genv, sigma)),
    "x := O : nat  y : nat",
  )
  let renv = genv.push_rel(LocalAssum(it_na("z"), nat))
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_context_unlimited(renv, sigma)),
    "\nx := O : nat\ny : nat\nz : nat",
  )
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_rel_context_of(renv, sigma)),
    "(z : nat)",
  )
  assert_eq(
    @lib.string_of_ppcmds(
      @printing.pr_rel_decl(renv, sigma, LocalDef(it_na("w"), pt_o(), nat)),
    ),
    "w := O : nat",
  )
}

///|
test "printer: misc printers" {
  let env = pt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(
    @lib.string_of_ppcmds(
      @printing.pr_transparent_state(@kernel.transparent_state_full),
    ),
    "VARIABLES: all\nCONSTANTS: all\nPROJECTIONS: all\n",
  )
  assert_eq(
    @lib.string_of_ppcmds(
      @printing.pr_transparent_state(@kernel.transparent_state_empty),
    ),
    "VARIABLES: none\nCONSTANTS: none\nPROJECTIONS: none\n",
  )
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_typing_flags(env.typing_flags())),
    "check_guarded: true\ncheck_positive: true\ncheck_universes: true\ndefinitional uip: false",
  )
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_global(ConstRef(it_plus_one_kn()))),
    "plus_one",
  )
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_inductive(env, it_nat_ind())),
    "nat",
  )
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_in_comment(@lib.str("x"))),
    "(* x *)",
  )
  // the hook of Termops
  assert_eq(
    @lib.string_of_ppcmds(
      @engine.Internal::print_constr_env(
        env,
        sigma,
        @kernel.mk_app(pt_s(), [pt_o()]),
      ),
    ),
    "S O",
  )
  // qualid_of_global builds the full path from the kernel name
  assert_eq(
    @library.string_of_qualid(
      @printing.qualid_of_global(env, ConstructRef(it_s_c())),
    ),
    "InterpTest.S",
  )
}

///|
test "printer: assumptions" {
  let env = pt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let theory : @printing.TheoryAssumptions = {
    has_impredicative_set: false,
    has_rewrite_rules: false,
    has_type_in_type: false,
    has_unchecked_eliminations: false,
  }
  assert_eq(
    @lib.string_of_ppcmds(
      @printing.pr_assumptionset(
        env,
        sigma,
        theory,
        @sorted_map.SortedMap::empty(),
      ),
    ),
    "Closed under the global context",
  )
  let s = @sorted_map.SortedMap::empty()
    .insert(
      @printing.ContextObject::Axiom(
        @printing.Axiom::Constant(it_kn("plus_one")),
        @list.List([]),
      ),
      it_nat(),
    )
    .insert(
      @printing.ContextObject::Axiom(
        @printing.Axiom::Constant(it_kn("pt_add")),
        @list.List([]),
      ),
      it_nat(),
    )
    .insert(@printing.ContextObject::Variable("v"), it_nat())
    .insert(
      @printing.ContextObject::Axiom(
        @printing.Axiom::Positive(it_kn("nat")),
        @list.List([]),
      ),
      it_nat(),
    )
  // (as upstream, the line of a section variable is not boxed: the space
  // before its type breaks in the vertical box of the section)
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_assumptionset(env, sigma, theory, s)),
    "Section Variables:\nv\n: nat\nAxioms:\nnat is assumed to be positive.\npt_add : nat\nplus_one : nat",
  )
}
