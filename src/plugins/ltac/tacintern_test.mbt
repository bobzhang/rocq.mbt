// Tests for tacintern.mbt / tacintern_part2.mbt: globalization of raw
// tactics built by hand (strict and non-strict modes, ltac variables,
// hypotheses introduced by intro patterns, references to Ltac definitions,
// match rules, strategies, generic arguments) and the intern errors.

///|
fn tint_test_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
/// Start a compilation unit if none is started (tests share the process).
fn tint_test_lib() -> Unit raise {
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["TacinternTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
}

///|
fn tint_test_raw(t : @ltac.RawTacticExprR) -> @ltac.RawTacticExpr {
  @lib.CAst::make(t)
}

///|
fn tint_test_idtac_msg(ids : Array[String]) -> @ltac.RawTacticExpr {
  tint_test_raw(
    TacId(@list.List(ids.map(id => @ltac.MsgIdent(@lib.CAst::make(id))))),
  )
}

///|
fn tint_test_error_of(f : () -> Unit raise) -> String {
  f() catch {
    e => return tint_test_msg(e)
  }
  "no error"
}

///|
fn tint_test_ref(s : String) -> @interp.ConstrExpr {
  @lib.CAst::make(@interp.ConstrExprR::CRef(@library.qualid_of_ident(s), None))
}

///|
test "tacintern: hypotheses in idtac messages" {
  tint_test_lib()
  let env = @library.Global::env()
  // strict mode: unbound identifier
  assert_eq(
    tint_test_error_of(() => {
      ignore(@ltac.glob_tactic(tint_test_idtac_msg(["x"])))
    }),
    "Hypothesis x was not found in the current environment.",
  )
  // bound as an ltac variable
  let t = @ltac.glob_tactic_env(
    @list.List(["x"]),
    env,
    @engine.empty_binders,
    tint_test_idtac_msg(["x"]),
  )
  match t.v {
    TacId(More(MsgIdent(id), tail=Empty)) => assert_eq(id.v, "x")
    _ => fail("unexpected glob tactic")
  }
  // non-strict mode: no check
  let ist = @ltac.make_empty_glob_sign(strict=false)
  let t = @ltac.intern_pure_tactic(ist, tint_test_idtac_msg(["y"]))
  assert_true(t.v is TacId(More(MsgIdent({ v: "y", .. }), ..)))
  // [fail n] with an unbound variable as level
  let tfail = tint_test_raw(
    TacFail(TacLocal, @pretyping.ArgVar(@lib.CAst::make("n")), @list.List([])),
  )
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(tfail))),
    "Hypothesis n was not found in the current environment.",
  )
  // evaluation order: the message of [fail] is interned before its level
  let tfail2 = tint_test_raw(
    TacFail(
      TacLocal,
      @pretyping.ArgVar(@lib.CAst::make("n")),
      @list.List([@ltac.MsgIdent(@lib.CAst::make("m"))]),
    ),
  )
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(tfail2))),
    "Hypothesis m was not found in the current environment.",
  )
}

///|
test "tacintern: names introduced by intro patterns are bound in sequences" {
  tint_test_lib()
  let intro_h = tint_test_raw(
    TacAtom(
      TacIntroPattern(
        false,
        @list.List([
          @lib.CAst::make(
            @proofs.IntroPatternExpr::IntroNaming(IntroIdentifier("H")),
          ),
        ]),
      ),
    ),
  )
  // intros H; idtac H
  let t = tint_test_raw(TacThen(intro_h, tint_test_idtac_msg(["H"])))
  let g = @ltac.glob_tactic(t)
  assert_true(g.v is TacThen(_, { v: TacId(_), .. }))
  // [idtac H] alone fails
  assert_eq(
    tint_test_error_of(() => {
      ignore(@ltac.glob_tactic(tint_test_idtac_msg(["H"])))
    }),
    "Hypothesis H was not found in the current environment.",
  )
  // the names of a tactic in [first [...]] do not escape
  let t = tint_test_raw(
    TacThen(
      tint_test_raw(TacFirst(@list.List([intro_h]))),
      tint_test_idtac_msg(["H"]),
    ),
  )
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(t))),
    "Hypothesis H was not found in the current environment.",
  )
}

///|
test "tacintern: let-bindings" {
  tint_test_lib()
  let lname = (s : String) => @lib.CAst::make(@kernel.Name::Name(s))
  let idtac = tint_test_raw(TacId(@list.List([])))
  // let x := idtac in idtac x
  let t = tint_test_raw(
    TacLetIn(
      false,
      @list.List([(lname("x"), @ltac.Tacexp(@ltac.RTacexpr(idtac)))]),
      tint_test_idtac_msg(["x"]),
    ),
  )
  let g = @ltac.glob_tactic(t)
  match g.v {
    TacLetIn(false, More((n, Tacexp(_)), tail=Empty), { v: TacId(_), .. }) =>
      assert_true(n.v is Name("x"))
    _ => fail("unexpected glob tactic")
  }
  // let x := idtac with x := idtac in idtac
  let t = tint_test_raw(
    TacLetIn(
      false,
      @list.List([
        (lname("x"), @ltac.Tacexp(@ltac.RTacexpr(idtac))),
        (lname("x"), @ltac.Tacexp(@ltac.RTacexpr(idtac))),
      ]),
      idtac,
    ),
  )
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(t))),
    "This variable is bound several times.",
  )
  // a non-recursive binding does not see itself; a recursive one does
  let body = tint_test_raw(
    TacArg(@ltac.Tacexp(@ltac.RTacexpr(tint_test_idtac_msg(["f"])))),
  )
  let mk = (isrec : Bool) => {
    tint_test_raw(
      TacLetIn(
        isrec,
        @list.List([(lname("f"), @ltac.Tacexp(@ltac.RTacexpr(body)))]),
        idtac,
      ),
    )
  }
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(mk(false)))),
    "Hypothesis f was not found in the current environment.",
  )
  ignore(@ltac.glob_tactic(mk(true)))
}

///|
test "tacintern: tactic expected" {
  tint_test_lib()
  let t = tint_test_raw(TacArg(TacNumgoals))
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(t))),
    "Tactic expected.",
  )
  // but accepted as a tactic argument
  let ist = @ltac.make_empty_glob_sign(strict=true)
  let g = @ltac.intern_tactic_or_tacarg(ist, t)
  assert_true(g.v is TacArg(TacNumgoals))
  // [tac1 || numgoals]: the second tactic is interned first
  let t2 = tint_test_raw(TacOr(tint_test_idtac_msg(["z"]), t))
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(t2))),
    "Tactic expected.",
  )
}

///|
test "tacintern: references" {
  tint_test_lib()
  let body = tint_test_raw(TacId(@list.List([])))
  @ltac.tacenv_register_ltac(
    false,
    false,
    "tint_test_ltac",
    @ltac.glob_tactic(body),
  )
  let kn = @ltac.locate_tactic(@library.qualid_of_ident("tint_test_ltac"))
  // an isolated reference to an Ltac definition
  let t = tint_test_raw(
    TacArg(
      TacCall(
        @lib.CAst::make(
          (@library.qualid_of_ident("tint_test_ltac"), @list.List([])),
        ),
      ),
    ),
  )
  let g = @ltac.glob_tactic(t)
  match g.v {
    TacArg(TacCall({ v: (ArgArg((_, kn1)), Empty), .. })) =>
      assert_true(kn1 == kn)
    _ => fail("unexpected glob tactic")
  }
  // a reference parsed in a non-tactic entry
  let t = tint_test_raw(
    TacArg(Reference(@library.qualid_of_ident("tint_test_ltac"))),
  )
  let g = @ltac.glob_tactic(t)
  assert_true(g.v is TacArg(TacCall({ v: (ArgArg(_), Empty), .. })))
  // an ltac variable
  let g = @ltac.glob_tactic_env(
    @list.List(["v"]),
    @library.Global::env(),
    @engine.empty_binders,
    tint_test_raw(TacArg(Reference(@library.qualid_of_ident("v")))),
  )
  assert_true(g.v is TacArg(Reference(ArgVar({ v: "v", .. }))))
  // unbound reference, strict mode
  let t = tint_test_raw(
    TacArg(Reference(@library.qualid_of_ident("tint_test_unbound"))),
  )
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(t))),
    "The reference tint_test_unbound was not found in the current environment.",
  )
  // unbound reference, non-strict mode: an introduction pattern
  let ist = @ltac.make_empty_glob_sign(strict=false)
  let g = @ltac.intern_pure_tactic(ist, t)
  match g.v {
    TacArg(TacGeneric(None, arg)) => {
      let ipat = @pretyping.Genarg::out_gen(
        @pretyping.Genarg::glbwit(@ltac.wit_intropattern),
        arg,
      )
      assert_true(ipat.v is IntroNaming(IntroIdentifier("tint_test_unbound")))
    }
    _ => fail("unexpected glob tactic")
  }
  // unbound applied tactic
  let t = tint_test_raw(
    TacArg(
      TacCall(
        @lib.CAst::make(
          (
            @library.qualid_of_ident("tint_test_unbound"),
            @list.List([@ltac.TacNumgoals]),
          ),
        ),
      ),
    ),
  )
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(t))),
    "The reference tint_test_unbound was not found in the current environment.",
  )
}

///|
test "tacintern: deprecated tactics" {
  tint_test_lib()
  let depr = @lib.Deprecation::make(since="8.0", note="Do not use.")
  @ltac.tacenv_register_ltac(
    false,
    false,
    deprecation=depr,
    "tint_test_depr",
    @ltac.glob_tactic(tint_test_raw(TacId(@list.List([])))),
  )
  let t = tint_test_raw(
    TacArg(
      TacCall(
        @lib.CAst::make(
          (@library.qualid_of_ident("tint_test_depr"), @list.List([])),
        ),
      ),
    ),
  )
  let flags = @lib.CWarnings::get_flags()
  @lib.CWarnings::set_flags("+deprecated-tactic")
  let msg = tint_test_error_of(() => ignore(@ltac.glob_tactic(t)))
  @lib.CWarnings::set_flags(flags)
  assert_eq(
    msg, "Tactic tint_test_depr is deprecated since 8.0. Do not use.\n[deprecated-tactic-since-8.0,deprecated-since-8.0,deprecated-tactic,deprecated,default]",
  )
}

///|
test "tacintern: constrs" {
  tint_test_lib()
  let env = @library.Global::env()
  let ist = {
    ..@interp.empty_glob_sign(strict=true, env, @engine.empty_binders),
    ltacvars: @sorted_set.SortedSet(["x"]),
  }
  let (c, expr) = @ltac.intern_constr(ist, tint_test_ref("x"))
  assert_true(c.get() is GVar("x"))
  assert_true(expr is None)
  // non-strict: the expression is kept
  let ist2 = { ..ist, strict_check: false, }
  let (_, expr) = @ltac.intern_constr(ist2, tint_test_ref("x"))
  assert_true(expr is Some(_))
  // intern_constr_with_bindings: the bindings are interned first
  let cb = (
    tint_test_ref("tint_test_nope1"),
    @proofs.Bindings::ImplicitBindings(
      @list.List([tint_test_ref("tint_test_nope2")]),
    ),
  )
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.intern_constr_with_bindings(ist, cb))),
    "The reference tint_test_nope2 was not found in the current environment.",
  )
  // intern_hyp
  assert_eq(
    tint_test_error_of(() => {
      ignore(@ltac.intern_hyp(ist, @lib.CAst::make("tint_test_h")))
    }),
    "Hypothesis tint_test_h was not found in the current environment.",
  )
  assert_eq(@ltac.intern_hyp(ist, @lib.CAst::make("x")).v, "x")
}

///|
test "tacintern: match rules bind pattern variables" {
  tint_test_lib()
  // [?x] in a pattern (a first-order pattern variable)
  let patvar = (s : String) => {
    @lib.CAst::make(
      @interp.ConstrExprR::CEvar(@lib.CAst::make(s), @list.List([])),
    )
  }
  // match goal with |- ?P => idtac P | _ => idtac end
  let rules : @list.List[@ltac.MatchRule[@ltac.RPat, @ltac.RawTacticExpr]] = @list.List([
      Pat(@list.List([]), Term(patvar("P")), tint_test_idtac_msg(["P"])),
      All(tint_test_raw(TacId(@list.List([])))),
    ],
  )
  let t = tint_test_raw(TacMatchGoal(General, false, rules))
  let g = @ltac.glob_tactic(t) catch { e => fail(tint_test_msg(e)) }
  match g.v {
    TacMatchGoal(
      General,
      false,
      More(Pat(Empty, Term((bound, _, pat)), _), tail=More(All(_), tail=Empty)),
    ) => {
      assert_true(pat is PMeta(Some("P")))
      assert_true(bound.is_empty())
    }
    _ => fail("unexpected glob tactic")
  }
  // the variables of a rule are not bound in the other rules; the rules
  // after the first are interned before the tactic of the first rule
  let rules : @list.List[@ltac.MatchRule[@ltac.RPat, @ltac.RawTacticExpr]] = @list.List([
      Pat(@list.List([]), Term(patvar("P")), tint_test_idtac_msg(["Q"])),
      Pat(@list.List([]), Term(patvar("Q")), tint_test_idtac_msg(["P"])),
    ],
  )
  let t = tint_test_raw(TacMatchGoal(General, false, rules))
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.glob_tactic(t))),
    "Hypothesis P was not found in the current environment.",
  )
  // hypotheses patterns bind their names
  let hyps = @list.List([
    @ltac.MatchContextHyps::Hyp(
      @lib.CAst::make(@kernel.Name::Name("H")),
      Term(patvar("A")),
    ),
  ])
  let rules : @list.List[@ltac.MatchRule[@ltac.RPat, @ltac.RawTacticExpr]] = @list.List([
      Pat(hyps, Term(patvar("B")), tint_test_idtac_msg(["H", "A", "B"])),
    ],
  )
  ignore(@ltac.glob_tactic(tint_test_raw(TacMatchGoal(Once, true, rules))))
}

///|
test "tacintern: strategies" {
  tint_test_lib()
  let ist = @ltac.make_empty_glob_sign(strict=true)
  let s : @ltac.RawStrategy = StratFix(
    @lib.CAst::make("s"),
    StratBinary(Compose, StratVar(@lib.CAst::make("s")), StratId),
  )
  let g = @ltac.intern_strategy(ist, s)
  assert_true(g is StratFix("s", StratBinary(Compose, StratVar("s"), StratId)))
  // a constr which is a bound strategy variable is a variable
  let s : @ltac.RawStrategy = StratFix(
    @lib.CAst::make("s"),
    StratConstr(tint_test_ref("s"), true),
  )
  assert_true(@ltac.intern_strategy(ist, s) is StratFix("s", StratVar("s")))
  let s : @ltac.RawStrategy = StratUnary(UTry, StratVar(@lib.CAst::make("t")))
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.intern_strategy(ist, s))),
    "Unbound strategy t",
  )
}

///|
test "tacintern: generic arguments" {
  tint_test_lib()
  let ist = @ltac.make_empty_glob_sign(strict=true)
  // wit_tactic
  let raw = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::rawwit(@ltac.wit_tactic),
    tint_test_idtac_msg(["x"]),
  )
  assert_eq(
    tint_test_error_of(() => ignore(@ltac.intern_genarg(ist, raw))),
    "Hypothesis x was not found in the current environment.",
  )
  // a list of hypotheses
  let wit = @pretyping.Genarg::wit_list(@tactics.wit_hyp)
  let ist2 = { ..ist, ltacvars: @sorted_set.SortedSet(["a", "b"]), }
  let raw = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::rawwit(wit),
    @list.List([@lib.CAst::make("a"), @lib.CAst::make("b")]),
  )
  let glb = @ltac.intern_genarg(ist2, raw)
  let l = @pretyping.Genarg::out_gen(@pretyping.Genarg::glbwit(wit), glb)
  assert_eq(l.map(x => x.v), @list.List(["a", "b"]))
  // an intro pattern binds its names in the returned sign
  let pat = @lib.CAst::make(
    @proofs.IntroPatternExpr::IntroNaming(IntroIdentifier("Hnew")),
  )
  let (ist3, _) = @interp.intern(@ltac.wit_intropattern)(ist, pat)
  assert_true(ist3.ltacvars.contains("Hnew"))
  // wit_ltac_in_term (ltac:(...) in terms)
  let tac = tint_test_raw(TacId(@list.List([])))
  let (c, _) = @interp.generic_intern_constr(
    ist,
    @pretyping.GenConstr::raw(@ltac.wit_ltac_in_term, tac),
  )
  assert_true(c.get() is GGenarg(_))
}
