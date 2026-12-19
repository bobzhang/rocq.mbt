// End-to-end tests of autorewrite.mbt (tactics/autorewrite.ml): rewrite
// databases ([create_rewrite_hint_db], [add_rew_rules],
// [add_rewrite_hint]), [autorewrite] in the conclusion and in a hypothesis,
// [auto_multi_rewrite], [find_rewrites] / [find_matches],
// [print_rewrite_hintdb] and the error messages. The environment is the
// shared [tt_setup()] extended (once) with:
//   Axiom arwt_f : nat -> nat.
//   Axiom arwt_f_O : eq nat (arwt_f O) O.
//   Axiom arwt_f_S : forall n : nat, eq nat (arwt_f (S n)) (S (arwt_f n)).
//   Axiom arwt_g : nat -> nat.
//   Axiom arwt_g_id : forall n : nat, eq nat n (arwt_g n).
//   Definition arwt_eq_ind_r (registered as core.eq.ind_r unless another
//   test registered one first), used by left-to-right rewriting.
// and the rewrite databases arwt_db (arwt_f_O, arwt_f_S, left to right)
// and arwt_db2 (arwt_g_id, right to left).

///|
let arwt_ready : Ref[Bool] = Ref(false)

///|
fn arwt_axiom(name : String, ty : @kernel.Constr) -> Unit raise {
  let kn = @library.Global::add_constant(
    name,
    ParameterEntry({
      parameter_entry_secctx: None,
      parameter_entry_type: ty,
      parameter_entry_universes: Monomorphic_entry,
      parameter_entry_inline_code: None,
    }),
  )
  tt_push(name, ConstRef(kn))
}

///|
/// Registers [core.eq.ind_r] (needed by left-to-right rewriting) unless
/// another test did:
///   fun A x P (H : P x) y (H0 : eq A y x) => eq_ind A x P H y (eq_sym A y x H0)
fn arwt_ensure_eq_ind_r() -> Unit raise {
  if @library.lib_ref_opt("core.eq.ind_r") is Some(_) {
    return
  }
  let prop = @kernel.mk_prop
  let body = @kernel.mk_app(tt_c("eq_ind"), [
    Rel(6),
    Rel(5),
    Rel(4),
    Rel(3),
    Rel(2),
    @kernel.mk_app(tt_c("eq_sym"), [Rel(6), Rel(2), Rel(5), Rel(1)]),
  ])
  let lam : @kernel.Constr = Lambda(
    tt_na("A"),
    tt_type_u(),
    Lambda(
      tt_na("x"),
      Rel(1),
      Lambda(
        tt_na("P"),
        Prod(tt_anon(), Rel(2), prop),
        Lambda(
          tt_na("H"),
          App(Rel(1), [Rel(2)]),
          Lambda(
            tt_na("y"),
            Rel(4),
            Lambda(
              tt_na("H0"),
              @kernel.mk_app(tt_c("eq"), [Rel(5), Rel(1), Rel(4)]),
              body,
            ),
          ),
        ),
      ),
    ),
  )
  let kn = tt_add_def("arwt_eq_ind_r", lam)
  @library.register_ref(Local, "core.eq.ind_r", ConstRef(kn))
}

///|
fn arwt_setup() -> @kernel.Env raise {
  ignore(tt_setup())
  if !arwt_ready.val {
    arwt_ensure_eq_ind_r()
    let nat = tt_nat()
    let fnat : @kernel.Constr = Prod(tt_anon(), nat, nat)
    arwt_axiom("arwt_f", fnat)
    let f = tt_c("arwt_f")
    arwt_axiom("arwt_f_O", tt_eq_nat(tt_app(f, [tt_c("O")]), tt_c("O")))
    arwt_axiom(
      "arwt_f_S",
      Prod(
        tt_na("n"),
        nat,
        tt_eq_nat(
          tt_app(f, [tt_app(tt_c("S"), [Rel(1)])]),
          tt_app(tt_c("S"), [tt_app(f, [Rel(1)])]),
        ),
      ),
    )
    arwt_axiom("arwt_g", fnat)
    arwt_axiom(
      "arwt_g_id",
      Prod(tt_na("n"), nat, tt_eq_nat(Rel(1), tt_app(tt_c("arwt_g"), [Rel(1)]))),
    )
    @tactics.create_rewrite_hint_db(local_=false, name="arwt_db")
    let rule = (name : String, l2r : Bool) => {
      @lib.CAst::make(((tt_c(name), @engine.empty_sort_context), l2r, None))
    }
    @tactics.add_rew_rules(
      locality=Export,
      "arwt_db",
      @list.List([rule("arwt_f_O", true), rule("arwt_f_S", true)]),
    )
    @tactics.create_rewrite_hint_db(local_=false, name="arwt_db2")
    @tactics.add_rew_rules(
      locality=Export,
      "arwt_db2",
      @list.List([rule("arwt_g_id", false)]),
    )
    arwt_ready.val = true
  }
  @library.Global::env()
}

///|
fn arwt_msg(e : Error) -> String {
  match e {
    @lib.LocatedError(_, e) => arwt_msg(e)
    @engine.TacticFailure(e) => arwt_msg(e)
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
fn arwt_strip(e : Error) -> Error {
  match e {
    @lib.LocatedError(_, e) => arwt_strip(e)
    @engine.TacticFailure(e) => arwt_strip(e)
    e => e
  }
}

///|
fn arwt_run(
  pr : @proofs.Proof,
  tac : () -> @engine.Tactic[Unit] raise,
) -> @proofs.Proof raise {
  tt_run(pr, tac()) catch {
    e => fail("tactic failed: " + arwt_msg(e))
  }
}

///|
fn arwt_run_err(
  pr : @proofs.Proof,
  tac : () -> @engine.Tactic[Unit] raise,
) -> String {
  ignore(tt_run(pr, tac())) catch {
    e => return arwt_msg(e)
  }
  "no error"
}

///|
fn arwt_concl() -> @pretyping.Clause {
  { onhyps: Some(@list.List([])), concl_occs: AllOccurrences, }
}

///|
test "autorewrite: rewrites the conclusion to normal form" {
  ignore(arwt_setup())
  let f = tt_c("arwt_f")
  let pr = tt_start(tt_eq_nat(tt_app(f, [tt_num(2)]), tt_num(2)))
  let pr = arwt_run(pr, () => {
    @tactics.autorewrite(@tactics.tcl_idtac(), @list.List(["arwt_db"]))
  })
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat (S (S O)) (S (S O)))
    ),
  )
  let pr = arwt_run(pr, () => @tactics.reflexivity())
  inspect(tt_goals(pr), content="")
  assert_true(pr.is_done())
  eqdt_check_term(pr, tt_eq_nat(tt_app(f, [tt_num(2)]), tt_num(2)))
}

///|
test "autorewrite: right-to-left rule and several bases" {
  ignore(arwt_setup())
  let f = tt_c("arwt_f")
  let g = tt_c("arwt_g")
  // arwt_f (arwt_g (S O)) = arwt_g O
  let pr = tt_start(
    tt_eq_nat(tt_app(f, [tt_app(g, [tt_num(1)])]), tt_app(g, [tt_c("O")])),
  )
  let pr = arwt_run(pr, () => {
    @tactics.autorewrite(
      @tactics.tcl_idtac(),
      @list.List(["arwt_db2", "arwt_db"]),
    )
  })
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat (S O) O)
    ),
  )
}

///|
test "autorewrite: in a hypothesis" {
  ignore(arwt_setup())
  let f = tt_c("arwt_f")
  // forall (H : arwt_f (S O) = O), False
  let pr = tt_start(
    Prod(
      tt_na("H"),
      tt_eq_nat(tt_app(f, [tt_num(1)]), tt_c("O")),
      tt_c("False"),
    ),
  )
  let pr = arwt_run(pr, () => @tactics.intro())
  let pr = arwt_run(pr, () => {
    @tactics.autorewrite_in("H", @tactics.tcl_idtac(), @list.List(["arwt_db"]))
  })
  inspect(
    tt_goals(pr),
    content=(
      #|H : (eq nat (S O) O) |- False
    ),
  )
  // the hypothesis must exist (Logic.RefinerError NoSuchHyp, whose printer
  // belongs to vernac/himsg)
  let missing = try
    tt_run(
      pr,
      @tactics.autorewrite_in(
        "nohyp",
        @tactics.tcl_idtac(),
        @list.List(["arwt_db"]),
      ),
    )
  catch {
    e => arwt_strip(e) is @proofs.RefinerError(_, _, NoSuchHyp("nohyp"))
  } noraise {
    _ => false
  }
  assert_true(missing)
}

///|
test "autorewrite: auto_multi_rewrite on the conclusion and every hypothesis" {
  ignore(arwt_setup())
  let f = tt_c("arwt_f")
  // forall (H : arwt_f (S O) = O), arwt_f O = arwt_f (S (S O))
  let pr = tt_start(
    Prod(
      tt_na("H"),
      tt_eq_nat(tt_app(f, [tt_num(1)]), tt_c("O")),
      tt_eq_nat(tt_app(f, [tt_c("O")]), tt_app(f, [tt_num(2)])),
    ),
  )
  let pr = arwt_run(pr, () => @tactics.intro())
  let pr = arwt_run(pr, () => {
    @tactics.auto_multi_rewrite(@list.List(["arwt_db"]), {
      onhyps: None,
      concl_occs: AllOccurrences,
    })
  })
  inspect(
    tt_goals(pr),
    content=(
      #|H : (eq nat (S O) O) |- (eq nat O (S (S O)))
    ),
  )
}

///|
test "autorewrite: errors" {
  ignore(arwt_setup())
  let pr = tt_start(tt_eq_nat(tt_c("O"), tt_c("O")))
  // unknown base: raised while the tactic is built
  inspect(
    tt_err(() => {
      ignore(
        @tactics.autorewrite(@tactics.tcl_idtac(), @list.List(["arwt_nodb"])),
      )
    }),
    content="Rewriting base arwt_nodb does not exist.",
  )
  inspect(
    tt_err(() => ignore(@tactics.find_rewrites("arwt_nodb"))),
    content="Rewriting base arwt_nodb does not exist.",
  )
  // no progress is not an error ([tclREPEAT_MAIN] stops)
  inspect(
    arwt_run_err(pr, () => {
      @tactics.autorewrite(@tactics.tcl_idtac(), @list.List(["arwt_db"]))
    }),
    content=(
      #|no error
    ),
  )
  // "at" occurrences
  inspect(
    arwt_run_err(pr, () => {
      @tactics.auto_multi_rewrite(@list.List(["arwt_db"]), {
        onhyps: Some(@list.List([])),
        concl_occs: AllOccurrencesBut(@list.List([ArgArg(1)])),
      })
    }),
    content="The \"at\" syntax isn't available yet for the autorewrite tactic.",
  )
  // "using" on several hypotheses
  inspect(
    arwt_run_err(pr, () => {
      @tactics.auto_multi_rewrite_with(
        @tactics.tcl_idtac(),
        @list.List(["arwt_db"]),
        { onhyps: None, concl_occs: AllOccurrences, },
      )
    }),
    content=(
      #|autorewrite .. in .. using can only be used either with a unique hypothesis
      #|or on the conclusion.
    ),
  )
  // "using" on the conclusion is accepted
  inspect(
    arwt_run_err(pr, () => {
      @tactics.auto_multi_rewrite_with(
        @tactics.tcl_idtac(),
        @list.List(["arwt_db"]),
        arwt_concl(),
      )
    }),
    content=(
      #|no error
    ),
  )
  // a lemma whose type is not an applied relation
  inspect(
    tt_err(() => {
      @tactics.add_rew_rules(
        locality=Export,
        "arwt_db",
        @list.List([
          @lib.CAst::make(((tt_c("O"), @engine.empty_sort_context), true, None)),
        ]),
      )
    }),
    content="The type nat of this term does not end with an applied relation.",
  )
}

///|
test "autorewrite: find_rewrites, find_matches and print_rewrite_hintdb" {
  let env = arwt_setup()
  let name = (r : @tactics.RewRule) => {
    @lib.string_of_ppcmds(
      @printing.pr_lconstr_env(env, @engine.EvarMap::from_env(env), r.rew_lemma),
    )
  }
  // most recent first
  let rules = @tactics.find_rewrites("arwt_db")
  inspect(rules.map(name).to_array().join(" "), content="arwt_f_S arwt_f_O")
  assert_true(rules.iter().all(r => @tactics.RewRule::rew_l2r(r)))
  assert_true(rules.iter().all(r => @tactics.RewRule::rew_tac(r) is None))
  let f = tt_c("arwt_f")
  let m = @tactics.find_matches(env, "arwt_db", tt_app(f, [tt_num(3)]))
  inspect(m.map(name).to_array().join(" "), content="arwt_f_S")
  let m = @tactics.find_matches(env, "arwt_db", tt_app(f, [tt_c("O")]))
  inspect(m.map(name).to_array().join(" "), content="arwt_f_O")
  let m = @tactics.find_matches(
    env,
    "arwt_db2",
    tt_app(tt_c("arwt_g"), [tt_c("O")]),
  )
  inspect(m.map(name).to_array().join(" "), content="arwt_g_id")
  inspect(
    @lib.string_of_ppcmds(@tactics.print_rewrite_hintdb("arwt_db")),
    content=(
      #|Database arwt_db
      #|rewrite -> arwt_f_S of type forall n : nat,
      #|                            eq nat (arwt_f (S n)) (S (arwt_f n))
      #|rewrite -> arwt_f_O of type eq nat (arwt_f O) O
    ),
  )
  inspect(
    @lib.string_of_ppcmds(@tactics.print_rewrite_hintdb("arwt_db2")),
    content=(
      #|Database arwt_db2
      #|rewrite <- arwt_g_id of type forall n : nat, eq nat n (arwt_g n)
    ),
  )
}

///|
test "autorewrite: add_rewrite_hint declares the base implicitly" {
  ignore(arwt_setup())
  let ce = @lib.CAst::make(
    @interp.CRef(@library.qualid_of_ident("arwt_f_O"), None),
  )
  @tactics.add_rewrite_hint(
    locality=Export,
    poly=tt_mono,
    @list.List(["arwt_db3"]),
    true,
    None,
    @list.List([ce]),
  )
  inspect(
    @lib.string_of_ppcmds(@tactics.print_rewrite_hintdb("arwt_db3")),
    content=(
      #|Database arwt_db3
      #|rewrite -> arwt_f_O of type eq nat (arwt_f O) O
    ),
  )
  // declaring an existing base only warns
  @tactics.create_rewrite_hint_db(local_=false, name="arwt_db3")
  inspect(@tactics.find_rewrites("arwt_db3").length(), content="1")
}

///|
let arwt_nl_ready : Ref[Bool] = Ref(false)

///|
test "autorewrite: find_matches does not filter the net's candidates (upstream quirk)" {
  ignore(arwt_setup())
  if !arwt_nl_ready.val {
    // arwt_nl : forall n : nat, plus n n = plus n n (a non-linear pattern)
    let pnn = tt_app(tt_c("plus"), [Rel(1), Rel(1)])
    arwt_axiom("arwt_nl", Prod(tt_na("n"), tt_nat(), tt_eq_nat(pnn, pnn)))
    @tactics.create_rewrite_hint_db(local_=false, name="arwt_db_nl")
    @tactics.add_rew_rules(
      locality=Export,
      "arwt_db_nl",
      @list.List([
        @lib.CAst::make(
          ((tt_c("arwt_nl"), @engine.empty_sort_context), true, None),
        ),
      ]),
    )
    arwt_nl_ready.val = true
  }
  // [plus O (S O)] does not match [plus ?n ?n], but [HintDN.search_pattern]
  // swaps the arguments of its [List.fold_left] and returns the candidates
  // of the discrimination net unfiltered
  let m = @tactics.find_matches(
    @library.Global::env(),
    "arwt_db_nl",
    tt_app(tt_c("plus"), [tt_c("O"), tt_num(1)]),
  )
  inspect(m.length(), content="1")
}
