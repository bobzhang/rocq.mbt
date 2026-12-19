// Tests of auto.mbt and eauto.mbt: [auto], [trivial], [eauto], [eassumption],
// [eexact] and [autounfold] end to end through the proof engine, with a hint
// database declared here:
//   Inductive auto_t_even : nat -> Prop :=
//   | auto_t_even_O : auto_t_even O
//   | auto_t_even_SS : forall n, auto_t_even n -> auto_t_even (S (S n)).
//   Inductive auto_t_P : nat -> Prop := auto_t_Pc : forall n, auto_t_P n.
//   Definition auto_t_four := S (S (S (S O))).
//   Create HintDb auto_t_db.
//   Hint Resolve auto_t_even_O auto_t_even_SS ex_intro : auto_t_db.
//   Hint Unfold auto_t_four : auto_t_db.
//   Hint Extern 1 (auto_t_P ?n) => <exact (auto_t_Pc n), logging n> : auto_t_db.

///|
let auto_t_ready : Ref[Bool] = Ref(false)

///|
/// The values of [?n] seen by the Extern hint.
let auto_t_ext_log : Array[String] = []

///|
let auto_t_ext : @tactics.GentacticTag[Unit, Unit] = @tactics.Gentactic::make(
  "auto_t:ext",
)

///|
fn auto_t_setup() -> @kernel.Env raise {
  let env = tt_setup()
  if auto_t_ready.val {
    return env
  }
  auto_t_ready.val = true
  let nat = tt_nat()
  let prop = @kernel.mk_prop
  let o = tt_c("O")
  let s = tt_c("S")
  // even
  let even = tt_add_ind(
    "auto_t_even",
    [],
    Prod(tt_anon(), nat, prop),
    ["auto_t_even_O", "auto_t_even_SS"],
    [
      App(Rel(1), [o]),
      Prod(
        tt_na("n"),
        nat,
        Prod(
          tt_anon(),
          App(Rel(2), [Rel(1)]),
          App(Rel(3), [App(s, [App(s, [Rel(2)])])]),
        ),
      ),
    ],
  )
  let p = tt_add_ind(
    "auto_t_P",
    [],
    Prod(tt_anon(), nat, prop),
    ["auto_t_Pc"],
    [Prod(tt_na("n"), nat, App(Rel(2), [Rel(1)]))],
  )
  ignore(tt_add_def("auto_t_four", tt_num(4)))
  // the "core" database is created by the prelude upstream
  if !@tactics.current_db_names().contains("core") {
    @tactics.create_hint_db(
      false, "core", @kernel.transparent_state_full, false,
    )
  }
  let db = "auto_t_db"
  @tactics.create_hint_db(false, db, @kernel.transparent_state_full, false)
  let dbs = @list.List([db])
  let info : @pretyping.HintInfo = @tactics.empty_hint_info()
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsResolveEntry(
      @list.List([
        (info, false, ConstructRef({ ind: even, idx: 1, })),
        (info, false, ConstructRef({ ind: even, idx: 2, })),
        (info, false, tt_ref("ex_intro")),
      ]),
    ),
  )
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsUnfoldEntry(
      @list.List([EvalConstRef(tt_ref("auto_t_four") |> auto_t_kn)]),
    ),
  )
  // Hint Extern 1 (auto_t_P ?n) => ...
  @tactics.Gentactic::register_interp(auto_t_ext, (lfun, _) => {
    let tag = @pretyping.Geninterp::val_tag(
      @pretyping.Genarg::topwit(@tactics.wit_constr),
    )
    let n = match lfun.get("n") {
      Some(v) => @pretyping.Geninterp::val_project(tag, v).unwrap()
      None => abort("auto_test: ?n not bound")
    }
    @engine.Goal::enter(gl => {
      auto_t_ext_log.push(
        @lib.string_of_ppcmds(@printing.pr_econstr_env(gl.env(), gl.sigma(), n)),
      )
      @tactics.exact_check(tt_app(tt_c("auto_t_Pc"), [n]))
    })
  })
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsExternEntry(
      {
        hint_priority: Some(1),
        hint_pattern: Some(
          (
            @sorted_set.SortedSet(["n"]),
            PApp(PRef(IndRef(p)), [PMeta(Some("n"))]),
          ),
        ),
      },
      @tactics.Gentactic::glb(auto_t_ext, ()),
    ),
  )
  env
}

///|
fn auto_t_kn(gr : @kernel.GlobRef) -> @kernel.Constant {
  match gr {
    ConstRef(kn) => kn
    _ => abort("auto_t_kn")
  }
}

///|
fn auto_t_even(n : @kernel.Constr) -> @kernel.Constr raise {
  tt_app(tt_c("auto_t_even"), [n])
}

///|
let auto_t_dbs : @list.List[String] = @list.List(["auto_t_db"])

///|
/// [auto with auto_t_db] (depth [n])
fn auto_t_auto(
  n? : Int32,
  debug? : @tactics.HintsDebug,
) -> @engine.Tactic[Unit] {
  @tactics.gen_auto(debug?, n, @list.List([]), Some(auto_t_dbs))
}

///|
/// Runs [f] and returns the notice messages it printed.
fn auto_t_notices(f : () -> Unit raise) -> String raise {
  let msgs : Array[String] = []
  let feeder = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Notice, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  f() catch {
    e => {
      @lib.Feedback::del_feeder(feeder)
      raise e
    }
  }
  @lib.Feedback::del_feeder(feeder)
  msgs.join("\n")
}

///|
test "auto: resolve hints and search depth" {
  let _ = auto_t_setup()
  // auto with auto_t_db proves even 8 (5 levels)
  let pr = tt_run(tt_start(auto_t_even(tt_num(8))), auto_t_auto())
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(auto_t_even_SS (S (S (S (S (S (S O))))))
      #|   (auto_t_even_SS (S (S (S (S O))))
      #|      (auto_t_even_SS (S (S O)) (auto_t_even_SS O auto_t_even_O))))
    ),
  )
  // even 10 needs 6 levels: auto does not fail but leaves the goal
  let pr = tt_run(tt_start(auto_t_even(tt_num(10))), auto_t_auto())
  inspect(pr.is_done(), content="false")
  inspect(
    tt_goals(pr),
    content=(
      #| |- (auto_t_even (S (S (S (S (S (S (S (S (S (S O)))))))))))
    ),
  )
  // ... and succeeds with depth 6
  let pr = tt_run(tt_start(auto_t_even(tt_num(10))), auto_t_auto(n=6))
  inspect(pr.is_done(), content="true")
  // without the database, auto cannot prove it
  let pr = tt_run(
    tt_start(auto_t_even(tt_num(2))),
    @tactics.gen_auto(None, @list.List([]), Some(@list.List([]))),
  )
  inspect(pr.is_done(), content="false")
  // default_auto uses only "core"
  let pr = tt_run(tt_start(auto_t_even(tt_num(0))), @tactics.default_auto())
  inspect(pr.is_done(), content="false")
}

///|
test "auto: local hypotheses, intro and lemmas" {
  let _ = auto_t_setup()
  let nat = tt_nat()
  // forall n, even n -> even (S (S (S (S n))))
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    nat,
    Prod(
      tt_na("H"),
      auto_t_even(Rel(1)),
      auto_t_even(
        tt_app(tt_c("S"), [
          tt_app(tt_c("S"), [tt_app(tt_c("S"), [tt_app(tt_c("S"), [Rel(2)])])]),
        ]),
      ),
    ),
  )
  let pr = tt_run(tt_start(goal), auto_t_auto())
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(fun (n : nat) (H : auto_t_even n) =>
      #| auto_t_even_SS (S (S n)) (auto_t_even_SS n H))
    ),
  )
  // the "using" lemmas: auto using auto_t_even_O, auto_t_even_SS (no db)
  let lems : @list.List[@proofs.DelayedOpenConstr] = @list.List([
    (_, sigma) => (sigma, tt_c("auto_t_even_O")),
    (_, sigma) => (sigma, tt_c("auto_t_even_SS")),
  ])
  let pr = tt_run(
    tt_start(auto_t_even(tt_num(4))),
    @tactics.gen_auto(None, lems, Some(@list.List([]))),
  )
  inspect(pr.is_done(), content="true")
  // a non-reference "using" term is ignored with a warning
  let msgs : Array[String] = []
  let feeder = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Warning, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  let lems : @list.List[@proofs.DelayedOpenConstr] = @list.List([
    (_, sigma) => (sigma, tt_app(tt_c("S"), [tt_c("O")])),
  ])
  let pr = tt_run(
    tt_start(auto_t_even(tt_num(0))),
    @tactics.gen_auto(None, lems, Some(@list.List([]))),
  )
  @lib.Feedback::del_feeder(feeder)
  inspect(pr.is_done(), content="false")
  inspect(
    msgs.join("\n"),
    content=(
      #|Use of the non-reference term S O in "using" clauses is ignored.
      #|[non-reference-hint-using,automation,default]
    ),
  )
}

///|
test "trivial: only priority 0 hints, complete" {
  let _ = auto_t_setup()
  let triv = @tactics.gen_trivial(@list.List([]), Some(auto_t_dbs))
  let pr = tt_run(tt_start(auto_t_even(tt_num(0))), triv)
  inspect(pr.is_done(), content="true")
  inspect(tt_term(pr), content="auto_t_even_O")
  // auto_t_even_SS has priority 1: trivial leaves the goal
  let pr = tt_run(tt_start(auto_t_even(tt_num(2))), triv)
  inspect(pr.is_done(), content="false")
  inspect(
    tt_goals(pr),
    content=(
      #| |- (auto_t_even (S (S O)))
    ),
  )
  // intro and assumption
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), auto_t_even(Rel(1)), auto_t_even(Rel(2))),
  )
  let pr = tt_run(tt_start(goal), triv)
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(fun (n : nat) (H : auto_t_even n) => H)
    ),
  )
  // unknown database
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          tt_start(auto_t_even(tt_num(0))),
          @tactics.gen_trivial(
            @list.List([]),
            Some(@list.List(["auto_t_nodb"])),
          ),
        ),
      )
    }),
    content="No such Hint database: auto_t_nodb.",
  )
}

///|
test "auto: Hint Extern through concl_pattern" {
  let _ = auto_t_setup()
  auto_t_ext_log.clear()
  let pr = tt_run(
    tt_start(tt_app(tt_c("auto_t_P"), [tt_num(3)])),
    auto_t_auto(),
  )
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(auto_t_Pc (S (S (S O))))
    ),
  )
  inspect(
    auto_t_ext_log.join("; "),
    content=(
      #|(S (S (S O)))
    ),
  )
  // concl_pattern alone fails on a non-matching conclusion
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let pat : @pretyping.ConstrPattern = PApp(PRef(tt_ref("auto_t_P")), [
    PMeta(Some("n")),
  ])
  let concl = auto_t_even(tt_num(0))
  ignore(sigma)
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          tt_start(concl),
          @tactics.concl_pattern(
            concl,
            Some(pat),
            @tactics.Gentactic::glb(auto_t_ext, ()),
          ),
        ),
      )
    }),
    content="pattern-matching failed",
  )
}

///|
test "auto: info and debug traces" {
  let _ = auto_t_setup()
  let out = auto_t_notices(() => {
    let pr = tt_run(tt_start(auto_t_even(tt_num(2))), auto_t_auto(debug=Info))
    inspect(pr.is_done(), content="true")
  })
  inspect(
    out,
    content=(
      #|(* info auto: *)
      #|simple apply auto_t_even_SS (in auto_t_db).
      #| exact auto_t_even_O (in auto_t_db).
    ),
  )
  // nothing found: "idtac."
  let out = auto_t_notices(() => {
    let pr = tt_run(
      tt_start(auto_t_even(tt_num(1))),
      @tactics.gen_trivial(debug=Info, @list.List([]), Some(auto_t_dbs)),
    )
    inspect(pr.is_done(), content="false")
  })
  inspect(
    out,
    content=(
      #|(* info trivial: *)
      #|idtac.
    ),
  )
  let out = auto_t_notices(() => {
    let pr = tt_run(
      tt_start(auto_t_even(tt_num(0))),
      @tactics.gen_trivial(debug=Debug, @list.List([]), Some(auto_t_dbs)),
    )
    inspect(pr.is_done(), content="true")
  })
  inspect(
    out,
    content=(
      #|(* debug trivial: *)
      #|* assumption. (*fail*)
      #|* intro. (*fail*)
      #|* exact auto_t_even_O (in auto_t_db). (*success*)
    ),
  )
}

///|
test "eauto: existential instantiation and search" {
  let _ = auto_t_setup()
  // exists n, even (S n)
  let goal = tt_app(tt_c("ex"), [
    tt_nat(),
    Lambda(tt_na("n"), tt_nat(), auto_t_even(tt_app(tt_c("S"), [Rel(1)]))),
  ])
  // auto cannot use the eauto-only hint ex_intro
  let pr = tt_run(tt_start(goal), auto_t_auto())
  inspect(pr.is_done(), content="false")
  let pr = tt_run(
    tt_start(goal),
    @tactics.gen_eauto(@list.List([]), Some(auto_t_dbs)),
  )
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(ex_intro nat (fun n : nat => auto_t_even (S n)) (S O)
      #|   (auto_t_even_SS O auto_t_even_O))
    ),
  )
  // eauto does not fail when the search fails: the goal is left as is
  let pr = tt_run(
    tt_start(auto_t_even(tt_num(3))),
    @tactics.gen_eauto(@list.List([]), Some(auto_t_dbs)),
  )
  inspect(pr.is_done(), content="false")
  inspect(
    tt_goals(pr),
    content=(
      #| |- (auto_t_even (S (S (S O))))
    ),
  )
  // depth
  let pr = tt_run(
    tt_start(auto_t_even(tt_num(4))),
    @tactics.gen_eauto(depth=2, @list.List([]), Some(auto_t_dbs)),
  )
  inspect(pr.is_done(), content="false")
  let pr = tt_run(
    tt_start(auto_t_even(tt_num(4))),
    @tactics.gen_eauto(depth=3, @list.List([]), Some(auto_t_dbs)),
  )
  inspect(pr.is_done(), content="true")
  // unknown database: an error
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          tt_start(auto_t_even(tt_num(0))),
          @tactics.gen_eauto(@list.List([]), Some(@list.List(["auto_t_nodb"]))),
        ),
      )
    }),
    content="No such Hint database: auto_t_nodb.",
  )
  // info eauto
  let out = auto_t_notices(() => {
    let pr = tt_run(
      tt_start(goal),
      @tactics.gen_eauto(debug=Info, @list.List([]), Some(auto_t_dbs)),
    )
    inspect(pr.is_done(), content="true")
  })
  inspect(
    out,
    content=(
      #|(* info eauto: *)
      #|simple eapply ex_intro.
      #| simple apply auto_t_even_SS.
      #|  exact auto_t_even_O.
    ),
  )
  // debug eauto: the position and depth of each explored state
  let msgs : Array[String] = []
  let feeder = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Debug, _, _, pp) | Message(Notice, _, _, pp) =>
        msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  let pr = tt_run(
    tt_start(goal),
    @tactics.gen_eauto(debug=Debug, @list.List([]), Some(auto_t_dbs)),
  )
  @lib.Feedback::del_feeder(feeder)
  inspect(pr.is_done(), content="true")
  inspect(
    msgs.join("\n"),
    content=(
      #|(* debug eauto: *)
      #|1 depth=5 
      #|1.1 depth=4 simple eapply ex_intro
      #|1.1.1 depth=3 simple apply auto_t_even_SS
      #|1.1.1.1 depth=3 exact auto_t_even_O
    ),
  )
}

///|
test "eauto: local hypotheses and eauto_with_bases" {
  let _ = auto_t_setup()
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(
      tt_na("H"),
      auto_t_even(Rel(1)),
      auto_t_even(tt_app(tt_c("S"), [tt_app(tt_c("S"), [Rel(2)])])),
    ),
  )
  let db = @tactics.searchtable_map("auto_t_db")
  let pr = tt_run(
    tt_start(goal),
    @tactics.eauto_with_bases(@list.List([]), @list.List([db])),
  )
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(fun (n : nat) (H : auto_t_even n) => auto_t_even_SS n H)
    ),
  )
}

///|
test "eassumption and eexact" {
  let _ = auto_t_setup()
  // no hypothesis
  inspect(
    tt_err(() => {
      ignore(tt_run(tt_start(auto_t_even(tt_num(0))), @tactics.e_assumption()))
    }),
    content="No applicable tactic.",
  )
  // forall n, even n -> exists m, even m: intros; eexists; eassumption
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(
      tt_na("H"),
      auto_t_even(Rel(1)),
      tt_app(tt_c("ex"), [
        tt_nat(),
        Lambda(tt_na("m"), tt_nat(), auto_t_even(Rel(1))),
      ]),
    ),
  )
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr = tt_run(pr, @tactics.intro())
  let pr = tt_run(pr, @tactics.eapply(tt_c("ex_intro")))
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, H : (auto_t_even n) |- (auto_t_even ?m)
    ),
  )
  let pr = tt_run(pr, @tactics.e_assumption())
  inspect(pr.is_done(), content="true")
  inspect(
    tt_term(pr),
    content=(
      #|(fun (n : nat) (H : auto_t_even n) =>
      #| ex_intro nat (fun m : nat => auto_t_even m) n H)
    ),
  )
  // eexact
  let pr = tt_run(
    tt_start(auto_t_even(tt_num(0))),
    @tactics.e_give_exact(tt_c("auto_t_even_O")),
  )
  inspect(pr.is_done(), content="true")
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          tt_start(auto_t_even(tt_num(2))),
          @tactics.e_give_exact(tt_c("auto_t_even_O")),
        ),
      )
    }),
    content=(
      #|Not convertible: "auto_t_even O" with "auto_t_even (S (S O))".
    ),
  )
}

///|
test "autounfold" {
  let _ = auto_t_setup()
  let goal = auto_t_even(tt_c("auto_t_four"))
  let pr = tt_run(
    tt_start(goal),
    @tactics.autounfold_tac(Some(auto_t_dbs), @pretyping.on_concl()),
  )
  inspect(
    tt_goals(pr),
    content=(
      #| |- (auto_t_even (S (S (S (S O)))))
    ),
  )
  // autounfold_one
  let pr = tt_run(tt_start(goal), @tactics.autounfold_one(auto_t_dbs, None))
  inspect(
    tt_goals(pr),
    content=(
      #| |- (auto_t_even (S (S (S (S O)))))
    ),
  )
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.autounfold_one(auto_t_dbs, None)))),
    content="Tactic failure: Nothing to unfold.",
  )
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          tt_start(goal),
          @tactics.autounfold_one(@list.List(["auto_t_nodb"]), None),
        ),
      )
    }),
    content="Unknown database auto_t_nodb.",
  )
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          tt_start(goal),
          @tactics.autounfold_tac(
            Some(@list.List(["auto_t_nodb"])),
            @pretyping.on_concl(),
          ),
        ),
      )
    }),
    content="Unknown database auto_t_nodb",
  )
  // in a hypothesis
  let goal2 : @kernel.Constr = Prod(
    tt_na("H"),
    auto_t_even(tt_c("auto_t_four")),
    auto_t_even(tt_num(4)),
  )
  let pr = tt_run(tt_start(goal2), @tactics.intro())
  let pr = tt_run(pr, @tactics.autounfold_one(auto_t_dbs, Some(("H", InHyp))))
  inspect(
    tt_goals(pr),
    content=(
      #|H : (auto_t_even (S (S (S (S O))))) |- (auto_t_even (S (S (S (S O)))))
    ),
  )
  // and auto then solves it by assumption
  let pr = tt_run(pr, auto_t_auto())
  inspect(pr.is_done(), content="true")
}
