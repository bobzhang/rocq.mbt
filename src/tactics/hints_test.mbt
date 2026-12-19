// Tests of hints*.mbt: hint paths (normalisation, derivation, printing),
// modes, hint databases (exact / apply / extern hints, lookup through
// map_all / map_auto / map_eauto, modes, removal, cuts, transparency),
// the AUTOHINT library objects through [add_hints], printing of databases
// and [hint_res_pf] in a proof.

///|
fn hints_t_gr(s : String) -> @kernel.GlobRef {
  VarRef(s)
}

///|
fn hints_t_pp_path(p : @tactics.HintsPath) -> String {
  @lib.string_of_ppcmds(
    @tactics.pp_hints_path_gen(
      (gr : @kernel.GlobRef) => {
        match gr {
          VarRef(id) => @lib.str(id)
          _ => @lib.str("?")
        }
      },
      p,
    ),
  )
}

///|
test "hints: path normalisation and derivation" {
  let env = @kernel.Env::empty()
  let a : @tactics.HintsPath = PathAtom(
    PathHints(@list.List([hints_t_gr("a")])),
  )
  let b : @tactics.HintsPath = PathAtom(
    PathHints(@list.List([hints_t_gr("b")])),
  )
  // eps . (emp | a) normalises to a
  inspect(
    hints_t_pp_path(
      @tactics.normalize_path(env, PathSeq(PathEpsilon, PathOr(PathEmpty, a))),
    ),
    content="a",
  )
  // (a | a) normalises to a; (a . emp) to emp; eps* to eps
  inspect(
    hints_t_pp_path(@tactics.normalize_path(env, PathOr(a, a))),
    content="a",
  )
  inspect(
    hints_t_pp_path(@tactics.normalize_path(env, PathSeq(a, PathEmpty))),
    content="emp",
  )
  inspect(
    hints_t_pp_path(@tactics.normalize_path(env, PathStar(PathEpsilon))),
    content="eps",
  )
  // the cut "a b": after a, the rest is b; after b, nothing matches
  let ab : @tactics.HintsPath = PathSeq(a, b)
  let d = @tactics.path_derivate(env, ab, Some(hints_t_gr("a")))
  inspect(hints_t_pp_path(d), content="b")
  inspect(@tactics.path_matches_epsilon(d), content="false")
  let d2 = @tactics.path_derivate(env, d, Some(hints_t_gr("b")))
  inspect(hints_t_pp_path(d2), content="eps")
  inspect(@tactics.path_matches_epsilon(d2), content="true")
  inspect(
    hints_t_pp_path(@tactics.path_derivate(env, ab, Some(hints_t_gr("b")))),
    content="emp",
  )
  // an anonymous hint (None) does not match a named atom
  inspect(hints_t_pp_path(@tactics.path_derivate(env, ab, None)), content="emp")
  // _* matches anything and stays _*
  let any_star : @tactics.HintsPath = PathStar(PathAtom(PathAny))
  inspect(hints_t_pp_path(any_star), content="_*")
  inspect(
    hints_t_pp_path(
      @tactics.path_derivate(env, any_star, Some(hints_t_gr("x"))),
    ),
    content="_*",
  )
  inspect(@tactics.path_matches_epsilon(any_star), content="true")
  // (a | b)* a : after a, both "(a|b)* a" and eps remain
  let star_ab_a : @tactics.HintsPath = PathSeq(PathStar(PathOr(a, b)), a)
  let d3 = @tactics.path_derivate(env, star_ab_a, Some(hints_t_gr("a")))
  inspect(hints_t_pp_path(d3), content="(((a | b))* a | eps)")
  inspect(@tactics.path_matches_epsilon(d3), content="true")
  // a sequence of atoms is derived atom by atom
  let a_b : @tactics.HintsPath = PathAtom(
    PathHints(@list.List([hints_t_gr("a"), hints_t_gr("b")])),
  )
  inspect(hints_t_pp_path(a_b), content="a b")
  inspect(
    hints_t_pp_path(@tactics.path_derivate(env, a_b, Some(hints_t_gr("a")))),
    content="b",
  )
}

///|
test "hints: modes" {
  let ms = @tactics.parse_modes("+ - ! =")
  inspect(ms.map(@tactics.string_of_mode).to_array().join(""), content="+-!=")
  inspect(
    @lib.string_of_ppcmds(@tactics.pp_hint_mode(ModeNoHeadEvar)),
    content="!",
  )
  let msg = try {
    ignore(@tactics.parse_mode("*"))
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  inspect(msg, content="Unrecognized hint mode *")
  let m = @tactics.HintModes::union(
    @tactics.HintModes::empty(),
    @tactics.HintModes::empty(),
  )
  let db = @tactics.HintDb::empty(@kernel.transparent_state_full, true).add_modes(
    m,
  )
  inspect(db.use_dn(), content="true")
}

// ---------------------------------------------------------------------------
// Databases. The environment is [tt_setup()] plus
//   Inductive hints_tP : nat -> Prop :=
//   | hints_tP0 : hints_tP O
//   | hints_tPS : forall n, hints_tP n -> hints_tP (S n)
//   | hints_tPtr : forall m n, hints_tP m -> hints_tP n.

///|
fn hints_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn hints_t_ref(s : String) -> @kernel.GlobRef {
  @library.lib_ref(s) catch {
    _ => abort("hints_test: " + s + " is not registered")
  }
}

///|
fn hints_t_nat() -> @kernel.Constr {
  match hints_t_ref("num.nat.type") {
    IndRef(ind) => @kernel.mk_ind(ind)
    _ => abort("hints_test: nat")
  }
}

///|
fn hints_t_o() -> @kernel.Constr {
  match hints_t_ref("num.nat.O") {
    ConstructRef(c) => @kernel.mk_construct(c)
    _ => abort("hints_test: O")
  }
}

///|
fn hints_t_s(c : @kernel.Constr) -> @kernel.Constr {
  match hints_t_ref("num.nat.S") {
    ConstructRef(s) => @kernel.mk_app(@kernel.mk_construct(s), [c])
    _ => abort("hints_test: S")
  }
}

///|
let hints_t_kn : Ref[@kernel.Constant?] = Ref(None)

///|
/// Declares [hints_tP] once and returns the global environment.
fn hints_t_setup() -> @kernel.Env raise {
  let _ = tt_setup()
  if hints_t_kn.val is None {
    let nat = hints_t_nat()
    let e : @kernel.MutualInductiveEntry = {
      mind_entry_record: None,
      mind_entry_finite: Finite,
      mind_entry_params: @kernel.RelContext::of_oldest_first([]),
      mind_entry_inds: [
        {
          mind_entry_typename: "hints_tP",
          mind_entry_arity: Prod(hints_t_na("n"), nat, @kernel.mk_prop),
          mind_entry_consnames: ["hints_tP0", "hints_tPS", "hints_tPtr"],
          mind_entry_lc: [
            App(Rel(1), [hints_t_o()]),
            Prod(
              hints_t_na("n"),
              nat,
              Prod(
                hints_t_na("H"),
                App(Rel(2), [Rel(1)]),
                App(Rel(3), [hints_t_s(Rel(2))]),
              ),
            ),
            Prod(
              hints_t_na("m"),
              nat,
              Prod(
                hints_t_na("n"),
                nat,
                Prod(
                  hints_t_na("H"),
                  App(Rel(3), [Rel(2)]),
                  App(Rel(4), [Rel(2)]),
                ),
              ),
            ),
          ],
        },
      ],
      mind_entry_universes: Monomorphic_ind_entry,
      mind_entry_variance: None,
      mind_entry_private: None,
    }
    let (kn, _) = @library.Global::add_mind("hints_tP", e)
    guard kn.modpath is MPfile(dp) else { abort("hints_test: not a file") }
    let ind : @kernel.Inductive = { mind: kn, idx: 0, }
    @library.Nametab::push(
      Until(1),
      @library.make_path(dp, "hints_tP"),
      IndRef(ind),
    )
    for i, c in ["hints_tP0", "hints_tPS", "hints_tPtr"] {
      @library.Nametab::push(
        Until(1),
        @library.make_path(dp, c),
        ConstructRef({ ind, idx: i + 1, }),
      )
    }
    hints_t_kn.val = Some(kn)
  }
  @library.Global::env()
}

///|
fn hints_t_ind() -> @kernel.Inductive {
  { mind: hints_t_kn.val.unwrap(), idx: 0, }
}

///|
fn hints_t_p(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_ind(hints_t_ind()), [c])
}

///|
fn hints_t_cons(i : Int32) -> @kernel.GlobRef {
  ConstructRef({ ind: hints_t_ind(), idx: i, })
}

///|
fn hints_t_print(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@tactics.FullHint],
) -> String raise {
  l
  .map(h => {
    @lib.string_of_ppcmds(h.print(env, sigma)) +
    " (" +
    h.priority().to_string() +
    ")"
  })
  .to_array()
  .join("; ")
}

///|
fn hints_t_err(f : () -> Unit raise) -> String {
  f() catch {
    e => return @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  "no error"
}

///|
/// A local database with the three constructors.
fn hints_t_local_db(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @tactics.HintDb raise {
  let mut db = @tactics.HintDb::empty(@kernel.transparent_state_full, false)
  for i in 1..<=3 {
    db = @tactics.push_resolves(env, sigma, hints_t_cons(i), db)
  }
  db
}

///|
test "hints: local database, map_all / map_auto / map_none / remove" {
  let env = hints_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let db = hints_t_local_db(env, sigma)
  let full : @kernel.Pred[String] = @kernel.Pred::full()
  let all = db.map_all(env, secvars=full, IndRef(hints_t_ind()))
  inspect(
    hints_t_print(env, sigma, all),
    content="exact hints_tP0 (0); simple apply hints_tPS (1); simple eapply hints_tPtr (2)",
  )
  assert_true(
    all.map(h => h.subgoals()) == @list.List([Some(0), Some(1), Some(1)]),
  )
  assert_true(
    all.map(h => h.name()) ==
    @list.List([
      Some(hints_t_cons(1)),
      Some(hints_t_cons(2)),
      Some(hints_t_cons(3)),
    ]),
  )
  assert_true(all.map(h => h.database()) == @list.List([None, None, None]))
  // the discrimination net filters hints_tPS out on [hints_tP O]
  let hdc = (@kernel.GlobRef::IndRef(hints_t_ind()), [hints_t_o()])
  let l0 = db.map_auto(env, sigma, secvars=full, hdc, hints_t_p(hints_t_o()))
  inspect(
    hints_t_print(env, sigma, l0),
    content="exact hints_tP0 (0); simple eapply hints_tPtr (2)",
  )
  let concl1 = hints_t_p(hints_t_s(hints_t_o()))
  let hdc1 = (@kernel.GlobRef::IndRef(hints_t_ind()), [hints_t_s(hints_t_o())])
  let l1 = db.map_auto(env, sigma, secvars=full, hdc1, concl1)
  inspect(
    hints_t_print(env, sigma, l1),
    content="exact hints_tP0 (0); simple apply hints_tPS (1); simple eapply hints_tPtr (2)",
  )
  // no hint without a pattern
  inspect(db.map_none(secvars=full).is_empty(), content="true")
  // removal
  let db2 = db.remove_one(env, hints_t_cons(3))
  inspect(
    hints_t_print(
      env,
      sigma,
      db2.map_all(env, secvars=full, IndRef(hints_t_ind())),
    ),
    content="exact hints_tP0 (0); simple apply hints_tPS (1)",
  )
  let db3 = db2.remove_list(env, @list.List([hints_t_cons(1), hints_t_cons(2)]))
  inspect(
    db3.map_all(env, secvars=full, IndRef(hints_t_ind())).is_empty(),
    content="true",
  )
  // the original database is unchanged (persistent)
  inspect(
    db.map_all(env, secvars=full, IndRef(hints_t_ind())).length(),
    content="3",
  )
  // [iter] visits the nopat hints (None) first, then every head
  let heads = []
  db.iter((h, _, l) => heads.push((h is Some(_), l.length())))
  assert_true(heads == [(false, 0), (true, 3)])
}

///|
test "hints: discriminated database and modes through map_eauto" {
  let env = hints_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let db0 = @tactics.HintDb::empty(@kernel.transparent_state_full, true)
  let mut db = db0
  for i in 1..<=3 {
    db = @tactics.push_resolves(env, sigma, hints_t_cons(i), db)
  }
  let full : @kernel.Pred[String] = @kernel.Pred::full()
  let (sigma, ev) = @engine.new_evar(env, sigma, hints_t_nat())
  let concl = hints_t_p(ev)
  let hdc = (@kernel.GlobRef::IndRef(hints_t_ind()), [ev])
  // no mode: the evar matches every pattern
  match db.map_eauto(env, sigma, secvars=full, hdc, concl) {
    ModeMatch(None, l) =>
      inspect(
        hints_t_print(env, sigma, l),
        content="exact hints_tP0 (0); simple apply hints_tPS (1); simple eapply hints_tPtr (2)",
      )
    _ => fail("expected a match without modes")
  }
  // mode [+]: the evar argument is forbidden
  let modes = @tactics.HintModes::empty()
  let db_in = db.add_modes(modes)
  inspect(db_in.find_mode(env, IndRef(hints_t_ind())).length(), content="0")
  let db = hints_t_add_mode(db, env, @list.List([ModeInput]))
  match db.map_eauto(env, sigma, secvars=full, hdc, concl) {
    ModeMismatch => ()
    _ => fail("expected a mode mismatch")
  }
  match
    db.map_eauto(
      env,
      sigma,
      secvars=full,
      (@kernel.GlobRef::IndRef(hints_t_ind()), [hints_t_o()]),
      hints_t_p(hints_t_o()),
    ) {
    ModeMatch(Some(_), l) =>
      inspect(
        hints_t_print(env, sigma, l),
        content="exact hints_tP0 (0); simple eapply hints_tPtr (2)",
      )
    _ => fail("expected a mode match")
  }
  // modes [=]: frozen evars are recorded in the restriction
  let dbf = hints_t_add_mode(
    @tactics.push_resolves(
      env,
      sigma,
      hints_t_cons(1),
      @tactics.HintDb::empty(@kernel.transparent_state_full, true),
    ),
    env,
    @list.List([ModeFrozen]),
  )
  match dbf.map_eauto_modes(env, sigma, secvars=full, hdc, concl) {
    Some((Some(ms), _)) => {
      let r = ms.head()
      inspect(r.mode_frozen_evars.length(), content="1")
      inspect(ms.tail() is None, content="true")
    }
    _ => fail("expected a frozen mode match")
  }
}

///|
let hints_t_mode_counter : Ref[Int32] = Ref(0)

///|
/// Adds a mode for [hints_tP] to [db]: [Hint_db.add_mode] is private, so
/// the mode is declared in a fresh global database (through [add_hints])
/// whose modes table is then merged with [add_modes].
fn hints_t_add_mode(
  db : @tactics.HintDb,
  _env : @kernel.Env,
  m : @list.List[@tactics.HintMode],
) -> @tactics.HintDb raise {
  hints_t_mode_counter.val += 1
  let name = "hints_t_modes_" + hints_t_mode_counter.val.to_string()
  @tactics.create_hint_db(false, name, @kernel.transparent_state_full, true)
  @tactics.add_hints(
    locality=Export,
    @list.List([name]),
    HintsModeEntry(IndRef(hints_t_ind()), m),
  )
  db.add_modes(@tactics.searchtable_map(name).modes())
}

///|
let hints_t_ext : @tactics.GentacticTag[Int32, Int32] = @tactics.Gentactic::make(
  "hints_t:ext",
)

///|
let hints_t_ext_registered : Ref[Bool] = Ref(false)

///|
fn hints_t_register_ext() -> Unit {
  if hints_t_ext_registered.val {
    return
  }
  hints_t_ext_registered.val = true
  @tactics.Gentactic::register_print(
    hints_t_ext,
    n => PrinterBasic((_, _) => @lib.str("ext_raw ") + @lib.int(n)),
    n => PrinterBasic((_, _) => @lib.str("ext ") + @lib.int(n)),
  )
  @tactics.Gentactic::register_subst(hints_t_ext, (_, n) => n)
}

///|
test "hints: global database through add_hints" {
  let env = hints_t_setup()
  hints_t_register_ext()
  let sigma = @engine.EvarMap::from_env(env)
  let full : @kernel.Pred[String] = @kernel.Pred::full()
  let name = "hints_t_db"
  @tactics.create_hint_db(false, name, @kernel.transparent_state_full, false)
  let dbs = @list.List([name])
  let info : @pretyping.HintInfo = @tactics.empty_hint_info()
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsResolveEntry(
      @list.List([
        (info, false, hints_t_cons(1)),
        (info, false, hints_t_cons(2)),
      ]),
    ),
  )
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsImmediateEntry(@list.List([hints_t_cons(1)])),
  )
  // Hint Extern 3 (hints_tP O) => ext 7, and Hint Extern 5 => ext 8
  let pat = @pretyping.pattern_of_constr(env, sigma, hints_t_p(hints_t_o()))
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsExternEntry(
      {
        hint_priority: Some(3),
        hint_pattern: Some((@sorted_set.SortedSet([]), pat)),
      },
      @tactics.Gentactic::glb(hints_t_ext, 7),
    ),
  )
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsExternEntry(
      { hint_priority: Some(5), hint_pattern: None, },
      @tactics.Gentactic::glb(hints_t_ext, 8),
    ),
  )
  let db = @tactics.searchtable_map(name)
  inspect(
    hints_t_print(
      env,
      sigma,
      db.map_all(env, secvars=full, IndRef(hints_t_ind())),
    ),
    content="exact hints_tP0 (0); simple apply hints_tP0 ; trivial (1); simple apply hints_tPS (1); (*external*) ext 7 (3); (*external*) ext 8 (5)",
  )
  let ext = db.map_none(secvars=full)
  inspect(hints_t_print(env, sigma, ext), content="(*external*) ext 8 (5)")
  assert_true(ext.map(h => h.database()) == @list.List([Some("hints_t_db")]))
  assert_true(ext.map(h => h.subgoals()) == @list.List([None]))
  // the extern pattern is kept, the default patterns are not exposed
  let with_pat = db
    .map_all(env, secvars=full, IndRef(hints_t_ind()))
    .filter(h => h.pattern() is Some(_))
  inspect(with_pat.length(), content="1")
  // cuts and transparency
  let a : @tactics.HintsPath = PathAtom(
    PathHints(@list.List([hints_t_cons(1)])),
  )
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsCutEntry(PathSeq(a, PathStar(PathAtom(PathAny)))),
  )
  @tactics.add_hints(
    locality=Export,
    dbs,
    HintsTransparencyEntry(HintsConstants, false),
  )
  let db = @tactics.searchtable_map(name)
  inspect(
    @lib.string_of_ppcmds(
      @tactics.pp_hints_path_gen(gr => @printing.pr_global(gr), db.cut()),
    ),
    content="hints_tP0 _*",
  )
  inspect(db.transparent_state().tr_cst.is_empty(), content="true")
  inspect(db.transparent_state().tr_var.is_empty(), content="false")
  // printing the database
  inspect(
    @lib.string_of_ppcmds(@tactics.pr_hint_db_by_name(env, sigma, name)),
    content=(
      #|Non-discriminated database
      #|Unfoldable variable definitions: all
      #|Unfoldable constant definitions: none
      #|Unfoldable projection definitions: all
      #|Cut: hints_tP0 _*
      #|For any goal ->   (*external*) ext 8 (cost 5, id 0)
      #|For hints_tP ->   exact hints_tP0 (cost 0, pattern hints_tP O, id 0)
      #|                  simple apply hints_tP0 ; trivial (cost 1, pattern hints_tP
      #|                                                                    O, id 0)
      #|                  simple apply hints_tPS (cost 1, pattern hints_tP (S ?n), id 0)
      #|                  (*external*) ext 7 (cost 3, pattern hints_tP O, id 0)
      #|
    ),
  )
  // removing a hint by name removes the exact, apply and immediate entries
  @tactics.remove_hints(locality=Export, dbs, @list.List([hints_t_cons(1)]))
  let db = @tactics.searchtable_map(name)
  inspect(
    hints_t_print(
      env,
      sigma,
      db.map_all(env, secvars=full, IndRef(hints_t_ind())),
    ),
    content="simple apply hints_tPS (1); (*external*) ext 7 (3); (*external*) ext 8 (5)",
  )
  inspect(@tactics.current_db_names().contains(name), content="true")
  inspect(
    @tactics.make_db_list(@list.List(["nocore", name])).length(),
    content="1",
  )
}

///|
test "hints: errors" {
  let _ = hints_t_setup()
  inspect(
    hints_t_err(() => {
      ignore(
        @tactics.make_db_list(@list.List(["nocore", "hints_t_no_such_db"])),
      )
    }),
    content="No such Hint database: hints_t_no_such_db.",
  )
  inspect(
    hints_t_err(() => {
      ignore(@tactics.make_db_list(@list.List(["core", "nocore"])))
    }),
    content="The core and nocore databases are mutually exclusive",
  )
  inspect(
    hints_t_err(() => {
      @tactics.add_hints(
        locality=Export,
        @list.List(["nocore"]),
        HintsImmediateEntry(@list.List([hints_t_cons(1)])),
      )
    }),
    content="The hint database \"nocore\" is meant to stay empty.",
  )
  inspect(
    hints_t_err(() => {
      @tactics.add_hints(
        locality=Export,
        @list.List(["hints_t_db2"]),
        HintsModeEntry(
          IndRef(hints_t_ind()),
          @list.List([ModeInput, ModeInput]),
        ),
      )
    }),
    content="hints_tP has 1 arguments while the mode declares 2.",
  )
  inspect(
    hints_t_err(() => {
      ignore(
        @tactics.pr_hint_db_by_name(
          @library.Global::env(),
          @engine.EvarMap::from_env(@library.Global::env()),
          "hints_t_no_such_db",
        ),
      )
    }),
    content="No such Hint database: hints_t_no_such_db.",
  )
  // [hints_tPtr] can only be used by eauto: with [check] and without
  // eapply it is rejected
  inspect(
    try {
      ignore(@tactics.searchtable_map("hints_t_no_such_db"))
      "found"
    } catch {
      @library.NotFound => "Not_found"
    },
    content="Not_found",
  )
}

///|
test "hints: hint_res_pf in a proof" {
  let env = hints_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let db = hints_t_local_db(env, sigma)
  let full : @kernel.Pred[String] = @kernel.Pred::full()
  let hints = db.map_all(env, secvars=full, IndRef(hints_t_ind())).to_array()
  fn hint_of(h : @tactics.FullHint) -> @tactics.Hint {
    match h.repr() {
      Res_pf(h) | ERes_pf(h) | Give_exact(h) | Res_pf_THEN_trivial_fail(h) => h
      _ => abort("hints_test: not a resolve hint")
    }
  }

  let goal = hints_t_p(hints_t_s(hints_t_o()))
  let pr = @proofs.Proof::start(
    name="hints_t_proof",
    poly=@engine.PolyFlags::of_univ_poly(false),
    sigma,
    @list.List::singleton((env, goal)),
  )
  // simple apply hints_tPS
  let (pr, _, _) = @proofs.Proof::run_tactic(
    env,
    @tactics.hint_res_pf(with_classes=false, hint_of(hints[1])),
    pr,
  )
  let { goals, sigma, .. } = pr.data()
  inspect(goals.length(), content="1")
  let concl = @engine.evar_concl(sigma.find_undefined(goals.nth(0).unwrap()))
  inspect(
    @lib.string_of_ppcmds(@printing.pr_leconstr_env(env, sigma, concl)),
    content="hints_tP O",
  )
  // the applicable hints for this goal ([hints_tPS] is filtered out by
  // the discrimination net of the databases)
  let app = @lib.string_of_ppcmds(@tactics.pr_applicable_hint(pr))
  assert_true(app.has_prefix("Applicable Hints :\n"))
  assert_true(
    app.contains(
      "In the database hints_t_db:\n  (*external*) ext 7 (cost 3, pattern hints_tP O, id 0)\n  (*external*) ext 8 (cost 5, id 0)\n",
    ),
  )
  assert_false(app.contains("hints_tPS"))
  // exact hints_tP0
  let (pr, _, _) = @proofs.Proof::run_tactic(
    env,
    @tactics.hint_res_pf(with_classes=false, hint_of(hints[0])),
    pr,
  )
  inspect(pr.is_done(), content="true")
  // fresh_hint of a monomorphic hint is the reference itself
  let (_, c) = @tactics.fresh_hint(env, sigma, hint_of(hints[0]))
  inspect(
    @lib.string_of_ppcmds(@printing.pr_leconstr_env(env, sigma, c)),
    content="hints_tP0",
  )
  let (uctx, _) = @tactics.hint_as_term(hint_of(hints[0]))
  inspect(uctx is None, content="true")
}

///|
test "Hint Immediate: Bound escapes head_constr (upstream quirk)" {
  ignore(tt_setup())
  // hints_t_bound_ax : Prop. Upstream's [head_constr] catches [Bound] only
  // around a partial application, so [make_trivial] lets it escape
  let kn = @library.Global::add_constant(
    "hints_t_bound_ax",
    ParameterEntry({
      parameter_entry_secctx: None,
      parameter_entry_type: @kernel.mk_prop,
      parameter_entry_universes: Monomorphic_entry,
      parameter_entry_inline_code: None,
    }),
  )
  @tactics.create_hint_db(
    false, "hints_t_bound_db", @kernel.transparent_state_full, false,
  )
  let r = try {
    @tactics.add_hints(
      locality=Export,
      @list.List(["hints_t_bound_db"]),
      HintsImmediateEntry(@list.List([ConstRef(kn)])),
    )
    "no error"
  } catch {
    @tactics.Bound => "Bound"
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  inspect(r, content="Bound")
}

///|
test "pp_hints_path_gen and glob_hints_path visit the second path first" {
  let a : @tactics.HintsPath = PathAtom(
    PathHints(@list.List([hints_t_gr("a")])),
  )
  let b : @tactics.HintsPath = PathAtom(
    PathHints(@list.List([hints_t_gr("b")])),
  )
  let seen = []
  let prg = (gr : @kernel.GlobRef) => {
    if gr is VarRef(id) {
      seen.push(id)
    }
    @lib.str("x")
  }
  ignore(@tactics.pp_hints_path_gen(prg, PathSeq(a, b)))
  ignore(@tactics.pp_hints_path_gen(prg, PathOr(a, b)))
  // OCaml evaluates [aux p ++ ... ++ aux p'] right to left
  inspect(seen.join(" "), content="b a b a")
  // [glob_hints_path] on two unbound names reports the second one
  let q = (s : String) => @library.qualid_of_ident(s)
  let pa : @tactics.PreHintsPath = PathAtom(
    PathHints(@list.List([q("hints_t_unbound_a")])),
  )
  let pb : @tactics.PreHintsPath = PathAtom(
    PathHints(@list.List([q("hints_t_unbound_b")])),
  )
  let r = try {
    ignore(@tactics.glob_hints_path(PathSeq(pa, pb)))
    "no error"
  } catch {
    e =>
      match @lib.Loc::strip(e) {
        @library.GlobalizationError(q) =>
          "GlobalizationError " + @library.string_of_qualid(q)
        e2 => @lib.string_of_ppcmds(@lib.CErrors::print(e2))
      }
  }
  inspect(r, content="GlobalizationError hints_t_unbound_b")
}
