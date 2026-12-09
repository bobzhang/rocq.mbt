// Tests of vernac/proof_diffs and vernac/vernacgoal: goal display and
// proof diffs on proofs built with Proof::start and refinements.
//
// [vgt_setup()] starts the compilation unit [VernacGoalTest] (once per
// test process) and declares, in the global environment and the name
// table (as src/printing/printing_env_test.mbt and printer_test.mbt):
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive bool : Set := true : bool | false : bool.
//   Definition vgt_eqn : nat -> nat -> Prop :=
//     fun n m => forall P : nat -> Prop, P n -> P m.
//   Notation "x = y" := (vgt_eqn x y)  (level 70, no assoc.)
// Names declared here are prefixed by [vgt].

///|
let vgt_started : Ref[Bool] = Ref(false)

///|
fn vgt_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn vgt_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["VernacGoalTest"])
}

///|
fn vgt_kn(s : String) -> @kernel.KerName {
  @kernel.KerName::make(MPfile(vgt_dp()), s)
}

///|
fn vgt_nat_ind() -> @kernel.Inductive {
  { mind: vgt_kn("nat"), idx: 0, }
}

///|
fn vgt_nat() -> @kernel.Constr {
  @kernel.mk_ind(vgt_nat_ind())
}

///|
fn vgt_bool() -> @kernel.Constr {
  @kernel.mk_ind({ mind: vgt_kn("bool"), idx: 0, })
}

///|
fn vgt_o() -> @kernel.Constr {
  @kernel.mk_construct({ ind: vgt_nat_ind(), idx: 1, })
}

///|
fn vgt_s(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_construct({ ind: vgt_nat_ind(), idx: 2, }), [c])
}

///|
fn vgt_eqn(a : @kernel.Constr, b : @kernel.Constr) -> @kernel.Constr {
  @kernel.mk_app(@kernel.mk_const(vgt_kn("vgt_eqn")), [a, b])
}

///|
fn vgt_push(name : String, gr : @kernel.GlobRef) -> Unit raise {
  @library.Nametab::push(Until(1), @library.make_path(vgt_dp(), name), gr)
}

///|
fn vgt_def(body : @kernel.Constr) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
fn vgt_simple_ind(
  name : String,
  cons : Array[String],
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
/// The infix notation [x = y] for [vgt_eqn x y] at level 70, with the
/// printing rule of [Metasyntax.make_hunks]: [x " =" brk(1,0) y] in a
/// [hov 0] box (as src/printing/printer_test.mbt).
fn vgt_declare_eq_notation() -> Unit raise {
  let raw = "x = y"
  let ntn = @interp.make_notation_key(
    InConstrEntry,
    @interp.decompose_raw_notation(raw).symbols,
  )
  let vars = ["x", "y"]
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
  let g = @lib.DAst::make(
    @pretyping.GlobConstrR::GApp(
      @lib.DAst::make(GRef(ConstRef(vgt_kn("vgt_eqn")), None)),
      @list.List([@lib.DAst::make(GVar("x")), @lib.DAst::make(GVar("y"))]),
    ),
  )
  let (nc, _) = @interp.notation_constr_of_glob_constr(nenv, g)
  let typ : @interp.NotationVarType = NtnTypeVar(
    @interp.dummy_subscopes,
    NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
  )
  let pat : @interp.Interpretation = (@list.List(vars.map(v => (v, typ))), nc)
  @interp.declare_notation_level(
    ntn,
    (
      { notation_entry: InConstrEntry, notation_level: 70, },
      @list.List([LevelLt(70), LevelLt(70)]),
    ),
  )
  @interp.declare_notation(
    (LastLonelyNotation, ntn),
    pat,
    ((vgt_dp(), @kernel.DirPath::empty(), None), raw),
    use_=ParsingAndPrinting,
    None,
    None,
  )
  let mvar = (lev : @interp.EntryRelativeLevel, side : @interp.Side) => {
    @printing.Unparsing::UnpMetaVar({
      notation_subentry: InConstrEntry,
      notation_relative_level: lev,
      notation_position: Some(side),
    })
  }
  @printing.declare_generic_notation_printing_rules(ntn, {
    notation_printing_reserved: false,
    notation_printing_rules: {
      notation_printing_unparsing: @list.List([
        UnpBox(
          PpHOVB(0),
          @list.List([
            (None, mvar(LevelLt(70), Left)),
            (None, UnpTerminal(" =")),
            (None, UnpCut(PpBrk(1, 0))),
            (None, mvar(LevelLt(70), Right)),
          ]),
        ),
      ]),
      notation_printing_level: 70,
    },
  })
}

///|
fn vgt_setup() -> @kernel.Env raise {
  if !vgt_started.val {
    vgt_started.val = true
    @pretyping.set_solve_all_instances((_, evd, _, _, _) => evd)
    @library.Lib::init()
    @library.Lib::start_compilation(vgt_dp(), MPfile(vgt_dp()))
    ignore(@library.Global::start_library(vgt_dp()))
    ignore(
      @library.Global::add_mind(
        "nat",
        vgt_simple_ind("nat", ["O", "S"], [
          Rel(1),
          Prod(vgt_na("n"), Rel(1), Rel(2)),
        ]),
      ),
    )
    ignore(
      @library.Global::add_mind(
        "bool",
        vgt_simple_ind("bool", ["true", "false"], [Rel(1), Rel(1)]),
      ),
    )
    vgt_push("nat", IndRef(vgt_nat_ind()))
    vgt_push("O", ConstructRef({ ind: vgt_nat_ind(), idx: 1, }))
    vgt_push("S", ConstructRef({ ind: vgt_nat_ind(), idx: 2, }))
    vgt_push("bool", IndRef({ mind: vgt_kn("bool"), idx: 0, }))
    vgt_push(
      "true",
      ConstructRef({ ind: { mind: vgt_kn("bool"), idx: 0, }, idx: 1, }),
    )
    vgt_push(
      "false",
      ConstructRef({ ind: { mind: vgt_kn("bool"), idx: 0, }, idx: 2, }),
    )
    let nat = vgt_nat()
    // fun n m => forall P : nat -> Prop, P n -> P m
    let eqn = @kernel.Constr::Lambda(
      vgt_na("n"),
      nat,
      Lambda(
        vgt_na("m"),
        nat,
        Prod(
          vgt_na("P"),
          Prod(vgt_na("k"), nat, @kernel.mk_prop),
          Prod(
            { name: Anonymous, relevance: Relevant, },
            App(Rel(1), [Rel(3)]),
            App(Rel(2), [Rel(3)]),
          ),
        ),
      ),
    )
    ignore(@library.Global::add_constant("vgt_eqn", vgt_def(eqn)))
    vgt_push("vgt_eqn", ConstRef(vgt_kn("vgt_eqn")))
    vgt_declare_eq_notation()
  }
  @library.Global::env()
}

///|
/// [intro] as a refinement by [fun na : t => ?e].
fn vgt_intro() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = @engine.Goal::env(gl)
    let sigma = @engine.Goal::sigma(gl)
    let concl = @engine.Goal::concl(gl)
    guard @engine.kind(sigma, concl) is Prod(na, t, b) else {
      fail("intro: not a product")
    }
    @proofs.refine(typecheck=true, sigma => {
      let env2 = env.push_rel(LocalAssum(na, t))
      let (sigma, ev) = @engine.new_evar(env2, sigma, b)
      (sigma, @kernel.Constr::Lambda(na, t, ev))
    })
  })
}

///|
/// [exact (fun P h => h)] on a goal [x = x].
fn vgt_refl() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = @engine.Goal::sigma(gl)
    let concl = @engine.Goal::concl(gl)
    guard @engine.kind(sigma, concl) is App(_, args) else {
      fail("refl: not an equality")
    }
    let x = args[0]
    let pty = @kernel.Constr::Prod(vgt_na("k"), vgt_nat(), @kernel.mk_prop)
    let body = @kernel.Constr::Lambda(
      vgt_na("P"),
      pty,
      Lambda(vgt_na("h"), App(Rel(1), [x]), Rel(1)),
    )
    @proofs.refine(typecheck=true, sigma => (sigma, body))
  })
}

///|
fn vgt_poly() -> @engine.PolyFlags {
  @engine.PolyFlags::default()
}

///|
/// The proof of [forall n : nat, n = n].
fn vgt_start_refl() -> (@kernel.Env, @proofs.Proof) raise {
  let env = vgt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let goal = @kernel.Constr::Prod(
    vgt_na("n"),
    vgt_nat(),
    vgt_eqn(Rel(1), Rel(1)),
  )
  let pr = @proofs.Proof::start(
    name="vgt_refl",
    poly=vgt_poly(),
    sigma,
    @list.List([(env, goal)]),
  )
  (env, pr)
}

///|
fn vgt_pp(d : @lib.Pp) -> String {
  @lib.string_of_ppcmds(d)
}

///|
/// Renders a document with its tags visible.
fn vgt_tags(d : @lib.Pp) -> String {
  d.to_string_with(open_tag=t => "<" + t + ">", close_tag=t => "</" + t + ">")
}

///|
fn vgt_set_diffs(v : String) -> Unit raise {
  @library.set_string_option_value(@vernac.opt_name, v)
}

///|
test "vernacgoal: pr_open_subgoals, one goal and no more goals" {
  let (env, pr) = vgt_start_refl()
  vgt_set_diffs("off")
  assert_eq(
    vgt_pp(@vernac.pr_open_subgoals(pr)),
    "1 goal\n  \n  ============================\n  forall n : nat, n = n",
  )
  let (pr, _, _) = @proofs.Proof::run_tactic(env, vgt_intro(), pr)
  assert_eq(
    vgt_pp(@vernac.pr_open_subgoals(pr)),
    "1 goal\n  \n  n : nat\n  ============================\n  n = n",
  )
  // the same goal as [pr_nth_open_subgoal]
  assert_eq(
    vgt_pp(@vernac.pr_nth_open_subgoal(proof=pr, 1)),
    "goal 1 is:\n  \n  n : nat\n  ============================\n  n = n",
  )
  let no_goal = try {
    ignore(@vernac.pr_nth_open_subgoal(proof=pr, 2))
    "ok"
  } catch {
    @lib.UserError(_, msg) => vgt_pp(msg)
    _ => "other"
  }
  assert_eq(no_goal, "No such goal.")
  let (pr, _, _) = @proofs.Proof::run_tactic(env, vgt_refl(), pr)
  assert_true(pr.is_done())
  assert_eq(vgt_pp(@vernac.pr_open_subgoals(pr)), "No more goals.")
}

///|
test "vernacgoal: several goals" {
  let env = vgt_setup()
  vgt_set_diffs("off")
  let sigma = @engine.EvarMap::from_env(env)
  let genv = env.push_named(ProofVar, NLocalAssum("b", Relevant, vgt_bool()))
  let pr = @proofs.Proof::start(
    name="vgt_two",
    poly=vgt_poly(),
    sigma,
    @list.List([
      (genv, vgt_eqn(vgt_o(), vgt_o())),
      (env, vgt_eqn(vgt_s(vgt_o()), vgt_s(vgt_o()))),
      (env, vgt_eqn(vgt_s(vgt_s(vgt_o())), vgt_o())),
    ]),
  )
  inspect(
    vgt_pp(@vernac.pr_open_subgoals(pr)),
    content=(
      #|3 goals
      #|  
      #|  b : bool
      #|  ============================
      #|  O = O
      #|
      #|goal 2 is:
      #| S O = S O
      #|goal 3 is:
      #| S (S O) = O
    ),
  )
  inspect(
    vgt_pp(@vernac.pr_nth_open_subgoal(proof=pr, 3)),
    content=(
      #|goal 3 is:
      #|  
      #|  ============================
      #|  S (S O) = O
    ),
  )
  // focusing on the second goal: the others are unfocused
  let pf = @proofs.Proof::focus(@proofs.no_cond(vgt_focus_kind), (), 2, pr)
  inspect(
    vgt_pp(@vernac.pr_open_subgoals(pf)),
    content=(
      #|1 goal
      #|  
      #|  ============================
      #|  S O = S O
    ),
  )
  @library.set_bool_option_value(["Printing", "Unfocused"], true)
  let shown = vgt_pp(@vernac.pr_open_subgoals(pf))
  @library.set_bool_option_value(["Printing", "Unfocused"], false)
  inspect(
    shown,
    content=(
      #|1 goal
      #|  
      #|  ============================
      #|  S O = S O
      #|
      #|*** Unfocused goals:
      #|
      #|goal 2 is:
      #| O = O
      #|goal 3 is:
      #| S (S O) = O
    ),
  )
  // goal tags and goal names
  @library.set_bool_option_value(["Printing", "Goal", "Names"], true)
  let shown = vgt_pp(@vernac.pr_open_subgoals(pr))
  @library.set_bool_option_value(["Printing", "Goal", "Names"], false)
  inspect(
    shown,
    content=(
      #|3 goals, goal 1 (?Goal)
      #|  
      #|  b : bool
      #|  ============================
      #|  O = O
      #|
      #|goal 2 (?Goal0) is:
      #| S O = S O
      #|goal 3 (?Goal1) is:
      #| S (S O) = O
    ),
  )
  let emacs = vgt_pp(@vernac.pr_goal_emacs(proof=Some(pr), 12345, 7)) catch {
    @lib.UserError(_, msg) => vgt_pp(msg)
    _ => "other"
  }
  inspect(
    emacs,
    content=(
      #|No such goal.
    ),
  )
  let emacs = vgt_pp(@vernac.pr_goal_emacs(proof=None, 1, 7)) catch {
    @lib.UserError(_, msg) => vgt_pp(msg)
    _ => "other"
  }
  inspect(
    emacs,
    content=(
      #|No proof for that state.
    ),
  )
  let by_id = vgt_pp(
    @vernac.pr_goal_by_id(proof=pr, @library.qualid_of_ident("nonexistent")),
  ) catch {
    @lib.UserError(_, msg) => vgt_pp(msg)
    _ => "other"
  }
  inspect(
    by_id,
    content=(
      #|No such goal.
    ),
  )
  // the -emacs display of a goal, with goal tags and the dependent evars
  let g1 = pr.data().goals.nth(0).unwrap()
  @library.set_bool_option_value(
    ["Printing", "Dependent", "Evars", "Line"],
    true,
  )
  @library.set_bool_option_value(["Printing", "Goal", "Tags"], true)
  let emacs = vgt_pp(@vernac.pr_goal_emacs(proof=Some(pr), g1, 7))
  let tagged = vgt_pp(@vernac.pr_nth_open_subgoal(proof=pr, 2))
  let all = vgt_pp(@vernac.pr_open_subgoals(pr))
  @library.set_bool_option_value(["Printing", "Goal", "Tags"], false)
  @library.set_bool_option_value(
    ["Printing", "Dependent", "Evars", "Line"],
    false,
  )
  // evar numbers depend on the other tests: they are computed
  let ids = pr.data().goals.to_array()
  assert_eq(
    emacs,
    "goal ID \{ids[0]} at state 7\n  \n  b : bool\n  ============================\n  O = O\n\n(dependent evars: ; in current goal:)",
  )
  assert_eq(
    tagged,
    "goal 2 (ID \{ids[1]}) is:\n  \n  ============================\n  S O = S O",
  )
  assert_eq(
    all,
    "3 goals (ID \{ids[0]})\n  \n  b : bool\n  ============================\n  O = O\n\ngoal 2 (ID \{ids[1]}) is:\n S O = S O\ngoal 3 (ID \{ids[2]}) is:\n S (S O) = O\n\n(dependent evars: ; in current goal:)",
  )
  // the focused goal is solved: the other goals are in the background
  let (pf2, _, _) = @proofs.Proof::run_tactic(env, vgt_refl(), pf)
  inspect(
    vgt_pp(@vernac.pr_open_subgoals(quiet=true, pf2)),
    content=(
      #|2 goals
      #|
      #|goal 1 is:
      #| O = O
      #|goal 2 is:
      #| S (S O) = O
    ),
  )
  inspect(
    vgt_pp(@vernac.pr_open_subgoals(pf2)),
    content=(
      #|2 goals
      #|
      #|goal 1 is:
      #| O = O
      #|goal 2 is:
      #| S (S O) = O
    ),
  )
}

///|
let vgt_focus_kind : @proofs.FocusKind[Unit] = @proofs.new_focus_kind(
  "vernacgoal_test_kind",
)

///|
test "proof_diffs: Diffs option" {
  vgt_set_diffs("off")
  assert_false(@vernac.show_diffs())
  vgt_set_diffs("on")
  assert_true(@vernac.show_diffs())
  assert_false(@vernac.show_removed())
  vgt_set_diffs("removed")
  assert_true(@vernac.show_removed())
  let bad = try {
    vgt_set_diffs("maybe")
    "ok"
  } catch {
    @lib.UserError(_, msg) => vgt_pp(msg)
    _ => "other"
  }
  assert_eq(
    bad, "Diffs option only accepts the following values: \"off\", \"on\", \"removed\".",
  )
  @vernac.write_color_enabled(false)
  let nocolor = try {
    vgt_set_diffs("on")
    "ok"
  } catch {
    @lib.UserError(_, msg) => vgt_pp(msg)
    _ => "other"
  }
  @vernac.write_color_enabled(true)
  assert_eq(
    nocolor, "Enabling Diffs requires setting the \"-color\" command line argument to \"on\" or \"auto\".",
  )
  vgt_set_diffs("off")
}

///|
test "proof_diffs: tokenize_string" {
  ignore(vgt_setup())
  @debug.debug_inspect(
    @vernac.tokenize_string("forall n : nat, n = S n").to_array(),
    content=(
      #|["forall", "n", ":", "nat", ",", "n", "=", "S", "n"]
    ),
  )
  @debug.debug_inspect(
    @vernac.tokenize_string("f \"a b\" (* c *) x").to_array(),
    content=(
      #|["f", "\"a b\"", "(*", "c", "*", ")", "x"]
    ),
  )
  let bad = try {
    ignore(@vernac.tokenize_string("\"unterminated"))
    "ok"
  } catch {
    @lib.DiffFailure(msg) => msg
    _ => "other"
  }
  inspect(
    bad,
    content=(
      #|Input string is not lexable
    ),
  )
}

///|
test "proof_diffs: diff_hyps" {
  ignore(vgt_setup())
  vgt_set_diffs("on")
  let hyp = (ids : Array[String], rhs : String) => {
    let info : @vernac.HypInfo = {
      idents: @list.List(ids),
      rhs_pp: @lib.str(rhs),
    }
    info
  }
  let mk_map = (l : Array[@vernac.HypInfo]) => {
    let mut m = @sorted_map.SortedMap::empty()
    for h in l {
      for id in h.idents {
        m = m.insert(id, h)
      }
    }
    m
  }
  // old: n, m : nat; b : bool    new: n : nat; m : bool; c : nat
  let o_nm = hyp(["n", "m"], " : nat")
  let o_b = hyp(["b"], " : bool")
  let n_n = hyp(["n"], " : nat")
  let n_m = hyp(["m"], " : bool")
  let n_c = hyp(["c"], " : nat")
  let o_lines = @list.List([@list.List(["n", "m"]), @list.List(["b"])])
  let n_lines = @list.List([
    @list.List(["n"]),
    @list.List(["m"]),
    @list.List(["c"]),
  ])
  let pps = @vernac.diff_hyps(
    o_lines,
    mk_map([o_nm, o_b]),
    n_lines,
    mk_map([n_n, n_m, n_c]),
  )
  @debug.debug_inspect(
    pps.to_array().map(vgt_tags),
    content=(
      #|[
      #|  "n : nat",
      #|  "<start.diff.added.bg></start.diff.added.bg>m : <diff.added>bool</diff.added><end.diff.added.bg></end.diff.added.bg>",
      #|  "<start.diff.added.bg></start.diff.added.bg><start.diff.added>c</start.diff.added><end.diff.added> : nat</end.diff.added><end.diff.added.bg></end.diff.added.bg>",
      #|]
    ),
  )
  // with removals: the removed lines come before the best matching line
  vgt_set_diffs("removed")
  let pps = @vernac.diff_hyps(
    o_lines,
    mk_map([o_nm, o_b]),
    n_lines,
    mk_map([n_n, n_m, n_c]),
  )
  vgt_set_diffs("off")
  @debug.debug_inspect(
    pps.to_array().map(vgt_tags),
    content=(
      #|[
      #|  "<start.diff.removed.bg></start.diff.removed.bg><start.diff.removed>b</start.diff.removed><end.diff.removed> : bool</end.diff.removed><end.diff.removed.bg></end.diff.removed.bg>",
      #|  "<start.diff.removed.bg></start.diff.removed.bg>n<start.diff.removed>, </start.diff.removed><end.diff.removed>m</end.diff.removed> : nat<end.diff.removed.bg></end.diff.removed.bg>",
      #|  "n : nat",
      #|  "<start.diff.added.bg></start.diff.added.bg>m : <diff.added>bool</diff.added><end.diff.added.bg></end.diff.added.bg>",
      #|  "<start.diff.added.bg></start.diff.added.bg><start.diff.added>c</start.diff.added><end.diff.added> : nat</end.diff.added><end.diff.added.bg></end.diff.added.bg>",
      #|]
    ),
  )
}

///|
test "proof_diffs: diff_goal and pr_open_subgoals with diffs" {
  let (env, pr0) = vgt_start_refl()
  let (pr1, _, _) = @proofs.Proof::run_tactic(env, vgt_intro(), pr0)
  let flags = @pretyping.PrintingFlags::current()
  // diff_goal between the goals of the two steps
  let gm = @vernac.make_goal_map(pr0, pr1)
  let { goals, sigma, .. } = pr1.data()
  let g1 = goals.nth(0).unwrap()
  let og = @vernac.map_goal(g1, gm)
  assert_true(og is Some(_))
  let ng = @vernac.make_goal(@library.Global::env(), sigma, g1)
  vgt_set_diffs("on")
  let (hyps, concl) = @vernac.diff_goal(og_s?=og, flags~, ng)
  @debug.debug_inspect(
    hyps.to_array().map(vgt_tags),
    content=(
      #|["<start.diff.added.bg></start.diff.added.bg><start.diff.added>n</start.diff.added> : <end.diff.added><constr.variable>nat</constr.variable></end.diff.added><end.diff.added.bg></end.diff.added.bg>"]
    ),
  )
  inspect(
    vgt_tags(concl),
    content=(
      #|<start.diff.added.bg></start.diff.added.bg><constr.variable>n</constr.variable><constr.notation> =</constr.notation> <constr.variable>n</constr.variable><end.diff.added.bg></end.diff.added.bg>
    ),
  )
  let (hyps, _) = @vernac.diff_goal(short=true, og_s?=og, flags~, ng)
  assert_true(hyps.is_empty())
  // Diffs "on": the hypothesis [n] is new
  let shown = vgt_tags(@vernac.pr_open_subgoals(oldp=Some(Some(pr0)), pr1))
  inspect(
    shown,
    content=(
      #|1 goal
      #|  <start.diff.added.bg></start.diff.added.bg><start.diff.added>n</start.diff.added> : <end.diff.added><constr.variable>nat</constr.variable></end.diff.added><end.diff.added.bg></end.diff.added.bg>
      #|  ============================
      #|  <start.diff.added.bg></start.diff.added.bg><constr.variable>n</constr.variable><constr.notation> =</constr.notation> <constr.variable>n</constr.variable><end.diff.added.bg></end.diff.added.bg>
    ),
  )
  // first step of a proof: everything is new
  let shown = vgt_tags(@vernac.pr_open_subgoals(oldp=Some(None), pr0))
  inspect(
    shown,
    content=(
      #|1 goal
      #|  
      #|  ============================
      #|  <start.diff.added.bg></start.diff.added.bg><start.diff.added><constr.keyword>forall</constr.keyword></start.diff.added> n : <constr.variable>nat</constr.variable>, <constr.variable>n</constr.variable><constr.notation> =</constr.notation> <end.diff.added><constr.variable>n</constr.variable></end.diff.added><end.diff.added.bg></end.diff.added.bg>
    ),
  )
  // Diffs "removed": the old conclusion is shown with the removed text
  vgt_set_diffs("removed")
  let shown = vgt_tags(@vernac.pr_open_subgoals(oldp=Some(Some(pr0)), pr1))
  inspect(
    shown,
    content=(
      #|1 goal
      #|  <start.diff.added.bg></start.diff.added.bg><start.diff.added>n</start.diff.added> : <end.diff.added><constr.variable>nat</constr.variable></end.diff.added><end.diff.added.bg></end.diff.added.bg>
      #|  ============================
      #|  <start.diff.removed.bg></start.diff.removed.bg><start.diff.removed><constr.keyword>forall</constr.keyword></start.diff.removed> n : <constr.variable>nat</constr.variable><end.diff.removed>,</end.diff.removed> <constr.variable>n</constr.variable><constr.notation> =</constr.notation> <constr.variable>n</constr.variable><end.diff.removed.bg></end.diff.removed.bg>
      #|  <start.diff.added.bg></start.diff.added.bg><constr.variable>n</constr.variable><constr.notation> =</constr.notation> <constr.variable>n</constr.variable><end.diff.added.bg></end.diff.added.bg>
    ),
  )
  // without oldp (or with Diffs off) no diff is computed
  vgt_set_diffs("off")
  inspect(
    vgt_tags(@vernac.pr_open_subgoals(oldp=Some(Some(pr0)), pr1)),
    content=(
      #|1 goal
      #|  
      #|  n : <constr.variable>nat</constr.variable>
      #|  ============================
      #|  <constr.variable>n</constr.variable><constr.notation> =</constr.notation> <constr.variable>n</constr.variable>
    ),
  )
}

///|
test "proof_diffs: diff_concl and diff_proofs" {
  let (env, pr0) = vgt_start_refl()
  let (pr1, _, _) = @proofs.Proof::run_tactic(env, vgt_intro(), pr0)
  let flags = @pretyping.PrintingFlags::current()
  let { goals, sigma, .. } = pr1.data()
  let g1 = goals.nth(0).unwrap()
  let ng = @vernac.make_goal(@library.Global::env(), sigma, g1)
  vgt_set_diffs("on")
  inspect(
    vgt_tags(@vernac.diff_concl(og_s=ng, flags~, ng)),
    content=(
      #|<constr.variable>n</constr.variable><constr.notation> =</constr.notation> <constr.variable>n</constr.variable>
    ),
  )
  vgt_set_diffs("off")
  inspect(
    vgt_tags(@vernac.diff_proofs(diff_opt=DiffOff, old=pr0, flags~, pr1)),
    content=(
      #|(<constr.keyword>fun</constr.keyword> n : <constr.variable>nat</constr.variable> => <constr.evar>?Goal</constr.evar>)
    ),
  )
  inspect(
    vgt_tags(@vernac.diff_proofs(diff_opt=DiffOn, old=pr0, flags~, pr1)),
    content=(
      #|<start.diff.added.bg></start.diff.added.bg><start.diff.added>(</start.diff.added><constr.keyword>fun</constr.keyword> n : <constr.variable>nat</constr.variable><end.diff.added> =></end.diff.added> ?Goal<diff.added>)</diff.added><end.diff.added.bg></end.diff.added.bg>
    ),
  )
}
