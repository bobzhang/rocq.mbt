// Tests of class_tactics*.mbt: typeclass resolution end to end.
//
// The environment declares, as the [Class] / [Instance] commands do
// (vernac/classes.ml: [add_class], [add_instance_hint],
// [set_typeclass_transparency]), the definitional class
//   Class ctac_t_Inhab (A : Set) := { ctac_t_inhab : A }.
// i.e. [ctac_t_Inhab := fun A : Set => A] and
// [ctac_t_inhab := fun (A : Set) (H : ctac_t_Inhab A) => H], with the
// instances
//   Instance ctac_t_Inhab_nat : ctac_t_Inhab nat := O.
//   Instance ctac_t_Inhab_list (A : Set) (H : ctac_t_Inhab A)
//     : ctac_t_Inhab (list A) := cons A H (nil A).
// registered in the [typeclass_instances] hint database (created by the
// prelude upstream, here by the test when it does not exist).

///|
let ctac_t_started : Ref[Bool] = Ref(false)

///|
fn ctac_t_kn(gr : @kernel.GlobRef) -> @kernel.Constant {
  match gr {
    ConstRef(kn) => kn
    _ => abort("ctac_t_kn")
  }
}

///|
fn ctac_t_setup() -> @kernel.Env raise {
  let env = tt_setup()
  if ctac_t_started.val {
    return env
  }
  ctac_t_started.val = true
  let set = @kernel.mk_set
  // Create HintDb typeclass_instances discriminated.
  if !@tactics.current_db_names().contains(@tactics.typeclasses_db) {
    @tactics.create_hint_db(
      false, @tactics.typeclasses_db, @kernel.transparent_state_full, true,
    )
  }
  @tactics.check_typeclasses_db()
  // the class
  let inhab_kn = tt_add_def(
    "ctac_t_Inhab",
    Lambda(tt_na("A"), set, Rel(1)),
    ty=Prod(tt_na("A"), set, set),
  )
  let inhab_c = @kernel.mk_const(inhab_kn)
  let meth_kn = tt_add_def(
    "ctac_t_inhab",
    Lambda(
      tt_na("A"),
      set,
      Lambda(tt_na("H"), tt_app(inhab_c, [Rel(1)]), Rel(1)),
    ),
    ty=Prod(
      tt_na("A"),
      set,
      Prod(tt_na("H"), tt_app(inhab_c, [Rel(1)]), Rel(2)),
    ),
  )
  let cl : @pretyping.Typeclass = {
    cl_univs: @kernel.empty_abstract_context,
    cl_impl: ConstRef(inhab_kn),
    cl_context: @kernel.empty_rel_context.push(LocalAssum(tt_na("A"), set)),
    cl_trivial: false,
    cl_props: @kernel.empty_rel_context.push(
      LocalAssum(tt_na("ctac_t_inhab"), Rel(1)),
    ),
    cl_projs: @list.List([
      { meth_name: Name("ctac_t_inhab"), meth_const: Some(meth_kn), },
    ]),
    cl_strict: false,
    cl_unique: false,
  }
  @pretyping.load_class(env, cl)
  // the class is opaque for resolution
  @tactics.add_hints(
    locality=SuperGlobal,
    @list.List([@tactics.typeclasses_db]),
    HintsTransparencyEntry(
      HintsReferences(@list.List([EvalConstRef(inhab_kn)])),
      false,
    ),
  )
  // the instances
  let nat = tt_nat()
  let inst_nat = tt_add_def(
    "ctac_t_Inhab_nat",
    tt_num(0),
    ty=tt_app(inhab_c, [nat]),
  )
  let list_c = tt_c("list")
  let inst_list = tt_add_def(
    "ctac_t_Inhab_list",
    Lambda(
      tt_na("A"),
      set,
      Lambda(
        tt_na("H"),
        tt_app(inhab_c, [Rel(1)]),
        tt_app(tt_c("cons"), [Rel(2), Rel(1), tt_app(tt_c("nil"), [Rel(2)])]),
      ),
    ),
    ty=Prod(
      tt_na("A"),
      set,
      Prod(
        tt_na("H"),
        tt_app(inhab_c, [Rel(1)]),
        tt_app(inhab_c, [tt_app(list_c, [Rel(2)])]),
      ),
    ),
  )
  let info : @pretyping.HintInfo = @tactics.empty_hint_info()
  for kn in [inst_nat, inst_list] {
    @pretyping.load_instance(env, {
      is_class: ConstRef(inhab_kn),
      is_info: info,
      is_impl: ConstRef(kn),
    })
    @tactics.add_hints(
      locality=SuperGlobal,
      @list.List([@tactics.typeclasses_db]),
      HintsResolveEntry(@list.List([(info, false, ConstRef(kn))])),
    )
  }
  @library.Global::env()
}

///|
fn ctac_t_pr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> String raise {
  @lib.string_of_ppcmds(
    @printing.pr_econstr_env(env, sigma, @engine.nf_evar(sigma, c)),
  )
}

///|
/// Parses and interprets [s] with [interp_constr_evars] (which resolves the
/// typeclass constraints through the hook installed by Class_tactics).
fn ctac_t_interp(s : String) -> String raise {
  let env = ctac_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let c = @parsing.Procq::parse_string(
    @parsing.Procq::eoi_entry(@parsing.lconstr),
    s,
  )
  let (sigma, t) = @interp.interp_constr_evars(env, sigma, c)
  ctac_t_pr(env, sigma, t)
}

///|
fn ctac_t_goal(arg : @kernel.Constr) -> @kernel.Constr raise {
  ignore(ctac_t_setup())
  tt_app(tt_c("ctac_t_Inhab"), [arg])
}

///|
test "class_tactics: interp_constr_evars resolves instances" {
  inspect(
    ctac_t_interp("@ctac_t_inhab nat _"),
    content="(ctac_t_inhab nat ctac_t_Inhab_nat)",
  )
  inspect(
    ctac_t_interp("@ctac_t_inhab (list nat) _"),
    content="(ctac_t_inhab (list nat) (ctac_t_Inhab_list nat ctac_t_Inhab_nat))",
  )
  inspect(
    ctac_t_interp("@ctac_t_inhab (list (list nat)) _"),
    content="(ctac_t_inhab (list (list nat))\n   (ctac_t_Inhab_list (list nat) (ctac_t_Inhab_list nat ctac_t_Inhab_nat)))",
  )
}

///|
test "class_tactics: typeclasses eauto as a tactic" {
  let pr = tt_start(ctac_t_goal(tt_app(tt_c("list"), [tt_nat()])))
  let pr = tt_run(
    pr,
    @tactics.typeclasses_eauto(
      depth=None,
      @list.List([@tactics.typeclasses_db]),
    ),
  )
  inspect(tt_goals(pr), content="")
  inspect(tt_term(pr), content="(ctac_t_Inhab_list nat ctac_t_Inhab_nat)")
  // with a depth limit and breadth-first search
  let pr = tt_start(ctac_t_goal(tt_app(tt_c("list"), [tt_nat()])))
  let pr = tt_run(
    pr,
    @tactics.typeclasses_eauto(
      strategy=Bfs,
      depth=Some(3),
      @list.List([@tactics.typeclasses_db]),
    ),
  )
  inspect(tt_goals(pr), content="")
  inspect(tt_term(pr), content="(ctac_t_Inhab_list nat ctac_t_Inhab_nat)")
}

///|
test "class_tactics: resolve_one_typeclass" {
  let env = ctac_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let goal = ctac_t_goal(
    tt_app(tt_c("list"), [tt_app(tt_c("list"), [tt_nat()])]),
  )
  let (sigma, t) = @tactics.resolve_one_typeclass(env, sigma, goal)
  inspect(
    ctac_t_pr(env, sigma, t),
    content="(ctac_t_Inhab_list (list nat) (ctac_t_Inhab_list nat ctac_t_Inhab_nat))",
  )
  // the deprecated entry point of Typeclasses uses the same engine
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, t) = @pretyping.resolve_one_typeclass(
    env,
    sigma,
    ctac_t_goal(tt_nat()),
  )
  inspect(ctac_t_pr(env, sigma, t), content="ctac_t_Inhab_nat")
  // no instance: Not_found
  let sigma = @engine.EvarMap::from_env(env)
  let r = try {
    ignore(
      @tactics.resolve_one_typeclass(env, sigma, ctac_t_goal(tt_c("bool"))),
    )
    "found"
  } catch {
    @library.NotFound => "Not_found"
    e => "other: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  inspect(r, content="Not_found")
}

///|
test "class_tactics: failing resolutions" {
  let _ = ctac_t_setup()
  // the tactic
  let pr = tt_start(ctac_t_goal(tt_c("bool")))
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          pr,
          @tactics.typeclasses_eauto(
            depth=None,
            @list.List([@tactics.typeclasses_db]),
          ),
        ),
      )
    }),
    content="Tactic failure: Proof search failed.",
  )
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          pr,
          @tactics.typeclasses_eauto(
            depth=Some(2),
            @list.List([@tactics.typeclasses_db]),
          ),
        ),
      )
    }),
    content="Tactic failure: Proof search failed without reaching its limit.",
  )
  // resolution of a mandatory constraint: [resolve_typeclasses] on an
  // implicit argument whose inference is forced
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, ev) = @engine.new_evar(
    src=(None, ImplicitArg(tt_ref("ctac_t_inhab"), (2, "H"), true)),
    typeclass_candidate=true,
    env,
    sigma,
    ctac_t_goal(tt_c("bool")),
  )
  let ev = match ev {
    Evar(ev, _) => ev
    _ => abort("not an evar")
  }
  // (the message is printed by vernac/himsg upstream: "Unable to satisfy
  // the following constraints: ...")
  let r = try {
    ignore(@pretyping.resolve_typeclasses(env, sigma))
    "resolved"
  } catch {
    @pretyping.PretypeError(
      _,
      _,
      UnsatisfiableConstraints(Some((ev1, k)), comp),
    ) =>
      "unsatisfiable ?X" +
      ev1.to_string() +
      (if k is ImplicitArg(_, _, true) { " (forced)" } else { "" }) +
      " in " +
      comp.to_array().map(x => "?X" + x.to_string()).join(" ")
    e => "other: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  assert_eq(r, "unsatisfiable ?X\{ev} (forced) in ?X\{ev}")
  // the same constraint as a non-forced implicit argument is left
  // unresolved
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, e) = @engine.new_evar(
    src=(None, ImplicitArg(tt_ref("ctac_t_inhab"), (2, "H"), false)),
    typeclass_candidate=true,
    env,
    sigma,
    ctac_t_goal(tt_c("bool")),
  )
  let sigma = @pretyping.resolve_typeclasses(env, sigma)
  inspect(@engine.is_ground_term(sigma, e), content="false")
}

///|
test "class_tactics: small tactics" {
  let _ = ctac_t_setup()
  // not_evar / is_ground
  let pr = tt_start(ctac_t_goal(tt_nat()))
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.not_evar(tt_num(1))))),
    content="no error",
  )
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.is_ground(tt_num(1))))),
    content="no error",
  )
  // autoapply
  let pr = tt_start(ctac_t_goal(tt_app(tt_c("list"), [tt_nat()])))
  let pr = tt_run(
    pr,
    @tactics.autoapply(tt_c("ctac_t_Inhab_list"), @tactics.typeclasses_db),
  )
  inspect(tt_goals(pr), content=" |- (ctac_t_Inhab nat)")
  inspect(
    tt_err(() => {
      ignore(
        tt_run(pr, @tactics.autoapply(tt_c("ctac_t_Inhab_nat"), "ctac_t_nodb")),
      )
    }),
    content="Unknown hint database ctac_t_nodb.",
  )
}

///|
test "class_tactics: debug output" {
  let _ = ctac_t_setup()
  let msgs : Array[String] = []
  let feeder = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Debug, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  // Set Typeclasses Debug.
  @library.set_bool_option_value(["Typeclasses", "Debug"], true)
  let pr = tt_start(ctac_t_goal(tt_app(tt_c("list"), [tt_nat()])))
  let r = try {
    ignore(
      tt_run(
        pr,
        @tactics.typeclasses_eauto(
          depth=None,
          @list.List([@tactics.typeclasses_db]),
        ),
      ),
    )
    "ok"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  @tactics.set_typeclasses_debug(false)
  @lib.Feedback::del_feeder(feeder)
  inspect(r, content="ok")
  inspect(
    msgs.join("\n"),
    content=(
      #|1: looking for (ctac_t_Inhab (list nat)) with backtracking
      #|1.1: simple apply ctac_t_Inhab_list on
      #|  (ctac_t_Inhab (list nat)), 1 subgoal(s)
      #|1.1-1 : (ctac_t_Inhab nat)
      #|1.1-1: looking for (ctac_t_Inhab nat) with backtracking
      #|1.1-1.1: exact ctac_t_Inhab_nat on (ctac_t_Inhab nat), 0 subgoal(s)
    ),
  )
}

///|
test "class_tactics: solver registry" {
  let env = ctac_t_setup()
  let calls : Array[String] = []
  let solver : @tactics.Solver = {
    solver: (_, _, evd, _, _, best_effort, goals) => {
      calls.push(
        "custom solver on " +
        goals.length().to_string() +
        " goal(s), best_effort=" +
        best_effort.to_string(),
      )
      (false, evd)
    },
  }
  @tactics.register_solver(name="ctac_t_solver", (solver, (_, _, _) => true))
  inspect(
    tt_err(() => {
      @tactics.register_solver(
        name="ctac_t_solver",
        (solver, (_, _, _) => true),
      )
    }),
    content="Anomaly\n\"in Class_tactics.register_solver: Solver \"ctac_t_solver\" is already registered\"\nPlease report at http://rocq-prover.org/bugs/.",
  )
  @tactics.register_solver(
    name="ctac_t_solver",
    override_=true,
    (solver, (_, _, _) => true),
  )
  @tactics.activate_solver(name="ctac_t_solver")
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, e) = @engine.new_evar(
    src=(None, ImplicitArg(tt_ref("ctac_t_inhab"), (2, "H"), false)),
    typeclass_candidate=true,
    env,
    sigma,
    ctac_t_goal(tt_nat()),
  )
  let sigma1 = @pretyping.resolve_typeclasses(env, sigma)
  inspect(
    calls.join("|"),
    content="custom solver on 1 goal(s), best_effort=true",
  )
  inspect(@engine.is_ground_term(sigma1, e), content="false")
  // back to the default engine
  @tactics.deactivate_solver(name="ctac_t_solver")
  let sigma1 = @pretyping.resolve_typeclasses(env, sigma)
  inspect(ctac_t_pr(env, sigma1, e), content="ctac_t_Inhab_nat")
  inspect(calls.length(), content="1")
}
