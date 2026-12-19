// Port of tactics/class_tactics.ml (part 3: splitting of the resolution
// problem into components, the solver registry, [resolve_all_evars], the
// typeclass resolution hooks installed in Typeclasses, and the tactics
// [head_of_constr], [not_evar], [is_ground], [autoapply], [resolve_tc]).
// See the header of class_tactics.mbt for the deviations.
//
// Further deviations of this part:
// * [Intpart] ([Unionfind.Make(Evar.Set)(Evar.Map)]) is
//   [@clib.UnionFind[Int]].
// * [CString.Map] (the solver table) is a sorted map of strings; only its
//   lookups are observable.
// * The local recursive [docomp] of [resolve_all_evars] is a loop.
// * [resolve_one_typeclass] raises [@library.NotFound] where OCaml raises
//   [Not_found].

///|
/// The union-find partition of evars ([Intpart.t]).
type CtacIntpart = @clib.UnionFind[Int32]

///|
/// [deps_of_constraints cstrs evm p]: we compute dependencies via a
/// union-find algorithm. Beware of the imperative effects on the partition
/// structure, it should not be shared, but only used locally.
fn ctac_deps_of_constraints(
  cstrs : @list.List[@engine.EvarConstraint],
  evm : @engine.EvarMap,
  p : CtacIntpart,
) -> Unit {
  for cstr in cstrs {
    let (_, _, x, y) = cstr
    let evx = @engine.undefined_evars_of_term(evm, x)
    let evy = @engine.undefined_evars_of_term(evm, y)
    p.union_set(evx.union(evy))
  }
}

///|
/// [evar_dependencies pred evm p]
fn ctac_evar_dependencies(
  pred : (@engine.EvarMap, Int32, @engine.EvarInfo) -> Bool raise,
  evm : @engine.EvarMap,
  p : CtacIntpart,
) -> Unit raise {
  let cache = @engine.create_undefined_evars_cache()
  for ev, evi in evm.undefined_map() {
    if evm.is_typeclass_evar(ev) && pred(evm, ev, evi) {
      let evars = @engine.filtered_undefined_evars_of_evar_info(
        cache~,
        evm,
        evi,
      ).insert(ev)
      p.union_set(evars)
    }
  }
}

///|
/// [split_evars pred env evm]: returns groups of undefined evars according
/// to dependencies.
fn ctac_split_evars(
  pred : (@engine.EvarMap, Int32, @engine.EvarInfo) -> Bool raise,
  env : @kernel.Env,
  evm : @engine.EvarMap,
) -> @list.List[@sorted_set.SortedSet[Int32]] raise {
  let p : CtacIntpart = @clib.UnionFind::new()
  ctac_evar_dependencies(pred, evm, p)
  ctac_deps_of_constraints(evm.extract_all_conv_pbs().1, evm, p)
  let part = p.partition()
  fn is_strictly_unique(ev : Int32) -> Bool raise {
    let evi = evm.find_undefined(ev)
    let concl = @engine.evar_concl(evi)
    match @pretyping.class_of_constr(env, evm, concl) {
      None => false
      Some((_, ((cl, _), _))) => cl.cl_strict && cl.cl_unique
    }
  }

  let res = []
  for evs in part {
    let mut strictly_uniques = @sorted_set.SortedSet::empty()
    let mut rest = @sorted_set.SortedSet::empty()
    for ev in evs {
      if is_strictly_unique(ev) {
        strictly_uniques = strictly_uniques.insert(ev)
      } else {
        rest = rest.insert(ev)
      }
    }
    for ev in strictly_uniques {
      res.push(@sorted_set.SortedSet::singleton(ev))
    }
    res.push(rest)
  }
  @list.List(res)
}

///|
/// [is_inference_forced p evd ev]
fn ctac_is_inference_forced(
  p : (Int32) -> Bool raise,
  evd : @engine.EvarMap,
  ev : Int32,
) -> Bool raise {
  if evd.get_typeclass_evars().contains(ev) && p(ev) {
    let evi = match evd.find_undefined_opt(ev) {
      Some(evi) => evi
      None => abort("Assert_failure: Class_tactics.is_inference_forced")
    }
    let (_, k) = @engine.evar_source(evi)
    match k {
      ImplicitArg(_, _, b) => b
      QuestionMark(_) => false
      _ => true
    }
  } else {
    true
  }
}

///|
/// [is_mandatory p comp evd]
fn ctac_is_mandatory(
  p : (Int32) -> Bool raise,
  comp : @sorted_set.SortedSet[Int32],
  evd : @engine.EvarMap,
) -> Bool raise {
  for ev in comp {
    if ctac_is_inference_forced(p, evd, ev) {
      return true
    }
  }
  false
}

///|
/// [select_and_update_evars p oevd in_comp evd ev]: check if an evar is
/// concerned by the current resolution attempt, (and in particular is in
/// the current component). Invariant : this should only be applied to
/// undefined evars.
fn ctac_select_and_update_evars(
  p : (@engine.EvarMap, Int32, @engine.EvarInfo) -> Bool raise,
  oevd : @engine.EvarMap,
  in_comp : (Int32) -> Bool,
  evd : @engine.EvarMap,
  ev : Int32,
) -> Bool raise {
  if oevd.is_typeclass_evar(ev) {
    in_comp(ev) &&
    (match evd.find_undefined_opt(ev) {
      Some(evi) => p(evd, ev, evi)
      None => false
    })
  } else {
    false
  }
}

///|
/// [has_undefined p oevd evd]: do we still have unresolved evars that
/// should be resolved?
fn ctac_has_undefined(
  p : (@engine.EvarMap, Int32) -> Bool raise,
  oevd : @engine.EvarMap,
  evd : @engine.EvarMap,
) -> Bool raise {
  for ev, _ in evd.undefined_map() {
    if p(oevd, ev) {
      return true
    }
  }
  false
}

///|
/// [find_undefined p oevd evd]
fn ctac_find_undefined(
  p : (@engine.EvarMap, Int32) -> Bool raise,
  oevd : @engine.EvarMap,
  evd : @engine.EvarMap,
) -> @sorted_set.SortedSet[Int32] raise {
  let mut s = @sorted_set.SortedSet::empty()
  for ev, _ in evd.undefined_map() {
    if p(oevd, ev) {
      s = s.insert(ev)
    }
  }
  s
}

///|
/// [exception Unresolved of evar_map]
priv suberror CtacUnresolved {
  CtacUnresolved(@engine.EvarMap)
}

///|
/// [condition]
pub type Condition = (
  @kernel.Env,
  @engine.EvarMap,
  @sorted_set.SortedSet[Int32],
) -> Bool raise

///|
/// [tc_solver]: a solver and a condition telling when the solver should be
/// executed instead of Rocq's one.
pub type TcSolver = (Solver, Condition)

///|
/// [class_solvers]
let ctac_class_solvers : Ref[@sorted_map.SortedMap[String, TcSolver]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [register_solver ~name ?override h]
pub fn register_solver(
  name~ : String,
  override_~ : Bool = false,
  h : TcSolver,
) -> Unit raise {
  if !override_ && ctac_class_solvers.val.contains(name) {
    @lib.CErrors::anomaly(
      label="Class_tactics.register_solver",
      @lib.str("Solver \"" + name + "\" is already registered"),
    )
  }
  ctac_class_solvers.val = ctac_class_solvers.val.insert(name, h)
}

///|
/// [active_solvers]
let ctac_active_solvers : Ref[@list.List[String]] = @library.Summary::ref_(
  name="typeclass_solvers",
  @list.List([]),
)

///|
/// [deactivate_solver ~name]
pub fn deactivate_solver(name~ : String) -> Unit {
  ctac_active_solvers.val = ctac_active_solvers.val.filter(s => s != name)
}

///|
/// [activate_solver ~name]
pub fn activate_solver(name~ : String) -> Unit {
  guard ctac_class_solvers.val.contains(name) else {
    abort("Assert_failure: Class_tactics.activate_solver")
  }
  deactivate_solver(name~)
  ctac_active_solvers.val = ctac_active_solvers.val.prepend(name)
}

///|
/// [find_solver env evd s]
fn ctac_find_solver(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  s : @sorted_set.SortedSet[Int32],
) -> Solver raise {
  for hd in ctac_active_solvers.val {
    match ctac_class_solvers.val.get(hd) {
      None => ()
      Some((solver, cond)) => {
        let ok = cond(env, evd, s) catch {
          e if @lib.Loc::strip(e) is @library.NotFound => false
          e => raise e
        }
        if ok {
          return solver
        }
      }
    }
  }
  ctac_typeclasses_resolve
}

///|
/// [resolve_all_evars depth unique env p oevd fail]: if [do_split] is
/// [true], we try to separate the problem in several components and then
/// solve them separately.
fn ctac_resolve_all_evars(
  depth : Int32?,
  unique : Bool,
  env : @kernel.Env,
  p : (@engine.EvarMap, Int32, @engine.EvarInfo) -> Bool raise,
  oevd : @engine.EvarMap,
  fail : Bool,
) -> @engine.EvarMap raise {
  ctac_ppdebug(0, () => {
    @lib.str("Calling typeclass resolution with flags: ") +
    @lib.str("depth = ") +
    (match depth {
      None => @lib.str("∞")
      Some(d) => @lib.int(d)
    }) +
    @lib.str(",") +
    @lib.str("unique = ") +
    @lib.bool(unique) +
    @lib.str(",") +
    @lib.str("fail = ") +
    @lib.bool(fail)
  })
  ctac_ppdebug(2, () => {
    @lib.str("Initial evar map: ") +
    @engine.pr_evar_map(
      with_univs=@pretyping.print_universes.val,
      None,
      env,
      oevd,
    )
  })
  let split = ctac_split_evars(p, env, oevd)
  let mut evd = oevd
  for comp in split {
    let in_comp = (ev : Int32) => comp.contains(ev)
    let p = (evd : @engine.EvarMap, ev : Int32) => {
      ctac_select_and_update_evars(p, oevd, in_comp, evd, ev)
    }
    let cur = evd
    fn attempt() -> @engine.EvarMap raise {
      try {
        // evars_to_goals p evd gives none when there's no evar having p
        match ctac_evars_to_goals(p, cur) {
          Some((goals, nongoals)) => {
            let solver = ctac_find_solver(env, cur, comp)
            let (evd1, sorted_goals) = ctac_preprocess_goals(cur, goals)
            let (finished, evd1) = (solver.solver)(
              None,
              env,
              evd1,
              depth,
              unique,
              true,
              sorted_goals,
            )
            let evd1 = ctac_post_process_goals(
              goals~,
              nongoals~,
              sigma=evd1,
              finished~,
            )
            if ctac_has_undefined(p, oevd, evd1) {
              if finished {
                ctac_ppdebug(1, () => {
                  @lib.str(
                    "Proof is finished but there remain undefined evars: ",
                  ) +
                  ctac_prlist_with_sep(
                    @lib.spc,
                    ev => ctac_pr_ev(evd1, ev),
                    @list.List(ctac_find_undefined(p, oevd, evd1).to_array()),
                  )
                })
              }
              raise CtacUnresolved(evd1)
            } else {
              evd1
            }
          }
          None => cur // No typeclass evars left in this component
        }
      } catch {
        // Typeclass resolution failed
        e if @lib.Loc::strip(e) is @library.NotFound =>
          raise CtacUnresolved(cur)
        e => raise e
      }
    }

    evd = attempt() catch {
      CtacUnresolved(evd1) =>
        if fail && ctac_is_mandatory(ev => p(evd1, ev), comp, evd1) {
          // Unable to satisfy the constraints.
          @pretyping.error_unresolvable(env, evd1, comp)
        } else {
          // Best effort: use the best found solution on this component
          evd1
        }
      e => raise e
    }
  }
  ctac_ppdebug(2, () => {
    @lib.str("Final evar map: ") +
    @engine.pr_evar_map(
      with_univs=@pretyping.print_universes.val,
      None,
      env,
      evd,
    )
  })
  evd
}

///|
/// [initial_select_evars env filter]
fn ctac_initial_select_evars(
  env : @kernel.Env,
  filter : @pretyping.EvarFilter,
) -> (@engine.EvarMap, Int32, @engine.EvarInfo) -> Bool raise {
  (evd, ev, evi) => {
    let k = @engine.evar_source(evi).1
    filter(ev, () => k) &&
    // Typeclass evars can contain evars whose conclusion is not yet
    // determined to be a class or not.
    @pretyping.is_class_evar(env, evd, evi)
  }
}

///|
/// [classes_transparent_state db ()]
fn ctac_classes_transparent_state(
  db : HintDb?,
) -> @kernel.TransparentState raise {
  let db = match db {
    None => searchtable_map(typeclasses_db)
    Some(db) => db
  }
  // [Hint_db.transparent_state] cannot raise [Not_found]
  db.transparent_state()
}

///|
/// [resolve_typeclass_evars depth unique env evd filter fail]
fn ctac_resolve_typeclass_evars(
  depth : Int32?,
  unique : Bool,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  filter : @pretyping.EvarFilter,
  fail : Bool,
) -> @engine.EvarMap raise {
  let evd = @pretyping.solve_unif_constraints_with_heuristics(
    flags=@pretyping.default_flags_of(ctac_classes_transparent_state(None)),
    env,
    evd,
  ) catch {
    e => if @lib.CErrors::noncritical(e) { evd } else { raise e }
  }
  ctac_resolve_all_evars(
    depth,
    unique,
    env,
    ctac_initial_select_evars(env, filter),
    evd,
    fail,
  )
}

///|
/// [solve_inst env evd filter unique fail]
fn ctac_solve_inst(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  filter : @pretyping.EvarFilter,
  unique : Bool,
  fail : Bool,
) -> @engine.EvarMap raise {
  ctac_resolve_typeclass_evars(
    ctac_get_typeclasses_depth(),
    unique,
    env,
    evd,
    filter,
    fail,
  )
}

///|
/// [resolve_one_typeclass ?db env sigma concl]: tries to find a solution
/// for the given type. Raises [@library.NotFound] if it fails.
pub fn resolve_one_typeclass(
  db? : HintDb,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let db = match db {
    None => searchtable_map(typeclasses_db)
    Some(db) => db
  }
  let st = db.transparent_state()
  let modes = db.modes()
  let depth = ctac_get_typeclasses_depth()
  let tac = tcl_complete(
    TcSearch::eauto_tac(
      (modes, st),
      only_classes=true,
      best_effort=false,
      depth~,
      @list.List::singleton(db),
      dep=true,
    ),
  )
  let (entry, pv) = @engine.proofview_init(
    sigma,
    @list.List::singleton((env, concl)),
  )
  let pv = {
    let name = "legacy_pe"
    let (_, final_, _, _, _) = @engine.apply(
      name~,
      poly=@engine.PolyFlags::default(),
      @library.Global::env(),
      tac,
      pv,
    ) catch {
      e =>
        match @lib.Loc::strip(e) {
          @engine.TacticFailure(e1) if @lib.Loc::strip(e1) is FailError(_, _) =>
            raise @library.NotFound
          _ => raise e
        }
    }
    final_
  }
  let evd = @engine.proofview_return(pv)
  let term = match @engine.partial_proof(entry, pv) {
    More(t, tail=Empty) => t
    _ => abort("Assert_failure: Class_tactics.resolve_one_typeclass")
  }
  (evd, term)
}

///|
fn init_class_tactics_part3() -> Unit {
  @pretyping.set_solve_all_instances((env, evd, filter, unique, fail) => {
    ctac_solve_inst(env, evd, filter, unique, fail)
  })
  @pretyping.set_solve_one_instance((env, sigma, concl) => {
    resolve_one_typeclass(env, sigma, concl)
  })
}

///|
/// [head_of_constr sigma t]: take the head of the arity of a constr. Used
/// in the partial application tactic.
fn ctac_head_of_constr(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  let t = @engine.strip_outer_cast(sigma, t)
  match @engine.kind(sigma, t) {
    Prod(_, _, c2) => ctac_head_of_constr(sigma, c2)
    LetIn(_, _, _, c2) => ctac_head_of_constr(sigma, c2)
    App(f, _) => ctac_head_of_constr(sigma, f)
    _ => t
  }
}

///|
/// [head_of_constr h c]
pub fn head_of_constr(h : String, c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    let c = ctac_head_of_constr(sigma, c)
    letin_tac(None, Name(h), c, None, @pretyping.all_hyps())
  })
}

///|
/// [not_evar c]
pub fn not_evar(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Evar(_, _) => tcl_fail(@lib.str("Evar"))
      _ => @engine.tcl_unit(())
    }
  })
}

///|
/// [is_ground c]
pub fn is_ground(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    if @engine.is_ground_term(sigma, c) {
      tcl_idtac()
    } else {
      tcl_fail(@lib.str("Not ground"))
    }
  })
}

///|
/// [autoapply c i]
pub fn autoapply(c : @kernel.Constr, i : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hintdb = searchtable_map(i) catch {
      @library.NotFound =>
        @lib.CErrors::user_err(@lib.str("Unknown hint database " + i + "."))
    }
    let flags = ctac_auto_unif_flags(hintdb.transparent_state())
    let env = gl.env()
    let sigma = gl.sigma()
    let cty = @pretyping.get_type_of(env, sigma, c)
    let ce = @proofs.mk_clenv_from(env, sigma, (c, cty))
    @engine.tcl_bind(
      @engine.tcl_then(
        @proofs.res_pf(with_evars=true, with_classes=false, flags~, ce),
        @engine.tcl_evarmap(),
      ),
      sigma => {
        let sigma = @pretyping.make_unresolvables(
          ev => {
            // [Lazy.from_val]: the source is computed eagerly
            let k = match sigma.find_undefined_opt(ev) {
              Some(evi) => @engine.evar_source(evi).1
              None => abort("Not_found: Class_tactics.autoapply")
            }
            @pretyping.all_goals(ev, () => k)
          },
          sigma,
        )
        @engine.PvUnsafe::tcl_evars(sigma)
      },
    )
  })
}

///|
/// [resolve_tc c]
pub fn resolve_tc(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), env => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let depth = ctac_get_typeclasses_depth()
      let unique = @pretyping.get_typeclasses_unique_solutions()
      let evars = @engine.undefined_evars_of_term(sigma, c)
      let filter = (ev : Int32, _ : () -> @engine.EvarKind) => {
        evars.contains(ev)
      }
      let fail = true
      let sigma = ctac_resolve_all_evars(
        depth,
        unique,
        env,
        ctac_initial_select_evars(env, filter),
        sigma,
        fail,
      )
      @engine.PvUnsafe::tcl_evars(sigma)
    })
  })
}
