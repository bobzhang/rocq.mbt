// Port of plugins/ltac/internals.ml (+ internals.mli): implementation of
// Ltac-specific code exported in mlg files. This is voluntarily
// undocumented upstream; please do not use in plugin code.
//
// Deviations:
// * [mytclWithHoles] is [my_tcl_with_holes], [tclOPTIMIZE_HEAP] is
//   [tcl_optimize_heap()], [discrHyp] / [injHyp] are [discr_hyp] /
//   [inj_hyp], [infoH] is [info_h], [onSomeWithHoles] is
//   [on_some_with_holes].
// * The local exception [Succeeded] of [assert_succeeds] is the private
//   suberror [TinternalsSucceeded].
// * [unshelve], [alloc_limit] and [on_some_with_holes] raise: OCaml computes
//   [Tacinterp.tactic_of_value ist t] (resp. [tac None]) when the tactic is
//   built, and its exceptions escape to the caller.
// * [Gc.compact ()] ([tclOPTIMIZE_HEAP]) does nothing (no GC control).
// * [Memprof_coq.is_real_memprof] is [false] (no memprof-limits, as in
//   src/vernac/vernac_control.mbt); the warning [CWarnings.warn_no_memprof]
//   ("no-memprof-limits", declared by src/vernac) is emitted through its
//   registered [Warning] ([CWarnings::get_warning]) with the same message.
// * The [~__LOC__] of [is_section_var]'s [Goal.enter_one] is written out.

///|
/// [exception Succeeded] (local to [assert_succeeds])
priv suberror TinternalsSucceeded

///|
/// [assert_succeeds tac]
pub fn assert_succeeds(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(
    @engine.tcl_then(
      @engine.tcl_once(tac),
      @engine.tcl_zero(TinternalsSucceeded),
    ),
    e => {
      match e {
        TinternalsSucceeded => @engine.tcl_unit(())
        e => @engine.tcl_zero(e)
      }
    },
  )
}

///|
/// [mytclWithHoles tac with_evars c]
pub fn my_tcl_with_holes(
  tac : (Bool, @tactics.DestructionArg[@proofs.WithBindings[@kernel.Constr]]?) -> @engine.Tactic[
    Unit,
  ] raise,
  with_evars : Bool,
  c : @tactics.DestructionArg[@proofs.DelayedOpenConstrWithBindings],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma_, c) = @tactics.force_destruction_arg(with_evars, env, sigma, c)
    @tactics.tcl_withholes(with_evars, tac(with_evars, Some(c)), sigma_)
  })
}

// replace, discriminate, injection, simplify_eq
// dependent rewrite

///|
/// [with_delayed_uconstr ist c tac]
pub fn with_delayed_uconstr(
  ist : InterpSign,
  c : @pretyping.ClosedGlobConstr,
  tac : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  let flags : @pretyping.InferenceFlags = {
    use_coercions: true,
    use_typeclasses: NoUseTC,
    solve_unification_constraints: true,
    fail_evar: false,
    expand_evars: true,
    program_mode: false,
    poly: @engine.PolyFlags::default(),
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
  let c = type_uconstr(flags~, ist, c)
  @tactics.tcl_delayedwithholes(false, c, tac)
}

///|
/// [replace_in_clause_maybe_by ist dir_opt c1 c2 cl tac_opt]
pub fn replace_in_clause_maybe_by(
  ist : InterpSign,
  dir_opt : Bool?,
  c1 : @pretyping.ClosedGlobConstr,
  c2 : @kernel.Constr,
  cl : @pretyping.Clause,
  tac_opt : TacValue?,
) -> @engine.Tactic[Unit] {
  with_delayed_uconstr(ist, c1, c1 => {
    let tac = match tac_opt {
      None => None
      Some(t) => Some(tactic_of_value(ist, t))
    }
    @tactics.replace_in_clause_maybe_by(dir_opt, c1, c2, cl, tac)
  })
}

///|
/// [replace_term ist dir_opt c cl]
pub fn replace_term(
  ist : InterpSign,
  dir_opt : Bool?,
  c : @pretyping.ClosedGlobConstr,
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  with_delayed_uconstr(ist, c, c => @tactics.replace_term(dir_opt, c, cl))
}

///|
/// [elimOnConstrWithHoles tac with_evars c]
fn tinternals_elim_on_constr_with_holes(
  tac : (Bool, @tactics.DestructionArg[@proofs.WithBindings[@kernel.Constr]]?) -> @engine.Tactic[
    Unit,
  ] raise,
  with_evars : Bool,
  c : @proofs.DelayedOpen[@proofs.WithBindings[@kernel.Constr]],
) -> @engine.Tactic[Unit] {
  @tactics.tcl_delayedwithholes(with_evars, c, c => {
    tac(with_evars, Some((None, ElimOnConstr(c))))
  })
}

///|
/// [discr_main c]
fn tinternals_discr_main(
  c : @proofs.DelayedOpen[@proofs.WithBindings[@kernel.Constr]],
) -> @engine.Tactic[Unit] {
  tinternals_elim_on_constr_with_holes(
    (with_evars, arg) => @tactics.discr_tac(with_evars, arg),
    false,
    c,
  )
}

///|
/// [discrHyp id]
pub fn discr_hyp(id : String) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), _sigma => {
    tinternals_discr_main((_env, sigma) => (sigma, (Var(id), NoBindings)))
  })
}

///|
/// [injection_main with_evars c]
fn tinternals_injection_main(
  with_evars : Bool,
  c : @proofs.DelayedOpen[@proofs.WithBindings[@kernel.Constr]],
) -> @engine.Tactic[Unit] {
  tinternals_elim_on_constr_with_holes(
    (with_evars, arg) => @tactics.inj_clause(None, None, with_evars, arg),
    with_evars,
    c,
  )
}

///|
/// [injHyp id]
pub fn inj_hyp(id : String) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), _sigma => {
    tinternals_injection_main(false, (_env, sigma) => {
      (sigma, (Var(id), NoBindings))
    })
  })
}

///|
/// [constr_flags ()]
fn tinternals_constr_flags() -> @pretyping.InferenceFlags {
  {
    use_coercions: true,
    use_typeclasses: UseTC,
    solve_unification_constraints: @proofs.use_unification_heuristics(),
    fail_evar: false,
    expand_evars: true,
    program_mode: false,
    poly: @engine.PolyFlags::default(),
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
}

///|
/// [refine_tac ist ~simple ~with_classes c]
pub fn refine_tac(
  ist : InterpSign,
  simple~ : Bool,
  with_classes~ : Bool,
  c : @pretyping.ClosedGlobConstr,
) -> @engine.Tactic[Unit] {
  let with_classes : @pretyping.UseTypeclasses = if with_classes {
    UseTC
  } else {
    NoUseTC
  }
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    let env = gl.env()
    let flags = { ..tinternals_constr_flags(), use_typeclasses: with_classes, }
    let expected_type : @pretyping.TypingConstraint = OfType(concl)
    let c = type_uconstr(flags~, expected_type~, ist, c)
    let update = (sigma : @engine.EvarMap) => c(env, sigma)
    let refine = @proofs.refine(typecheck=false, update)
    if simple {
      refine
    } else {
      @engine.tcl_then(
        @engine.tcl_then(refine, @tactics.reduce_after_refine()),
        @engine.shelve_unifiable(),
      )
    }
  })
}

// Term introspection

///|
/// [is_evar x]
pub fn is_evar(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Evar(_) => @engine.tcl_unit(())
      _ => @tactics.tcl_fail(@lib.str("Not an evar"))
    }
  })
}

///|
/// [has_evar x]
pub fn has_evar(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    if @engine.has_undefined_evars(sigma, c) {
      @engine.tcl_unit(())
    } else {
      @tactics.tcl_fail(@lib.str("No evars"))
    }
  })
}

///|
/// [is_var x]
pub fn is_var(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Var(_) => @engine.tcl_unit(())
      _ => @tactics.tcl_fail(@lib.str("Not a variable or hypothesis"))
    }
  })
}

///|
/// [is_section_var x]
pub fn is_section_var(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  // we can enter_one because a constr argument is focusing
  @engine.Goal::enter_one(
    loc="File \"plugins/ltac/internals.ml\", line 131, characters 28-35",
    gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      match @engine.kind(sigma, c) {
        Var(id) =>
          // check:false because we don't want to anomaly here if the user
          // sneaks in some unbound variable
          if @engine.is_section_variable_env(check=false, env, id) {
            @engine.tcl_unit(())
          } else {
            @tactics.tcl_fail(@lib.str("Not a section variable."))
          }
        _ => @tactics.tcl_fail(@lib.str("Not a variable or hypothesis."))
      }
    },
  )
}

///|
/// [is_fix x]
pub fn is_fix(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Fix(_) => @engine.tcl_unit(())
      _ => @tactics.tcl_fail(@lib.str("not a fix definition"))
    }
  })
}

///|
/// [is_cofix x]
pub fn is_cofix(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      CoFix(_) => @engine.tcl_unit(())
      _ => @tactics.tcl_fail(@lib.str("not a cofix definition"))
    }
  })
}

///|
/// [is_ind x]
pub fn is_ind(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Ind(_) => @engine.tcl_unit(())
      _ => @tactics.tcl_fail(@lib.str("not an (co)inductive datatype"))
    }
  })
}

///|
/// [is_constructor x]
pub fn is_constructor(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Construct(_) => @engine.tcl_unit(())
      _ => @tactics.tcl_fail(@lib.str("not a constructor"))
    }
  })
}

///|
/// [is_proj x]
pub fn is_proj(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Proj(_) => @engine.tcl_unit(())
      _ => @tactics.tcl_fail(@lib.str("not a primitive projection"))
    }
  })
}

///|
/// [is_const x]
pub fn is_const(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Const(_) => @engine.tcl_unit(())
      _ => @tactics.tcl_fail(@lib.str("not a constant"))
    }
  })
}

///|
/// [unshelve ist t]
pub fn unshelve(ist : InterpSign, t : TacValue) -> @engine.Tactic[Unit] raise {
  @engine.tcl_bind(@engine.with_shelf(tactic_of_value(ist, t)), r => {
    let (gls, _) = r
    let gls = gls.map(@engine.with_empty_state)
    @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), ogls => {
      @engine.PvUnsafe::tcl_setgoals(gls.concat(ogls))
    })
  })
}

///|
/// [Memprof_coq.is_real_memprof]
let tinternals_is_real_memprof : Bool = false

///|
/// [CWarnings.warn_no_memprof ?loc ()]
fn tinternals_warn_no_memprof(loc? : @lib.Loc) -> Unit raise {
  match @lib.CWarnings::get_warning("no-memprof-limits") {
    There(w) => {
      let msg : @lib.WarnMsg[Unit] = @lib.CWarnings::create_msg(w)
      msg.register_printer(_ => {
        @lib.str(
          "Allocation limit ignored: memprof-limits was not installed when Rocq was compiled.",
        )
      })
      msg.warn((), loc?)
    }
    _ => abort("Anomaly: the warning no-memprof-limits is not declared.")
  }
}

///|
/// [alloc_limit ?loc ist n t]
pub fn alloc_limit(
  loc? : @lib.Loc,
  ist : InterpSign,
  n : Int32,
  t : TacValue,
) -> @engine.Tactic[Unit] raise {
  let tac = tactic_of_value(ist, t)
  let tac = @engine.tcl_alloclimit(n.to_int64(), tac)
  if tinternals_is_real_memprof {
    tac
  } else {
    @engine.tcl_bind(
      @engine.tcl_lift(
        @engine.NonLogical::make(() => tinternals_warn_no_memprof(loc?)),
      ),
      _ => tac,
    )
  }
}

///|
/// [tclOPTIMIZE_HEAP]: tactic analogous to "OPTIMIZE HEAP".
pub fn tcl_optimize_heap() -> @engine.Tactic[Unit] {
  // [Gc.compact ()]: no GC control
  @engine.tcl_lift(@engine.NonLogical::make(() => ()))
}

///|
/// [onSomeWithHoles tac x]
pub fn[A] on_some_with_holes(
  tac : (A?) -> @engine.Tactic[Unit] raise,
  x : @proofs.DelayedOpen[A]?,
) -> @engine.Tactic[Unit] raise {
  match x {
    None => tac(None)
    Some(c) => @tactics.tcl_delayedwithholes(false, c, c => tac(Some(c)))
  }
}

///|
/// [decompose l c]
pub fn decompose(
  l : @list.List[@kernel.Constr],
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let to_ind = (c : @kernel.Constr) => {
      if @engine.is_ind(sigma, c) {
        (@engine.dest_ind(sigma, c) catch {
          _ => abort("Anomaly: decompose: destInd")
        }).0
      } else {
        @lib.CErrors::user_err(@lib.str("not an inductive type"))
      }
    }
    let inds = []
    for c in l {
      inds.push(to_ind(c))
    }
    @tactics.h_decompose(@list.List(inds), c)
  })
}

///|
/// [exact ist c]
pub fn exact(
  ist : InterpSign,
  c : @pretyping.ClosedGlobConstr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let expected_type : @pretyping.TypingConstraint = OfType(concl)
    let (sigma, c) = type_uconstr(expected_type~, ist, c)(env, sigma)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.exact_no_check(c),
    )
  })
}

// ProofGeneral specific command

///|
/// [infoH ~pstate t]: execute [t], show the names of new hypothesis names
/// created by [t] in the "as" format and then forget everything. From the
/// logical point of view [infoH tac] is therefore equivalent to idtac,
/// except that it takes the time and memory of tac and prints "as"
/// information. The resulting (unchanged) goals are printed *after* the
/// as-expression, which forces pg to some gymnastic.
/// NOTE: some tactics delete hypothesis and reuse names (induction,
/// destruct), this is not detected by this tactical.
pub fn info_h(pstate~ : @vernac.DeclareProof, t : RawTacticExpr) -> Unit raise {
  let oldhyps = @vernac.DeclareProof::get_goal_context(pstate, 1).1 catch {
      e if @lib.Loc::strip(e) is @proofs.NoSuchGoal(_) => @library.Global::env()
      e => raise e
    }
  let oldhyps = oldhyps.named_context().map(d => d.id())
  let tac = interp(t)
  let tac = @engine.tcl_bind(
    @engine.tcl_then(tac, @engine.PvUnsafe::tcl_getgoals()),
    gls => {
      @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
        let map = (gl : @engine.GoalWithState) => {
          let gl = @engine.drop_state(gl)
          let hyps = @engine.evar_filtered_context(sigma.find_undefined(gl))
          hyps.map(d => d.id())
        }
        let hyps = gls.map(map)
        let newhyps = hyps.map(hypl => {
          hypl.filter(x => !oldhyps.iter().any(y => x == y))
        })
        let s = {
          let frst = Ref(true)
          newhyps.fold(init="", (acc, lh) => {
            let sep = if frst.val {
              frst.val = false
              ""
            } else {
              " | "
            }
            acc + sep + lh.fold(init="", (acc, d) => d + " " + acc)
          })
        }
        @lib.Feedback::msg_notice(
          @lib.str("<infoH>") + @lib.hov(0, @lib.str(s)) + @lib.str("</infoH>"),
        )
        @engine.tcl_unit(())
      })
    },
  )
  ignore(@vernac.DeclareProof::by(@library.Global::env(), tac, pstate))
}
