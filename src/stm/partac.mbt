// Port of stm/partac.ml: the [par:] goal selector, solving each goal in a
// worker.
//
// Deviation: there are no worker processes (see stm.mbt), so the task of
// each goal ([TacTask.perform]) runs in the current process, on the state
// frozen when [par:] is called, which is restored after each task (a
// worker runs on a copy of that state and its side effects are lost). The
// responses ([RespBuiltSubProof], [RespNoProgress], [RespError]) and their
// handling ([get_results], [assign_tac]) are upstream's; a task cannot be
// killed, so [RespKilled] and the missing results do not occur. A task runs
// under the name of a worker, for the names of its universes. The
// [AsyncTaskQueue.RemoteException] raised for a failed goal (printed as
// the worker's message followed by "(for goal N)") is [RemoteException].

///|
/// [AsyncTaskQueue.RemoteException]: the error of a worker, as its printed
/// message.
pub(all) suberror RemoteException {
  RemoteException(@lib.Pp)
}

///|
/// [TacTask.response]
priv enum PartacResponse {
  RespBuiltSubProof((@kernel.Constr, @engine.UState))
  RespError(Bool, @lib.Pp)
  RespNoProgress
}

///|
/// [TacTask.command_focus]
let partac_command_focus : @proofs.FocusKind[Unit] = @proofs.new_focus_kind(
  "partac_focus",
)

///|
/// [TacTask.perform] on the goal [r_goal] (number [r_goalno]) of [pstate].
fn partac_perform(
  pstate : @vernac.DeclareProof,
  tactic : @vernac.Interpretable,
  r_goal : Int32,
  r_goalno : Int32,
) -> PartacResponse {
  let focus_cond = @proofs.no_cond(partac_command_focus)
  let resp = try {
    let pstate = pstate.map(f=p => {
      @proofs.Proof::focus(focus_cond, (), r_goalno, p)
    })
    let pstate = @vernac.solve(
      pstate~,
      SelectAll,
      info=None,
      tactic,
      with_end_tac=@lib.CAst::make(false),
    )
    let sigma = pstate.fold(f=p => p.data().sigma)
    let evi = sigma.find(r_goal)
    match @engine.evar_body(evi) {
      EvarEmpty => RespNoProgress
      EvarDefined(t) => {
        let t = @engine.nf_evar(sigma, t)
        let evars = @engine.undefined_evars_of_term(sigma, t)
        if evars.is_empty() {
          RespBuiltSubProof((t, sigma.ustate()))
        } else {
          let env = @library.Global::env()
          let mut pr = @lib.mt()
          for e in evars {
            pr = pr + @engine.pr_existential_key(env, sigma, e)
          }
          @lib.user_err(
            @lib.str(
              "The par: selector requires a tactic that makes no progress or fully",
            ) +
            @lib.str(
              " solves the goal and leaves no unresolved existential variables. The following",
            ) +
            @lib.str(" existentials remain unsolved: ") +
            pr,
          )
        }
      }
    }
  } catch {
    e => {
      let noncrit = @lib.CErrors::noncritical(e)
      RespError(
        noncrit,
        @lib.CErrors::print(e) +
        @lib.spc() +
        @lib.str("(for goal ") +
        @lib.int(r_goalno) +
        @lib.str(")"),
      )
    }
  }
  resp
}

///|
/// [assign_tac ~abstract res]
fn partac_assign_tac(
  abstract_ : Bool,
  res : Array[(Int32, (@kernel.Constr, @engine.UState))],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let gid = g.goal()
    let mut found = None
    for r in res {
      if r.0 == gid {
        found = Some(r.1)
        break
      }
    }
    match found {
      None => @engine.tcl_unit(()) // No progress
      Some((pt, uc)) => {
        let push_state = (ctx : @engine.UState) => {
          @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
            @engine.PvUnsafe::tcl_evars(sigma.merge_ustate(ctx))
          })
        }
        let t = @engine.tcl_then(push_state(uc), @tactics.exact_no_check(pt))
        if abstract_ {
          @tactics.tcl_abstract(None, t)
        } else {
          t
        }
      }
    }
  })
}

///|
/// [get_results res]: the built subproofs, or the error of a failed goal.
fn partac_get_results(
  res : Array[(Int32, PartacResponse)],
) -> Array[(Int32, (@kernel.Constr, @engine.UState))] raise {
  let out = []
  for r in res {
    match r.1 {
      RespBuiltSubProof(v) => out.push((r.0, v))
      RespNoProgress => ()
      RespError(noncrt, msg) =>
        if noncrt {
          raise RemoteException(msg)
        } else {
          @lib.anomaly(msg)
        }
    }
  }
  out
}

///|
/// [AsyncTaskQueue.uid]: the number of workers spawned
let partac_uid : Ref[Int32] = Ref(0)

///|
/// Run the task of a goal as a worker: as all the tasks start from the same
/// state, the universes they generate would otherwise have the same names,
/// and be identified when the results are merged. Upstream has two workers
/// for all the goals; here each goal has its own one, with upstream's name
/// for the first two goals.
/// A worker does not write the names of the tactic in the .glob file.
fn[A] partac_as_worker(goalno : Int32, f : () -> A) -> A {
  let id = @lib.async_proofs_worker_id.val
  @lib.async_proofs_worker_id.val = "tactic:" +
    ((goalno - 1) % 2).to_string() +
    ":" +
    (partac_uid.val + goalno - 1).to_string()
  @engine.supply_new_worker()
  @interp.pause()
  let res = f()
  @interp.pop_output()
  @lib.async_proofs_worker_id.val = id
  res
}

///|
/// [Partac.enable_par ~spawn_args ~nworkers] (see the header: the tasks run
/// in the current process).
pub fn enable_par() -> Unit {
  @vernac.set_par_implementation((pstate, _info, t_ast, abstract_) => {
    let t_state = @vernac.freeze_full_state()
    pstate.map(f=p => {
      let goals = p.data().goals
      let results = []
      let mut i = 1
      for g in goals {
        let r = partac_as_worker(i, () => partac_perform(pstate, t_ast, g, i))
        @vernac.unfreeze_full_state(t_state)
        results.push((g, r))
        i += 1
      }
      partac_uid.val += if i <= 3 { 2 } else { i - 1 }
      let results = partac_get_results(results)
      let (p, _, _) = @proofs.Proof::run_tactic(
        @library.Global::env(),
        partac_assign_tac(abstract_, results),
        p,
      )
      p
    })
  })
}

///|
fn init_partac() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      RemoteException(pp) => Some(pp)
      _ => None
    }
  })
}
