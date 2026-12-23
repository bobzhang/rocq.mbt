// Port of stm/stm.ml, part 3: the scheduler ([ProofTask], [Slaves],
// [Query], [Reach]).
//
// Deviations:
// - No worker processes (asyncTaskQueue.ml, workerPool.ml, spawned.ml are
//   not ported): the task queue of [Slaves] is the one upstream creates
//   with 0 workers, a list of pending tasks. So [Slaves.build_proof]
//   builds the proof lazily in master (a [Future] computation) as upstream
//   when [n_workers = 0], but under the name of a worker and restoring the
//   state of the master ([proof_as_worker]), except for a
//   [VosDoc] where, as upstream, it creates a delegated future and
//   enqueues the task, which [snapshot_vos] dumps (no worker ever picks
//   it: forcing the delegated future aborts, see src/vernac/future.mbt).
//   The [n] of [-async-proofs-j n] makes no difference. [Slaves.wait_all_done] returns at once and
//   [Slaves.cancel_worker] does nothing (no workers), as with 0 workers
//   upstream. The worker side of [ProofTask] ([perform], [use_response],
//   the requests, the marshalling fallbacks) and [QueryTask] are not
//   ported; [Query.init] does nothing.
// - [ProofTask.task_build_proof] is [ProofTaskBuild]; [Stateid.request]
//   (the snapshot of a task) is [StmRequest].
// - The local functions of [Reach.known_state] ([reach], [aux] of the Qed
//   case, [pure_cherry_pick_non_pstate], [error_absorbing_tactic], ...) are
//   top-level functions taking the context [ReachCtx] (the [doc] and the
//   default [cache] of [known_state]).
// - [Util.pi1] / [Option.get] / [assert false] / [get_vtkeep VtDrop]
//   abort where upstream raises an assertion failure.
// - Times are [@env.now()] milliseconds; [Aux_file.record_in_aux_at] does
//   nothing (no aux file is recorded, see stm_state.mbt).
// - [Environ.named_context (Global.env ())] is
//   [@library.Global::env().named_context()].

// ---------------------------------------------------------------------------
// ProofTask (master side)

///|
/// [ProofTask.task_build_proof]
priv struct ProofTaskBuild {
  t_exn_info : @vernac.StateidExnInfo
  t_start : @lib.Stateid
  t_stop : @lib.Stateid
  t_drop : Bool
  t_states : @list.List[@lib.Stateid]
  t_assign : (@vernac.FutureAssignment[@vernac.ClosedProofOutput?]) -> Unit
  t_loc : @lib.Loc?
  t_uuid : @vernac.FutureUUID
  t_name : String
}

///|
/// [('a, 'b) Stateid.request]: a delegated proof, as dumped by
/// [snapshot_vos].
priv struct StmRequest {
  exn_info : @vernac.StateidExnInfo
  stop : @lib.Stateid
  document : StmVcs
  loc : @lib.Loc?
  uuid : @vernac.FutureUUID
  name : String
}

///|
priv enum ProofTask {}

///|
/// [ProofTask.build_proof_here_fun ~doc ?loc ~drop_pt ~id eop]
fn ProofTask::build_proof_here_fun(
  doc~ : Doc,
  loc~ : @lib.Loc?,
  drop_pt~ : Bool,
  id~ : @lib.Stateid,
  eop : @lib.Stateid,
) -> @vernac.ClosedProofOutput? raise {
  ignore(loc)
  let _wall_clock1 = stm_now()
  Reach::known_state(doc~, cache=VCS::is_interactive(), eop)
  let _wall_clock2 = stm_now()
  // Aux_file.record_in_aux_at ?loc "proof_build_time" ...: no aux file
  let p = if drop_pt {
    None
  } else {
    Some(@vernac.VernacstateDeclare::return_proof())
  }
  if drop_pt {
    @lib.Feedback::feedback(Complete, id~)
  }
  p
}

///|
/// [ProofTask.build_proof_here ~doc ?loc ~drop_pt exn_info eop]
fn ProofTask::build_proof_here(
  doc~ : Doc,
  loc~ : @lib.Loc?,
  drop_pt~ : Bool,
  exn_info : @vernac.StateidExnInfo,
  eop : @lib.Stateid,
) -> FutureProof {
  @vernac.Future::create(fix_exn=Some(exn_info), () => {
    ProofTask::build_proof_here_fun(doc~, loc~, drop_pt~, id=exn_info.id, eop)
  })
}

// ---------------------------------------------------------------------------
// Slaves: local lazy evaluation (no worker processes)

///|
/// The task queue of [Slaves] (created with 0 workers): the pending tasks
/// with their cancel switches.
let slaves_queue : Ref[Array[(ProofTaskBuild, Ref[Bool])]?] = Ref(None)

///|
priv enum Slaves {}

///|
/// [Slaves.init ~spawn_args priority]
fn Slaves::init() -> Unit {
  // TaskQueue.create (n_workers if master, 0 otherwise): no workers
  slaves_queue.val = Some([])
}

///|
fn Slaves::queue() -> Array[(ProofTaskBuild, Ref[Bool])] {
  match slaves_queue.val {
    Some(q) => q
    None => abort("Stm.Slaves: the task queue is not initialized")
  }
}

///|
/// The number of proofs built by [proof_as_worker].
let proof_worker_uid : Ref[Int32] = Ref(0)

///|
/// Build a delegated proof as a worker process does: the state of the master
/// is restored afterwards, so that the kernel checks the proof in the
/// environment that has the opaque constant (with 0 workers, upstream leaves
/// the state of the proof: "Missing opaque with identifier 0" when it uses
/// [abstract]); the universes that the proof generates have the name of a
/// worker; the feedback goes on with the command that needs the proof; and
/// nothing is written in the .glob file.
fn proof_as_worker(
  f : () -> @vernac.ClosedProofOutput? raise,
) -> @vernac.ClosedProofOutput? raise {
  let id = @lib.async_proofs_worker_id.val
  @lib.async_proofs_worker_id.val = "proofworker:0:" +
    proof_worker_uid.val.to_string()
  proof_worker_uid.val += 1
  @engine.supply_new_worker()
  @interp.pause()
  let restore = () => {
    @interp.pop_output()
    @lib.async_proofs_worker_id.val = id
  }
  let res = @lib.Feedback::protect_id(() => State::purify(_ => f(), ())) catch {
    e => {
      restore()
      raise e
    }
  }
  restore()
  res
}

///|
/// [Slaves.build_proof ~doc ?loc ~drop_pt ~exn_info ~block_start
/// ~block_stop ~name ()]
fn Slaves::build_proof(
  doc~ : Doc,
  loc~ : @lib.Loc?,
  drop_pt~ : Bool,
  exn_info~ : @vernac.StateidExnInfo,
  block_start~ : @lib.Stateid,
  block_stop~ : @lib.Stateid,
  name~ : String,
) -> (FutureProof, Ref[Bool]) raise {
  let cancel_switch = Ref(false)
  let queue = Slaves::queue()
  let n_workers = 0
  if n_workers == 0 && !VCS::is_vos_doc() {
    (
      @vernac.Future::create(fix_exn=Some(exn_info), () => {
        proof_as_worker(() => {
          ProofTask::build_proof_here_fun(
            doc~,
            loc~,
            drop_pt~,
            id=exn_info.id,
            block_stop,
          )
        })
      }),
      cancel_switch,
    )
  } else {
    let (f, t_assign) = @vernac.Future::create_delegate(name~, Some(exn_info))
    let t_uuid = f.uuid()
    if n_workers > 0 {
      @lib.Feedback::feedback(InProgress(1))
    }
    let task = {
      t_exn_info: exn_info,
      t_start: block_start,
      t_stop: block_stop,
      t_assign,
      t_drop: drop_pt,
      t_loc: loc,
      t_uuid,
      t_name: name,
      t_states: VCS::nodes_in_slice(block_start~, block_stop~),
    }
    // [AsyncTaskQueue.enqueue_task]: its [stm_prerr_endline] is guarded by
    // the [misc] debug flag (asyncTaskQueue.ml), i.e. [stm_prerr_debug]
    stm_prerr_debug(() => "Enqueue task proof: " + name)
    queue.push((task, cancel_switch))
    (f, cancel_switch)
  }
}

///|
/// [Slaves.wait_all_done ()]: no workers, the queue is not processed.
fn Slaves::wait_all_done() -> Unit {
  ignore(Slaves::queue())
}

///|
/// [Slaves.dump_snapshot ()]
fn Slaves::dump_snapshot() -> @list.List[(StmRequest, Bool)] raise {
  let tasks = Slaves::queue()
  let reqs = @list.List(tasks).filter_map(t => {
    let t = t.0
    let document = VCS::slice(block_start=t.t_start, block_stop=t.t_stop) catch {
      VcsExpired => return None
      e => raise e
    }
    Some(
      (
        {
          exn_info: t.t_exn_info,
          stop: t.t_stop,
          document,
          loc: t.t_loc,
          uuid: t.t_uuid,
          name: t.t_name,
        },
        t.t_drop,
      ),
    )
  })
  stm_prerr_endline(() => "dumping \{reqs.length()} tasks\n")
  reqs
}

///|
/// [Slaves.reset_task_queue ()]
fn Slaves::reset_task_queue() -> Unit {
  Slaves::queue().clear()
}

// ---------------------------------------------------------------------------
// Reach: runs all transactions needed to reach a state

///|
priv enum Reach {}

///|
/// [async_policy ()]
fn reach_async_policy() -> Bool raise {
  if @vernac.is_universe_polymorphism() {
    // FIXME this makes no sense, it is the default value of the attribute
    false
  } else if VCS::is_interactive() {
    async_proofs_is_master(cur_opt()) || cur_opt().async_proofs_mode == APonLazy
  } else {
    VCS::is_vos_doc() || cur_opt().async_proofs_mode != APoff
  }
}

///|
/// [delegate name]
fn reach_delegate(name : String) -> Bool raise {
  get_hint_bp_time(name) >= cur_opt().async_proofs_delegation_threshold ||
  VCS::is_vos_doc()
}

///|
/// [reason]
priv enum Reason {
  Aborted
  RAlias
  AlreadyEvaluated
  DoesntGuaranteeOpacity
  Immediate
  MutualProofs
  NestedProof
  NoPU_NoHint_NoES
  Policy
  Print
  Transparent
  Unknown
}

///|
/// [sync_kind]
priv enum SyncKind {
  Sync(String, Reason)
  ASync(@lib.Stateid, @list.List[@lib.Stateid], String, Bool)
  MaybeASync(@lib.Stateid, @list.List[@lib.Stateid], String, Bool)
}

///|
fn reach_is_defined_expr(e : @vernac.VernacExpr) -> Bool {
  e is VernacSynPure(VernacEndProof(Proved(Transparent, _)))
}

///|
fn reach_too_complex_to_delegate(e : @vernac.VernacExpr) -> Bool {
  match e {
    VernacSynterp(
      VernacDeclareModule(_)
      | VernacDefineModule(_)
      | VernacDeclareModuleType(_)
      | VernacInclude(_)
      | VernacRequire(_)
      | VernacImport(_),
    ) => true
    ast => may_pierce_opaque(ast)
  }
}

///|
/// The context of [collect]: [has_default_proof_using], [hd], [loc].
priv struct CollectCtx {
  has_default_proof_using : Bool
  hd : Branch
  loc : @lib.Loc?
}

///|
fn collect_proof_using_ast(
  c : CollectCtx,
  last : (@lib.Stateid, Aast)?,
) -> Aast? {
  match last {
    Some((_, v)) => {
      let b = match v.expr.v.expr {
        VernacSynPure(VernacProof(_, Some(_))) => true
        VernacSynPure(VernacProof(_, None)) => c.has_default_proof_using
        _ => false
      }
      if b && !@vernac.has_query_control(v.expr) {
        Some(v)
      } else {
        None
      }
    }
    _ => None
  }
}

///|
fn collect_has_proof_no_using(
  c : CollectCtx,
  last : (@lib.Stateid, Aast)?,
) -> Bool {
  match last {
    Some((_, v)) => {
      let b = match v.expr.v.expr {
        VernacSynPure(VernacProof(_, None)) => !c.has_default_proof_using
        _ => false
      }
      b && !@vernac.has_query_control(v.expr)
    }
    _ => false
  }
}

///|
fn collect_parent(last : (@lib.Stateid, Aast)?) -> @lib.Stateid {
  match last {
    Some((p, _)) => p
    None => abort("Stm.collect_proof: no parent")
  }
}

///|
fn collect_name(ids : @list.List[String]) -> String {
  match ids {
    Empty => ""
    More(id, ..) => id
  }
}

///|
/// [collect last accn id] of [collect_proof].
fn collect_rec(
  c : CollectCtx,
  last : (@lib.Stateid, Aast)?,
  accn : @list.List[@lib.Stateid],
  id : @lib.Stateid,
) -> SyncKind raise {
  let no_name = ""
  let view = VCS::visit(id)
  match view.step {
    SSideff(ReplayCommand(x), _) | SCmd({ cast: x, .. }) if reach_too_complex_to_delegate(
        x.expr.v.expr,
      ) => Sync(no_name, Print)
    SCmd({ cast: x, .. }) =>
      collect_rec(c, Some((id, x)), accn.prepend(id), view.next)
    SSideff(ReplayCommand(x), _) =>
      collect_rec(c, Some((id, x)), accn.prepend(id), view.next)
    // An Alias could jump everywhere... we hope we can ignore it
    SAlias(_) => Sync(no_name, RAlias)
    SFork((_, _, _, More(_, tail=More(_, ..))), _) =>
      Sync(no_name, MutualProofs)
    SFork((_, _, DoesntGuaranteeOpacity, _), _) =>
      Sync(no_name, DoesntGuaranteeOpacity)
    SFork((_, hd1, GuaranteesOpacity, ids), _) if collect_proof_using_ast(
        c, last,
      )
      is Some(_) => {
      guard c.hd.equal(hd1) || c.hd.equal(vcs_edit_branch) else {
        abort("Stm.collect_proof: unexpected branch")
      }
      let name = collect_name(ids)
      ASync(collect_parent(last), accn, name, reach_delegate(name))
    }
    SFork((_, hd1, GuaranteesOpacity, ids), _) if collect_has_proof_no_using(
        c, last,
      ) &&
      !State::is_cached_and_valid(collect_parent(last)) &&
      VCS::is_vos_doc() => {
      guard c.hd.equal(hd1) || c.hd.equal(vcs_edit_branch) else {
        abort("Stm.collect_proof: unexpected branch")
      }
      try {
        // OCaml evaluates the pair right to left
        let hint = get_hint_ctx(c.loc)
        let name = collect_name(ids)
        let (t, v) = match last {
          Some((_, v)) =>
            match v.expr.v.expr {
              VernacSynPure(VernacProof(t, None)) =>
                (if c.has_default_proof_using { None } else { t }, v)
              _ => abort("Stm.collect_proof: not a Proof command")
            }
          None => abort("Stm.collect_proof: no Proof command")
        }
        v.expr = v.expr.map(_ => {
          control: @list.List([]),
          attrs: @list.List([]),
          expr: VernacSynPure(VernacProof(t, Some(hint))),
        })
        ASync(collect_parent(last), accn, name, reach_delegate(name))
      } catch {
        @clib.NotFound => {
          let name = collect_name(ids)
          MaybeASync(collect_parent(last), accn, name, reach_delegate(name))
        }
        e => raise e
      }
    }
    SFork((_, hd1, GuaranteesOpacity, ids), _) => {
      guard c.hd.equal(hd1) || c.hd.equal(vcs_edit_branch) else {
        abort("Stm.collect_proof: unexpected branch")
      }
      let name = collect_name(ids)
      MaybeASync(collect_parent(last), accn, name, reach_delegate(name))
    }
    SSideff(CherryPickEnv, _) => Sync(no_name, NestedProof)
    SQed(_) => Sync(no_name, Unknown)
  }
}

///|
fn make_sync(why : Reason, rc : SyncKind) -> SyncKind {
  match rc {
    Sync(name, _) => Sync(name, why)
    MaybeASync(_, _, name, _) => Sync(name, why)
    ASync(_, _, name, _) => Sync(name, why)
  }
}

///|
/// [collect_proof keep cur hd brkind id]
fn collect_proof(
  keep : @vernac.VernacQedType,
  cur : (@lib.Stateid, Aast),
  hd : Branch,
  brkind : BranchInfo[@lib.Stateid, BranchType],
  id : @lib.Stateid,
) -> SyncKind raise {
  stm_prerr_endline(() => "Collecting proof ending at " + id.to_string())
  let no_name = ""
  let loc = cur.1.expr.loc
  let is_defined = (p : (@lib.Stateid, Aast)) => {
    reach_is_defined_expr(p.1.expr.v.expr) &&
    !@vernac.has_query_control(p.1.expr)
  }
  let has_default_proof_using = @vernac.ProofUsing::get_default_proof_using()
    is Some(_)
  let c = { has_default_proof_using, hd, loc, }
  let is_empty = (rc : SyncKind) => {
    match rc {
      ASync(_, Empty, _, _) | MaybeASync(_, Empty, _, _) => true
      _ => false
    }
  }
  let check_policy = (rc : SyncKind) => {
    if reach_async_policy() {
      rc
    } else {
      make_sync(Policy, rc)
    }
  }
  let is_vernac_exact = (e : @vernac.VernacExpr) => {
    e is VernacSynPure(VernacExactProof(_))
  }
  let (_, x) = cur
  match (VCS::visit(id).step, brkind) {
    (SFork(_), _) if is_vernac_exact(x.expr.v.expr) &&
      !@vernac.has_query_control(x.expr) => Sync(no_name, Immediate)
    (_, { kind: Edit(_), .. }) =>
      check_policy(collect_rec(c, Some(cur), @list.List([]), id))
    _ =>
      if is_defined(cur) {
        Sync(no_name, Transparent)
      } else if keep is VtDrop {
        Sync(no_name, Aborted)
      } else {
        let rc = collect_rec(c, Some(cur), @list.List([]), id)
        if is_empty(rc) {
          make_sync(AlreadyEvaluated, rc)
        } else if keep is VtKeep(_) && !State::is_cached_and_valid(id) {
          check_policy(rc)
        } else {
          make_sync(AlreadyEvaluated, rc)
        }
      }
  }
}

///|
fn string_of_reason(r : Reason) -> String {
  match r {
    Transparent => "non opaque"
    AlreadyEvaluated => "proof already evaluated"
    Policy => "policy"
    NestedProof => "contains nested proof"
    Immediate => "proof term given explicitly"
    Aborted => "aborted proof"
    DoesntGuaranteeOpacity => "not a simple opaque lemma"
    MutualProofs => "block of mutually recursive proofs"
    RAlias => "contains Undo-like command"
    Print => "contains Print-like command"
    NoPU_NoHint_NoES => "no 'Proof using..', no .aux file, inside a section"
    Unknown => "unsupported case"
  }
}

///|
fn log_string(s : String) -> Unit {
  stm_prerr_debug(() => "STM: " + s)
}

///|
fn log_processing_async(id : @lib.Stateid, name : String) -> Unit {
  log_string(id.to_string() + ": proof " + name + ": asynch")
}

///|
fn log_processing_sync(
  id : @lib.Stateid,
  name : String,
  reason : Reason,
) -> Unit {
  log_string(
    id.to_string() +
    ": proof " +
    name +
    ": synch (cause: " +
    string_of_reason(reason) +
    ")",
  )
}

///|
let wall_clock_last_fork : Ref[Int64] = Ref(0L)

///|
/// The context of [known_state]: its [doc] and its [cache] (the default of
/// [reach]).
priv struct ReachCtx {
  doc : Doc
  cache : Bool
}

///|
/// [error_absorbing_tactic id blockname exn]
fn reach_error_absorbing_tactic(
  id : @lib.Stateid,
  blockname : String?,
  exn : @vernac.FutureIExn,
) -> Unit raise {
  // We keep the static/dynamic part of block detection separate, since the
  // static part could be performed earlier. As of today there is no
  // advantage in doing so since no UI can exploit such piece of info
  detect_proof_block(id, blockname)
  let boxes = VCS::box_of(id)
  let valid_boxes = boxes.filter_map(b => {
    match b {
      ProofBlock(decl, name) if decl.block_stop == id => Some((decl, name))
      _ => None
    }
  })
  guard valid_boxes.length() < 2 else {
    abort("Stm.error_absorbing_tactic: overlapping proof blocks")
  }
  guard valid_boxes is More((decl, name), ..) else { exn.iraise() }
  try {
    guard proof_block_delimiter(name) is Some((_, dynamic_check)) else {
      raise @clib.NotFound
    }
    match dynamic_check(dummy_doc, decl) {
      Leaks => exn.iraise()
      ValidBlock({ base_state, goals_to_admit, recovery_command, }) => {
        let tac = @engine.Goal::enter(gl => {
          if goals_to_admit.contains(gl.goal()) {
            @engine.give_up()
          } else {
            @engine.tcl_unit(())
          }
        })
        match VCS::get_info(base_state).state {
          FullState({ interp: { lemmas, .. }, .. }) => {
            if lemmas is Some(l) {
              @vernac.VernacstateDeclare::unfreeze(l)
            }
            @vernac.VernacstateDeclare::with_current_proof(p => {
              @lib.Feedback::feedback(AddedAxiom, id~)
              let (pf, _) = @proofs.Proof::solve(
                @library.Global::env(),
                SelectAll,
                None,
                tac,
                p,
              )
              (pf, ())
            })
            // STATE: We use an updated state with proof
            let st = @vernac.freeze_full_state()
            if recovery_command is Some(expr) {
              ignore(
                stm_vernac_interp(id, st, {
                  verbose: true,
                  expr,
                  indentation: 0,
                  strlen: 0,
                }),
              )
            }
          }
          _ => abort("Stm.error_absorbing_tactic: base state not computed")
        }
      }
    }
  } catch {
    e if @lib.Loc::strip(e) is @clib.NotFound =>
      @lib.user_err(
        @lib.str("Unknown proof block delimiter ") +
        @lib.str(name) +
        @lib.str("."),
      )
    e => raise e
  }
}

///|
/// [resilient_tactic id blockname f]: absorb tactic errors from [f ()].
fn reach_resilient_tactic(
  id : @lib.Stateid,
  blockname : String?,
  f : () -> Unit raise,
) -> Unit raise {
  if cur_opt().async_proofs_tac_error_resilience == FNone ||
    (async_proofs_is_master(cur_opt()) && cur_opt().async_proofs_mode == APoff) {
    f()
  } else {
    f() catch {
      e if @lib.CErrors::noncritical(e) => {
        let ie = exn_capture(e)
        reach_error_absorbing_tactic(id, blockname, ie)
      }
      e => raise e
    }
  }
}

///|
/// [resilient_command f x]: absorb errors from [f x].
fn reach_resilient_command(
  f : (@lib.Stateid) -> Unit raise,
  x : @lib.Stateid,
) -> Unit raise {
  if !cur_opt().async_proofs_cmd_error_resilience ||
    (async_proofs_is_master(cur_opt()) && cur_opt().async_proofs_mode == APoff) {
    f(x)
  } else {
    f(x) catch {
      e if @lib.CErrors::noncritical(e) => ()
      e => raise e
    }
  }
}

///|
/// [extract_pe x]: the proof ending in the Qed case.
fn reach_extract_pe(
  x : Aast,
) -> (@list.List[@lib.CAst[@vernac.ControlFlagR]], @vernac.ProofEnd) raise {
  match x.expr.v.expr {
    VernacSynPure(VernacEndProof(pe)) => (x.expr.v.control, pe)
    _ => @lib.anomaly(@lib.str("Non-qed command classified incorrectly"))
  }
}

///|
/// [inject_non_pstate]: process nested lemmas, i.e. hard to reproduce side
/// effects.
fn reach_inject_non_pstate(s : @vernac.VernacstateNonPstate) -> Unit raise {
  let (s_synterp, l_synterp, s_interp, l_interp) = s
  s_synterp.unfreeze_summaries(partial=true)
  @library.LibSynterp::unfreeze(l_synterp)
  s_interp.unfreeze_summaries(partial=true)
  @library.LibInterp::unfreeze(l_interp)
  if @vernac.VernacstateDeclare::there_are_pending_proofs() {
    @vernac.VernacstateDeclare::update_sigma_univs(@library.Global::universes())
  }
}

///|
/// [pure_cherry_pick_non_pstate safe_id id]
fn reach_pure_cherry_pick_non_pstate(
  ctx : ReachCtx,
  safe_id : @lib.Stateid,
  id : @lib.Stateid,
) -> @vernac.VernacstateNonPstate raise {
  State::purify(
    (id : @lib.Stateid) => {
      stm_prerr_endline(() => "cherry-pick non pstate " + id.to_string())
      reach(ctx, safe_id~, id)
      let st = @vernac.freeze_full_state()
      @vernac.VernacstateStm::non_pstate(st)
    },
    id,
  )
}

///|
/// The [aux] of the Qed case of [reach]: the step, whether to cache it and
/// whether to send the [Processed] feedback.
fn reach_qed_aux(
  ctx : ReachCtx,
  redefine_qed : Bool,
  id : @lib.Stateid,
  view : Visit,
  qed : QedT,
  eop : @lib.Stateid,
  sk : SyncKind,
) -> (() -> Unit raise, Bool, Bool) {
  let x = qed.qast
  let keep = qed.keep
  let brinfo = qed.brinfo
  match sk {
    ASync(block_start, nodes, name, delegate) => {
      let step = () => {
        let keep1 = match keep {
          VtKeep(k) => k
          VtDrop => abort("Stm.get_vtkeep")
        }
        let drop_pt = keep1 == VtKeepAxiom
        let (block_stop, exn_info, loc) = (
          eop,
          @vernac.StateidExnInfo::{ id, valid: eop, },
          x.expr.loc,
        )
        log_processing_async(id, name)
        VCS::create_proof_task_box(nodes, qed=id, block_start~)
        match (brinfo, qed.fproof) {
          ({ kind: Edit(_), .. }, None) =>
            abort("Stm.reach: Edit branch without proof")
          ({ kind: Edit(_, _, okeep, _), .. }, Some((ofp, _cancel))) => {
            guard redefine_qed else {
              abort("Stm.reach: Edit branch not redefined")
            }
            if okeep != keep {
              @lib.Feedback::msg_warning(
                @lib.strbrk(
                  "The command closing the proof changed. " +
                  "The kernel cannot take this into account and will " +
                  (if !drop_pt { "not check " } else { "reject " }) +
                  "the " +
                  (if !drop_pt { "new" } else { "incomplete" }) +
                  " proof. Reprocess the command declaring " +
                  "the proof's statement to avoid that.",
                ),
              )
            }
            let (fp, cancel) = Slaves::build_proof(
              doc=ctx.doc,
              loc~,
              drop_pt~,
              exn_info~,
              block_start~,
              block_stop~,
              name~,
            )
            guard ofp is Some(ofp) else { abort("Stm.reach: no proof") }
            ofp.replace(fp)
            qed.fproof = Some((Some(fp), cancel))
            // We don't generate a new state, but we still need to install
            // the right one
            State::install_cached(id)
          }
          ({ kind: Proof(_), .. }, Some(_)) =>
            abort("Stm.reach: proof already built")
          ({ kind: Proof(_), .. }, None) => {
            reach(ctx, cache=true, block_start)
            let (fp, cancel) = if delegate {
              Slaves::build_proof(
                doc=ctx.doc,
                loc~,
                drop_pt~,
                exn_info~,
                block_start~,
                block_stop~,
                name~,
              )
            } else {
              (
                ProofTask::build_proof_here(
                  doc=ctx.doc,
                  loc~,
                  drop_pt~,
                  exn_info,
                  block_stop,
                ),
                Ref(false),
              )
            }
            qed.fproof = Some((Some(fp), cancel))
            match keep1 {
              VtKeepAxiom | VtKeepOpaque => ()
              VtKeepDefined =>
                @lib.anomaly(
                  @lib.str(
                    "Cannot delegate transparent proofs, this is a bug in the STM.",
                  ),
                )
            }
            let fp1 = fp.chain(p => {
              match p {
                Some(p) => p
                None =>
                  @lib.anomaly(
                    @lib.str("Attempting to force admitted proof contents."),
                  )
              }
            })
            let (control, pe) = reach_extract_pe(x)
            let control = @vernac.from_syntax(control)
            let (control, proof) = @vernac.under_control(
              loc=x.expr.loc,
              with_local_state=@vernac.trivial_state(),
              control,
              noop=None,
              () => {
                Some(
                  @vernac.VernacstateDeclare::close_future_proof(
                    feedback_id=id,
                    fp1,
                  ),
                )
              },
            )
            // We only get [noop] from [Fail], but we can't see [Fail] in
            // this classification.
            guard proof is Some(proof) else {
              abort("Stm.reach: Fail on a delegated proof")
            }
            if !delegate {
              ignore(fp.compute())
            }
            reach(ctx, view.next)
            let st = @vernac.freeze_full_state()
            ignore(stm_qed_delay_proof(id~, st~, proof~, loc~, control~, pe))
            @lib.Feedback::feedback(Incomplete, id~)
          }
          ({ kind: Master, .. }, _) =>
            abort("Stm.reach: Qed on the master branch")
        }
        @vernac.VernacstateDeclare::discard_all()
      }
      (step, !redefine_qed, true)
    }
    Sync(_, Immediate) => {
      let step = () => {
        reach(ctx, eop)
        let st = @vernac.freeze_full_state()
        ignore(stm_vernac_interp(id, st, x))
        @vernac.VernacstateDeclare::discard_all()
      }
      (step, true, true)
    }
    Sync(name, reason) => {
      let step = () => {
        log_processing_sync(id, name, reason)
        reach(ctx, eop)
        let wall_clock = stm_now()
        let loc = x.expr.loc
        record_pb_time(loc?, name, wall_clock - wall_clock_last_fork.val)
        let proof = match keep {
          VtDrop => None
          VtKeep(VtKeepAxiom) => {
            qed.fproof = Some((None, Ref(false)))
            None
          }
          VtKeep(opaque_) => {
            let opaque_ = match opaque_ {
              VtKeepOpaque => @vernac.OpacityFlag::Opaque
              VtKeepDefined => Transparent
              VtKeepAxiom => abort("Stm.reach: Admitted")
            }
            let (control, pe) = reach_extract_pe(x)
            let control = @vernac.from_syntax(control)
            let (control, proof) = @vernac.under_control(
              loc=x.expr.loc,
              with_local_state=@vernac.trivial_state(),
              control,
              // noop should be unreachable in this classification
              noop=None,
              () => {
                Some(
                  @vernac.VernacstateDeclare::close_proof(
                    opaque_~,
                    keep_body_ucst_separate=false,
                  ),
                )
              },
            ) catch {
              exn => {
                let iexn = exn_capture(exn)
                State::exn_on(id, valid=eop, iexn).iraise()
              }
            }
            match proof {
              None => abort("Stm.reach: no proof")
              Some(proof) => Some((control, pe, proof))
            }
          }
        }
        if keep != VtKeep(VtKeepAxiom) {
          reach(ctx, view.next)
        }
        let _wall_clock2 = stm_now()
        let st = @vernac.freeze_full_state()
        let _st = match proof {
          None => stm_vernac_interp(id, st, x)
          Some((control, pe, proof)) =>
            {
              ..st,
              interp: stm_qed_delay_proof(id~, st~, proof~, loc~, control~, pe),
            }
        }
        let _wall_clock3 = stm_now()
        // Aux_file.record_in_aux_at ?loc "proof_check_time" ...: no aux file
        @vernac.VernacstateDeclare::discard_all()
      }
      (step, true, true)
    }
    MaybeASync(start, nodes, name, delegate) => {
      let step = () => {
        reach(ctx, cache=true, start)
        let no_section = @library.Global::env().named_context().is_empty()
        let using_attr = match @vernac.VernacstateDeclare::get_pstate() {
          Some(x) => x.get_used_variables() is Some(_)
          None => false
        }
        if no_section || using_attr {
          (reach_qed_aux(
            ctx,
            redefine_qed,
            id,
            view,
            qed,
            eop,
            ASync(start, nodes, name, delegate),
          ).0)()
        } else {
          (reach_qed_aux(
            ctx,
            redefine_qed,
            id,
            view,
            qed,
            eop,
            Sync(name, NoPU_NoHint_NoES),
          ).0)()
        }
      }
      (step, !redefine_qed, true)
    }
  }
}

///|
/// [reach ?safe_id ?redefine_qed ?cache id]: traverses the dag backward
/// from nodes being already calculated.
fn reach(
  ctx : ReachCtx,
  safe_id? : @lib.Stateid,
  redefine_qed~ : Bool = false,
  cache? : Bool,
  id : @lib.Stateid,
) -> Unit raise {
  let cache = cache.unwrap_or(ctx.cache)
  stm_prerr_endline(() => "reaching: " + id.to_string())
  if !redefine_qed && State::is_cached(cache~, id) {
    (hook_state_computed.val)(ctx.doc, id, true)
    stm_prerr_endline(() => "reached (cache)")
    State::install_cached(id)
  } else {
    let (step, cache_step, feedback_processed) : (() -> Unit raise, Bool, Bool) = {
      let view = VCS::visit(id)
      match view.step {
        SAlias((id, _)) => {
          let step = () => {
            reach(ctx, view.next)
            reach(ctx, id)
          }
          (step, cache, true)
        }
        SCmd({ cqueue: SkipQueue, .. }) =>
          (() => reach(ctx, view.next), cache, true)
        SCmd({ cast: x, ceff: eff, ctac: true, cblock, .. }) => {
          let step = () => {
            reach_resilient_tactic(id, cblock, () => {
              reach(ctx, view.next)
              let st = @vernac.freeze_full_state()
              ignore(stm_vernac_interp(id, st, x))
            })
          }
          (step, eff || cache, true)
        }
        SCmd({ cast: x, ceff: eff, .. }) => {
          let step = () => {
            match cur_opt().async_proofs_mode {
              APon | APonLazy =>
                reach_resilient_command(n => reach(ctx, n), view.next)
              APoff => reach(ctx, view.next)
            }
            let st = @vernac.freeze_full_state()
            ignore(stm_vernac_interp(id, st, x))
          }
          (step, eff || cache, true)
        }
        SFork((x, _, _, _), None) => {
          let step = () => {
            reach_resilient_command(n => reach(ctx, n), view.next)
            let st = @vernac.freeze_full_state()
            ignore(stm_vernac_interp(id, st, x))
            wall_clock_last_fork.val = stm_now()
          }
          (step, true, true)
        }
        SFork((x, _, _, _), Some(prev)) => {
          // nested proof
          let step = () => {
            reach(ctx, cache=true, prev)
            reach(ctx, view.next)
            try {
              let st = @vernac.freeze_full_state()
              ignore(stm_vernac_interp(id, st, x))
            } catch {
              e if @lib.CErrors::noncritical(e) => {
                let ie = exn_capture(e)
                stateid_add(ie, valid=prev, id).iraise()
              }
              e => raise e
            }
            wall_clock_last_fork.val = stm_now()
          }
          (step, true, true)
        }
        SQed(qed, eop) =>
          reach_qed_aux(
            ctx,
            redefine_qed,
            id,
            view,
            qed,
            eop,
            collect_proof(
              qed.keep,
              (view.next, qed.qast),
              qed.brname,
              qed.brinfo,
              eop,
            ),
          )
        SSideff(ReplayCommand(x), _) => {
          let step = () => {
            reach(ctx, view.next)
            let st = @vernac.freeze_full_state()
            ignore(stm_vernac_interp(id, st, x))
          }
          (step, cache, true)
        }
        SSideff(CherryPickEnv, origin) => {
          let step = () => {
            reach(ctx, view.next)
            reach_inject_non_pstate(
              reach_pure_cherry_pick_non_pstate(ctx, view.next, origin),
            )
          }
          (step, cache, true)
        }
      }
    }
    let cache_step = cur_opt().async_proofs_cache == Some(Force) || cache_step
    State::define_(
      doc=ctx.doc,
      safe_id?,
      cache=cache_step,
      redefine=redefine_qed,
      feedback_processed~,
      step,
      id,
    )
    stm_prerr_endline(() => "reached: " + id.to_string())
  }
}

///|
/// [Reach.known_state ~doc ?redefine_qed ~cache id]
fn Reach::known_state(
  doc~ : Doc,
  redefine_qed~ : Bool = false,
  cache~ : Bool,
  id : @lib.Stateid,
) -> Unit raise {
  reach({ doc, cache, }, redefine_qed~, id)
}
