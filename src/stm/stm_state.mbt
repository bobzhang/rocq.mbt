// Port of stm/stm.ml, part 2: [state_of_id], the cache of states
// ([State]), the wrappers of the vernacular interpreter, [Backtrack], the
// compilation hints and the proof structure used for error recovery.
//
// Deviations:
// - [Exninfo.iexn] is [@vernac.FutureIExn] (the error and the state ids
//   attached by [Stateid.add]); [Exninfo.capture] / [Exninfo.iraise] are
//   [FutureIExn::capture] / [FutureIExn::iraise], whose slot is shared with
//   [Future] (see src/vernac/future.mbt), so that the state ids attached by
//   [State.exn_on] reach the [fix_exn] of a future computation and
//   conversely. [Stateid.get info] is [ie.state_id]. [CErrors.iprint] is
//   [@lib.CErrors::print]; [Loc.get_loc info] is [@lib.Loc::get_loc] of the
//   (located) error.
// - [State] and [Backtrack] are the private namespaces [State::] and
//   [Backtrack::]; [State.t] is [StmFrozen]. [State.assign] and
//   [State.partial_state] (used only for the answers of worker processes)
//   are not ported.
// - [type state = Valid of ... | Expired | Error of exn] is [StmState].
// - [Aux_file] (lib/aux_file.ml) is not ported as a module: no auxiliary
//   file is read ([set_compilation_hints] installs the empty hints, what
//   upstream gets when the .aux file does not exist) and nothing is written
//   ([record_in_aux_at] / [record_in_aux_set_at] do nothing, as upstream
//   when no aux file is being recorded). The hints set by [record_pb_time]
//   are kept (see [stm_hints]). Wall-clock times are [@env.now()]
//   (milliseconds).
// - The warning [undo-batch-mode] prints the command with
//   [@vernac.pr_vernac]; an error raised by this printer prints nothing (the
//   printers of warnings cannot raise).
// - [Not_found] of [Backtrack.fold_until] is [@clib.NotFound], caught where
//   upstream catches it.
// - [proof_block_delimiters] is an [@list.List] (most recent first, as
//   upstream: [List.assoc] finds the last registered delimiter).

// ---------------------------------------------------------------------------
// Exninfo

///|
/// [Exninfo.capture e]
fn exn_capture(e : Error) -> @vernac.FutureIExn {
  @vernac.FutureIExn::capture(e)
}

///|
/// [Stateid.add info ~valid id]
fn stateid_add(
  ie : @vernac.FutureIExn,
  valid~ : @lib.Stateid,
  id : @lib.Stateid,
) -> @vernac.FutureIExn {
  { exn: ie.exn, state_id: Some((valid, id)), }
}

///|
/// [Exninfo.null]: an error without info.
fn exn_null(e : Error) -> @vernac.FutureIExn {
  { exn: e, state_id: None, }
}

// ---------------------------------------------------------------------------
// state_of_id

///|
/// [Stm.state]
pub enum StmState {
  Valid(@vernac.Vernacstate?)
  Expired
  Error(Error)
}

///|
/// [state_of_id ~doc id]
fn state_of_id(id : @lib.Stateid) -> StmState {
  match vcs_cur.val.get_info(id) {
    Some({ state: FullState(s), .. }) => Valid(Some(s))
    Some({ state: ErrorState(_, ie), .. }) => Error(ie.exn)
    Some({ state: EmptyState | ParsingState(_), .. }) => Valid(None)
    None => Expired
  }
}

///|
/// [let () = Stateid.set_is_valid ...] (called from init_order.mbt)
fn init_stm_state() -> Unit {
  @engine.set_stateid_is_valid((_doc, id) => !(state_of_id(id) is Expired))
}

// ---------------------------------------------------------------------------
// State: a cache that fills in the nodes of the VCS document with their
// value

///|
/// [State.t]
priv struct StmFrozen {
  id : @lib.Stateid
  vernac_state : @vernac.Vernacstate
}

///|
priv enum State {}

///|
/// [cur_id] holds [Stateid.dummy] in case the last attempt to define a
/// state failed, so the global state may contain garbage.
let state_cur_id : Ref[@lib.Stateid] = Ref(@lib.Stateid::dummy())

///|
fn State::freeze() -> StmFrozen {
  { id: state_cur_id.val, vernac_state: @vernac.freeze_full_state(), }
}

///|
fn State::unfreeze(st : StmFrozen) -> Unit raise {
  @vernac.unfreeze_full_state(st.vernac_state)
  state_cur_id.val = st.id
}

///|
fn State::invalidate_cur_state() -> Unit {
  state_cur_id.val = @lib.Stateid::dummy()
}

///|
fn State::cache_state(id : @lib.Stateid) -> Unit raise {
  VCS::set_state(id, FullState(@vernac.freeze_full_state()))
}

///|
fn State::freeze_invalid(
  id : @lib.Stateid,
  iexn : @vernac.FutureIExn,
) -> Unit raise {
  let ps = VCS::get_parsing_state(id)
  VCS::set_state(id, ErrorState(ps, iexn))
}

///|
fn State::is_cached_gen(
  cache~ : Bool,
  id : @lib.Stateid,
  only_valid : Bool,
) -> Bool raise {
  if id == state_cur_id.val {
    match vcs_cur.val.get_info(id) {
      Some({ state: EmptyState | ParsingState(_), .. }) if cache =>
        // [with VCS.Expired -> false] also covers [cache_state id]
        try State::cache_state(id) catch {
          e if @lib.Loc::strip(e) is VcsExpired => false
          e => raise e
        } noraise {
          _ => true
        }
      Some(_) => true
      None => false
    }
  } else {
    match vcs_cur.val.get_info(id) {
      Some({ state: EmptyState | ParsingState(_), .. }) => false
      Some({ state: FullState(_), .. }) => true
      Some({ state: ErrorState(_), .. }) => !only_valid
      None => false
    }
  }
}

///|
/// [State.is_cached_and_valid ?cache id]
fn State::is_cached_and_valid(
  cache~ : Bool = false,
  id : @lib.Stateid,
) -> Bool raise {
  State::is_cached_gen(cache~, id, true)
}

///|
/// [State.is_cached ?cache id]
fn State::is_cached(cache~ : Bool = false, id : @lib.Stateid) -> Bool raise {
  State::is_cached_gen(cache~, id, false)
}

///|
fn State::install_cached(id : @lib.Stateid) -> Unit raise {
  match VCS::get_state(id) {
    FullState(s) => {
      @vernac.unfreeze_full_state(s)
      state_cur_id.val = id
    }
    ErrorState(_, ie) => ie.iraise()
    EmptyState | ParsingState(_) =>
      // rocq compile has a 1 slot cache and only for valid states
      if VCS::is_interactive() || id != state_cur_id.val {
        @lib.anomaly(@lib.str("installing a non cached state."))
      }
  }
}

///|
fn State::get_cached(id : @lib.Stateid) -> @vernac.Vernacstate raise {
  match vcs_cur.val.get_info(id) {
    Some({ state: FullState(s), .. }) => s
    Some(_) => @lib.anomaly(@lib.str("not a cached state."))
    None => @lib.anomaly(@lib.str("not a cached state (expired)."))
  }
}

///|
/// [State.exn_on id ~valid (e, info)]
fn State::exn_on(
  id : @lib.Stateid,
  valid~ : @lib.Stateid,
  ie : @vernac.FutureIExn,
) -> @vernac.FutureIExn {
  match ie.state_id {
    Some(_) => ie
    None => {
      let loc = @lib.Loc::get_loc(ie.exn)
      execution_error(loc?, id, @lib.CErrors::print(ie.exn))
      stateid_add(ie, valid~, id)
    }
  }
}

///|
/// [State.define ~doc ?safe_id ?redefine ?cache ?feedback_processed f id]:
/// puts the system in state [id] calling [f ()]; [safe_id] is the last
/// known valid state before execution.
fn State::define_(
  doc~ : Doc,
  safe_id? : @lib.Stateid,
  redefine~ : Bool = false,
  cache~ : Bool = false,
  feedback_processed~ : Bool = true,
  f : () -> Unit raise,
  id : @lib.Stateid,
) -> Unit raise {
  @lib.Feedback::feedback(ProcessingIn(@lib.async_proofs_worker_id.val), id~)
  let str_id = id.to_string()
  if State::is_cached(id) && !redefine {
    @lib.anomaly(
      @lib.str("defining state ") + @lib.str(str_id) + @lib.str(" twice."),
    )
  }
  try {
    stm_prerr_endline(() => {
      "defining " + str_id + " (cache=" + (if cache { "Y)" } else { "N)" })
    })
    f()
    if cache {
      State::cache_state(id)
    }
    stm_prerr_endline(() => "setting cur id to " + str_id)
    state_cur_id.val = id
    if feedback_processed {
      (hook_state_computed.val)(doc, id, false)
    }
    VCS::reached(id)
    if @vernac.VernacstateDeclare::there_are_pending_proofs() {
      VCS::goals(id, @vernac.VernacstateDeclare::get_open_goals())
    }
  } catch {
    e => {
      let ie = exn_capture(e)
      let good_id = state_cur_id.val
      State::invalidate_cur_state()
      VCS::reached(id)
      let ie = match (ie.state_id, safe_id) {
        (None, None) => State::exn_on(id, valid=good_id, ie)
        (None, Some(good_id)) => State::exn_on(id, valid=good_id, ie)
        (Some(_), None) => ie
        (Some((_, at)), Some(sid)) => stateid_add(ie, valid=sid, at)
      }
      if cache {
        State::freeze_invalid(id, ie)
      }
      (hook_unreachable_state.val)(doc, id, ie)
      ie.iraise()
    }
  }
}

///|
let state_init_state : Ref[@vernac.Vernacstate?] = Ref(None)

///|
/// [State.register_root_state ()]: handlers for initial state, prior to
/// document creation.
fn State::register_root_state() -> Unit {
  state_init_state.val = Some(@vernac.freeze_full_state())
}

///|
fn State::restore_root_state() -> Unit raise {
  state_cur_id.val = @lib.Stateid::dummy()
  guard state_init_state.val is Some(st) else {
    abort("Stm.State.restore_root_state: no root state (Stm::init_core)")
  }
  @vernac.unfreeze_full_state(st)
}

///|
/// [State.purify f x]: protect against state changes.
fn[A, B] State::purify(f : (A) -> B raise, x : A) -> B raise {
  let st = State::freeze()
  try f(x) catch {
    e => {
      let e = exn_capture(e)
      @vernac.VernacstateInterp::invalidate_cache()
      State::unfreeze(st)
      e.iraise()
    }
  } noraise {
    res => {
      @vernac.VernacstateInterp::invalidate_cache()
      State::unfreeze(st)
      res
    }
  }
}

// ---------------------------------------------------------------------------
// Wrappers of the interpreter

///|
/// [set_id_for_feedback ?route dummy_doc id]
fn stm_set_id_for_feedback(route? : Int32, id : @lib.Stateid) -> Unit {
  match route {
    Some(route) => @lib.Feedback::set_id_for_feedback(dummy_doc.id, id, route~)
    None => @lib.Feedback::set_id_for_feedback(dummy_doc.id, id)
  }
}

///|
/// [stm_qed_delay_proof ?route ~proof ~id ~st ~loc ~control pending]:
/// wrapper for the proof-closing special path for Qed.
fn stm_qed_delay_proof(
  route? : Int32,
  proof~ : @vernac.ProofObject,
  id~ : @lib.Stateid,
  st~ : @vernac.Vernacstate,
  loc~ : @lib.Loc?,
  control~ : @list.List[@vernac.ControlEntry[Unit]],
  pending : @vernac.ProofEnd,
) -> @vernac.VernacstateInterp raise {
  stm_set_id_for_feedback(route?, id)
  @vernac.interp_qed_delayed_proof(
    proof~,
    st~,
    control~,
    @lib.CAst::make(pending, loc?),
  )
}

///|
/// [is_filtered_command]: commands that [Vernacentries] cannot handle.
fn stm_is_filtered_command(cmd : @vernac.VernacExpr) -> Bool {
  match cmd {
    VernacSynPure(
      VernacResetName(_)
      | VernacResetInitial
      | VernacBack(_)
      | VernacRestart
      | VernacUndo(_)
      | VernacUndoTo(_)
      | VernacAbortAll,
    ) => true
    _ => false
  }
}

///|
/// [stm_vernac_interp ?route id st aast]: wrapper for
/// [Vernacinterp.interp] to set the feedback id.
fn stm_vernac_interp(
  route? : Int32,
  id : @lib.Stateid,
  st : @vernac.Vernacstate,
  a : Aast,
) -> @vernac.Vernacstate raise {
  let { verbose, expr, .. } = a
  stm_set_id_for_feedback(route?, id)
  // Aux_file.record_in_aux_set_at ?loc:expr.CAst.loc (): no aux file
  let cmd = expr.v.expr
  if stm_is_filtered_command(cmd) {
    stm_pperr_endline(() => @lib.str("ignoring ") + @vernac.pr_vernac(expr))
    st
  } else {
    stm_pperr_endline(() => @lib.str("interpreting ") + @vernac.pr_vernac(expr))
    @vernac.interp(intern=@vernac.fs_intern, verbosely=verbose, st~, expr)
  }
}

// ---------------------------------------------------------------------------
// Backtrack: simulates the classic behavior of a linear document

///|
priv enum Backtrack {}

///|
/// [Backtrack.record ()]
fn Backtrack::record() -> Unit raise {
  for current_branch in [VCS::current_branch(), branch_master] {
    let mine = (current_branch, VCS::get_branch(current_branch))
    let info = VCS::get_info(VCS::get_branch_pos(current_branch))
    let others = VCS::branches().filter_map(b => {
      if b.equal(current_branch) {
        None
      } else {
        Some((b, VCS::get_branch(b)))
      }
    })
    let backup = if info.vcs_backup.0 is Some(_) {
      info.vcs_backup.0
    } else {
      Some(VCS::backup())
    }
    let branches = if info.vcs_backup.1 is Some(_) {
      info.vcs_backup.1
    } else {
      Some({ mine, others, })
    }
    info.vcs_backup = (backup, branches)
  }
}

///|
/// [Backtrack.branches_of id]
fn Backtrack::branches_of(id : @lib.Stateid) -> Backup raise {
  let info = VCS::get_info(id)
  match info.vcs_backup {
    (_, None) =>
      @lib.anomaly(
        @lib.str("Backtrack.branches_of ") +
        @lib.str(id.to_string()) +
        @lib.str(": a state with no vcs_backup."),
      )
    (_, Some(x)) => x
  }
}

///|
/// [('a, 'b) cont]
priv enum BtCont[A, B] {
  Stop(A)
  Cont(B)
}

///|
/// The argument of the function of [fold_until]: [(id, vcs, ids, tactic,
/// undo)].
type BtEntry = (@lib.Stateid, StmVcs, @list.List[String], Bool, Int32)

///|
/// [Backtrack.fold_until f acc id]
fn[A, B] bt_fold_until(
  f : (A, BtEntry) -> BtCont[B, A] raise,
  acc : A,
  id : @lib.Stateid,
) -> B raise {
  let next = (acc : A) => {
    if id == @lib.Stateid::initial() {
      raise @clib.NotFound
    } else {
      bt_fold_until(f, acc, VCS::visit(id).next)
    }
  }
  let info = VCS::get_info(id)
  match info.vcs_backup {
    (None, _) => next(acc)
    (Some(vcs), _) => {
      let (ids, tactic, undo) = if id == @lib.Stateid::initial() ||
        id == @lib.Stateid::dummy() {
        (@list.List([]), false, 0)
      } else {
        match VCS::visit(id) {
          { step: SFork((_, _, _, l), _), .. } => (l, false, 0)
          { step: SCmd({ cids: l, ctac, .. }), .. } => (l, ctac, 0)
          { step: SAlias((_, { expr, .. })), .. } if !@vernac.has_query_control(
              expr,
            ) =>
            match expr.v.expr {
              VernacSynPure(VernacUndo(n)) => (@list.List([]), false, n)
              _ => (@list.List([]), false, 0)
            }
          _ => (@list.List([]), false, 0)
        }
      }
      match f(acc, (id, vcs, ids, tactic, undo)) {
        Stop(x) => x
        Cont(acc) => next(acc)
      }
    }
  }
}

///|
let bt_undo_costly_in_batch_mode : @lib.WarnMsg[@vernac.VernacControl] = @lib.CWarnings::create(
  name="undo-batch-mode",
  v => {
    let pv = @vernac.pr_vernac(v) catch { _ => @lib.mt() }
    @lib.str("Command") +
    @lib.spc() +
    @lib.quote(pv) +
    @lib.strbrk(
      " is not recommended in batch mode. In particular, going back in the document" +
      " is not efficient in batch mode due to Rocq not caching previous states for memory optimization reasons." +
      " If your use is intentional, you may want to disable this warning and pass" +
      " the \"-async-proofs-cache force\" option to Rocq.",
    )
  },
)

///|
/// [back_tactic n (id, _, _, tactic, undo)]
fn bt_back_tactic(n : Int32, e : BtEntry) -> BtCont[@lib.Stateid, Int32] {
  let (id, _, _, tactic, undo) = e
  let value = (if tactic { 1 } else { 0 }) - undo
  if n == 0 {
    Stop(id)
  } else {
    Cont(n - value)
  }
}

///|
/// [Backtrack.get_proof ~doc id]
fn Backtrack::get_proof(id : @lib.Stateid) -> @proofs.Proof? raise {
  match state_of_id(id) {
    Valid(Some(vstate)) =>
      match vstate.interp.lemmas {
        Some(l) => Some(l.with_top(f=p => p.get()))
        None => None
      }
    _ => None
  }
}

///|
/// [Backtrack.undo_vernac_classifier v ~doc]: the state that the command
/// should backtrack to.
fn Backtrack::undo_vernac_classifier(
  v : @vernac.VernacControl,
) -> @lib.Stateid raise {
  if !VCS::is_interactive() && cur_opt().async_proofs_cache != Some(Force) {
    bt_undo_costly_in_batch_mode.warn(v)
  }
  try {
    match v.v.expr {
      VernacSynPure(VernacResetInitial) => @lib.Stateid::initial()
      VernacSynPure(VernacResetName({ v: name, .. })) => {
        let id = VCS::cur_tip()
        bt_fold_until(
          (b, e : BtEntry) => {
            if b {
              Stop(e.0)
            } else {
              Cont(e.2.contains(name))
            }
          },
          false,
          id,
        ) catch {
          e if @lib.Loc::strip(e) is @clib.NotFound => id
          e => raise e
        }
      }
      VernacSynPure(VernacBack(n)) => {
        let id = VCS::cur_tip()
        bt_fold_until(
          (n, e : BtEntry) => if n == 0 { Stop(e.0) } else { Cont(n - 1) },
          n,
          id,
        )
      }
      VernacSynPure(VernacUndo(n)) => {
        let id = VCS::cur_tip()
        bt_fold_until((n, e) => bt_back_tactic(n, e), n, id)
      }
      VernacSynPure(VernacUndoTo(_) | VernacRestart as e) => {
        let m = match e {
          VernacUndoTo(m) => m
          _ => 0
        }
        let id = VCS::cur_tip()
        let vcs = match VCS::get_info(id).vcs_backup {
          (None, _) =>
            @lib.anomaly(@lib.str("Backtrack: tip with no vcs_backup."))
          (Some(vcs), _) => vcs
        }
        let (cb, _) = match
          VcsAux::find_proof_at_depth(vcs, VcsAux::proof_nesting(vcs)) {
          Some(p) => p
          None => raise @vernac.NoCurrentProof
        }
        let n = bt_fold_until(
          (n, e : BtEntry) => {
            if e.1.branches().any(b => b.equal(cb)) {
              Cont(n + 1)
            } else {
              Stop(n)
            }
          },
          0,
          id,
        )
        bt_fold_until(
          (n, e : BtEntry) => if n == 0 { Stop(e.0) } else { Cont(n - 1) },
          n - m - 1,
          id,
        )
      }
      VernacSynPure(VernacAbortAll) => {
        let id = VCS::cur_tip()
        bt_fold_until(
          (_ : Unit, e : BtEntry) => {
            match e.1.branches() {
              More(_, tail=Empty) => Stop(e.0)
              _ => Cont(())
            }
          },
          (),
          id,
        )
      }
      _ => @lib.anomaly(@lib.str("incorrect VtMeta classification"))
    }
  } catch {
    e if @lib.Loc::strip(e) is @clib.NotFound =>
      @lib.user_err(@lib.str("Cannot undo."))
    e => raise e
  }
}

///|
/// [Backtrack.get_prev_proof ~doc id]
fn Backtrack::get_prev_proof(id : @lib.Stateid) -> @proofs.Proof? raise {
  fn search(cp : @proofs.Proof, did : @lib.Stateid) -> @proofs.Proof? raise {
    let did = bt_fold_until((n, e) => bt_back_tactic(n, e), 1, did)
    match Backtrack::get_proof(did) {
      None => None
      Some(rv) =>
        if rv.all_goals().equal(cp.all_goals()) {
          search(cp, did)
        } else {
          Some(rv)
        }
    }
  }

  try {
    let np = Backtrack::get_proof(id)
    match np {
      None => None
      Some(cp) => search(cp, id)
    }
  } catch {
    e =>
      match @lib.Loc::strip(e) {
        @clib.NotFound | @vernac.NoCurrentProof => None
        _ => raise e
      }
  }
}

// ---------------------------------------------------------------------------
// Compilation hints (Aux_file)

///|
/// [Aux_file.aux_file]: values by location ([Loc.unloc]) and key.
type AuxFile = @sorted_map.SortedMap[
  (Int32, Int32),
  @sorted_map.SortedMap[String, String],
]

///|
/// [hints]
let stm_hints : Ref[AuxFile] = Ref(@sorted_map.SortedMap::empty())

///|
fn aux_unloc(loc : @lib.Loc?) -> (Int32, Int32) {
  match loc {
    Some(loc) => (loc.bp, loc.ep)
    None => (0, 0)
  }
}

///|
/// [Aux_file.get ?loc aux key]
fn aux_get(
  loc? : @lib.Loc,
  aux : AuxFile,
  key : String,
) -> String raise @clib.NotFound {
  match aux.get(aux_unloc(loc)) {
    Some(m) =>
      match m.get(key) {
        Some(v) => v
        None => raise @clib.NotFound
      }
    None => raise @clib.NotFound
  }
}

///|
/// [Aux_file.set ?loc h k v]
fn aux_set(loc? : @lib.Loc, h : AuxFile, k : String, v : String) -> AuxFile {
  let loc = aux_unloc(loc)
  let m = h.get(loc).unwrap_or(@sorted_map.SortedMap::empty())
  h.insert(loc, m.insert(k, v))
}

///|
/// [set_compilation_hints file]: [Aux_file.load_aux_file_for file] (no
/// aux file is read, see the header).
fn stm_set_compilation_hints(_file : String) -> Unit {
  stm_hints.val = @sorted_map.SortedMap::empty()
}

///|
/// [get_hint_ctx loc]
fn get_hint_ctx(
  loc : @lib.Loc?,
) -> @vernac.SectionSubsetExpr raise @clib.NotFound {
  let s = aux_get(loc?, stm_hints.val, "context_used")
  // Str.split (Str.regexp " ") s
  let ids = s
    .split(" ")
    .filter(x => x.length() > 0)
    .map(x => x.to_owned())
    .to_array()
  let ids = ids.map(id => @lib.CAst::make(id))
  match ids {
    [] => SsEmpty
    [x, .. xs] =>
      xs.fold(init=@vernac.SectionSubsetExpr::SsSingl(x), (a, x) => {
        SsUnion(SsSingl(x), a)
      })
  }
}

///|
/// [float_of_string] on the times recorded by [record_pb_time].
fn stm_float_of_string(s : String) -> Double raise {
  @string.parse_double(s) catch {
    _ => raise Failure("float_of_string")
  }
}

///|
/// [get_hint_bp_time proof_name]
fn get_hint_bp_time(proof_name : String) -> Double raise {
  let s = aux_get(stm_hints.val, proof_name) catch {
    @clib.NotFound => return 1.0
  }
  stm_float_of_string(s)
}

///|
/// [Printf.sprintf "%.3f" time] for a time in milliseconds.
fn stm_time_to_string(ms : Int64) -> String {
  let neg = ms < 0L
  let ms = if neg { -ms } else { ms }
  let s = (ms / 1000L).to_string()
  let f = (ms % 1000L).to_string()
  let f = "000"[0:3 - f.length()].to_string() + f
  (if neg { "-" } else { "" }) + s + "." + f
}

///|
/// [record_pb_time ?loc proof_name time] ([time] in milliseconds).
fn record_pb_time(loc? : @lib.Loc, proof_name : String, time : Int64) -> Unit {
  ignore(loc)
  let proof_build_time = stm_time_to_string(time)
  // Aux_file.record_in_aux_at ?loc "proof_build_time" ...: no aux file
  if proof_name != "" {
    stm_hints.val = aux_set(stm_hints.val, proof_name, proof_build_time)
  }
}

///|
/// [Unix.gettimeofday ()], in milliseconds.
fn stm_now() -> Int64 {
  @env.now().reinterpret_as_int64()
}

// ---------------------------------------------------------------------------
// Proof structure for error recovery

///|
/// [document_node]
pub(all) struct DocumentNode {
  indentation : Int32
  ast : @vernac.VernacControl
  id : @lib.Stateid
}

///|
/// [document_view]
pub(all) struct DocumentView {
  entry_point : DocumentNode
  prev_node : (DocumentNode) -> DocumentNode? raise
}

///|
/// [static_block_detection]
pub type StaticBlockDetection = (DocumentView) -> StaticBlockDeclaration? raise

///|
/// [recovery_action]
pub(all) struct RecoveryAction {
  base_state : @lib.Stateid
  goals_to_admit : @list.List[Int32]
  recovery_command : @vernac.VernacControl?
}

///|
/// [block_classification]
pub(all) enum BlockClassification {
  ValidBlock(RecoveryAction)
  Leaks
}

///|
/// [dynamic_block_error_recovery]
pub type DynamicBlockErrorRecovery = (Doc, StaticBlockDeclaration) -> BlockClassification raise

///|
/// [proof_block_delimiters]
let proof_block_delimiters : Ref[
  @list.List[(String, (StaticBlockDetection, DynamicBlockErrorRecovery))],
] = Ref(@list.List([]))

///|
/// [register_proof_block_delimiter name static dynamic]
fn register_proof_block_delimiter_gen(
  name : String,
  static_ : StaticBlockDetection,
  dynamic : DynamicBlockErrorRecovery,
) -> Unit raise @lib.UserError {
  if proof_block_delimiters.val.any(p => p.0 == name) {
    @lib.user_err(
      @lib.str("Duplicate block delimiter ") + @lib.str(name) + @lib.str("."),
    )
  }
  proof_block_delimiters.val = proof_block_delimiters.val.prepend(
    (name, (static_, dynamic)),
  )
}

///|
/// [List.assoc name !proof_block_delimiters] ([None]: [Not_found]).
fn proof_block_delimiter(
  name : String,
) -> (StaticBlockDetection, DynamicBlockErrorRecovery)? {
  match proof_block_delimiters.val.find(p => p.0 == name) {
    Some(p) => Some(p.1)
    None => None
  }
}

///|
/// [mk_doc_node id visit]
fn mk_doc_node(id : @lib.Stateid, v : Visit) -> DocumentNode? {
  match v {
    { step: SCmd({ ctac, cast: { indentation, expr, .. }, .. }), .. } if ctac =>
      Some({ indentation, ast: expr, id, })
    { step: SSideff(ReplayCommand({ indentation, expr, .. }), _), .. } =>
      Some({ indentation, ast: expr, id, })
    _ => None
  }
}

///|
/// [prev_node { id }]
fn prev_node(n : DocumentNode) -> DocumentNode? raise {
  let id = VCS::visit(n.id).next
  mk_doc_node(id, VCS::visit(id))
}

///|
/// [cur_node id]
fn cur_node(id : @lib.Stateid) -> DocumentNode? raise {
  mk_doc_node(id, VCS::visit(id))
}

///|
/// [is_block_name_enabled name]
fn is_block_name_enabled(name : String) -> Bool raise {
  match cur_opt().async_proofs_tac_error_resilience {
    FNone => false
    FAll => true
    FOnly(l) => l.contains(name)
  }
}

///|
/// [detect_proof_block id name]
fn detect_proof_block(id : @lib.Stateid, name : String?) -> Unit raise {
  let name = match name {
    None => "indent"
    Some(x) => x
  }
  if is_block_name_enabled(name) &&
    (async_proofs_is_master(cur_opt()) || @lib.Flags::async_proofs_is_worker()) {
    match cur_node(id) {
      None => ()
      Some(entry_point) =>
        try {
          guard proof_block_delimiter(name) is Some((static_, _)) else {
            raise @clib.NotFound
          }
          match static_({ prev_node, entry_point, }) {
            None => ()
            Some(decl) => VCS::create_proof_block(decl, name)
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
  }
}
