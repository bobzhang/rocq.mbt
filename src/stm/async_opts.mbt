// Port of the [AsyncOpts] and [Hooks] modules of stm/stm.ml, and of the
// debug printers at its beginning.
//
// Deviations:
// - [AsyncOpts.cache] is [Cache] ([Force]), [async_proofs] is
//   [AsyncProofs] ([APoff], [APonLazy], [APon]), [tac_error_filter] is
//   [TacErrorFilter] ([FNone], [FOnly], [FAll]), [stm_opt] is [StmOpt]
//   (same field names; lists are [@list.List]s), [default_opts] is
//   [stm_default_opts]. [CoqworkmgrApi.priority] is [WorkerPriority]
//   ([Low], [High]; CoqworkmgrApi is not ported: there are no workers).
// - [cur_opt] reads the options set by [Stm::init_process]; reading them
//   before raises the anomaly "Incorrect stm init: accessing options
//   before they are set." as upstream, and setting them twice aborts
//   ([assert]).
// - [Spawned.process_id ()] (in the debug printers) is ["0:master:0"]
//   (resp. ["0:<worker id>:0"]): no process or thread ids.
// - The hooks are settable closures raising any error; [forward_feedback]
//   needs no mutex (no threads). [Exninfo.iexn] is [@vernac.FutureIExn].

///|
/// [AsyncOpts.cache]
#derive(Eq, Debug)
pub(all) enum Cache {
  Force
}

///|
/// [AsyncOpts.async_proofs]
#derive(Eq, Debug)
pub(all) enum AsyncProofs {
  APoff
  /// Delays proof checking, but does it in master
  APonLazy
  APon
}

///|
/// [AsyncOpts.tac_error_filter]
#derive(Eq, Debug)
pub(all) enum TacErrorFilter {
  FNone
  FOnly(@list.List[String])
  FAll
}

///|
/// [CoqworkmgrApi.priority]
#derive(Eq, Debug)
pub(all) enum WorkerPriority {
  Low
  High
}

///|
/// [CoqworkmgrApi.priority_of_string]
pub fn WorkerPriority::of_string(
  s : String,
) -> WorkerPriority raise @clib.InvalidArgument {
  match s {
    "low" => Low
    "high" => High
    _ => raise @clib.InvalidArgument("priority_of_string")
  }
}

///|
/// [AsyncOpts.stm_opt]
#derive(Eq, Debug)
pub(all) struct StmOpt {
  spawn_args : @list.List[String]
  async_proofs_n_workers : Int32
  async_proofs_n_tacworkers : Int32
  async_proofs_cache : Cache?
  async_proofs_mode : AsyncProofs
  async_proofs_private_flags : String?
  async_proofs_never_reopen_branch : Bool
  async_proofs_tac_error_resilience : TacErrorFilter
  async_proofs_cmd_error_resilience : Bool
  async_proofs_delegation_threshold : Double
  async_proofs_worker_priority : WorkerPriority
}

///|
/// [AsyncOpts.default_opts ~spawn_args]
pub fn stm_default_opts(spawn_args~ : @list.List[String]) -> StmOpt {
  {
    spawn_args,
    async_proofs_n_workers: 1,
    async_proofs_n_tacworkers: 2,
    async_proofs_cache: None,
    async_proofs_mode: APoff,
    async_proofs_private_flags: None,
    async_proofs_never_reopen_branch: false,
    async_proofs_tac_error_resilience: FOnly(@list.singleton("curly")),
    async_proofs_cmd_error_resilience: true,
    async_proofs_delegation_threshold: 0.03,
    async_proofs_worker_priority: Low,
  }
}

///|
/// [AsyncOpts.cur_opt] (the reference)
let stm_cur_opt_ref : Ref[StmOpt?] = Ref(None)

///|
/// [AsyncOpts.set_cur_opt]
fn stm_set_cur_opt(o : StmOpt) -> Unit {
  guard stm_cur_opt_ref.val is None else {
    abort("Stm.AsyncOpts.set_cur_opt: options already set")
  }
  stm_cur_opt_ref.val = Some(o)
}

///|
/// [AsyncOpts.cur_opt ()]
fn cur_opt() -> StmOpt raise @lib.Anomaly {
  match stm_cur_opt_ref.val {
    Some(o) => o
    None =>
      @lib.anomaly(
        @lib.str("Incorrect stm init: accessing options before they are set."),
      )
  }
}

///|
/// [async_proofs_is_master opt]
fn async_proofs_is_master(opt : StmOpt) -> Bool {
  opt.async_proofs_mode == APon && @lib.async_proofs_worker_id.val == "master"
}

///|
/// [execution_error ?loc state_id msg]
fn execution_error(
  loc? : @lib.Loc,
  state_id : @lib.Stateid,
  msg : @lib.Pp,
) -> Unit {
  @lib.Feedback::feedback(
    Message(@lib.FeedbackLevel::Error, loc, [], msg),
    id=state_id,
  )
}

// ---------------------------------------------------------------------------
// Debug printers

///|
/// [stm_debug]: STM debug mode (will trace every transaction).
pub let stm_debug : Ref[Bool] = Ref(false)

///|
/// [Spawned.process_id ()]
fn stm_process_id() -> String {
  let w = if @lib.Flags::async_proofs_is_worker() {
    @lib.async_proofs_worker_id.val
  } else {
    "master"
  }
  "0:" + w + ":0"
}

///|
fn stm_pr_err(s : String) -> Unit {
  eprintln(stm_process_id() + "] " + s)
}

///|
fn stm_pp_err(pp : @lib.Pp) -> Unit {
  eprintln(stm_process_id() + "] " + @lib.string_of_ppcmds(pp))
}

///|
fn stm_prerr_endline(s : () -> String) -> Unit {
  if stm_debug.val {
    stm_pr_err(s())
  }
}

///|
fn stm_pperr_endline(s : () -> @lib.Pp raise) -> Unit {
  if stm_debug.val {
    stm_pp_err(s() catch { _ => @lib.str("ERR") })
  }
}

///|
fn stm_prerr_debug(s : () -> String) -> Unit {
  if @lib.CDebug::get_flag(@lib.CDebug::misc()) {
    stm_pr_err(s())
  }
}

// ---------------------------------------------------------------------------
// Hooks

///|
/// [Hooks.state_computed]
let hook_state_computed : Ref[(Doc, @lib.Stateid, Bool) -> Unit raise] = Ref(fn(
  _doc,
  state_id,
  _in_cache,
) {
  @lib.Feedback::feedback(Processed, id=state_id)
})

///|
/// [Hooks.state_ready]
let hook_state_ready : Ref[(Doc, @lib.Stateid) -> Unit raise] = Ref(fn(_, _) {

})

///|
/// [Hooks.forward_feedback]
let hook_forward_feedback : Ref[(@lib.Feedback) -> Unit raise] = Ref(fn(fb) {
  @lib.Feedback::feedback(
    fb.contents,
    did=fb.doc_id,
    id=fb.span_id,
    route=fb.route,
  )
})

///|
/// [Hooks.unreachable_state]
let hook_unreachable_state : Ref[
  (Doc, @lib.Stateid, @vernac.FutureIExn) -> Unit raise,
] = Ref(fn(_, _, _) {  })

///|
/// [Hooks.document_add]
let hook_document_add : Ref[(@vernac.VernacControl, @lib.Stateid) -> Unit raise] = Ref(fn(
    _,
    _,
  ) {

  },
)

///|
/// [Hooks.document_edit]
let hook_document_edit : Ref[(@lib.Stateid) -> Unit raise] = Ref(fn(_) {  })

///|
/// [Hooks.sentence_exec]
let hook_sentence_exec : Ref[(@lib.Stateid) -> Unit raise] = Ref(fn(_) {  })
