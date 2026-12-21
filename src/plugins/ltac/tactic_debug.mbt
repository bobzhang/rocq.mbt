// Port of plugins/ltac/tactic_debug.ml: the Ltac debugger, and the Ltac
// call traces of errors.
//
// Deviations:
// * [ltac_trace_info : ltac_stack Exninfo.t] is replaced by
//   ltac_trace_info.mbt ([ltac_trace_get], [ltac_trace_iraise]):
//   [get_ltac_trace] reads the trace of the error itself, and is
//   registered with [@lib.CErrors::register_additional_error_info] in
//   [fn init]. The registered function cannot raise: an error raised while
//   printing the trace (an uncaught exception of the error printer
//   upstream, e.g. [Not_found] of [Tacenv.is_ltac_for_ml_tactic] or
//   [Failure "sep_last"] on an empty trace) aborts.
// * [explain_logic_error e] ([CErrors.print e]) prints no Ltac trace: the
//   info of the errors the debugger reports is never in [Exninfo]'s global
//   slot upstream ([ltac_trace_without_printing], ltac_trace_info.mbt).
// * [DebugHook] is src/vernac's debug_hook.mbt ([DebugAction],
//   [DebugAnswer], [DebugIntf]); [Comm.hook ()] on an unset interface
//   ([Option.get None], [Invalid_argument]) aborts. [failwith] in the
//   command loops raises the builtin [Failure(msg)].
// * No signals: [db_initialize] does not install the [SIGUSR1] handler
//   that sets the break flag ([set_break] is never called asynchronously).
// * [skip] holds OCaml's 63-bit [int] as an [Int64] ([RunCnt] carries an
//   [Int64]); [skipped] is an [Int].
// * [defer_output] takes a raising thunk ([() -> Pp raise], the deferred
//   printers call [Printer]/[Pptactic], which raise); the thunks are run
//   inside [NonLogical.make] when the queue is printed, where OCaml's
//   exceptions would also escape.
// * StepOver/StepOut compare stack frames physically ([==]): the frames
//   are tuples (not boxed values in MoonBit), so two frames are physically
//   equal here when their call kinds are physically equal and their
//   locations are equal.
// * The breakpoint set ([BPSet], ordered by offset then [String.compare])
//   and [bad_dirpaths] are only used for membership; they are
//   [@sorted_set.SortedSet]s in MoonBit's order.
// * [Id.of_string] (breakpoint file names, module paths of locations)
//   checks the identifier ([tdbg_id_of_string]), raising [UserError].
// * The answers submitted to the debugger hook are computed before the
//   hook is read ([(hook ()).submit_answer (Output (f ()))] evaluates the
//   argument first).
// * [Filename.dirname]/[basename]/[remove_extension]/[concat] are private
//   ports ([tdbg_dirname], ...); [Sys.file_exists] is the [file_exists] of
//   src/vernac's file system hook ([@vernac.get_file_system()]).
// * [Id.Map.bindings] (printed variables, [LtacConstrInterp] bindings) use
//   OCaml's [String.compare] order.
// * [cmd_to_str], [tac_loc], [print_loc], [print_loc_tac], [pr_call_kind],
//   [dump_stack], [dump_varmaps] (unused debugging helpers, disabled with
//   [@@@ocaml.warning "-32"] upstream) are not ported.
// * [explain_ltac_call_trace] and [extract_ltac_trace] (private upstream)
//   are public, for tests.

///|
fn prtac(x : GlobTacticExpr) -> @lib.Pp raise {
  let env = @library.Global::env()
  pr_glob_tactic(env, x)
}

///|
/// [debug_info]
#derive(Eq, Debug)
pub(all) enum DebugInfo {
  DebugOn(Int32)
  DebugOff
}

///|
/// [explain_logic_error e]: an exception handler. [Exninfo.info e] is
/// empty upstream (see ltac_trace_info.mbt): no Ltac trace is printed.
pub fn explain_logic_error(e : Error) -> @lib.Pp {
  ltac_trace_without_printing(() => @lib.CErrors::print(e))
}

///|
/// [explain_logic_error_no_anomaly e]: for use in the Ltac debugger: some
/// exceptions that are usually considered anomalies are acceptable because
/// they are caught later in the process that is being debugged.
pub fn explain_logic_error_no_anomaly(e : Error) -> @lib.Pp {
  ltac_trace_without_printing(() => @lib.CErrors::print_no_report(e))
}

// Breakpoints -----------------------------------------------------------------

///|
/// [breakpoint] ([dirpath], [offset]), as [(offset, dirpath)].
let tdbg_breakpoints : Ref[@sorted_set.SortedSet[(Int32, String)]] = Ref(
  @sorted_set.SortedSet::empty(),
)

///|
/// [Filename.is_dir_sep] (Unix).
fn tdbg_is_dir_sep(s : String, i : Int32) -> Bool {
  s[i] == '/'
}

///|
fn tdbg_sub(s : String, start : Int32, len : Int32) -> String {
  s.unsafe_substring(start~, end=start + len)
}

///|
/// [Filename.dirname] (Unix).
fn tdbg_dirname(name : String) -> String {
  if name == "" {
    return "."
  }
  let mut n = name.length() - 1
  while n >= 0 && tdbg_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return tdbg_sub(name, 0, 1)
  }
  while n >= 0 && !tdbg_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return "."
  }
  while n >= 0 && tdbg_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    tdbg_sub(name, 0, 1)
  } else {
    tdbg_sub(name, 0, n + 1)
  }
}

///|
/// [Filename.basename] (Unix).
fn tdbg_basename(name : String) -> String {
  if name == "" {
    return "."
  }
  let mut n = name.length() - 1
  while n >= 0 && tdbg_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    return tdbg_sub(name, 0, 1)
  }
  let p = n + 1
  while n >= 0 && !tdbg_is_dir_sep(name, n) {
    n = n - 1
  }
  if n < 0 {
    tdbg_sub(name, 0, p)
  } else {
    tdbg_sub(name, n + 1, p - n - 1)
  }
}

///|
/// [Filename.extension_len] (Unix).
fn tdbg_extension_len(name : String) -> Int32 {
  let mut i = name.length() - 1
  while i >= 0 && !tdbg_is_dir_sep(name, i) && name[i] != '.' {
    i = i - 1
  }
  if i < 0 || tdbg_is_dir_sep(name, i) {
    return 0
  }
  let i0 = i
  let mut j = i - 1
  while j >= 0 && !tdbg_is_dir_sep(name, j) && name[j] == '.' {
    j = j - 1
  }
  if j < 0 || tdbg_is_dir_sep(name, j) {
    0
  } else {
    name.length() - i0
  }
}

///|
/// [Filename.remove_extension]
fn tdbg_remove_extension(name : String) -> String {
  let l = tdbg_extension_len(name)
  if l == 0 {
    name
  } else {
    tdbg_sub(name, 0, name.length() - l)
  }
}

///|
/// [Filename.concat] (Unix).
fn tdbg_filename_concat(dirname : String, filename : String) -> String {
  let l = dirname.length()
  if l == 0 || tdbg_is_dir_sep(dirname, l - 1) {
    dirname + filename
  } else {
    dirname + "/" + filename
  }
}

///|
/// [Id.of_string s]: checks that [s] is a valid identifier.
fn tdbg_id_of_string(s : String) -> String raise {
  match @clib.Unicode::ident_refutation(s) {
    None => s
    Some((_, msg)) => @lib.user_err(@lib.str(msg))
  }
}

///|
/// [update_bpt fname offset opt]: add or remove a single breakpoint. Maps
/// the breakpoint from IDE format (absolute path name, offset) to (module
/// dirpath, offset). [opt]: true to add, false to remove.
fn tdbg_update_bpt(fname : String, offset : Int32, opt : Bool) -> Unit raise {
  let dp = if fname == "ToplevelInput" {
    // todo: or None?
    @kernel.DirPath::make(["Top"])
  } else {
    // find the DirPath matching the absolute pathname of the file
    let dirname = tdbg_dirname(fname)
    let basename = tdbg_basename(fname)
    let base_id = tdbg_id_of_string(tdbg_remove_extension(basename))
    // CUnix.physical_path_of_string is the identity
    let prefix = match @vernac.find_load_path(dirname) {
      Some(p) => p.logical().ids
      // Not_found (noncritical)
      None => []
    }
    @kernel.DirPath::make([..prefix, base_id])
  }
  let dirpath = dp.to_string_ocaml()
  let bp = (offset, dirpath)
  if opt {
    tdbg_breakpoints.val = tdbg_breakpoints.val.insert(bp)
  } else {
    tdbg_breakpoints.val = tdbg_breakpoints.val.remove(bp)
  }
}

///|
/// [upd_bpts updates]
fn tdbg_upd_bpts(updates : Array[((String, Int32), Bool)]) -> Unit raise {
  for op in updates {
    let ((file, offset), opt) = op
    tdbg_update_bpt(file, offset, opt)
  }
}

// Debugger state --------------------------------------------------------------

///|
/// [debugger_state]
priv struct TdbgDebuggerState {
  /// location of next code to execute, is not in stack
  mut cur_loc : @lib.Loc?
  /// yields the call stack
  mut stack : @list.List[(String, @lib.Loc?)]
  /// variable value maps for each stack frame
  mut varmaps : @list.List[@sorted_map.SortedMap[String, @pretyping.Val]]
}

///|
let tdbg_debugger_state : TdbgDebuggerState = {
  cur_loc: None,
  stack: @list.List([]),
  varmaps: @list.List([]),
}

///|
/// [get_stack ()]
fn tdbg_get_stack() -> @list.List[(String?, @lib.Loc?)] {
  let mut s = tdbg_debugger_state.stack
  let mut prev_loc = tdbg_debugger_state.cur_loc
  let mut res : @list.List[(String?, @lib.Loc?)] = @list.List([])
  while true {
    match s {
      More((tacn, loc), tail=tl) => {
        res = res.prepend((Some(tacn), prev_loc))
        prev_loc = loc
        s = tl
      }
      Empty => {
        res = res.prepend((None, prev_loc))
        break
      }
    }
  }
  res.rev()
}

///|
let tdbg_bad_dirpaths : Ref[@sorted_set.SortedSet[@kernel.DirPath]] = Ref(
  @sorted_set.SortedSet::empty(),
)

///|
/// [cvt_loc loc]
fn tdbg_cvt_loc(loc : @lib.Loc?) -> (String, Array[Int32])? raise {
  match loc {
    Some({ fname: ToplevelInput, bp, ep, .. }) =>
      Some(("ToplevelInput", [bp, ep]))
    Some({ fname: InFile(dirpath=None, file~), bp, ep, .. }) =>
      Some((file, [bp, ep])) // for Load command
    Some({ fname: InFile(dirpath=Some(dirpath), ..), bp, ep, .. }) => {
      // String.split_on_char '.', reversed into an (innermost-first)
      // OCaml dirpath; MoonBit's DirPath is outermost-first.
      let ids = []
      for i in dirpath.split(".") {
        ids.push(tdbg_id_of_string(i.to_owned()))
      }
      let dirpath = @kernel.DirPath::make(ids)
      let pfx = if ids.length() == 0 {
        abort("Failure: tl")
      } else {
        @kernel.DirPath::make(ids[0:ids.length() - 1].to_owned())
      }
      let paths = @vernac.find_with_logical_path(pfx)
      let basename = if ids.length() > 0 {
        ids[ids.length() - 1] + ".v"
      } else {
        ""
      }
      let vs_files = paths.map(p => tdbg_filename_concat(p.physical(), basename))
      let fs = @vernac.get_file_system()
      let filtered = vs_files.filter(p => (fs.file_exists)(p))
      match filtered {
        Empty => {
          // todo: maybe tweak this later to allow showing a popup dialog in
          // the GUI
          if !tdbg_bad_dirpaths.val.contains(dirpath) {
            tdbg_bad_dirpaths.val = tdbg_bad_dirpaths.val.insert(dirpath)
            let msg = @lib.fnl() +
              @lib.str("Unable to locate source code for module ") +
              @lib.str(dirpath.to_string_ocaml())
            let msg = if vs_files.is_empty() {
              msg
            } else {
              vs_files.fold(init=msg + @lib.str(" in:"), (msg, f) => {
                msg + @lib.fnl() + @lib.str(f)
              })
            }
            @lib.Feedback::msg_warning(msg)
          }
          None
        }
        More(f, tail=Empty) => Some((f, [bp, ep]))
        More(f, ..) => {
          if !tdbg_bad_dirpaths.val.contains(dirpath) {
            tdbg_bad_dirpaths.val = tdbg_bad_dirpaths.val.insert(dirpath)
            let msg = @lib.fnl() +
              @lib.str("Multiple files found matching module ") +
              @lib.str(dirpath.to_string_ocaml()) +
              @lib.str(":")
            let msg = vs_files.fold(init=msg, (msg, f) => {
              msg + @lib.fnl() + @lib.str(f)
            })
            @lib.Feedback::msg_warning(msg)
          }
          // be arbitrary unless we can tell which file was loaded
          Some((f, [bp, ep]))
        }
      }
    }
    None => None // nothing to highlight, e.g. not in a .v file
  }
}

///|
/// [String.rindex s c]; [None] for [Not_found].
fn tdbg_rindex(s : String, c : UInt16) -> Int32? {
  let mut i = s.length() - 1
  while i >= 0 {
    if s[i] == c {
      return Some(i)
    }
    i = i - 1
  }
  None
}

///|
/// [format_frame text loc]
fn tdbg_format_frame(text : String, loc : @lib.Loc?) -> String raise {
  match loc {
    Some({ fname: InFile(dirpath=Some(dp), ..), line_nb, .. }) => {
      let dplen = dp.length()
      let lastdot = match tdbg_rindex(dp, '.') {
        Some(i) => i
        None => return text // Not_found
      }
      let file = tdbg_sub(dp, lastdot + 1, dplen - (lastdot + 1))
      let module_name = tdbg_sub(dp, 0, lastdot)
      let routine = if !text.has_prefix(dp) {
        // try text as a kername
        text
      } else {
        let knlen = text.length()
        match tdbg_rindex(text, '.') {
          Some(lastdot) => tdbg_sub(text, lastdot + 1, knlen - (lastdot + 1))
          None => text
        }
      }
      "\{routine}:\{line_nb}, \{file}  (\{module_name})"
    }
    Some({ fname: ToplevelInput, line_nb, .. }) => {
      let items = text.split(".").map(s => s.to_owned()).to_array()
      // List.nth items 1 / List.hd items: [Failure "nth"] is not caught
      if items.length() < 2 {
        raise Failure("nth")
      }
      "\{items[1]}:\{line_nb}, \{items[0]}"
    }
    _ => text
  }
}

///|
/// [format_stack s]
fn tdbg_format_stack(
  s : @list.List[(String?, @lib.Loc?)],
) -> Array[(String, (String, Array[Int32])?)] raise {
  let res = []
  for frame in s {
    let (tac, loc) = frame
    let floc = tdbg_cvt_loc(loc)
    match tac {
      Some(tacn) => {
        let tacn = if loc is None {
          tacn + " (no location)"
        } else {
          tdbg_format_frame(tacn, loc)
        }
        res.push((tacn, floc))
      }
      None =>
        match loc {
          Some({ line_nb, .. }) => res.push((":" + line_nb.to_string(), floc))
          None => res.push((": (no location)", floc))
        }
    }
  }
  res
}

///|
/// [Id.Map.bindings m], in OCaml's [String.compare] order.
fn[V] tdbg_id_map_bindings(
  m : @sorted_map.SortedMap[String, V],
) -> Array[(String, V)] {
  let res = []
  for k, v in m {
    res.push((k, v))
  }
  res.sort_by((a, b) => @clib.CString::compare(a.0, b.0))
  res
}

///|
/// [get_vars framenum]
fn tdbg_get_vars(framenum : Int32) -> Array[(String, @lib.Pp)] raise {
  // List.nth: [Failure "nth"] / [Invalid_argument "List.nth"]
  if framenum < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  let vars = match tdbg_debugger_state.varmaps.nth(framenum) {
    Some(v) => v
    None => raise Failure("nth")
  }
  let res = []
  for b in tdbg_id_map_bindings(vars) {
    let (id, v) = b
    let env = @library.Global::env()
    res.push((id, pr_value(env, @engine.EvarMap::from_env(env), LevelSome, v)))
  }
  res
}

///|
let tdbg_action : Ref[@vernac.DebugAction] = Ref(StepOver)

///|
/// causes the debugger to stop at the next step
let tdbg_break : Ref[Bool] = Ref(false)

///|
fn tdbg_get_break() -> Bool {
  tdbg_break.val
}

///|
fn tdbg_set_break(b : Bool) -> Unit {
  tdbg_break.val = b
}

// Communications with the outside world ([Comm]) -------------------------------

///|
/// [Comm.hook ()]
fn tdbg_hook() -> @vernac.DebugIntf {
  match @vernac.DebugIntf::get() {
    Some(h) => h
    None => abort("Invalid_argument: option is None (Tactic_debug.Comm.hook)")
  }
}

///|
/// [Comm.init ()]
// TODO: ideally we would check that the debugger hooks are correctly set,
// however we don't do this yet as debugger initialization is
// unconditionally done for example in coqc. Improving this would require
// some tweaks in tacinterp which are out of scope for the current
// refactoring.
fn tdbg_comm_init() -> Unit raise {
  match @vernac.DebugIntf::get() {
    Some(intf) =>
      if intf.is_terminal {
        tdbg_action.val = StepIn
      } else {
        tdbg_set_break(false)
        tdbg_breakpoints.val = @sorted_set.SortedSet::empty()
        (tdbg_hook().submit_answer)(Init)
        while true {
          let cmd = (tdbg_hook().read_cmd)()
          let continue_ = match cmd {
            UpdBpts(updates) => {
              tdbg_upd_bpts(updates)
              true
            }
            Configd => {
              tdbg_action.val = Continue
              false
            }
            _ => raise Failure("Action type not allowed")
          }
          if !continue_ {
            break
          }
        }
      }
    None => ()
    // CErrors.user_err
    //   (Pp.str "Your user interface does not support the Ltac debugger.")
  }
}

///|
fn tdbg_comm_prompt(g : @lib.Pp) -> @engine.NonLogical[Unit] {
  @engine.NonLogical::make(() => (tdbg_hook().submit_answer)(Prompt(g)))
}

///|
fn tdbg_comm_goal(g : @lib.Pp) -> @engine.NonLogical[Unit] {
  @engine.NonLogical::make(() => (tdbg_hook().submit_answer)(Goal(g)))
}

///|
fn tdbg_comm_output(g : @lib.Pp) -> @engine.NonLogical[Unit] {
  @engine.NonLogical::make(() => (tdbg_hook().submit_answer)(Output(g)))
}

///|
/// routines for deferring output; output is sent only if the debugger
/// stops at the next step
let tdbg_out_queue : Array[() -> @lib.Pp raise] = []

///|
/// [defer_output f]: prints a message only if the debugger stops at the
/// next step.
pub fn defer_output(f : () -> @lib.Pp raise) -> @engine.NonLogical[Unit] {
  @engine.NonLogical::make(() => tdbg_out_queue.push(f))
}

///|
fn tdbg_print_deferred() -> @engine.NonLogical[Unit] {
  @engine.NonLogical::make(() => {
    while !tdbg_out_queue.is_empty() {
      let f = tdbg_out_queue.remove(0)
      // the answer is computed before [hook ()] is read
      let answer : @vernac.DebugAnswer = Output(f())
      (tdbg_hook().submit_answer)(answer)
    }
  })
}

///|
fn tdbg_clear_queue() -> @engine.NonLogical[Unit] {
  @engine.NonLogical::make(() => tdbg_out_queue.clear())
}

///|
fn tdbg_is_terminal() -> Bool {
  tdbg_hook().is_terminal
}

///|
/// [Comm.read]
let tdbg_comm_read : @engine.NonLogical[@vernac.DebugAction] = @engine.NonLogical::make(() => {
    while true {
      let cmd = (tdbg_hook().read_cmd)()
      match cmd {
        Ignore => continue
        UpdBpts(updates) => {
          tdbg_upd_bpts(updates)
          continue
        }
        GetStack => {
          let answer : @vernac.DebugAnswer = Stack(
            tdbg_format_stack(tdbg_get_stack()),
          )
          (tdbg_hook().submit_answer)(answer)
          continue
        }
        GetVars(framenum) => {
          let answer : @vernac.DebugAnswer = Vars(tdbg_get_vars(framenum))
          (tdbg_hook().submit_answer)(answer)
          continue
        }
        _ => {
          tdbg_action.val = cmd
          return cmd
        }
      }
    }
    abort("unreachable")
  },
)

// Prints the goal -------------------------------------------------------------

///|
fn tdbg_db_pr_goal1(gl : @engine.Goal) -> @lib.Pp raise {
  let env = gl.env()
  let sigma = gl.sigma()
  let concl = gl.concl()
  let penv = @engine.Internal::print_named_context(env, sigma)
  let pc = @printing.pr_econstr_env(env, sigma, concl)
  @lib.str("  ") +
  @lib.hv(
    0,
    penv +
    @lib.fnl() +
    @lib.str("============================") +
    @lib.fnl() +
    @lib.str(" ") +
    pc,
  ) +
  @lib.fnl() +
  @lib.fnl()
}

///|
/// [db_pr_goal]
fn tdbg_db_pr_goal() -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.Goal::goals(), gl => {
    @engine.tcl_bind(@engine.tac_list_map(x => x, gl), gls => {
      let docs = []
      for g in gls {
        docs.push(tdbg_db_pr_goal1(g))
      }
      let pg = @lib.str(@clib.CString::plural(gls.length(), "Goal")) +
        @lib.str(":") +
        @lib.fnl() +
        @lib.seq(docs[:])
      @engine.tcl_lift(tdbg_comm_goal(pg))
    })
  })
}

///|
/// [help ()]: prints the commands.
fn tdbg_help() -> @engine.NonLogical[Unit] {
  tdbg_comm_output(
    @lib.str("Commands: <Enter> = Step") +
    @lib.fnl() +
    @lib.str("          h/? = Help") +
    @lib.fnl() +
    @lib.str("          r <num> = Run <num> times") +
    @lib.fnl() +
    @lib.str("          r <string> = Run up to next idtac <string>") +
    @lib.fnl() +
    @lib.str("          s = Skip") +
    @lib.fnl() +
    @lib.str("          x = Exit"),
  )
}

///|
/// [cvt_stack stack]
fn tdbg_cvt_stack(stack : LtacStack) -> @list.List[(String, @lib.Loc?)] {
  stack.map(k => {
    let (loc, k) = k
    // todo: compare to explain_ltac_call_trace below
    match k {
      LtacNameCall(l) => (l.to_string(), loc)
      // LtacMLCall should not even show the stack frame, but profiling may
      // need it
      LtacMLCall(_) => ("??? LtacMLCall", loc)
      // LtacNotationCall should not even show the stack frame, but profiling
      // may need it
      LtacNotationCall(_) => ("??? LtacNotationCall", loc)
      LtacAtomCall(_) => ("??? LtacAtomCall", loc) // not found in stack
      LtacVarCall(kn, _, _) => {
        let fn_name = match kn {
          Some(kn) => kn.to_string()
          None => "" // anonymous function
        }
        (fn_name, loc)
      }
      LtacConstrInterp(_, _, _, _) => ("", loc)
    }
  })
}

// Trace chunks ----------------------------------------------------------------

///|
/// Each list entry contains multiple trace frames.
let tdbg_trace_chunks : Ref[@list.List[LtacTrace]] = Ref(
  @list.List([(@list.List([]), @list.List([]))]),
)

///|
/// [push_chunk trace]: push a trace chunk (multiple frames) onto the trace
/// chunk stack.
pub fn push_chunk(trace : LtacTrace) -> Unit {
  tdbg_trace_chunks.val = tdbg_trace_chunks.val.prepend(trace)
}

///|
/// [pop_chunk ()]: pop a trace chunk from the trace chunk stack.
pub fn pop_chunk() -> Unit {
  match tdbg_trace_chunks.val {
    More(_, tail~) => tdbg_trace_chunks.val = tail
    Empty => abort("Failure: tl (Tactic_debug.pop_chunk)")
  }
}

///|
/// previous stopping point in debugger
let tdbg_prev_stack : Ref[LtacStack?] = Ref(Some(@list.List([])))

///|
let tdbg_prev_trace_chunks : Ref[@list.List[LtacTrace]] = Ref(
  @list.List([(@list.List([]), @list.List([]))]),
)

///|
/// [save_loc tac varmap trace]
fn tdbg_save_loc(
  tac : GlobTacticExpr,
  varmap : @sorted_map.SortedMap[String, @pretyping.Val],
  trace : LtacTrace?,
) -> Unit {
  let (stack, varmaps) = match trace {
    Some((stack, varmaps)) => (stack, varmaps)
    None => (@list.List([]), @list.List([]))
  }
  tdbg_debugger_state.cur_loc = tac.loc
  let (pstack, pvars) = tdbg_trace_chunks.val
    .to_array()
    .rev_fold(init=(@list.List([]), @list.List([])), (acc, sv) => {
      let (os, ov) = acc
      let (s, v) = sv
      (s.concat(os), v.concat(ov))
    })
  tdbg_debugger_state.stack = tdbg_cvt_stack(stack.concat(pstack))
  tdbg_debugger_state.varmaps = varmaps.concat(pvars).prepend(varmap)
}

///|
/// [goal_com tac varmap trace]: prints the goal and the command to be
/// executed.
fn tdbg_goal_com(
  tac : GlobTacticExpr,
  varmap : @sorted_map.SortedMap[String, @pretyping.Val],
  trace : LtacTrace?,
) -> @engine.Tactic[Unit] raise {
  tdbg_save_loc(tac, varmap, trace)
  let second = if tdbg_is_terminal() || tdbg_debugger_state.cur_loc is None {
    @engine.tcl_lift(
      tdbg_comm_output(@lib.str("Going to execute:") + @lib.fnl() + prtac(tac)),
    )
  } else {
    @engine.tcl_lift(@engine.NonLogical::return_(()))
  }
  @engine.tcl_then(tdbg_db_pr_goal(), second)
}

// [run (new_ref _)] gives us a ref shared among [NonLogical.t] expressions.
// It avoids parameterizing everything over a reference.

///|
let tdbg_skipped : Ref[Int32] = Ref(0)

///|
let tdbg_skip : Ref[Int64] = Ref(0L)

///|
let tdbg_idtac_breakpt : Ref[String?] = Ref(None)

///|
let tdbg_idtac_bpt_stop : Ref[Bool] = Ref(false)

///|
let tdbg_batch : Ref[Bool] = Ref(false)

///|
fn init_tactic_debug_1() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Ltac", "Batch", "Debug"],
    optread: () => tdbg_batch.val,
    optwrite: x => tdbg_batch.val = x,
  }) catch {
    e =>
      abort(
        "Tactic_debug: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [db_initialize is_tac]: (re-)initializes the debugger. [is_tac] controls
/// whether to set the action.
pub fn db_initialize(is_tac : Bool) -> @engine.NonLogical[Unit] {
  // Sys.set_signal Sys.sigusr1: no signals (see the header)
  let x = @engine.NonLogical::seq(
    @engine.NonLogical::assign(tdbg_skip, 0L),
    @engine.NonLogical::seq(
      @engine.NonLogical::assign(tdbg_skipped, 0),
      @engine.NonLogical::assign(tdbg_idtac_breakpt, None),
    ),
  )
  if is_tac {
    tdbg_idtac_bpt_stop.val = false
    @engine.NonLogical::seq(@engine.NonLogical::make(tdbg_comm_init), x)
  } else {
    x
  }
}

///|
/// [print_run_ctr print]: prints the run counter.
fn tdbg_print_run_ctr(print : Bool) -> @engine.NonLogical[Unit] {
  if print {
    @engine.NonLogical::seq(
      @engine.NonLogical::bind(@engine.NonLogical::deref(tdbg_skipped), skipped => {
        tdbg_comm_output(
          @lib.str("Executed expressions: ") + @lib.int(skipped) + @lib.fnl(),
        )
      }),
      @engine.NonLogical::bind(@engine.NonLogical::deref(tdbg_skipped), x => {
        @engine.NonLogical::assign(tdbg_skipped, x + 1)
      }),
    )
  } else {
    @engine.NonLogical::return_(())
  }
}

///|
/// [prompt level]: prints the prompt.
fn tdbg_prompt(level : Int32) -> @engine.NonLogical[DebugInfo] {
  let runnoprint = tdbg_print_run_ctr(false)
  let nl = if tdbg_batch.val { "\n" } else { "" }
  let rest = if tdbg_batch.val && tdbg_is_terminal() {
    @engine.NonLogical::return_(DebugOn(level + 1))
  } else {
    let exit = @engine.NonLogical::seq(
      @engine.NonLogical::assign(tdbg_skip, 0L),
      @engine.NonLogical::seq(
        @engine.NonLogical::assign(tdbg_skipped, 0),
        @engine.NonLogical::raise_(@lib.Break),
      ),
    )
    @engine.NonLogical::bind(tdbg_comm_read, inst => {
      match inst {
        Continue | StepIn | StepOver | StepOut =>
          @engine.NonLogical::return_(DebugOn(level + 1))
        Skip => @engine.NonLogical::return_(DebugOff)
        Interrupt =>
          // todo: why the \b?
          @engine.NonLogical::seq(@engine.NonLogical::print_char('\b'), exit)
        Help => @engine.NonLogical::seq(tdbg_help(), tdbg_prompt(level))
        UpdBpts(_) => raise Failure("UpdBpts") // handled in init() loop
        Configd => raise Failure("Configd") // handled in init() loop
        GetStack => raise Failure("GetStack") // handled in read() loop
        GetVars(_) => raise Failure("GetVars") // handled in read() loop
        RunCnt(num) =>
          @engine.NonLogical::seq(
            @engine.NonLogical::assign(tdbg_skip, num),
            @engine.NonLogical::seq(
              @engine.NonLogical::assign(tdbg_skipped, 0),
              @engine.NonLogical::seq(
                runnoprint,
                @engine.NonLogical::return_(DebugOn(level + 1)),
              ),
            ),
          )
        RunBreakpoint(s) =>
          // todo: look in Continue?
          @engine.NonLogical::seq(
            @engine.NonLogical::assign(tdbg_idtac_breakpt, Some(s)),
            @engine.NonLogical::seq(
              runnoprint,
              @engine.NonLogical::return_(DebugOn(level + 1)),
            ),
          )
        Command(_) => raise Failure("Command") // not possible
        Failed => tdbg_prompt(level)
        Ignore => raise Failure("Ignore") // not possible
      }
    })
  }
  // OCaml evaluates the operands of [>>] right to left: [rest] (which
  // queries the hook) is built before the prompt.
  let pr = @engine.NonLogical::seq(
    tdbg_print_deferred(),
    tdbg_comm_prompt(
      @lib.tag(
        "message.prompt",
        @lib.fnl() +
        @lib.str("TcDebug (") +
        @lib.int(level) +
        @lib.str(") > " + nl),
      ),
    ),
  )
  @engine.NonLogical::seq(pr, rest)
}

///|
/// [at_breakpoint tac]
fn tdbg_at_breakpoint(tac : GlobTacticExpr) -> Bool {
  let check_bpt = (dirpath : String, offset : Int32) => {
    tdbg_breakpoints.val.contains((offset, dirpath))
  }
  match tac.loc {
    Some({ fname: InFile(dirpath=Some(dirpath), ..), bp, .. }) =>
      check_bpt(dirpath, bp)
    Some({ fname: ToplevelInput, bp, .. }) => check_bpt("Top", bp)
    _ => false
  }
}

///|
/// Physical equality of two stack frames (see the header).
fn tdbg_frame_eq(
  f1 : (@lib.Loc?, LtacCallKind),
  f2 : (@lib.Loc?, LtacCallKind),
) -> Bool {
  physical_equal(f1.1, f2.1) && f1.0 == f2.0
}

///|
/// [stacks_info stack p_stack]
fn tdbg_stacks_info(
  stack : LtacStack?,
  p_stack : LtacStack?,
) -> (Array[(@lib.Loc?, LtacCallKind)], Array[(@lib.Loc?, LtacCallKind)]) {
  // performance impact?
  let st = []
  for x in stack.unwrap_or(@list.List([])) {
    st.push(x)
  }
  for chunk in tdbg_trace_chunks.val {
    for x in chunk.0 {
      st.push(x)
    }
  }
  let st_prev = []
  for x in p_stack.unwrap_or(@list.List([])) {
    st_prev.push(x)
  }
  for chunk in tdbg_prev_trace_chunks.val {
    for x in chunk.0 {
      st_prev.push(x)
    }
  }
  (st, st_prev)
}

///|
/// [debug_prompt lev tac f lfun trace]: prints the state and waits for an
/// instruction.
// spiwack: the only reason why we need to take the continuation [f] as an
// argument rather than returning the new level directly seems to be that
// [f] is wrapped in with "explain_logic_error". I don't think it serves any
// purpose in the current design, so we could just drop that.
pub fn[A] debug_prompt(
  lev : Int32,
  tac : GlobTacticExpr,
  f : (DebugInfo) -> @engine.Tactic[A] raise,
  varmap : @sorted_map.SortedMap[String, @pretyping.Val],
  trace : LtacTrace?,
) -> @engine.Tactic[A] raise {
  // trace omits the currently-running tactic, so add separately
  let stack = match trace {
    Some((stack, _)) => Some(stack)
    None => None
  }
  let runprint = tdbg_print_run_ctr(true)
  // What to print and to do next
  let newlevel = @engine.tcl_bind(
    @engine.tcl_lift(@engine.NonLogical::deref(tdbg_skip)),
    s => {
      let stop_here = () => {
        tdbg_prev_stack.val = stack
        tdbg_prev_trace_chunks.val = tdbg_trace_chunks.val
        let p = @engine.tcl_lift(tdbg_prompt(lev))
        @engine.tcl_then(tdbg_goal_com(tac, varmap, trace), p)
      }
      let p_stack = tdbg_prev_stack.val
      if tdbg_action.val == Continue && tdbg_at_breakpoint(tac) {
        // todo: skip := 0
        stop_here()
      } else if tdbg_get_break() {
        tdbg_set_break(false)
        stop_here()
      } else if s == 1L {
        @engine.tcl_bind(
          @engine.tcl_lift(
            @engine.NonLogical::seq(
              @engine.NonLogical::assign(tdbg_skip, 0L),
              runprint,
            ),
          ),
          _ => stop_here(),
        )
      } else if s > 0L {
        @engine.tcl_lift(
          @engine.NonLogical::seq(
            @engine.NonLogical::assign(tdbg_skip, s - 1L),
            @engine.NonLogical::seq(
              runprint,
              @engine.NonLogical::bind(@engine.NonLogical::deref(tdbg_skip), new_skip => {
                @engine.NonLogical::seq(
                  if new_skip == 0L {
                    @engine.NonLogical::assign(tdbg_skipped, 0)
                  } else {
                    @engine.NonLogical::return_(())
                  },
                  @engine.NonLogical::return_(DebugOn(lev + 1)),
                )
              }),
            ),
          ),
        )
      } else if tdbg_idtac_bpt_stop.val {
        tdbg_idtac_bpt_stop.val = false
        stop_here()
      } else {
        @engine.tcl_bind(
          @engine.tcl_lift(@engine.NonLogical::deref(tdbg_idtac_breakpt)),
          idtac_breakpt => {
            if idtac_breakpt is Some(_) {
              @engine.tcl_lift(
                @engine.NonLogical::seq(
                  runprint,
                  @engine.NonLogical::return_(DebugOn(lev + 1)),
                ),
              )
            } else {
              let stop = match tdbg_action.val {
                Continue => false
                StepIn => true
                StepOver => {
                  let (st, st_prev) = tdbg_stacks_info(stack, p_stack)
                  let l_cur = st.length()
                  let l_prev = st_prev.length()
                  if l_cur == 0 || l_cur < l_prev {
                    true // stepped out
                  } else if l_prev == 0 {
                    // && l_cur > 0
                    false
                  } else {
                    let peq = tdbg_frame_eq(st[l_cur - l_prev], st_prev[0])
                    (l_cur > l_prev && !peq) || // stepped out
                    (l_cur == l_prev && peq) // stepped over
                  }
                }
                StepOut => {
                  let (st, st_prev) = tdbg_stacks_info(stack, p_stack)
                  let l_cur = st.length()
                  let l_prev = st_prev.length()
                  if l_cur < l_prev {
                    true
                  } else if l_prev == 0 {
                    false
                  } else {
                    !tdbg_frame_eq(st[l_cur - l_prev], st_prev[0])
                  }
                }
                Skip | RunCnt(_) | RunBreakpoint(_) => false // handled elsewhere
                _ => raise Failure("action op")
              }
              if stop {
                stop_here()
              } else {
                @engine.tcl_lift(
                  @engine.NonLogical::seq(
                    tdbg_clear_queue(),
                    @engine.NonLogical::return_(DebugOn(lev + 1)),
                  ),
                )
              }
            }
          },
        )
      }
    },
  )
  @engine.tcl_bind(newlevel, newlevel => {
    // What to execute
    @engine.tcl_or(f(newlevel), reraise => {
      @engine.tcl_then(
        @engine.tcl_lift(
          @engine.NonLogical::seq(
            @engine.NonLogical::assign(tdbg_skip, 0L),
            @engine.NonLogical::seq(
              @engine.NonLogical::assign(tdbg_skipped, 0),
              defer_output(() => {
                @lib.str("Level ") +
                @lib.int(lev) +
                @lib.str(": ") +
                explain_logic_error(reraise)
              }),
            ),
          ),
        ),
        @engine.tcl_zero(reraise),
      )
    })
  })
}

///|
/// [is_debug db]
fn tdbg_is_debug(db : DebugInfo) -> @engine.NonLogical[Bool] {
  @engine.NonLogical::bind(@engine.NonLogical::deref(tdbg_idtac_breakpt), idtac_breakpt => {
    match (db, idtac_breakpt) {
      (DebugOff, _) => @engine.NonLogical::return_(false)
      (_, Some(_)) => @engine.NonLogical::return_(false)
      _ =>
        @engine.NonLogical::bind(@engine.NonLogical::deref(tdbg_skip), skip => {
          @engine.NonLogical::return_(skip == 0L)
        })
    }
  })
}

///|
/// [db_constr debug env sigma c]: prints a constr.
pub fn db_constr(
  debug : DebugInfo,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @engine.NonLogical[Unit] {
  @engine.NonLogical::bind(tdbg_is_debug(debug), db => {
    if db {
      defer_output(() => {
        @lib.str("Evaluated term: ") + @printing.pr_econstr_env(env, sigma, c)
      })
    } else {
      @engine.NonLogical::return_(())
    }
  })
}

///|
/// [is_breakpoint brkname s]
fn tdbg_is_breakpoint(
  brkname : String?,
  s : @list.List[MessageToken[@lib.CAst[String]]],
) -> Bool {
  match (brkname, s) {
    (Some(s), More(MsgString(s1), ..)) => s == s1
    _ => false
  }
}

///|
/// [db_breakpoint debug s]: check for/process idtac breakpoint.
pub fn db_breakpoint(
  debug : DebugInfo,
  s : @list.List[MessageToken[@lib.CAst[String]]],
) -> @engine.NonLogical[Unit] {
  @engine.NonLogical::bind(@engine.NonLogical::deref(tdbg_idtac_breakpt), opt_breakpoint => {
    match debug {
      DebugOn(_) if !s.is_empty() && tdbg_is_breakpoint(opt_breakpoint, s) => {
        tdbg_idtac_bpt_stop.val = true
        @engine.NonLogical::assign(tdbg_idtac_breakpt, None)
      }
      _ => @engine.NonLogical::return_(())
    }
  })
}

// Extracting traces -------------------------------------------------------------

///|
/// [is_defined_ltac trace]
fn tdbg_is_defined_ltac(trace : LtacStack) -> Bool raise {
  for frame in trace.rev() {
    match frame.1 {
      LtacNameCall(f) => return !is_ltac_for_ml_tactic(f)
      LtacNotationCall(_) => return true
      LtacAtomCall(_) => return false
      _ => continue
    }
  }
  false
}

///|
/// [pr_call ck] of [explain_ltac_call_trace].
fn tdbg_pr_call(ck : LtacCallKind) -> @lib.Pp raise {
  match ck {
    LtacNotationCall(kn) => @lib.quote(pr_alias_key(kn))
    LtacNameCall(cst) => @lib.quote(pr_ltac_constant(cst))
    LtacMLCall(t) => @lib.quote(prtac(t))
    LtacVarCall(_, id, t) => {
      let pt = prtac(t)
      @lib.quote(@lib.str(id)) + @lib.strbrk(" (bound to ") + pt + @lib.str(")")
    }
    LtacAtomCall(te) => @lib.quote(prtac(@lib.CAst::make(TacAtom(te))))
    LtacConstrInterp(env, sigma, c, { ltac_constrs: vars, .. }) => {
      let with_ = if !vars.is_empty() {
        let bindings = tdbg_id_map_bindings(vars).rev()
        @lib.strbrk(" (with ") +
        prlist_with_sep_r(
          @lib.pr_comma,
          (b : (String, (@list.List[String], @kernel.Constr))) => {
            let (id, c) = b
            @lib.str(id) +
            @lib.str(":=") +
            @printing.pr_lconstr_under_binders_env(env, sigma, c)
          },
          @list.List(bindings),
        ) +
        @lib.str(")")
      } else {
        @lib.mt()
      }
      @lib.quote(@printing.pr_glob_constr_env(env, sigma, c)) + with_
    }
  }
}

///|
/// [explain_ltac_call_trace last trace]
pub fn explain_ltac_call_trace(
  last : LtacCallKind,
  trace : LtacStack,
) -> @lib.Pp raise {
  let calls = trace.rev_map(x => x.1).prepend(last)
  match calls {
    Empty => @lib.mt()
    More(a, tail=Empty) =>
      @lib.hov(
        0,
        @lib.str("Ltac call to ") + tdbg_pr_call(a) + @lib.str(" failed."),
      )
    _ => {
      let kind_of_last_call = match calls.last() {
        Some(LtacConstrInterp(_, _, _, _)) => ", last term evaluation failed."
        _ => ", last call failed."
      }
      @lib.hov(
        0,
        @lib.str("In nested Ltac calls to ") +
        prlist_sep_lastsep_r(
          true,
          @lib.pr_comma,
          () => @lib.str(" and") + @lib.spc(),
          tdbg_pr_call,
          calls,
        ) +
        @lib.strbrk(kind_of_last_call),
      )
    }
  }
}

///|
/// [skip_extensions trace]
fn tdbg_skip_extensions(trace : LtacStack) -> LtacStack {
  // aux on the reversed trace
  let l = trace.rev().to_array()
  let res = []
  let mut i = 0
  while i < l.length() {
    match (l[i], l.get(i + 1)) {
      ((_, LtacNotationCall(_)) as tac, Some((_, LtacMLCall(_)))) => {
        // Case of an ML defined tactic with entry of the form <<"foo" args>>
        // see tacextend.mlp
        res.push(tac)
        i = i + 2
      }
      (t, _) => {
        res.push(t)
        i = i + 1
      }
    }
  }
  @list.List(res).rev()
}

///|
/// [extract_ltac_trace trace]
pub fn extract_ltac_trace(trace : LtacStack) -> @lib.Pp raise {
  let trace = tdbg_skip_extensions(trace)
  // List.sep_last
  let arr = trace.to_array()
  if arr.is_empty() {
    raise Failure("sep_last")
  }
  let (_, c) = arr[arr.length() - 1]
  let tail = @list.List(arr[0:arr.length() - 1].to_owned())
  if tdbg_is_defined_ltac(trace) {
    // We entered a user-defined tactic, we display the trace with location
    // of the call
    @lib.hov(0, explain_ltac_call_trace(c, tail) + @lib.fnl())
  } else {
    @lib.mt()
  }
}

///|
/// [get_ltac_trace info]
fn tdbg_get_ltac_trace(e : Error) -> @lib.Pp? {
  match ltac_trace_get_printed(e) {
    None => None
    Some(trace) =>
      Some(
        extract_ltac_trace(trace) catch {
          err =>
            abort(
              "Uncaught exception in the Ltac trace printer: " +
              @lib.string_of_ppcmds(@lib.CErrors::print(err)),
            )
        },
      )
  }
}

///|
fn init_tactic_debug_2() -> Unit {
  @lib.CErrors::register_additional_error_info(tdbg_get_ltac_trace)
}
