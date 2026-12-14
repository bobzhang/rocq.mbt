// Port of toplevel/coqtop.ml: generic support for Rocq executables and
// specific support for the rocq repl executable.
//
// Deviations:
// - [('a, 'b) custom_toplevel] is the generic record [CustomToplevel[A, B]].
// - [let () = at_exit flush_all] is registered by [start_coq].
// - Not upstream: [coqtop_init] enables the compilation from source of the
//   libraries required interactively whose .vo file does not exist
//   ([enable_dependency_compilation], ccompile.mbt; PORTING.md, Toplevel).
// - Standard input is read through [os_read_line] (os_hooks.mbt).
// - Format's [@[...@]] box is [hov 0]; [%!] flushes ([print_flush]).

///|
/// Two [input_line]s on a channel reading [contents]: [None] when the
/// second one raises [End_of_file] (no character after the first line).
fn coqtop_two_lines(contents : String) -> (String, String)? {
  guard contents.find("\n") is Some(i) else { return None }
  let rest = contents.unsafe_substring(start=i + 1, end=contents.length())
  if rest == "" {
    return None
  }
  let rev = match rest.find("\n") {
    Some(j) => rest.unsafe_substring(start=0, end=j)
    None => rest
  }
  Some((contents.unsafe_substring(start=0, end=i), rev))
}

///|
/// [get_version ~boot]
fn coqtop_get_version(boot~ : Bool) -> String {
  ignore(boot)
  // XXX assert false on None?
  match @boot.Env::initialized() {
    Some(Boot) | None => @boot.coq_config.version
    Some(Env(env)) =>
      try {
        let revision = env.revision().to_string()
        let contents = os_read_file(revision)
        match coqtop_two_lines(contents) {
          Some((ver, rev)) => ver + " (" + rev + ")"
          // End_of_file
          None => @boot.coq_config.version
        }
      } catch {
        SysError(_) => @boot.coq_config.version
      }
  }
}

///|
/// [print_header ~boot ()]
fn coqtop_print_header(boot~ : Bool) -> Unit {
  @lib.Feedback::msg_info(
    @lib.str("Welcome to Rocq ") + @lib.str(coqtop_get_version(boot~)),
  )
  toplevel_flush_all()
}

///|
/// [fatal_error_exn exn]: prints info which is either an error or an
/// anomaly and then exits with the appropriate error code.
fn[T] coqtop_fatal_error_exn(exn : Error) -> T {
  @vernac.in_phase(phase=Initialization, e => @vernac.print_err_exn(e), exn)
  toplevel_flush_all()
  let exit_code = @lib.CErrors::exit_code(exn)
  @boot.exit(exit_code)
}

///|
/// [('a,'b) custom_toplevel]
pub(all) struct CustomToplevel[A, B] {
  parse_extra : (@sysinit.Coqargs, @list.List[String]) -> (
    A,
    @list.List[String],
  ) raise
  usage : @boot.SpecificUsage
  init_extra : (A, @list.List[@sysinit.InjectionCommand], @sysinit.Coqargs) -> B raise
  initial_args : @sysinit.Coqargs
  run : (A, @sysinit.Coqargs, B) -> Unit raise
}

///|
/// [init_toplevel custom args]: main init routine.
fn[A, B] coqtop_init_toplevel(
  custom : CustomToplevel[(A, @stm.StmOpt), B],
  args : @list.List[String],
) -> (@sysinit.Coqargs, (A, @stm.StmOpt), B) raise {
  @sysinit.init_ocaml()
  let (opts, customopts) = @sysinit.parse_arguments(
    parse_extra=(o, l) => (custom.parse_extra)(o, l),
    initial_args=custom.initial_args,
    args,
  )
  @stm.Stm::init_process(customopts.1)
  @sysinit.init_runtime(usage=custom.usage, opts)
  @sysinit.init_document(opts)
  // This state will be shared by all the documents
  @stm.Stm::init_core()
  let customstate = (custom.init_extra)(
    customopts,
    @sysinit.injection_commands(opts),
    opts,
  )
  (opts, customopts, customstate)
}

///|
/// [Coqtop.start_coq custom args]
pub fn[A, B] start_coq(
  custom : CustomToplevel[(A, @stm.StmOpt), B],
  args : @list.List[String],
) -> Unit raise {
  @boot.at_exit(toplevel_flush_all)
  let init_feeder = @lib.Feedback::add_feeder(coqloop_feed)
  // Init phase
  let (opts, custom_opts, state) = coqtop_init_toplevel(custom, args) catch {
    any => {
      toplevel_flush_all()
      coqtop_fatal_error_exn(any)
    }
  }
  @lib.Feedback::del_feeder(init_feeder)
  // Run phase
  (custom.run)(custom_opts, opts, state)
}

// ---------------------------------------------------------------------------
// Specific support for rocq repl executable

///|
/// [Coqtop.ltac_debug_answer]
pub fn ltac_debug_answer(a : @vernac.DebugAnswer) -> Unit raise {
  let err_ft = @vernac.err_ft.val
  match a {
    Prompt(prompt) =>
      // No newline
      err_ft.print_flush(@lib.hov(0, prompt))
    Goal(g) => err_ft.print_flush(@lib.hov(0, g) + @lib.fnl())
    Output(o) => err_ft.print_flush(@lib.hov(0, o) + @lib.fnl())
    Init => err_ft.print_flush(@lib.hov(0, @lib.str("Init")) + @lib.fnl())
    Stack(_) | Vars(_) =>
      @lib.anomaly(@lib.str("ltac_debug_answer: unsupported Answer type"))
  }
}

///|
/// [Coqtop.ltac_debug_parse ()]
pub fn ltac_debug_parse() -> @vernac.DebugAction {
  let act : Result[@vernac.DebugAction, String] = match os_read_line() {
    Some(l) => @vernac.DebugAction::parse(l)
    None => Ok(Interrupt)
  }
  match act {
    Ok(act) => act
    Err(error) => {
      ltac_debug_answer(Output(@lib.str(error))) catch {
        _ => ()
      }
      Failed
    }
  }
}

///|
/// The debugger interface of the console toplevels.
fn coqtop_debug_intf() -> @vernac.DebugIntf {
  {
    read_cmd: ltac_debug_parse,
    submit_answer: a => {
      ltac_debug_answer(a) catch {
        e => abort(os_error_message(e))
      }
    },
    is_terminal: true,
  }
}

///|
/// [Coqtop.query]
pub(all) enum CoqtopQuery {
  PrintTags
}

///|
/// [Coqtop.run_mode]
pub(all) enum RunMode {
  Interactive
  Batch
  Query(CoqtopQuery)
}

///|
/// [Coqtop.toplevel_options]
pub(all) struct ToplevelOptions {
  run_mode : RunMode
  color_mode : Color
}

///|
/// [Coqtop.init_document opts stm_options injections]: Rocq init process,
/// phase 3: Stm initialization, backtracking state. It is essential that
/// the module system is in a consistent state before we take the first
/// snapshot. This was not guaranteed in the past, but now is thanks to the
/// STM API.
fn coqtop_init_document(
  opts : @sysinit.Coqargs,
  injections : @list.List[@sysinit.InjectionCommand],
) -> VernacState raise {
  // Next line allows loading .vos files when in interactive mode
  @vernac.load_vos_libraries.val = true
  // (the injections are recorded for the libraries compiled on demand, see
  // [compile_dependency])
  let (doc, sid) = with_loading_injections(injections, () => {
    @stm.Stm::new_doc({
      doc_type: Interactive(opts.config.logic.toplevel_name),
      injections,
    })
  })
  let time = match opts.config.time {
    Some(t) => Some(make_time_output(t))
    None => None
  }
  { doc, sid, proof: None, time, }
}

///|
/// [Coqtop.init_toploop opts stm_opts injections]
pub fn init_toploop(
  opts : @sysinit.Coqargs,
  injections : @list.List[@sysinit.InjectionCommand],
) -> VernacState raise {
  let state = coqtop_init_document(opts, injections)
  let state = load_init_vernaculars(opts, state~)
  state
}

///|
/// [coqtop_init]
fn coqtop_init(
  x : (ToplevelOptions, @stm.StmOpt),
  injections : @list.List[@sysinit.InjectionCommand],
  opts : @sysinit.Coqargs,
) -> VernacState raise {
  let ({ run_mode, color_mode, }, async_opts) = x
  // not upstream: required libraries without a .vo file are compiled from
  // source on demand
  enable_dependency_compilation(opts, async_opts)
  if !(run_mode is Interactive) {
    @lib.quiet.val = true
  }
  init_color(color_mode)
  if !@lib.quiet.val {
    coqtop_print_header(boot=opts.pre.boot)
  }
  @vernac.DebugIntf::set(coqtop_debug_intf())
  init_toploop(opts, injections)
}

///|
/// [parse_extra run_mode l] of [coqtop_parse_extra]
fn coqtop_parse_run_mode(
  run_mode : RunMode,
  l : @list.List[String],
) -> (RunMode, @list.List[String]) {
  match l {
    More("-batch", tail=rest) => coqtop_parse_run_mode(Batch, rest)
    More("-list-tags", ..) => (Query(PrintTags), @list.List([]))
    More(x, tail=rest) => {
      let (run_mode, rest) = coqtop_parse_run_mode(run_mode, rest)
      (run_mode, rest.prepend(x))
    }
    Empty => (run_mode, @list.List([]))
  }
}

///|
/// [coqtop_parse_extra opts extras]
fn coqtop_parse_extra(
  opts : @sysinit.Coqargs,
  extras : @list.List[String],
) -> ((ToplevelOptions, @stm.StmOpt), @list.List[String]) {
  let (run_mode, extras) = coqtop_parse_run_mode(Interactive, extras)
  let (color_mode, extras) = parse_extra_colors(
    emacs=opts.config.print_emacs,
    extras,
  )
  let (async_opts, extras) = @stm.Stmargs::parse_args(opts, extras)
  (({ run_mode, color_mode, }, async_opts), extras)
}

///|
/// [coqtop_run]
fn coqtop_run(
  x : (ToplevelOptions, @stm.StmOpt),
  opts : @sysinit.Coqargs,
  state : VernacState,
) -> Unit raise {
  let ({ run_mode, color_mode, }, _) = x
  match run_mode {
    Interactive => coqloop_run(opts~, state~)
    Query(PrintTags) => {
      print_style_tags(color_mode)
      @boot.exit(0)
    }
    Batch => @boot.exit(0)
  }
}

///|
/// [coqtop_specific_usage]
pub let coqtop_specific_usage : @boot.SpecificUsage = {
  executable_name: "rocq repl",
  extra_args: "",
  extra_options: "\nrocq repl specific options:\n\n  -batch                 batch mode (exits after interpretation of command line)\n",
}

///|
/// [Coqtop.coqtop_toplevel]
pub let coqtop_toplevel : CustomToplevel[
  (ToplevelOptions, @stm.StmOpt),
  VernacState,
] = {
  parse_extra: (o, l) => coqtop_parse_extra(o, l),
  usage: coqtop_specific_usage,
  init_extra: (x, inj, opts) => coqtop_init(x, inj, opts),
  run: (x, opts, st) => coqtop_run(x, opts, st),
  initial_args: @sysinit.coqargs_default,
}
