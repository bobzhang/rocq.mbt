// Port of toplevel/coqc.ml: the [rocq compile] toplevel.
//
// Deviations:
// - [System.trust_file_cache] is [@vernac.system_trust_file_cache].
// - [Memtrace_init.init ()] (memtrace profiling, toplevel/memtrace_init.*)
//   does nothing: memtrace is not available.
// - The polymorphic custom toplevel is [CustomToplevel[((Coqcargs,
//   Color), StmOpt), Unit]].

///|
/// [coqc_init ((_,color_mode),_) injections ~opts]
fn coqc_init(
  x : ((Coqcargs, Color), @stm.StmOpt),
  injections : @list.List[@sysinit.InjectionCommand],
  _opts : @sysinit.Coqargs,
) -> @list.List[@sysinit.InjectionCommand] raise {
  let ((_, color_mode), _) = x
  @lib.quiet.val = true
  @vernac.system_trust_file_cache.val = true
  init_color(color_mode)
  @vernac.DebugIntf::set(coqtop_debug_intf())
  injections
}

///|
/// [coqc_specific_usage]
pub let coqc_specific_usage : @boot.SpecificUsage = {
  executable_name: "rocq compile",
  extra_args: "file...",
  extra_options: "\nrocq compile specific options:\n  -o f.vo                use f.vo as the output file name\n  -verbose               compile and output the input file\n  -noglob                do not dump globalizations\n  -dump-glob f           dump globalizations in file f (to be used by coqdoc)\n  -vos                   process statements but ignore opaque proofs, and produce a .vos file\n  -vok                   process the file by loading .vos instead of .vo files for\n                         dependencies, and produce an empty .vok file on success\n",
}

///|
/// [coqc_main ((copts,_),stm_opts) injections ~opts]
fn coqc_main(
  x : ((Coqcargs, Color), @stm.StmOpt),
  injections : @list.List[@sysinit.InjectionCommand],
  opts : @sysinit.Coqargs,
) -> Unit raise {
  let ((copts, _), stm_opts) = x
  @vernac.in_phase(
    phase=CompilationPhase,
    _ => compile_file(opts, stm_opts, copts, injections),
    (),
  )
  toplevel_flush_all()
  if copts.output_context {
    let e = @library.Global::env()
    let sigma = @engine.EvarMap::from_env(e)
    let env = e
    let access = @vernac.Library::indirect_accessor()
    @lib.Feedback::msg_notice(
      @vernac.print_full_pure_context(access, env, sigma) + @lib.fnl(),
    )
  }
}

///|
/// [coqc_run copts ~opts injections]
fn coqc_run(
  copts : ((Coqcargs, Color), @stm.StmOpt),
  opts : @sysinit.Coqargs,
  injections : @list.List[@sysinit.InjectionCommand],
) -> Unit {
  let _feeder = @lib.Feedback::add_feeder(coqloop_feed)
  try {
    coqc_main(copts, injections, opts)
    @boot.exit(0)
  } catch {
    exn => {
      toplevel_flush_all()
      @vernac.print_err_exn(exn)
      toplevel_flush_all()
      let exit_code = @lib.CErrors::exit_code(exn)
      @boot.exit(exit_code)
    }
  }
}

///|
/// [fix_stm_opts opts stm_opts]
fn coqc_fix_stm_opts(opts : Coqcargs, stm_opts : @stm.StmOpt) -> @stm.StmOpt {
  match opts.compilation_mode {
    BuildVos =>
      // We need to disable error resiliency, otherwise some errors will be
      // ignored in batch mode. c.f. #6707
      //
      // This is not necessary in the vo case as it fully checks the
      // document anyways.
      {
        ..stm_opts,
        async_proofs_mode: APon,
        async_proofs_n_workers: 0,
        async_proofs_cmd_error_resilience: false,
        async_proofs_tac_error_resilience: FNone,
      }
    BuildVo | BuildVok => stm_opts
  }
}

///|
/// The options of the document manager given by the command line, after
/// and before [fix_stm_opts] (not upstream: [compile_dependency] compiles
/// a .vo dependency with the latter, as [rocq compile] would compile it).
let coqc_parsed_stm_opts : Ref[(@stm.StmOpt, @stm.StmOpt)?] = Ref(None)

///|
/// [stm_opts] before [fix_stm_opts], if they come from the command line.
fn coqc_cmdline_stm_opts(stm_opts : @stm.StmOpt) -> @stm.StmOpt {
  match coqc_parsed_stm_opts.val {
    Some((fixed, cmdline)) if physical_equal(fixed, stm_opts) => cmdline
    _ => stm_opts
  }
}

///|
/// [Coqc.custom_coqc]
pub let custom_coqc : CustomToplevel[
  ((Coqcargs, Color), @stm.StmOpt),
  @list.List[@sysinit.InjectionCommand],
] = {
  parse_extra: (opts, extras) => {
    let (color_mode, extras) = parse_extra_colors(
      emacs=opts.config.print_emacs,
      extras,
    )
    let (stm_opts, extras) = @stm.Stmargs::parse_args(opts, extras)
    let coqc_opts = coqcargs_parse(extras)
    let cmdline_stm_opts = stm_opts
    let stm_opts = coqc_fix_stm_opts(coqc_opts, stm_opts)
    coqc_parsed_stm_opts.val = Some((stm_opts, cmdline_stm_opts))
    (((coqc_opts, color_mode), stm_opts), @list.List([]))
  },
  usage: coqc_specific_usage,
  init_extra: (x, inj, opts) => coqc_init(x, inj, opts),
  run: (x, opts, inj) => coqc_run(x, opts, inj),
  initial_args: @sysinit.coqargs_default,
}

///|
/// [Coqc.main args]
pub fn coqc_main_entry(args : @list.List[String]) -> Unit raise {
  // [Memtrace_init.init ()]: no memtrace
  start_coq(custom_coqc, args)
}
