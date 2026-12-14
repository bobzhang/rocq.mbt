// Port of toplevel/ccompile.ml: compilation of a vernacular file, plus the
// on-demand compilation of the dependencies whose .vo file does not exist
// (see os_hooks.mbt; not upstream).
//
// Deviations:
// - [CoqworkmgrApi.get]/[giveback] (the worker-count manager) are not
//   ported (no worker processes).
// - [Unix.gettimeofday] is [@env.now()] (milliseconds).
// - The .vo file written by [Library.save_library_to] goes through the
//   library store of os_hooks.mbt (file + per-process cache).
// - [compile_dependency] (not upstream) compiles a library needed by a
//   Require from its source, in the same process, around a compilation
//   started as [compile] does ([Stm.new_doc] restores the root state); the
//   dependency is compiled with the options of the current invocation
//   (the STM options of the command line, adjusted by [Coqc.fix_stm_opts]
//   for the mode of the dependency: -vos for a .vos file), with the
//   injections of the library that requires it, minus the -require/prelude
//   injections while those injections are being loaded (the libraries of
//   the prelude are compiled with -noinit upstream). The outer compilation
//   must end as if the dependency had been loaded from a .vo (upstream, it
//   is compiled by another process): the full state, the STM document and
//   options, and the process globals a compilation changes
//   ([CcompileGlobals]: current directory, feedback ids,
//   [override_unknown_warning], library attributes, level/binder/module id
//   counters, comment recording) are saved and restored, the outer .aux
//   file is suspended and its glob output replaced by NoGlob. The
//   dependency writes no file (.vo, glob, aux, timing, profile: the
//   outputs of its own compilation, a separate build step upstream); its
//   messages are printed (see PORTING.md, Toplevel and driver).
// - [ccompile_stack] (the sources being compiled, for the cycles of
//   [compile_dependency]) is pushed by [compile] once the name of the
//   source is known (after the ".v" extension is added).

///|
/// [source ldir file]
fn ccompile_source(ldir : @kernel.DirPath, file : String) -> @lib.LocSource {
  InFile(dirpath=Some(ldir.to_string()), file~)
}

///|
/// [time_config opts ~long_f_dot_in]: when the command line does not
/// request timing, [$ROCQ_TIME_FILE] (if set and non-empty) requests
/// per-command timing to be output to [file.v.timing].
fn ccompile_time_config(
  opts : @sysinit.Coqargs,
  long_f_dot_in~ : String,
) -> @sysinit.TimeConfig? {
  match opts.config.time {
    Some(_) as time => time
    None =>
      match @env.get_env_var("ROCQ_TIME_FILE") {
        None | Some("") => None
        Some(_) => Some(ToFile(long_f_dot_in + ".timing"))
      }
  }
}

///|
/// [init_profile opts ~long_f_dot_out]: similarly, when the command line
/// does not request profiling, [$ROCQ_PROFILE_FILE] (if set and
/// non-empty) requests profiling output to [file.vo.prof.json].
fn ccompile_init_profile(
  opts : @sysinit.Coqargs,
  long_f_dot_out~ : String,
) -> Unit {
  match opts.config.profile {
    Some(_) => ()
    None =>
      match @env.get_env_var("ROCQ_PROFILE_FILE") {
        None | Some("") => ()
        Some(_) => @sysinit.init_profile(file=long_f_dot_out + ".prof.json")
      }
  }
}

///|
/// The injections of the document being compiled, and whether they are
/// being loaded (see [compile_dependency]).
let ccompile_current_injections : Ref[@list.List[@sysinit.InjectionCommand]] = Ref(
  @list.List([]),
)

///|
let ccompile_loading_injections : Ref[Bool] = Ref(false)

///|
/// [Stm.new_doc] in phase LoadingPrelude, recording the injections being
/// loaded.
fn ccompile_new_doc(
  doc_type : @stm.StmDocType,
  injections : @list.List[@sysinit.InjectionCommand],
) -> (@stm.Doc, @lib.Stateid) raise {
  with_loading_injections(injections, () => {
    @vernac.in_phase(
      phase=LoadingPrelude,
      _ => @stm.Stm::new_doc({ doc_type, injections, }),
      (),
    )
  })
}

///|
/// [compile opts stm_options injections copts ~f_in ~f_out]: compile a
/// vernac file.
fn ccompile_compile(
  opts : @sysinit.Coqargs,
  stm_options : @stm.StmOpt,
  injections : @list.List[@sysinit.InjectionCommand],
  copts : Coqcargs,
  f_in~ : String,
  f_out~ : String?,
  nested~ : Bool = false,
) -> Unit raise {
  let output_native_objects = match opts.config.native_compiler {
    NativeOff => false
    NativeOn(ondemand~) => !ondemand
  }
  let mode = copts.compilation_mode
  let (ext_in, ext_out) = match mode {
    BuildVo => (".v", ".vo")
    BuildVos => (".v", ".vos")
    BuildVok => (".v", ".vok")
  }
  let (long_f_dot_in, long_f_dot_out) = ensure_exists_with_prefix(
    src=f_in,
    tgt=f_out,
    src_ext=ext_in,
    tgt_ext=ext_out,
  )
  // the sources being compiled, for the cycles of [compile_dependency]
  ccompile_stack.push(os_normalize_path(long_f_dot_in))
  defer ignore(ccompile_stack.pop())
  let time = match
    (if nested { None } else { ccompile_time_config(opts, long_f_dot_in~) }) {
    Some(t) => Some(make_time_output(t))
    None => None
  }
  if !nested {
    ccompile_init_profile(opts, long_f_dot_out~)
  }
  let beautify = copts.beautify
  if beautify {
    @parsing.record_comments.val = true
  }
  match mode {
    BuildVo | BuildVok => {
      let (doc, sid) = ccompile_new_doc(VoDoc(long_f_dot_out), injections)
      let state : VernacState = { doc, sid, proof: None, time, }
      let state = if nested {
        state
      } else {
        load_init_vernaculars(opts, state~)
      }
      let ldir = @stm.Stm::get_ldir(doc=state.doc)
      if !nested {
        start_aux_file(
          aux_file=aux_file_name_for(long_f_dot_out),
          v_file=long_f_dot_in,
        )
      }
      let dump : @interp.GlobOutput = match copts.glob_out {
        None => MultFiles({ vofile: long_f_dot_out, vfile: long_f_dot_in, })
        Some(NoGlob) => NoGlob
        Some(GlobFile(f)) => File(f)
      }
      @interp.push_output(dump)
      defer (if nested { @interp.pop_output() })
      @interp.dump_string("F" + ldir.to_string() + "\n")
      let wall_clock1 = @env.now()
      let check = stm_options.async_proofs_mode is APoff
      let source = ccompile_source(ldir, long_f_dot_in)
      let state = load_vernac(beautify~, check~, state~, source~, long_f_dot_in)
      let fullstate = @stm.Stm::finish(doc=state.doc)
      ensure_no_pending_proofs(filename=long_f_dot_in, fullstate)
      @stm.Stm::join(doc=state.doc)
      let wall_clock2 = @env.now()
      // In .vo production, dump a complete .vo file.
      if mode == BuildVo {
        @vernac.Library::save_library_to(
          ProofsTodoNone,
          output_native_objects~,
          ldir,
          long_f_dot_out,
        )
      }
      if !nested {
        let secs = (wall_clock2 - wall_clock1).to_double() / 1000.0
        record_in_aux_at("vo_compile_time", ccompile_fmt3(secs))
        stop_aux_file()
      }
    }
    BuildVos => {
      let (doc, sid) = ccompile_new_doc(VosDoc(long_f_dot_out), injections)
      let state : VernacState = { doc, sid, proof: None, time, }
      let state = if nested {
        state
      } else {
        load_init_vernaculars(opts, state~)
      }
      let ldir = @stm.Stm::get_ldir(doc=state.doc)
      let source = ccompile_source(ldir, long_f_dot_in)
      let state = load_vernac(
        beautify~,
        check=false,
        source~,
        state~,
        long_f_dot_in,
      )
      let state = @stm.Stm::finish(doc=state.doc)
      ensure_no_pending_proofs(state, filename=long_f_dot_in)
      @stm.Stm::snapshot_vos(doc~, output_native_objects~, ldir, long_f_dot_out)
      @stm.Stm::reset_task_queue()
    }
  }
}

///|
/// [Printf.sprintf "%.3f" f]
fn ccompile_fmt3(f : Double) -> String {
  let neg = f < 0.0
  let f = if neg { -f } else { f }
  let n = (f * 1000.0 + 0.5).floor().to_int64()
  let int_part = n / 1000L
  let frac = (n % 1000L).to_string()
  let frac = "000".unsafe_substring(start=0, end=3 - frac.length()) + frac
  (if neg { "-" } else { "" }) + int_part.to_string() + "." + frac
}

///|
/// The options of the current invocation, for [compile_dependency].
priv struct CcompileInvocation {
  opts : @sysinit.Coqargs
  /// the options of the document manager before [Coqc.fix_stm_opts]
  cmdline_stm_opts : @stm.StmOpt
  copts : Coqcargs
}

///|
let ccompile_invocation : Ref[CcompileInvocation?] = Ref(None)

///|
/// The sources being compiled (outermost first), to detect cycles.
let ccompile_stack : Array[String] = []

///|
/// [compile opts stm_opts copts injections ~f_in ~f_out]
fn ccompile_compile_top(
  opts : @sysinit.Coqargs,
  stm_opts : @stm.StmOpt,
  copts : Coqcargs,
  injections : @list.List[@sysinit.InjectionCommand],
  f_in~ : String,
  f_out~ : String?,
) -> Unit raise {
  // [ignore (CoqworkmgrApi.get 1)]: no worker manager
  ccompile_invocation.val = Some({
    opts,
    cmdline_stm_opts: coqc_cmdline_stm_opts(stm_opts),
    copts,
  })
  os_compile_dependency.val = (src, vo) => compile_dependency(src, vo)
  os_compile_depth.val += 1
  defer {
    os_compile_depth.val -= 1
  }
  ccompile_compile(opts, stm_opts, injections, copts, f_in~, f_out~)
  // [CoqworkmgrApi.giveback 1]
}

///|
/// [Ccompile.compile_file opts stm_opts copts injections]
pub fn compile_file(
  opts : @sysinit.Coqargs,
  stm_opts : @stm.StmOpt,
  copts : Coqcargs,
  injections : @list.List[@sysinit.InjectionCommand],
) -> Unit raise {
  match copts.compile_file {
    Some(f_in) => {
      let f_out = copts.compilation_output_name
      ccompile_compile_top(opts, stm_opts, copts, injections, f_in~, f_out~)
    }
    None => ()
  }
}

///|
/// Let an interactive toplevel compile the libraries it requires from
/// source, as [rocq compile] does for its dependencies (not upstream: there
/// the .vo files must have been built). [os_compile_depth] counts the
/// toplevel as the outermost compilation, so that no .vo file is written
/// for the dependencies.
pub fn enable_dependency_compilation(
  opts : @sysinit.Coqargs,
  stm_opts : @stm.StmOpt,
) -> Unit {
  ccompile_invocation.val = Some({
    opts,
    cmdline_stm_opts: stm_opts,
    copts: coqcargs_default,
  })
  os_compile_dependency.val = (src, vo) => compile_dependency(src, vo)
  os_compile_depth.val += 1
}

///|
/// Run [f] with [injections] recorded as the injections of the current
/// document, being loaded (see [compile_dependency]).
fn[T] with_loading_injections(
  injections : @list.List[@sysinit.InjectionCommand],
  f : () -> T raise,
) -> T raise {
  ccompile_current_injections.val = injections
  ccompile_loading_injections.val = true
  defer {
    ccompile_loading_injections.val = false
  }
  f()
}

///|
/// The global state outside the summaries and the STM that a compilation
/// changes, saved by [compile_dependency].
priv struct CcompileGlobals {
  phase : Bool?
  injections : @list.List[@sysinit.InjectionCommand]
  loading : Bool
  record_comments : Bool
  aux : AuxState
  feedback_ids : (Int32, @lib.Stateid, Int32)
  override_unknown_warning : Bool
  cwd : String
  univ_id : Int32
  var_uid : Int32
  mbid : Int32
  library_info : @library.LibraryInfo
}

///|
fn ccompile_save_globals() -> CcompileGlobals {
  {
    phase: @lib.in_synterp_phase.val,
    injections: ccompile_current_injections.val,
    loading: ccompile_loading_injections.val,
    record_comments: @parsing.record_comments.val,
    aux: aux_suspend(),
    feedback_ids: @lib.Feedback::get_id_for_feedback(),
    override_unknown_warning: @lib.override_unknown_warning.val,
    cwd: os_getcwd(),
    univ_id: @engine.univ_id_counter_get(),
    var_uid: @interp.var_uid_counter_get(),
    mbid: @kernel.MBId::gen_counter_get(),
    library_info: @library.Lib::get_library_info(),
  }
}

///|
fn ccompile_restore_globals(g : CcompileGlobals) -> Unit {
  @lib.in_synterp_phase.val = g.phase
  ccompile_current_injections.val = g.injections
  ccompile_loading_injections.val = g.loading
  @parsing.record_comments.val = g.record_comments
  aux_resume(g.aux)
  let (doc_id, span_id, route) = g.feedback_ids
  @lib.Feedback::set_id_for_feedback(doc_id, span_id, route~)
  @lib.override_unknown_warning.val = g.override_unknown_warning
  // [Sys.chdir] cannot fail on a directory that was the current one,
  // unless it was removed in the meantime: nothing better to do then
  os_chdir(g.cwd) catch {
    _ => ()
  }
  @engine.univ_id_counter_set(g.univ_id)
  @interp.var_uid_counter_set(g.var_uid)
  @kernel.MBId::gen_counter_set(g.mbid)
  @library.Lib::set_library_info(g.library_info)
}

///|
/// Compile the library [vo] from its source [src] in the current process
/// (not upstream; see the header and os_hooks.mbt).
pub fn compile_dependency(src : String, vo : String) -> Unit raise {
  guard ccompile_invocation.val is Some(inv) else {
    raise @vernac.SysError(src + ": no compilation in progress")
  }
  let key = os_normalize_path(src)
  if ccompile_stack.contains(key) {
    @lib.user_err(
      @lib.str("Cyclic dependency: ") +
      @lib.prlist_with_sep(
        () => @lib.str(" -> "),
        @lib.str,
        @list.List(ccompile_stack.copy()..push(key)),
      ),
    )
  }
  let injections = if ccompile_loading_injections.val {
    ccompile_current_injections.val.filter(i => !(i is RequireInjection(_)))
  } else {
    ccompile_current_injections.val
  }
  // the output selected by Loadpath: a .vos file (compiled with -vos) or a
  // .vo file
  let copts = {
    ..inv.copts,
    compilation_mode: if vo.has_suffix(".vos") {
      BuildVos
    } else {
      BuildVo
    },
    compile_file: Some(src),
    compilation_output_name: Some(vo),
    beautify: false,
    glob_out: Some(NoGlob),
  }
  let stm_opts = coqc_fix_stm_opts(copts, inv.cmdline_stm_opts)
  // save everything a compilation changes: the summaries, the STM, and the
  // globals outside them (the auxiliary file is suspended)
  let globals = ccompile_save_globals()
  // the library is required during the synterp phase of the outer command:
  // the nested compilation (a separate process upstream) is outside it
  @lib.in_synterp_phase.val = None
  let st = @vernac.freeze_full_state()
  let stm_globals = @stm.Stm::save_globals()
  // the attributes of the outer library are not those of the dependency
  @library.Lib::set_library_info(@lib.UserWarn::empty())
  // the counters start from 0 as in a fresh process, so that the compiled
  // library is the one a separate compilation writes (its digest is the
  // same); they are restored afterwards
  @engine.univ_id_counter_set(0)
  @interp.var_uid_counter_set(0)
  @kernel.MBId::gen_counter_set(0)
  @stm.Stm::set_nested_options(stm_opts)
  os_compile_depth.val += 1
  defer {
    os_compile_depth.val -= 1
    @stm.Stm::restore_globals(stm_globals)
    @vernac.VernacstateInterp::invalidate_cache()
    @vernac.unfreeze_full_state(st) catch {
      e =>
        abort(
          "compile_dependency: cannot restore the state: " + os_error_message(e),
        )
    }
    ccompile_restore_globals(globals)
  }
  // nothing of the dependency goes to the globalization output of the outer
  // file (the -vos compilation pushes no output of its own)
  @interp.with_glob_output(NoGlob, () => {
    ccompile_compile(
      inv.opts,
      stm_opts,
      injections,
      copts,
      f_in=src,
      f_out=Some(vo),
      nested=true,
    )
  })
}
