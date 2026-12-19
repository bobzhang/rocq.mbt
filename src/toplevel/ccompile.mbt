// Port of toplevel/ccompile.ml: compilation of a vernacular file.
//
// Deviations:
// - [CoqworkmgrApi.get]/[giveback] (the worker-count manager) are not
//   ported (no worker processes).
// - [Unix.gettimeofday] is [@env.now()] (milliseconds).
// - The .vo file written by [Library.save_library_to] goes through the
//   library store of os_hooks.mbt.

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
/// [compile opts stm_options injections copts ~f_in ~f_out]: compile a
/// vernac file.
fn ccompile_compile(
  opts : @sysinit.Coqargs,
  stm_options : @stm.StmOpt,
  injections : @list.List[@sysinit.InjectionCommand],
  copts : Coqcargs,
  f_in~ : String,
  f_out~ : String?,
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
  let time = match ccompile_time_config(opts, long_f_dot_in~) {
    Some(t) => Some(make_time_output(t))
    None => None
  }
  ccompile_init_profile(opts, long_f_dot_out~)
  let beautify = copts.beautify
  if beautify {
    @parsing.record_comments.val = true
  }
  match mode {
    BuildVo | BuildVok => {
      let (doc, sid) = @vernac.in_phase(
        phase=LoadingPrelude,
        _ => @stm.Stm::new_doc({ doc_type: VoDoc(long_f_dot_out), injections, }),
        (),
      )
      let state : VernacState = { doc, sid, proof: None, time, }
      let state = load_init_vernaculars(opts, state~)
      let ldir = @stm.Stm::get_ldir(doc=state.doc)
      start_aux_file(
        aux_file=aux_file_name_for(long_f_dot_out),
        v_file=long_f_dot_in,
      )
      let dump : @interp.GlobOutput = match copts.glob_out {
        None => MultFiles({ vofile: long_f_dot_out, vfile: long_f_dot_in, })
        Some(NoGlob) => NoGlob
        Some(GlobFile(f)) => File(f)
      }
      @interp.push_output(dump)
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
      let secs = (wall_clock2 - wall_clock1).to_double() / 1000.0
      record_in_aux_at("vo_compile_time", ccompile_fmt3(secs))
      stop_aux_file()
    }
    BuildVos => {
      let (doc, sid) = @vernac.in_phase(
        phase=LoadingPrelude,
        _ => {
          @stm.Stm::new_doc({ doc_type: VosDoc(long_f_dot_out), injections, })
        },
        (),
      )
      let state : VernacState = { doc, sid, proof: None, time, }
      let state = load_init_vernaculars(opts, state~)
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
