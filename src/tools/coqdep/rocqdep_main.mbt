// Port of tools/coqdep/lib/rocqdep_main.ml
//
// Deviations:
// - [main] is split: [rocqdep_run] runs coqdep and returns the exit code
//   (0, or that of OCaml's [exit] in [usage] or in the error handler);
//   [rocqdep_main] then flushes the buffered channels (io.mbt: OCaml's
//   [at_exit]) and calls [@boot.exit] when the code is not 0. Tests call
//   [rocqdep_run].
// - The console feeder on [Format.err_formatter] that [coqdep] adds is
//   removed at the end of [rocqdep_run], and the per-process tables
//   (System's excluded directories, Loadpath's logical paths of
//   directories) are reset at its start, so that several runs in one
//   process (tests) behave as separate processes.
// - [Envars.xdg_dirs ~warn:warn_home_dir]: Envars's [warn] cannot raise;
//   if [cannot-locate-home-dir] is an error, its [WarnError] is dropped.
// - The location of a warning raised as an error ([WarnError]) is read
//   from the error (see [rocqdep_run]).
// - Computing the dependencies of the files and printing them is one loop
//   (upstream's lazy [Seq.map] then [Seq.iter]: the same interleaving).

///|
/// [warn_home_dir]
let warn_home_dir : @lib.WarnMsg[String] = cw_create_shared(
  name="cannot-locate-home-dir",
  category=@lib.CoreCategories::filesystem(),
  @lib.str,
)

///|
/// [coqdep args]
fn coqdep(args : Array[String]) -> Unit raise {
  // Initialize coqdep, add files to dependency computation
  if args.is_empty() {
    usage()
  }
  let args = Args::parse(Args::make(), args)
  let v_files = args.files
  // We are in makefile hack mode
  let make_separator_hack = true
  let (rocqenv, st) = common_init(make_separator_hack~, args)
  let lst = st.loadpath
  let mut st = st
  for f in v_files {
    st = treat_file_command_line(st, f)
  }
  // XXX: All the code below is just setting loadpaths, refactor to
  // Common coq.boot library
  // Add current dir with empty logical path if not set by options above.
  let _ = find_dir_logpath(sys_getcwd()) catch {
    @clib.NotFound => {
      add_norec_dir_import(add_known(lst), ".", [])
      []
    }
    e => raise e
  }
  // We don't setup any loadpath if the -boot is passed
  match rocqenv {
    Boot => ()
    Env(env) => {
      let corelib = env.corelib().to_string()
      let user_contrib = env.user_contrib().to_string()
      add_rec_dir_import(add_coqlib_known(lst), corelib, ["Corelib"])
      if sys_file_exists(user_contrib) {
        add_rec_dir_no_import(add_coqlib_known(lst), user_contrib, [])
      }
      let add_dir = (s : String) => {
        add_rec_dir_no_import(add_coqlib_known(lst), s, [])
      }
      for
        d in @sysinit.Envars::xdg_dirs(warn=s => {
          warn_home_dir.warn(s) catch {
            _ => ()
          }
        }) {
        add_dir(d)
      }
      for d in @sysinit.Envars::coqpath() {
        add_dir(d)
      }
    }
  }
  if args.sort {
    sort(st)
  } else {
    let deps = compute_deps(st)
    let worker = Other(get_worker_path(st.loadpath))
    for name in deps {
      let dep_info = mk_dep(st, name)
      let dep_info = { ..dep_info, deps: [..dep_info.deps, worker], }
      print_dep(dep_info)
    }
  }
}

///|
/// [main args] up to the exit (see the header): the exit code.
fn rocqdep_run(args : Array[String]) -> Int32 {
  reset_system()
  reset_dir_logpath()
  let fid = @lib.Feedback::add_feeder(err_formatter_listener())
  let code = try {
    coqdep(args)
    0
  } catch {
    CoqdepExit(n) => n
    exn => {
      // [Loc.get_loc (snd exn)]: the port's [CWarnings] keeps the location
      // of a warning raised as an error in the [WarnError] itself (upstream:
      // [Loc.raise ?loc (WarnError w)]), which [@lib.Loc::get_loc] does not
      // look into
      let loc = match exn {
        @lib.WarnError(loc, _, _) => loc
        _ => @lib.Loc::get_loc(exn)
      }
      @lib.Feedback::msg_notice(
        @lib.str("Error: ") + @lib.CErrors::print(exn),
        loc?,
      )
      1
    }
  }
  @lib.Feedback::del_feeder(fid)
  code
}

///|
/// [Rocqdep_main.main args]
fn rocqdep_main(args : Array[String]) -> Unit {
  let code = rocqdep_run(args)
  flush_all()
  if code != 0 {
    @boot.exit(code)
  }
}
