// Port of checker/coqchk_main.ml (with checker/rocqchk.ml and coqchk.ml,
// which only call [main]): the command line of `rocq check`.
//
// Deviations:
// - The entry point is [rocqchk_main(args)] (args without the program
//   name, as topbin/rocq.ml passes them to the rocqchk executable; [main]
//   is reserved in MoonBit). It runs in the rocq process, after the
//   driver installed the OS hooks (@toplevel.install_os_hooks), instead of
//   a separate rocqchk executable.
// - [exit] is @boot.exit; [flush_all] flushes the standard output
//   (@sysio); the console feeder writes to the standard error through
//   @sysio.
// - -profile records the file name only (no NewProfile, as rocq compile,
//   PORTING.md Boot and sysinit); -m prints a heap size of 0.
// - -bytecode-compiler yes only sets the flags: the VM code of constants
//   is compiled on demand (PORTING.md, Virtual machine). The warning "bytecode-compiler-disabled"
//   is not declared here (it already is by src/sysinit, linked in the same
//   program, and cannot be declared twice; Coq_config.bytecode_compiler is
//   true so upstream never emits it from coqchk either).
// - Exit codes and the printing of other exceptions: upstream's rocqchk
//   links only boot and kernel, so the only [CErrors] handlers are those
//   of [UserError] and [CWarnings.WarningError] (and the VM's
//   [CompileError]): [CErrors.exit_code] is 1 for them only, 129 for the
//   kernel's errors, and [CErrors.print] (the last case of [explain_exn])
//   prints any other exception as an anomaly. Here vernac's handlers (himsg)
//   are registered in the same program, so [chk_exit_code] and
//   [chk_print_other] do what upstream's [CErrors] does with upstream's
//   handlers. "Uncaught exception E." names E with the MoonBit error's
//   [to_string] (upstream: [Printexc.to_string]).
// - Exceptions that OCaml prints specially ([Out_of_memory],
//   [Stack_overflow], [Match_failure], [Assert_failure], [Sys.Break]) do
//   not exist as catchable MoonBit errors (they abort); [Sys_error] is
//   @vernac.SysError / @sysio.SysError.
// - [Printexc.record_backtrace] / [print_backtrace] do nothing.

///|
fn chk_flush_all() -> Unit {
  @sysio.flush_stdout()
}

///|
/// [fatal_error info code]
fn[T] chk_fatal_error(info : @lib.Pp, code : Int32) -> T {
  chk_flush_all()
  @sysio.prerr_string(
    @lib.string_of_ppcmds(
      @lib.hov(0, @lib.str("Fatal Error: ") + @lib.hov(0, info)),
    ) +
    "\n",
  )
  chk_flush_all()
  @boot.exit(code)
}

///|
/// [parse_dir s]: the components of [s] separated by dots, outermost
/// first (upstream: innermost first).
fn chk_parse_dir(s : String) -> Array[String] {
  let len = s.length()
  let dirs = []
  let mut n = 0
  while n < len {
    let mut pos = n
    while pos < len && s[pos] != '.' {
      pos += 1
    }
    dirs.push(s.unsafe_substring(start=n, end=pos))
    n = pos + 1
  }
  dirs
}

///|
/// [dirpath_of_string s] ([List.map Id.of_string] on the innermost first
/// list: the identifiers are checked from the last one).
fn chk_dirpath_of_string(s : String) -> @kernel.DirPath raise {
  match chk_parse_dir(s) {
    [] => default_root_prefix()
    dir => {
      for i = dir.length() - 1; i >= 0; i = i - 1 {
        chk_id_of_string(dir[i]) |> ignore
      }
      @kernel.DirPath::make(dir)
    }
  }
}

///|
/// [path_of_string s]
fn chk_path_of_string(s : String) -> ObjectFile? {
  if @boot.Filename::check_suffix(s, ".vo") {
    Some(PhysicalFile(s))
  } else {
    match chk_parse_dir(s) {
      [] => None
      dir => {
        let n = dir.length()
        Some(
          LogicalFile({
            dirpath: dir[0:n - 1].to_owned(),
            basename: dir[n - 1],
          }),
        )
      }
    }
  }
}

///|
/// [get_version env ()]
fn chk_get_version(env : @boot.MaybeEnv) -> String {
  match env {
    Boot => @boot.coq_config.version
    Env(env) => {
      let revision = env.revision().to_string()
      let text = @fs.read_file_to_string(revision) catch {
        _ => return @boot.coq_config.version
      }
      let lines = text.split("\n").map(l => l.to_owned()).collect()
      // [input_line] twice: End_of_file when there are fewer lines
      if lines.length() < 2 || (lines.length() == 2 && lines[1] == "") {
        @boot.coq_config.version
      } else {
        lines[0] + " (" + lines[1] + ")"
      }
    }
  }
}

///|
/// [print_header env ()]
fn chk_print_header(env : @boot.MaybeEnv) -> Unit {
  @sysio.print_string("Welcome to Chicken " + chk_get_version(env) + "\n")
  @sysio.flush_stdout()
}

///|
/// [add_path ~unix_path:dir ~rocq_root:rocq_dirpath]
fn chk_add_path(unix_path : String, rocq_root : @kernel.DirPath) -> Unit raise {
  if @vernac.system_exists_dir(unix_path) {
    add_load_path(unix_path, rocq_root)
  } else {
    @lib.Feedback::msg_warning(@lib.str("Cannot open ") + @lib.str(unix_path))
  }
}

///|
/// [convert_string d]: [None] for [Exit].
fn chk_convert_string(d : String) -> String? {
  match @clib.Unicode::ident_refutation(d) {
    None => Some(d)
    Some(_) => {
      chk_if_verbose_warning(() => {
        @lib.str("Directory ") +
        @lib.str(d) +
        @lib.str(" cannot be used as a Rocq identifier (skipped)")
      })
      None
    }
  }
}

///|
fn chk_if_verbose_warning(pp : () -> @lib.Pp) -> Unit {
  if !@lib.quiet.val {
    @lib.Feedback::msg_warning(pp())
  }
}

///|
/// [add_rec_path ~unix_path ~rocq_root]
fn chk_add_rec_path(
  unix_path : String,
  rocq_root : @kernel.DirPath,
) -> Unit raise {
  if @vernac.system_exists_dir(unix_path) {
    let dirs = @vernac.system_all_subdirs(unix_path)
    let prefix = rocq_root.ids
    let converted = []
    for lc in dirs {
      let (lp, cp) = lc
      let path = prefix.copy()
      let mut ok = true
      for d in cp {
        match chk_convert_string(d) {
          Some(id) => path.push(id)
          None => {
            ok = false
            break
          }
        }
      }
      if ok {
        converted.push((lp, @kernel.DirPath::make(path)))
      }
    }
    for d in converted {
      add_load_path(d.0, d.1)
    }
    add_load_path(unix_path, rocq_root)
  } else {
    @lib.Feedback::msg_warning(@lib.str("Cannot open ") + @lib.str(unix_path))
  }
}

///|
/// [includes] (most recent first)
let chk_includes : Ref[@list.List[(String, @kernel.DirPath)]] = Ref(
  @list.List([]),
)

///|
fn chk_set_include(d : String, p : String) -> Unit raise {
  let p = if p == "Coq" { "Corelib" } else { p }
  let p = chk_dirpath_of_string(p)
  chk_includes.val = chk_includes.val.prepend((d, p))
}

///|
/// [packages] (most recent first)
let chk_packages : Ref[@list.List[String]] = Ref(@list.List([]))

///|
/// [resolve_packages ()]
fn chk_resolve_packages() -> Unit raise {
  let ps = @sysinit.RocqPackage::resolve(chk_packages.val)
  chk_packages.val = @list.List([])
  for p in ps {
    chk_set_include(p.dir, p.logpath)
  }
}

///|
/// [init_load_path rocqenv]: these directories are searched from last to
/// first.
fn chk_init_load_path(rocqenv : @boot.Env) -> Unit raise {
  let plugins = rocqenv.plugins().to_string()
  let theories = rocqenv.corelib().to_string()
  let user_contrib = rocqenv.user_contrib().to_string()
  let rocq_root = @kernel.DirPath::make(["Corelib"])
  // first standard library
  chk_add_rec_path(theories, rocq_root)
  // then plugins
  chk_add_rec_path(plugins, rocq_root)
  // then user-contrib
  if @fs.path_exists(user_contrib) {
    chk_add_rec_path(user_contrib, default_root_prefix())
  }
  // then directories in XDG_DATA_DIRS and XDG_DATA_HOME
  for
    s in @sysinit.Envars::xdg_dirs(warn=x => {
      @lib.Feedback::msg_warning(@lib.str(x))
    }) {
    chk_add_rec_path(s, default_root_prefix())
  }
  // then directories in ROCQPATH
  for s in @sysinit.Envars::coqpath() {
    chk_add_rec_path(s, default_root_prefix())
  }
  // then current directory
  chk_add_path(".", default_root_prefix())
}

///|
let chk_impredicative_set : Ref[Bool] = Ref(false)

///|
let chk_boot : Ref[Bool] = Ref(false)

///|
let chk_coqlib : Ref[String?] = Ref(None)

///|
let chk_indices_matter : Ref[Bool] = Ref(false)

///|
let chk_enable_vm : Ref[Bool] = Ref(false)

///|
let chk_output_context : Ref[Bool] = Ref(false)

///|
/// [make_senv ()]
fn chk_make_senv() -> @kernel.SafeEnvironment raise {
  let senv = @kernel.empty_environment()
  let senv = @kernel.set_impredicative_set(chk_impredicative_set.val, senv)
  let senv = @kernel.set_indices_matter(chk_indices_matter.val, senv)
  // (Coq_config.bytecode_compiler is true: the warning
  // bytecode-compiler-disabled is never emitted, see the header)
  enable_vm.val = chk_enable_vm.val
  // Safe_checking.vm_library_of: the checker's VM flag, not the libraries'
  @kernel.vm_compile_with_env_flag.val = chk_enable_vm.val
  let senv = @kernel.set_VM(chk_enable_vm.val, senv)
  let senv = @kernel.set_allow_sprop(true, senv) // be smarter later
  @kernel.set_native_compiler(false, senv)
}

///|
fn chk_try_add_path(s : String, l : Array[ObjectFile]) -> Unit raise {
  match chk_path_of_string(s) {
    Some(path) => l.push(path)
    None => @lib.user_err(@lib.str("Invalid path ") + @lib.qstring(s))
  }
}

///|
/// [admit_list], [norec_list], [compile_list] (in command-line order)
let chk_admit_list : Array[ObjectFile] = []

///|
let chk_norec_list : Array[ObjectFile] = []

///|
let chk_compile_list : Array[ObjectFile] = []

///|
/// [compile_files senv]
fn chk_compile_files(
  senv : @kernel.SafeEnvironment,
) -> (@kernel.SafeEnvironment, Axioms) raise {
  recheck_library(
    output_context=chk_output_context.val || axiom_free.val,
    senv,
    norec=chk_norec_list,
    admit=chk_admit_list,
    check=chk_compile_list,
  )
}

///|
/// [version ()]
fn[T] chk_version() -> T {
  @sysio.print_string(
    "The Rocq Proof Checker, version " + @boot.coq_config.version + "\n",
  )
  @boot.exit(0)
}

///|
/// [print_usage_channel co command] on the standard error.
fn chk_print_usage(command : String) -> Unit {
  @sysio.prerr_string(
    command +
    "coqchk options are:\n" +
    (
      #|
      #|  -Q dir coqdir               map physical dir to logical coqdir
      #|  -R dir coqdir               synonymous for -Q
      #|  -coqlib dir                 set coqchk's standard library location
      #|  -boot                       don't initialize the library paths automatically
      #|
      #|  -admit module               load module and dependencies without checking
      #|  -norec module               check module but admit dependencies without checking
      #|
      #|  -d (d1,..,dn)               enable specified debug messages
      #|  -debug                      enable all debug messages
      #|  -profile file               output profiling info to file
      #|  -where                      print coqchk's standard library location and exit
      #|  -v, --version               print coqchk version and exit
      #|  -o, --output-context        print the list of assumptions
      #|  -axiom-free                 fail if axioms or unsafe features are used
      #|  -m, --memory                print the maximum heap size
      #|  -silent                     disable trace of constants being checked
      #|
      #|  -impredicative-set          set sort Set impredicative
      #|  -indices-matter             levels of indices (and nonuniform parameters)
      #|                              contribute to the level of inductives
      #|  -bytecode-compiler (yes|no) enable the vm_compute reduction machine (default is no)
      #|
      #|  -h, --help                  print this list of options
      #|
    ),
  )
}

///|
/// [usage exitcode]
fn[T] chk_usage(exitcode : Int32) -> T {
  chk_print_usage("Usage: coqchk <options> modules\n\n")
  @boot.exit(exitcode)
}

///|
fn chk_anomaly_string() -> @lib.Pp {
  @lib.str("Anomaly: ")
}

///|
fn chk_report() -> @lib.Pp {
  @lib.strbrk(". Please report at " + @boot.coq_config.wwwbugtracker + ".")
}

///|
fn chk_guill(s : String) -> @lib.Pp {
  @lib.str("\"") + @lib.str(s) + @lib.str("\"")
}

///|
/// The name printed for a type error (upstream's [explain_exn] case on
/// [TypeError]).
fn chk_type_error_name(
  ctx : @kernel.Env,
  te : @kernel.TypeErrorKind,
) -> @lib.Pp {
  match te {
    UnboundRel(i) => @lib.str("UnboundRel ") + @lib.int(i)
    UnboundVar(v) => @lib.str("UnboundVar") + @lib.str(v)
    NotAType(_) => @lib.str("NotAType")
    BadAssumption(_) => @lib.str("BadAssumption")
    ReferenceVariables(_, _) => @lib.str("ReferenceVariables")
    ElimArity(_, _, _, _) => @lib.str("ElimArity")
    CaseNotInductive(_) => @lib.str("CaseNotInductive")
    CaseOnPrivateInd(_) => @lib.str("CaseOnPrivateInd")
    WrongCaseInfo(_, _, _) => @lib.str("WrongCaseInfo")
    NumberBranches(_, _) => @lib.str("NumberBranches")
    IllFormedBranch(_, _, _, _, _) => @lib.str("IllFormedBranch")
    IllFormedCaseParams => @lib.str("IllFormedCaseParams")
    BadProjType(_, _) => @lib.str("BadProjType")
    Generalization(_, _) => @lib.str("Generalization")
    ActualType(_, _) => @lib.str("ActualType")
    IncorrectPrimitive(_, _, _) => @lib.str("IncorrectPrimitive")
    CantApplyBadType((n, a, b), hdj, args) => {
      let pp_arg = (i : Int32, judge : @kernel.Judgment) => {
        @lib.hv(
          1,
          @lib.str("arg ") +
          @lib.int(i + 1) +
          @lib.str("= ") +
          judge.uj_val.debug_print() +
          @lib.str(",type= ") +
          judge.uj_type.debug_print(),
        ) +
        @lib.fnl()
      }
      @lib.Feedback::msg_notice(
        @lib.str("====== ill-typed term ====") +
        @lib.fnl() +
        @lib.hov(2, @lib.str("application head= ") + hdj.uj_val.debug_print()) +
        @lib.fnl() +
        @lib.hov(2, @lib.str("head type= ") + hdj.uj_type.debug_print()) +
        @lib.fnl() +
        @lib.str("arguments:") +
        @lib.fnl() +
        @lib.hv(1, @lib.prvecti(pp_arg, args[:])),
      )
      @lib.Feedback::msg_notice(
        @lib.str("====== type error ====@") +
        @lib.fnl() +
        b.debug_print() +
        @lib.fnl() +
        @lib.str("is not convertible with") +
        @lib.fnl() +
        a.debug_print() +
        @lib.fnl(),
      )
      @lib.Feedback::msg_notice(
        @lib.str("====== universes ====") +
        @lib.fnl() +
        @kernel.pr_universes(
          l => l.raw_pr(),
          @kernel.UGraph::repr(ctx.universes()),
        ),
      )
      @lib.str("CantApplyBadType at argument ") + @lib.int(n)
    }
    CantApplyNonFunctional(_, _) => @lib.str("CantApplyNonFunctional")
    IllFormedRecBody(_, _, _, _, _) => @lib.str("IllFormedRecBody")
    IllTypedRecBody(_, _, _, _) => @lib.str("IllTypedRecBody")
    UnsatisfiedUnivConstraints(_) => @lib.str("UnsatisfiedUnivConstraints")
    UnsatisfiedPConstraints(_) => @lib.str("UnsatisfiedPConstraints")
    NotAllowedSProp => @lib.str("NotAllowedSProp")
    BadBinderRelevance(_, _) => @lib.str("BadBinderRelevance")
    BadCaseRelevance(_, _) => @lib.str("BadCaseRelevance")
    BadInvert => @lib.str("BadInvert")
    UndeclaredQualities(_) => @lib.str("UndeclaredQualities")
    UndeclaredUniverses(_) => @lib.str("UndeclaredUniverse")
    BadVariance(_, _, _) => @lib.str("BadVariance")
    UndeclaredUsedVariables(_, _, _) => @lib.str("UndeclaredUsedVariables")
    IllFormedConstant(_, _) => @lib.str("IllFormedConstant")
    IllFormedInductive(_, _) => @lib.str("IllFormedInductive")
    TooLargeArrayLiteral(_) => @lib.str("TooLargeArrayLiteral")
  }
}

///|
/// [explain_exn e]
pub fn explain_exn(e : Error) -> @lib.Pp {
  match @lib.Loc::strip(e) {
    @vernac.SysError(msg) | @sysio.SysError(msg) =>
      @lib.hov(
        0,
        chk_anomaly_string() +
        @lib.str("uncaught exception Sys_error ") +
        chk_guill(msg) +
        chk_report(),
      )
    @lib.UserError(_, pps) => @lib.hov(1, @lib.str("User error: ") + pps)
    @clib.NotFound =>
      @lib.hov(
        0,
        chk_anomaly_string() +
        @lib.str("uncaught exception Not_found") +
        chk_report(),
      )
    Failure(s) =>
      @lib.hov(0, @lib.str("Failure: ") + @lib.str(s) + chk_report())
    @clib.InvalidArgument(s) =>
      @lib.hov(
        0,
        chk_anomaly_string() +
        @lib.str("uncaught exception Invalid_argument ") +
        chk_guill(s) +
        chk_report(),
      )
    @kernel.UniverseInconsistency(_) as i => {
      let msg = if @lib.CDebug::get_flag(@lib.CDebug::misc()) {
        @lib.str(".") +
        @lib.spc() +
        @kernel.explain_universe_inconsistency(i, pru=l => l.raw_pr())
      } else {
        @lib.mt()
      }
      @lib.hov(
        0,
        @lib.str("Error: Universe inconsistency") + msg + @lib.str("."),
      )
    }
    @kernel.EliminationErrorExn(err) => {
      let msg = if @lib.CDebug::get_flag(@lib.CDebug::misc()) {
        @lib.str(".") +
        @lib.spc() +
        @kernel.explain_elimination_error(@kernel.quality_raw_printer, err)
      } else {
        @lib.mt()
      }
      @lib.hov(0, @lib.str("Error: Elimination error") + msg + @lib.str("."))
    }
    @kernel.TypeError(ctx, te) =>
      @lib.hov(0, @lib.str("Type error: ") + chk_type_error_name(ctx, te))
    @kernel.InductiveError(_, _) =>
      @lib.hov(0, @lib.str("Error related to inductive types"))
    InductiveMismatch(mind, field) =>
      @lib.hov(
        0,
        mind.print() +
        @lib.str(": field ") +
        @lib.str(field) +
        @lib.str(" is incorrect."),
      )
    BadConstant(cst, why) => @lib.hov(0, cst.print() + @lib.spc() + why)
    @kernel.ModuleTypingError(_) => @lib.hov(0, @lib.str("Module typing error"))
    // for anomalies and other uncaught exceptions
    _ => chk_print_other(e)
  }
}

///|
/// [CErrors.exit_code e] with the handlers of upstream's rocqchk (see the
/// header): 1 for the errors that a handler prints, 129 for the others.
fn chk_exit_code(e : Error) -> Int32 {
  match @lib.Loc::strip(e) {
    @lib.UserError(_, _) | @lib.WarnError(_, _, _) => 1
    _ => 129
  }
}

///|
/// [CErrors.print e] with the handlers of upstream's rocqchk (see the
/// header): warnings as errors print their message, anything else (not a
/// user error, which [explain_exn] prints) is an anomaly.
fn chk_print_other(e : Error) -> @lib.Pp {
  match @lib.Loc::strip(e) {
    @lib.WarnError(_, pp, _) => pp
    @lib.Anomaly(_, _, _) => @lib.CErrors::print(e)
    e => {
      let raw = match e {
        @clib.Exit => "Uncaught exception Stdlib.Exit."
        e => "Uncaught exception " + e.to_string() + "."
      }
      @lib.hov(0, @lib.str("Anomaly") + @lib.spc() + @lib.quote(@lib.str(raw))) +
      @lib.spc() +
      @lib.hov(
        0,
        @lib.str("Please report at ") +
        @lib.str(@lib.wwwbugtracker) +
        @lib.str("."),
      )
    }
  }
}

///|
/// [profile] (-profile FILE: recorded only, see the header)
let chk_profile : Ref[String?] = Ref(None)

///|
/// [parse_args argv]
fn chk_parse_args(args : Array[String]) -> Unit raise {
  let n = args.length()
  let mut i = 0
  while i < n {
    let rem = n - i - 1
    match args[i] {
      "-impredicative-set" => chk_impredicative_set.val = true
      "-indices-matter" => chk_indices_matter.val = true
      "-bytecode-compiler" if rem >= 1 && args[i + 1] == "yes" => {
        chk_enable_vm.val = true
        i += 1
      }
      "-bytecode-compiler" if rem >= 1 && args[i + 1] == "no" => {
        chk_enable_vm.val = false
        i += 1
      }
      "-coqlib" if rem >= 1 => {
        let s = args[i + 1]
        if !@vernac.system_exists_dir(s) {
          chk_fatal_error(
            @lib.str("Directory '") + @lib.str(s) + @lib.str("' does not exist"),
            1,
          )
        }
        chk_coqlib.val = Some(s)
        i += 1
      }
      "-boot" => chk_boot.val = true
      "-Q" | "-R" if rem >= 2 => {
        chk_set_include(args[i + 1], args[i + 2])
        i += 2
      }
      "-Q" | "-R" if rem < 2 => chk_usage(1)
      "-package" if rem >= 1 => {
        chk_packages.val = chk_packages.val.prepend(args[i + 1])
        i += 1
      }
      "-package" => chk_usage(1)
      "-d" if rem >= 1 => {
        @lib.CDebug::set_flags(args[i + 1])
        i += 1
      }
      "-debug" => @lib.CDebug::set_flags("all")
      "-profile" if rem >= 1 => {
        chk_profile.val = Some(args[i + 1])
        i += 1
      }
      "-profile" => chk_usage(1)
      "-where" => {
        let env = @boot.Env::init_with(coqlib=chk_coqlib.val)
        let rocqlib = env.coqlib().to_string()
        @sysio.print_string(rocqlib + "\n")
        @boot.exit(0)
      }
      "-?" | "-h" | "-H" | "-help" | "--help" => chk_usage(0)
      "-v" | "--version" => chk_version()
      "-m" | "--memory" => memory_stat.val = true
      "-o" | "--output-context" => chk_output_context.val = true
      "-axiom-free" => axiom_free.val = true
      "-admit" if rem >= 1 => {
        chk_try_add_path(args[i + 1], chk_admit_list)
        i += 1
      }
      "-admit" => chk_usage(1)
      "-norec" if rem >= 1 => {
        chk_try_add_path(args[i + 1], chk_norec_list)
        i += 1
      }
      "-norec" => chk_usage(1)
      "-silent" => @lib.quiet.val = true
      s if s != "" && s[0] == '-' =>
        chk_fatal_error(@lib.str("Unknown option ") + @lib.str(s), 1)
      s => chk_try_add_path(s, chk_compile_list)
    }
    i += 1
  }
}

///|
/// The body of [init_with_argv argv] (after the feeder is added).
fn chk_init(args : Array[String]) -> @kernel.SafeEnvironment raise {
  chk_parse_args(args)
  let coqenv = @boot.Env::maybe_init(boot=chk_boot.val, coqlib=chk_coqlib.val, warn_ignored_coqlib=() => {
    @sysinit.warn_ignored_coqlib()
  })
  if !@lib.quiet.val {
    chk_print_header(coqenv)
  }
  match coqenv {
    Boot => ()
    Env(coqenv) => chk_init_load_path(coqenv)
  }
  // additional loadpath, given with -R/-Q options
  chk_resolve_packages()
  for inc in chk_includes.val.rev() {
    chk_add_rec_path(inc.0, inc.1)
  }
  chk_includes.val = @list.List([])
  chk_make_senv()
}

///|
/// [init_with_argv argv]
fn chk_init_with_argv(args : Array[String]) -> @kernel.SafeEnvironment {
  ignore(
    @lib.Feedback::add_feeder(
      @lib.Feedback::console_feedback_listener(s => @sysio.prerr_string(s)),
    ),
  )
  chk_init(args) catch {
    e =>
      chk_fatal_error(
        @lib.str("Error during initialization :") + explain_exn(e),
        chk_exit_code(e),
      )
  }
}

///|
/// [run senv]
fn chk_run(senv : @kernel.SafeEnvironment) -> (@kernel.SafeEnvironment, Axioms) {
  try {
    let res = chk_compile_files(senv)
    chk_flush_all()
    res
  } catch {
    e => chk_fatal_error(explain_exn(e), chk_exit_code(e))
  }
}

///|
/// [Coqchk_main.main ()]: `rocq check ARGS` (see the header).
pub fn rocqchk_main(args : Array[String]) -> Unit {
  @boot.at_exit(chk_flush_all)
  let senv = chk_init_with_argv(args)
  let (senv, axioms) = chk_run(senv)
  let env = @kernel.env_of_safe_env(senv)
  stats(env, if chk_output_context.val { Some(axioms) } else { None })
  if axiom_free.val && !is_axiom_free(env, axioms) {
    chk_fatal_error(
      @lib.str("Axioms or unsafe features found (-axiom-free)."),
      1,
    )
  }
  @boot.exit(0)
}

///|
/// The global state of the checker back to its initial value (for
/// [rocqchk_capture]).
fn chk_reset() -> Unit {
  chk_libraries_table.val = @sorted_map.SortedMap::empty()
  chk_opaque_tables.val = @sorted_map.SortedMap::empty()
  chk_load_paths.val = (@list.List([]), @list.List([]))
  chk_depgraph.val = @sorted_map.SortedMap::empty()
  chk_includes.val = @list.List([])
  chk_packages.val = @list.List([])
  chk_impredicative_set.val = false
  chk_boot.val = false
  chk_coqlib.val = None
  chk_indices_matter.val = false
  chk_enable_vm.val = false
  chk_output_context.val = false
  chk_profile.val = None
  chk_admit_list.clear()
  chk_norec_list.clear()
  chk_compile_list.clear()
  axiom_free.val = false
  enable_vm.val = false
  @kernel.vm_compile_with_env_flag.val = false
  memory_stat.val = false
}

///|
/// [rocqchk_main args] as a function, for tests: the checker state is
/// reset first, the messages are returned instead of printed, and the
/// error that would end the program is returned as the text [main] prints
/// after "Fatal Error: " (with "Error during initialization :" for an
/// error of the initialization), followed by its exit code; options that
/// exit ([-h], [-v], [-where]) must not be given. [Flags.quiet] is
/// restored.
pub fn rocqchk_capture(args : Array[String]) -> String {
  chk_reset()
  let quiet0 = @lib.quiet.val
  defer {
    @lib.quiet.val = quiet0
  }
  let buf = StringBuilder()
  let fid = @lib.Feedback::add_feeder(
    @lib.Feedback::console_feedback_listener(s => buf.write_string(s)),
  )
  defer @lib.Feedback::del_feeder(fid)
  let fatal = (pp : @lib.Pp, code : Int32) => {
    buf.write_string(
      "Fatal Error: " +
      @lib.string_of_ppcmds(@lib.hov(0, pp)) +
      "\n[exit \{code}]\n",
    )
  }
  let senv = chk_init(args) catch {
    e => {
      fatal(
        @lib.str("Error during initialization :") + explain_exn(e),
        chk_exit_code(e),
      )
      return buf.to_string()
    }
  }
  let (senv, axioms) = chk_compile_files(senv) catch {
    e => {
      fatal(explain_exn(e), chk_exit_code(e))
      return buf.to_string()
    }
  }
  let env = @kernel.env_of_safe_env(senv)
  stats(env, if chk_output_context.val { Some(axioms) } else { None })
  if axiom_free.val && !is_axiom_free(env, axioms) {
    fatal(@lib.str("Axioms or unsafe features found (-axiom-free)."), 1)
  }
  buf.to_string()
}
