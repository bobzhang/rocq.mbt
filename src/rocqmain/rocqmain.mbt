// Port of topbin/rocq.ml (the [rocq] command; its executable is
// src/topbin), with the parts of
// topbin/rocqshim.ml and topbin/rocqworker.ml it needs.
//
// Deviations:
// - No worker processes: upstream [rocq compile] / [rocq repl] exec the
//   [rocqworker] executable ([--kind=compile] / [--kind=repl]), found
//   through Findlib; here the corresponding toplevels ([Coqc.main],
//   [Coqtop.start_coq coqtop_toplevel]) run in this process, after the OS
//   hooks are installed ([@toplevel.install_os_hooks]) and
//   [Rocqshim.init] has run (queries answered, Boot.Env initialised).
//   [-debug-shim] therefore only prints the name of the toplevel that
//   runs (no OCAMLPATH: there is no Findlib).
//   [putenv_from_file] (the ROCQ environment file of the shim) is done by
//   Boot.Env's own reading of coq_environment.txt.
// - The plugins linked in the program (statically: see PORTING.md,
//   Plugins) are the Ltac plugin, tauto, Number/String Notation, cc,
//   firstorder, derive, extraction, extraction_moonbit, btauto, rtauto, ring, nsatz,
//   ssrmatching, ssreflect, ssreflect_rewrite, micromega (with its core)
//   and zify, and the two plugins of the rocq-micromega-plugin package
//   (rocq-micromega-plugin.plugin and .tify, src/plugins/micromega_plugin
//   and src/plugins/micromega_tify); their initialisation runs because
//   this package imports them. The file operations of micromega's
//   persistent caches (also used by rocq-micromega-plugin's) are installed
//   with the OS hooks ([install_micromega_cache_fs]).
// - The programs of the subcommands check (rocqchk, src/checker), votour
//   (src/checker/votour.mbt), dep (rocqdep, src/tools/coqdep), doc
//   (rocqdoc, src/tools/coqdoc), wc (rocqwc, src/tools/rocqwc), tex
//   (rocqtex, src/tools/rocqtex) and makefile (rocq_makefile,
//   src/tools/rocqmakefile) are linked in and run in this process (after
//   the OS hooks are installed) instead of being exec'd; the programs that
//   print their own name are given [argv0 ^ " " ^ subcommand].
// - Subcommands whose programs are not ported (native-precompile,
//   preprocess-mlg (use [moon run src/coqpp]), find, workmgr,
//   timelog2html, repl-with-drop, print-mod-uid) print an error and exit
//   with code 1.
// - [rocqworker]'s proof/query/tactic workers do not exist (see src/stm).
// - Not in upstream: the program first raises its stack limit and
//   re-executes itself ([@toplevel.os_grow_stack]), as OCaml 5's stack
//   grows up to 1 GiB.
// - Not in upstream: the program installs the worker process of the
//   native compiler (src/nativepipe, running Wasmoon in src/nativeworker)
//   as the WebAssembly engine of the native compiler (src/nativecomp).

///|
/// [Rocqshim.init_opts] (the part [try_run_queries] uses)
priv struct ShimOpts {
  boot : Bool
  coqlib : String?
  queries : Array[@boot.Query]
}

///|
/// [Rocqshim.parse_query]
fn shim_parse_query(s : String) -> @boot.Query? {
  match s {
    "-config" | "--config" => Some(PrintConfig)
    "-where" => Some(PrintWhere)
    "-v" | "-version" | "--version" => Some(PrintVersion)
    "-print-version" | "--print-version" => Some(PrintMachineReadableVersion)
    _ => None
  }
}

///|
/// [Rocqshim.parse_args]
fn shim_parse_args(args : Array[String]) -> ShimOpts {
  let mut boot = false
  let mut coqlib = None
  let queries = []
  let mut i = 0
  while i < args.length() {
    match args[i] {
      "-boot" => boot = true
      "-coqlib" if i + 1 < args.length() => {
        coqlib = Some(args[i + 1])
        i += 1
      }
      "-I" if i + 1 < args.length() => i += 1
      arg =>
        match shim_parse_query(arg) {
          Some(q) => queries.push(q)
          None => ()
        }
    }
    i += 1
  }
  { boot, coqlib, queries, }
}

///|
/// [Rocqshim.boot_env opts]
fn shim_boot_env(opts : ShimOpts) -> Unit raise {
  match
    @boot.Env::print_queries_maybe_init(
      warn_ignored_coqlib=() => (),
      boot=opts.boot,
      coqlib=opts.coqlib,
      None,
      @list.List(opts.queries),
    ) {
    Ok(_) => ()
    Err(msg) => {
      eprintln(msg)
      @boot.exit(1)
    }
  }
}

///|
/// [Rocqshim.init opts args] (run before the worker): answers the queries
/// and exits (0) if there are any. [Findlib.init] does nothing (no
/// Findlib), so [-debug-shim] prints no OCAMLPATH.
fn shim_init(args : Array[String]) -> Unit raise {
  let opts = shim_parse_args(args)
  shim_boot_env(opts)
  if !opts.queries.is_empty() {
    @boot.exit(0)
  }
}

///|
/// [Rocqshim.try_run_queries]
fn shim_try_run_queries(args : Array[String]) -> Bool raise {
  let opts = shim_parse_args(args)
  if opts.queries.is_empty() {
    false
  } else {
    shim_boot_env(opts)
    true
  }
}

///|
/// [Rocq.subcommand]
priv enum Subcommand {
  Compile
  Repl
  ReplWithDrop
  NativePrecompile
  Check
  Votour
  PpMlg
  Dep
  Find
  Doc
  Wc
  Workmgr
  Tex
  Makefile
  Timelog2Html
  PrintModUid
}

///|
let subcommands : Array[(String, String, Subcommand)] = [
  ("compile", "Compile a Rocq source file", Compile),
  ("c", "Alias for compile", Compile),
  ("repl", "Interactive read-eval-print loop", Repl),
  ("top", "Alias for repl", Repl),
  ("repl-with-drop", "repl with Drop command", ReplWithDrop),
  ("top-with-drop", "Alias for repl-with-drop", ReplWithDrop),
  (
    "native-precompile",
    "Preprocess a compiled Rocq file for use by native_compute",
    NativePrecompile,
  ),
  ("check", "Check a compiled Rocq file (alias for command rocqchk)", Check),
  ("votour", "Low level debugging of compiled files", Votour),
  (
    "preprocess-mlg",
    "Preprocess Rocq grammar files (.mlg) to produce OCaml sources",
    PpMlg,
  ),
  ("pp-mlg", "Alias for preprocess-mlg", PpMlg),
  ("dep", "Print dependencies for compiling Rocq files", Dep),
  ("find", "Print load-path information for Rocq findlib packages", Find),
  ("doc", "Generate documentation from a Rocq source file", Doc),
  ("wc", "Count lines of code in a Rocq source file", Wc),
  ("workmgr", "Control the number of parallel workers used by Rocq", Workmgr),
  ("tex", "Process Rocq code in a Latex document", Tex),
  ("makefile", "Generate a Makefile to compile a Rocq project", Makefile),
  (
    "timelog2html",
    "Combine timing information and a Rocq source file",
    Timelog2Html,
  ),
  (
    "print-mod-uid",
    "Print the native-compile name of the library in a .vo file (internal)",
    PrintModUid,
  ),
]

///|
/// [print_usage fmt ()]
fn usage_text() -> String {
  let mut longest_subcmd = 0
  for s in subcommands {
    if s.0.length() > longest_subcmd {
      longest_subcmd = s.0.length()
    }
  }
  let lines = subcommands.map(s => {
    let (cmd, doc, _) = s
    let separator = " ".repeat(3 + longest_subcmd - cmd.length())
    "    " + cmd + separator + doc
  })
  "Usage: rocq [-debug-shim] {-v|--version|--print-version|--help|SUBCOMMAND} [ARGUMENTS...]\n" +
  "\n  -v, --version: print human readable version info" +
  "\n  --print-version: print machine readable version info" +
  "\n\n" +
  "Supported subcommands:\n\n" +
  lines.join("\n") +
  "\n" +
  "\n" +
  "Use \"rocq subcommand --help\" to get more information about a given subcommand.\n"
}

///|
/// [fatal_error fmt]: print on stderr and exit 1.
fn[T] fatal_error(msg : String) -> T {
  eprint_no_nl(msg)
  @boot.exit(1)
}

///|
/// [prerr_string] (the messages end with a newline).
fn eprint_no_nl(s : String) -> Unit {
  if s.has_suffix("\n") {
    eprintln(s.unsafe_substring(start=0, end=s.length() - 1))
  } else {
    eprintln(s)
  }
}

///|
/// [error_usage ()]
fn[T] error_usage() -> T {
  fatal_error(usage_text())
}

///|
/// [run_subcommand opts args cmd]
fn run_subcommand(
  debug_shim : Bool,
  argv0 : String,
  name : String,
  args : Array[String],
  cmd : Subcommand,
) -> Unit raise {
  match cmd {
    // [with_worker opts kind args]: [Rocqshim.init opts args] first
    Compile => {
      @toplevel.install_os_hooks()
      install_micromega_cache_fs()
      shim_init(args)
      if debug_shim {
        eprintln("Using rocqworker --kind=compile (in process)")
      }
      @toplevel.coqc_main_entry(@list.List(args))
    }
    Repl => {
      @toplevel.install_os_hooks()
      install_micromega_cache_fs()
      shim_init(args)
      if debug_shim {
        eprintln("Using rocqworker --kind=repl (in process)")
      }
      @toplevel.start_coq(@toplevel.coqtop_toplevel, @list.List(args))
    }
    // [exec_or_create_process prog args] of the other subcommands: the
    // programs run in this process (see the header)
    Check => {
      @toplevel.install_os_hooks()
      @checker.rocqchk_main(args)
    }
    Votour => {
      @toplevel.install_os_hooks()
      @checker.votour_main(args)
    }
    Dep => {
      @toplevel.install_os_hooks()
      @coqdep.coqdep_main(args)
    }
    Doc => {
      @toplevel.install_os_hooks()
      @coqdoc.rocqdoc_main(prog=argv0 + " doc", args)
    }
    Wc => {
      @toplevel.install_os_hooks()
      @rocqwc.rocqwc_main(args)
    }
    Tex => {
      @toplevel.install_os_hooks()
      @rocqtex.rocqtex_main(prog=argv0 + " tex", args)
    }
    Makefile => {
      @toplevel.install_os_hooks()
      @rocqmakefile.rocqmakefile_main(prog=[argv0, "makefile"], args)
    }
    _ =>
      fatal_error(
        "Error: the subcommand " +
        name +
        " is not available in the MoonBit port of Rocq.\n",
      )
  }
}

///|
/// Not in upstream: the file operations of micromega's persistent caches
/// (.lia.cache, .nia.cache, .nra.cache, .csdp.cache: see
/// src/plugins/micromega/persistent_cache.mbt), on moonbitlang/x/fs.
fn install_micromega_cache_fs() -> Unit {
  @micromega.set_pcache_file_system({
    read: f => {
      if !@fs.path_exists(f) {
        @fs.write_bytes_to_file(f, b"")
      }
      @fs.read_file_to_bytes(f)
    },
    write: (f, data) => @fs.write_bytes_to_file(f, data),
    append: (f, data) => {
      let old = if @fs.path_exists(f) { @fs.read_file_to_bytes(f) } else { b"" }
      let buf = @buffer.new()
      buf.write_bytesview(old)
      buf.write_bytesview(data)
      @fs.write_bytes_to_file(f, buf.to_bytes())
    },
  })
}

///|
/// The [rocq] command ([main] of topbin/rocq.ml). Programs that link more
/// plugins (importing their packages, whose initialisation declares them:
/// see PORTING.md, Plugins) call it from their [main].
pub fn run() -> Unit {
  let argv = @env.args()
  // the stack of OCaml 5 (see [@toplevel.os_grow_stack])
  @toplevel.os_grow_stack(argv)
  // the WebAssembly engine of the native compiler (native_compute)
  @nativepipe.install()
  if argv.length() < 2 {
    error_usage()
  }
  let args = argv[1:].to_owned()
  // [Rocqshim.parse_opts]
  let (debug_shim, args) = if args.length() > 0 && args[0] == "-debug-shim" {
    (true, args[1:].to_owned())
  } else {
    (false, args)
  }
  try {
    match args {
      // help prints
      ["-h" | "-H" | "-help" | "--help", ..] => {
        print_no_nl(usage_text())
        @boot.exit(0)
      }
      [cmd, .. rest] =>
        match subcommands.search_by(s => s.0 == cmd) {
          Some(i) =>
            run_subcommand(
              debug_shim,
              argv[0],
              cmd,
              rest.to_owned(),
              subcommands[i].2,
            )
          None => {
            @toplevel.install_os_hooks()
            if !shim_try_run_queries(args) {
              fatal_error("Unknown subcommand " + cmd + "\n" + usage_text())
            }
          }
        }
      [] => error_usage()
    }
  } catch {
    e => {
      // uncaught exception (upstream: printed by the OCaml runtime)
      @vernac.print_err_exn(e)
      @boot.exit(2)
    }
  }
}

///|
/// [print_string] (the messages end with a newline).
fn print_no_nl(s : String) -> Unit {
  if s.has_suffix("\n") {
    println(s.unsafe_substring(start=0, end=s.length() - 1))
  } else {
    println(s)
  }
}
