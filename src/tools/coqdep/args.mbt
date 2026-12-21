// Port of tools/coqdep/lib/args.ml
//
// Deviations:
// - [Args.t] is [Args]; its lists are arrays, extended in place at their
//   end (OCaml prepends, then reverses at the end of [parse]).
// - [usage ()] ends with OCaml's [exit 1]: here [coqdep_exit(1)], which
//   raises [CoqdepExit(1)] up to [Rocqdep_main.main], where the exit
//   happens (no handler in between catches it, as nothing catches OCaml's
//   [exit]). The [eprintf]s go to the buffered [stderr] channel (io.mbt),
//   flushed by the final ["%!"].
// - [warning_fn] of [read_project_file] is [warn_project_file], whose
//   [WarnError] (when the warning is an error) propagates.

///|
/// [Args.t]
priv struct Args {
  boot : Bool
  coqlib : String?
  sort : Bool
  vos : Bool
  noglob : Bool
  ml_path : Array[String]
  vo_path : Array[(Bool, String, String)]
  packages : Array[String]
  dyndep : String
  worker : String?
  files : Array[String]
}

///|
/// [Args.make ()]
fn Args::make() -> Args {
  {
    boot: false,
    coqlib: None,
    sort: false,
    vos: false,
    noglob: false,
    ml_path: [],
    vo_path: [],
    packages: [],
    dyndep: "both",
    worker: None,
    files: [],
  }
}

///|
/// [warn_unknown_option]
let warn_unknown_option : @lib.WarnMsg[String] = cw_create_shared(
  name="unknown-option",
  opt => @lib.str("Unknown option \"") + @lib.str(opt) + @lib.str("\"."),
)

///|
/// OCaml's [exit n] in coqdep (see the header).
priv suberror CoqdepExit {
  CoqdepExit(Int32)
}

///|
fn[T] coqdep_exit(n : Int32) -> T raise CoqdepExit {
  raise CoqdepExit(n)
}

///|
/// [Args.usage ()]
fn[T] usage() -> T raise CoqdepExit {
  eprintf(" usage: rocq dep [options] <filename>+\n")
  eprintf(" options:\n")
  eprintf(
    "  -boot : For rocq developers, prints dependencies over rocq library files (omitted by default).\n",
  )
  eprintf("  -sort : output the given file name ordered by dependencies\n")
  eprintf("  -noglob | -no-glob : \n")
  eprintf("  -noinit : currently no effect\n")
  eprintf(
    "  -f file : read -I, -Q, -R and filenames from _CoqProject-formatted file.\n",
  )
  eprintf("  -I dir : add (non recursively) dir to ocaml path\n")
  eprintf(
    "  -R dir logname : add and import dir recursively to rocq load path under logical name logname\n",
  )
  eprintf(
    "  -Q dir logname : add (recursively) and open (non recursively) dir to rocq load path under logical name logname\n",
  )
  eprintf(
    "  -package pkg : add the given Rocq (findlib) package to the load path\n",
  )
  eprintf("  -vos : also output dependencies about .vos files\n")
  eprintf(
    "  -exclude-dir dir : skip subdirectories named 'dir' during -R/-Q search\n",
  )
  eprintf("  -coqlib dir : set the rocq core library directory\n")
  eprintf(
    "  -dyndep (opt|byte|both|no|var) : set how dependencies over ML modules are printed\n",
  )
  eprintf("  -worker WORKER : output WORKER instead of the rocqworker path\n")
  eprintf("  -w (w1,..,wn) : configure display of warnings\n")
  flush_stderr() // flush
  coqdep_exit(1)
}

///|
/// [warn_project_file]
let warn_project_file : @lib.WarnMsg[String] = cw_create_shared(
  name="project-file",
  category=@lib.CoreCategories::filesystem(),
  @lib.str,
)

///|
/// [add_ml_path st f]
fn add_ml_path(st : Args, f : String) -> Args {
  st.ml_path.push(f)
  st
}

///|
/// [add_vo_path st (isr, path, logic)]
fn add_vo_path(st : Args, x : (Bool, String, String)) -> Args {
  let (isr, path, logic) = x
  let logic = if logic == "Coq" { "Corelib" } else { logic }
  st.vo_path.push((isr, path, logic))
  st
}

///|
/// [add_file st f]
fn add_file(st : Args, f : String) -> Args {
  st.files.push(f)
  st
}

///|
/// [add_from_coqproject st f]
fn add_from_coqproject(st : Args, f : String) -> Args raise {
  let project = read_project_file(warning_fn=s => warn_project_file.warn(s), f) catch {
    ParsingError(msg) => cannot_parse_project_file(f, msg)
    UnableToOpenProjectFile(msg) => cannot_open_project_file(msg)
    e => raise e
  }
  let mut st = st
  for x in project.ml_includes {
    st = add_ml_path(st, x.thing.path)
  }
  for x in project.q_includes {
    st = add_vo_path(st, (false, x.thing.0.path, x.thing.1))
  }
  for x in project.r_includes {
    st = add_vo_path(st, (true, x.thing.0.path, x.thing.1))
  }
  for x in all_files(project) {
    st = add_file(st, x.thing)
  }
  st
}

///|
/// [Args.parse st args]
fn Args::parse(st : Args, args : Array[String]) -> Args raise {
  let mut st = st
  let mut ll = args[:]
  while true {
    match ll {
      ["-boot", .. rest] => {
        st = { ..st, boot: true, }
        ll = rest
      }
      ["-sort", .. rest] => {
        st = { ..st, sort: true, }
        ll = rest
      }
      ["-vos", .. rest] => {
        st = { ..st, vos: true, }
        ll = rest
      }
      ["-noglob" | "-no-glob", .. rest] => {
        st = { ..st, noglob: true, }
        ll = rest
      }
      ["-noinit", .. rest] => ll = rest // do nothing
      ["-f", f, .. rest] => {
        st = add_from_coqproject(st, f)
        ll = rest
      }
      ["-I", r, .. rest] => {
        st = add_ml_path(st, r)
        ll = rest
      }
      ["-I"] => usage()
      ["-R", r, ln, .. rest] => {
        st = add_vo_path(st, (true, r, ln))
        ll = rest
      }
      ["-Q", r, ln, .. rest] => {
        st = add_vo_path(st, (false, r, ln))
        ll = rest
      }
      ["-Q" | "-R"] | ["-Q" | "-R", _] => usage()
      ["-package", p, .. rest] => {
        st.packages.push(p)
        ll = rest
      }
      ["-package"] => usage()
      ["-exclude-dir", r, .. rest] => {
        exclude_directory(r)
        ll = rest
      }
      ["-exclude-dir"] => usage()
      ["-coqlib", r, .. rest] => {
        st = { ..st, coqlib: Some(r), }
        ll = rest
      }
      ["-coqlib"] => usage()
      ["-dyndep", dyndep, .. rest] => {
        st = { ..st, dyndep, }
        ll = rest
      }
      ["-worker", w, .. rest] => {
        st = { ..st, worker: Some(w), }
        ll = rest
      }
      ["-w", w, .. rest] => {
        let w = if w == "none" {
          w
        } else {
          @lib.CWarnings::get_flags() + "," + w
        }
        @lib.CWarnings::set_flags(w)
        ll = rest
      }
      ["-h" | "--help" | "-help", ..] => usage()
      [opt, .. rest] if opt.length() > 0 && opt[0] == '-' => {
        warn_unknown_option.warn(opt)
        ll = rest
      }
      [f, .. rest] => {
        st = add_file(st, f)
        ll = rest
      }
      [] => break
    }
  }
  // the arrays are in order ([List.rev] of OCaml's prepended lists)
  st
}
