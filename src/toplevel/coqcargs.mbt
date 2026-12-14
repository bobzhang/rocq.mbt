// Port of toplevel/coqcargs.ml: the options specific to [rocq compile].
//
// Deviations:
// - [Coqcargs.t] is [Coqcargs]; [compilation_mode] is [CompilationMode],
//   [glob_output] is [CoqcGlobOutput]; [default] is [coqcargs_default].
// - Argument lists are [@list.List[String]], as in src/sysinit.

///|
/// [Coqcargs.compilation_mode]
#derive(Eq, Debug)
pub(all) enum CompilationMode {
  BuildVo
  BuildVos
  BuildVok
}

///|
/// [Coqcargs.glob_output]
#derive(Eq, Debug)
pub(all) enum CoqcGlobOutput {
  NoGlob
  /// Single file for all coqc arguments
  GlobFile(String)
}

///|
/// [Coqcargs.t]
#derive(Eq, Debug)
pub(all) struct Coqcargs {
  compilation_mode : CompilationMode
  compile_file : String?
  compilation_output_name : String?
  beautify : Bool
  glob_out : CoqcGlobOutput?
  output_context : Bool
}

///|
/// [Coqcargs.default]
pub let coqcargs_default : Coqcargs = {
  compilation_mode: BuildVo,
  compile_file: None,
  compilation_output_name: None,
  beautify: false,
  glob_out: None,
  output_context: false,
}

///|
/// [depr opt]
fn coqcargs_depr(opt : String) -> Unit {
  @lib.Feedback::msg_warning(
    @lib.seq([
      @lib.str("Option "),
      @lib.str(opt),
      @lib.str(" is a noop and deprecated"),
    ]),
  )
}

///|
/// [fatal_error exn] (XXX Remove this duplication with Coqargs)
fn[T] coqcargs_fatal_error(exn : Error) -> T {
  @vernac.in_phase(phase=ParsingCommandLine, e => @vernac.print_err_exn(e), exn)
  let exit_code = @lib.CErrors::exit_code(exn)
  @boot.exit(exit_code)
}

///|
/// [error_missing_arg s]
fn[T] coqcargs_error_missing_arg(s : String) -> T {
  eprintln("Error: extra argument expected after option " + s)
  eprintln("See -help for the syntax of supported options")
  @boot.exit(1)
}

///|
/// [arg_error msg]
fn[T] coqcargs_arg_error(msg : @lib.Pp) -> T raise {
  @lib.user_err(msg)
}

///|
/// [is_dash_argument s]
fn coqcargs_is_dash_argument(s : String) -> Bool {
  s.length() > 0 && s[0] == '-'
}

///|
/// [add_compile copts s] (the inner function)
fn coqcargs_add_compile_inner(copts : Coqcargs, s : String) -> Coqcargs raise {
  if coqcargs_is_dash_argument(s) {
    coqcargs_arg_error(@lib.str("Unknown option ") + @lib.str(s))
  }
  // make the file name explicit; needed not to break up Rocq loadpath
  // stuff.
  let s = if @boot.Filename::is_implicit(s) {
    @boot.Filename::concat(@boot.filename_current_dir_name, s)
  } else {
    s
  }
  { ..copts, compile_file: Some(s), }
}

///|
/// [add_compile copts v_file]
fn coqcargs_add_compile(copts : Coqcargs, v_file : String) -> Coqcargs raise {
  match copts.compile_file {
    Some(first) =>
      coqcargs_arg_error(
        @lib.str("More than one file to compile: ") +
        @lib.str(first) +
        @lib.spc() +
        @lib.str("and ") +
        @lib.str(v_file),
      )
    None => coqcargs_add_compile_inner(copts, v_file)
  }
}

///|
/// [Coqcargs.parse arglist]
pub fn coqcargs_parse(arglist : @list.List[String]) -> Coqcargs {
  let mut args = arglist
  let extras : Array[String] = []
  let mut oval = coqcargs_default
  while true {
    match args {
      Empty => break
      More(opt, tail=rem) => {
        args = rem
        let next = () => {
          match args {
            More(x, tail=rem) => {
              args = rem
              x
            }
            Empty => coqcargs_error_missing_arg(opt)
          }
        }
        oval = match opt {
          // Deprecated options
          "-opt" | "-byte" => {
            coqcargs_depr(opt)
            oval
          }
          "-image" => {
            coqcargs_depr(opt)
            let _ = next()
            oval
          }
          // Non deprecated options
          "-output-context" => { ..oval, output_context: true, }
          "-beautify" => { ..oval, beautify: true, }
          // Output filename
          "-o" => { ..oval, compilation_output_name: Some(next()), }
          "-vos" => {
            @vernac.load_vos_libraries.val = true
            { ..oval, compilation_mode: BuildVos, }
          }
          "-vok" => {
            @vernac.load_vos_libraries.val = true
            { ..oval, compilation_mode: BuildVok, }
          }
          // Glob options
          "-no-glob" | "-noglob" => { ..oval, glob_out: Some(NoGlob), }
          "-dump-glob" => {
            let file = next()
            { ..oval, glob_out: Some(GlobFile(file)), }
          }
          // Rest
          s => {
            extras.push(s)
            oval
          }
        }
      }
    }
  }
  try {
    let mut args = oval
    for f in extras {
      args = coqcargs_add_compile(args, f)
    }
    args
  } catch {
    any => coqcargs_fatal_error(any)
  }
}
