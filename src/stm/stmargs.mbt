// Port of stm/stmargs.ml (+ stmargs.mli): the command-line options of the
// STM.
//
// Deviations:
// - [parse_args] is [Stmargs::parse_args]; the argument lists are
//   [@list.List]s. [usage] is [stmargs_usage].
// - [Spawned.main_channel] / [Spawned.control_channel] (spawned.ml is not
//   ported: no worker processes) are the private references
//   [spawned_main_channel] / [spawned_control_channel], set as upstream by
//   [-main-channel] / [-control-channel] and otherwise unused.
//   [Spawned.chandescr] is [SpawnedChandescr].
// - [int_of_string] (ports of [-main-channel host:portr:portw]) is
//   [@string.parse_int] (raising [Failure "int_of_string"]).
// - [fatal_error] prints the error with [@vernac.print_err_exn] in the phase
//   [ParsingCommandLine] and exits with [@lib.CErrors::exit_code] through
//   [@boot.exit]; [Coqargs.error_wrong_arg] / [error_missing_arg] exit
//   themselves (see src/sysinit/coqargs.mbt).
// - [set_worker_id] with ["master"] aborts ([assert]).

///|
/// [Spawned.chandescr]
#derive(Eq, Debug)
enum SpawnedChandescr {
  AnonPipe
  Socket(String, Int32, Int32)
}

///|
/// [Spawned.main_channel]
let spawned_main_channel : Ref[SpawnedChandescr?] = Ref(None)

///|
/// [Spawned.control_channel]
let spawned_control_channel : Ref[SpawnedChandescr?] = Ref(None)

///|
/// The module [Stmargs].
pub enum Stmargs {}

///|
/// [fatal_error exn]
fn[T] stmargs_fatal_error(exn : Error) -> T {
  @vernac.in_phase(phase=ParsingCommandLine, e => @vernac.print_err_exn(e), exn)
  let exit_code = @lib.CErrors::exit_code(exn)
  @boot.exit(exit_code)
}

///|
/// [set_worker_id opt s]
fn stmargs_set_worker_id(_opt : String, s : String) -> Unit {
  guard s != "master" else { abort("Stmargs.set_worker_id: master") }
  @lib.async_proofs_worker_id.val = s
}

///|
/// [int_of_string]
fn stmargs_int_of_string(s : String) -> Int32 raise {
  @string.parse_int(s) catch {
    _ => raise Failure("int_of_string")
  }
}

///|
/// [get_host_port opt s]
fn stmargs_get_host_port(opt : String, s : String) -> SpawnedChandescr? raise {
  match s.split(":").map(x => x.to_string()).to_array() {
    [host, portr, portw] => {
      // OCaml evaluates the arguments of the constructor right to left
      let w = stmargs_int_of_string(portw)
      let r = stmargs_int_of_string(portr)
      Some(Socket(host, r, w))
    }
    ["stdfds"] => Some(AnonPipe)
    _ =>
      @sysinit.error_wrong_arg(
        "Error: host:portr:portw or stdfds expected after option " + opt,
      )
  }
}

///|
/// [get_error_resilience opt s]
fn stmargs_get_error_resilience(_opt : String, s : String) -> TacErrorFilter {
  match s {
    "on" | "all" | "yes" => FAll
    "off" | "no" => FNone
    s => FOnly(@list.from_iter(s.split(",").map(x => x.to_string())))
  }
}

///|
/// [get_priority opt s]
fn stmargs_get_priority(opt : String, s : String) -> WorkerPriority {
  WorkerPriority::of_string(s) catch {
    _ => @sysinit.error_wrong_arg("Error: low/high expected after " + opt)
  }
}

///|
/// [get_async_proofs_mode opt s]
fn stmargs_get_async_proofs_mode(opt : String, s : String) -> AsyncProofs {
  match s {
    "no" | "off" => APoff
    "yes" | "on" => APon
    "lazy" => APonLazy
    _ => @sysinit.error_wrong_arg("Error: on/off/lazy expected after " + opt)
  }
}

///|
/// [get_cache opt s]
fn stmargs_get_cache(opt : String, s : String) -> Cache? {
  match s {
    "force" => Some(Force)
    _ => @sysinit.error_wrong_arg("Error: force expected after " + opt)
  }
}

///|
/// [spawn_args opts]: the options whose effect is not in the summary and
/// matters for workers, or is used before the summary is installed.
fn stmargs_spawn_args(opts : @sysinit.Coqargs) -> @list.List[String] {
  let output_dir = match opts.config.output_directory {
    None => []
    Some(dir) => ["-output-directory", dir]
  }
  let test_mode = if opts.config.test_mode { ["-test-mode"] } else { [] }
  let native_output = ["-native-output-dir", opts.config.native_output_dir]
  let native_includes = opts.config.native_include_dirs
    .to_array()
    .map(ni => ["-nI", ni])
    .flatten()
  let ml_includes = opts.pre.ml_includes
    .to_array()
    .map(i => ["-I", i])
    .flatten()
  let boot = if opts.pre.boot { ["-boot"] } else { [] }
  @list.from_array(
    [
      output_dir,
      test_mode,
      native_output,
      native_includes,
      ml_includes,
      boot,
      ["-q", "-noinit"],
    ].flatten(),
  )
}

///|
/// [parse_args opts arglist]: the STM options of [arglist], and the
/// remaining arguments.
pub fn Stmargs::parse_args(
  opts : @sysinit.Coqargs,
  arglist : @list.List[String],
) -> (StmOpt, @list.List[String]) {
  let init = stm_default_opts(spawn_args=stmargs_spawn_args(opts))
  let args = Ref(arglist)
  let extras : Ref[@list.List[String]] = Ref(@list.empty())
  fn parse(oval : StmOpt) -> (StmOpt, @list.List[String]) raise {
    let mut oval = oval
    while true {
      match args.val {
        Empty => return (oval, extras.val.rev())
        More(opt, tail=rem) => {
          args.val = rem
          let next = () => {
            match args.val {
              More(x, tail=rem) => {
                args.val = rem
                x
              }
              Empty => @sysinit.error_missing_arg(opt)
            }
          }
          oval = match opt {
            "-async-proofs" =>
              {
                ..oval,
                async_proofs_mode: stmargs_get_async_proofs_mode(opt, next()),
              }
            "-async-proofs-j" =>
              {
                ..oval,
                async_proofs_n_workers: @sysinit.get_int(opt~, next()),
              }
            "-async-proofs-cache" =>
              { ..oval, async_proofs_cache: stmargs_get_cache(opt, next()), }
            "-async-proofs-tac-j" => {
              let j = @sysinit.get_int(opt~, next())
              if j < 0 {
                @sysinit.error_wrong_arg(
                  "Error: -async-proofs-tac-j only accepts values greater than or equal to 0",
                )
              }
              { ..oval, async_proofs_n_tacworkers: j, }
            }
            "-async-proofs-worker-priority" =>
              {
                ..oval,
                async_proofs_worker_priority: stmargs_get_priority(opt, next()),
              }
            "-async-proofs-private-flags" =>
              { ..oval, async_proofs_private_flags: Some(next()), }
            "-async-proofs-tactic-error-resilience" =>
              {
                ..oval,
                async_proofs_tac_error_resilience: stmargs_get_error_resilience(
                  opt,
                  next(),
                ),
              }
            "-async-proofs-command-error-resilience" =>
              {
                ..oval,
                async_proofs_cmd_error_resilience: @sysinit.get_bool(
                  opt~,
                  next(),
                ),
              }
            "-async-proofs-delegation-threshold" =>
              {
                ..oval,
                async_proofs_delegation_threshold: @sysinit.get_float(
                  opt~,
                  next(),
                ),
              }
            "-worker-id" => {
              stmargs_set_worker_id(opt, next())
              oval
            }
            "-main-channel" => {
              let ch = next()
              spawned_main_channel.val = stmargs_get_host_port(opt, ch)
              { ..oval, spawn_args: oval.spawn_args.prepend(ch).prepend(opt), }
            }
            "-control-channel" => {
              let ch = next()
              spawned_control_channel.val = stmargs_get_host_port(opt, ch)
              { ..oval, spawn_args: oval.spawn_args.prepend(ch).prepend(opt), }
            }
            // Options with zero arg
            "-async-queries-always-delegate"
            | "-async-proofs-always-delegate"
            | "-async-proofs-never-reopen-branch" =>
              {
                ..oval,
                async_proofs_never_reopen_branch: true,
                spawn_args: oval.spawn_args.prepend(opt),
              }
            "-stm-debug" => {
              stm_debug.val = true
              { ..oval, spawn_args: oval.spawn_args.prepend(opt), }
            }
            // Unknown option
            s => {
              extras.val = extras.val.prepend(s)
              oval
            }
          }
        }
      }
    }
    (oval, extras.val.rev())
  }

  parse(init) catch {
    any => stmargs_fatal_error(any)
  }
}

///|
/// [Stmargs.usage]
pub let stmargs_usage : String = "\n  -stm-debug             STM debug mode (will trace every transaction)"
