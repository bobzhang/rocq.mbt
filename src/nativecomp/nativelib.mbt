// Port of kernel/nativelib.ml: compiling and loading the code produced by
// the native compiler.
//
// Upstream writes OCaml files, calls ocamlfind and dynlinks the result.
// Here a compilation unit becomes a WebAssembly module (nativewasm.mbt),
// validated and run by a runner ([NativeRunner]): Wasmoon in the native
// executables (src/nativewasmoon), the JavaScript engine in the browser
// (src/web). Without a runner native compilation is unavailable, as when
// upstream is configured without the native compiler.
//
// Loaded modules are registered under their prefix ("Rocq_native<n>"), so
// that later modules import the globals they export (the link
// information, see nativecode.mbt). The symbols of all loaded modules form
// the session symbol table; each module numbers its symbols from the base
// it is given before its [init] runs.

///|
pub(all) suberror NativeError {
  NativeError(String)
}

///|
pub impl Show for NativeError with fn output(self, logger) {
  let NativeError(s) = self
  logger.write_string(s)
}

///|
/// Whether the native code stopped on a stack overflow of the JavaScript
/// engine (playground/rocq-native.js reports a [RangeError] with this
/// prefix). Not upstream: in a browser, the stack of a worker is small
/// (about 512 KB in Chrome on macOS), so a computation that fits in the
/// stack of a native program can overflow it.
pub fn NativeError::is_stack_overflow(self : NativeError) -> Bool {
  let NativeError(s) = self
  s.has_prefix("Stack overflow")
}

///|
/// Not upstream: the warning printed when a computation of the native
/// compiler overflowed the engine's stack and is redone with the VM, whose
/// stack is in the heap ([native_compute], [NATIVEcast] and the native
/// conversion of the pretyper).
pub let warn_stack_overflow : @lib.WarnMsg[Unit] = @lib.CWarnings::create_in(
  @lib.CWarnings::create_warning(
    from=[@lib.CoreCategories::native_compiler()],
    name="native-compute-stack-overflow",
  ),
  (_ : Unit) => {
    @lib.strbrk(
      "The native code overflowed the stack of the WebAssembly engine;",
    ) +
    @lib.strbrk(" computing with the VM instead.")
  },
)

///|
/// The interface of an engine running the modules.
pub(all) struct NativeRunner {
  /// for messages
  name : String
  /// [instantiate name bytes]: instantiates a module, whose exports are
  /// then importable by later modules under [name]; returns an instance id
  instantiate : (String, Bytes) -> Int32 raise NativeError
  /// [call instance export args]: calls an exported function; the arguments
  /// and result are i32 or i64 values (0 when there is no result)
  call : (Int32, String, Array[Int64]) -> Int64 raise NativeError
  /// [done instance keep]: the initialisation of the module has run (or
  /// failed); the instance is no longer called. Its exports stay
  /// importable by later modules only if [keep] (engines that register
  /// modules at instantiation may ignore it)
  done : (Int32, Bool) -> Unit
  /// drops all the modules (see [reset_session])
  reset : () -> Unit
}

///|
let the_runner : Ref[NativeRunner?] = Ref(None)

///|
pub fn set_runner(r : NativeRunner) -> Unit {
  the_runner.val = Some(r)
  @kernel.native_conv_hook.val = Some(kernel_native_conv)
}

///|
pub fn runner_available() -> Bool {
  the_runner.val is Some(_)
}

///|
pub fn get_runner() -> NativeRunner raise NativeError {
  match the_runner.val {
    Some(r) => r
    None => raise NativeError("no WebAssembly engine available")
  }
}

///|
/// The symbols of the session (Nativelib.rsymbols, for all the loaded
/// modules).
let session_symbols : Array[Symbol] = []

///|
pub fn get_symbol(i : Int32) -> Symbol {
  session_symbols[i]
}

///|
let module_counter : Ref[Int32] = Ref(0)

///|
/// Nativelib.get_ml_filename: a fresh prefix for a module.
pub fn get_prefix() -> String {
  module_counter.val += 1
  "Rocq_native" + module_counter.val.to_string()
}

///|
/// [Nativecode.debug_native_flag], [debug_native_compiler] (Set Debug
/// "native-compiler"). Upstream keeps the generated OCaml files; here the
/// text of each generated module is printed as a debug message and kept in
/// [last_module_text].
let debug_native : (@lib.CDebugFlag, @lib.CDebugT) = @lib.CDebug::create_full(
  name="native-compiler",
) catch {
  _ => abort("CDebug.create native-compiler")
}

///|
fn init {
  @clib.keep_alive(debug_native)
}

///|
/// [Nativecode.keep_debug_files]
pub fn keep_debug_files() -> Bool {
  @lib.CDebug::get_flag(debug_native.0)
}

///|
/// [Nativecode.debug_native_compiler]
pub fn debug_native_compiler(pp : () -> @lib.Pp raise) -> Unit raise {
  (debug_native.1)(pp)
}

///|
pub let last_module_text : Ref[String] = Ref("")

///|
/// Called with the text of each generated module (for debugging: the
/// native runner installs it when ROCQ_NATIVE_DUMP is set).
pub let dump_hook : Ref[((String) -> Unit)?] = Ref(None)

///|
let runtime_inst : Ref[Int32?] = Ref(None)

///|
/// Incremented by [reset_session] (the instances and handles of the
/// engine are then lost).
let session_generation : Ref[Int32] = Ref(0)

///|
/// The instance of the runtime module (instantiated once, by the first
/// query), whose exports read the values back.
pub fn runtime_instance() -> Int32 raise NativeError {
  match runtime_inst.val {
    Some(i) => i
    None => {
      let bytes = validate_text(runtime_module_wat())
      let i = (get_runner().instantiate)(runtime_module_name, bytes)
      runtime_inst.val = Some(i)
      i
    }
  }
}

///|
fn validate_text(text : String) -> Bytes raise NativeError {
  let m = @wat.parse(text) catch {
    e => {
      last_module_text.val = text
      raise NativeError("native compiler: invalid module text: \{e}")
    }
  }
  @validator.validate_module(m) catch {
    e => {
      last_module_text.val = text
      raise NativeError(
        "native compiler: invalid module: \{@validator.format_validation_error(e)}",
      )
    }
  }
  @encoder.encode_bytes(m)
}

///|
/// Nativelib.compile: the bytes of the module of [code] (validated).
pub fn compile(
  code : Array[Global],
  symbols : Array[Symbol],
) -> Bytes raise NativeError {
  let text = wat_of_globals(code, symbols)
  if dump_hook.val is Some(f) {
    f(text)
  }
  if keep_debug_files() {
    last_module_text.val = text
    debug_native_compiler(() => @lib.str(text)) catch {
      _ => ()
    }
  }
  validate_text(text)
}

///|
/// Nativelib.execute_library: loads the module, runs its initialisation
/// (thus the computation of a query) and marks the compiled code as linked.
/// Returns the instance.
pub fn execute_library(
  prefix : String,
  bytes : Bytes,
  symbols : Array[Symbol],
  upds : LinkUpdates,
) -> Int32 raise NativeError {
  let r = get_runner()
  ignore(runtime_instance())
  let base = session_symbols.length()
  let inst = (r.instantiate)(prefix, bytes)
  try {
    ignore((r.call)(inst, "rt_set_sym_base", [base.to_int64()]))
    ignore((r.call)(inst, "init", []))
  } catch {
    e => {
      (r.done)(inst, false)
      raise e
    }
  }
  // the module is imported by later modules only if it defines constants or
  // inductive types that are linked
  (r.done)(
    inst,
    !upds.mind_updates.is_empty() ||
    upds.const_updates.values().any(v => v.0.const_hyps.is_empty()),
  )
  // after a successful initialisation only (the symbols of a module whose
  // init trapped would never be used)
  for s in symbols {
    session_symbols.push(s)
  }
  register_native_file(prefix)
  update_locations(upds)
  inst
}

///|
/// Releases all the handles of the runtime (the handles of a query whose
/// readback was interrupted, e.g. by a stack overflow of the browser).
pub fn release_handles() -> Unit {
  if runtime_inst.val is Some(i) && the_runner.val is Some(r) {
    ignore((r.call)(i, "rt_release", [0L])) catch {
      _ => ()
    }
  }
}

///|
/// Forgets the loaded modules, in the engine too (e.g. when the worker
/// process died): the next query recompiles what it needs.
pub fn reset_session() -> Unit {
  // the engine forgets its modules too (otherwise a new runtime module
  // would be registered next to the old one)
  if the_runner.val is Some(r) {
    (r.reset)()
  }
  reset_link_table()
  session_symbols.clear()
  runtime_inst.val = None
  session_generation.val += 1
}
