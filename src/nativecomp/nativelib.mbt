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
pub impl Show for NativeError with output(self, logger) {
  let NativeError(s) = self
  logger.write_string(s)
}

///|
/// The interface of an engine running the modules.
pub(all) struct NativeRunner {
  /// for messages
  name : String
  /// [instantiate name bytes]: instantiates a module, whose exports are
  /// then importable by later modules under [name]; returns an instance id
  instantiate : (String, Bytes) -> Int raise NativeError
  /// [call instance export args]: calls an exported function; the arguments
  /// and result are i32 or i64 values (0 when there is no result)
  call : (Int, String, Array[Int64]) -> Int64 raise NativeError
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
pub fn get_symbol(i : Int) -> Symbol {
  session_symbols[i]
}

///|
let module_counter : Ref[Int] = Ref(0)

///|
/// Nativelib.get_ml_filename: a fresh prefix for a module.
pub fn get_prefix() -> String {
  module_counter.val += 1
  "Rocq_native" + module_counter.val.to_string()
}

///|
/// Keep the generated modules (Set Debug "native-compiler").
pub let keep_debug_files : Ref[Bool] = Ref(false)

///|
pub let last_module_text : Ref[String] = Ref("")

///|
/// Called with the text of each generated module (for debugging: the
/// native runner installs it when ROCQ_NATIVE_DUMP is set).
pub let dump_hook : Ref[((String) -> Unit)?] = Ref(None)

///|
let runtime_inst : Ref[Int?] = Ref(None)

///|
/// The instance of the runtime module (instantiated once, by the first
/// query), whose exports read the values back.
pub fn runtime_instance() -> Int raise NativeError {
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
pub fn compile(code : Array[Global], symbols : Array[Symbol]) -> Bytes raise NativeError {
  let text = wat_of_globals(code, symbols)
  if dump_hook.val is Some(f) {
    f(text)
  }
  if keep_debug_files.val {
    last_module_text.val = text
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
) -> Int raise NativeError {
  let r = get_runner()
  ignore(runtime_instance())
  let base = session_symbols.length()
  let inst = (r.instantiate)(prefix, bytes)
  for s in symbols {
    session_symbols.push(s)
  }
  ignore((r.call)(inst, "rt_set_sym_base", [base.to_int64()]))
  ignore((r.call)(inst, "init", []))
  register_native_file(prefix)
  update_locations(upds)
  inst
}

///|
/// Forgets the loaded modules (when the engine lost them, e.g. its worker
/// process died): the next query recompiles what it needs.
pub fn reset_session() -> Unit {
  reset_link_table()
  session_symbols.clear()
  runtime_inst.val = None
}
