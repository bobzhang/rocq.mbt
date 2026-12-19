// The WebAssembly engine of the native compiler on the native target: the
// modules produced by src/nativecomp are compiled by Wasmoon's JIT (no
// counterpart upstream, where the OCaml compiler and Dynlink play this
// role). It runs in the worker process src/nativeworker (Rocq talks to it
// through src/nativepipe); [install] runs it in the current process
// instead (tests).
//
// All the modules of a session live in one store and are registered in one
// linker, so that a module imports the globals of the modules loaded
// before it. Calls run on a fiber whose stack is 1 GiB (as rocq raises the
// stack limit for the OCaml native code): deep non-tail recursions of the
// evaluated terms are then possible, and an overflow is a clean trap.

///|
priv struct Instance {
  instance : @runtime.ModuleInstance
  ctx : @core_jit.JITModuleContext
  exports : Map[String, (Int32, Array[@types.ValueType])]
}

///|
priv struct Session {
  store : @runtime.Store
  linker : @runtime.Linker
  instances : Array[Instance]
}

///|
let session : Ref[Session?] = Ref(None)

///|
fn get_session() -> Session raise @nativecomp.NativeError {
  match session.val {
    Some(s) => s
    None => {
      let store = @runtime.Store::with_c_heap() catch {
        e => raise @nativecomp.NativeError("Wasmoon: \{e}")
      }
      let linker = @runtime.Linker::with_store(store)
      let s = { store, linker, instances: [], }
      session.val = Some(s)
      s
    }
  }
}

///|
/// The size of the stack of the evaluation (bytes).
pub let fiber_stack_size : Ref[Int64] = Ref(1024L * 1024L * 1024L)

///|
/// The optimisation level of the JIT.
pub let opt_level : Ref[Int32] = Ref(1)

///|
fn func_params(m : @types.Module, idx : Int32) -> Array[@types.ValueType] {
  // imported functions come first in the function index space
  let mut k = 0
  let mut tidx = -1
  for imp in m.imports {
    if imp.desc is Func(t) {
      if k == idx {
        tidx = t
      }
      k += 1
    }
  }
  if idx >= k {
    tidx = m.funcs[idx - k]
  }
  guard tidx >= 0 && tidx < m.types.length() else { return [] }
  match m.types[tidx].composite {
    Func(ft) => ft.params.iter().collect()
    _ => []
  }
}

///|
/// Instantiates (and compiles) the module [bytes] under [name]; returns the
/// instance.
pub fn instantiate(
  name : String,
  bytes : Bytes,
) -> Int32 raise @nativecomp.NativeError {
  let s = get_session()
  try {
    let m = @parser.parse_module(bytes)
    let instance = @executor.instantiate_module_with_imports(
      s.store,
      m,
      s.linker.build_imports(),
    )
    let (artifact, _) = @wasmoon_jit.compile_module_to_jit(
      m,
      debug=false,
      dump_on_trap=false,
      opt_level=opt_level.val,
    )
    let loaded = @wasmoon_jit.verify_compiled_jit_artifact(artifact)
    let jm = @jit.JITModule::load_with_import_resolver(
      loaded,
      @core_jit.build_func_signatures(m),
      @core_jit.jit_import_resolver(instance, s.store),
      function_names=@wasmoon_jit.build_jit_function_names(m),
    )
    let (ctx, _) = @core_jit.bind_owned_jit_module_context(
      m,
      jm,
      instance,
      s.store,
      classify_suspension=_ => false,
    )
    // after binding, which sets its own size
    ignore(jm.configure_native_fiber_stack_size(fiber_stack_size.val))
    // registered (for the imports of the later modules) once compiled
    s.linker.register(name, instance)
    let exports = Map([])
    for e in m.exports {
      if e.desc is Func(i) {
        exports[e.name] = (i, func_params(m, i))
      }
    }
    s.instances.push({ instance, ctx, exports, })
    s.instances.length() - 1
  } catch {
    @nativecomp.NativeError(_) as e => raise e
    e => raise @nativecomp.NativeError("Wasmoon: \{e}")
  }
}

///|
/// Calls the export [name] of instance [inst].
pub fn call(
  inst : Int32,
  name : String,
  args : Array[Int64],
) -> Int64 raise @nativecomp.NativeError {
  let s = get_session()
  guard inst >= 0 && inst < s.instances.length() else {
    raise @nativecomp.NativeError("Wasmoon: no instance \{inst}")
  }
  let i = s.instances[inst]
  let (idx, params) = match i.exports.get(name) {
    Some(p) => p
    None => raise @nativecomp.NativeError("Wasmoon: no export " + name)
  }
  let vals = args.mapi((k, a) => {
    match params.get(k) {
      Some(I64) => @types.Value::I64(a)
      _ => @types.Value::I32(a.to_int())
    }
  })
  let r = i.ctx.call_core_func(s.store, i.instance, idx, vals) catch {
    e => raise @nativecomp.NativeError(error_message(e))
  }
  match r {
    [I32(x)] => x.to_int64()
    [I64(x)] => x
    [] => 0L
    _ => raise @nativecomp.NativeError("Wasmoon: unexpected result")
  }
}

///|
fn error_message(e : Error) -> String {
  let s = "\{e}"
  if s.contains("StackExhaustion") ||
    s.contains("CallStackExhausted") ||
    s.contains("StackOverflow") {
    "Stack overflow in native_compute (the evaluation needs more than \{fiber_stack_size.val / 1048576L} MiB of stack)."
  } else {
    "Wasmoon: " + s
  }
}

///|
/// Installs Wasmoon as the runner of the native compiler.
pub fn install() -> Unit {
  @nativecomp.set_runner({
    name: "Wasmoon",
    instantiate,
    call,
    done: (_, _) => (),
    reset: () => session.val = None,
  })
  // ROCQ_NATIVE_DUMP=<dir>: write the generated modules to <dir>
  if @env.get_env_var("ROCQ_NATIVE_DUMP") is Some(dir) {
    let n = Ref(0)
    @nativecomp.dump_hook.val = Some(text => {
      n.val += 1
      @fs.write_string_to_file(dir + "/native\{n.val}.wat", text) catch {
        _ => ()
      }
    })
  }
}
