// The WebAssembly runner of Rocq's native compiler (native_compute) in the
// browser: src/nativecomp generates a WebAssembly (GC, tail calls) module
// per computation, which the MoonBit-compiled Rocq hands to these
// functions (src/web/native_runner*.mbt): the WebAssembly build imports
// them as "rocq_native", the JavaScript build calls them through
// globalThis.__rocq_native. Modules are compiled synchronously (allowed in
// workers and in Node.js) and registered under their name, so that the
// later modules import the globals of the earlier ones and the functions
// of the runtime module. Errors (traps, stack overflows) are kept for
// error() and reported by Rocq as errors of the computation.

// The instances being initialised (and the runtime module), by index; a
// query's module is dropped once initialised (done), and registered for
// the imports of later modules only if it defines linked globals.
const instances = new Map(); // index -> { name, exports }
const registry = new Map();  // module name -> exports
let nextInstance = 0;
const RUNTIME = "rocq_rt";   // the runtime module: no initialisation
let lastError = "";
let resultHi = 0;
let supported;             // Wasm GC and tail calls (probed once)

function message(e) {
  if (e instanceof RangeError) {
    return "Stack overflow in native_compute (the browser's stack is too small for this computation).";
  }
  if (typeof WebAssembly === "object" && e instanceof WebAssembly.RuntimeError) {
    return "WebAssembly trap in native_compute: " + e.message;
  }
  return "native_compute: " + (e && e.message ? e.message : String(e));
}

function latin1ToBytes(s) {
  const b = new Uint8Array(s.length);
  for (let i = 0; i < s.length; i++) b[i] = s.charCodeAt(i);
  return b;
}

export const nativeRunner = {
  available() {
    // the generated modules use Wasm GC and tail calls: probe a module
    // with a struct type and a return_call (otherwise native_compute falls
    // back to vm_compute, as when the native compiler is disabled)
    if (supported === undefined) {
      try {
        supported = typeof WebAssembly === "object" && WebAssembly.validate(new Uint8Array([
          0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
          0x01, 0x07, 0x02, 0x5f, 0x00, 0x60, 0x00, 0x01, 0x7f, // (struct) (func (result i32))
          0x03, 0x02, 0x01, 0x01,
          0x0a, 0x06, 0x01, 0x04, 0x00, 0x12, 0x00, 0x0b,       // (return_call 0)
        ]));
      } catch (e) {
        supported = false;
      }
    }
    return supported ? 1 : 0;
  },
  instantiate(name, bytes) {
    lastError = "";
    try {
      const module = new WebAssembly.Module(latin1ToBytes(bytes));
      const imports = {};
      for (const imp of WebAssembly.Module.imports(module)) {
        const from = registry.get(imp.module);
        if (!from || !(imp.name in from)) {
          throw new Error("unknown import " + imp.module + "." + imp.name);
        }
        (imports[imp.module] ??= {})[imp.name] = from[imp.name];
      }
      const instance = new WebAssembly.Instance(module, imports);
      const i = nextInstance++;
      instances.set(i, { name, exports: instance.exports });
      if (name === RUNTIME) registry.set(name, instance.exports);
      return i;
    } catch (e) {
      lastError = message(e);
      return -1;
    }
  },
  call(inst, name, nargs, a0, a1, a2) {
    lastError = "";
    resultHi = 0;
    try {
      const entry = instances.get(inst);
      const f = entry && entry.exports[name];
      if (typeof f !== "function") throw new Error("no export " + name);
      const args = [a0, a1, a2].slice(0, nargs);
      const r = f(...args);
      if (typeof r === "bigint") {
        resultHi = Number(BigInt.asIntN(32, r >> 32n));
        return Number(BigInt.asIntN(32, r));
      }
      const v = r === undefined ? 0 : r | 0;
      resultHi = v < 0 ? -1 : 0; // sign-extended, as an i64
      return v;
    } catch (e) {
      lastError = message(e);
      return 0;
    }
  },
  done(inst, keep) {
    const entry = instances.get(inst);
    if (!entry) return;
    if (keep) registry.set(entry.name, entry.exports);
    if (entry.name !== RUNTIME) instances.delete(inst);
  },
  reset() {
    instances.clear();
    registry.clear();
    lastError = "";
  },
  hi() {
    return resultHi;
  },
  error() {
    return lastError;
  },
};

globalThis.__rocq_native = nativeRunner;
