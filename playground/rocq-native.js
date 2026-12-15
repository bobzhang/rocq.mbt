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

const instances = [];        // instance index -> exports
const registry = new Map();  // module name -> exports
let lastError = "";
let resultHi = 0;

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
    return typeof WebAssembly === "object" ? 1 : 0;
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
      registry.set(name, instance.exports);
      instances.push(instance.exports);
      return instances.length - 1;
    } catch (e) {
      lastError = message(e);
      return -1;
    }
  },
  call(inst, name, nargs, a0, a1, a2) {
    lastError = "";
    resultHi = 0;
    try {
      const f = instances[inst][name];
      if (typeof f !== "function") throw new Error("no export " + name);
      const args = [a0, a1, a2].slice(0, nargs);
      const r = f(...args);
      if (typeof r === "bigint") {
        resultHi = Number(BigInt.asIntN(32, r >> 32n));
        return Number(BigInt.asIntN(32, r));
      }
      return r === undefined ? 0 : r | 0;
    } catch (e) {
      lastError = message(e);
      return 0;
    }
  },
  hi() {
    return resultHi;
  },
  error() {
    return lastError;
  },
};

globalThis.__rocq_native = nativeRunner;
