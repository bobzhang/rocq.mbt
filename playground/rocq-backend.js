// Loading the MoonBit-compiled Rocq (src/web) in a browser worker or in
// Node.js. Two builds of the same package exist:
// - rocq.wasm: the WebAssembly GC backend, built with JS string builtins
//   (`use-js-builtin-string`); needs WebAssembly GC and the
//   "wasm:js-string" builtins (Chrome/Edge 131+, Firefox 134+, Node 22+);
// - rocq.js: the JavaScript backend (an ES module), for the other browsers.
// Both export the same functions (see src/web/api.mbt): strings in, JSON
// strings out. Both use rocq-native.js to run the WebAssembly modules of
// native_compute.

// A tiny module declaring a GC struct type and importing
// "wasm:js-string" "length": it compiles only with WebAssembly GC, and the
// import disappears only when the JS string builtins are supported.
const PROBE = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
  // type section: (struct) (func (param externref) (result i32))
  0x01, 0x08, 0x02, 0x5f, 0x00, 0x60, 0x01, 0x6f, 0x01, 0x7f,
  // import section: "wasm:js-string" "length" (func (type 1))
  0x02, 0x19, 0x01, 0x0e,
  ...Array.from("wasm:js-string", (c) => c.charCodeAt(0)),
  0x06, ...Array.from("length", (c) => c.charCodeAt(0)), 0x00, 0x01,
]);

import { nativeRunner } from "./rocq-native.js";

const COMPILE_OPTIONS = { builtins: ["js-string"], importedStringConstants: "_" };

/** Whether the WebAssembly GC build can run here. */
export function wasmSupported() {
  try {
    if (typeof WebAssembly !== "object") return false;
    const m = new WebAssembly.Module(PROBE, COMPILE_OPTIONS);
    return WebAssembly.Module.imports(m).length === 0;
  } catch (_) {
    return false;
  }
}

/** The host functions the MoonBit runtime imports (core/env, println). */
function wasmImports(log) {
  return {
    // string constants, when `importedStringConstants` is not supported:
    // the import name is the string
    _: new Proxy({}, { get: (_, name) => name }),
    console: { log: (s) => log(String(s)) },
    // the WebAssembly runner of the native compiler (rocq-native.js)
    rocq_native: nativeRunner,
    __moonbit_sys_unstable: {
      exit: (code) => {
        throw new Error("Rocq exited with code " + code);
      },
    },
    __moonbit_time_unstable: { now: () => BigInt(Date.now()) },
    __moonbit_fs_unstable: {
      begin_create_string: () => ({ s: "" }),
      string_append_char: (h, c) => {
        h.s += String.fromCharCode(c);
      },
      finish_create_string: (h) => h.s,
      begin_read_string: (s) => ({ s, i: 0 }),
      string_read_char: (h) => (h.i < h.s.length ? h.s.charCodeAt(h.i++) : -1),
      finish_read_string: () => {},
      begin_read_string_array: (a) => ({ a, i: 0 }),
      string_array_read_string: (h) =>
        h.i < h.a.length ? h.a[h.i++] : "ffi_end_of_/string_array",
      finish_read_string_array: () => {},
      args_get: () => [],
      current_dir: () => "/",
      get_env_var: () => "",
      get_env_var_exists: () => false,
      get_env_vars: () => [],
      set_env_var: () => {},
      unset_env_var: () => {},
    },
  };
}

/**
 * Instantiate the WebAssembly build from its bytes; returns the exports.
 */
export async function instantiateWasm(bytes, log = console.log) {
  const module = await WebAssembly.compile(bytes, COMPILE_OPTIONS);
  const instance = await WebAssembly.instantiate(module, wasmImports(log));
  return instance.exports;
}

/** Load the JavaScript build (an ES module) from its URL. */
export async function importJs(url) {
  const m = await import(url);
  return m;
}

/** Bytes to a string with one character per byte (rocq_add_file). */
export function bytesToLatin1(bytes) {
  let s = "";
  for (let i = 0; i < bytes.length; i += 8192) {
    s += String.fromCharCode.apply(null, bytes.subarray(i, i + 8192));
  }
  return s;
}

/**
 * Unpack a library pack (written by scripts/build_web.sh): "RVOP", a
 * little-endian u32 length, a JSON index [{path, size}], then the
 * contents of the files in order. Returns [{path, bytes}].
 */
export function unpack(buffer) {
  const bytes = new Uint8Array(buffer);
  const magic = String.fromCharCode(...bytes.subarray(0, 4));
  if (magic !== "RVOP") throw new Error("not a library pack");
  const n = new DataView(buffer instanceof ArrayBuffer ? buffer : bytes.buffer,
    bytes.byteOffset).getUint32(4, true);
  const index = JSON.parse(new TextDecoder().decode(bytes.subarray(8, 8 + n)));
  let off = 8 + n;
  return index.map(({ path, size }) => {
    const file = { path, bytes: bytes.subarray(off, off + size) };
    off += size;
    return file;
  });
}
