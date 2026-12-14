// The web worker running Rocq (a module worker). Messages from the page:
//   {type: "init", backend: "auto" | "wasm" | "js", margin}
//   {type: "next", text}            execute the next sentence
//   {type: "runTo", text, offset}   execute (or undo) up to `offset`
//   {type: "back"}                  undo the last sentence
//   {type: "backTo", offset}        undo the sentences ending after `offset`
//   {type: "reset"}                 undo everything
//   {type: "margin", margin}        width of the printed goals and messages
// Replies (see app.js): "progress" and "ready" during the initialisation,
// "step" for each sentence executed, "state" after going back, "idle"
// when a command is finished, "fatal" if Rocq cannot be loaded.
import {
  bytesToLatin1, importJs, instantiateWasm, unpack, wasmSupported,
} from "./rocq-backend.js";
import { RocqDocument } from "./rocq-doc.js";

let api = null;
let doc = null;

const post = (msg) => self.postMessage(msg);
const now = () => performance.now();

function state(extra = {}) {
  return {
    sentences: doc ? doc.sentences.map(({ start, end }) => ({ start, end })) : [],
    goals: doc ? doc.goals : null,
    ...extra,
  };
}

async function fetchBytes(url, label) {
  const res = await fetch(url);
  if (!res.ok) throw new Error(`cannot load ${url}: ${res.status} ${res.statusText}`);
  const total = Number(res.headers.get("content-length")) || 0;
  if (!res.body || !total) return new Uint8Array(await res.arrayBuffer());
  // report the download progress
  const reader = res.body.getReader();
  const chunks = [];
  let got = 0;
  let last = 0;
  for (;;) {
    const { done, value } = await reader.read();
    if (done) break;
    chunks.push(value);
    got += value.length;
    if (now() - last > 100) {
      last = now();
      post({ type: "progress", text: `Downloading ${label}… ${Math.round((100 * got) / total)}%` });
    }
  }
  const bytes = new Uint8Array(got);
  let off = 0;
  for (const c of chunks) {
    bytes.set(c, off);
    off += c.length;
  }
  return bytes;
}

async function init({ backend, margin }) {
  const t0 = now();
  const kind = backend === "wasm" || backend === "js" ? backend : wasmSupported() ? "wasm" : "js";
  const pack = fetchBytes("corelib.pack", "the libraries");
  if (kind === "wasm") {
    const bytes = await fetchBytes("rocq/rocq.wasm", "Rocq (WebAssembly)");
    post({ type: "progress", text: "Compiling Rocq…" });
    api = await instantiateWasm(bytes, (s) => console.log(s));
  } else {
    post({ type: "progress", text: "Downloading Rocq (JavaScript)…" });
    api = await importJs(new URL("rocq/rocq.js", self.location.href).href);
  }
  const tLoaded = now();
  for (const f of unpack((await pack).buffer)) {
    api.rocq_add_file(f.path, bytesToLatin1(f.bytes));
  }
  post({ type: "progress", text: "Loading the prelude…" });
  const t1 = now();
  const r = JSON.parse(api.rocq_init(JSON.stringify({
    args: ["-boot", "-R", "/corelib", "Corelib", "-Q", "/ltac2", "Ltac2"],
    margin,
  })));
  if (r.status !== "ok") throw new Error(r.error ? r.error.message : "initialisation failed");
  doc = new RocqDocument(api, r.sid);
  post({
    type: "ready",
    backend: kind,
    version: api.rocq_version(),
    timings: { load: tLoaded - t0, prelude: now() - t1, total: now() - t0 },
    messages: r.messages,
    ...state(),
  });
}

/** Execute sentences until `offset` (a sentence starting at or after
 * `offset` is not executed), the end of the text or an error. */
function runTo(text, offset) {
  if (offset < doc.end) {
    post({ type: "state", ...doc.backTo(offset), ...state() });
    return;
  }
  for (;;) {
    const step = doc.next(text, offset);
    if (step.status === "limit") break;
    post({ type: "step", step, ...state() });
    if (step.status !== "ok" || doc.end >= offset) break;
  }
}

function handle(msg) {
  switch (msg.type) {
    case "next":
      post({ type: "step", step: doc.next(msg.text), ...state() });
      break;
    case "runTo":
      runTo(msg.text, msg.offset);
      break;
    case "back":
      post({ type: "state", ...doc.back(), ...state() });
      break;
    case "backTo":
      post({ type: "state", ...doc.backTo(msg.offset), ...state() });
      break;
    case "reset":
      post({ type: "state", ...doc.reset(), ...state() });
      break;
    case "margin":
      if (api) api.rocq_set_margin(msg.margin);
      return;
    default:
      return;
  }
}

self.onmessage = async (e) => {
  const msg = e.data;
  if (msg.type === "init") {
    try {
      await init(msg);
    } catch (err) {
      post({ type: "fatal", message: String(err && err.message ? err.message : err) });
    }
    return;
  }
  if (!doc) return;
  try {
    handle(msg);
  } catch (err) {
    post({ type: "step", step: doc.crashed(err, null), ...state() });
  }
  post({ type: "idle", ...state() });
};
