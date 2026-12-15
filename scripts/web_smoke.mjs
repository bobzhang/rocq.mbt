// Smoke test of the web playground: loads the built site (scripts/build_web.sh)
// in Node.js through the same modules the web worker uses
// (rocq-backend.js, rocq-doc.js, examples.js), runs every example with
// both builds (WebAssembly GC and JavaScript) and checks the expected
// outputs; prints the load and run times.
//
// Usage: node scripts/web_smoke.mjs [SITE_DIR [wasm|js|both]]
// (Node.js 22 or later.)
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const site = path.resolve(process.argv[2] || "site");
const which = process.argv[3] || "both";
const mod = (f) => import(pathToFileURL(path.join(site, f)).href);
const { wasmSupported, instantiateWasm, importJs, unpack, bytesToLatin1 } =
  await mod("rocq-backend.js");
const { RocqDocument } = await mod("rocq-doc.js");
const { EXAMPLES } = await mod("examples.js");

const ms = (t) => `${Math.round(performance.now() - t)} ms`;
let failures = 0;
function check(cond, what) {
  if (!cond) {
    failures++;
    console.log(`    FAIL ${what}`);
  }
  return cond;
}

/** Run `text` from the current end of `doc` to its end (or an error). */
function runAll(doc, text) {
  const steps = [];
  for (;;) {
    const s = doc.next(text);
    steps.push(s);
    if (s.status !== "ok") return steps;
  }
}

const allText = (steps) => steps.flatMap((s) => s.messages.map((m) => m.text)).join("\n");
const allGoals = (steps) => steps.map((s) => s.goals || "").join("\n");
const slice = (text, loc) => (loc ? text.slice(loc.start, loc.end) : "");

/** Per-example checks: (steps, text, doc) => void */
const CHECKS = {
  induction(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(out.includes("= 42\n     : nat"), "Compute double 21");
    check(/double_correct\s*: forall n : nat, double n = n \+ n/.test(out), "Check");
    check(allGoals(steps).includes("IH : n + 0 = n"), "induction hypothesis in the goals");
    check(out.includes("add_comm is not universe polymorphic"), "About");
  },
  automation(steps) {
    check(steps.at(-1).status === "eof", "runs to the end");
    check(!steps.some((s) => s.messages.some((m) => m.level === "error")), "no errors");
  },
  inductive(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(out.includes("= 1 :: 1 :: 2 :: 3 :: 4 :: 5 :: 6 :: 9 :: nil"), "sorting");
    check(out.includes("tree_ind"), "Check tree_ind");
  },
  notations(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(out.includes("= false\n     : bool"), "Compute with ⊕");
    check(out.includes("forall a b : bool, a ⊕ b = b ⊕ a"), "notation printed by Check");
    check(out.includes("= ⟨ 2, 1 ⟩"), "record notation printed");
    check(out.includes("= true\n     : bool"), "Compute with ≤?");
    check(!steps.some((s) => s.messages.some((m) => m.level === "warning")), "no warnings");
    check(out.includes("= 10\n     : nat"), "Σ");
  },
  error(steps, text, doc) {
    const last = steps.at(-1);
    check(last.status === "error", "stops at an error");
    check(slice(text, last.sentence) === "reflexivity.", "the failing sentence");
    check(/Unable to unify/.test(last.error.message), `unification error (${last.error.message})`);
    check(last.goals && last.goals.includes("n * 0 = 0"), "goals before the failing tactic");
    // fix the proof (as the comment says) and continue from the error
    const fixed = text.replace(
      "  reflexivity. (*",
      "  induction n as [| n IH]; simpl; [reflexivity | exact IH]. (*",
    );
    const steps2 = runAll(doc, fixed);
    const last2 = steps2.at(-1);
    check(last2.status === "error", "the fixed script stops at the type error");
    check(slice(fixed, last2.error.loc) === "true", `location of the type error (${JSON.stringify(last2.error.loc)})`);
    check(/has type\s+"bool"\s+while it is expected to have type\s+"nat"/.test(last2.error.message),
      `type error message (${last2.error.message})`);
  },
  ssreflect(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(!steps.some((s) => s.messages.some((m) => m.level === "error" || m.level === "warning")), "no errors or warnings");
    check(out.includes("forall a b : bool, a && b = b && a"), "Check andbC");
  },
  ltac2(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(!steps.some((s) => s.messages.some((m) => m.level === "error" || m.level === "warning")), "no errors or warnings");
    check(out.includes("- : int = 3628800"), "Ltac2 Eval fact 10");
    check(out.includes("- : int list = [1; 4; 9; 16]"), "List.map");
    check(out.includes("- : constr = constr:(2 + 3)"), "constr quotation");
    check(out.includes("fact 5 = 120"), "Message.print");
  },
  extraction(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(out.includes("let rec fib_aux n a b ="), "OCaml extraction");
    check(out.includes("fib_aux :: Nat -> Nat -> Nat -> Nat"), "Haskell extraction");
    check(out.includes("mirror"), "mirror extracted");
    check(/let rec firsts = function\s*\| \[\] -> \[\]/.test(out), "extraction with ExtrOcamlBasic");
  },
  "native-compute"(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(!steps.some((s) => s.messages.some((m) => m.level === "error")), "no errors");
    check(!steps.some((s) => s.messages.some((m) => m.level === "warning" &&
      !m.text.includes("native-compute-stack-overflow"))), "no other warnings");
    check(out.includes("= true\n     : bool"), "native_compute of a boolean");
    check(out.includes("= 20\n     : nat"), "native_compute of fact 8 mod 100");
    check(out.includes("= fun n : nat => S (S n)\n     : nat -> nat"), "open term");
    check(out.includes("10 :: 11 :: 12 :: 13 :: nil"), "cofixpoint");
    check(out.includes("eq_refl <<: Nat.eqb (fact 6) (6 * fact 5) = true"), "native cast");
    // deep (10^6) overflows the stack in the native code and is redone by the VM
    // (with a warning when the native code overflowed; how deep it gets
    // depends on the engine's stack)
    const last = steps.at(-2);
    check(allText([last]).includes("= true\n     : bool"), "deep recursion: computed");
  },
  mandelbrot(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(!steps.some((s) => s.messages.some((m) => m.level === "error" || m.level === "warning")), "no errors or warnings");
    // the main cardioid and the real axis, drawn by both evaluators
    const row = "\n      @@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@@#+--:::::.\n";
    check(out.split(row).length - 1 === 2, "the picture, by native_compute and vm_compute");
    check(out.split("Finished transaction").length - 1 === 3, "timings");
  },
  life(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(!steps.some((s) => s.messages.some((m) => m.level === "error" || m.level === "warning")), "no errors or warnings");
    check(out.includes("..#.....................\n...#...............##...\n.###...............##..."), "start");
    check(out.split("Finished transaction").length - 1 === 2, "timings");
  },
  reflection(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(!steps.some((s) => s.messages.some((m) => m.level === "error")), "no errors");
    check(out.includes("= true\n     : bool") && out.includes("= false\n     : bool"), "the checker computes");
    check(out.includes("Closed under the global context"), "xor_rev is axiom free");
    check(out.includes("The command has indeed failed"), "a non-tautology is rejected");
  },
  collatz(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(!steps.some((s) => s.messages.some((m) => m.level === "error" || m.level === "warning")), "no errors or warnings");
    check(out.includes("= (27, 111)"), "below 30");
    check(out.split("= (6171, 261)").length - 1 === 2, "below 10000, by both");
    check(out.split("= (26623, 307)").length - 1 === 2, "below 30000, by both");
  },
  "extraction-moonbit"(steps) {
    const out = allText(steps);
    check(steps.at(-1).status === "eof", "runs to the end");
    check(out.includes("pub fn sum_to(n : Nat) -> Nat {"), "MoonBit extraction");
    check(out.includes("pub fn sum_to(n : BigInt) -> BigInt {"), "MoonBit extraction with ExtrMoonBitNat");
  },
};

async function runBackend(kind) {
  console.log(`== ${kind}`);
  let t = performance.now();
  const api = kind === "wasm"
    ? await instantiateWasm(fs.readFileSync(path.join(site, "rocq/rocq.wasm")), () => {})
    : await importJs(pathToFileURL(path.join(site, "rocq/rocq.js")).href);
  const tLoad = ms(t);
  t = performance.now();
  const pack = fs.readFileSync(path.join(site, "corelib.pack"));
  for (const f of unpack(pack.buffer.slice(pack.byteOffset, pack.byteOffset + pack.length))) {
    api.rocq_add_file(f.path, bytesToLatin1(f.bytes));
  }
  const tFiles = ms(t);
  t = performance.now();
  const init = JSON.parse(api.rocq_init(JSON.stringify({ args: ["-boot", "-R", "/corelib", "Corelib", "-Q", "/ltac2", "Ltac2"] })));
  const tInit = ms(t);
  if (!check(init.status === "ok", `init (${JSON.stringify(init)})`)) return;
  console.log(`  load ${tLoad}, library files ${tFiles}, init (prelude) ${tInit}  [Rocq ${api.rocq_version()}]`);
  const doc = new RocqDocument(api, init.sid);
  for (const ex of EXAMPLES) {
    doc.reset();
    t = performance.now();
    const steps = runAll(doc, ex.code);
    const n = steps.filter((s) => s.status === "ok").length;
    const before = failures;
    CHECKS[ex.id](steps, ex.code, doc);
    console.log(`  ${failures === before ? "OK  " : "FAIL"} ${ex.id}: ${n} sentences in ${ms(t)}`);
    if (failures !== before && process.env.VERBOSE) {
      for (const s of steps) console.log(JSON.stringify(s));
    }
  }
  // stepping back and editing
  {
    const before = failures;
    const text = EXAMPLES[0].code;
    doc.reset();
    runAll(doc, text);
    const total = doc.sentences.length;
    const at = text.indexOf("Theorem add_comm");
    doc.backTo(at);
    check(doc.end <= at && doc.sentences.length < total, "backTo");
    const s = doc.next(text);
    check(s.status === "ok" && s.goals && s.goals.includes("forall n m : nat, n + m = m + n"),
      "re-execution after backTo");
    const n = doc.sentences.length;
    doc.back();
    doc.back();
    check(doc.sentences.length === n - 2, "back");
    runAll(doc, text);
    check(doc.sentences.length === total, "run again to the end");
    console.log(`  ${failures === before ? "OK  " : "FAIL"} navigation (back, backTo, re-run)`);
  }
  // a computation too deep for the stack is reported, and the document
  // stays usable
  {
    const before = failures;
    doc.reset();
    const big = "Definition big := 3000.";
    const s1 = doc.next(big);
    check(s1.status === "ok" || (s1.crashed && /Stack overflow/.test(s1.error.message)),
      `deep term: ${s1.status} ${s1.error ? s1.error.message : ""}`);
    const s2 = doc.next((s1.status === "ok" ? big : "") + "\nCompute 6 * 7.");
    check(s2.status === "ok" && s2.messages.some((m) => m.text.includes("= 42")),
      "usable after a stack overflow");
    console.log(`  ${failures === before ? "OK  " : "FAIL"} deep recursion (${s1.status === "ok" ? "no overflow" : "stack overflow reported"}, recovered)`);
  }
}

// a browser without WebAssembly GC or tail calls: the runner reports
// itself unavailable, and native_compute falls back to vm_compute (fresh
// instances of the builds, as the runner is installed at initialisation)
async function runNoNative(kind) {
  const before = failures;
  const runner = globalThis.__rocq_native;
  const saved = runner.available;
  runner.available = () => 0;
  try {
    const api = kind === "wasm"
      ? await instantiateWasm(fs.readFileSync(path.join(site, "rocq/rocq.wasm")), () => {})
      : await importJs(pathToFileURL(path.join(site, "rocq/rocq.js")).href + "?no-native");
    const pack = fs.readFileSync(path.join(site, "corelib.pack"));
    for (const f of unpack(pack.buffer.slice(pack.byteOffset, pack.byteOffset + pack.length))) {
      api.rocq_add_file(f.path, bytesToLatin1(f.bytes));
    }
    const init = JSON.parse(api.rocq_init(JSON.stringify({ args: ["-boot", "-R", "/corelib", "Corelib"] })));
    if (!check(init.status === "ok", `init without native (${JSON.stringify(init)})`)) return;
    const doc = new RocqDocument(api, init.sid);
    const steps = runAll(doc, "Eval native_compute in 6 * 7.");
    const out = allText(steps);
    check(out.includes("= 42"), "native_compute without the runner");
    check(out.includes("falling back to vm_compute"), "warning of the fallback");
  } finally {
    runner.available = saved;
  }
  console.log(`  ${failures === before ? "OK  " : "FAIL"} ${kind}: native_compute without Wasm GC falls back to vm_compute`);
}

const kinds = which === "both" ? ["wasm", "js"] : [which];
for (const k of kinds) {
  if (k === "wasm" && !wasmSupported()) {
    console.log("== wasm: not supported by this Node.js (WebAssembly GC with JS string builtins)");
    failures++;
    continue;
  }
  await runBackend(k);
  await runNoNative(k);
}
console.log(failures ? `${failures} check(s) failed` : "All checks passed");
process.exit(failures ? 1 : 0);
