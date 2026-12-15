// The playground page: an editor (a textarea over a highlighted backdrop),
// the goals and messages panels, and the toolbar; Rocq runs in a web
// worker (worker.js). The worker is the authority on the executed part of
// the document: each of its replies carries the list of executed
// sentences.
import { EXAMPLES } from "./examples.js";

const $ = (id) => document.getElementById(id);
const src = $("source");
const backdrop = $("backdrop");
const gutter = $("gutter");
const goalsEl = $("goals");
const messagesEl = $("messages");
const statusEl = $("status");
const statusText = $("status-text");
const positionEl = $("position");
const examplesEl = $("examples");
const buttons = {
  reset: $("btn-reset"),
  back: $("btn-back"),
  next: $("btn-next"),
  cursor: $("btn-cursor"),
  end: $("btn-end"),
};

const params = new URLSearchParams(location.search);
const STORAGE_KEY = "rocq-playground";

let worker = null;
let backend = params.get("backend") || "auto";
let ready = false;
let info = null;
let pending = 0;
let busySince = 0;
let sentences = [];
let errorRange = null;
let pendingRange = null;
let lastText = "";
let currentExample = null;
let stopTimer = 0;

// ---------------------------------------------------------------- worker

function startWorker() {
  ready = false;
  pending = 0;
  updateButtons();
  worker = new Worker("worker.js", { type: "module" });
  worker.onmessage = (e) => onWorkerMessage(e.data);
  worker.onerror = (e) => onFatal(e.message || "the worker could not be started");
  worker.postMessage({ type: "init", backend, margin: goalsMargin() });
}

function onWorkerMessage(msg) {
  switch (msg.type) {
    case "progress":
      setStatus("loading", msg.text);
      setGoals(null, msg.text);
      break;
    case "ready": {
      ready = true;
      info = msg;
      sentences = msg.sentences;
      const label = msg.backend === "wasm" ? "WebAssembly" : "JavaScript";
      setStatus("ready", `Ready · Rocq ${msg.version} · ${label} backend · loaded in ${(msg.timings.total / 1000).toFixed(1)} s`);
      setGoals(null);
      for (const m of msg.messages || []) addMessage(m);
      updateBuildInfo();
      updateButtons();
      render();
      break;
    }
    case "step":
      onStep(msg);
      break;
    case "state":
      sentences = msg.sentences;
      errorRange = null;
      setGoals(msg.goals);
      if (msg.error) addMessage({ level: "error", text: msg.error.message, loc: null });
      render();
      break;
    case "idle":
      pending = Math.max(0, pending - 1);
      sentences = msg.sentences;
      if (!pending) {
        pendingRange = null;
        busySince = 0;
        clearTimeout(stopTimer);
        showStop(false);
        if (!statusEl.classList.contains("error")) readyStatus();
      }
      updateButtons();
      render();
      break;
    case "fatal":
      onFatal(msg.message);
      break;
  }
}

function onStep(msg) {
  sentences = msg.sentences;
  const step = msg.step;
  if (step.status === "error") {
    const loc = step.error.loc || step.sentence || null;
    errorRange = loc ? { start: loc.start, end: Math.max(loc.end, loc.start + 1) } : null;
    for (const m of step.messages) {
      if (!(m.level === "error" && m.text === step.error.message)) addMessage(m, step.sentence);
    }
    addMessage({ level: "error", text: step.error.message, loc: step.error.loc }, step.sentence);
    const line = errorRange ? lineOf(errorRange.start) : null;
    setStatus("error", line ? `Error at line ${line}` : "Error");
    if (errorRange) revealOffset(errorRange.start);
  } else {
    for (const m of step.messages) addMessage(m, step.sentence);
  }
  for (const f of step.files || []) addFile(f);
  if (step.status !== "eof" && step.status !== "limit") setGoals(step.goals);
  else setGoals(msg.goals);
  render();
}

function onFatal(message) {
  if (backend !== "js" && !params.get("backend") && !ready) {
    // the WebAssembly build failed to load: fall back to JavaScript
    console.warn("Rocq (WebAssembly) failed: " + message + "; trying JavaScript");
    backend = "js";
    if (worker) worker.terminate();
    startWorker();
    return;
  }
  setStatus("error", "Rocq could not be started: " + message);
  setGoals(null, "Rocq could not be started.\n\n" + message);
}

/** Send a command to the worker (the text is the whole editor text). */
function send(type, extra = {}) {
  if (!ready) return;
  clearMessages();
  errorRange = null;
  pending++;
  if (!busySince) busySince = performance.now();
  setStatus("busy", "Running…");
  clearTimeout(stopTimer);
  stopTimer = setTimeout(() => pending && showStop(true), 700);
  worker.postMessage({ type, text: src.value, ...extra });
  updateButtons();
  render();
}

const executedEnd = () => (sentences.length ? sentences[sentences.length - 1].end : 0);

const commands = {
  next: () => send("next"),
  back: () => send("back"),
  reset: () => send("reset"),
  cursor: () => {
    const offset = src.selectionStart;
    if (offset > executedEnd()) pendingRange = { start: executedEnd(), end: offset };
    send("runTo", { offset });
  },
  end: () => {
    pendingRange = { start: executedEnd(), end: src.value.length };
    send("runTo", { offset: src.value.length });
  },
};

// The Stop button (shown during long commands) restarts the worker.
const stopButton = document.createElement("button");
stopButton.className = "stop";
stopButton.textContent = "Stop";
stopButton.title = "Interrupt by restarting Rocq (the document is reset)";
stopButton.hidden = true;
buttons.end.after(stopButton);
stopButton.addEventListener("click", () => {
  worker.terminate();
  sentences = [];
  errorRange = null;
  pendingRange = null;
  busySince = 0;
  showStop(false);
  clearMessages();
  addMessage({ level: "info", text: "Rocq was restarted: the document was reset.", loc: null });
  startWorker();
  render();
});

function showStop(on) {
  stopButton.hidden = !on;
}

// ---------------------------------------------------------------- UI state

function setStatus(kind, text) {
  statusEl.className = "status " + kind;
  statusText.textContent = text;
}

function readyStatus() {
  if (!info) return;
  const label = info.backend === "wasm" ? "WebAssembly" : "JavaScript";
  setStatus("ready", `Ready · Rocq ${info.version} · ${label} backend`);
}

function updateButtons() {
  const on = ready;
  buttons.next.disabled = !on;
  buttons.cursor.disabled = !on;
  buttons.end.disabled = !on;
  buttons.back.disabled = !on || sentences.length === 0;
  buttons.reset.disabled = !on || sentences.length === 0;
}

function setGoals(goals, placeholder) {
  if (goals) {
    goalsEl.textContent = goals;
    goalsEl.classList.remove("placeholder");
  } else {
    goalsEl.textContent = placeholder ||
      (ready ? "No proof in progress." : "Loading Rocq…");
    goalsEl.classList.add("placeholder");
  }
}

function clearMessages() {
  messagesEl.textContent = "";
}

const LEVELS = { error: "Error", warning: "Warning", notice: "", info: "Info", debug: "Debug" };

function addMessage(m, sentence) {
  const div = document.createElement("div");
  div.className = "msg msg-" + m.level;
  const head = document.createElement("div");
  head.className = "msg-head";
  const level = document.createElement("span");
  level.className = "msg-level";
  level.textContent = LEVELS[m.level] ?? m.level;
  head.append(level);
  const loc = m.loc || sentence || null;
  if (loc) {
    const a = document.createElement("span");
    a.className = "msg-loc";
    a.textContent = `line ${lineOf(loc.start)}`;
    a.title = "Show in the editor";
    a.addEventListener("click", () => selectRange(loc.start, loc.end));
    head.append(a);
  }
  const pre = document.createElement("pre");
  pre.textContent = m.text;
  div.append(head, pre);
  messagesEl.append(div);
  messagesEl.scrollTop = messagesEl.scrollHeight;
}

function addFile(f) {
  const div = document.createElement("div");
  div.className = "msg msg-notice msg-file";
  const det = document.createElement("details");
  const sum = document.createElement("summary");
  sum.textContent = `File written: ${f.path}`;
  const pre = document.createElement("pre");
  pre.textContent = f.contents;
  det.append(sum, pre);
  div.append(det);
  messagesEl.append(div);
}

// ---------------------------------------------------------------- editor

const escapeHtml = (s) =>
  s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

function lineOf(offset) {
  let n = 1;
  const text = src.value;
  for (let i = 0; i < offset && i < text.length; i++) if (text.charCodeAt(i) === 10) n++;
  return n;
}

let gutterLines = 0;

function render() {
  const text = src.value;
  const len = text.length;
  const marks = [];
  const end = Math.min(executedEnd(), len);
  if (end > 0) marks.push({ start: 0, end, cls: "done" });
  if (pendingRange && pending) {
    marks.push({ start: Math.max(end, pendingRange.start), end: Math.min(pendingRange.end, len), cls: "pending" });
  }
  if (errorRange) marks.push({ start: errorRange.start, end: Math.min(errorRange.end, len), cls: "error" });
  const points = new Set([0, len]);
  for (const m of marks) {
    if (m.start < m.end) {
      points.add(Math.max(0, m.start));
      points.add(Math.min(len, m.end));
    }
  }
  const sorted = [...points].sort((a, b) => a - b);
  let html = "";
  for (let i = 0; i + 1 < sorted.length; i++) {
    const a = sorted[i];
    const b = sorted[i + 1];
    const seg = escapeHtml(text.slice(a, b));
    const inside = (cls) => marks.some((m) => m.cls === cls && m.start <= a && b <= m.end);
    const cls = inside("error") ? "error" : inside("pending") ? "pending" : inside("done") ? "done" : "";
    html += cls ? `<span class="${cls}">${seg}</span>` : seg;
  }
  backdrop.innerHTML = html + "\n\n";
  const lines = text.split("\n").length;
  if (lines !== gutterLines) {
    gutterLines = lines;
    let g = "";
    for (let i = 1; i <= lines; i++) g += i + "\n";
    gutter.textContent = g + "\n\n";
  }
  syncScroll();
}

function syncScroll() {
  backdrop.scrollTop = src.scrollTop;
  backdrop.scrollLeft = src.scrollLeft;
  gutter.scrollTop = src.scrollTop;
}

function selectRange(start, end) {
  src.focus();
  src.setSelectionRange(start, end);
  revealOffset(start);
}

function revealOffset(offset) {
  const line = lineOf(offset);
  const lh = parseFloat(getComputedStyle(src).lineHeight) || 21;
  const y = (line - 1) * lh;
  if (y < src.scrollTop || y > src.scrollTop + src.clientHeight - 2 * lh) {
    src.scrollTop = Math.max(0, y - src.clientHeight / 3);
  }
  syncScroll();
}

function updatePosition() {
  const pos = src.selectionStart;
  const before = src.value.slice(0, pos);
  const line = before.split("\n").length;
  const col = pos - before.lastIndexOf("\n");
  positionEl.textContent = `Ln ${line}, Col ${col}`;
}

src.addEventListener("input", () => {
  const text = src.value;
  let i = 0;
  const n = Math.min(text.length, lastText.length);
  while (i < n && text.charCodeAt(i) === lastText.charCodeAt(i)) i++;
  lastText = text;
  if (errorRange && i <= errorRange.end) errorRange = null;
  if (i < executedEnd()) {
    // an edit in the executed part: go back to before it
    sentences = sentences.filter((s) => s.end <= i);
    if (ready) {
      pending++;
      worker.postMessage({ type: "backTo", offset: i });
    }
  }
  render();
  updateButtons();
  save();
});

src.addEventListener("scroll", syncScroll);
src.addEventListener("keyup", updatePosition);
src.addEventListener("click", updatePosition);
src.addEventListener("select", updatePosition);

src.addEventListener("keydown", (e) => {
  if (e.key === "Tab" && !e.altKey && !e.ctrlKey && !e.metaKey) {
    e.preventDefault();
    if (!document.execCommand || !document.execCommand("insertText", false, "  ")) {
      src.setRangeText("  ", src.selectionStart, src.selectionEnd, "end");
      src.dispatchEvent(new Event("input"));
    }
  }
});

document.addEventListener("keydown", (e) => {
  let cmd = null;
  if (e.altKey && !e.ctrlKey && !e.metaKey) {
    switch (e.code) {
      case "ArrowDown": case "KeyN": cmd = "next"; break;
      case "ArrowUp": case "KeyP": cmd = "back"; break;
      case "ArrowRight": case "Enter": cmd = "cursor"; break;
      case "End": cmd = "end"; break;
      case "Home": cmd = "reset"; break;
    }
  } else if ((e.ctrlKey || e.metaKey) && e.key === "Enter") {
    cmd = "cursor";
  }
  if (cmd) {
    e.preventDefault();
    if (!buttons[cmd].disabled) commands[cmd]();
  }
}, true);

for (const [name, b] of Object.entries(buttons)) b.addEventListener("click", () => commands[name]());

$("btn-clear").addEventListener("click", clearMessages);
$("btn-about").addEventListener("click", () => $("about").showModal());

// ---------------------------------------------------------------- examples

for (const ex of EXAMPLES) {
  const o = document.createElement("option");
  o.value = ex.id;
  o.textContent = ex.title;
  examplesEl.append(o);
}

function loadExample(id, text) {
  const ex = EXAMPLES.find((e) => e.id === id) || EXAMPLES[0];
  currentExample = ex;
  examplesEl.value = ex.id;
  src.value = text ?? ex.code;
  lastText = src.value;
  errorRange = null;
  pendingRange = null;
  src.scrollTop = 0;
  src.setSelectionRange(0, 0);
  if (ready && sentences.length) {
    sentences = [];
    pending++;
    worker.postMessage({ type: "reset" });
  }
  clearMessages();
  setGoals(null);
  render();
  updateButtons();
  updatePosition();
}

/** Load example `id` (after a confirmation if the script was edited). */
function chooseExample(id) {
  const modified = currentExample && src.value !== currentExample.code;
  if (modified && !confirm("Replace your changes with the example?")) return false;
  history.replaceState(null, "", "#" + id);
  loadExample(id);
  save();
  return true;
}

examplesEl.addEventListener("change", () => {
  if (!chooseExample(examplesEl.value)) examplesEl.value = currentExample.id;
});

// ---------------------------------------------------------------- demos

const galleryEl = $("gallery");
const cardsEl = $("cards");
const DEMOS_SEEN_KEY = "rocq-playground-demos-seen";

function renderCards() {
  cardsEl.textContent = "";
  // the demos first, then the other examples in their order
  const isDemo = (e) => e.title.startsWith("Demo:");
  for (const ex of [...EXAMPLES.filter(isDemo), ...EXAMPLES.filter((e) => !isDemo(e))]) {
    const card = document.createElement("button");
    card.type = "button";
    card.className = "card" + (currentExample && currentExample.id === ex.id ? " current" : "");
    const title = document.createElement("span");
    title.className = "card-title";
    title.textContent = ex.title.replace(/^Demo: /, "");
    const blurb = document.createElement("span");
    blurb.className = "card-blurb";
    blurb.textContent = ex.blurb || "";
    const tags = document.createElement("span");
    tags.className = "card-tags";
    for (const t of ex.tags || []) {
      const tag = document.createElement("span");
      tag.className = "card-tag";
      tag.textContent = t;
      tags.append(tag);
    }
    card.append(title, blurb, tags);
    card.addEventListener("click", () => {
      if (chooseExample(ex.id)) galleryEl.close();
    });
    cardsEl.append(card);
  }
}

function openGallery() {
  renderCards();
  galleryEl.showModal();
  try {
    localStorage.setItem(DEMOS_SEEN_KEY, "1");
  } catch (_) {
    // storage unavailable
  }
}

$("btn-demos").addEventListener("click", openGallery);

let saveTimer = 0;
function save() {
  clearTimeout(saveTimer);
  saveTimer = setTimeout(() => {
    try {
      localStorage.setItem(STORAGE_KEY, JSON.stringify({ id: currentExample.id, text: src.value }));
    } catch (_) {
      // storage unavailable
    }
  }, 300);
}

function restore() {
  const hash = location.hash.slice(1);
  if (hash && EXAMPLES.some((e) => e.id === hash)) return loadExample(hash);
  try {
    const saved = JSON.parse(localStorage.getItem(STORAGE_KEY) || "null");
    if (saved && typeof saved.text === "string") return loadExample(saved.id, saved.text);
  } catch (_) {
    // ignore
  }
  loadExample(EXAMPLES[0].id);
}

// ---------------------------------------------------------------- misc

function goalsMargin() {
  const probe = document.createElement("span");
  probe.style.cssText = "position:absolute;visibility:hidden;white-space:pre;font:13.5px/1.45 var(--code-font)";
  probe.textContent = "M".repeat(50);
  document.body.append(probe);
  const cw = probe.getBoundingClientRect().width / 50 || 8;
  probe.remove();
  const width = goalsEl.parentElement.clientWidth - 30;
  return Math.max(40, Math.min(120, Math.floor(width / cw)));
}

let resizeTimer = 0;
window.addEventListener("resize", () => {
  clearTimeout(resizeTimer);
  resizeTimer = setTimeout(() => {
    if (worker && ready) worker.postMessage({ type: "margin", margin: goalsMargin() });
  }, 250);
});

async function updateBuildInfo() {
  const el = $("build-info");
  let text = info ? `Running Rocq ${info.version} (port), ${info.backend === "wasm" ? "WebAssembly GC" : "JavaScript"} backend; loaded in ${(info.timings.total / 1000).toFixed(2)} s (prelude ${(info.timings.prelude / 1000).toFixed(2)} s).` : "";
  try {
    const b = await (await fetch("build-info.json")).json();
    text += ` Built from commit ${b.commit} on ${b.date}.`;
  } catch (_) {
    // no build information
  }
  el.textContent = text;
}

restore();
// first visit (no example in the address, demos never shown): the demos
{
  let seen = true;
  try {
    seen = localStorage.getItem(DEMOS_SEEN_KEY) !== null ||
      localStorage.getItem(STORAGE_KEY) !== null;
  } catch (_) {
    // storage unavailable: do not insist
  }
  if (!seen && !location.hash) openGallery();
}
startWorker();
