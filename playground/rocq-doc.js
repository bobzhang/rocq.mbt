// The document model of the playground, on top of the exported API of
// src/web (rocq_add / rocq_exec / rocq_edit_at): the list of executed
// sentences of the editor text, stepping forward and back. Used by the web
// worker (worker.js) and by the Node.js smoke test (scripts/web_smoke.mjs).
//
// Offsets are UTF-16 offsets in the editor text (JavaScript strings).

export class RocqDocument {
  /**
   * @param api the exports of the Rocq build (see rocq-backend.js)
   * @param rootSid the state after initialisation (rocq_init's "sid")
   */
  constructor(api, rootSid) {
    this.api = api;
    this.root = rootSid;
    /** executed sentences: {sid, start, end} */
    this.sentences = [];
    this.goals = null;
  }

  /** The state id of the tip of the document. */
  get tip() {
    const n = this.sentences.length;
    return n ? this.sentences[n - 1].sid : this.root;
  }

  /** The offset where the executed part of the text ends. */
  get end() {
    const n = this.sentences.length;
    return n ? this.sentences[n - 1].end : 0;
  }

  call(name, ...args) {
    return JSON.parse(this.api[name](...args));
  }

  /** Shift a location relative to the sentence text to the whole text. */
  static shift(loc, base) {
    return loc ? { start: loc.start + base, end: loc.end + base } : null;
  }

  /** Shift the locations of messages relative to the text at `base`. */
  static shiftMessages(msgs, base) {
    return msgs.map((m) => ({ ...m, loc: RocqDocument.shift(m.loc, base) }));
  }

  /**
   * Parse, add and execute the next sentence of `text` after the executed
   * part. Returns a step:
   * - {status: "ok", sentence: {sid, start, end}, goals, messages, files};
   * - {status: "eof", messages};
   * - {status: "error", sentence?: {start, end}, error: {message, loc},
   *    goals, messages, files} (the document is unchanged).
   * - {status: "limit"} when the sentence starts at or after `limit` (it
   *   is not executed, and the document is unchanged).
   * A JavaScript exception (e.g. a stack overflow) is reported as an
   * error, after going back to the tip.
   */
  next(text, limit = Infinity) {
    const base = this.end;
    const ontop = this.tip;
    let added;
    try {
      added = this.call("rocq_add", ontop, text.slice(base));
    } catch (e) {
      return this.crashed(e, null);
    }
    const messages = RocqDocument.shiftMessages(added.messages, base);
    const files = added.files || [];
    if (added.status === "eof") return { status: "eof", messages, files };
    if (added.status !== "added") {
      return {
        status: "error",
        error: { ...added.error, loc: RocqDocument.shift(added.error.loc, base) },
        goals: this.goals,
        messages,
        files,
      };
    }
    const sentence = { sid: added.sid, start: base + added.start, end: base + added.end };
    if (sentence.start >= limit) {
      this.call("rocq_edit_at", ontop);
      return { status: "limit", messages: [], files: [] };
    }
    let r;
    try {
      r = this.call("rocq_exec", added.sid);
    } catch (e) {
      return this.crashed(e, sentence, ontop);
    }
    messages.push(...RocqDocument.shiftMessages(r.messages, base));
    files.push(...(r.files || []));
    if (r.status !== "ok") {
      this.goals = r.goals;
      return {
        status: "error",
        sentence,
        error: { ...r.error, loc: RocqDocument.shift(r.error.loc, base) },
        goals: r.goals,
        messages,
        files,
      };
    }
    this.sentences.push(sentence);
    this.goals = r.goals;
    return { status: "ok", sentence, goals: r.goals, messages, files };
  }

  /** After a JavaScript exception: go back to `back` and report it. */
  crashed(e, sentence, back = this.tip) {
    const msg = e instanceof RangeError
      ? "Stack overflow: this command recursed deeper than the browser's stack " +
        "allows (" + e.message + "). A browser worker has a much smaller stack " +
        "than a native program (about 512 KB in Chrome on macOS), so deep terms " +
        "such as large unary nat numbers (a few hundred and up) may not fit: " +
        "prefer binary numbers (N, Z, positive) or primitive integers (Uint63)."
      : "Internal error: " + (e && e.message ? e.message : String(e));
    let goals = null;
    try {
      goals = this.call("rocq_edit_at", back).goals;
    } catch (_) {
      // the state may be inconsistent; the page offers a reset
    }
    this.goals = goals;
    return {
      status: "error",
      sentence: sentence || undefined,
      error: { message: msg, loc: sentence ? { start: sentence.start, end: sentence.end } : null },
      goals,
      messages: [],
      files: [],
      crashed: true,
    };
  }

  /** Go back to the state after the first `n` sentences. */
  backToIndex(n) {
    if (n >= this.sentences.length) return { status: "ok", goals: this.goals, messages: [] };
    const sid = n > 0 ? this.sentences[n - 1].sid : this.root;
    const r = this.call("rocq_edit_at", sid);
    this.sentences.length = n;
    this.goals = r.goals;
    return { status: r.status, goals: r.goals, messages: RocqDocument.shiftMessages(r.messages, 0), error: r.error };
  }

  /** Undo the last sentence. */
  back() {
    return this.backToIndex(Math.max(0, this.sentences.length - 1));
  }

  /** Go back so that no executed sentence ends after `offset`. */
  backTo(offset) {
    let n = this.sentences.length;
    while (n > 0 && this.sentences[n - 1].end > offset) n--;
    return this.backToIndex(n);
  }

  /** Go back to the initial state. */
  reset() {
    return this.backToIndex(0);
  }
}
