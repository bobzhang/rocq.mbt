// The functions exported to JavaScript (the same for the JavaScript and
// the WebAssembly GC backends: they take and return strings). Every
// function but [rocq_add_file], [rocq_set_margin] and [rocq_version]
// returns a JSON object with at least:
// - "status": "ok", "added", "eof" or "error";
// - "messages": the messages received during the call, each
//   { "level": "debug" | "info" | "notice" | "warning" | "error",
//     "text": the message as Rocq prints it, "sid": its state id,
//     "loc": null or { "start", "end" } };
// - "files": the files written during the call, { "path", "contents" };
// - "error" (status "error"): { "message", "loc" }.
// Locations are offsets in UTF-16 code units of the text given to
// [rocq_add] for the sentence.

///|
/// Add the file [path] (absolute, e.g. "/corelib/Init/Prelude.vo") to the
/// in-memory file system, with the bytes given as a string with one
/// character (code 0-255) per byte.
#export_name("rocq_add_file")
pub fn rocq_add_file(path : String, data : String) -> Unit {
  let n = data.length()
  let b = FixedArray::make(n, b'\x00')
  for i in 0..<n {
    b[i] = data.unsafe_get(i).to_byte()
  }
  mem_add_file(path, Bytes::from_array(b))
}

///|
/// Initialise Rocq with the JSON options [{ "args": [...], "margin": n }]:
/// [args] are the command-line options of [rocq repl] (e.g. ["-boot", "-R",
/// "/corelib", "Corelib"]), [margin] the width of the printed messages and
/// goals (default 78). The prelude (unless "-noinit") is loaded from the
/// files added before. Reply: "sid", the state with the prelude loaded.
#export_name("rocq_init")
pub fn rocq_init(options : String) -> String {
  let (args, m) = try {
    let j = @json.parse(options)
    let args : Array[String] = match j {
      { "args": Array(a), .. } =>
        a.filter_map(x => if x is String(s) { Some(s) } else { None })
      _ => []
    }
    let m = match j {
      { "margin": Number(n, ..), .. } => Some(n.to_int())
      _ => None
    }
    (args, m)
  } catch {
    _ => ([], None)
  }
  if m is Some(m) && m > 10 {
    margin.val = m
  }
  session_init(args)
}

///|
/// Parse the first sentence of [text] with the grammar of state [ontop]
/// (the tip of the document) and add it to the document. Replies: "added"
/// with "sid" (the new state) and "start"/"end" (the location of the
/// sentence in [text]); "eof" when [text] has no more sentence; "error"
/// (syntax error, or error of the syntactic interpretation, e.g. a missing
/// library: the document is unchanged).
#export_name("rocq_add")
pub fn rocq_add(ontop : Int32, text : String) -> String {
  session_add(ontop, text)
}

///|
/// Execute the document up to state [sid]. Replies: "ok" with "goals" (the
/// goals as Rocq prints them, or null outside proofs); "error" with "tip":
/// the document went back to the state before the sentence (its "goals").
#export_name("rocq_exec")
pub fn rocq_exec(sid : Int32) -> String {
  session_exec(sid)
}

///|
/// Go back to state [sid] (the later sentences are removed from the
/// document). Reply: "ok" with the "goals" at [sid].
#export_name("rocq_edit_at")
pub fn rocq_edit_at(sid : Int32) -> String {
  session_edit_at(sid)
}

///|
/// Set the width of the printed messages and goals.
#export_name("rocq_set_margin")
pub fn rocq_set_margin(m : Int32) -> Unit {
  if m > 10 {
    margin.val = m
  }
}

///|
/// The version of Rocq this is a port of.
#export_name("rocq_version")
pub fn rocq_version() -> String {
  @boot.coq_config.version
}
