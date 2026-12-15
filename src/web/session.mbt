// The document session of the browser entry: the interactive toplevel of
// an IDE (as upstream's ide/rocqide/idetop.ml or vscoqtop), driving one
// interactive STM document sentence by sentence.
//
// - [init] does what [rocq repl] does before its loop ([Coqtop.init_toplevel]
//   then [Coqtop.init_document]): parse the command-line options, initialise
//   the STM, the runtime (load paths) and the document, which requires the
//   prelude from the .vo files of the in-memory file system (memfs.mbt).
//   The plugins are linked statically (moon.pkg), as in src/topbin, so
//   [Declare ML Module] finds them.
// - [add] parses the first sentence of a text with the grammar of the state
//   it is added on ([Stm.parse_sentence]) and adds it to the document
//   ([Stm.add], which also runs its syntactic interpretation); [exec]
//   executes it ([Stm.observe]); after an error the document goes back to
//   the state before the sentence ([Stm.edit_at]), as [Vernac.process_expr]
//   does in the console toplevel. [edit_at] goes back to an earlier state.
// - The messages (feedback) are collected during each call and rendered with
//   the margin of the session; the goals are printed as the console
//   toplevel prints them ([Printer.pr_open_subgoals]).
// - Locations: the lexer counts bytes of UTF-8 (PORTING.md, Parsing); the
//   results give offsets in UTF-16 code units (JavaScript strings) of the
//   text given to [add] for the sentence.
//
// Every call returns a JSON object (see [Reply]).

///|
/// A message received through the feedback mechanism during a call.
priv struct Msg {
  level : @lib.FeedbackLevel
  loc : @lib.Loc?
  sid : Int32
  pp : @lib.Pp
}

///|
/// The state of the session.
priv struct Session {
  mut doc : @stm.Doc
  /// the state after the initialisation (the prelude loaded)
  root : Int32
  /// for each sentence added: the state it was added on and the text it
  /// was parsed from
  sentences : Map[Int32, (Int32, String)]
}

///|
let session : Ref[Session?] = Ref(None)

///|
let initialised : Ref[Bool] = Ref(false)

///|
/// The margin of the printed messages and goals.
let margin : Ref[Int32] = Ref(78)

///|
let pending : Array[Msg] = []

///|
/// The feeder collecting the messages of the current call.
fn feed(fb : @lib.Feedback) -> Unit {
  match fb.contents {
    Message(level, loc, _, pp) =>
      pending.push({ level, loc, sid: fb.span_id.to_int(), pp, })
    _ => ()
  }
}

///|
/// The offset in UTF-16 code units of the [b]-th byte of the UTF-8 encoding
/// of [text] (its length if [b] is past its end).
fn utf16_offset(text : String, b : Int32) -> Int32 {
  let mut bytes = 0
  let mut units = 0
  for c in text {
    if bytes >= b {
      break
    }
    let cp = c.to_int()
    bytes += if cp < 0x80 {
      1
    } else if cp < 0x800 {
      2
    } else if cp < 0x10000 {
      3
    } else {
      4
    }
    units += if cp >= 0x10000 { 2 } else { 1 }
  }
  units
}

///|
fn jint(i : Int32) -> Json {
  Json::number(i.to_double())
}

///|
fn level_name(l : @lib.FeedbackLevel) -> String {
  match l {
    Debug => "debug"
    Info => "info"
    Notice => "notice"
    Warning => "warning"
    Error => "error"
  }
}

///|
fn render(pp : @lib.Pp) -> String {
  pp.to_string_with(margin=margin.val)
}

///|
/// The JSON of a location in [text] ([null] without a text).
fn loc_json(loc : @lib.Loc?, text : String?) -> Json {
  match (loc, text) {
    (Some(loc), Some(text)) =>
      {
        "start": jint(utf16_offset(text, loc.bp)),
        "end": jint(utf16_offset(text, loc.ep)),
      }
    _ => Json::null()
  }
}

///|
/// The text a sentence was parsed from.
fn sentence_text(sid : Int32) -> String? {
  match session.val {
    Some(s) =>
      match s.sentences.get(sid) {
        Some((_, text)) => Some(text)
        None => None
      }
    None => None
  }
}

///|
/// The messages collected since the previous call (and forget them), with
/// their locations in [text] (the text of the sentence the call is about:
/// sentences are executed one by one, right after they are added).
fn take_messages(text : String?) -> Json {
  let msgs : Array[Json] = pending.map(m => {
    "level": Json::string(level_name(m.level)),
    "text": Json::string(render(m.pp)),
    "sid": jint(m.sid),
    "loc": loc_json(m.loc, text),
  })
  pending.clear()
  Json::array(msgs)
}

///|
fn take_files() -> Json {
  let files : Array[Json] = take_written_files().map(f => {
    "path": Json::string(f.0),
    "contents": Json::string(f.1),
  })
  Json::array(files)
}

///|
/// The reply of a call: [fields], the messages and the files written.
fn reply(fields : Map[String, Json], text? : String) -> String {
  fields["messages"] = take_messages(text)
  fields["files"] = take_files()
  Json::object(fields).stringify()
}

///|
/// The JSON of an error: its message and its location in [text].
fn error_json(e : Error, text : String?) -> Json {
  let loc = @lib.Loc::get_loc(e)
  let msg = render(@lib.CErrors::print(e))
  { "message": Json::string(msg), "loc": loc_json(loc, text) }
}

///|
/// The goals of [proof] as the console toplevel prints them.
fn goals_text(proof : @proofs.Proof?) -> Json {
  match proof {
    None => Json::null()
    Some(p) =>
      Json::string(render(@vernac.pr_open_subgoals(p))) catch {
        e =>
          Json::string(
            "(cannot print the goals: " + render(@lib.CErrors::print(e)) + ")",
          )
      }
  }
}

///|
/// The goals at state [sid] of the document.
fn goals_at(s : Session, sid : Int32) -> Json {
  let proof = @stm.Stm::get_proof(doc=s.doc, @lib.Stateid::of_int(sid)) catch {
    _ => None
  }
  goals_text(proof)
}

///|
fn get_session() -> Session raise {
  match session.val {
    Some(s) => s
    None => fail("Rocq is not initialised")
  }
}

///|
/// [init options]: see [rocq_init].
fn session_init(args : Array[String]) -> String {
  if initialised.val {
    return reply({
      "status": "error",
      "error": { "message": "already initialised", "loc": Json::null() },
    })
  }
  initialised.val = true
  mem_install_hooks()
  // the WebAssembly engine of the native compiler (native_compute)
  install_native_runner()
  ignore(@boot.set_exit_hook(code => abort("Rocq exited with code \{code}")))
  ignore(@lib.Feedback::add_feeder(feed))
  try {
    // [Coqtop.init_toplevel]
    @sysinit.init_ocaml()
    let (opts, stm_opts) = @sysinit.parse_arguments(
      parse_extra=(o, l) => @stm.Stmargs::parse_args(o, l),
      initial_args=@sysinit.coqargs_default,
      @list.List(args),
    )
    @stm.Stm::init_process(stm_opts)
    @sysinit.init_runtime(usage=web_usage, opts)
    @sysinit.init_document(opts)
    @stm.Stm::init_core()
    // [Coqtop.init_document]: allow loading .vos files, as interactive
    // toplevels do
    @vernac.load_vos_libraries.val = true
    let (doc, sid) = @stm.Stm::new_doc({
      doc_type: Interactive(opts.config.logic.toplevel_name),
      injections: @sysinit.injection_commands(opts),
    })
    let sid = sid.to_int()
    session.val = Some({ doc, root: sid, sentences: Map([]), })
    reply({ "status": "ok", "sid": jint(sid) })
  } catch {
    e => reply({ "status": "error", "error": error_json(e, None) })
  }
}

///|
let web_usage : @boot.SpecificUsage = {
  executable_name: "rocq (web)",
  extra_args: "",
  extra_options: "",
}

///|
/// [add ontop text]: see [rocq_add].
fn session_add(ontop : Int32, text : String) -> String {
  let s = get_session() catch {
    e => return reply({ "status": "error", "error": error_json(e, None) })
  }
  let ontop_id = @lib.Stateid::of_int(ontop)
  let pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::initial(ToplevelInput),
    @gramlib.Stream::of_string(text),
  )
  let ast = @stm.Stm::parse_sentence(
    doc=s.doc,
    ontop_id,
    entry=pm => @vernac.main_entry(pm),
    pa,
  ) catch {
    e =>
      return reply(
        { "status": "error", "error": error_json(e, Some(text)) },
        text~,
      )
  }
  guard ast is Some(ast) else { reply({ "status": "eof" }, text~) }
  try {
    let (doc, sid, _) = @stm.Stm::add(doc=s.doc, ontop=ontop_id, true, ast)
    let sid = sid.to_int()
    s.doc = doc
    s.sentences.set(sid, (ontop, text))
    let loc = ast.loc
    let fields : Map[String, Json] = { "status": "added", "sid": jint(sid) }
    match loc {
      Some(loc) => {
        fields["start"] = jint(utf16_offset(text, loc.bp))
        fields["end"] = jint(utf16_offset(text, loc.ep))
      }
      None => ()
    }
    reply(fields, text~)
  } catch {
    e => {
      // the location of the whole sentence when the error has none, as
      // [Vernac.interp_vernac]
      let e = match (@lib.Loc::get_loc(e), ast.loc) {
        (None, Some(loc)) => @lib.Loc::add_loc(e, loc)
        _ => e
      }
      let err = error_json(e, Some(text))
      ignore(@stm.Stm::edit_at(doc=s.doc, ontop_id)) catch {
        _ => ()
      }
      reply({ "status": "error", "error": err }, text~)
    }
  }
}

///|
/// [exec sid]: see [rocq_exec].
fn session_exec(sid : Int32) -> String {
  let s = get_session() catch {
    e => return reply({ "status": "error", "error": error_json(e, None) })
  }
  let text = sentence_text(sid)
  let id = @lib.Stateid::of_int(sid)
  try {
    @stm.Stm::observe(doc=s.doc, id)
    let proof = @vernac.VernacstateDeclare::give_me_the_proof_opt()
    reply(
      { "status": "ok", "sid": jint(sid), "goals": goals_text(proof) },
      text?,
    )
  } catch {
    e => {
      let e = match (@lib.Loc::get_loc(e), s.sentences.get(sid)) {
        (None, Some((_, _))) =>
          match (@stm.Stm::get_ast(doc=s.doc, id) catch { _ => None }) {
            Some({ loc: Some(loc), .. }) => @lib.Loc::add_loc(e, loc)
            _ => e
          }
        _ => e
      }
      let err = error_json(e, text)
      // back to the state before the sentence ([Vernac.process_expr])
      let back = match s.sentences.get(sid) {
        Some((ontop, _)) => ontop
        None => s.root
      }
      ignore(@stm.Stm::edit_at(doc=s.doc, @lib.Stateid::of_int(back))) catch {
        _ => ()
      }
      s.sentences.remove(sid)
      reply(
        {
          "status": "error",
          "sid": jint(sid),
          "error": err,
          "tip": jint(back),
          "goals": goals_at(s, back),
        },
        text?,
      )
    }
  }
}

///|
/// [edit_at sid]: see [rocq_edit_at].
fn session_edit_at(sid : Int32) -> String {
  let s = get_session() catch {
    e => return reply({ "status": "error", "error": error_json(e, None) })
  }
  // no query of the native compiler is running (its handles are left
  // behind when its readback was interrupted, e.g. by a stack overflow)
  @nativecomp.release_handles()
  try {
    let (doc, focus) = @stm.Stm::edit_at(doc=s.doc, @lib.Stateid::of_int(sid))
    s.doc = doc
    let newer = []
    for id, _ in s.sentences {
      if id > sid {
        newer.push(id)
      }
    }
    for id in newer {
      s.sentences.remove(id)
    }
    let focus = match focus {
      NewTip => "new_tip"
      Focus(_) => "focus"
    }
    reply({
      "status": "ok",
      "sid": jint(sid),
      "focus": Json::string(focus),
      "goals": goals_at(s, sid),
    })
  } catch {
    e => reply({ "status": "error", "error": error_json(e, None) })
  }
}
