// Port of toplevel/coqloop.ml: the interactive toplevel loop of
// [rocq repl] (read a sentence from the standard input, execute it, print
// the goals, report errors with an excerpt of the input).
//
// Deviations:
// - The standard input is read one character at a time through
//   [coqloop_stdin] (default [os_read_char], os_hooks.mbt), the
//   [input_char stdin] of [prompt_char]; [None] is [End_of_file]. Tests
//   replace it with [set_coqloop_input] (not upstream). Characters are
//   Unicode characters ([@gramlib.Stream::from_chars], see PORTING.md,
//   Parsing): the input buffer [str] stores their UTF-8 encoding, so that
//   its offsets ([len], [bols], [start]) are byte offsets like the
//   locations of the lexer, as upstream; [Bytes.sub_string] decodes the
//   UTF-8 bytes of a slice.
// - No signals: Ctrl-C ([Sys.Break]) cannot interrupt the toplevel, so the
//   [Sys.Break] branches of [read_sentence] (which print a newline on
//   [err_ft] and skip or re-raise around [discard_to_dot]) are dropped:
//   [read_sentence] always discards the input to the next dot after a
//   parsing error. The comments about Ctrl-C in [top_goal_print] and
//   [loop] no longer apply.
// - No non-blocking standard input: the [Sys_blocked_io] handler of
//   [read_and_execute] ("Coqtop needs the standard input to be in blocking
//   mode. ...", exit 1) cannot be triggered (a read error is an end of
//   file) and is not ported.
// - [flush stderr] in [loop_flush_all] is a no-op (MoonBit's standard
//   error output is unbuffered); [flush stdout] is [os_flush_stdout].
// - Format's [@[%a@]%!] in [top_stderr] is [hov 0] printed with
//   [Formatter::print_flush].
// - The prompt functions ([input_buffer.prompt], [set_prompt]'s argument)
//   may raise; gramlib's character streams cannot, so an error raised by
//   the prompt while the stream reads a character ([prompt_char]) aborts.
//   (The only error of [make_prompt], [NoCurrentProof], is caught there;
//   the Stm queries of [make_emacs_prompt] raise only on an inconsistent
//   document.) Errors of the prompt printed by [loop] in emacs mode are
//   raised as upstream.
// - [CErrors.anomaly "Bad location."] of [TopErr.get_bols_of_loc], the
//   [Option.get] there and an out-of-range [Bytes.sub_string] (impossible
//   for the valid buffer locations it is called with) abort: they are
//   critical (anomaly) or impossible.
// - [Exninfo.capture]/[iraise]: errors are re-raised as is; [Loc.get_loc
//   info] is [@lib.Loc::get_loc(e)] and [CErrors.iprint] is
//   [@lib.CErrors::print]. [Pp_diff.Diff_Failure] is caught through
//   [@lib.Loc::strip] (PORTING.md, Located errors).
// - [Findlib.package_directory "rocq-runtime"] (in [init_ocaml_path], only
//   reached when an ML toplevel is installed with [Mltop::set_top], which
//   nothing does) is the runtime library directory of the initialised
//   [@boot.Env] ([Env::runtimelib]); without one it raises
//   [@vernac.MltopError::NoSuchPackage].
// - [loop] is [coqloop_loop] ([loop] is a MoonBit keyword) and [run] is
//   [coqloop_run]; [G_toplevel.vernac_toplevel pm] is
//   [g_toplevel_vernac_toplevel(pm)] (g_toplevel.mlg). The private
//   [Coqloop.TopErr] module is the namespace [TopErr::].
// - The option [Rocqtop Exit On Error] is a top-level [let] kept alive in
//   [fn init] (PORTING.md, Registration by top-level [let]), as is the
//   [parse_to_dot] entry.

///|
let print_emacs : Ref[Bool] = Ref(false)

///|
/// [top_stderr x]
fn top_stderr(x : @lib.Pp) -> Unit {
  @vernac.err_ft.val.print_flush(@lib.hov(0, x))
}

///|
/// [input_char stdin] (see the header).
let coqloop_stdin : Ref[() -> Char?] = Ref(() => os_read_char())

///|
/// Replace the character source of the toplevel ([input_char stdin]) by
/// [f]; it takes effect at the next [reset_input_buffer] (i.e. when
/// [coqloop_loop] starts). Not upstream: used by tests and drivers that
/// feed the toplevel without a standard input.
pub fn set_coqloop_input(f : () -> Char?) -> Unit {
  coqloop_stdin.val = f
}

///|
/// [Coqloop.input_buffer]: a buffer for the characters read from a
/// channel. We store the command entered to be able to report errors
/// without pretty-printing.
pub struct InputBuffer {
  priv mut prompt : (@stm.Doc) -> String raise
  /// buffer of already read characters (UTF-8 bytes)
  priv mut str : FixedArray[Byte]
  /// number of bytes in the buffer
  priv mut len : Int32
  /// offsets in [str] of beginning of lines
  priv mut bols : @list.List[Int32]
  /// stream of chars
  priv mut stream : @gramlib.Stream[Unit, Char]
  /// stream of tokens
  priv mut tokens : @parsing.Parsable
  /// stream count of the first char of the buffer
  priv mut start : Int32
}

///|
/// [resize_buffer ibuf]: double the size of the buffer.
fn resize_buffer(ibuf : InputBuffer) -> Unit {
  let nstr : FixedArray[Byte] = FixedArray::make(
    2 * ibuf.str.length() + 1,
    b'\x00',
  )
  for i in 0..<ibuf.str.length() {
    nstr[i] = ibuf.str[i]
  }
  ibuf.str = nstr
}

///|
/// [peek_to_newline ibuf]: peek to see a newline following the latest
/// command (cf #19355).
fn peek_to_newline(ibuf : InputBuffer) -> Unit {
  fn aux(n : Int32) -> Unit {
    let l = ibuf.stream.npeek((), n)
    if l.length() < n {
      ()
    } else {
      match l[l.length() - 1] {
        '\n' => ()
        ' ' | '\t' => aux(n + 1)
        _ =>
          // nonblank character: the latest command is not the last on
          // this line
          ()
      }
    }
  }

  aux(1)
}

///|
/// [resynch_buffer ibuf]: delete all irrelevant lines of the input buffer.
/// Keep the last line in the buffer (useful when there are several
/// commands on the same line).
fn resynch_buffer(ibuf : InputBuffer) -> Unit {
  peek_to_newline(ibuf)
  match ibuf.bols {
    More(ll, ..) => {
      let new_len = ibuf.len - ll
      // [Bytes.blit ibuf.str ll ibuf.str 0 new_len] (0 <= ll: forward copy)
      for i in 0..<new_len {
        ibuf.str[i] = ibuf.str[ll + i]
      }
      ibuf.len = new_len
      ibuf.bols = @list.List([])
      ibuf.start = ibuf.start + ll
    }
    _ => ()
  }
}

///|
/// [emacs_prompt_startstring ()]: emacs special prompt tag for easy
/// detection. No special character, to avoid interfering with utf8.
/// Compatibility code removed.
fn emacs_prompt_startstring() -> String {
  if print_emacs.val {
    "<prompt>"
  } else {
    ""
  }
}

///|
/// [emacs_prompt_endstring ()]
fn emacs_prompt_endstring() -> String {
  if print_emacs.val {
    "</prompt>"
  } else {
    ""
  }
}

///|
/// [prompt_char doc ic ibuf ()]: read a char in an input channel,
/// displaying a prompt at every beginning of line.
fn prompt_char(
  doc : @stm.Doc,
  ic : () -> Char?,
  ibuf : InputBuffer,
) -> (Unit) -> Char? {
  _ => {
    let bol = match ibuf.bols {
      More(ll, ..) => ibuf.len == ll
      Empty => ibuf.len == 0
    }
    if bol && !print_emacs.val {
      let prompt = (ibuf.prompt)(doc) catch {
        e =>
          abort(
            "Coqloop: error in the prompt: " +
            @lib.string_of_ppcmds(@lib.CErrors::print(e)),
          )
      }
      top_stderr(@lib.str(prompt))
    }
    match ic() {
      Some(c) => {
        if c == '\n' {
          ibuf.bols = ibuf.bols.prepend(ibuf.len + 1)
        }
        let bytes = @utf8.encode(c.to_string())
        for b in bytes {
          if ibuf.len == ibuf.str.length() {
            resize_buffer(ibuf)
          }
          ibuf.str[ibuf.len] = b
          ibuf.len = ibuf.len + 1
        }
        Some(c)
      }
      // End_of_file
      None => None
    }
  }
}

///|
/// [Bytes.sub_string s start len]: the characters encoded by these bytes.
fn coqloop_sub_string(
  s : FixedArray[Byte],
  start : Int32,
  len : Int32,
) -> String {
  if start < 0 || len < 0 || start + len > s.length() {
    abort("Invalid_argument(\"String.sub / Bytes.sub\")")
  }
  let b = Bytes::makei(len, i => s[start + i])
  @utf8.decode_lossy(b)
}

// ---------------------------------------------------------------------------
// TopErr: functions to print underlined locations from an input buffer.

///|
/// [Coqloop.TopErr]
priv enum TopErr {}

///|
/// [get_bols_of_loc ibuf (bp,ep)]: given a location, returns the list of
/// locations of each line. The last line is returned separately. It also
/// checks the location bounds.
fn TopErr::get_bols_of_loc(
  ibuf : InputBuffer,
  bpep : (Int32, Int32),
) -> (@list.List[(Int32, Int32)], (Int32, Int32)) {
  let (bp, ep) = bpep
  let add_line = (
    be : (Int32, Int32),
    lines : (@list.List[(Int32, Int32)], (Int32, Int32)?),
  ) => {
    let (b, e) = be
    if b < 0 || e < b {
      abort("Anomaly: Bad location.")
    }
    match lines {
      (Empty, None) => (@list.List([]), Some((b, e)))
      (fl, oe) => (fl.prepend((b, e)), oe)
    }
  }
  fn lines_rec(
    ba : Int32,
    after : (@list.List[(Int32, Int32)], (Int32, Int32)?),
    bols : @list.List[Int32],
  ) -> (@list.List[(Int32, Int32)], (Int32, Int32)?) {
    match bols {
      Empty => add_line((0, ba), after)
      More(ll, ..) if ll <= bp => add_line((ll, ba), after)
      More(ll, tail=fl) => {
        let nafter = if ll < ep { add_line((ll, ba), after) } else { after }
        lines_rec(ll, nafter, fl)
      }
    }
  }

  let bols = match ibuf.bols {
    // no newline at the end of the command, pretend there was one
    Empty => @list.singleton(ibuf.len + 1)
    More(_) as bols => bols
  }
  let (fl, ll) = lines_rec(ibuf.len, (@list.List([]), None), bols)
  match ll {
    Some(ll) => (fl, ll)
    None => abort("Option.get")
  }
}

///|
/// [dotted_location (b,e)]
fn TopErr::dotted_location(be : (Int32, Int32)) -> (String, String) {
  let (b, e) = be
  if e - b < 3 {
    ("", String::make(e - b, ' '))
  } else {
    (String::make(e - b - 1, '.'), " ")
  }
}

///|
/// [blanch_utf8_string s bp ep]
fn TopErr::blanch_utf8_string(
  s : FixedArray[Byte],
  bp : Int32,
  ep : Int32,
) -> String {
  let s2 : FixedArray[Byte] = FixedArray::make(ep - bp, b' ')
  let mut j = 0
  for i in bp..<ep {
    let n = s[i].to_int()
    // Heuristic: assume utf-8 chars are printed using a single fixed-size
    // char and therefore contract all utf-8 code into one space; in any
    // case, preserve tabulation so that its effective interpretation in
    // terms of spacing is preserved
    if s[i] == b'\t' {
      s2[j] = b'\t'
    }
    if n < 0x80 || 0xC0 <= n {
      j = j + 1
    }
  }
  coqloop_sub_string(s2, 0, j)
}

///|
/// [adjust_loc_buf ib loc]
fn TopErr::adjust_loc_buf(ib : InputBuffer, loc : @lib.Loc) -> @lib.Loc {
  { ..loc, ep: loc.ep - ib.start, bp: loc.bp - ib.start, }
}

///|
/// [print_highlight_location ib loc]
fn TopErr::print_highlight_location(
  ib : InputBuffer,
  loc : @lib.Loc,
) -> @lib.Pp {
  let (bp, ep) = loc.unloc()
  let highlight_lines = match TopErr::get_bols_of_loc(ib, (bp, ep)) {
    (Empty, (bl, el)) => {
      let shift = TopErr::blanch_utf8_string(ib.str, bl, bp)
      let span = TopErr::blanch_utf8_string(ib.str, bp, ep).length()
      @lib.str("> ") +
      @lib.str(coqloop_sub_string(ib.str, bl, el - bl - 1)) +
      @lib.fnl() +
      @lib.str("> ") +
      @lib.str(shift) +
      @lib.str(String::make(span, '^'))
    }
    (More((b1, e1), tail=ml), (bn, en)) => {
      let (d1, s1) = TopErr::dotted_location((b1, bp))
      let (dn, sn) = TopErr::dotted_location((ep, en))
      let l1 = @lib.str("> ") +
        @lib.str(d1) +
        @lib.str(s1) +
        @lib.str(coqloop_sub_string(ib.str, bp, e1 - bp))
      let li = @lib.prlist(
        bei => {
          let (bi, ei) = bei
          @lib.str("> ") + @lib.str(coqloop_sub_string(ib.str, bi, ei - bi))
        },
        ml,
      )
      let ln = @lib.str("> ") +
        @lib.str(coqloop_sub_string(ib.str, bn, ep - bn)) +
        @lib.str(sn) +
        @lib.str(dn)
      l1 + li + ln
    }
  }
  highlight_lines
}

///|
/// [valid_buffer_loc ib loc]
fn TopErr::valid_buffer_loc(ib : InputBuffer, loc : @lib.Loc) -> Bool {
  let (b, e) = loc.unloc()
  b - ib.start >= 0 && e - ib.start <= ib.len && b <= e
}

///|
/// [error_info_for_buffer ?loc buf]: toplevel error explanation.
fn TopErr::error_info_for_buffer(
  loc? : @lib.Loc,
  buf : InputBuffer,
) -> @lib.Pp? {
  match loc {
    None => @vernac.pr_phase(loc?)
    Some(loc) => {
      let fname = loc.fname
      // We are in the toplevel
      match fname {
        ToplevelInput => {
          let nloc = TopErr::adjust_loc_buf(buf, loc)
          if TopErr::valid_buffer_loc(buf, loc) {
            match @vernac.pr_phase(loc=nloc) {
              None => None
              Some(hd) =>
                Some(
                  hd + @lib.fnl() + TopErr::print_highlight_location(buf, nloc),
                )
            }
          } else {
            // in the toplevel, but not a valid buffer
            @vernac.pr_phase(loc~)
          }
        }
        // we are in batch mode, don't adjust location
        InFile(..) => @vernac.pr_phase(loc~)
      }
    }
  }
}

///|
/// [print_error_for_buffer ?loc ?qf lvl msg buf]: actual printing routine.
fn TopErr::print_error_for_buffer(
  loc? : @lib.Loc,
  qf? : Array[@lib.Quickfix],
  lvl : @lib.FeedbackLevel,
  msg : @lib.Pp,
  buf : InputBuffer,
) -> Unit {
  let pre_hdr = TopErr::error_info_for_buffer(loc?, buf)
  if print_emacs.val {
    @vernac.emacs_logger(pre_hdr?, lvl, msg)
  } else {
    @vernac.std_logger(pre_hdr?, qf?, lvl, msg)
  }
}

// ---------------------------------------------------------------------------
// Prompts

///|
/// [make_prompt ()]: the Rocq prompt is the name of the focused proof, if
/// any, and "Rocq" otherwise. We trap all exceptions to prevent the error
/// message printing from cycling.
fn make_prompt() -> String raise {
  (@vernac.VernacstateDeclare::get_current_proof_name() + " < ") catch {
    @vernac.NoCurrentProof => "Rocq < "
    e => raise e
  }
}

///|
/// [make_emacs_prompt doc]: the rocq prompt added to the default one when
/// in emacs mode. The prompt contains the current state label [n] (for
/// global backtracking) and the current proof state [p] (for proof
/// backtracking) plus the list of open (nested) proofs (for proof aborting
/// when backtracking). It looks like: "n |lem1|lem2|lem3| p < "
fn make_emacs_prompt(doc : @stm.Doc) -> String raise {
  let statnum = @stm.Stm::get_current_state(doc~).to_string()
  let dpth = @stm.Stm::current_proof_depth(doc~)
  let pending = @stm.Stm::get_all_proof_names(doc~)
  let pendingprompt = pending.fold(init="", (acc, x) => {
    acc + (if acc.is_empty() { "" } else { "|" }) + x
  })
  let proof_info = if dpth >= 0 { dpth.to_string() } else { "0" }
  if print_emacs.val {
    statnum + " |" + pendingprompt + "| " + proof_info + " < "
  } else {
    ""
  }
}

///|
/// The prompt of [top_buffer] (OCaml evaluates the operands of [^] right
/// to left).
fn top_buffer_prompt(doc : @stm.Doc) -> String raise {
  let e = emacs_prompt_endstring()
  let m = make_emacs_prompt(doc)
  let p = make_prompt()
  let s = emacs_prompt_startstring()
  s + p + m + e
}

///|
/// [Coqloop.top_buffer]: a buffer to store the current command read on
/// stdin. It is initialized when a vernac command is immediately followed
/// by "\n", or after a Drop.
pub let top_buffer : InputBuffer = {
  let stream : @gramlib.Stream[Unit, Char] = @gramlib.Stream::empty()
  {
    prompt: doc => top_buffer_prompt(doc),
    str: FixedArray::make(0, b'\x00'),
    len: 0,
    bols: @list.List([]),
    stream,
    tokens: @parsing.Procq::parsable_make(stream),
    start: 0,
  }
}

///|
/// [reset_input_buffer ~state]: intialize or reinitialize the char stream.
fn reset_input_buffer(state~ : VernacState) -> Unit {
  let stream = @gramlib.Stream::from_chars(
    prompt_char(state.doc, coqloop_stdin.val, top_buffer),
  )
  top_buffer.str = FixedArray::make(0, b'\x00')
  top_buffer.len = 0
  top_buffer.bols = @list.List([])
  top_buffer.stream = stream
  top_buffer.tokens = @parsing.Procq::parsable_make(stream)
  top_buffer.start = 0
}

///|
/// [Coqloop.set_prompt prompt]
pub fn set_prompt(prompt : () -> String raise) -> Unit {
  top_buffer.prompt = _doc => {
    let e = emacs_prompt_endstring()
    let p = prompt()
    let s = emacs_prompt_startstring()
    s + p + e
  }
}

// ---------------------------------------------------------------------------
// Reading sentences

///|
/// [parse_to_dot]: read the input stream until a dot is encountered.
let parse_to_dot : @parsing.Entry[Unit] = @parsing.Procq::entry_of_parser(
  "Coqtoplevel.dot",
  (kwstate, st) => {
    while true {
      match st.next(kwstate) {
        Some(KEYWORD("." | "...")) => return Ok(())
        Some(EOI) => return Ok(())
        Some(_) => continue
        None => return Err(())
      }
    }
    Err(())
  },
)

///|
/// [discard_to_dot ()]: if an error occurred while parsing, we try to read
/// the input until a dot token is encountered. We assume that when a lexer
/// error occurs, at least one char was eaten.
fn discard_to_dot() -> Unit raise {
  @parsing.Procq::entry_parse(parse_to_dot, top_buffer.tokens) catch {
    e =>
      match @lib.Loc::strip(e) {
        @parsing.LexerErrorE(_) =>
          // Lexer failed
          discard_to_dot()
        _ => if @lib.CErrors::noncritical(e) { () } else { raise e }
      }
  }
}

///|
/// [read_sentence ~state input]
fn read_sentence(
  state~ : VernacState,
  input : @parsing.Parsable,
) -> VernacToplevel? raise {
  // XXX: careful with ignoring the state Eugene!
  @stm.Stm::parse_sentence(
    doc=state.doc,
    state.sid,
    entry=pm => g_toplevel_vernac_toplevel(pm),
    input,
  ) catch {
    reraise => {
      // No Sys.Break (see the header): discard the rest of the ill-formed
      // sentence.
      discard_to_dot()
      // The caller of read_sentence does the error printing now, this
      // should be re-enabled once we rely on the feedback error printer
      // again
      raise reraise
    }
  }
}

///|
/// [extract_default_loc loc doc_id sid]
fn extract_default_loc(
  loc : @lib.Loc?,
  doc_id : Int32,
  sid : @lib.Stateid,
) -> @lib.Loc? {
  match loc {
    Some(_) => loc
    None =>
      try {
        let doc = @stm.Stm::get_doc(doc_id)
        match @stm.Stm::get_ast(doc~, sid) {
          Some({ loc, .. }) => loc
          None => None
        }
      } catch {
        _ => loc
      }
  }
}

///|
/// [Coqloop.coqloop_feed]: Coqloop console feedback handler.
pub fn coqloop_feed(fb : @lib.Feedback) -> Unit {
  match fb.contents {
    Processed => ()
    Incomplete => ()
    Complete => ()
    ProcessingIn(_) => ()
    InProgress(_) => ()
    WorkerStatus(_, _) => ()
    AddedAxiom => ()
    GlobRef(_, _, _, _, _) => ()
    GlobDef(_, _, _, _) => ()
    FileDependency(_, _) => ()
    FileLoaded(_, _) => ()
    Custom(_, _, _) => ()
    // Re-enable when we switch back to feedback-based error printing
    Message(Error, _loc, _, _msg) => ()
    // TopErr.print_error_for_buffer ?loc lvl msg top_buffer
    Message(Warning, loc, qf, msg) => {
      let loc = extract_default_loc(loc, fb.doc_id, fb.span_id)
      TopErr::print_error_for_buffer(loc?, qf~, Warning, msg, top_buffer)
    }
    Message(lvl, loc, qf, msg) =>
      TopErr::print_error_for_buffer(loc?, qf~, lvl, msg, top_buffer)
  }
}

// ---------------------------------------------------------------------------
// Main rocq loop: read vernacular expressions until Drop is entered.
// Normally, the only exceptions that can come out of [do_vernac] and exit
// the loop are Drop and Quit. Any other exception there indicates an issue
// with [print_toplevel_error] above.

///|
/// [loop_flush_all ()]: flush in a compatible order with 8.5. This mimics
/// the semantics of the old Pp.flush_all.
fn loop_flush_all() -> Unit {
  // [flush stderr]: unbuffered (see the header)
  os_flush_stdout()
  @vernac.std_ft.val.flush()
  @vernac.err_ft.val.flush()
}

///|
/// [pequal cmp1 cmp2 (a1,a2) (b1,b2)]: goal equality heuristic.
fn[A, B] pequal(
  cmp1 : (A, A) -> Bool,
  cmp2 : (B, B) -> Bool,
  a : (A, B),
  b : (A, B),
) -> Bool {
  cmp1(a.0, b.0) && cmp2(a.1, b.1)
}

///|
/// [CList.equal eq l1 l2]
fn[A] coqloop_list_equal(
  eq : (A, A) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(x1, tail=r1), More(x2, tail=r2)) =>
      eq(x1, x2) && coqloop_list_equal(eq, r1, r2)
    _ => false
  }
}

///|
/// [evleq e1 e2]
fn evleq(e1 : @list.List[Int32], e2 : @list.List[Int32]) -> Bool {
  coqloop_list_equal((x, y) => x == y, e1, e2)
}

///|
/// [cproof p1 p2]
fn cproof(p1 : @proofs.Proof, p2 : @proofs.Proof) -> Bool {
  let { goals: a1, stack: a2, sigma: sigma1, .. } = p1.data()
  let { goals: b1, stack: b2, sigma: sigma2, .. } = p2.data()
  evleq(a1, b1) &&
  coqloop_list_equal((x, y) => pequal(evleq, evleq, x, y), a2, b2) &&
  sigma1.shelf() == sigma2.shelf() &&
  sigma1.given_up() == sigma2.given_up()
}

///|
/// [print_anyway_opts]
/// todo: could add other Set/Unset commands, such as "Printing Universes"
let print_anyway_opts : Array[Array[String]] = [["Diffs"]]

///|
/// [print_anyway c]
fn print_anyway(
  c : @vernac.VernacControlGenR[@vernac.ControlFlag, @vernac.SynterpVernacExpr],
) -> Bool {
  match c.expr {
    VernacSynterp(VernacSetOption(_, opt, _)) => print_anyway_opts.contains(opt)
    _ => false
  }
}

///|
/// [print_and_diff oldp proof]: print the proof step, possibly with diffs
/// highlighted.
fn print_and_diff(oldp : @proofs.Proof??, proof : @proofs.Proof) -> Unit raise {
  let output = if @vernac.show_diffs() {
    @vernac.pr_open_subgoals(oldp~, proof) catch {
      e =>
        match @lib.Loc::strip(e) {
          @lib.DiffFailure(msg) => {
            // todo: print the unparsable string (if we know it)
            @lib.Feedback::msg_warning(
              @lib.str("Diff failure: " + msg) +
              @lib.cut() +
              @lib.str("Showing results without diff highlighting"),
            )
            @vernac.pr_open_subgoals(proof)
          }
          _ => raise e
        }
    }
  } else {
    @vernac.pr_open_subgoals(proof)
  }
  @lib.Feedback::msg_notice(output)
}

///|
/// [top_goal_print ~doc c oldp newp]: we try to behave better when goal
/// printing raises an exception. This is mostly a hack as we should protect
/// printing in a more generic way, but that'll do for now.
fn top_goal_print(
  doc~ : @stm.Doc,
  c : @vernac.VernacControlGenR[@vernac.ControlFlag, @vernac.SynterpVernacExpr],
  oldp : @proofs.Proof?,
  newp : @proofs.Proof,
) -> Unit {
  try {
    let proof_changed = !(match oldp {
        Some(o) => cproof(o, newp)
        None => false
      })
    let print_goals = (
        proof_changed && @vernac.VernacstateDeclare::there_are_pending_proofs()
      ) ||
      print_anyway(c)
    if !@lib.quiet.val && print_goals {
      let dproof = @stm.Stm::get_prev_proof(
        doc~,
        @stm.Stm::get_current_state(doc~),
      )
      print_and_diff(Some(dproof), newp)
    }
  } catch {
    exn => {
      let loc = @lib.Loc::get_loc(exn)
      let msg = @lib.CErrors::print(exn)
      TopErr::print_error_for_buffer(loc?, Error, msg, top_buffer)
    }
  }
}

///|
/// [exit_on_error] (the option "Rocqtop Exit On Error")
let exit_on_error_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Rocqtop", "Exit", "On", "Error"],
  value=false,
) catch {
  e => abort("Coqloop: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [exit_on_error ()]
fn exit_on_error() -> Bool {
  (exit_on_error_getter.get)()
}

///|
/// [show_proof_diff_cmd ~state diff_opt]
fn show_proof_diff_cmd(
  state~ : VernacState,
  diff_opt : @vernac.DiffOpt,
) -> @lib.Pp raise {
  match state.proof {
    None => @lib.user_err(@lib.str("No proofs to diff."))
    Some(proof) => {
      let old = @stm.Stm::get_prev_proof(doc=state.doc, state.sid)
      @vernac.diff_proofs(
        flags=@pretyping.PrintingFlags::current(),
        diff_opt~,
        old?,
        proof,
      )
    }
  }
}

///|
/// [Coqloop.ml_toplevel_state]
pub let ml_toplevel_state : Ref[VernacState?] = Ref(None)

///|
/// [Coqloop.ml_toplevel_include_ran]
pub let ml_toplevel_include_ran : Ref[Bool] = Ref(false)

///|
/// [Findlib.package_directory pkg] (see the header).
fn coqloop_findlib_package_directory(pkg : String) -> String raise {
  match @boot.Env::initialized() {
    Some(Env(env)) => env.runtimelib().to_string()
    _ => raise @vernac.MltopError::NoSuchPackage(pkg, "")
  }
}

///|
/// [init_ocaml_path ()]: initialises the Ocaml toplevel before launching
/// it, so that it can find the "include" file in the *source* directory.
fn init_ocaml_path() -> Unit raise {
  let corelib = coqloop_findlib_package_directory("rocq-runtime")
  let add_subdir = (dl : String) => {
    @vernac.Mltop::add_ml_dir(@boot.Filename::concat(corelib, dl))
  }
  add_subdir("dev")
  for dl in @boot.coq_config.all_src_dirs {
    add_subdir(dl)
  }
}

///|
/// [init_and_run_ml_toploop ()]
fn init_and_run_ml_toploop() -> Unit raise {
  init_ocaml_path()
  @lib.Flags::with_option(
    @lib.in_ml_toplevel,
    _ => @vernac.Mltop::ocaml_toploop(init_file="ml_toplevel/include"),
    (),
  )
}

///|
/// [process_toplevel_command ~state stm]: we return whether the execution
/// should continue and a new state.
fn process_toplevel_command(
  state~ : VernacState,
  stm : VernacToplevel,
) -> (Bool, VernacState) raise {
  match stm {
    VernacDrop =>
      if @vernac.Mltop::is_ocaml_top() {
        // Save the last state for [go ()]
        ml_toplevel_state.val = Some(state)
        // Initialise and launch the OCaml toplevel
        init_and_run_ml_toploop()
        // Reinitialize the char stream
        reset_input_buffer(state~)
        // [go ()] was potentially executed — get the new state
        let state = match ml_toplevel_state.val {
          Some(s) => s
          None => abort("Option.get")
        }
        (true, state)
      } else {
        @lib.Feedback::msg_warning(@lib.str("There is no ML toplevel."))
        (true, state)
      }
    VernacBackTo(bid) => {
      let bid = @lib.Stateid::of_int(bid)
      let (doc, res) = @stm.Stm::edit_at(doc=state.doc, bid)
      if !(res is NewTip) {
        abort("Assert_failure: res = Stm.NewTip")
      }
      (true, { ..state, doc, sid: bid, })
    }
    VernacQuit => (false, state)
    VernacControl({ loc, v: c, }) => {
      let nstate = process_expr(state~, @lib.CAst::make(c, loc?))
      if !print_emacs.val {
        match nstate.proof {
          None => ()
          Some(proof) => top_goal_print(doc=state.doc, c, state.proof, proof)
        }
      }
      (true, nstate)
    }
    VernacShowGoalAt(gid~, sid~) => {
      let proof = @stm.Stm::get_proof(doc=state.doc, @lib.Stateid::of_int(sid))
      let goal = @vernac.pr_goal_emacs(proof~, gid, sid)
      @lib.Feedback::msg_notice(goal)
      (true, state)
    }
    VernacShowGoal(goalref) => {
      match state.proof {
        None => @lib.user_err(@lib.str("This command requires an open proof."))
        Some(proof) => {
          let oldp = @stm.Stm::get_prev_proof(doc=state.doc, state.sid)
          @lib.Feedback::msg_notice(
            @vernac.show_goal(goalref, proof, Some(oldp)),
          )
        }
      }
      (true, state)
    }
    VernacShowProofDiffs(diff_opt) => {
      // We print nothing if there are no goals left
      if !@vernac.color_enabled() {
        @lib.user_err(
          @lib.str(
            "Show Proof Diffs requires setting the \"-color\" command line argument to \"on\" or \"auto\".",
          ),
        )
      } else {
        let out = show_proof_diff_cmd(state~, diff_opt)
        @lib.Feedback::msg_notice(out)
      }
      (true, state)
    }
  }
}

///|
/// [read_and_execute ~state]
fn read_and_execute(state~ : VernacState) -> (Bool, VernacState) {
  try {
    resynch_buffer(top_buffer)
    let input = top_buffer.tokens
    match read_sentence(state~, input) {
      Some(stm) => process_toplevel_command(state~, stm)
      // End of file
      None => {
        top_stderr(@lib.fnl())
        (false, state)
      }
    }
  } catch {
    // Exception printing should be done by the feedback listener, however
    // this is not yet ready so we rely on the exception for now.
    // ([Sys_blocked_io]: see the header.)
    any => {
      let loc = @lib.Loc::get_loc(any)
      let msg = @lib.CErrors::print(any)
      TopErr::print_error_for_buffer(loc?, Error, msg, top_buffer)
      if exit_on_error() {
        @boot.exit(1)
      }
      (true, state)
    }
  }
}

///|
/// [Coqloop.loop ~state]
pub fn coqloop_loop(state~ : VernacState) -> VernacState raise {
  // Initialize buffer
  reset_input_buffer(state~)
  @lib.Flags::without_option(
    @lib.in_ml_toplevel,
    (state : VernacState) => {
      // The main loop ([aux], a tail-recursive function upstream)
      let mut state = state
      let mut running = true
      while running {
        loop_flush_all()
        top_stderr(@lib.fnl())
        if print_emacs.val {
          top_stderr(@lib.str((top_buffer.prompt)(state.doc)))
        }
        let (new_running, new_state) = read_and_execute(state~)
        running = new_running
        state = new_state
      }
      state
    },
    state,
  )
}

///|
/// [Coqloop.run ~opts ~state]
pub fn coqloop_run(
  opts~ : @sysinit.Coqargs,
  state~ : VernacState,
) -> Unit raise {
  print_emacs.val = opts.config.print_emacs
  // We initialize the console only if we run the toploop_run
  let tl_feed = @lib.Feedback::add_feeder(coqloop_feed)
  let _ : VernacState = coqloop_loop(state~)
  @lib.Feedback::del_feeder(tl_feed)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(exit_on_error_getter)
  @clib.keep_alive(parse_to_dot)
}
