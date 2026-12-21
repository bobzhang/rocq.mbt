// Tests of coqloop.mbt and g_toplevel.mlg: the location excerpts of
// TopErr, the console feedback handler, the toplevel grammar entry, and
// whole runs of the loop over a scripted input ([set_coqloop_input]).

///|
/// Run [f] with [std_ft] and [err_ft] writing to one buffer; returns what
/// was printed.
fn cl_capture(f : () -> Unit raise) -> String raise {
  let buf = StringBuilder::StringBuilder()
  let std0 = @vernac.std_ft.val
  let err0 = @vernac.err_ft.val
  @vernac.std_ft.val = @vernac.Formatter::make(s => buf.write_string(s), () => {
    ()
  })
  @vernac.err_ft.val = @vernac.Formatter::make(s => buf.write_string(s), () => {
    ()
  })
  defer {
    @vernac.std_ft.val = std0
    @vernac.err_ft.val = err0
  }
  f()
  buf.to_string()
}

///|
/// An input buffer holding [s] (already read), whose first byte is at the
/// stream position [start].
fn cl_buffer(s : String, start~ : Int32 = 0) -> InputBuffer {
  let bytes = @utf8.encode(s)
  let str : FixedArray[Byte] = FixedArray::makei(bytes.length(), i => bytes[i])
  let mut bols : @list.List[Int32] = @list.List([])
  for i, b in bytes {
    if b == b'\n' {
      bols = bols.prepend(i + 1)
    }
  }
  let stream : @gramlib.Stream[Unit, Char] = @gramlib.Stream::empty()
  {
    prompt: _ => "",
    str,
    len: bytes.length(),
    bols,
    stream,
    tokens: @parsing.Procq::parsable_make(stream),
    start,
  }
}

///|
/// The byte offset of the first occurrence of [sub] in [s].
fn cl_offset(s : String, sub : String) -> Int32 {
  let i = s.find(sub).unwrap()
  @utf8.encode(s.unsafe_substring(start=0, end=i)).length()
}

///|
fn cl_loc(bp : Int32, ep : Int32) -> @lib.Loc {
  @lib.Loc::create(ToplevelInput, 1, 0, bp, ep)
}

///|
fn cl_info(buf : InputBuffer, loc : @lib.Loc) -> String {
  match TopErr::error_info_for_buffer(loc~, buf) {
    Some(pp) => @lib.string_of_ppcmds(pp)
    None => "<none>"
  }
}

///|
test "TopErr: one-line excerpt" {
  let s = "Check (foo bar).\n"
  let buf = cl_buffer(s)
  let bp = cl_offset(s, "foo")
  inspect(
    cl_info(buf, cl_loc(bp, bp + 3)),
    content=(
      #|Toplevel input, characters 7-10:
      #|> Check (foo bar).
      #|>        ^^^
    ),
  )
  // no newline at the end of the command
  let buf = cl_buffer("Check foo")
  inspect(
    cl_info(buf, cl_loc(6, 9)),
    content=(
      #|Toplevel input, characters 6-9:
      #|> Check foo
      #|>       ^^^
    ),
  )
}

///|
test "TopErr: second line, buffer start, utf-8 and tabs" {
  // the buffer starts at position 100 of the stream: the location is
  // adjusted (and printed adjusted)
  let s = "Check I.\n\tCheck (α β).\n"
  let buf = cl_buffer(s, start=100)
  let bp = cl_offset(s, "β")
  inspect(
    cl_info(buf, cl_loc(100 + bp, 100 + bp + 2)),
    content=(
      #|Toplevel input, characters 20-22:
      #|> 	Check (α β).
      #|> 	         ^
    ),
  )
  // outside the buffer: no excerpt, the location is not adjusted
  inspect(
    cl_info(buf, cl_loc(10, 12)),
    content=(
      #|Toplevel input, characters 10-12:
    ),
  )
  // a location in a file
  let floc = @lib.Loc::create(InFile(dirpath=None, file="a.v"), 3, 10, 12, 15)
  inspect(
    cl_info(buf, floc),
    content=(
      #|File "a.v", line 3, characters 2-5:
    ),
  )
  inspect(TopErr::error_info_for_buffer(buf) is None, content="true")
}

///|
test "TopErr: multi-line excerpt" {
  let s = "Check (fun x =>\n  x\n  y z).\n"
  let buf = cl_buffer(s)
  let bp = cl_offset(s, "(fun")
  let ep = cl_offset(s, "z)") + 1
  inspect(
    cl_info(buf, cl_loc(bp, ep)),
    content=(
      #|Toplevel input, characters 6-25:
      #|> ..... (fun x =>
      #|>   x
      #|>   y z ..
    ),
  )
  let bp = cl_offset(s, "x =>")
  let ep = cl_offset(s, "y z") + 1
  inspect(
    cl_info(buf, cl_loc(bp, ep)),
    content=(
      #|Toplevel input, characters 11-23:
      #|> .......... x =>
      #|>   x
      #|>   y ....
    ),
  )
}

///|
test "TopErr: dotted_location and blanch_utf8_string" {
  debug_inspect(
    TopErr::dotted_location((3, 5)),
    content=(
      #|("", "  ")
    ),
  )
  debug_inspect(
    TopErr::dotted_location((3, 8)),
    content=(
      #|("....", " ")
    ),
  )
  let b = @utf8.encode("a\tβc")
  let s : FixedArray[Byte] = FixedArray::makei(b.length(), i => b[i])
  inspect(
    TopErr::blanch_utf8_string(s, 0, b.length()),
    content=(
      #| 	  
    ),
  )
}

///|
test "coqloop_feed: messages" {
  let out = cl_capture(() => {
    let fb = (c : @lib.FeedbackContent) => {
      coqloop_feed({
        doc_id: 0,
        span_id: @lib.Stateid::dummy(),
        route: 0,
        contents: c,
      })
    }
    fb(Message(Notice, None, [], @lib.str("a notice")))
    fb(Message(Info, None, [], @lib.str("some info")))
    // errors are printed by the loop, not by the feedback handler
    fb(Message(Error, None, [], @lib.str("an error")))
    fb(Processed)
    fb(AddedAxiom)
    // a located warning outside the input buffer
    fb(
      Message(
        Warning,
        Some(@lib.Loc::create(InFile(dirpath=None, file="b.v"), 2, 5, 6, 9)),
        [],
        @lib.str("a warning"),
      ),
    )
    // no location, unknown state: [extract_default_loc] keeps [None]
    fb(Message(Warning, None, [], @lib.str("unlocated warning")))
  })
  inspect(
    out,
    content=(
      #|a notice
      #|some info
      #|File "b.v", line 2, characters 1-4:
      #|Warning: a warning
      #|Warning: unlocated warning
      #|
    ),
  )
}

///|
test "coqloop_feed: located warning with an excerpt of the input buffer" {
  let s = "Check foo.\n"
  let saved = (
    top_buffer.str,
    top_buffer.len,
    top_buffer.bols,
    top_buffer.start,
  )
  defer {
    top_buffer.str = saved.0
    top_buffer.len = saved.1
    top_buffer.bols = saved.2
    top_buffer.start = saved.3
  }
  let b = cl_buffer(s)
  top_buffer.str = b.str
  top_buffer.len = b.len
  top_buffer.bols = b.bols
  top_buffer.start = 0
  let out = cl_capture(() => {
    coqloop_feed({
      doc_id: 0,
      span_id: @lib.Stateid::dummy(),
      route: 0,
      contents: Message(Warning, Some(cl_loc(6, 9)), [], @lib.str("careful")),
    })
  })
  inspect(
    out,
    content=(
      #|Toplevel input, characters 6-9:
      #|> Check foo.
      #|>       ^^^
      #|Warning: careful
      #|
    ),
  )
}

///|
/// Parse all the sentences of [s] with the toplevel entry.
fn cl_parse(s : String) -> Array[String] raise {
  let pa = @parsing.Procq::parsable_make(@gramlib.Stream::of_string(s))
  let res = []
  while true {
    match @parsing.Procq::entry_parse(g_toplevel_vernac_toplevel(None), pa) {
      None => break
      Some(VernacDrop) => res.push("Drop")
      Some(VernacQuit) => res.push("Quit")
      Some(VernacBackTo(n)) => res.push("BackTo \{n}")
      Some(VernacShowGoalAt(gid~, sid~)) =>
        res.push("ShowGoalAt gid=\{gid} sid=\{sid}")
      Some(VernacShowGoal(OpenSubgoals)) => res.push("ShowGoal OpenSubgoals")
      Some(VernacShowGoal(NthGoal(n))) => res.push("ShowGoal NthGoal \{n}")
      Some(VernacShowGoal(GoalId(q))) =>
        res.push("ShowGoal GoalId " + @library.string_of_qualid(q))
      Some(VernacShowProofDiffs(DiffOn)) => res.push("ShowProofDiffs DiffOn")
      Some(VernacShowProofDiffs(DiffRemoved)) =>
        res.push("ShowProofDiffs DiffRemoved")
      Some(VernacShowProofDiffs(_)) => res.push("ShowProofDiffs ?")
      Some(VernacControl(c)) =>
        res.push("Control " + @lib.string_of_ppcmds(@vernac.pr_vernac(c)))
    }
  }
  res
}

///|
test "g_toplevel: Drop, Quit, BackTo, Show Goal, Show Proof Diffs" {
  let gram = @parsing.Procq::freeze()
  defer (@parsing.Procq::unfreeze(gram) catch { _ => () })
  debug_inspect(
    cl_parse(
      "Drop. Quit. BackTo 3. Show Goal 2 at 5. Show Proof Diffs. Show Proof Diffs removed. Show. Show 2. Show Diffs foo.bar. Show Proof. Check x.",
    ),
    content=(
      #|[
      #|  "Drop",
      #|  "Quit",
      #|  "BackTo 3",
      #|  "ShowGoalAt gid=2 sid=5",
      #|  "ShowProofDiffs DiffOn",
      #|  "ShowProofDiffs DiffRemoved",
      #|  "ShowGoal OpenSubgoals",
      #|  "ShowGoal NthGoal 2",
      #|  "ShowGoal GoalId foo.bar",
      #|  "Control Show Proof.",
      #|  "Control Check x.",
      #|]
    ),
  )
}

///|
/// [Stm.init_process] may only run once per process.
let cl_process_initialized : Ref[Bool] = Ref(false)

///|
/// Run the loop on [input] in a fresh interactive document (no prelude);
/// returns everything printed (prompts and messages).
fn cl_run(input : String, emacs~ : Bool = false) -> String raise {
  let gram = @parsing.Procq::freeze()
  defer (@parsing.Procq::unfreeze(gram) catch { _ => () })
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let emacs0 = print_emacs.val
  let input0 = coqloop_stdin.val
  let prompt0 = top_buffer.prompt
  defer {
    print_emacs.val = emacs0
    coqloop_stdin.val = input0
    top_buffer.prompt = prompt0
  }
  if !cl_process_initialized.val {
    @stm.Stm::init_process(@stm.stm_default_opts(spawn_args=@list.List([])))
    cl_process_initialized.val = true
  }
  @library.Lib::init()
  @vernac.OpaquesSummary::init()
  @library.Global::set_indices_matter(false)
  @stm.Stm::init_core()
  let (doc, sid) = @stm.Stm::new_doc({
    doc_type: Interactive(TopLogical("Top")),
    injections: @list.List([]),
  })
  let state : VernacState = { doc, sid, proof: None, time: None, }
  let chars = input.to_array()
  let pos = Ref(0)
  set_coqloop_input(() => {
    if pos.val < chars.length() {
      pos.val += 1
      Some(chars[pos.val - 1])
    } else {
      None
    }
  })
  print_emacs.val = emacs
  cl_capture(() => {
    let fid = @lib.Feedback::add_feeder(coqloop_feed)
    defer @lib.Feedback::del_feeder(fid)
    ignore(coqloop_loop(state~))
  })
}

///|
test "loop: commands, goals, errors with excerpts, Quit" {
  let out = cl_run(
    (
      #|Inductive True : Prop := I : True.
      #|Lemma t : True.
      #|Show.
      #|Proof I.
      #|Check t. Fail Check u.
      #|Check (fun x =>
      #|  x y
      #|  undefined).
      #|Check (I
      #|  I).
      #|Foo bar baz.
      #|Check I.
      #|Quit.
      #|Check I.
      #|
    ),
  )
  inspect(
    out,
    content=(
      #|
      #|Rocq < True is defined
      #|True_rect is defined
      #|True_ind is defined
      #|True_rec is defined
      #|True_sind is defined
      #|
      #|Rocq < 1 goal
      #|  
      #|  ============================
      #|  True
      #|
      #|t < 1 goal
      #|  
      #|  ============================
      #|  True
      #|
      #|t < Toplevel input, characters 0-8:
      #|> Proof I.
      #|> ^^^^^^^^
      #|Warning: "Proof term." is deprecated. Use "Proof. exact term. Qed." instead.
      #|[deprecated-exact-proof,deprecated-since-9.2,deprecated,default]
      #|t is defined
      #|
      #|Rocq < t
      #|     : True
      #|
      #|The command has indeed failed with message:
      #|The reference u was not found in the current environment.
      #|
      #|Rocq < Rocq < Rocq < Toplevel input, characters 20-21:
      #|>   x y
      #|>     ^
      #|Error: The reference y was not found in the current environment.
      #|
      #|Rocq < Rocq < Toplevel input, characters 7-12:
      #|> ...... I
      #|>   I ..
      #|Error: Illegal application (Non-functional construction): 
      #|The expression "I" of type "True" cannot be applied to the term
      #| "I" : "True"
      #|
      #|Rocq < Toplevel input, characters 0-3:
      #|> Foo bar baz.
      #|> ^^^
      #|Error: Syntax error: illegal begin of toplevel:vernac_toplevel.
      #|
      #|Rocq < I
      #|     : True
      #|
      #|Rocq < 
    ),
  )
}

///|
test "loop: end of file, BackTo, Drop, Show errors" {
  let out = cl_run(
    (
      #|Inductive True : Prop := I : True.
      #|Show.
      #|Show Proof Diffs.
      #|Drop.
      #|BackTo 1.
      #|Check I.
    ),
  )
  inspect(
    out,
    content=(
      #|
      #|Rocq < True is defined
      #|True_rect is defined
      #|True_ind is defined
      #|True_rec is defined
      #|True_sind is defined
      #|
      #|Rocq < Error: This command requires an open proof.
      #|
      #|Rocq < Error: No proofs to diff.
      #|
      #|Rocq < Toplevel input, characters 0-34:
      #|Warning: There is no ML toplevel.
      #|
      #|Rocq < 
      #|Rocq < Toplevel input, characters 6-7:
      #|> Check I.
      #|>       ^
      #|Error: The reference I was not found in the current environment.
      #|
      #|
      #|
    ),
  )
}

///|
/// Replace the state numbers of the emacs prompts (the counter of state
/// ids is global to the test process) by [#].
fn cl_hide_state_numbers(s : String) -> String {
  let b = StringBuilder::StringBuilder()
  let chars = s.to_array()
  let mut i = 0
  while i < chars.length() {
    b.write_char(chars[i])
    if chars[i] == ' ' && i > 0 && chars[i - 1] == '<' {
      let mut j = i + 1
      while j < chars.length() && chars[j] >= '0' && chars[j] <= '9' {
        j += 1
      }
      if j > i + 1 && j < chars.length() && chars[j] == ' ' {
        b.write_char('#')
        i = j
        continue
      }
    }
    i += 1
  }
  b.to_string()
}

///|
test "loop: emacs mode prompts" {
  let out = cl_run(
    (
      #|Inductive True : Prop := I : True.
      #|Lemma t : True.
    ),
    emacs=true,
  )
  inspect(
    cl_hide_state_numbers(out),
    content=(
      #|
      #|<prompt>Rocq < # || 0 < </prompt><infomsg>True is defined</infomsg>
      #|<infomsg>True_rect is defined</infomsg>
      #|<infomsg>True_ind is defined</infomsg>
      #|<infomsg>True_rec is defined</infomsg>
      #|<infomsg>True_sind is defined</infomsg>
      #|
      #|<prompt>Rocq < # || 0 < </prompt>
      #|<prompt>t < # |t| 0 < </prompt>
      #|
    ),
  )
}
