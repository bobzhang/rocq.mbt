// Tests of topfmt.mbt: formatter parameters, the console loggers (levels,
// headers, locations, margins, emacs quoting), tag printing with terminal
// styles, error printing and command headers.

///|
/// Run [f] with [std_ft] and [err_ft] printing to two buffers; returns
/// (stdout, stderr).
fn tfmtt_capture(
  f : () -> Unit raise,
  margin? : Int32,
) -> (String, String) raise {
  let out = StringBuilder()
  let err = StringBuilder()
  let old = (@vernac.std_ft.val, @vernac.err_ft.val)
  let std = @vernac.Formatter::of_out_channel(
    @vernac.OutChannel::of_buffer(out),
  )
  @vernac.set_dflt_gp(std)
  let errf = @vernac.with_output_to(@vernac.OutChannel::of_buffer(err))
  match margin {
    Some(m) => {
      std.set_margin(m)
      errf.set_margin(m)
    }
    None => ()
  }
  @vernac.std_ft.val = std
  @vernac.err_ft.val = errf
  defer {
    @vernac.std_ft.val = old.0
    @vernac.err_ft.val = old.1
  }
  f()
  (out.to_string(), err.to_string())
}

///|
test "topfmt: default parameters of the formatters" {
  // std_ft / err_ft start with these parameters, but the initialization of
  // the summaries (option Printing Width, run by other test files of the
  // package) sets their margin through [set_margin], so check the
  // parameters on fresh formatters
  let f1 = @vernac.Formatter::make(_ => (), () => ())
  @vernac.set_dflt_gp(f1)
  assert_eq(@vernac.get_gp(f1), @vernac.dflt_gp)
  let f2 = @vernac.with_output_to(
    @vernac.OutChannel::of_buffer(StringBuilder()),
  )
  assert_eq(@vernac.get_gp(f2), @vernac.deep_gp)
  assert_eq(@vernac.get_margin(), Some(78))
  assert_eq(@vernac.get_depth_boxes(), Some(50))
  let ft = @vernac.Formatter::make(_ => (), () => ())
  // Format's defaults
  assert_eq(ft.get_margin(), 78)
  assert_eq(ft.get_max_indent(), 68)
  assert_eq(ft.get_ellipsis_text(), ".")
  // pp_set_margin keeps max_indent when it fits, otherwise keeps the
  // minimal space left (32 after set_margin(100)) or takes half the margin
  ft.set_margin(100)
  assert_eq(ft.get_max_indent(), 68)
  ft.set_margin(40)
  assert_eq(ft.get_max_indent(), 20)
  // max boxes must be > 1
  ft.set_max_boxes(1)
  assert_eq(ft.get_max_boxes(), 0x7fffffff)
}

///|
test "topfmt: std_logger levels and headers" {
  let (out, err) = tfmtt_capture(() => {
    @vernac.std_logger(Notice, @lib.str("notice message"))
    @vernac.std_logger(Info, @lib.str("info message"))
    @vernac.std_logger(Debug, @lib.str("debug message"))
    @vernac.std_logger(Warning, @lib.str("warning message"))
    @vernac.std_logger(Error, @lib.str("error message"))
  })
  assert_eq(out, "notice message\ninfo message\nDebug: debug message\n")
  assert_eq(err, "Warning: warning message\nError: error message\n")
}

///|
test "topfmt: std_logger with a header and margins" {
  let words = @lib.prlist_with_sep(
    @lib.spc,
    @lib.str,
    @list.List(["aaaa", "bbbb", "cccc", "dddd", "eeee", "ffff"]),
  )
  let (out, err) = tfmtt_capture(margin=20, () => {
    @vernac.std_logger(Notice, words)
    @vernac.std_logger(
      pre_hdr=@lib.str("File \"a.v\", line 1, characters 0-3:"),
      Error,
      words,
    )
  })
  assert_eq(out, "aaaa bbbb cccc dddd\neeee ffff\n")
  // [hov 0 (hdr ++ msg)]: the continuation lines are aligned on "Error:"
  assert_eq(
    err, "File \"a.v\", line 1, characters 0-3:\nError: aaaa bbbb\ncccc dddd eeee ffff\n",
  )
}

///|
test "topfmt: quickfixes are printed in test mode" {
  let loc = @lib.Loc::make_loc(3, 5)
  let qf = [@lib.Quickfix::make(loc~, @lib.str("fix"))]
  let old = @lib.test_mode.val
  @lib.test_mode.val = false
  let (_, err1) = tfmtt_capture(() => {
    @vernac.std_logger(qf~, Warning, @lib.str("w"))
  })
  @lib.test_mode.val = true
  let (_, err2) = tfmtt_capture(() => {
    @vernac.std_logger(qf~, Warning, @lib.str("w"))
  })
  @lib.test_mode.val = old
  assert_eq(err1, "Warning: w\n")
  assert_eq(
    err2,
    "Warning: w\n" + @lib.string_of_ppcmds(@lib.Quickfix::print(qf)) + "\n",
  )
}

///|
test "topfmt: emacs_logger quotes warnings and infos" {
  let (out, err) = tfmtt_capture(() => {
    @vernac.emacs_logger(Notice, @lib.str("n"))
    @vernac.emacs_logger(Info, @lib.str("i"))
    @vernac.emacs_logger(Warning, @lib.str("w"))
    @vernac.emacs_logger(Error, @lib.str("e"))
  })
  assert_eq(out, "n\n<infomsg>i</infomsg>\n")
  assert_eq(err, "<warning>Warning: w</warning>\nError: e\n")
}

///|
test "topfmt: maximal number of boxes and ellipsis" {
  let buf = StringBuilder()
  let ft = @vernac.with_output_to(@vernac.OutChannel::of_buffer(buf))
  ft.set_max_boxes(3)
  ft.print_flush(
    @lib.str("a") +
    @lib.hov(
      0,
      @lib.str("b") + @lib.hov(0, @lib.str("c") + @lib.hov(0, @lib.str("d"))),
    ) +
    @lib.str("e"),
  )
  // the root box has depth 1: the second nested box reaches the limit
  assert_eq(buf.to_string(), "ab...e")
}

///|
test "topfmt: set_margin changes the toplevel formatters and str_formatter" {
  let d = @lib.prlist_with_sep(
    @lib.spc,
    @lib.str,
    @list.List(["aaaaaaaaaa", "bbbbbbbbbb", "cccccccccc"]),
  )
  @vernac.set_margin(Some(25))
  let s = @lib.string_of_ppcmds(d)
  let m = @vernac.get_margin()
  let mi = @vernac.std_ft.val.get_max_indent()
  @vernac.set_margin(None)
  // restore the initial maximal indentations
  @lib.str_formatter_geometry.set_max_indent(68)
  @vernac.std_ft.val.set_max_indent(50)
  @vernac.err_ft.val.set_max_indent(50)
  assert_eq(m, Some(25))
  // max (64 * 25 / 100) (25 - 30)
  assert_eq(mi, 16)
  assert_eq(s, "aaaaaaaaaa bbbbbbbbbb\ncccccccccc")
  assert_eq(@vernac.get_margin(), Some(78))
  assert_eq(@lib.string_of_ppcmds(d), "aaaaaaaaaa bbbbbbbbbb cccccccccc")
}

///|
test "topfmt: tags with terminal colors" {
  @vernac.default_styles()
  let (out, err) = tfmtt_capture(() => {
    @vernac.init_terminal_output(color=true)
    @vernac.std_logger(Error, @lib.str("Oops"))
    @vernac.std_logger(
      Notice,
      @lib.str("x ") + @lib.tag("constr.keyword", @lib.str("fun")),
    )
  })
  assert_eq(out, "x \u{1b}[1mfun\u{1b}[0m\n")
  assert_eq(err, "\u{1b}[37;41;1mError:\u{1b}[0m Oops\n")
}

///|
test "topfmt: textual tags and emacs print strings" {
  @vernac.default_styles()
  @vernac.set_emacs_print_strings()
  let (out, _) = tfmtt_capture(() => {
    @vernac.init_terminal_output(color=false)
    @vernac.std_logger(
      Notice,
      @lib.tag("diff.added", @lib.str("new")) +
      @lib.str(" ") +
      @lib.tag("constr.keyword", @lib.str("fun")),
    )
  })
  assert_eq(out, "<diff.added>new</diff.added> fun\n")
  let tags = @vernac.dump_tags().map(x => x.0).to_array()
  // CString.Map order
  assert_eq(tags[0], "constr.evar")
  assert_eq(tags.contains("diff.added.bg"), true)
  let i = tags.search("diff.added").unwrap()
  assert_eq(tags[i + 1], "diff.added.bg")
  // reset the styles for the other tests
  @vernac.parse_color_config(
    "diff.added=48;2;0;141;0;4:diff.removed=48;2;170;0;0;4:diff.added.bg=48;2;0;91;0:diff.removed.bg=48;2;91;0;0",
  )
}

///|
test "topfmt: parse_color_config" {
  @vernac.parse_color_config("constr.keyword=31")
  let st = @vernac.dump_tags()
    .iter()
    .find_first(x => x.0 == "constr.keyword")
    .unwrap()
  assert_eq(st.1.fg_color, Some(RED))
  @vernac.default_styles()
}

///|
test "topfmt: phases and error printing" {
  let loc = @lib.Loc::create(InFile(dirpath=None, file="f.v"), 2, 10, 14, 17)
  assert_eq(@vernac.pr_phase(), None)
  assert_eq(
    @vernac.pr_phase(loc~).map(@lib.string_of_ppcmds),
    Some("File \"f.v\", line 2, characters 4-7:"),
  )
  let r = @vernac.in_phase(
    phase=LoadingPrelude,
    (_ : Unit) => @vernac.pr_phase(),
    (),
  )
  assert_eq(r.map(@lib.string_of_ppcmds), Some("While loading initial state:"))
  let r = @vernac.in_phase(
    phase=LoadingRcFile,
    (_ : Unit) => @vernac.pr_phase(),
    (),
  )
  assert_eq(r, None)
  let r = @vernac.in_phase(
    phase=CompilationPhase,
    (_ : Unit) => @vernac.pr_phase(loc~),
    (),
  )
  assert_eq(
    r.map(@lib.string_of_ppcmds),
    Some("File \"f.v\", line 2, characters 4-7:"),
  )
  // the phase is restored when [f] raises
  let r : Result[Unit, Error] = try
    @vernac.in_phase(
      phase=Initialization,
      (_ : Unit) => @lib.user_err(@lib.str("x")),
      (),
    )
    |> Ok
  catch {
    e => Err(e)
  }
  assert_true(r is Err(_))
  assert_eq(@vernac.pr_phase(), None)
  let (_, err) = tfmtt_capture(() => {
    @vernac.print_err_exn(@lib.UserError(Some(loc), @lib.str("Bad thing.")))
  })
  assert_eq(err, "File \"f.v\", line 2, characters 4-7:\nError: Bad thing.\n\n")
}

///|
test "topfmt: pr_cmd_header" {
  let cmd = match
    @parsing.Procq::parse_string(
      @vernac.main_entry(None),
      "Definition   a_rather_long_identifier_name := 0.",
    ) {
    Some(v) => v
    None => fail("no command")
  }
  let s = @lib.string_of_ppcmds(@vernac.pr_cmd_header(cmd))
  assert_eq(s, "Chars 0 - 48 [Definition~a_rather_long_ident...] ")
}
