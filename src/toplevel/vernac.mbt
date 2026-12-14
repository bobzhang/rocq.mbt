// Port of toplevel/vernac.ml: parsing and execution of vernacular files.
//
// Deviations:
// - [Vernac.State.t] is [VernacState]; [time_output] is [TimeOutput].
// - Files are read whole through the OS hooks ([os_read_file]); a byte
//   order mark is skipped as [open_utf8_file_in] does.
// - [NewProfile.profile] is not ported (no profiling events): the profiled
//   computations are run directly.
// - Exninfo: the location added to errors is the one of
//   [@lib.Loc::add_loc]; [Exninfo.capture]/[iraise] keep the error as is.
// - The beautifier prints each command with [Formatter::print_flush]
//   (OCaml: [Pp.pp_with] then a flush at the end of the file); the output
//   is the same.

///|
/// [Vernac.time_output]
pub enum TimeOutput {
  ToFeedback
  ToChannel(@vernac.Formatter)
}

///|
/// [Vernac.make_time_output]
pub fn make_time_output(t : @sysinit.TimeConfig) -> TimeOutput raise {
  match t {
    ToFeedback => ToFeedback
    ToFile(f) => {
      let ch = os_open_out(f)
      let fch = @vernac.Formatter::of_out_channel(ch)
      let close = () => {
        fch.flush()
        (ch.close)()
      }
      @boot.at_exit(close)
      ToChannel(fch)
    }
  }
}

///|
/// [Vernac.State.t]
pub(all) struct VernacState {
  doc : @stm.Doc
  sid : @lib.Stateid
  proof : @proofs.Proof?
  time : TimeOutput?
}

///|
/// [checknav]
fn vernac_checknav(ast : @vernac.VernacControl) -> Unit raise {
  let expr = ast.v.expr
  if @vernac.is_navigation_vernac(expr) && !@vernac.is_reset(expr) {
    @lib.user_err(
      loc?=ast.loc,
      @lib.str("Navigation commands forbidden in files."),
    )
  }
}

///|
/// [vernac_beautify fmt ast comments]
fn vernac_beautify(
  fmt : @vernac.Formatter,
  ast : @vernac.VernacControl,
  comments : Array[((Int, Int), String)],
) -> Unit raise {
  try {
    @printing.beautify_comments.val = @list.List(comments)
    let (bp, ep) = match ast.loc {
      Some(loc) => (loc.bp, loc.ep)
      None => (0, 0)
    }
    let before = @printing.extract_comments(bp)
    let before = if before.is_empty() {
      @lib.mt()
    } else {
      @lib.comment(before) + @lib.fnl()
    }
    let com = @vernac.pr_vernac(ast) + @lib.fnl()
    let after = @lib.comment(@printing.extract_comments(ep))
    fmt.print_flush(@lib.hov(0, before + com + after))
  } catch {
    e =>
      match ast.loc {
        None => raise e
        Some(loc) => raise @lib.Loc::add_loc(e, loc)
      }
  }
}

///|
/// [emit_time state com tstart tend]
fn vernac_emit_time(
  state : VernacState,
  com : @vernac.VernacControl,
  tstart : @vernac.SystemDuration,
  tend : @vernac.SystemDuration,
) -> Unit {
  match state.time {
    None => ()
    Some(time) => {
      let pp = @vernac.pr_cmd_header(com) +
        @vernac.system_fmt_time_difference(tstart, tend)
      match time {
        ToFeedback => @lib.Feedback::msg_notice(pp)
        ToChannel(ch) => ch.print_flush(pp + @lib.fnl())
      }
    }
  }
}

///|
/// [Vernac.interp_vernac ~check ~state com]
pub fn interp_vernac(
  check~ : Bool,
  state~ : VernacState,
  com : @vernac.VernacControl,
) -> VernacState raise {
  try {
    let (doc, nsid, ntip) = @stm.Stm::add(
      doc=state.doc,
      ontop=state.sid,
      !@lib.quiet.val,
      com,
    )
    // Main STM interaction
    if !(ntip is NewAddTip) {
      @lib.anomaly(
        @lib.str("vernac.ml: We got an unfocus operation on the toplevel!"),
      )
    }
    // Force the command
    if check {
      @stm.Stm::observe(doc~, nsid)
    }
    let new_proof = @vernac.VernacstateDeclare::give_me_the_proof_opt()
    { ..state, doc, sid: nsid, proof: new_proof }
  } catch {
    reraise =>
      // Set the loc to the whole command if no loc
      match (@lib.Loc::get_loc(reraise), com.loc) {
        (None, Some(loc)) => raise @lib.Loc::add_loc(reraise, loc)
        (Some(_), _) | (_, None) => raise reraise
      }
  }
}

///|
/// [open_utf8_file_in file] + [Gramlib.Stream.of_channel]
fn vernac_open_source(file : String) -> String raise {
  let contents = os_read_file(file)
  if contents.has_prefix("\u{FEFF}") {
    contents.unsafe_substring(start=1, end=contents.length())
  } else {
    contents
  }
}

///|
/// [load_vernac_core ~beautify ~check ~state ?source file]: load a vernac
/// file. CErrors are annotated with file and location.
fn vernac_load_vernac_core(
  beautify~ : @vernac.Formatter?,
  check~ : Bool,
  state~ : VernacState,
  source? : @lib.LocSource,
  file : String,
) -> VernacState raise {
  // Keep in sync
  let contents = vernac_open_source(file)
  let source : @lib.LocSource = match source {
    Some(s) => s
    None => InFile(dirpath=None, file~)
  }
  let in_pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::initial(source),
    @gramlib.Stream::of_string(contents),
  )
  let mut state = state
  while true {
    let tstart = @vernac.system_get_time()
    match
      @stm.Stm::parse_sentence(
        doc=state.doc,
        entry=pm => @vernac.main_entry(pm),
        state.sid,
        in_pa,
      ) {
      None => {
        match beautify {
          Some(beautify) =>
            // print end of file comments if any
            beautify.print_flush(
              @lib.comment(
                @list.List(
                  @parsing.Procq::parsable_comments(in_pa).map(x => x.1),
                ),
              ),
            )
          None => ()
        }
        break
      }
      Some(ast) => {
        match beautify {
          Some(beautify) => {
            vernac_beautify(
              beautify,
              ast,
              @parsing.Procq::parsable_comments(in_pa),
            )
            @parsing.Procq::parsable_drop_comments(in_pa)
          }
          None => ()
        }
        vernac_checknav(ast)
        let st = state
        state = {
          defer {
            let tend = @vernac.system_get_time()
            // The -time option is only supported from console-based
            // clients due to the way it prints.
            vernac_emit_time(st, ast, tstart, tend)
          }
          @lib.Flags::silently(ast => interp_vernac(check~, state=st, ast), ast)
        }
      }
    }
  }
  state
}

///|
/// [Vernac.process_expr ~state loc_ast] (the inner function).
fn vernac_process_expr_inner(
  state~ : VernacState,
  loc_ast : @vernac.VernacControl,
) -> VernacState raise {
  try interp_vernac(check=true, state~, loc_ast) catch {
    reraise => {
      // Exceptions don't carry enough state to print themselves (typically
      // missing the nametab) so we need to print before resetting to an
      // older state. See eg #16745
      let loc = @lib.Loc::get_loc(reraise)
      let reraise : Error = @lib.UserError(
        None,
        @lib.CErrors::print(reraise),
      )
      // Keep just the loc in the info as it's printed separately
      ignore(@stm.Stm::edit_at(doc=state.doc, state.sid))
      match loc {
        Some(loc) => raise @lib.Loc::add_loc(reraise, loc)
        None => raise reraise
      }
    }
  }
}

///|
/// [Vernac.process_expr ~state loc_ast]
pub fn process_expr(
  state~ : VernacState,
  loc_ast : @vernac.VernacControl,
) -> VernacState raise {
  let tstart = @vernac.system_get_time()
  defer {
    let tend = @vernac.system_get_time()
    vernac_emit_time(state, loc_ast, tstart, tend)
  }
  vernac_process_expr_inner(state~, loc_ast)
}

// ---------------------------------------------------------------------------
// Beautify-specific code

///|
/// [beautify_suffix]
let vernac_beautify_suffix : String = ".beautified"

///|
/// [set_formatter_translator ch]
fn vernac_set_formatter_translator(
  ch : @vernac.OutChannel,
) -> @vernac.Formatter {
  let ft = @vernac.Formatter::make(s => (ch.output_string)(s), () => (ch.flush)())
  ft.set_max_boxes(0x7fffffff)
  ft
}

///|
/// [open_beautify filename]
fn vernac_open_beautify(
  filename : String,
) -> (@vernac.Formatter, () -> Unit) raise {
  let chan_beautify = os_open_out(filename + vernac_beautify_suffix)
  let fmt = vernac_set_formatter_translator(chan_beautify)
  (
    fmt,
    () => {
      fmt.flush()
      (chan_beautify.close)()
    },
  )
}

///|
/// [Vernac.load_vernac ?beautify ~check ~state ?source filename]: main
/// driver for file loading. For now, we only do one beautify pass.
pub fn load_vernac(
  beautify~ : Bool = false,
  check~ : Bool,
  state~ : VernacState,
  source? : @lib.LocSource,
  filename : String,
) -> VernacState raise {
  let (beautify, close_beautify) = if !beautify {
    (None, () => ())
  } else {
    let (fmt, close) = vernac_open_beautify(filename)
    (Some(fmt), close)
  }
  defer close_beautify()
  vernac_load_vernac_core(beautify~, check~, state~, source?, filename)
}
