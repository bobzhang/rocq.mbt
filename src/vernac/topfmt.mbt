// Port of vernac/topfmt.ml (+ topfmt.mli): console printing options, the
// formatters of the toplevel ([std_ft], [err_ft]), the console loggers of
// feedback messages ([std_logger], [emacs_logger]), the terminal colors of
// printing tags and the printing of errors.
//
// Deviations:
// - OCaml's [Format.formatter] is the struct [Formatter]: its geometry
//   ([@lib.FormatGeometry]: margin, minimal space left, maximal
//   indentation, with Format's setter semantics), maximal number of boxes,
//   ellipsis, [mark_tags] / [print_tags] flags, tag functions
//   ([FormatterStagFunctions]) and output functions
//   ([FormatterOutFunctions]). Printing ([Formatter::print_flush], i.e.
//   [pp_with ft d; Format.pp_print_flush ft ()]) runs OCaml's Format
//   algorithm through [@lib.Pp::print_with_formatter]; a formatter always
//   prints whole documents followed by a flush, so that its pretty-printing
//   state does not survive between two prints, as is the case for every
//   use in Topfmt. Tags are strings ([Format.String_tag]); the branches of
//   the tag functions on other tags cannot happen. The print tag functions
//   ([print_open_stag] / [print_close_stag]) return the text that OCaml's
//   prints with [Format.pp_print_as ft 0].
// - There are no OCaml channels: [out_channel] is the struct [OutChannel]
//   (output, flush and close functions). [stdout_channel] /
//   [stderr_channel] (the channels of [Format.std_formatter] /
//   [Format.err_formatter]) are line-buffered: every complete line is
//   printed with [println] / [eprintln]; an incomplete line stays in the
//   buffer until its end of line is output (flushing does not print it).
//   [OutChannel::of_buffer] writes to a [StringBuilder].
// - [with_output_to_file] (and the profile files of VernacControl) open
//   files through the hook [set_output_file_system] ([Unix.mkdir] and
//   [open_out_gen]); the default hook aborts ("no file system installed"),
//   like Loadpath's file system (loadpath_system.mbt). The parts of
//   lib/system.ml it uses ([output_directory], [get_output_path] with its
//   warning "default-output-directory", [mkdir]) are ported here
//   ([system_output_directory], [system_get_output_path],
//   [system_mkdir]); [Sys.getcwd] and [Sys.file_exists] are those of the
//   Loadpath file system.
// - [Memprof_coq.Masking.with_resource] (masking asynchronous exceptions)
//   is a plain acquire / scope / release.
// - [Profile_tactic.set_get_printing_width get_margin0] is done in
//   [fn init].
// - [print_err_exn] takes the location of the error from the error itself
//   ([@lib.Loc::get_loc], see PORTING.md "Located errors").
// - [Printexc.to_string e] is [e.to_string()].

///|
/// [Topfmt.pp_global_params]
#derive(Eq, Debug)
pub(all) struct PpGlobalParams {
  margin : Int32
  max_indent : Int32
  max_depth : Int32
  ellipsis : String
}

///|
/// [Topfmt.dflt_gp]: default parameters of pretty-printing.
pub let dflt_gp : PpGlobalParams = {
  margin: 78,
  max_indent: 50,
  max_depth: 50,
  ellipsis: "...",
}

///|
/// [Topfmt.deep_gp]: a deeper pretty-printer to print proof scripts.
pub let deep_gp : PpGlobalParams = {
  margin: 78,
  max_indent: 50,
  max_depth: 10000,
  ellipsis: "...",
}

// ---------------------------------------------------------------------------
// Output channels and formatters (OCaml's out_channel and Format.formatter)

///|
/// OCaml's [out_channel] (see the header).
pub(all) struct OutChannel {
  /// [output_string ch s]
  output_string : (String) -> Unit
  /// [flush ch]
  flush : () -> Unit
  /// [close_out ch]
  close : () -> Unit
}

///|
/// A channel writing to a buffer.
pub fn OutChannel::of_buffer(buf : StringBuilder) -> OutChannel {
  { output_string: s => buf.write_string(s), flush: () => (), close: () => (), }
}

///|
/// A line-buffered channel printing each complete line with [print].
fn tfmt_line_channel(print : (String) -> Unit) -> OutChannel {
  let pending = StringBuilder()
  {
    output_string: s => {
      let lines = s.split("\n").collect()
      for i, line in lines {
        if i > 0 {
          print(pending.to_string())
          pending.reset()
        }
        pending.write_string(line.to_owned())
      }
    },
    flush: () => (),
    close: () => (),
  }
}

///|
/// OCaml's [stdout] (see the header).
pub let stdout_channel : OutChannel = tfmt_line_channel(s => println(s))

///|
/// OCaml's [stderr] (see the header).
pub let stderr_channel : OutChannel = tfmt_line_channel(s => eprintln(s))

///|
/// [Format.formatter_out_functions]
pub(all) struct FormatterOutFunctions {
  out_string : (String) -> Unit
  out_flush : () -> Unit
  out_newline : () -> Unit
}

///|
/// [Format.formatter_stag_functions] on string tags (see the header).
pub(all) struct FormatterStagFunctions {
  mark_open_stag : (String) -> String
  mark_close_stag : (String) -> String
  print_open_stag : (String) -> String?
  print_close_stag : (String) -> String?
}

///|
/// [Format.formatter] (see the header).
pub struct Formatter {
  geometry : @lib.FormatGeometry
  mut max_boxes : Int32
  mut ellipsis : String
  mut mark_tags : Bool
  mut print_tags : Bool
  mut stag_functions : FormatterStagFunctions
  mut out_functions : FormatterOutFunctions
}

///|
/// [Format.make_formatter out flush]: the default tag functions print
/// [<tag>] / [</tag>] markers, the newline function outputs ["\n"].
pub fn Formatter::make(
  out_string : (String) -> Unit,
  out_flush : () -> Unit,
) -> Formatter {
  {
    geometry: @lib.FormatGeometry::new(),
    max_boxes: 0x7fffffff,
    ellipsis: ".",
    mark_tags: false,
    print_tags: false,
    stag_functions: {
      mark_open_stag: s => "<" + s + ">",
      mark_close_stag: s => "</" + s + ">",
      print_open_stag: _ => None,
      print_close_stag: _ => None,
    },
    out_functions: {
      out_string,
      out_flush,
      out_newline: () => out_string("\n"),
    },
  }
}

///|
/// [Format.formatter_of_out_channel]
pub fn Formatter::of_out_channel(ch : OutChannel) -> Formatter {
  Formatter::make(s => (ch.output_string)(s), () => (ch.flush)())
}

///|
/// [Format.pp_set_margin]
pub fn Formatter::set_margin(self : Formatter, n : Int32) -> Unit {
  self.geometry.set_margin(n)
}

///|
/// [Format.pp_get_margin]
pub fn Formatter::get_margin(self : Formatter) -> Int32 {
  self.geometry.margin()
}

///|
/// [Format.pp_set_max_indent]
pub fn Formatter::set_max_indent(self : Formatter, n : Int32) -> Unit {
  self.geometry.set_max_indent(n)
}

///|
/// [Format.pp_get_max_indent]
pub fn Formatter::get_max_indent(self : Formatter) -> Int32 {
  self.geometry.max_indent()
}

///|
/// [Format.pp_set_max_boxes]
pub fn Formatter::set_max_boxes(self : Formatter, n : Int32) -> Unit {
  if n > 1 {
    self.max_boxes = n
  }
}

///|
/// [Format.pp_get_max_boxes]
pub fn Formatter::get_max_boxes(self : Formatter) -> Int32 {
  self.max_boxes
}

///|
/// [Format.pp_set_ellipsis_text]
pub fn Formatter::set_ellipsis_text(self : Formatter, s : String) -> Unit {
  self.ellipsis = s
}

///|
/// [Format.pp_get_ellipsis_text]
pub fn Formatter::get_ellipsis_text(self : Formatter) -> String {
  self.ellipsis
}

///|
/// [Format.pp_set_mark_tags]
pub fn Formatter::set_mark_tags(self : Formatter, b : Bool) -> Unit {
  self.mark_tags = b
}

///|
/// [Format.pp_set_print_tags]
pub fn Formatter::set_print_tags(self : Formatter, b : Bool) -> Unit {
  self.print_tags = b
}

///|
/// [Format.pp_get_formatter_out_functions]
pub fn Formatter::get_out_functions(self : Formatter) -> FormatterOutFunctions {
  self.out_functions
}

///|
/// [Format.pp_set_formatter_out_functions]
pub fn Formatter::set_out_functions(
  self : Formatter,
  f : FormatterOutFunctions,
) -> Unit {
  self.out_functions = f
}

///|
/// [Format.pp_set_formatter_stag_functions]
pub fn Formatter::set_stag_functions(
  self : Formatter,
  f : FormatterStagFunctions,
) -> Unit {
  self.stag_functions = f
}

///|
/// [Format.pp_print_flush ft ()]: the formatter has nothing pending (see
/// the header), only the output is flushed.
pub fn Formatter::flush(self : Formatter) -> Unit {
  (self.out_functions.out_flush)()
}

///|
/// [Pp.pp_with ft d; Format.pp_print_flush ft ()]
pub fn Formatter::print_flush(self : Formatter, d : @lib.Pp) -> Unit {
  let tags = self.stag_functions
  let out = self.out_functions
  let mark_open_tag : ((String) -> String)? = if self.mark_tags {
    Some(tags.mark_open_stag)
  } else {
    None
  }
  let mark_close_tag : ((String) -> String)? = if self.mark_tags {
    Some(tags.mark_close_stag)
  } else {
    None
  }
  let print_open_tag : ((String) -> String?)? = if self.print_tags {
    Some(tags.print_open_stag)
  } else {
    None
  }
  let print_close_tag : ((String) -> String?)? = if self.print_tags {
    Some(tags.print_close_stag)
  } else {
    None
  }
  d.print_with_formatter(
    margin=self.geometry.margin(),
    max_indent=self.geometry.max_indent(),
    max_boxes=self.max_boxes,
    ellipsis=self.ellipsis,
    mark_open_tag?,
    mark_close_tag?,
    print_open_tag?,
    print_close_tag?,
    out_string=s => (out.out_string)(s),
    out_newline=() => (out.out_newline)(),
  )
  (self.out_functions.out_flush)()
}

///|
/// [Format.std_formatter]
let tfmt_std_formatter : Formatter = Formatter::of_out_channel(stdout_channel)

///|
/// [Format.err_formatter]
let tfmt_err_formatter : Formatter = Formatter::of_out_channel(stderr_channel)

// ---------------------------------------------------------------------------
// Pp control

///|
/// [Topfmt.set_gp]: set the parameters of a formatter.
pub fn set_gp(ft : Formatter, gp : PpGlobalParams) -> Unit {
  ft.set_margin(gp.margin)
  ft.set_max_indent(gp.max_indent)
  ft.set_max_boxes(gp.max_depth)
  ft.set_ellipsis_text(gp.ellipsis)
}

///|
/// [Topfmt.set_dflt_gp]
pub fn set_dflt_gp(ft : Formatter) -> Unit {
  set_gp(ft, dflt_gp)
}

///|
/// [Topfmt.get_gp]
pub fn get_gp(ft : Formatter) -> PpGlobalParams {
  {
    margin: ft.get_margin(),
    max_indent: ft.get_max_indent(),
    max_depth: ft.get_max_boxes(),
    ellipsis: ft.get_ellipsis_text(),
  }
}

///|
/// [with_fp chan out_function flush_function]: the formatter of a channel.
fn tfmt_with_fp(chan : OutChannel) -> Formatter {
  Formatter::of_out_channel(chan)
}

///|
/// [Topfmt.with_output_to]: output on a channel.
pub fn with_output_to(ch : OutChannel) -> Formatter {
  let ft = tfmt_with_fp(ch)
  set_gp(ft, deep_gp)
  ft
}

///|
/// [Topfmt.std_ft]
pub let std_ft : Ref[Formatter] = {
  let r = Ref(tfmt_std_formatter)
  set_dflt_gp(r.val)
  r
}

///|
/// [Topfmt.err_ft]
pub let err_ft : Ref[Formatter] = {
  let r = Ref(tfmt_err_formatter)
  set_gp(r.val, deep_gp)
  r
}

///|
/// [default]: the initial maximal number of boxes of [std_ft].
let tfmt_default : Int32 = std_ft.val.get_max_boxes()

///|
/// [default_margin]
let tfmt_default_margin : Int32 = std_ft.val.get_margin()

///|
/// [Topfmt.get_depth_boxes]
pub fn get_depth_boxes() -> Int32? {
  Some(std_ft.val.get_max_boxes())
}

///|
/// [Topfmt.set_depth_boxes]
pub fn set_depth_boxes(v : Int32?) -> Unit {
  let v = match v {
    None => tfmt_default
    Some(v) => v
  }
  @interp.set_max_depth(Some(v))
  std_ft.val.set_max_boxes(v)
}

///|
/// [get_margin0]
fn tfmt_get_margin0() -> Int32 {
  std_ft.val.get_margin()
}

///|
fn init {
  @engine.set_get_printing_width(tfmt_get_margin0)
}

///|
/// [Topfmt.get_margin]
pub fn get_margin() -> Int32? {
  Some(tfmt_get_margin0())
}

///|
/// [Topfmt.set_margin]
pub fn set_margin(v : Int32?) -> Unit {
  let v = match v {
    None => tfmt_default_margin
    Some(v) => v
  }
  @lib.str_formatter_geometry.set_margin(v)
  std_ft.val.set_margin(v)
  err_ft.val.set_margin(v)
  // Heuristic, based on usage: the column on the right of max_indent
  // column is 20% of width, capped to 30 characters
  let a = 64 * v / 100
  let b = v - 30
  let m = if a > b { a } else { b }
  @lib.str_formatter_geometry.set_max_indent(m)
  std_ft.val.set_max_indent(m)
  err_ft.val.set_max_indent(m)
}

// ---------------------------------------------------------------------------
// Console display of feedback

///|
/// [Tag.error]
let tfmt_tag_error : String = "message.error"

///|
/// [Tag.warning]
let tfmt_tag_warning : String = "message.warning"

///|
/// [Tag.debug]
let tfmt_tag_debug : String = "message.debug"

///|
/// [msgnl_with fmt strm]
fn tfmt_msgnl_with(fmt : Formatter, strm : @lib.Pp) -> Unit {
  fmt.print_flush(strm + @lib.fnl())
}

///|
/// [Emacs.quote_warning_start]
let tfmt_quote_warning_start : String = "<warning>"

///|
/// [Emacs.quote_warning_end]
let tfmt_quote_warning_end : String = "</warning>"

///|
/// [Emacs.quote_info_start]
let tfmt_quote_info_start : String = "<infomsg>"

///|
/// [Emacs.quote_info_end]
let tfmt_quote_info_end : String = "</infomsg>"

///|
/// [Emacs.quote_emacs]
fn tfmt_quote_emacs(q_start : String, q_end : String, msg : @lib.Pp) -> @lib.Pp {
  @lib.hov(
    0,
    @lib.seq([
      @lib.str(q_start),
      @lib.brk(0, 0),
      msg,
      @lib.brk(0, 0),
      @lib.str(q_end),
    ]),
  )
}

///|
/// [Emacs.quote_warning]
fn tfmt_quote_warning(msg : @lib.Pp) -> @lib.Pp {
  tfmt_quote_emacs(tfmt_quote_warning_start, tfmt_quote_warning_end, msg)
}

///|
/// [Emacs.quote_info]
fn tfmt_quote_info(msg : @lib.Pp) -> @lib.Pp {
  tfmt_quote_emacs(tfmt_quote_info_start, tfmt_quote_info_end, msg)
}

///|
/// [dbg_hdr]
fn tfmt_dbg_hdr() -> @lib.Pp {
  @lib.tag(tfmt_tag_debug, @lib.str("Debug:")) + @lib.spc()
}

///|
/// [info_hdr]
fn tfmt_info_hdr() -> @lib.Pp {
  @lib.mt()
}

///|
/// [warn_hdr]
fn tfmt_warn_hdr() -> @lib.Pp {
  @lib.tag(tfmt_tag_warning, @lib.str("Warning:")) + @lib.spc()
}

///|
/// [err_hdr]
fn tfmt_err_hdr() -> @lib.Pp {
  @lib.tag(tfmt_tag_error, @lib.str("Error:")) + @lib.spc()
}

///|
/// [make_body quoter info ?pre_hdr ?qf s]
fn tfmt_make_body(
  quoter : (@lib.Pp) -> @lib.Pp,
  info : @lib.Pp,
  pre_hdr? : @lib.Pp,
  qf~ : Array[@lib.Quickfix] = [],
  s : @lib.Pp,
) -> @lib.Pp {
  let main = @lib.hov(0, info + s)
  let main = if qf.length() > 0 && @lib.test_mode.val {
    @lib.v(0, main + @lib.cut() + @lib.Quickfix::print(qf))
  } else {
    main
  }
  let quoted = quoter(main)
  @lib.pr_opt_no_spc(x => x + @lib.fnl(), pre_hdr) + quoted
}

///|
/// The empty quoter [noq].
fn tfmt_noq(x : @lib.Pp) -> @lib.Pp {
  x
}

///|
/// [gen_logger dbg warn ?qf ?pre_hdr level msg]: the generic logger.
fn tfmt_gen_logger(
  dbg : (@lib.Pp) -> @lib.Pp,
  warn : (@lib.Pp) -> @lib.Pp,
  qf? : Array[@lib.Quickfix],
  pre_hdr? : @lib.Pp,
  level : @lib.FeedbackLevel,
  msg : @lib.Pp,
) -> Unit {
  match level {
    Debug =>
      tfmt_msgnl_with(
        std_ft.val,
        tfmt_make_body(dbg, tfmt_dbg_hdr(), pre_hdr?, qf?, msg),
      )
    Info =>
      tfmt_msgnl_with(
        std_ft.val,
        tfmt_make_body(dbg, tfmt_info_hdr(), pre_hdr?, qf?, msg),
      )
    Notice =>
      tfmt_msgnl_with(
        std_ft.val,
        tfmt_make_body(tfmt_noq, tfmt_info_hdr(), pre_hdr?, qf?, msg),
      )
    Warning =>
      tfmt_msgnl_with(
        err_ft.val,
        tfmt_make_body(warn, tfmt_warn_hdr(), pre_hdr?, qf?, msg),
      )
    Error =>
      tfmt_msgnl_with(
        err_ft.val,
        tfmt_make_body(tfmt_noq, tfmt_err_hdr(), pre_hdr?, qf?, msg),
      )
  }
}

///|
/// [std_logger_cleanup]: a generic callback for backends wanting to do
/// cleanup after the print.
let tfmt_std_logger_cleanup : Ref[() -> Unit] = Ref(() => ())

///|
/// [Topfmt.std_logger]: console display of feedback.
pub fn std_logger(
  qf? : Array[@lib.Quickfix],
  pre_hdr? : @lib.Pp,
  level : @lib.FeedbackLevel,
  msg : @lib.Pp,
) -> Unit {
  tfmt_gen_logger(x => x, x => x, qf?, pre_hdr?, level, msg)
  (tfmt_std_logger_cleanup.val)()
}

// ---------------------------------------------------------------------------
// Color logging

///|
/// [default_tag_map ()]: tag map for terminal style.
fn tfmt_default_tag_map() -> Array[(String, TerminalStyle)] {
  [
    // Local to console toplevel
    ("message.error", Terminal::make(bold=true, fg_color=WHITE, bg_color=RED)),
    (
      "message.warning",
      Terminal::make(bold=true, fg_color=WHITE, bg_color=YELLOW),
    ),
    (
      "message.debug",
      Terminal::make(bold=true, fg_color=WHITE, bg_color=MAGENTA),
    ),
    ("message.prompt", Terminal::make(fg_color=GREEN)),
    // Coming from the printer
    ("constr.evar", Terminal::make(fg_color=LIGHT_BLUE)),
    ("constr.keyword", Terminal::make(bold=true)),
    ("constr.type", Terminal::make(bold=true, fg_color=YELLOW)),
    ("constr.notation", Terminal::make(fg_color=WHITE)),
    // ["constr"; "variable"] is not assigned
    ("constr.reference", Terminal::make(fg_color=LIGHT_GREEN)),
    ("constr.path", Terminal::make(fg_color=LIGHT_MAGENTA)),
    ("module.definition", Terminal::make(bold=true, fg_color=LIGHT_RED)),
    ("module.keyword", Terminal::make(bold=true)),
    ("tactic.keyword", Terminal::make(bold=true)),
    ("tactic.primitive", Terminal::make(fg_color=LIGHT_GREEN)),
    ("tactic.string", Terminal::make(fg_color=LIGHT_RED)),
    ("diff.added", Terminal::make(bg_color=RGB(0, 141, 0), underline=true)),
    ("diff.removed", Terminal::make(bg_color=RGB(170, 0, 0), underline=true)),
    ("diff.added.bg", Terminal::make(bg_color=RGB(0, 91, 0))),
    ("diff.removed.bg", Terminal::make(bg_color=RGB(91, 0, 0))),
  ]
}

///|
/// [tag_map] (a [CString.Map]: [tfmt_tag_map_bindings] gives its bindings
/// in OCaml's order).
let tfmt_tag_map : Ref[Map[String, TerminalStyle]] = Ref(Map([]))

///|
/// [CString.Map.bindings !tag_map]
fn tfmt_tag_map_bindings() -> Array[(String, TerminalStyle)] {
  let l = []
  for k, v in tfmt_tag_map.val {
    l.push((k, v))
  }
  l.sort_by((a, b) => @clib.CString::compare(a.0, b.0))
  l
}

///|
/// [init_tag_map styles]
fn tfmt_init_tag_map(styles : Array[(String, TerminalStyle)]) -> Unit {
  for s in styles {
    tfmt_tag_map.val[s.0] = s.1
  }
}

///|
/// [Topfmt.default_styles]
pub fn default_styles() -> Unit {
  tfmt_init_tag_map(tfmt_default_tag_map())
}

///|
/// [Topfmt.set_emacs_print_strings]
pub fn set_emacs_print_strings() -> Unit {
  let diff = "diff."
  for b in tfmt_tag_map_bindings() {
    let (name, attrs) = b
    if @clib.CString::is_sub(diff, name, 0) {
      tfmt_tag_map.val[name] = {
        ..attrs,
        prefix: Some("<" + name + ">"),
        suffix: Some("</" + name + ">"),
      }
    }
  }
}

///|
/// [Topfmt.parse_color_config]
pub fn parse_color_config(s : String) -> Unit {
  let styles = Terminal::parse(s)
  tfmt_init_tag_map(styles.to_array())
}

///|
/// [Topfmt.dump_tags]
pub fn dump_tags() -> @list.List[(String, TerminalStyle)] {
  @list.List(tfmt_tag_map_bindings())
}

///|
/// [empty]
let tfmt_empty : TerminalStyle = Terminal::make()

///|
/// [default_style]
let tfmt_default_style : TerminalStyle = terminal_reset_style

///|
/// [get_style tag]
fn tfmt_get_style(tag : String) -> TerminalStyle {
  match tfmt_tag_map.val.get(tag) {
    Some(st) => st
    None => tfmt_empty
  }
}

///|
/// The style of a list of tags, merged on top of the default style.
fn tfmt_merged_style(tags : @list.List[String]) -> TerminalStyle {
  tags.fold(init=tfmt_default_style, (a, b) => {
    Terminal::merge(a, tfmt_get_style(b))
  })
}

///|
/// [get_open_seq tags]
fn tfmt_get_open_seq(tags : @list.List[String]) -> String {
  let style = tfmt_merged_style(tags)
  Terminal::eval(Terminal::diff(tfmt_default_style, style))
}

///|
/// [get_close_seq tags]
fn tfmt_get_close_seq(tags : @list.List[String]) -> String {
  let style = tfmt_merged_style(tags)
  Terminal::eval(Terminal::diff(style, tfmt_default_style))
}

///|
/// [diff_tag_stack]: global, just like [std_ft].
let tfmt_diff_tag_stack : Ref[@list.List[String]] = Ref(@list.List([]))

///|
/// [make_style_stack ()]: the [open_tag], [close_tag] and [clear]
/// functions of a style stack (not thread-safe).
fn tfmt_make_style_stack() -> (
  (String) -> String,
  (String) -> String,
  () -> Unit,
) {
  // Default tag is to reset everything
  let style_stack : Ref[@list.List[TerminalStyle]] = Ref(@list.List([]))
  let peek = () => {
    match style_stack.val {
      Empty => tfmt_default_style // Anomalous case, but for robustness
      More(st, ..) => st
    }
  }
  let open_tag = (tag : String) => {
    let (tpfx, ttag) = @lib.split_tag(tag)
    if tpfx == @lib.end_pfx {
      ""
    } else {
      let style = tfmt_get_style(ttag)
      // Merge the current settings and the style being pushed. This allows
      // restoring the previous settings correctly in a pop when both set
      // the same attribute. Example: current settings have red FG, the
      // pushed style has green FG. When popping the style, we should set
      // red FG, not default FG.
      let style = Terminal::merge(peek(), style)
      let diff = Terminal::diff(peek(), style)
      style_stack.val = style_stack.val.prepend(style)
      if tpfx == @lib.start_pfx {
        tfmt_diff_tag_stack.val = tfmt_diff_tag_stack.val.prepend(ttag)
      }
      Terminal::eval(diff)
    }
  }
  let close_tag = (tag : String) => {
    let (tpfx, _) = @lib.split_tag(tag)
    if tpfx == @lib.start_pfx {
      ""
    } else {
      if tpfx == @lib.end_pfx {
        tfmt_diff_tag_stack.val = match tfmt_diff_tag_stack.val {
          More(_, tail=tl) => tl
          Empty => @list.List([])
        }
      }
      match style_stack.val {
        Empty =>
          // Something went wrong, we fallback
          Terminal::eval(tfmt_default_style)
        More(cur, tail=rem) => {
          style_stack.val = rem
          if cur == peek() {
            ""
          } else if rem.is_empty() {
            terminal_reset
          } else {
            Terminal::eval(Terminal::diff(cur, peek()))
          }
        }
      }
    }
  }
  let clear = () => style_stack.val = @list.List([])
  (open_tag, close_tag, clear)
}

///|
/// [make_printing_functions ()]: the [print_prefix] and [print_suffix]
/// functions, returning the text printed with width 0.
fn tfmt_make_printing_functions() -> ((String) -> String?, (String) -> String?) {
  let print_prefix = (tag : String) => {
    let (tpfx, ttag) = @lib.split_tag(tag)
    if tpfx != @lib.end_pfx {
      let style = tfmt_get_style(ttag)
      style.prefix
    } else {
      None
    }
  }
  let print_suffix = (tag : String) => {
    let (tpfx, ttag) = @lib.split_tag(tag)
    if tpfx != @lib.start_pfx {
      let style = tfmt_get_style(ttag)
      style.suffix
    } else {
      None
    }
  }
  (print_prefix, print_suffix)
}

///|
/// [String.trim s = ""]: [s] only contains the blanks of [String.trim]
/// (space, form feed, newline, carriage return, tab).
fn tfmt_is_blank(s : String) -> Bool {
  for c in s {
    match c {
      ' ' | '\u{0C}' | '\n' | '\r' | '\t' => ()
      _ => return false
    }
  }
  true
}

///|
/// [init_output_fns ()]: around each newline of [std_ft], close the
/// highlighting of the diff tags being printed and reopen it before the
/// next non-blank text.
fn tfmt_init_output_fns() -> Unit {
  let reopen_highlight = Ref("")
  let fns = std_ft.val.get_out_functions()
  let newline = () => {
    if !tfmt_diff_tag_stack.val.is_empty() {
      let close = tfmt_get_close_seq(tfmt_diff_tag_stack.val)
      (fns.out_string)(close)
      reopen_highlight.val = tfmt_get_open_seq(tfmt_diff_tag_stack.val.rev())
    }
    (fns.out_string)("\n")
  }
  let string = (s : String) => {
    if reopen_highlight.val != "" && !tfmt_is_blank(s) {
      (fns.out_string)(reopen_highlight.val)
      reopen_highlight.val = ""
    }
    (fns.out_string)(s)
  }
  let new_fns = { ..fns, out_string: string, out_newline: newline, }
  std_ft.val.set_out_functions(new_fns)
}

///|
/// [Topfmt.init_terminal_output ~color]: initialization of the
/// interpretation of tags.
pub fn init_terminal_output(color~ : Bool) -> Unit {
  let (open_tag, close_tag, clear_tag) = tfmt_make_style_stack()
  let (print_prefix, print_suffix) = tfmt_make_printing_functions()
  let tag_handler = (_ft : Formatter) => {
    mark_open_stag: open_tag,
    mark_close_stag: close_tag,
    print_open_stag: print_prefix,
    print_close_stag: print_suffix,
  }
  if color {
    // Use 0-length markers
    tfmt_std_logger_cleanup.val = clear_tag
    tfmt_init_output_fns()
    std_ft.val.set_mark_tags(true)
    err_ft.val.set_mark_tags(true)
  } else {
    // Use textual markers
    std_ft.val.set_print_tags(true)
    err_ft.val.set_print_tags(true)
  }
  std_ft.val.set_stag_functions(tag_handler(std_ft.val))
  err_ft.val.set_stag_functions(tag_handler(err_ft.val))
}

///|
/// [Topfmt.emacs_logger]. Rules for emacs: Debug/info: [emacs_quote_info];
/// Warning/Error: [emacs_quote_err]; Notice: unquoted.
pub fn emacs_logger(
  qf? : Array[@lib.Quickfix],
  pre_hdr? : @lib.Pp,
  level : @lib.FeedbackLevel,
  msg : @lib.Pp,
) -> Unit {
  tfmt_gen_logger(
    tfmt_quote_info,
    tfmt_quote_warning,
    qf?,
    pre_hdr?,
    level,
    msg,
  )
}

// ---------------------------------------------------------------------------
// Error printing (specific to the toplevel)

///|
/// [Topfmt.execution_phase]
#derive(Eq, Debug)
pub(all) enum ExecutionPhase {
  ParsingCommandLine
  Initialization
  LoadingPrelude
  LoadingRcFile
  InteractiveLoop
  CompilationPhase
}

///|
/// [default_phase]
let tfmt_default_phase : Ref[ExecutionPhase] = Ref(InteractiveLoop)

///|
/// [Topfmt.in_phase ~phase f x]
pub fn[A, B] in_phase(
  phase~ : ExecutionPhase,
  f : (A) -> B raise?,
  x : A,
) -> B raise? {
  let op = tfmt_default_phase.val
  tfmt_default_phase.val = phase
  defer {
    tfmt_default_phase.val = op
  }
  f(x)
}

///|
/// [pr_loc loc]
fn tfmt_pr_loc(loc : @lib.Loc) -> @lib.Pp {
  loc.pr() + @lib.str(":")
}

///|
/// [Topfmt.pr_phase ?loc ()]
pub fn pr_phase(loc? : @lib.Loc) -> @lib.Pp? {
  match (tfmt_default_phase.val, loc) {
    (LoadingRcFile, loc) =>
      // For when all errors go through feedback:
      // str "While loading rcfile:" ++
      // Option.cata (fun loc -> fnl () ++ pr_loc loc) (mt ()) loc
      loc.map(tfmt_pr_loc)
    (LoadingPrelude, loc) =>
      Some(
        @lib.str("While loading initial state:") +
        (match loc {
          Some(loc) => @lib.fnl() + tfmt_pr_loc(loc)
          None => @lib.mt()
        }),
      )
    (_, Some(loc)) => Some(tfmt_pr_loc(loc))
    (ParsingCommandLine, _) | (Initialization, _) | (CompilationPhase, _) =>
      None
    (InteractiveLoop, _) =>
      // Note: interactive messages such as "foo is defined" are not located
      None
  }
}

///|
/// [Topfmt.print_err_exn]
pub fn print_err_exn(any : Error) -> Unit {
  let loc = @lib.Loc::get_loc(any)
  let pre_hdr = pr_phase(loc?)
  let msg = @lib.CErrors::print(any) + @lib.fnl()
  std_logger(pre_hdr?, Error, msg)
}

// ---------------------------------------------------------------------------
// Output files (parts of lib/system.ml)

///|
/// The primitives used to write files: [Unix.mkdir dir 0o755] and
/// [open_out_gen ([Open_wronly; Open_creat; Open_text] @ (if truncate then
/// [Open_trunc] else [])) 0o666 path] (see the header).
pub(all) struct OutputFileSystem {
  mkdir : (String) -> Unit raise
  open_out : (String, Bool) -> OutChannel raise
}

///|
fn[T] tfmt_no_output_fs(what : String) -> T {
  abort(
    "Topfmt: no file system installed (" +
    what +
    "); use @vernac.set_output_file_system",
  )
}

///|
let tfmt_output_fs : Ref[OutputFileSystem] = Ref({
  mkdir: _ => tfmt_no_output_fs("Unix.mkdir"),
  open_out: (_, _) => tfmt_no_output_fs("open_out"),
})

///|
/// Install the primitives used to write files.
pub fn set_output_file_system(fs : OutputFileSystem) -> Unit {
  tfmt_output_fs.val = fs
}

///|
/// [open_out_gen] with the flags of [with_output_to_file] ([truncate]) or
/// [open_out] ([truncate = true]).
fn system_open_out(path : String, truncate~ : Bool) -> OutChannel raise {
  (tfmt_output_fs.val.open_out)(path, truncate)
}

///|
/// [System.mkdir]
fn system_mkdir(dir : String) -> Unit raise {
  if !sys_exists_dir(dir) {
    system_mkdir(sys_dirname(dir))
    (tfmt_output_fs.val.mkdir)(dir)
  }
}

///|
/// [System.warn_using_current_directory]
let system_warn_using_current_directory : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="default-output-directory",
  category=@lib.CoreCategories::filesystem(),
  s => {
    @lib.strbrk("Output directory is unset, using \"") +
    @lib.str(s) +
    @lib.str("\".") +
    @lib.spc() +
    @lib.strbrk(
      "Use command line option \"-output-directory to set a default directory.",
    )
  },
)

///|
/// [System.output_directory]
pub let system_output_directory : Ref[String?] = Ref(None)

///|
/// [System.get_output_path]
fn system_get_output_path(filename : String) -> String raise {
  if !sys_is_relative(filename) {
    filename
  } else {
    match system_output_directory.val {
      None => {
        let pwd = (get_file_system().getcwd)()
        system_warn_using_current_directory.warn(pwd)
        sys_filename_concat(pwd, filename)
      }
      Some(dir) => sys_filename_concat(dir, filename)
    }
  }
}

///|
/// [Topfmt.with_output_to_file ~truncate file f x]: executes [f x] with
/// logging redirected to the file [file.out] (starting empty if
/// [truncate], otherwise appending if it already exists).
pub fn[A, B] with_output_to_file(
  truncate~ : Bool,
  fname : String,
  func : (A) -> B raise?,
  input : A,
) -> B raise {
  // acquire
  let fname = [fname, "out"].join(".")
  let fullfname = system_get_output_path(fname)
  system_mkdir(sys_dirname(fullfname))
  let channel = system_open_out(fullfname, truncate~)
  let old_fmt = (std_ft.val, err_ft.val)
  let new_ft = Formatter::of_out_channel(channel)
  set_gp(new_ft, get_gp(std_ft.val))
  let release = () => {
    std_ft.val = old_fmt.0
    err_ft.val = old_fmt.1
    new_ft.flush()
    (channel.close)()
  }
  // scope
  std_ft.val = new_ft
  err_ft.val = new_ft
  defer release()
  func(input)
}

// ---------------------------------------------------------------------------
// Command headers (for coqtop -time)

///|
/// [Topfmt.pr_cmd_header com]: the position in the file and a glimpse of
/// the executed command.
pub fn pr_cmd_header(com : VernacControl) -> @lib.Pp {
  let shorten = (s : String) => {
    if @clib.Unicode::utf8_length(s) > 33 {
      @clib.Unicode::utf8_sub(s, 0, 30) + "..."
    } else {
      s
    }
  }
  let noblank = (s : String) => {
    let b = StringBuilder()
    for c in s {
      match c {
        ' ' | '\n' | '\t' | '\r' => b.write_char('~')
        x => b.write_char(x)
      }
    }
    b.to_string()
  }
  let (start, stop) = match com.loc {
    Some(loc) => loc.unloc()
    None => (0, 0)
  }
  let safe_pr_vernac = (x : VernacControl) => {
    pr_vernac(x) catch {
      e => @lib.str(e.to_string())
    }
  }
  let cmd = noblank(shorten(@lib.string_of_ppcmds(safe_pr_vernac(com))))
  @lib.str("Chars ") +
  @lib.int(start) +
  @lib.str(" - ") +
  @lib.int(stop) +
  @lib.str(" [") +
  @lib.str(cmd) +
  @lib.str("] ")
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(system_warn_using_current_directory)
}
