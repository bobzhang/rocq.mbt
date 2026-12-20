// A faithful re-implementation of the layout algorithm of OCaml's Format
// module (stdlib/format.ml), restricted to what [Pp] needs: boxes (hbox,
// vbox, hvbox, hovbox, box), break hints, forced newlines, strings with an
// explicit width and (zero-width) tag markers.
//
// The algorithm is Oppen's: tokens are queued together with their size,
// which is unknown for boxes and breaks until the matching end or the next
// break is reached (the scan stack keeps the pending ones). Tokens are
// printed as soon as their size is known or when they cannot fit anyway.
//
// The maximal number of open boxes ([pp_max_boxes], with its ellipsis
// text), the printing of tags ([pp_print_tags], with print functions
// returning a zero-width text) and the output functions ([out_string],
// [out_newline]) are those of OCaml's Format; by default there is no box
// limit, tags are not printed and the output goes to a buffer.

///|
/// Value used for sizes when the size of a token cannot fit the line anyway.
const PP_INFINITY : Int32 = 1000000010

///|
priv enum FBox {
  Hbox
  Vbox
  Hvbox
  Hovbox
  Box
  Fits
}

///|
priv enum Token {
  Text(String)
  Break(Int32, Int32) // width (spaces when not breaking), offset
  Begin(Int32, FBox) // indentation, box type
  End
  Newline
  OpenTag(String)
  CloseTag
}

///|
priv struct QElem {
  mut size : Int32 // negative means unknown
  token : Token
  length : Int32
}

///|
priv struct ScanElem {
  left_total : Int32
  elem : QElem
}

///|
priv struct FmtElem {
  box_type : FBox
  width : Int32
}

///|
priv struct FormatState {
  margin : Int32
  max_indent : Int32
  mut space_left : Int32
  mut current_indent : Int32
  mut is_new_line : Bool
  mut left_total : Int32
  mut right_total : Int32
  mut curr_depth : Int32
  queue : Array[QElem]
  mut qhead : Int32
  scan_stack : Array[ScanElem]
  format_stack : Array[FmtElem]
  mark_stack : Array[String]
  buf : StringBuilder
  mark_open : ((String) -> String)?
  mark_close : ((String) -> String)?
  max_boxes : Int32
  ellipsis : String
  print_open : ((String) -> String?)?
  print_close : ((String) -> String?)?
  tag_stack : Array[String]
  out_string : ((String) -> Unit)?
  out_newline : (() -> Unit)?
}

///|
/// Compute the maximal indentation for a margin as [Format.pp_set_margin]
/// does from the default state (margin 78, max indent 68, min space left 10).
fn default_max_indent(margin : Int32) -> Int32 {
  let max_indent = 68
  let min_space_left = 10
  let m = if max_indent <= margin {
    max_indent
  } else {
    let a = margin - min_space_left
    let b = margin / 2
    let c = if a > b { a } else { b }
    if c > 1 {
      c
    } else {
      1
    }
  }
  // pp_set_max_indent: only effective when > 1, and keeps it < margin
  if m > 1 && margin - m >= 1 {
    m
  } else if m > 1 {
    margin - 1
  } else {
    max_indent
  }
}

///|
fn FormatState::FormatState(
  margin~ : Int32,
  max_indent? : Int32,
  open_tag? : (String) -> String,
  close_tag? : (String) -> String,
  max_boxes? : Int32,
  ellipsis? : String,
  print_open_tag? : (String) -> String?,
  print_close_tag? : (String) -> String?,
  out_string? : (String) -> Unit,
  out_newline? : () -> Unit,
) -> FormatState {
  let margin = if margin < 1 { 1 } else { margin }
  let max_indent = match max_indent {
    Some(m) => m
    None => default_max_indent(margin)
  }
  let sys_tok = { size: -1, token: Begin(0, Hovbox), length: 0, }
  let st = {
    margin,
    max_indent,
    space_left: margin,
    current_indent: 0,
    is_new_line: true,
    left_total: 1,
    right_total: 1,
    curr_depth: 1,
    queue: [sys_tok],
    qhead: 0,
    scan_stack: [],
    format_stack: [],
    mark_stack: [],
    buf: StringBuilder(),
    mark_open: open_tag,
    mark_close: close_tag,
    max_boxes: max_boxes.unwrap_or(0x7fffffff),
    ellipsis: ellipsis.unwrap_or("."),
    print_open: print_open_tag,
    print_close: print_close_tag,
    tag_stack: [],
    out_string,
    out_newline,
  }
  st.initialize_scan_stack()
  st.scan_stack.push({ left_total: 1, elem: sys_tok, })
  st
}

///|
fn FormatState::contents(self : FormatState) -> String {
  self.buf.to_string()
}

///|
fn FormatState::output_string(self : FormatState, s : String) -> Unit {
  match self.out_string {
    Some(f) => f(s)
    None => self.buf.write_string(s)
  }
}

///|
fn FormatState::output_newline(self : FormatState) -> Unit {
  match self.out_newline {
    Some(f) => f()
    None => self.buf.write_char('\n')
  }
}

///|
fn FormatState::display_blanks(self : FormatState, n : Int32) -> Unit {
  if self.out_string is Some(f) {
    if n > 0 {
      f(" ".repeat(n))
    }
  } else {
    for _ in 0..<n {
      self.buf.write_char(' ')
    }
  }
}

///|
fn FormatState::enqueue(self : FormatState, e : QElem) -> Unit {
  self.right_total = self.right_total + e.length
  self.queue.push(e)
}

///|
fn FormatState::format_pp_text(
  self : FormatState,
  size : Int32,
  text : String,
) -> Unit {
  self.space_left = self.space_left - size
  self.output_string(text)
  self.is_new_line = false
}

///|
fn FormatState::break_new_line(
  self : FormatState,
  offset : Int32,
  width : Int32,
) -> Unit {
  self.output_newline()
  self.is_new_line = true
  let indent = self.margin - width + offset
  // Don't indent more than max_indent.
  let real_indent = if self.max_indent < indent {
    self.max_indent
  } else {
    indent
  }
  self.current_indent = real_indent
  self.space_left = self.margin - real_indent
  self.display_blanks(real_indent)
}

///|
fn FormatState::break_line(self : FormatState, width : Int32) -> Unit {
  self.break_new_line(0, width)
}

///|
fn FormatState::break_same_line(self : FormatState, width : Int32) -> Unit {
  self.space_left = self.space_left - width
  self.display_blanks(width)
}

///|
fn FormatState::force_break_line(self : FormatState) -> Unit {
  match self.format_stack.last() {
    None => self.output_newline()
    Some({ box_type, width, }) =>
      if width > self.space_left {
        match box_type {
          Fits | Hbox => ()
          Vbox | Hvbox | Hovbox | Box => self.break_line(width)
        }
      }
  }
}

///|
fn FormatState::format_pp_token(
  self : FormatState,
  size : Int32,
  tok : Token,
) -> Unit {
  match tok {
    Text(s) => self.format_pp_text(size, s)
    Begin(off, ty) => {
      let insertion_point = self.margin - self.space_left
      if insertion_point > self.max_indent {
        // can not open a box right there.
        self.force_break_line()
      }
      let width = self.space_left - off
      let box_type = match ty {
        Vbox => Vbox
        _ => if size > self.space_left { ty } else { Fits }
      }
      self.format_stack.push({ box_type, width, })
    }
    End => ignore(self.format_stack.pop())
    Newline =>
      match self.format_stack.last() {
        None => self.output_newline()
        Some({ width, .. }) => self.break_line(width)
      }
    Break(fits_width, off) =>
      match self.format_stack.last() {
        None => ()
        Some({ box_type, width, }) =>
          match box_type {
            Hovbox =>
              if size > self.space_left {
                self.break_new_line(off, width)
              } else {
                self.break_same_line(fits_width)
              }
            Box =>
              // Has the line just been broken here?
              if self.is_new_line {
                self.break_same_line(fits_width)
              } else if size > self.space_left {
                self.break_new_line(off, width)
              } else if self.current_indent > self.margin - width + off {
                // breaking the line here leads to a new indentation
                self.break_new_line(off, width)
              } else {
                self.break_same_line(fits_width)
              }
            Hvbox | Vbox => self.break_new_line(off, width)
            Fits | Hbox => self.break_same_line(fits_width)
          }
      }
    OpenTag(t) => {
      if self.mark_open is Some(f) {
        self.output_string(f(t))
      }
      self.mark_stack.push(t)
    }
    CloseTag =>
      match self.mark_stack.pop() {
        Some(t) => if self.mark_close is Some(f) { self.output_string(f(t)) }
        None => ()
      }
  }
}

///|
fn FormatState::advance_left(self : FormatState) -> Unit {
  while self.qhead < self.queue.length() {
    let e = self.queue[self.qhead]
    let pending_count = self.right_total - self.left_total
    if e.size >= 0 || pending_count >= self.space_left {
      self.qhead = self.qhead + 1
      let size = if e.size >= 0 { e.size } else { PP_INFINITY }
      self.format_pp_token(size, e.token)
      self.left_total = e.length + self.left_total
    } else {
      break
    }
  }
  // reclaim memory of the consumed prefix of the queue
  if self.qhead == self.queue.length() {
    self.queue.clear()
    self.qhead = 0
  }
}

///|
fn FormatState::enqueue_advance(self : FormatState, e : QElem) -> Unit {
  self.enqueue(e)
  self.advance_left()
}

///|
fn FormatState::initialize_scan_stack(self : FormatState) -> Unit {
  self.scan_stack.clear()
  let elem = { size: -1, token: Text(""), length: 0, }
  self.scan_stack.push({ left_total: -1, elem, })
}

///|
/// Set the size of the element on top of the scan stack: [ty] is true for
/// breaks and false for boxes.
fn FormatState::set_size(self : FormatState, ty : Bool) -> Unit {
  match self.scan_stack.last() {
    None => ()
    Some({ left_total, elem, }) => {
      let size = elem.size
      // test if the scan stack contains any data that is not obsolete.
      if left_total < self.left_total {
        self.initialize_scan_stack()
      } else {
        match elem.token {
          Break(_, _) =>
            if ty {
              elem.size = self.right_total + size
              ignore(self.scan_stack.pop())
            }
          Begin(_, _) =>
            if !ty {
              elem.size = self.right_total + size
              ignore(self.scan_stack.pop())
            }
          _ => ()
        }
      }
    }
  }
}

///|
fn FormatState::scan_push(self : FormatState, b : Bool, e : QElem) -> Unit {
  self.enqueue(e)
  if b {
    self.set_size(true)
  }
  self.scan_stack.push({ left_total: self.right_total, elem: e, })
}

///|
fn FormatState::open_box(self : FormatState, indent : Int32, ty : FBox) -> Unit {
  self.curr_depth = self.curr_depth + 1
  if self.curr_depth < self.max_boxes {
    let e = { size: -self.right_total, token: Begin(indent, ty), length: 0, }
    self.scan_push(false, e)
  } else if self.curr_depth == self.max_boxes {
    let len = utf8_length(self.ellipsis)
    self.enqueue_advance({ size: len, token: Text(self.ellipsis), length: len, })
  }
}

///|
fn FormatState::close_box(self : FormatState) -> Unit {
  if self.curr_depth > 1 {
    if self.curr_depth < self.max_boxes {
      self.enqueue({ size: 0, token: End, length: 0, })
      self.set_size(true)
      self.set_size(false)
    }
    self.curr_depth = self.curr_depth - 1
  }
}

///|
fn FormatState::print_as(self : FormatState, size : Int32, s : String) -> Unit {
  if self.curr_depth < self.max_boxes {
    self.enqueue_advance({ size, token: Text(s), length: size, })
  }
}

///|
fn FormatState::force_newline(self : FormatState) -> Unit {
  if self.curr_depth < self.max_boxes {
    self.enqueue_advance({ size: 0, token: Newline, length: 0, })
  }
}

///|
fn FormatState::print_break(
  self : FormatState,
  width : Int32,
  offset : Int32,
) -> Unit {
  if self.curr_depth < self.max_boxes {
    let e = {
      size: -self.right_total,
      token: Break(width, offset),
      length: width,
    }
    self.scan_push(true, e)
  }
}

///|
fn FormatState::open_tag(self : FormatState, t : String) -> Unit {
  if self.print_open is Some(_) || self.print_close is Some(_) {
    self.tag_stack.push(t)
    if self.print_open is Some(f) && f(t) is Some(s) {
      self.print_as(0, s)
    }
  }
  if self.mark_open is Some(_) || self.mark_close is Some(_) {
    self.enqueue({ size: 0, token: OpenTag(t), length: 0, })
  }
}

///|
fn FormatState::close_tag(self : FormatState) -> Unit {
  if self.mark_open is Some(_) || self.mark_close is Some(_) {
    self.enqueue({ size: 0, token: CloseTag, length: 0, })
  }
  if self.print_open is Some(_) || self.print_close is Some(_) {
    match self.tag_stack.pop() {
      None => ()
      Some(t) =>
        if self.print_close is Some(f) && f(t) is Some(s) {
          self.print_as(0, s)
        }
    }
  }
}

///|
/// Close all open boxes and print everything pending.
fn FormatState::flush(self : FormatState) -> Unit {
  for _ in 0..<self.tag_stack.length() {
    self.close_tag()
  }
  while self.curr_depth > 1 {
    self.close_box()
  }
  self.right_total = PP_INFINITY
  self.advance_left()
}

///|
/// The geometry of an OCaml [Format.formatter]: its margin, minimal space
/// left and maximal indentation, with the semantics of [Format.pp_set_margin]
/// / [pp_set_max_indent] / [pp_set_min_space_left] (initially margin 78,
/// minimal space left 10, maximal indentation 68).
pub struct FormatGeometry {
  mut margin : Int32
  mut min_space_left : Int32
  mut max_indent : Int32
}

///|
/// The geometry of a fresh formatter ([Format.pp_make_formatter]).
pub fn FormatGeometry::FormatGeometry() -> FormatGeometry {
  { margin: 78, min_space_left: 10, max_indent: 68, }
}

///|
/// [pp_limit]
fn format_pp_limit(n : Int32) -> Int32 {
  if n < PP_INFINITY {
    n
  } else {
    PP_INFINITY - 1
  }
}

///|
/// [Format.pp_set_min_space_left]
pub fn FormatGeometry::set_min_space_left(
  self : FormatGeometry,
  n : Int32,
) -> Unit {
  if n >= 1 {
    let n = format_pp_limit(n)
    self.min_space_left = n
    self.max_indent = self.margin - self.min_space_left
  }
}

///|
/// [Format.pp_set_max_indent]
pub fn FormatGeometry::set_max_indent(self : FormatGeometry, n : Int32) -> Unit {
  if n > 1 {
    self.set_min_space_left(self.margin - n)
  }
}

///|
/// [Format.pp_set_margin]
pub fn FormatGeometry::set_margin(self : FormatGeometry, n : Int32) -> Unit {
  if n >= 1 {
    let n = format_pp_limit(n)
    self.margin = n
    let new_max_indent = if self.max_indent <= self.margin {
      self.max_indent
    } else {
      let a = self.margin - self.min_space_left
      let b = self.margin / 2
      let m = if a > b { a } else { b }
      if m > 1 {
        m
      } else {
        1
      }
    }
    self.set_max_indent(new_max_indent)
  }
}

///|
/// [Format.pp_get_margin]
pub fn FormatGeometry::margin(self : FormatGeometry) -> Int32 {
  self.margin
}

///|
/// [Format.pp_get_max_indent]
pub fn FormatGeometry::max_indent(self : FormatGeometry) -> Int32 {
  self.max_indent
}

///|
/// The geometry of [Format.str_formatter], used by [string_of_ppcmds]
/// (changed by [Topfmt.set_margin]).
pub let str_formatter_geometry : FormatGeometry = FormatGeometry()
