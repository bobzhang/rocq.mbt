// Port of clib/terminal.ml (+ terminal.mli): ANSI terminal styles, used by
// Topfmt (topfmt.mbt) for colored output. Ported here as its only users
// are the toplevel printing functions.
//
// Namespace [Terminal::]; [Terminal.color] is [TerminalColor] and
// [Terminal.style] is [TerminalStyle].
//
// Deviations:
// - [has_style t] ([Unix.isatty t && Sys.os_type = "Unix"]) has no file
//   descriptor argument: it calls the hook [Terminal::set_has_style]
//   (default: [false], no terminal detection).
// - [int_of_string] in [parse] is reimplemented ([ter_int_of_string]:
//   OCaml's syntax, sign, [0x]/[0o]/[0b] prefixes and underscores); values
//   not fitting an [Int] are treated as invalid codes.
// - [invalid_arg] is the private error [TerminalInvalidArg] (only caught in
//   [parse], as upstream; [base_color] / [extended_color] cannot fail on the
//   values they are called with).

///|
/// Namespace for the functions of OCaml's [Terminal] module.
pub enum Terminal {}

///|
/// [Terminal.color]
#derive(Eq, Debug)
pub(all) enum TerminalColor {
  DEFAULT
  BLACK
  RED
  GREEN
  YELLOW
  BLUE
  MAGENTA
  CYAN
  WHITE
  LIGHT_BLACK
  LIGHT_RED
  LIGHT_GREEN
  LIGHT_YELLOW
  LIGHT_BLUE
  LIGHT_MAGENTA
  LIGHT_CYAN
  LIGHT_WHITE
  INDEX(Int32)
  RGB(Int32, Int32, Int32)
}

///|
/// [Terminal.style]
#derive(Eq, Debug)
pub(all) struct TerminalStyle {
  fg_color : TerminalColor?
  bg_color : TerminalColor?
  bold : Bool?
  italic : Bool?
  underline : Bool?
  negative : Bool?
  prefix : String?
  suffix : String?
}

///|
priv suberror TerminalInvalidArg {
  TerminalInvalidArg(String)
}

///|
/// [set o1 o2]
fn[A] ter_set(o1 : A?, o2 : A?) -> A? {
  match o1 {
    None => o2
    Some(_) =>
      match o2 {
        None => o1
        Some(_) => o2
      }
  }
}

///|
/// [Terminal.default]: the empty style.
pub let terminal_default : TerminalStyle = {
  fg_color: None,
  bg_color: None,
  bold: None,
  italic: None,
  underline: None,
  negative: None,
  prefix: None,
  suffix: None,
}

///|
/// [Terminal.reset]: the escape sequence resetting all attributes.
pub let terminal_reset : String = "\u{1b}[0m"

///|
/// [Terminal.reset_style]: the style resetting all attributes.
pub let terminal_reset_style : TerminalStyle = {
  fg_color: Some(DEFAULT),
  bg_color: Some(DEFAULT),
  bold: Some(false),
  italic: Some(false),
  underline: Some(false),
  negative: Some(false),
  prefix: None,
  suffix: None,
}

///|
/// [Terminal.make ?fg_color ?bg_color ?bold ?italic ?underline ?negative
/// ?style ?prefix ?suffix ()]
pub fn Terminal::make(
  fg_color? : TerminalColor,
  bg_color? : TerminalColor,
  bold? : Bool,
  italic? : Bool,
  underline? : Bool,
  negative? : Bool,
  style? : TerminalStyle,
  prefix? : String,
  suffix? : String,
) -> TerminalStyle {
  let st = match style {
    None => terminal_default
    Some(st) => st
  }
  {
    fg_color: ter_set(st.fg_color, fg_color),
    bg_color: ter_set(st.bg_color, bg_color),
    bold: ter_set(st.bold, bold),
    italic: ter_set(st.italic, italic),
    underline: ter_set(st.underline, underline),
    negative: ter_set(st.negative, negative),
    prefix: ter_set(st.prefix, prefix),
    suffix: ter_set(st.suffix, suffix),
  }
}

///|
/// [Terminal.merge s1 s2]: [s2] overrides [s1].
pub fn Terminal::merge(s1 : TerminalStyle, s2 : TerminalStyle) -> TerminalStyle {
  {
    fg_color: ter_set(s1.fg_color, s2.fg_color),
    bg_color: ter_set(s1.bg_color, s2.bg_color),
    bold: ter_set(s1.bold, s2.bold),
    italic: ter_set(s1.italic, s2.italic),
    underline: ter_set(s1.underline, s2.underline),
    negative: ter_set(s1.negative, s2.negative),
    prefix: ter_set(s1.prefix, s2.prefix),
    suffix: ter_set(s1.suffix, s2.suffix),
  }
}

///|
/// [diff_op o1 o2 reset_val] of [diff]
fn[A : Eq] ter_diff_op(o1 : A?, o2 : A?, reset_val : A?) -> A? {
  match o1 {
    None => o2
    Some(_) =>
      match o2 {
        None => reset_val
        Some(_) => if o1 == o2 { None } else { o2 }
      }
  }
}

///|
/// [Terminal.diff s1 s2]: the style to apply to go from [s1] to [s2].
pub fn Terminal::diff(s1 : TerminalStyle, s2 : TerminalStyle) -> TerminalStyle {
  let r = terminal_reset_style
  {
    fg_color: ter_diff_op(s1.fg_color, s2.fg_color, r.fg_color),
    bg_color: ter_diff_op(s1.bg_color, s2.bg_color, r.bg_color),
    bold: ter_diff_op(s1.bold, s2.bold, r.bold),
    italic: ter_diff_op(s1.italic, s2.italic, r.italic),
    underline: ter_diff_op(s1.underline, s2.underline, r.underline),
    negative: ter_diff_op(s1.negative, s2.negative, r.negative),
    prefix: ter_diff_op(s1.prefix, s2.prefix, r.prefix),
    suffix: ter_diff_op(s1.suffix, s2.suffix, r.suffix),
  }
}

///|
/// [base_color] (only called on the base and light colors)
fn ter_base_color(c : TerminalColor) -> Int32 {
  match c {
    DEFAULT => 9
    BLACK => 0
    RED => 1
    GREEN => 2
    YELLOW => 3
    BLUE => 4
    MAGENTA => 5
    CYAN => 6
    WHITE => 7
    LIGHT_BLACK => 0
    LIGHT_RED => 1
    LIGHT_GREEN => 2
    LIGHT_YELLOW => 3
    LIGHT_BLUE => 4
    LIGHT_MAGENTA => 5
    LIGHT_CYAN => 6
    LIGHT_WHITE => 7
    INDEX(_) | RGB(_) => abort("Invalid_argument: base_color")
  }
}

///|
/// [extended_color off c] (only called on the extended colors)
fn ter_extended_color(off : Int32, c : TerminalColor) -> Array[Int32] {
  match c {
    INDEX(i) => [off + 8, 5, i]
    RGB(r, g, b) => [off + 8, 2, r, g, b]
    _ => abort("Invalid_argument: extended_color")
  }
}

///|
fn ter_is_light(c : TerminalColor) -> Bool {
  match c {
    LIGHT_BLACK
    | LIGHT_RED
    | LIGHT_GREEN
    | LIGHT_YELLOW
    | LIGHT_BLUE
    | LIGHT_MAGENTA
    | LIGHT_CYAN
    | LIGHT_WHITE => true
    _ => false
  }
}

///|
fn ter_is_extended(c : TerminalColor) -> Bool {
  c is (INDEX(_) | RGB(_))
}

///|
/// [Terminal.repr st]: the SGR codes of a style.
pub fn Terminal::repr(st : TerminalStyle) -> Array[Int32] {
  ter_repr(st)
}

///|
/// [repr st]: the SGR codes of a style.
fn ter_repr(st : TerminalStyle) -> Array[Int32] {
  let res = []
  match st.fg_color {
    None => ()
    Some(c) =>
      if ter_is_light(c) {
        res.push(90 + ter_base_color(c))
      } else if ter_is_extended(c) {
        res.push_iter(ter_extended_color(30, c).iter())
      } else {
        res.push(30 + ter_base_color(c))
      }
  }
  match st.bg_color {
    None => ()
    Some(c) =>
      if ter_is_light(c) {
        res.push(100 + ter_base_color(c))
      } else if ter_is_extended(c) {
        res.push_iter(ter_extended_color(40, c).iter())
      } else {
        res.push(40 + ter_base_color(c))
      }
  }
  let flag = (o : Bool?, on : Int32, off : Int32) => {
    match o {
      None => ()
      Some(true) => res.push(on)
      Some(false) => res.push(off)
    }
  }
  flag(st.bold, 1, 22)
  flag(st.italic, 3, 23)
  flag(st.underline, 4, 24)
  flag(st.negative, 7, 27)
  res
}

///|
/// [Terminal.eval st]: the escape sequence of a style.
pub fn Terminal::eval(st : TerminalStyle) -> String {
  let tags = ter_repr(st)
  if tags.is_empty() {
    ""
  } else {
    "\u{1b}[" + tags.map(t => t.to_string()).join(";") + "m"
  }
}

///|
let ter_has_style_hook : Ref[() -> Bool] = Ref(() => false)

///|
/// Install the function deciding whether the output is a terminal
/// supporting styles ([Unix.isatty]; see the header).
pub fn Terminal::set_has_style(f : () -> Bool) -> Unit {
  ter_has_style_hook.val = f
}

///|
/// [Terminal.has_style]: whether the output supports styles.
pub fn Terminal::has_style() -> Bool {
  (ter_has_style_hook.val)()
}

///|
/// [split c s]
fn ter_split(c : Char, s : String) -> Array[String] {
  if s.is_empty() {
    []
  } else {
    s.split(String::make(1, c)).map(v => v.to_string()).to_array()
  }
}

///|
/// [int_of_string] (OCaml's syntax, see the header)
fn ter_int_of_string(s : String) -> Int32 raise TerminalInvalidArg {
  let fail_ = () => TerminalInvalidArg("int_of_string")
  let chars = s.to_array()
  let n = chars.length()
  let mut i = 0
  let mut neg = false
  if i < n && (chars[i] == '-' || chars[i] == '+') {
    neg = chars[i] == '-'
    i += 1
  }
  let mut base = 10L
  if i + 1 < n && chars[i] == '0' {
    match chars[i + 1] {
      'x' | 'X' => {
        base = 16L
        i += 2
      }
      'o' | 'O' => {
        base = 8L
        i += 2
      }
      'b' | 'B' => {
        base = 2L
        i += 2
      }
      'u' | 'U' => i += 2
      _ => ()
    }
  }
  if i >= n || chars[i] == '_' {
    raise fail_()
  }
  let mut v = 0L
  while i < n {
    let c = chars[i]
    i += 1
    if c == '_' {
      continue
    }
    let d = if c >= '0' && c <= '9' {
      (c.to_int() - '0'.to_int()).to_int64()
    } else if c >= 'a' && c <= 'f' {
      (c.to_int() - 'a'.to_int() + 10).to_int64()
    } else if c >= 'A' && c <= 'F' {
      (c.to_int() - 'A'.to_int() + 10).to_int64()
    } else {
      raise fail_()
    }
    if d >= base {
      raise fail_()
    }
    v = v * base + d
    if v > 0x7fffffffL + 1L {
      raise fail_()
    }
  }
  let v = if neg { -v } else { v }
  if v > 0x7fffffffL || v < -0x80000000L {
    raise fail_()
  }
  v.to_int()
}

///|
fn ter_check_char(i : Int32) -> Unit raise TerminalInvalidArg {
  if i < 0 || i > 255 {
    raise TerminalInvalidArg("check_char")
  }
}

///|
/// [parse_color off rem]
fn ter_parse_color(
  off : Int32,
  rem : @list.List[Int32],
) -> (TerminalColor, @list.List[Int32]) raise TerminalInvalidArg {
  match off {
    0 => (BLACK, rem)
    1 => (RED, rem)
    2 => (GREEN, rem)
    3 => (YELLOW, rem)
    4 => (BLUE, rem)
    5 => (MAGENTA, rem)
    6 => (CYAN, rem)
    7 => (WHITE, rem)
    9 => (DEFAULT, rem)
    8 =>
      match rem {
        More(5, tail=More(i, tail=rem)) => {
          ter_check_char(i)
          (INDEX(i), rem)
        }
        More(2, tail=More(r, tail=More(g, tail=More(b, tail=rem)))) => {
          ter_check_char(r)
          ter_check_char(g)
          ter_check_char(b)
          (RGB(r, g, b), rem)
        }
        _ => raise TerminalInvalidArg("parse_color")
      }
    _ => raise TerminalInvalidArg("parse_color")
  }
}

///|
/// [set_light]
fn ter_set_light(c : TerminalColor) -> TerminalColor raise TerminalInvalidArg {
  match c {
    BLACK => LIGHT_BLACK
    RED => LIGHT_RED
    GREEN => LIGHT_GREEN
    YELLOW => LIGHT_YELLOW
    BLUE => LIGHT_BLUE
    MAGENTA => LIGHT_MAGENTA
    CYAN => LIGHT_CYAN
    WHITE => LIGHT_WHITE
    _ => raise TerminalInvalidArg("parse_color")
  }
}

///|
/// [parse_style style codes]
fn ter_parse_style(
  style : TerminalStyle,
  codes : @list.List[Int32],
) -> TerminalStyle raise TerminalInvalidArg {
  match codes {
    Empty => style
    More(0, tail=rem) =>
      ter_parse_style(Terminal::merge(style, terminal_reset_style), rem)
    More(1, tail=rem) => ter_parse_style(Terminal::make(style~, bold=true), rem)
    More(3, tail=rem) =>
      ter_parse_style(Terminal::make(style~, italic=true), rem)
    More(4, tail=rem) =>
      ter_parse_style(Terminal::make(style~, underline=true), rem)
    More(7, tail=rem) =>
      ter_parse_style(Terminal::make(style~, negative=true), rem)
    More(22, tail=rem) =>
      ter_parse_style(Terminal::make(style~, bold=false), rem)
    More(23, tail=rem) =>
      ter_parse_style(Terminal::make(style~, italic=false), rem)
    More(24, tail=rem) =>
      ter_parse_style(Terminal::make(style~, underline=false), rem)
    More(27, tail=rem) =>
      ter_parse_style(Terminal::make(style~, negative=false), rem)
    More(code, tail=rem) if 30 <= code && code < 40 => {
      let (color, rem) = ter_parse_color(code % 10, rem)
      ter_parse_style(Terminal::make(style~, fg_color=color), rem)
    }
    More(code, tail=rem) if 40 <= code && code < 50 => {
      let (color, rem) = ter_parse_color(code % 10, rem)
      ter_parse_style(Terminal::make(style~, bg_color=color), rem)
    }
    More(code, tail=rem) if 90 <= code && code < 100 => {
      let (color, rem) = ter_parse_color(code % 10, rem)
      ter_parse_style(
        Terminal::make(style~, fg_color=ter_set_light(color)),
        rem,
      )
    }
    More(code, tail=rem) if 100 <= code && code < 110 => {
      let (color, rem) = ter_parse_color(code % 10, rem)
      ter_parse_style(
        Terminal::make(style~, bg_color=ter_set_light(color)),
        rem,
      )
    }
    More(_, tail=rem) => ter_parse_style(style, rem)
  }
}

///|
/// [Terminal.parse s]: parses LS_COLORS-like strings
/// ([name=codes:name=codes...]); the result is in reverse order.
pub fn Terminal::parse(s : String) -> @list.List[(String, TerminalStyle)] {
  let defs = ter_split(':', s)
  let mut accu = @list.List([])
  for s in defs {
    match ter_split('=', s) {
      [name, attrs] => {
        let attrs = ter_split(';', attrs)
        try {
          let codes = attrs.map(ter_int_of_string)
          let st = ter_parse_style(Terminal::make(), @list.List(codes))
          accu = accu.prepend((name, st))
        } catch {
          TerminalInvalidArg(_) => ()
        }
      }
      _ => ()
    }
  }
  accu
}
