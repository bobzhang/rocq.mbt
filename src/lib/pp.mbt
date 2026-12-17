// Port of lib/pp.ml: the pretty-printing document type and its combinators,
// together with a renderer implementing the layout algorithm of OCaml's
// Format module (see format_engine.mbt).
//
// The kinds of boxes are:
// - hbox: horizontal box, no line breaking;
// - vbox: vertical box, each break leads to a new line;
// - hvbox: horizontal-vertical box: same as vbox, except if the whole box
//   fits on a single line;
// - hovbox: horizontal or vertical box: breaks lead to a new line only when
//   necessary to print the content of the box.

///|
/// Tags (used for highlighting) are plain strings.
pub type PpTag = String

///|
/// Kinds of boxes, with their indentation.
#derive(Eq, Debug)
pub(all) enum BlockType {
  Pp_hbox
  Pp_vbox(Int32)
  Pp_hvbox(Int32)
  Pp_hovbox(Int32)
}

///|
/// Pretty-printing documents ([Pp.t] / [Pp.doc_view] in OCaml).
#derive(Eq, Debug)
pub(all) enum Pp {
  Ppcmd_empty
  Ppcmd_string(String)
  Ppcmd_sized_string(Int32, String)
  Ppcmd_glue(@list.List[Pp])
  Ppcmd_box(BlockType, Pp)
  Ppcmd_tag(String, Pp)
  Ppcmd_print_break(Int32, Int32)
  Ppcmd_force_newline
  Ppcmd_comment(@list.List[String])
}

///|
/// Identity: the representation is public in this port.
pub fn Pp::repr(self : Pp) -> Pp {
  self
}

///|
/// Identity: the representation is public in this port.
pub fn Pp::unrepr(d : Pp) -> Pp {
  d
}

///|
/// Display width of a string: its number of Unicode code points.
pub fn utf8_length(s : String) -> Int32 {
  let mut n = 0
  for _ in s {
    n += 1
  }
  n
}

///|
/// Concatenation of documents ([++] in OCaml), with the same local
/// optimisations as the original.
pub fn app(d1 : Pp, d2 : Pp) -> Pp {
  match (d1, d2) {
    (Ppcmd_empty, d) | (d, Ppcmd_empty) => d
    (Ppcmd_glue(More(l1, tail=More(l2, tail=Empty))), Ppcmd_glue(l3)) =>
      Ppcmd_glue(l3.prepend(l2).prepend(l1))
    (Ppcmd_glue(More(l1, tail=More(l2, tail=Empty))), d2) =>
      Ppcmd_glue(@list.List([l1, l2, d2]))
    (d1, Ppcmd_glue(l2)) => Ppcmd_glue(l2.prepend(d1))
    (Ppcmd_tag(t1, d1), Ppcmd_tag(t2, d2)) if t1 == t2 =>
      Ppcmd_tag(t1, app(d1, d2))
    (d1, d2) => Ppcmd_glue(@list.List([d1, d2]))
  }
}

///|
/// [a + b] is [app(a, b)] ([a ++ b] in OCaml).
pub impl Add for Pp with fn add(self, other) {
  app(self, other)
}

///|
/// Glue a sequence of documents.
pub fn seq(s : ArrayView[Pp]) -> Pp {
  Ppcmd_glue(@list.List(s))
}

///|
/// A string, whose display width is its number of code points.
pub fn str(s : String) -> Pp {
  Ppcmd_string(s)
}

///|
/// A string with an explicit display width.
pub fn sized_str(n : Int32, s : String) -> Pp {
  Ppcmd_sized_string(n, s)
}

///|
/// [brk(nspaces, offset)]: a break hint printing [nspaces] spaces if the
/// line is not split, and otherwise splitting the line and indenting by
/// [offset] relative to the enclosing box.
pub fn brk(nspaces : Int32, offset : Int32) -> Pp {
  Ppcmd_print_break(nspaces, offset)
}

///|
/// Force a newline.
pub fn fnl() -> Pp {
  Ppcmd_force_newline
}

///|
/// [ws(n)] is [brk(n, 0)].
pub fn ws(n : Int32) -> Pp {
  Ppcmd_print_break(n, 0)
}

///|
/// A comment, made of a list of strings (possibly containing newlines).
pub fn comment(l : @list.List[String]) -> Pp {
  match l {
    Empty => Ppcmd_empty
    l => Ppcmd_comment(l)
  }
}

///|
/// The empty document.
pub fn mt() -> Pp {
  Ppcmd_empty
}

///|
/// A space break hint: [brk(1, 0)].
pub fn spc() -> Pp {
  Ppcmd_print_break(1, 0)
}

///|
/// A cut break hint: [brk(0, 0)].
pub fn cut() -> Pp {
  Ppcmd_print_break(0, 0)
}

///|
pub fn align() -> Pp {
  Ppcmd_print_break(0, 0)
}

///|
pub fn int(n : Int32) -> Pp {
  str(n.to_string())
}

///|
pub fn int64(n : Int64) -> Pp {
  str(n.to_string())
}

///|
/// [Pp.real]: OCaml's [string_of_float], i.e. [valid_float_lexem
/// (Printf.sprintf "%.12g" r)] (a trailing "." when only digits and a
/// sign are printed).
pub fn real(r : Double) -> Pp {
  let s = if r != r {
    "nan"
  } else if r == 1.0 / 0.0 {
    "inf"
  } else if r == -1.0 / 0.0 {
    "-inf"
  } else {
    @clib.format_float_g(r, 12)
  }
  let s = if s.iter().all(c => c == '-' || (c >= '0' && c <= '9')) {
    s + "."
  } else {
    s
  }
  str(s)
}

///|
pub fn bool(b : Bool) -> Pp {
  str(if b { "true" } else { "false" })
}

///|
/// Split a string at spaces into words separated by [spc()].
pub fn strbrk(s : String) -> Pp {
  let res = []
  let len = s.length()
  let mut p = 0
  for n in 0..<len {
    if s[n] == ' ' {
      if p != n {
        res.push(str(s.unsafe_substring(start=p, end=n)))
      }
      res.push(spc())
      p = n + 1
    }
  }
  if p != len {
    res.push(str(s.unsafe_substring(start=p, end=len)))
  }
  Ppcmd_glue(@list.List(res))
}

///|
/// Test whether a document is (syntactically) empty.
pub fn ismt(d : Pp) -> Bool {
  d is Ppcmd_empty
}

///|
/// Horizontal box.
pub fn h(s : Pp) -> Pp {
  Ppcmd_box(Pp_hbox, s)
}

///|
/// Vertical box with indentation [n].
pub fn v(n : Int32, s : Pp) -> Pp {
  Ppcmd_box(Pp_vbox(n), s)
}

///|
/// Horizontal-vertical box with indentation [n].
pub fn hv(n : Int32, s : Pp) -> Pp {
  Ppcmd_box(Pp_hvbox(n), s)
}

///|
/// Horizontal-or-vertical (packing) box with indentation [n].
pub fn hov(n : Int32, s : Pp) -> Pp {
  Ppcmd_box(Pp_hovbox(n), s)
}

///|
/// Attach a tag to a document.
pub fn tag(t : String, s : Pp) -> Pp {
  Ppcmd_tag(t, s)
}

///|
/// A string quoted according to Rocq conventions.
pub fn qstring(s : String) -> Pp {
  str(@clib.CString::quote_coq_string(s))
}

///|
pub fn qs(s : String) -> Pp {
  qstring(s)
}

///|
/// Surround a document with double quotes (in an hbox).
pub fn quote(s : Pp) -> Pp {
  h(str("\"") + s + str("\""))
}

///|
pub let start_pfx : String = "start."

///|
pub let end_pfx : String = "end."

///|
fn split_pfx(pfx : String, s : String) -> (String, String) {
  if s.has_prefix(pfx) {
    (pfx, s.unsafe_substring(start=pfx.length(), end=s.length()))
  } else {
    ("", s)
  }
}

///|
/// Split a tag of the form "start.xxx" or "end.xxx" into prefix and tag.
pub fn split_tag(tag : String) -> (String, String) {
  let (pfx, ttag) = split_pfx(start_pfx, tag)
  if pfx != "" {
    (pfx, ttag)
  } else {
    split_pfx(end_pfx, tag)
  }
}

///|
/// Render a document to a string, like OCaml's [string_of_ppcmds]
/// ([Format.str_formatter]: margin 78 and max indent 68 unless changed
/// through [str_formatter_geometry]). The document is wrapped in a hovbox of
/// indentation 0.
pub fn string_of_ppcmds(c : Pp) -> String {
  c.to_string_with(
    margin=str_formatter_geometry.margin,
    max_indent=str_formatter_geometry.max_indent,
  )
}

///|
/// Render a document to a string with a given margin. When not given,
/// [max_indent] is computed from the margin as [Format.pp_set_margin] does.
/// [open_tag]/[close_tag] produce zero-width markers around tagged
/// documents (as Format's [mark_tags]).
pub fn Pp::to_string_with(
  self : Pp,
  margin~ : Int32 = 78,
  max_indent? : Int32,
  open_tag? : (String) -> String,
  close_tag? : (String) -> String,
) -> String {
  let st = FormatState::new(margin~, max_indent?, open_tag?, close_tag?)
  st.open_box(0, Box)
  pp_with(st, self)
  st.close_box()
  st.flush()
  st.contents()
}

///|
/// Print a document on a formatter given by its parameters and output
/// functions, then flush it (OCaml's [pp_with ft d; Format.pp_print_flush
/// ft ()] on a formatter whose margin, maximal indentation, maximal number
/// of boxes and ellipsis are given). The document is not wrapped in a box
/// (the formatter's own root box is a hovbox). [mark_open_tag] /
/// [mark_close_tag] are Format's [mark_open_stag] / [mark_close_stag]
/// (enabled when given, as [pp_set_mark_tags]); [print_open_tag] /
/// [print_close_tag] are its [print_open_stag] / [print_close_stag]
/// (enabled when given, as [pp_set_print_tags]), returning the text to
/// print with width 0 ([pp_print_as ft 0 s]), if any.
pub fn Pp::print_with_formatter(
  self : Pp,
  margin~ : Int32,
  max_indent~ : Int32,
  max_boxes~ : Int32,
  ellipsis~ : String,
  mark_open_tag? : (String) -> String,
  mark_close_tag? : (String) -> String,
  print_open_tag? : (String) -> String?,
  print_close_tag? : (String) -> String?,
  out_string~ : (String) -> Unit,
  out_newline~ : () -> Unit,
) -> Unit {
  let st = FormatState::new(
    margin~,
    max_indent~,
    open_tag?=mark_open_tag,
    close_tag?=mark_close_tag,
    max_boxes~,
    ellipsis~,
    print_open_tag?,
    print_close_tag?,
    out_string~,
    out_newline~,
  )
  pp_with(st, self)
  st.flush()
}

///|
pub impl Show for Pp with fn output(self, logger) {
  logger.write_string(string_of_ppcmds(self))
}

///|
fn pr_com(st : FormatState, s : String) -> Unit {
  let lines = s.split("\n").collect()
  for i, line in lines {
    if i != 0 {
      st.force_newline()
    }
    let line = line.to_owned()
    st.print_as(utf8_length(line), line)
  }
  st.print_break(0, 0)
}

///|
/// Print a document on a formatter state (OCaml's [pp_with]).
fn pp_with(st : FormatState, d : Pp) -> Unit {
  match d {
    Ppcmd_empty => ()
    Ppcmd_glue(sl) =>
      for x in sl {
        pp_with(st, x)
      }
    Ppcmd_string(s) => st.print_as(utf8_length(s), s)
    Ppcmd_sized_string(n, s) => st.print_as(n, s)
    Ppcmd_box(bty, ss) => {
      match bty {
        Pp_hbox => st.open_box(0, Hbox)
        Pp_vbox(n) => st.open_box(n, Vbox)
        Pp_hvbox(n) => st.open_box(n, Hvbox)
        Pp_hovbox(n) => st.open_box(n, Box)
      }
      pp_with(st, ss)
      st.close_box()
    }
    Ppcmd_print_break(m, n) => st.print_break(m, n)
    Ppcmd_force_newline => st.force_newline()
    Ppcmd_comment(coms) =>
      for c in coms {
        pr_com(st, c)
      }
    Ppcmd_tag(t, s) => {
      st.open_tag(t)
      pp_with(st, s)
      st.close_tag()
    }
  }
}

// Copy paste from Util

///|
pub fn pr_comma() -> Pp {
  str(",") + spc()
}

///|
pub fn pr_semicolon() -> Pp {
  str(";") + spc()
}

///|
pub fn pr_bar() -> Pp {
  str("|") + spc()
}

///|
pub fn pr_spcbar() -> Pp {
  str(" |") + spc()
}

///|
pub fn[A] pr_arg(pr : (A) -> Pp, x : A) -> Pp {
  spc() + pr(x)
}

///|
pub fn[A] pr_non_empty_arg(pr : (A) -> Pp, x : A) -> Pp {
  let pp = pr(x)
  if ismt(pp) {
    mt()
  } else {
    spc() + pp
  }
}

///|
pub fn[A] pr_opt(pr : (A) -> Pp, x : A?) -> Pp {
  match x {
    None => mt()
    Some(x) => pr_arg(pr, x)
  }
}

///|
pub fn[A] pr_opt_no_spc(pr : (A) -> Pp, x : A?) -> Pp {
  match x {
    None => mt()
    Some(x) => pr(x)
  }
}

///|
pub fn[A] pr_opt_default(prdf : () -> Pp, pr : (A) -> Pp, x : A?) -> Pp {
  match x {
    None => prdf()
    Some(x) => pr_arg(pr, x)
  }
}

///|
pub fn[A] pr_opt_no_spc_default(prdf : () -> Pp, pr : (A) -> Pp, x : A?) -> Pp {
  match x {
    None => prdf()
    Some(x) => pr(x)
  }
}

///|
/// [pr_nth(n)] prints "1st", "2nd", "3rd", "4th", ...
pub fn pr_nth(n : Int32) -> Pp {
  int(n) + str(@clib.CString::ordinal_suffix(n))
}

///|
/// [prlist(pr, [a, ..., c])] outputs [pr(a) + ... + pr(c)].
pub fn[A] prlist(pr : (A) -> Pp, l : @list.List[A]) -> Pp {
  Ppcmd_glue(l.map(pr))
}

///|
fn insert_seps(es : ArrayView[Pp], sep : Pp, lastsep : Pp) -> Pp {
  match es {
    [] => mt()
    [e] => e
    [h, e] => h + lastsep + e
    [h, .. t] => h + sep + insert_seps(t, sep, lastsep)
  }
}

///|
pub fn[A] prlist_sep_lastsep(
  no_empty : Bool,
  sep_thunk : () -> Pp,
  lastsep_thunk : () -> Pp,
  elem : (A) -> Pp,
  l : @list.List[A],
) -> Pp {
  let sep = sep_thunk()
  let lastsep = lastsep_thunk()
  let elems = l.map(elem).to_array()
  let filtered = if no_empty { elems.filter(e => !ismt(e)) } else { elems }
  insert_seps(filtered[:], sep, lastsep)
}

///|
/// Strict version of [prlist], dropping empty elements.
pub fn[A] prlist_strict(pr : (A) -> Pp, l : @list.List[A]) -> Pp {
  prlist_sep_lastsep(true, mt, mt, pr, l)
}

///|
/// [prlist_with_sep(sep, pr, [a, ..., c])] outputs
/// [pr(a) + sep() + ... + sep() + pr(c)].
pub fn[A] prlist_with_sep(
  sep : () -> Pp,
  pr : (A) -> Pp,
  l : @list.List[A],
) -> Pp {
  prlist_sep_lastsep(false, sep, sep, pr, l)
}

///|
/// Print a sequence of objects separated by spaces (unless an element is
/// empty).
pub fn[A] pr_sequence(pr : (A) -> Pp, l : @list.List[A]) -> Pp {
  prlist_sep_lastsep(true, spc, spc, pr, l)
}

///|
/// [pr_enum(pr, [a, b, ..., c])] outputs [pr(a), pr(b), ... and pr(c)].
pub fn[A] pr_enum(pr : (A) -> Pp, l : @list.List[A]) -> Pp {
  prlist_sep_lastsep(true, pr_comma, () => str(" and") + spc(), pr, l)
}

///|
/// [pr_choice(pr, [a, b, ..., c])] outputs [pr(a), pr(b), ... or pr(c)].
pub fn[A] pr_choice(pr : (A) -> Pp, l : @list.List[A]) -> Pp {
  prlist_sep_lastsep(true, pr_comma, () => str(" or") + spc(), pr, l)
}

///|
pub fn[A] pr_vertical_list(pr : (A) -> Pp, l : @list.List[A]) -> Pp {
  match l {
    Empty => str("none") + fnl()
    l => fnl() + str("  ") + hov(0, prlist_with_sep(fnl, pr, l)) + fnl()
  }
}

///|
/// [prvecti_with_sep(sep, pr, [a0, ..., an])] outputs
/// [pr(0, a0) + sep() + ... + sep() + pr(n, an)].
pub fn[A] prvecti_with_sep(
  sep : () -> Pp,
  elem : (Int32, A) -> Pp,
  v : ArrayView[A],
) -> Pp {
  let res = []
  for i, x in v {
    let pp = if i == 0 { mt() } else { sep() }
    res.push(pp + elem(i, x))
  }
  seq(res)
}

///|
/// [prvecti(pr, [a0, ..., an])] outputs [pr(0, a0) + ... + pr(n, an)].
pub fn[A] prvecti(elem : (Int32, A) -> Pp, v : ArrayView[A]) -> Pp {
  prvecti_with_sep(mt, elem, v)
}

///|
/// [prvect_with_sep(sep, pr, [a, ..., c])] outputs
/// [pr(a) + sep() + ... + sep() + pr(c)].
pub fn[A] prvect_with_sep(
  sep : () -> Pp,
  elem : (A) -> Pp,
  v : ArrayView[A],
) -> Pp {
  prvecti_with_sep(sep, (_, x) => elem(x), v)
}

///|
/// [prvect(pr, [a, ..., c])] outputs [pr(a) + ... + pr(c)].
pub fn[A] prvect(elem : (A) -> Pp, v : ArrayView[A]) -> Pp {
  prvect_with_sep(mt, elem, v)
}

///|
/// Parenthesize a document in a hovbox of indentation 1.
pub fn surround(p : Pp) -> Pp {
  hov(1, str("(") + p + str(")"))
}

///|
/// Flatten nested glues.
pub fn flatten(pp : Pp) -> Pp {
  match pp {
    Ppcmd_glue(l) => {
      let res = []
      for x in l {
        match flatten(x) {
          Ppcmd_glue(l2) =>
            for y in l2 {
              res.push(y)
            }
          p => res.push(p)
        }
      }
      Ppcmd_glue(@list.List(res))
    }
    Ppcmd_box(block, pp) => Ppcmd_box(block, flatten(pp))
    Ppcmd_tag(tag, pp) => Ppcmd_tag(tag, flatten(pp))
    p => p
  }
}

///|
/// Debug printing of the structure of a document.
pub fn db_string_of_pp(pp : Pp) -> String {
  let b = StringBuilder()
  fn block_type(bt : BlockType) -> String {
    match bt {
      Pp_hbox => "Pp_hbox"
      Pp_vbox(v) => "Pp_vbox \{v}"
      Pp_hvbox(v) => "Pp_hvbox \{v}"
      Pp_hovbox(v) => "Pp_hovbox \{v}"
    }
  }
  fn go(indent : Int32, pp : Pp) -> Unit {
    let ind = " ".repeat(2 * indent)
    b.write_string(ind)
    match pp {
      Ppcmd_empty => b.write_string("Ppcmd_empty\n")
      Ppcmd_string(s) => b.write_string("Ppcmd_string '\{s}'\n")
      Ppcmd_sized_string(n, s) =>
        b.write_string("Ppcmd_size_string (\{n}, '\{s}')\n")
      Ppcmd_glue(l) => {
        b.write_string("Ppcmd_glue\n")
        for x in l {
          go(indent + 1, x)
        }
      }
      Ppcmd_box(block, pp) => {
        b.write_string("Ppcmd_box \{block_type(block)}\n")
        go(indent + 1, pp)
      }
      Ppcmd_tag(tag, pp) => {
        b.write_string("Ppcmd_tag \{tag}\n")
        go(indent + 1, pp)
      }
      Ppcmd_print_break(i, j) => b.write_string("Ppcmd_print_break \{i} \{j}\n")
      Ppcmd_force_newline => b.write_string("Ppcmd_force_newline\n")
      Ppcmd_comment(l) => {
        b.write_string("Ppcmd_comment\n")
        for x in l {
          b.write_string(ind + x + "\n")
        }
      }
    }
  }
  go(0, pp)
  b.to_string()
}
