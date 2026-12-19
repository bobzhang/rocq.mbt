// Port of tools/coqdoc/output.ml, modules [TeXmacs], [AlectryonMarkdown]
// and [Raw] (see output.mbt for the deviations common to Output). Most of
// the functions of [AlectryonMarkdown] and [Raw] are one-liners written
// directly in the generic functions of output.mbt.

///|
fn texmacs_header() -> Unit {
  output_string(
    "(*i This file has been automatically generated with the command  \n",
  )
  output_string("    ")
  for s in sys_argv() {
    output_string(s + " ")
  }
  output_string(" *)\n")
}

///|
fn texmacs_char_true(c : Char) -> Unit {
  match c {
    '\\' => output_string("\\\\")
    '<' => output_string("\\<")
    '|' => output_string("\\|")
    '>' => output_string("\\>")
    _ => output_char(c)
  }
}

///|
fn texmacs_char(c : Char) -> Unit {
  if in_doc.val {
    texmacs_char_true(c)
  } else {
    output_char(c)
  }
}

///|
fn texmacs_raw_ident(s : String) -> Unit {
  for i in 0..<s.length() {
    texmacs_char(bch(s, i))
  }
}

///|
fn texmacs_keyword(s : String) -> Unit {
  output_string("<kw|")
  texmacs_raw_ident(s)
  output_string(">")
}

///|
fn texmacs_ident_true(s : String) -> Unit {
  if is_keyword(s) {
    texmacs_keyword(s)
  } else {
    texmacs_raw_ident(s)
  }
}

///|
fn texmacs_ident(s : String) -> Unit {
  if in_doc.val {
    texmacs_ident_true(s)
  } else {
    texmacs_raw_ident(s)
  }
}

///|
fn texmacs_output_sublexer_string(
  doescape : Bool,
  _issymbchar : Bool,
  _tag : IndexEntry?,
  s : String,
) -> Unit {
  if doescape {
    texmacs_raw_ident(s)
  } else {
    output_string(s)
  }
}

///|
fn texmacs_sublexer(c : Char) -> Unit raise {
  if in_doc.val {
    output_tagged_symbol_char(None, c)
  } else {
    texmacs_char(c)
  }
}

///|
fn texmacs_reach_item_level(n : Int32) -> Unit {
  while true {
    if item_level.val < n {
      output_string("\n<\\itemize>\n<item>")
      item_level.val += 1
    } else if item_level.val > n {
      output_string("\n</itemize>")
      item_level.val -= 1
    } else {
      break
    }
  }
}

///|
fn texmacs_item(n : Int32) -> Unit {
  let old_level = item_level.val
  texmacs_reach_item_level(n)
  if n <= old_level {
    output_string("\n\n<item>")
  }
}

///|
fn texmacs_stop_item() -> Unit {
  texmacs_reach_item_level(0)
}

///|
fn texmacs_start_doc() -> Unit {
  in_doc.val = true
  output_string("(** texmacs: ")
}

///|
fn texmacs_end_doc() -> Unit {
  texmacs_stop_item()
  in_doc.val = false
  output_string(" *)")
}

///|
fn texmacs_section(lev : Int32, f : () -> Unit raise) -> Unit raise {
  texmacs_stop_item()
  output_string("<")
  output_string(
    match lev {
      1 => "section"
      2 => "subsection"
      3 => "subsubsection"
      4 => "paragraph"
      _ => abort("assert false (TeXmacs.section_kind)")
    },
  )
  output_string("|")
  f()
  output_string(">\n\n")
}
