// Port of tools/coqdoc/output.ml, module [Latex] (see output.mbt for the
// deviations common to Output).
//
// Deviation: [header] tests [!prefs.encoding.inputenc != ""] with OCaml's
// physical inequality, which holds for every string read from the
// preferences (never the same block as the literal [""]): the
// [\usepackage[...]{inputenc}] line is always written, as upstream.

///|
let latex_in_title : Ref[Bool] = Ref(false)

///|
let latex_preamble : Array[String] = []

///|
fn latex_push_in_preamble(s : String) -> Unit {
  latex_preamble.push(s)
}

///|
fn latex_utf8x_extra_support() -> Unit {
  output_string("\n")
  output_string(
    "%Warning: tipa declares many non-standard macros used by utf8x to\n",
  )
  output_string(
    "%interpret utf8 characters but extra packages might have to be added\n",
  )
  output_string(
    "%such as \"textgreek\" for Greek letters not already in tipa\n",
  )
  output_string("%or \"stmaryrd\" for mathematical symbols.\n")
  output_string(
    "%Utf8 codes missing a LaTeX interpretation can be defined by using\n",
  )
  output_string("%\\DeclareUnicodeCharacter{code}{interpretation}.\n")
  output_string(
    "%Use coqdoc's option -p to add new packages or declarations.\n",
  )
  output_string("\\usepackage{tipa}\n")
  output_string("\n")
}

///|
fn latex_header() -> Unit {
  if prefs.val.header_trailer {
    output_string("\\documentclass[12pt]{report}\n")
    // [!prefs.encoding.inputenc != ""] (physical inequality, see the header)
    output_string(
      "\\usepackage[" + prefs.val.encoding.inputenc + "]{inputenc}\n",
    )
    if prefs.val.encoding.inputenc == "utf8x" {
      latex_utf8x_extra_support()
    }
    output_string("\\usepackage[T1]{fontenc}\n")
    output_string("\\usepackage{fullpage}\n")
    output_string("\\usepackage{coqdoc}\n")
    output_string("\\usepackage{amsmath,amssymb}\n")
    output_string("\\usepackage{url}\n")
    match prefs.val.toc_depth {
      None => ()
      Some(n) => output_string("\\setcounter{tocdepth}{" + soi(n) + "}\n")
    }
    for s in latex_preamble {
      output_string(s + "\n")
    }
    output_string("\\begin{document}\n")
  }
  output_string(
    "%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%\n",
  )
  output_string(
    "%% This file has been automatically generated with the command\n",
  )
  output_string("%% ")
  for s in sys_argv() {
    output_string(s + " ")
  }
  output_string("\n")
  output_string(
    "%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%\n",
  )
}

///|
fn latex_trailer() -> Unit {
  if prefs.val.header_trailer {
    output_string("\\end{document}\n")
  }
}

// Latex low-level translation

///|
fn latex_char(c : Char) -> Unit {
  match c {
    '\\' => output_string("\\symbol{92}")
    '$' | '#' | '%' | '&' | '{' | '}' | '_' => {
      output_char('\\')
      output_char(c)
    }
    '^' | '~' => {
      output_char('\\')
      output_char(c)
      output_string("{}")
    }
    _ => output_char(c)
  }
}

///|
/// [printf "%X"]
fn hex_upper(n : Int32) -> String {
  let digits = "0123456789ABCDEF"
  if n == 0 {
    return "0"
  }
  let sb = []
  let mut n = n
  while n > 0 {
    sb.insert(0, bch(digits, n % 16))
    n = n / 16
  }
  String::from_array(sb)
}

///|
fn latex_label_char(c : Char) -> Unit {
  match c {
    '_' => output_char(' ')
    '\\' | '$' | '#' | '%' | '&' | '{' | '}' | '^' | '~' =>
      output_string("x" + hex_upper(c.to_int()))
    _ =>
      if c.to_int() >= 0x80 {
        output_string("x" + hex_upper(c.to_int()))
      } else {
        output_char(c)
      }
  }
}

///|
fn latex_label_ident(s : String) -> Unit {
  for i in 0..<s.length() {
    latex_label_char(bch(s, i))
  }
}

// Latex char escaping

///|
fn latex_escaped(s : String) -> String {
  let buff = StringBuilder()
  for i in 0..<s.length() {
    match bch(s, i) {
      '\\' => buff.write_string("\\symbol{92}")
      '$' | '#' | '%' | '&' | '{' | '}' | '_' as c => {
        buff.write_char('\\')
        buff.write_char(c)
      }
      '^' | '~' as c => {
        buff.write_char('\\')
        buff.write_char(c)
        buff.write_string("{}")
      }
      '\'' =>
        if i < s.length() - 1 && bch(s, i + 1) == '\'' {
          buff.write_char('\'')
          buff.write_char('{')
          buff.write_char('}')
        } else {
          buff.write_char('\'')
        }
      c => buff.write_char(c)
    }
  }
  buff.to_string()
}

// Latex reference and symbol translation

///|
fn latex_start_module() -> Unit {
  let ln = prefs.val.lib_name
  if !prefs.val.short {
    output_string("\\coqlibrary{")
    latex_label_ident(get_module(false))
    output_string("}{")
    if ln != "" {
      output_string(ln + " ")
    }
    output_string("}{" + latex_escaped(get_module(true)) + "}\n\n")
  }
}

///|
fn latex_indentation(n : Int32) -> Unit {
  if n == 0 {
    output_string("\\coqdocnoindent\n")
  } else {
    // [printf "\\coqdocindent{%2.2fem}\n" (0.5 *. float n)]
    let frac = if n % 2 == 0 { "00" } else { "50" }
    output_string("\\coqdocindent{" + soi(n / 2) + "." + frac + "em}\n")
  }
}

///|
fn latex_ident_ref(
  m : String,
  fid : String,
  typ : EntryType,
  s : String,
) -> Unit {
  let id = if fid != "" { m + "." + fid } else { m }
  match find_module(m) {
    Local => {
      output_string("\\coqref{")
      latex_label_ident(id)
      output_string("}{\\coqdoc" + type_name(typ) + "{" + s + "}}")
    }
    External(m) if prefs.val.externals => {
      output_string("\\coqexternalref{")
      latex_label_ident(fid)
      output_string(
        "}{" + latex_escaped(m) + "}{\\coqdoc" + type_name(typ) + "{" + s + "}}",
      )
    }
    External(_) | Unknown =>
      output_string("\\coqdoc" + type_name(typ) + "{" + s + "}")
  }
}

///|
fn latex_defref(m : String, id : String, ty : EntryType, s : String) -> Unit {
  if ty != Notation {
    output_string("\\coqdef{")
    latex_label_ident(m + "." + id)
    output_string("}{" + s + "}{\\coqdoc" + type_name(ty) + "{" + s + "}}")
  } else {
    // Glob file still not able to say the exact extent of the definition
    // so we currently renounce to highlight the notation location
    output_string("\\coqdef{")
    latex_label_ident(m + "." + id)
    output_string("}{" + s + "}{" + s + "}")
  }
}

///|
fn latex_reference(s : String, r : IndexEntry) -> Unit {
  match r {
    Def([]) => abort("assert false (Latex.reference)")
    Def(l) => {
      let (fullid, typ) = l[0]
      latex_defref(get_module(false), fullid, typ, s)
    }
    Ref(m, fullid, typ) => latex_ident_ref(m, fullid, typ, s)
  }
}

///|
/// The sublexer buffers symbol characters and attached uninterpreted
/// ident and try to apply special translation such as, predefined,
/// translation "->" to "\ensuremath{\rightarrow}" or, virtually, a
/// user-level translation from "=_h" to "\ensuremath{=_{h}}".
fn latex_output_sublexer_string(
  doescape : Bool,
  issymbchar : Bool,
  tag : IndexEntry?,
  s : String,
) -> Unit {
  let s = if doescape { latex_escaped(s) } else { s }
  match tag {
    Some(r) => latex_reference(s, r)
    None =>
      if issymbchar {
        output_string(s)
      } else {
        output_string("\\coqdocvar{" + s + "}")
      }
  }
}

///|
let latex_last_was_in : Ref[Bool] = Ref(false)

///|
fn latex_sublexer(c : Char, loc : Int32) -> Unit raise {
  if c == '*' && latex_last_was_in.val {
    flush_sublexer()
    output_char('*')
  } else {
    let tag = find(get_module(false), loc)
    output_tagged_symbol_char(tag, c)
  }
  latex_last_was_in.val = false
}

///|
fn latex_sublexer_in_doc(c : Char) -> Unit raise {
  if c == '*' && latex_last_was_in.val {
    flush_sublexer()
    output_char('*')
  } else {
    output_tagged_symbol_char(None, c)
  }
  latex_last_was_in.val = false
}

// Interpreting ident with fallback on sublexer if unknown ident

///|
fn latex_translate(s : String) -> String {
  match translate(s) {
    Some(s) => s
    None => latex_escaped(s)
  }
}

///|
fn latex_keyword(s : String, _loc : Int32) -> Unit {
  output_string("\\coqdockw{" + latex_translate(s) + "}")
}

///|
fn latex_ident_inner(s : String, loc : Int32?) -> Unit raise {
  latex_last_was_in.val = s == "in"
  let tag = match loc {
    None => None
    Some(loc) => find(get_module(false), loc)
  }
  match tag {
    Some(tag) => latex_reference(latex_translate(s), tag)
    None =>
      if is_tactic(s) {
        output_string("\\coqdoctac{" + latex_translate(s) + "}")
      } else if is_keyword(s) {
        output_string("\\coqdockw{" + latex_translate(s) + "}")
      } else if prefs.val.interpolate && in_doc.val {
        // always a var otherwise
        match find_string(s) {
          Some(tag) => latex_reference(latex_translate(s), tag)
          None => output_tagged_ident_string(s)
        }
      } else {
        output_tagged_ident_string(s)
      }
  }
}

///|
fn latex_ident(s : String, l : Int32?) -> Unit raise {
  if latex_in_title.val {
    output_string("\\texorpdfstring{\\protect")
    latex_ident_inner(s, l)
    output_string("}{" + latex_translate(s) + "}")
  } else {
    latex_ident_inner(s, l)
  }
}

// Translating structure

///|
fn latex_reach_item_level(n : Int32) -> Unit {
  while true {
    if item_level.val < n {
      output_string("\n\\begin{itemize}\n\\item ")
      item_level.val += 1
    } else if item_level.val > n {
      output_string("\n\\end{itemize}\n")
      item_level.val -= 1
    } else {
      break
    }
  }
}

///|
fn latex_item(n : Int32) -> Unit {
  let old_level = item_level.val
  latex_reach_item_level(n)
  if n <= old_level {
    output_string("\n\\item ")
  }
}

///|
fn latex_stop_item() -> Unit {
  latex_reach_item_level(0)
}

///|
fn latex_section_kind(lev : Int32) -> String {
  match lev {
    1 => "\\section{"
    2 => "\\subsection{"
    3 => "\\subsubsection{"
    4 => "\\paragraph{"
    _ => abort("assert false (Latex.section_kind)")
  }
}

///|
fn latex_section(lev : Int32, f : () -> Unit raise) -> Unit raise {
  latex_stop_item()
  output_string(latex_section_kind(lev))
  latex_in_title.val = true
  f()
  latex_in_title.val = false
  output_string("}\n\n")
}

///|
fn latex_line_break() -> Unit {
  output_string("\\coqdoceol\n")
}

///|
fn latex_empty_line_of_code() -> Unit {
  output_string("\\coqdocemptyline\n")
}
