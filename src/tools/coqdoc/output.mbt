// Port of tools/coqdoc/output.ml (+ output.mli), first part: the low-level
// output, the keyword tables, the current module, the token trees, the
// table of contents and the generic functions dispatching on the target
// language (OCaml's [select]); the LaTeX output is in output_latex.mbt,
// the HTML output in output_html.mbt, the TeXmacs, Alectryon Markdown and
// Raw outputs in output_others.mbt.
//
// Deviations:
// - MoonBit has no submodules: the functions of [Latex], [Html],
//   [TeXmacs], [AlectryonMarkdown] and [Raw] are prefixed with [latex_],
//   [html_], [texmacs_], [alectryon_] and [raw_]; the generic functions
//   exported by Output are prefixed with [out_] ([Output.char] is
//   [out_char]).
// - [Printf.fprintf !out_channel] calls are [output_string] of the
//   formatted text; non-ASCII literals (the UTF-8 translations of the
//   token trees) are converted to byte strings ([bs]).
// - The table-of-contents closures may raise (they run the documentation
//   lexer).
// - [Sys.argv] (written in the LaTeX and TeXmacs headers) is the real
//   command line ([@env.args()], or the one set by [set_sys_argv]).

///|
fn output_char(c : Char) -> Unit {
  out_channel.val.output_char(c)
}

///|
fn output_string(s : String) -> Unit {
  out_channel.val.output_string(s)
}

///|
let sys_argv_override : Ref[Array[String]?] = Ref(None)

///|
/// Sets the command line written in the LaTeX and TeXmacs headers
/// ([Sys.argv]); [None] for the real one.
pub fn set_sys_argv(argv : Array[String]?) -> Unit {
  sys_argv_override.val = argv
}

///|
fn sys_argv() -> Array[String] {
  match sys_argv_override.val {
    Some(a) => a.map(bs)
    None => @env.args().map(bs)
  }
}

// Rocq keywords

///|
fn build_table(l : Array[String]) -> (String) -> Bool {
  let h : Map[String, Unit] = Map([])
  for key in l {
    h.set(key, ())
  }
  s => h.contains(s)
}

///|
let is_keyword : (String) -> Bool = build_table([
  "About", "Axiom", "Abort", "Chapter", "Check", "Coercion", "Compute", "CoFixpoint",
  "CoInductive", "Corollary", "Defined", "Definition", "End", "Eval", "Example",
  "Export", "Fact", "Fix", "Fixpoint", "From", "Function", "Generalizable", "Global",
  "Grammar", "Guarded", "Goal", "Hint", "Debug", "On", "Hypothesis", "Hypotheses",
  "Resolve", "Unfold", "Immediate", "Extern", "Constructors", "Rewrite", "Implicit",
  "Import", "Inductive", "Infix", "Lemma", "Let", "Load", "Local", "Locate", "Ltac",
  "Module", "Module Type", "Declare Module", "Include", "Mutual", "Parameter", "Parameters",
  "Print", "Printing", "All", "Proof", "Proof with", "Qed", "Record", "Recursive",
  "Remark", "Require", "Save", "Scheme", "Assumptions", "Axioms", "Universes", "Induction",
  "for", "Sort", "Section", "Show", "Structure", "Syntactic", "Syntax", "Tactic",
  "Theorem", "Search", "SearchPattern", "SearchRewrite", "Set", "Types", "Undo",
  "Unset", "Variable", "Variables", "Context", "Notation", "Reserved Notation", "Tactic Notation",
  "Number Notation", "String Notation", "Enable Notation", "Disable Notation", "Delimit",
  "Bind", "Open", "Scope", "Inline", "Implicit Arguments", "Add", "Strict", "Typeclasses",
  "Instance", "Global Instance", "Class", "Instantiation", "goal", "goals", "vm_compute",
  "Opaque", "Transparent", "Time", "Extraction", "Extract", "Variant",
  // Program
   "Program Definition", "Program Example", "Program Fixpoint", "Program Lemma",
  "Obligation", "Obligations", "Solve", "using", "Next Obligation", "Next", "Program Instance",
  "Equations", "Equations_nocomp",
  // rocq terms
   "forall", "match", "as", "in", "return", "with", "end", "let", "fun", "if", "then",
  "else", "Prop", "Set", "Type", ":=", "where", "struct", "wf", "measure", "fix",
  "cofix", "is",
  // Ltac
   "before", "after", "constr", "ltac", "goal", "context", "beta", "delta", "iota",
  "zeta", "lazymatch", "type", "of", "rec",
  // Notations
   "level", "associativity", "no",
])

///|
let is_tactic : (String) -> Bool = build_table([
  "intro", "intros", "apply", "rewrite", "refine", "case", "clear", "injection",
  "progress", "setoid_rewrite", "left", "right", "constructor", "econstructor", "decide equality",
  "abstract", "exists", "cbv", "simple destruct", "info", "field", "specialize",
  "evar", "solve", "instantiate", "info_auto", "info_eauto", "quote", "eexact", "autorewrite",
  "destruct", "destruction", "destruct_call", "dependent", "elim", "extensionality",
  "f_equal", "generalize", "generalize_eqs", "generalize_eqs_vars", "induction",
  "rename", "move", "set", "assert", "do", "repeat", "cut", "assumption", "exact",
  "split", "subst", "try", "discriminate", "simpl", "unfold", "red", "compute", "at",
  "in", "by", "reflexivity", "symmetry", "transitivity", "replace", "setoid_replace",
  "inversion", "inversion_clear", "pattern", "intuition", "congruence", "fail", "fresh",
  "trivial", "tauto", "firstorder", "ring", "clapply", "program_simpl", "program_simplify",
  "eapply", "auto", "eauto", "change", "fold", "hnf", "lazy", "simple", "eexists",
  "debug", "idtac", "first", "type of", "pose", "eval", "instantiate", "until",
])

// Current Rocq module

///|
let current_module : Ref[(String, String?)] = Ref(("", None))

///|
fn get_module(withsub : Bool) -> String {
  let (m, sub) = current_module.val
  if withsub {
    match sub {
      None => m
      Some(sub) => m + ": " + sub
    }
  } else {
    m
  }
}

///|
fn set_module(m : String, sub : String?) -> Unit {
  current_module.val = (m, sub)
  page_title.val = get_module(true)
}

// Common to both LaTeX and HTML

///|
let item_level : Ref[Int32] = Ref(0)

///|
let in_doc : Ref[Bool] = Ref(false)

// Customized and predefined pretty-print

///|
fn initialize_texmacs() -> TTree {
  let ensuremath = (x : String) => "<with|mode|math|\\<" + x + "\\>>"
  let l = [
    ("*", ensuremath("times")),
    ("->", ensuremath("rightarrow")),
    ("<-", ensuremath("leftarrow")),
    ("<->", ensuremath("leftrightarrow")),
    ("=>", ensuremath("Rightarrow")),
    ("<=", ensuremath("le")),
    (">=", ensuremath("ge")),
    ("<>", ensuremath("noteq")),
    ("~", ensuremath("lnot")),
    ("/\\", ensuremath("land")),
    ("\\/", ensuremath("lor")),
    ("|-", ensuremath("vdash")),
  ]
  let mut tt = empty_ttree
  for i = l.length() - 1; i >= 0; i = i - 1 {
    tt = ttree_add(tt, l[i].0, l[i].1)
  }
  tt
}

///|
let token_tree_texmacs : Ref[TTree] = Ref(initialize_texmacs())

///|
let token_tree_latex : Ref[TTree] = Ref(empty_ttree)

///|
let token_tree_html : Ref[TTree] = Ref(empty_ttree)

///|
fn initialize_tex_html() -> Unit {
  let if_utf8 = (x : String) => {
    if prefs.val.encoding.utf8 {
      Some(bs(x))
    } else {
      None
    }
  }
  let l : Array[(String, String, String?)] = [
    ("*", "\\ensuremath{\\times}", if_utf8("×")),
    ("|", "\\ensuremath{|}", None),
    ("->", "\\ensuremath{\\rightarrow}", if_utf8("→")),
    ("->~", "\\ensuremath{\\rightarrow\\lnot}", None),
    ("->~~", "\\ensuremath{\\rightarrow\\lnot\\lnot}", None),
    ("<-", "\\ensuremath{\\leftarrow}", None),
    ("<->", "\\ensuremath{\\leftrightarrow}", if_utf8("↔")),
    ("=>", "\\ensuremath{\\Rightarrow}", if_utf8("⇒")),
    ("<=", "\\ensuremath{\\le}", if_utf8("≤")),
    (">=", "\\ensuremath{\\ge}", if_utf8("≥")),
    ("<>", "\\ensuremath{\\not=}", if_utf8("≠")),
    ("~", "\\ensuremath{\\lnot}", if_utf8("¬")),
    ("/\\", "\\ensuremath{\\land}", if_utf8("∧")),
    ("\\/", "\\ensuremath{\\lor}", if_utf8("∨")),
    ("|-", "\\ensuremath{\\vdash}", None),
    ("forall", "\\ensuremath{\\forall}", if_utf8("∀")),
    ("exists", "\\ensuremath{\\exists}", if_utf8("∃")),
    (bs("Π"), "\\ensuremath{\\Pi}", if_utf8("Π")),
    (bs("λ"), "\\ensuremath{\\lambda}", if_utf8("λ")),
  ]
  let mut tt = empty_ttree
  let mut tt2 = empty_ttree
  for i = l.length() - 1; i >= 0; i = i - 1 {
    let (s, t, t2) = l[i]
    tt = ttree_add(tt, s, t)
    match t2 {
      None => ()
      Some(t2) => tt2 = ttree_add(tt2, s, t2)
    }
  }
  token_tree_latex.val = tt
  token_tree_html.val = tt2
}

///|
fn out_add_printing_token(s : String, t : (String?, String?)) -> Unit {
  match t.0 {
    None => ()
    Some(t1) => token_tree_latex.val = ttree_add(token_tree_latex.val, s, t1)
  }
  match t.1 {
    None => ()
    Some(t2) => token_tree_html.val = ttree_add(token_tree_html.val, s, t2)
  }
}

///|
fn out_remove_printing_token(s : String) -> Unit {
  token_tree_latex.val = ttree_remove(token_tree_latex.val, s)
  token_tree_html.val = ttree_remove(token_tree_html.val, s)
}

// Table of contents

///|
priv enum TocEntry {
  TocLibrary(String, String?)
  TocSection(Int32, () -> Unit raise, String)
}

///|
let toc_q : Array[TocEntry] = []

///|
fn add_toc_entry(e : TocEntry) -> Unit {
  toc_q.push(e)
}

///|
let label_counter : Ref[Int32] = Ref(0)

///|
fn new_label() -> String {
  label_counter.val += 1
  "lab" + soi(label_counter.val)
}

// Generic output

///|
fn out_push_in_preamble(s : String) -> Unit {
  latex_push_in_preamble(s)
}

///|
fn out_header() -> Unit raise {
  match prefs.val.targetlang {
    LaTeX => latex_header()
    HTML => html_header()
    TeXmacs => texmacs_header()
    AlectryonMarkdown => ()
    Raw => ()
  }
}

///|
fn out_trailer() -> Unit raise {
  match prefs.val.targetlang {
    LaTeX => latex_trailer()
    HTML => html_trailer()
    TeXmacs | AlectryonMarkdown | Raw => ()
  }
}

///|
fn out_start_module() -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_start_module()
    HTML => html_start_module()
    TeXmacs | AlectryonMarkdown | Raw => ()
  }
}

///|
fn out_start_doc() -> Unit {
  match prefs.val.targetlang {
    LaTeX => in_doc.val = true
    HTML => html_start_doc()
    TeXmacs => texmacs_start_doc()
    AlectryonMarkdown => ()
    Raw => output_string("(** ")
  }
}

///|
fn out_end_doc() -> Unit {
  match prefs.val.targetlang {
    LaTeX => {
      in_doc.val = false
      latex_stop_item()
    }
    HTML => html_end_doc()
    TeXmacs => texmacs_end_doc()
    AlectryonMarkdown => ()
    Raw => output_string(" *)\n")
  }
}

///|
fn out_start_comment() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_string("\\begin{coqdoccomment}\n")
    HTML => output_string("<span class=\"comment\">(*")
    TeXmacs => ()
    AlectryonMarkdown | Raw => output_string("(*")
  }
}

///|
fn out_end_comment() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_string("\\end{coqdoccomment}\n")
    HTML => output_string("*)</span>")
    TeXmacs => ()
    AlectryonMarkdown | Raw => output_string("*)")
  }
}

///|
fn out_start_coq() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_string("\\begin{coqdoccode}\n")
    HTML =>
      if !prefs.val.raw_comments {
        output_string("<div class=\"code\">\n")
      }
    TeXmacs | Raw => ()
    AlectryonMarkdown => output_string("```{coq}\n")
  }
}

///|
fn out_end_coq() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_string("\\end{coqdoccode}\n")
    HTML => if !prefs.val.raw_comments { output_string("</div>\n") }
    TeXmacs | Raw => ()
    AlectryonMarkdown => output_string("```\n")
  }
}

///|
fn out_start_inline_coq() -> Unit {
  match prefs.val.targetlang {
    LaTeX | Raw => ()
    HTML => html_start_inline_coq()
    TeXmacs => output_string("<verbatim|[")
    AlectryonMarkdown => output_string("`")
  }
}

///|
fn out_end_inline_coq() -> Unit {
  match prefs.val.targetlang {
    LaTeX | Raw => ()
    HTML => output_string("</span>")
    TeXmacs => output_string("]>")
    AlectryonMarkdown => output_string("`")
  }
}

///|
fn out_start_inline_coq_block() -> Unit {
  match prefs.val.targetlang {
    LaTeX => {
      latex_line_break()
      latex_empty_line_of_code()
    }
    HTML => {
      html_line_break()
      html_start_inline_coq()
    }
    TeXmacs => {
      output_string("\n")
      output_string("<verbatim|[")
    }
    AlectryonMarkdown => {
      output_string("\n")
      output_string("```coq\n")
    }
    Raw => output_string("\n")
  }
}

///|
fn out_end_inline_coq_block() -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_empty_line_of_code()
    HTML => output_string("</span>")
    TeXmacs => output_string("]>")
    AlectryonMarkdown => output_string("```")
    Raw => ()
  }
}

///|
fn out_indentation(n : Int32) -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_indentation(n)
    HTML =>
      for _ in 1..<=n {
        output_string("&nbsp;")
      }
    TeXmacs => ()
    AlectryonMarkdown | Raw =>
      for _ in 1..<=n {
        output_string(" ")
      }
  }
}

///|
fn out_paragraph() -> Unit {
  match prefs.val.targetlang {
    HTML => output_string("\n<div class=\"paragraph\"> </div>\n\n")
    LaTeX | TeXmacs | AlectryonMarkdown | Raw => output_string("\n\n")
  }
}

///|
fn out_line_break() -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_line_break()
    HTML => html_line_break()
    TeXmacs | AlectryonMarkdown | Raw => output_string("\n")
  }
}

///|
fn out_empty_line_of_code() -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_empty_line_of_code()
    HTML => output_string("\n<br/>\n")
    TeXmacs | AlectryonMarkdown | Raw => output_string("\n")
  }
}

///|
fn out_section(lev : Int32, f : () -> Unit raise) -> Unit raise {
  match prefs.val.targetlang {
    LaTeX => latex_section(lev, f)
    HTML => html_section(lev, f)
    TeXmacs => texmacs_section(lev, f)
    AlectryonMarkdown => {
      output_string(
        match lev {
          1 => "# "
          2 => "## "
          3 => "### "
          4 => "#### "
          _ => abort("assert false (AlectryonMarkdown.section_kind)")
        },
      )
      f()
      output_string("\n")
    }
    Raw => {
      output_string(
        match lev {
          1 => "* "
          2 => "** "
          3 => "*** "
          4 => "**** "
          _ => abort("assert false (Raw.section_kind)")
        },
      )
      f()
    }
  }
}

///|
fn out_item(n : Int32) -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_item(n)
    HTML => html_item(n)
    TeXmacs => texmacs_item(n)
    AlectryonMarkdown => {
      for _ in 1..<=((n - 1) * 2) {
        output_string(" ")
      }
      if n % 2 == 1 {
        output_string("-")
      } else {
        output_string("*")
      }
    }
    Raw => output_string("- ")
  }
}

///|
fn out_stop_item() -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_stop_item()
    HTML => html_stop_item()
    TeXmacs => texmacs_stop_item()
    AlectryonMarkdown | Raw => ()
  }
}

///|
fn out_reach_item_level(n : Int32) -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_reach_item_level(n)
    HTML => html_reach_item_level(n)
    TeXmacs => texmacs_reach_item_level(n)
    AlectryonMarkdown | Raw => ()
  }
}

///|
fn out_rule() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_string("\\par\n\\noindent\\hrulefill\\par\n\\noindent{}")
    HTML => output_string("<hr/>\n")
    TeXmacs => output_string("\n<hrule>\n")
    AlectryonMarkdown => output_string("\n---\n")
    Raw => ()
  }
}

///|
fn out_nbsp() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_char('~')
    HTML => output_string("&nbsp;")
    TeXmacs | AlectryonMarkdown | Raw => output_char(' ')
  }
}

///|
fn out_char(c : Char) -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_char(c)
    HTML => html_char(c)
    TeXmacs => texmacs_char(c)
    AlectryonMarkdown | Raw => output_char(c)
  }
}

///|
fn out_keyword(s : String, loc : Int32) -> Unit {
  match prefs.val.targetlang {
    LaTeX => latex_keyword(s, loc)
    HTML => html_keyword(s, loc)
    TeXmacs => texmacs_keyword(s)
    AlectryonMarkdown | Raw => output_string(s)
  }
}

///|
fn out_ident(s : String, loc : Int32?) -> Unit raise {
  match prefs.val.targetlang {
    LaTeX => latex_ident(s, loc)
    HTML => html_ident(s, loc)
    TeXmacs => texmacs_ident(s)
    AlectryonMarkdown | Raw => output_string(s)
  }
}

///|
fn out_sublexer(c : Char, loc : Int32) -> Unit raise {
  match prefs.val.targetlang {
    LaTeX => latex_sublexer(c, loc)
    HTML => html_sublexer(c, loc)
    TeXmacs => texmacs_sublexer(c)
    AlectryonMarkdown | Raw => output_char(c)
  }
}

///|
fn out_sublexer_in_doc(c : Char) -> Unit raise {
  match prefs.val.targetlang {
    LaTeX => latex_sublexer_in_doc(c)
    HTML => output_tagged_symbol_char(None, c)
    TeXmacs => texmacs_char(c)
    AlectryonMarkdown | Raw => output_char(c)
  }
}

///|
fn out_initialize() -> Unit {
  match prefs.val.targetlang {
    LaTeX => {
      initialize_tex_html()
      token_tree.val = token_tree_latex
      outfun.val = (d, i, t, s) => latex_output_sublexer_string(d, i, t, s)
    }
    HTML => {
      initialize_tex_html()
      token_tree.val = token_tree_html
      outfun.val = (d, i, t, s) => html_output_sublexer_string(d, i, t, s)
    }
    TeXmacs => {
      token_tree.val = token_tree_texmacs
      outfun.val = (d, i, t, s) => texmacs_output_sublexer_string(d, i, t, s)
    }
    AlectryonMarkdown | Raw => {
      token_tree.val = Ref(empty_ttree)
      outfun.val = (_, _, _, _) => raise Failure("Useless")
    }
  }
}

///|
fn out_proofbox() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_string("\\ensuremath{\\Box}")
    HTML | AlectryonMarkdown => output_string("<font size=-2>&#9744;</font>")
    TeXmacs => output_string("QED")
    Raw => output_string("[]")
  }
}

///|
fn out_latex_char(c : Char) -> Unit {
  match prefs.val.targetlang {
    LaTeX | AlectryonMarkdown | Raw => output_char(c)
    HTML => ()
    TeXmacs => texmacs_char_true(c)
  }
}

///|
fn out_latex_string(s : String) -> Unit {
  match prefs.val.targetlang {
    LaTeX | AlectryonMarkdown | Raw => output_string(s)
    HTML => ()
    TeXmacs =>
      for i in 0..<s.length() {
        texmacs_char_true(bch(s, i))
      }
  }
}

///|
fn out_html_char(c : Char) -> Unit {
  match prefs.val.targetlang {
    HTML => output_char(c)
    _ => ()
  }
}

///|
fn out_html_string(s : String) -> Unit {
  match prefs.val.targetlang {
    HTML => output_string(s)
    _ => ()
  }
}

///|
fn out_start_emph() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_string("\\textit{")
    HTML => output_string("<i>")
    TeXmacs => output_string("<with|font shape|italic|")
    AlectryonMarkdown | Raw => output_string("_")
  }
}

///|
fn out_stop_emph() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_string("}")
    HTML => output_string("</i>")
    TeXmacs => output_string(">")
    AlectryonMarkdown | Raw => output_string("_")
  }
}

///|
fn out_start_details(s : String?) -> Unit {
  match prefs.val.targetlang {
    LaTeX | TeXmacs | Raw => ()
    HTML =>
      match s {
        Some(s) => output_string("<details><summary>" + s + "</summary>")
        None => output_string("<details>")
      }
    AlectryonMarkdown =>
      match s {
        Some(s) => output_string(":::{dropdown} " + s + "\n")
        None => output_string(":::{dropdown}\n")
      }
  }
}

///|
fn out_stop_details() -> Unit {
  match prefs.val.targetlang {
    LaTeX | TeXmacs | Raw => ()
    HTML => output_string("</details>")
    AlectryonMarkdown => output_string("\n:::\n")
  }
}

///|
fn out_start_latex_math() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_char('$')
    HTML | Raw => ()
    TeXmacs => output_string("<with|mode|math|")
    AlectryonMarkdown => output_string("{math}`")
  }
}

///|
fn out_stop_latex_math() -> Unit {
  match prefs.val.targetlang {
    LaTeX => output_char('$')
    HTML | Raw => ()
    TeXmacs => output_char('>')
    AlectryonMarkdown => output_string("`")
  }
}

///|
fn out_start_verbatim(inline : Bool) -> Unit {
  match prefs.val.targetlang {
    LaTeX =>
      if inline {
        output_string("\\texttt{")
      } else {
        output_string("\\begin{verbatim}\n")
      }
    HTML =>
      if inline {
        output_string("<code>")
      } else {
        output_string("<pre>\n")
      }
    TeXmacs => {
      in_doc.val = true
      output_string("<\\verbatim>")
    }
    AlectryonMarkdown =>
      if inline {
        output_char('`')
      } else {
        output_string("```\n")
      }
    Raw => ()
  }
}

///|
fn out_stop_verbatim(inline : Bool) -> Unit {
  match prefs.val.targetlang {
    LaTeX =>
      if inline {
        output_string("}")
      } else {
        output_string("\\end{verbatim}\n")
      }
    HTML =>
      if inline {
        output_string("</code>")
      } else {
        output_string("</pre>\n")
      }
    TeXmacs => {
      in_doc.val = false
      output_string("</verbatim>")
    }
    AlectryonMarkdown =>
      if inline {
        output_char('`')
      } else {
        output_string("```\n")
      }
    Raw => ()
  }
}

///|
fn out_verbatim_char(inline : Bool, c : Char) -> Unit {
  match prefs.val.targetlang {
    LaTeX => if inline { latex_char(c) } else { output_char(c) }
    HTML => html_char(c)
    TeXmacs => texmacs_char(c)
    AlectryonMarkdown | Raw => output_char(c)
  }
}

///|
fn out_hard_verbatim_char(c : Char) -> Unit {
  output_char(c)
}

///|
fn out_url(addr : String, name : String?) -> Unit {
  match prefs.val.targetlang {
    LaTeX =>
      output_string(
        (match name {
          None => ""
          Some(n) => n
        }) +
        "\\footnote{\\url{" +
        addr +
        "}}",
      )
    HTML =>
      output_string(
        "<a href=\"" +
        addr +
        "\">" +
        (match name {
          Some(n) => n
          None => addr
        }) +
        "</a>",
      )
    TeXmacs =>
      output_string(
        addr +
        "<\\footnote><\\url>" +
        (match name {
          None => ""
          Some(n) => n
        }) +
        "</url></footnote>",
      )
    AlectryonMarkdown =>
      match name {
        Some(n) => output_string("[" + n + "](" + addr + ")")
        None => output_string(addr)
      }
    Raw =>
      match name {
        Some(n) => output_string(n + " (" + addr + ")")
        None => output_string(addr)
      }
  }
}

///|
fn out_start_quote() -> Unit {
  match prefs.val.targetlang {
    LaTeX | TeXmacs => {
      output_char('`')
      output_char('`')
    }
    HTML => html_char('"')
    AlectryonMarkdown | Raw => output_string("\"")
  }
}

///|
fn out_stop_quote() -> Unit {
  match prefs.val.targetlang {
    LaTeX | TeXmacs => {
      output_char('\'')
      output_char('\'')
    }
    HTML => html_char('"')
    AlectryonMarkdown | Raw => output_string("\"")
  }
}

///|
fn inf_rule_dumb(
  assumptions : Array[(Int32, String)],
  middle : (Int32, String, String?),
  conclusions : Array[(Int32, String)],
) -> Unit {
  let (midsp, midln, midnm) = middle
  out_start_verbatim(false)
  let dumb_line = (sp : Int32, ln : String) => {
    let s = string_make(sp, ' ') + ln
    for i in 0..<s.length() {
      out_char(bch(s, i))
    }
    out_char('\n')
  }
  for a in assumptions {
    dumb_line(a.0, a.1)
  }
  dumb_line(
    midsp,
    midln +
    (match midnm {
      Some(s) => " " + s
      None => ""
    }),
  )
  for c in conclusions {
    dumb_line(c.0, c.1)
  }
  out_stop_verbatim(false)
}

///|
/// [inf_rule assumptions (midsp, midln, midnm) conclusions]: outputs an
/// inference rule in one go.
fn out_inf_rule(
  assumptions : Array[(Int32, String)],
  middle : (Int32, String, String?),
  conclusions : Array[(Int32, String)],
) -> Unit {
  match prefs.val.targetlang {
    HTML => html_inf_rule(assumptions, middle, conclusions)
    _ => inf_rule_dumb(assumptions, middle, conclusions)
  }
}

///|
fn out_make_multi_index() -> Unit raise {
  match prefs.val.targetlang {
    HTML => html_make_multi_index()
    _ => ()
  }
}

///|
fn out_make_index() -> Unit raise {
  match prefs.val.targetlang {
    HTML => html_make_index()
    AlectryonMarkdown => output_string("```{show-index}\n```")
    _ => ()
  }
}

///|
fn out_make_toc() -> Unit raise {
  match prefs.val.targetlang {
    LaTeX => output_string("\\tableofcontents\n")
    HTML => html_make_toc()
    AlectryonMarkdown => output_string(":::{toc}\n:context: page\n:::\n")
    _ => ()
  }
}
