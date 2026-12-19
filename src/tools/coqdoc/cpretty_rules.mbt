// Port of tools/coqdoc/cpretty.mll, second part: the lexer entries and
// [coq_file] / [detect_subtitle] (see cpretty.mbt for the deviations).

///|
/// The [as] binding [s] of a rule ending with [(space_nl as s)] or
/// [(nl as s)?]: [is_nl s] / [s <> None] is whether the lexeme ends with a
/// newline character.
fn ends_with_nl(lb : Lexbuf) -> Bool {
  lb.curr_pos > lb.start_pos &&
  ({
    let c = bch(lb.buf, lb.curr_pos - 1)
    c == '\n' || c == '\r'
  })
}

///|
/// The prefix of [s] made of newline characters ([(nl+ as s)] at the
/// beginning of a rule).
fn leading_nls(s : String) -> String {
  let mut i = 0
  while i < s.length() && (bch(s, i) == '\n' || bch(s, i) == '\r') {
    i += 1
  }
  bsub(s, 0, i)
}

// ---------------------------------------------------------------------------
// Scanning Rocq, at beginning of line ([coq_bol]) and elsewhere ([coq])

///|
let coq_bol_rules : Array[Re] = [
  r_seq([re_sps, r_plus(re_nl)]),
  r_seq([re_sps, r_lit("(**"), re_space_nl]),
  r_seq([re_sps, r_lit("Comments"), re_space_nl]),
  r_seq([re_sps, re_begin_hide, re_nl]),
  r_seq([re_sps, re_begin_show, re_nl]),
  r_seq([re_sps, re_end_show, re_nl]),
  r_seq([re_sps, re_begin_details]),
  r_seq([re_sps, re_end_details, re_nl]),
  r_seq([re_sps, re_attrs, re_gallina_kw_to_hide]),
  r_seq([re_sps, re_attrs, re_thm_token]),
  r_seq([re_sps, re_prf_token]),
  r_seq([re_sps, re_end_kw]),
  r_seq([re_sps, re_attrs, re_gallina_kw]),
  r_seq([re_sps, re_attrs, re_prog_kw]),
  r_seq([re_sps, re_attrs, re_notation_kw]),
  r_seq([
    re_sps,
    r_lit("(**"),
    re_spp,
    r_lit("printing"),
    re_spp,
    re_printing_token,
    re_spp,
  ]),
  r_seq([re_sps, r_lit("(**"), re_spp, r_lit("printing"), re_spp]),
  r_seq([
    re_sps,
    r_lit("(**"),
    re_spp,
    r_lit("remove"),
    re_spp,
    r_lit("printing"),
    re_spp,
    re_printing_token,
    re_sps,
    r_lit("*)"),
  ]),
  r_seq([
    re_sps,
    r_lit("(**"),
    re_spp,
    r_lit("remove"),
    re_spp,
    r_lit("printing"),
    re_spp,
  ]),
  r_seq([re_sps, r_lit("(*")]),
  r_seq([re_sps, r_lit("#[")]),
  Eof,
  r_any,
]

///|
let coq_rules : Array[Re] = [
  re_nl,
  r_seq([r_lit("(**"), re_space_nl]),
  r_lit("(*"),
  r_seq([r_plus(re_nl), re_sps, r_lit("]]")]),
  Eof,
  r_seq([re_attrs, re_gallina_kw_to_hide]),
  re_prf_token,
  re_end_kw,
  r_seq([re_attrs, re_gallina_kw]),
  r_seq([re_attrs, re_notation_kw]),
  r_seq([re_attrs, re_prog_kw]),
  r_lit("#["),
  re_spp,
  Eof,
  r_any,
]

///|
/// [coq_bol lexbuf] ([bol] = true) and [coq lexbuf] ([bol] = false).
fn coq_main(lb : Lexbuf, bol : Bool) -> Unit raise {
  let mut bol = bol
  while true {
    if bol {
      match lb.lex(coq_bol_rules) {
        0 => {
          let (_, i) = count_spaces(lb.lexeme())
          let s = bsub(lb.lexeme(), i, lb.lexeme().length() - i)
          new_lines(s.length(), lb)
          if !(in_proof.val is Some(_) && (prefs.val.gallina || prefs.val.light)) {
            out_empty_line_of_code()
          }
          bol = true
        }
        1 => {
          if ends_with_nl(lb) {
            new_lines(1, lb)
          }
          out_end_coq()
          out_start_doc()
          let eol = doc_bol(lb)
          out_end_doc()
          out_start_coq()
          bol = eol
        }
        2 => {
          if ends_with_nl(lb) {
            new_lines(1, lb)
          }
          out_end_coq()
          out_start_doc()
          comments(lb)
          out_end_doc()
          out_start_coq()
          bol = false
        }
        3 => {
          new_lines(1, lb)
          skip_hide(lb)
          bol = true
        }
        4 => {
          new_lines(1, lb)
          begin_show()
          bol = true
        }
        5 => {
          new_lines(1, lb)
          end_show()
          bol = true
        }
        6 => {
          // At this point, the comment remains open, and will be closed
          // by [details_body]
          let s = details_body(lb)
          out_end_coq()
          begin_details(s)
          out_start_coq()
          bol = true
        }
        7 => {
          new_lines(1, lb)
          out_end_coq()
          end_details()
          out_start_coq()
          bol = true
        }
        8 => {
          let s = lb.lexeme()
          if prefs.val.light && section_or_end(s) {
            bol = skip_to_dot(lb)
          } else {
            output_indented_keyword(s, lb)
            bol = body(lb)
          }
        }
        9 => {
          let s = lb.lexeme()
          output_indented_keyword(s, lb)
          let eol = body(lb)
          in_proof.val = Some(eol)
          bol = eol
        }
        10 => {
          in_proof.val = Some(true)
          bol = if !prefs.val.gallina {
            backtrack(lb)
            body_bol(lb)
          } else {
            let s = lb.lexeme()
            if bch(s, s.length() - 1) == '.' {
              false
            } else {
              skip_to_dot(lb)
            }
          }
        }
        11 => {
          let eol = if !only_gallina() {
            backtrack(lb)
            body_bol(lb)
          } else {
            skip_to_dot(lb)
          }
          in_proof.val = None
          bol = eol
        }
        12 | 13 => {
          in_proof.val = None
          let s = lb.lexeme()
          output_indented_keyword(s, lb)
          bol = body(lb)
        }
        14 => {
          let s = lb.lexeme()
          output_indented_keyword(s, lb)
          bol = start_notation_string(lb)
        }
        15 => {
          let tok = lb.lexeme()
          let s = printing_token_body(lb)
          add_printing_token(tok, s)
          bol = true
        }
        16 => {
          warn("bad 'printing' command", lb)
          comment_level.val = 1
          ignore(comment(lb))
          bol = true
        }
        17 => {
          remove_printing_token(lb.lexeme())
          bol = true
        }
        18 => {
          warn("bad 'remove printing' command", lb)
          comment_level.val = 1
          ignore(comment(lb))
          bol = true
        }
        19 => {
          comment_level.val = 1
          bol = if parse_comments() {
            let s = lb.lexeme()
            let (nbsp, _) = count_spaces(s)
            out_indentation(nbsp)
            out_start_comment()
            comment(lb)
          } else {
            skipped_comment(lb)
          }
        }
        20 => {
          backtrack(lb)
          bol = body_bol(lb)
        }
        21 => return
        _ =>
          bol = if !prefs.val.gallina {
            backtrack(lb)
            body_bol(lb)
          } else {
            skip_to_dot_or_brace(lb)
          }
      }
    } else {
      match lb.lex(coq_rules) {
        0 => {
          new_lines(1, lb)
          if !only_gallina() {
            out_line_break()
          }
          bol = true
        }
        1 => {
          if ends_with_nl(lb) {
            new_lines(1, lb)
          }
          out_end_coq()
          out_start_doc()
          let eol = doc_bol(lb)
          out_end_doc()
          out_start_coq()
          bol = eol
        }
        2 => {
          comment_level.val = 1
          bol = if parse_comments() {
            out_start_comment()
            comment(lb)
          } else {
            skipped_comment(lb)
          }
        }
        3 => {
          let s = leading_nls(lb.lexeme())
          new_lines(count_newlines(s), lb)
          if formatted.val is None {
            // Isn't this an anomaly
            let s = lb.lexeme()
            let (nlsp, s) = remove_newline(s)
            let (nbsp, isp) = count_spaces(s)
            out_indentation(nbsp)
            let loc = lb.lexeme_start() + isp + nlsp
            out_sublexer(']', loc)
            out_sublexer(']', loc + 1)
            bol = false
          } else {
            return
          }
        }
        4 | 13 => return
        5 => {
          let s = lb.lexeme()
          if prefs.val.light && section_or_end(s) {
            bol = skip_to_dot(lb)
          } else {
            out_ident(s, None)
            bol = body(lb)
          }
        }
        6 =>
          bol = if !prefs.val.gallina {
            backtrack(lb)
            body(lb)
          } else {
            let s = lb.lexeme()
            if bch(s, s.length() - 1) == '.' {
              false
            } else {
              skip_to_dot(lb)
            }
          }
        7 => {
          let eol = if !prefs.val.gallina {
            backtrack(lb)
            body(lb)
          } else {
            let eol = skip_to_dot(lb)
            if in_proof.val != Some(true) && eol {
              out_line_break()
            }
            eol
          }
          in_proof.val = None
          bol = eol
        }
        8 | 10 => {
          let s = lb.lexeme()
          out_ident(s, None)
          bol = body(lb)
        }
        9 => {
          let s = lb.lexeme()
          out_ident(s, None)
          bol = start_notation_string(lb)
        }
        11 => {
          ignore(lb.lexeme())
          out_char('#')
          out_char('[')
          bol = body(lb)
        }
        12 => {
          out_char(' ')
          bol = false
        }
        _ =>
          bol = if !prefs.val.gallina {
            backtrack(lb)
            body(lb)
          } else {
            skip_to_dot_or_brace(lb)
          }
      }
    }
  }
}

///|
fn coq_bol(lb : Lexbuf) -> Unit raise {
  coq_main(lb, true)
}

// ---------------------------------------------------------------------------
// Scanning documentation

///|
/// The entries of the documentation group (see the header of cpretty.mbt):
/// [doc_bol], [doc_list_bol indents], [doc indents], [inf_rules indents],
/// [inf_rules_assumptions indents assumptions] (the assumptions most
/// recent first, as the OCaml list), [inf_rules_conclusion indents
/// assumptions middle conclusions] (the conclusions most recent first).
priv enum DocState {
  DocBol
  DocListBol(Array[Int32])
  Doc(Array[Int32]?)
  InfRules(Array[Int32]?)
  InfAssumptions(Array[Int32]?, Array[(Int32, String)])
  InfConclusion(
    Array[Int32]?,
    Array[(Int32, String)],
    (Int32, String, String?),
    Array[(Int32, String)],
  )
}

///|
let re_not_nl_cr_star : Re = r_nset([('\n', '\n'), ('\r', '\r'), ('*', '*')])

///|
let doc_bol_rules : Array[Re] = [
  r_seq([
    re_sps,
    re_section,
    re_spp,
    r_star(
      r_alt([
        re_not_nl_cr_star,
        r_seq([
          r_plus(r_ch('*')),
          r_nset([('\n', '\n'), ('\r', '\r'), (')', ')'), ('*', '*')]),
        ]),
      ]),
    ),
    r_opt(r_seq([r_plus(r_ch('*')), re_nl])),
  ]),
  r_seq([r_opt(r_seq([r_star(re_space_nl), re_nl])), re_sps, r_plus(r_ch('-'))]),
  r_seq([r_star(re_space_nl), re_nl]),
  r_seq([r_lit("<<"), re_sps, re_nl]),
  r_lit("<<"),
  Eof,
  r_ch('_'),
  r_eps,
]

///|
let doc_list_bol_rules : Array[Re] = [
  r_seq([re_sps, r_ch('-')]),
  r_seq([r_lit("<<"), re_sps, re_nl]),
  r_seq([r_lit("<<"), re_sps]),
  r_seq([r_lit("[["), re_nl]),
  r_seq([r_lit("[[["), re_nl]),
  r_seq([re_sps, re_nl, re_sps, r_ch('-')]),
  r_seq([re_sps, re_nl, re_sps, r_any]),
  r_seq([re_sps, r_any]),
]

///|
let doc_rules : Array[Re] = [
  re_nl,
  r_seq([r_lit("[["), re_nl]),
  r_seq([r_lit("[[["), re_nl]),
  r_lit("[]"),
  r_lit("{{"),
  r_lit("["),
  r_lit("(*"),
  r_seq([r_star(r_ch('*')), r_lit("*)"), r_star(re_space_nl), r_lit("(**")]),
  r_seq([r_star(r_ch('*')), r_lit("*)"), re_sps, re_nl]),
  r_seq([r_star(r_ch('*')), r_lit("*)")]),
  r_lit("$"),
  r_lit("$$"),
  r_lit("%"),
  r_lit("%%"),
  r_lit("#"),
  r_lit("##"),
  r_seq([re_nonidentchar, r_ch('_'), re_nonidentchar]),
  r_seq([re_nonidentchar, r_ch('_')]),
  r_seq([r_ch('_'), re_nonidentchar]),
  r_seq([r_lit("<<"), re_sps]),
  r_ch('"'),
  Eof,
  r_any,
]

///|
let inf_rules_rules : Array[Re] = [
  r_seq([re_sps, re_nl]),
  r_seq([r_lit("]]]"), re_nl]),
  r_any,
]

///|
let re_not_newline : Re = r_nset([('\n', '\n')])

///|
let inf_rules_assumptions_rules : Array[Re] = [
  r_seq([re_sps, r_lit("---"), r_star(r_ch('-')), r_star(re_not_newline), re_nl]),
  r_seq([r_star(re_not_newline), re_nl]),
]

///|
let inf_rules_conclusion_rules : Array[Re] = [
  r_alt([r_seq([re_sps, re_nl]), r_seq([re_sps, r_lit("]]]"), re_nl])]),
  r_seq([re_sps, r_plus(re_not_newline), re_nl]),
]

///|
fn bol_of_indents(indents : Array[Int32]?) -> DocState {
  match indents {
    Some(ls) => DocListBol(ls)
    None => DocBol
  }
}

///|
fn doc_main(lb : Lexbuf, st : DocState) -> Bool raise {
  let mut st = st
  while true {
    match st {
      DocBol =>
        match lb.lex(doc_bol_rules) {
          0 => {
            if ends_with_nl(lb) {
              new_lines(1, lb)
            }
            let (eol, lex) = strip_eol(lb.lexeme())
            let (lev, s) = sec_title(lex)
            if prefs.val.lib_subtitles && subtitle(get_module(false), s) {
              ()
            } else {
              out_section(lev, () => ignore(doc(None, Lexbuf::from_string(s))))
            }
            st = if eol { DocBol } else { Doc(None) }
          }
          1 => {
            let lexeme = lb.lexeme()
            // [s]: up to the last newline character; [line]: the rest
            let mut k = lexeme.length()
            while k > 0 &&
                  !(bch(lexeme, k - 1) == '\n' || bch(lexeme, k - 1) == '\r') {
              k -= 1
            }
            let s = bsub(lexeme, 0, k)
            let line = bsub(lexeme, k, lexeme.length() - k)
            let nl_count = count_newlines(s)
            match check_start_list(line) {
              Neither => {
                backtrack_past_newline(lb)
                new_lines(1, lb)
                st = Doc(None)
              }
              List(n) => {
                new_lines(nl_count, lb)
                if nl_count > 0 {
                  out_paragraph()
                }
                out_item(1)
                st = Doc(Some([n]))
              }
              Rule => {
                new_lines(nl_count, lb)
                out_rule()
                st = Doc(None)
              }
            }
          }
          2 => {
            new_lines(count_newlines(lb.lexeme()), lb)
            out_paragraph()
            st = DocBol
          }
          3 => {
            new_lines(1, lb)
            out_start_verbatim(false)
            verbatim_block(lb)
            st = DocBol
          }
          4 => {
            out_start_verbatim(true)
            verbatim_inline(lb)
            st = Doc(None)
          }
          5 => return true
          6 => {
            if prefs.val.plain_comments {
              out_char('_')
            } else {
              start_emph()
            }
            st = Doc(None)
          }
          _ => st = Doc(None)
        }
      DocListBol(indents) =>
        match lb.lex(doc_list_bol_rules) {
          0 => {
            let (n_spaces, _) = count_spaces(lb.lexeme())
            match find_level(indents, n_spaces) {
              Before => {
                backtrack(lb)
                st = DocBol
              }
              StartLevel(n) => {
                out_item(n)
                st = Doc(Some(take(n, indents)))
              }
              InLevel(_, true) => {
                let items = indents.length()
                out_item(items + 1)
                st = Doc(Some(indents + [n_spaces]))
              }
              InLevel(_, false) => {
                backtrack(lb)
                st = DocBol
              }
            }
          }
          1 => {
            new_lines(1, lb)
            out_start_verbatim(false)
            verbatim_block(lb)
            st = DocListBol(indents)
          }
          2 => {
            out_start_verbatim(true)
            verbatim_inline(lb)
            st = Doc(Some(indents))
          }
          3 => {
            new_lines(1, lb)
            formatted.val = Some(lb.start_p)
            out_start_inline_coq_block()
            ignore(body_bol(lb))
            out_end_inline_coq_block()
            formatted.val = None
            st = DocListBol(indents)
          }
          4 => {
            new_lines(1, lb)
            st = InfRules(Some(indents))
          }
          5 => {
            // Like in the doc_bol production, these two productions
            // exist only to deal properly with whitespace
            new_lines(1, lb)
            out_paragraph()
            backtrack_past_newline(lb)
            st = DocListBol(indents)
          }
          6 => {
            new_lines(1, lb)
            let buf2 = lb.lexeme()
            let bufs = split_delim_quote_nl(buf2)
            let buf = if bufs.length() == 2 {
              bufs[1]
            } else if bufs.length() >= 3 {
              bufs[2]
            } else {
              eprint("Internal error bad_split2 - please report\n")
              @boot.exit(1)
            }
            let (n_spaces, _) = count_spaces(buf)
            match find_level(indents, n_spaces) {
              StartLevel(1) | Before => {
                // Here we were at the beginning of a line, and it was
                // blank. The next line started before any list items. So:
                // insert a paragraph for the empty line, rewind to
                // whatever's just after the newline, then toss over to
                // doc_bol for whatever comes next.
                out_stop_item()
                out_paragraph()
                backtrack_past_newline(lb)
                st = DocBol
              }
              StartLevel(_) | InLevel(_, _) => {
                out_paragraph()
                backtrack_past_newline(lb)
                st = DocListBol(indents)
              }
            }
          }
          _ => {
            let (n_spaces, _) = count_spaces(lb.lexeme())
            match find_level(indents, n_spaces) {
              Before => {
                out_stop_item()
                backtrack(lb)
                st = DocBol
              }
              StartLevel(n) => {
                out_reach_item_level(n - 1)
                backtrack(lb)
                st = Doc(Some(take(n - 1, indents)))
              }
              InLevel(n, _) => {
                out_reach_item_level(n)
                backtrack(lb)
                st = Doc(Some(take(n, indents)))
              }
            }
          }
        }
      Doc(indents) =>
        match lb.lex(doc_rules) {
          0 => {
            new_lines(1, lb)
            out_char('\n')
            st = bol_of_indents(indents)
          }
          1 => {
            new_lines(1, lb)
            if prefs.val.plain_comments {
              out_char('[')
              out_char('[')
            } else {
              formatted.val = Some(lb.start_p)
              out_start_inline_coq_block()
              let eol = body_bol(lb)
              out_end_inline_coq_block()
              formatted.val = None
              if eol {
                st = bol_of_indents(indents)
              }
            }
          }
          2 => {
            new_lines(1, lb)
            st = InfRules(indents)
          }
          3 => out_proofbox()
          4 => url(lb)
          5 =>
            if prefs.val.plain_comments {
              out_char('[')
            } else {
              brackets.val = 1
              out_start_inline_coq()
              escaped_coq(lb)
              out_end_inline_coq()
            }
          6 => {
            backtrack(lb)
            let eol = if prefs.val.parse_comments {
              comment(lb)
            } else {
              skipped_comment(lb)
            }
            if eol {
              st = bol_of_indents(indents)
            }
          }
          7 => {
            // [s]: between the first ")" and the final "(**"
            let lexeme = lb.lexeme()
            let p = bindex_from(lexeme, 0, ')').unwrap()
            let s = bsub(lexeme, p + 1, lexeme.length() - 3 - p - 1)
            let nl_count = count_newlines(s)
            new_lines(nl_count, lb)
            match indents {
              Some(_) => out_stop_item()
              None => ()
            }
            // this says - if there is a blank line between the two
            // comments, insert one in the output too
            if nl_count > 1 {
              out_paragraph()
            }
            st = DocBol
          }
          8 => {
            new_lines(1, lb)
            out_char('\n')
            return true
          }
          9 => return false
          10 =>
            if prefs.val.plain_comments {
              out_char('$')
            } else {
              out_start_latex_math()
              escaped_math_latex(lb)
            }
          11 => {
            if prefs.val.plain_comments {
              out_char('$')
            }
            out_char('$')
          }
          12 =>
            if prefs.val.plain_comments {
              out_char('%')
            } else {
              escaped_latex(lb)
            }
          13 => {
            if prefs.val.plain_comments {
              out_char('%')
            }
            out_char('%')
          }
          14 =>
            if prefs.val.plain_comments {
              out_char('#')
            } else {
              escaped_html(lb)
            }
          15 => {
            if prefs.val.plain_comments {
              out_char('#')
            }
            out_char('#')
          }
          16 =>
            for x in [0, 1, 2] {
              out_char(lb.lexeme_char(x))
            }
          17 => {
            out_char(lb.lexeme_char(0))
            if prefs.val.plain_comments {
              out_char('_')
            } else {
              start_emph()
            }
          }
          18 => {
            if prefs.val.plain_comments {
              out_char('_')
            } else {
              stop_emph()
            }
            out_char(lb.lexeme_char(1))
          }
          19 => {
            out_start_verbatim(true)
            verbatim_inline(lb)
          }
          20 =>
            if prefs.val.plain_comments {
              out_char('"')
            } else if in_quote() {
              stop_quote()
            } else {
              start_quote()
            }
          21 => return false
          _ => out_char(lb.lexeme_char(0))
        }
      InfRules(indents) =>
        // These handle inference rules, parsing the body segments of
        // things enclosed in [[[ ]]] brackets
        match lb.lex(inf_rules_rules) {
          0 => new_lines(1, lb) // blank line, before or between definitions
          1 => {
            // end of the inference rules block
            new_lines(1, lb)
            st = bol_of_indents(indents)
          }
          _ => {
            // anything else must be the first line in a rule
            backtrack(lb)
            st = InfAssumptions(indents, [])
          }
        }
      // The inference rule parsing just collects the inference rule and
      // then calls the output function once, instead of doing things
      // incrementally like the rest of the lexer.
      InfAssumptions(indents, assumptions) =>
        match lb.lex(inf_rules_assumptions_rules) {
          0 => {
            // hit the horizontal line
            new_lines(1, lb)
            let line = lb.lexeme()
            let (spaces, _) = count_spaces(line)
            let dashes_and_name = cut_head_tail_spaces(
              bsub(line, 0, line.length() - 1),
            )
            let ldn = dashes_and_name.length()
            let (dashes, name) = match bindex_from(dashes_and_name, 0, ' ') {
              Some(i) => {
                let d = bsub(dashes_and_name, 0, i)
                let n = cut_head_tail_spaces(
                  bsub(dashes_and_name, i + 1, ldn - i - 1),
                )
                (d, Some(n))
              }
              None => (dashes_and_name, None)
            }
            st = InfConclusion(
              indents,
              assumptions.rev(),
              (spaces, dashes, name),
              [],
            )
          }
          _ => {
            // if it's not the horizontal line, it's an assumption
            new_lines(1, lb)
            let line = lb.lexeme()
            let (spaces, _) = count_spaces(line)
            let assumption = cut_head_tail_spaces(
              bsub(line, 0, line.length() - 1),
            )
            st = InfAssumptions(indents, [(spaces, assumption)] + assumptions)
          }
        }
      // The conclusion is required to come immediately after the
      // horizontal bar. It is allowed to contain multiple lines of text,
      // like the assumptions. The conclusion ends when we spot a blank
      // line or a ']]]'.
      InfConclusion(indents, assumptions, middle, conclusions) =>
        match lb.lex(inf_rules_conclusion_rules) {
          0 => {
            // end of conclusions
            new_lines(2, lb)
            backtrack(lb)
            out_inf_rule(assumptions, middle, conclusions.rev())
            st = InfRules(indents)
          }
          _ => {
            // this is a line in the conclusion
            new_lines(1, lb)
            let line = lb.lexeme()
            let (spaces, _) = count_spaces(line)
            let conc = cut_head_tail_spaces(bsub(line, 0, line.length() - 1))
            st = InfConclusion(
              indents,
              assumptions,
              middle,
              [(spaces, conc)] + conclusions,
            )
          }
        }
    }
  }
  false
}

///|
fn doc_bol(lb : Lexbuf) -> Bool raise {
  doc_main(lb, DocBol)
}

///|
fn doc(indents : Array[Int32]?, lb : Lexbuf) -> Bool raise {
  doc_main(lb, Doc(indents))
}

// ---------------------------------------------------------------------------
// Various escapings

///|
let escaped_math_latex_rules : Array[Re] = [r_lit("$"), Eof, r_lit("*)"), r_any]

///|
fn escaped_math_latex(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(escaped_math_latex_rules) {
      0 | 1 => return out_stop_latex_math()
      2 => {
        out_stop_latex_math()
        return backtrack(lb)
      }
      _ => out_latex_char(lb.lexeme_char(0))
    }
  }
}

///|
let escaped_latex_rules : Array[Re] = [r_lit("%"), Eof, r_lit("*)"), r_any]

///|
fn escaped_latex(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(escaped_latex_rules) {
      0 | 1 => return
      2 => return backtrack(lb)
      _ => out_latex_char(lb.lexeme_char(0))
    }
  }
}

///|
let escaped_html_rules : Array[Re] = [
  r_lit("#"),
  r_lit("&#"),
  r_lit("##"),
  Eof,
  r_lit("*)"),
  r_any,
]

///|
fn escaped_html(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(escaped_html_rules) {
      0 | 3 => return
      1 => {
        out_html_char('&')
        out_html_char('#')
      }
      2 => out_html_char('#')
      4 => return backtrack(lb)
      _ => out_html_char(lb.lexeme_char(0))
    }
  }
}

///|
let verbatim_block_rules : Array[Re] = [
  r_seq([re_nl, r_lit(">>"), re_sps, re_nl]),
  r_seq([re_nl, r_lit(">>")]),
  Eof,
  re_nl,
  r_any,
]

///|
fn verbatim_block(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(verbatim_block_rules) {
      0 => {
        new_lines(2, lb)
        out_verbatim_char(false, '\n')
        return out_stop_verbatim(false)
      }
      1 => {
        new_lines(1, lb)
        warn("missing newline after \">>\" block", lb)
        out_verbatim_char(false, '\n')
        return out_stop_verbatim(false)
      }
      2 => {
        warn("unterminated \">>\" block", lb)
        return out_stop_verbatim(false)
      }
      3 => {
        new_lines(1, lb)
        out_verbatim_char(false, lb.lexeme_char(0))
      }
      _ => out_verbatim_char(false, lb.lexeme_char(0))
    }
  }
}

///|
let verbatim_inline_rules : Array[Re] = [re_nl, r_lit(">>"), Eof, r_any]

///|
fn verbatim_inline(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(verbatim_inline_rules) {
      0 => {
        new_lines(1, lb)
        warn("unterminated inline \">>\"", lb)
        out_char('\n')
        return out_stop_verbatim(true)
      }
      1 => return out_stop_verbatim(true)
      2 => {
        warn("unterminated inline \">>\"", lb)
        return out_stop_verbatim(true)
      }
      _ => out_verbatim_char(true, lb.lexeme_char(0))
    }
  }
}

///|
let url_rules : Array[Re] = [r_lit("}}"), r_lit("}"), r_any]

///|
let url_name_rules : Array[Re] = [r_lit("}"), r_any]

///|
/// [url lexbuf] (and [url_name lexbuf], which it calls in tail position).
fn url(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(url_rules) {
      0 => {
        out_url(url_buffer.to_string(), None)
        return url_buffer.reset()
      }
      1 => return url_name(lb)
      _ => url_buffer.write_char(lb.lexeme_char(0))
    }
  }
}

///|
fn url_name(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(url_name_rules) {
      0 => {
        out_url(url_buffer.to_string(), Some(url_name_buffer.to_string()))
        url_buffer.reset()
        return url_name_buffer.reset()
      }
      _ => url_name_buffer.write_char(lb.lexeme_char(0))
    }
  }
}

// Rocq, inside quotations

///|
let escaped_coq_rules : Array[Re] = [
  r_lit("]"),
  r_lit("["),
  r_lit("(*"),
  r_lit("*)"),
  Eof,
  re_identifier,
  r_star(re_space_nl),
  r_any,
]

///|
fn escaped_coq(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(escaped_coq_rules) {
      0 => {
        brackets.val -= 1
        if brackets.val > 0 {
          out_sublexer_in_doc(']')
        } else {
          return flush_sublexer()
        }
      }
      1 => {
        brackets.val += 1
        out_sublexer_in_doc('[')
      }
      2 => {
        flush_sublexer()
        comment_level.val = 1
        ignore(
          if prefs.val.parse_comments {
            comment(lb)
          } else {
            skipped_comment(lb)
          },
        )
      }
      3 => {
        // likely to be a syntax error
        warn("unterminated \"]\"", lb)
        return backtrack(lb)
      }
      4 => return flush_sublexer()
      5 => {
        flush_sublexer()
        out_ident(lb.lexeme(), None)
      }
      6 => {
        let str = lb.lexeme()
        flush_sublexer()
        if !prefs.val.inline_notmono {
          out_end_inline_coq()
        }
        for i in 0..<str.length() {
          out_char(bch(str, i))
        }
        if !prefs.val.inline_notmono {
          out_start_inline_coq()
        }
      }
      _ => out_sublexer_in_doc(lb.lexeme_char(0))
    }
  }
}

// Rocq "Comments" command.

///|
let comments_rules : Array[Re] = [
  r_plus(re_space_nl),
  r_seq([r_ch('"'), r_star(r_nset([('"', '"')])), r_ch('"')]),
  r_plus(
    r_alt([
      r_nset([('.', '.'), ('"', '"')]),
      r_seq([r_ch('.'), r_nset([(' ', ' '), ('\t', '\t'), ('\n', '\n')])]),
    ]),
  ),
  r_seq([r_lit("."), r_alt([re_space_nl, Eof])]),
  Eof,
  r_any,
]

///|
fn comments(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(comments_rules) {
      0 => out_char(' ')
      1 => {
        let s = lb.lexeme()
        let s = bsub(s, 1, s.length() - 2)
        ignore(doc(None, Lexbuf::from_string(s)))
      }
      2 => escaped_coq(Lexbuf::from_string(lb.lexeme()))
      3 | 4 => return
      _ => out_char(lb.lexeme_char(0))
    }
  }
}

///|
let skipped_comment_rules : Array[Re] = [
  r_lit("(*"),
  r_seq([r_lit("*)"), re_sps, re_nl]),
  r_lit("*)"),
  Eof,
  r_any,
]

///|
fn skipped_comment(lb : Lexbuf) -> Bool raise {
  while true {
    match lb.lex(skipped_comment_rules) {
      0 => comment_level.val += 1
      1 => {
        new_lines(1, lb)
        comment_level.val -= 1
        if comment_level.val <= 0 {
          return true
        }
      }
      2 => {
        comment_level.val -= 1
        if comment_level.val <= 0 {
          return false
        }
      }
      3 => return false
      _ => ()
    }
  }
  false
}

///|
let comment_rules : Array[Re] = [
  r_lit("(*"),
  r_seq([r_lit("*)"), re_sps, re_nl]),
  r_lit("*)"),
  r_lit("["),
  r_seq([r_lit("[["), re_nl]),
  r_lit("$"),
  r_lit("$$"),
  r_lit("%"),
  r_lit("%%"),
  r_lit("#"),
  r_lit("##"),
  Eof,
  re_spp,
  re_nl,
  r_any,
]

///|
fn comment(lb : Lexbuf) -> Bool raise {
  while true {
    match lb.lex(comment_rules) {
      0 => {
        comment_level.val += 1
        out_start_comment()
      }
      1 => {
        new_lines(1, lb)
        out_end_comment()
        out_line_break()
        comment_level.val -= 1
        if comment_level.val <= 0 {
          return true
        }
      }
      2 => {
        out_end_comment()
        comment_level.val -= 1
        if comment_level.val <= 0 {
          return false
        }
      }
      3 =>
        if prefs.val.plain_comments {
          out_char('[')
        } else {
          brackets.val = 1
          out_start_inline_coq()
          escaped_coq(lb)
          out_end_inline_coq()
        }
      4 => {
        new_lines(1, lb)
        if prefs.val.plain_comments {
          out_char('[')
          out_char('[')
        } else {
          formatted.val = Some(lb.start_p)
          out_start_inline_coq_block()
          ignore(body_bol(lb))
          out_end_inline_coq_block()
          formatted.val = None
        }
      }
      5 =>
        if prefs.val.plain_comments {
          out_char('$')
        } else {
          out_start_latex_math()
          escaped_math_latex(lb)
        }
      6 => {
        if prefs.val.plain_comments {
          out_char('$')
        }
        out_char('$')
      }
      7 =>
        if prefs.val.plain_comments {
          out_char('%')
        } else {
          escaped_latex(lb)
        }
      8 => {
        if prefs.val.plain_comments {
          out_char('%')
        }
        out_char('%')
      }
      9 =>
        if prefs.val.plain_comments {
          out_char('#')
        } else {
          escaped_html(lb)
        }
      10 => {
        if prefs.val.plain_comments {
          out_char('#')
        }
        out_char('#')
      }
      11 => return false
      12 => out_indentation(count_spaces(lb.lexeme()).0)
      13 => {
        new_lines(1, lb)
        out_line_break()
      }
      _ => out_char(lb.lexeme_char(0))
    }
  }
  false
}

///|
let skip_to_dot_rules : Array[Re] = [
  r_seq([r_ch('.'), re_sps, re_nl]),
  r_alt([Eof, r_seq([r_ch('.'), re_spp])]),
  r_lit("(*"),
  r_any,
]

///|
fn skip_to_dot(lb : Lexbuf) -> Bool raise {
  while true {
    match lb.lex(skip_to_dot_rules) {
      0 => {
        new_lines(1, lb)
        return true
      }
      1 => return false
      2 => {
        comment_level.val = 1
        ignore(skipped_comment(lb))
      }
      _ => ()
    }
  }
  false
}

///|
let skip_to_dot_or_brace_rules : Array[Re] = [
  r_seq([r_ch('.'), re_sps, re_nl]),
  r_alt([Eof, r_seq([r_ch('.'), re_spp])]),
  r_lit("(*"),
  r_seq([r_lit("}"), re_sps, re_nl]),
  r_lit("}"),
  re_sps,
  r_any,
]

///|
fn skip_to_dot_or_brace(lb : Lexbuf) -> Bool raise {
  while true {
    match lb.lex(skip_to_dot_or_brace_rules) {
      0 => {
        new_lines(1, lb)
        return true
      }
      1 => return false
      2 => {
        comment_level.val = 1
        ignore(skipped_comment(lb))
      }
      3 => {
        new_lines(1, lb)
        return true
      }
      4 => return false
      5 => ()
      _ => return skip_to_dot(lb)
    }
  }
  false
}

// ---------------------------------------------------------------------------
// Rocq code: [body_bol], [body], [start_notation_string]

///|
priv enum BodyState {
  BodyBol
  Body
  StartNotation
}

///|
let body_bol_rules : Array[Re] = [re_spp, r_eps]

///|
let body_rules : Array[Re] = [
  re_nl,
  r_seq([r_plus(re_nl), re_sps, r_lit("]]"), re_sps, re_nl]),
  r_seq([r_lit("]]"), re_sps, re_nl]),
  Eof,
  r_seq([r_ch('.'), re_sps, r_alt([re_nl, Eof])]),
  r_seq([r_ch('.'), re_sps, re_nl, r_lit("]]"), re_sps, re_nl]),
  r_seq([r_ch('.'), re_spp]),
  r_seq([r_lit("(**"), re_space_nl]),
  r_lit("(*"),
  r_lit("where"),
  re_identifier,
  r_lit(".."),
  r_ch('"'),
  re_space,
  r_any,
]

///|
let start_notation_string_rules : Array[Re] = [re_space, r_ch('"'), r_any]

///|
fn body_main(lb : Lexbuf, st : BodyState) -> Bool raise {
  let mut st = st
  while true {
    match st {
      BodyBol =>
        match lb.lex(body_bol_rules) {
          0 => {
            out_indentation(count_spaces(lb.lexeme()).0)
            st = Body
          }
          _ => {
            out_indentation(0)
            st = Body
          }
        }
      Body =>
        match lb.lex(body_rules) {
          0 => {
            flush_sublexer()
            out_line_break()
            new_lines(1, lb)
            st = BodyBol
          }
          1 => {
            let s = leading_nls(lb.lexeme())
            new_lines(count_newlines(s) + 1, lb)
            flush_sublexer()
            if formatted.val is None {
              let s = lb.lexeme()
              let (nlsp, s) = remove_newline(s)
              let (_, isp) = count_spaces(s)
              let loc = lb.lexeme_start() + nlsp + isp
              out_sublexer(']', loc)
              out_sublexer(']', loc + 1)
              flush_sublexer()
            } else {
              out_paragraph()
              return true
            }
          }
          2 => {
            flush_sublexer()
            new_lines(1, lb)
            if formatted.val is None {
              let loc = lb.lexeme_start()
              out_sublexer(']', loc)
              out_sublexer(']', loc + 1)
              flush_sublexer()
              out_line_break()
            } else {
              out_paragraph()
              return true
            }
          }
          3 => {
            flush_sublexer()
            match formatted.val {
              None => return false
              Some(p) => raise MismatchPreformatted(p)
            }
          }
          4 => {
            if ends_with_nl(lb) {
              lb.new_line()
            }
            flush_sublexer()
            out_char('.')
            out_line_break()
            if formatted.val is None {
              return true
            } else {
              st = BodyBol
            }
          }
          5 => {
            new_lines(2, lb)
            flush_sublexer()
            out_char('.')
            if formatted.val is None {
              eprint("Error: stray ]] at " + soi(lb.lexeme_start()) + "\n")
              @boot.exit(1)
            } else {
              out_paragraph()
              return true
            }
          }
          6 => {
            flush_sublexer()
            out_char('.')
            out_char(' ')
            if formatted.val is None {
              return false
            }
          }
          7 => {
            if ends_with_nl(lb) {
              lb.new_line()
            }
            flush_sublexer()
            out_end_coq()
            out_start_doc()
            let eol = doc_bol(lb)
            out_end_doc()
            out_start_coq()
            st = if eol { BodyBol } else { Body }
          }
          8 => {
            flush_sublexer()
            comment_level.val = 1
            let eol = if parse_comments() {
              out_start_comment()
              comment(lb)
            } else {
              let eol = skipped_comment(lb)
              if eol {
                out_line_break()
              }
              eol
            }
            st = if eol { BodyBol } else { Body }
          }
          9 => {
            flush_sublexer()
            out_ident(lb.lexeme(), None)
            st = StartNotation
          }
          10 => {
            flush_sublexer()
            out_ident(lb.lexeme(), Some(lb.lexeme_start()))
          }
          11 => {
            flush_sublexer()
            out_char('.')
            out_char('.')
          }
          12 => {
            flush_sublexer()
            out_char('"')
            lex_string(lb)
          }
          13 => {
            flush_sublexer()
            out_char(lb.lexeme_char(0))
          }
          _ => {
            let c = lb.lexeme_char(0)
            out_sublexer(c, lb.lexeme_start())
          }
        }
      StartNotation =>
        match lb.lex(start_notation_string_rules) {
          0 => {
            flush_sublexer()
            out_char(lb.lexeme_char(0))
          }
          1 => {
            // a true notation
            out_sublexer('"', lb.lexeme_start())
            notation_string(lb)
            st = Body
          }
          _ => {
            // an abbreviation
            backtrack(lb)
            st = Body
          }
        }
    }
  }
  false
}

///|
fn body_bol(lb : Lexbuf) -> Bool raise {
  body_main(lb, BodyBol)
}

///|
fn body(lb : Lexbuf) -> Bool raise {
  body_main(lb, Body)
}

///|
fn start_notation_string(lb : Lexbuf) -> Bool raise {
  body_main(lb, StartNotation)
}

///|
let notation_string_rules : Array[Re] = [r_lit("\"\""), r_ch('"'), r_any]

///|
fn notation_string(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(notation_string_rules) {
      0 => {
        out_char('"')
        out_char('"') // Unlikely!
      }
      1 => {
        flush_sublexer()
        return out_char('"')
      }
      _ => {
        let c = lb.lexeme_char(0)
        out_sublexer(c, lb.lexeme_start())
      }
    }
  }
}

///|
/// The entry [string].
fn lex_string(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(notation_string_rules) {
      0 => {
        out_char('"')
        out_char('"')
      }
      1 => return out_char('"')
      _ => out_char(lb.lexeme_char(0))
    }
  }
}

///|
let skip_hide_rules : Array[Re] = [
  r_alt([Eof, r_seq([re_end_hide, re_nl])]),
  r_any,
]

///|
fn skip_hide(lb : Lexbuf) -> Unit raise {
  while true {
    match lb.lex(skip_hide_rules) {
      0 => return new_lines(1, lb)
      _ => ()
    }
  }
}

// Reading token pretty-print

///|
let printing_token_body_rules : Array[Re] = [
  r_alt([r_seq([r_lit("*)"), r_opt(re_nl)]), Eof]),
  r_alt([re_nl, r_any]),
]

///|
fn printing_token_body(lb : Lexbuf) -> String raise {
  while true {
    match lb.lex(printing_token_body_rules) {
      0 => {
        if ends_with_nl(lb) {
          new_lines(1, lb)
        }
        let s = token_buffer.to_string()
        token_buffer.reset()
        return s
      }
      _ => {
        if is_nl(lb.lexeme()) {
          new_lines(1, lb)
        }
        token_buffer.write_string(lb.lexeme())
      }
    }
  }
  ""
}

///|
let details_body_rules : Array[Re] = [
  r_alt([r_seq([r_lit("*)"), re_sps, r_opt(re_nl)]), Eof]),
  r_seq([r_lit(":"), re_sps]),
]

///|
let details_body_rec_rules : Array[Re] = [
  r_alt([r_seq([r_lit("*)"), re_sps, r_opt(re_nl)]), Eof]),
  r_any,
]

///|
fn details_body(lb : Lexbuf) -> String? raise {
  match lb.lex(details_body_rules) {
    0 => {
      if ends_with_nl(lb) {
        new_lines(1, lb)
      }
      None
    }
    _ => details_body_rec(lb)
  }
}

///|
fn details_body_rec(lb : Lexbuf) -> String? raise {
  while true {
    match lb.lex(details_body_rec_rules) {
      0 => {
        if ends_with_nl(lb) {
          new_lines(1, lb)
        }
        let s = token_buffer.to_string()
        token_buffer.reset()
        return Some(s)
      }
      _ => token_buffer.write_string(lb.lexeme())
    }
  }
  None
}

// A small scanner to support the chapter subtitle feature

///|
let st_start_rules : Array[Re] = [
  r_seq([r_lit("(*"), r_plus(r_ch('*')), re_spp, r_lit("*"), re_spp]),
  r_any,
]

///|
let st_modname_rules : Array[Re] = [
  r_seq([re_identifier, re_sps, r_lit(":"), re_sps]),
  r_any,
]

///|
let st_subtitle_rules : Array[Re] = [
  r_seq([r_star(re_not_newline), r_ch('\n')]),
  r_any,
]

///|
fn st_start(m : String, lb : Lexbuf) -> String? raise {
  match lb.lex(st_start_rules) {
    0 => st_modname(m, lb)
    _ => None
  }
}

///|
fn st_modname(m : String, lb : Lexbuf) -> String? raise {
  match lb.lex(st_modname_rules) {
    0 => if subtitle(m, lb.lexeme()) { st_subtitle(lb) } else { None }
    _ => None
  }
}

///|
fn st_subtitle(lb : Lexbuf) -> String? raise {
  match lb.lex(st_subtitle_rules) {
    0 => {
      let st = lb.lexeme()
      // [Str.search_forward (Str.regexp "\\**)") st 0]: the first ")"
      // and the stars before it
      let i = match bindex_from(st, 0, ')') {
        Some(j) => {
          let mut i = j
          while i > 0 && bch(st, i - 1) == '*' {
            i -= 1
          }
          i
        }
        None => {
          eprint("unterminated comment at beginning of file\n")
          @boot.exit(1)
        }
      }
      Some(cut_head_tail_spaces(bsub(st, 0, i)))
    }
    _ => None
  }
}

// Applying the scanners to files

///|
/// [coq_bol] with error handling.
fn coq_bol2(_f : String, lb : Lexbuf) -> Unit raise {
  coq_bol(lb) catch {
    MismatchPreformatted(p) => {
      eprint(print_position_p(p) + ": mismatched \"[[\"\n")
      @boot.exit(1)
    }
    e => raise e
  }
}

///|
/// [coq_file f m]
fn coq_file(f : String, m : String) -> Unit raise {
  reset()
  let c = open_in(f)
  let lb = Lexbuf::from_string(c.data)
  lb.curr_p = { ..lb.curr_p, pos_fname: f, }
  lb.start_p = { ..lb.start_p, pos_fname: f, }
  current_library.val = m
  out_initialize()
  out_start_module()
  out_start_coq()
  coq_bol2(f, lb)
  out_end_coq()
}

///|
/// [detect_subtitle f m]
fn detect_subtitle(f : String, m : String) -> String? raise {
  let c = open_in(f)
  let lb = Lexbuf::from_string(c.data)
  st_start(m, lb)
}
