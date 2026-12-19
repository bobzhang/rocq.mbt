// Port of tools/coqdoc/cpretty.mll (+ cpretty.mli), first part: the
// utility functions of the header and the regular expressions; the lexer
// entries are in cpretty_rules.mbt.
//
// Deviations:
// - The ocamllex lexer is written by hand over the matcher of
//   ocaml_lexing.mbt (longest match, earliest rule on ties, [eof] at the
//   end of the input only, bytes): each entry has the array of the
//   regular expressions of its rules, in order, and runs the action of
//   the rule [Lexbuf::lex] selects. The [as] bindings are recovered from
//   the lexeme (the positions of the bound sub-expressions are determined
//   by the shape of the rules). The entries that call one another in tail
//   position are the states of a loop: [coq_bol]/[coq]; [body_bol]/[body]/
//   [start_notation_string]; [doc_bol]/[doc_list_bol]/[doc]/[inf_rules]/
//   [inf_rules_assumptions]/[inf_rules_conclusion]; the other entries call
//   themselves in loops. The regular expressions are named [re_X] after
//   the [let X = ...] of the .mll; the entry [string] is [lex_string].
// - The [Str] regular expressions ([section_re], [end_re], [token_re],
//   [printing_token_re], [remove_token_re], the splits of
//   [backtrack_past_newline], [subtitle] and [doc_list_bol], the search of
//   [st_subtitle]) are hand-written matchers with Str's semantics
//   (backtracking, greedy; the class ['\n'] written ["['\n']"] holds the
//   quote and the newline, so these splits also cut at quotes, as
//   upstream).
// - [Stack.pop] on an empty stack (an [end show]/[end details] without
//   its [begin]) raises [StackEmpty] (OCaml's [Stack.Empty]).
// - Exceptions: [MismatchPreformatted] is a suberror; [exit] is
//   [@boot.exit]; [Failure "lexing: empty token"] when no rule matches.

///|
/// [take n ls]
fn[A] take(n : Int32, ls : Array[A]) -> Array[A] {
  if n <= 0 {
    []
  } else if n >= ls.length() {
    ls.copy()
  } else {
    ls[0:n].to_owned()
  }
}

///|
/// Count the number of spaces at the beginning of a string: the column
/// and the index of the first non-space character.
fn count_spaces(s : String) -> (Int32, Int32) {
  let n = s.length()
  let mut c = 0
  let mut i = 0
  while i < n {
    match bch(s, i) {
      '\t' => c = c + (8 - c % 8)
      ' ' => c = c + 1
      _ => break
    }
    i += 1
  }
  (c, i)
}

///|
fn count_newlines(s : String) -> Int32 {
  let len = s.length()
  let mut n = 0
  for i in 0..<len {
    match bch(s, i) {
      // skip "\r\n"
      '\r' if i + 1 == len || bch(s, i + 1) == '\n' => n += 1
      '\n' => n += 1
      _ => ()
    }
  }
  n
}

///|
/// Whether a string starts with a newline (used on strings that might
/// match the [nl] regexp).
fn is_nl(s : String) -> Bool {
  s.length() == 0 || bch(s, 0) == '\n' || bch(s, 0) == '\r'
}

///|
fn remove_newline(s : String) -> (Int32, String) {
  let n = s.length()
  let mut i = 0
  while i < n && bch(s, i) == '\n' {
    i += 1
  }
  (i, bsub(s, i, n - i))
}

///|
fn count_dashes(s : String) -> Int32 {
  let mut c = 0
  for i in 0..<s.length() {
    if bch(s, i) == '-' {
      c += 1
    }
  }
  c
}

///|
fn cut_head_tail_spaces(s : String) -> String {
  let n = s.length()
  let mut l = 0
  while l < n && bch(s, l) == ' ' {
    l += 1
  }
  let mut r = n - 1
  while r >= 0 && bch(s, r) == ' ' {
    r -= 1
  }
  if l <= r {
    bsub(s, l, r - l + 1)
  } else {
    s
  }
}

///|
fn sec_title(s : String) -> (Int32, String) raise {
  let mut i = match bindex_from(s, 0, '*') {
    Some(i) => i
    None => raise @clib.NotFound
  }
  let mut lev = 0
  while bch(s, i) == '*' {
    lev += 1
    i += 1
  }
  let t = bsub(s, i, s.length() - i)
  (lev, cut_head_tail_spaces(t))
}

///|
/// [strip_eol s] (removes the first character when [s] ends with a
/// newline, as upstream).
fn strip_eol(s : String) -> (Bool, String) {
  let eol = bch(s, s.length() - 1) == '\n'
  (eol, if eol { bsub(s, 1, s.length() - 1) } else { s })
}

///|
let formatted : Ref[Position?] = Ref(None)

///|
let brackets : Ref[Int32] = Ref(0)

///|
let comment_level : Ref[Int32] = Ref(0)

///|
let in_proof : Ref[Bool?] = Ref(None)

///|
/// The state of [in_env Output.start_emph Output.stop_emph].
let emph_env : Ref[Bool] = Ref(false)

///|
fn start_emph() -> Unit {
  emph_env.val = true
  out_start_emph()
}

///|
fn stop_emph() -> Unit {
  if emph_env.val {
    out_stop_emph()
  }
  emph_env.val = false
}

///|
/// The state of [in_env Output.start_quote Output.stop_quote].
let quote_env : Ref[Bool] = Ref(false)

///|
fn in_quote() -> Bool {
  quote_env.val
}

///|
fn start_quote() -> Unit {
  quote_env.val = true
  out_start_quote()
}

///|
fn stop_quote() -> Unit {
  if quote_env.val {
    out_stop_quote()
  }
  quote_env.val = false
}

///|
let url_buffer : StringBuilder = StringBuilder()

///|
let url_name_buffer : StringBuilder = StringBuilder()

///|
fn backtrack(lb : Lexbuf) -> Unit {
  lb.curr_pos = lb.start_pos
  lb.curr_p = lb.start_p
}

///|
/// The index of the first quote or newline of [s] (the delimiter of the
/// Str regexp ["['\n']"]).
fn index_quote_nl(s : String, from : Int32) -> Int32? {
  for i in from..<s.length() {
    let c = bch(s, i)
    if c == '\'' || c == '\n' {
      return Some(i)
    }
  }
  None
}

///|
fn backtrack_past_newline(lb : Lexbuf) -> Unit {
  let buf = lb.lexeme()
  // [Str.bounded_split_delim (Str.regexp "['\n']") buf 2]
  if buf != "" {
    match index_quote_nl(buf, 0) {
      None => ()
      Some(i) => lb.curr_pos = lb.start_pos + 1 + i
    }
  }
}

///|
/// [Str.split_delim (Str.regexp "['\n']") s]
fn split_delim_quote_nl(s : String) -> Array[String] {
  if s == "" {
    return []
  }
  let res = []
  let mut start = 0
  while start <= s.length() {
    match index_quote_nl(s, start) {
      None => {
        res.push(bsub(s, start, s.length() - start))
        break
      }
      Some(i) => {
        res.push(bsub(s, start, i - start))
        start = i + 1
      }
    }
  }
  res
}

// saving/restoring the PP state

///|
let state_stack : Array[(Bool, Bool)] = []

///|
/// [Stack.Empty]
priv suberror StackEmpty

///|
fn save_state() -> Unit {
  state_stack.push((prefs.val.gallina, prefs.val.light))
}

///|
fn restore_state() -> Unit raise {
  match state_stack.pop() {
    None => raise StackEmpty
    Some((g, l)) => {
      prefs.val = { ..prefs.val, gallina: g, }
      prefs.val = { ..prefs.val, light: l, }
    }
  }
}

///|
fn begin_show() -> Unit {
  save_state()
  prefs.val = { ..prefs.val, gallina: false, light: false, }
}

///|
fn end_show() -> Unit raise {
  restore_state()
}

///|
fn begin_details(s : String?) -> Unit {
  save_state()
  prefs.val = { ..prefs.val, gallina: false, light: false, }
  out_start_details(s)
}

///|
fn end_details() -> Unit raise {
  out_stop_details()
  restore_state()
}

///|
/// Reset the globals.
fn reset() -> Unit {
  formatted.val = None
  brackets.val = 0
  comment_level.val = 0
}

// erasing of Section/End

///|
/// [Str.string_match (Str.regexp ("[ \t]*" ^ kw)) s 0]
fn match_spaces_kw(s : String, kw : String) -> Bool {
  let mut i = 0
  while i < s.length() && (bch(s, i) == ' ' || bch(s, i) == '\t') {
    i += 1
  }
  i + kw.length() <= s.length() && bsub(s, i, kw.length()) == kw
}

///|
fn is_section(s : String) -> Bool {
  match_spaces_kw(s, "Section")
}

///|
fn is_end(s : String) -> Bool {
  match_spaces_kw(s, "End")
}

///|
let sections_to_close : Ref[Int32] = Ref(0)

///|
fn section_or_end(s : String) -> Bool {
  if is_section(s) {
    sections_to_close.val += 1
    true
  } else if is_end(s) {
    if sections_to_close.val > 0 {
      sections_to_close.val -= 1
      true
    } else {
      false
    }
  } else {
    true
  }
}

// for item lists

///|
/// [Before]: we're before any levels; [StartLevel n]: at the same column
/// as the dash in a level; [InLevel (n, b)]: after the dash of this level,
/// but before any deeper dashes ([b] is true if this is the last level).
priv enum ListCompare {
  Before
  StartLevel(Int32)
  InLevel(Int32, Bool)
}

///|
fn find_level(levels : Array[Int32], cur_indent : Int32) -> ListCompare {
  if levels.is_empty() {
    return Before
  }
  if cur_indent < levels[0] {
    return Before
  }
  // cur_indent will never be less than the head of the list
  let mut k = 0
  let mut n = 1
  while true {
    let rest = levels.length() - k
    if rest == 0 {
      return InLevel(n, true)
    } else if rest == 1 {
      return if cur_indent == levels[k] {
        StartLevel(n)
      } else {
        InLevel(n, true)
      }
    } else if cur_indent == levels[k] {
      return StartLevel(n)
    } else if cur_indent < levels[k + 1] {
      return InLevel(n, false)
    } else {
      k += 1
      n += 1
    }
  }
  Before
}

///|
priv enum IsStartList {
  Rule
  List(Int32)
  Neither
}

///|
fn check_start_list(str : String) -> IsStartList {
  let n_dashes = count_dashes(str)
  let (n_spaces, _) = count_spaces(str)
  if n_dashes >= 4 && !prefs.val.plain_comments {
    Rule
  } else if n_dashes == 1 && !prefs.val.plain_comments {
    List(n_spaces)
  } else {
    Neither
  }
}

///|
/// Examine a string for subtitleness.
fn subtitle(m : String, s : String) -> Bool {
  // [Str.split_delim (Str.regexp ":") s]
  if s == "" {
    return false
  }
  let name = match bindex_from(s, 0, ':') {
    Some(i) => bsub(s, 0, i)
    None => s
  }
  cut_head_tail_spaces(name) == m
}

// tokens pretty-print

///|
let token_buffer : StringBuilder = StringBuilder()

///|
fn is_sp_tab(c : Char) -> Bool {
  c == ' ' || c == '\t'
}

///|
/// Matches ["[ \t]*(\\*\\*[ \t]+" ^ w1 ^ "[ \t]+" ^ ... ^ "[ \t]+"] at the
/// beginning of [s] (the words separated by spaces), returning the
/// position after the last spaces.
fn match_printing_prefix(s : String, words : Array[String]) -> Int32? {
  let n = s.length()
  let mut i = 0
  while i < n && is_sp_tab(bch(s, i)) {
    i += 1
  }
  if !(i + 3 <= n && bsub(s, i, 3) == "(**") {
    return None
  }
  i += 3
  for w in words {
    let j = i
    while i < n && is_sp_tab(bch(s, i)) {
      i += 1
    }
    if i == j {
      return None
    }
    if !(i + w.length() <= n && bsub(s, i, w.length()) == w) {
      return None
    }
    i += w.length()
  }
  let j = i
  while i < n && is_sp_tab(bch(s, i)) {
    i += 1
  }
  if i == j {
    None
  } else {
    Some(i)
  }
}

///|
/// [token_re]: ["[ \t]*(\\*\\*[ \t]+printing[ \t]+\\([^ \t]+\\)"],
/// returning group 1.
fn match_token_re(s : String) -> String? {
  match match_printing_prefix(s, ["printing"]) {
    None => None
    Some(i) => {
      let mut j = i
      while j < s.length() && !is_sp_tab(bch(s, j)) {
        j += 1
      }
      if j == i {
        None
      } else {
        Some(bsub(s, i, j - i))
      }
    }
  }
}

///|
/// The group 6 of [printing_token_re] starting at [p] (after the opening
/// [#]): [\\(\\(&#\\|[^#]\\)*\\)#], explored as Str does (iterations
/// first, the first alternative first); returns the end of the group.
fn match_hash_body(s : String, p : Int32) -> Int32? {
  let n = s.length()
  if p + 1 < n && bch(s, p) == '&' && bch(s, p + 1) == '#' {
    match match_hash_body(s, p + 2) {
      Some(e) => return Some(e)
      None => ()
    }
  }
  if p < n && bch(s, p) != '#' {
    match match_hash_body(s, p + 1) {
      Some(e) => return Some(e)
      None => ()
    }
  }
  if p < n && bch(s, p) == '#' {
    Some(p)
  } else {
    None
  }
}

///|
/// [printing_token_re] (always matches): the groups 3, 4 and 6.
fn match_printing_token_re(s : String) -> (String?, String?, String?) {
  let n = s.length()
  let mut i = 0
  while i < n && is_sp_tab(bch(s, i)) {
    i += 1
  }
  let mut g3 = None
  let mut g4 = None
  // \(%\([^%]*\)%\)
  if i < n && bch(s, i) == '%' {
    match bindex_from(s, i + 1, '%') {
      Some(j) => {
        g3 = Some(bsub(s, i + 1, j - i - 1))
        i = j + 1
      }
      None => ()
    }
  }
  // \(\$[^$]*\$\)
  if g3 is None && i < n && bch(s, i) == '$' {
    match bindex_from(s, i + 1, '$') {
      Some(j) => {
        g4 = Some(bsub(s, i, j - i + 1))
        i = j + 1
      }
      None => ()
    }
  }
  while i < n && is_sp_tab(bch(s, i)) {
    i += 1
  }
  let mut g6 = None
  if i < n && bch(s, i) == '#' {
    match match_hash_body(s, i + 1) {
      Some(e) => g6 = Some(bsub(s, i + 1, e - i - 1))
      None => ()
    }
  }
  (g3, g4, g6)
}

///|
fn add_printing_token(toks : String, pps : String) -> Unit {
  match match_token_re(toks) {
    None => ()
    Some(tok) => {
      let (g3, g4, g6) = match_printing_token_re(pps)
      let pp1 = match g3 {
        Some(_) => g3
        None => g4
      }
      out_add_printing_token(tok, (pp1, g6))
    }
  }
}

///|
/// [remove_token_re]:
/// ["[ \t]*(\\*\\*[ \t]+remove[ \t]+printing[ \t]+\\([^ \t]+\\)[ \t]*\\*)"],
/// returning group 1 (the longest token followed by [*)]).
fn match_remove_token_re(s : String) -> String? {
  match match_printing_prefix(s, ["remove", "printing"]) {
    None => None
    Some(i) => {
      let n = s.length()
      let mut q = i
      while q < n && !is_sp_tab(bch(s, q)) {
        q += 1
      }
      let mut e = q
      while e > i {
        let mut r = e
        while r < n && is_sp_tab(bch(s, r)) {
          r += 1
        }
        if r + 2 <= n && bch(s, r) == '*' && bch(s, r + 1) == ')' {
          return Some(bsub(s, i, e - i))
        }
        e -= 1
      }
      None
    }
  }
}

///|
fn remove_printing_token(toks : String) -> Unit {
  match match_remove_token_re(toks) {
    None => ()
    Some(tok) => out_remove_printing_token(tok)
  }
}

///|
fn output_indented_keyword(s : String, lb : Lexbuf) -> Unit {
  let (nbsp, isp) = count_spaces(s)
  out_indentation(nbsp)
  let s = bsub(s, isp, s.length() - isp)
  out_keyword(s, lb.lexeme_start() + isp)
}

///|
fn only_gallina() -> Bool {
  prefs.val.gallina && in_proof.val is Some(_)
}

///|
fn parse_comments() -> Bool {
  prefs.val.parse_comments && !only_gallina()
}

///|
/// Advance lexbuf by n lines. Equivalent to calling [Lexing.new_line
/// lexbuf] n times.
fn new_lines(n : Int32, lb : Lexbuf) -> Unit {
  let lcp = lb.curr_p
  lb.curr_p = { ..lcp, pos_lnum: lcp.pos_lnum + n, pos_bol: lcp.pos_cnum, }
}

///|
fn print_position_p(p : Position) -> String {
  (if p.pos_fname == "" {
    "Line "
  } else {
    "File \"" + p.pos_fname + "\", line "
  }) +
  soi(p.pos_lnum) +
  ", character " +
  soi(p.pos_cnum - p.pos_bol)
}

///|
fn warn(msg : String, lb : Lexbuf) -> Unit {
  eprint(print_position_p(lb.start_p) + ", warning: " + msg + "\n")
}

///|
priv suberror MismatchPreformatted {
  MismatchPreformatted(Position)
}

// ---------------------------------------------------------------------------
// Regular expressions

///|
let re_space : Re = r_set([(' ', ' '), ('\t', '\t')])

///|
let re_nl : Re = r_alt([r_lit("\r\n"), r_ch('\n'), r_ch('\r')])

///|
let re_space_nl : Re = r_alt([re_space, re_nl])

///|
let re_sps : Re = r_star(re_space)

///|
let re_spp : Re = r_plus(re_space)

///|
let re_firstchar : Re = r_alt([
  r_set([('A', 'Z'), ('a', 'z'), ('_', '_')]),
  // superscript 1
  r_seq([r_byte(194), r_byte(185)]),
  // utf-8 latin 1 supplement
  r_seq([r_byte(195), r_brange(128, 150)]),
  r_seq([r_byte(195), r_brange(152, 182)]),
  r_seq([r_byte(195), r_brange(184, 191)]),
  // utf-8 letterlike symbols
  r_seq([r_byte(206), r_alt([r_brange(145, 161), r_brange(163, 191)])]),
  r_seq([r_byte(207), r_brange(145, 191)]),
  r_seq([
    r_byte(226),
    r_alt([
      r_seq([r_byte(130), r_brange(128, 137)]), // subscripts
      r_seq([r_byte(129), r_brange(176, 187)]), // superscripts
      r_seq([r_byte(132), r_brange(128, 191)]),
      r_seq([r_byte(133), r_brange(128, 143)]),
    ]),
  ]),
])

///|
let re_identchar : Re = r_alt([
  re_firstchar,
  r_set([('\'', '\''), ('0', '9'), ('@', '@')]),
])

///|
let re_id : Re = r_seq([re_firstchar, r_star(re_identchar)])

///|
let re_pfx_id : Re = r_star(r_seq([re_id, r_ch('.')]))

///|
let re_identifier : Re = r_alt([re_id, r_seq([re_pfx_id, re_id])])

///|
/// This misses unicode stuff, and it adds "[" and "]". It's only an
/// approximation of idents - used for detecting whether an underscore is
/// part of an identifier or meant to indicate emphasis.
let re_nonidentchar : Re = r_nset([
  ('A', 'Z'),
  ('a', 'z'),
  ('_', '_'),
  ('[', '['),
  (']', ']'),
  ('\'', '\''),
  ('0', '9'),
  ('@', '@'),
  ('"', '"'),
  ('`', '`'),
])

///|
let re_printing_token : Re = r_star(r_nset([(' ', ' '), ('\t', '\t')]))

///|
let re_thm_token : Re = r_lits([
  "Theorem", "Lemma", "Fact", "Remark", "Corollary", "Proposition", "Property", "Goal",
])

///|
fn kw2(a : String, b : Re) -> Re {
  r_seq([r_lit(a), re_spp, b])
}

///|
let re_prf_token : Re = r_alt([
  kw2("Next", r_lit("Obligation")),
  r_seq([
    r_lit("Proof"),
    r_alt([
      r_seq([re_sps, r_lit(".")]),
      r_seq([re_spp, r_lit("with")]),
      r_seq([re_spp, r_lit("using")]),
    ]),
  ]),
])

///|
/// Approximation of a proof term, if not in the prf_token case (to be
/// checked after prf_token).
let re_immediate_prf_token : Re = r_seq([
  r_lit("Proof"),
  re_sps,
  r_nset([('.', '.'), ('w', 'w'), ('u', 'u')]),
])

///|
let re_def_token : Re = r_alt([
  r_lit("Definition"),
  r_lit("Let"),
  r_seq([r_lit("Let"), re_sps, r_lit("Fixpoint")]),
  r_seq([r_lit("Let"), re_sps, r_lit("CoFixpoint")]),
  r_lits([
    "Class", "SubClass", "Example", "Fixpoint", "Function", "Boxed", "CoFixpoint",
    "Record", "Variant", "Structure", "Scheme",
  ]),
  kw2("Combined", r_lit("Scheme")),
  r_lits(["Inductive", "CoInductive", "Equations", "Instance"]),
  kw2("Existing", r_lits(["Instance", "Instances", "Class"])),
  kw2("Declare", r_lit("Instance")),
  kw2("Functional", r_lit("Scheme")),
])

///|
let re_decl_token : Re = r_alt([
  r_lits(["Hypothesis", "Hypotheses"]),
  r_seq([r_lit("Parameter"), r_opt(r_ch('s'))]),
  r_seq([r_lit("Axiom"), r_opt(r_ch('s'))]),
  r_lits([
    "Conjecture", "Primitive", "Constraint", "Universe", "Universes", "Register",
  ]),
])

///|
let re_gallina_ext : Re = r_alt([
  r_lit("Module"),
  kw2("Include", r_lit("Type")),
  r_lit("Include"),
  kw2("Declare", r_lit("Module")),
  r_lits(["Transparent", "Opaque"]),
  kw2("Typeclasses", r_lit("Transparent")),
  kw2("Typeclasses", r_lit("Opaque")),
  r_lits(["Canonical", "Coercion", "Identity", "Implicit"]),
  kw2("Tactic", r_lit("Notation")),
  r_lits(["Section", "Context"]),
  r_seq([r_lit("Variable"), r_opt(r_ch('s'))]),
  r_lits(["Hypothesis", "Hypotheses"]),
  r_lit("End"),
])

///|
let re_notation_kw : Re = r_alt([
  r_lit("Notation"),
  r_lit("Infix"),
  kw2("Reserved", r_lit("Notation")),
  kw2("Reserved", r_lit("Infix")),
  kw2("Number", r_lit("Notation")),
  kw2("String", r_lit("Notation")),
  kw2("Enable", r_lit("Notation")),
  kw2("Disable", r_lit("Notation")),
])

///|
let re_commands : Re = r_alt([
  r_lits([
    "Pwd", "Cd", "Drop", "ProtectedLoop", "Quit", "Restart", "Load", "Add",
  ]),
  kw2("Remove", r_lit("Loadpath")),
  r_lits([
    "Print", "Inspect", "About", "SearchAbout", "SearchPattern", "SearchRewrite",
    "Search", "Locate", "Eval", "Reset", "Check", "Type", "Section", "Chapter",
  ]),
  r_seq([r_lit("Variable"), r_opt(r_ch('s'))]),
  r_lits(["Hypothesis", "Hypotheses"]),
  r_lit("End"),
])

///|
let re_end_kw : Re = r_alt([
  re_immediate_prf_token,
  r_lits(["Qed", "Defined", "Save", "Admitted", "Abort"]),
])

///|
let re_extraction : Re = r_alt([
  r_lit("Extraction"),
  kw2("Recursive", r_lit("Extraction")),
  r_lit("Extract"),
])

///|
let re_gallina_kw : Re = r_alt([
  re_thm_token, re_def_token, re_decl_token, re_gallina_ext, re_commands, re_extraction,
])

///|
let re_legacy_attr_kw : Re = r_lits([
  "Local", "Global", "Polymorphic", "Monomorphic", "Cumulative", "NonCumulative",
  "Private",
])

///|
/// [(legacy_attr_kw space+)*]
let re_attrs : Re = r_star(r_seq([re_legacy_attr_kw, re_spp]))

///|
let re_prog_kw : Re = r_alt([
  r_seq([r_lit("Program"), re_spp, re_attrs, re_gallina_kw]),
  r_lit("Obligation"),
  r_lit("Obligations"),
  r_lit("Solve"),
])

///|
let re_hint_kw : Re = r_lits([
  "Extern", "Rewrite", "Resolve", "Immediate", "Transparent", "Opaque", "Unfold",
  "Constructors",
])

///|
let re_set_kw : Re = r_alt([
  kw2("Printing", r_lits(["Coercions", "Universes", "All"])),
  kw2("Implicit", r_lit("Arguments")),
])

///|
let re_gallina_kw_to_hide : Re = r_alt([
  kw2("Implicit", r_lit("Arguments")),
  r_lits([
    "Arguments", "Ltac", "Ltac2", "From", "Require", "Import", "Export", "Load",
  ]),
  kw2("Hint", re_hint_kw),
  kw2("Create", r_lit("HintDb")),
  kw2("Removed", r_lit("Hints")),
  r_lits(["Open", "Close", "Delimit", "Undelimit"]),
  kw2("Declare", r_lit("Scope")),
  kw2("Bind", r_lit("Scope")),
  r_lits(["Format", "Transparent", "Opaque", "Strategy", "Derive"]),
  kw2(
    "Generalizable",
    r_alt([
      kw2("All", r_lit("Variables")),
      kw2("No", r_lit("Variables")),
      r_lit("Variable"),
      r_lit("Variables"),
    ]),
  ),
  kw2("Declare", r_lits(["Morphism", "Step"])),
  r_seq([r_lits(["Set", "Unset"]), re_spp, re_set_kw]),
  r_seq([
    r_lit("Declare"),
    re_spp,
    r_lits(["Left", "Right"]),
    re_spp,
    r_lit("Step"),
  ]),
  kw2("Debug", r_lits(["On", "Off"])),
  r_lit("Collection"),
])

///|
let re_section : Re = r_lits(["*", "**", "***", "****"])

///|
/// ["(*" space* w1 space+ w2 space* "*)" space*] (without the closing
/// part when [close] is false).
fn re_hide_show(w1 : String, w2 : String, close : Bool) -> Re {
  let l = [r_lit("(*"), re_sps, r_lit(w1), re_spp, r_lit(w2), re_sps]
  if close {
    l.push(r_lit("*)"))
    l.push(re_sps)
  }
  r_seq(l)
}

///|
let re_begin_hide : Re = re_hide_show("begin", "hide", true)

///|
let re_end_hide : Re = re_hide_show("end", "hide", true)

///|
let re_begin_show : Re = re_hide_show("begin", "show", true)

///|
let re_end_show : Re = re_hide_show("end", "show", true)

///|
let re_begin_details : Re = re_hide_show("begin", "details", false)

///|
let re_end_details : Re = re_hide_show("end", "details", true)
