// Port of coqpp/coqpp_parse.mly (and the driver coqpp_parser.ml).
//
// The parser is a hand-written recursive-descent parser that accepts the
// same language and builds the same AST as the ocamlyacc grammar. Each
// function below is named after, and documented with, the grammar rule it
// implements. The few places where the LALR grammar needs two tokens of
// lookahead (`symbol: IDENT EQUAL ...`, `ext_token: IDENT LPAREN ...`) peek
// at the second token. As in upstream, a few semantic actions raise
// `Parsing.Parse_error` (`SyntaxError` here).

///|
priv struct Parser {
  lexer : Lexer
  /// Lookahead buffer: tokens with their locations.
  buf : Array[(Token, Loc)]
  /// End of the last consumed token.
  mut last_end : LexPos
}

///|
fn Parser::fill(self : Parser, n : Int32) -> Unit raise CoqppError {
  while self.buf.length() <= n {
    let t = self.lexer.token()
    self.buf.push((t, self.lexer.loc()))
  }
}

///|
fn Parser::peek(self : Parser) -> Token raise CoqppError {
  self.fill(0)
  self.buf[0].0
}

///|
fn Parser::peek2(self : Parser) -> Token raise CoqppError {
  self.fill(1)
  self.buf[1].0
}

///|
fn Parser::cur_loc(self : Parser) -> Loc raise CoqppError {
  self.fill(0)
  self.buf[0].1
}

///|
fn Parser::next(self : Parser) -> (Token, Loc) raise CoqppError {
  self.fill(0)
  let (t, loc) = self.buf.remove(0)
  self.last_end = loc.loc_end
  (t, loc)
}

///|
fn Parser::error(self : Parser) -> CoqppError raise CoqppError {
  SyntaxError(self.cur_loc())
}

///|
fn Parser::expect(self : Parser, t : Token) -> Unit raise CoqppError {
  if self.peek() == t {
    ignore(self.next())
  } else {
    raise self.error()
  }
}

///|
fn Parser::accept(self : Parser, t : Token) -> Bool raise CoqppError {
  if self.peek() == t {
    ignore(self.next())
    true
  } else {
    false
  }
}

///|
fn Parser::ident(self : Parser) -> String raise CoqppError {
  match self.peek() {
    IDENT(s) => {
      ignore(self.next())
      s
    }
    _ => raise self.error()
  }
}

///|
fn Parser::string(self : Parser) -> String raise CoqppError {
  match self.peek() {
    STRING(s) => {
      ignore(self.next())
      s
    }
    _ => raise self.error()
  }
}

///|
fn Parser::code(self : Parser) -> Code raise CoqppError {
  match self.peek() {
    CODE(c) => {
      ignore(self.next())
      c
    }
    _ => raise self.error()
  }
}

///|
fn is_qualid_or_ident(t : Token) -> Bool {
  t is (QUALID(_) | IDENT(_))
}

///|
/// `qualid_or_ident: QUALID | IDENT`, with the location of the token.
fn Parser::qualid_or_ident_loc(self : Parser) -> (String, Loc) raise CoqppError {
  match self.next() {
    (QUALID(s) | IDENT(s), loc) => (s, loc)
    (tok, loc) => {
      self.buf.insert(0, (tok, loc))
      raise self.error()
    }
  }
}

///|
fn Parser::qualid_or_ident(self : Parser) -> String raise CoqppError {
  self.qualid_or_ident_loc().0
}

// ---------------------------------------------------------------------------
// Helpers of the parser header
// ---------------------------------------------------------------------------

///|
fn starts(s : String, pat : String) -> String? {
  if s.has_prefix(pat) {
    Some(s.unsafe_substring(start=pat.length(), end=s.length()))
  } else {
    None
  }
}

///|
fn ends(s : String, pat : String) -> String? {
  if s.has_suffix(pat) {
    Some(s.unsafe_substring(start=0, end=s.length() - pat.length()))
  } else {
    None
  }
}

///|
fn between(s : String, pat1 : String, pat2 : String) -> String? {
  match starts(s, pat1) {
    None => None
    Some(s) => ends(s, pat2)
  }
}

///|
priv enum EntryKind {
  KList1
  KList1Sep
  KList0
  KList0Sep
  KOpt
}

///|
/// `parse_user_entry`: decode `ne_foo_list_sep`-style argument names.
fn parse_user_entry(
  s : String,
  sep : String,
  loc : Loc,
) -> UserSymbol raise CoqppError {
  let table : Array[(String, String, EntryKind)] = [
    ("ne_", "_list", KList1),
    ("ne_", "_list_sep", KList1Sep),
    ("", "_list", KList0),
    ("", "_list_sep", KList0Sep),
    ("", "_opt", KOpt),
  ]
  fn without_sep(sep : String) raise CoqppError {
    if sep != "" {
      raise SyntaxError(loc)
    }
  }

  fn parse(s : String, sep : String, i : Int32) -> UserSymbol raise CoqppError {
    if i >= table.length() {
      without_sep(sep)
      match starts(s, "tactic") {
        Some("0" | "1" | "2" | "3" | "4" | "5" as n) =>
          Uentryl("tactic", n.get_char(0).unwrap().to_int() - '0'.to_int())
        _ => Uentry(s)
      }
    } else {
      let (pat1, pat2, k) = table[i]
      match between(s, pat1, pat2) {
        None => parse(s, sep, i + 1)
        Some(s) => {
          let r = parse(s, "", 0)
          match k {
            KList1 => {
              without_sep(sep)
              Ulist1(r)
            }
            KList1Sep => Ulist1sep(r, sep)
            KList0 => {
              without_sep(sep)
              Ulist0(r)
            }
            KList0Sep => Ulist0sep(r, sep)
            KOpt => {
              without_sep(sep)
              Uopt(r)
            }
          }
        }
      }
    }
  }

  parse(s, sep, 0)
}

// ---------------------------------------------------------------------------
// Grammar
// ---------------------------------------------------------------------------

///|
/// `file: nodes EOF`
fn Parser::file(self : Parser) -> Array[Node] raise CoqppError {
  let nodes = []
  while self.peek() != EOF {
    nodes.push(self.node())
  }
  nodes
}

///|
/// `node`
fn Parser::node(self : Parser) -> Node raise CoqppError {
  match self.peek() {
    CODE(c) => {
      ignore(self.next())
      Code(c)
    }
    COMMENT(c) => {
      ignore(self.next())
      Comment(c)
    }
    IGNORE => {
      ignore(self.next())
      self.expect(KEYWORDS)
      IgnoreKeywords
    }
    DECLARE => self.declare_plugin()
    GRAMMAR => self.grammar_extend()
    VERNAC =>
      if self.peek2() == ARGUMENT {
        self.argument_extend()
      } else {
        self.vernac_extend()
      }
    TACTIC => self.tactic_extend()
    ARGUMENT => self.argument_extend()
    DOC_GRAMMAR => self.doc_gram()
    _ => raise self.error()
  }
}

///|
/// `declare_plugin: DECLARE PLUGIN STRING | DECLARE GLOBAL PLUGIN`
fn Parser::declare_plugin(self : Parser) -> Node raise CoqppError {
  self.expect(DECLARE)
  if self.accept(PLUGIN) {
    DeclarePlugin(Some(self.string()))
  } else {
    self.expect(GLOBAL)
    self.expect(PLUGIN)
    DeclarePlugin(None)
  }
}

///|
/// `grammar_extend: GRAMMAR EXTEND qualid_or_ident globals gram_entries END`
fn Parser::grammar_extend(self : Parser) -> Node raise CoqppError {
  self.expect(GRAMMAR)
  self.expect(EXTEND)
  let name = self.qualid_or_ident()
  let globals = self.globals()
  let entries = self.gram_entries()
  self.expect(END)
  GramExt({
    gramext_name: name,
    gramext_globals: globals,
    gramext_entries: entries,
  })
}

///|
/// `argument_extend`
fn Parser::argument_extend(self : Parser) -> Node raise CoqppError {
  if self.accept(VERNAC) {
    self.expect(ARGUMENT)
    self.expect(EXTEND)
    let name = self.ident()
    let printer = self.by_opt(PRINTED)
    let rules = self.tactic_rules()
    self.expect(END)
    return VernacArgumentExt({
      vernacargext_name: name,
      vernacargext_printer: printer,
      vernacargext_rules: rules,
    })
  }
  self.expect(ARGUMENT)
  self.expect(EXTEND)
  let name = self.ident()
  let typ = if self.accept(TYPED) {
    self.expect(AS)
    Some(self.argtype())
  } else {
    None
  }
  let tprinter = self.by_opt(PRINTED)
  let interp = self.by_opt(INTERPRETED)
  let glob = self.by_opt(GLOBALIZED)
  let subst = self.by_opt(SUBSTITUTED)
  let rprinter = self.by_opt(RAW_PRINTED)
  let gprinter = self.by_opt(GLOB_PRINTED)
  let rules = self.tactic_rules()
  self.expect(END)
  ArgumentExt({
    argext_name: name,
    argext_rules: rules,
    argext_rprinter: rprinter,
    argext_gprinter: gprinter,
    argext_tprinter: tprinter,
    argext_interp: interp,
    argext_glob: glob,
    argext_subst: subst,
    argext_type: typ,
  })
}

///|
/// `printed_opt`, `raw_printed_opt`, `glob_printed_opt`, `interpreted_opt`,
/// `globalized_opt`, `substituted_opt`: `| KW BY CODE`.
fn Parser::by_opt(self : Parser, kw : Token) -> Code? raise CoqppError {
  if self.accept(kw) {
    self.expect(BY)
    Some(self.code())
  } else {
    None
  }
}

///|
/// `argtype: IDENT | argtype IDENT | LPAREN argtype STAR argtype RPAREN`
fn Parser::argtype(self : Parser) -> ArgumentType raise CoqppError {
  let mut t = match self.peek() {
    IDENT(s) => {
      ignore(self.next())
      ExtraArgType(s)
    }
    LPAREN => {
      ignore(self.next())
      let t1 = self.argtype()
      self.expect(STAR)
      let t2 = self.argtype()
      self.expect(RPAREN)
      PairArgType(t1, t2)
    }
    _ => raise self.error()
  }
  while self.peek() is IDENT(s) {
    let loc = self.cur_loc()
    ignore(self.next())
    t = match s {
      "list" => ListArgType(t)
      "option" => OptArgType(t)
      _ => raise SyntaxError(loc)
    }
  }
  t
}

///|
/// `vernac_extend: VERNAC vernac_entry EXTEND IDENT vernac_classifier
/// vernac_state vernac_rules END`
fn Parser::vernac_extend(self : Parser) -> Node raise CoqppError {
  self.expect(VERNAC)
  let entry = match self.peek() {
    COMMAND => {
      ignore(self.next())
      None
    }
    CODE(c) => {
      ignore(self.next())
      Some(c)
    }
    _ => raise self.error()
  }
  self.expect(EXTEND)
  let name = self.ident()
  let classif = if self.accept(CLASSIFIED) {
    match self.peek() {
      BY => {
        ignore(self.next())
        ClassifCode(self.code())
      }
      AS => {
        ignore(self.next())
        ClassifName(self.ident())
      }
      _ => raise self.error()
    }
  } else {
    ClassifDefault
  }
  let state = if self.accept(STATE) { Some(self.ident()) } else { None }
  // vernac_rules: one or more vernac_rule
  let rules = [self.vernac_rule()]
  while self.peek() == PIPE {
    rules.push(self.vernac_rule())
  }
  self.expect(END)
  VernacExt({
    vernacext_name: name,
    vernacext_entry: entry,
    vernacext_class: classif,
    vernacext_state: state,
    vernacext_rules: rules,
  })
}

///|
/// `vernac_rule: PIPE vernac_attributes_opt rule_state LBRACKET ext_tokens
/// RBRACKET rule_deprecation rule_classifier synterp_fun ARROW CODE`
fn Parser::vernac_rule(self : Parser) -> VernacRule raise CoqppError {
  self.expect(PIPE)
  let atts = if self.accept(HASHBRACKET) {
    let atts = self.vernac_attributes()
    self.expect(RBRACKET)
    Some(atts)
  } else {
    None
  }
  let state = if self.accept(BANGBRACKET) {
    let s = self.ident()
    self.expect(RBRACKET)
    Some(s)
  } else {
    None
  }
  self.expect(LBRACKET)
  let toks = self.ext_tokens()
  self.expect(RBRACKET)
  let depr = self.accept(DEPRECATED)
  let classif = if self.accept(FUN) { Some(self.code()) } else { None }
  let synterp = if self.accept(SYNTERP) {
    self.expect(AS)
    let id = self.ident()
    Some((id, self.code()))
  } else {
    None
  }
  self.expect(ARROW)
  let body = self.code()
  {
    vernac_atts: atts,
    vernac_state: state,
    vernac_toks: toks,
    vernac_depr: depr,
    vernac_class: classif,
    vernac_synterp: synterp,
    vernac_body: body,
  }
}

///|
/// `vernac_attributes: vernac_attribute | vernac_attribute SEMICOLON
/// | vernac_attribute SEMICOLON vernac_attributes`
fn Parser::vernac_attributes(
  self : Parser,
) -> Array[(String, Code)] raise CoqppError {
  let atts = [self.vernac_attribute()]
  while self.accept(SEMICOLON) && is_qualid_or_ident(self.peek()) {
    atts.push(self.vernac_attribute())
  }
  atts
}

///|
/// `vernac_attribute: qualid_or_ident EQUAL qualid_or_ident
/// | qualid_or_ident`
fn Parser::vernac_attribute(self : Parser) -> (String, Code) raise CoqppError {
  let (x, xloc) = self.qualid_or_ident_loc()
  if self.accept(EQUAL) {
    let (y, yloc) = self.qualid_or_ident_loc()
    (x, { code: y, loc: Some(yloc), })
  } else {
    (x, { code: x, loc: Some(xloc), })
  }
}

///|
/// `tactic_extend: TACTIC EXTEND IDENT tactic_deprecated tactic_level
/// tactic_rules END`
fn Parser::tactic_extend(self : Parser) -> Node raise CoqppError {
  self.expect(TACTIC)
  self.expect(EXTEND)
  let name = self.ident()
  let depr = match self.peek() {
    DEPRECATED => {
      ignore(self.next())
      Some(Depr(self.code()))
    }
    WARN => {
      ignore(self.next())
      Some(Warn(self.code()))
    }
    _ => None
  }
  let level = if self.accept(LEVEL) {
    match self.next() {
      (INT(i), _) => Some(i)
      (tok, loc) => {
        self.buf.insert(0, (tok, loc))
        raise self.error()
      }
    }
  } else {
    None
  }
  let rules = self.tactic_rules()
  self.expect(END)
  TacticExt({
    tacext_name: name,
    tacext_deprecated: depr,
    tacext_level: level,
    tacext_rules: rules,
  })
}

///|
/// `tactic_rules: | tactic_rule tactic_rules`
/// `tactic_rule: PIPE LBRACKET ext_tokens RBRACKET ARROW CODE`
fn Parser::tactic_rules(self : Parser) -> Array[TacticRule] raise CoqppError {
  let rules = []
  while self.accept(PIPE) {
    self.expect(LBRACKET)
    let toks = self.ext_tokens()
    self.expect(RBRACKET)
    self.expect(ARROW)
    let body = self.code()
    rules.push({ tac_toks: toks, tac_body: body, })
  }
  rules
}

///|
/// `ext_tokens: | ext_token ext_tokens`
fn Parser::ext_tokens(self : Parser) -> Array[ExtToken] raise CoqppError {
  let toks = []
  while self.peek() is (STRING(_) | IDENT(_)) {
    toks.push(self.ext_token())
  }
  toks
}

///|
/// `ext_token: STRING | IDENT | IDENT LPAREN IDENT RPAREN
/// | IDENT LPAREN IDENT COMMA STRING RPAREN`
fn Parser::ext_token(self : Parser) -> ExtToken raise CoqppError {
  match self.next() {
    (STRING(s), _) => ExtTerminal(s)
    (IDENT(e), loc) =>
      if self.accept(LPAREN) {
        let id = self.ident()
        if self.accept(COMMA) {
          let sep = self.string()
          let eloc = self.cur_loc()
          self.expect(RPAREN)
          ExtNonTerminal(parse_user_entry(e, sep, eloc), TokName(id))
        } else {
          let eloc = self.cur_loc()
          self.expect(RPAREN)
          ExtNonTerminal(parse_user_entry(e, "", eloc), TokName(id))
        }
      } else {
        ExtNonTerminal(parse_user_entry(e, "", loc), TokNone)
      }
    (tok, loc) => {
      self.buf.insert(0, (tok, loc))
      raise self.error()
    }
  }
}

///|
/// `globals: | GLOBAL COLON idents SEMICOLON`
fn Parser::globals(self : Parser) -> Array[String] raise CoqppError {
  let ids = []
  if self.accept(GLOBAL) {
    self.expect(COLON)
    while is_qualid_or_ident(self.peek()) {
      ids.push(self.qualid_or_ident())
    }
    self.expect(SEMICOLON)
  }
  ids
}

///|
/// `gram_entries: | gram_entry gram_entries`
fn Parser::gram_entries(self : Parser) -> Array[GrammarEntry] raise CoqppError {
  let entries = []
  while is_qualid_or_ident(self.peek()) {
    entries.push(self.gram_entry())
  }
  entries
}

///|
/// `gram_entry: qualid_or_ident COLON reuse LBRACKET LBRACKET rules_opt
/// RBRACKET RBRACKET SEMICOLON | qualid_or_ident COLON position_opt
/// LBRACKET levels RBRACKET SEMICOLON`
fn Parser::gram_entry(self : Parser) -> GrammarEntry raise CoqppError {
  let name = self.qualid_or_ident()
  self.expect(COLON)
  match self.peek() {
    TOP | LEVEL => {
      let reuse = if self.accept(TOP) {
        None
      } else {
        self.expect(LEVEL)
        Some(self.string())
      }
      self.expect(LBRACKET)
      self.expect(LBRACKET)
      let rules = self.rules_opt()
      self.expect(RBRACKET)
      self.expect(RBRACKET)
      self.expect(SEMICOLON)
      { gentry_name: name, gentry_rules: GDataReuse(reuse, rules), }
    }
    _ => {
      let pos = self.position_opt()
      self.expect(LBRACKET)
      let levels = [self.level()]
      while self.accept(PIPE) {
        levels.push(self.level())
      }
      self.expect(RBRACKET)
      self.expect(SEMICOLON)
      { gentry_name: name, gentry_rules: GDataFresh(pos, levels), }
    }
  }
}

///|
/// `position_opt: | position`
/// `position: FIRST | LAST | BEFORE STRING | AFTER STRING`
fn Parser::position_opt(self : Parser) -> Position? raise CoqppError {
  match self.peek() {
    FIRST => {
      ignore(self.next())
      Some(First)
    }
    LAST => {
      ignore(self.next())
      Some(Last)
    }
    BEFORE => {
      ignore(self.next())
      Some(Before(self.string()))
    }
    AFTER => {
      ignore(self.next())
      Some(After(self.string()))
    }
    _ => None
  }
}

///|
/// `level: string_opt assoc_opt LBRACKET rules_opt RBRACKET`
fn Parser::level(self : Parser) -> GramRule raise CoqppError {
  let label = match self.peek() {
    STRING(s) => {
      ignore(self.next())
      Some(s)
    }
    _ => None
  }
  let assoc = match self.peek() {
    LEFTA => Some(LeftA)
    RIGHTA => Some(RightA)
    NONA => Some(NonA)
    BOTHA => Some(BothA)
    _ => None
  }
  if assoc is Some(_) {
    ignore(self.next())
  }
  self.expect(LBRACKET)
  let prods = self.rules_opt()
  self.expect(RBRACKET)
  { grule_label: label, grule_assoc: assoc, grule_prods: prods, }
}

///|
/// `rules_opt: | rules`
fn Parser::rules_opt(self : Parser) -> Array[GramProd] raise CoqppError {
  if self.peek() == RBRACKET {
    []
  } else {
    self.rules()
  }
}

///|
/// `rules: rule | rule PIPE rules`
fn Parser::rules(self : Parser) -> Array[GramProd] raise CoqppError {
  let rules = [self.rule()]
  while self.accept(PIPE) {
    rules.push(self.rule())
  }
  rules
}

///|
/// `rule: symbols_opt ARROW CODE`
/// `symbols_opt: | symbols`
/// `symbols: symbol | symbol SEMICOLON symbols`
fn Parser::rule(self : Parser) -> GramProd raise CoqppError {
  let symbs = []
  if self.peek() != ARROW {
    symbs.push(self.symbol())
    while self.accept(SEMICOLON) {
      symbs.push(self.symbol())
    }
  }
  self.expect(ARROW)
  let body = self.code()
  { gprod_symbs: symbs, gprod_body: body, }
}

///|
/// `symbol: IDENT EQUAL gram_tokens | gram_tokens`
fn Parser::symbol(
  self : Parser,
) -> (String?, Array[GramSymbol]) raise CoqppError {
  match (self.peek(), self.peek2()) {
    (IDENT(id), EQUAL) => {
      ignore(self.next())
      ignore(self.next())
      (Some(id), self.gram_tokens())
    }
    _ => (None, self.gram_tokens())
  }
}

///|
fn starts_gram_token(t : Token) -> Bool {
  t is (QUALID(_) | IDENT(_) | LPAREN | LBRACKET | STRING(_))
}

///|
/// `gram_tokens: gram_token | gram_token gram_tokens`
fn Parser::gram_tokens(self : Parser) -> Array[GramSymbol] raise CoqppError {
  let toks = [self.gram_token()]
  while starts_gram_token(self.peek()) {
    toks.push(self.gram_token())
  }
  toks
}

///|
/// `gram_token: qualid_or_ident | qualid_or_ident LEVEL STRING
/// | LPAREN gram_tokens RPAREN | LBRACKET rules RBRACKET | STRING`
fn Parser::gram_token(self : Parser) -> GramSymbol raise CoqppError {
  match self.peek() {
    QUALID(_) | IDENT(_) => {
      let q = self.qualid_or_ident()
      if self.accept(LEVEL) {
        GSymbQualid(q, Some(self.string()))
      } else {
        GSymbQualid(q, None)
      }
    }
    LPAREN => {
      ignore(self.next())
      let toks = self.gram_tokens()
      self.expect(RPAREN)
      GSymbParen(toks)
    }
    LBRACKET => {
      ignore(self.next())
      let rules = self.rules()
      self.expect(RBRACKET)
      GSymbProd(rules)
    }
    STRING(s) => {
      ignore(self.next())
      GSymbString(s)
    }
    _ => raise self.error()
  }
}

///|
/// `doc_gram: DOC_GRAMMAR doc_gram_entries`
fn Parser::doc_gram(self : Parser) -> Node raise CoqppError {
  self.expect(DOC_GRAMMAR)
  let entries = []
  while is_qualid_or_ident(self.peek()) {
    entries.push(self.doc_gram_entry())
  }
  GramExt({ gramext_name: "", gramext_globals: [], gramext_entries: entries, })
}

///|
/// `doc_gram_entry: qualid_or_ident COLON LBRACKET PIPE doc_gram_rules
/// RBRACKET | qualid_or_ident COLON LBRACKET RBRACKET`
fn Parser::doc_gram_entry(self : Parser) -> GrammarEntry raise CoqppError {
  let name = self.qualid_or_ident()
  self.expect(COLON)
  self.expect(LBRACKET)
  let prods = if self.accept(RBRACKET) {
    []
  } else {
    self.expect(PIPE)
    let rules = self.doc_gram_rules()
    self.expect(RBRACKET)
    rules
  }
  {
    gentry_name: name,
    gentry_rules: GDataFresh(None, [
      { grule_label: None, grule_assoc: None, grule_prods: prods, },
    ]),
  }
}

///|
/// `doc_gram_rules: doc_gram_rule | doc_gram_rule PIPE doc_gram_rules`
fn Parser::doc_gram_rules(self : Parser) -> Array[GramProd] raise CoqppError {
  let rules = [self.doc_gram_rule()]
  while self.accept(PIPE) {
    rules.push(self.doc_gram_rule())
  }
  rules
}

///|
fn starts_doc_gram_token(t : Token) -> Bool {
  t is (QUALID(_) | IDENT(_) | LPAREN | LBRACKET | STRING(_))
}

///|
/// `doc_gram_rule: doc_gram_symbols_opt` (the location of the symbols is
/// stored in the dummy code of the production).
/// `doc_gram_symbols_opt: | doc_gram_symbols | doc_gram_symbols SEMICOLON`
/// `doc_gram_symbols: doc_gram_symbol | doc_gram_symbols SEMICOLON
/// doc_gram_symbol`
fn Parser::doc_gram_rule(self : Parser) -> GramProd raise CoqppError {
  let start = self.cur_loc()
  let mut last = start
  let symbs = []
  if starts_doc_gram_token(self.peek()) {
    symbs.push(self.doc_gram_symbol())
    last = self.last_loc(start)
    while self.peek() == SEMICOLON {
      ignore(self.next())
      last = self.last_loc(start)
      if !starts_doc_gram_token(self.peek()) {
        // trailing semicolon
        break
      }
      symbs.push(self.doc_gram_symbol())
      last = self.last_loc(start)
    }
  }
  let loc = if symbs.is_empty() {
    { loc_start: start.loc_start, loc_end: start.loc_start, }
  } else {
    { loc_start: start.loc_start, loc_end: last.loc_end, }
  }
  { gprod_symbs: symbs, gprod_body: { code: "", loc: Some(loc), }, }
}

///|
/// The location from the start of `start` to the end of the last consumed
/// token.
fn Parser::last_loc(self : Parser, start : Loc) -> Loc {
  { loc_start: start.loc_start, loc_end: self.last_end, }
}

///|
/// `doc_gram_symbol: IDENT EQUAL doc_gram_gram_tokens
/// | doc_gram_gram_tokens`
fn Parser::doc_gram_symbol(
  self : Parser,
) -> (String?, Array[GramSymbol]) raise CoqppError {
  match (self.peek(), self.peek2()) {
    (IDENT(id), EQUAL) => {
      ignore(self.next())
      ignore(self.next())
      (Some(id), self.doc_gram_gram_tokens())
    }
    _ => (None, self.doc_gram_gram_tokens())
  }
}

///|
/// `doc_gram_gram_tokens: doc_gram_gram_token | doc_gram_gram_token
/// doc_gram_gram_tokens`
fn Parser::doc_gram_gram_tokens(
  self : Parser,
) -> Array[GramSymbol] raise CoqppError {
  let toks = [self.doc_gram_gram_token()]
  while starts_doc_gram_token(self.peek()) {
    toks.push(self.doc_gram_gram_token())
  }
  toks
}

///|
/// `doc_gram_gram_token: qualid_or_ident | LPAREN doc_gram_gram_tokens
/// RPAREN | LBRACKET doc_gram_rules RBRACKET | STRING`
fn Parser::doc_gram_gram_token(self : Parser) -> GramSymbol raise CoqppError {
  match self.peek() {
    QUALID(_) | IDENT(_) => GSymbQualid(self.qualid_or_ident(), None)
    LPAREN => {
      ignore(self.next())
      let toks = self.doc_gram_gram_tokens()
      self.expect(RPAREN)
      GSymbParen(toks)
    }
    LBRACKET => {
      ignore(self.next())
      let rules = self.doc_gram_rules()
      self.expect(RBRACKET)
      GSymbProd(rules)
    }
    STRING(s) => {
      ignore(self.next())
      GSymbString(s)
    }
    _ => raise self.error()
  }
}

///|
/// `Coqpp_parser.parse_file` on the contents `src` of the file `fname`.
pub fn parse_string(
  src : String,
  fname~ : String = "",
) -> Array[Node] raise CoqppError {
  let lexer = Lexer::new(src, fname~)
  let p = { lexer, buf: [], last_end: lexer.loc().loc_end, }
  p.file()
}
