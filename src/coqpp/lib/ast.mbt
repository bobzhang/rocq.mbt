// Port of coqpp/coqpp_ast.mli: the abstract syntax of `.mlg` files.
//
// The only difference with upstream is that code blocks (`Code`) contain
// MoonBit source text instead of OCaml source text.

///|
/// `Lexing.position`: a point in a source file. `cnum` and `bol` count
/// characters (Unicode code points) from the start of the file.
#derive(Eq, Debug)
pub(all) struct LexPos {
  fname : String
  lnum : Int32
  bol : Int32
  cnum : Int32
}

///|
#derive(Eq, Debug)
pub(all) struct Loc {
  loc_start : LexPos
  loc_end : LexPos
}

///|
/// A `{ ... }` block of MoonBit code, without the enclosing braces.
#derive(Eq, Debug)
pub(all) struct Code {
  code : String
  loc : Loc?
}

///|
#derive(Eq, Debug)
pub(all) enum UserSymbol {
  Ulist1(UserSymbol)
  Ulist1sep(UserSymbol, String)
  Ulist0(UserSymbol)
  Ulist0sep(UserSymbol, String)
  Uopt(UserSymbol)
  Uentry(String)
  Uentryl(String, Int32)
}

///|
#derive(Eq, Debug)
pub(all) enum TokenData {
  TokNone
  TokName(String)
}

///|
#derive(Eq, Debug)
pub(all) enum ExtToken {
  ExtTerminal(String)
  ExtNonTerminal(UserSymbol, TokenData)
}

///|
#derive(Eq, Debug)
pub(all) struct TacticRule {
  tac_toks : Array[ExtToken]
  tac_body : Code
}

///|
/// `Coqpp_ast.position` (a grammar level position).
#derive(Eq, Debug)
pub(all) enum Position {
  First
  Last
  Before(String)
  After(String)
}

///|
#derive(Eq, Debug)
pub(all) enum Assoc {
  LeftA
  RightA
  NonA
  BothA
}

///|
#derive(Eq, Debug)
pub(all) enum GramSymbol {
  GSymbString(String)
  GSymbQualid(String, String?)
  GSymbParen(Array[GramSymbol])
  GSymbProd(Array[GramProd])
}

///|
#derive(Eq, Debug)
pub(all) struct GramProd {
  gprod_symbs : Array[(String?, Array[GramSymbol])]
  gprod_body : Code
}

///|
#derive(Eq, Debug)
pub(all) enum Symb {
  SymbToken(String, String?)
  SymbEntry(String, String?)
  SymbSelf
  SymbNext
  SymbList0(Symb, Symb?)
  SymbList1(Symb, Symb?)
  SymbOpt(Symb)
  SymbRules(Array[(Array[(String?, Symb)], Code)])
  /// Not used by GRAMMAR EXTEND: a verbatim MoonBit expression.
  SymbQuote(String)
}

///|
#derive(Eq, Debug)
pub(all) struct GramRule {
  grule_label : String?
  grule_assoc : Assoc?
  grule_prods : Array[GramProd]
}

///|
#derive(Eq, Debug)
pub(all) enum GrammarRules {
  GDataFresh(Position?, Array[GramRule])
  GDataReuse(String?, Array[GramProd])
}

///|
#derive(Eq, Debug)
pub(all) struct GrammarEntry {
  gentry_name : String
  gentry_rules : GrammarRules
}

///|
#derive(Eq, Debug)
pub(all) struct GrammarExt {
  gramext_name : String
  gramext_globals : Array[String]
  gramext_entries : Array[GrammarEntry]
}

///|
#derive(Eq, Debug)
pub(all) enum TacextDepr {
  Depr(Code)
  Warn(Code)
}

///|
#derive(Eq, Debug)
pub(all) struct TacticExt {
  tacext_name : String
  tacext_level : Int32?
  tacext_deprecated : TacextDepr?
  tacext_rules : Array[TacticRule]
}

///|
#derive(Eq, Debug)
pub(all) enum Classification {
  ClassifDefault
  ClassifCode(Code)
  ClassifName(String)
}

///|
#derive(Eq, Debug)
pub(all) struct VernacRule {
  vernac_atts : Array[(String, Code)]?
  vernac_state : String?
  vernac_toks : Array[ExtToken]
  vernac_class : Code?
  vernac_depr : Bool
  vernac_body : Code
  vernac_synterp : (String, Code)?
}

///|
#derive(Eq, Debug)
pub(all) struct VernacExt {
  vernacext_name : String
  vernacext_entry : Code?
  vernacext_class : Classification
  vernacext_state : String?
  vernacext_rules : Array[VernacRule]
}

///|
#derive(Eq, Debug)
pub(all) struct VernacArgumentExt {
  vernacargext_name : String
  vernacargext_printer : Code?
  vernacargext_rules : Array[TacticRule]
}

///|
#derive(Eq, Debug)
pub(all) enum ArgumentType {
  ListArgType(ArgumentType)
  OptArgType(ArgumentType)
  PairArgType(ArgumentType, ArgumentType)
  ExtraArgType(String)
}

///|
#derive(Eq, Debug)
pub(all) struct ArgumentExt {
  argext_name : String
  argext_rules : Array[TacticRule]
  argext_type : ArgumentType?
  argext_interp : Code?
  argext_glob : Code?
  argext_subst : Code?
  argext_rprinter : Code?
  argext_gprinter : Code?
  argext_tprinter : Code?
}

///|
#derive(Eq, Debug)
pub(all) enum Node {
  Code(Code)
  Comment(String)
  DeclarePlugin(String?)
  GramExt(GrammarExt)
  VernacExt(VernacExt)
  VernacArgumentExt(VernacArgumentExt)
  TacticExt(TacticExt)
  ArgumentExt(ArgumentExt)
  IgnoreKeywords
}

///|
/// Errors of the preprocessor. They correspond to the OCaml exceptions
/// `Coqpp_lex.Lex_error`, `Parsing.Parse_error`, the `fatal` function of
/// coqpp_main.ml (which prints `Error: msg` and exits with code 1), and
/// uncaught `Failure` exceptions.
pub suberror CoqppError {
  LexError(Loc, String)
  SyntaxError(Loc)
  Fatal(String)
  Failure(String)
}

///|
/// `Coqpp_parser.pr_loc`.
pub fn pr_loc(loc : Loc) -> String {
  let file = loc.loc_start.fname
  let line = loc.loc_start.lnum
  let bpos = loc.loc_start.cnum - loc.loc_start.bol
  let epos = loc.loc_end.cnum - loc.loc_start.bol
  "File \"\{file}\", line \{line}, characters \{bpos}-\{epos}:"
}

///|
/// The message printed by the coqpp executable for an error, and its exit
/// code (OCaml exits with code 2 on an uncaught exception).
pub fn CoqppError::report(self : CoqppError) -> (String, Int32) {
  match self {
    LexError(loc, msg) => ("\{pr_loc(loc)}\nError: \{msg}", 1)
    SyntaxError(loc) => ("\{pr_loc(loc)}\nError: syntax error", 1)
    Fatal(msg) => ("Error: \{msg}", 1)
    Failure(msg) => ("Fatal error: exception Failure(\{msg.escape()})", 2)
  }
}
