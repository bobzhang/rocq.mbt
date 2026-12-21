// Port of coqpp/coqpp_main.ml: the code generator, emitting MoonBit.
//
// ===========================================================================
// The emitted API
// ===========================================================================
//
// coqpp turns `.mlg` extension blocks into calls to the grammar, vernacular
// and tactic extension APIs of Rocq. The OCaml code it emits refers to
// modules such as `Procq`, `Vernacextend` or `Tacentries`; the MoonBit code
// emitted here refers to their MoonBit counterparts, which (except gramlib)
// do not exist yet. This header fixes the naming convention those ports must
// follow.
//
// 1. Module paths. Each OCaml module used by the generated code is mapped
//    to a MoonBit prefix (`Config.api`, overridable on the command line with
//    `--api Module=prefix`). By default OCaml modules become namespace types
//    (`pub enum Procq {}`) of the package porting the directory that holds
//    them:
//
//      Procq        -> @parsing.Procq::      Tok          -> @parsing.Tok::
//      Extend       -> @parsing.Extend::     CLexer       -> @parsing.CLexer::
//      NumTok       -> @interp.NumTok::      Genarg       -> @pretyping.Genarg::
//      Geninterp    -> @pretyping.Geninterp:: Pp          -> @lib.
//      Egramml      -> @vernac.Egramml::     Vernacextend -> @vernac.Vernacextend::
//      Vernactypes  -> @vernac.Vernactypes:: Attributes   -> @vernac.Attributes::
//      Tacentries   -> @ltac.Tacentries::    Gramlib      -> @gramlib.
//
//    Code generated into the package that defines one of these modules
//    uses `--api Procq=Procq::` (no package alias).
//
// 2. Names. An OCaml value `M.Sub.name` becomes `M::sub_name` (snake case,
//    submodules flattened into the function name: `Procq.Entry.make` is
//    `Procq::entry_make`, `Procq.Symbol.token` is `Procq::symbol_token`).
//    OCaml constructors become smart constructors in snake case
//    (`Vernacextend.TyTerminal` is `Vernacextend::ty_terminal`,
//    `Tok.PKEYWORD` is `Tok::pkeyword`, `Extend.TUlist1sep` is
//    `Extend::tulist1sep`). Module-level OCaml values become zero-argument
//    functions (`Vernacextend.classify_as_query` is
//    `Vernacextend::classify_as_query()`). Records built by coqpp become
//    smart constructors with labelled arguments (`Vernacextend::
//    vernac_argument(arg_parsing=.., arg_printer=..)`, `Tacentries::
//    tactic_argument(arg_parsing=.., arg_tag=.., ...)`). OCaml's
//    `Attributes.Notations.(++)` is `Attributes::combine`.
//    The gramlib enums are used directly: `@gramlib.Position::First`,
//    `@gramlib.GAssoc::LeftA`.
//
// 3. Arguments. Labelled `~l:v` arguments become MoonBit labelled arguments
//    `l=v`; optional `?l:v` ones become `l?=v`.
//
// 4. Closures. OCaml closures written by coqpp become *curried* MoonBit
//    lambdas, one parameter per OCaml parameter: `fun x _ y loc -> body`
//    is `(x) => (_) => (y) => (loc) => { body }`; labelled parameters become
//    ordinary ones (`fun ~atts -> e` is `(atts) => e`) and `fun () -> e` is
//    `() => e`. Currying is what makes the generated code typable without
//    GADTs: the target APIs are expected to encode OCaml's typed rule
//    builders with generic types whose action type grows one arrow per
//    symbol, e.g.
//
//      fn[S, R] Procq::rule_stop() -> Rule[S, (Loc) -> R raise, R]
//      fn[S, A, R, B] Procq::rule_next(Rule[S, A, R], Symbol[S, B])
//        -> Rule[S, (B) -> A raise, R]
//      fn[S, A] Procq::production_make(Rule[S, A, S], A) -> Production[S]
//      fn[A, R] Procq::rules_make(Rule[Unit, A, R], A) -> Rules[R]
//      fn[S] Procq::symbol_self() -> Symbol[S, S]
//      fn[S, T] Procq::symbol_nterm(Entry[T]) -> Symbol[S, T]
//
//    (S is the type of the entry being extended, needed for SELF/NEXT;
//    anonymous rules cannot use SELF, hence the `Unit` self type of
//    `rules_make`, which avoids an unresolved type variable),
//
//    so that MoonBit infers the type of each binder of an action from the
//    corresponding symbol. Such typed builders erase to gramlib's untyped
//    representation (`@gramlib.Production::make_curried(rule, act : Obj)`,
//    with values injected into `Obj` through `@gramlib.Tag`s); the
//    reference implementation used by the end-to-end test is
//    src/coqpp/e2e/procq.mbt.
//
// 5. Code blocks. A `{ ... }` block in expression position is emitted as a
//    MoonBit block `{ ... }` (a lone identifier or path is emitted bare, as
//    `{ x }` would parse as a struct literal). Top-level code blocks are
//    copied verbatim, preceded by a `//# line "file"` comment (MoonBit has
//    no line directives).
//
// 6. Top-level declarations. GRAMMAR/VERNAC/TACTIC EXTEND are side effects
//    (`let () = ...` in OCaml) and become `fn init { ... }` blocks. ARGUMENT
//    EXTEND foo and VERNAC ARGUMENT EXTEND foo define the values `wit_foo`
//    and `foo`; MoonBit requires type annotations on top-level values and
//    coqpp does not know these types, so the `.mlg` file must define (in a
//    code block) the type aliases `Wit_foo` and `Entry_foo` for them.
//
// 7. Qualified identifiers of the `.mlg` layer (entries such as
//    `Prim.ident`, attribute parsers such as `Attributes.polymorphic`) are
//    not MoonBit syntax: `A.B.x` is emitted as `a_b_x` unless a prefix for
//    the module path is given with `--qualid A.B=prefix`, in which case it is
//    `prefix` followed by `x`.
//
// 8. Initialization order. MoonBit runs the `fn init` blocks of the files
//    of a package in an unspecified order, while OCaml runs module
//    initializers in link order; a grammar file that extends an entry
//    defined by another file of the same package (g_constr.mlg extends
//    `Prim.name`, defined in g_prim.mlg) must run after it. With
//    `--init NAME` (`Config::set_init_fn`), the extension blocks of the file
//    are emitted as functions `fn NAME_0() -> Unit`, `fn NAME_1() -> Unit`,
//    ... and `fn NAME() -> Unit` runs them in file order; the package calls
//    the `NAME` functions of its files in link order from one `fn init`.

///|
/// Generator configuration: the MoonBit prefixes of the OCaml modules.
pub struct Config {
  api : Map[String, String]
  qualid : Map[String, String]
  /// When set (`--init NAME`), the side effects of the extension blocks are
  /// emitted as functions `NAME_0`, `NAME_1`, ... called in order by
  /// `fn NAME()`, instead of `fn init` blocks (see 8. above).
  mut init_fn : String?
}

///|
pub fn Config::default() -> Config {
  {
    api: {
      "Procq": "@parsing.Procq::",
      "Tok": "@parsing.Tok::",
      "Extend": "@parsing.Extend::",
      "CLexer": "@parsing.CLexer::",
      "NumTok": "@interp.NumTok::",
      "Genarg": "@pretyping.Genarg::",
      "Geninterp": "@pretyping.Geninterp::",
      "Pp": "@lib.",
      "Egramml": "@vernac.Egramml::",
      "Vernacextend": "@vernac.Vernacextend::",
      "Vernactypes": "@vernac.Vernactypes::",
      "Attributes": "@vernac.Attributes::",
      "Tacentries": "@ltac.Tacentries::",
      "Gramlib": "@gramlib.",
    },
    qualid: {},
    init_fn: None,
  }
}

///|
/// Override the prefix of an OCaml module of the emitted API.
pub fn Config::set_api(self : Config, m : String, prefix : String) -> Unit {
  self.api[m] = prefix
}

///|
/// Give the prefix used for qualified identifiers `m.x` of `.mlg` files.
pub fn Config::set_qualid(self : Config, m : String, prefix : String) -> Unit {
  self.qualid[m] = prefix
}

///|
/// Emit the extension blocks as functions run by `fn name()` (see 8. in the
/// header) instead of `fn init` blocks.
pub fn Config::set_init_fn(self : Config, name : String) -> Unit {
  self.init_fn = Some(name)
}

///|
/// `plugin_name : string option option ref`.
priv enum PluginDecl {
  Undeclared
  GlobalPlugin
  Plugin(String)
}

///|
priv struct Gen {
  cfg : Config
  /// Basename of the input file (used to generate unique ids).
  file_name : String
  mut plugin_name : PluginDecl
  mut ignore_kw : Bool
  mut gramext_count : Int32
  /// Number of extension blocks emitted as functions (`--init`).
  mut init_count : Int32
}

///|
fn Gen::api(self : Gen, m : String, name : String) -> String {
  match self.cfg.api.get(m) {
    Some(p) => p + name
    None => m + "::" + name
  }
}

///|
/// Words MoonBit reserves for future use (warning reserved_keyword): an
/// unqualified OCaml name that is one of them gets a trailing underscore, as
/// the hand-written MoonBit code does ([constructor] -> [constructor_]).
let reserved_words : Array[String] = [
  "alias", "constructor", "define", "downcast", "export", "local", "opaque", "package",
  "recur", "sealed", "unreachable",
]

///|
fn escape_reserved(s : String) -> String {
  if reserved_words.contains(s) {
    s + "_"
  } else {
    s
  }
}

///|
/// Translation of a (possibly qualified) identifier of the `.mlg` layer.
fn Gen::qualid(self : Gen, s : String) -> String {
  let parts = s.split(".").map(v => v.to_owned()).to_array()
  if parts.length() <= 1 {
    return escape_reserved(s)
  }
  let x = parts[parts.length() - 1]
  // longest module prefix with a configured translation
  let mut n = parts.length() - 1
  while n > 0 {
    let m = parts[:n].iter().join(".")
    if self.cfg.qualid.get(m) is Some(p) {
      let rest = parts[n:parts.length() - 1].iter().map(lower).collect()
      rest.push(x)
      return p + rest.join("_")
    }
    n -= 1
  }
  let comps = parts[:parts.length() - 1].iter().map(lower).collect()
  comps.push(x)
  comps.join("_")
}

///|
fn lower(s : String) -> String {
  s.to_lower()
}

///|
fn fatal(msg : String) -> CoqppError {
  Fatal(msg)
}

///|
fn Gen::force_is_plugin(self : Gen, what : String) -> String raise CoqppError {
  match self.plugin_name {
    Plugin(n) => n
    _ => raise fatal("DECLARE PLUGIN required before " + what)
  }
}

///|
fn Gen::check_is_plugin(self : Gen, what : String) -> String? raise CoqppError {
  match self.plugin_name {
    Plugin(n) => Some(n)
    GlobalPlugin => None
    Undeclared => raise fatal("DECLARE PLUGIN required before " + what)
  }
}

///|
fn Gen::pp_opt_plugin_arg(self : Gen, what : String) -> String raise CoqppError {
  match self.check_is_plugin(what) {
    Some(name) => "Some(\{str_lit(name)})"
    None => "None"
  }
}

///|
fn Gen::print_ignore_kw(self : Gen) -> String {
  if self.ignore_kw {
    "true"
  } else {
    "false"
  }
}

// ---------------------------------------------------------------------------
// Layout helpers
// ---------------------------------------------------------------------------

///|
/// A MoonBit string literal with the given contents. As in upstream the
/// contents are printed verbatim (escape sequences of the `.mlg` string are
/// kept), except for double quotes which are re-escaped.
fn str_lit(s : String) -> String {
  "\"" + s.replace_all(old="\"", new="\\\"") + "\""
}

///|
fn opt_str(s : String?) -> String {
  match s {
    None => "None"
    Some(s) => "Some(\{str_lit(s)})"
  }
}

///|
/// Indent every non-empty line of `s` by `n` spaces.
fn indent(s : String, n : Int32) -> String {
  let pad = " ".repeat(n)
  s
  .split("\n")
  .map(l => if l.is_empty() { "" } else { pad + l.to_owned() })
  .join("\n")
}

///|
fn is_multiline(s : String) -> Bool {
  s.contains("\n")
}

///|
/// `f(a1, ..., an)`, laid out on several lines when it is long.
fn call(f : String, args : Array[String]) -> String {
  let flat = f + "(" + args.join(", ") + ")"
  if flat.length() <= 80 && !args.iter().any(is_multiline) {
    flat
  } else {
    let buf = StringBuilder()
    buf.write_string(f + "(\n")
    for a in args {
      buf.write_string(indent(a, 2) + ",\n")
    }
    buf.write_string(")")
    buf.to_string()
  }
}

///|
/// `[a1, ..., an]`.
fn list_lit(items : Array[String]) -> String {
  if items.is_empty() {
    return "[]"
  }
  let flat = "[" + items.join(", ") + "]"
  if flat.length() <= 80 && !items.iter().any(is_multiline) {
    flat
  } else {
    let buf = StringBuilder()
    buf.write_string("[\n")
    for a in items {
      buf.write_string(indent(a, 2) + ",\n")
    }
    buf.write_string("]")
    buf.to_string()
  }
}

///|
/// `(a1, ..., an)`.
fn tuple_lit(items : Array[String]) -> String {
  let flat = "(" + items.join(", ") + ")"
  if flat.length() <= 80 && !items.iter().any(is_multiline) {
    flat
  } else {
    let buf = StringBuilder()
    buf.write_string("(\n")
    for a in items {
      buf.write_string(indent(a, 2) + ",\n")
    }
    buf.write_string(")")
    buf.to_string()
  }
}

///|
fn is_path_char(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') ||
  c is ('_' | '@' | '.' | ':')
}

///|
/// A bare identifier or path such as `x`, `@pkg.foo`, `Foo::bar`.
fn is_simple_path(s : String) -> Bool {
  match s.get_char(0) {
    None => false
    Some(c) =>
      (is_letterlike(c) || c == '@') &&
      s.iter().all(is_path_char) &&
      !s.contains("//")
  }
}

///|
/// Remove the common indentation of the lines of a code block. The first
/// line follows the opening brace, its indentation is not significant.
fn dedent_code(code : String) -> Array[String] {
  let lines = code.split("\n").map(l => l.trim_end().to_owned()).to_array()
  // drop leading and trailing blank lines
  while !lines.is_empty() && lines[0].trim().is_empty() {
    lines.remove(0) |> ignore
  }
  while !lines.is_empty() && lines[lines.length() - 1].trim().is_empty() {
    lines.pop() |> ignore
  }
  if lines.is_empty() {
    return lines
  }
  let first_inline = !code.split("\n").next().unwrap_or("").trim().is_empty()
  let mut min = 1000000
  for i, l in lines {
    if (i == 0 && first_inline) || l.trim().is_empty() {
      continue
    }
    let mut k = 0
    while k < l.length() && l.get_char(k) == Some(' ') {
      k += 1
    }
    if k < min {
      min = k
    }
  }
  lines.mapi((i, l) => {
    if i == 0 && first_inline {
      l.trim_start().to_owned()
    } else if l.length() >= min && min < 1000000 {
      l.unsafe_substring(start=min, end=l.length())
    } else {
      l.trim_start().to_owned()
    }
  })
}

///|
/// A code block in expression position (`print_code`).
fn code_expr(c : Code) -> String {
  let lines = dedent_code(c.code)
  if lines.is_empty() {
    "()"
  } else if lines.length() == 1 {
    let l = lines[0]
    if is_simple_path(l) {
      l
    } else {
      "{ " + l + " }"
    }
  } else {
    "{\n" + indent(lines.join("\n"), 2) + "\n}"
  }
}

///|
/// A code block in function position, e.g. `(f)(x)`.
fn code_fun(c : Code) -> String {
  let e = code_expr(c)
  if is_simple_path(e) {
    e
  } else {
    "(" + e + ")"
  }
}

///|
/// A top-level code block: copied verbatim, after a location comment.
fn Gen::code_toplevel(self : Gen, c : Code) -> String {
  let lines = dedent_code(c.code)
  let header = match c.loc {
    Some(loc) => "//# \{loc.loc_start.lnum} \"\{loc.loc_start.fname}\"\n"
    None => ""
  }
  ignore(self)
  header + lines.join("\n")
}

///|
/// `print_binders`, as curried lambda parameters: `(x) => (_) => `.
fn curried_binders(toks : Array[ExtToken]) -> String {
  let buf = StringBuilder()
  for t in toks {
    match t {
      ExtTerminal(_) => ()
      ExtNonTerminal(_, TokNone) => buf.write_string("(_) => ")
      ExtNonTerminal(_, TokName(id)) => buf.write_string("(\{id}) => ")
    }
  }
  buf.to_string()
}

///|
/// `print_binders`, as a list of names.
fn binder_names(toks : Array[ExtToken]) -> Array[String] {
  let names = []
  for t in toks {
    match t {
      ExtTerminal(_) => ()
      ExtNonTerminal(_, TokNone) => names.push("_")
      ExtNonTerminal(_, TokName(id)) => names.push(id)
    }
  }
  names
}

///|
/// `print_symbol` on user symbols (`Extend.ty_user_symbol`).
fn Gen::print_user_symbol(
  self : Gen,
  s : UserSymbol,
) -> String raise CoqppError {
  let ext = (n : String) => self.api("Extend", n)
  match s {
    Ulist1(s) => call(ext("tulist1"), [self.print_user_symbol(s)])
    Ulist1sep(s, sep) =>
      call(ext("tulist1sep"), [self.print_user_symbol(s), str_lit(sep)])
    Ulist0(s) => call(ext("tulist0"), [self.print_user_symbol(s)])
    Ulist0sep(s, sep) =>
      call(ext("tulist0sep"), [self.print_user_symbol(s), str_lit(sep)])
    Uopt(s) => call(ext("tuopt"), [self.print_user_symbol(s)])
    Uentry(e) =>
      call(ext("tuentry"), [
        call(self.api("Genarg", "get_arg_tag"), ["wit_" + e]),
      ])
    Uentryl(e, l) => {
      guard e == "tactic" else { raise Failure("Assert_failure coqpp_main.ml") }
      call(ext("tuentryl"), [
        call(self.api("Genarg", "get_arg_tag"), ["wit_" + e]),
        l.to_string(),
      ])
    }
  }
}

// ---------------------------------------------------------------------------
// GRAMMAR EXTEND
// ---------------------------------------------------------------------------

///|
fn is_uident(s : String) -> Bool {
  match s.get_char(0) {
    Some(c) => c >= 'A' && c <= 'Z'
    None => false
  }
}

///|
fn string_split(s : String) -> Array[String] {
  if s.is_empty() {
    []
  } else {
    s.split(".").map(v => v.to_owned()).to_array()
  }
}

///|
fn is_token(s : String) -> Bool {
  match string_split(s) {
    [s] => is_uident(s)
    _ => false
  }
}

///|
fn get_local_entries(ext : GrammarExt) -> Array[String] {
  let global = Set::from_array(ext.gramext_globals)
  let locals = []
  let seen : Set[String] = Set([])
  for e in ext.gramext_entries {
    let id = e.gentry_name
    if is_uident(id) || global.contains(id) || seen.contains(id) {
      continue
    }
    seen.insert(id)
    locals.push(id)
  }
  locals
}

///|
fn Gen::print_position(self : Gen, pos : Position) -> String {
  let p = self.api("Gramlib", "Position::")
  match pos {
    First => p + "First"
    Last => p + "Last"
    Before(s) => p + "Before(\{str_lit(s)})"
    After(s) => p + "After(\{str_lit(s)})"
  }
}

///|
fn Gen::print_assoc(self : Gen, a : Assoc) -> String {
  let p = self.api("Gramlib", "GAssoc::")
  match a {
    LeftA => p + "LeftA"
    RightA => p + "RightA"
    NonA => p + "NonA"
    BothA => p + "BothA"
  }
}

///|
fn db_token(t : GramSymbol) -> String {
  match t {
    GSymbString(s) => "\"\{s}\""
    GSymbQualid(s, _) => s
    GSymbParen(s) => "(\{db_tokens(s)})"
    GSymbProd(_) => "[...]"
  }
}

///|
fn db_tokens(tkns : Array[GramSymbol]) -> String {
  tkns.map(db_token).join(" ")
}

///|
/// `parse_tokens`: interpret the camlp5-style symbol syntax.
fn parse_tokens(
  tkns : Array[GramSymbol],
  in_anon~ : Bool = false,
) -> Symb raise CoqppError {
  fn err_anon() raise CoqppError {
    if in_anon {
      raise fatal("'SELF' or 'NEXT' illegal in anonymous entry level")
    }
  }

  match tkns {
    [GSymbString(s)] => SymbToken("", Some(s))
    [GSymbQualid("QUOTATION", None), GSymbString(s)] =>
      SymbToken("QUOTATION", Some(s))
    [GSymbQualid("SELF", None)] => {
      err_anon()
      SymbSelf
    }
    [GSymbQualid("NEXT", None)] => {
      err_anon()
      SymbNext
    }
    [GSymbQualid("LIST0", None), tkn] =>
      SymbList0(parse_tokens([tkn], in_anon~), None)
    [GSymbQualid("LIST1", None), tkn] =>
      SymbList1(parse_tokens([tkn], in_anon~), None)
    [GSymbQualid("LIST0", None), tkn, GSymbQualid("SEP", None), tkn2] =>
      SymbList0(
        parse_tokens([tkn], in_anon~),
        Some(parse_tokens([tkn2], in_anon~)),
      )
    [GSymbQualid("LIST1", None), tkn, GSymbQualid("SEP", None), tkn2] =>
      SymbList1(
        parse_tokens([tkn], in_anon~),
        Some(parse_tokens([tkn2], in_anon~)),
      )
    [GSymbQualid("OPT", None), tkn] => SymbOpt(parse_tokens([tkn], in_anon~))
    [GSymbQualid(e, None)] if is_token(e) => SymbToken(e, None)
    [GSymbQualid(e, None), GSymbString(s)] if is_token(e) =>
      SymbToken(e, Some(s))
    [GSymbQualid(e, lvl)] if !is_token(e) => SymbEntry(e, lvl)
    [GSymbParen(tkns)] => parse_tokens(tkns, in_anon~)
    [GSymbProd(prds)] => {
      let rules = []
      for p in prds {
        let symbs = []
        for ps in p.gprod_symbs {
          let (pat, tkns) = ps
          symbs.push((pat, parse_tokens(tkns, in_anon=true)))
        }
        rules.push((symbs, p.gprod_body))
      }
      SymbRules(rules)
    }
    t => raise fatal("Invalid token: \{db_tokens(t)}")
  }
}

///|
/// `print_fun`: the curried semantic action `(xn) => ... (x1) => (loc) =>
/// body` (camlp5 passes the arguments in reverse order).
fn print_fun(vars : Array[String?], body : Code) -> String {
  let buf = StringBuilder()
  for i = vars.length() - 1; i >= 0; i = i - 1 {
    match vars[i] {
      None => buf.write_string("(_) => ")
      Some(id) => buf.write_string("(\{id}) => ")
    }
  }
  buf.write_string("(loc) => ")
  buf.write_string(code_expr(body))
  buf.to_string()
}

///|
/// `print_tok`: a token pattern (a typed `Tok.p` in OCaml).
fn Gen::print_tok(
  self : Gen,
  t : String,
  s : String?,
) -> String raise CoqppError {
  let tok = (n : String) => self.api("Tok", n)
  match (t, s) {
    ("", Some(s)) => call(tok("pkeyword"), [str_lit(s)])
    ("IDENT", None) => call(tok("pident_any"), [])
    ("IDENT", Some(s)) => call(tok("pident_exact"), [str_lit(s)])
    ("FIELD", s) => call(tok("pfield"), [opt_str(s)])
    ("NUMBER", None) => call(tok("pnumber"), ["None"])
    ("NUMBER", Some(s)) =>
      call(tok("pnumber"), [
        "Some(" +
        call(self.api("NumTok", "unsigned_parse_string"), [str_lit(s)]) +
        ".unwrap())",
      ])
    ("STRING", s) => call(tok("pstring"), [opt_str(s)])
    ("LEFTQMARK", None) => call(tok("pleftqmark"), [])
    ("BULLET", s) => call(tok("pbullet"), [opt_str(s)])
    ("QUOTATION", Some(s)) => call(tok("pquotation"), [str_lit(s)])
    ("EOI", None) => call(tok("peoi"), [])
    _ => raise Failure("Tok.of_pattern: not a constructor")
  }
}

///|
fn Gen::print_prod(self : Gen, p : GramProd) -> String raise CoqppError {
  let vars = []
  let tkn = []
  for ps in p.gprod_symbs {
    let (v, tkns) = ps
    vars.push(v)
    tkn.push(parse_tokens(tkns))
  }
  self.print_extrule(tkn, vars, p.gprod_body)
}

///|
/// `print_extrule`: `Procq.Production.make rule action`.
fn Gen::print_extrule(
  self : Gen,
  tkn : Array[Symb],
  vars : Array[String?],
  body : Code,
) -> String raise CoqppError {
  call(self.api("Procq", "production_make"), [
    self.print_symbols(tkn, norec=false),
    print_fun(vars, body),
  ])
}

///|
/// `print_symbols`: `Rule.next (... (Rule.next Rule.stop s1) ...) sn`.
fn Gen::print_symbols(
  self : Gen,
  tkns : Array[Symb],
  norec~ : Bool,
) -> String raise CoqppError {
  let next = if norec { "rule_next_norec" } else { "rule_next" }
  let mut acc = call(self.api("Procq", "rule_stop"), [])
  for t in tkns {
    acc = call(self.api("Procq", next), [acc, self.print_symbol(t)])
  }
  acc
}

///|
fn Gen::print_symbol(self : Gen, tkn : Symb) -> String raise CoqppError {
  let procq = (n : String) => self.api("Procq", n)
  match tkn {
    SymbToken(t, s) => call(procq("symbol_token"), [self.print_tok(t, s)])
    SymbEntry(e, None) => call(procq("symbol_nterm"), [self.qualid(e)])
    SymbEntry(e, Some(l)) =>
      call(procq("symbol_nterml"), [self.qualid(e), str_lit(l)])
    SymbSelf => call(procq("symbol_self"), [])
    SymbNext => call(procq("symbol_next"), [])
    SymbList0(s, None) => call(procq("symbol_list0"), [self.print_symbol(s)])
    SymbList0(s, Some(sep)) =>
      call(procq("symbol_list0sep"), [
        self.print_symbol(s),
        self.print_anonymized_symbol(sep),
      ])
    SymbList1(s, None) => call(procq("symbol_list1"), [self.print_symbol(s)])
    SymbList1(s, Some(sep)) =>
      call(procq("symbol_list1sep"), [
        self.print_symbol(s),
        self.print_anonymized_symbol(sep),
      ])
    SymbOpt(s) => call(procq("symbol_opt"), [self.print_symbol(s)])
    SymbRules(rules) => {
      let items = []
      for i = rules.length() - 1; i >= 0; i = i - 1 {
        let (r, body) = rules[i]
        let vars = r.map(p => p.0)
        let tkn = r.map(p => p.1)
        items.push(
          call(procq("rules_make"), [
            self.print_symbols(tkn, norec=true),
            print_fun(vars, body),
          ]),
        )
      }
      call(procq("symbol_rules"), [list_lit(items)])
    }
    SymbQuote(c) => c
  }
}

///|
fn Gen::print_anonymized_symbol(
  self : Gen,
  tkn : Symb,
) -> String raise CoqppError {
  match tkn {
    SymbToken(t, s) =>
      call(self.api("Procq", "symbol_tokens"), [
        list_lit([call(self.api("Procq", "tpattern"), [self.print_tok(t, s)])]),
      ])
    _ =>
      self.print_symbol(
        SymbRules([([(None, tkn)], { code: "()", loc: None, })]),
      )
  }
}

///|
/// `print_rule`: a level `(label, assoc, productions)`.
fn Gen::print_rule(self : Gen, r : GramRule) -> String raise CoqppError {
  let asc = match r.grule_assoc {
    None => "None"
    Some(a) => "Some(\{self.print_assoc(a)})"
  }
  let prods = []
  for i = r.grule_prods.length() - 1; i >= 0; i = i - 1 {
    prods.push(self.print_prod(r.grule_prods[i]))
  }
  tuple_lit([opt_str(r.grule_label), asc, list_lit(prods)])
}

///|
fn Gen::gramext_plugin_uid(self : Gen, name : String) -> String {
  let cnt = self.gramext_count
  self.gramext_count += 1
  "plugin_uid=(\{str_lit(name)}, \{str_lit(self.file_name + ":" + cnt.to_string())})"
}

///|
/// `Procq.grammar_extend` or, in a plugin, `Egramml.grammar_extend`.
fn Gen::grammar_extend(
  self : Gen,
  entry : String,
  stmt : String,
) -> String raise CoqppError {
  match self.check_is_plugin("GRAMMAR EXTEND") {
    Some(name) =>
      call(self.api("Egramml", "grammar_extend"), [
        entry,
        stmt,
        self.gramext_plugin_uid(name),
        "ignore_kw=" + self.print_ignore_kw(),
      ])
    None =>
      call(self.api("Procq", "grammar_extend"), [
        entry,
        stmt,
        "ignore_kw=" + self.print_ignore_kw(),
      ])
  }
}

///|
fn Gen::print_entry(
  self : Gen,
  e : GrammarEntry,
) -> Array[String] raise CoqppError {
  let name = self.qualid(e.gentry_name)
  match e.gentry_rules {
    GDataReuse(pos, r) => {
      let prods = []
      for i = r.length() - 1; i >= 0; i = i - 1 {
        prods.push(self.print_prod(r[i]))
      }
      let stmt = call(self.api("Procq", "reuse"), [
        opt_str(pos),
        list_lit(prods),
      ])
      [self.grammar_extend(name, stmt)]
    }
    GDataFresh(pos, rules) => {
      let stmts = []
      if pos is None {
        let check = call(self.api("Procq", "entry_is_empty"), [name])
        stmts.push(
          "if !\{check} {\n  abort(\{str_lit("assert (Procq.Entry.is_empty " + e.gentry_name + ")")})\n}",
        )
      }
      let pos = pos.unwrap_or(First)
      let levels = []
      for r in rules {
        levels.push(self.print_rule(r))
      }
      let stmt = call(self.api("Procq", "fresh"), [
        self.print_position(pos),
        list_lit(levels),
      ])
      stmts.push(self.grammar_extend(name, stmt))
      stmts
    }
  }
}

///|
/// The side effects of an extension block: an `fn init` block, or with
/// `--init NAME` the function `NAME_k` (run by `fn NAME()`).
fn Gen::init_block(self : Gen, stmts : Array[String]) -> String {
  let body = if stmts.is_empty() { "()" } else { stmts.join("\n") }
  let header = match self.cfg.init_fn {
    None => "fn init {\n"
    Some(n) => {
      let k = self.init_count
      self.init_count += 1
      "fn \{n}_\{k}() -> Unit {\n"
    }
  }
  "///|\n#warnings(\"-unused_value\")\n" + header + indent(body, 2) + "\n}\n"
}

///|
/// With `--init NAME`: the function running the extension blocks of the
/// file in order.
fn Gen::init_fn_block(self : Gen, name : String) -> String {
  let calls = []
  for k in 0..<self.init_count {
    calls.push("\{name}_\{k}()")
  }
  let body = if calls.is_empty() { "()" } else { calls.join("\n") }
  "///|\n/// Runs the extension blocks of this file, in order.\nfn \{name}() -> Unit {\n" +
  indent(body, 2) +
  "\n}\n"
}

///|
fn Gen::print_gramext(self : Gen, ext : GrammarExt) -> String raise CoqppError {
  let stmts = []
  for e in get_local_entries(ext) {
    stmts.push(
      "let \{escape_reserved(e)} = " +
      call(self.api("Procq", "entry_make"), [str_lit(e)]),
    )
  }
  for e in ext.gramext_entries {
    stmts.push_iter(self.print_entry(e).iter())
  }
  self.init_block(stmts)
}

// ---------------------------------------------------------------------------
// VERNAC EXTEND
// ---------------------------------------------------------------------------

///|
fn Gen::print_rule_classifier(self : Gen, r : VernacRule) -> String {
  ignore(self)
  match r.vernac_class {
    None => "None"
    Some(f) =>
      "Some(\{curried_binders(r.vernac_toks)}(atts) => \{code_expr(f)})"
  }
}

///|
fn understand_state(s : String) -> (String, Array[String]) raise CoqppError {
  match s {
    "close_proof" => ("vtcloseproof", ["lemma", "pm"])
    "open_proof" => ("vtopenproof", [])
    "proof" => ("vtmodifyproof", ["pstate"])
    "proof_opt_query" => ("vtreadproofopt", ["pstate"])
    "proof_query" => ("vtreadproof", ["pstate"])
    "read_program" => ("vtreadprogram", ["pm"])
    "program" => ("vtmodifyprogram", ["pm"])
    "declare_program" => ("vtdeclareprogram", ["pm"])
    "program_interactive" => ("vtopenproofprogram", ["pm"])
    "opaque_access" => ("vtopaqueaccess", ["opaque_access"])
    s => raise fatal("unsupported state specifier: " + s)
  }
}

///|
fn Gen::print_body_state(
  self : Gen,
  state : String?,
  r : VernacRule,
) -> String raise CoqppError {
  let state = match r.vernac_state {
    Some(_) as s => s
    None => state
  }
  match state {
    None =>
      call(self.api("Vernactypes", "vtdefault"), [
        "() => " + code_expr(r.vernac_body),
      ])
    Some("CUSTOM") => code_expr(r.vernac_body)
    Some(state) => {
      let (state, wrap) = understand_state(state)
      let f = if wrap.is_empty() {
        "() => " + code_expr(r.vernac_body)
      } else {
        let params = wrap.map(a => "(\{a}) => ").join("")
        let args = wrap.map(a => "(\{a})").join("")
        params + code_fun(r.vernac_body) + args
      }
      call(self.api("Vernactypes", state), [f])
    }
  }
}

///|
/// `print_atts_left`: the parameter of `coqpp_body` receiving the parsed
/// attributes, and the statement destructuring it.
fn print_atts_left(atts : Array[(String, Code)]?) -> (String, String?) {
  match atts {
    None => ("_", None)
    Some([(x, _)]) => (x, None)
    Some(atts) => {
      fn aux(atts : ArrayView[(String, Code)]) -> String {
        match atts {
          [] => abort("print_atts_left")
          [(x, _)] => x
          [(x, _), .. rem] => "(\{x}, \{aux(rem)})"
        }
      }

      ("coqpp_atts", Some("let \{aux(atts[:])} = coqpp_atts"))
    }
  }
}

///|
fn Gen::print_atts_right(self : Gen, atts : Array[(String, Code)]?) -> String {
  match atts {
    None => call(self.api("Attributes", "unsupported_attributes"), ["atts"])
    Some(atts) => {
      fn aux(atts : ArrayView[(String, Code)]) -> String {
        match atts {
          [] => abort("print_atts_right")
          [(_, y)] => self.qualid(y.code)
          [(_, y), .. rem] =>
            call(self.api("Attributes", "combine"), [
              self.qualid(y.code),
              aux(rem),
            ])
        }
      }

      call(self.api("Attributes", "parse"), [aux(atts[:]), "atts"])
    }
  }
}

///|
/// `print_body`: the typed interpretation function of a rule.
fn Gen::print_body(
  self : Gen,
  state : String?,
  r : VernacRule,
) -> String raise CoqppError {
  let names = binder_names(r.vernac_toks)
  let (atts_param, atts_destruct) = print_atts_left(r.vernac_atts)
  let body_state = self.print_body_state(state, r)
  let body_stmts = []
  if atts_destruct is Some(d) {
    body_stmts.push(d)
  }
  match r.vernac_synterp {
    None => body_stmts.push(body_state)
    Some((id, pe)) => {
      body_stmts.push("let \{id} = \{code_expr(pe)}")
      body_stmts.push(body_state)
    }
  }
  let params = names.copy()
  params.push(atts_param)
  let coqpp_body = "let coqpp_body = (" +
    params.join(", ") +
    ") => {\n" +
    indent(body_stmts.join("\n"), 2) +
    "\n}"
  let args = names.copy()
  args.push(self.print_atts_right(r.vernac_atts))
  let f = curried_binders(r.vernac_toks) +
    "(_) => (atts) => () => " +
    call("coqpp_body", args)
  "{\n" + indent(coqpp_body + "\n" + f, 2) + "\n}"
}

///|
/// `print_sig`: the typed signature (`Vernacextend.ty_sig`) of a rule.
fn Gen::print_sig(
  self : Gen,
  toks : ArrayView[ExtToken],
) -> String raise CoqppError {
  let v = (n : String) => self.api("Vernacextend", n)
  match toks {
    [] => call(v("ty_nil"), [])
    [ExtTerminal(s), .. rem] =>
      call(v("ty_terminal"), [str_lit(s), self.print_sig(rem)])
    [ExtNonTerminal(symb, _), .. rem] =>
      call(v("ty_non_terminal"), [
        self.print_user_symbol(symb),
        self.print_sig(rem),
      ])
  }
}

///|
fn Gen::print_vernac_rule(
  self : Gen,
  state : String?,
  r : VernacRule,
) -> String raise CoqppError {
  call(self.api("Vernacextend", "ty_ml"), [
    r.vernac_depr.to_string(),
    self.print_sig(r.vernac_toks[:]),
    self.print_body(state, r),
    self.print_rule_classifier(r),
  ])
}

///|
fn Gen::print_classifier(
  self : Gen,
  c : Classification,
) -> String? raise CoqppError {
  match c {
    ClassifDefault => None
    ClassifName("QUERY") =>
      Some(
        "classifier=(_) => (_) => " +
        call(self.api("Vernacextend", "classify_as_query"), []),
      )
    ClassifName("SIDEFF") =>
      Some(
        "classifier=(_) => (_) => " +
        call(self.api("Vernacextend", "classify_as_sideeff"), []),
      )
    ClassifName(s) => raise fatal("Unknown classifier \{s}")
    ClassifCode(c) => Some("classifier=(atts) => " + code_expr(c))
  }
}

///|
fn Gen::print_vernacext(self : Gen, ext : VernacExt) -> String raise CoqppError {
  let plugin = self.pp_opt_plugin_arg("VERNAC EXTEND")
  let args = ["plugin=" + plugin, "command=" + str_lit(ext.vernacext_name)]
  if self.print_classifier(ext.vernacext_class) is Some(c) {
    args.push(c)
  }
  args.push("ignore_kw=" + self.print_ignore_kw())
  args.push(
    match ext.vernacext_entry {
      None => "entry?=None"
      Some(e) => "entry=(\{code_expr(e)})"
    },
  )
  let rules = []
  for r in ext.vernacext_rules {
    rules.push(self.print_vernac_rule(ext.vernacext_state, r))
  }
  args.push(list_lit(rules))
  self.init_block([call(self.api("Vernacextend", "static_vernac_extend"), args)])
}

// ---------------------------------------------------------------------------
// TACTIC EXTEND
// ---------------------------------------------------------------------------

///|
fn Gen::print_clause(
  self : Gen,
  toks : ArrayView[ExtToken],
) -> String raise CoqppError {
  let t = (n : String) => self.api("Tacentries", n)
  match toks {
    [] => call(t("ty_nil"), [])
    [ExtTerminal(s), .. cl] =>
      call(t("ty_ident"), [str_lit(s), self.print_clause(cl)])
    [ExtNonTerminal(g, _), .. cl] =>
      call(t("ty_arg"), [self.print_user_symbol(g), self.print_clause(cl)])
  }
}

///|
fn Gen::print_tactic_rule(
  self : Gen,
  r : TacticRule,
) -> String raise CoqppError {
  call(self.api("Tacentries", "ty_ml"), [
    self.print_clause(r.tac_toks[:]),
    curried_binders(r.tac_toks) + "(ist) => " + code_expr(r.tac_body),
  ])
}

///|
fn Gen::print_tacext(self : Gen, ext : TacticExt) -> String raise CoqppError {
  let level = ext.tacext_level.unwrap_or(0)
  let name = self.force_is_plugin("TACTIC EXTEND")
  let args = [
    str_lit(name),
    str_lit(ext.tacext_name),
    "level=" + level.to_string(),
  ]
  match ext.tacext_deprecated {
    None => ()
    Some(Depr(c)) => args.push("deprecation=" + code_expr(c))
    Some(Warn(c)) => args.push("warn=" + code_expr(c))
  }
  let rules = []
  for r in ext.tacext_rules {
    rules.push(self.print_tactic_rule(r))
  }
  args.push(list_lit(rules))
  self.init_block([call(self.api("Tacentries", "tactic_extend"), args)])
}

// ---------------------------------------------------------------------------
// VERNAC ARGUMENT EXTEND / ARGUMENT EXTEND
// ---------------------------------------------------------------------------

///|
fn Gen::terminal(self : Gen, s : String) -> Symb {
  let p = match s.get_char(0) {
    Some(c) if c >= '0' && c <= '9' => "terminal_number"
    _ => "terminal"
  }
  SymbQuote(
    call(self.api("Procq", "symbol_token"), [
      call(self.api("CLexer", p), [str_lit(s)]),
    ]),
  )
}

///|
fn Gen::parse_symb(
  self : Gen,
  name : String,
  s : UserSymbol,
) -> Symb raise CoqppError {
  match s {
    Ulist1(s) => SymbList1(self.parse_symb(name, s), None)
    Ulist1sep(s, sep) =>
      SymbList1(self.parse_symb(name, s), Some(self.terminal(sep)))
    Ulist0(s) => SymbList0(self.parse_symb(name, s), None)
    Ulist0sep(s, sep) =>
      SymbList0(self.parse_symb(name, s), Some(self.terminal(sep)))
    Uopt(s) => SymbOpt(self.parse_symb(name, s))
    Uentry(e) => if e == name { SymbSelf } else { SymbEntry(e, None) }
    Uentryl(e, l) => {
      guard e == "tactic" else { raise Failure("Assert_failure coqpp_main.ml") }
      if l == 5 {
        SymbEntry("Pltac.binder_tactic", None)
      } else {
        SymbEntry("Pltac.ltac_expr", Some(l.to_string()))
      }
    }
  }
}

///|
/// `VernacArgumentExt.print_rules`: the parsing rules of an argument.
fn Gen::print_arg_rules(
  self : Gen,
  name : String,
  rules : Array[TacticRule],
) -> String raise CoqppError {
  // Rules are reversed.
  let parsed = []
  for i = rules.length() - 1; i >= 0; i = i - 1 {
    let r = rules[i]
    let symbs = []
    let vars = []
    for t in r.tac_toks {
      match t {
        ExtTerminal(s) => {
          symbs.push(self.terminal(s))
          vars.push(None)
        }
        ExtNonTerminal(e, TokNone) => {
          symbs.push(self.parse_symb(name, e))
          vars.push(None)
        }
        ExtNonTerminal(e, TokName(s)) => {
          symbs.push(self.parse_symb(name, e))
          vars.push(Some(s))
        }
      }
    }
    parsed.push((symbs, vars, r.tac_body))
  }
  match parsed {
    // This is a horrible hack to work around limitations of camlp5
    // regarding factorization of parsing rules. It allows to recognize
    // rules of the form [ entry(x) ] -> [ x ] so as not to generate a proxy
    // entry and reuse the same entry directly.
    [([SymbEntry(e, None)], [Some(s)], c)] if c.code.trim() == s =>
      call(self.api("Vernacextend", "arg_alias"), [self.qualid(e)])
    _ => {
      let items = []
      for p in parsed {
        let (symbs, vars, body) = p
        items.push(self.print_extrule(symbs, vars, body))
      }
      call(self.api("Vernacextend", "arg_rules"), [list_lit(items)])
    }
  }
}

///|
/// The declarations of `wit_name` and `name` from the result `value` of
/// the extension. An entry `name` that is a reserved word of MoonBit (e.g.
/// `ARGUMENT EXTEND test`) is named `name_`.
fn arg_decls(name : String, value : String) -> String {
  let entry = match name {
    "test"
    | "var"
    | "extend"
    | "import"
    | "export"
    | "define"
    | "downcast"
    | "guard"
    | "ref"
    | "from"
    | "using"
    | "alias"
    | "local"
    | "init"
    | "return"
    | "priv"
    | "sealed" => name + "_"
    _ => name
  }
  "///|\n#warnings(\"-unused_value\")\nlet coqpp_arg_\{name} : (Wit_\{name}, Entry_\{name}) = " +
  value +
  "\n\n///|\npub let wit_\{name} : Wit_\{name} = coqpp_arg_\{name}.0\n\n///|\npub let \{entry} : Entry_\{name} = coqpp_arg_\{name}.1\n"
}

///|
fn Gen::print_vernacargext(
  self : Gen,
  arg : VernacArgumentExt,
) -> String raise CoqppError {
  let name = arg.vernacargext_name
  let plugin = self.pp_opt_plugin_arg("VERNAC ARGUMENT EXTEND")
  let parsing = self.print_arg_rules(name, arg.vernacargext_rules)
  let printer = match arg.vernacargext_printer {
    None =>
      "(_) => " + call(self.api("Pp", "str"), [str_lit("missing printer")])
    Some(f) => code_expr(f)
  }
  let record = call(self.api("Vernacextend", "vernac_argument"), [
    "arg_parsing=" + parsing,
    "arg_printer=(env) => (sigma) => " + printer,
  ])
  let value = call(self.api("Vernacextend", "vernac_argument_extend"), [
    "plugin=" + plugin,
    "name=" + str_lit(name),
    "ignore_kw=" + self.print_ignore_kw(),
    record,
  ])
  arg_decls(name, value)
}

///|
fn Gen::print_argtype(self : Gen, t : ArgumentType) -> String {
  let gi = (n : String) => self.api("Geninterp", n)
  match t {
    ExtraArgType(s) =>
      call(gi("val_tag"), [call(self.api("Genarg", "topwit"), ["wit_" + s])])
    PairArgType(a1, a2) =>
      call(gi("val_pair"), [self.print_argtype(a1), self.print_argtype(a2)])
    ListArgType(a) => call(gi("val_list"), [self.print_argtype(a)])
    OptArgType(a) => call(gi("val_opt"), [self.print_argtype(a)])
  }
}

///|
fn Gen::print_wit(self : Gen, t : ArgumentType) -> String {
  let g = (n : String) => self.api("Genarg", n)
  match t {
    ExtraArgType(s) => "wit_" + s
    PairArgType(a1, a2) =>
      call(g("pair_arg"), [self.print_wit(a1), self.print_wit(a2)])
    ListArgType(a) => call(g("list_arg"), [self.print_wit(a)])
    OptArgType(a) => call(g("opt_arg"), [self.print_wit(a)])
  }
}

///|
fn Gen::print_argext(self : Gen, arg : ArgumentExt) -> String raise CoqppError {
  let name = arg.argext_name
  let t = (n : String) => self.api("Tacentries", n)
  let tag = match arg.argext_type {
    None => "None"
    Some(ty) => "Some(\{self.print_argtype(ty)})"
  }
  let intern = match (arg.argext_glob, arg.argext_type) {
    // `f` is annotated: without it MoonBit infers non-raising arrows for
    // the parameter of the lambda, and the GLOBALIZED BY function (which
    // may raise) does not type.
    (Some(f), _) =>
      call(t("arg_intern_fun"), [
        "((f : (_) -> (_) -> _ raise) => (ist) => (v) => (ist, f(ist)(v)))(\{code_expr(f)})",
      ])
    (None, Some(ty)) => call(t("arg_intern_wit"), [self.print_wit(ty)])
    (None, None) => call(t("arg_intern_fun"), ["(ist) => (v) => (ist, v)"])
  }
  let subst = match (arg.argext_subst, arg.argext_type) {
    (Some(f), _) => call(t("arg_subst_fun"), [code_expr(f)])
    (None, Some(ty)) => call(t("arg_subst_wit"), [self.print_wit(ty)])
    (None, None) => call(t("arg_subst_fun"), ["(s) => (v) => v"])
  }
  let interp = match (arg.argext_interp, arg.argext_type) {
    (Some(f), _) => call(t("arg_interp_simple"), [code_expr(f)])
    (None, Some(ty)) => call(t("arg_interp_wit"), [self.print_wit(ty)])
    (None, None) => call(t("arg_interp_ret"), [])
  }
  let default_printer : Code = {
    code: "(_) => (_) => (_) => (_) => " +
    call(self.api("Pp", "str"), [str_lit("missing printer")]),
    loc: None,
  }
  let rpr = match (arg.argext_rprinter, arg.argext_tprinter) {
    (Some(f), _) => f
    (None, Some(f)) => f
    (None, None) => default_printer
  }
  let gpr = match (arg.argext_gprinter, arg.argext_tprinter) {
    (Some(f), _) => f
    (None, Some(f)) => f
    (None, None) => default_printer
  }
  let tpr = match arg.argext_tprinter {
    Some(f) => f
    None => default_printer
  }
  let plugin = self.force_is_plugin("ARGUMENT EXTEND")
  let record = call(t("tactic_argument"), [
    "arg_parsing=" + self.print_arg_rules(name, arg.argext_rules),
    "arg_tag=" + tag,
    "arg_intern=" + intern,
    "arg_subst=" + subst,
    "arg_interp=" + interp,
    "arg_printer=" +
    tuple_lit([
      "(env) => (sigma) => " + code_expr(rpr),
      "(env) => (sigma) => " + code_expr(gpr),
      "(env) => (sigma) => " + code_expr(tpr),
    ]),
  ])
  let value = call(t("argument_extend"), [
    "plugin=" + str_lit(plugin),
    "name=" + str_lit(name),
    "ignore_kw=" + self.print_ignore_kw(),
    record,
  ])
  arg_decls(name, value)
}

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

///|
fn Gen::declare_plugin(self : Gen, name : String?) -> Unit raise CoqppError {
  match self.plugin_name {
    Undeclared =>
      self.plugin_name = match name {
        Some(n) => Plugin(n)
        None => GlobalPlugin
      }
    _ => raise fatal("Multiple DECLARE PLUGIN not allowed")
  }
}

///|
/// `pr_ast`: the MoonBit code of a node (`None` if it produces none).
fn Gen::pr_ast(self : Gen, node : Node) -> String? raise CoqppError {
  match node {
    Code(c) => Some(self.code_toplevel(c))
    Comment(s) => Some(s.split("\n").map(l => "// " + l.to_owned()).join("\n"))
    DeclarePlugin(name) => {
      self.declare_plugin(name)
      None
    }
    GramExt(gram) => Some(self.print_gramext(gram))
    VernacExt(vernac) => Some(self.print_vernacext(vernac))
    VernacArgumentExt(arg) => Some(self.print_vernacargext(arg))
    TacticExt(tac) => Some(self.print_tacext(tac))
    ArgumentExt(arg) => Some(self.print_argext(arg))
    IgnoreKeywords => {
      self.ignore_kw = true
      None
    }
  }
}

///|
/// Generate the MoonBit code of a parsed `.mlg` file. `file_name` is the
/// basename of the input file (used for unique plugin ids and comments).
pub fn generate(
  ast : Array[Node],
  file_name~ : String = "",
  config~ : Config = Config::default(),
) -> String raise CoqppError {
  let gen = {
    cfg: config,
    file_name,
    plugin_name: Undeclared,
    ignore_kw: false,
    gramext_count: 0,
    init_count: 0,
  }
  let parts = []
  for node in ast {
    if gen.pr_ast(node) is Some(s) {
      parts.push(s.trim_end().to_owned())
    }
  }
  if config.init_fn is Some(name) {
    parts.push(gen.init_fn_block(name).trim_end().to_owned())
  }
  let header = "// Generated by coqpp from \{file_name}. DO NOT EDIT.\n"
  if parts.is_empty() {
    header
  } else {
    header + "\n" + parts.join("\n\n") + "\n"
  }
}

///|
/// Parse and translate the contents `src` of the `.mlg` file `fname`.
pub fn translate(
  src : String,
  fname~ : String = "",
  config~ : Config = Config::default(),
) -> String raise CoqppError {
  let ast = parse_string(src, fname~)
  let base = match fname.rev_find("/") {
    Some(i) => fname.unsafe_substring(start=i + 1, end=fname.length())
    None => fname
  }
  generate(ast, file_name=base, config~)
}
