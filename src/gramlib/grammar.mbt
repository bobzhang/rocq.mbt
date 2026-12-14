// Port of gramlib/grammar.ml: the camlp5-style extensible grammar engine
// used by Rocq.
//
// Design notes (erasure of the OCaml typing)
// ==========================================
//
// The OCaml implementation is a functor `GMake (L : Plexing.S)` whose
// symbols, rules and trees are GADTs indexed by
//   * the type `'self` of the entry being defined,
//   * a phantom `'trec` in {norec, mayrec} recording whether SELF/NEXT
//     may occur (`ty_and_rec`, `ty_and_rec3`, `ty_and_ex`, ...),
//   * the type `'a` of the semantic value, and for rules/trees the type
//     `'f` of the (curried) semantic action.
// MoonBit has no GADTs, so all of this is erased to a dynamically-typed
// representation:
//   * every semantic value is an [Obj] (see obj.mbt). Arbitrary user data
//     is carried by `Obj::Dyn` through a typed [Tag] (universal type);
//   * semantic actions are curried `Obj::Fun` closures. They are stored at
//     the leaves of the trees (`LocAct`) and applied by the tree parser
//     exactly like the OCaml closures are, *in reverse order* of the rule
//     symbols, the location coming last. Users normally write uncurried
//     actions `(args_in_rule_order, loc) => ...` and [Production::make] /
//     [Rules::make] curry them (see [curry_action]);
//   * the `norec`/`mayrec` phantoms (and all the `ty_and_*` witnesses and
//     `rel_prod` proofs) disappear; `generalize_symbol` checks dynamically
//     for SELF/NEXT instead;
//   * entries are plain records (name + unique tag); the entry state
//     `EState` (a `PolyMap` keyed by entry tags in OCaml) becomes an
//     immutable sorted map from tags to entry data;
//   * the functor argument `L` becomes a [Lexer] dictionary stored in a
//     [Grammar] value; functions of the functor body that need the lexer
//     are methods of [Grammar].
//   * OCaml exceptions become MoonBit errors: [ParseError], [GramFailure]
//     (for `failwith`), and the private `TokenListFailed`. Located errors
//     (`Loc.raise`) go through `@lib.Loc::add_loc`.
//
// Minimal private stand-ins for `Loc` (loc.mbt) and printing (strings
// instead of `Pp.t` / `Format`) are defined in this package until
// `src/lib` provides them.

///|
/// Raised by parsers when the first component of a stream pattern is
/// accepted, but one of the following components is rejected.
pub(all) suberror ParseError {
  ParseError(String)
}

///|
pub impl Show for ParseError with fn output(self, logger) {
  match self {
    ParseError(s) => logger.write_string("ParseError(\{s.escape()})")
  }
}

///|
/// OCaml `Failure` raised by grammar extension functions.
pub suberror GramFailure {
  GramFailure(String)
}

///|
pub impl Show for GramFailure with fn output(self, logger) {
  match self {
    GramFailure(s) => logger.write_string("Failure(\{s.escape()})")
  }
}

///|
/// Internal: raised by the token-list lookahead. The payload lazily
/// computes the error message (OCaml stores entry/value/symbol/tree).
priv suberror TokenListFailed {
  TokenListFailed(() -> String)
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

///|
let entry_counter : Ref[Int32] = Ref(0)

///|
/// A grammar entry (`'a Entry.t` / `'a ty_entry`). Entries are compared
/// by their unique tag.
pub struct Entry {
  ename : String
  priv etag : Int32
}

///|
pub impl Eq for Entry with fn equal(self, other) {
  self.etag == other.etag
}

///|
pub impl Show for Entry with fn output(self, logger) {
  logger.write_string("<entry \{self.ename}>")
}

///|
/// Grammar symbols (`ty_symbol`).
pub(all) enum Symbol[P] {
  Stoken(P)
  Stokens(Array[P])
  Slist1(Symbol[P])
  Slist1sep(Symbol[P], Symbol[P])
  Slist0(Symbol[P])
  Slist0sep(Symbol[P], Symbol[P])
  Sopt(Symbol[P])
  Sself
  Snext
  Snterm(Entry)
  Snterml(Entry, String)
  Stree(Tree[P])
}

///|
/// Rule trees (`ty_tree`). `Node(node, son, brother)`.
pub(all) enum Tree[P] {
  Node(Symbol[P], Tree[P], Tree[P])
  LocAct(Obj)
  DeadEnd
}

///|
/// Rules (`ty_rule`): `TNext(r, s)` appends symbol `s` at the end of `r`.
pub(all) enum Rule[P] {
  TStop
  TNext(Rule[P], Symbol[P])
}

///|
/// `'a Rules.t` (`TRules`): a rule and its curried action, used inside
/// `Symbol::rules` (anonymous sub-rules).
pub struct Rules[P] {
  priv rule : Rule[P]
  priv act : Obj
}

///|
/// `'a Production.t` (`TProd`): a rule of an entry and its curried action.
pub struct Production[P] {
  priv rule : Rule[P]
  priv act : Obj
}

///|
/// A level of an entry (`ty_rec_level`).
priv struct Level[P] {
  assoc : GAssoc
  lname : String?
  lsuffix : Tree[P]
  lprefix : Tree[P]
}

///|
/// Result of a parser: `Err(())` is a recoverable failure where no token
/// has been consumed since the last choice point (`'a parser_v`).
pub type ParserV = Result[Obj, Unit]

///|
pub type ParserT[K, T, P] = (GState[K, T, P], LStream[K, T]) -> ParserV raise

///|
type StartP[K, T, P] = (GState[K, T, P], Int32, LStream[K, T]) -> ParserV raise

///|
type ContP[K, T, P] = (
  GState[K, T, P],
  Int32?,
  Int32,
  LPosition[K, T],
  Obj,
  LStream[K, T],
) -> ParserV raise

///|
/// `'a parser_fun`: a hand-written parser used as an entry.
pub type ParserFun[K, T] = (K, LStream[K, T]) -> ParserV raise

///|
priv enum Desc[K, T, P] {
  Dlevels(Array[Level[P]])
  Dparser(ParserFun[K, T])
}

///|
/// `entry_data`: the description of an entry and its compiled parsers.
priv struct EntryData[K, T, P] {
  eentry : Entry
  edesc : Desc[K, T, P]
  estart : StartP[K, T, P]
  econtinue : ContP[K, T, P]
}

///|
/// The entry state (`EState.t`): maps entries to their data.
pub struct EState[K, T, P] {
  priv map : @sorted_map.SortedMap[Int32, EntryData[K, T, P]]
}

///|
pub fn[K, T, P] EState::empty() -> EState[K, T, P] {
  { map: @sorted_map.SortedMap::empty(), }
}

///|
/// The grammar state (`GState.t`).
pub(all) struct GState[K, T, P] {
  estate : EState[K, T, P]
  kwstate : K
  has_non_assoc : Bool
}

///|
/// The result of `GMake (L)`: a grammar engine for the lexer `L`.
pub struct Grammar[K, T, P, S] {
  lexer : Lexer[K, T, P, S]
}

///|
pub fn[K, T, P, S] Grammar::new(
  lexer : Lexer[K, T, P, S],
) -> Grammar[K, T, P, S] {
  { lexer, }
}

///|
fn[K, T, P] get_entry(
  gstate : GState[K, T, P],
  e : Entry,
) -> EntryData[K, T, P] {
  match gstate.estate.map.get(e.etag) {
    Some(d) => d
    None => abort("get_entry: entry \{e.ename} not found")
  }
}

// ---------------------------------------------------------------------------
// Rule insertion
// ---------------------------------------------------------------------------

///|
fn[P] derive_eps(s : Symbol[P]) -> Bool {
  match s {
    Slist0(_) | Slist0sep(_, _) | Sopt(_) => true
    Stree(t) => tree_derive_eps(t)
    Slist1(_)
    | Slist1sep(_, _)
    | Snterm(_)
    | Snterml(_, _)
    | Snext
    | Sself
    | Stoken(_)
    | Stokens(_) => false
  }
}

///|
fn[P] tree_derive_eps(t : Tree[P]) -> Bool {
  match t {
    LocAct(_) => true
    Node(s, son, bro) =>
      (derive_eps(s) && tree_derive_eps(son)) || tree_derive_eps(bro)
    DeadEnd => false
  }
}

///|
fn eq_entry(e1 : Entry, e2 : Entry) -> Bool {
  e1.etag == e2.etag
}

///|
fn[K, T, P, S] Grammar::tok_pattern_eq_list(
  self : Grammar[K, T, P, S],
  pl1 : Array[P],
  pl2 : Array[P],
) -> Bool {
  if pl1.length() != pl2.length() {
    return false
  }
  for i in 0..<pl1.length() {
    if !(self.lexer.tok_pattern_eq)(pl1[i], pl2[i]) {
      return false
    }
  }
  true
}

///|
fn[K, T, P, S] Grammar::eq_symbol(
  self : Grammar[K, T, P, S],
  s1 : Symbol[P],
  s2 : Symbol[P],
) -> Bool {
  match (s1, s2) {
    (Snterm(e1), Snterm(e2)) => eq_entry(e1, e2)
    (Snterml(e1, l1), Snterml(e2, l2)) => l1 == l2 && eq_entry(e1, e2)
    (Slist0(s1), Slist0(s2)) => self.eq_symbol(s1, s2)
    (Slist0sep(s1, sep1), Slist0sep(s2, sep2)) =>
      self.eq_symbol(s1, s2) && self.eq_symbol(sep1, sep2)
    (Slist1(s1), Slist1(s2)) => self.eq_symbol(s1, s2)
    (Slist1sep(s1, sep1), Slist1sep(s2, sep2)) =>
      self.eq_symbol(s1, s2) && self.eq_symbol(sep1, sep2)
    (Sopt(s1), Sopt(s2)) => self.eq_symbol(s1, s2)
    (Stree(_), Stree(_)) => false
    (Sself, Sself) => true
    (Snext, Snext) => true
    (Stoken(p1), Stoken(p2)) => (self.lexer.tok_pattern_eq)(p1, p2)
    (Stokens(pl1), Stokens(pl2)) => self.tok_pattern_eq_list(pl1, pl2)
    _ => false
  }
}

///|
fn[K, T, P, S] Grammar::is_before(
  self : Grammar[K, T, P, S],
  s1 : Symbol[P],
  s2 : Symbol[P],
) -> Bool {
  match (s1, s2) {
    (Stoken(p1), Stoken(p2)) =>
      (self.lexer.tok_pattern_exact)(p1) && !(self.lexer.tok_pattern_exact)(p2)
    (Stoken(_), _) => true
    _ => false
  }
}

///|
/// `get_symbols`: the symbols of a rule, in order.
fn[P] get_symbols(r : Rule[P]) -> Array[Symbol[P]] {
  let rev = []
  let mut r = r
  while true {
    match r {
      TStop => break
      TNext(r1, s) => {
        rev.push(s)
        r = r1
      }
    }
  }
  rev.rev_in_place()
  rev
}

///|
fn[P] rule_length(r : Rule[P]) -> Int32 {
  let mut n = 0
  let mut r = r
  while true {
    match r {
      TStop => break
      TNext(r1, _) => {
        n += 1
        r = r1
      }
    }
  }
  n
}

///|
/// `insert_tree entry_name gsymbols action tree`: merge the rule
/// `gsymbols -> action` into `tree`, factorizing common prefixes.
fn[K, T, P, S] Grammar::insert_tree(
  self : Grammar[K, T, P, S],
  _entry_name : String,
  gsymbols : ArrayView[Symbol[P]],
  action : Obj,
  tree : Tree[P],
) -> Tree[P] {
  self.insert(gsymbols, tree, action)
}

///|
fn[K, T, P, S] Grammar::insert(
  self : Grammar[K, T, P, S],
  symbols : ArrayView[Symbol[P]],
  tree : Tree[P],
  action : Obj,
) -> Tree[P] {
  if symbols.length() > 0 {
    // descent in tree at symbol [s]
    self.insert_in_tree(symbols[0], symbols[1:], tree, action)
  } else {
    // insert the action
    match tree {
      Node(s, son, bro) => Node(s, son, self.insert(symbols, bro, action))
      // "<W> Grammar extension: some rule has been masked" (disabled in OCaml)
      LocAct(_) => LocAct(action)
      DeadEnd => LocAct(action)
    }
  }
}

///|
fn[K, T, P, S] Grammar::insert_in_tree(
  self : Grammar[K, T, P, S],
  s : Symbol[P],
  sl : ArrayView[Symbol[P]],
  tree : Tree[P],
  action : Obj,
) -> Tree[P] {
  match self.try_insert(s, sl, tree, action) {
    Some(t) => t
    None => Node(s, self.insert(sl, DeadEnd, action), tree)
  }
}

///|
fn[K, T, P, S] Grammar::try_insert(
  self : Grammar[K, T, P, S],
  symb : Symbol[P],
  symbl : ArrayView[Symbol[P]],
  tree : Tree[P],
  action : Obj,
) -> Tree[P]? {
  match tree {
    Node(symb1, son, bro) =>
      // merging rule [symb; symbl -> action] in tree [symb1; son | bro]
      if self.eq_symbol(symb, symb1) {
        // reducing merge of [symb; symbl -> action] with [symb1; son] to
        // merge of [symbl -> action] with [son]
        let son = self.insert(symbl, son, action)
        Some(Node(symb1, son, bro))
      } else if self.is_before(symb1, symb) ||
        (derive_eps(symb) && !derive_eps(symb1)) {
        // inserting new rule after current rule, i.e. in [bro]
        let bro = match self.try_insert(symb, symbl, bro, action) {
          Some(bro) => bro // could insert in [bro]
          None => {
            // not ok to insert in [bro] or after; we insert now
            let son = self.insert(symbl, DeadEnd, action)
            Node(symb, son, bro)
          }
        }
        Some(Node(symb1, son, bro))
      } else {
        // should insert in [bro] or before the tree [symb1; son | bro]
        match self.try_insert(symb, symbl, bro, action) {
          Some(bro) => Some(Node(symb1, son, bro))
          None => None // should insert before [symb1; son | bro]
        }
      }
    LocAct(_) | DeadEnd => None
  }
}

///|
/// `srules`: build an anonymous sub-rule symbol (`Stree`) from rules.
fn[K, T, P, S] Grammar::srules(
  self : Grammar[K, T, P, S],
  rl : Array[Rules[P]],
) -> Symbol[P] {
  let mut t : Tree[P] = DeadEnd
  for r in rl {
    let symbols = get_symbols(r.rule)
    t = self.insert_tree("", symbols, r.act, t)
  }
  Stree(t)
}

///|
fn[P] is_level_labelled(n : String, lev : Level[P]) -> Bool {
  match lev.lname {
    Some(n1) => n == n1
    None => false
  }
}

///|
fn[K, T, P, S] Grammar::insert_level(
  self : Grammar[K, T, P, S],
  entry_name : String,
  symbols : Array[Symbol[P]],
  action : Obj,
  slev : Level[P],
) -> Level[P] {
  if symbols.length() > 0 && symbols[0] is Sself {
    // Insert a rule of the form "SELF; ...."
    let lsuffix = self.insert_tree(
      entry_name,
      symbols[1:],
      action,
      slev.lsuffix,
    )
    { ..slev, lsuffix, }
  } else {
    // Insert a rule not starting with SELF
    let lprefix = self.insert_tree(entry_name, symbols, action, slev.lprefix)
    { ..slev, lprefix, }
  }
}

///|
fn[P] empty_lev(lname : String?, assoc : GAssoc?) -> Level[P] {
  let assoc = match assoc {
    Some(a) => a
    None => LeftA
  }
  { assoc, lname, lsuffix: DeadEnd, lprefix: DeadEnd, }
}

///|
fn err_no_level(lev : String, e : String) -> GramFailure {
  GramFailure("Grammar.extend: No level labelled \"\{lev}\" in entry \"\{e}\"")
}

///|
fn[P] get_position(
  entry : Entry,
  position : Position,
  levs : Array[Level[P]],
) -> (Array[Level[P]], Array[Level[P]]) raise GramFailure {
  match position {
    First => ([], levs)
    Last => (levs, [])
    Before(n) => {
      for i, lev in levs {
        if is_level_labelled(n, lev) {
          return (levs[:i].to_owned(), levs[i:].to_owned())
        }
      }
      raise err_no_level(n, entry.ename)
    }
    After(n) => {
      for i, lev in levs {
        if is_level_labelled(n, lev) {
          return (levs[:i + 1].to_owned(), levs[i + 1:].to_owned())
        }
      }
      raise err_no_level(n, entry.ename)
    }
  }
}

///|
fn[P] get_level(
  entry : Entry,
  name : String?,
  levs : Array[Level[P]],
) -> (Array[Level[P]], Level[P], Array[Level[P]]) raise GramFailure {
  match name {
    Some(n) => {
      for i, lev in levs {
        if is_level_labelled(n, lev) {
          return (levs[:i].to_owned(), lev, levs[i + 1:].to_owned())
        }
      }
      raise err_no_level(n, entry.ename)
    }
    None =>
      if levs.length() > 0 {
        ([], levs[0], levs[1:].to_owned())
      } else {
        raise GramFailure(
          "Grammar.extend: No top level in entry \"\{entry.ename}\"",
        )
      }
  }
}

///|
fn[P] change_to_self0(entry : Entry, s : Symbol[P]) -> Symbol[P] {
  match s {
    Snterm(e) => if eq_entry(e, entry) { Sself } else { s }
    x => x
  }
}

///|
/// Replace the top-level occurrences of the entry itself by SELF.
fn[P] change_to_self(entry : Entry, r : Rule[P]) -> Rule[P] {
  match r {
    TStop => TStop
    TNext(r, t) => TNext(change_to_self(entry, r), change_to_self0(entry, t))
  }
}

///|
/// `single_extend_statement`: optional level name, optional
/// associativity, productions.
pub type SingleExtendStatement[P] = (String?, GAssoc?, Array[Production[P]])

///|
/// `extend_statement`.
pub(all) enum ExtendStatement[P] {
  /// Extend an existing level by its optional given name. If None, picks
  /// the topmost level.
  Reuse(String?, Array[Production[P]])
  /// Create levels at the given position.
  Fresh(Position, Array[SingleExtendStatement[P]])
}

///|
fn[P, A] add_symbol_kws(add_kw : (A, P) -> A, lstate : A, s : Symbol[P]) -> A {
  match s {
    Slist0(s) => add_symbol_kws(add_kw, lstate, s)
    Slist1(s) => add_symbol_kws(add_kw, lstate, s)
    Slist0sep(s, t) | Slist1sep(s, t) => {
      let lstate = add_symbol_kws(add_kw, lstate, s)
      add_symbol_kws(add_kw, lstate, t)
    }
    Sopt(s) => add_symbol_kws(add_kw, lstate, s)
    Stree(t) => add_tree_kws(add_kw, lstate, t)
    Stoken(tok) => add_kw(lstate, tok)
    // Only the first token is liable to trigger a keyword effect
    Stokens(toks) =>
      if toks.length() > 0 {
        add_kw(lstate, toks[0])
      } else {
        abort("add_symbol_kws: empty Stokens")
      }
    Snterm(_) | Snterml(_, _) | Snext | Sself => lstate
  }
}

///|
fn[P, A] add_tree_kws(add_kw : (A, P) -> A, lstate : A, t : Tree[P]) -> A {
  match t {
    Node(s, son, bro) => {
      let lstate = add_symbol_kws(add_kw, lstate, s)
      let lstate = add_tree_kws(add_kw, lstate, bro)
      add_tree_kws(add_kw, lstate, son)
    }
    LocAct(_) | DeadEnd => lstate
  }
}

///|
fn[P, A] add_rule_kws(add_kw : (A, P) -> A, lstate : A, r : Rule[P]) -> A {
  match r {
    TStop => lstate
    TNext(r, s) => {
      let lstate = add_symbol_kws(add_kw, lstate, s)
      add_rule_kws(add_kw, lstate, r)
    }
  }
}

///|
/// `add_extend_kws add_kw lstate ext`: fold `add_kw` over the token
/// patterns of an extension statement (used to register keywords).
pub fn[P, A] add_extend_kws(
  add_kw : (A, P) -> A,
  lstate : A,
  ext : ExtendStatement[P],
) -> A {
  fn add_ps(lstate : A, ps : Array[Production[P]]) -> A {
    let mut lstate = lstate
    for p in ps {
      lstate = add_rule_kws(add_kw, lstate, p.rule)
    }
    lstate
  }

  match ext {
    Reuse(_, ps) => add_ps(lstate, ps)
    Fresh(_, sts) => {
      let mut lstate = lstate
      for st in sts {
        lstate = add_ps(lstate, st.2)
      }
      lstate
    }
  }
}

///|
fn[K, T, P, S] Grammar::add_prod(
  self : Grammar[K, T, P, S],
  entry : Entry,
  lev : Level[P],
  prod : Production[P],
) -> Level[P] {
  let symbols = change_to_self(entry, prod.rule)
  let symbols = get_symbols(symbols)
  self.insert_level(entry.ename, symbols, prod.act, lev)
}

///|
fn[K, T, P, S] Grammar::levels_of_rules(
  self : Grammar[K, T, P, S],
  entry : Entry,
  edata : EntryData[K, T, P],
  st : ExtendStatement[P],
) -> Array[Level[P]] raise GramFailure {
  let elev = match edata.edesc {
    Dlevels(elev) => elev
    Dparser(_) =>
      raise GramFailure(
        "Grammar.extend: entry not extensible: \"\{entry.ename}\"",
      )
  }
  match st {
    Reuse(_, prods) if prods.length() == 0 => elev
    Reuse(name, prods) => {
      let (levs1, lev, levs2) = get_level(entry, name, elev)
      let mut lev = lev
      for prod in prods {
        lev = self.add_prod(entry, lev, prod)
      }
      [..levs1, lev, ..levs2]
    }
    Fresh(position, rules) => {
      let (levs1, levs2) = get_position(entry, position, elev)
      let levs = []
      for rule in rules {
        let (lname, assoc, prods) = rule
        let mut lev = empty_lev(lname, assoc)
        for prod in prods {
          lev = self.add_prod(entry, lev, prod)
        }
        levs.push(lev)
      }
      [..levs1, ..levs, ..levs2]
    }
  }
}

// ---------------------------------------------------------------------------
// Printing
// ---------------------------------------------------------------------------

///|
/// Used for printing and iteration.
priv enum ExSymbols[P] {
  ExNil
  ExCns(Symbol[P], Array[ExSymbols[P]])
}

///|
fn[P] ex_cns(
  flatten : Bool,
  n : Symbol[P],
  s : Array[ExSymbols[P]],
) -> Array[ExSymbols[P]] {
  if flatten {
    s.map(s => ExCns(n, [s]))
  } else {
    [ExCns(n, s)]
  }
}

///|
fn[P] ex_tree(flatten : Bool, t : Tree[P]) -> Array[ExSymbols[P]] {
  match t {
    DeadEnd => []
    LocAct(_) => [ExNil]
    Node(n, s, b) => {
      let s = ex_tree(flatten, s)
      [..ex_cns(flatten, n, s), ..ex_tree(flatten, b)]
    }
  }
}

///|
fn string_escaped(s : String) -> String {
  let b = StringBuilder()
  for c in s {
    match c {
      '"' => b.write_string("\\\"")
      '\\' => b.write_string("\\\\")
      '\n' => b.write_string("\\n")
      '\t' => b.write_string("\\t")
      '\r' => b.write_string("\\r")
      '\b' => b.write_string("\\b")
      c => b.write_char(c)
    }
  }
  b.to_string()
}

///|
/// `pp_print_string`: Format counts the bytes of the string, not its
/// characters (unlike `Pp.str`).
fn fmt_string(s : String) -> @lib.Pp {
  @lib.sized_str(@clib.CString::byte_length(s), s)
}

///|
/// `print_str ppf s`
fn print_str(s : String) -> @lib.Pp {
  fmt_string("\"" + string_escaped(s) + "\"")
}

///|
/// The printers below build the document that upstream writes on a
/// `Format` formatter: `@[<hov n>` ... `@]` is `@lib.hov`, `@[<v 0>` is
/// `@lib.v`, `@ ` is `@lib.spc`, `@,` is `@lib.cut`, `@;<1 2>` is
/// `@lib.brk(1, 2)` and `pp_force_newline` is `@lib.fnl`; `print_entry`
/// renders it at Format's default geometry (margin 78, maximal indentation
/// 68), as upstream's `Format.formatter_of_buffer` does.
priv struct Printer[K] {
  kwstate : K
  flatten : Bool
}

///|
/// The separator of `print_level`: `pp_force_newline` or `pp_print_space`.
priv enum LevelSep {
  ForceNewline
  Space
}

///|
fn LevelSep::pp(self : LevelSep) -> @lib.Pp {
  match self {
    ForceNewline => @lib.fnl()
    Space => @lib.spc()
  }
}

///|
fn[K, T, P, S] Grammar::print_token(
  self : Grammar[K, T, P, S],
  pr : Printer[K],
  b : Bool,
  p : P,
) -> @lib.Pp {
  match (self.lexer.tok_pattern_strings)(pr.kwstate, p) {
    ("", Some(s)) => print_str(s)
    (con, Some(prm)) =>
      if b {
        fmt_string(con) + @lib.spc() + print_str(prm)
      } else {
        fmt_string("(") +
        fmt_string(con) +
        @lib.spc() +
        print_str(prm) +
        fmt_string(")")
      }
    (con, None) => fmt_string(con)
  }
}

///|
fn[K, T, P, S] Grammar::print_tokens(
  self : Grammar[K, T, P, S],
  pr : Printer[K],
  pl : Array[P],
) -> @lib.Pp {
  guard! pl.length() > 0
  let mut d = fmt_string("[") + self.print_token(pr, true, pl[0])
  for p in pl[1:] {
    d = d + fmt_string(";") + @lib.spc() + self.print_token(pr, true, p)
  }
  d + fmt_string("]")
}

///|
fn[K, T, P, S] Grammar::print_symbol(
  self : Grammar[K, T, P, S],
  pr : Printer[K],
  s : Symbol[P],
) -> @lib.Pp {
  match s {
    Slist0(s) => fmt_string("LIST0 ") + self.print_symbol1(pr, s)
    Slist0sep(s, t) =>
      fmt_string("LIST0 ") +
      self.print_symbol1(pr, s) +
      fmt_string(" SEP ") +
      self.print_symbol1(pr, t)
    Slist1(s) => fmt_string("LIST1 ") + self.print_symbol1(pr, s)
    Slist1sep(s, t) =>
      fmt_string("LIST1 ") +
      self.print_symbol1(pr, s) +
      fmt_string(" SEP ") +
      self.print_symbol1(pr, t)
    Sopt(s) => fmt_string("OPT ") + self.print_symbol1(pr, s)
    Stoken(p) => self.print_token(pr, true, p)
    Stokens(pl) if pl.length() == 1 => self.print_token(pr, true, pl[0])
    Stokens(pl) => self.print_tokens(pr, pl)
    Snterml(e, l) => fmt_string("\{e.ename} LEVEL ") + print_str(l)
    s => self.print_symbol1(pr, s)
  }
}

///|
fn[K, T, P, S] Grammar::print_symbol1(
  self : Grammar[K, T, P, S],
  pr : Printer[K],
  s : Symbol[P],
) -> @lib.Pp {
  match s {
    Snterm(e) => fmt_string(e.ename)
    Sself => fmt_string("SELF")
    Snext => fmt_string("NEXT")
    Stoken(p) => self.print_token(pr, false, p)
    Stokens(pl) if pl.length() == 1 => self.print_token(pr, false, pl[0])
    Stokens(pl) => self.print_tokens(pr, pl)
    Stree(t) => self.print_level(pr, Space, ex_tree(pr.flatten, t))
    s => fmt_string("(") + self.print_symbol(pr, s) + fmt_string(")")
  }
}

///|
fn[K, T, P, S] Grammar::print_rule(
  self : Grammar[K, T, P, S],
  pr : Printer[K],
  symbols : ExSymbols[P],
) -> @lib.Pp {
  let mut d = @lib.mt()
  let mut sep = @lib.mt()
  let mut symbols = symbols
  while true {
    match symbols {
      ExNil => break
      ExCns(symbol, rest) => {
        d = d + sep + self.print_symbol(pr, symbol)
        if rest is [symbols1] {
          sep = fmt_string(";") + @lib.spc()
          symbols = symbols1
        } else {
          d = d +
            fmt_string(";") +
            @lib.spc() +
            self.print_level(pr, ForceNewline, rest)
          break
        }
      }
    }
  }
  @lib.hov(0, d)
}

///|
fn[K, T, P, S] Grammar::print_level(
  self : Grammar[K, T, P, S],
  pr : Printer[K],
  sep : LevelSep,
  rules : Array[ExSymbols[P]],
) -> @lib.Pp {
  let mut d = fmt_string("[ ")
  for i, rule in rules {
    if i > 0 {
      d = d + sep.pp() + fmt_string("| ")
    }
    d = d + self.print_rule(pr, rule)
  }
  @lib.hov(0, d + fmt_string(" ]"))
}

///|
fn[P] ex_level(flatten : Bool, lev : Level[P]) -> Array[ExSymbols[P]] {
  let suff = ex_tree(flatten, lev.lsuffix)
  let lrec = if suff.length() == 0 { [] } else { ex_cns(flatten, Sself, suff) }
  [..lrec, ..ex_tree(flatten, lev.lprefix)]
}

///|
fn[K, T, P, S] Grammar::print_levels(
  self : Grammar[K, T, P, S],
  pr : Printer[K],
  elev : Array[Level[P]],
) -> @lib.Pp {
  let mut d = @lib.mt()
  for i, lev in elev {
    if i > 0 {
      d = d + @lib.cut() + fmt_string("| ")
    }
    let rules = ex_level(pr.flatten, lev)
    let name = match lev.lname {
      Some(n) => print_str(n) + @lib.brk(1, 2)
      None => @lib.mt()
    }
    let assoc = fmt_string(
      match lev.assoc {
        BothA => "BOTHA"
        LeftA => "LEFTA"
        RightA => "RIGHTA"
        NonA => "NONA"
      },
    )
    d = d +
      @lib.hov(2, name + assoc) +
      @lib.brk(1, 2) +
      self.print_level(pr, ForceNewline, rules)
  }
  d
}

///|
/// `print_entry ~flatten gstate ppf e` on a fresh formatter of default
/// geometry, flushed.
fn[K, T, P, S] Grammar::print_entry(
  self : Grammar[K, T, P, S],
  flatten : Bool,
  gstate : GState[K, T, P],
  e : Entry,
) -> String {
  let pr = { kwstate: gstate.kwstate, flatten, }
  let body = match get_entry(gstate, e).edesc {
    Dlevels(elev) => self.print_levels(pr, elev)
    Dparser(_) => fmt_string("<parser>")
  }
  let d = @lib.v(0, fmt_string("[ ") + body + fmt_string(" ]"))
  d.to_string_with(margin=78)
}

// ---------------------------------------------------------------------------
// Error messages
// ---------------------------------------------------------------------------

///|
fn[K, T, P, S] Grammar::name_of_symbol(
  self : Grammar[K, T, P, S],
  entry : Entry,
  s : Symbol[P],
) -> String {
  match s {
    Snterm(e) => "[" + e.ename + "]"
    Snterml(e, l) => "[" + e.ename + " level " + l + "]"
    Sself | Snext => "[" + entry.ename + "]"
    Stoken(tok) => (self.lexer.tok_text)(tok)
    Stokens(tokl) => tokl.map(self.lexer.tok_text).join(" ")
    Slist0(_)
    | Slist1sep(_, _)
    | Slist1(_)
    | Slist0sep(_, _)
    | Sopt(_)
    | Stree(_) => abort("name_of_symbol")
  }
}

///|
/// `get_token_list`: collect a maximal chain of tokens with no brothers.
/// Returns the last token and the reversed list of previous ones.
fn[P] get_token_list(last_tok : P, tree : Tree[P]) -> (P, Array[P])? {
  let rev_tokl = []
  let mut last_tok = last_tok
  let mut tree = tree
  while true {
    match tree {
      Node(Stoken(tok), son, DeadEnd) => {
        rev_tokl.push(last_tok)
        last_tok = tok
        tree = son
      }
      _ => break
    }
  }
  if rev_tokl.length() == 0 {
    None
  } else {
    Some((last_tok, rev_tokl))
  }
}

///|
fn[K, T, P, S] Grammar::name_of_symbol_failed(
  self : Grammar[K, T, P, S],
  entry : Entry,
  s : Symbol[P],
) -> String {
  match s {
    Slist0(s) => self.name_of_symbol_failed(entry, s)
    Slist0sep(s, _) => self.name_of_symbol_failed(entry, s)
    Slist1(s) => self.name_of_symbol_failed(entry, s)
    Slist1sep(s, _) => self.name_of_symbol_failed(entry, s)
    Sopt(s) => self.name_of_symbol_failed(entry, s)
    Stree(t) => self.name_of_tree_failed(entry, t)
    s => self.name_of_symbol(entry, s)
  }
}

///|
fn[K, T, P, S] Grammar::name_of_tree_failed(
  self : Grammar[K, T, P, S],
  entry : Entry,
  t : Tree[P],
) -> String {
  match t {
    Node(s, son, bro) => {
      let tokl = match s {
        Stoken(tok) => get_token_list(tok, son)
        _ => None
      }
      let txt = match tokl {
        None => {
          let txt = self.name_of_symbol_failed(entry, s)
          match (s, son) {
            (Sopt(_), Node(_, _, _)) =>
              txt + " or " + self.name_of_tree_failed(entry, son)
            _ => txt
          }
        }
        Some((last_tok, rev_tokl)) => {
          // build_str: tokens in order, last one at the end
          let mut s = (self.lexer.tok_text)(last_tok)
          for tok in rev_tokl {
            s = (self.lexer.tok_text)(tok) + " " + s
          }
          s
        }
      }
      match bro {
        DeadEnd => txt
        LocAct(_) => "nothing else"
        Node(_, _, _) => txt + " or " + self.name_of_tree_failed(entry, bro)
      }
    }
    DeadEnd => "???"
    LocAct(_) => "nothing else"
  }
}

///|
fn[K, T, P, S] Grammar::tree_failed(
  self : Grammar[K, T, P, S],
  entry : Entry,
  prev_symb_result : Obj,
  prev_symb : Symbol[P],
  tree : Tree[P],
) -> String {
  let txt = self.name_of_tree_failed(entry, tree)
  let is_nil = match prev_symb_result {
    List(l) => l.length() == 0
    _ => false
  }
  let txt = match prev_symb {
    Slist0(s) | Slist1(s) => {
      let txt1 = self.name_of_symbol_failed(entry, s)
      txt1 + " or " + txt + " expected"
    }
    Slist0sep(s, sep) | Slist1sep(s, sep) =>
      if is_nil {
        let txt1 = self.name_of_symbol_failed(entry, s)
        txt1 + " or " + txt + " expected"
      } else {
        let txt1 = self.name_of_symbol_failed(entry, sep)
        txt1 + " or " + txt + " expected"
      }
    Sopt(_) | Stree(_) => txt + " expected"
    Snterm(_) | Snterml(_, _) | Sself | Snext | Stoken(_) | Stokens(_) =>
      txt + " expected after " + self.name_of_symbol_failed(entry, prev_symb)
  }
  txt + " (in [" + entry.ename + "])"
}

///|
fn[K, T, P, S] Grammar::symb_failed(
  self : Grammar[K, T, P, S],
  entry : Entry,
  prev_symb_result : Obj,
  prev_symb : Symbol[P],
  symb : Symbol[P],
) -> String {
  let tree = Node(symb, DeadEnd, DeadEnd)
  self.tree_failed(entry, prev_symb_result, prev_symb, tree)
}

// ---------------------------------------------------------------------------
// Parsing
// ---------------------------------------------------------------------------

///|
fn[K, T, P] level_number(
  entry : EntryData[K, T, P],
  lab : String,
) -> Int32 raise GramFailure {
  match entry.edesc {
    Dlevels(elev) => {
      for i, lev in elev {
        if is_level_labelled(lab, lev) {
          return i
        }
      }
      raise GramFailure("unknown level " + lab)
    }
    Dparser(_) => raise GramFailure("Not_found")
  }
}

///|
fn[K, T] interval_loc(bpos : LPosition[K, T], epos : LPosition[K, T]) -> Loc {
  let bp = bpos.offset()
  let ep = epos.offset()
  guard! bp <= ep
  if bp == ep {
    let cur = bpos.current()
    cur.after(0, 0)
  } else {
    let next = bpos.next()
    let last = epos.current()
    // both locations come from the same stream: mergeable
    next.merge(last) catch { _ => abort("unreachable") }
  }
}

///|
fn[K, T, P] empty_entry(ename : String) -> StartP[K, T, P] {
  fn(_, _, _) raise { raise ParseError("entry [" + ename + "] is empty") }
}

///|
fn[K, T, P] start_parser_of_entry(
  gstate : GState[K, T, P],
  entry : Entry,
  levn : Int32,
  strm : LStream[K, T],
) -> ParserV raise {
  (get_entry(gstate, entry).estart)(gstate, levn, strm)
}

///|
fn[K, T, P] continue_parser_of_entry(
  gstate : GState[K, T, P],
  entry : Entry,
  levfrom : Int32?,
  levn : Int32,
  bp : LPosition[K, T],
  a : Obj,
  strm : LStream[K, T],
) -> ParserV raise {
  (get_entry(gstate, entry).econtinue)(gstate, levfrom, levn, bp, a, strm)
}

///|
/// `parser_of_tree entry nlevn alevn tree`.
///   nlevn: level for Snext
///   alevn: level for recursive calls on the right-hand side of the rule
///          (depending on associativity)
fn[K, T, P, S] Grammar::parser_of_tree(
  self : Grammar[K, T, P, S],
  entry : Entry,
  nlevn : Int32,
  alevn : Int32,
  tree : Tree[P],
) -> ParserT[K, T, P] {
  match tree {
    DeadEnd => fn(_, _) { Err(()) }
    LocAct(act) => fn(_, _) { Ok(act) }
    // SELF on the right-hand side of the last rule
    Node(Sself, LocAct(act), DeadEnd) =>
      (gstate, strm) => {
        match start_parser_of_entry(gstate, entry, alevn, strm) {
          Ok(a) => Ok(act.apply(a))
          Err(_) => Err(())
        }
      }
    // SELF on the right-hand side of a rule
    Node(Sself, LocAct(act), bro) => {
      let p2 = self.parser_of_tree(entry, nlevn, alevn, bro)
      (gstate, strm) => {
        match start_parser_of_entry(gstate, entry, alevn, strm) {
          Ok(a) => Ok(act.apply(a))
          Err(_) => p2(gstate, strm)
        }
      }
    }
    Node(Stoken(tok), son, DeadEnd) =>
      self.parser_of_token_list(entry, nlevn, alevn, tok, son)
    Node(Stoken(tok), son, bro) => {
      let p2 = self.parser_of_tree(entry, nlevn, alevn, bro)
      let p1 = self.parser_of_token_list(entry, nlevn, alevn, tok, son)
      (gstate, strm) => {
        match p1(gstate, strm) {
          Ok(_) as x => x
          Err(_) => p2(gstate, strm)
        }
      }
    }
    Node(s, son, DeadEnd) => {
      let ps = self.parser_of_symbol(entry, nlevn, s)
      let p1 = self.parser_of_tree(entry, nlevn, alevn, son)
      let p1 = self.parser_cont(p1, entry, s, son)
      (gstate, strm) => {
        let bp = strm.current()
        match ps(gstate, strm) {
          Ok(a) => p1(gstate, bp, a, strm)
          Err(_) => Err(())
        }
      }
    }
    Node(s, son, bro) => {
      let ps = self.parser_of_symbol(entry, nlevn, s)
      let p1 = self.parser_of_tree(entry, nlevn, alevn, son)
      let p1 = self.parser_cont(p1, entry, s, son)
      let p2 = self.parser_of_tree(entry, nlevn, alevn, bro)
      (gstate, strm) => {
        let bp = strm.current()
        match ps(gstate, strm) {
          Ok(a) => p1(gstate, bp, a, strm)
          Err(_) => p2(gstate, strm)
        }
      }
    }
  }
}

///|
fn[K, T, P, S] Grammar::parser_cont(
  self : Grammar[K, T, P, S],
  p1 : ParserT[K, T, P],
  entry : Entry,
  s : Symbol[P],
  son : Tree[P],
) -> (GState[K, T, P], LPosition[K, T], Obj, LStream[K, T]) -> ParserV raise {
  (gstate, bp, a0, strm) => {
    match p1(gstate, strm) {
      Ok(v) => Ok(v.apply(a0))
      Err(_) =>
        // Discard the rule if what has been consumed before failing is
        // the empty sequence (due to some OPT or LIST0); example:
        // « OPT "!"; ident » fails to see an ident and the OPT was resolved
        // into the empty sequence, with application e.g. to being able to
        // safely write « LIST1 [ OPT "!"; id = ident -> id] ».
        if strm.count() == bp.offset() {
          Err(())
        } else {
          raise ParseError(self.tree_failed(entry, a0, s, son))
        }
    }
  }
}

///|
type TokLoop[K, T, P] = (GState[K, T, P], Obj, LStream[K, T]) -> ParserV raise

///|
/// `parser_of_token_list` attempts to look-ahead an arbitrary-long
/// finite sequence of tokens. E.g., in
/// ```text
/// [ [ "foo"; "bar1"; "bar3"; ... -> action1
///   | "foo"; "bar2"; ... -> action2
///   | other-rules ] ]
/// ```
/// compiled as
/// ```text
/// [ [ "foo"; ["bar1"; "bar3"; ... -> action1
///            |"bar2"; ... -> action2]
///   | other-rules ] ]
/// ```
/// this is able to look ahead "foo"; "bar1"; "bar3" and if not found
/// "foo"; "bar1", then, if still not found, "foo"; "bar2" _without_
/// consuming the tokens until it is sure that a longest chain of tokens
/// (before finding non-terminals or the end of the production) is found
/// (and backtracking to [other-rules] if no such longest chain can be
/// found).
fn[K, T, P, S] Grammar::parser_of_token_list(
  self : Grammar[K, T, P, S],
  entry : Entry,
  nlevn : Int32,
  alevn : Int32,
  tok : P,
  tree : Tree[P],
) -> ParserT[K, T, P] {
  let ps = self.token_list_loop(entry, nlevn, alevn, 1, tok, tree)
  let tok_match = self.lexer.tok_match
  (gstate, strm) => {
    match strm.peek(gstate.kwstate) {
      Some(tok1) =>
        match tok_match(tok, tok1) {
          Some(a) =>
            try {
              match ps(gstate, a, strm) {
                Ok(act) => Ok(act.apply(a))
                Err(_) => Err(())
              }
            } catch {
              TokenListFailed(msg) => raise ParseError(msg())
              e => raise e
            }
          None => Err(())
        }
      None => Err(())
    }
  }
}

///|
fn[K, T, P, S] Grammar::token_list_loop(
  self : Grammar[K, T, P, S],
  entry : Entry,
  nlevn : Int32,
  alevn : Int32,
  n : Int32,
  last_tok : P,
  tree : Tree[P],
) -> TokLoop[K, T, P] {
  match tree {
    Node(Stoken(tok), son, bro) => {
      let p2 = self.token_list_loop(entry, nlevn, alevn, n, last_tok, bro)
      let p1 = self.token_list_loop(entry, nlevn, alevn, n + 1, tok, son)
      let tok_match = self.lexer.tok_match
      (gstate, last_a, strm) => {
        let m = match strm.peek_nth(gstate.kwstate, n) {
          Some(t) => tok_match(tok, t)
          None => None
        }
        match m {
          Some(a) =>
            match p1(gstate, a, strm) {
              Ok(act) => Ok(act.apply(a))
              Err(_) =>
                p2(gstate, last_a, strm) catch {
                  TokenListFailed(_) =>
                    raise TokenListFailed(() => {
                      self.tree_failed(entry, a, Stoken(tok), son)
                    })
                  e => raise e
                }
            }
          None =>
            p2(gstate, last_a, strm) catch {
              TokenListFailed(_) =>
                raise TokenListFailed(() => {
                  self.tree_failed(entry, last_a, Stoken(last_tok), tree)
                })
              e => raise e
            }
        }
      }
    }
    DeadEnd => fn(_, _, _) { Err(()) }
    _ => {
      let ps = self.parser_of_tree(entry, nlevn, alevn, tree)
      (gstate, last_a, strm) => {
        for _ in 0..<n {
          strm.junk(gstate.kwstate)
        }
        match ps(gstate, strm) {
          Ok(v) => Ok(v)
          Err(_) =>
            raise TokenListFailed(() => {
              self.tree_failed(entry, last_a, Stoken(last_tok), tree)
            })
        }
      }
    }
  }
}

///|
fn[K, T, P] parse_list(
  ps : ParserT[K, T, P],
  gstate : GState[K, T, P],
  al : Array[Obj],
  strm : LStream[K, T],
) -> Unit raise {
  while true {
    match ps(gstate, strm) {
      Ok(a) => al.push(a)
      Err(_) => break
    }
  }
}

///|
fn[K, T, P, S] Grammar::parser_of_symbol(
  self : Grammar[K, T, P, S],
  entry : Entry,
  nlevn : Int32,
  s : Symbol[P],
) -> ParserT[K, T, P] {
  match s {
    Slist0(s) => {
      let ps = self.parser_of_symbol(entry, nlevn, s)
      (gstate, strm) => {
        let al = []
        parse_list(ps, gstate, al, strm)
        Ok(List(al))
      }
    }
    Slist0sep(symb, sep) => {
      let ps = self.parser_of_symbol(entry, nlevn, symb)
      let pt = self.parser_of_symbol(entry, nlevn, sep)
      (gstate, strm) => {
        match ps(gstate, strm) {
          Ok(a) => {
            let al = [a]
            while true {
              match pt(gstate, strm) {
                Ok(v) => {
                  let a = match ps(gstate, strm) {
                    Ok(a) => a
                    Err(_) =>
                      raise ParseError(self.symb_failed(entry, v, sep, symb))
                  }
                  al.push(a)
                }
                Err(_) => break
              }
            }
            Ok(List(al))
          }
          Err(_) => Ok(List([]))
        }
      }
    }
    Slist1(s) => {
      let ps = self.parser_of_symbol(entry, nlevn, s)
      (gstate, strm) => {
        match ps(gstate, strm) {
          Ok(a) => {
            let al = [a]
            parse_list(ps, gstate, al, strm)
            Ok(List(al))
          }
          Err(_) => Err(())
        }
      }
    }
    Slist1sep(symb, sep) => {
      let ps = self.parser_of_symbol(entry, nlevn, symb)
      let pt = self.parser_of_symbol(entry, nlevn, sep)
      (gstate, strm) => {
        match ps(gstate, strm) {
          Ok(a) => {
            let al = [a]
            while true {
              match pt(gstate, strm) {
                Ok(_) =>
                  match ps(gstate, strm) {
                    Ok(a) => al.push(a)
                    Err(_) => return Err(())
                  }
                Err(_) => break
              }
            }
            Ok(List(al))
          }
          Err(_) => Err(())
        }
      }
    }
    Sopt(s) => {
      let ps = self.parser_of_symbol(entry, nlevn, s)
      (gstate, strm) => {
        match ps(gstate, strm) {
          Ok(a) => Ok(Opt(Some(a)))
          Err(_) => Ok(Opt(None))
        }
      }
    }
    Stree(t) => {
      let pt = self.parser_of_tree(entry, 1, 0, t)
      (gstate, strm) => {
        let bp = strm.current()
        match pt(gstate, strm) {
          Ok(a) => {
            let ep = strm.current()
            let loc = interval_loc(bp, ep)
            Ok(a.apply(Loc(loc)))
          }
          Err(_) => Err(())
        }
      }
    }
    Snterm(e) => (gstate, strm) => start_parser_of_entry(gstate, e, 0, strm)
    Snterml(e, l) =>
      (gstate, strm) => {
        start_parser_of_entry(
          gstate,
          e,
          level_number(get_entry(gstate, e), l),
          strm,
        )
      }
    Sself => (gstate, strm) => start_parser_of_entry(gstate, entry, 0, strm)
    Snext => (gstate, strm) => start_parser_of_entry(gstate, entry, nlevn, strm)
    Stoken(tok) => {
      let p = self.parser_of_token(tok)
      (gstate, strm) => p(gstate.kwstate, strm)
    }
    Stokens(tokl) => {
      let p = self.parser_of_tokens(tokl)
      (gstate, strm) => p(gstate.kwstate, strm)
    }
  }
}

///|
fn[K, T, P, S] Grammar::parser_of_token(
  self : Grammar[K, T, P, S],
  tok : P,
) -> ParserFun[K, T] {
  let f = self.lexer.tok_match
  (kwstate, strm) => {
    match strm.peek(kwstate) {
      Some(t) =>
        match f(tok, t) {
          Some(r) => {
            strm.junk(kwstate)
            Ok(r)
          }
          None => Err(())
        }
      None => Err(())
    }
  }
}

///|
fn[K, T, P, S] Grammar::parser_of_tokens(
  self : Grammar[K, T, P, S],
  tokl : Array[P],
) -> ParserFun[K, T] {
  let f = self.lexer.tok_match
  (kwstate, strm) => {
    for n, tok in tokl {
      let m = match strm.peek_nth(kwstate, n) {
        Some(t) => f(tok, t)
        None => None
      }
      if m is None {
        return Err(())
      }
    }
    for _ in 0..<tokl.length() {
      strm.junk(kwstate)
    }
    Ok(Unit)
  }
}

///|
/// `start_parser_of_levels entry clevn levels levn strm` goes top-down
/// from level `clevn` to the last level, ignoring rules between `levn` and
/// `clevn`, as if starting from `max(clevn,levn)`. On each rule of the
/// form `prefix` (where `prefix` is a rule not starting with `SELF`), it
/// tries to consume the stream `strm`.
///
/// The interesting case is `entry.estart` which is
/// `start_parser_of_levels entry 0 entry.edesc`, thus practically going
/// from `levn` to the end.
///
/// More schematically, assuming each level has the normalized form
/// ```text
/// level n: [ a = SELF; b = suffix_tree_n -> action_n(a,b)
///          | a = prefix_tree_n -> action'_n(a) ]
/// ```
/// then the main loop does the following:
/// ```text
/// estart n =
///   if prefix_tree_n matches the stream as a then econtinue n (action'_n(a))
///   else start (n+1)
///
/// econtinue n a =
///   if suffix_tree_n matches the stream as b then econtinue n (action_n(a,b))
///   else if n=0 then a else econtinue (n-1) a
/// ```
fn[K, T, P, S] Grammar::start_parser_of_levels(
  self : Grammar[K, T, P, S],
  entry : Entry,
  clevn : Int32,
  levs : ArrayView[Level[P]],
) -> StartP[K, T, P] {
  if levs.length() == 0 {
    return fn(_, _, _) { Err(()) }
  }
  let lev = levs[0]
  let rest = levs[1:]
  let p1 = self.start_parser_of_levels(entry, clevn + 1, rest)
  match lev.lprefix {
    DeadEnd => p1
    tree => {
      let alevn = if lev.assoc.self_on_the_right() { clevn } else { clevn + 1 }
      let p2 = self.parser_of_tree(entry, clevn + 1, alevn, tree)
      if rest.length() == 0 {
        (gstate, levn, strm) => {
          if levn > clevn {
            Err(())
          } else {
            let bp = strm.current()
            match p2(gstate, strm) {
              Ok(act) => {
                let ep = strm.current()
                let a = act.apply(Loc(interval_loc(bp, ep)))
                continue_parser_of_entry(
                  gstate,
                  entry,
                  Some(clevn),
                  levn,
                  bp,
                  a,
                  strm,
                )
              }
              Err(_) => Err(())
            }
          }
        }
      } else {
        (gstate, levn, strm) => {
          if levn > clevn {
            // Skip rules before [levn]
            p1(gstate, levn, strm)
          } else {
            let bp = strm.current()
            match p2(gstate, strm) {
              Ok(act) => {
                let ep = strm.current()
                let a = act.apply(Loc(interval_loc(bp, ep)))
                continue_parser_of_entry(
                  gstate,
                  entry,
                  Some(clevn),
                  levn,
                  bp,
                  a,
                  strm,
                )
              }
              Err(_) => p1(gstate, levn, strm)
            }
          }
        }
      }
    }
  }
}

///|
/// `continue_parser_of_levels entry clevn levels levn bp a strm` goes
/// bottom-up from the last level to level `clevn`, ignoring rules between
/// `levn` and `clevn`, as if stopping at `max(clevn,levn)`. It tries to
/// consume the stream `strm` on the suffix of rules of the form
/// `SELF; suffix` knowing that `a` is what consumed `SELF` at level `levn`
/// (or `levn+1` depending on associativity).
///
/// The interesting case is `entry.econtinue levn bp a` which is
/// `try continue_parser_of_levels entry 0 entry.edesc levn bp a with
/// Failure -> a`, thus practically going from the end to `levn`.
fn[K, T, P, S] Grammar::continue_parser_of_levels(
  self : Grammar[K, T, P, S],
  entry : Entry,
  clevn : Int32,
  levs : ArrayView[Level[P]],
) -> ContP[K, T, P] {
  if levs.length() == 0 {
    return fn(_, _, _, _, _, _) { Err(()) }
  }
  let lev = levs[0]
  let p1 = self.continue_parser_of_levels(entry, clevn + 1, levs[1:])
  match lev.lsuffix {
    DeadEnd => p1
    tree => {
      let alevn = if lev.assoc.self_on_the_right() { clevn } else { clevn + 1 }
      let p2 = self.parser_of_tree(entry, clevn + 1, alevn, tree)
      (gstate, levfrom, levn, bp, a, strm) => {
        let levfrom_below_clevn = match levfrom {
          Some(levfrom) =>
            levfrom < clevn ||
            (levfrom == clevn && !lev.assoc.self_on_the_left())
          None => false
        }
        // Apply the lsuffix continuation if the level is in the interval
        // [levn;levfrom]
        if levn > clevn {
          // Skip rules before [levn]
          p1(gstate, levfrom, levn, bp, a, strm)
        } else if levfrom_below_clevn {
          Err(())
        } else {
          match p1(gstate, levfrom, levn, bp, a, strm) {
            Ok(_) as c => c
            Err(_) =>
              match p2(gstate, strm) {
                Err(_) => Err(())
                Ok(act) => {
                  let ep = strm.current()
                  let a = act.apply(a).apply(Loc(interval_loc(bp, ep)))
                  if gstate.has_non_assoc && lev.assoc == NonA {
                    if clevn == levn {
                      Ok(a)
                    } else {
                      continue_parser_of_entry(
                        gstate,
                        entry,
                        Some(clevn - 1),
                        levn,
                        bp,
                        a,
                        strm,
                      )
                    }
                  } else {
                    continue_parser_of_entry(
                      gstate,
                      entry,
                      Some(clevn),
                      levn,
                      bp,
                      a,
                      strm,
                    )
                  }
                }
              }
          }
        }
      }
    }
  }
}

///|
/// Don't use Lazy because if it gets interrupted it is unrecoverable.
fn[A] lazy_fun(f : () -> A) -> () -> A {
  let r : Ref[A?] = Ref(None)
  fn() {
    match r.val {
      Some(f) => f
      None => {
        let v = f()
        r.val = Some(v)
        v
      }
    }
  }
}

///|
fn[K, T, P, S] Grammar::make_continue_parser_of_entry(
  self : Grammar[K, T, P, S],
  entry : Entry,
  elev : Array[Level[P]],
) -> ContP[K, T, P] {
  if elev.length() == 0 {
    return fn(_, _, _, _, _, _) { Err(()) }
  }
  let p = lazy_fun(fn() { self.continue_parser_of_levels(entry, 0, elev) })
  (gstate, levfrom, levn, bp, a, strm) => {
    match p()(gstate, levfrom, levn, bp, a, strm) {
      Ok(_) as r => r
      Err(_) => Ok(a)
    }
  }
}

///|
fn[K, T, P, S] Grammar::make_start_parser_of_entry(
  self : Grammar[K, T, P, S],
  entry : Entry,
  elev : Array[Level[P]],
) -> StartP[K, T, P] {
  if elev.length() == 0 {
    return empty_entry(entry.ename)
  }
  let p = lazy_fun(fn() { self.start_parser_of_levels(entry, 0, elev) })
  (gstate, levn, strm) => p()(gstate, levn, strm)
}

///|
fn[K, T, P, S] Grammar::make_entry_data(
  self : Grammar[K, T, P, S],
  entry : Entry,
  elev : Array[Level[P]],
) -> EntryData[K, T, P] {
  {
    eentry: entry,
    edesc: Dlevels(elev),
    estart: self.make_start_parser_of_entry(entry, elev),
    econtinue: self.make_continue_parser_of_entry(entry, elev),
  }
}

// ---------------------------------------------------------------------------
// Extend syntax
// ---------------------------------------------------------------------------

///|
fn[K, T, P] add_entry(
  estate : EState[K, T, P],
  e : Entry,
  v : EntryData[K, T, P],
) -> EState[K, T, P] {
  guard! !estate.map.contains(e.etag)
  { map: estate.map.insert(e.etag, v), }
}

///|
/// `safe_extend estate entry statement`: extend `entry` with the rules of
/// `statement`, returning the new entry state.
pub fn[K, T, P, S] Grammar::safe_extend(
  self : Grammar[K, T, P, S],
  estate : EState[K, T, P],
  entry : Entry,
  statement : ExtendStatement[P],
) -> EState[K, T, P] raise GramFailure {
  let edata = match estate.map.get(entry.etag) {
    Some(d) => d
    None => raise GramFailure("modify_entry: \{entry.ename} not found")
  }
  let elev = self.levels_of_rules(entry, edata, statement)
  { map: estate.map.insert(entry.etag, self.make_entry_data(entry, elev)), }
}

// ---------------------------------------------------------------------------
// Parsable
// ---------------------------------------------------------------------------

///|
/// `Parsable.t`: a token stream together with the lexer state.
pub struct Parsable[K, T, S] {
  priv pa_tok_strm : LStream[K, T]
  priv lexer_state : Ref[S]
}

///|
/// `Parsable.make ?loc strm`: build a parsable from the character stream
/// `cs`, resuming at position `loc`.
pub fn[K, T, P, S] Grammar::parsable(
  self : Grammar[K, T, P, S],
  loc? : Loc,
  cs : Stream[Unit, Char],
) -> Parsable[K, T, S] {
  let lx = self.lexer
  let lexer_state = Ref((lx.state_init)())
  (lx.state_set)(lexer_state.val)
  let ts = (lx.tok_func)(loc, cs)
  lexer_state.val = (lx.state_get)()
  { pa_tok_strm: ts, lexer_state, }
}

///|
pub fn[K, T, P, S] Grammar::parsable_comments(
  self : Grammar[K, T, P, S],
  p : Parsable[K, T, S],
) -> Array[((Int32, Int32), String)] {
  (self.lexer.state_get_comments)(p.lexer_state.val)
}

///|
pub fn[K, T, P, S] Grammar::parsable_drop_comments(
  self : Grammar[K, T, P, S],
  p : Parsable[K, T, S],
) -> Unit {
  p.lexer_state.val = (self.lexer.state_drop_comments)(p.lexer_state.val)
}

///|
/// `Parsable.loc`: the current parsing position.
pub fn[K, T, S] Parsable::loc(self : Parsable[K, T, S]) -> Loc {
  self.pa_tok_strm.current_loc()
}

///|
/// `Parsable.consume pa n gstate`: discard `n` tokens.
pub fn[K, T, P, S] Parsable::consume(
  self : Parsable[K, T, S],
  len : Int32,
  gstate : GState[K, T, P],
) -> Unit raise {
  self.pa_tok_strm.njunk(gstate.kwstate, len)
}

///|
pub fn[K, T, S] Parsable::token_stream(
  self : Parsable[K, T, S],
) -> LStream[K, T] {
  self.pa_tok_strm
}

///|
fn[K, T] relative_loc0(ts : LStream[K, T]) -> Loc {
  // `LStream.get_relative_loc 0 ts`, falling back to the current location
  // at end of stream (the Rocq lexer always ends with an EOI token).
  match ts.strm.data {
    Cons(_, loc, _) => loc
    Nil | Gen(_) => ts.current_loc()
  }
}

///|
fn[K, T, P, S] Grammar::parse_parsable0(
  _self : Grammar[K, T, P, S],
  gstate : GState[K, T, P],
  entry : Entry,
  p : Parsable[K, T, S],
) -> Obj raise {
  let ts = p.pa_tok_strm
  // Build the loc spanning from just after what is consumed (count)
  // up to the further token known to have been read (max_peek).
  fn get_parsing_loc() -> Loc {
    let _ = ts.peek(gstate.kwstate) catch { _ => None }
    let loc1 = ts.max_peek_loc()
    let loc = relative_loc0(ts)
    // both locations come from the same stream: mergeable
    loc.merge(loc1) catch { _ => abort("unreachable") }
  }

  let r = start_parser_of_entry(gstate, entry, 0, ts) catch {
    // a [ParseError] already located (by a nested parse) is relocated, as
    // [Loc.add_loc] does on the exception info
    exn if @lib.Loc::strip(exn) is ParseError(_) =>
      raise @lib.Loc::add_loc(exn, get_parsing_loc())
    // An error produced by the evaluation of the right-hand side of a
    // rule; we leave to the error the responsibility of locating itself
    exc => raise exc
  }
  match r {
    Ok(v) => v
    Err(_) => {
      let loc = get_parsing_loc()
      raise @lib.Loc::add_loc(
        ParseError("illegal begin of " + entry.ename),
        loc,
      )
    }
  }
}

///|
fn[K, T, P, S] Grammar::parse_parsable(
  self : Grammar[K, T, P, S],
  gstate : GState[K, T, P],
  e : Entry,
  p : Parsable[K, T, S],
) -> Obj raise {
  (self.lexer.state_set)(p.lexer_state.val)
  errdefer (self.lexer.state_drop)()
  let c = self.parse_parsable0(gstate, e, p)
  p.lexer_state.val = (self.lexer.state_get)()
  c
}

// ---------------------------------------------------------------------------
// Entry
// ---------------------------------------------------------------------------

///|
fn Entry::fresh(n : String) -> Entry {
  entry_counter.val += 1
  { ename: n, etag: entry_counter.val, }
}

///|
fn[K, T, P] empty_entry_val(e : Entry) -> EntryData[K, T, P] {
  {
    eentry: e,
    edesc: Dlevels([]),
    estart: empty_entry(e.ename),
    econtinue: fn(_, _, _, _, _, _) { abort("econtinue of empty entry") },
  }
}

///|
/// `Entry.make name estate`: a fresh (empty) entry.
pub fn[K, T, P] Entry::make(
  n : String,
  estate : EState[K, T, P],
) -> (EState[K, T, P], Entry) {
  let e = Entry::fresh(n)
  let estate = add_entry(estate, e, empty_entry_val(e))
  (estate, e)
}

///|
pub fn Entry::name(self : Entry) -> String {
  self.ename
}

///|
/// `Entry.parse e p gstate`.
pub fn[K, T, P, S] Grammar::parse(
  self : Grammar[K, T, P, S],
  e : Entry,
  p : Parsable[K, T, S],
  gstate : GState[K, T, P],
) -> Obj raise {
  self.parse_parsable(gstate, e, p)
}

///|
/// `Entry.parse_token_stream e ts gstate`.
pub fn[K, T, P] Entry::parse_token_stream(
  self : Entry,
  ts : LStream[K, T],
  gstate : GState[K, T, P],
) -> ParserV raise {
  start_parser_of_entry(gstate, self, 0, ts)
}

///|
fn[K, T, P] of_parser_val(e : Entry, p : ParserFun[K, T]) -> EntryData[K, T, P] {
  {
    eentry: e,
    estart: (gstate, _, strm) => p(gstate.kwstate, strm),
    econtinue: fn(_, _, _, _, _, _) { Err(()) },
    edesc: Dparser(p),
  }
}

///|
/// `Entry.of_parser name p estate`: an entry defined by a hand-written
/// parser.
pub fn[K, T, P] Entry::of_parser(
  n : String,
  p : ParserFun[K, T],
  estate : EState[K, T, P],
) -> (EState[K, T, P], Entry) {
  let e = Entry::fresh(n)
  let estate = add_entry(estate, e, of_parser_val(e, p))
  (estate, e)
}

///|
/// `Entry.print ~flatten fmt e gstate` (`fprintf ppf "%a@." (print_entry
/// ~flatten gstate) e`), returning a string.
pub fn[K, T, P, S] Grammar::print(
  self : Grammar[K, T, P, S],
  flatten~ : Bool = false,
  e : Entry,
  gstate : GState[K, T, P],
) -> String {
  self.print_entry(flatten, gstate, e) + "\n"
}

///|
/// `Entry.is_empty e gstate`.
pub fn[K, T, P] Entry::is_empty(
  self : Entry,
  gstate : GState[K, T, P],
) -> Bool raise GramFailure {
  match get_entry(gstate, self).edesc {
    Dparser(_) => raise GramFailure("Arbitrary parser entry")
    Dlevels(elev) => elev.length() == 0
  }
}

///|
/// The hand-written parser of an entry made by [Entry::of_parser], if any.
/// (Not in the OCaml API; exposes the `Dparser` description.)
pub fn[K, T, P] Entry::parser_fun(
  self : Entry,
  gstate : GState[K, T, P],
) -> ParserFun[K, T]? {
  match get_entry(gstate, self).edesc {
    Dparser(p) => Some(p)
    Dlevels(_) => None
  }
}

///|
fn[P] iter_in_symbols(f : (Entry) -> Unit, symbols : ExSymbols[P]) -> Unit {
  match symbols {
    ExNil => ()
    ExCns(symbol, symbols) => {
      iter_in_symbol(f, symbol)
      for s in symbols {
        iter_in_symbols(f, s)
      }
    }
  }
}

///|
fn[P] iter_in_symbol(f : (Entry) -> Unit, s : Symbol[P]) -> Unit {
  match s {
    Snterml(e, _) | Snterm(e) => f(e)
    Slist0(s) | Slist1(s) | Sopt(s) => iter_in_symbol(f, s)
    Slist0sep(s, t) | Slist1sep(s, t) => {
      iter_in_symbol(f, s)
      iter_in_symbol(f, t)
    }
    Stoken(_) | Stokens(_) => ()
    Sself | Snext => ()
    Stree(t) =>
      for rule in ex_tree(false, t) {
        iter_in_symbols(f, rule)
      }
  }
}

///|
fn[K, T, P] iter_in(
  gstate : GState[K, T, P],
  f : (Entry) -> Unit,
  e : Entry,
) -> Unit {
  match get_entry(gstate, e).edesc {
    Dparser(_) => ()
    Dlevels(elev) =>
      for lev in elev {
        for rule in ex_level(false, lev) {
          iter_in_symbols(f, rule)
        }
      }
  }
}

///|
/// `Entry.all_in () gstate`: all the entries of the state, by name.
pub fn[K, T, P] Entry::all_in(
  gstate : GState[K, T, P],
) -> @sorted_map.SortedMap[String, Array[Entry]] {
  gstate.estate.map.fold(init=@sorted_map.SortedMap::empty(), fn(acc, _, data) {
    let e = data.eentry
    let l = match acc.get(e.ename) {
      None => [e]
      Some(l) => [e, ..l]
    }
    acc.insert(e.ename, l)
  })
}

///|
/// `Entry.accumulate_in initial gstate`: the entries reachable from
/// `initial`, by name.
pub fn[K, T, P] Entry::accumulate_in(
  initial : Array[Entry],
  gstate : GState[K, T, P],
) -> @sorted_map.SortedMap[String, Array[Entry]] {
  let visited : Ref[@sorted_map.SortedMap[String, Array[Entry]]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  // returns true if [any] was not yet visited
  fn add_visited(any : Entry) -> Bool {
    match visited.val.get(any.ename) {
      None => {
        visited.val = visited.val.insert(any.ename, [any])
        true
      }
      Some(vl) =>
        if vl.contains(any) {
          false
        } else {
          visited.val = visited.val.insert(any.ename, [any, ..vl])
          true
        }
    }
  }

  for e in initial {
    let _ = add_visited(e)
  }
  let todo = [..initial]
  while todo.pop() is Some(e) {
    iter_in(gstate, fn(any) { if add_visited(any) { todo.push(any) } }, e)
  }
  visited.val
}

// ---------------------------------------------------------------------------
// Symbol / Rule / Rules / Production constructors
// ---------------------------------------------------------------------------

///|
pub fn[P] Symbol::nterm(e : Entry) -> Symbol[P] {
  Snterm(e)
}

///|
pub fn[P] Symbol::nterml(e : Entry, l : String) -> Symbol[P] {
  Snterml(e, l)
}

///|
pub fn[P] Symbol::list0(s : Symbol[P]) -> Symbol[P] {
  Slist0(s)
}

///|
pub fn[P] Symbol::list0sep(s : Symbol[P], sep : Symbol[P]) -> Symbol[P] {
  Slist0sep(s, sep)
}

///|
pub fn[P] Symbol::list1(s : Symbol[P]) -> Symbol[P] {
  Slist1(s)
}

///|
pub fn[P] Symbol::list1sep(s : Symbol[P], sep : Symbol[P]) -> Symbol[P] {
  Slist1sep(s, sep)
}

///|
pub fn[P] Symbol::opt(s : Symbol[P]) -> Symbol[P] {
  Sopt(s)
}

///|
/// `Symbol.self`.
pub fn[P] Symbol::self_() -> Symbol[P] {
  Sself
}

///|
/// `Symbol.next`.
pub fn[P] Symbol::next() -> Symbol[P] {
  Snext
}

///|
pub fn[P] Symbol::token(tok : P) -> Symbol[P] {
  Stoken(tok)
}

///|
pub fn[P] Symbol::tokens(tokl : Array[P]) -> Symbol[P] {
  Stokens(tokl)
}

///|
/// `Symbol.rules`: an anonymous sub-rule `[ r1 | ... | rn ]`.
pub fn[K, T, P, S] Grammar::rules(
  self : Grammar[K, T, P, S],
  rl : Array[Rules[P]],
) -> Symbol[P] {
  self.srules(rl)
}

///|
pub fn[P] Rule::stop() -> Rule[P] {
  TStop
}

///|
/// `Rule.next r s`: append `s` at the end of `r`.
pub fn[P] Rule::next(self : Rule[P], s : Symbol[P]) -> Rule[P] {
  TNext(self, s)
}

///|
/// `Rule.next_norec r s` (same as [Rule::next] once the phantom
/// recursion flag is erased).
pub fn[P] Rule::next_norec(self : Rule[P], s : Symbol[P]) -> Rule[P] {
  TNext(self, s)
}

///|
/// Convenience: the rule made of `symbols`, in order.
pub fn[P] Rule::of_array(symbols : Array[Symbol[P]]) -> Rule[P] {
  let mut r = TStop
  for s in symbols {
    r = TNext(r, s)
  }
  r
}

///|
/// `Rules.make r act`, with an uncurried action receiving the semantic
/// values of the rule symbols in order, and the location.
pub fn[P] Rules::make(
  r : Rule[P],
  act : (Array[Obj], Loc) -> Obj raise,
) -> Rules[P] {
  { rule: r, act: curry_action(rule_length(r), act), }
}

///|
/// `Rules.make r act` with an already curried action (`an -> ... -> a1 ->
/// loc -> r`, as in OCaml).
pub fn[P] Rules::make_curried(r : Rule[P], act : Obj) -> Rules[P] {
  { rule: r, act, }
}

///|
/// `Production.make r act`, see [Rules::make].
pub fn[P] Production::make(
  r : Rule[P],
  act : (Array[Obj], Loc) -> Obj raise,
) -> Production[P] {
  { rule: r, act: curry_action(rule_length(r), act), }
}

///|
/// `Production.make r act` with an already curried action.
pub fn[P] Production::make_curried(r : Rule[P], act : Obj) -> Production[P] {
  { rule: r, act, }
}

// ---------------------------------------------------------------------------
// Unsafe / misc
// ---------------------------------------------------------------------------

///|
/// `Unsafe.existing_entry estate e`: re-register an existing entry
/// (as empty) in a state that does not contain it.
pub fn[K, T, P] unsafe_existing_entry(
  estate : EState[K, T, P],
  e : Entry,
) -> EState[K, T, P] {
  add_entry(estate, e, empty_entry_val(e))
}

///|
/// `Unsafe.existing_of_parser estate e p`.
pub fn[K, T, P] unsafe_existing_of_parser(
  estate : EState[K, T, P],
  e : Entry,
  p : ParserFun[K, T],
) -> EState[K, T, P] {
  add_entry(estate, e, of_parser_val(e, p))
}

///|
/// If the symbol is `nterml` returns the level, otherwise `None`.
pub fn[P] level_of_nonterm(sym : Symbol[P]) -> String? {
  match sym {
    Snterml(_, l) => Some(l)
    _ => None
  }
}

///|
fn[P] symbol_is_norec(s : Symbol[P]) -> Bool {
  match s {
    Stoken(_) | Stokens(_) | Snterm(_) | Snterml(_, _) => true
    Slist1(e) | Slist0(e) | Sopt(e) => symbol_is_norec(e)
    Slist1sep(e, sep) | Slist0sep(e, sep) =>
      symbol_is_norec(e) && symbol_is_norec(sep)
    Sself | Snext => false
    Stree(t) => tree_is_norec(t)
  }
}

///|
fn[P] tree_is_norec(t : Tree[P]) -> Bool {
  match t {
    Node(node, son, bro) =>
      symbol_is_norec(node) && tree_is_norec(son) && tree_is_norec(bro)
    LocAct(_) | DeadEnd => true
  }
}

///|
/// `generalize_symbol`: `None` if the symbol mentions SELF or NEXT (the
/// OCaml version also changes the `'self` type index, which is erased).
pub fn[P] generalize_symbol(s : Symbol[P]) -> Symbol[P]? {
  if symbol_is_norec(s) {
    Some(s)
  } else {
    None
  }
}
