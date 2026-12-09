// Reference implementation of the grammar API targeted by coqpp-generated
// code (see the header of src/coqpp/lib/gen.mbt), on top of gramlib, for a
// toy lexer. The future port of parsing/procq.ml is expected to provide the
// same functions (`Procq::entry_make`, `Procq::rule_next`, ...) with the
// Rocq lexer (`Tok.t`/`Tok.p`) instead of the toy one.
//
// Typing. OCaml types rules with GADTs: `('self, 'trec, 'f, 'r) Rule.t`
// where 'f is the type of the semantic action, e.g. `'b -> 'a -> Loc.t ->
// 'r` for a rule `[a; b]`. MoonBit has no GADTs, but the typed builders
// only need to go one way (typed action -> gramlib's erased action), which
// generic records of closures can express:
//
//   * `Entry[T]` pairs a gramlib entry with a `Tag[T]` used to inject its
//     values into `@gramlib.Obj`;
//   * `Symbol[S, T]` is a gramlib symbol producing values of type `T` in an
//     entry whose values have type `S` (needed for SELF/NEXT), with the
//     projection out of `Obj`;
//   * `Rule[S, A, R]` is a gramlib rule whose (curried) action has type
//     `A`, producing an `R`; `conv` turns such an action into gramlib's
//     curried `Obj` action;
//   * `Production[R]`, `Rules[R]`, `ExtendStatement[R]` wait for the tag of
//     the entry (or anonymous rule list) they will produce values for.

///|
/// Raised when a value does not have the type of its symbol (impossible for
/// generated code, which is statically typed).
#derive(Debug)
pub suberror ProcqError {
  ProcqError(String)
}

///|
fn[T] project(tag : @gramlib.Tag[T], o : @gramlib.Obj) -> T raise ProcqError {
  match tag.of_obj(o) {
    Some(v) => v
    None => raise ProcqError("Procq: ill-typed value \{o} for \{tag.name}")
  }
}

///|
/// Namespace of the OCaml module `Procq`.
pub enum Procq {}

///|
type G = @gramlib.Grammar[Unit, Token, Pat, Comments]

///|
type EState = @gramlib.EState[Unit, Token, Pat]

///|
/// The grammar (OCaml: the functor application `Grammar.GMake(CLexer)`).
let grammar : G = @gramlib.Grammar::new(lexer())

///|
/// The global entry state (OCaml: `Procq.gstate`).
let estate : Ref[EState] = Ref(@gramlib.EState::empty())

///|
pub struct Entry[T] {
  entry : @gramlib.Entry
  tag : @gramlib.Tag[T]
}

///|
pub struct Symbol[S, T] {
  sym : @gramlib.Symbol[Pat]
  prj : (@gramlib.Tag[S], @gramlib.Obj) -> T raise
}

///|
pub struct Rule[S, A, R] {
  rule : @gramlib.Rule[Pat]
  conv : (@gramlib.Tag[S], @gramlib.Tag[R], A) -> @gramlib.Obj
}

///|
pub struct Production[R] {
  make : (@gramlib.Tag[R]) -> @gramlib.Production[Pat]
}

///|
pub struct Rules[R] {
  make : (@gramlib.Tag[R]) -> @gramlib.Rules[Pat]
}

///|
pub struct ExtendStatement[R] {
  make : (@gramlib.Tag[R]) -> @gramlib.ExtendStatement[Pat]
}

///|
/// `Procq.TPattern`: an existentially packed token pattern.
pub struct TPattern {
  pat : Pat
}

// ---------------------------------------------------------------------------
// Entries
// ---------------------------------------------------------------------------

///|
/// `Procq.Entry.make`.
pub fn[T] Procq::entry_make(name : String) -> Entry[T] {
  let (es, e) = @gramlib.Entry::make(name, estate.val)
  estate.val = es
  { entry: e, tag: @gramlib.Tag::new(name), }
}

///|
fn gstate() -> @gramlib.GState[Unit, Token, Pat] {
  { estate: estate.val, kwstate: (), has_non_assoc: false, }
}

///|
/// `Procq.Entry.is_empty`.
pub fn[T] Procq::entry_is_empty(e : Entry[T]) -> Bool {
  e.entry.is_empty(gstate()) catch {
    err => abort("Procq.Entry.is_empty: \{err}")
  }
}

///|
/// `Procq.grammar_extend`.
pub fn[T] Procq::grammar_extend(
  e : Entry[T],
  stmt : ExtendStatement[T],
  ignore_kw~ : Bool,
) -> Unit {
  ignore(ignore_kw)
  estate.val = grammar.safe_extend(estate.val, e.entry, (stmt.make)(e.tag)) catch {
    err => abort("Procq.grammar_extend: \{err}")
  }
}

///|
/// `Procq.Fresh`.
pub fn[R] Procq::fresh(
  pos : @gramlib.Position,
  levels : Array[(String?, @gramlib.GAssoc?, Array[Production[R]])],
) -> ExtendStatement[R] {
  {
    make: tag => {
      let ls = levels.map(l => {
        let (label, assoc, prods) = l
        (label, assoc, prods.map(p => (p.make)(tag)))
      })
      Fresh(pos, ls)
    },
  }
}

///|
/// `Procq.Reuse`.
pub fn[R] Procq::reuse(
  level : String?,
  prods : Array[Production[R]],
) -> ExtendStatement[R] {
  { make: tag => Reuse(level, prods.map(p => (p.make)(tag))), }
}

///|
/// Parse a string with an entry (`Procq.parse_string`).
pub fn[T] Procq::parse_string(e : Entry[T], s : String) -> T raise {
  let p = grammar.parsable(@gramlib.Stream::of_string(s))
  project(e.tag, grammar.parse(e.entry, p, gstate()))
}

// ---------------------------------------------------------------------------
// Rules and productions
// ---------------------------------------------------------------------------

///|
/// `Procq.Rule.stop`.
pub fn[S, R] Procq::rule_stop() -> Rule[S, (@lib.Loc) -> R raise, R] {
  {
    rule: @gramlib.Rule::stop(),
    conv: (_, rtag, f) => Fun(l => rtag.to_obj(f(l.to_loc()))),
  }
}

///|
/// `Procq.Rule.next`: the action receives the value of the new (last)
/// symbol first, as in camlp5.
pub fn[S, A, R, B] Procq::rule_next(
  r : Rule[S, A, R],
  s : Symbol[S, B],
) -> Rule[S, (B) -> A raise, R] {
  {
    rule: r.rule.next(s.sym),
    conv: (stag, rtag, f) => Fun(o => (r.conv)(stag, rtag, f((s.prj)(stag, o)))),
  }
}

///|
/// `Procq.Rule.next_norec`.
pub fn[S, A, R, B] Procq::rule_next_norec(
  r : Rule[S, A, R],
  s : Symbol[S, B],
) -> Rule[S, (B) -> A raise, R] {
  {
    rule: r.rule.next_norec(s.sym),
    conv: (stag, rtag, f) => Fun(o => (r.conv)(stag, rtag, f((s.prj)(stag, o)))),
  }
}

///|
/// `Procq.Production.make`.
pub fn[S, A] Procq::production_make(
  r : Rule[S, A, S],
  act : A,
) -> Production[S] {
  {
    make: tag => {
      @gramlib.Production::make_curried(r.rule, (r.conv)(tag, tag, act))
    },
  }
}

///|
/// `Procq.Rules.make`. Anonymous rules cannot use SELF/NEXT, so their self
/// type is irrelevant; it is fixed to `Unit` (OCaml leaves it polymorphic,
/// which would leave an unresolved type variable in MoonBit).
pub fn[A, R] Procq::rules_make(r : Rule[Unit, A, R], act : A) -> Rules[R] {
  {
    make: rtag => {
      let stag : @gramlib.Tag[Unit] = @gramlib.Tag::new("anonymous")
      @gramlib.Rules::make_curried(r.rule, (r.conv)(stag, rtag, act))
    },
  }
}

// ---------------------------------------------------------------------------
// Symbols
// ---------------------------------------------------------------------------

///|
/// `Procq.Symbol.token`.
pub fn[S, T] Procq::symbol_token(p : TokPattern[T]) -> Symbol[S, T] {
  { sym: @gramlib.Symbol::token(p.pat), prj: (_, o) => (p.prj)(o), }
}

///|
/// `Procq.TPattern`.
pub fn[T] Procq::tpattern(p : TokPattern[T]) -> TPattern {
  { pat: p.pat, }
}

///|
/// `Procq.Symbol.tokens`.
pub fn[S] Procq::symbol_tokens(ps : Array[TPattern]) -> Symbol[S, Unit] {
  { sym: @gramlib.Symbol::tokens(ps.map(p => p.pat)), prj: (_, _) => (), }
}

///|
/// `Procq.Symbol.nterm`.
pub fn[S, T] Procq::symbol_nterm(e : Entry[T]) -> Symbol[S, T] {
  { sym: @gramlib.Symbol::nterm(e.entry), prj: (_, o) => project(e.tag, o), }
}

///|
/// `Procq.Symbol.nterml`.
pub fn[S, T] Procq::symbol_nterml(e : Entry[T], level : String) -> Symbol[S, T] {
  {
    sym: @gramlib.Symbol::nterml(e.entry, level),
    prj: (_, o) => project(e.tag, o),
  }
}

///|
/// `Procq.Symbol.self`.
pub fn[S] Procq::symbol_self() -> Symbol[S, S] {
  { sym: @gramlib.Symbol::self_(), prj: (stag, o) => project(stag, o), }
}

///|
/// `Procq.Symbol.next`.
pub fn[S] Procq::symbol_next() -> Symbol[S, S] {
  { sym: @gramlib.Symbol::next(), prj: (stag, o) => project(stag, o), }
}

///|
fn[S, T] list_prj(
  s : Symbol[S, T],
) -> (@gramlib.Tag[S], @gramlib.Obj) -> Array[T] raise {
  (stag, o) => {
    let r = []
    for x in o.to_list() {
      r.push((s.prj)(stag, x))
    }
    r
  }
}

///|
/// `Procq.Symbol.list0`.
pub fn[S, T] Procq::symbol_list0(s : Symbol[S, T]) -> Symbol[S, Array[T]] {
  { sym: @gramlib.Symbol::list0(s.sym), prj: list_prj(s), }
}

///|
/// `Procq.Symbol.list0sep`.
pub fn[S, T, U] Procq::symbol_list0sep(
  s : Symbol[S, T],
  sep : Symbol[S, U],
) -> Symbol[S, Array[T]] {
  { sym: @gramlib.Symbol::list0sep(s.sym, sep.sym), prj: list_prj(s), }
}

///|
/// `Procq.Symbol.list1`.
pub fn[S, T] Procq::symbol_list1(s : Symbol[S, T]) -> Symbol[S, Array[T]] {
  { sym: @gramlib.Symbol::list1(s.sym), prj: list_prj(s), }
}

///|
/// `Procq.Symbol.list1sep`.
pub fn[S, T, U] Procq::symbol_list1sep(
  s : Symbol[S, T],
  sep : Symbol[S, U],
) -> Symbol[S, Array[T]] {
  { sym: @gramlib.Symbol::list1sep(s.sym, sep.sym), prj: list_prj(s), }
}

///|
/// `Procq.Symbol.opt`.
pub fn[S, T] Procq::symbol_opt(s : Symbol[S, T]) -> Symbol[S, T?] {
  {
    sym: @gramlib.Symbol::opt(s.sym),
    prj: (stag, o) => {
      match o.to_opt() {
        Some(x) => Some((s.prj)(stag, x))
        None => None
      }
    },
  }
}

///|
/// `Procq.Symbol.rules`.
pub fn[S, R] Procq::symbol_rules(rs : Array[Rules[R]]) -> Symbol[S, R] {
  let tag : @gramlib.Tag[R] = @gramlib.Tag::new("rules")
  {
    sym: grammar.rules(rs.map(r => (r.make)(tag))),
    prj: (_, o) => project(tag, o),
  }
}
