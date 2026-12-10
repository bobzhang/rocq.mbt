// Port of parsing/procq.ml: the parser of Rocq (the grammar of gramlib
// instantiated with the Rocq lexer, with a global, summary-synchronized
// grammar state).
//
// Typing of the grammar API. OCaml types entries, symbols and rules with
// GADTs: ['a Entry.t], [('self, 'trec, 'a) Symbol.t] and
// [('self, 'trec, 'f, 'r) Rule.t] where ['f] is the type of the semantic
// action (e.g. ['b -> 'a -> Loc.t -> 'r] for a rule [a; b]). MoonBit has no
// GADTs; the typed builders only go one way (typed action -> gramlib's
// erased representation, where every semantic value is a
// [@gramlib.Obj]), which generic records of closures express (this is the
// design of the reference implementation src/coqpp/e2e/procq.mbt):
//   * [Entry[T]] is a gramlib entry with a [Codec[T]] (injection of values
//     of type [T] into [Obj] and projection back, normally through a
//     [@gramlib.Tag[T]]);
//   * [Symbol[S, T]] is a gramlib symbol producing values of type [T] in
//     an entry whose values have type [S] (needed for SELF/NEXT), with the
//     projection of its value out of [Obj] given the codec of [S];
//   * [Rule[S, A, R]] is a gramlib rule whose curried action has type [A],
//     producing an [R]; [conv] turns such an action into gramlib's curried
//     [Obj] action. The builders give each binder of an action its type
//     ([Procq::rule_next : (Rule[S, A, R], Symbol[S, B]) -> Rule[S, (B) ->
//     A raise, R]]), so coqpp-generated actions are fully typed;
//   * [Production[R]] and [Rules[R]] wait for the codec of the entry (or
//     anonymous rule list) they produce values for; [ExtendStatement[R]]
//     ([Reuse]/[Fresh]) holds typed productions and is erased when the
//     grammar is extended.
// The [norec]/[mayrec] phantom types are not represented: gramlib checks
// SELF/NEXT dynamically ([generalize_symbol]); anonymous rules
// ([Rules.make]) have the self type [Unit] and abort on SELF/NEXT.
//
// Other deviations:
// * Naming follows coqpp (src/coqpp/lib/gen.mbt): [Procq.Entry.make] is
//   [Procq::entry_make], [Procq.Symbol.token] is [Procq::symbol_token],
//   [Procq.Parsable.make] is [Procq::parsable_make], ... The [Lookahead]
//   submodule is the struct [Lookahead] (OCaml's [>>] is
//   [Lookahead::seq], [<+>] is [Lookahead::alt]).
// * The entries of [Prim], [Constr] and [Module] are top-level values with
//   their OCaml names ([constr], [lconstr], [ident], ...), except
//   [Constr.ident] which is [constr_ident] ([ident] is [Prim.ident]).
//   OCaml lists produced by LIST0/LIST1 symbols are [@list.List]s; the
//   lists of levels, productions, rules and token patterns that coqpp
//   emits as literals are [Array]s.
// * [Entry.any_t] is [@gramlib.Entry]; [Entry.print] returns a [String]
//   (no [Format]).
// * Static grammar extension ([grammar_extend]) and the entry state
//   functions ([Entry.make], [Entry.is_empty], ...) are called from
//   generated initialization code, which cannot raise: a failure there
//   ([Failure] from gramlib, an anomaly of [assert_synterp], a bad keyword)
//   aborts. Synchronized extensions ([extend_grammar_command], [unfreeze])
//   raise.
// * [CLexer.add_keyword_tok] may raise ([Bad_token]) while gramlib's
//   [add_extend_kws] takes a non-raising function: the first error is
//   recorded and re-raised after the traversal ([add_extend_kws]).
// * [GrammarCommand]/[EntryCommand] ([Dyn.Make ()]) are typed tags
//   ([GrammarCommand[A]], [EntryCommand[A, B]]) that carry their
//   extension functions; the interpretation maps of OCaml are not needed.
//   The synchronized extensions of the state ([grammar_entry]) are erased
//   records holding the data as a [@clib.Dyn] with closures to compare and
//   replay them. [GramState = Store.Make ()] is the store [GramState].
// * [ExtendRule] (an existential) is the erased [ExtendRule], built with
//   [Procq::extend_rule(entry, statement)].
// * The [Genarg.Register] instance [Grammar] is a private table keyed by
//   [@pretyping.ArgTAny] holding the entry with conversions to and from
//   raw generic arguments, so that [genarg_grammar] can rebuild a typed
//   [Entry[R]] from the witness.
// * [Util.protect_state] / [Util.atomify] (memprof masking): there are no
//   asynchronous exceptions, [with_grammar_rule_protection] restores the
//   state after [f] (normally or on error) and [unfreeze] is not wrapped.
// * Physical equalities ([==]) on grammar states, keyword states and
//   extension lists are [physical_equal].

///|
/// Namespace of the OCaml module [Procq].
pub enum Procq {}

///|
/// [GState.t] of the Rocq grammar.
pub type GState = @gramlib.GState[KeywordState, Tok, TokPattern]

///|
/// The token streams of the Rocq lexer.
pub type TokStream = @gramlib.LStream[KeywordState, Tok]

///|
/// The grammar ([Grammar.GMake (CLexer.Lexer)]).
let grammar : @gramlib.Grammar[KeywordState, Tok, TokPattern, LexerState] = @gramlib.Grammar::new(
  CLexer::lexer(),
)

// ---------------------------------------------------------------------------
// Typed entries, symbols, rules and productions

///|
/// Injection of the values of type [T] into gramlib's universal values,
/// and projection back.
pub struct Codec[T] {
  priv inj : (T) -> @gramlib.Obj
  priv prj : (@gramlib.Obj) -> T
}

///|
fn[T] codec_of_tag(tag : @gramlib.Tag[T]) -> Codec[T] {
  {
    inj: x => tag.to_obj(x),
    prj: o => {
      match tag.of_obj(o) {
        Some(v) => v
        None => abort("Procq: ill-typed value \{o} for \{tag.name}")
      }
    },
  }
}

///|
fn[T] fresh_codec(name : String) -> Codec[T] {
  codec_of_tag(@gramlib.Tag::new(name))
}

///|
/// ['a Entry.t]
pub struct Entry[T] {
  entry : @gramlib.Entry
  priv codec : Codec[T]
}

///|
/// [('self, 'trec, 'a) Symbol.t]
pub struct Symbol[S, T] {
  sym : @gramlib.Symbol[TokPattern]
  priv prj : (Codec[S], @gramlib.Obj) -> T
}

///|
/// [('self, 'trec, 'f, 'r) Rule.t]
pub struct Rule[S, A, R] {
  rule : @gramlib.Rule[TokPattern]
  priv conv : (Codec[S], Codec[R], A) -> @gramlib.Obj
}

///|
/// ['a Production.t]
pub struct Production[R] {
  priv make : (Codec[R]) -> @gramlib.Production[TokPattern]
}

///|
/// ['a Rules.t]
pub struct Rules[R] {
  priv make : (Codec[R]) -> @gramlib.Rules[TokPattern]
}

///|
/// ['a single_extend_statement]
pub type SingleExtendStatement[R] = (
  String?,
  @gramlib.GAssoc?,
  Array[Production[R]],
)

///|
/// ['a extend_statement]
pub(all) enum ExtendStatement[R] {
  /// Extend an existing level by its optional given name. If None, picks
  /// the topmost level.
  Reuse(String?, Array[Production[R]])
  /// Create a level at the given position.
  Fresh(
    @gramlib.Position,
    Array[(String?, @gramlib.GAssoc?, Array[Production[R]])],
  )
}

///|
/// [ty_pattern] ([TPattern : 'a Tok.p -> ty_pattern]).
pub struct TPattern {
  pat : TokPattern
}

///|
/// [Fresh (pos, levels)] (coqpp smart constructor).
pub fn[R] Procq::fresh(
  pos : @gramlib.Position,
  levels : Array[(String?, @gramlib.GAssoc?, Array[Production[R]])],
) -> ExtendStatement[R] {
  Fresh(pos, levels)
}

///|
/// [Reuse (lvl, prods)] (coqpp smart constructor).
pub fn[R] Procq::reuse(
  level : String?,
  prods : Array[Production[R]],
) -> ExtendStatement[R] {
  Reuse(level, prods)
}

///|
/// [TPattern p]
pub fn[T] Procq::tpattern(p : TokP[T]) -> TPattern {
  { pat: p.pat, }
}

///|
fn[R] erase_statement(
  codec : Codec[R],
  ext : ExtendStatement[R],
) -> @gramlib.ExtendStatement[TokPattern] {
  match ext {
    Reuse(lvl, prods) => Reuse(lvl, prods.map(p => (p.make)(codec)))
    Fresh(pos, levels) =>
      Fresh(
        pos,
        levels.map(l => {
          let (label, assoc, prods) = l
          (label, assoc, prods.map(p => (p.make)(codec)))
        }),
      )
  }
}

///|
/// [Rule.stop]
pub fn[S, R] Procq::rule_stop() -> Rule[S, (@lib.Loc) -> R raise, R] {
  {
    rule: @gramlib.Rule::stop(),
    conv: (_, rcodec, f) => Fun(l => (rcodec.inj)(f(l.to_loc()))),
  }
}

///|
/// [Rule.next]: the action receives the value of the new (last) symbol
/// first, as in camlp5.
pub fn[S, A, R, B] Procq::rule_next(
  r : Rule[S, A, R],
  s : Symbol[S, B],
) -> Rule[S, (B) -> A raise, R] {
  {
    rule: r.rule.next(s.sym),
    conv: (scodec, rcodec, f) => {
      Fun(o => (r.conv)(scodec, rcodec, f((s.prj)(scodec, o))))
    },
  }
}

///|
/// [Rule.next_norec]
pub fn[S, A, R, B] Procq::rule_next_norec(
  r : Rule[S, A, R],
  s : Symbol[S, B],
) -> Rule[S, (B) -> A raise, R] {
  {
    rule: r.rule.next_norec(s.sym),
    conv: (scodec, rcodec, f) => {
      Fun(o => (r.conv)(scodec, rcodec, f((s.prj)(scodec, o))))
    },
  }
}

///|
/// [Production.make]
pub fn[S, A] Procq::production_make(
  r : Rule[S, A, S],
  act : A,
) -> Production[S] {
  {
    make: codec => {
      @gramlib.Production::make_curried(r.rule, (r.conv)(codec, codec, act))
    },
  }
}

///|
/// The self codec of anonymous rules, which cannot use SELF/NEXT.
let anonymous_codec : Codec[Unit] = {
  inj: _ => abort("Procq: SELF or NEXT in an anonymous rule"),
  prj: _ => abort("Procq: SELF or NEXT in an anonymous rule"),
}

///|
/// [Rules.make]. Anonymous rules cannot use SELF/NEXT, so their self type
/// is irrelevant; it is fixed to [Unit].
pub fn[A, R] Procq::rules_make(r : Rule[Unit, A, R], act : A) -> Rules[R] {
  {
    make: rcodec => {
      @gramlib.Rules::make_curried(
        r.rule,
        (r.conv)(anonymous_codec, rcodec, act),
      )
    },
  }
}

///|
/// [Symbol.token]
pub fn[S, T] Procq::symbol_token(p : TokP[T]) -> Symbol[S, T] {
  { sym: @gramlib.Symbol::token(p.pat), prj: (_, o) => (p.prj)(o), }
}

///|
/// [Symbol.tokens]
pub fn[S] Procq::symbol_tokens(ps : Array[TPattern]) -> Symbol[S, Unit] {
  { sym: @gramlib.Symbol::tokens(ps.map(p => p.pat)), prj: (_, _) => (), }
}

///|
/// [Symbol.nterm]
pub fn[S, T] Procq::symbol_nterm(e : Entry[T]) -> Symbol[S, T] {
  { sym: @gramlib.Symbol::nterm(e.entry), prj: (_, o) => (e.codec.prj)(o), }
}

///|
/// [Symbol.nterml]
pub fn[S, T] Procq::symbol_nterml(e : Entry[T], level : String) -> Symbol[S, T] {
  {
    sym: @gramlib.Symbol::nterml(e.entry, level),
    prj: (_, o) => (e.codec.prj)(o),
  }
}

///|
/// [Symbol.self]
pub fn[S] Procq::symbol_self() -> Symbol[S, S] {
  { sym: @gramlib.Symbol::self_(), prj: (scodec, o) => (scodec.prj)(o), }
}

///|
/// [Symbol.next]
pub fn[S] Procq::symbol_next() -> Symbol[S, S] {
  { sym: @gramlib.Symbol::next(), prj: (scodec, o) => (scodec.prj)(o), }
}

///|
fn[S, T] list_prj(
  s : Symbol[S, T],
) -> (Codec[S], @gramlib.Obj) -> @list.List[T] {
  (scodec, o) => {
    let l = match o {
      List(l) => l
      _ => abort("Procq: ill-typed list value \{o}")
    }
    let r = []
    for x in l {
      r.push((s.prj)(scodec, x))
    }
    @list.List(r)
  }
}

///|
/// [Symbol.list0]
pub fn[S, T] Procq::symbol_list0(s : Symbol[S, T]) -> Symbol[S, @list.List[T]] {
  { sym: @gramlib.Symbol::list0(s.sym), prj: list_prj(s), }
}

///|
/// [Symbol.list0sep]
pub fn[S, T, U] Procq::symbol_list0sep(
  s : Symbol[S, T],
  sep : Symbol[S, U],
) -> Symbol[S, @list.List[T]] {
  { sym: @gramlib.Symbol::list0sep(s.sym, sep.sym), prj: list_prj(s), }
}

///|
/// [Symbol.list1]
pub fn[S, T] Procq::symbol_list1(s : Symbol[S, T]) -> Symbol[S, @list.List[T]] {
  { sym: @gramlib.Symbol::list1(s.sym), prj: list_prj(s), }
}

///|
/// [Symbol.list1sep]
pub fn[S, T, U] Procq::symbol_list1sep(
  s : Symbol[S, T],
  sep : Symbol[S, U],
) -> Symbol[S, @list.List[T]] {
  { sym: @gramlib.Symbol::list1sep(s.sym, sep.sym), prj: list_prj(s), }
}

///|
/// [Symbol.opt]
pub fn[S, T] Procq::symbol_opt(s : Symbol[S, T]) -> Symbol[S, T?] {
  {
    sym: @gramlib.Symbol::opt(s.sym),
    prj: (scodec, o) => {
      match o {
        Opt(Some(x)) => Some((s.prj)(scodec, x))
        Opt(None) => None
        _ => abort("Procq: ill-typed option value \{o}")
      }
    },
  }
}

///|
/// [Symbol.rules]
pub fn[S, R] Procq::symbol_rules(rs : Array[Rules[R]]) -> Symbol[S, R] {
  let codec : Codec[R] = fresh_codec("rules")
  {
    sym: grammar.rules(rs.map(r => (r.make)(codec))),
    prj: (_, o) => (codec.prj)(o),
  }
}

///|
/// [generalize_symbol]: a symbol without SELF/NEXT can be used in an entry
/// of any type.
pub fn[A, B, C] Procq::generalize_symbol(s : Symbol[A, C]) -> Symbol[B, C]? {
  match @gramlib.generalize_symbol(s.sym) {
    None => None
    Some(sym) => {
      // The symbol contains no SELF/NEXT: the self codec is never used.
      let no_self : Codec[A] = {
        inj: _ => abort("Procq.generalize_symbol"),
        prj: _ => abort("Procq.generalize_symbol"),
      }
      Some({ sym, prj: (_, o) => (s.prj)(no_self, o), })
    }
  }
}

///|
/// [level_of_nonterm]: if the symbol is [nterml], its level.
pub fn[S, T] Procq::level_of_nonterm(s : Symbol[S, T]) -> String? {
  @gramlib.level_of_nonterm(s.sym)
}

// ---------------------------------------------------------------------------
// Marshallable representation of grammar extensions

///|
/// The registry of [GrammarCommand] ([Dyn.Make ()]).
let grammar_command_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// The registry of [EntryCommand] ([Dyn.Make ()]).
let entry_command_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// The registry of the fields of [GramState] ([Store.Make ()]).
let gram_state_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
fn[A] dyn_create(registry : @clib.DynRegistry, s : String) -> @clib.DynTag[A] {
  registry.create(s) catch {
    _ => abort("Dynamic tag collision: \{s} vs. \{s}")
  }
}

///|
/// [GramState.t]: auxiliary state of the grammar (an extensible record).
/// Not marshallable.
pub struct GramState {
  priv map : @sorted_map.SortedMap[Int32, @clib.Dyn]
}

///|
/// [GramState.field]
pub fn[A] GramState::field(name : String) -> @clib.DynTag[A] {
  dyn_create(gram_state_registry, name)
}

///|
/// [GramState.empty]
pub fn GramState::empty() -> GramState {
  { map: @sorted_map.SortedMap::empty(), }
}

///|
/// [GramState.set]
pub fn[A] GramState::set(
  self : GramState,
  field : @clib.DynTag[A],
  v : A,
) -> GramState {
  { map: self.map.insert(field.id(), @clib.Dyn::inj(v, field)), }
}

///|
/// [GramState.get]
pub fn[A] GramState::get(self : GramState, field : @clib.DynTag[A]) -> A? {
  match self.map.get(field.id()) {
    None => None
    Some(d) => d.prj(field)
  }
}

///|
/// [GramState.remove]
pub fn[A] GramState::remove(
  self : GramState,
  field : @clib.DynTag[A],
) -> GramState {
  { map: self.map.remove(field.id()), }
}

///|
/// [GramState.merge s1 s2]: adds all the fields of [s1] into [s2].
pub fn GramState::merge(self : GramState, s2 : GramState) -> GramState {
  let mut m = s2.map
  for k, v in self.map {
    m = m.insert(k, v)
  }
  { map: m, }
}

///|
/// A synchronized extension of the grammar, erased: the data, with the
/// functions comparing it to the data of an extension with the same tag
/// and replaying it.
priv struct SyncExt {
  tag_id : Int32
  data : @clib.Dyn
  eq : (@clib.Dyn) -> Bool
  replay : () -> Unit raise
}

///|
/// [grammar_entry]
priv enum GrammarEntry {
  GramExt(Bool, SyncExt) // ignore_kw, entry
  EntryExt(SyncExt)
}

// ---------------------------------------------------------------------------
// State handling (non marshallable!)

///|
priv struct FullState {
  /// the state used for parsing
  current_state : GState
  /// grammar state containing only non-marshallable extensions (NB: this
  /// includes entries from Entry.make)
  base_state : GState
  /// current_state = fold_right add_entry current_sync_extensions
  /// base_state: the list is in reverse order of addition
  current_sync_extensions : @list.List[GrammarEntry]
  /// some user data tied to the grammar state, typically contains info on
  /// declared levels
  user_state : GramState
}

///|
fn empty_full_state() -> FullState {
  let empty_gstate : GState = {
    estate: @gramlib.EState::empty(),
    kwstate: CLexer::empty_keyword_state(),
    has_non_assoc: false,
  }
  {
    current_state: empty_gstate,
    base_state: empty_gstate,
    current_sync_extensions: @list.List([]),
    user_state: GramState::empty(),
  }
}

///|
fn assert_synterp() -> Unit raise @lib.Anomaly {
  if @lib.in_synterp_phase.val is Some(false) {
    @lib.CErrors::anomaly(
      @lib.str("The grammar cannot be modified during the interp phase."),
    )
  }
}

///|
/// Static (initialization-time) callers cannot raise: an anomaly aborts.
fn assert_synterp_static() -> Unit {
  assert_synterp() catch {
    e => abort("\{@lib.CErrors::print(e)}")
  }
}

///|
/// Not marshallable!
let state : Ref[FullState] = Ref(empty_full_state())

///|
/// [gramstate]: the auxiliary state of the grammar.
pub fn Procq::gramstate() -> GramState {
  state.val.user_state
}

///|
fn gstate() -> GState {
  state.val.current_state
}

///|
/// [get_keyword_state]
pub fn Procq::get_keyword_state() -> KeywordState {
  gstate().kwstate
}

///|
fn reset_to_base(state : FullState) -> FullState {
  {
    base_state: state.base_state,
    current_state: state.base_state,
    current_sync_extensions: @list.List([]),
    user_state: GramState::empty(),
  }
}

///|
fn modify_state_unsync(f : (GState) -> GState raise?) -> Unit raise? {
  assert_synterp_static()
  let st = state.val
  let is_base = physical_equal(st.base_state, st.current_state)
  let base_state = f(st.base_state)
  let current_state = if is_base { base_state } else { f(st.current_state) }
  state.val = { ..st, base_state, current_state, }
}

///|
/// [modify_keyword_state f]
pub fn Procq::modify_keyword_state(
  f : (KeywordState) -> KeywordState raise?,
) -> Unit raise? {
  modify_state_unsync(g => {
    estate: g.estate,
    kwstate: f(g.kwstate),
    has_non_assoc: g.has_non_assoc,
  })
}

///|
fn make_entry_unsync(
  make : (@gramlib.EState[KeywordState, Tok, TokPattern]) -> (
    @gramlib.EState[KeywordState, Tok, TokPattern],
    @gramlib.Entry,
  ),
  remake : (@gramlib.EState[KeywordState, Tok, TokPattern], @gramlib.Entry) -> @gramlib.EState[
    KeywordState,
    Tok,
    TokPattern,
  ],
) -> @gramlib.Entry {
  assert_synterp_static()
  let st = state.val
  let is_base = physical_equal(st.base_state, st.current_state)
  let (base_estate, e) = make(st.base_state.estate)
  let base_state = { ..st.base_state, estate: base_estate, }
  let current_state = if is_base {
    base_state
  } else {
    let current_estate = remake(st.current_state.estate, e)
    { ..st.current_state, estate: current_estate, }
  }
  state.val = { ..st, base_state, current_state, }
  e
}

///|
/// [add_extend_kws add_kw]: declare the keywords of an extension
/// ([CLexer.add_keyword_tok] on its token patterns).
fn add_extend_kws(
  kwstate : KeywordState,
  ext : @gramlib.ExtendStatement[TokPattern],
) -> KeywordState raise {
  let failure : Ref[Error?] = Ref(None)
  let kwstate = @gramlib.add_extend_kws(
    (kw, p) => {
      if failure.val is Some(_) {
        kw
      } else {
        CLexer::add_keyword_tok(kw, p) catch {
          e => {
            failure.val = Some(e)
            kw
          }
        }
      }
    },
    kwstate,
    ext,
  )
  match failure.val {
    Some(e) => raise e
    None => kwstate
  }
}

///|
/// [epsilon_value f e]: the value of [f] applied to the value of [e] on
/// the empty input, if [e] can derive the empty string.
pub fn[S, A] Procq::epsilon_value(f : (A) -> S, e : Symbol[S, A]) -> S? raise {
  let r = Procq::production_make(Procq::rule_next(Procq::rule_stop(), e), x => {
    _ => f(x)
  })
  let { estate, kwstate, has_non_assoc, } = gstate()
  let (estate, entry) = @gramlib.Entry::make("epsilon", estate)
  let codec : Codec[S] = fresh_codec("epsilon")
  let ext : @gramlib.ExtendStatement[TokPattern] = Fresh(First, [
    (None, None, [(r.make)(codec)]),
  ])
  let estate = grammar.safe_extend(estate, entry, ext)
  let kwstate = add_extend_kws(kwstate, ext)
  let strm = grammar.parsable(@gramlib.Stream::empty())
  let v = grammar.parse(entry, strm, { estate, kwstate, has_non_assoc, }) catch {
    err => if @lib.CErrors::noncritical(err) { return None } else { raise err }
  }
  Some((codec.prj)(v))
}

///|
fn[T] extend_gstate(
  ignore_kw~ : Bool,
  g : GState,
  e : Entry[T],
  ext : ExtendStatement[T],
) -> GState raise {
  let ext = erase_statement(e.codec, ext)
  let estate = grammar.safe_extend(g.estate, e.entry, ext)
  let kwstate = if ignore_kw {
    g.kwstate
  } else {
    add_extend_kws(g.kwstate, ext)
  }
  { kwstate, estate, has_non_assoc: g.has_non_assoc, }
}

///|
/// [grammar_extend ~ignore_kw e ext]: extend the grammar of Rocq, without
/// synchronizing it with the backtracking mechanism. This means that
/// grammar extensions defined this way will survive an undo. A failure
/// (ill-formed extension) aborts.
pub fn[T] Procq::grammar_extend(
  e : Entry[T],
  ext : ExtendStatement[T],
  ignore_kw~ : Bool,
) -> Unit {
  modify_state_unsync(g => extend_gstate(ignore_kw~, g, e, ext)) catch {
    err =>
      abort(
        "Procq.grammar_extend (\{e.entry.ename}): \{@lib.CErrors::print(err)}",
      )
  }
}

///|
/// [extend_rule] ([ExtendRule : 'a Entry.t * 'a extend_statement ->
/// extend_rule]).
pub struct ExtendRule {
  priv apply : (Bool, GState) -> GState raise
}

///|
/// [ExtendRule (e, ext)]
pub fn[T] Procq::extend_rule(
  e : Entry[T],
  ext : ExtendStatement[T],
) -> ExtendRule {
  { apply: (ignore_kw, g) => extend_gstate(ignore_kw~, g, e, ext), }
}

///|
fn grammar_extend_sync(
  ignore_kw~ : Bool,
  user_state : GramState,
  entry : SyncExt,
  rules : @list.List[ExtendRule],
) -> Unit raise {
  assert_synterp()
  let st = state.val
  let mut current_state = st.current_state
  for r in rules {
    current_state = (r.apply)(ignore_kw, current_state)
  }
  state.val = {
    ..st,
    current_state,
    user_state,
    current_sync_extensions: st.current_sync_extensions.prepend(
      GramExt(ignore_kw, entry),
    ),
  }
}

///|
/// [('a,'b) entry_extension]: used to generate a ['b Entry.t] from an
/// ['a].
pub(all) struct EntryExtension[A, B] {
  /// Add info about the entry to the state.
  eext_fun : (A, Entry[B], GramState) -> GramState
  /// Printing name of the entry.
  eext_name : (A) -> String
  /// Comparison function.
  eext_eq : (A, A) -> Bool
}

///|
/// [('a,'b) entry_command]: type of synchronized entry creation.
pub struct EntryCommand[A, B] {
  priv tag : @clib.DynTag[A]
  priv interp : EntryExtension[A, B]
}

///|
fn[A, B] extend_entry_sync(cmd : EntryCommand[A, B], data : A) -> Unit raise {
  assert_synterp()
  let st = state.val
  let interp = cmd.interp
  let name = (interp.eext_name)(data)
  let (current_estate, e) = @gramlib.Entry::make(name, st.current_state.estate)
  let current_state = { ..st.current_state, estate: current_estate, }
  let entry : Entry[B] = { entry: e, codec: fresh_codec(name), }
  let user_state = (interp.eext_fun)(data, entry, st.user_state)
  let ext : SyncExt = {
    tag_id: cmd.tag.id(),
    data: @clib.Dyn::inj(data, cmd.tag),
    eq: d => {
      match d.prj(cmd.tag) {
        Some(d2) => (interp.eext_eq)(data, d2)
        None => false
      }
    },
    replay: () => extend_entry_sync(cmd, data),
  }
  state.val = {
    ..st,
    current_state,
    current_sync_extensions: st.current_sync_extensions.prepend(EntryExt(ext)),
    user_state,
  }
}

// ---------------------------------------------------------------------------
// Parsable

///|
/// [Parsable.t]
pub struct Parsable {
  priv pa : @gramlib.Parsable[KeywordState, Tok, LexerState]
}

///|
/// [Parsable.make ?loc strm]
pub fn Procq::parsable_make(
  loc? : @lib.Loc,
  strm : @gramlib.Stream[Unit, Char],
) -> Parsable {
  { pa: grammar.parsable(loc?, strm), }
}

///|
/// [Parsable.comments]
pub fn Procq::parsable_comments(
  p : Parsable,
) -> Array[((Int32, Int32), String)] {
  grammar.parsable_comments(p.pa)
}

///|
/// [Parsable.drop_comments]
pub fn Procq::parsable_drop_comments(p : Parsable) -> Unit {
  grammar.parsable_drop_comments(p.pa)
}

///|
/// [Parsable.loc]
pub fn Procq::parsable_loc(p : Parsable) -> @lib.Loc {
  p.pa.loc()
}

///|
/// [Parsable.consume x len]
pub fn Procq::parsable_consume(p : Parsable, len : Int32) -> Unit raise {
  p.pa.consume(len, gstate())
}

// ---------------------------------------------------------------------------
// Entry

///|
/// [Entry.make name]
pub fn[T] Procq::entry_make(name : String) -> Entry[T] {
  let e = make_entry_unsync(estate => @gramlib.Entry::make(name, estate), (
    estate,
    e,
  ) => @gramlib.unsafe_existing_entry(estate, e))
  { entry: e, codec: fresh_codec(name), }
}

///|
/// [Entry.parse e p]
pub fn[T] Procq::entry_parse(e : Entry[T], p : Parsable) -> T raise {
  (e.codec.prj)(grammar.parse(e.entry, p.pa, gstate()))
}

///|
/// [Entry.name]
pub fn[T] Procq::entry_name(e : Entry[T]) -> String {
  e.entry.name()
}

///|
/// [Entry.of_parser name { parser_fun }]: an entry defined by a
/// hand-written parser; [Err(())] is a recoverable failure (no token
/// consumed).
pub fn[T] Procq::entry_of_parser(
  name : String,
  parser_fun : (KeywordState, TokStream) -> Result[T, Unit] raise,
) -> Entry[T] {
  let codec : Codec[T] = fresh_codec(name)
  let p = (kw : KeywordState, strm : TokStream) => {
    match parser_fun(kw, strm) {
      Ok(v) => Ok((codec.inj)(v))
      Err(_) => Err(())
    }
  }
  let e = make_entry_unsync(
    estate => @gramlib.Entry::of_parser(name, p, estate),
    (estate, e) => @gramlib.unsafe_existing_of_parser(estate, e, p),
  )
  { entry: e, codec, }
}

///|
/// [Entry.parse_token_stream e strm]
pub fn[T] Procq::entry_parse_token_stream(
  e : Entry[T],
  strm : TokStream,
) -> Result[T, Unit] raise {
  match e.entry.parse_token_stream(strm, gstate()) {
    Ok(v) => Ok((e.codec.prj)(v))
    Err(_) => Err(())
  }
}

///|
/// [Entry.print ~flatten fmt e], as a string.
pub fn[T] Procq::entry_print(flatten~ : Bool, e : Entry[T]) -> String {
  grammar.print(flatten~, e.entry, gstate())
}

///|
/// [Entry.print ~flatten fmt e] on an erased entry ([Entry.Any e]), as a
/// string (used by Metasyntax's [Print Grammar]).
pub fn Procq::any_entry_print(flatten~ : Bool, e : @gramlib.Entry) -> String {
  grammar.print(flatten~, e, gstate())
}

///|
/// [Entry.is_empty]. Aborts on an entry defined by a parser
/// ([Failure "Arbitrary parser entry"] in OCaml).
pub fn[T] Procq::entry_is_empty(e : Entry[T]) -> Bool {
  e.entry.is_empty(gstate()) catch {
    err => abort("Procq.Entry.is_empty: \{err}")
  }
}

///|
/// [Entry.Any e]
pub fn[T] Procq::entry_any(e : Entry[T]) -> @gramlib.Entry {
  e.entry
}

///|
/// [Entry.accumulate_in]
pub fn Procq::entry_accumulate_in(
  l : Array[@gramlib.Entry],
) -> @sorted_map.SortedMap[String, Array[@gramlib.Entry]] {
  @gramlib.Entry::accumulate_in(l, gstate())
}

///|
/// [Entry.all_in ()]
pub fn Procq::entry_all_in() -> @sorted_map.SortedMap[
  String,
  Array[@gramlib.Entry],
] {
  @gramlib.Entry::all_in(gstate())
}

// ---------------------------------------------------------------------------
// Lookahead

///|
/// [Lookahead.t]: [run(n, kwstate, strm)] checks the tokens from position
/// [n] of the stream (without consuming them) and returns the position
/// after the recognized ones, or [None].
pub struct Lookahead {
  run : (Int32, KeywordState, TokStream) -> Int32? raise
}

///|
fn contiguous(n : Int32, m : Int32, strm : TokStream) -> Bool {
  let mut n = n
  while n != m {
    let (_, ep) = strm.get_relative_loc(n).unloc()
    let (bp, _) = strm.get_relative_loc(n + 1).unloc()
    if ep != bp {
      return false
    }
    n += 1
  }
  true
}

///|
/// [Lookahead.check_no_space]: the recognized tokens are not separated by
/// blanks.
pub fn Lookahead::check_no_space() -> Lookahead {
  {
    run: (m, _, strm) => if contiguous(0, m - 1, strm) { Some(m) } else { None },
  }
}

///|
/// [Lookahead.to_entry s lk]
pub fn Lookahead::to_entry(s : String, lk : Lookahead) -> Entry[Unit] {
  let run = (kwstate : KeywordState, strm : TokStream) => {
    match (lk.run)(0, kwstate, strm) {
      None => Err(())
      Some(_) => Ok(())
    }
  }
  Procq::entry_of_parser(s, run)
}

///|
/// [lk1 >> lk2]
pub fn Lookahead::seq(lk1 : Lookahead, lk2 : Lookahead) -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match (lk1.run)(n, kwstate, strm) {
        None => None
        Some(n) => (lk2.run)(n, kwstate, strm)
      }
    },
  }
}

///|
/// [lk1 <+> lk2]
pub fn Lookahead::alt(lk1 : Lookahead, lk2 : Lookahead) -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match (lk1.run)(n, kwstate, strm) {
        None => (lk2.run)(n, kwstate, strm)
        Some(n) => Some(n)
      }
    },
  }
}

///|
/// [Lookahead.lk_empty]
pub fn Lookahead::lk_empty() -> Lookahead {
  { run: (n, _, _) => Some(n), }
}

///|
/// [Lookahead.lk_kw kw]: a keyword or identifier equal to [kw].
pub fn Lookahead::lk_kw(kw : String) -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match strm.peek_nth(kwstate, n) {
        Some(KEYWORD(kw1) | IDENT(kw1)) =>
          if kw == kw1 {
            Some(n + 1)
          } else {
            None
          }
        _ => None
      }
    },
  }
}

///|
/// [Lookahead.lk_kws kws]
pub fn Lookahead::lk_kws(kws : @list.List[String]) -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match strm.peek_nth(kwstate, n) {
        Some(KEYWORD(kw) | IDENT(kw)) =>
          if kws.contains(kw) {
            Some(n + 1)
          } else {
            None
          }
        _ => None
      }
    },
  }
}

///|
/// [Lookahead.lk_ident]
pub fn Lookahead::lk_ident() -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match strm.peek_nth(kwstate, n) {
        Some(IDENT(_)) => Some(n + 1)
        _ => None
      }
    },
  }
}

///|
/// [Lookahead.lk_name]: an identifier or "_".
pub fn Lookahead::lk_name() -> Lookahead {
  Lookahead::lk_ident().alt(Lookahead::lk_kw("_"))
}

///|
/// [Lookahead.lk_ident_except idents]
pub fn Lookahead::lk_ident_except(idents : @list.List[String]) -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match strm.peek_nth(kwstate, n) {
        Some(IDENT(ident)) if !idents.contains(ident) => Some(n + 1)
        _ => None
      }
    },
  }
}

///|
/// [Lookahead.lk_except_kws bad]: any token but the keywords [bad].
pub fn Lookahead::lk_except_kws(bad : @list.List[String]) -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match strm.peek_nth(kwstate, n) {
        Some(KEYWORD(kw)) if bad.contains(kw) => None
        _ => Some(n + 1)
      }
    },
  }
}

///|
/// [Lookahead.lk_nat]: a natural number.
pub fn Lookahead::lk_nat() -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match strm.peek_nth(kwstate, n) {
        Some(NUMBER(p)) if p.is_nat() => Some(n + 1)
        _ => None
      }
    },
  }
}

///|
/// [Lookahead.lk_list lk_elem]
pub fn Lookahead::lk_list(lk_elem : Lookahead) -> Lookahead {
  fn run(n : Int32, kwstate : KeywordState, strm : TokStream) -> Int32? raise {
    (lk_elem.seq({ run, }).alt(Lookahead::lk_empty()).run)(n, kwstate, strm)
  }

  { run, }
}

///|
/// [Lookahead.lk_ident_list]
pub fn Lookahead::lk_ident_list() -> Lookahead {
  Lookahead::lk_list(Lookahead::lk_ident())
}

///|
/// [Lookahead.lk_field]
pub fn Lookahead::lk_field() -> Lookahead {
  {
    run: (n, kwstate, strm) => {
      match strm.peek_nth(kwstate, n) {
        Some(FIELD(_)) => Some(n + 1)
        _ => None
      }
    },
  }
}

///|
/// [Lookahead.lk_qualid]
pub fn Lookahead::lk_qualid() -> Lookahead {
  Lookahead::lk_ident().seq(Lookahead::lk_list(Lookahead::lk_field()))
}
