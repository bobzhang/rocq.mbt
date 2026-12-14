// Port of parsing/procq.ml, second part: parsing strings, generic
// entries, the initial entries ([Prim], [Constr], [Module]), synchronized
// grammar extensions and the summary of the grammar state. See the header
// of procq.mbt for the deviations.

///|
/// [eoi_entry en]: an entry that checks we reached the end of the input.
pub fn[T] Procq::eoi_entry(en : Entry[T]) -> Entry[T] {
  let e : Entry[T] = Procq::entry_make(Procq::entry_name(en) + "_eoi")
  let symbs = Procq::rule_next(
    Procq::rule_next(Procq::rule_stop(), Procq::symbol_nterm(en)),
    Procq::symbol_token(Tok::peoi()),
  )
  let ext = Procq::fresh(First, [
    (None, None, [Procq::production_make(symbs, _ => x => _ => x)]),
  ])
  // ignore_kw: doesn't matter here, no potential keywords in the rule
  Procq::grammar_extend(e, ext, ignore_kw=true)
  e
}

///|
/// [parse_string f ?loc x]: parse a string; does NOT check that the entire
/// string was read (use [eoi_entry]).
pub fn[T] Procq::parse_string(
  f : Entry[T],
  loc? : @lib.Loc,
  x : String,
) -> T raise {
  let strm = match loc {
    Some(loc) => @gramlib.Stream::of_string(offset=loc.bp, x)
    None => @gramlib.Stream::of_string(x)
  }
  Procq::entry_parse(f, Procq::parsable_make(loc?, strm))
}

// ---------------------------------------------------------------------------
// Generic entries ([module Grammar = Register (GrammarObj)])

///|
/// The entry registered for a generic argument type, with the conversions
/// of its values to and from raw generic arguments.
priv struct GrammarObj {
  entry : @gramlib.Entry
  to_gen : (@gramlib.Obj) -> @pretyping.RawGenericArgument
  of_gen : (@pretyping.RawGenericArgument) -> @gramlib.Obj
}

///|
let grammar_objs : Ref[@sorted_map.SortedMap[@pretyping.ArgTAny, GrammarObj]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
fn[A] register_grammar_obj(
  t : @pretyping.RawAbstractArgumentType[A],
  e : Entry[A],
) -> Unit {
  let s = match @pretyping.Genarg::unquote(t) {
    ExtraArgType(s) => s
    _ => abort("Assert_failure: Procq.Grammar.register0 on a non-base type")
  }
  if grammar_objs.val.contains(s) {
    abort("Anomaly: grammar function already registered: " + s.repr() + ".")
  }
  let obj : GrammarObj = {
    entry: e.entry,
    to_gen: o => @pretyping.Genarg::in_gen(t, (e.codec.prj)(o)),
    // kept: non-raising closure type ([GrammarObj] fields cannot raise)
    of_gen: g => (e.codec.inj)(
      @pretyping.Genarg::out_gen(t, g) catch {
        _ => abort("Failure: out_gen")
      },
    ),
  }
  grammar_objs.val = grammar_objs.val.insert(s, obj)
}

///|
/// [register_grammar wit e]
pub fn[R, G, T] Procq::register_grammar(
  wit : @pretyping.GenargType[R, G, T],
  e : Entry[R],
) -> Unit {
  ignore(@pretyping.Genarg::get_arg_tag(wit))
  register_grammar_obj(@pretyping.Genarg::rawwit(wit), e)
}

///|
/// [genarg_grammar wit]: the entry registered for [wit] (an anomaly if
/// there is none).
pub fn[R, G, T] Procq::genarg_grammar(
  wit : @pretyping.GenargType[R, G, T],
) -> Entry[R] {
  let name = @pretyping.Genarg::get_arg_tag(wit).to_any()
  let obj = match grammar_objs.val.get(name) {
    Some(o) => o
    None => abort("Anomaly: grammar function not found: " + name.repr() + ".")
  }
  let t = @pretyping.Genarg::rawwit(wit)
  {
    entry: obj.entry,
    codec: {
      inj: r => (obj.of_gen)(@pretyping.Genarg::in_gen(t, r)),
      // kept: non-raising closure type ([Codec] fields cannot raise)
      prj: o => @pretyping.Genarg::out_gen(t, (obj.to_gen)(o)) catch {
        _ => abort("Failure: out_gen")
      },
    },
  }
}

///|
/// [genarg_grammar (ExtraArg a)] at the erased level: the entry registered
/// for the base type [a], its values injected into raw generic arguments
/// (used to build the symbols of the untyped [Extend.user_symbol]s of
/// Vernacextend, whose base types are [ArgTAny]s). An anomaly if there is
/// none.
pub fn Procq::genarg_grammar_any(
  a : @pretyping.ArgTAny,
) -> Entry[@pretyping.RawGenericArgument] {
  let obj = match grammar_objs.val.get(a) {
    Some(o) => o
    None => abort("Anomaly: grammar function not found: " + a.repr() + ".")
  }
  { entry: obj.entry, codec: { inj: obj.of_gen, prj: obj.to_gen } }
}

///|
/// [create_generic_entry2 s etyp]
pub fn[A] Procq::create_generic_entry2(
  s : String,
  etyp : @pretyping.RawAbstractArgumentType[A],
) -> Entry[A] {
  let e : Entry[A] = Procq::entry_make(s)
  register_grammar_obj(etyp, e)
  e
}

// ---------------------------------------------------------------------------
// Initial grammar entries

// module Prim: entries that can be referred via the string -> Entry.t
// table, typically for tactic or vernac extensions.

///|
pub let preident : Entry[String] = Procq::entry_make("preident")

///|
pub let ident : Entry[String] = Procq::entry_make("ident")

///|
pub let natural : Entry[Int32] = Procq::entry_make("natural")

///|
pub let integer : Entry[Int32] = Procq::entry_make("integer")

///|
pub let bignat : Entry[String] = Procq::entry_make("bignat")

///|
pub let bigint : Entry[String] = Procq::entry_make("bigint")

///|
pub let string : Entry[String] = Procq::entry_make("string")

///|
pub let lstring : Entry[@lib.CAst[String]] = Procq::entry_make("lstring")

///|
pub let reference : Entry[@library.Qualid] = Procq::entry_make("reference")

///|
pub let fields : Entry[(@list.List[String], String)] = Procq::entry_make(
  "fields",
)

///|
pub let by_notation : Entry[(String, String?)] = Procq::entry_make(
  "by_notation",
)

///|
pub let smart_global : Entry[@interp.OrByNotation[@library.Qualid]] = Procq::entry_make(
  "smart_global",
)

///|
pub let strategy_level : Entry[@kernel.OracleLevel] = Procq::entry_make(
  "strategy_level",
)

///|
/// Parsed like ident but interpreted as a term.
pub let hyp : Entry[@lib.CAst[String]] = Procq::entry_make("hyp")

///|
pub let name : Entry[@lib.CAst[@kernel.Name]] = Procq::entry_make("name")

///|
pub let identref : Entry[@lib.CAst[String]] = Procq::entry_make("identref")

///|
pub let univ_decl : Entry[@interp.UniverseDeclExpr] = Procq::entry_make(
  "univ_decl",
)

///|
pub let ident_decl : Entry[@interp.IdentDecl] = Procq::entry_make("ident_decl")

///|
pub let pattern_ident : Entry[@lib.CAst[String]] = Procq::entry_make(
  "pattern_ident",
)

///|
pub let qualid : Entry[@library.Qualid] = Procq::entry_make("qualid")

///|
pub let fullyqualid : Entry[@lib.CAst[@list.List[String]]] = Procq::entry_make(
  "fullyqualid",
)

///|
pub let dirpath : Entry[@kernel.DirPath] = Procq::entry_make("dirpath")

///|
pub let ne_string : Entry[String] = Procq::entry_make("ne_string")

///|
pub let ne_lstring : Entry[@lib.CAst[String]] = Procq::entry_make("ne_lstring")

///|
pub let bar_cbrace : Entry[Unit] = Procq::entry_make("'|}'")

// module Constr: entries that can be referred via the string -> Entry.t
// table.

///|
pub let constr : Entry[@interp.ConstrExpr] = Procq::entry_make("constr")

///|
pub let term : Entry[@interp.ConstrExpr] = Procq::entry_make("term")

///|
pub let constr_eoi : Entry[@interp.ConstrExpr] = Procq::eoi_entry(constr)

///|
pub let lconstr : Entry[@interp.ConstrExpr] = Procq::entry_make("lconstr")

///|
/// [Constr.ident] (distinct from [Prim.ident]).
pub let constr_ident : Entry[String] = Procq::entry_make("ident")

///|
pub let global : Entry[@library.Qualid] = Procq::entry_make("global")

///|
pub let universe_name : Entry[@interp.SortNameExpr] = Procq::entry_make(
  "universe_name",
)

///|
pub let sort : Entry[@interp.SortExpr] = Procq::entry_make("sort")

///|
pub let sort_quality_or_set : Entry[@engine.QualityOrSet] = Procq::entry_make(
  "sort_quality_or_set",
)

///|
pub let sort_quality_var : Entry[@interp.QualityExpr] = Procq::entry_make(
  "sort_quality_var",
)

///|
pub let pattern : Entry[@interp.CasesPatternExpr] = Procq::entry_make("pattern")

///|
pub let constr_pattern : Entry[@interp.ConstrExpr] = Procq::entry_make(
  "constr_pattern",
)

///|
pub let cpattern : Entry[@interp.ConstrExpr] = Procq::entry_make("cpattern")

///|
pub let closed_binder : Entry[@list.List[@interp.LocalBinderExpr]] = Procq::entry_make(
  "closed_binder",
)

///|
/// closed_binder or variable
pub let binder : Entry[@list.List[@interp.LocalBinderExpr]] = Procq::entry_make(
  "binder",
)

///|
/// list of binder
pub let binders : Entry[@list.List[@interp.LocalBinderExpr]] = Procq::entry_make(
  "binders",
)

///|
pub let open_binders : Entry[@list.List[@interp.LocalBinderExpr]] = Procq::entry_make(
  "open_binders",
)

///|
pub let one_open_binder : Entry[@interp.KindedCasesPatternExpr] = Procq::entry_make(
  "one_open_binder",
)

///|
pub let one_closed_binder : Entry[@interp.KindedCasesPatternExpr] = Procq::entry_make(
  "one_closed_binder",
)

///|
pub let binders_fixannot : Entry[
  (@list.List[@interp.LocalBinderExpr], @interp.FixpointOrderExpr?),
] = Procq::entry_make("binders_fixannot")

///|
pub let typeclass_constraint : Entry[
  (@lib.CAst[@kernel.Name], Bool, @interp.ConstrExpr),
] = Procq::entry_make("typeclass_constraint")

///|
pub let record_declaration : Entry[
  @list.List[(@library.Qualid, @interp.ConstrExpr)],
] = Procq::entry_make("record_declaration")

///|
pub let arg : Entry[(@interp.ConstrExpr, @lib.CAst[@interp.Explicitation]?)] = Procq::entry_make(
  "arg",
)

///|
pub let type_cstr : Entry[@interp.ConstrExpr] = Procq::entry_make("type_cstr")

///|
pub let scope_delimiter : Entry[@interp.ScopeDelimiter] = Procq::entry_make(
  "scope_delimiter",
)

// module Module

///|
pub let module_expr : Entry[@interp.ModuleAst] = Procq::entry_make(
  "module_expr",
)

///|
pub let module_type : Entry[@interp.ModuleAst] = Procq::entry_make(
  "module_type",
)

// ---------------------------------------------------------------------------
// Synchronized grammar extensions

///|
/// ['a grammar_extension]: given some ['a] and a current grammar state,
/// such a function must produce the list of grammar extensions that will
/// be applied in the same order and kept synchronized w.r.t. the summary,
/// together with a new state. It should be pure.
pub(all) struct GrammarExtension[A] {
  gext_fun : (A, GramState) -> (@list.List[ExtendRule], GramState) raise
  gext_eq : (A, A) -> Bool
}

///|
/// ['a grammar_command]: type of synchronized parsing extensions.
pub struct GrammarCommand[A] {
  priv tag : @clib.DynTag[A]
  priv interp : GrammarExtension[A]
}

///|
/// [create_grammar_command name interp]: create a new grammar-modifying
/// command with the given name.
pub fn[A] Procq::create_grammar_command(
  name : String,
  interp : GrammarExtension[A],
) -> GrammarCommand[A] {
  { tag: dyn_create(grammar_command_registry, name), interp, }
}

///|
/// [extend_grammar_command ~ignore_kw tag g]: extend the grammar of Rocq
/// with the given data.
pub fn[A] Procq::extend_grammar_command(
  ignore_kw~ : Bool,
  cmd : GrammarCommand[A],
  g : A,
) -> Unit raise {
  let modify = cmd.interp
  let grammar_state = state.val.user_state
  let (rules, st) = (modify.gext_fun)(g, grammar_state)
  let entry : SyncExt = {
    tag_id: cmd.tag.id(),
    data: @clib.Dyn::inj(g, cmd.tag),
    eq: d => {
      match d.prj(cmd.tag) {
        Some(g2) => (modify.gext_eq)(g, g2)
        None => false
      }
    },
    replay: () => Procq::extend_grammar_command(ignore_kw~, cmd, g),
  }
  grammar_extend_sync(ignore_kw~, st, entry, rules)
}

///|
/// [create_entry_command name interp]: create a new entry-creating
/// command with the given name.
pub fn[A, B] Procq::create_entry_command(
  name : String,
  interp : EntryExtension[A, B],
) -> EntryCommand[A, B] {
  { tag: dyn_create(entry_command_registry, name), interp, }
}

///|
/// [extend_entry_command tag data]: create a new synchronized entry,
/// registered in the [GramState] by [eext_fun].
pub fn[A, B] Procq::extend_entry_command(
  cmd : EntryCommand[A, B],
  data : A,
) -> Unit raise {
  extend_entry_sync(cmd, data)
}

// ---------------------------------------------------------------------------
// Registering extra grammar

///|
let grammar_names : Ref[
  @sorted_map.SortedMap[String, @list.List[@gramlib.Entry]],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// [register_grammars_by_name name grams]
pub fn Procq::register_grammars_by_name(
  name : String,
  grams : @list.List[@gramlib.Entry],
) -> Unit {
  grammar_names.val = grammar_names.val.insert(name, grams)
}

///|
/// [find_grammars_by_name name]
pub fn Procq::find_grammars_by_name(
  name : String,
) -> @list.List[@gramlib.Entry] {
  // XXX look through custom entries somehow?
  grammar_names.val.get(name).unwrap_or(@list.List([]))
}

// ---------------------------------------------------------------------------
// Summary functions: the state of the lexer is included in that of the
// parser, because the grammar affects the set of keywords when adding or
// removing grammar rules.

///|
/// [frozen_t]
pub struct FrozenT {
  priv frozen_sync : @list.List[GrammarEntry]
  priv frozen_base_kw : KeywordState
  priv frozen_kw : KeywordState
}

///|
fn unfreeze_only_keywords(frozen : FrozenT) -> Unit {
  let st = state.val
  let is_base = physical_equal(st.base_state, st.current_state) &&
    physical_equal(frozen.frozen_base_kw, frozen.frozen_kw)
  let base_state = { ..st.base_state, kwstate: frozen.frozen_base_kw, }
  let current_state = if is_base {
    base_state
  } else {
    { ..st.current_state, kwstate: frozen.frozen_kw, }
  }
  state.val = { ..st, base_state, current_state, }
}

///|
fn sync_ext_eq(e1 : SyncExt, e2 : SyncExt) -> Bool {
  e1.tag_id == e2.tag_id && (e1.eq)(e2.data)
}

///|
fn eq_grams(g1 : GrammarEntry, g2 : GrammarEntry) -> Bool {
  match (g1, g2) {
    (GramExt(kw1, e1), GramExt(kw2, e2)) => kw1 == kw2 && sync_ext_eq(e1, e2)
    (EntryExt(e1), EntryExt(e2)) => sync_ext_eq(e1, e2)
    (GramExt(_), EntryExt(_)) | (EntryExt(_), GramExt(_)) => false
  }
}

///|
/// [CList.share_tails eq l1 l2]: the longest common suffix of [l1] and
/// [l2], with the remaining prefixes.
fn share_tails(
  l1 : @list.List[GrammarEntry],
  l2 : @list.List[GrammarEntry],
) -> (
  @list.List[GrammarEntry],
  @list.List[GrammarEntry],
  @list.List[GrammarEntry],
) {
  let mut r1 = l1.rev()
  let mut r2 = l2.rev()
  let mut acc : @list.List[GrammarEntry] = @list.List([])
  while true {
    match (r1, r2) {
      (More(x1, tail=t1), More(x2, tail=t2)) if eq_grams(x1, x2) => {
        acc = acc.prepend(x1)
        r1 = t1
        r2 = t2
      }
      _ => break
    }
  }
  (r1.rev(), r2.rev(), acc)
}

///|
/// We compare the current state of the grammar and the state to unfreeze,
/// by computing the longest common suffixes.
fn factorize_grams(
  l1 : @list.List[GrammarEntry],
  l2 : @list.List[GrammarEntry],
) -> (
  @list.List[GrammarEntry],
  @list.List[GrammarEntry],
  @list.List[GrammarEntry],
) {
  if physical_equal(l1, l2) {
    (@list.List([]), @list.List([]), l1)
  } else {
    share_tails(l1, l2)
  }
}

///|
fn replay_sync_extension(g : GrammarEntry) -> Unit raise {
  match g {
    GramExt(_, e) => (e.replay)()
    EntryExt(e) => (e.replay)()
  }
}

///|
/// [unfreeze]: parsing state handling.
pub fn Procq::unfreeze(frozen : FrozenT) -> Unit raise {
  // allow unfreezing synterp state even during interp phase
  @lib.Flags::with_modified_ref(
    @lib.in_synterp_phase,
    _ => None,
    _ => {
      let (to_remove, to_add, _common) = factorize_grams(
        state.val.current_sync_extensions,
        frozen.frozen_sync,
      )
      if to_remove.is_empty() {
        for g in to_add.rev() {
          replay_sync_extension(g)
        }
        unfreeze_only_keywords(frozen)
      } else {
        state.val = reset_to_base(state.val)
        for g in frozen.frozen_sync.rev() {
          replay_sync_extension(g)
        }
        // put back the keyword state, needed to support ssr hacks
        unfreeze_only_keywords(frozen)
      }
    },
    (),
  )
}

///|
fn freeze_state(state : FullState) -> FrozenT {
  {
    frozen_sync: state.current_sync_extensions,
    frozen_base_kw: state.base_state.kwstate,
    frozen_kw: state.current_state.kwstate,
  }
}

///|
/// [freeze]: parsing state handling.
pub fn Procq::freeze() -> FrozenT {
  freeze_state(state.val)
}

///|
/// [parser_summary_tag]. No need to provide an init function: the grammar
/// state is statically available, and already empty initially, while the
/// lexer state should not be reset, since it contains keywords declared in
/// g_*.mlg.
pub let parser_summary_tag : @clib.DynTag[FrozenT] = @library.Summary::declare_summary_tag(
  "GRAMMAR_LEXER",
  {
    stage: Synterp,
    freeze_function: () => Procq::freeze(),
    unfreeze_function: f => Procq::unfreeze(f),
    init_function: () => @library.Summary::nop(),
  },
)

///|
/// Upstream declares the summary when [Procq] is initialised, whether or not
/// the tag is used. MoonBit drops a top-level [let] that the program never
/// reads (with its side effect): without this reference, a program that does
/// not call [Vernacstate.Synterp.parsing] has no "GRAMMAR_LEXER" summary,
/// and freezing / unfreezing the synterp state leaves the grammar (and the
/// keywords) as they are, e.g. with the rules of a plugin activated in a
/// state that is then backtracked.
fn init {
  @clib.keep_alive(parser_summary_tag)
}

///|
/// [with_grammar_rule_protection f x]: run [f x] and restore the grammar
/// state afterwards (whether [f] returns or raises).
pub fn[A, B] Procq::with_grammar_rule_protection(
  f : (A) -> B raise,
  x : A,
) -> B raise {
  let st = Procq::freeze()
  let r : Result[B, Error] = Ok(f(x)) catch { e => Err(e) }
  Procq::unfreeze(st)
  match r {
    Ok(v) => v
    Err(e) => raise e
  }
}

// ---------------------------------------------------------------------------
// The static grammar files

///|
/// The grammar rules of g_prim.mlg and g_constr.mlg, run in the link order
/// of the OCaml library (g_constr extends [Prim.name], declared by g_prim).
/// coqpp emits them as functions (option [--init]) since MoonBit does not
/// order the [fn init] blocks of different files.
fn init {
  g_prim_init()
  g_constr_init()
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(univ_decl)
  @clib.keep_alive(ident_decl)
  @clib.keep_alive(constr_eoi)
  @clib.keep_alive(module_expr)
  @clib.keep_alive(module_type)
}
