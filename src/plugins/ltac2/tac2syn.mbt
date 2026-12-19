// Port of plugins/ltac2/tac2syn.ml: Ltac2 notation scopes, custom entries,
// the marshallable description of notation grammars ([Syntax]), syntax
// classes and notations (continued in tac2syn_part2.mbt).
//
// MoonBit names of the API (OCaml -> MoonBit):
// * [Tac2Scope.t] / [Tac2Custom.t] -> [Tac2Scope] / [Tac2Custom] (aliases of
//   [@kernel.KerName]); [ScopeTab] / [CustomTab] -> [scope_tab] /
//   [custom_tab] ([@library.ImperativeNametab[@kernel.KerName]]).
// * [declare_scope], [open_scope], [close_scope], [default_scope],
//   [current_scopes], [find_custom_entry], [register_custom_entry]: same
//   names.
// * [Syntax.t] / [Syntax.seq] / [Syntax.entry] -> [Syntax[A]] /
//   [SyntaxSeq[A]] / [SyntaxEntry[A]]; the functions and values of the
//   submodule [Syntax] are static functions of [Syntax]:
//   [Syntax::register_entry(name?, e)], [Syntax::constr()],
//   [Syntax::lconstr()], [Syntax::term()], [Syntax::custom_constr(c)],
//   [Syntax::ltac2_expr()], [Syntax::custom_ltac2(c)], [Syntax::nterm(e)],
//   [Syntax::nterml(e, lev)], [Syntax::list0(sep?, s)],
//   [Syntax::list1(sep?, s)], [Syntax::opt(s)], [Syntax::self_()],
//   [Syntax::next()], [Syntax::token(p)], [Syntax::tokens(l)],
//   [Syntax::seq(s)], [Syntax::nil()], [Syntax::snoc(a, b)],
//   [Syntax::equal(a, b)] (a [Bool]), [Syntax::compare(a, b)],
//   [Syntax::equal_seq], [Syntax::compare_seq].
// * [SyntaxRule (s, f)] -> [syntax_rule(s, f)], building a
//   [SyntaxClassRule] ([syntax_class_rule]); destructuring it gives
//   [{ rule_syntax : Syntax[SynValue], rule_act : (SynValue) -> RawTacexpr
//   raise }] (the existential type is [SynValue], see below).
// * [used_levels] -> [UsedLevels]; [no_used_levels], [union_used_levels]:
//   same names. ['glb syntax_class_decl] -> [SyntaxClassDecl[G]];
//   [syntax_class] -> [SyntaxClass]; [register_syntax_class],
//   [intern_syntax_class], [interp_syntax_class]: same names.
// * [notation_data] -> [NotationData] ([UntypedNota(body)],
//   [TypedNota(nota_prms~, nota_argtys~, nota_ty~, nota_body~)]);
//   [interp_notation(loc?, scopes, syn)]; [('scope, 'body)
//   notation_interpretation] -> [NotationInterpretation[S, B]];
//   [ltac2_notation_cat]; [notation_target] -> [NotationTarget];
//   [pr_register_notation], [register_notation],
//   [intern_notation_interpretation], [register_notation_interpretation]:
//   same names.
// * [Internal.ltac2_expr] (also the private [internal_ltac2_expr]) ->
//   [internal_ltac2_expr].
// * [TacSyn.t] ([WithArgs (parsing, args)], the [tacsyn] of raw ASTs) ->
//   [TacSyn] ({ parsing, args }); [ParsedNota.t] / [ParsedNota.any] ->
//   [ParsedNota].
//
// Deviations:
// * GADTs. ['a Syntax.t] is erased to the tree [SyntaxR] (with [SyntaxSeqR]
//   and [SyntaxEntryR]), which keeps comparison and is stored in libraries;
//   [Syntax[A]] pairs it with the projection of the parsed values. Values
//   parsed by a syntax are the universal values [SynValue]: token values
//   ([@gramlib.Obj]), [Self]/[Next]/ltac2 custom entries ([RawTacexpr]),
//   constr custom entries ([ConstrExpr]), registered entries (a [@clib.Dyn]
//   of the tag of the entry), lists, options, unit and the pairs of [seq].
//   The conversion to Procq symbols and rules ([to_symbol], [seq_to_rule])
//   works on the erased tree with [Procq::symbol_map] and
//   [Procq::rule_next_with]; it is generic in the self type of the rule
//   ([RawTacexpr] for notations, [Unit] for the local rules of [seq], which
//   cannot use SELF/NEXT: the "Recursive symbols" error is raised before the
//   rule is used). [Syntax.equal] returns a [Bool] (the type-equality
//   witness is useless on erased trees).
// * [DynEntry] (the registered entries) is a [@clib.DynRegistry]; an entry
//   is identified by its tag id and stored in libraries by its name.
// * [SynclassDyn] is a [@clib.DynRegistry]; [syntax_class] is
//   [SyntaxClass] (a [@clib.Dyn]). Since syntax classes are stored in
//   libraries (the [nota_tok] of notation interpretations),
//   [register_syntax_class] requires [G : @clib.VoCodec] and registers the
//   codec of the tag (by name) in [t2syn_synclass_codecs].
// * [TacSyn] values are never stored in libraries: [UntypedNota] bodies
//   are globalized ([Tac2intern.globalize] expands [CTacSyn]), as are all
//   the other stored raw expressions; its [VoCodec] aborts on encoding and
//   raises [VoDecodeError] on decoding.
// * [Not_found] of [ScopeTab.locate] / [CustomTab.locate] is
//   [@library.NotFound]; [CMap.get], [Option.get] and [assert] abort.
// * [Tok.p] tokens are stored erased ([@parsing.TokPattern]); the erased
//   symbol uses [@parsing.Tok::of_pattern] (added to src/parsing/tok.mbt).

// Utilities -----------------------------------------------------------------

///|
fn t2syn_check_lowercase(id : @lib.CAst[String]) -> Unit raise {
  if is_constructor(@library.qualid_of_ident(id.v)) {
    @lib.user_err(
      loc?=id.loc,
      @lib.str("The identifier ") +
      @lib.str(id.v) +
      @lib.str(" must start with a lowercase letter."),
    )
  }
}

///|
/// [internal_ltac2_expr] (= [Internal.ltac2_expr], re-exported by
/// [Tac2entries.Pltac]): the main Ltac2 grammar entry.
pub let internal_ltac2_expr : @parsing.Entry[RawTacexpr] = @parsing.Procq::entry_make(
  "ltac2_expr",
)

// Scopes --------------------------------------------------------------------

///|
/// [Tac2Scope.t]
pub type Tac2Scope = @kernel.KerName

///|
/// [ScopeTab = Nametab.EasyNoWarn(ScopeV)()]
pub let scope_tab : @library.ImperativeNametab[@kernel.KerName] = @library.ImperativeNametab::easy_no_warn(
  stage=Synterp,
  summary_name="ltac2_scopetab",
)

///|
fn t2syn_find_scope(sc : @library.Qualid) -> @kernel.KerName raise {
  scope_tab.locate(sc) catch {
    @library.NotFound =>
      @lib.user_err(
        loc?=sc.loc,
        @lib.str("Unknown Ltac2 scope ") +
        @library.pr_qualid(sc) +
        @lib.str("."),
      )
    e => raise e
  }
}

///|
fn t2syn_load_scope(
  i : Int32,
  o : ((@library.FullPath, @kernel.KerName), Unit),
) -> Unit raise {
  let ((sp, kn), _) = o
  scope_tab.push(Until(i), sp, kn)
}

///|
fn t2syn_import_scope(
  i : Int32,
  o : ((@library.FullPath, @kernel.KerName), Unit),
) -> Unit raise {
  let ((sp, kn), _) = o
  scope_tab.push(Exactly(i), sp, kn)
}

///|
fn t2syn_cache_scope(
  o : ((@library.FullPath, @kernel.KerName), Unit),
) -> Unit raise {
  t2syn_load_scope(1, o)
  t2syn_import_scope(1, o)
}

///|
/// [inScope]
let t2syn_in_scope : (String, Unit) -> @clib.Dyn = @library.declare_named_object({
    ..@library.default_object(stage=Interp, "Ltac2 notation scope"),
    cache_function: t2syn_cache_scope,
    load_function: t2syn_load_scope,
    open_function: @library.filtered_open(t2syn_import_scope),
    subst_function: (_, x) => x,
    classify_function: _ => Substitute,
  },
)

///|
/// [declare_scope id]
pub fn declare_scope(id : String) -> Unit raise {
  if scope_tab.exists(@library.Lib::make_path(id)) {
    @lib.user_err(
      @lib.str("Ltac2 notation scope ") +
      @lib.str(id) +
      @lib.str(" already exists."),
    )
  }
  @library.Lib::add_leaf(t2syn_in_scope(id, ()))
}

///|
/// [current_scopes] (the summary)
let t2syn_current_scopes : Ref[@list.List[@kernel.KerName]] = @library.Summary::ref_(
  name="ltac2-current-scopes",
  @list.List([]),
)

///|
/// [open_close_scope]
priv enum T2synOpenCloseScope {
  Open
  Close
}

///|
/// [List.remove Tac2Scope.equal sc l]
fn t2syn_remove_scope(
  sc : @kernel.KerName,
  l : @list.List[@kernel.KerName],
) -> @list.List[@kernel.KerName] {
  l.filter(x => !(sc == x))
}

///|
fn t2syn_cache_open_close_scope(
  x : (@kernel.KerName, T2synOpenCloseScope),
) -> Unit {
  let (sc, openclose) = x
  match openclose {
    Open =>
      t2syn_current_scopes.val = t2syn_remove_scope(
        sc,
        t2syn_current_scopes.val,
      ).prepend(sc)
    Close =>
      t2syn_current_scopes.val = t2syn_remove_scope(
        sc,
        t2syn_current_scopes.val,
      )
  }
}

///|
/// [inOpenCloseScope]
let t2syn_in_open_close_scope : (
  (@library.Locality, (@kernel.KerName, T2synOpenCloseScope)),
) -> @clib.Dyn = @library.declare_object(
  @library.object_with_locality(
    "Ltac2 open/close scope",
    cache=x => t2syn_cache_open_close_scope(x),
    subst=Some((subst, x) => {
      let (sc, openclose) = x
      (@kernel.subst_kn(subst, sc), openclose)
    }),
    discharge=x => x,
  ),
)

///|
fn t2syn_open_close_scope(
  local_ : @library.Locality,
  sc : @library.Qualid,
  openclose : T2synOpenCloseScope,
) -> Unit raise {
  let sc = t2syn_find_scope(sc)
  @library.Lib::add_leaf(t2syn_in_open_close_scope((local_, (sc, openclose))))
}

///|
/// [open_scope local sc]
pub fn open_scope(
  local_ : @library.Locality,
  sc : @library.Qualid,
) -> Unit raise {
  t2syn_open_close_scope(local_, sc, Open)
}

///|
/// [close_scope local sc]
pub fn close_scope(
  local_ : @library.Locality,
  sc : @library.Qualid,
) -> Unit raise {
  t2syn_open_close_scope(local_, sc, Close)
}

///|
/// [default_scope] (the summary)
let t2syn_default_scope : Ref[@kernel.KerName?] = @library.Summary::ref_(
  name="ltac2-default-scope",
  None,
)

///|
fn t2syn_cache_default_scope(sc : @kernel.KerName) -> Unit raise {
  if t2syn_default_scope.val is Some(_) {
    @lib.user_err(
      @lib.str(
        "Declare ML Module for the Ltac2 plugin in multiple Rocq modules is not supported.",
      ),
    )
  }
  t2syn_default_scope.val = Some(sc)
}

///|
/// [inDefaultScope]
let t2syn_in_default_scope : (@kernel.KerName) -> @clib.Dyn = @library.declare_object(
  @library.superglobal_object(
    "ltac2 default scope",
    cache=t2syn_cache_default_scope,
    subst=None,
    discharge=_ => abort("Assert_failure: Tac2syn.inDefaultScope discharge"),
  ),
)

///|
fn t2syn_declare_default_scope() -> Unit raise {
  let sc = "core"
  declare_scope(sc)
  let sc = scope_tab.locate(@library.qualid_of_ident(sc))
  @library.Lib::add_leaf(t2syn_in_default_scope(sc))
}

///|
/// [let () = Mltop.(declare_cache_obj_full (interp_only_obj
/// declare_default_scope) "rocq-runtime.plugins.ltac2")]
fn init_tac2syn_1() -> Unit {
  @vernac.Mltop::declare_cache_obj_full(
    @vernac.Mltop::interp_only_obj(() => t2syn_declare_default_scope()),
    "rocq-runtime.plugins.ltac2",
  )
}

///|
/// [default_scope ()]
pub fn default_scope() -> @kernel.KerName {
  match t2syn_default_scope.val {
    Some(v) => v
    None => abort("Assert_failure: Tac2syn.default_scope")
  }
}

///|
/// [current_scopes ()]
pub fn current_scopes() -> @list.List[@kernel.KerName] {
  t2syn_current_scopes.val
}

// Custom entries ------------------------------------------------------------

///|
/// [Tac2Custom.t]
pub type Tac2Custom = @kernel.KerName

///|
/// [CustomTab = Nametab.EasyNoWarn(CustomV)()]
pub let custom_tab : @library.ImperativeNametab[@kernel.KerName] = @library.ImperativeNametab::easy_no_warn(
  stage=Synterp,
  summary_name="ltac2_customentrytab",
)

///|
/// [ltac2_custom_map]
let t2syn_ltac2_custom_map : @clib.DynTag[
  @sorted_map.SortedMap[@kernel.KerName, @parsing.Entry[RawTacexpr]],
] = @parsing.GramState::field("ltac2_custom_map")

///|
/// [ltac2_custom_entry]
let t2syn_ltac2_custom_entry : @parsing.EntryCommand[
  @kernel.KerName,
  RawTacexpr,
] = @parsing.Procq::create_entry_command("ltac2", {
  eext_fun: (kn, e, state) => {
    let map = state
      .get(t2syn_ltac2_custom_map)
      .unwrap_or(@sorted_map.SortedMap::empty())
    let map = map.insert(kn, e)
    state.set(t2syn_ltac2_custom_map, map)
  },
  eext_name: kn => "custom-ltac2:" + kn.to_string(),
  eext_eq: (a, b) => a == b,
})

///|
/// [find_custom_entry kn]. NB: Do not save the result of this function
/// across summary resets, the Entry.t gets regenerated on (parsing) summary
/// unfreeze.
pub fn find_custom_entry(kn : @kernel.KerName) -> @parsing.Entry[RawTacexpr] {
  match @parsing.Procq::gramstate().get(t2syn_ltac2_custom_map) {
    None => abort("Option.get: Tac2syn.find_custom_entry")
    Some(m) =>
      match m.get(kn) {
        Some(e) => e
        None => abort("CMap.get: Tac2syn.find_custom_entry")
      }
  }
}

///|
/// [let () = Metasyntax.register_custom_grammar_for_print ...]
fn init_tac2syn_2() -> Unit {
  @vernac.register_custom_grammar_for_print(fn(name) raise {
    let name = custom_tab.locate(name) catch {
      @library.NotFound => return None
      e => raise e
    }
    Some(@list.List([@parsing.Procq::entry_any(find_custom_entry(name))]))
  })
}

///|
fn t2syn_load_custom_entry(
  i : Int32,
  o : ((@library.FullPath, @kernel.KerName), Bool),
) -> Unit raise {
  let ((sp, kn), local_) = o
  custom_tab.push(Until(i), sp, kn)
  @parsing.Procq::extend_entry_command(t2syn_ltac2_custom_entry, kn)
  if local_ {
    abort("Assert_failure: Tac2syn.load_custom_entry")
  }
}

///|
fn t2syn_import_custom_entry(
  i : Int32,
  o : ((@library.FullPath, @kernel.KerName), Bool),
) -> Unit raise {
  let ((sp, kn), _local) = o
  custom_tab.push(Exactly(i), sp, kn)
}

///|
fn t2syn_cache_custom_entry(
  o : ((@library.FullPath, @kernel.KerName), Bool),
) -> Unit raise {
  t2syn_load_custom_entry(1, o)
  t2syn_import_custom_entry(1, o)
}

///|
/// [inCustomEntry]
let t2syn_in_custom_entry : (String, Bool) -> @clib.Dyn = @library.declare_named_object({
    ..@library.default_object(stage=Synterp, "Ltac2 custom entry"),
    cache_function: t2syn_cache_custom_entry,
    load_function: t2syn_load_custom_entry,
    open_function: @library.filtered_open(t2syn_import_custom_entry),
    subst_function: (_, x) => x,
    classify_function: local_ => if local_ { Dispose } else { Substitute },
  },
)

// Syntax --------------------------------------------------------------------

///|
/// Namespace of the OCaml submodule [Tac2syn.Syntax] (whose functions are
/// static functions of [Syntax[A]], the type ['a Syntax.t]).
/// ['a Syntax.t]: type of notation syntax parsing ['a]. Unlike
/// [Procq.Symbol.t] it fully supports comparison and is marshallable.
pub struct Syntax[A] {
  repr : SyntaxR
  priv prj : (SynValue) -> A
}

///|
/// ['a Syntax.seq]: sequence of [Syntax[_]].
pub struct SyntaxSeq[A] {
  repr : SyntaxSeqR
  priv prj : (SynValue) -> A
}

///|
/// Erases the type of a [SyntaxSeq] (not upstream: Tac2extravals' "seq"
/// syntax class needs the existential [SeqRule], whose polymorphic
/// recursion MoonBit rejects). The values of [snoc] are [SVPair]s, of
/// [nil] [SVUnit]: the projection is the identity on the parsed value.
pub fn[A] SyntaxSeq::erase(s : SyntaxSeq[A]) -> SyntaxSeq[SynValue] {
  { repr: s.repr, prj: v => v, }
}

///|
/// ['a Syntax.entry]: marshal-stable proxy for [Procq.Entry.t].
pub struct SyntaxEntry[A] {
  repr : SyntaxEntryR
  priv prj : (SynValue) -> A
}

///|
/// ['a Syntax.entry], erased. NB someday we may want to allow registering
/// more custom entry kinds instead of handling custom constr and custom
/// ltac2 specially.
pub(all) enum SyntaxEntryR {
  /// [RegisteredEntry tag]: the id of the tag and its name.
  SynRegisteredEntry(Int32, String)
  SynCustomConstr(@kernel.KerName)
  SynCustomLtac2(@kernel.KerName)
}

///|
/// ['a Syntax.t], erased.
pub(all) enum SyntaxR {
  SynNTerm(SyntaxEntryR)
  SynNTerml(SyntaxEntryR, String)
  SynList0(SyntaxR, String?)
  SynList1(SyntaxR, String?)
  SynOpt(SyntaxR)
  SynSelf
  SynNext
  SynToken(@parsing.TokPattern)
  SynTokens(@list.List[@parsing.TPattern])
  SynSeq(SyntaxSeqR)
}

///|
/// ['a Syntax.seq], erased. We use snoc lists for seq because that works
/// better when translating to Procq.Rule.t.
pub(all) enum SyntaxSeqR {
  SynNil
  SynSnoc(SyntaxSeqR, SyntaxR)
}

///|
/// The values parsed by a [Syntax] (the existential types of the GADTs).
pub enum SynValue {
  /// [Token]
  SVObj(@gramlib.Obj)
  /// [Tokens], [Nil]
  SVUnit
  /// [Self], [Next], ltac2 custom entries
  SVRaw(RawTacexpr)
  /// constr custom entries
  SVConstr(@interp.ConstrExpr)
  /// registered entries
  SVDyn(@clib.Dyn)
  /// [List0], [List1]
  SVList(@list.List[SynValue])
  /// [Opt]
  SVOpt(SynValue?)
  /// [Snoc]
  SVPair(SynValue, SynValue)
}

///|
fn[A] t2syn_ill_typed(what : String) -> A {
  abort("Tac2syn: ill-typed notation value (expected " + what + ")")
}

///|
fn t2syn_prj_raw(v : SynValue) -> RawTacexpr {
  match v {
    SVRaw(e) => e
    _ => t2syn_ill_typed("a tactic expression")
  }
}

///|
fn t2syn_prj_constr(v : SynValue) -> @interp.ConstrExpr {
  match v {
    SVConstr(e) => e
    _ => t2syn_ill_typed("a term")
  }
}

///|
/// The erased symbols of a registered entry (self type [Unit], generalized
/// when used).
priv struct T2synRegEntry {
  nterm : () -> @parsing.Symbol[Unit, SynValue]
  nterml : (String) -> @parsing.Symbol[Unit, SynValue]
}

///|
/// [DynEntry = Dyn.Make ()]
let t2syn_dyn_entry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [entries]
let t2syn_entries : Map[Int32, T2synRegEntry] = Map([])

///|
/// [register_entry ?name entry]: must be called at toplevel, with non
/// backtrackable entry. [name] defaults to the entry name but can be given
/// another value if there is a conflict. Registering the same entry twice
/// produces different [entry] values.
pub fn[A] Syntax::register_entry(
  name? : String,
  entry : @parsing.Entry[A],
) -> SyntaxEntry[A] {
  let name = match name {
    Some(n) => n
    None => @parsing.Procq::entry_name(entry)
  }
  let tag : @clib.DynTag[A] = t2syn_dyn_entry.create(name) catch {
    _ => abort("Dyn.create: already declared dynamic " + name)
  }
  let inj = (x : A) => SVDyn(@clib.Dyn::inj(x, tag))
  t2syn_entries[tag.id()] = {
    nterm: () => {
      @parsing.Procq::symbol_map(@parsing.Procq::symbol_nterm(entry), inj)
    },
    nterml: lev => {
      @parsing.Procq::symbol_map(@parsing.Procq::symbol_nterml(entry, lev), inj)
    },
  }
  {
    repr: SynRegisteredEntry(tag.id(), name),
    prj: v => {
      match v {
        SVDyn(d) =>
          match d.prj(tag) {
            Some(x) => x
            None => t2syn_ill_typed(name)
          }
        _ => t2syn_ill_typed(name)
      }
    },
  }
}

///|
/// [get_entry] followed by [nterm] / [nterml], erased.
fn[S] t2syn_entry_symbol(
  e : SyntaxEntryR,
  lev : String?,
) -> @parsing.Symbol[S, SynValue] raise {
  match e {
    SynRegisteredEntry(id, _) => {
      let reg = match t2syn_entries.get(id) {
        Some(reg) => reg
        None => raise @library.NotFound
      }
      let sym = match lev {
        None => (reg.nterm)()
        Some(lev) => (reg.nterml)(lev)
      }
      match @parsing.Procq::generalize_symbol(sym) {
        Some(sym) => sym
        None => abort("Tac2syn: recursive registered entry")
      }
    }
    SynCustomConstr(c) => {
      let entry = @vernac.find_custom_entry(c).0
      let sym : @parsing.Symbol[S, @interp.ConstrExpr] = match lev {
        None => @parsing.Procq::symbol_nterm(entry)
        Some(lev) => @parsing.Procq::symbol_nterml(entry, lev)
      }
      @parsing.Procq::symbol_map(sym, x => SVConstr(x))
    }
    SynCustomLtac2(c) => {
      let entry = find_custom_entry(c)
      let sym : @parsing.Symbol[S, RawTacexpr] = match lev {
        None => @parsing.Procq::symbol_nterm(entry)
        Some(lev) => @parsing.Procq::symbol_nterml(entry, lev)
      }
      @parsing.Procq::symbol_map(sym, x => SVRaw(x))
    }
  }
}

///|
/// [entry_equal]
fn t2syn_entry_equal(a : SyntaxEntryR, b : SyntaxEntryR) -> Bool {
  match (a, b) {
    (SynRegisteredEntry(a, _), SynRegisteredEntry(b, _)) => a == b
    (SynCustomConstr(a), SynCustomConstr(b)) => a == b
    (SynCustomLtac2(a), SynCustomLtac2(b)) => a == b
    _ => false
  }
}

///|
/// [entry_compare]
fn t2syn_entry_compare(a : SyntaxEntryR, b : SyntaxEntryR) -> Int32 {
  match (a, b) {
    (SynRegisteredEntry(a, _), SynRegisteredEntry(b, _)) => a.compare(b)
    (SynRegisteredEntry(_), _) => -1
    (_, SynRegisteredEntry(_)) => 1
    (SynCustomConstr(a), SynCustomConstr(b)) =>
      @kernel.KerName::raw_compare(a, b)
    (SynCustomConstr(_), _) => -1
    (_, SynCustomConstr(_)) => 1
    (SynCustomLtac2(a), SynCustomLtac2(b)) => @kernel.KerName::raw_compare(a, b)
  }
}

///|
/// The separator symbol of [list0sep] / [list1sep].
fn[S] t2syn_sep_symbol(sep : String) -> @parsing.Symbol[S, Unit] raise {
  @parsing.Procq::symbol_tokens([
    @parsing.Procq::tpattern(@parsing.CLexer::terminal_exn(sep)),
  ])
}

///|
/// [to_symbol]: the symbol and whether it may be recursive ([MayRec]).
/// [inj_self] injects the values of SELF/NEXT.
fn[S] t2syn_to_symbol(
  s : SyntaxR,
  inj_self : (S) -> SynValue,
) -> (Bool, @parsing.Symbol[S, SynValue]) raise {
  match s {
    SynNTerm(e) => (false, t2syn_entry_symbol(e, None))
    SynNTerml(e, lev) => (false, t2syn_entry_symbol(e, Some(lev)))
    SynList0(s, None) => {
      let (mayrec, s) = t2syn_to_symbol(s, inj_self)
      (
        mayrec,
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_list0(s), l => {
          SVList(l)
        }),
      )
    }
    SynList0(s, Some(sep)) => {
      let (mayrec, s) = t2syn_to_symbol(s, inj_self)
      let sep = t2syn_sep_symbol(sep)
      (
        mayrec,
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_list0sep(s, sep), l => {
          SVList(l)
        }),
      )
    }
    SynList1(s, None) => {
      let (mayrec, s) = t2syn_to_symbol(s, inj_self)
      (
        mayrec,
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_list1(s), l => {
          SVList(l)
        }),
      )
    }
    SynList1(s, Some(sep)) => {
      let (mayrec, s) = t2syn_to_symbol(s, inj_self)
      let sep = t2syn_sep_symbol(sep)
      (
        mayrec,
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_list1sep(s, sep), l => {
          SVList(l)
        }),
      )
    }
    SynOpt(s) => {
      let (mayrec, s) = t2syn_to_symbol(s, inj_self)
      (
        mayrec,
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_opt(s), o => SVOpt(o)),
      )
    }
    SynSelf =>
      (
        true,
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_self(), inj_self),
      )
    SynNext =>
      (
        true,
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_next(), inj_self),
      )
    SynToken(p) =>
      (
        false,
        @parsing.Procq::symbol_map(
          @parsing.Procq::symbol_token(@parsing.Tok::of_pattern(p)),
          o => SVObj(o),
        ),
      )
    SynTokens(l) =>
      (
        false,
        @parsing.Procq::symbol_map(
          @parsing.Procq::symbol_tokens(l.to_array()),
          _ => SVUnit,
        ),
      )
    SynSeq(s) => t2syn_seq_to_symbol(s)
  }
}

///|
/// [seq_to_rule]: the rule, whether it may be recursive, and its action
/// takes the value of the whole sequence and the location (OCaml's
/// [('a -> Loc.t -> 'fulla) -> 'f] is the fixed action type of the rule,
/// see [Procq::rule_next_with]).
fn[S, R] t2syn_seq_to_rule(
  s : SyntaxSeqR,
  inj_self : (S) -> SynValue,
) -> (Bool, @parsing.Rule[S, (SynValue, @lib.Loc) -> R raise, R]) raise {
  match s {
    SynNil =>
      (
        false,
        @parsing.Procq::rule_contramap(@parsing.Procq::rule_stop(), (
          f : (SynValue, @lib.Loc) -> R raise,
        ) => (loc : @lib.Loc) => f(SVUnit, loc)),
      )
    SynSnoc(hd, x) => {
      let (rechd, hd) = t2syn_seq_to_rule(hd, inj_self)
      let (recx, x) = t2syn_to_symbol(x, inj_self)
      let rule = @parsing.Procq::rule_next_with(hd, x, (f, x) => {
        (hd, loc) => f(SVPair(hd, x), loc)
      })
      (rechd || recx, rule)
    }
  }
}

///|
/// [seq_to_symbol]
fn[S] t2syn_seq_to_symbol(
  s : SyntaxSeqR,
) -> (Bool, @parsing.Symbol[S, SynValue]) raise {
  let (mayrec, r) : (
    Bool,
    @parsing.Rule[Unit, (SynValue, @lib.Loc) -> SynValue raise, SynValue],
  ) = t2syn_seq_to_rule(s, _ => abort("Tac2syn: SELF/NEXT in a local rule"))
  if mayrec {
    @lib.user_err(
      @lib.str(
        "Recursive symbols (self / next) are not allowed in local rules.",
      ),
    )
  }
  (
    false,
    @parsing.Procq::symbol_rules([@parsing.Procq::rules_make(r, (x, _) => x)]),
  )
}

///|
/// [Syntax.constr]
let t2syn_syntax_constr : SyntaxEntry[@interp.ConstrExpr] = Syntax::register_entry(
  @parsing.constr,
)

///|
/// [Syntax.lconstr]
let t2syn_syntax_lconstr : SyntaxEntry[@interp.ConstrExpr] = Syntax::register_entry(
  @parsing.lconstr,
)

///|
/// [Syntax.term]
let t2syn_syntax_term : SyntaxEntry[@interp.ConstrExpr] = Syntax::register_entry(
  @parsing.term,
)

///|
/// [Syntax.ltac2_expr]
let t2syn_syntax_ltac2_expr : SyntaxEntry[RawTacexpr] = Syntax::register_entry(
  internal_ltac2_expr,
)

///|
/// [Syntax.constr]
pub fn Syntax::constr() -> SyntaxEntry[@interp.ConstrExpr] {
  t2syn_syntax_constr
}

///|
/// [Syntax.lconstr]
pub fn Syntax::lconstr() -> SyntaxEntry[@interp.ConstrExpr] {
  t2syn_syntax_lconstr
}

///|
/// [Syntax.term]
pub fn Syntax::term() -> SyntaxEntry[@interp.ConstrExpr] {
  t2syn_syntax_term
}

///|
/// [Syntax.custom_constr c]
pub fn Syntax::custom_constr(
  c : @kernel.KerName,
) -> SyntaxEntry[@interp.ConstrExpr] {
  { repr: SynCustomConstr(c), prj: t2syn_prj_constr, }
}

///|
/// [Syntax.ltac2_expr]
pub fn Syntax::ltac2_expr() -> SyntaxEntry[RawTacexpr] {
  t2syn_syntax_ltac2_expr
}

///|
/// [Syntax.custom_ltac2 c]
pub fn Syntax::custom_ltac2(c : @kernel.KerName) -> SyntaxEntry[RawTacexpr] {
  { repr: SynCustomLtac2(c), prj: t2syn_prj_raw, }
}

///|
/// [Syntax.nterm e]
pub fn[A] Syntax::nterm(e : SyntaxEntry[A]) -> Syntax[A] {
  { repr: SynNTerm(e.repr), prj: e.prj, }
}

///|
/// [Syntax.nterml e lev]
pub fn[A] Syntax::nterml(e : SyntaxEntry[A], lev : String) -> Syntax[A] {
  { repr: SynNTerml(e.repr, lev), prj: e.prj, }
}

///|
fn[A] t2syn_prj_list(prj : (SynValue) -> A) -> (SynValue) -> @list.List[A] {
  v => {
    match v {
      SVList(l) => l.map(prj)
      _ => t2syn_ill_typed("a list")
    }
  }
}

///|
/// [Syntax.list0 ?sep s]
pub fn[A] Syntax::list0(sep? : String, s : Syntax[A]) -> Syntax[@list.List[A]] {
  { repr: SynList0(s.repr, sep), prj: t2syn_prj_list(s.prj), }
}

///|
/// [Syntax.list1 ?sep s]
pub fn[A] Syntax::list1(sep? : String, s : Syntax[A]) -> Syntax[@list.List[A]] {
  { repr: SynList1(s.repr, sep), prj: t2syn_prj_list(s.prj), }
}

///|
/// [Syntax.opt s]
pub fn[A] Syntax::opt(s : Syntax[A]) -> Syntax[A?] {
  let prj = s.prj
  {
    repr: SynOpt(s.repr),
    prj: v => {
      match v {
        SVOpt(o) => o.map(prj)
        _ => t2syn_ill_typed("an option")
      }
    },
  }
}

///|
/// [Syntax.self]
pub fn Syntax::self_() -> Syntax[RawTacexpr] {
  { repr: SynSelf, prj: t2syn_prj_raw, }
}

///|
/// [Syntax.next]
pub fn Syntax::next() -> Syntax[RawTacexpr] {
  { repr: SynNext, prj: t2syn_prj_raw, }
}

///|
/// [Syntax.token p]
pub fn[T] Syntax::token(p : @parsing.TokP[T]) -> Syntax[T] {
  let tprj = p.prj
  {
    repr: SynToken(p.pat),
    prj: v => {
      match v {
        SVObj(o) => tprj(o)
        _ => t2syn_ill_typed("a token")
      }
    },
  }
}

///|
fn t2syn_prj_unit(v : SynValue) -> Unit {
  match v {
    SVUnit => ()
    _ => t2syn_ill_typed("unit")
  }
}

///|
/// [Syntax.tokens l]
pub fn Syntax::tokens(l : @list.List[@parsing.TPattern]) -> Syntax[Unit] {
  { repr: SynTokens(l), prj: t2syn_prj_unit, }
}

///|
/// [Syntax.seq s]: instead of [rules] we have the less general [seq].
pub fn[A] Syntax::seq(s : SyntaxSeq[A]) -> Syntax[A] {
  { repr: SynSeq(s.repr), prj: s.prj, }
}

///|
/// [Syntax.nil]
pub fn Syntax::nil() -> SyntaxSeq[Unit] {
  { repr: SynNil, prj: t2syn_prj_unit, }
}

///|
/// [Syntax.snoc a b]
pub fn[A, B] Syntax::snoc(a : SyntaxSeq[A], b : Syntax[B]) -> SyntaxSeq[(A, B)] {
  let prja = a.prj
  let prjb = b.prj
  {
    repr: SynSnoc(a.repr, b.repr),
    prj: v => {
      match v {
        SVPair(x, y) => (prja(x), prjb(y))
        _ => t2syn_ill_typed("a pair")
      }
    },
  }
}

///|
/// [Option.equal String.equal]
fn t2syn_opt_string_equal(a : String?, b : String?) -> Bool {
  match (a, b) {
    (None, None) => true
    (Some(a), Some(b)) => a == b
    _ => false
  }
}

///|
/// [Option.compare String.compare]
fn t2syn_opt_string_compare(a : String?, b : String?) -> Int32 {
  match (a, b) {
    (None, None) => 0
    (None, Some(_)) => -1
    (Some(_), None) => 1
    (Some(a), Some(b)) => @clib.CString::compare(a, b)
  }
}

///|
/// [Syntax.equal], erased.
fn t2syn_equal(a : SyntaxR, b : SyntaxR) -> Bool {
  match (a, b) {
    (SynNTerm(a), SynNTerm(b)) => t2syn_entry_equal(a, b)
    (SynNTerml(a, leva), SynNTerml(b, levb)) =>
      t2syn_entry_equal(a, b) && leva == levb
    (SynList0(a, sepa), SynList0(b, sepb)) =>
      t2syn_equal(a, b) && t2syn_opt_string_equal(sepa, sepb)
    (SynList1(a, sepa), SynList1(b, sepb)) =>
      t2syn_equal(a, b) && t2syn_opt_string_equal(sepa, sepb)
    (SynOpt(a), SynOpt(b)) => t2syn_equal(a, b)
    (SynSelf, SynSelf) => true
    (SynNext, SynNext) => true
    (SynToken(a), SynToken(b)) => a.equal_p(b)
    (SynTokens(a), SynTokens(b)) => {
      // CList.for_all2eq
      fn go(
        a : @list.List[@parsing.TPattern],
        b : @list.List[@parsing.TPattern],
      ) -> Bool {
        match (a, b) {
          (Empty, Empty) => true
          (More(p1, tail=a), More(p2, tail=b)) =>
            p1.pat.equal_p(p2.pat) && go(a, b)
          _ => false
        }
      }

      go(a, b)
    }
    (SynSeq(s1), SynSeq(s2)) => t2syn_equal_seq(s1, s2)
    _ => false
  }
}

///|
/// [Syntax.equal_seq], erased.
fn t2syn_equal_seq(a : SyntaxSeqR, b : SyntaxSeqR) -> Bool {
  match (a, b) {
    (SynNil, SynNil) => true
    (SynSnoc(a1, a2), SynSnoc(b1, b2)) =>
      t2syn_equal_seq(a1, b1) && t2syn_equal(a2, b2)
    _ => false
  }
}

///|
/// The rank of the constructor, for [compare].
fn t2syn_rank(a : SyntaxR) -> Int32 {
  match a {
    SynNTerm(_) => 0
    SynNTerml(_) => 1
    SynList0(_) => 2
    SynList1(_) => 3
    SynOpt(_) => 4
    SynSelf => 5
    SynNext => 6
    SynToken(_) => 7
    SynTokens(_) => 8
    SynSeq(_) => 9
  }
}

///|
/// [Syntax.compare], erased. XXX treating [PIDENT (Some s)] and
/// [PKEYWORD s] as equal may be questionable (see upstream).
fn t2syn_compare(a : SyntaxR, b : SyntaxR) -> Int32 {
  match (a, b) {
    (SynNTerm(a), SynNTerm(b)) => t2syn_entry_compare(a, b)
    (SynNTerml(a, leva), SynNTerml(b, levb)) => {
      let e = t2syn_entry_compare(a, b)
      if e != 0 {
        e
      } else {
        @clib.CString::compare(leva, levb)
      }
    }
    (SynList0(a, sepa), SynList0(b, sepb))
    | (SynList1(a, sepa), SynList1(b, sepb)) =>
      match t2syn_compare(a, b) {
        0 => t2syn_opt_string_compare(sepa, sepb)
        c => c
      }
    (SynOpt(a), SynOpt(b)) => t2syn_compare(a, b)
    (SynSelf, SynSelf) => 0
    (SynNext, SynNext) => 0
    (SynToken(a), SynToken(b)) => a.compare_p(b)
    (SynTokens(a), SynTokens(b)) => {
      // CList.compare
      fn go(
        a : @list.List[@parsing.TPattern],
        b : @list.List[@parsing.TPattern],
      ) -> Int32 {
        match (a, b) {
          (Empty, Empty) => 0
          (More(_), Empty) => 1
          (Empty, More(_)) => -1
          (More(p1, tail=a), More(p2, tail=b)) =>
            match p1.pat.compare_p(p2.pat) {
              0 => go(a, b)
              c => c
            }
        }
      }

      go(a, b)
    }
    (SynSeq(s1), SynSeq(s2)) => t2syn_compare_seq(s1, s2)
    _ => t2syn_rank(a).compare(t2syn_rank(b))
  }
}

///|
/// [Syntax.compare_seq], erased.
fn t2syn_compare_seq(a : SyntaxSeqR, b : SyntaxSeqR) -> Int32 {
  match (a, b) {
    (SynNil, SynNil) => 0
    (SynNil, _) => -1
    (_, SynNil) => 1
    (SynSnoc(a1, a2), SynSnoc(b1, b2)) =>
      match t2syn_compare_seq(a1, b1) {
        0 => t2syn_compare(a2, b2)
        c => c
      }
  }
}

///|
/// [Syntax.equal a b]
pub fn[A, B] Syntax::equal(a : Syntax[A], b : Syntax[B]) -> Bool {
  t2syn_equal(a.repr, b.repr)
}

///|
/// [Syntax.equal_seq a b]
pub fn[A, B] Syntax::equal_seq(a : SyntaxSeq[A], b : SyntaxSeq[B]) -> Bool {
  t2syn_equal_seq(a.repr, b.repr)
}

///|
/// [Syntax.compare a b]
pub fn[A, B] Syntax::compare(a : Syntax[A], b : Syntax[B]) -> Int32 {
  t2syn_compare(a.repr, b.repr)
}

///|
/// [Syntax.compare_seq a b]
pub fn[A, B] Syntax::compare_seq(a : SyntaxSeq[A], b : SyntaxSeq[B]) -> Int32 {
  t2syn_compare_seq(a.repr, b.repr)
}

///|
/// Stored by name: the tag id of a registered entry depends on the
/// initialisation order.
pub impl @clib.VoCodec for SyntaxEntryR with fn vo_encode(self, w) {
  match self {
    SynRegisteredEntry(_, name) => {
      w.tag(0)
      w.string(name)
    }
    SynCustomConstr(c) => {
      w.tag(1)
      @clib.vo_encode(c, w)
    }
    SynCustomLtac2(c) => {
      w.tag(2)
      @clib.vo_encode(c, w)
    }
  }
}

///|
pub impl @clib.VoCodec for SyntaxEntryR with fn vo_decode(r) {
  match r.tag() {
    0 => {
      let name = r.string()
      match t2syn_dyn_entry.name(name) {
        Some(id) if t2syn_entries.contains(id) => SynRegisteredEntry(id, name)
        _ => raise @clib.VoDecodeError("unknown Ltac2 notation entry " + name)
      }
    }
    1 => SynCustomConstr(@clib.vo_decode(r))
    2 => SynCustomLtac2(@clib.vo_decode(r))
    n => @clib.vo_bad_tag("SyntaxEntryR", n)
  }
}
