// Port of interp/notation.ml: scopes, delimiters, notation interpretation
// tables, primitive token interpreters and entry coercions.
//
// Split in notation.mbt (scopes, delimiters, levels, primitive tokens,
// notation tables, entry coercions) and notation_part2.mbt (scope classes
// and argument scopes, notation keys and symbols, printing, notations as
// global references, enabling/disabling notations, summary).
//
// Deviations:
// * Types: [scope] is the abstract struct [Scope], [scopes] is
//   [Scopes] (= [@list.List[ScopeItem]], [ScopeItem] being an abstract
//   enum with the OCaml constructors [OpenScopeItem] / [LonelyNotationItem]),
//   [delimiters] is [Delimiters] (= [String]), [notation_location] is
//   [NotationLocation], [required_module] is [RequiredModule],
//   [prim_token_infos] is [PrimTokenInfos], [entry_coercion_kind] is
//   [EntryCoercionKind], [entry_coercion] is [EntryCoercion],
//   [scope_class] is [ScopeClass] (= [@pretyping.ClTyp]),
//   [add_scope_where] is [AddScopeWhere], [notation_symbols] is
//   [NotationSymbols], ['a notation_query_pattern_gen] is
//   [NotationQueryPatternGen[A]]. [NotationSet] / [NotationMap] /
//   [SpecificNotationSet] / [SpecificNotationMap] are immutable sorted
//   sets/maps (type aliases).
// * The type [notation_as_reference_error] is
//   [NotationAsReferenceErrorKind] and the exception
//   [NotationAsReferenceError] is the suberror
//   [NotationAsReferenceError(NotationAsReferenceErrorKind)] (same
//   convention as [PrimTokenNotationError]). The private exception
//   [UnknownInterp] is the private suberror [NtnUnknownInterp]; its printer
//   is registered at initialisation. An error raised while printing it is
//   rendered as "<in exception printer>: ..." (as [CErrors.print_gen]).
// * The private types [notation_data], [parsing_notation_data],
//   [arguments_scope_obj], [arguments_scope_discharge_request],
//   [symbol_token] are [NtnNotationData], [NtnParsingNotationData],
//   [NtnArgumentsScopeObj], [NtnArgsScopeDischargeRequest] (constructors
//   kept) and [NtnSymbolToken] (constructors [NtnWhiteSpace] /
//   [NtnString]: [String] is a builtin type name).
// * [String.Map] / [Id.Map] / [CustomName.Map] / [GlobRefMap] /
//   [ScopeClassMap] / [EntryCoercionMap] / [NotationMap] are immutable
//   sorted maps. Their iteration order is the MoonBit order of the keys:
//   for strings (and notations, whose key is a string) MoonBit compares
//   the length first, so folds over [scope_map] (printing of all scopes,
//   the list of scopes in which an unknown notation is available, the
//   list of notations of a scope) visit the keys in a different order
//   than OCaml's lexicographic order. [browse_notation] sorts its result
//   with OCaml's lexicographic [String.compare] (private
//   [ntn_string_compare]) and a stable sort, as [List.sort].
//   [Environ.QGlobRef.Map] ignores its environment argument (kernel names
//   are canonical in the port).
// * [Not_found]: [find_interpretation] and its [find] callbacks raise
//   [@library.NotFound] (the callbacks of [find_prim_token] may also raise
//   the errors of the primitive token interpreters, which propagate as in
//   OCaml); [find_uninterpretation] returns an [Option];
//   [level_of_notation] and [get_ntn_gram_locs] raise [@library.NotFound]
//   as in OCaml (so [locate_notation] raises [NotFound] for a notation that
//   has no recorded grammar location, as OCaml does); [subst_scope_class]
//   uses a private copy [ntn_subst_cl_typ] of [Coercionops.subst_cl_typ]
//   returning [None] where OCaml raises [Not_found] (where
//   [@pretyping.subst_cl_typ] raises [@clib.NotFound]).
//   [Global.section_instance] failing with [@library.NotFound] is caught as in
//   [discharge_arguments_scope].
// * Anomalies ([CErrors.anomaly], [assert false], [List.firstn] failures)
//   are [abort]s. Errors raised by [Coercionops.find_class_type] inside the
//   (non-raising) substitution function of the ARGUMENTS-SCOPE object
//   abort.
// * [Nametab.CustomEntries.pr] can raise [@library.NotFound]: [pr_notation]
//   raises it; the warning printers (which cannot raise) render an unknown
//   custom entry with its kernel name.
// * Labelled/optional arguments: [~use] is [use_~], [?where] is
//   [where_?], [?tolerant] is a positional [Bool] of the private
//   [ntn_find_scope_gen]; [?verbose] is [verbose~ : Bool = true];
//   [~non_included] is [non_included~ : Bool = false].
// * Strings are UTF-16 in MoonBit: the scanning functions on notation
//   strings ([split_notation_string], [decompose_notation_pure_key]) work on
//   code units; they only look for ASCII characters (space, quotes), so the
//   result is the same as OCaml's byte scanning.
// * Registrations: the summaries ("notation_level_map", "ntn-gram-locs",
//   "symbols"), the library objects ("PRIM-TOKEN-INTERP",
//   "ARGUMENTS-SCOPE"), the warnings and the printer of [UnknownInterp] are
//   registered at initialisation (top-level [let]s and [fn init]).
// * [Util.union] is [@clib.Union] ([Inl] / [Inr]).
// * [interp_notation] attaches the location with [Loc::raise_with_loc] (no
//   [Exninfo]).

// ---------------------------------------------------------------------------
// Notations

///|
/// [notation_cat]
pub let notation_cat : @library.Category = @library.create_category(
  "notations",
)

///|
/// Printing of a custom entry name ([Nametab.CustomEntries.pr]).
fn ntn_pr_custom_entry(s : @library.CustomName) -> @lib.Pp raise @library.NotFound {
  @library.custom_entries.pr(s)
}

///|
/// [pr_notation]
pub fn pr_notation(ntn : Notation) -> @lib.Pp raise @library.NotFound {
  @lib.qstring(ntn.ntn_key) +
  (match ntn.ntn_entry {
    InConstrEntry => @lib.mt()
    InCustomEntry(s) => @lib.str(" in custom ") + ntn_pr_custom_entry(s)
  })
}

///|
/// [pr_notation] for printers that cannot raise (warnings, error printers):
/// an unknown custom entry is printed with its kernel name.
fn ntn_pr_notation_nofail(ntn : Notation) -> @lib.Pp {
  pr_notation(ntn) catch {
    _ =>
      @lib.qstring(ntn.ntn_key) +
      (match ntn.ntn_entry {
        InConstrEntry => @lib.mt()
        InCustomEntry(s) => @lib.str(" in custom ") + @lib.str(s.to_string())
      })
  }
}

///|
/// [NotationSet]
pub type NotationSet = @sorted_set.SortedSet[Notation]

///|
/// [NotationMap]
pub type NotationMap[V] = @sorted_map.SortedMap[Notation, V]

///|
/// [SpecificNotationSet]
pub type SpecificNotationSet = @sorted_set.SortedSet[SpecificNotation]

///|
/// [SpecificNotationMap]
pub type SpecificNotationMap[V] = @sorted_map.SortedMap[SpecificNotation, V]

// ---------------------------------------------------------------------------
// Scope of symbols

///|
/// [delimiters]
pub type Delimiters = String

///|
/// [notation_location]: (dirpath of the library, module and section-only
/// dirpath, location) and the string used to generate the notation.
pub type NotationLocation = (
  (@kernel.DirPath, @kernel.DirPath, @lib.Loc?),
  String,
)

///|
/// [notation_data]
priv struct NtnNotationData {
  not_interp : Interpretation
  not_location : NotationLocation
  not_user_warns : @lib.UserWarn?
}

///|
/// [parsing_notation_data] (the booleans are the activations).
priv enum NtnParsingNotationData {
  NoParsingData
  OnlyParsingData(Bool, NtnNotationData)
  /// activation for parsing, activation for printing, common data
  ParsingAndPrintingData(Bool, Bool, NtnNotationData)
}

///|
/// [scope]
pub struct Scope {
  priv notations : @sorted_map.SortedMap[
    Notation,
    (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]),
  ]
  priv delimiters : String?
}

///|
/// Scopes table: scope_name -> symbol_interpretation
let ntn_scope_map : Ref[@sorted_map.SortedMap[String, Scope]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// Delimiter table : delimiter -> scope_name
let ntn_delimiters_map : Ref[@sorted_map.SortedMap[String, String]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
let ntn_empty_scope : Scope = {
  notations: @sorted_map.SortedMap::empty(),
  delimiters: None,
}

///|
/// [default_scope]: empty name, not available from outside
let ntn_default_scope : String = ""

///|
fn ntn_init_scope_map() -> Unit {
  ntn_scope_map.val = ntn_scope_map.val.insert(
    ntn_default_scope,
    ntn_empty_scope,
  )
}

// Operations on scopes

///|
let ntn_warn_scope_start_ : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="scope-underscore-start",
  category=@lib.CoreCategories::syntax(),
  default=AsError,
  _ => @lib.strbrk("Scope names should not start with an underscore."),
)

///|
let ntn_warn_undeclared_scope : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="undeclared-scope",
  category=@lib.Deprecation::get_generic_cat("8.10"),
  scope => @lib.strbrk(
      "Declaring a scope implicitly is deprecated; use in advance an explicit ",
    ) +
    @lib.str("\"Declare Scope ") +
    @lib.str(scope) +
    @lib.str(".\"."),
)

///|
/// [declare_scope]
pub fn declare_scope(scope : String) -> Unit raise {
  if scope != "" && scope[0] == '_' {
    ntn_warn_scope_start_.warn(())
  }
  if ntn_scope_map.val.get(scope) is None {
    ntn_scope_map.val = ntn_scope_map.val.insert(scope, ntn_empty_scope)
  }
}

///|
fn[A] ntn_error_unknown_scope(sc : String) -> A raise @lib.UserError {
  @lib.user_err(@lib.str("Scope ") + @lib.str(sc) + @lib.str(" is not declared."))
}

///|
/// [find_scope ?tolerant scope]
fn ntn_find_scope_gen(tolerant : Bool, scope : String) -> Scope raise {
  match ntn_scope_map.val.get(scope) {
    Some(sc) => sc
    None =>
      if tolerant {
        // tolerant mode to be turn off after deprecation phase
        ntn_warn_undeclared_scope.warn(scope)
        ntn_scope_map.val = ntn_scope_map.val.insert(scope, ntn_empty_scope)
        ntn_empty_scope
      } else {
        ntn_error_unknown_scope(scope)
      }
  }
}

///|
fn ntn_check_scope(tolerant : Bool, scope : String) -> Unit raise {
  ignore(ntn_find_scope_gen(tolerant, scope))
}

///|
/// [ensure_scope]: to be removed after deprecation phase
pub fn ensure_scope(scope : String) -> Unit raise {
  ntn_check_scope(true, scope)
}

///|
/// [find_scope]
pub fn find_scope(scope : String) -> Scope raise {
  ntn_find_scope_gen(false, scope)
}

///|
/// [scope_delimiters]
pub fn scope_delimiters(scope : Scope) -> String? {
  scope.delimiters
}

///|
/// [normalize_scope sc]: [sc] might be here a [scope_name] or a
/// [delimiter] (now allowed after Open Scope)
pub fn normalize_scope(sc : String) -> String raise @lib.UserError {
  if ntn_scope_map.val.get(sc) is Some(_) {
    return sc
  }
  match ntn_delimiters_map.val.get(sc) {
    Some(sc1) if ntn_scope_map.val.get(sc1) is Some(_) => sc1
    _ => ntn_error_unknown_scope(sc)
  }
}

// The global stack of scopes

///|
/// [scope_item]
pub enum ScopeItem {
  OpenScopeItem(String)
  LonelyNotationItem(Notation)
}

///|
/// [scopes] (= [scope_name list])
pub type Scopes = @list.List[ScopeItem]

///|
fn ntn_scope_item_eq(s1 : ScopeItem, s2 : ScopeItem) -> Bool {
  match (s1, s2) {
    (OpenScopeItem(s1), OpenScopeItem(s2)) => s1 == s2
    (LonelyNotationItem(s1), LonelyNotationItem(s2)) => notation_eq(s1, s2)
    _ => false
  }
}

///|
let ntn_scope_stack : Ref[@list.List[ScopeItem]] = Ref(@list.List([]))

///|
/// [current_scopes]
pub fn current_scopes() -> Scopes {
  ntn_scope_stack.val
}

///|
/// [scope_is_open_in_scopes]
pub fn scope_is_open_in_scopes(sc : String, l : Scopes) -> Bool {
  l.any(x => x is OpenScopeItem(sc1) && sc == sc1)
}

///|
/// [scope_is_open]
pub fn scope_is_open(sc : String) -> Bool {
  scope_is_open_in_scopes(sc, ntn_scope_stack.val)
}

///|
/// [open_scope]
pub fn open_scope(sc : String) -> Unit {
  ntn_scope_stack.val = ntn_scope_stack.val.prepend(OpenScopeItem(sc))
}

///|
/// [close_scope]: [List.remove] removes all the occurrences.
pub fn close_scope(sc : String) -> Unit {
  let it = OpenScopeItem(sc)
  ntn_scope_stack.val = ntn_scope_stack.val.filter(x => !ntn_scope_item_eq(
    it, x,
  ))
}

///|
/// [empty_scope_stack]
pub let empty_scope_stack : Scopes = @list.List([])

///|
/// [push_scope]
pub fn push_scope(sc : String, scopes : Scopes) -> Scopes {
  scopes.prepend(OpenScopeItem(sc))
}

///|
/// [make_current_scopes]: the scopes of [scopes] pushed (the first one on
/// top) on the current stack.
fn ntn_make_current_scopes(scopes : Subscopes) -> Scopes {
  scopes.map(p => OpenScopeItem(p.1)).concat(ntn_scope_stack.val)
}

// Delimiters

///|
let ntn_warn_scope_delimiter_start_ : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="scope-delimiter-underscore-start",
  category=@lib.CoreCategories::syntax(),
  default=AsError,
  _ => @lib.strbrk("Scope delimiters should not start with an underscore."),
)

///|
let ntn_warn_hiding_key : @lib.WarnMsg[(String, String)] = @lib.CWarnings::create(
  name="hiding-delimiting-key",
  category=@lib.CoreCategories::parsing(),
  p => {
    let (key, oldscope) = p
    @lib.str("Hiding binding of key ") +
    @lib.str(key) +
    @lib.str(" to ") +
    @lib.str(oldscope)
  },
)

///|
/// [declare_delimiters]
pub fn declare_delimiters(scope : String, key : String) -> Unit raise {
  if key != "" && key[0] == '_' {
    ntn_warn_scope_delimiter_start_.warn(())
  }
  let sc = find_scope(scope)
  let newsc = { ..sc, delimiters: Some(key) }
  match sc.delimiters {
    None => ntn_scope_map.val = ntn_scope_map.val.insert(scope, newsc)
    Some(oldkey) if oldkey == key => ()
    Some(_) => ntn_scope_map.val = ntn_scope_map.val.insert(scope, newsc)
  }
  match ntn_delimiters_map.val.get(key) {
    Some(oldscope) =>
      if oldscope != scope {
        ntn_warn_hiding_key.warn((key, oldscope))
        ntn_delimiters_map.val = ntn_delimiters_map.val.insert(key, scope)
      }
    None => ntn_delimiters_map.val = ntn_delimiters_map.val.insert(key, scope)
  }
}

///|
/// [remove_delimiters]
pub fn remove_delimiters(scope : String) -> Unit raise {
  let sc = find_scope(scope)
  let newsc = { ..sc, delimiters: None }
  match sc.delimiters {
    None =>
      @lib.user_err(
        @lib.str("No bound key for scope ") + @lib.str(scope) + @lib.str("."),
      )
    Some(key) => {
      ntn_scope_map.val = ntn_scope_map.val.insert(scope, newsc)
      if ntn_delimiters_map.val.get(key) is None {
        abort("Anomaly: A delimiter for scope [scope] should exist")
      }
      ntn_delimiters_map.val = ntn_delimiters_map.val.remove(key)
    }
  }
}

///|
/// [find_delimiters_scope ?loc key]
pub fn find_delimiters_scope(
  loc? : @lib.Loc,
  key : String,
) -> String raise @lib.UserError {
  match ntn_delimiters_map.val.get(key) {
    Some(sc) => sc
    None =>
      @lib.user_err(
        loc?,
        @lib.str("Unknown scope delimiting key ") +
        @lib.str(key) +
        @lib.str("."),
      )
  }
}

// Dealing with precedences

///|
fn ntn_entry_relative_level_le(child : Int, l : EntryRelativeLevel) -> Bool {
  match l {
    LevelLt(parent) => child < parent
    LevelLe(parent) => child <= parent
    LevelSome => true
  }
}

///|
let ntn_notation_level_map : Ref[@sorted_map.SortedMap[Notation, Level]] = @library.Summary::ref_(
  stage=Synterp,
  name="notation_level_map",
  @sorted_map.SortedMap::empty(),
)

///|
/// [declare_notation_level]
pub fn declare_notation_level(ntn : Notation, level : Level) -> Unit {
  if ntn_notation_level_map.val.contains(ntn) {
    abort(
      "Anomaly: Notation " +
      @lib.string_of_ppcmds(ntn_pr_notation_nofail(ntn)) +
      " is already assigned a level.",
    )
  }
  ntn_notation_level_map.val = ntn_notation_level_map.val.insert(ntn, level)
}

// Primitive tokens

///|
/// [required_module]
pub type RequiredModule = (@library.FullPath, @list.List[String])

///|
/// Table from scope_name to backtrack-able informations about interpreters
/// (in particular interpreter unique id).
let ntn_prim_token_interp_infos : Ref[
  @sorted_map.SortedMap[String, (RequiredModule, PrimTokenInterpInfo)],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// Table from global_reference to backtrack-able informations about
/// prim_token uninterpretation (in particular uninterpreter unique id).
let ntn_prim_token_uninterp_infos : Ref[
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    @list.List[(String, (PrimTokenInterpInfo, Bool))],
  ],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// [prim_token_infos]
pub(all) struct PrimTokenInfos {
  /// Is this interpretation local?
  pt_local : Bool
  /// Concerned scope
  pt_scope : String
  /// Unique id "pointing" to (un)interp functions, OR a number notation
  /// object describing (un)interp functions
  pt_interp_info : PrimTokenInterpInfo
  /// Module that should be loaded first
  pt_required : RequiredModule
  /// Entry points during uninterpretation
  pt_refs : @list.List[@kernel.GlobRef]
  /// Is this prim token legal in match patterns ?
  pt_in_match : Bool
}

///|
fn ntn_cache_prim_token_interpretation(infos : PrimTokenInfos) -> Unit raise {
  let ptii = infos.pt_interp_info
  let sc = infos.pt_scope
  ntn_check_scope(true, sc)
  ntn_prim_token_interp_infos.val = ntn_prim_token_interp_infos.val.insert(
    sc,
    (infos.pt_required, ptii),
  )
  infos.pt_refs.each(r => {
    let l = ntn_prim_token_uninterp_infos.val.get(r).unwrap_or(
      @list.List([]),
    )
    ntn_prim_token_uninterp_infos.val = ntn_prim_token_uninterp_infos.val.insert(
      r,
      l.prepend((sc, (ptii, infos.pt_in_match))),
    )
  })
}

///|
fn ntn_subst_prim_token_interpretation(
  subs : @kernel.Substitution,
  infos : PrimTokenInfos,
) -> PrimTokenInfos {
  {
    ..infos,
    pt_interp_info: subst_prim_token_interp_info(subs, infos.pt_interp_info),
    pt_refs: infos.pt_refs.map(r => @library.subst_global_reference(subs, r)),
  }
}

///|
fn ntn_classify_prim_token_interpretation(
  infos : PrimTokenInfos,
) -> @library.Substitutivity {
  if infos.pt_local {
    Dispose
  } else {
    Substitute
  }
}

///|
let ntn_in_prim_token_interp : (PrimTokenInfos) -> @clib.Dyn = @library.declare_object({
  ..@library.default_object("PRIM-TOKEN-INTERP"),
  open_function: @library.simple_open(cat=notation_cat, infos => ntn_cache_prim_token_interpretation(
    infos,
  )),
  cache_function: ntn_cache_prim_token_interpretation,
  subst_function: ntn_subst_prim_token_interpretation,
  classify_function: ntn_classify_prim_token_interpretation,
})

///|
/// [enable_prim_token_interpretation]: activate a prim token interpretation
/// whose unique id and functions have already been registered.
pub fn enable_prim_token_interpretation(infos : PrimTokenInfos) -> Unit raise {
  @library.Lib::add_leaf(ntn_in_prim_token_interp(infos))
}

///|
fn ntn_glob_prim_constr_key(c : @pretyping.GlobConstr) -> @kernel.GlobRef? {
  match c.get() {
    GRef(ref_, _) => Some(@library.canonical_gr(ref_))
    GApp(c, _) =>
      match c.get() {
        GRef(ref_, _) => Some(@library.canonical_gr(ref_))
        _ => None
      }
    GProj((cst, _), _, _) => Some(@library.canonical_gr(ConstRef(cst)))
    _ => None
  }
}

///|
fn ntn_check_required_module(
  loc : @lib.Loc?,
  sc : String,
  req : RequiredModule,
) -> Unit raise {
  let (sp, d) = req
  ignore(@library.Nametab::global_of_path(sp)) catch {
    @library.NotFound =>
      match d {
        Empty =>
          @lib.user_err(
            loc?,
            @lib.str("Cannot interpret in ") +
            @lib.str(sc) +
            @lib.str(" because ") +
            @library.pr_path(sp) +
            @lib.str(" could not be found in the current environment."),
          )
        _ =>
          @lib.user_err(
            loc?,
            @lib.str("Cannot interpret in ") +
            @lib.str(sc) +
            @lib.str(" without requiring first module ") +
            @lib.str(d.last().unwrap()) +
            @lib.str("."),
          )
      }
    e => raise e
  }
}

// Look if some notation or number printer in [scope] can be used in the
// scope stack [scopes], and if yes, using delimiters or not

///|
fn ntn_find_with_delimiters(
  ntn_scope : NotationWithOptionalScope,
) -> (Subscopes, String?)? {
  match ntn_scope {
    LastLonelyNotation => None
    NotationInScope(scope) =>
      match ntn_scope_map.val.get(scope) {
        Some({ delimiters: Some(key), .. }) =>
          Some((@list.List([(DelimUnboundedScope, scope)]), Some(key)))
        Some(_) => None
        None => None
      }
  }
}

///|
fn ntn_find_without_delimiters(
  find : (String) -> Bool,
  ntn_scope : NotationWithOptionalScope,
  ntn : Notation?,
  scopes : Scopes,
) -> (Subscopes, String?)? {
  match scopes {
    More(OpenScopeItem(scope), tail=scopes) =>
      // Is the expected ntn/numpr attached to the most recently open scope?
      match ntn_scope {
        NotationInScope(scope1) if scope == scope1 =>
          Some((@list.List([]), None))
        _ =>
          // If the most recently open scope has a notation/number printer
          // but not the expected one then we need delimiters
          if find(scope) {
            ntn_find_with_delimiters(ntn_scope)
          } else {
            ntn_find_without_delimiters(find, ntn_scope, ntn, scopes)
          }
      }
    More(LonelyNotationItem(ntn1), tail=scopes) =>
      match ntn {
        Some(ntn2) if notation_eq(ntn1, ntn2) =>
          match ntn_scope {
            // If the first notation with same string in the visibility
            // stack is the one we want to print, then it can be used
            // without risking a collision
            LastLonelyNotation => Some((@list.List([]), None))
            // A lonely notation is liable to hide the scoped notation to
            // print, we check if the lonely notation is active to know if
            // the delimiter of the scoped notation is needed
            NotationInScope(_) =>
              if find(ntn_default_scope) {
                ntn_find_with_delimiters(ntn_scope)
              } else {
                ntn_find_without_delimiters(find, ntn_scope, ntn, scopes)
              }
          }
        // A lonely notation which does not interfere with the notation to
        // use
        _ => ntn_find_without_delimiters(find, ntn_scope, ntn, scopes)
      }
    // Can we switch to [scope]? Yes if it has defined delimiters
    Empty => ntn_find_with_delimiters(ntn_scope)
  }
}

// The mapping between notations and their interpretation

///|
fn ntn_pr_optional_scope(s : NotationWithOptionalScope) -> @lib.Pp {
  match s {
    LastLonelyNotation => @lib.mt()
    NotationInScope(scope) =>
      @lib.spc() + @lib.strbrk("in scope") + @lib.spc() + @lib.str(scope)
  }
}

///|
/// [warning_overridden_name]
pub let warning_overridden_name : String = "notation-overridden"

///|
let ntn_w_nota_overridden : @lib.Warning = @lib.CWarnings::create_warning(
  from=[@lib.CoreCategories::parsing()],
  name=warning_overridden_name,
)

///|
let ntn_warn_notation_overridden : @lib.WarnMsg[
  (NotationWithOptionalScope, Notation),
] = @lib.CWarnings::create_in(ntn_w_nota_overridden, p => {
  let (scope, ntn) = p
  @lib.str("Notation") +
  @lib.spc() +
  ntn_pr_notation_nofail(ntn) +
  @lib.spc() +
  @lib.strbrk("was already used") +
  ntn_pr_optional_scope(scope) +
  @lib.str(".")
})

///|
let ntn_warn_deprecation_overridden : @lib.WarnMsg[
  ((NotationWithOptionalScope, Notation), @lib.UserWarn?, @lib.UserWarn?),
] = @lib.CWarnings::create_in(ntn_w_nota_overridden, p => {
  let ((scope, ntn), old, now) = p
  match (old, now) {
    (None, None) => abort("assert false: warn_deprecation_overridden")
    (None, Some(_)) =>
      @lib.str("Notation") +
      @lib.spc() +
      ntn_pr_notation_nofail(ntn) +
      ntn_pr_optional_scope(scope) +
      @lib.spc() +
      @lib.strbrk("is now marked as deprecated") +
      @lib.str(".")
    (Some(_), None) =>
      @lib.str("Cancelling previous deprecation of notation") +
      @lib.spc() +
      ntn_pr_notation_nofail(ntn) +
      ntn_pr_optional_scope(scope) +
      @lib.str(".")
    (Some(_), Some(_)) =>
      @lib.str("Amending deprecation of notation") +
      @lib.spc() +
      ntn_pr_notation_nofail(ntn) +
      ntn_pr_optional_scope(scope) +
      @lib.str(".")
  }
})

///|
fn ntn_warn_override_if_needed(
  sn : (NotationWithOptionalScope, Notation),
  overridden : Bool,
  data : NtnNotationData,
  old_data : NtnNotationData,
) -> Unit raise {
  if overridden {
    ntn_warn_notation_overridden.warn(sn)
  } else if data.not_user_warns != old_data.not_user_warns {
    ntn_warn_deprecation_overridden.warn(
      (sn, old_data.not_user_warns, data.not_user_warns),
    )
  }
}

///|
fn ntn_check_parsing_override(
  sn : (NotationWithOptionalScope, Notation),
  data : NtnNotationData,
  old : NtnParsingNotationData,
) -> Interpretation? raise {
  match old {
    OnlyParsingData(_, old_data) => {
      let overridden = !interpretation_eq(data.not_interp, old_data.not_interp)
      ntn_warn_override_if_needed(sn, overridden, data, old_data)
      None
    }
    ParsingAndPrintingData(_, on_printing, old_data) => {
      let overridden = !interpretation_eq(data.not_interp, old_data.not_interp)
      ntn_warn_override_if_needed(sn, overridden, data, old_data)
      if on_printing {
        Some(old_data.not_interp)
      } else {
        None
      }
    }
    NoParsingData => None
  }
}

///|
fn ntn_check_printing_override(
  sn : (NotationWithOptionalScope, Notation),
  data : NtnNotationData,
  parsingdata : NtnParsingNotationData,
  printingdata : @list.List[(Bool, NtnNotationData)],
) -> (NtnParsingNotationData, Bool) raise {
  let parsing_update = match parsingdata {
    OnlyParsingData(_) | NoParsingData => parsingdata
    ParsingAndPrintingData(_, _, old_data) => {
      let overridden = !interpretation_eq(data.not_interp, old_data.not_interp)
      ntn_warn_override_if_needed(sn, overridden, data, old_data)
      if overridden {
        NoParsingData
      } else {
        parsingdata
      }
    }
  }
  let exists = printingdata.any(p => {
    let (_, old_data) = p
    let exists = interpretation_eq(data.not_interp, old_data.not_interp)
    if exists && data.not_user_warns != old_data.not_user_warns {
      ntn_warn_deprecation_overridden.warn(
        (sn, old_data.not_user_warns, data.not_user_warns),
      )
    }
    exists
  })
  (parsing_update, exists)
}

///|
fn ntn_update_notation_data(
  sn : (NotationWithOptionalScope, Notation),
  use_ : NotationUse,
  data : NtnNotationData,
  table : @sorted_map.SortedMap[
    Notation,
    (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]),
  ],
) -> (
  @sorted_map.SortedMap[
    Notation,
    (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]),
  ],
  Interpretation?,
) raise {
  let ntn = sn.1
  let (parsingdata, printingdata) = table
    .get(ntn)
    .unwrap_or((NoParsingData, @list.List([])))
  match use_ {
    OnlyParsing => {
      let printing_update = ntn_check_parsing_override(sn, data, parsingdata)
      (
        table.insert(ntn, (OnlyParsingData(true, data), printingdata)),
        printing_update,
      )
    }
    ParsingAndPrinting => {
      let printing_update = ntn_check_parsing_override(sn, data, parsingdata)
      (
        table.insert(ntn, (ParsingAndPrintingData(true, true, data), printingdata)),
        printing_update,
      )
    }
    OnlyPrinting => {
      let (parsingdata, exists) = ntn_check_printing_override(
        sn, data, parsingdata, printingdata,
      )
      let printingdata = if exists {
        printingdata
      } else {
        printingdata.prepend((true, data))
      }
      (table.insert(ntn, (parsingdata, printingdata)), None)
    }
  }
}

///|
/// [find_one_interpretation ntn find item]; [find] raises
/// [@library.NotFound] when there is no interpretation in the given scope.
fn[A] ntn_find_one_interpretation(
  ntn : Notation,
  find : (String) -> A raise,
  item : ScopeItem,
) -> (A, String?)? raise {
  match item {
    OpenScopeItem(scope) => {
      let n = find(scope) catch {
        @library.NotFound => return None
        e => raise e
      }
      Some((n, Some(scope)))
    }
    LonelyNotationItem(ntn1) if notation_eq(ntn1, ntn) => {
      // e.g. because single notation only for constr, not cases_pattern
      let n = find(ntn_default_scope) catch {
        @library.NotFound => return None
        e => raise e
      }
      Some((n, None))
    }
    LonelyNotationItem(_) => None
  }
}

///|
/// [find_interpretation]: raises [@library.NotFound] if no scope has an
/// interpretation.
fn[A] ntn_find_interpretation(
  ntn : Notation,
  find : (String) -> A raise,
  scopes : Scopes,
) -> (A, String?) raise {
  for item in scopes {
    match ntn_find_one_interpretation(ntn, find, item) {
      Some(v) => return v
      None => ()
    }
  }
  raise @library.NotFound
}

///|
/// [find_notation ntn sc]: the active parsing data of [ntn] in [sc]; raises
/// [@library.NotFound] otherwise.
fn ntn_find_notation(ntn : Notation, sc : String) -> NtnNotationData raise {
  match find_scope(sc).notations.get(ntn) {
    Some((OnlyParsingData(true, data), _))
    | Some((ParsingAndPrintingData(true, _, data), _)) => data
    _ => raise @library.NotFound
  }
}

///|
fn ntn_notation_of_prim_token(p : PrimToken) -> Notation {
  let k = match p {
    Number((SPlus, n)) => n.sprint()
    Number((SMinus, n)) => "- " + n.sprint()
    String(s) => @clib.CString::quote_coq_string(s)
  }
  { ntn_entry: InConstrEntry, ntn_key: k }
}

///|
fn ntn_find_prim_token(
  check_allowed : (@pretyping.GlobConstr) -> Unit raise,
  loc : @lib.Loc?,
  p : PrimToken,
  sc : String,
) -> @pretyping.GlobConstr raise {
  // Try for a user-defined numerical notation
  try {
    let n = ntn_find_notation(ntn_notation_of_prim_token(p), sc)
    let (_, c) = n.not_interp
    let pat = glob_constr_of_notation_constr(loc?, c)
    check_allowed(pat)
    pat
  } catch {
    @library.NotFound => {
      // Try for a primitive numerical notation
      let (spdir, info) = match ntn_prim_token_interp_infos.val.get(sc) {
        Some(x) => x
        None => raise @library.NotFound
      }
      ntn_check_required_module(loc, sc, spdir)
      let pat = do_interp(loc?, info, p)
      check_allowed(pat)
      pat
    }
    e => raise e
  }
}

///|
fn ntn_interp_prim_token_gen(
  loc : @lib.Loc?,
  g : (@pretyping.GlobConstr) -> Unit raise,
  p : PrimToken,
  local_scopes : Subscopes,
) -> @pretyping.GlobConstr raise {
  let scopes = ntn_make_current_scopes(local_scopes)
  let p_as_ntn = ntn_notation_of_prim_token(p)
  let (pat, _) = ntn_find_interpretation(
    p_as_ntn,
    sc => ntn_find_prim_token(g, loc, p, sc),
    scopes,
  ) catch {
    @library.NotFound =>
      @lib.user_err(
        loc?,
        (match p {
          Number(_) =>
            @lib.str("No interpretation for number ") +
            ntn_pr_notation_nofail(ntn_notation_of_prim_token(p))
          String(s) => @lib.str("No interpretation for string ") + @lib.qs(s)
        }) +
        @lib.str("."),
      )
    e => raise e
  }
  pat
}

///|
/// [interp_prim_token ?loc p local_scopes]: the [glob_constr] bound to a
/// primitive token in a given scope context.
pub fn interp_prim_token(
  loc? : @lib.Loc,
  p : PrimToken,
  local_scopes : Subscopes,
) -> @pretyping.GlobConstr raise {
  ntn_interp_prim_token_gen(loc, _ => (), p, local_scopes)
}

///|
/// [interp_prim_token_cases_pattern_expr ?loc check_allowed p
/// local_scopes]: returns a glob_constr representing a pattern.
pub fn interp_prim_token_cases_pattern_expr(
  loc? : @lib.Loc,
  check_allowed : (@pretyping.GlobConstr) -> Unit raise,
  p : PrimToken,
  local_scopes : Subscopes,
) -> @pretyping.GlobConstr raise {
  ntn_interp_prim_token_gen(loc, check_allowed, p, local_scopes)
}

///|
let ntn_warn_notation : @lib.DeprAndUserWarnings[Notation, Unit] = @lib.DeprAndUserWarnings::create(
  object_name="Notation",
  warning_name_base="notation",
  ntn_pr_notation_nofail,
)

///|
/// [exception UnknownInterp of notation * scopes]
priv suberror NtnUnknownInterp {
  NtnUnknownInterp(Notation, Scopes)
}

///|
fn ntn_explain_unknown_interp(ntn : Notation, scopes : Scopes) -> @lib.Pp raise {
  let find_inactive = (sc : String) => {
    match find_scope(sc).notations.get(ntn) {
      Some((OnlyParsingData(active, _), _))
      | Some((ParsingAndPrintingData(active, _, _), _)) =>
        if active {
          abort("assert false: explain_unknown_interp")
        }
      Some((NoParsingData, _)) | None => raise @library.NotFound
    }
  }
  let inactive_in_scope = @list.List([])
  let inactive_in_scope = scopes.fold(init=inactive_in_scope, (acc, sc) => match
    ntn_find_one_interpretation(ntn, find_inactive, sc) {
    Some((_, s)) => acc.prepend(s)
    None => acc
  }).rev()
  let unused_scope_map = scopes.fold(init=ntn_scope_map.val, (scope_map, item) => match
    item {
    OpenScopeItem(sc) => scope_map.remove(sc)
    LonelyNotationItem(ntn1) =>
      if notation_eq(ntn, ntn1) {
        scope_map.remove(ntn_default_scope)
      } else {
        scope_map
      }
  })
  // [String.Map.fold]: in [String.compare] order
  let out_of_scope = @kernel.id_map_bindings(unused_scope_map).fold(init=@list.List([]), (
    acc,
    b,
  ) => match b.1.notations.get(ntn) {
    Some((OnlyParsingData(_), _)) | Some((ParsingAndPrintingData(_), _)) => {
      let sc = b.0
      let sc = if sc == ntn_default_scope { None } else { Some(sc) }
      acc.prepend(sc)
    }
    Some((NoParsingData, _)) | None => acc
  })
  let pr_scope = (s : String?) => match s {
    None => @lib.str("the default scope")
    Some(sc) => @lib.str(sc)
  }
  let out_of_scope = if out_of_scope.is_empty() {
    @lib.mt()
  } else {
    @lib.spc() +
    @lib.str("This notation is available in ") +
    @lib.pr_enum(pr_scope, out_of_scope) +
    @lib.str(".")
  }
  let inactive_in_scope = if inactive_in_scope.is_empty() {
    @lib.mt()
  } else {
    @lib.spc() +
    @lib.str("This notation is currently disabled in ") +
    @lib.pr_enum(pr_scope, inactive_in_scope) +
    @lib.str(".")
  }
  @lib.str("Unknown interpretation for notation ") +
  pr_notation(ntn) +
  @lib.str(".") +
  inactive_in_scope +
  out_of_scope
}

///|
fn init {
  @lib.CErrors::register_handler(e => match e {
    NtnUnknownInterp(ntn, scopes) => {
      let pp = ntn_explain_unknown_interp(ntn, scopes) catch {
        e2 =>
          return Some(
            @lib.str("<in exception printer>:") +
            @lib.spc() +
            @lib.CErrors::print(e2),
          )
      }
      Some(pp)
    }
    _ => None
  })
}

///|
/// [interp_notation ?loc ntn local_scopes]: the interpretation bound to a
/// notation.
pub fn interp_notation(
  loc? : @lib.Loc,
  ntn : Notation,
  local_scopes : Subscopes,
) -> (Interpretation, (NotationLocation, String?)) raise {
  let scopes = ntn_make_current_scopes(local_scopes)
  let (n, sc) = ntn_find_interpretation(
    ntn,
    sc => ntn_find_notation(ntn, sc),
    scopes,
  ) catch {
    @library.NotFound =>
      @lib.Loc::raise_with_loc(NtnUnknownInterp(ntn, scopes), loc?)
    e => raise e
  }
  match n.not_user_warns {
    Some(d) => ntn_warn_notation.warn(loc?, ntn, d)
    None => ()
  }
  (n.not_interp, (n.not_location, sc))
}

///|
fn ntn_has_active_parsing_rule_in_scope(ntn : Notation, sc : String) -> Bool {
  match ntn_scope_map.val.get(sc) {
    None => false
    Some(scope) =>
      match scope.notations.get(ntn) {
        Some((OnlyParsingData(active, _), _))
        | Some((ParsingAndPrintingData(active, _, _), _)) => active
        _ => false
      }
  }
}

///|
fn ntn_is_printing_active_in_scope(
  sn : (NotationWithOptionalScope, Notation),
  pat : Interpretation,
) -> Bool {
  let (scope, ntn) = sn
  let sc = match scope {
    NotationInScope(sc) => sc
    LastLonelyNotation => ntn_default_scope
  }
  let is_active = (extra : @list.List[(Bool, NtnNotationData)]) => match
    extra.find(p => interpretation_eq(p.1.not_interp, pat)) {
    Some((active, _)) => active
    None => false
  }
  match ntn_scope_map.val.get(sc) {
    None => false
    Some(scope) =>
      match scope.notations.get(ntn) {
        Some((ParsingAndPrintingData(_, active, d), extra)) =>
          if interpretation_eq(d.not_interp, pat) {
            active
          } else {
            is_active(extra)
          }
        Some((_, extra)) => is_active(extra)
        None => false
      }
  }
}

///|
/// [is_printing_inactive_rule]
pub fn is_printing_inactive_rule(
  rule : InterpRule,
  pat : Interpretation,
) -> Bool {
  match rule {
    NotationRule((scope, ntn)) =>
      !ntn_is_printing_active_in_scope((scope, ntn), pat)
    AbbrevRule(kn) =>
      match Abbreviation::find_opt(kn) {
        None => true
        Some(d) => !Abbreviation::enabled(d)
      }
  }
}

///|
/// [availability_of_notation (ntn_scope, ntn) scopes]: test if a notation
/// is available in the scopes context [scopes]; if available, the result is
/// not None; the returned subscopes is itself not the empty list if
/// delimiters are needed.
pub fn availability_of_notation(
  sn : SpecificNotation,
  scopes : Subscopes,
) -> (Subscopes, String?)? {
  let (ntn_scope, ntn) = sn
  ntn_find_without_delimiters(
    sc => ntn_has_active_parsing_rule_in_scope(ntn, sc),
    ntn_scope,
    Some(ntn),
    ntn_make_current_scopes(scopes),
  )
}

// ---------------------------------------------------------------------------
// Coercions between entries
//
// We support coercions from a custom entry at some level to an entry at
// some level (possibly the same), and from and to the constr entry.

///|
/// [entry_coercion]
pub type EntryCoercion = @list.List[SpecificNotation]

///|
/// We index coercions by pairs of entry names to avoid a full linear search
let ntn_entry_coercion_map : Ref[
  @sorted_map.SortedMap[
    (NotationEntry, NotationEntry),
    @list.List[((Int, EntryRelativeLevel), EntryCoercion)],
  ],
] = Ref(
  // Hard-wired coercion in constr corresponding to "( x )"
  @sorted_map.SortedMap::empty().insert(
    (InConstrEntry, InConstrEntry),
    @list.List([((0, LevelSome), @list.List([]))]),
  ),
)

///|
fn ntn_sublevel_ord(lev : EntryRelativeLevel, lev1 : EntryRelativeLevel) -> Bool {
  match (lev, lev1) {
    (_, LevelSome) => true
    (LevelSome, _) => false
    (LevelLt(n), LevelLt(n1)) | (LevelLe(n), LevelLe(n1)) => n <= n1
    (LevelLt(n), LevelLe(n1)) => n < n1
    (LevelLe(n), LevelLt(n1)) => n <= n1 - 1
  }
}

///|
/// [is_coercion]: for a rule of the form "Notation string := x (in
/// some-entry, x at some-relative-entry)", tell if going from some-entry to
/// some-relative-entry is coercing.
pub fn is_coercion(
  e : NotationEntryLevel,
  r : NotationEntryRelativeLevel,
) -> Bool {
  !notation_entry_eq(e.notation_entry, r.notation_subentry) ||
  (match r.notation_relative_level {
    LevelLt(n2) | LevelLe(n2) => e.notation_level < n2
    // unless n2 is the entry top level but we shall know it only
    // dynamically
    LevelSome => true
  })
}

///|
fn ntn_included(
  e : NotationEntryLevel,
  r : NotationEntryRelativeLevel,
) -> Bool {
  notation_entry_eq(e.notation_entry, r.notation_subentry) &&
  ntn_entry_relative_level_le(e.notation_level, r.notation_relative_level)
}

///|
fn ntn_search(
  nfrom : EntryRelativeLevel,
  nto : Int,
  l : @list.List[((Int, EntryRelativeLevel), EntryCoercion)],
) -> EntryCoercion? {
  for item in l {
    let ((pfrom, pto), coe) = item
    if ntn_entry_relative_level_le(pfrom, nfrom) &&
      ntn_entry_relative_level_le(nto, pto) {
      return Some(coe)
    }
  }
  None
}

///|
/// [availability_of_entry_coercion ?non_included entry_sublev entry_lev]: a
/// coercion path from some-relative-entry to some-entry if there is one.
pub fn availability_of_entry_coercion(
  non_included~ : Bool = false,
  entry_sublev : NotationEntryRelativeLevel,
  entry_lev : NotationEntryLevel,
) -> EntryCoercion? {
  if ntn_included(entry_lev, entry_sublev) && !non_included {
    // [entry] is by default included in [relative_entry]
    Some(@list.List([]))
  } else {
    match
      ntn_entry_coercion_map.val.get(
        (entry_sublev.notation_subentry, entry_lev.notation_entry),
      ) {
      Some(l) =>
        ntn_search(
          entry_sublev.notation_relative_level,
          entry_lev.notation_level,
          l,
        )
      None => None
    }
  }
}

///|
fn ntn_better_path(
  p : ((Int, EntryRelativeLevel), EntryCoercion),
  p1 : ((Int, EntryRelativeLevel), EntryCoercion),
) -> Bool {
  let ((lev1, sublev2), path) = p
  let ((lev1_, sublev2_), path_) = p1
  // better = shorter and lower source and higher target
  lev1 <= lev1_ &&
  ntn_sublevel_ord(sublev2_, sublev2) &&
  path.length() <= path_.length()
}

///|
fn ntn_insert_coercion_path(
  path : ((Int, EntryRelativeLevel), EntryCoercion),
  allpaths : @list.List[((Int, EntryRelativeLevel), EntryCoercion)],
) -> @list.List[((Int, EntryRelativeLevel), EntryCoercion)] {
  match allpaths {
    Empty => @list.List([path])
    More(path1, tail=paths) =>
      // If better or equal we keep the more recent one
      if ntn_better_path(path, path1) {
        paths.prepend(path)
      } else if ntn_better_path(path1, path) {
        allpaths
      } else {
        ntn_insert_coercion_path(path, paths).prepend(path1)
      }
  }
}

///|
/// [declare_entry_coercion ntn entry_level entry_relative_level']: add a
/// coercion from some-entry to some-relative-entry.
pub fn declare_entry_coercion(
  ntn : SpecificNotation,
  entry_level : NotationEntryLevel,
  entry_relative_level_ : NotationEntryRelativeLevel,
) -> Unit {
  let entry = entry_level.notation_entry
  let lev = entry_level.notation_level
  let entry_ = entry_relative_level_.notation_subentry
  let sublev_ = entry_relative_level_.notation_relative_level
  // Transitive closure. [Map.fold] visits the keys in increasing order,
  // each [List.fold_right] prepends the selected paths of a key (in order)
  // to the accumulator.
  let mut toaddleft = @list.List([])
  let mut toaddright = @list.List([])
  ntn_entry_coercion_map.val.each((k, paths) => {
    let (entry2, entry3) = k
    let left = paths.filter_map(p => {
      let ((lev2, sublev3), path) = p
      if ntn_included(entry_level, {
          notation_subentry: entry3,
          notation_relative_level: sublev3,
          notation_position: None,
        }) &&
        !ntn_included(
          { notation_entry: entry2, notation_level: lev2 },
          entry_relative_level_,
        ) {
        Some(((entry2, entry_), ((lev2, sublev_), path.concat(@list.List([ntn])))))
      } else {
        None
      }
    })
    toaddleft = left.concat(toaddleft)
    let right = paths.filter_map(p => {
      let ((lev2, sublev3), path) = p
      if ntn_included(
          { notation_entry: entry2, notation_level: lev2 },
          entry_relative_level_,
        ) &&
        !ntn_included(entry_level, {
          notation_subentry: entry3,
          notation_relative_level: sublev3,
          notation_position: None,
        }) {
        Some(((entry, entry3), ((lev, sublev3), path.prepend(ntn))))
      } else {
        None
      }
    })
    toaddright = right.concat(toaddright)
  })
  let all = toaddright
    .concat(toaddleft)
    .prepend(((entry, entry_), ((lev, sublev_), @list.List([ntn]))))
  // [List.fold_right]: the last element is added first. As in OCaml,
  // [olds] is read from the map as it was before the fold, not from the
  // accumulator.
  let base = ntn_entry_coercion_map.val
  ntn_entry_coercion_map.val = all
    .rev()
    .fold(init=base, (map, item) => {
      let (pair, path) = item
      let olds = base.get(pair).unwrap_or(@list.List([]))
      map.insert(pair, ntn_insert_coercion_path(path, olds))
    })
}

///|
let ntn_entry_has_global_map : Ref[@sorted_map.SortedMap[@kernel.KerName, Int]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [declare_custom_entry_has_global]
pub fn declare_custom_entry_has_global(
  s : @library.CustomName,
  n : Int,
) -> Unit raise {
  match ntn_entry_has_global_map.val.get(s) {
    Some(p) =>
      @lib.user_err(
        @lib.str("Custom entry ") +
        ntn_pr_custom_entry(s) +
        @lib.str(" has already a rule for global references at level ") +
        @lib.int(p) +
        @lib.str("."),
      )
    None =>
      ntn_entry_has_global_map.val = ntn_entry_has_global_map.val.insert(s, n)
  }
}

///|
/// [entry_has_global]
pub fn entry_has_global(r : NotationEntryRelativeLevel) -> Bool {
  match r.notation_subentry {
    InConstrEntry => true
    InCustomEntry(s) =>
      match ntn_entry_has_global_map.val.get(s) {
        Some(p) => ntn_entry_relative_level_le(p, r.notation_relative_level)
        None => false
      }
  }
}

///|
let ntn_entry_has_ident_map : Ref[@sorted_map.SortedMap[@kernel.KerName, Int]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [declare_custom_entry_has_ident]
pub fn declare_custom_entry_has_ident(
  s : @library.CustomName,
  n : Int,
) -> Unit raise {
  match ntn_entry_has_ident_map.val.get(s) {
    Some(p) =>
      @lib.user_err(
        @lib.str("Custom entry ") +
        ntn_pr_custom_entry(s) +
        @lib.str(" has already a rule for global references at level ") +
        @lib.int(p) +
        @lib.str("."),
      )
    None =>
      ntn_entry_has_ident_map.val = ntn_entry_has_ident_map.val.insert(s, n)
  }
}

///|
/// [entry_has_ident]
pub fn entry_has_ident(r : NotationEntryRelativeLevel) -> Bool {
  match r.notation_subentry {
    InConstrEntry => true
    InCustomEntry(s) =>
      match ntn_entry_has_ident_map.val.get(s) {
        Some(p) => ntn_entry_relative_level_le(p, r.notation_relative_level)
        None => false
      }
  }
}

///|
/// [app_level]
pub let app_level : Int = 10

///|
/// [prec_less]
pub fn prec_less(child : Int, l : EntryRelativeLevel) -> Bool {
  match l {
    LevelLt(parent) => child < parent
    LevelLe(parent) => child <= parent
    LevelSome => true
  }
}

///|
/// [may_capture_cont_after]
pub fn may_capture_cont_after(child : Int?, parent : EntryRelativeLevel) -> Bool {
  match child {
    None => false
    Some(lev_after) => prec_less(lev_after, parent)
  }
}

///|
/// [entry_coercion_kind]
pub(all) enum EntryCoercionKind {
  IsEntryCoercion(NotationEntryLevel, NotationEntryRelativeLevel)
  IsEntryGlobal(@library.CustomName, Int)
  IsEntryIdent(@library.CustomName, Int)
}

///|
/// [declare_notation (scopt, ntn) pat df ~use coe user_warns]
pub fn declare_notation(
  sn : SpecificNotation,
  pat : Interpretation,
  df : NotationLocation,
  use_~ : NotationUse,
  coe : EntryCoercionKind?,
  user_warns : @lib.UserWarn?,
) -> Unit raise {
  let (scopt, ntn) = sn
  // Register the interpretation
  let scope = match scopt {
    NotationInScope(s) => s
    LastLonelyNotation => ntn_default_scope
  }
  let sc = find_scope(scope)
  let notdata : NtnNotationData = {
    not_interp: pat,
    not_location: df,
    not_user_warns: user_warns,
  }
  let (notation_update, printing_update) = ntn_update_notation_data(
    (scopt, ntn),
    use_,
    notdata,
    sc.notations,
  )
  let sc = { ..sc, notations: notation_update }
  ntn_scope_map.val = ntn_scope_map.val.insert(scope, sc)
  // Register visibility of lonely notations
  match scopt {
    LastLonelyNotation =>
      ntn_scope_stack.val = ntn_scope_stack.val.prepend(LonelyNotationItem(ntn))
    NotationInScope(_) => ()
  }
  // Declare a possible coercion
  if use_ != OnlyParsing {
    match coe {
      Some(IsEntryCoercion(entry, subentry)) =>
        declare_entry_coercion((scopt, ntn), entry, subentry)
      Some(IsEntryGlobal(entry, n)) => declare_custom_entry_has_global(entry, n)
      Some(IsEntryIdent(entry, n)) => declare_custom_entry_has_ident(entry, n)
      None => {
        // Update the uninterpretation cache
        match printing_update {
          Some(pat) =>
            remove_uninterpretation(
              @library.Global::env(),
              NotationRule((scopt, ntn)),
              pat,
            )
          None => ()
        }
        declare_uninterpretation(
          @library.Global::env(),
          NotationRule((scopt, ntn)),
          pat,
        )
      }
    }
  }
}

///|
/// [availability_of_prim_token n printer_scope local_scopes]
pub fn availability_of_prim_token(
  n : PrimToken,
  printer_scope : String,
  local_scopes : Subscopes,
) -> String?? {
  let f = (scope : String) => match ntn_prim_token_interp_infos.val.get(scope) {
    None => false
    Some((_, uid)) => can_interp(uid, n)
  }
  let scopes = ntn_make_current_scopes(local_scopes)
  ntn_find_without_delimiters(f, NotationInScope(printer_scope), None, scopes).map(
    p => p.1,
  )
}

///|
/// [find_uninterpretation need_delim def find scopes]; [None] for OCaml's
/// [Not_found].
fn ntn_find_uninterpretation(
  need_delim : @list.List[Notation],
  def : @list.List[(String, PrimToken, String?)],
  find : (@list.List[Notation], String) -> (PrimToken, String?)?,
  scopes : Scopes,
) -> (PrimToken, String?)? {
  match scopes {
    Empty => {
      for item in def {
        match find(need_delim, item.0) {
          Some(r) => return Some(r)
          None => ()
        }
      }
      None
    }
    More(OpenScopeItem(scope), tail=scopes) =>
      match find(need_delim, scope) {
        Some(r) => Some(r)
        // TODO: here we should also update the need_delim list with all
        // regular notations in scope [scope] that could shadow a number
        // notation
        None => ntn_find_uninterpretation(need_delim, def, find, scopes)
      }
    More(LonelyNotationItem(ntn), tail=scopes) =>
      ntn_find_uninterpretation(need_delim.prepend(ntn), def, find, scopes)
  }
}

///|
/// [uninterp_prim_token ~print_float c local_scopes]: the primitive token
/// associated to a term; raises [NoMatch] if no such token.
pub fn uninterp_prim_token(
  print_float~ : Bool,
  c : @pretyping.GlobConstr,
  local_scopes : Subscopes,
) -> (PrimToken, String?) raise {
  guard ntn_glob_prim_constr_key(c) is Some(r) else { raise NoMatch }
  let l = match ntn_prim_token_uninterp_infos.val.get(r) {
    Some(l) => l
    None => raise NoMatch
  }
  let l = l.filter_map(x => {
    let (sc, (info, _)) = x
    match do_uninterp(print_float~, info, c) {
      None => None
      Some(n) => Some((sc, n))
    }
  })
  let l = l.filter_map(x => {
    let (sc, n) = x
    match availability_of_prim_token(n, sc, local_scopes) {
      Some(k) => Some((sc, n, k))
      None => None
    }
  })
  let find = (need_delim : @list.List[Notation], sc : String) => {
    guard l.find(x => x.0 == sc) is Some((_, n, k)) else { return None }
    if k is Some(_) {
      return Some((n, k))
    }
    let hidden = need_delim.any(n1 => notation_eq(
      n1,
      ntn_notation_of_prim_token(n),
    ))
    if !hidden {
      return Some((n, k))
    }
    match ntn_scope_map.val.get(sc) {
      Some({ delimiters: Some(k), .. }) => Some((n, Some(k)))
      _ => None
    }
  }
  let scopes = ntn_make_current_scopes(local_scopes)
  match ntn_find_uninterpretation(@list.List([]), l, find, scopes) {
    Some(r) => r
    None =>
      match l {
        More((_, n, k), tail=_) => (n, k)
        Empty => raise NoMatch
      }
  }
}

///|
/// [uninterp_prim_token_cases_pattern ~print_float c local_scopes]
pub fn uninterp_prim_token_cases_pattern(
  print_float~ : Bool,
  c : @pretyping.CasesPattern,
  local_scopes : Subscopes,
) -> (@kernel.Name, PrimToken, String?) raise {
  let (na, c) = @pretyping.glob_constr_of_closed_cases_pattern(
    @library.Global::env(),
    c,
  ) catch {
    @library.NotFound => raise NoMatch
  }
  let (sc, n) = uninterp_prim_token(print_float~, c, local_scopes)
  (na, sc, n)
}

// Miscellaneous

///|
fn ntn_is_nvar_or_nhole(c : NotationConstr) -> Bool {
  c is (NVar(_) | NHole(_))
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(notation_cat)
  @clib.keep_alive(ntn_warn_scope_start_)
  @clib.keep_alive(ntn_warn_scope_delimiter_start_)
  @clib.keep_alive(ntn_warn_hiding_key)
  @clib.keep_alive(ntn_notation_level_map)
  @clib.keep_alive(ntn_in_prim_token_interp)
  @clib.keep_alive(ntn_w_nota_overridden)
  @clib.keep_alive(ntn_warn_notation)
}
