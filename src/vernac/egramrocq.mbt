// Port of vernac/egramrocq.ml (+ egramrocq.mli): mapping of grammar
// productions to camlp5 actions, the part specific to Rocq-level Notation
// (adding notation rules to the term and pattern grammars, custom entries).
//
// Deviations:
// * GADTs. OCaml types the pieces of a notation rule with GADTs whose type
//   parameters are the type of the entry extended (['s], [constr_expr] or
//   [cases_pattern_expr]) and the type of the value of each symbol. They
//   are represented as follows:
//   - [_ target] ([ForConstr] / [ForPattern]) is the record
//     [EgrTarget[R]], a witness carrying its tag ([EgrTargetKind]) and the
//     operations whose type depends on [R]: selecting the entry of the
//     target among a constr entry and a pattern entry ([target_entry],
//     [interp_constr_entry_key]), turning a value of type [R] into a
//     notation argument ([push_item] on [TTConstr] / [TTConstrList]) and
//     [make_act]. The two witnesses are [egr_for_constr] and
//     [egr_for_pattern]; [target_to_bool] is [kind is ForPattern].
//   - [('s, 'r) entry] is [EgrEntry[S]] (the [TTConstr] / [TTConstrList]
//     constructors carry the [EgrTarget[S]] of the rule, as in OCaml), and
//     [_ any_entry] is not needed.
//   - The value type ['r] of a symbol is erased into the sum
//     [EgrValue[S]], with one constructor per value type of [EgrEntry]
//     ([VList] for the lists of [TTClosedBinderListOther], which can nest).
//     [('s, 'a) mayrec_symbol] is therefore a [@parsing.Symbol[S,
//     EgrValue[S]]] (built with [Procq::symbol_map] from the symbol OCaml
//     builds), and [push_item] projects the value according to the entry
//     (a mismatch, impossible by construction, aborts).
//   - [ty_symbol] / [ty_rule] are [EgrTySymbol[S]] / [EgrTyRule[S]];
//     [TyTerm] keeps the token pattern as a [TPattern] (the typed [Tok.p]
//     is rebuilt from it by [egr_symbol_token], with the same gramlib
//     symbol). [any_ty_rule] and [mayrec_rule] are not needed.
//   - [ty_eval] and [ty_erase] are merged into [egr_ty_erase]: the action of
//     the rule has the fixed type [EgrAct[S]] = (final function, current
//     environment), and the rule is built with [Procq::rule_next_with] and
//     [Procq::rule_contramap] (src/parsing/procq_dynrule.mbt): [TyStop]
//     applies the final function to the location and environment, [TyNext]
//     pushes the value of its symbol with [push_item], and [TyMark]
//     rearranges the environment, at the same points of the parse as the
//     curried closures of [ty_eval]. The production is
//     [Production.make (ty_erase r) (make_act, [])].
// * [exception NotationLevelMismatch] (not exported) is the private
//   suberror [EgrNotationLevelMismatch], printed by a registered handler.
//   The private [Exit] of [find_position_gen] is the [None] result of
//   [egr_add_level].
// * [find_custom_entry] raises the anomaly as an [@lib.Anomaly] error.
//   [assert false], [Option.get None], [List.chop] / [List.hd] failures,
//   [int_of_string] failures and the "TyMark: List expected" anomaly (raised
//   while the action is built, from a non-raising function) abort.
// * [ConstrEntryMap] and [CustomName.Map] are immutable sorted maps (the
//   derived order of [NotationEntryGen] compares custom entry names with
//   the HMap key order of [KerName], not [notation_entry_compare]; the
//   order of the maps is not observable).
// * The printer of the warning [disj-pattern-notation] cannot raise: if the
//   custom entry of the notation is unknown to the name table
//   ([Not_found] in OCaml), it is printed with its kernel name.
// * [gext_eq = (==)] is [physical_equal].

// ---------------------------------------------------------------------------
// Levels

///|
/// [constr_level]
fn egr_constr_level(n : Int32) -> String {
  n.to_string()
}

///|
/// [one_level_info]: the level, its associativity, and whether it was
/// existing and empty.
type EgrOneLevelInfo = (Int32, @gramlib.GAssoc, Bool)

///|
/// [entry_level_info]
type EgrEntryLevelInfo = @list.List[EgrOneLevelInfo]

///|
/// [default_constr_levels]
let egr_default_constr_levels : EgrEntryLevelInfo = @list.List([
  (200, RightA, true),
  (100, RightA, false),
  (99, RightA, true),
  (90, RightA, true),
  (10, LeftA, false),
  (9, RightA, false),
  (8, RightA, true),
  (1, LeftA, false),
  (0, RightA, false),
])

///|
/// [default_pattern_levels]
let egr_default_pattern_levels : EgrEntryLevelInfo = @list.List([
  (200, RightA, true),
  (100, RightA, false),
  (99, RightA, true),
  (90, RightA, true),
  (10, LeftA, false),
  (1, LeftA, false),
  (0, RightA, false),
])

///|
/// [ConstrEntryMap.t] of (constr levels, pattern levels).
type EgrConstrEntryMap = @sorted_map.SortedMap[
  @interp.NotationEntry,
  (EgrEntryLevelInfo, EgrEntryLevelInfo),
]

///|
/// [default_levels]
let egr_default_levels : EgrConstrEntryMap = @sorted_map.SortedMap::singleton(
  InConstrEntry,
  (egr_default_constr_levels, egr_default_pattern_levels),
)

///|
/// [find_levels levels entry]
fn egr_find_levels(
  levels : EgrConstrEntryMap,
  entry : @interp.NotationEntry,
) -> (EgrConstrEntryMap, (EgrEntryLevelInfo, EgrEntryLevelInfo)) {
  match levels.get(entry) {
    Some(info) => (levels, info)
    None => {
      let info = (@list.List([]), @list.List([]))
      (levels.insert(entry, info), info)
    }
  }
}

///|
/// [save_levels levels custom lev]
fn egr_save_levels(
  levels : EgrConstrEntryMap,
  custom : @interp.NotationEntry,
  lev : (EgrEntryLevelInfo, EgrEntryLevelInfo),
) -> EgrConstrEntryMap {
  levels.insert(custom, lev)
}

///|
/// [admissible_assoc]: at a same level, LeftA takes precedence over RightA
/// and NoneA.
fn egr_admissible_assoc(a : @gramlib.GAssoc, b : @gramlib.GAssoc?) -> Bool {
  match (a, b) {
    (LeftA, Some(RightA | NonA)) => false
    (RightA, Some(LeftA)) => false
    (BothA, _) | (_, Some(BothA)) => abort("Egramrocq.admissible_assoc")
    _ => true
  }
}

///|
/// [create_assoc]
fn egr_create_assoc(a : @gramlib.GAssoc?) -> @gramlib.GAssoc {
  match a {
    None => RightA
    Some(a) => a
  }
}

///|
/// [exception NotationLevelMismatch of entry_level * g_assoc * g_assoc]
priv suberror EgrNotationLevelMismatch {
  EgrNotationLevelMismatch(Int32, @gramlib.GAssoc, @gramlib.GAssoc)
}

///|
fn init {
  @lib.CErrors::register_handler(e => {
    match e {
      EgrNotationLevelMismatch(p, current, expected) =>
        Some(
          @lib.str("Level ") +
          @lib.int(p) +
          @lib.str(" is already declared to have ") +
          @lib.str(current.pr()) +
          @lib.str(" while it is now expected to have ") +
          @lib.str(expected.pr()) +
          @lib.str("."),
        )
      _ => None
    }
  })
}

///|
/// [error_level_assoc p current expected]
fn[T] egr_error_level_assoc(
  p : Int32,
  current : @gramlib.GAssoc,
  expected : @gramlib.GAssoc,
) -> T raise EgrNotationLevelMismatch {
  raise EgrNotationLevelMismatch(p, current, expected)
}

///|
/// [position]
priv enum EgrPosition {
  NewFirst
  NewAfter(Int32)
  ReuseFirst
  ReuseLevel(Int32)
}

///|
/// The position of a level, with its associativity and name (if new).
type EgrPosInfo = (EgrPosition, @gramlib.GAssoc?, String?)

///|
/// [create_pos]
fn egr_create_pos(lev : Int32?) -> EgrPosition {
  match lev {
    None => NewFirst
    Some(lev) => NewAfter(lev)
  }
}

///|
/// [add_level previous l] of [find_position_gen]; [None] is the [Exit]
/// exception (nothing has changed).
fn egr_add_level(
  n : Int32,
  ensure : Bool,
  assoc : @gramlib.GAssoc?,
  previous : Int32?,
  l : EgrEntryLevelInfo,
) -> (EgrEntryLevelInfo, EgrPosInfo)? raise EgrNotationLevelMismatch {
  match l {
    More((p, _, _) as pa, tail=l) if p > n =>
      match egr_add_level(n, ensure, assoc, Some(p), l) {
        None => None
        Some((updated, res)) => Some((updated.prepend(pa), res))
      }
    More((p, a, empty), tail=l) if p == n =>
      if empty {
        // XXX we ignore preexisting associativity for empty levels, is that
        // what we want?
        let a2 = egr_create_assoc(assoc)
        let updated = l.prepend((p, a2, false))
        Some((updated, (ReuseLevel(n), None, None)))
      } else if egr_admissible_assoc(a, assoc) {
        None
      } else {
        let expected = match assoc {
          Some(e) => e
          None => abort("Egramrocq.find_position_gen: Option.get")
        }
        egr_error_level_assoc(p, a, expected)
      }
    l => {
      let assoc = egr_create_assoc(assoc)
      let updated = l.prepend((n, assoc, ensure))
      Some(
        (
          updated,
          (egr_create_pos(previous), Some(assoc), Some(egr_constr_level(n))),
        ),
      )
    }
  }
}

///|
/// [find_position_gen current ensure assoc lev]
fn egr_find_position_gen(
  current : EgrEntryLevelInfo,
  ensure : Bool,
  assoc : @gramlib.GAssoc?,
  lev : Int32?,
) -> (EgrEntryLevelInfo, EgrPosInfo) raise EgrNotationLevelMismatch {
  match lev {
    None => (current, (ReuseFirst, None, None))
    Some(n) =>
      match egr_add_level(n, ensure, assoc, None, current) {
        Some(r) => r
        // Nothing has changed: just inherit the existing associativity and
        // name (None)
        None => (current, (ReuseLevel(n), None, None))
      }
  }
}

///|
/// [list_mem_assoc_triple]
fn egr_list_mem_assoc_triple(x : Int32, l : EgrEntryLevelInfo) -> Bool {
  match l {
    Empty => false
    More((a, _, _), tail=l) => a == x || egr_list_mem_assoc_triple(x, l)
  }
}

///|
/// [filter] of [register_empty_levels].
fn egr_register_filter(
  accu : EgrConstrEntryMap,
  forpat : Bool,
  l : @list.List[(@interp.NotationEntry, Int32)],
) -> (@list.List[(@interp.NotationEntry, EgrPosInfo)], EgrConstrEntryMap) raise EgrNotationLevelMismatch {
  match l {
    Empty => (@list.List([]), accu)
    More((where_, n), tail=rem) => {
      let (rem, accu) = egr_register_filter(accu, forpat, rem)
      let (accu, (clev, plev)) = egr_find_levels(accu, where_)
      let levels = if forpat { plev } else { clev }
      if !egr_list_mem_assoc_triple(n, levels) {
        let (nlev, ans) = egr_find_position_gen(levels, true, None, Some(n))
        let nlev = if forpat { (clev, nlev) } else { (nlev, plev) }
        (rem.prepend((where_, ans)), egr_save_levels(accu, where_, nlev))
      } else {
        (rem, accu)
      }
    }
  }
}

///|
/// [register_empty_levels accu forpat levels]
fn egr_register_empty_levels(
  accu : EgrConstrEntryMap,
  forpat : Bool,
  levels : @list.List[(@interp.NotationEntry, Int32)],
) -> (@list.List[(@interp.NotationEntry, EgrPosInfo)], EgrConstrEntryMap) raise EgrNotationLevelMismatch {
  let (l, accu) = egr_register_filter(accu, forpat, levels)
  (l.rev(), accu)
}

///|
/// [find_position accu custom forpat assoc level]
fn egr_find_position(
  accu : EgrConstrEntryMap,
  custom : @interp.NotationEntry,
  forpat : Bool,
  assoc : @gramlib.GAssoc?,
  level : Int32?,
) -> (EgrPosInfo, EgrConstrEntryMap) raise EgrNotationLevelMismatch {
  let (accu, (clev, plev)) = egr_find_levels(accu, custom)
  let levels = if forpat { plev } else { clev }
  let (nlev, ans) = egr_find_position_gen(levels, false, assoc, level)
  let nlev = if forpat { (clev, nlev) } else { (nlev, plev) }
  (ans, egr_save_levels(accu, custom, nlev))
}

// ---------------------------------------------------------------------------
// Binding constr entry keys to entries

///|
/// [camlp5_assoc]: camlp5 levels do not treat NonA: use RightA with a NEXT
/// on the left.
fn egr_camlp5_assoc(a : @gramlib.GAssoc?) -> @gramlib.GAssoc {
  match a {
    Some(NonA) | Some(RightA) => RightA
    None | Some(LeftA) => LeftA
    Some(BothA) => abort("Egramrocq.camlp5_assoc")
  }
}

///|
/// [assoc_eq]
fn egr_assoc_eq(al : @gramlib.GAssoc, ar : @gramlib.GAssoc) -> Bool {
  match (al, ar) {
    (NonA, NonA) | (RightA, RightA) | (LeftA, LeftA) => true
    (BothA, _) | (_, BothA) => abort("Egramrocq.assoc_eq")
    (_, _) => false
  }
}

///|
/// [prod_info]
type EgrProdInfo = (@parsing.ProductionLevel, @parsing.ProductionPosition)

///|
/// [adjust_level custom assoc from prod] where [assoc] and [from] are the
/// associativity and level where to add the rule; the meaning of the result
/// is: DefaultLevel = entry name, NextLevel = NEXT, NumLevel n = constr LEVEL
/// n.
fn egr_adjust_level(
  custom : @interp.NotationEntry,
  assoc : @gramlib.GAssoc?,
  from : @interp.NotationEntryLevel,
  p : EgrProdInfo,
) -> @parsing.ProductionLevel {
  let custom2 = from.notation_entry
  let fromlev = from.notation_level
  match p {
    // If a level in a different grammar, no other choice than denoting it
    // by absolute level
    (NumLevel(n), _) if !@interp.notation_entry_eq(custom, custom2) =>
      NumLevel(n)
    // If a default level in a different grammar, the entry name is ok
    (DefaultLevel, InternalProd) =>
      if @interp.notation_entry_eq(custom, InConstrEntry) {
        NumLevel(200)
      } else {
        DefaultLevel
      }
    (DefaultLevel, BorderProd(_, _)) if !@interp.notation_entry_eq(
        custom, custom2,
      ) =>
      if @interp.notation_entry_eq(custom, InConstrEntry) {
        NumLevel(200)
      } else {
        DefaultLevel
      }
    // Associativity is None means force the level
    (NumLevel(n), BorderProd(_, None)) => NumLevel(n)
    (DefaultLevel, BorderProd(_, None)) => abort("Egramrocq.adjust_level")
    // Compute production name on the right side
    // If NonA or LeftA on the right-hand side, set to NEXT
    (NumLevel(_) | DefaultLevel, BorderProd(Right, Some(NonA | LeftA))) =>
      NextLevel
    // If RightA on the right-hand side, set to the explicit (current) level
    (NumLevel(n), BorderProd(Right, Some(RightA))) => NumLevel(n)
    (DefaultLevel, BorderProd(Right, Some(RightA))) => NumLevel(fromlev)
    // Compute production name on the left side
    // If NonA on the left-hand side, adopt the current assoc ??
    (NumLevel(_) | DefaultLevel, BorderProd(Left, Some(NonA))) => DefaultLevel
    // If the expected assoc is the current one, set to SELF
    (NumLevel(_) | DefaultLevel, BorderProd(Left, Some(a))) if egr_assoc_eq(
        a,
        egr_camlp5_assoc(assoc),
      ) => DefaultLevel
    // Otherwise, force the level, n or n-1, according to expected assoc
    (NumLevel(n), BorderProd(Left, Some(LeftA))) => NumLevel(n)
    (NumLevel(_) | DefaultLevel, BorderProd(Left, Some(_))) => NextLevel
    // None means NEXT
    (NextLevel, _) => {
      if !@interp.notation_entry_eq(custom, custom2) {
        abort("Egramrocq.adjust_level: assertion failed")
      }
      NextLevel
    }
    // Compute production name elsewhere
    (NumLevel(n), InternalProd) =>
      if fromlev == n + 1 {
        NextLevel
      } else {
        NumLevel(n)
      }
    (_, BorderProd(_, Some(BothA))) => abort("Egramrocq.adjust_level")
  }
}

///|
/// The tag of [_ target].
priv enum EgrTargetKind {
  ForConstr
  ForPattern
}

///|
/// A notation argument ([notation_arg_type]) of the environment.
type EgrArg = @interp.NotationArgType[
  @interp.ConstrExpr,
  @interp.KindedCasesPatternExpr,
  @list.List[@interp.LocalBinderExpr],
]

///|
/// [env]
type EgrEnv = @list.List[EgrArg]

///|
/// [_ target]: [ForConstr : constr_expr target], [ForPattern :
/// cases_pattern_expr target], with the operations depending on the type.
priv struct EgrTarget[R] {
  kind : EgrTargetKind
  /// [match forpat with ForConstr -> c | ForPattern -> p] on entries.
  select : (
    @parsing.Entry[@interp.ConstrExpr],
    @parsing.Entry[@interp.CasesPatternExpr],
  ) -> @parsing.Entry[R]
  /// The argument kind of a value of the target ([NtnTypeArgConstr v] /
  /// [NtnTypeArgPattern (v, Explicit)]), as in [push_item].
  arg : (R) -> @interp.NotationArgKind[
    @interp.ConstrExpr,
    @interp.KindedCasesPatternExpr,
    @list.List[@interp.LocalBinderExpr],
  ]
  /// [make_act forpat notation loc env]
  make_act : (@interp.Notation, @lib.Loc, EgrEnv) -> R
}

///|
/// [ForConstr]
let egr_for_constr : EgrTarget[@interp.ConstrExpr] = {
  kind: ForConstr,
  select: (c, _) => c,
  arg: v => NtnTypeArgConstr(v),
  make_act: (notation, loc, env) => {
    @lib.CAst::make(CNotation(None, notation, env), loc~)
  },
}

///|
/// [ForPattern]
let egr_for_pattern : EgrTarget[@interp.CasesPatternExpr] = {
  kind: ForPattern,
  select: (_, p) => p,
  arg: v => NtnTypeArgPattern((v, @pretyping.Explicit)),
  make_act: (notation, loc, env) => {
    @lib.CAst::make(CPatNotation(None, notation, env, @list.List([])), loc~)
  },
}

///|
/// [target_to_bool]
fn[R] egr_target_to_bool(forpat : EgrTarget[R]) -> Bool {
  forpat.kind is ForPattern
}

///|
/// [('self, 'r) entry]
priv enum EgrEntry[S] {
  TTIdent
  TTName
  TTGlobal
  TTBigint
  TTBinder(Bool)
  TTConstr(@interp.NotationEntry, EgrProdInfo, EgrTarget[S])
  TTConstrList(
    @interp.NotationEntry,
    EgrProdInfo,
    Array[@parsing.TPattern],
    EgrTarget[S],
  )
  TTPattern(Int32)
  TTOpenBinderList
  TTClosedBinderListPure(Array[@parsing.TPattern])
  TTClosedBinderListOther(EgrEntry[S], Array[@parsing.TPattern])
}

///|
/// The values of the symbols of [EgrEntry[S]] (the type ['r] of
/// [('self, 'r) entry]).
priv enum EgrValue[S] {
  /// [TTIdent]
  VIdent(@lib.CAst[String])
  /// [TTName]
  VName(@lib.CAst[@kernel.Name])
  /// [TTGlobal]
  VGlobal(@library.Qualid)
  /// [TTBigint]
  VBigint(String)
  /// [TTBinder]
  VBinder(@interp.KindedCasesPatternExpr)
  /// [TTConstr]
  VConstr(S)
  /// [TTConstrList]
  VConstrList(@list.List[S])
  /// [TTPattern]
  VPattern(@interp.CasesPatternExpr)
  /// [TTOpenBinderList]
  VBinders(@list.List[@interp.LocalBinderExpr])
  /// [TTClosedBinderListPure]
  VBindersList(@list.List[@list.List[@interp.LocalBinderExpr]])
  /// [TTClosedBinderListOther]
  VList(@list.List[EgrValue[S]])
}

///|
/// [GramState] field of the custom constr entries.
let egr_constr_custom_map : @clib.DynTag[
  @sorted_map.SortedMap[@library.CustomName, @parsing.Entry[@interp.ConstrExpr]],
] = @parsing.GramState::field("constr_custom_map")

///|
/// [GramState] field of the custom pattern entries.
let egr_pattern_custom_map : @clib.DynTag[
  @sorted_map.SortedMap[
    @library.CustomName,
    @parsing.Entry[@interp.CasesPatternExpr],
  ],
] = @parsing.GramState::field("pattern_custom_map")

///|
/// [make_custom_interp field prefix]
fn[E] egr_make_custom_interp(
  field : @clib.DynTag[
    @sorted_map.SortedMap[@library.CustomName, @parsing.Entry[E]],
  ],
  prefix : String,
) -> @parsing.EntryExtension[@library.CustomName, E] {
  {
    eext_fun: (kn, e, state) => {
      let map = state.get(field).unwrap_or(@sorted_map.SortedMap::empty())
      let map = map.insert(kn, e)
      state.set(field, map)
    },
    eext_name: kn => prefix + kn.to_string(),
    eext_eq: (a, b) => a == b,
  }
}

///|
/// [constr_custom_entry]
let egr_constr_custom_entry : @parsing.EntryCommand[
  @library.CustomName,
  @interp.ConstrExpr,
] = @parsing.Procq::create_entry_command(
  "constr",
  egr_make_custom_interp(egr_constr_custom_map, "custom:"),
)

///|
/// [pattern_custom_entry]
let egr_pattern_custom_entry : @parsing.EntryCommand[
  @library.CustomName,
  @interp.CasesPatternExpr,
] = @parsing.Procq::create_entry_command(
  "pattern",
  egr_make_custom_interp(egr_pattern_custom_map, "pattern:"),
)

///|
/// [create_custom_entry s]: add the entry to the grammar.
pub fn create_custom_entry(s : @library.CustomName) -> Unit raise {
  @parsing.Procq::extend_entry_command(egr_constr_custom_entry, s)
  @parsing.Procq::extend_entry_command(egr_pattern_custom_entry, s)
}

///|
/// [find_aux field] of [find_custom_entry]; [None] is [Not_found].
fn[E] egr_find_aux(
  state : @parsing.GramState,
  field : @clib.DynTag[
    @sorted_map.SortedMap[@library.CustomName, @parsing.Entry[E]],
  ],
  s : @library.CustomName,
) -> @parsing.Entry[E]? {
  match state.get(field) {
    None => None
    Some(m) => m.get(s)
  }
}

///|
/// [find_custom_entry s]: the constr and pattern entries of a custom entry.
pub fn find_custom_entry(
  s : @library.CustomName,
) -> (
  @parsing.Entry[@interp.ConstrExpr],
  @parsing.Entry[@interp.CasesPatternExpr],
) raise @lib.Anomaly {
  let state = @parsing.Procq::gramstate()
  match
    (
      egr_find_aux(state, egr_constr_custom_map, s),
      egr_find_aux(state, egr_pattern_custom_map, s),
    ) {
    (Some(c), Some(p)) => (c, p)
    _ =>
      @lib.CErrors::anomaly(
        @lib.str("Undeclared custom entry: ") + s.print() + @lib.str("."),
      )
  }
}

///|
/// [interp_constr_entry_key custom forpat]: the name of the entry where to
/// add a new rule.
fn[R] egr_interp_constr_entry_key(
  custom : @interp.NotationEntry,
  forpat : EgrTarget[R],
) -> @parsing.Entry[R] raise @lib.Anomaly {
  match custom {
    InCustomEntry(s) => {
      let (entry_for_constr, entry_for_pattern) = find_custom_entry(s)
      (forpat.select)(entry_for_constr, entry_for_pattern)
    }
    InConstrEntry => (forpat.select)(@parsing.term, @parsing.pattern)
  }
}

///|
/// [target_entry custom forpat]
fn[S] egr_target_entry(
  custom : @interp.NotationEntry,
  forpat : EgrTarget[S],
) -> @parsing.Entry[S] raise @lib.Anomaly {
  match custom {
    InConstrEntry => (forpat.select)(@parsing.term, @parsing.pattern)
    InCustomEntry(s) => {
      let (entry_for_constr, entry_for_patttern) = find_custom_entry(s)
      (forpat.select)(entry_for_constr, entry_for_patttern)
    }
  }
}

///|
/// [is_self custom from e]
fn egr_is_self(
  custom : @interp.NotationEntry,
  from : @interp.NotationEntryLevel,
  e : EgrProdInfo,
) -> Bool {
  @interp.notation_entry_eq(custom, from.notation_entry) &&
  (match e {
    (NumLevel(_), BorderProd(Right, _)) => false
    (NumLevel(n), BorderProd(Left, _)) => from.notation_level == n
    _ => false
  })
}

///|
/// [is_binder_level custom from e]
fn egr_is_binder_level(
  custom : @interp.NotationEntry,
  from : @interp.NotationEntryLevel,
  e : EgrProdInfo,
) -> Bool {
  match e {
    (NumLevel(200), BorderProd(Right, _) | InternalProd) =>
      custom is InConstrEntry &&
      from.notation_entry is InConstrEntry &&
      from.notation_level == 200
    _ => false
  }
}

///|
/// [symbol_of_target custom p assoc from forpat]
fn[S] egr_symbol_of_target(
  custom : @interp.NotationEntry,
  p : EgrProdInfo,
  assoc : @gramlib.GAssoc?,
  from : @interp.NotationEntryLevel,
  forpat : EgrTarget[S],
) -> @parsing.Symbol[S, S] raise @lib.Anomaly {
  if egr_is_binder_level(custom, from, p) {
    // Prevent self
    @parsing.Procq::symbol_nterml(egr_target_entry(custom, forpat), "200")
  } else if egr_is_self(custom, from, p) {
    @parsing.Procq::symbol_self()
  } else {
    let g = egr_target_entry(custom, forpat)
    let lev = egr_adjust_level(custom, assoc, from, p)
    match lev {
      DefaultLevel => @parsing.Procq::symbol_nterm(g)
      NextLevel => @parsing.Procq::symbol_next()
      NumLevel(lev) => @parsing.Procq::symbol_nterml(g, lev.to_string())
    }
  }
}

///|
/// [symbol_of_entry assoc from typ]
fn[S] egr_symbol_of_entry(
  assoc : @gramlib.GAssoc?,
  from : @interp.NotationEntryLevel,
  typ : EgrEntry[S],
) -> @parsing.Symbol[S, EgrValue[S]] raise @lib.Anomaly {
  match typ {
    TTConstr(s, p, forpat) =>
      @parsing.Procq::symbol_map(
        egr_symbol_of_target(s, p, assoc, from, forpat),
        x => VConstr(x),
      )
    TTConstrList(s, typ2, tkl, forpat) => {
      let s = egr_symbol_of_target(s, typ2, assoc, from, forpat)
      if tkl.is_empty() {
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_list1(s), x => {
          VConstrList(x)
        })
      } else {
        @parsing.Procq::symbol_map(
          @parsing.Procq::symbol_list1sep(s, @parsing.Procq::symbol_tokens(tkl)),
          x => VConstrList(x),
        )
      }
    }
    TTPattern(p) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_nterml(@parsing.pattern, p.to_string()),
        x => VPattern(x),
      )
    TTOpenBinderList =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_nterm(@parsing.open_binders),
        x => VBinders(x),
      )
    TTClosedBinderListPure(tkl) =>
      if tkl.is_empty() {
        @parsing.Procq::symbol_map(
          @parsing.Procq::symbol_list1(
            @parsing.Procq::symbol_nterm(@parsing.binder),
          ),
          x => VBindersList(x),
        )
      } else {
        @parsing.Procq::symbol_map(
          @parsing.Procq::symbol_list1sep(
            @parsing.Procq::symbol_nterm(@parsing.binder),
            @parsing.Procq::symbol_tokens(tkl),
          ),
          x => VBindersList(x),
        )
      }
    TTClosedBinderListOther(typ, tkl) => {
      let s = egr_symbol_of_entry(assoc, from, typ)
      if tkl.is_empty() {
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_list1(s), x => {
          VList(x)
        })
      } else {
        @parsing.Procq::symbol_map(
          @parsing.Procq::symbol_list1sep(s, @parsing.Procq::symbol_tokens(tkl)),
          x => VList(x),
        )
      }
    }
    TTIdent =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_nterm(@parsing.identref),
        x => VIdent(x),
      )
    TTName =>
      @parsing.Procq::symbol_map(@parsing.Procq::symbol_nterm(@parsing.name), x => {
        VName(x)
      })
    TTBinder(true) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_nterm(@parsing.one_open_binder),
        x => VBinder(x),
      )
    TTBinder(false) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_nterm(@parsing.one_closed_binder),
        x => VBinder(x),
      )
    TTBigint =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_nterm(@parsing.bignat),
        x => VBigint(x),
      )
    TTGlobal =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_nterm(@parsing.global),
        x => VGlobal(x),
      )
  }
}

///|
/// [interp_entry forpat e]
fn[S] egr_interp_entry(
  forpat : EgrTarget[S],
  e : @parsing.ConstrProdEntryKey,
) -> EgrEntry[S] {
  match e {
    ETProdIdent => TTIdent
    ETProdName => TTName
    ETProdGlobal => TTGlobal
    ETProdBigint => TTBigint
    ETProdOneBinder(o) => TTBinder(o)
    ETProdConstr(s, p) => TTConstr(s, p, forpat)
    ETProdPattern(p) => TTPattern(p)
    ETProdConstrList(s, p, tkl) => TTConstrList(s, p, tkl, forpat)
    ETProdBinderList(ETBinderOpen) => TTOpenBinderList
    ETProdBinderList(ETBinderClosed(None, tkl)) => TTClosedBinderListPure(tkl)
    ETProdBinderList(ETBinderClosed(Some(e), tkl)) =>
      TTClosedBinderListOther(egr_interp_entry(forpat, e), tkl)
  }
}

///|
/// [cases_pattern_expr_of_id]
fn egr_cases_pattern_expr_of_id(
  id : @lib.CAst[String],
) -> @interp.CasesPatternExpr {
  let loc = id.loc
  @lib.CAst::make(CPatAtom(Some(@library.qualid_of_ident(loc?, id.v))), loc?)
}

///|
/// [cases_pattern_expr_of_name]
fn egr_cases_pattern_expr_of_name(
  na : @lib.CAst[@kernel.Name],
) -> @interp.CasesPatternExpr {
  let loc = na.loc
  @lib.CAst::make(
    match na.v {
      Anonymous => CPatAtom(None)
      Name(id) => CPatAtom(Some(@library.qualid_of_ident(loc?, id)))
    },
    loc?,
  )
}

///|
/// [push a subst]
fn egr_push(
  a : @interp.NotationArgKind[
    @interp.ConstrExpr,
    @interp.KindedCasesPatternExpr,
    @list.List[@interp.LocalBinderExpr],
  ],
  subst : EgrEnv,
) -> EgrEnv {
  subst.prepend(NtnTypeArg(a))
}

///|
/// A value that does not have the type of its entry (impossible by
/// construction of the rules).
fn[T] egr_ill_typed() -> T {
  abort("Egramrocq.push_item: ill-typed value")
}

///|
/// [push_item forpat e subst v]
fn[S] egr_push_item(
  forpat : EgrTarget[S],
  e : EgrEntry[S],
  subst : EgrEnv,
  v : EgrValue[S],
) -> EgrEnv raise @lib.UserError {
  match e {
    TTConstr(_, _, _) => {
      guard v is VConstr(v) else { egr_ill_typed() }
      egr_push((forpat.arg)(v), subst)
    }
    TTIdent => {
      guard v is VIdent(v) else { egr_ill_typed() }
      egr_push(
        NtnTypeArgPattern(
          (egr_cases_pattern_expr_of_id(v), @pretyping.Explicit),
        ),
        subst,
      )
    }
    TTName => {
      guard v is VName(v) else { egr_ill_typed() }
      egr_push(
        NtnTypeArgPattern(
          (egr_cases_pattern_expr_of_name(v), @pretyping.Explicit),
        ),
        subst,
      )
    }
    TTPattern(_) => {
      guard v is VPattern(v) else { egr_ill_typed() }
      egr_push(NtnTypeArgPattern((v, @pretyping.Explicit)), subst)
    }
    TTBinder(_) => {
      guard v is VBinder(v) else { egr_ill_typed() }
      egr_push(NtnTypeArgPattern(v), subst)
    }
    TTOpenBinderList => {
      guard v is VBinders(v) else { egr_ill_typed() }
      egr_push(NtnTypeArgBinders(v), subst)
    }
    TTClosedBinderListPure(_) => {
      guard v is VBindersList(v) else { egr_ill_typed() }
      egr_push(NtnTypeArgBinders(v.flatten()), subst)
    }
    TTClosedBinderListOther(TTIdent, _) => {
      guard v is VList(v) else { egr_ill_typed() }
      egr_push(
        NtnTypeArgBinders(
          v.map(a => {
            guard a is VIdent(a) else { egr_ill_typed() }
            CLocalPattern(egr_cases_pattern_expr_of_id(a))
          }),
        ),
        subst,
      )
    }
    TTClosedBinderListOther(TTName, _) => {
      guard v is VList(v) else { egr_ill_typed() }
      egr_push(
        NtnTypeArgBinders(
          v.map(a => {
            guard a is VName(a) else { egr_ill_typed() }
            CLocalPattern(egr_cases_pattern_expr_of_name(a))
          }),
        ),
        subst,
      )
    }
    TTClosedBinderListOther(TTPattern(_), _) => {
      guard v is VList(v) else { egr_ill_typed() }
      egr_push(
        NtnTypeArgBinders(
          v.map(a => {
            guard a is VPattern(a) else { egr_ill_typed() }
            CLocalPattern(a)
          }),
        ),
        subst,
      )
    }
    TTClosedBinderListOther(_, _) =>
      @lib.CErrors::user_err(@lib.str("Invalid binder list entry."))
    TTBigint => {
      guard v is VBigint(v) else { egr_ill_typed() }
      match forpat.kind {
        ForConstr =>
          egr_push(
            NtnTypeArgConstr(
              @lib.CAst::make(CPrim(Number(@interp.signed_of_int_string(v)))),
            ),
            subst,
          )
        ForPattern =>
          egr_push(
            NtnTypeArgPattern(
              (
                @lib.CAst::make(
                  CPatPrim(Number(@interp.signed_of_int_string(v))),
                ),
                @pretyping.Explicit,
              ),
            ),
            subst,
          )
      }
    }
    TTGlobal => {
      guard v is VGlobal(v) else { egr_ill_typed() }
      match forpat.kind {
        ForConstr =>
          egr_push(NtnTypeArgConstr(@lib.CAst::make(CRef(v, None))), subst)
        ForPattern =>
          egr_push(
            NtnTypeArgPattern(
              (@lib.CAst::make(CPatAtom(Some(v))), @pretyping.Explicit),
            ),
            subst,
          )
      }
    }
    TTConstrList(_, _, _, _) => {
      guard v is VConstrList(v) else { egr_ill_typed() }
      subst.prepend(NtnTypeArgList(v.map(x => NtnTypeArg((forpat.arg)(x)))))
    }
  }
}

///|
/// [('s, 'a) ty_symbol]
priv enum EgrTySymbol[S] {
  TyTerm(@parsing.TPattern)
  TyNonTerm(EgrTarget[S], EgrEntry[S], @parsing.Symbol[S, EgrValue[S]])
}

///|
/// [('self, 'a, 'r) ty_rule]
priv enum EgrTyRule[S] {
  TyStop
  TyNext(EgrTyRule[S], EgrTySymbol[S])
  TyMark(Int32, Bool, Int32, EgrTyRule[S])
}

///|
/// The action of a rule of [EgrTyRule[S]]: the final function ([r gen_eval]
/// = [Loc.t -> env -> r]) and the environment built so far.
type EgrAct[S] = ((@lib.Loc, EgrEnv) -> S raise, EgrEnv)

///|
/// [List.chop n l] (aborts on [Failure "List.chop"]).
fn[A] egr_list_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) {
  if n < 0 {
    abort("Egramrocq: List.chop")
  }
  let heads = []
  let mut rest = l
  for _ in 0..<n {
    match rest {
      More(x, tail~) => {
        heads.push(x)
        rest = tail
      }
      Empty => abort("Egramrocq: List.chop")
    }
  }
  (@list.List(heads), rest)
}

///|
/// The rearrangement of the environment by [TyMark (n, b, p, _)] in
/// [ty_eval].
fn egr_ty_mark(n : Int32, b : Bool, p : Int32, env : EgrEnv) -> EgrEnv {
  let (heads, env) = egr_list_chop(n, env)
  if b {
    // We rearrange constrs = c1..cn rem and constrlists = [d1..dr e1..ep]
    // rem' into constrs = e1..ep rem and constrlists [c1..cn d1..dr] rem'
    let (hd, tl) = match env {
      More(hd, tail~) => (hd, tail)
      Empty => abort("Egramrocq: List.hd")
    }
    let constrlist = match hd {
      NtnTypeArgList(l) => l
      _ => abort("Egramrocq: TyMark: List expected")
    }
    let constrlist = heads.concat(constrlist)
    let (constrlist, tail) = egr_list_chop(constrlist.length() - p, constrlist)
    tail.concat(tl).prepend(NtnTypeArgList(constrlist))
  } else {
    // We rearrange constrs = c1..cn e1..ep rem into constrs = e1..ep rem and
    // add a constr list [c1..cn]
    let (constrlist, tail) = egr_list_chop(n - p, heads)
    tail.concat(env).prepend(NtnTypeArgList(constrlist))
  }
}

///|
/// [Symbol.token tok] for the token pattern of [TyTerm tok] (its value is
/// ignored by [ty_eval]).
fn[S] egr_symbol_token(tok : @parsing.TPattern) -> @parsing.Symbol[S, Unit] {
  let ignore_value = fn(_x) { () }
  match tok.pat {
    PKEYWORD(s) => @parsing.Procq::symbol_token(@parsing.Tok::pkeyword(s))
    PIDENT(Any) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_token(@parsing.Tok::pident_any()),
        ignore_value,
      )
    PIDENT(Exact(s)) =>
      @parsing.Procq::symbol_token(@parsing.Tok::pident_exact(s))
    PFIELD(s) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_token(@parsing.Tok::pfield(s)),
        ignore_value,
      )
    PNUMBER(n) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_token(@parsing.Tok::pnumber(n)),
        fn(_x) { () },
      )
    PSTRING(s) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_token(@parsing.Tok::pstring(s)),
        ignore_value,
      )
    PLEFTQMARK => @parsing.Procq::symbol_token(@parsing.Tok::pleftqmark())
    PBULLET(s) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_token(@parsing.Tok::pbullet(s)),
        ignore_value,
      )
    PQUOTATION(lbl) =>
      @parsing.Procq::symbol_map(
        @parsing.Procq::symbol_token(@parsing.Tok::pquotation(lbl)),
        ignore_value,
      )
    PEOI => @parsing.Procq::symbol_token(@parsing.Tok::peoi())
  }
}

///|
/// [ty_erase r] together with [ty_eval r]: the rule of [r], whose action
/// (of type [EgrAct[S]]) is evaluated as [ty_eval r f env] for the action
/// [(f, env)].
fn[S] egr_ty_erase(r : EgrTyRule[S]) -> @parsing.Rule[S, EgrAct[S], S] {
  match r {
    TyStop =>
      @parsing.Procq::rule_contramap(@parsing.Procq::rule_stop(), act => {
        let (f, env) = act
        loc => f(loc, env)
      })
    TyMark(n, b, p, rem) =>
      @parsing.Procq::rule_contramap(egr_ty_erase(rem), act => {
        let (f, env) = act
        (f, egr_ty_mark(n, b, p, env))
      })
    TyNext(rem, TyTerm(tok)) =>
      @parsing.Procq::rule_next_with(egr_ty_erase(rem), egr_symbol_token(tok), (
        act,
        _,
      ) => act)
    TyNext(rem, TyNonTerm(forpat, e, s)) =>
      @parsing.Procq::rule_next_with(egr_ty_erase(rem), s, (act, v) => {
        let (f, env) = act
        (f, egr_push_item(forpat, e, env, v))
      })
  }
}

///|
/// [make_ty_rule] of [make_ty_rule assoc from forpat prods], on the reversed
/// productions.
fn[S] egr_make_ty_rule_rev(
  assoc : @gramlib.GAssoc?,
  from : @interp.NotationEntryLevel,
  forpat : EgrTarget[S],
  l : @list.List[@parsing.GrammarConstrProdItem],
) -> EgrTyRule[S] raise @lib.Anomaly {
  match l {
    Empty => TyStop
    More(GramConstrTerminal(tk), tail=rem) => {
      let r = egr_make_ty_rule_rev(assoc, from, forpat, rem)
      TyNext(r, TyTerm(tk))
    }
    More(GramConstrNonTerminal(e), tail=rem) => {
      let r = egr_make_ty_rule_rev(assoc, from, forpat, rem)
      let e = egr_interp_entry(forpat, e)
      let s = egr_symbol_of_entry(assoc, from, e)
      TyNext(r, TyNonTerm(forpat, e, s))
    }
    More(GramConstrListMark(n, b, p), tail=rem) => {
      let r = egr_make_ty_rule_rev(assoc, from, forpat, rem)
      TyMark(n, b, p, r)
    }
  }
}

///|
/// [make_ty_rule assoc from forpat prods]
fn[S] egr_make_ty_rule(
  assoc : @gramlib.GAssoc?,
  from : @interp.NotationEntryLevel,
  forpat : EgrTarget[S],
  prods : @list.List[@parsing.GrammarConstrProdItem],
) -> EgrTyRule[S] raise @lib.Anomaly {
  egr_make_ty_rule_rev(assoc, from, forpat, prods.rev())
}

///|
/// [prepare_empty_levels forpat (where, (pos, p4assoc, name))]
fn[S] egr_prepare_empty_levels(
  forpat : EgrTarget[S],
  level : (@interp.NotationEntry, EgrPosInfo),
) -> @parsing.ExtendRule raise @lib.Anomaly {
  let (where_, (pos, p4assoc, name)) = level
  let empty : @parsing.ExtendStatement[S] = match pos {
    ReuseFirst => Reuse(None, [])
    ReuseLevel(n) => Reuse(Some(egr_constr_level(n)), [])
    NewFirst => Fresh(First, [(name, p4assoc, [])])
    NewAfter(n) => Fresh(After(egr_constr_level(n)), [(name, p4assoc, [])])
  }
  @parsing.Procq::extend_rule(egr_target_entry(where_, forpat), empty)
}

///|
/// [different_levels (custom, opt_level) (custom', string_level)]
fn egr_different_levels(
  l1 : (@interp.NotationEntry, Int32?),
  l2 : (@interp.NotationEntry, Int32),
) -> Bool {
  let (custom, opt_level) = l1
  let (custom2, string_level) = l2
  match opt_level {
    None => true
    Some(level) =>
      !(@interp.notation_entry_eq(custom, custom2) && level == string_level)
  }
}

///|
/// [push where p rem] of [pure_sublevels'].
fn[S] egr_push_sublevel(
  assoc : @gramlib.GAssoc?,
  from : @interp.NotationEntryLevel,
  forpat : EgrTarget[S],
  level : Int32?,
  where_ : @interp.NotationEntry,
  p : EgrProdInfo,
  rem : @list.List[(@interp.NotationEntry, Int32)],
) -> @list.List[(@interp.NotationEntry, Int32)] raise @lib.Anomaly {
  let sym = egr_symbol_of_target(where_, p, assoc, from, forpat)
  match @parsing.Procq::level_of_nonterm(sym) {
    None => rem
    Some(i) => {
      let i = @string.parse_int(i) catch {
        _ => abort("Egramrocq: int_of_string")
      }
      if egr_different_levels((from.notation_entry, level), (where_, i)) {
        rem.prepend((where_, i))
      } else {
        rem
      }
    }
  }
}

///|
/// [pure_sublevels' assoc from forpat level prods]
fn[S] egr_pure_sublevels(
  assoc : @gramlib.GAssoc?,
  from : @interp.NotationEntryLevel,
  forpat : EgrTarget[S],
  level : Int32?,
  l : @list.List[@parsing.GrammarConstrProdItem],
) -> @list.List[(@interp.NotationEntry, Int32)] raise @lib.Anomaly {
  match l {
    Empty => @list.List([])
    More(GramConstrNonTerminal(e), tail=rem) => {
      let rem = egr_pure_sublevels(assoc, from, forpat, level, rem)
      match e {
        ETProdPattern(i) =>
          egr_push_sublevel(
            assoc,
            from,
            forpat,
            level,
            InConstrEntry,
            (NumLevel(i), InternalProd),
            rem,
          )
        ETProdConstr(s, p) =>
          egr_push_sublevel(assoc, from, forpat, level, s, p, rem)
        _ => rem
      }
    }
    More(GramConstrTerminal(_) | GramConstrListMark(_, _, _), tail=rem) =>
      egr_pure_sublevels(assoc, from, forpat, level, rem)
  }
}

///|
/// [extend_constr state forpat ng]: the rules adding the notation [ng] to
/// the target [forpat], and the new levels.
fn[S] egr_extend_constr(
  state : EgrConstrEntryMap,
  forpat : EgrTarget[S],
  ng : @parsing.OneNotationGrammar,
) -> (@list.List[@parsing.ExtendRule], EgrConstrEntryMap) raise {
  let (fromlev, _) = ng.notgram_level
  let custom = fromlev.notation_entry
  let assoc = ng.notgram_assoc
  let entry = egr_interp_constr_entry_key(fromlev.notation_entry, forpat)
  let level = fromlev.notation_level
  let hack = match forpat.kind {
    ForConstr => ng.notgram_needs_hack
    ForPattern => false
  }
  let level = if hack { 10 } else { level }
  let assoc = if hack { None } else { assoc }
  let mut accu : @list.List[@parsing.ExtendRule] = @list.List([])
  let mut state = state
  for pt in ng.notgram_prods {
    let r = egr_make_ty_rule(assoc, fromlev, forpat, pt)
    let pure_sublevels = egr_pure_sublevels(
      assoc,
      fromlev,
      forpat,
      Some(level),
      pt,
    )
    let isforpat = egr_target_to_bool(forpat)
    let (needed_levels, state1) = egr_register_empty_levels(
      state, isforpat, pure_sublevels,
    )
    let ((pos, p4assoc, name), state2) = egr_find_position(
      state1,
      custom,
      isforpat,
      assoc,
      Some(level),
    )
    state = state2
    let empty_rules = []
    for l in needed_levels {
      empty_rules.push(egr_prepare_empty_levels(forpat, l))
    }
    let notation = ng.notgram_notation
    let act : EgrAct[S] = (
      (loc, env) => (forpat.make_act)(notation, loc, env),
      @list.List([]),
    )
    let rule = {
      let r = @parsing.Procq::production_make(egr_ty_erase(r), act)
      let rule = (name, p4assoc, [r])
      match pos {
        NewFirst => @parsing.Procq::fresh(First, [rule])
        NewAfter(n) => @parsing.Procq::fresh(After(egr_constr_level(n)), [rule])
        ReuseFirst => @parsing.Procq::reuse(None, [r])
        ReuseLevel(n) => @parsing.Procq::reuse(Some(egr_constr_level(n)), [r])
      }
    }
    let r = @parsing.Procq::extend_rule(entry, rule)
    accu = accu.concat(@list.List(empty_rules)).concat(@list.List([r]))
  }
  (accu, state)
}

///|
/// [GramState] field of the levels of the entries ([constr_levels]).
let egr_constr_levels : @clib.DynTag[EgrConstrEntryMap] = @parsing.GramState::field(
  "constr_levels",
)

///|
/// [is_disjunctive_pattern_rule ng]
fn egr_is_disjunctive_pattern_rule(ng : @parsing.OneNotationGrammar) -> Bool {
  @clib.CString::is_sub("( _ | ", ng.notgram_notation.ntn_key, 0)
}

///|
/// [Notation.pr_notation], printing an unknown custom entry with its kernel
/// name instead of failing.
fn egr_pr_notation(ntn : @interp.Notation) -> @lib.Pp {
  @interp.pr_notation(ntn) catch {
    _ =>
      @lib.qstring(ntn.ntn_key) +
      (match ntn.ntn_entry {
        InConstrEntry => @lib.mt()
        InCustomEntry(s) => @lib.str(" in custom ") + @lib.str(s.to_string())
      })
  }
}

///|
/// [warn_disj_pattern_notation]
let egr_warn_disj_pattern_notation : @lib.WarnMsg[@parsing.OneNotationGrammar] = @lib.CWarnings::create(
  name="disj-pattern-notation",
  category=@lib.CoreCategories::syntax(),
  default=Disabled,
  ng => {
    @lib.str("Use of ") +
    egr_pr_notation(ng.notgram_notation) +
    @lib.str(
      " Notation is deprecated as it is inconsistent with pattern syntax.",
    )
  },
)

///|
/// [extend_constr_notation ng state]
fn egr_extend_constr_notation(
  ng : @parsing.OneNotationGrammar,
  state : @parsing.GramState,
) -> (@list.List[@parsing.ExtendRule], @parsing.GramState) raise {
  let levels = match state.get(egr_constr_levels) {
    None => egr_default_levels
    Some(lev) => lev
  }
  // Add the notation in constr
  let (r, levels) = egr_extend_constr(levels, egr_for_constr, ng)
  // Add the notation in cases_pattern, unless it would disrupt parsing
  // nested disjunctive patterns.
  let (r2, levels) = if egr_is_disjunctive_pattern_rule(ng) {
    egr_warn_disj_pattern_notation.warn(ng)
    (@list.List([]), levels)
  } else {
    egr_extend_constr(levels, egr_for_pattern, ng)
  }
  let state = state.set(egr_constr_levels, levels)
  (r.concat(r2), state)
}

///|
/// [constr_grammar]
let egr_constr_grammar : @parsing.GrammarCommand[@parsing.OneNotationGrammar] = @parsing.Procq::create_grammar_command(
  "Notation",
  {
    gext_fun: (ng, state) => egr_extend_constr_notation(ng, state),
    gext_eq: (a, b) => physical_equal(a, b), // FIXME
  },
)

///|
/// [extend_constr_grammar ntn]: add a term notation rule to the parsing
/// system.
pub fn extend_constr_grammar(ntn : @parsing.OneNotationGrammar) -> Unit raise {
  @parsing.Procq::extend_grammar_command(
    ignore_kw=false,
    egr_constr_grammar,
    ntn,
  )
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(egr_constr_custom_map)
  @clib.keep_alive(egr_pattern_custom_map)
  @clib.keep_alive(egr_constr_custom_entry)
  @clib.keep_alive(egr_pattern_custom_entry)
  @clib.keep_alive(egr_constr_levels)
  @clib.keep_alive(egr_warn_disj_pattern_notation)
  @clib.keep_alive(egr_constr_grammar)
}
