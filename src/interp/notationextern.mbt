// Port of interp/notationextern.ml: declaration of uninterpretation
// functions (i.e. printing rules) for notations.
//
// Deviations:
// * [notation_compare] compares keys with OCaml's lexicographic
//   [String.compare] ([next_string_compare]), not MoonBit's length-first one.
// * Types: [level] is [Level], [interp_rule] is [InterpRule]
//   ([NotationRule] / [AbbrevRule]), [notation_applicative_status] is
//   [NotationApplicativeStatus], the record [notation_rule] is the struct
//   [NotationRule] (a type name distinct from the [InterpRule]
//   constructor), [notation_use] is [NotationUse]. The private [key] type
//   is [NextKey]; the [NotationSet] module is the private [NextNotationSet]
//   with functions [next_set_add] / [next_set_remove] / [next_set_repr].
// * [KeyMap = Environ.QMap(...)] is a sorted map on [NextKey] whose keys
//   are canonized ([NextKey::canonize]) at every operation; the environment
//   arguments are kept for API fidelity only. [GlobRef.UserOrd.compare] is
//   [GlobRef::raw_compare].
// * [List.remove_first] raises [@library.NotFound] when removing a rule
//   that was never added; as in OCaml, [keymap_find] maps it to [[]].
// * [with_notation_uninterpretation_protection] restores the table on both
//   normal and exceptional exit, as [Util.protect_state].
// * The summary is declared at initialisation (top-level [let]).

///|
fn next_notation_with_optional_scope_compare(
  inscope1 : NotationWithOptionalScope,
  inscope2 : NotationWithOptionalScope,
) -> Int32 {
  match (inscope1, inscope2) {
    (LastLonelyNotation, LastLonelyNotation) => 0
    (LastLonelyNotation, _) => -1
    (_, LastLonelyNotation) => 1
    (NotationInScope(s1), NotationInScope(s2)) => @clib.CString::compare(s1, s2)
  }
}

///|
/// [notation_with_optional_scope_compare] (interp/notationextern.ml:28).
pub impl Compare for NotationWithOptionalScope with fn compare(a, b) {
  next_notation_with_optional_scope_compare(a, b)
}

///|
/// [notation_compare] (interp/notationextern.ml:65): [NotationOrd].
pub impl Compare for Notation with fn compare(a, b) {
  notation_compare(a, b)
}

///|
/// [notation_with_optional_scope_eq]
pub fn notation_with_optional_scope_eq(
  inscope1 : NotationWithOptionalScope,
  inscope2 : NotationWithOptionalScope,
) -> Bool {
  match (inscope1, inscope2) {
    (LastLonelyNotation, LastLonelyNotation) => true
    (NotationInScope(s1), NotationInScope(s2)) => s1 == s2
    _ => false
  }
}

///|
/// [entry_relative_level_eq]
pub fn entry_relative_level_eq(
  t1 : EntryRelativeLevel,
  t2 : EntryRelativeLevel,
) -> Bool {
  match (t1, t2) {
    (LevelLt(n1), LevelLt(n2)) => n1 == n2
    (LevelLe(n1), LevelLe(n2)) => n1 == n2
    (LevelSome, LevelSome) => true
    _ => false
  }
}

///|
/// [notation_entry_eq]: equality on [notation_entry].
pub fn notation_entry_eq(s1 : NotationEntry, s2 : NotationEntry) -> Bool {
  match (s1, s2) {
    (InConstrEntry, InConstrEntry) => true
    (InCustomEntry(s1), InCustomEntry(s2)) => s1 == s2
    _ => false
  }
}

///|
/// [notation_entry_compare]
pub fn notation_entry_compare(s1 : NotationEntry, s2 : NotationEntry) -> Int32 {
  match (s1, s2) {
    (InConstrEntry, InConstrEntry) => 0
    (InConstrEntry, _) => -1
    (_, InConstrEntry) => 1
    // [CustomName.compare] = [KerName.compare]
    (InCustomEntry(s1), InCustomEntry(s2)) =>
      @kernel.KerName::raw_compare(s1, s2)
  }
}

///|
/// [notation_entry_level_eq]
pub fn notation_entry_level_eq(
  l1 : NotationEntryLevel,
  l2 : NotationEntryLevel,
) -> Bool {
  notation_entry_eq(l1.notation_entry, l2.notation_entry) &&
  l1.notation_level == l2.notation_level
}

///|
/// [notation_entry_relative_level_eq]
pub fn notation_entry_relative_level_eq(
  l1 : NotationEntryRelativeLevel,
  l2 : NotationEntryRelativeLevel,
) -> Bool {
  notation_entry_eq(l1.notation_subentry, l2.notation_subentry) &&
  entry_relative_level_eq(
    l1.notation_relative_level,
    l2.notation_relative_level,
  ) &&
  l1.notation_position == l2.notation_position
}

///|
/// [notation_eq]: equality on [notation].
pub fn notation_eq(ntn1 : Notation, ntn2 : Notation) -> Bool {
  notation_entry_eq(ntn1.ntn_entry, ntn2.ntn_entry) &&
  ntn1.ntn_key == ntn2.ntn_key
}

///|
/// [notation_compare]
pub fn notation_compare(ntn1 : Notation, ntn2 : Notation) -> Int32 {
  let c = notation_entry_compare(ntn1.ntn_entry, ntn2.ntn_entry)
  if c != 0 {
    c
  } else {
    next_string_compare(ntn1.ntn_key, ntn2.ntn_key)
  }
}

///|
/// OCaml's [String.compare] (see [@clib.CString::compare]).
fn next_string_compare(s1 : String, s2 : String) -> Int32 {
  @clib.CString::compare(s1, s2)
}

///|
/// [specific_notation_compare]
pub fn specific_notation_compare(
  n1 : SpecificNotation,
  n2 : SpecificNotation,
) -> Int32 {
  let (scope1, ntn1) = n1
  let (scope2, ntn2) = n2
  let c = next_notation_with_optional_scope_compare(scope1, scope2)
  if c != 0 {
    c
  } else {
    notation_compare(ntn1, ntn2)
  }
}

///|
/// [notation_binder_kind_eq]: equality on [notation_binder_kind].
pub fn notation_binder_kind_eq(
  k1 : NotationBinderKind,
  k2 : NotationBinderKind,
) -> Bool {
  match (k1, k2) {
    (AsIdent, AsIdent) => true
    (AsName, AsName) => true
    (AsAnyPattern, AsAnyPattern) => true
    (AsStrictPattern, AsStrictPattern) => true
    _ => false
  }
}

///|
fn next_notation_binder_source_eq(
  s1 : NotationBinderSource,
  s2 : NotationBinderSource,
) -> Bool {
  match (s1, s2) {
    (NtnBinderParsedAsSomeBinderKind(bk1), NtnBinderParsedAsSomeBinderKind(bk2)) =>
      notation_binder_kind_eq(bk1, bk2)
    (NtnBinderParsedAsBinder, NtnBinderParsedAsBinder) => true
    (NtnBinderParsedAsConstr(bk1), NtnBinderParsedAsConstr(bk2)) =>
      notation_binder_kind_eq(bk1, bk2)
    _ => false
  }
}

///|
fn next_delimiter_depth_eq(d1 : DelimiterDepth, d2 : DelimiterDepth) -> Bool {
  match (d1, d2) {
    (DelimOnlyTmpScope, DelimOnlyTmpScope) => true
    (DelimUnboundedScope, DelimUnboundedScope) => true
    _ => false
  }
}

///|
fn next_scope_delimiter_eq(s1 : ScopeDelimiter, s2 : ScopeDelimiter) -> Bool {
  next_delimiter_depth_eq(s1.0, s2.0) && s1.1 == s2.1
}

///|
/// [subscopes_eq]
pub fn subscopes_eq(sc1 : Subscopes, sc2 : Subscopes) -> Bool {
  nops_for_all2eq(next_scope_delimiter_eq, sc1, sc2)
}

///|
fn next_notation_var_constr_kind(
  s1 : NotationVarConstrKind,
  s2 : NotationVarConstrKind,
) -> Bool {
  match (s1, s2) {
    (NtnAlwaysConstr, NtnAlwaysConstr) => true
    (
      NtnConstrForConstrAndPatternForPattern,
      NtnConstrForConstrAndPatternForPattern,
    ) => true
    _ => false
  }
}

///|
fn next_ntpe_eq(t1 : NotationVarKind, t2 : NotationVarKind) -> Bool {
  match (t1, t2) {
    (NtnTypeVarConstr(s1), NtnTypeVarConstr(s2)) =>
      next_notation_var_constr_kind(s1, s2)
    (NtnTypeVarPattern(s1), NtnTypeVarPattern(s2)) =>
      next_notation_binder_source_eq(s1, s2)
    (NtnTypeVarBinders(s1), NtnTypeVarBinders(s2)) =>
      next_notation_binder_source_eq(s1, s2)
    _ => false
  }
}

///|
fn next_var_attributes_eq(
  a1 : (ExtendedSubscopes, NotationVarBinders),
  a2 : (ExtendedSubscopes, NotationVarBinders),
) -> Bool {
  let ((entry1, sc1), binders1) = a1
  let ((entry2, sc2), binders2) = a2
  notation_entry_relative_level_eq(entry1, entry2) &&
  subscopes_eq(sc1, sc2) &&
  binders1.equal(binders2)
}

///|
fn next_notation_var_kind_eq(
  t1 : NotationVarType,
  t2 : NotationVarType,
) -> Bool {
  match (t1, t2) {
    (NtnTypeVar(attr1, t1), NtnTypeVar(attr2, t2)) =>
      next_var_attributes_eq(attr1, attr2) && next_ntpe_eq(t1, t2)
    (NtnTypeVarList(t1), NtnTypeVarList(t2)) =>
      next_notation_var_kind_eq(t1, t2)
    (NtnTypeVarTuple(l1), NtnTypeVarTuple(l2)) =>
      nops_for_all2eq(next_notation_var_kind_eq, l1, l2)
    _ => false
  }
}

///|
fn next_vars_notation_type_eq(
  v1 : (String, NotationVarType),
  v2 : (String, NotationVarType),
) -> Bool {
  // Id.equal id1 id2 &&
  next_notation_var_kind_eq(v1.1, v2.1)
}

///|
/// [interpretation_eq]: equality on [interpretation].
pub fn interpretation_eq(x1 : Interpretation, x2 : Interpretation) -> Bool {
  let (vars1, t1) = x1
  let (vars2, t2) = x2
  physical_equal(x1, x2) ||
  (
    nops_for_all2eq(next_vars_notation_type_eq, vars1, vars2) &&
    eq_notation_constr((vars1.map(p => p.0), vars2.map(p => p.0)), t1, t2)
  )
}

///|
/// [subscopes_mk_tmp]
pub fn subscopes_mk_tmp(l : @list.List[String]) -> Subscopes {
  l.map(sc => (DelimOnlyTmpScope, sc))
}

///|
/// [subscopes_unbounded]
pub fn subscopes_unbounded(l : Subscopes) -> Subscopes {
  l.filter(p => p.0 == DelimUnboundedScope)
}

///|
/// [level]: the "signature" of a rule: its level together with the levels
/// of its subentries.
pub type Level = (NotationEntryLevel, @list.List[EntryRelativeLevel])

///|
/// [level_eq]: equality on [level].
pub fn level_eq(l1 : Level, l2 : Level) -> Bool {
  let (e1, t1) = l1
  let (e2, t2) = l2
  notation_entry_eq(e1.notation_entry, e2.notation_entry) &&
  e1.notation_level == e2.notation_level &&
  nops_for_all2eq(entry_relative_level_eq, t1, t2)
}

///|
/// [interp_rule]: binds a notation in a given scope to an interpretation.
pub(all) enum InterpRule {
  NotationRule(SpecificNotation)
  AbbrevRule(@kernel.KerName)
}

///|
fn next_specific_notation_eq(
  n1 : SpecificNotation,
  n2 : SpecificNotation,
) -> Bool {
  notation_with_optional_scope_eq(n1.0, n2.0) && notation_eq(n1.1, n2.1)
}

///|
fn next_interp_rule_eq(r1 : InterpRule, r2 : InterpRule) -> Bool {
  match (r1, r2) {
    (NotationRule(n1), NotationRule(n2)) => next_specific_notation_eq(n1, n2)
    (AbbrevRule(kn1), AbbrevRule(kn2)) => kn1 == kn2
    _ => false
  }
}

///|
/// [key]: keys for glob_constr and notation_constr to split the syntax
/// entries according to the key of the pattern.
#derive(Eq)
priv enum NextKey {
  RefKey(@kernel.GlobRef)
  Oth
}

///|
impl Compare for NextKey with fn compare(k1, k2) {
  match (k1, k2) {
    // [GlobRef.UserOrd.compare], not the HMap key order
    (RefKey(gr1), RefKey(gr2)) => @kernel.GlobRef::raw_compare(gr1, gr2)
    (RefKey(_), Oth) => -1
    (Oth, RefKey(_)) => 1
    (Oth, Oth) => 0
  }
}

///|
/// [KeyOrd.canonize env k]
fn NextKey::canonize(k : NextKey) -> NextKey {
  match k {
    Oth => Oth
    RefKey(gr) => RefKey(gr.canonize())
  }
}

///|
/// [notation_applicative_status]
#derive(Eq, Debug)
pub(all) enum NotationApplicativeStatus {
  AppBoundedNotation(Int32)
  AppUnboundedNotation
  NotAppNotation
}

///|
/// [notation_rule]
pub(all) struct NotationRule {
  not_rule : InterpRule
  not_patt : Interpretation
  not_status : NotationApplicativeStatus
}

///|
fn next_notation_rule_eq(x1 : NotationRule, x2 : NotationRule) -> Bool {
  physical_equal(x1, x2) ||
  (
    next_interp_rule_eq(x1.not_rule, x2.not_rule) &&
    interpretation_eq(x1.not_patt, x2.not_patt) &&
    x1.not_status == x2.not_status
  )
}

///|
priv enum NextDiff {
  Add
  Sub
}

///|
priv struct NextNotationSetData {
  ntn_todo : @list.List[(NextDiff, NotationRule)]
  ntn_done : @list.List[NotationRule]
}

///|
/// [NotationSet.t]: a lazily normalised set of rules (strictly finer
/// interpretations are kept in front).
type NextNotationSet = Ref[NextNotationSetData]?

///|
fn next_set_push(
  k : NextDiff,
  r : NotationRule,
  s : NextNotationSet,
) -> NextNotationSet {
  match s {
    None =>
      Some(Ref({ ntn_done: @list.List([]), ntn_todo: @list.List([(k, r)]), }))
    Some(s) =>
      Some(
        Ref({
          ntn_done: s.val.ntn_done,
          ntn_todo: s.val.ntn_todo.prepend((k, r)),
        }),
      )
  }
}

///|
fn next_set_add(r : NotationRule, s : NextNotationSet) -> NextNotationSet {
  next_set_push(Add, r, s)
}

///|
fn next_set_remove(r : NotationRule, s : NextNotationSet) -> NextNotationSet {
  next_set_push(Sub, r, s)
}

///|
fn next_list_remove_first(
  p : (NotationRule) -> Bool,
  l : @list.List[NotationRule],
) -> @list.List[NotationRule] raise @library.NotFound {
  match l {
    More(b, tail=l) =>
      if p(b) {
        l
      } else {
        next_list_remove_first(p, l).prepend(b)
      }
    Empty => raise @library.NotFound
  }
}

///|
fn next_set_force(s : NextNotationSetData) -> @list.List[NotationRule]? raise {
  if s.ntn_todo.is_empty() {
    None
  } else {
    let cmp = (r1 : NotationRule, r2 : NotationRule) => {
      strictly_finer_interpretation_than(r1.not_patt, r2.not_patt)
    }
    // strictly finer interpretation are kept in front
    let fold = fn(
      accu : @list.List[NotationRule],
      kn : (NextDiff, NotationRule),
    ) -> @list.List[NotationRule] raise {
      let (knd, ntn) = kn
      match knd {
        Add => {
          let finer = accu.filter(c => cmp(c, ntn))
          let rest = accu.filter(c => !cmp(c, ntn))
          finer.concat(rest.prepend(ntn))
        }
        Sub =>
          next_list_remove_first(rule => next_notation_rule_eq(ntn, rule), accu)
      }
    }
    Some(s.ntn_todo.rev().fold(init=s.ntn_done, fold))
  }
}

///|
fn next_set_repr(s : NextNotationSet) -> @list.List[NotationRule] raise {
  match s {
    None => @list.List([])
    Some(r) =>
      match next_set_force(r.val) {
        None => r.val.ntn_done
        Some(ans) => {
          r.val = { ntn_done: ans, ntn_todo: @list.List([]), }
          ans
        }
      }
  }
}

///|
fn next_keymap_add(
  _env : @kernel.Env,
  key : NextKey,
  interp : NotationRule,
  map : @sorted_map.SortedMap[NextKey, NextNotationSet],
) -> @sorted_map.SortedMap[NextKey, NextNotationSet] {
  let key = key.canonize()
  let old = match map.get(key) {
    Some(s) => s
    None => None
  }
  map.insert(key, next_set_add(interp, old))
}

///|
fn next_keymap_remove(
  _env : @kernel.Env,
  key : NextKey,
  interp : NotationRule,
  map : @sorted_map.SortedMap[NextKey, NextNotationSet],
) -> @sorted_map.SortedMap[NextKey, NextNotationSet] {
  let key = key.canonize()
  let old = match map.get(key) {
    Some(s) => s
    None => None
  }
  map.insert(key, next_set_remove(interp, old))
}

///|
fn next_keymap_find(
  _env : @kernel.Env,
  key : NextKey,
  map : @sorted_map.SortedMap[NextKey, NextNotationSet],
) -> @list.List[NotationRule] raise {
  match map.get(key.canonize()) {
    Some(s) =>
      next_set_repr(s) catch {
        @library.NotFound => @list.List([])
        e => raise e
      }
    None => @list.List([])
  }
}

///|
/// Scopes table : interpretation -> scope_name
let next_notations_key_table : Ref[
  @sorted_map.SortedMap[NextKey, NextNotationSet],
] = @library.Summary::ref_(
  stage=Interp,
  name="notation_uninterpretation",
  @sorted_map.SortedMap::empty(),
)

///|
fn next_glob_constr_keys(c : @pretyping.GlobConstr) -> @list.List[NextKey] {
  match c.get() {
    GApp(c, _) =>
      match c.get() {
        GRef(ref_, _) => @list.List([RefKey(@library.canonical_gr(ref_)), Oth])
        _ => @list.List([Oth])
      }
    GProj((cst, _), _, _) =>
      @list.List([RefKey(@library.canonical_gr(ConstRef(cst)))])
    GRef(ref_, _) => @list.List([RefKey(@library.canonical_gr(ref_))])
    _ => @list.List([Oth])
  }
}

///|
fn next_cases_pattern_key(c : @pretyping.CasesPattern) -> NextKey {
  match c.get() {
    PatCstr(ref_, _, _) => RefKey(@library.canonical_gr(ConstructRef(ref_)))
    _ => Oth
  }
}

///|
/// Rem: NApp(NRef ref,[]) stands for @ref
fn next_notation_constr_key(
  c : NotationConstr,
) -> (NextKey, NotationApplicativeStatus) {
  match c {
    NApp(NRef(ref_, _), args) =>
      (RefKey(@library.canonical_gr(ref_)), AppBoundedNotation(args.length()))
    NProj((cst, _), args, _) =>
      (
        RefKey(@library.canonical_gr(ConstRef(cst))),
        AppBoundedNotation(args.length() + 1),
      )
    NList(_, _, NApp(NRef(ref_, _), args), _, _)
    | NBinderList(_, _, NApp(NRef(ref_, _), args), _, _) =>
      (RefKey(@library.canonical_gr(ref_)), AppBoundedNotation(args.length()))
    NRef(ref_, _) => (RefKey(@library.canonical_gr(ref_)), NotAppNotation)
    NApp(NList(_, _, NApp(NRef(ref_, _), args), _, _), args2) =>
      (
        RefKey(@library.canonical_gr(ref_)),
        AppBoundedNotation(args.length() + args2.length()),
      )
    NApp(NList(_, _, NApp(_, args), _, _), args2) =>
      (Oth, AppBoundedNotation(args.length() + args2.length()))
    NApp(NVar(_), _) => (Oth, AppUnboundedNotation)
    NApp(_, args) => (Oth, AppBoundedNotation(args.length()))
    NList(_, _, NApp(NVar(x), _), _, _) if x == ldots_var =>
      (Oth, AppUnboundedNotation)
    _ => (Oth, NotAppNotation)
  }
}

///|
/// [uninterp_notations env c]: return the possible notations for a given
/// term.
pub fn uninterp_notations(
  env : @kernel.Env,
  c : @pretyping.GlobConstr,
) -> @list.List[NotationRule] raise {
  next_glob_constr_keys(c).flat_map(key => {
    next_keymap_find(env, key, next_notations_key_table.val)
  })
}

///|
/// [uninterp_cases_pattern_notations]
pub fn uninterp_cases_pattern_notations(
  env : @kernel.Env,
  c : @pretyping.CasesPattern,
) -> @list.List[NotationRule] raise {
  next_keymap_find(env, next_cases_pattern_key(c), next_notations_key_table.val)
}

///|
/// [uninterp_ind_pattern_notations]
pub fn uninterp_ind_pattern_notations(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> @list.List[NotationRule] raise {
  next_keymap_find(
    env,
    RefKey(@library.canonical_gr(IndRef(ind))),
    next_notations_key_table.val,
  )
}

///|
/// [remove_uninterpretation env rule pat]
pub fn remove_uninterpretation(
  env : @kernel.Env,
  rule : InterpRule,
  pat : Interpretation,
) -> Unit {
  let (key, n) = next_notation_constr_key(pat.1)
  next_notations_key_table.val = next_keymap_remove(
    env,
    key,
    { not_rule: rule, not_patt: pat, not_status: n, },
    next_notations_key_table.val,
  )
}

///|
/// [declare_uninterpretation env rule pat]
pub fn declare_uninterpretation(
  env : @kernel.Env,
  rule : InterpRule,
  pat : Interpretation,
) -> Unit {
  let (key, n) = next_notation_constr_key(pat.1)
  next_notations_key_table.val = next_keymap_add(
    env,
    key,
    { not_rule: rule, not_patt: pat, not_status: n, },
    next_notations_key_table.val,
  )
}

///|
/// [with_notation_uninterpretation_protection f x]: state protection.
pub fn[A, B] with_notation_uninterpretation_protection(
  f : (A) -> B raise?,
  x : A,
) -> B raise? {
  let fs = next_notations_key_table.val
  let r = f(x) catch {
    e => {
      next_notations_key_table.val = fs
      raise e
    }
  }
  next_notations_key_table.val = fs
  r
}

///|
/// [notation_use]
#derive(Eq, Debug)
pub(all) enum NotationUse {
  OnlyPrinting
  OnlyParsing
  ParsingAndPrinting
}
