// Port of parsing/extend.ml: entry keys for constr notations.
//
// Deviations:
// * [constr_entry_key_eq_gen] is a function on [CustomName]-indexed keys
//   (as in OCaml, where [Notationextern.notation_entry_eq] fixes the
//   ['custom] parameter).
// * [binder_entry_kind] and [constr_prod_entry_key] hold [Array]s of
//   [TPattern] for OCaml's [Procq.ty_pattern list].
// * [ty_user_symbol] is a GADT indexed by the three types of the generic
//   argument; [TyUserSymbol[A, B, C]] pairs the untyped
//   [UserSymbol[@pretyping.ArgTAny]] with the generic type of its values
//   ([wit], what [Egramml.proj_symbol] computes), built only by the typed
//   smart constructors [Extend::tulist1], ... (the names used by coqpp),
//   which enforce the typing of the OCaml constructors. [TyUserSymbol::sym]
//   gives the underlying symbol to match on.

///|
/// Namespace of the OCaml module [Extend] (coqpp smart constructors).
pub enum Extend {}

///|
/// [production_position]
pub(all) enum ProductionPosition {
  BorderProd(@interp.Side, @gramlib.GAssoc?)
  InternalProd
}

///|
/// [side_eq]
pub fn side_eq(s1 : @interp.Side, s2 : @interp.Side) -> Bool {
  match (s1, s2) {
    (Left, Left) => true
    (Right, Right) => true
    (Left | Right, _) => false
  }
}

///|
/// [production_position_eq]
pub fn production_position_eq(
  pos1 : ProductionPosition,
  pos2 : ProductionPosition,
) -> Bool {
  match (pos1, pos2) {
    (BorderProd(s1, a1), BorderProd(s2, a2)) =>
      side_eq(s1, s2) &&
      (match (a1, a2) {
        (None, None) => true
        (Some(a1), Some(a2)) => @gramlib.g_assoc_eq(a1, a2)
        _ => false
      })
    (InternalProd, InternalProd) => true
    (BorderProd(_) | InternalProd, _) => false
  }
}

///|
/// [production_level]
pub(all) enum ProductionLevel {
  NextLevel
  NumLevel(Int32)
  /// Interpreted differently at the border or inside a rule
  DefaultLevel
}

///|
/// [production_level_eq]
pub fn production_level_eq(
  lev1 : ProductionLevel,
  lev2 : ProductionLevel,
) -> Bool {
  match (lev1, lev2) {
    (NextLevel, NextLevel) => true
    (NumLevel(n1), NumLevel(n2)) => n1 == n2
    (DefaultLevel, DefaultLevel) => true
    (NextLevel | NumLevel(_) | DefaultLevel, _) => false
  }
}

///|
/// [('custom,'a) constr_entry_key_gen]: user-level types used to tell how
/// to parse or interpret of the non-terminal.
pub(all) enum ConstrEntryKeyGen[C, A] {
  ETIdent
  ETName
  ETGlobal
  ETBigint
  /// open list of binders if true, closed list of binders otherwise
  ETBinder(Bool)
  ETConstr(@interp.NotationEntryGen[C], @interp.NotationBinderKind?, A)
  /// true = strict pattern, i.e. not a single variable
  ETPattern(Bool, Int32?)
}

///|
fn[A] constr_entry_key_eq_gen(
  binder_kind_eq : (@interp.NotationBinderKind?, @interp.NotationBinderKind?) -> Bool,
  level_eq : (A, A) -> Bool,
  v1 : ConstrEntryKeyGen[@library.CustomName, A],
  v2 : ConstrEntryKeyGen[@library.CustomName, A],
) -> Bool {
  match (v1, v2) {
    (ETIdent, ETIdent) => true
    (ETName, ETName) => true
    (ETGlobal, ETGlobal) => true
    (ETBigint, ETBigint) => true
    (ETBinder(b1), ETBinder(b2)) => b1 == b2
    (ETConstr(s1, bko1, a1), ETConstr(s2, bko2, a2)) =>
      @interp.notation_entry_eq(s1, s2) &&
      binder_kind_eq(bko1, bko2) &&
      level_eq(a1, a2)
    (ETPattern(b1, n1), ETPattern(b2, n2)) => b1 == b2 && n1 == n2
    (
      ETIdent
      | ETName
      | ETGlobal
      | ETBigint
      | ETBinder(_)
      | ETConstr(_)
      | ETPattern(_),
      _,
    ) => false
  }
}

///|
fn binder_kind_option_eq(
  k1 : @interp.NotationBinderKind?,
  k2 : @interp.NotationBinderKind?,
) -> Bool {
  match (k1, k2) {
    (None, None) => true
    (Some(k1), Some(k2)) => @interp.notation_binder_kind_eq(k1, k2)
    _ => false
  }
}

///|
/// [constr_entry_key]: entries level (left-hand side of grammar rules).
pub type ConstrEntryKey = ConstrEntryKeyGen[
  @library.CustomName,
  (ProductionLevel, ProductionPosition),
]

///|
/// [constr_entry_key_eq]
pub fn constr_entry_key_eq(v1 : ConstrEntryKey, v2 : ConstrEntryKey) -> Bool {
  constr_entry_key_eq_gen(
    binder_kind_option_eq,
    (
      a1 : (ProductionLevel, ProductionPosition),
      a2 : (ProductionLevel, ProductionPosition),
    ) => production_level_eq(a1.0, a2.0) && production_position_eq(a1.1, a2.1),
    v1,
    v2,
  )
}

///|
/// [constr_entry_key_visible_eq]
pub fn constr_entry_key_visible_eq(
  v1 : ConstrEntryKey,
  v2 : ConstrEntryKey,
) -> Bool {
  constr_entry_key_eq_gen((_, _) => true, (_, _) => true, v1, v2)
}

///|
/// ['custom simple_constr_prod_entry_key]: entries used in productions,
/// vernac side (e.g. "x bigint" or "x ident").
pub type SimpleConstrProdEntryKey[C] = ConstrEntryKeyGen[C, ProductionLevel]

///|
/// [simple_constr_entry_key_eq]
pub fn simple_constr_entry_key_eq(
  v1 : SimpleConstrProdEntryKey[@library.CustomName],
  v2 : SimpleConstrProdEntryKey[@library.CustomName],
) -> Bool {
  constr_entry_key_eq_gen(binder_kind_option_eq, production_level_eq, v1, v2)
}

///|
/// [binder_target]
pub(all) enum BinderTarget {
  ForBinder
  ForTerm
}

///|
/// [binder_entry_kind]
pub(all) enum BinderEntryKind {
  ETBinderOpen
  ETBinderClosed(ConstrProdEntryKey?, Array[TPattern])
}

///|
/// [constr_prod_entry_key]: entries used in productions (in right-hand-side
/// of grammar rules), to parse non-terminals.
pub(all) enum ConstrProdEntryKey {
  /// Parsed as an ident
  ETProdIdent
  /// Parsed as a name (ident or _)
  ETProdName
  /// Parsed as a global reference
  ETProdGlobal
  /// Parsed as an (unbounded) integer
  ETProdBigint
  /// Parsed as name, or name:type or 'pattern, possibly in closed form
  ETProdOneBinder(Bool)
  /// Parsed as constr or custom when extending a constr or custom entry;
  /// parsed as pattern or custom pattern when extending a pattern or
  /// custom pattern entry
  ETProdConstr(@interp.NotationEntry, (ProductionLevel, ProductionPosition))
  /// Parsed as pattern as a binder (as subpart of a constr)
  ETProdPattern(Int32)
  /// Parsed as a non-empty list of constr or custom entry
  ETProdConstrList(
    @interp.NotationEntry,
    (ProductionLevel, ProductionPosition),
    Array[TPattern],
  )
  /// Parsed as non-empty list of local binders
  ETProdBinderList(BinderEntryKind)
}

// AST for user-provided entries

///|
/// ['a user_symbol]
pub(all) enum UserSymbol[A] {
  Ulist1(UserSymbol[A])
  Ulist1sep(UserSymbol[A], String)
  Ulist0(UserSymbol[A])
  Ulist0sep(UserSymbol[A], String)
  Uopt(UserSymbol[A])
  Uentry(A)
  Uentryl(A, Int32)
}

///|
/// [('a,'b,'c) ty_user_symbol]: a user symbol whose values have the raw,
/// globalized and interpreted types [A], [B], [C].
pub struct TyUserSymbol[A, B, C] {
  sym : UserSymbol[@pretyping.ArgTAny]
  /// The generic type of the values of the symbol ([Egramml.proj_symbol]),
  /// built structurally by the constructors.
  wit : @pretyping.GenargType[A, B, C]
}

///|
/// [TUlist1]
pub fn[A, B, C] Extend::tulist1(
  s : TyUserSymbol[A, B, C],
) -> TyUserSymbol[@list.List[A], @list.List[B], @list.List[C]] {
  { sym: Ulist1(s.sym), wit: @pretyping.Genarg::list_arg(s.wit), }
}

///|
/// [TUlist1sep]
pub fn[A, B, C] Extend::tulist1sep(
  s : TyUserSymbol[A, B, C],
  sep : String,
) -> TyUserSymbol[@list.List[A], @list.List[B], @list.List[C]] {
  { sym: Ulist1sep(s.sym, sep), wit: @pretyping.Genarg::list_arg(s.wit), }
}

///|
/// [TUlist0]
pub fn[A, B, C] Extend::tulist0(
  s : TyUserSymbol[A, B, C],
) -> TyUserSymbol[@list.List[A], @list.List[B], @list.List[C]] {
  { sym: Ulist0(s.sym), wit: @pretyping.Genarg::list_arg(s.wit), }
}

///|
/// [TUlist0sep]
pub fn[A, B, C] Extend::tulist0sep(
  s : TyUserSymbol[A, B, C],
  sep : String,
) -> TyUserSymbol[@list.List[A], @list.List[B], @list.List[C]] {
  { sym: Ulist0sep(s.sym, sep), wit: @pretyping.Genarg::list_arg(s.wit), }
}

///|
/// [TUopt]
pub fn[A, B, C] Extend::tuopt(
  s : TyUserSymbol[A, B, C],
) -> TyUserSymbol[A?, B?, C?] {
  { sym: Uopt(s.sym), wit: @pretyping.Genarg::opt_arg(s.wit), }
}

///|
/// [TUentry]
pub fn[A, B, C] Extend::tuentry(
  tag : @pretyping.ArgTag[A, B, C],
) -> TyUserSymbol[A, B, C] {
  { sym: Uentry(tag.to_any()), wit: @pretyping.Genarg::extra_arg(tag), }
}

///|
/// [TUentryl]
pub fn[A, B, C] Extend::tuentryl(
  tag : @pretyping.ArgTag[A, B, C],
  level : Int32,
) -> TyUserSymbol[A, B, C] {
  { sym: Uentryl(tag.to_any(), level), wit: @pretyping.Genarg::extra_arg(tag), }
}
