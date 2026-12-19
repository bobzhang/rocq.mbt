// Port of pretyping/ltac_pretype.mli: maps of pattern variables and Ltac
// variables.
//
// [Id.Map.t] is an immutable [@sorted_map.SortedMap[String, _]], OCaml
// lists are [@list.List]s and [Geninterp.Val.t] is [Val].

///|
/// [constr_under_binders]: a term resulting of a matching, defined in a
/// context of named binders (ordered, referred to by index in the term).
pub type ConstrUnderBinders = (@list.List[String], @kernel.Constr)

///|
/// [patvar_map]
pub type PatvarMap = @sorted_map.SortedMap[String, @kernel.Constr]

///|
/// [extended_patvar_map]
pub type ExtendedPatvarMap = @sorted_map.SortedMap[
  String,
  (@list.List[String], @kernel.Constr),
]

///|
/// [closure]: the value of the free variables of a globalised term.
pub(all) struct Closure {
  idents : @sorted_map.SortedMap[String, String]
  typed : @sorted_map.SortedMap[String, (@list.List[String], @kernel.Constr)]
  untyped : @sorted_map.SortedMap[String, ClosedGlobConstr]
  genargs : @sorted_map.SortedMap[String, Val]
}

///|
/// [closed_glob_constr]: a globalised term together with a closure.
pub(all) struct ClosedGlobConstr {
  closure : Closure
  term : GlobConstr
}

///|
/// [var_map]
pub type VarMap = @sorted_map.SortedMap[
  String,
  (@list.List[String], @kernel.Constr),
]

///|
/// [uconstr_var_map]
pub type UconstrVarMap = @sorted_map.SortedMap[String, ClosedGlobConstr]

///|
/// [unbound_ltac_var_map]
pub type UnboundLtacVarMap = @sorted_map.SortedMap[String, Val]

///|
/// [ltac_var_map]: Ltac variable maps.
pub(all) struct LtacVarMap {
  /// Ltac variables bound to constrs.
  ltac_constrs : @sorted_map.SortedMap[
    String,
    (@list.List[String], @kernel.Constr),
  ]
  /// Ltac variables bound to untyped constrs.
  ltac_uconstrs : @sorted_map.SortedMap[String, ClosedGlobConstr]
  /// Ltac variables bound to identifiers.
  ltac_idents : @sorted_map.SortedMap[String, String]
  /// All Ltac variables (to pass on ltac subterms, and for error reporting).
  ltac_genargs : @sorted_map.SortedMap[String, Val]
}
