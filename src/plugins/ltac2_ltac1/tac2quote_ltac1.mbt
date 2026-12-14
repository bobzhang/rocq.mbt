// Port of plugins/ltac2_ltac1/tac2quote_ltac1.ml: the Ltac1 quotations of
// Ltac2 ([ltac1:(...)], [ltac1val:(...)]) and the Ltac2 representation of
// Ltac1 values.
//
// Deviations:
// * The tags are registering top-level [let]s, kept alive by
//   init_order.mbt ([wit_ltac1], [wit_ltac1val], [val_ltac1]); the payloads
//   of the [Arg.tag]s are stored in compiled libraries (generated codecs of
//   the Ltac ASTs).
// * [val_ltac1] is private in upstream's interface (not in the .mli); it is
//   [t2quote1_val_ltac1].

///|
/// [wit_ltac1]: Ltac1 AST quotation, seen as a 'tactic'. Its type is unit
/// in Ltac2.
pub let wit_ltac1 : @ltac2.ArgTag[
  (@list.List[@lib.CAst[String]], @ltac.RawTacticExpr),
  (@list.List[String], @ltac.GlobTacticExpr),
] = @ltac2.ArgTag::create("ltac1")

///|
/// [wit_ltac1val]: Ltac1 AST quotation, seen as a value-returning
/// expression, with type Ltac1.t.
pub let wit_ltac1val : @ltac2.ArgTag[
  (@list.List[@lib.CAst[String]], @ltac.RawTacticExpr),
  (@list.List[String], @ltac.GlobTacticExpr),
] = @ltac2.ArgTag::create("ltac1val")

///|
/// [val_ltac1]
let t2quote1_val_ltac1 : @ltac2.ValTag[@pretyping.Val] = @ltac2.val_create(
  "ltac1",
)

///|
/// [ltac1]
pub let ltac1 : @ltac2.FfiRepr[@pretyping.Val] = @ltac2.repr_ext(
  t2quote1_val_ltac1,
)
