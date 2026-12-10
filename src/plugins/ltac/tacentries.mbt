// Port of plugins/ltac/tacentries.ml: Ltac toplevel command entries
// (Ltac definitions, Tactic Notation, TACTIC EXTEND, ARGUMENT EXTEND).
//
// STUB: signatures only; to be implemented.
//
// Deviations:
// * The functions used by coqpp-generated code are in the namespace
//   [Tacentries] (naming convention of src/coqpp/lib/gen.mbt):
//   [Tacentries.TyNil] is [Tacentries::ty_nil()], [TyIdent] is [ty_ident],
//   [TyArg] is [ty_arg], [TyML] is [ty_ml], the constructors of
//   [argument_intern] / [argument_subst] / [argument_interp] are
//   [arg_intern_fun], [arg_intern_wit], [arg_subst_fun], [arg_subst_wit],
//   [arg_interp_ret], [arg_interp_fun], [arg_interp_wit],
//   [arg_interp_simple], and the record [tactic_argument] is built by
//   [Tacentries::tactic_argument(arg_parsing=.., ..)].
// * ['r ty_sig] (a GADT) is [TySig[R]], an abstract struct of closures;
//   [ty_ml] is [TyML]. The action of a rule is curried: for a signature
//   [TyArg (a, TyArg (b, TyNil))] it has type
//   [(A) -> (B) -> (InterpSign) -> Tactic[Unit] raise].
// * [(_, 'a) ml_ty_sig] is [MlTySig[R, A]] ([ml_ty_nil()], [ml_ty_arg(s)]).
// * The closures given by coqpp ([arg_intern_fun], [arg_subst_fun],
//   [arg_interp_simple]) are curried as coqpp emits them.

///|
/// Namespace of the functions of [Tacentries] used by coqpp.
pub enum Tacentries {}

// Tactic Definitions ---------------------------------------------------------

///|
/// [register_ltac atts defs]: adds new Ltac definitions to the environment.
pub fn register_ltac(
  atts : @vernac.VernacFlags,
  defs : @list.List[TacdefBody],
) -> Unit raise {
  ...
}

// Tactic Notations -----------------------------------------------------------

///|
/// [tactic_grammar_obj]
pub struct TacticGrammarObj {
  priv dummy : Unit
}

///|
/// [raw_argument]: an argument type as provided in Tactic notations, i.e. a
/// string like "ne_foo_list_opt" together with a separator that only makes
/// sense in the "_sep" cases.
pub type RawArgument = (String, String?)

///|
/// [argument]: a fully resolved argument type given as an AST with generic
/// arguments on the leaves.
pub type Argument = @parsing.UserSymbol[@pretyping.ArgTAny]

///|
/// [add_tactic_notation ?deprecation obj expr]
pub fn add_tactic_notation(
  deprecation? : @lib.Deprecation,
  obj : TacticGrammarObj,
  expr : RawTacticExpr,
) -> Unit raise {
  ...
}

///|
/// [add_tactic_notation_syntax local level prods]
pub fn add_tactic_notation_syntax(
  local_ : Bool,
  level : Int,
  prods : @list.List[GrammarTacticProdItemExpr[RawArgument]],
) -> TacticGrammarObj raise {
  ...
}

///|
/// [register_tactic_notation_entry name wit]: register an argument under a
/// given entry name for tactic notations.
pub fn[R, G, T] register_tactic_notation_entry(
  name : String,
  wit : @pretyping.GenargType[R, G, T],
) -> Unit {
  ...
}

// Tactic Quotations ----------------------------------------------------------

///|
/// [create_ltac_quotation ~plugin name f (e, l)]: adds a quotation rule to
/// Ltac, that is, Ltac grammar now accepts arguments of the form
/// ["name" ":" "(" <e> ")"], and generates an argument using [f] on the
/// entry parsed by [e].
pub fn[G] create_ltac_quotation(
  plugin~ : String,
  name : String,
  f : ((@lib.Loc?, G)) -> RawTacticArg raise,
  el : (@parsing.Entry[G], Int?),
) -> Unit {
  ...
}

// Queries --------------------------------------------------------------------

///|
/// [print_ltacs ()]: display the list of ltac definitions currently
/// available.
pub fn print_ltacs() -> Unit raise {
  ...
}

///|
/// [print_located_tactic qid]: display the absolute name of a tactic.
pub fn print_located_tactic(qid : @library.Qualid) -> Unit raise {
  ...
}

///|
/// [print_ltac qid]: display the definition of a tactic.
pub fn print_ltac(qid : @library.Qualid) -> @lib.Pp raise {
  ...
}

// Low-level registering of tactics -------------------------------------------

///|
/// [(_, 'a) ml_ty_sig]
pub struct MlTySig[R, A] {
  priv len : Int
  priv cast : (R, @list.List[@pretyping.Val]) -> A raise
}

///|
/// [MLTyNil]
pub fn[A] Tacentries::ml_ty_nil() -> MlTySig[A, A] {
  ...
}

///|
/// [MLTyArg sign]
pub fn[R, A] Tacentries::ml_ty_arg(
  sign : MlTySig[R, A],
) -> MlTySig[(@pretyping.Val) -> R, A] {
  ...
}

///|
/// [ml_tactic_extend ~plugin ~name ~local ?deprecation sign tac]: defines
/// directly an Ltac function without any associated parsing rule.
pub fn[R] ml_tactic_extend(
  plugin~ : String,
  name~ : String,
  local_~ : Bool,
  deprecation? : @lib.Deprecation,
  sign : MlTySig[R, @engine.Tactic[Unit]],
  tac : R,
) -> Unit {
  ...
}

///|
/// [ml_val_tactic_extend ~plugin ~name ~local ?deprecation sign tac]: same
/// as [ml_tactic_extend] but the function can return an argument instead.
pub fn[R] ml_val_tactic_extend(
  plugin~ : String,
  name~ : String,
  local_~ : Bool,
  deprecation? : @lib.Deprecation,
  sign : MlTySig[R, Ftactic[@pretyping.Val]],
  tac : R,
) -> Unit {
  ...
}

// TACTIC EXTEND --------------------------------------------------------------

///|
/// ['r ty_sig]
pub struct TySig[R] {
  priv dummy : (R) -> Unit
}

///|
/// [TyNil]
pub fn Tacentries::ty_nil() -> TySig[(InterpSign) -> @engine.Tactic[Unit] raise] {
  ...
}

///|
/// [TyIdent (s, sig)]
pub fn[R] Tacentries::ty_ident(s : String, sig : TySig[R]) -> TySig[R] {
  ...
}

///|
/// [TyArg (a, sig)]
pub fn[A, B, C, R] Tacentries::ty_arg(
  a : @parsing.TyUserSymbol[A, B, C],
  sig : TySig[R],
) -> TySig[(C) -> R] {
  ...
}

///|
/// [ty_ml]
pub struct TyML {
  priv dummy : Unit
}

///|
/// [TyML (sig, f)]
pub fn[R] Tacentries::ty_ml(sig : TySig[R], f : R) -> TyML {
  ...
}

///|
/// [tactic_extend plugin name ~level ?warn ?deprecation rules]
pub fn Tacentries::tactic_extend(
  plugin : String,
  name : String,
  level~ : Int,
  warn? : (@lib.Loc?) -> Unit,
  deprecation? : @lib.Deprecation,
  rules : Array[TyML],
) -> Unit {
  ...
}

///|
/// [eval_of_ty_ml ml args ist]
pub fn eval_of_ty_ml(
  ml : TyML,
  args : @list.List[@pretyping.Val],
  ist : InterpSign,
) -> @engine.Tactic[Unit] raise {
  ...
}

///|
/// [clause_of_ty_ml ml]: grammar rule for [add_tactic_notation].
pub fn clause_of_ty_ml(
  ml : TyML,
) -> @list.List[GrammarTacticProdItemExpr[Argument]] {
  ...
}

// ARGUMENT EXTEND ------------------------------------------------------------

///|
/// [('a, 'b, 'c) argument_printer]
pub type ArgumentPrinter[A, B, C] = (
  RawExtraGenargPrinter[A],
  GlobExtraGenargPrinter[B],
  ExtraGenargPrinter[C],
)

///|
/// [('a, 'b) argument_intern]
pub struct ArgumentIntern[A, B] {
  priv dummy : (A) -> B
}

///|
/// [ArgInternFun f]
pub fn[A, B] Tacentries::arg_intern_fun(
  f : (@interp.GlobSign) -> (A) -> (@interp.GlobSign, B) raise,
) -> ArgumentIntern[A, B] {
  ...
}

///|
/// [ArgInternWit wit]
pub fn[A, B, C] Tacentries::arg_intern_wit(
  wit : @pretyping.GenargType[A, B, C],
) -> ArgumentIntern[A, B] {
  ...
}

///|
/// ['b argument_subst]
pub struct ArgumentSubst[B] {
  priv dummy : (B) -> B
}

///|
/// [ArgSubstFun f]
pub fn[B] Tacentries::arg_subst_fun(
  f : (@kernel.Substitution) -> (B) -> B,
) -> ArgumentSubst[B] {
  ...
}

///|
/// [ArgSubstWit wit]
pub fn[A, B, C] Tacentries::arg_subst_wit(
  wit : @pretyping.GenargType[A, B, C],
) -> ArgumentSubst[B] {
  ...
}

///|
/// [('b, 'c) argument_interp]
pub struct ArgumentInterp[B, C] {
  priv dummy : (B) -> C
}

///|
/// [ArgInterpRet]
pub fn[C] Tacentries::arg_interp_ret() -> ArgumentInterp[C, C] {
  ...
}

///|
/// [ArgInterpFun f]
pub fn[B, C] Tacentries::arg_interp_fun(
  f : InterpFun[B, C],
) -> ArgumentInterp[B, C] {
  ...
}

///|
/// [ArgInterpWit wit]
pub fn[A, B, C] Tacentries::arg_interp_wit(
  wit : @pretyping.GenargType[A, B, C],
) -> ArgumentInterp[B, C] {
  ...
}

///|
/// [ArgInterpSimple f]
pub fn[B, C] Tacentries::arg_interp_simple(
  f : (InterpSign) -> (@kernel.Env) -> (@engine.EvarMap) -> (B) -> C raise,
) -> ArgumentInterp[B, C] {
  ...
}

///|
/// [('a, 'b, 'c) tactic_argument]
pub struct TacticArgument[A, B, C] {
  priv arg_parsing : @vernac.ArgumentRule[A]
  priv arg_tag : @pretyping.ValTag[C]?
  priv arg_intern : ArgumentIntern[A, B]
  priv arg_subst : ArgumentSubst[B]
  priv arg_interp : ArgumentInterp[B, C]
  priv arg_printer : ArgumentPrinter[A, B, C]
}

///|
/// [{ arg_parsing; arg_tag; arg_intern; arg_subst; arg_interp;
/// arg_printer }]
pub fn[A, B, C] Tacentries::tactic_argument(
  arg_parsing~ : @vernac.ArgumentRule[A],
  arg_tag~ : @pretyping.ValTag[C]?,
  arg_intern~ : ArgumentIntern[A, B],
  arg_subst~ : ArgumentSubst[B],
  arg_interp~ : ArgumentInterp[B, C],
  arg_printer~ : ArgumentPrinter[A, B, C],
) -> TacticArgument[A, B, C] {
  { arg_parsing, arg_tag, arg_intern, arg_subst, arg_interp, arg_printer }
}

///|
/// [argument_extend ~plugin ~name ~ignore_kw arg]: the main entry point for
/// the ARGUMENT EXTEND macro.
pub fn[A, B, C] Tacentries::argument_extend(
  plugin~ : String,
  name~ : String,
  ignore_kw~ : Bool,
  arg : TacticArgument[A, B, C],
) -> (@pretyping.GenargType[A, B, C], @parsing.Entry[A]) {
  ...
}
