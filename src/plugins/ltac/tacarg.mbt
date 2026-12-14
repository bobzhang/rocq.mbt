// Port of plugins/ltac/tacarg.ml: tactic related witnesses.
//
// Deviations:
// * [make0 ?dyn name] is [tacarg_make0(name, dyn_?)]; the witnesses are
//   top-level [pub let]s, registered with [Geninterp::register_val0] when
//   they are created (as src/tactics/stdarg.mbt).
// * [tacvalue] (an extensible variant [type tacvalue = ..], with one
//   constructor added by [Internal.define_tacvalue]) is the abstract struct
//   [TacValue] holding a [@clib.Dyn]; [Internal.define_tacvalue ()] is
//   [TacargInternal::define_tacvalue()], which creates the tag of the only
//   constructor. Its [assert (not !defined_tacvalue)] and the [assert false]
//   of the projection abort.

///|
fn[R : @clib.VoCodec, G : @clib.VoCodec, T] tacarg_make0(
  name : String,
  dyn_? : @pretyping.ValTag[T],
) -> @pretyping.GenargType[R, G, T] {
  let wit : @pretyping.GenargType[R, G, T] = @pretyping.Genarg::make0(name)
  @pretyping.Geninterp::register_val0(wit, dyn_)
  wit
}

///|
/// [wit_intropattern] (to keep after deprecation phase but it will get a
/// different parsing semantics (Tactic Notation and TACTIC EXTEND) in
/// pltac.ml)
pub let wit_intropattern : @pretyping.GenargType[
  @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]],
  @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]],
  IntroPattern,
] = tacarg_make0("intropattern")

///|
/// [wit_simple_intropattern]
pub let wit_simple_intropattern : @pretyping.GenargType[
  @lib.CAst[@proofs.IntroPatternExpr[@interp.ConstrExpr]],
  @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]],
  IntroPattern,
] = tacarg_make0(
  dyn_=@pretyping.Geninterp::val_tag(
    @pretyping.Genarg::topwit(wit_intropattern),
  ),
  "simple_intropattern",
)

///|
/// [wit_quant_hyp]
pub let wit_quant_hyp : @pretyping.GenargType[
  @proofs.QuantifiedHypothesis,
  @proofs.QuantifiedHypothesis,
  @proofs.QuantifiedHypothesis,
] = tacarg_make0("quant_hyp")

///|
/// [wit_constr_with_bindings]
pub let wit_constr_with_bindings : @pretyping.GenargType[
  @proofs.WithBindings[@interp.ConstrExpr],
  @proofs.WithBindings[@interp.GlobConstrAndExpr],
  @proofs.DelayedOpen[@proofs.WithBindings[@kernel.Constr]],
] = tacarg_make0("constr_with_bindings")

///|
/// [wit_open_constr_with_bindings]
pub let wit_open_constr_with_bindings : @pretyping.GenargType[
  @proofs.WithBindings[@interp.ConstrExpr],
  @proofs.WithBindings[@interp.GlobConstrAndExpr],
  @proofs.DelayedOpen[@proofs.WithBindings[@kernel.Constr]],
] = tacarg_make0("open_constr_with_bindings")

///|
/// [wit_bindings]
pub let wit_bindings : @pretyping.GenargType[
  @proofs.Bindings[@interp.ConstrExpr],
  @proofs.Bindings[@interp.GlobConstrAndExpr],
  @proofs.DelayedOpen[@proofs.Bindings[@kernel.Constr]],
] = tacarg_make0("bindings")

///|
/// [wit_quantified_hypothesis]
pub let wit_quantified_hypothesis : @pretyping.GenargType[
  @proofs.QuantifiedHypothesis,
  @proofs.QuantifiedHypothesis,
  @proofs.QuantifiedHypothesis,
] = wit_quant_hyp

///|
/// [tacvalue]: we can put closures (through geninterp vals) in tacvalues, so
/// they need not be marshallable.
pub struct TacValue {
  priv v : @clib.Dyn
}

///|
/// [wit_tactic]
pub let wit_tactic : @pretyping.GenargType[
  RawTacticExpr,
  GlobTacticExpr,
  TacValue,
] = tacarg_make0("tactic")

///|
/// [wit_ltac_in_term]
pub let wit_ltac_in_term : @pretyping.GenConstrTag[
  RawTacticExpr,
  (@sorted_set.SortedSet[String], GlobTacticExpr),
] = @pretyping.GenConstr::create("ltac_in_term")

///|
/// [wit_ltac]: subtly different from [wit_tactic]: they only change for
/// their toplevel interpretation. The one of [wit_ltac] forces the tactic and
/// discards the result.
pub let wit_ltac : @tactics.GentacticTag[RawTacticExpr, GlobTacticExpr] = @tactics.Gentactic::make(
  "ltac",
)

///|
/// [wit_destruction_arg]
pub let wit_destruction_arg : @pretyping.GenargType[
  @tactics.DestructionArg[@proofs.WithBindings[@interp.ConstrExpr]],
  @tactics.DestructionArg[@proofs.WithBindings[@interp.GlobConstrAndExpr]],
  @tactics.DestructionArg[@proofs.DelayedOpenConstrWithBindings],
] = tacarg_make0("destruction_arg")

///|
/// [Tacarg.Internal]
pub enum TacargInternal {}

///|
let tacarg_defined_tacvalue : Ref[Bool] = Ref(false)

///|
/// The registry of the constructor of [tacvalue].
let tacarg_tacvalue_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [Internal.define_tacvalue ()]: the injection into [tacvalue] and its
/// inverse, for the type of the only constructor of [tacvalue]. May be
/// called once.
pub fn[A] TacargInternal::define_tacvalue() -> (
  (A) -> TacValue,
  (TacValue) -> A,
) {
  if tacarg_defined_tacvalue.val {
    abort("Assert_failure: Tacarg.Internal.define_tacvalue")
  }
  tacarg_defined_tacvalue.val = true
  let tag : @clib.DynTag[A] = tacarg_tacvalue_registry.create("V") catch {
    _ => abort("Assert_failure: Tacarg.Internal.define_tacvalue")
  }
  let of_v = (x : A) => { v: @clib.Dyn::inj(x, tag), }
  let to_v = (t : TacValue) => {
    match t.v.prj(tag) {
      Some(x) => x
      None => abort("Assert_failure: Tacarg.Internal.define_tacvalue")
    }
  }
  (of_v, to_v)
}
