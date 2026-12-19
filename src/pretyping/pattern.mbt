// Port of pretyping/pattern.mli: patterns.
//
// Deviations:
// * [PEvar of (Evar.t * 'i constr_pattern_r list)] has two arguments
//   [PEvar(evk, args)]; [Evar.t] is [Int].
// * [Util.Empty.t] is [Empty] (an empty enum); [constr_pattern] is
//   [ConstrPatternR[Empty]].
// * [Uint63.t] / [Float64.t] / [Pstring.t] are [Int64] / [Double] / [Bytes].
// * OCaml lists are [@list.List]s.

///|
/// [Util.Empty.t]: the empty type.
pub enum Empty {}

///|
/// [Util.Empty.abort]
pub fn[A] Empty::abort(self : Empty) -> A {
  match self {

  }
}

///|
/// [patvar]: cases pattern variables.
pub type PatVar = String

///|
/// [case_info_pattern]
#derive(Eq, Debug)
pub(all) struct CaseInfoPattern {
  cip_style : @kernel.CaseStyle
  cip_ind : @kernel.Inductive?
  /// Does this match end with [_ => _]?
  cip_extensible : Bool
}

///|
/// ['i constr_pattern_r]
pub(all) enum ConstrPatternR[I] {
  PRef(@kernel.GlobRef)
  PVar(String)
  PEvar(Int32, @list.List[ConstrPatternR[I]])
  PRel(Int32)
  PApp(ConstrPatternR[I], Array[ConstrPatternR[I]])
  PSoApp(String, @list.List[ConstrPatternR[I]])
  PProj(@kernel.Projection, ConstrPatternR[I])
  PLambda(@kernel.Name, ConstrPatternR[I], ConstrPatternR[I])
  PProd(@kernel.Name, ConstrPatternR[I], ConstrPatternR[I])
  PLetIn(@kernel.Name, ConstrPatternR[I], ConstrPatternR[I]?, ConstrPatternR[I])
  PSort(@engine.QualityOrSet)
  PMeta(String?)
  PIf(ConstrPatternR[I], ConstrPatternR[I], ConstrPatternR[I])
  /// Index of constructor, nb of args. The list of branches might be
  /// shorter than expected, denoting the use of a final [_ => _] branch.
  PCase(
    CaseInfoPattern,
    (Array[@kernel.Name], ConstrPatternR[I])?,
    ConstrPatternR[I],
    @list.List[(Int32, Array[@kernel.Name], ConstrPatternR[I])],
  )
  PFix(
    (Array[Int32], Int32),
    (Array[@kernel.Name], Array[ConstrPatternR[I]], Array[ConstrPatternR[I]]),
  )
  PCoFix(
    Int32,
    (Array[@kernel.Name], Array[ConstrPatternR[I]], Array[ConstrPatternR[I]]),
  )
  PInt(Int64)
  PFloat(Double)
  PString(Bytes)
  PArray(Array[ConstrPatternR[I]], ConstrPatternR[I], ConstrPatternR[I])
  PExtra(I)
}

///|
/// [constr_pattern]
pub type ConstrPattern = ConstrPatternR[Empty]

///|
/// [uninstantiated_pattern]
pub type UninstantiatedPattern = ConstrPatternR[GenConstrGlb]
