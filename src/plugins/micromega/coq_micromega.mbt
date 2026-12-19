// Port of plugins/micromega/coq_micromega.ml (+ coq_micromega.mli): the
// toplevel definition of the micromega tactics (lia, nia, lra, nra, psatz,
// sos and their witness-generating variants): reification of the goal and
// the hypotheses into Micromega formulas, the provers (with their
// persistent caches), the pruning of the proofs, and the construction of
// the reflexive goal checked by the Ltac continuation.
// This file: options, constants, parsing and dumping of numbers,
// expressions and formulas, the environment of atoms ([Env], here
// [McEnv]), the expression parsers. coq_micromega_part2.mbt: formulas,
// goal construction and the proof pruning; coq_micromega_part3.mbt: the
// provers, the caches and the tactics.
//
// Deviations:
// - [EConstr.kind] is [@engine.kind] (EConstr and Constr are one type);
//   [EConstr.eq_constr sigma] is [@engine.eq_constr] with the goal's
//   environment where one is at hand, [@kernel.eq_constr] otherwise (both
//   compare the terms up to evars and universes as upstream: the terms
//   are evar-free); [Constr.Construct ((_, i), _)] is the constructor
//   index [Constructor.idx].
// - The constants [rocq_xxx ()] (thunks upstream) are functions raising
//   the error of [Rocqlib.lib_ref] when a reference is not registered.
//   OCaml evaluates the arguments of [mkApp] (and the elements of arrays)
//   right to left: the arguments are built before the head constant, the
//   last first, so that the first missing [Register] reported is
//   upstream's.
// - [ParseError] is a private suberror; functions that may raise it are
//   [raise] (they also propagate the errors of [Rocqlib.lib_ref]).
// - [Env] is [McEnv] (a [@kernel.Env] is also at hand); [gl] (an
//   environment and an evar map) is the struct [McGl] (the evar map may be
//   updated by unification of universes).
// - The debug outputs (all guarded by [debug], which is [false] upstream)
//   are kept as [print] statements.
// - [max_int] (the default of "Lra Depth" / "Lia Depth") is the largest
//   [Int] (32 bits).
// - The deprecated options "Lra Depth" and "Lia Depth" and the options
//   "Lia Cache", "Nia Cache", "Nra Cache", "Info Micromega" are top-level
//   [let]s kept alive by init_order.mbt, in source order.

///|
/// [debug]
let debug : Bool = false

///|
/// [max_depth]: limit the proof search
let max_depth : Int32 = 2147483647

///|
/// [since_8_14]
fn since_8_14() -> @lib.Deprecation {
  { since: Some("8.14"), note: None, }
}

///|
fn[T] mm_option_failed(e : Error) -> T {
  abort("Coq_micromega: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [lra_proof_depth]: search limit for provers over Q R
let lra_proof_depth : @library.Getter[Int32] = @library.declare_int_option_and_ref(
  depr=since_8_14(),
  key=["Lra", "Depth"],
  value=max_depth,
) catch {
  e => mm_option_failed(e)
}

///|
/// [lia_proof_depth]
let lia_proof_depth : @library.Getter[Int32] = @library.declare_int_option_and_ref(
  depr=since_8_14(),
  key=["Lia", "Depth"],
  value=max_depth,
) catch {
  e => mm_option_failed(e)
}

///|
/// [get_lia_option]
fn get_lia_option() -> Int32 {
  (lia_proof_depth.get)()
}

///|
/// [use_lia_cache]
let use_lia_cache : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Lia", "Cache"],
  value=true,
) catch {
  e => mm_option_failed(e)
}

///|
/// [use_nia_cache]
let use_nia_cache : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Nia", "Cache"],
  value=true,
) catch {
  e => mm_option_failed(e)
}

///|
/// [use_nra_cache]
let use_nra_cache : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Nra", "Cache"],
  value=true,
) catch {
  e => mm_option_failed(e)
}

///|
/// [show_used_hyps]
let show_used_hyps : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Info", "Micromega"],
  value=false,
) catch {
  e => mm_option_failed(e)
}

///|
/// [use_csdp_cache]
fn use_csdp_cache() -> Bool {
  true
}

///|
/// ['cst atom]
pub type McAtom[C] = @micromega_core.Formula[C]

///|
/// ['cst formula]
pub type McFormula[C] = @micromega_core.GFormula[
  @micromega_core.Formula[C],
  @kernel.Constr,
  (Int32, @kernel.Constr),
  String,
]

///|
/// ['cst clause]
pub type McClause[C] = @list.List[
  (@micromega_core.NFormula[C], (Int32, @kernel.Constr)),
]

///|
/// ['cst cnf]
pub type McCnf[C] = @list.List[McClause[C]]

///|
/// [pp_kind]
fn pp_kind(o : StringBuilder, k : @micromega_core.Kind) -> Unit {
  match k {
    IsProp => o.write_string("Prop")
    IsBool => o.write_string("bool")
  }
}

///|
/// [kind_is_prop]
fn kind_is_prop(k : @micromega_core.Kind) -> Bool {
  match k {
    IsProp => true
    IsBool => false
  }
}

///|
/// [pp_formula]
fn[C] pp_formula(o : StringBuilder, f : McFormula[C]) -> Unit {
  match f {
    TT(k) => o.write_string(if kind_is_prop(k) { "True" } else { "true" })
    FF(k) => o.write_string(if kind_is_prop(k) { "False" } else { "false" })
    X(k, _) => {
      o.write_string("X ")
      pp_kind(o, k)
    }
    A(_, _, (t, _)) => {
      o.write_string("A(")
      @micromega_core.Tag::pp(o, t)
      o.write_string(")")
    }
    AND(_, f1, f2) => {
      o.write_string("AND(")
      pp_formula(o, f1)
      o.write_string(",")
      pp_formula(o, f2)
      o.write_string(")")
    }
    OR(_, f1, f2) => {
      o.write_string("OR(")
      pp_formula(o, f1)
      o.write_string(",")
      pp_formula(o, f2)
      o.write_string(")")
    }
    IMPL(_, f1, n, f2) => {
      o.write_string("IMPL(")
      pp_formula(o, f1)
      o.write_string(",")
      o.write_string(
        match n {
          Some(id) => id
          None => ""
        },
      )
      o.write_string(",")
      pp_formula(o, f2)
      o.write_string(")")
    }
    NOT(_, f) => {
      o.write_string("NOT(")
      pp_formula(o, f)
      o.write_string(")")
    }
    IFF(_, f1, f2) => {
      o.write_string("IFF(")
      pp_formula(o, f1)
      o.write_string(",")
      pp_formula(o, f2)
      o.write_string(")")
    }
    EQ(f1, f2) => {
      o.write_string("EQ(")
      pp_formula(o, f1)
      o.write_string(",")
      pp_formula(o, f2)
      o.write_string(")")
    }
  }
}

///|
/// [selecti s m]: the elements of [m] at the positions in [s].
fn[A] selecti(
  s : @sorted_set.SortedSet[Int32],
  m : @list.List[A],
) -> @list.List[A] {
  fn xselecti(i : Int32, m : @list.List[A]) -> @list.List[A] {
    match m {
      Empty => @list.List([])
      More(e, tail=m) =>
        if s.contains(i) {
          xselecti(i + 1, m).prepend(e)
        } else {
          xselecti(i + 1, m)
        }
    }
  }
  xselecti(0, m)
}

///|
/// [constr_of_ref]
fn constr_of_ref(str : String) -> @kernel.Constr raise {
  let r = @library.lib_ref(str)
  @engine.constr_of_monomorphic_global(@library.Global::env(), r)
}

///|
/// [rocq_and]
fn rocq_and() -> @kernel.Constr raise {
  constr_of_ref("core.and.type")
}

///|
/// [rocq_or]
fn rocq_or() -> @kernel.Constr raise {
  constr_of_ref("core.or.type")
}

///|
/// [rocq_not]
fn rocq_not() -> @kernel.Constr raise {
  constr_of_ref("core.not.type")
}

///|
/// [rocq_iff]
fn rocq_iff() -> @kernel.Constr raise {
  constr_of_ref("core.iff.type")
}

///|
/// [rocq_True]
fn rocq_True() -> @kernel.Constr raise {
  constr_of_ref("core.True.type")
}

///|
/// [rocq_False]
fn rocq_False() -> @kernel.Constr raise {
  constr_of_ref("core.False.type")
}

///|
/// [rocq_bool]
fn rocq_bool() -> @kernel.Constr raise {
  constr_of_ref("core.bool.type")
}

///|
/// [rocq_true]
fn rocq_true() -> @kernel.Constr raise {
  constr_of_ref("core.bool.true")
}

///|
/// [rocq_false]
fn rocq_false() -> @kernel.Constr raise {
  constr_of_ref("core.bool.false")
}

///|
/// [rocq_andb]
fn rocq_andb() -> @kernel.Constr raise {
  constr_of_ref("core.bool.andb")
}

///|
/// [rocq_orb]
fn rocq_orb() -> @kernel.Constr raise {
  constr_of_ref("core.bool.orb")
}

///|
/// [rocq_implb]
fn rocq_implb() -> @kernel.Constr raise {
  constr_of_ref("core.bool.implb")
}

///|
/// [rocq_eqb]
fn rocq_eqb() -> @kernel.Constr raise {
  constr_of_ref("core.bool.eqb")
}

///|
/// [rocq_negb]
fn rocq_negb() -> @kernel.Constr raise {
  constr_of_ref("core.bool.negb")
}

///|
/// [rocq_cons]
fn rocq_cons() -> @kernel.Constr raise {
  constr_of_ref("core.list.cons")
}

///|
/// [rocq_nil]
fn rocq_nil() -> @kernel.Constr raise {
  constr_of_ref("core.list.nil")
}

///|
/// [rocq_list]
fn rocq_list() -> @kernel.Constr raise {
  constr_of_ref("core.list.type")
}

///|
/// [rocq_O]
fn rocq_O() -> @kernel.Constr raise {
  constr_of_ref("num.nat.O")
}

///|
/// [rocq_S]
fn rocq_S() -> @kernel.Constr raise {
  constr_of_ref("num.nat.S")
}

///|
/// [rocq_nat]
fn rocq_nat() -> @kernel.Constr raise {
  constr_of_ref("num.nat.type")
}

///|
/// [rocq_unit]
fn rocq_unit() -> @kernel.Constr raise {
  constr_of_ref("core.unit.type")
}

///|
/// [rocq_None]
fn rocq_None() -> @kernel.Constr raise {
  constr_of_ref("core.option.None")
}

///|
/// [rocq_tt]
fn rocq_tt() -> @kernel.Constr raise {
  constr_of_ref("core.unit.tt")
}

///|
/// [rocq_Inl]
fn rocq_Inl() -> @kernel.Constr raise {
  constr_of_ref("core.sum.inl")
}

///|
/// [rocq_Inr]
fn rocq_Inr() -> @kernel.Constr raise {
  constr_of_ref("core.sum.inr")
}

///|
/// [rocq_Npos]
fn rocq_Npos() -> @kernel.Constr raise {
  constr_of_ref("num.N.Npos")
}

///|
/// [rocq_xH]
fn rocq_xH() -> @kernel.Constr raise {
  constr_of_ref("num.pos.xH")
}

///|
/// [rocq_xO]
fn rocq_xO() -> @kernel.Constr raise {
  constr_of_ref("num.pos.xO")
}

///|
/// [rocq_xI]
fn rocq_xI() -> @kernel.Constr raise {
  constr_of_ref("num.pos.xI")
}

///|
/// [rocq_Z]
fn rocq_Z() -> @kernel.Constr raise {
  constr_of_ref("num.Z.type")
}

///|
/// [rocq_ZERO]
fn rocq_ZERO() -> @kernel.Constr raise {
  constr_of_ref("num.Z.Z0")
}

///|
/// [rocq_POS]
fn rocq_POS() -> @kernel.Constr raise {
  constr_of_ref("num.Z.Zpos")
}

///|
/// [rocq_NEG]
fn rocq_NEG() -> @kernel.Constr raise {
  constr_of_ref("num.Z.Zneg")
}

///|
/// [rocq_Q]
fn rocq_Q() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.type")
}

///|
/// [rocq_Qmake]
fn rocq_Qmake() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qmake")
}

///|
/// [rocq_R]
fn rocq_R() -> @kernel.Constr raise {
  constr_of_ref("reals.R.type")
}

///|
/// [rocq_Rcst]
fn rocq_Rcst() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.type")
}

///|
/// [rocq_CQ]
fn rocq_CQ() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.CQ")
}

///|
/// [rocq_CZ]
fn rocq_CZ() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.CZ")
}

///|
/// [rocq_CPlus]
fn rocq_CPlus() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.CPlus")
}

///|
/// [rocq_CMinus]
fn rocq_CMinus() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.CMinus")
}

///|
/// [rocq_CMult]
fn rocq_CMult() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.CMult")
}

///|
/// [rocq_CPow]
fn rocq_CPow() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.CPow")
}

///|
/// [rocq_CInv]
fn rocq_CInv() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.CInv")
}

///|
/// [rocq_COpp]
fn rocq_COpp() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.COpp")
}

///|
/// [rocq_proofTerm]
fn rocq_proofTerm() -> @kernel.Constr raise {
  constr_of_ref("micromega.ZArithProof.type")
}

///|
/// [rocq_doneProof]
fn rocq_doneProof() -> @kernel.Constr raise {
  constr_of_ref("micromega.ZArithProof.DoneProof")
}

///|
/// [rocq_ratProof]
fn rocq_ratProof() -> @kernel.Constr raise {
  constr_of_ref("micromega.ZArithProof.RatProof")
}

///|
/// [rocq_cutProof]
fn rocq_cutProof() -> @kernel.Constr raise {
  constr_of_ref("micromega.ZArithProof.CutProof")
}

///|
/// [rocq_splitProof]
fn rocq_splitProof() -> @kernel.Constr raise {
  constr_of_ref("micromega.ZArithProof.SplitProof")
}

///|
/// [rocq_enumProof]
fn rocq_enumProof() -> @kernel.Constr raise {
  constr_of_ref("micromega.ZArithProof.EnumProof")
}

///|
/// [rocq_ExProof]
fn rocq_ExProof() -> @kernel.Constr raise {
  constr_of_ref("micromega.ZArithProof.ExProof")
}

///|
/// [rocq_IsProp]
fn rocq_IsProp() -> @kernel.Constr raise {
  constr_of_ref("micromega.kind.isProp")
}

///|
/// [rocq_IsBool]
fn rocq_IsBool() -> @kernel.Constr raise {
  constr_of_ref("micromega.kind.isBool")
}

///|
/// [rocq_Zgt]
fn rocq_Zgt() -> @kernel.Constr raise {
  constr_of_ref("num.Z.gt")
}

///|
/// [rocq_Zge]
fn rocq_Zge() -> @kernel.Constr raise {
  constr_of_ref("num.Z.ge")
}

///|
/// [rocq_Zle]
fn rocq_Zle() -> @kernel.Constr raise {
  constr_of_ref("num.Z.le")
}

///|
/// [rocq_Zlt]
fn rocq_Zlt() -> @kernel.Constr raise {
  constr_of_ref("num.Z.lt")
}

///|
/// [rocq_Zgtb]
fn rocq_Zgtb() -> @kernel.Constr raise {
  constr_of_ref("num.Z.gtb")
}

///|
/// [rocq_Zgeb]
fn rocq_Zgeb() -> @kernel.Constr raise {
  constr_of_ref("num.Z.geb")
}

///|
/// [rocq_Zleb]
fn rocq_Zleb() -> @kernel.Constr raise {
  constr_of_ref("num.Z.leb")
}

///|
/// [rocq_Zltb]
fn rocq_Zltb() -> @kernel.Constr raise {
  constr_of_ref("num.Z.ltb")
}

///|
/// [rocq_Zeqb]
fn rocq_Zeqb() -> @kernel.Constr raise {
  constr_of_ref("num.Z.eqb")
}

///|
/// [rocq_eq]
fn rocq_eq() -> @kernel.Constr raise {
  constr_of_ref("core.eq.type")
}

///|
/// [rocq_Zplus]
fn rocq_Zplus() -> @kernel.Constr raise {
  constr_of_ref("num.Z.add")
}

///|
/// [rocq_Zminus]
fn rocq_Zminus() -> @kernel.Constr raise {
  constr_of_ref("num.Z.sub")
}

///|
/// [rocq_Zopp]
fn rocq_Zopp() -> @kernel.Constr raise {
  constr_of_ref("num.Z.opp")
}

///|
/// [rocq_Zmult]
fn rocq_Zmult() -> @kernel.Constr raise {
  constr_of_ref("num.Z.mul")
}

///|
/// [rocq_Zpower]
fn rocq_Zpower() -> @kernel.Constr raise {
  constr_of_ref("num.Z.pow")
}

///|
/// [rocq_Qle]
fn rocq_Qle() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qle")
}

///|
/// [rocq_Qlt]
fn rocq_Qlt() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qlt")
}

///|
/// [rocq_Qeq]
fn rocq_Qeq() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qeq")
}

///|
/// [rocq_Qplus]
fn rocq_Qplus() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qplus")
}

///|
/// [rocq_Qminus]
fn rocq_Qminus() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qminus")
}

///|
/// [rocq_Qopp]
fn rocq_Qopp() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qopp")
}

///|
/// [rocq_Qmult]
fn rocq_Qmult() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qmult")
}

///|
/// [rocq_Qpower]
fn rocq_Qpower() -> @kernel.Constr raise {
  constr_of_ref("rat.Q.Qpower")
}

///|
/// [rocq_Rgt]
fn rocq_Rgt() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Rgt")
}

///|
/// [rocq_Rge]
fn rocq_Rge() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Rge")
}

///|
/// [rocq_Rle]
fn rocq_Rle() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Rle")
}

///|
/// [rocq_Rlt]
fn rocq_Rlt() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Rlt")
}

///|
/// [rocq_Rplus]
fn rocq_Rplus() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Rplus")
}

///|
/// [rocq_Rminus]
fn rocq_Rminus() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Rminus")
}

///|
/// [rocq_Ropp]
fn rocq_Ropp() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Ropp")
}

///|
/// [rocq_Rmult]
fn rocq_Rmult() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Rmult")
}

///|
/// [rocq_Rinv]
fn rocq_Rinv() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Rinv")
}

///|
/// [rocq_Rpower]
fn rocq_Rpower() -> @kernel.Constr raise {
  constr_of_ref("reals.R.pow")
}

///|
/// [rocq_powerZR]
fn rocq_powerZR() -> @kernel.Constr raise {
  constr_of_ref("reals.R.powerRZ")
}

///|
/// [rocq_IZR]
fn rocq_IZR() -> @kernel.Constr raise {
  constr_of_ref("reals.R.IZR")
}

///|
/// [rocq_IQR]
fn rocq_IQR() -> @kernel.Constr raise {
  constr_of_ref("reals.R.Q2R")
}

///|
/// [rocq_PEX]
fn rocq_PEX() -> @kernel.Constr raise {
  constr_of_ref("micromega.PExpr.PEX")
}

///|
/// [rocq_PEc]
fn rocq_PEc() -> @kernel.Constr raise {
  constr_of_ref("micromega.PExpr.PEc")
}

///|
/// [rocq_PEadd]
fn rocq_PEadd() -> @kernel.Constr raise {
  constr_of_ref("micromega.PExpr.PEadd")
}

///|
/// [rocq_PEopp]
fn rocq_PEopp() -> @kernel.Constr raise {
  constr_of_ref("micromega.PExpr.PEopp")
}

///|
/// [rocq_PEmul]
fn rocq_PEmul() -> @kernel.Constr raise {
  constr_of_ref("micromega.PExpr.PEmul")
}

///|
/// [rocq_PEsub]
fn rocq_PEsub() -> @kernel.Constr raise {
  constr_of_ref("micromega.PExpr.PEsub")
}

///|
/// [rocq_PEpow]
fn rocq_PEpow() -> @kernel.Constr raise {
  constr_of_ref("micromega.PExpr.PEpow")
}

///|
/// [rocq_PX]
fn rocq_PX() -> @kernel.Constr raise {
  constr_of_ref("micromega.Pol.PX")
}

///|
/// [rocq_Pc]
fn rocq_Pc() -> @kernel.Constr raise {
  constr_of_ref("micromega.Pol.Pc")
}

///|
/// [rocq_Pinj]
fn rocq_Pinj() -> @kernel.Constr raise {
  constr_of_ref("micromega.Pol.Pinj")
}

///|
/// [rocq_OpEq]
fn rocq_OpEq() -> @kernel.Constr raise {
  constr_of_ref("micromega.Op2.OpEq")
}

///|
/// [rocq_OpNEq]
fn rocq_OpNEq() -> @kernel.Constr raise {
  constr_of_ref("micromega.Op2.OpNEq")
}

///|
/// [rocq_OpLe]
fn rocq_OpLe() -> @kernel.Constr raise {
  constr_of_ref("micromega.Op2.OpLe")
}

///|
/// [rocq_OpLt]
fn rocq_OpLt() -> @kernel.Constr raise {
  constr_of_ref("micromega.Op2.OpLt")
}

///|
/// [rocq_OpGe]
fn rocq_OpGe() -> @kernel.Constr raise {
  constr_of_ref("micromega.Op2.OpGe")
}

///|
/// [rocq_OpGt]
fn rocq_OpGt() -> @kernel.Constr raise {
  constr_of_ref("micromega.Op2.OpGt")
}

///|
/// [rocq_PsatzLet]
fn rocq_PsatzLet() -> @kernel.Constr raise {
  constr_of_ref("micromega.Psatz.PsatzLet")
}

///|
/// [rocq_PsatzIn]
fn rocq_PsatzIn() -> @kernel.Constr raise {
  constr_of_ref("micromega.Psatz.PsatzIn")
}

///|
/// [rocq_PsatzSquare]
fn rocq_PsatzSquare() -> @kernel.Constr raise {
  constr_of_ref("micromega.Psatz.PsatzSquare")
}

///|
/// [rocq_PsatzMulE]
fn rocq_PsatzMulE() -> @kernel.Constr raise {
  constr_of_ref("micromega.Psatz.PsatzMulE")
}

///|
/// [rocq_PsatzMultC]
fn rocq_PsatzMultC() -> @kernel.Constr raise {
  constr_of_ref("micromega.Psatz.PsatzMulC")
}

///|
/// [rocq_PsatzAdd]
fn rocq_PsatzAdd() -> @kernel.Constr raise {
  constr_of_ref("micromega.Psatz.PsatzAdd")
}

///|
/// [rocq_PsatzC]
fn rocq_PsatzC() -> @kernel.Constr raise {
  constr_of_ref("micromega.Psatz.PsatzC")
}

///|
/// [rocq_PsatzZ]
fn rocq_PsatzZ() -> @kernel.Constr raise {
  constr_of_ref("micromega.Psatz.PsatzZ")
}

///|
/// [rocq_DeclaredConstant]
fn rocq_DeclaredConstant() -> @kernel.Constr raise {
  constr_of_ref("micromega.DeclaredConstant.type")
}

///|
/// [rocq_TT]
fn rocq_TT() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.TT")
}

///|
/// [rocq_FF]
fn rocq_FF() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.FF")
}

///|
/// [rocq_AND]
fn rocq_AND() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.AND")
}

///|
/// [rocq_OR]
fn rocq_OR() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.OR")
}

///|
/// [rocq_NOT]
fn rocq_NOT() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.NOT")
}

///|
/// [rocq_Atom]
fn rocq_Atom() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.A")
}

///|
/// [rocq_X]
fn rocq_X() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.X")
}

///|
/// [rocq_IMPL]
fn rocq_IMPL() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.IMPL")
}

///|
/// [rocq_IFF]
fn rocq_IFF() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.IFF")
}

///|
/// [rocq_EQ]
fn rocq_EQ() -> @kernel.Constr raise {
  constr_of_ref("micromega.GFormula.EQ")
}

///|
/// [rocq_Formula]
fn rocq_Formula() -> @kernel.Constr raise {
  constr_of_ref("micromega.BFormula.type")
}

///|
/// [rocq_eKind]
fn rocq_eKind() -> @kernel.Constr raise {
  constr_of_ref("micromega.eKind")
}

///|
/// [rocq_QWitness]
fn rocq_QWitness() -> @kernel.Constr raise {
  constr_of_ref("micromega.QWitness.type")
}

///|
/// [rocq_Build]
fn rocq_Build() -> @kernel.Constr raise {
  constr_of_ref("micromega.Formula.Build_Formula")
}

///|
/// [rocq_Cstr]
fn rocq_Cstr() -> @kernel.Constr raise {
  constr_of_ref("micromega.Formula.type")
}

///|
/// [rocq_Branch]
fn rocq_Branch() -> @kernel.Constr raise {
  constr_of_ref("micromega.VarMap.Branch")
}

///|
/// [rocq_Elt]
fn rocq_Elt() -> @kernel.Constr raise {
  constr_of_ref("micromega.VarMap.Elt")
}

///|
/// [rocq_Empty]
fn rocq_Empty() -> @kernel.Constr raise {
  constr_of_ref("micromega.VarMap.Empty")
}

///|
/// [rocq_VarMap]
fn rocq_VarMap() -> @kernel.Constr raise {
  constr_of_ref("micromega.VarMap.type")
}

///|
/// [rocq_N0]
fn rocq_N0() -> @kernel.Constr raise {
  constr_of_ref("num.N.N0")
}

///|
/// [rocq_C0]
fn rocq_C0() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.C0")
}

///|
/// [rocq_C1]
fn rocq_C1() -> @kernel.Constr raise {
  constr_of_ref("micromega.Rcst.C1")
}

///|
/// [rocq_R0]
fn rocq_R0() -> @kernel.Constr raise {
  constr_of_ref("reals.R.R0")
}

///|
/// [rocq_R1]
fn rocq_R1() -> @kernel.Constr raise {
  constr_of_ref("reals.R.R1")
}
