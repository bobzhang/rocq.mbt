// Port of plugins/micromega/micromega.ml (+ micromega.mli): the code
// extracted from Stdlib's micromega theories (test-suite/output/MExtraction.v
// of the Stdlib), ported mechanically. Each OCaml definition has a MoonBit
// counterpart with the same structure (same matches, same recursion, same
// argument order).
//
// Naming:
// - Types are capitalised: [unit0] is [Unit0], [nat] is [Nat], [sum] is
//   [Sum], [comparison] is [Comparison], [positive] is [Positive], [n] is
//   [N], [z] is [Z], [Pos.mask] (= [Coq_Pos.mask]) is [Mask], ['c pExpr] is
//   [PExpr[C]], ['c pol] is [Pol[C]], [kind] is [Kind], ['a trace] is
//   [Trace[A]], [gFormula] is [GFormula[TA, TX, AA, AF]], [op1] is [Op1],
//   ['c psatz] is [Psatz[C]], [op2] is [Op2], ['t formula] is
//   [Formula[T]], [q] is [Q], ['a t] (the variable maps of VarMap) is
//   [VarMap[A]], [zArithProof] is [ZArithProof], [rcst] is [Rcst],
//   [to_constrT] is [ToConstrT[Term, Annot, TX]]. Type abbreviations
//   ([clause], [cnf], [tFormula], [polC], [nFormula], [bFormula],
//   [zWitness], [qWitness], [rWitness]) are [pub type] aliases with
//   capitalised names. OCaml lists are [@list.List]s.
// - [__] (= [Obj.t], used for [rtyp] and [eKind], phantom parameters of
//   [bFormula] and [tauto_checker]) is the opaque [Obj].
// - The functions of the extracted modules [Coq_Pos] (with [Coq__1.add],
//   the addition of [nat], which is the top-level [add]), [N] and [Z] are
//   methods of the types [Positive], [N] and [Z]: [Coq_Pos.add] is
//   [Positive::add], [Z.pos_sub] is [Z::pos_sub], [N.of_nat] is
//   [N::of_nat]. Top-level functions keep their names in snake_case
//   ([mkPinj] is [mk_pinj], [eval_Psatz] is [eval_psatz], [zTautoChecker]
//   is [z_tauto_checker], [qnormalise] is [qnormalise]).
// - Constructors keep their names.

///|
/// [__] ([Obj.t]): the extracted type of the erased types [rtyp] and
/// [eKind]. No value of these types is ever built by the plugin.
pub(all) enum Obj {
  Obj
}

///|
/// [unit0]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Unit0 {
  Tt
}

///|
/// [nat]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Nat {
  O
  S(Nat)
}

///|
/// [sum]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Sum[A, B] {
  Inl(A)
  Inr(B)
}

///|
/// [comparison]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Comparison {
  Eq
  Lt
  Gt
}

///|
/// [positive]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Positive {
  XI(Positive)
  XO(Positive)
  XH
}

///|
/// [n]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum N {
  N0
  Npos(Positive)
}

///|
/// [z]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Z {
  Z0
  Zpos(Positive)
  Zneg(Positive)
}

///|
/// [Pos.mask] (= [Coq_Pos.mask])
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Mask {
  IsNul
  IsPos(Positive)
  IsNeg
}

///|
/// ['c pExpr]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum PExpr[C] {
  PEc(C)
  PEX(Positive)
  PEadd(PExpr[C], PExpr[C])
  PEsub(PExpr[C], PExpr[C])
  PEmul(PExpr[C], PExpr[C])
  PEopp(PExpr[C])
  PEpow(PExpr[C], N)
}

///|
/// ['c pol]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Pol[C] {
  Pc(C)
  Pinj(Positive, Pol[C])
  PX(Pol[C], Positive, Pol[C])
}

///|
/// [kind]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Kind {
  IsProp
  IsBool
}

///|
/// ['a trace]
#derive(Eq, Debug)
pub(all) enum Trace[A] {
  Null
  Push(A, Trace[A])
  Merge(Trace[A], Trace[A])
}

///|
/// [('tA, 'tX, 'aA, 'aF) gFormula]
#derive(Eq, Debug)
pub(all) enum GFormula[TA, TX, AA, AF] {
  TT(Kind)
  FF(Kind)
  X(Kind, TX)
  A(Kind, TA, AA)
  AND(Kind, GFormula[TA, TX, AA, AF], GFormula[TA, TX, AA, AF])
  OR(Kind, GFormula[TA, TX, AA, AF], GFormula[TA, TX, AA, AF])
  NOT(Kind, GFormula[TA, TX, AA, AF])
  IMPL(Kind, GFormula[TA, TX, AA, AF], AF?, GFormula[TA, TX, AA, AF])
  IFF(Kind, GFormula[TA, TX, AA, AF], GFormula[TA, TX, AA, AF])
  EQ(GFormula[TA, TX, AA, AF], GFormula[TA, TX, AA, AF])
}

///|
/// [rtyp]
pub type Rtyp = Obj

///|
/// [eKind]
pub type EKind = Obj

///|
/// ['a bFormula]
pub type BFormula[A] = GFormula[A, EKind, Unit0, Unit0]

///|
/// [('x, 'annot) clause]
pub type Clause[X, Annot] = @list.List[(X, Annot)]

///|
/// [('x, 'annot) cnf]
pub type Cnf[X, Annot] = @list.List[@list.List[(X, Annot)]]

///|
/// [('term, 'annot, 'tX, 'aF) tFormula] (note the order of the parameters)
pub type TFormula[Term, Annot, TX, AF] = GFormula[Term, TX, Annot, AF]

///|
/// [('term, 'annot, 'tX) to_constrT]
pub(all) struct ToConstrT[Term, Annot, TX] {
  mkTT : (Kind) -> TX
  mkFF : (Kind) -> TX
  mkA : (Kind, Term, Annot) -> TX
  mkAND : (Kind, TX, TX) -> TX
  mkOR : (Kind, TX, TX) -> TX
  mkIMPL : (Kind, TX, TX) -> TX
  mkIFF : (Kind, TX, TX) -> TX
  mkNOT : (Kind, TX) -> TX
  mkEQ : (TX, TX) -> TX
}

///|
/// ['c polC]
pub type PolC[C] = Pol[C]

///|
/// [op1]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Op1 {
  Equal
  NonEqual
  Strict
  NonStrict
}

///|
/// ['c nFormula]
pub type NFormula[C] = (Pol[C], Op1)

///|
/// ['c psatz]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Psatz[C] {
  PsatzLet(Psatz[C], Psatz[C])
  PsatzIn(Nat)
  PsatzSquare(Pol[C])
  PsatzMulC(Pol[C], Psatz[C])
  PsatzMulE(Psatz[C], Psatz[C])
  PsatzAdd(Psatz[C], Psatz[C])
  PsatzC(C)
  PsatzZ
}

///|
/// [op2]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Op2 {
  OpEq
  OpNEq
  OpLe
  OpGe
  OpLt
  OpGt
}

///|
/// ['t formula]
#derive(Eq, Compare, Hash, Debug)
pub(all) struct Formula[T] {
  flhs : PExpr[T]
  fop : Op2
  frhs : PExpr[T]
}

///|
/// [q]
#derive(Eq, Compare, Hash, Debug)
pub(all) struct Q {
  qnum : Z
  qden : Positive
}

///|
/// ['a t]: the variable maps of Stdlib's VarMap.
#derive(Eq, Debug)
pub(all) enum VarMap[A] {
  Empty
  Elt(A)
  Branch(VarMap[A], A, VarMap[A])
}

///|
/// [zWitness]
pub type ZWitness = Psatz[Z]

///|
/// [zArithProof]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum ZArithProof {
  DoneProof
  RatProof(Psatz[Z], ZArithProof)
  CutProof(Psatz[Z], ZArithProof)
  SplitProof(Pol[Z], ZArithProof, ZArithProof)
  EnumProof(Psatz[Z], Psatz[Z], @list.List[ZArithProof])
  ExProof(Positive, ZArithProof)
}

///|
/// [qWitness]
pub type QWitness = Psatz[Q]

///|
/// [rcst]
#derive(Eq, Compare, Hash, Debug)
pub(all) enum Rcst {
  C0
  C1
  CQ(Q)
  CZ(Z)
  CPlus(Rcst, Rcst)
  CMinus(Rcst, Rcst)
  CMult(Rcst, Rcst)
  CPow(Rcst, Sum[Z, Nat])
  CInv(Rcst)
  COpp(Rcst)
}

///|
/// [rWitness]
pub type RWitness = Psatz[Q]
