// Port of plugins/ltac2/tac2expr.mli: the Ltac2 syntax trees (types only).
//
// Conventions of the package (plugins/ltac2, dune library [ltac2_plugin]):
// * Every upstream module [tac2foo.ml] is [tac2foo.mbt] (split into
//   [tac2foo_part2.mbt], ... when large); [g_ltac2.mlg] is next to the
//   generated [g_ltac2.mbt].
// * Public functions keep their OCaml names. When two modules export the
//   same name, the later module in link order prefixes it with its module
//   name: [Tac2quote.of_int] is [quote_of_int], [Tac2typing_env.unify] is
//   [typing_env_unify], [Tac2tactics.apply] is [tactics_apply], ...
//   Private top-level items of [tac2foo.mbt] are prefixed [t2foo_]
//   ([t2print_], [t2intern_], [t2core_], ...).
// * OCaml lists are [@list.List]s, arrays are [Array]s; OCaml [int] is
//   [Int] (32 bits, as in the rest of the port); [Id.t] is [String].
//   Ltac2 strings ([Bytes.t]) are [FixedArray[Byte]] (mutable).
// * [KerName.Map]s are [@sorted_map.SortedMap[@kernel.KerName, _]] (the HMap
//   order of [KerName], see PORTING.md, "Orders").
// * Constructors that would clash with MoonBit builtins or other
//   constructors of the package are prefixed: [PartialPat.r]'s are [PP*].
// * [CTacExt : ('a, _) Tac2dyn.Arg.tag * 'a] is [CTacExt(RawExt)],
//   [GTacExt] / [FrExtn] carry a [GlbExt] (tac2dyn.mbt).
// * [tacsyn] (an abstract type equated with [Tac2syn.TacSyn.t] through
//   [Obj.magic]) is directly [TacSyn], defined in tac2syn.mbt.

///|
pub type MutableFlag = Bool

///|
pub type RecFlag = Bool

///|
pub type RedefFlag = Bool

///|
pub type Lid = String

///|
pub type Uid = String

///|
pub type LtacConstant = @kernel.KerName

///|
pub type LtacAbbrev = @kernel.KerName

///|
pub type LtacNotation = @kernel.KerName

///|
pub type LtacConstructor = @kernel.KerName

///|
pub type LtacProjection = @kernel.KerName

///|
pub type TypeConstant = @kernel.KerName

///|
/// [tacref]
#derive(Eq, Debug)
pub(all) enum Tacref {
  TacConstant(@kernel.KerName)
  TacAbbrev(@kernel.KerName)
}

///|
/// ['a or_relid]
#derive(Eq)
pub(all) enum OrRelid[A] {
  RelId(@library.Qualid)
  AbsKn(A)
}

// Misc ----------------------------------------------------------------------

///|
/// [ml_tactic_name]
#derive(Eq, Hash, Debug)
pub(all) struct MlTacticName {
  mltac_plugin : String
  mltac_tactic : String
}

///|
/// ['a or_tuple]
#derive(Eq, Debug)
pub(all) enum OrTuple[A] {
  Tuple(Int32)
  Other(A)
}

// Type syntax ---------------------------------------------------------------

///|
/// [raw_typexpr_r]
pub(all) enum RawTypexprR {
  CTypVar(@kernel.Name)
  CTypArrow(RawTypexpr, RawTypexpr)
  CTypRef(OrRelid[OrTuple[@kernel.KerName]], @list.List[RawTypexpr])
}

///|
/// [raw_typexpr]
pub type RawTypexpr = @lib.CAst[RawTypexprR]

///|
/// [raw_typedef]
pub(all) enum RawTypedef {
  CTydDef(RawTypexpr?)
  CTydAlg(
    @list.List[(@vernac.VernacFlags, @vernac.Lident, @list.List[RawTypexpr])],
  )
  CTydRec(@list.List[(String, Bool, RawTypexpr)])
  CTydOpn
}

///|
/// ['a glb_typexpr]
#derive(Eq, Debug)
pub(all) enum GlbTypexpr[A] {
  GTypVar(A)
  GTypArrow(GlbTypexpr[A], GlbTypexpr[A])
  GTypRef(OrTuple[@kernel.KerName], @list.List[GlbTypexpr[A]])
}

///|
/// [glb_alg_type]
pub(all) struct GlbAlgType {
  /// Constructors of the algebraic type
  galg_constructors : @list.List[
    (@lib.UserWarn?, String, @list.List[GlbTypexpr[Int32]]),
  ]
  /// Number of constant constructors
  galg_nconst : Int32
  /// Number of non-constant constructors
  galg_nnonconst : Int32
}

///|
/// [glb_typedef]
pub(all) enum GlbTypedef {
  GTydDef(GlbTypexpr[Int32]?)
  GTydAlg(GlbAlgType)
  GTydRec(@list.List[(String, Bool, GlbTypexpr[Int32])])
  GTydOpn
}

///|
/// [type_scheme]
pub type TypeScheme = (Int32, GlbTypexpr[Int32])

///|
/// [raw_quant_typedef]
pub type RawQuantTypedef = (@list.List[@vernac.Lident], RawTypedef)

///|
/// [glb_quant_typedef]
pub type GlbQuantTypedef = (Int32, GlbTypedef)

// Term syntax ---------------------------------------------------------------

///|
/// [atom]
#derive(Eq, Compare, Debug)
pub(all) enum Atom {
  AtmInt(Int32)
  AtmStr(String)
}

///|
/// [ctor_indx]
#derive(Eq, Debug)
pub(all) enum CtorIndx {
  Closed(Int32)
  Open(@kernel.KerName)
}

///|
/// [ctor_data_for_patterns]
#derive(Eq, Debug)
pub(all) struct CtorDataForPatterns {
  /// [None] means [Tuple cnargs] and [cindx = Closed 0]
  ctyp : @kernel.KerName?
  cnargs : Int32
  cindx : CtorIndx
}

///|
/// [glb_pat]
pub(all) enum GlbPat {
  GPatVar(@kernel.Name)
  GPatAtm(Atom)
  GPatRef(CtorDataForPatterns, @list.List[GlbPat])
  GPatOr(@list.List[GlbPat])
  GPatAs(GlbPat, String)
}

///|
/// [PartialPat.r]
pub(all) enum PartialPatR {
  PPVar(@kernel.Name)
  PPAtom(Atom)
  PPRef(CtorDataForPatterns, @list.List[PartialPat])
  PPOr(@list.List[PartialPat])
  PPAs(PartialPat, String)
  PPExtension(example~ : Atom?)
}

///|
/// [PartialPat.t]
pub type PartialPat = @lib.CAst[PartialPatR]

///|
/// [case_info]
pub type CaseInfo = OrTuple[@kernel.KerName]

///|
/// ['a open_match]
pub(all) struct OpenMatch[A] {
  opn_match : A
  /// Invariant: should not be empty
  opn_branch : @sorted_map.SortedMap[
    @kernel.KerName,
    (@kernel.Name, Array[@kernel.Name], A),
  ]
  opn_default : (@kernel.Name, A)
}

///|
/// [glb_tacexpr]
pub(all) enum GlbTacexpr {
  GTacAtm(Atom)
  GTacVar(String)
  GTacRef(@kernel.KerName)
  GTacFun(@list.List[@kernel.Name], GlbTacexpr)
  GTacApp(GlbTacexpr, @list.List[GlbTacexpr])
  GTacLet(Bool, @list.List[(@kernel.Name, GlbTacexpr)], GlbTacexpr)
  GTacCst(CaseInfo, Int32, @list.List[GlbTacexpr])
  GTacCse(
    GlbTacexpr,
    CaseInfo,
    Array[GlbTacexpr],
    Array[(Array[@kernel.Name], GlbTacexpr)],
  )
  GTacPrj(@kernel.KerName, GlbTacexpr, Int32)
  GTacSet(@kernel.KerName, GlbTacexpr, Int32, GlbTacexpr)
  GTacOpn(@kernel.KerName, @list.List[GlbTacexpr])
  GTacWth(OpenMatch[GlbTacexpr])
  GTacFullMatch(GlbTacexpr, @list.List[(GlbPat, GlbTacexpr)])
  GTacExt(GlbExt)
  GTacPrm(MlTacticName)
}

///|
/// [raw_patexpr_r]
pub(all) enum RawPatexprR {
  CPatVar(@kernel.Name)
  CPatAtm(Atom)
  CPatRef(OrRelid[OrTuple[@kernel.KerName]], @list.List[RawPatexpr])
  CPatRecord(@list.List[(OrRelid[@kernel.KerName], RawPatexpr)])
  CPatCnv(RawPatexpr, RawTypexpr)
  CPatOr(@list.List[RawPatexpr])
  CPatAs(RawPatexpr, @vernac.Lident)
}

///|
/// [raw_patexpr]
pub type RawPatexpr = @lib.CAst[RawPatexprR]

///|
/// [raw_tacexpr_r]
pub(all) enum RawTacexprR {
  CTacAtm(Atom)
  CTacRef(OrRelid[Tacref])
  CTacCst(OrRelid[OrTuple[@kernel.KerName]])
  CTacFun(@list.List[RawPatexpr], RawTacexpr)
  CTacApp(RawTacexpr, @list.List[RawTacexpr])
  CTacSyn(TacSyn)
  CTacLet(Bool, @list.List[(RawPatexpr, RawTacexpr)], RawTacexpr)
  CTacCnv(RawTacexpr, RawTypexpr)
  CTacSeq(RawTacexpr, RawTacexpr)
  CTacIft(RawTacexpr, RawTacexpr, RawTacexpr)
  CTacCse(RawTacexpr, @list.List[RawTaccase])
  CTacRec(RawTacexpr?, RawRecexpr)
  CTacPrj(RawTacexpr, OrRelid[@kernel.KerName])
  CTacSet(RawTacexpr, OrRelid[@kernel.KerName], RawTacexpr)
  CTacExt(RawExt)
  /// [CTacGlb] is essentially an expanded typed notation. Arguments bound
  /// with Anonymous have no type constraint.
  CTacGlb(
    Int32,
    @list.List[(@kernel.Name, RawTacexpr, GlbTypexpr[Int32]?)],
    GlbTacexpr,
    GlbTypexpr[Int32],
  )
}

///|
/// [raw_tacexpr]
pub type RawTacexpr = @lib.CAst[RawTacexprR]

///|
/// [raw_taccase]
pub type RawTaccase = (RawPatexpr, RawTacexpr)

///|
/// [raw_recexpr]
pub type RawRecexpr = @list.List[(OrRelid[@kernel.KerName], RawTacexpr)]

// Parsing & Printing --------------------------------------------------------

///|
/// [exp_level]
#derive(Eq, Compare, Debug)
pub(all) enum ExpLevel {
  E5
  E4
  E3
  E2
  E1
  E0
}

///|
/// [sexpr]
pub(all) enum Sexpr {
  SexprStr(@lib.CAst[String])
  SexprInt(@lib.CAst[Int32])
  SexprRec(@lib.Loc?, @lib.CAst[@library.Qualid?], @list.List[Sexpr])
}

// Toplevel statements -------------------------------------------------------

///|
/// [strexpr]
pub(all) enum Strexpr {
  /// Term definition
  StrVal(Bool, Bool, @list.List[(@vernac.Lname, RawTacexpr)])
  /// Type definition
  StrTyp(Bool, @list.List[(@library.Qualid, Bool, RawQuantTypedef)])
  /// External definition
  StrPrm(@vernac.Lident, RawTypexpr, MlTacticName)
  /// Redefinition of mutable globals
  StrMut(@library.Qualid, @vernac.Lident?, RawTacexpr)
}

///|
/// [frame]
pub(all) enum Frame {
  FrLtac(@kernel.KerName)
  FrAnon(GlbTacexpr)
  FrPrim(MlTacticName)
  FrExtn(GlbExt)
}

///|
/// [backtrace]
pub type Backtrace = @list.List[Frame]
