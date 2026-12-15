// Port of kernel/declarations.mli (constants, inductives, rewrite rules).
// Module declarations are in mod_declarations.mbt.

///|
/// Declarations.template_universes
#derive(Eq, Debug)
pub(all) struct TemplateUniverses {
  template_param_arguments : Array[Sort?]
  template_concl : Sort
  template_context : AbstractContext
  template_defaults : Instance
}

///|
/// Opaqueproof.opaque: the body of an opaque constant, possibly not loaded.
/// [handle] is the library and the handle of the proof in that library's
/// opaque table ([Opaqueproof.repr]'s [DirPath.t * int]), set when the
/// proof is pushed in the opaque table of [Safe_typing] and kept by
/// discharge and substitution, as upstream's [Indirect] keeps them.
/// [repr] says where the body is (see [OpaqueRepr]): use
/// [OpaqueProof::force] (or [local_body] for a proof of the current
/// library), not [repr], to read it.
#derive(Debug)
pub(all) struct OpaqueProof {
  mut repr : OpaqueRepr
  mut private_univs : (
    @sorted_set.SortedSet[Level],
    @sorted_set.SortedSet[UnivConstraint],
  )
  mut handle : (DirPath, Int32)?
}

///|
/// Where the body of an [OpaqueProof] is. Upstream's [Indirect (substs,
/// discharge, handle)] fetches the proof from the opaque table of its
/// library and applies the delayed discharge and substitutions when it is
/// forced; here discharge is eager, and so are the bodies of the current
/// library.
#derive(Debug)
pub(all) enum OpaqueRepr {
  /// The body, in memory ([None]: a proof of the current library not
  /// computed yet). The flag is set when the body is the entry [handle] of
  /// the current library's opaque table (the record created with the
  /// handle, neither discharged nor substituted), which a compiled library
  /// stores as [Indirect([])] (its proof is in the "opaques" segment).
  Here(Constr?, Bool)
  /// Upstream's [Indirect (substs, _, handle)] for a proof of a loaded
  /// library: the entry [handle] of that library's opaque table (loaded on
  /// demand) with the substitutions [substs] (most recent first) applied.
  Indirect(@list.List[Substitution])
  /// The substitutions [substs] (most recent first, applied on demand) of
  /// the body of a [Here] proof (the delayed substitution of
  /// [Opaqueproof.subst_opaque]).
  Delayed(@list.List[Substitution], OpaqueProof)
}

///|
/// A proof whose body is [body] (not in an opaque table).
pub fn OpaqueProof::make(
  body : Constr?,
  private_univs : (
    @sorted_set.SortedSet[Level],
    @sorted_set.SortedSet[UnivConstraint],
  ),
  handle : (DirPath, Int32)?,
) -> OpaqueProof {
  { repr: Here(body, false), private_univs, handle, }
}

///|
/// The body of a proof whose body is in memory ([Here] or [Delayed]): the
/// proofs of the current library. A proof of a loaded library ([Indirect])
/// is an anomaly (use [force]).
pub fn OpaqueProof::local_body(self : OpaqueProof) -> Constr? {
  match self.repr {
    Here(b, _) => b
    Delayed(substs, base) =>
      match base.local_body() {
        None => None
        Some(c) => Some(subst_mps_list(substs.to_array(), c))
      }
    Indirect(_) => abort("OpaqueProof::local_body: proof of a loaded library")
  }
}

///|
/// [Opaqueproof.force_proof]: the body of the proof, [fetch(dp, i)] giving
/// the entry [i] of the opaque table of the loaded library [dp] (upstream's
/// indirect accessor).
pub fn OpaqueProof::force(
  self : OpaqueProof,
  fetch : (DirPath, Int32) -> Constr? raise,
) -> Constr? raise {
  match self.repr {
    Here(_, _) | Delayed(_, _) => self.local_body()
    Indirect(substs) =>
      match self.handle {
        None => abort("OpaqueProof::force: indirect proof without a handle")
        Some((dp, i)) =>
          match fetch(dp, i) {
            None => None
            Some(c) =>
              if substs.is_empty() {
                Some(c)
              } else {
                Some(subst_mps_list(substs.to_array(), c))
              }
          }
      }
  }
}

///|
/// The private universes of the proof (those of its base proof for a
/// [Delayed] one, which [fill_opaque] may set after the substitution;
/// upstream keeps them with the body, in the opaque table).
pub fn OpaqueProof::get_private_univs(
  self : OpaqueProof,
) -> (@sorted_set.SortedSet[Level], @sorted_set.SortedSet[UnivConstraint]) {
  match self.repr {
    Delayed(_, base) => base.get_private_univs()
    Here(_, _) | Indirect(_) => self.private_univs
  }
}

///|
/// Whether the body of the proof is known to be computed (a proof of a
/// loaded library is).
pub fn OpaqueProof::has_body(self : OpaqueProof) -> Bool {
  match self.repr {
    Here(b, _) => b is Some(_)
    Delayed(_, base) => base.has_body()
    Indirect(_) => true
  }
}

///|
pub impl Eq for OpaqueProof with fn equal(a, b) {
  physical_equal(a, b)
}

///|
/// Declarations.constant_def
#derive(Eq, Debug)
pub(all) enum ConstantDef {
  Undef(Int32?)
  Def(Constr)
  OpaqueDef(OpaqueProof)
  Primitive(CPrimitive)
  /// Symbol(unfold_fix)
  Symbol(Bool)
}

///|
/// Declarations.universes
#derive(Eq, Debug)
pub(all) enum Universes {
  Monomorphic
  Polymorphic(AbstractContext)
}

///|
/// Declarations.typing_flags
#derive(Eq, Debug)
pub(all) struct TypingFlags {
  check_guarded : Bool
  check_positive : Bool
  check_universes : Bool
  check_eliminations : Bool
  conv_oracle : Oracle
  share_reduction : Bool
  unfold_dep_heuristic : Bool
  unfold_height_heuristic : Bool
  enable_VM : Bool
  enable_native_compiler : Bool
  indices_matter : Bool
  impredicative_set : Bool
  sprop_allowed : Bool
  allow_uip : Bool
}

///|
/// Declareops.safe_flags
pub fn safe_flags(oracle : Oracle) -> TypingFlags {
  {
    check_guarded: true,
    check_positive: true,
    check_universes: true,
    check_eliminations: true,
    conv_oracle: oracle,
    share_reduction: true,
    unfold_dep_heuristic: false,
    unfold_height_heuristic: false,
    enable_VM: true,
    enable_native_compiler: true,
    indices_matter: true,
    impredicative_set: false,
    sprop_allowed: true,
    allow_uip: false,
  }
}

///|
/// Declarations.constant_body
#derive(Eq, Debug)
pub(all) struct ConstantBody {
  const_hyps : NamedContext
  const_univ_hyps : Instance
  const_aliasing : KerName?
  const_body : ConstantDef
  const_type : Constr
  const_relevance : Relevance
  const_universes : Universes
  const_inline_code : Bool
  const_typing_flags : TypingFlags
  const_def_height : Int32?
}

///|
/// Declarations.recarg_type
#derive(Eq, Debug)
pub(all) enum RecargType {
  RecArgInd(Inductive)
  RecArgPrim(Constant)
}

///|
/// Declarations.recarg
#derive(Eq, Debug)
pub(all) enum Recarg {
  Norec
  Mrec(RecargType)
}

///|
pub type WfPaths = Rtree[Recarg]

///|
/// Declarations.has_eta
#derive(Eq, Debug)
pub(all) enum HasEta {
  AlwaysEta
  MaybeEta
  NoEta
}

///|
/// Declarations.record_info
#derive(Eq, Debug)
pub(all) enum RecordInfo {
  NotRecord
  FakeRecord
  PrimRecord(
    id~ : String,
    projections~ : Array[String],
    relevances~ : Array[Relevance],
    tys~ : Array[Constr],
    has_eta~ : HasEta,
  )
}

///|
/// Declarations.squash_info
#derive(Eq, Debug)
pub(all) enum SquashInfo {
  AlwaysSquashed
  SometimesSquashed(@sorted_set.SortedSet[Quality])
}

///|
/// Declarations.one_inductive_body
#derive(Eq, Debug)
pub(all) struct OneInductiveBody {
  mind_typename : String
  mind_arity_ctxt : RelContext
  mind_sort : Sort
  mind_user_arity : Constr
  mind_record : RecordInfo
  mind_consnames : Array[String]
  mind_user_lc : Array[Constr]
  mind_nrealargs : Int32
  mind_nrealdecls : Int32
  mind_squashed : SquashInfo?
  mind_nf_lc : Array[(RelContext, Constr)]
  mind_consnrealargs : Array[Int32]
  mind_consnrealdecls : Array[Int32]
  mind_recargs : WfPaths
  mind_automaton : Automaton[Recarg]
  mind_relevance : Relevance
  mind_relies_on_indices_not_mattering : Bool
  mind_nb_constant : Int32
  mind_nb_args : Int32
}

///|
/// Declarations.recursivity_kind
#derive(Eq, Debug)
pub(all) enum RecursivityKind {
  Finite
  CoFinite
  BiFinite
}

///|
/// Declarations.mutual_inductive_body
#derive(Eq, Debug)
pub(all) struct MutualInductiveBody {
  mind_aliasing : KerName?
  mind_packets : Array[OneInductiveBody]
  mind_finite : RecursivityKind
  mind_hyps : NamedContext
  mind_univ_hyps : Instance
  mind_nparams : Int32
  mind_nparams_rec : Int32
  mind_params_ctxt : RelContext
  mind_universes : Universes
  mind_template : TemplateUniverses?
  mind_variance : Array[Variance]?
  mind_sec_variance : Array[Variance]?
  mind_private : Bool?
  mind_typing_flags : TypingFlags
}

///|
/// Declarations.mind_specif
pub type MindSpecif = (MutualInductiveBody, OneInductiveBody)

///|
// ------------------------------------------------------------------------
// Rewrite rules
// ------------------------------------------------------------------------

///|
/// Sorts.Quality.pattern
#derive(Eq, Debug)
pub(all) enum QualityPattern {
  PQVar(Int32?)
  PQConstant(QConst)
  PQGlobal(QGlobal)
}

///|
/// UVars.Instance.mask
#derive(Eq, Debug)
pub(all) struct InstanceMask {
  quals : Array[QualityPattern]
  univs : Array[Int32?]
}

///|
/// Sorts.pattern
#derive(Eq, Debug)
pub(all) enum SortPattern {
  PSProp
  PSSProp
  PSSet
  PSType(Int32?)
  PSGlobal(QGlobal, Int32?)
  PSQSort(Int32?, Int32?)
}

///|
/// Declarations.head_pattern
#derive(Eq, Debug)
pub(all) enum HeadPattern {
  PHRel(Int32)
  PHSort(SortPattern)
  PHSymbol(Constant, InstanceMask)
  PHInd(Inductive, InstanceMask)
  PHConstr(Constructor, InstanceMask)
  PHInt(Int64)
  PHFloat(Double)
  PHString(Bytes)
  PHLambda(Array[PatternArgument], HeadElimination)
  PHProd(Array[PatternArgument], PatternArgument)
}

///|
/// Declarations.pattern_elimination
#derive(Eq, Debug)
pub(all) enum PatternElimination {
  PEApp(Array[PatternArgument])
  PECase(Inductive, PatternArgument, Array[PatternArgument])
  PEProj(ProjRepr)
}

///|
#derive(Eq, Debug)
pub(all) struct HeadElimination {
  head : HeadPattern
  elims : Array[PatternElimination]
}

///|
/// Declarations.pattern_argument
#derive(Eq, Debug)
pub(all) enum PatternArgument {
  EHole(Int32)
  EHoleIgnored
  ERigid(HeadElimination)
}

///|
/// Declarations.machine_rewrite_rule
#derive(Eq, Debug)
pub(all) struct MachineRewriteRule {
  nvars : (Int32, Int32, Int32)
  auctx : AbstractContext
  lhs_pat : (InstanceMask, Array[PatternElimination])
  rhs : Constr
  test_ : (NamedContext, Constr, Constr)
}

///|
/// Declarations.rewrite_rules_body
#derive(Eq, Debug)
pub(all) struct RewriteRulesBody {
  rewrules_rules : Array[(Constant, MachineRewriteRule)]
}
