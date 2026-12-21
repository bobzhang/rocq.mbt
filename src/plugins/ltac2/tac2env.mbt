// Port of plugins/ltac2/tac2env.ml: the Ltac2 global environment.
//
// Deviations:
// * [Not_found] of the [interp_*] functions ([KerName.Map.find]) is
//   [@library.NotFound]; [get_compiled_global] returns an option.
// * The [assert] of [set_compiled_global] aborts.
// * [MLMap] (a plain [ref], not a summary, only [add]/[find]) is a builtin
//   [Map] keyed by the two strings of the name.
// * [DefTab = Nametab.EasyNoWarn(DefV)()] is [t2env_def_tab]
//   ([ImperativeNametab[Tacref]], [Tacref]'s [Compare] is [TacRef.compare]);
//   [CtorTab = Nametab.Easy(CtorV)()] is [t2env_ctor_tab]
//   ([WarnedNametab]); [TypTab], [ProjTab] are [t2env_typ_tab],
//   [t2env_proj_tab]. The nametab functions raise (the "Cannot mask the
//   absolute name" error of [push], [Not_found] of [locate], [to_path],
//   [shortest_qualid]).
// * [ml_object]'s [ml_intern] is polymorphic in ['r] upstream, so it can
//   only return closed types: here it returns a [GlbTypexpr[Int]] which must
//   not contain [GTypVar] (Tac2intern converts it). The table of ML objects
//   ([MLType = Tac2dyn.ArgMap(MLTypeObj)]) is a [Map] keyed by the tag id
//   whose entries are the erased objects [MlObjectAny] (on [RawExt] /
//   [GlbExt]); [interp_ml_object] returns the erased object, whose functions
//   abort on an ill-typed payload (impossible, as upstream's GADT).
//   The anomaly "Unknown object type" aborts.
// * Closures stored in records raise (the OCaml functions may raise).
// * [coq_prefix] (deprecated alias) is kept.

///|
/// [global_data]
pub(all) struct GlobalData {
  gdata_expr : GlbTacexpr
  gdata_type : (Int32, GlbTypexpr[Int32])
  gdata_mutable : Bool
  gdata_deprecation : @lib.Deprecation?
  gdata_mutation_history : @list.List[@kernel.ModPath]
}

///|
/// [constructor_data]
pub(all) struct ConstructorData {
  /// Type parameters
  cdata_prms : Int32
  /// Inductive definition to which the constructor pertains
  cdata_type : @kernel.KerName
  /// Types of the constructor arguments
  cdata_args : @list.List[GlbTypexpr[Int32]]
  /// Index of the constructor in the ADT. Numbering is duplicated between
  /// argumentless and argument-using constructors, e.g. in type ['a option]
  /// [None] and [Some] have both index 0. This field is empty whenever the
  /// constructor is a member of an open type.
  cdata_indx : Int32?
}

///|
/// [projection_data]
pub(all) struct ProjectionData {
  /// Type parameters
  pdata_prms : Int32
  /// Record definition to which the projection pertains
  pdata_type : @kernel.KerName
  /// Type of the projection
  pdata_ptyp : GlbTypexpr[Int32]
  /// Whether the field is mutable
  pdata_mutb : Bool
  /// Index of the projection
  pdata_indx : Int32
}

///|
/// [abbrev_data]
pub(all) struct AbbrevData {
  abbrev_prms : Int32
  abbrev_ty : GlbTypexpr[Int32]
  abbrev_body : GlbTacexpr
  abbrev_depr : @lib.Deprecation?
}

///|
/// [ltac_state]
priv struct LtacState {
  ltac_tactics : @sorted_map.SortedMap[@kernel.KerName, GlobalData]
  ltac_constructors : @sorted_map.SortedMap[@kernel.KerName, ConstructorData]
  ltac_projections : @sorted_map.SortedMap[@kernel.KerName, ProjectionData]
  ltac_types : @sorted_map.SortedMap[@kernel.KerName, (Int32, GlbTypedef)]
  ltac_abbrevs : @sorted_map.SortedMap[@kernel.KerName, AbbrevData]
}

///|
let t2env_empty_state : LtacState = {
  ltac_tactics: @sorted_map.SortedMap::empty(),
  ltac_constructors: @sorted_map.SortedMap::empty(),
  ltac_projections: @sorted_map.SortedMap::empty(),
  ltac_types: @sorted_map.SortedMap::empty(),
  ltac_abbrevs: @sorted_map.SortedMap::empty(),
}

///|
/// [compile_info]
pub(all) struct CompileInfo {
  source : String
}

///|
/// [ltac_state = Summary.ref empty_state ~name:"ltac2-state"]
let t2env_ltac_state : Ref[LtacState] = @library.Summary::ref_(
  name="ltac2-state",
  t2env_empty_state,
)

///|
/// [compiled_tacs = Summary.local_ref ~name:"ltac2-compiled-state" ...]
let t2env_compiled_tacs : Ref[
  @sorted_map.SortedMap[@kernel.KerName, (CompileInfo, Valexpr)],
] = @library.Summary::local_ref(
  name="ltac2-compiled-state",
  @sorted_map.SortedMap::empty(),
)

///|
/// [define_global kn e]
pub fn define_global(kn : @kernel.KerName, e : GlobalData) -> Unit {
  let state = t2env_ltac_state.val
  t2env_ltac_state.val = {
    ..state,
    ltac_tactics: state.ltac_tactics.insert(kn, e),
  }
}

///|
/// [interp_global kn]: raises [@library.NotFound].
pub fn interp_global(
  kn : @kernel.KerName,
) -> GlobalData raise @library.NotFound {
  match t2env_ltac_state.val.ltac_tactics.get(kn) {
    Some(data) => data
    None => raise @library.NotFound
  }
}

///|
/// [set_compiled_global kn info v]: raises [@library.NotFound] (from
/// [interp_global]) when [kn] is not a global.
pub fn set_compiled_global(
  kn : @kernel.KerName,
  info : CompileInfo,
  v : Valexpr,
) -> Unit raise @library.NotFound {
  let data = interp_global(kn)
  guard !data.gdata_mutable else {
    abort("Tac2env.set_compiled_global: assertion failed")
  }
  t2env_compiled_tacs.val = t2env_compiled_tacs.val.insert(kn, (info, v))
}

///|
/// [get_compiled_global kn]
pub fn get_compiled_global(kn : @kernel.KerName) -> (CompileInfo, Valexpr)? {
  t2env_compiled_tacs.val.get(kn)
}

///|
/// [globals ()]
pub fn globals() -> @sorted_map.SortedMap[@kernel.KerName, GlobalData] {
  t2env_ltac_state.val.ltac_tactics
}

///|
/// [define_constructor kn t]
pub fn define_constructor(kn : @kernel.KerName, t : ConstructorData) -> Unit {
  let state = t2env_ltac_state.val
  t2env_ltac_state.val = {
    ..state,
    ltac_constructors: state.ltac_constructors.insert(kn, t),
  }
}

///|
/// [interp_constructor kn]: raises [@library.NotFound].
pub fn interp_constructor(
  kn : @kernel.KerName,
) -> ConstructorData raise @library.NotFound {
  match t2env_ltac_state.val.ltac_constructors.get(kn) {
    Some(data) => data
    None => raise @library.NotFound
  }
}

///|
/// [find_all_constructors_in_type kn]
pub fn find_all_constructors_in_type(
  kn : @kernel.KerName,
) -> @sorted_map.SortedMap[@kernel.KerName, ConstructorData] {
  t2env_ltac_state.val.ltac_constructors.filter((_, data) => {
    kn == data.cdata_type
  })
}

///|
/// [define_projection kn t]
pub fn define_projection(kn : @kernel.KerName, t : ProjectionData) -> Unit {
  let state = t2env_ltac_state.val
  t2env_ltac_state.val = {
    ..state,
    ltac_projections: state.ltac_projections.insert(kn, t),
  }
}

///|
/// [interp_projection kn]: raises [@library.NotFound].
pub fn interp_projection(
  kn : @kernel.KerName,
) -> ProjectionData raise @library.NotFound {
  match t2env_ltac_state.val.ltac_projections.get(kn) {
    Some(data) => data
    None => raise @library.NotFound
  }
}

///|
/// [define_type kn e]
pub fn define_type(kn : @kernel.KerName, e : (Int32, GlbTypedef)) -> Unit {
  let state = t2env_ltac_state.val
  t2env_ltac_state.val = {
    ..state,
    ltac_types: state.ltac_types.insert(kn, e),
  }
}

///|
/// [interp_type kn]: raises [@library.NotFound].
pub fn interp_type(
  kn : @kernel.KerName,
) -> (Int32, GlbTypedef) raise @library.NotFound {
  match t2env_ltac_state.val.ltac_types.get(kn) {
    Some(data) => data
    None => raise @library.NotFound
  }
}

///|
/// [define_abbrev kn data]
pub fn define_abbrev(kn : @kernel.KerName, data : AbbrevData) -> Unit {
  let state = t2env_ltac_state.val
  t2env_ltac_state.val = {
    ..state,
    ltac_abbrevs: state.ltac_abbrevs.insert(kn, data),
  }
}

///|
/// [interp_abbrev kn]: raises [@library.NotFound].
pub fn interp_abbrev(
  kn : @kernel.KerName,
) -> AbbrevData raise @library.NotFound {
  match t2env_ltac_state.val.ltac_abbrevs.get(kn) {
    Some(data) => data
    None => raise @library.NotFound
  }
}

///|
/// [primitive_map = ref MLMap.empty]
let t2env_primitive_map : Map[(String, String), Valexpr] = Map([])

///|
/// [define_primitive name f]
pub fn define_primitive(name : MlTacticName, f : Valexpr) -> Unit {
  let f = match f {
    ValCls(f) => ValCls(annotate_closure(FrPrim(name), f))
    _ => f
  }
  t2env_primitive_map[(name.mltac_plugin, name.mltac_tactic)] = f
}

///|
/// [interp_primitive name]: raises [@library.NotFound].
pub fn interp_primitive(name : MlTacticName) -> Valexpr raise @library.NotFound {
  match t2env_primitive_map.get((name.mltac_plugin, name.mltac_tactic)) {
    Some(v) => v
    None => raise @library.NotFound
  }
}

// Name management -----------------------------------------------------------

///|
/// [TacRef.compare]
pub impl Compare for Tacref with fn compare(r1, r2) {
  match (r1, r2) {
    (TacConstant(c1), TacConstant(c2)) => @kernel.KerName::raw_compare(c1, c2)
    (TacAbbrev(c1), TacAbbrev(c2)) => @kernel.KerName::raw_compare(c1, c2)
    (TacConstant(_), TacAbbrev(_)) => -1
    (TacAbbrev(_), TacConstant(_)) => 1
  }
}

///|
/// [DefTab = Nametab.EasyNoWarn(DefV)()]
let t2env_def_tab : @library.ImperativeNametab[Tacref] = @library.ImperativeNametab::easy_no_warn(
  stage=Interp,
  summary_name="ltac2-deftab",
)

///|
/// [CtorTab = Nametab.Easy(CtorV)()]
let t2env_ctor_tab : @library.WarnedNametab[
  @kernel.KerName,
  @lib.UserWarnWithQf[@kernel.KerName],
] = @library.WarnedNametab::easy(
  stage=Interp,
  summary_name="ltac2-ctortab",
  object_name="Ltac2 constructor",
  warning_name_base="ltac2-constructor",
  debug_pr=kn => kn.to_string(),
)

///|
/// [TypTab = Nametab.EasyNoWarn(TypV)()]
let t2env_typ_tab : @library.ImperativeNametab[@kernel.KerName] = @library.ImperativeNametab::easy_no_warn(
  stage=Interp,
  summary_name="ltac2-typtab",
)

///|
/// [ProjTab = Nametab.EasyNoWarn(ProjV)()]
let t2env_proj_tab : @library.ImperativeNametab[@kernel.KerName] = @library.ImperativeNametab::easy_no_warn(
  stage=Interp,
  summary_name="ltac2-projtab",
)

///|
/// [push_ltac vis sp kn]
pub fn push_ltac(
  vis : @library.Visibility,
  sp : @library.FullPath,
  kn : Tacref,
) -> Unit raise {
  t2env_def_tab.push(vis, sp, kn)
}

///|
/// [locate_ltac qid]: raises [@library.NotFound].
pub fn locate_ltac(qid : @library.Qualid) -> Tacref raise {
  t2env_def_tab.locate(qid)
}

///|
/// [locate_extended_all_ltac qid]
pub fn locate_extended_all_ltac(qid : @library.Qualid) -> @list.List[Tacref] {
  @list.List::from_array(t2env_def_tab.locate_all(qid))
}

///|
/// [path_of_ltac kn]: raises [@library.NotFound].
pub fn path_of_ltac(kn : Tacref) -> @library.FullPath raise {
  t2env_def_tab.to_path(kn)
}

///|
/// [shortest_qualid_of_ltac ?loc ?force_short avoid kn]: raises
/// [@library.NotFound].
pub fn shortest_qualid_of_ltac(
  loc? : @lib.Loc,
  force_short~ : Bool = false,
  avoid : @sorted_set.SortedSet[String],
  kn : Tacref,
) -> @library.Qualid raise {
  t2env_def_tab.shortest_qualid(loc?, force_short~, avoid, kn)
}

///|
/// [push_constructor ?user_warns vis sp kn]
pub fn push_constructor(
  user_warns? : @lib.UserWarn,
  vis : @library.Visibility,
  sp : @library.FullPath,
  kn : @kernel.KerName,
) -> Unit raise {
  // XXX support qf
  let user_warns = user_warns.map(w => w.with_empty_qf())
  t2env_ctor_tab.push(wdata?=user_warns, vis, sp, kn)
}

///|
/// [locate_constructor qid]: raises [@library.NotFound].
pub fn locate_constructor(qid : @library.Qualid) -> @kernel.KerName raise {
  t2env_ctor_tab.locate(qid)
}

///|
/// [locate_extended_all_constructor qid]
pub fn locate_extended_all_constructor(
  qid : @library.Qualid,
) -> @list.List[@kernel.KerName] {
  @list.List::from_array(t2env_ctor_tab.nowarn_tab().locate_all(qid))
}

///|
/// [path_of_constructor kn]: raises [@library.NotFound].
pub fn path_of_constructor(kn : @kernel.KerName) -> @library.FullPath raise {
  t2env_ctor_tab.nowarn_tab().to_path(kn)
}

///|
/// [shortest_qualid_of_constructor kn]: raises [@library.NotFound].
pub fn shortest_qualid_of_constructor(
  kn : @kernel.KerName,
) -> @library.Qualid raise {
  t2env_ctor_tab.shortest_qualid(@sorted_set.SortedSet::empty(), kn)
}

///|
/// [push_type vis sp kn]
pub fn push_type(
  vis : @library.Visibility,
  sp : @library.FullPath,
  kn : @kernel.KerName,
) -> Unit raise {
  t2env_typ_tab.push(vis, sp, kn)
}

///|
/// [locate_type qid]: raises [@library.NotFound].
pub fn locate_type(qid : @library.Qualid) -> @kernel.KerName raise {
  t2env_typ_tab.locate(qid)
}

///|
/// [locate_extended_all_type qid]
pub fn locate_extended_all_type(
  qid : @library.Qualid,
) -> @list.List[@kernel.KerName] {
  @list.List::from_array(t2env_typ_tab.locate_all(qid))
}

///|
/// [path_of_type kn]: raises [@library.NotFound].
pub fn path_of_type(kn : @kernel.KerName) -> @library.FullPath raise {
  t2env_typ_tab.to_path(kn)
}

///|
/// [shortest_qualid_of_type ?loc kn]: raises [@library.NotFound].
pub fn shortest_qualid_of_type(
  loc? : @lib.Loc,
  kn : @kernel.KerName,
) -> @library.Qualid raise {
  t2env_typ_tab.shortest_qualid(loc?, @sorted_set.SortedSet::empty(), kn)
}

///|
/// [push_projection vis sp kn]
pub fn push_projection(
  vis : @library.Visibility,
  sp : @library.FullPath,
  kn : @kernel.KerName,
) -> Unit raise {
  t2env_proj_tab.push(vis, sp, kn)
}

///|
/// [locate_projection qid]: raises [@library.NotFound].
pub fn locate_projection(qid : @library.Qualid) -> @kernel.KerName raise {
  t2env_proj_tab.locate(qid)
}

///|
/// [locate_extended_all_projection qid]
pub fn locate_extended_all_projection(
  qid : @library.Qualid,
) -> @list.List[@kernel.KerName] {
  @list.List::from_array(t2env_proj_tab.locate_all(qid))
}

///|
/// [shortest_qualid_of_projection kn]: raises [@library.NotFound].
pub fn shortest_qualid_of_projection(
  kn : @kernel.KerName,
) -> @library.Qualid raise {
  t2env_proj_tab.shortest_qualid(@sorted_set.SortedSet::empty(), kn)
}

// ML objects ----------------------------------------------------------------

///|
/// ['a or_glb_tacexpr]
pub(all) enum OrGlbTacexpr[A] {
  GlbVal(A)
  GlbTacexpr(GlbTacexpr)
}

///|
/// [environment]
pub(all) struct Environment {
  env_ist : @sorted_map.SortedMap[String, Valexpr]
}

///|
/// [('a, 'b) ml_object]. [ml_intern] must return a closed type (no
/// [GTypVar]), see the header.
pub(all) struct MlObject[A, B] {
  ml_intern : (@interp.GlobSign, A) -> (OrGlbTacexpr[B], GlbTypexpr[Int32]) raise
  ml_subst : (@kernel.Substitution, B) -> B raise
  ml_interp : (Environment, B) -> @engine.Tactic[Valexpr] raise
  ml_print : (@kernel.Env, @engine.EvarMap, B) -> @lib.Pp raise
  ml_raw_print : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise
}

///|
/// An [ml_object] on erased payloads.
pub(all) struct MlObjectAny {
  ml_intern : (@interp.GlobSign, RawExt) -> (
    OrGlbTacexpr[GlbExt],
    GlbTypexpr[Int32],
  ) raise
  ml_subst : (@kernel.Substitution, GlbExt) -> GlbExt raise
  ml_interp : (Environment, GlbExt) -> @engine.Tactic[Valexpr] raise
  ml_print : (@kernel.Env, @engine.EvarMap, GlbExt) -> @lib.Pp raise
  ml_raw_print : (@kernel.Env, @engine.EvarMap, RawExt) -> @lib.Pp raise
}

///|
/// [ml_object_table]
let t2env_ml_object_table : Map[Int32, MlObjectAny] = Map([])

///|
fn[A, B] t2env_prj_raw(tag : ArgTag[A, B], x : RawExt) -> A {
  match x.prj(tag) {
    Some(v) => v
    None => abort("Tac2env: ill-typed raw payload of " + tag.repr())
  }
}

///|
fn[A, B] t2env_prj_glb(tag : ArgTag[A, B], x : GlbExt) -> B {
  match x.prj(tag) {
    Some(v) => v
    None => abort("Tac2env: ill-typed glob payload of " + tag.repr())
  }
}

///|
/// [define_ml_object t tpe]
pub fn[A, B] define_ml_object(tag : ArgTag[A, B], tpe : MlObject[A, B]) -> Unit {
  let obj : MlObjectAny = {
    ml_intern: (ist, x) => {
      let (res, ty) = (tpe.ml_intern)(ist, t2env_prj_raw(tag, x))
      let res = match res {
        GlbVal(b) => GlbVal(tag.inj_glb(b))
        GlbTacexpr(e) => GlbTacexpr(e)
      }
      (res, ty)
    },
    ml_subst: (s, x) => {
      // keep the sharing of [Tac2subst.subst_expr] ([arg' == arg])
      let b = t2env_prj_glb(tag, x)
      let b_ = (tpe.ml_subst)(s, b)
      if physical_equal(b_, b) {
        x
      } else {
        tag.inj_glb(b_)
      }
    },
    ml_interp: (ist, x) => (tpe.ml_interp)(ist, t2env_prj_glb(tag, x)),
    ml_print: (env, sigma, x) => {
      (tpe.ml_print)(env, sigma, t2env_prj_glb(tag, x))
    },
    ml_raw_print: (env, sigma, x) => {
      (tpe.ml_raw_print)(env, sigma, t2env_prj_raw(tag, x))
    },
  }
  t2env_ml_object_table[tag.id()] = obj
}

///|
/// [interp_ml_object t] on the tag id of an erased payload.
pub fn interp_ml_object_id(id : Int32, repr : String) -> MlObjectAny {
  match t2env_ml_object_table.get(id) {
    Some(obj) => obj
    None => abort("Anomaly: Unknown object type " + repr)
  }
}

///|
/// [interp_ml_object t]
pub fn[A, B] interp_ml_object(tag : ArgTag[A, B]) -> MlObjectAny {
  interp_ml_object_id(tag.id(), tag.repr())
}

// Absolute paths ------------------------------------------------------------

///|
/// [rocq_prefix]: path where primitive datatypes are defined in Ltac2 plugin.
pub let rocq_prefix : @kernel.ModPath = MPfile(
  @kernel.DirPath::make(["Ltac2", "Init"]),
)

///|
/// [coq_prefix] (deprecated since 9.0, use [rocq_prefix])
pub let coq_prefix : @kernel.ModPath = rocq_prefix

///|
/// [std_prefix]: path where Ltac-specific datatypes are defined in Ltac2
/// plugin.
pub let std_prefix : @kernel.ModPath = MPfile(
  @kernel.DirPath::make(["Ltac2", "Std"]),
)

///|
/// [ltac1_prefix]: path where the Ltac1 legacy FFI is defined.
pub let ltac1_prefix : @kernel.ModPath = MPfile(
  @kernel.DirPath::make(["Ltac2", "Ltac1"]),
)

// Generic arguments ---------------------------------------------------------

///|
/// [var_quotation_kind]
#derive(Eq, Debug)
pub(all) enum VarQuotationKind {
  ConstrVar
  PretermVar
  PatternVar
  HypVar
}

///|
/// [wit_ltac2_constr]: Ltac2 quotations in Gallina terms.
pub let wit_ltac2_constr : @pretyping.GenConstrTag[
  RawTacexpr,
  (@sorted_set.SortedSet[String], GlbTacexpr),
] = @pretyping.GenConstr::create("ltac2:in-constr")

///|
/// [wit_ltac2_var_quotation]: Ltac2 quotations for variables "$x" or
/// "$kind:foo" in Gallina terms. NB: "$x" means "$constr:x".
pub let wit_ltac2_var_quotation : @pretyping.GenConstrTag[
  (@vernac.Lident?, @vernac.Lident),
  (VarQuotationKind, String),
] = @pretyping.GenConstr::create("ltac2:quotation")

///|
/// [wit_ltac2_tac]: Ltac2 as a generic tactic depending on proof mode (eg
/// as argument to Solve Obligations).
pub let wit_ltac2_tac : @tactics.GentacticTag[RawTacexpr, GlbTacexpr] = @tactics.Gentactic::make(
  "ltac2:tactic",
)

// Helper functions ----------------------------------------------------------

///|
/// [is_constructor_id id]
pub fn is_constructor_id(id : String) -> Bool {
  guard id.length() > 0 else {
    abort("Tac2env.is_constructor_id: assertion failed")
  }
  match id {
    "true" | "false" => true // built-in constructors
    _ => {
      let c = id.get_char(0).unwrap()
      c >= 'A' && c <= 'Z'
    }
  }
}

///|
/// [is_constructor qid]
pub fn is_constructor(qid : @library.Qualid) -> Bool {
  let (_, id) = @library.repr_qualid(qid)
  is_constructor_id(id)
}
