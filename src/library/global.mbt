// Port of library/global.ml: the global environment of Rocq.
//
// The functions below are the ones of Safe_typing (kernel/safe_typing*.mbt),
// operating on a global safe environment registered in the Summary (as the
// OCaml [Summary.ref_tag ~name:"Global environment"]), so that it is
// backtracked with the other interpretation-phase tables.
//
// Design.
// * OCaml's [Global] module is the namespace [Global]: [Global.env ()] is
//   [Global::env()].
// * [global_env_summary_tag] is a top-level value.
// * [Global.Internal.reset_safe_env] is [Global::reset_safe_env].
// * Lookups: [lookup_constant], [lookup_mind], [lookup_inductive] abort on
//   unknown names, as their kernel counterparts ([Env::lookup_constant]);
//   [lookup_named], [lookup_module] and [lookup_modtype] raise [NotFound]
//   (the OCaml [Not_found]).
// * The VM code of constants is compiled on demand (PORTING.md, Virtual
//   machine) and native code on demand (PORTING.md, Native compiler): [export] returns only the
//   kernel [CompiledLibrary], [import] takes no VM segment, and [set_VM] /
//   [set_native_compiler] only record the flags (as Safe_typing does).
// * [NewProfile] instrumentation is not ported.

///|
/// Namespace for the functions of OCaml's [Global] module.
pub enum Global {}

///|
let global_env_summary_name : String = "Global environment"

///|
let global_env_ref_tag : (
  Ref[@kernel.SafeEnvironment],
  @clib.DynTag[@kernel.SafeEnvironment],
) = Summary::ref_tag(name=global_env_summary_name, @kernel.empty_environment())

///|
/// Global.global_env_summary_tag: the summary tag of the global environment,
/// to project it out of a frozen interpretation state.
pub let global_env_summary_tag : @clib.DynTag[@kernel.SafeEnvironment] = global_env_ref_tag.1

///|
fn global_env() -> Ref[@kernel.SafeEnvironment] {
  global_env_ref_tag.0
}

///|
fn assert_not_synterp() -> Unit {
  if @lib.in_synterp_phase.val == Some(true) {
    abort(
      "Anomaly: The global environment cannot be accessed during the syntactic interpretation phase.",
    )
  }
}

///|
/// Global.safe_env
pub fn Global::safe_env() -> @kernel.SafeEnvironment {
  assert_not_synterp()
  global_env().val
}

///|
fn set_safe_env(e : @kernel.SafeEnvironment) -> Unit {
  global_env().val = e
}

///|
/// Global.is_joined_environment
pub fn Global::is_joined_environment() -> Bool {
  @kernel.is_joined_environment(global_env().val)
}

///|
/// Global.is_curmod_library
pub fn Global::is_curmod_library() -> Bool {
  @kernel.is_curmod_library(global_env().val)
}

///|
/// Global.env
pub fn Global::env() -> @kernel.Env {
  @kernel.env_of_safe_env(Global::safe_env())
}

// Turn ops over the safe_environment state monad to ops on the global env

///|
fn globalize0(
  f : (@kernel.SafeEnvironment) -> @kernel.SafeEnvironment raise,
) -> Unit raise {
  set_safe_env(f(Global::safe_env()))
}

///|
fn[A] globalize(
  f : (@kernel.SafeEnvironment) -> (A, @kernel.SafeEnvironment) raise,
) -> A raise {
  let (res, env) = f(Global::safe_env())
  set_safe_env(env)
  res
}

///|
fn globalize0_with_summary(
  fs : InterpFrozen,
  f : (@kernel.SafeEnvironment) -> @kernel.SafeEnvironment raise,
) -> Unit raise {
  let env = f(Global::safe_env())
  fs.unfreeze_summaries()
  set_safe_env(env)
}

///|
fn[A] globalize_with_summary(
  fs : InterpFrozen,
  f : (@kernel.SafeEnvironment) -> (A, @kernel.SafeEnvironment) raise,
) -> A raise {
  let (res, env) = f(Global::safe_env())
  fs.unfreeze_summaries()
  set_safe_env(env)
  res
}

// [Safe_typing] operations, now operating on the global environment

///|
/// Global.push_named_assum
pub fn Global::push_named_assum(a : (String, @kernel.Constr)) -> Unit raise {
  globalize0(senv => @kernel.push_named_assum(a, senv))
}

///|
/// Global.push_named_def
pub fn Global::push_named_def(
  d : (String, @kernel.SectionDefEntry),
) -> Unit raise {
  globalize0(senv => @kernel.push_named_def(d, senv))
}

///|
/// Global.push_section_context
pub fn Global::push_section_context(c : @kernel.UContext) -> Unit raise {
  globalize0(senv => @kernel.push_section_context(c, senv))
}

///|
/// Global.add_univ_constraints: extra universe constraints.
pub fn Global::add_univ_constraints(
  c : @sorted_set.SortedSet[@kernel.UnivConstraint],
) -> Unit raise {
  let ctx : @kernel.ContextSet = {
    levels: @sorted_set.SortedSet::empty(),
    constraints: c,
  }
  globalize0(senv => @kernel.push_context_set(strict=true, ctx, senv))
}

///|
/// Global.push_context_set
pub fn Global::push_context_set(c : @kernel.ContextSet) -> Unit raise {
  globalize0(senv => @kernel.push_context_set(strict=true, c, senv))
}

///|
/// Global.new_global_sort: extra sort qualities.
pub fn Global::new_global_sort() -> @kernel.QGlobal raise {
  globalize(@kernel.new_global_sort)
}

///|
/// Global.merge_elim_constraints
pub fn Global::merge_elim_constraints(
  csts : @kernel.ElimConstraints,
) -> Unit raise {
  globalize0(senv => @kernel.merge_elim_constraints(csts, senv))
}

///|
/// Global.set_impredicative_set
pub fn Global::set_impredicative_set(c : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_impredicative_set(c, senv))
}

///|
/// Global.set_indices_matter
pub fn Global::set_indices_matter(b : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_indices_matter(b, senv))
}

///|
/// Global.set_typing_flags
pub fn Global::set_typing_flags(c : @kernel.TypingFlags) -> Unit raise {
  globalize0(senv => @kernel.set_typing_flags(c, senv))
}

///|
/// Global.set_check_guarded
pub fn Global::set_check_guarded(c : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_check_guarded(c, senv))
}

///|
/// Global.set_check_positive
pub fn Global::set_check_positive(c : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_check_positive(c, senv))
}

///|
/// Global.set_check_universes
pub fn Global::set_check_universes(c : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_check_universes(c, senv))
}

///|
/// Global.typing_flags
pub fn Global::typing_flags() -> @kernel.TypingFlags {
  Global::env().typing_flags()
}

///|
/// Global.set_allow_sprop
pub fn Global::set_allow_sprop(b : Bool) -> Unit {
  set_safe_env(@kernel.set_allow_sprop(b, Global::safe_env()))
}

///|
/// Global.sprop_allowed
pub fn Global::sprop_allowed() -> Bool {
  Global::env().sprop_allowed()
}

///|
/// Global.set_rewrite_rules_allowed
pub fn Global::set_rewrite_rules_allowed(b : Bool) -> Unit {
  set_safe_env(@kernel.set_rewrite_rules_allowed(b, Global::safe_env()))
}

///|
/// Global.rewrite_rules_allowed
pub fn Global::rewrite_rules_allowed() -> Bool {
  Global::env().rewrite_rules_allowed
}

///|
/// Global.export_private_constants
pub fn Global::export_private_constants(
  cd : @kernel.PrivateConstants,
) -> Array[@kernel.ExportedPrivateConstant] raise {
  globalize(senv => @kernel.export_private_constants(cd, senv))
}

///|
/// Global.add_constant
pub fn Global::add_constant(
  typing_flags? : @kernel.TypingFlags,
  id : String,
  d : @kernel.ConstantEntry,
) -> @kernel.Constant raise {
  globalize(senv => @kernel.add_constant(id, d, senv, typing_flags?))
}

///|
/// Global.fill_opaque
pub fn Global::fill_opaque(c : @kernel.OpaqueCertificate) -> Unit raise {
  globalize0(senv => @kernel.fill_opaque(c, senv))
}

///|
/// Global.add_rewrite_rules
pub fn Global::add_rewrite_rules(
  id : String,
  c : @kernel.RewriteRulesBody,
) -> Unit raise {
  globalize0(senv => @kernel.add_rewrite_rules(id, c, senv))
}

///|
/// Global.add_mind
pub fn Global::add_mind(
  typing_flags? : @kernel.TypingFlags,
  id : String,
  mie : @kernel.MutualInductiveEntry,
) -> (@kernel.MutInd, @kernel.NotPrimRecordReason?) raise {
  globalize(senv => @kernel.add_mind(id, mie, senv, typing_flags?))
}

///|
/// Global.add_modtype
pub fn Global::add_modtype(
  id : String,
  me : @kernel.ModuleTypeEntry,
  inl : Int32?,
) -> @kernel.ModPath raise {
  globalize(senv => @kernel.add_modtype(id, me, inl, senv))
}

///|
/// Global.add_module
pub fn Global::add_module(
  id : String,
  me : @kernel.ModuleEntry,
  inl : Int32?,
) -> (@kernel.ModPath, @kernel.DeltaResolver) raise {
  globalize(senv => @kernel.safe_add_module(id, me, inl, senv))
}

///|
/// Global.add_include
pub fn Global::add_include(
  me : @kernel.ModuleStructEntry,
  ismod : Bool,
  inl : Int32?,
) -> @kernel.DeltaResolver raise {
  globalize(senv => @kernel.add_include(me, ismod, inl, senv))
}

// Sections

///|
/// Global.open_section
pub fn Global::open_section() -> Unit {
  set_safe_env(@kernel.safe_open_section(Global::safe_env()))
}

///|
/// Global.close_section: close the section and reset the global state to
/// the one at the time when the section was opened.
pub fn Global::close_section(fs : InterpFrozen) -> Unit raise {
  globalize0_with_summary(fs, @kernel.safe_close_section)
}

///|
/// Global.sections_are_opened
pub fn Global::sections_are_opened() -> Bool {
  @kernel.sections_are_opened(Global::safe_env())
}

///|
fn global_sections() -> @kernel.Section[@kernel.SectionData]? {
  @kernel.sections_of_safe_env(Global::safe_env())
}

///|
fn force_sections() -> @kernel.Section[@kernel.SectionData] raise @lib.UserError {
  match global_sections() {
    Some(s) => s
    None => @lib.user_err(@lib.str("No open section."))
  }
}

///|
/// Global.section_segment_of_constant: [UserError] when no section is open,
/// [NotFound] when [con] was not declared in the current section.
pub fn Global::section_segment_of_constant(
  con : @kernel.Constant,
) -> @kernel.CookingInfo raise {
  match force_sections().segment_of_constant_opt(con) {
    Some(i) => i
    None => raise NotFound
  }
}

///|
/// Global.section_segment_of_inductive: [UserError] when no section is
/// open, [NotFound] when [kn] was not declared in the current section.
pub fn Global::section_segment_of_inductive(
  kn : @kernel.MutInd,
) -> @kernel.CookingInfo raise {
  match force_sections().segment_of_inductive_opt(kn) {
    Some(i) => i
    None => raise NotFound
  }
}

///|
/// Global.section_segment_of_reference
pub fn Global::section_segment_of_reference(
  r : @kernel.GlobRef,
) -> @kernel.CookingInfo raise {
  match r {
    ConstRef(c) => Global::section_segment_of_constant(c)
    IndRef(ind) => Global::section_segment_of_inductive(ind.mind)
    ConstructRef(c) => Global::section_segment_of_inductive(c.ind.mind)
    VarRef(_) => @kernel.empty_cooking_info
  }
}

///|
/// Global.is_in_section
pub fn Global::is_in_section(r : @kernel.GlobRef) -> Bool {
  match global_sections() {
    None => false
    Some(sec) => sec.is_in_section(r)
  }
}

///|
/// Global.section_instance
pub fn Global::section_instance(
  r : @kernel.GlobRef,
) -> Array[@kernel.Constr] raise {
  @kernel.instance_of_cooking_info(Global::section_segment_of_reference(r))
}

///|
/// Global.discharge_proj_repr: discharge projection [p] if the associated
/// record was defined in the current section, otherwise return [p]
/// unchanged.
pub fn Global::discharge_proj_repr(p : @kernel.ProjRepr) -> @kernel.ProjRepr {
  match global_sections() {
    Some(sec) if sec.is_in_section(IndRef(p.ind)) =>
      @kernel.discharge_proj_repr(sec.segment_of_inductive(p.ind.mind), p)
    _ => p
  }
}

// Interactive modules and module types

///|
/// Global.start_module
pub fn Global::start_module(id : String) -> @kernel.ModPath raise {
  globalize(senv => @kernel.start_module(id, senv))
}

///|
/// Global.start_modtype
pub fn Global::start_modtype(id : String) -> @kernel.ModPath raise {
  globalize(senv => @kernel.start_modtype(id, senv))
}

///|
/// Global.end_module
pub fn Global::end_module(
  fs : InterpFrozen,
  id : String,
  mtyo : (@kernel.ModuleStructEntry, Int32?)?,
) -> (@kernel.ModPath, Array[@kernel.MBId], @kernel.DeltaResolver) raise {
  globalize_with_summary(fs, senv => @kernel.end_module(id, mtyo, senv))
}

///|
/// Global.end_modtype
pub fn Global::end_modtype(
  fs : InterpFrozen,
  id : String,
) -> (@kernel.ModPath, Array[@kernel.MBId]) raise {
  globalize_with_summary(fs, senv => @kernel.end_modtype(id, senv))
}

///|
/// Global.add_module_parameter
pub fn Global::add_module_parameter(
  mbid : @kernel.MBId,
  mte : @kernel.ModuleStructEntry,
  inl : Int32?,
) -> @kernel.ModuleTypeBody raise {
  globalize(senv => @kernel.safe_add_module_parameter(mbid, mte, inl, senv))
}

// Queries on the global environment

///|
/// Global.universes
pub fn Global::universes() -> @kernel.UGraph {
  Global::env().universes()
}

///|
/// Global.elim_graph
pub fn Global::elim_graph() -> @kernel.QGraph {
  Global::env().qualities()
}

///|
/// Global.named_context
pub fn Global::named_context() -> @kernel.NamedContext {
  Global::env().named_context()
}

///|
/// Global.named_context_val
pub fn Global::named_context_val() -> @kernel.NamedContextVal {
  Global::env().named_context_val()
}

///|
/// Global.lookup_named. Raises [NotFound] on unknown variables.
pub fn Global::lookup_named(id : String) -> @kernel.NamedDecl raise NotFound {
  match Global::env().lookup_named(id) {
    Some(d) => d
    None => raise NotFound
  }
}

///|
/// Global.lookup_constant
pub fn Global::lookup_constant(kn : @kernel.Constant) -> @kernel.ConstantBody {
  Global::env().lookup_constant(kn)
}

///|
/// Global.lookup_inductive
pub fn Global::lookup_inductive(ind : @kernel.Inductive) -> @kernel.MindSpecif {
  @kernel.lookup_mind_specif(Global::env(), ind)
}

///|
/// Global.lookup_pinductive
pub fn Global::lookup_pinductive(
  pind : (@kernel.Inductive, @kernel.Instance),
) -> @kernel.MindSpecif {
  @kernel.lookup_mind_specif(Global::env(), pind.0)
}

///|
/// Global.lookup_mind
pub fn Global::lookup_mind(kn : @kernel.MutInd) -> @kernel.MutualInductiveBody {
  Global::env().lookup_mind(kn)
}

///|
/// Global.lookup_module. Raises [NotFound] on unknown modules.
pub fn Global::lookup_module(
  mp : @kernel.ModPath,
) -> @kernel.ModuleBody raise NotFound {
  match Global::env().lookup_module(mp) {
    Some(mb) => mb
    None => raise NotFound
  }
}

///|
/// Global.lookup_modtype. Raises [NotFound] on unknown module types.
pub fn Global::lookup_modtype(
  mp : @kernel.ModPath,
) -> @kernel.ModuleTypeBody raise NotFound {
  match Global::env().lookup_modtype(mp) {
    Some(mb) => mb
    None => raise NotFound
  }
}

///|
/// Global.exists_objlabel
pub fn Global::exists_objlabel(id : String) -> Bool {
  @kernel.exists_objlabel(id, Global::safe_env())
}

///|
/// Global.constant_of_kn: the constant of user name [kn] in the global
/// environment, with its canonical name (an anomaly when it is not there;
/// the [?lax] variant, unused upstream, is [Env::constant_of_kn]).
pub fn Global::constant_of_kn(kn : @kernel.KerName) -> @kernel.Constant {
  Global::env().constant_of_kn(kn) catch {
    _ => abort("Global.constant_of_kn")
  }
}

///|
/// Global.mind_of_kn
pub fn Global::mind_of_kn(kn : @kernel.KerName) -> @kernel.MutInd {
  Global::env().mind_of_kn(kn) catch {
    _ => abort("Global.mind_of_kn")
  }
}

///|
/// Global.indirect_accessor: how to read the body of an opaque proof.
pub(all) struct IndirectAccessor {
  /// (raises the user error of a corrupted table of opaque proofs)
  access_proof : (@kernel.OpaqueProof) -> (
    @kernel.Constr,
    @kernel.DelayedUniverses,
  )? raise @lib.UserError
  /// Whether the kernel did not type this opaque proof when it was
  /// declared, because of the [Skip Qed Typecheck] flag; [false] if the
  /// proof cannot be read.
  access_unchecked : (@kernel.OpaqueProof) -> Bool raise @lib.UserError
}

///|
/// Global.force_proof
pub fn Global::force_proof(
  access : IndirectAccessor,
  o : @kernel.OpaqueProof,
) -> (@kernel.Constr, @kernel.DelayedUniverses) raise @lib.UserError {
  match (access.access_proof)(o) {
    None => @lib.user_err(@lib.str("Cannot access opaque delayed proof"))
    Some(cu) => cu
  }
}

///|
/// Global.body_of_constant_body: the body of the constant if it has any,
/// and the polymorphic context it lives in. The OCaml
/// [unit delayed_universes] is a [DelayedUniverses] whose monomorphic
/// component is empty.
pub fn Global::body_of_constant_body(
  access : IndirectAccessor,
  cb : @kernel.ConstantBody,
) -> (@kernel.Constr, @kernel.DelayedUniverses, @kernel.AbstractContext)? raise @lib.UserError {
  match cb.const_body {
    Undef(_) | Primitive(_) | Symbol(_) => None
    Def(c) => {
      let u : @kernel.DelayedUniverses = match cb.const_universes {
        Monomorphic => PrivateMonomorphic(@kernel.empty_context_set)
        Polymorphic(_) => PrivatePolymorphic(@kernel.empty_context_set)
      }
      Some((c, u, @kernel.constant_polymorphic_context(cb)))
    }
    OpaqueDef(o) => {
      let (c, u) = Global::force_proof(access, o)
      Some((c, u, @kernel.constant_polymorphic_context(cb)))
    }
  }
}

///|
/// Global.body_of_constant
pub fn Global::body_of_constant(
  access : IndirectAccessor,
  cst : @kernel.Constant,
) -> (@kernel.Constr, @kernel.DelayedUniverses, @kernel.AbstractContext)? raise @lib.UserError {
  Global::body_of_constant_body(access, Global::lookup_constant(cst))
}

// Compiled libraries

///|
/// Global.start_library
pub fn Global::start_library(dir : @kernel.DirPath) -> @kernel.ModPath {
  let (mp, senv) = @kernel.start_library(dir, Global::safe_env())
  set_safe_env(senv)
  mp
}

///|
/// Global.export ([export] is a reserved word). No VM / native segments are produced
/// (VM code is compiled on demand).
pub fn Global::export_(
  output_native_objects~ : Bool,
  s : @kernel.DirPath,
) -> (@kernel.ModPath, @kernel.CompiledLibrary) {
  @kernel.safe_export(Global::safe_env(), s, output_native_objects~)
}

///|
/// Global.import ([import] is a keyword). There is no VM segment to pass (VM
/// code is compiled on demand).
pub fn Global::import_(
  c : @kernel.CompiledLibrary,
  d : @kernel.VoDigest,
) -> @kernel.ModPath raise {
  globalize(senv => @kernel.safe_import(c, d, senv))
}

// Misc

///|
/// Global.env_of_context: an environment from the constants part of the
/// global environment and a given context.
pub fn Global::env_of_context(hyps : @kernel.NamedContextVal) -> @kernel.Env {
  Global::env().reset_with_named_context(hyps)
}

///|
/// Global.is_polymorphic
pub fn Global::is_polymorphic(r : @kernel.GlobRef) -> Bool {
  Global::env().is_polymorphic(r)
}

///|
/// Global.is_template_polymorphic
pub fn Global::is_template_polymorphic(r : @kernel.GlobRef) -> Bool {
  Global::env().is_template_polymorphic(r)
}

///|
/// Global.is_type_in_type
pub fn Global::is_type_in_type(r : @kernel.GlobRef) -> Bool {
  Global::env().is_type_in_type(r)
}

///|
/// Global.current_modpath
pub fn Global::current_modpath() -> @kernel.ModPath {
  @kernel.current_modpath(Global::safe_env())
}

///|
/// Global.current_dirpath
pub fn Global::current_dirpath() -> @kernel.DirPath {
  @kernel.current_dirpath(Global::safe_env())
}

// Retroknowledge

///|
/// Global.register_inline
pub fn Global::register_inline(c : @kernel.Constant) -> Unit raise {
  globalize0(senv => @kernel.register_inline(c, senv))
}

///|
/// Global.register_inductive
pub fn Global::register_inductive(
  c : @kernel.Inductive,
  r : @kernel.PrimInd,
) -> Unit raise {
  globalize0(senv => @kernel.register_inductive(c, r, senv))
}

// Oracle

///|
/// Global.set_strategy
pub fn Global::set_strategy(
  k : @kernel.Evaluable,
  l : @kernel.OracleLevel,
) -> Unit {
  set_safe_env(@kernel.set_strategy(k, l, Global::safe_env()))
}

// Conversion settings

///|
/// Global.set_share_reduction
pub fn Global::set_share_reduction(b : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_share_reduction(b, senv))
}

///|
/// Global.set_unfold_dep_heuristic
pub fn Global::set_unfold_dep_heuristic(b : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_unfold_dep_heuristic(b, senv))
}

///|
/// Global.set_unfold_height_heuristic
pub fn Global::set_unfold_height_heuristic(b : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_unfold_height_heuristic(b, senv))
}

///|
/// Global.set_VM
pub fn Global::set_VM(b : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_VM(b, senv))
}

///|
/// Global.set_native_compiler
pub fn Global::set_native_compiler(b : Bool) -> Unit raise {
  globalize0(senv => @kernel.set_native_compiler(b, senv))
}

///|
/// Global.Internal.reset_safe_env. Only use for manipulation of private
/// constants.
pub fn Global::reset_safe_env(e : @kernel.SafeEnvironment) -> Unit {
  set_safe_env(e)
}
