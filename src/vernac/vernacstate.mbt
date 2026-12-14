// Port of vernac/vernacstate.ml (+ vernacstate.mli): the state of the
// system (syntactic interpretation state, summaries and library stacks,
// open proofs, program obligations, opaque tables), as frozen and restored
// by the document manager.
//
// Names: [Vernacstate.t] is [Vernacstate] ([freeze_full_state],
// [unfreeze_full_state] are package-level functions); its submodules,
// whose names are ambiguous in src/vernac, are prefixed by the module:
// [Synterp.t] is [VernacstateSynterp], [Interp.t] is [VernacstateInterp]
// (its functions are static: [VernacstateInterp::freeze_interp_state()]),
// [Interp.System.t] is [InterpSystem], [System.protect] is
// [VernacstateSystem::protect], [LemmaStack.t] is [LemmaStack] (methods),
// [Stm] is the namespace [VernacstateStm] (its [pstate] and [non_pstate]
// types are [VernacstatePstate] and [VernacstateNonPstate]) and the
// compatibility module [Declare] is the namespace [VernacstateDeclare]
// (its exception [NoCurrentProof] is the suberror [NoCurrentProof]).
//
// Deviations:
// - [Util.protect_state] / [Memprof_coq.Resource_bind] (masking of
//   asynchronous exceptions) are not needed: [System.protect] restores the
//   state after [f] returns or raises.
// - [NewProfile.profile] (no profiler) is not ported: [unfreeze_full_state],
//   [close_future_proof] and [close_proof] just run their body.
// - [Summary.Synterp.project_from_summary] and
//   [Summary.Interp.project_from_summary] raise [@library.NotFound] (OCaml's
//   [Not_found]) on a missing summary: [VernacstateSynterp::parsing],
//   [VernacstateStm::pstate] and [VernacstateStm::same_env] propagate it.
// - [Library.indirect_accessor] and the other values of the state are
//   plain values; physical equalities ([!=] of [do_if_not_cached], [==] of
//   [same_env]) are [physical_equal].
// - The labelled [~f] of the [LemmaStack] functions is [f~] (an
//   error-polymorphic callback for [map] / [map_top] / [with_top]).

///|
/// [Synterp.t]: the syntactic interpretation state (library stack and
/// summaries of the synterp phase).
pub struct VernacstateSynterp {
  priv lib : @library.LibSynterpState
  priv summary : @library.SynterpFrozen
}

///|
/// [Synterp.freeze]
pub fn VernacstateSynterp::freeze() -> VernacstateSynterp {
  // OCaml evaluates the components of the pair right to left
  let summary = @library.SynterpFrozen::freeze_summaries()
  let lib = @library.LibSynterp::freeze()
  { lib, summary, }
}

///|
/// [Synterp.unfreeze]
pub fn VernacstateSynterp::unfreeze(st : VernacstateSynterp) -> Unit raise {
  @library.LibSynterp::unfreeze(st.lib)
  st.summary.unfreeze_summaries()
}

///|
/// [Synterp.parsing]: the parser state recorded in a synterp state.
pub fn VernacstateSynterp::parsing(
  st : VernacstateSynterp,
) -> @parsing.FrozenT raise @library.NotFound {
  st.summary.project_from_summary(@parsing.parser_summary_tag)
}

///|
/// [Synterp.init]
pub fn VernacstateSynterp::init() -> VernacstateSynterp {
  VernacstateSynterp::freeze()
}

///|
/// [Synterp.Stm.make_shallow]
fn vst_synterp_make_shallow(st : VernacstateSynterp) -> VernacstateSynterp {
  let summary = st.summary.make_marshallable()
  let lib = @library.LibSynterp::drop_objects(st.lib)
  { lib, summary, }
}

///|
/// [Interp.System.t] (= [Interp_system.t]): the summaries and the library
/// stack of the interpretation phase.
pub struct InterpSystem {
  priv lib : @library.LibrarySegment[@library.InterpFrozen]
  priv summary : @library.InterpFrozen
}

///|
/// [Interp_system.freeze]
fn vst_isys_freeze() -> InterpSystem {
  let summary = @library.InterpFrozen::freeze_summaries()
  let lib = @library.LibInterp::freeze()
  { lib, summary, }
}

///|
/// [Interp_system.unfreeze]
fn vst_isys_unfreeze(st : InterpSystem) -> Unit raise {
  @library.LibInterp::unfreeze(st.lib)
  st.summary.unfreeze_summaries()
}

///|
/// [Interp_system.Stm.make_shallow]
fn vst_isys_make_shallow(st : InterpSystem) -> InterpSystem {
  let summary = st.summary.make_marshallable()
  let lib = @library.LibInterp::drop_objects(st.lib)
  { lib, summary, }
}

///|
/// [Interp_system.Stm.replace_summary]
fn vst_isys_replace_summary(
  st : InterpSystem,
  summary : @library.InterpFrozen,
) -> InterpSystem {
  { lib: st.lib, summary, }
}

///|
/// Namespace for [Vernacstate.System].
pub enum VernacstateSystem {}

///|
/// [System.protect f x] runs [f x] and discards changes in the system state
/// (both [Synterp.t] and [Interp.System.t]). It doesn't touch the proof
/// functional state in [Interp.t].
pub fn[A, B] VernacstateSystem::protect(f : (A) -> B raise, x : A) -> B raise {
  let s = VernacstateSynterp::freeze()
  let i = vst_isys_freeze()
  defer {
    VernacstateSynterp::unfreeze(s)
    vst_isys_unfreeze(i)
  }
  f(x)
}

// ---------------------------------------------------------------------------
// LemmaStack

///|
/// [LemmaStack.t]: the stack of the proofs currently opened.
pub struct LemmaStack {
  priv stack : @clib.NeList[DeclareProof]
}

///|
/// [LemmaStack.map ~f x]
pub fn LemmaStack::map(
  self : LemmaStack,
  f~ : (DeclareProof) -> DeclareProof raise?,
) -> LemmaStack raise? {
  { stack: self.stack.map(f), }
}

///|
/// [LemmaStack.map_top ~f x]
pub fn LemmaStack::map_top(
  self : LemmaStack,
  f~ : (DeclareProof) -> DeclareProof raise?,
) -> LemmaStack raise? {
  { stack: self.stack.map_head(f), }
}

///|
/// [LemmaStack.pop x]
pub fn LemmaStack::pop(self : LemmaStack) -> (DeclareProof, LemmaStack?) {
  let tail = match self.stack.tail() {
    None => None
    Some(stack) => Some({ stack, })
  }
  (self.stack.head(), tail)
}

///|
/// [LemmaStack.get_top]
pub fn LemmaStack::get_top(self : LemmaStack) -> DeclareProof {
  self.stack.head()
}

///|
/// [LemmaStack.with_top x ~f]
pub fn[A] LemmaStack::with_top(
  self : LemmaStack,
  f~ : (DeclareProof) -> A raise?,
) -> A raise? {
  f(self.get_top())
}

///|
/// [LemmaStack.push ontop a]
pub fn LemmaStack::push(ontop : LemmaStack?, a : DeclareProof) -> LemmaStack {
  let ontop = match ontop {
    None => None
    Some(s) => Some(s.stack)
  }
  { stack: @clib.NeList::push(a, ontop), }
}

///|
/// [LemmaStack.get_all_proof_names]
pub fn LemmaStack::get_all_proof_names(self : LemmaStack) -> @list.List[String] {
  self.stack.to_list().map(pf => DeclareProof::get(pf).data().name)
}

///|
/// [LemmaStack.copy_info ~src ~tgt]
fn vst_copy_info(src~ : LemmaStack, tgt~ : LemmaStack) -> LemmaStack raise {
  let copy_info = (src : DeclareProof, tgt : DeclareProof) => {
    DeclareProof::map(f=_ => DeclareProof::get(tgt), src)
  }
  { stack: @clib.NeList::map2(copy_info, src.stack, tgt.stack), }
}

// ---------------------------------------------------------------------------
// Interp

///|
let vst_s_cache : Ref[InterpSystem?] = Ref(None)

///|
let vst_s_lemmas : Ref[LemmaStack?] = Ref(None)

///|
let vst_s_program : Ref[@clib.NeList[OblState]] = Ref(
  @clib.NeList::singleton(OblState::empty()),
)

///|
/// [Interp.t]
pub(all) struct VernacstateInterp {
  /// summary + libstack
  system : InterpSystem
  /// proofs of lemmas currently opened
  lemmas : LemmaStack?
  /// program mode table. One per open module/section including the
  /// toplevel module.
  program : @clib.NeList[OblState]
  /// qed-terminated proofs
  opaques : OpaquesTable
}

///|
/// [Interp.invalidate_cache] (WARNING: Do not use, it will go away in
/// future releases)
pub fn VernacstateInterp::invalidate_cache() -> Unit {
  vst_s_cache.val = None
}

///|
/// [Interp.update_cache]
fn[A] vst_update_cache(rf : Ref[A?], v : A) -> A {
  rf.val = Some(v)
  v
}

///|
/// [Interp.do_if_not_cached]
fn[A] vst_do_if_not_cached(
  rf : Ref[A?],
  f : (A) -> Unit raise,
  v : A,
) -> Unit raise {
  match rf.val {
    None => {
      rf.val = Some(v)
      f(v)
    }
    Some(vc) if !physical_equal(vc, v) => {
      rf.val = Some(v)
      f(v)
    }
    Some(_) => ()
  }
}

///|
/// [Interp.freeze_interp_state]
pub fn VernacstateInterp::freeze_interp_state() -> VernacstateInterp {
  // OCaml evaluates the fields of a record right to left
  let opaques = OpaquesSummary::freeze()
  let program = vst_s_program.val
  let lemmas = vst_s_lemmas.val
  let system = vst_update_cache(vst_s_cache, vst_isys_freeze())
  { system, lemmas, program, opaques, }
}

///|
/// [Interp.make_shallow]
fn vst_interp_make_shallow(s : VernacstateInterp) -> VernacstateInterp {
  { ..s, system: vst_isys_make_shallow(s.system), }
}

///|
/// [Interp.unfreeze_interp_state]
pub fn VernacstateInterp::unfreeze_interp_state(
  st : VernacstateInterp,
) -> Unit raise {
  vst_do_if_not_cached(vst_s_cache, vst_isys_unfreeze, st.system)
  vst_s_lemmas.val = st.lemmas
  vst_s_program.val = st.program
  OpaquesSummary::unfreeze(st.opaques)
}

// ---------------------------------------------------------------------------
// Full state

///|
/// [Vernacstate.t]
pub(all) struct Vernacstate {
  synterp : VernacstateSynterp
  interp : VernacstateInterp
}

///|
/// [Vernacstate.freeze_full_state]
pub fn freeze_full_state() -> Vernacstate {
  let interp = VernacstateInterp::freeze_interp_state()
  let synterp = VernacstateSynterp::freeze()
  { synterp, interp, }
}

///|
/// [Vernacstate.unfreeze_full_state]
pub fn unfreeze_full_state(st : Vernacstate) -> Unit raise {
  VernacstateSynterp::unfreeze(st.synterp)
  VernacstateInterp::unfreeze_interp_state(st.interp)
}

// ---------------------------------------------------------------------------
// Compatibility module [Declare]

///|
/// Namespace for [Vernacstate.Declare] (compatibility module: do not use,
/// thread the proof state instead).
pub enum VernacstateDeclare {}

///|
/// [Vernacstate.Declare.NoCurrentProof]
pub(all) suberror NoCurrentProof

///|
fn init_vernacstate() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      NoCurrentProof =>
        Some(@lib.str("No focused proof (No proof-editing in progress)."))
      _ => None
    }
  })
}

///|
/// [Declare.get_program]
pub fn VernacstateDeclare::get_program() -> @clib.NeList[OblState] {
  vst_s_program.val
}

///|
/// [Declare.set (pstate, pm)]
pub fn VernacstateDeclare::set(
  st : (LemmaStack?, @clib.NeList[OblState]),
) -> Unit {
  let (pstate, pm) = st
  vst_s_lemmas.val = pstate
  vst_s_program.val = pm
}

///|
/// [Declare.get_pstate]
pub fn VernacstateDeclare::get_pstate() -> DeclareProof? {
  match vst_s_lemmas.val {
    None => None
    Some(s) => Some(s.with_top(f=x => x))
  }
}

///|
/// [Declare.unfreeze]
pub fn VernacstateDeclare::unfreeze(x : LemmaStack) -> Unit {
  vst_s_lemmas.val = Some(x)
}

///|
/// [Declare.cc f]
fn[A] vst_cc(f : (DeclareProof) -> A raise) -> A raise {
  match vst_s_lemmas.val {
    None => raise NoCurrentProof
    Some(x) => x.with_top(f~)
  }
}

///|
/// [Declare.dd f]
fn vst_dd(f : (DeclareProof) -> DeclareProof raise) -> Unit raise {
  match vst_s_lemmas.val {
    None => raise NoCurrentProof
    Some(x) => vst_s_lemmas.val = Some(x.map_top(f~))
  }
}

///|
/// [Declare.there_are_pending_proofs]
pub fn VernacstateDeclare::there_are_pending_proofs() -> Bool {
  vst_s_lemmas.val is Some(_)
}

///|
/// [Declare.get_open_goals]
pub fn VernacstateDeclare::get_open_goals() -> Int32 raise {
  vst_cc(p => DeclareProof::get_open_goals(p))
}

///|
/// [Declare.give_me_the_proof_opt]
pub fn VernacstateDeclare::give_me_the_proof_opt() -> @proofs.Proof? {
  match vst_s_lemmas.val {
    None => None
    Some(s) => Some(s.with_top(f=p => DeclareProof::get(p)))
  }
}

///|
/// [Declare.give_me_the_proof]
pub fn VernacstateDeclare::give_me_the_proof() -> @proofs.Proof raise {
  vst_cc(p => DeclareProof::get(p))
}

///|
/// [Declare.get_current_proof_name]
pub fn VernacstateDeclare::get_current_proof_name() -> String raise {
  vst_cc(p => DeclareProof::get_name(p))
}

///|
/// [Declare.map_proof f]
pub fn VernacstateDeclare::map_proof(
  f : (@proofs.Proof) -> @proofs.Proof raise,
) -> Unit raise {
  vst_dd(p => DeclareProof::map(f~, p))
}

///|
/// [Declare.with_current_proof f]
pub fn[A] VernacstateDeclare::with_current_proof(
  f : (@proofs.Proof) -> (@proofs.Proof, A) raise,
) -> A raise {
  match vst_s_lemmas.val {
    None => raise NoCurrentProof
    Some(stack) => {
      let (pf, res) = stack.with_top(f=p => DeclareProof::map_fold(f~, p))
      let stack = stack.map_top(f=_ => pf)
      vst_s_lemmas.val = Some(stack)
      res
    }
  }
}

///|
/// [Declare.return_proof]
pub fn VernacstateDeclare::return_proof() -> ClosedProofOutput raise {
  vst_cc(p => DeclareProof::return_proof(p))
}

///|
/// [Declare.close_future_proof ~feedback_id pf]
pub fn VernacstateDeclare::close_future_proof(
  feedback_id~ : @lib.Stateid,
  pf : Future[ClosedProofOutput],
) -> ProofObject raise {
  vst_cc(pt => DeclareProof::close_future_proof(feedback_id~, pt, pf))
}

///|
/// [Declare.close_proof ~opaque ~keep_body_ucst_separate]
pub fn VernacstateDeclare::close_proof(
  opaque_~ : OpacityFlag,
  keep_body_ucst_separate~ : Bool,
) -> ProofObject raise {
  vst_cc(pt => DeclareProof::close_proof(opaque_~, keep_body_ucst_separate~, pt))
}

///|
/// [Declare.discard_all]
pub fn VernacstateDeclare::discard_all() -> Unit {
  vst_s_lemmas.val = None
}

///|
/// [Declare.update_sigma_univs ugraph]
pub fn VernacstateDeclare::update_sigma_univs(
  ugraph : @kernel.UGraph,
) -> Unit raise {
  vst_dd(p => DeclareProof::update_sigma_univs(ugraph, p))
}

///|
/// [Declare.get_current_context]
pub fn VernacstateDeclare::get_current_context() -> (
  @engine.EvarMap,
  @kernel.Env,
) raise {
  vst_cc(p => DeclareProof::get_current_context(p))
}

///|
/// [Declare.get_all_proof_names]
pub fn VernacstateDeclare::get_all_proof_names() -> @list.List[String] {
  // [try cc_stack LemmaStack.get_all_proof_names with NoCurrentProof -> []]
  match vst_s_lemmas.val {
    None => @list.List([])
    Some(s) => s.get_all_proof_names()
  }
}

///|
/// [Declare.copy_terminators ~src ~tgt]
pub fn VernacstateDeclare::copy_terminators(
  src~ : LemmaStack?,
  tgt~ : LemmaStack?,
) -> LemmaStack? raise {
  match (src, tgt) {
    (None, None) => None
    (Some(_), None) => None
    (None, Some(x)) => Some(x)
    (Some(src), Some(tgt)) => Some(vst_copy_info(src~, tgt~))
  }
}

// ---------------------------------------------------------------------------
// STM-specific state handling

///|
/// Namespace for [Vernacstate.Stm].
pub enum VernacstateStm {}

///|
/// [Stm.pstate]: proof state + meta/evar counters.
pub type VernacstatePstate = (LemmaStack?, Int32, Int32)

///|
/// [Stm.non_pstate]: the rest of the state.
pub type VernacstateNonPstate = (
  @library.SynterpFrozen,
  @library.LibSynterpState,
  @library.InterpFrozen,
  @library.LibrarySegment[@library.InterpFrozen],
)

///|
/// [Stm.pstate]: parts of the system state that are morally part of the
/// proof state.
pub fn VernacstateStm::pstate(
  s : Vernacstate,
) -> VernacstatePstate raise @library.NotFound {
  let st = s.interp.system.summary
  // OCaml evaluates the components of the tuple right to left
  let c2 = st.project_from_summary(@engine.evar_counter_summary_tag)
  let c1 = st.project_from_summary(@engine.meta_counter_summary_tag)
  (s.interp.lemmas, c1, c2)
}

///|
/// [Stm.set_pstate]
pub fn VernacstateStm::set_pstate(
  s : Vernacstate,
  pstate : VernacstatePstate,
) -> Vernacstate raise {
  let (pstate, c1, c2) = pstate
  // OCaml evaluates the fields of the record right to left
  let system = vst_isys_replace_summary(
    s.interp.system,
    {
      let st = s.interp.system.summary
      let st = st.modify_summary(@engine.meta_counter_summary_tag, c1)
      let st = st.modify_summary(@engine.evar_counter_summary_tag, c2)
      st
    },
  )
  let lemmas = VernacstateDeclare::copy_terminators(
    src=s.interp.lemmas,
    tgt=pstate,
  )
  { ..s, interp: { ..s.interp, lemmas, system, }, }
}

///|
/// [Stm.non_pstate]
pub fn VernacstateStm::non_pstate(s : Vernacstate) -> VernacstateNonPstate {
  let system = s.interp.system
  let st = system.summary
  let st = st.remove_from_summary(@engine.meta_counter_summary_tag)
  let st = st.remove_from_summary(@engine.evar_counter_summary_tag)
  (s.synterp.summary, s.synterp.lib, st, system.lib)
}

///|
/// [Stm.same_env]: checks if two states have the same [Environ.env]
/// (physical equality).
pub fn VernacstateStm::same_env(
  s1 : Vernacstate,
  s2 : Vernacstate,
) -> Bool raise @library.NotFound {
  let e1 = s1.interp.system.summary.project_from_summary(
    @library.global_env_summary_tag,
  )
  let e2 = s2.interp.system.summary.project_from_summary(
    @library.global_env_summary_tag,
  )
  physical_equal(e1, e2)
}

///|
/// [Stm.make_shallow]: calls [Lib.drop_objects] on the state.
pub fn VernacstateStm::make_shallow(st : Vernacstate) -> Vernacstate {
  // OCaml evaluates the fields of the record right to left
  let synterp = vst_synterp_make_shallow(st.synterp)
  let interp = vst_interp_make_shallow(st.interp)
  { interp, synterp, }
}
