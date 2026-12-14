// Port of vernac/declare.ml, fourth part: interactive proofs (modules
// [Proof_ending], [Proof_info], [Proof_object] and [Proof]). See declare.mbt
// for the names and deviations.

///|
/// [Proof_ending.t]
priv enum DclProofEnding {
  DclRegular
  DclEndObligation(DclObligationQedInfo)
  DclEndEquations(
    hook~ : (OblState, @list.List[@kernel.KerName], @engine.EvarMap) -> OblState raise,
    i~ : String,
    types~ : @list.List[
      (
        @kernel.Env,
        Int32,
        @engine.EvarInfo,
        @engine.ENamedContext,
        @kernel.Constr,
      ),
    ],
    sigma~ : @engine.EvarMap,
  )
}

///|
/// [Proof_info.t]
priv struct DclProofInfo {
  /// cinfo contains each individual constant info in a mutual decl
  cinfo : @list.List[CInfo[Unit]]
  info : DeclareInfo
  proof_ending : DclProofEnding
  /// None = not recursive. thms and compute guard are specific only to
  /// start_definition + regular terminator, so we could make this per-proof
  /// kind
  possible_guard : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance])?
}

///|
/// [Proof_info.make ~cinfo ~info ?possible_guard ?proof_ending ()]
fn dcl_proof_info_make(
  cinfo~ : @list.List[CInfo[Unit]],
  info~ : DeclareInfo,
  possible_guard? : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance]),
  proof_ending~ : DclProofEnding = DclRegular,
) -> DclProofInfo {
  { cinfo, info, possible_guard, proof_ending, }
}

///|
/// [Proof.proof_object] (= [Proof_object.t]): a closed proof, not yet
/// declared.
pub struct ProofObject {
  priv proof_object : DclProofObject
  priv pinfo : DclProofInfo
}

///|
/// [Proof.late_init]: Explicit: explicit Proof command (with loc of
/// "Proof"), Implicit: no Proof command, NotRequired: opened by Next
/// Obligation or similar.
pub(all) enum LateInit {
  Explicit(@lib.Loc?)
  Implicit
  NotRequired
}

///|
/// [Proof.t]: construction of constants using interactive proofs.
pub struct DeclareProof {
  priv endline_tactic : @tactics.GlobGenericTactic?
  priv using_ : DclProofUsing
  /// Explicit if Proof was used, Implicit if we started modifying the proof
  /// before Proof was used
  priv has_late_init : LateInit?
  priv proof : @proofs.Proof
  /// The initial universe context (for the statement)
  priv initial_euctx : @engine.UState
  priv pinfo : DclProofInfo
  /// Local constants to replay at the end of the proof. Invariant: the
  /// global environment already contains these constants, including
  /// non-logical data such as nametab and the like. Note that the evarmap
  /// within Proof.t may also contain side-effects, but these ones are not
  /// yet globally registered.
  priv sideff : DclSideEff
}

// Proof Global manipulation -------------------------------------------------

///|
/// [Proof.get]
pub fn DeclareProof::get(ps : DeclareProof) -> @proofs.Proof {
  ps.proof
}

///|
/// [Proof.get_name]
pub fn DeclareProof::get_name(ps : DeclareProof) -> String {
  ps.proof.data().name
}

///|
/// [Proof.fold ~f p]
pub fn[A] DeclareProof::fold(
  f~ : (@proofs.Proof) -> A raise,
  p : DeclareProof,
) -> A raise {
  f(p.proof)
}

///|
/// [Proof.map ~f p]
pub fn DeclareProof::map(
  f~ : (@proofs.Proof) -> @proofs.Proof raise,
  p : DeclareProof,
) -> DeclareProof raise {
  { ..p, proof: f(p.proof), }
}

///|
/// [Proof.map_fold ~f p]
pub fn[A] DeclareProof::map_fold(
  f~ : (@proofs.Proof) -> (@proofs.Proof, A) raise,
  p : DeclareProof,
) -> (DeclareProof, A) raise {
  let (proof, res) = f(p.proof)
  ({ ..p, proof, }, res)
}

///|
/// [Proof.map_fold_endline ~f ps]
pub fn[A] DeclareProof::map_fold_endline(
  f~ : (@tactics.GlobGenericTactic?, @proofs.Proof) -> (@proofs.Proof, A) raise,
  ps : DeclareProof,
) -> (DeclareProof, A) raise {
  let (newpr, ret) = f(ps.endline_tactic, ps.proof)
  let ps = { ..ps, proof: newpr, }
  (ps, ret)
}

///|
/// [Proof.compact]: compacts the representation of the proof by pruning
/// all intermediate terms.
pub fn DeclareProof::compact(pf : DeclareProof) -> DeclareProof {
  { ..pf, proof: pf.proof.compact(), }
}

///|
/// [Proof.set_endline_tactic tac ps]: sets the tactic to be used when a
/// tactic line is closed with [...]
pub fn DeclareProof::set_endline_tactic(
  tac : @tactics.GlobGenericTactic,
  ps : DeclareProof,
) -> DeclareProof {
  { ..ps, endline_tactic: Some(tac), }
}

///|
/// [Proof.finish_late_init ps explicit]
pub fn DeclareProof::finish_late_init(
  ps : DeclareProof,
  explicit : LateInit,
) -> DeclareProof {
  let using_ = match ps.using_ {
    ExplicitUsing(_) => ps.using_
    MissingUsing(_) => {
      let proofloc = match explicit {
        Explicit(loc) => loc
        NotRequired | Implicit => None
      }
      MissingUsing(proofloc)
    }
  }
  { ..ps, using_, has_late_init: Some(explicit), }
}

///|
/// [Proof.has_late_init]
pub fn DeclareProof::has_late_init(ps : DeclareProof) -> LateInit? {
  ps.has_late_init
}

///|
/// [initialize_named_context_for_proof ()]
fn dcl_initialize_named_context_for_proof() -> @kernel.NamedContextVal raise {
  let sign = @library.Global::named_context()
  // List.fold_right: the oldest declaration (last of the list) first
  let mut signv = @kernel.empty_named_context_val
  for d in sign.rev() {
    let id = d.id()
    let d : @kernel.NamedDecl = if @interp.variable_opacity(id) {
      match d {
        NLocalDef(id, r, _, t) => NLocalAssum(id, r, t)
        NLocalAssum(_) => d
      }
    } else {
      d
    }
    signv = signv.push(SecVar, d)
  }
  signv
}

///|
/// [start_proof_core ~name ~pinfo ?using sigma goals]
fn dcl_start_proof_core(
  name~ : String,
  pinfo~ : DclProofInfo,
  using_? : @sorted_set.SortedSet[String],
  sigma : @engine.EvarMap,
  goals : @list.List[(@kernel.NamedContextVal?, @kernel.Constr)],
) -> DeclareProof raise {
  // In ?sign, we remove the bodies of variables in the named context marked
  // "opaque", this is a hack tho, see #10446, and build_constant_by_tactic
  // uses a different method that would break program_inference_hook
  let poly = pinfo.info.poly
  let typing_flags = pinfo.info.typing_flags
  let goals = goals.map(g => {
    let (sign, typ) = g
    let sign = match sign {
      None => dcl_initialize_named_context_for_proof()
      Some(sign) => sign
    }
    (@library.Global::env_of_context(sign), typ)
  })
  let proof = @proofs.Proof::start(name~, poly~, typing_flags?, sigma, goals)
  let initial_euctx = proof.data().sigma.ustate()
  {
    proof,
    has_late_init: None,
    endline_tactic: None,
    using_: dcl_make_using(using_),
    initial_euctx,
    pinfo,
    sideff: dcl_side_eff_empty(),
  }
}

///|
/// [start_core ~info ~cinfo ?proof_ending ?using sigma]
fn dcl_start_core(
  info~ : DeclareInfo,
  cinfo~ : CInfo[@kernel.Constr],
  proof_ending? : DclProofEnding,
  using_? : @sorted_set.SortedSet[String],
  sigma : @engine.EvarMap,
) -> DeclareProof raise {
  let name = cinfo.name
  let typ = cinfo.typ
  check_exists(name)
  let cinfo = @list.List([dcl_cinfo_with_typ(cinfo, ())])
  let pinfo = dcl_proof_info_make(cinfo~, info~, proof_ending?)
  dcl_start_proof_core(name~, pinfo~, using_?, sigma, @list.List([(None, typ)]))
}

///|
/// [Proof.start ~info ~cinfo ?using sigma]: starts a proof of [cinfo]. The
/// proof is started in the evar map [sigma] (which can typically contain
/// universe constraints).
pub fn DeclareProof::start(
  info~ : DeclareInfo,
  cinfo~ : CInfo[@kernel.Constr],
  using_? : @sorted_set.SortedSet[String],
  sigma : @engine.EvarMap,
) -> DeclareProof raise {
  dcl_start_core(info~, cinfo~, using_?, sigma)
}

///|
/// [start_dependent ~info ~cinfo ~name ~proof_ending goals]
fn dcl_start_dependent(
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[Unit]],
  name~ : String,
  proof_ending~ : DclProofEnding,
  goals : @engine.Telescope,
) -> DeclareProof raise {
  let poly = info.poly
  let typing_flags = info.typing_flags
  let proof = @proofs.Proof::dependent_start(name~, poly~, typing_flags?, goals)
  let initial_euctx = proof.data().sigma.ustate()
  let pinfo = dcl_proof_info_make(info~, cinfo~, proof_ending~)
  {
    proof,
    has_late_init: None,
    endline_tactic: None,
    using_: dcl_make_using(None),
    initial_euctx,
    pinfo,
    sideff: dcl_side_eff_empty(),
  }
}

///|
/// [Proof.start_derive ~name ~info ~cinfo goals]: interactive proofs with
/// multiple dependent goals (experimental).
pub fn DeclareProof::start_derive(
  name~ : String,
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[Unit]],
  goals : @engine.Telescope,
) -> DeclareProof raise {
  let proof_ending = DclRegular
  dcl_start_dependent(info~, cinfo~, name~, proof_ending~, goals)
}

///|
/// [Proof.start_equations ~name ~info ~hook ~types sigma goals]
/// (experimental).
pub fn DeclareProof::start_equations(
  name~ : String,
  info~ : DeclareInfo,
  hook~ : (OblState, @list.List[@kernel.KerName], @engine.EvarMap) -> OblState raise,
  types~ : @list.List[
    (
      @kernel.Env,
      Int32,
      @engine.EvarInfo,
      @engine.ENamedContext,
      @kernel.Constr,
    ),
  ],
  sigma : @engine.EvarMap,
  goals : @engine.Telescope,
) -> DeclareProof raise {
  let proof_ending = DclEndEquations(hook~, i=name, types~, sigma~)
  dcl_start_dependent(name~, cinfo=@list.List([]), info~, proof_ending~, goals)
}

///|
/// [Proof.start_definition ~info ~cinfo ?using sigma]: pretty much
/// internal, used by the Lemma vernaculars.
pub fn DeclareProof::start_definition(
  info~ : DeclareInfo,
  cinfo~ : CInfo[@kernel.Constr],
  using_? : SectionSubsetExpr,
  sigma : @engine.EvarMap,
) -> DeclareProof raise {
  let name = cinfo.name
  let typ = cinfo.typ
  let args = cinfo.args
  let init_tac = @tactics.auto_intros_tac(args)
  let pinfo = dcl_proof_info_make(
    cinfo=@list.List([dcl_cinfo_with_typ(cinfo, ())]),
    info~,
  )
  let env = @library.Global::env()
  let using_ = match using_ {
    None => None
    Some(u) =>
      Some(dcl_interp_proof_using_cinfo(env, sigma, @list.List([cinfo]), u))
  }
  let lemma = dcl_start_proof_core(
    name~,
    pinfo~,
    using_?,
    sigma,
    @list.List([(None, typ)]),
  )
  DeclareProof::map(lemma, f=p => {
    @proofs.Proof::run_tactic(@library.Global::env(), init_tac, p).0
  })
}

///|
/// The temporary declaration of notations for the time of the proofs of a
/// mutual definition.
fn[C] dcl_add_temporary_notations(
  info : DeclareInfo,
  cinfo : @list.List[CInfo[C]],
  typ_of : (C) -> @kernel.Constr,
) -> Unit raise {
  // Temporary declaration of notations for the time of the proofs
  let ntn_env = {
    // We simulate the goal context in which the fixpoint bodies have to be
    // proved (exact relevance does not matter)
    let make_decl = (c : CInfo[C]) => {
      (
        @kernel.VarStatus::ProofVar,
        @kernel.NamedDecl::NLocalAssum(
          c.name,
          @kernel.Relevance::Relevant,
          typ_of(c.typ),
        ),
      )
    }
    @library.Global::env().push_named_context(cinfo.map(make_decl))
  }
  let local_ = info.scope is Discharge
  for ntn in info.ntns {
    add_notation_interpretation(local_~, ntn_env, ntn)
  }
}

///|
/// [List.map2] (raising [Invalid_argument], an anomaly here, on lists of
/// different lengths).
fn[A, B, C] dcl_list_map2(
  f : (A, B) -> C raise,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] raise {
  if l1.length() != l2.length() {
    abort("List.map2: lists of different lengths")
  }
  let res : Array[C] = []
  for ab in l1.zip(l2) {
    res.push(f(ab.0, ab.1))
  }
  @list.List(res)
}

///|
/// The named context in which the bodies of a mutual definition are proved:
/// the section context with the constants being defined as hypotheses.
fn dcl_mutual_sign(
  cinfo : @list.List[CInfo[@kernel.Constr]],
  fixrs : @list.List[@kernel.Relevance],
) -> @kernel.NamedContextVal raise {
  // List.fold_left2 f init l1 l2 evaluates l2, l1 and then init
  if cinfo.length() != fixrs.length() {
    abort("List.fold_left2: lists of different lengths")
  }
  let mut sign = dcl_initialize_named_context_for_proof()
  for cr in cinfo.zip(fixrs) {
    let (c, r) = cr
    let decl : @kernel.NamedDecl = NLocalAssum(c.name, r, c.typ)
    sign = sign.push(ProofVar, decl)
  }
  sign
}

///|
/// [Proof.start_mutual_definitions ~info ~cinfo ~bodies ~possible_guard
/// ?using sigma]: pretty much internal, used by mutual Lemma / Fixpoint
/// vernaculars.
pub fn DeclareProof::start_mutual_definitions(
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[@kernel.Constr]],
  bodies~ : @list.List[@kernel.Constr?],
  possible_guard~ : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance]),
  using_? : SectionSubsetExpr,
  sigma : @engine.EvarMap,
) -> DeclareProof raise {
  let intro_tac = (c : CInfo[@kernel.Constr]) => {
    @tactics.auto_intros_tac(c.args)
  }
  let (possible_guard, fixrs) = possible_guard
  let cinfo2 = cinfo
  let init_tac = {
    // This is the case for hybrid proof mode / definition fixpoint, where
    // terms for some constants are given with :=
    let tacl = bodies.map(b => {
      match b {
        Some(b) => @tactics.exact_no_check(b)
        None => @tactics.tcl_idtac()
      }
    })
    dcl_list_map2(
      (tac, thm) => @tactics.tcl_then(tac, intro_tac(thm)),
      tacl,
      cinfo2,
    )
  }
  match cinfo2 {
    Empty => @lib.CErrors::anomaly(@lib.str("No proof to start."))
    More(first, tail=_) as thms => {
      let name = first.name
      let pinfo = dcl_proof_info_make(
        cinfo=cinfo.map(c => dcl_cinfo_with_typ(c, ())),
        info~,
        possible_guard=(possible_guard, fixrs),
      )
      // start_lemma has the responsibility to add (name, impargs, typ) to
      // thms, once Info.t is more refined this won't be necessary
      let env = @library.Global::env()
      let sign = dcl_mutual_sign(cinfo2, fixrs)
      let using_ = match using_ {
        None => None
        Some(u) => Some(dcl_interp_proof_using_cinfo(env, sigma, cinfo2, u))
      }
      let goals = thms.map(c => (Some(sign), c.typ))
      let lemma = dcl_start_proof_core(name~, pinfo~, using_?, sigma, goals)
      let n = thms.length()
      let lemma = DeclareProof::map(lemma, f=p => {
        @proofs.Proof::run_tactic(
          @library.Global::env(),
          @engine.tcl_focus(1, n, @engine.tcl_dispatch(init_tac)),
          p,
        ).0
      })
      dcl_add_temporary_notations(info, cinfo, t => t)
      lemma
    }
  }
}

///|
/// [Proof.start_mutual_definitions_refine ~info ~cinfo ~bodies
/// ~possible_guard ?using sigma]: pretty much internal, used by mutual
/// Lemma / Fixpoint vernaculars with #[refine].
pub fn DeclareProof::start_mutual_definitions_refine(
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[@kernel.Constr]],
  bodies~ : @list.List[@kernel.Constr?],
  possible_guard~ : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance]),
  using_? : SectionSubsetExpr,
  sigma : @engine.EvarMap,
) -> DeclareProof raise {
  let (future_goals, sigma) = sigma.pop_future_goals()
  let gls = future_goals.comb().rev()
  let sigma = sigma.push_future_goals()
  let intro_tac = (c : CInfo[@kernel.Constr]) => {
    @tactics.auto_intros_tac(c.args)
  }
  let fixrs = possible_guard.1
  let init_tac = {
    let tacl = bodies.map(b => {
      match b {
        Some(body) => @proofs.refine(typecheck=false, sigma => (sigma, body))
        None => @tactics.tcl_idtac()
      }
    })
    dcl_list_map2(
      (tac, thm) => @tactics.tcl_then(tac, intro_tac(thm)),
      tacl,
      cinfo,
    )
  }
  match cinfo {
    Empty => @lib.CErrors::anomaly(@lib.str("No proof to start."))
    More(first, tail=_) as thms => {
      let name = first.name
      let pinfo = dcl_proof_info_make(
        cinfo=cinfo.map(c => dcl_cinfo_with_typ(c, ())),
        info~,
        possible_guard~,
      )
      // start_lemma has the responsibility to add (name, impargs, typ) to
      // thms, once Info.t is more refined this won't be necessary
      let env = @library.Global::env()
      let sign = dcl_mutual_sign(cinfo, fixrs)
      let using_ = match using_ {
        None => None
        Some(u) => Some(dcl_interp_proof_using_cinfo(env, sigma, cinfo, u))
      }
      let goals = thms.map(c => (Some(sign), c.typ))
      let lemma = dcl_start_proof_core(name~, pinfo~, using_?, sigma, goals)
      let n = thms.length()
      let lemma = DeclareProof::map(lemma, f=p => {
        @proofs.Proof::run_tactic(
          @library.Global::env(),
          @tactics.tcl_thenlist(
            @list.List([
              @engine.tcl_focus(1, n, @engine.tcl_dispatch(init_tac)),
              @engine.PvUnsafe::tcl_newgoals(
                @list.List(gls.map(@engine.with_empty_state)),
              ),
              @tactics.reduce_after_refine(),
            ]),
          ),
          p,
        ).0
      })
      dcl_add_temporary_notations(info, cinfo, t => t)
      lemma
    }
  }
}

///|
/// [Proof.get_used_variables]: gets the set of variables declared to be
/// used by the proof. None means no "Proof using" or #[using] was given.
pub fn DeclareProof::get_used_variables(
  pf : DeclareProof,
) -> @sorted_set.SortedSet[String]? {
  dcl_get_using(pf.using_)
}

///|
/// [Proof.definition_scope]
pub fn DeclareProof::definition_scope(
  ps : DeclareProof,
) -> @library.DefinitionScope {
  ps.pinfo.info.scope
}

///|
let dcl_auto_clear : @library.Getter[Bool] = dcl_declare_option(
  ["Proof", "Using", "Clear", "Unused"],
  false,
)

///|
/// [Proof.set_used_variables ps ~using]
pub fn DeclareProof::set_used_variables(
  ps : DeclareProof,
  using_~ : @sorted_set.SortedSet[String]?,
) -> DeclareProof raise {
  let using_ = match (ps.using_, using_) {
    (MissingUsing(_), Some(using_)) => Some(using_)
    (ExplicitUsing(using_), None) => Some(using_)
    (ExplicitUsing(_), Some(_)) =>
      @lib.CErrors::user_err(
        @lib.str("Used section variables can be declared only once."),
      )
    (MissingUsing(_), None) => None
  }
  match using_ {
    None => ps
    Some(using_) => {
      let env = @library.Global::env()
      let kept = env.really_needed(using_)
      let vars_of = (env : @kernel.Env, c : @kernel.Constr) => {
        env.global_vars_set(c)
      }
      // add any letins which only depend on kept variables
      let aux = (
        env : @kernel.Env,
        _status : @kernel.VarStatus,
        entry : @kernel.NamedDecl,
        kept : @sorted_set.SortedSet[String],
      ) => {
        match entry {
          NLocalAssum(_) => kept
          NLocalDef(x, _, bo, ty) =>
            if kept.contains(x) {
              kept
            } else {
              let vars = vars_of(env, bo).union(vars_of(env, ty))
              if vars.is_subset(kept) {
                kept.insert(x)
              } else {
                kept
              }
            }
        }
      }
      let kept = env.fold_named_context(aux, init=kept)
      let proof = if (dcl_auto_clear.get)() {
        @proofs.Proof::set_used_variables(env, kept~, ps.proof)
      } else {
        ps.proof
      }
      { ..ps, proof, using_: ExplicitUsing(kept), }
    }
  }
}

///|
/// [interpret_proof_using pstate using]
fn dcl_interpret_proof_using(
  pstate : DeclareProof,
  using_ : SectionSubsetExpr,
) -> @sorted_set.SortedSet[String] raise {
  let env = @library.Global::env()
  let pf = DeclareProof::get(pstate)
  let (sigma, _) = pf.get_proof_context()
  let initial_goals = (pf : @proofs.Proof) => {
    @engine.initial_goals(pf.data().entry)
  }
  let terms = initial_goals(DeclareProof::get(pstate)).map(g => g.2)
  ProofUsing::definition_using(env, sigma, using_~, terms~)
}

///|
/// [Proof.set_proof_using ps using]: sets the section variables assumed by
/// the proof, returns its closure (w.r.t. type dependencies and let-ins
/// covered by it). With [None], get the variables from the "using"
/// attribute.
pub fn DeclareProof::set_proof_using(
  pstate : DeclareProof,
  using_ : SectionSubsetExpr?,
) -> DeclareProof raise {
  let using_ = match using_ {
    None => None
    Some(u) => Some(dcl_interpret_proof_using(pstate, u))
  }
  DeclareProof::set_used_variables(pstate, using_~)
}

///|
/// [Proof.get_open_goals]
pub fn DeclareProof::get_open_goals(ps : DeclareProof) -> Int32 {
  let { goals, stack, sigma, .. } = ps.proof.data()
  let mut n = 0
  for s in stack {
    n = n + s.0.length() + s.1.length()
  }
  goals.length() + n + sigma.shelf().length()
}

///|
let dcl_warn_remaining_shelved_goals : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="remaining-shelved-goals",
  category=@lib.CoreCategories::tactics(),
  _ => @lib.str("The proof has remaining shelved goals."),
)

///|
let dcl_warn_given_up : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="remaining-given-up",
  category=@lib.CoreCategories::tactics(),
  _ => @lib.str("The proof has given up (admitted) goals."),
)

///|
let dcl_warn_remaining_unresolved_evars : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="remaining-unresolved-evars",
  category=@lib.CoreCategories::tactics(),
  _ => @lib.str("The proof has unresolved variables."),
)

///|
/// [open_proof_kind]
pub(all) enum DeclareOpenProofKind {
  OpenGoals
  /// true = at least some of the evars in the proof term are given up
  NonGroundResult(Bool)
}

///|
/// [Proof.OpenProof] (not exported upstream): an attempt to save an
/// incomplete proof.
pub(all) suberror DeclareOpenProof {
  DeclareOpenProof(String, DeclareOpenProofKind)
}

///|
/// [Proof.NotGuarded]: no combination of decreasing arguments makes the
/// (co)fixpoints of a proof guarded.
pub(all) suberror NotGuarded {
  NotGuarded(
    @kernel.Env,
    @engine.EvarMap,
    (@kernel.Env, Int32, @kernel.CoFixGuardError)?,
    @list.List[(@kernel.Env, Int32, @list.List[Int32], @kernel.FixGuardError)],
    @kernel.RecDecl,
  )
}

///|
fn dcl_explain_open_proof(
  pid : String,
  reason : DeclareOpenProofKind,
) -> @lib.Pp {
  let ppreason = match reason {
    OpenGoals => @lib.str("(there are remaining open goals)")
    NonGroundResult(has_given_up) =>
      @lib.str("(the proof term is not complete") +
      (if has_given_up {
        @lib.str(" because of given up (admitted) goals")
      } else {
        @lib.mt()
      }) +
      @lib.str(")")
  }
  let how_to_admit = match reason {
    OpenGoals | NonGroundResult(false) => @lib.mt()
    NonGroundResult(true) =>
      @lib.fnl() +
      @lib.str(
        "If this is really what you want to do, use Admitted in place of Qed.",
      )
  }
  @lib.str(" (in proof ") +
  @lib.str(pid) +
  @lib.str("): ") +
  @lib.str("Attempt to save an incomplete proof") +
  @lib.spc() +
  ppreason +
  @lib.str(".") +
  how_to_admit
}

///|
fn init {
  @lib.CErrors::register_handler(e => {
    match e {
      DeclareOpenProof(pid, reason) => Some(dcl_explain_open_proof(pid, reason))
      _ => None
    }
  })
  @lib.CErrors::register_handler(e => {
    himsg_wrap_unhandled(
      e => match e {
        NotGuarded(env, sigma, cofix_err, fix_errs, rec_declaration) =>
          Some(
            explain_not_guarded(
              env,
              sigma,
              cofix_err,
              fix_errs,
              rec_declaration,
            ),
          )
        _ => None
      },
      e,
    )
  })
  // [Ind_tables.declare_definition_scheme := declare_definition_scheme]
  @tactics.declare_definition_scheme.val = (univs, name, effs, c) => {
    dcl_declare_definition_scheme(univs~, name~, effs~, c)
  }
  // [Ind_tables.register_definition_scheme := register_definition_scheme]
  @tactics.register_definition_scheme.val = (internal, name, const_, univs, loc) => {
    dcl_register_definition_scheme(internal~, name~, const_~, univs~, loc?)
  }
}

///|
/// [raise_non_ground_proof evd pid c]
fn[A] dcl_raise_non_ground_proof(
  evd : @engine.EvarMap,
  pid : String,
  c : @kernel.Constr,
) -> A raise {
  let has_given_up = {
    let given_up = evd.given_up()
    let mut found = false
    fn aux(c : @kernel.Constr) -> Unit {
      if !found {
        match @engine.kind(evd, c) {
          Evar(e, _) => if given_up.contains(e) { found = true }
          _ => ()
        }
        if !found {
          @engine.iter_e(evd, aux, c)
        }
      }
    }

    aux(c)
    found
  }
  raise DeclareOpenProof(pid, NonGroundResult(has_given_up))
}

///|
/// [check_incomplete_proof evd]
fn dcl_check_incomplete_proof(evd : @engine.EvarMap) -> Unit raise {
  if evd.has_shelved() {
    dcl_warn_remaining_shelved_goals.warn(())
  } else if evd.has_given_up() {
    dcl_warn_given_up.warn(())
  } else if evd.has_undefined() {
    dcl_warn_remaining_unresolved_evars.warn(())
  }
}

///|
/// [prepare_proof ?warn_incomplete proof]. XXX: This is still separate from
/// close_proof below due to drop_pt in the STM.
fn dcl_prepare_proof(
  warn_incomplete~ : Bool = true,
  ps : DeclareProof,
) -> ClosedProofOutput raise {
  let { proof, pinfo, sideff, .. } = ps
  let { name: pid, entry, poly, sigma: evd, .. } = proof.data()
  let initial_goals = @engine.initial_goals(entry)
  if !proof.is_done() {
    raise DeclareOpenProof(pid, OpenGoals)
  }
  // checks that we closed all brackets ("}")
  let _ : @proofs.Proof = proof.unfocus_all()
  let eff = dcl_side_eff_make(evd.eval_side_effects())
  let evd = evd.minimize_universes(poly~)
  let to_constr = (c : @kernel.Constr) => {
    match @engine.to_constr_opt(evd, c) {
      Some(p) => p
      None => dcl_raise_non_ground_proof(evd, pid, c)
    }
  }
  let proofs = initial_goals.map(g => {
    let (_, body, typ) = g
    // OCaml evaluates the components of the pair right to left
    let typ = to_constr(typ)
    let body = to_constr(body)
    (body, typ)
  })
  let (proofs, evd) = match pinfo.possible_guard {
    None => (proofs, evd)
    Some((possible_guard, fixrelevances)) => {
      let env = @kernel.push_private_constants(
        @library.Global::env(),
        eff.private_,
      )
      let fixbodies = proofs.map(p => p.0)
      let fixtypes = proofs.map(p => p.1)
      let fixrelevances = fixrelevances.map(r => {
        @engine.ERelevance::kind(evd, r)
      })
      let rec_declaration = dcl_prepare_recursive_declaration(
        pinfo.cinfo,
        fixtypes,
        fixrelevances,
        fixbodies,
      )
      let typing_flags = pinfo.info.typing_flags
      let (proofs, _sigma, _) = dcl_make_recursive_bodies(
        sigma=evd,
        env,
        typing_flags~,
        possible_guard~,
        rec_declaration~,
      )
      (proofs, evd)
    }
  }
  let proofs = proofs.map(p => (p.0, Some(p.1)))
  if warn_incomplete {
    dcl_check_incomplete_proof(evd)
  }
  {
    output_entries: proofs,
    output_ustate: evd.ustate(),
    output_sideff: dcl_side_eff_concat(eff, sideff),
  }
}

///|
/// [List.combinations [[a;b];[c;d]]] = [[a;c];[a;d];[b;c];[b;d]]
fn[A] dcl_list_combinations(
  l : @list.List[@list.List[A]],
) -> @list.List[@list.List[A]] {
  match l {
    Empty => @list.List([@list.List([])])
    More(l, tail=ll) => {
      let res = dcl_list_combinations(ll)
      let out : Array[@list.List[A]] = []
      for x in l {
        for r in res {
          out.push(r.prepend(x))
        }
      }
      @list.List(out)
    }
  }
}

///|
/// [Proof.control_only_guard]
pub fn DeclareProof::control_only_guard(ps : DeclareProof) -> Unit raise {
  let { proof, pinfo, .. } = ps
  let { entry, sigma, .. } = proof.data()
  let initial_goals = @engine.initial_goals(entry)
  let proofs = initial_goals.map(g => {
    let (_, body, typ) = g
    // OCaml evaluates the components of the pair right to left
    let typ = @engine.nf_evar(sigma, typ)
    let body = @engine.nf_evar(sigma, body)
    (body, typ)
  })
  let eff = sigma.eval_side_effects()
  let env = @kernel.push_private_constants(
    @library.Global::env(),
    @engine.seff_private(eff),
  )
  match pinfo.possible_guard {
    None =>
      for p in proofs {
        @pretyping.control_only_guard(env, sigma, p.0)
      }
    Some((possible_guard, fixrelevances)) => {
      let fixbodies = proofs.map(p => p.0)
      let fixtypes = proofs.map(p => p.1)
      let rec_declaration = dcl_prepare_recursive_edeclaration(
        sigma,
        pinfo.cinfo,
        fixtypes,
        fixrelevances,
        fixbodies,
      )
      // [raise Exit] is [return]
      let cofix_error : (@kernel.Env, Int32, @kernel.CoFixGuardError)? = if possible_guard.possibly_cofix {
        try
          @pretyping.control_only_guard(
            env,
            sigma,
            @kernel.Constr::CoFix({ index: 0, decl: rec_declaration, }),
          )
        catch {
          e =>
            match @lib.Loc::strip(e) {
              @pretyping.PretypeError(
                env,
                _,
                TypingError(IllFormedRecBody(CoFixGuardError(why), _, i, _, _)),
              ) => Some((env, i, why))
              _ => raise e
            }
          // no error: [raise Exit]
        } noraise {
          _ => return
        }
      } else {
        None
      }
      let combinations = dcl_list_combinations(
        possible_guard.possible_fix_indices,
      )
      let fix_errors : Array[
        (@kernel.Env, Int32, @list.List[Int32], @kernel.FixGuardError),
      ] = []
      for lv in combinations {
        try
          @pretyping.control_only_guard(
            env,
            sigma,
            @kernel.Constr::Fix({
              recindxs: lv.to_array(),
              index: 0,
              decl: rec_declaration,
            }),
          )
        catch {
          e =>
            match @lib.Loc::strip(e) {
              @pretyping.PretypeError(
                env,
                _,
                TypingError(IllFormedRecBody(FixGuardError(why), _, i, _, _)),
              ) => fix_errors.push((env, i, lv, why))
              _ => raise e
            }
        } noraise {
          _ => return
        }
      }
      raise NotGuarded(
        env,
        sigma,
        cofix_error,
        @list.List(fix_errors),
        rec_declaration,
      )
    }
  }
}

///|
/// [Proof.return_proof]: requires a complete proof.
pub fn DeclareProof::return_proof(p : DeclareProof) -> ClosedProofOutput raise {
  dcl_prepare_proof(p)
}

///|
/// [Proof.close_proof ?warn_incomplete ~opaque ~keep_body_ucst_separate
/// proof]
pub fn DeclareProof::close_proof(
  warn_incomplete? : Bool,
  opaque_~ : OpacityFlag,
  keep_body_ucst_separate~ : Bool,
  proof : DeclareProof,
) -> ProofObject raise {
  let opaque_ = match opaque_ {
    Opaque => true
    Transparent => false
  }
  let keep_body_ucst_separate = if keep_body_ucst_separate {
    Some(proof.initial_euctx)
  } else {
    None
  }
  {
    proof_object: DefaultProof(
      proof=dcl_prepare_proof(warn_incomplete?, proof),
      opaque_~,
      using_=proof.using_,
      keep_body_ucst_separate~,
    ),
    pinfo: proof.pinfo,
  }
}

///|
/// [Proof.close_future_proof ~feedback_id proof fpl]
pub fn DeclareProof::close_future_proof(
  feedback_id~ : @lib.Stateid,
  proof : DeclareProof,
  fpl : Future[ClosedProofOutput],
) -> ProofObject {
  {
    proof_object: DeferredOpaqueProof(
      deferred_proof=fpl,
      using_=proof.using_,
      initial_proof_data=proof.proof.data(),
      feedback_id~,
      initial_euctx=proof.initial_euctx,
    ),
    pinfo: proof.pinfo,
  }
}

///|
/// [Proof.update_sigma_univs ugraph p]: update the proof's universe
/// information typically after a side-effecting command (e.g. a sublemma
/// definition) has been run inside it.
pub fn DeclareProof::update_sigma_univs(
  ugraph : @kernel.UGraph,
  p : DeclareProof,
) -> DeclareProof raise {
  DeclareProof::map(f=pr => @proofs.Proof::update_sigma_univs(ugraph, pr), p)
}

///|
/// [Proof.by env tac pf]: applies tactic [tac] to the 1st subgoal of the
/// current focused proof. Returns [false] if an unsafe tactic has been used.
pub fn DeclareProof::by(
  env : @kernel.Env,
  tac : @engine.Tactic[Unit],
  pf : DeclareProof,
) -> (DeclareProof, Bool) raise {
  let (pf, safe) = DeclareProof::map_fold(
    f=p => @proofs.Proof::solve(env, @proofs.select_nth(1), None, tac, p),
    pf,
  )
  let (proof, eff) = dcl_register_side_effects(pf.proof)
  let sideff = dcl_side_eff_concat(eff, pf.sideff)
  ({ ..pf, proof, sideff, }, safe)
}

///|
/// [Proof.get_goal_context pf i]: the context of the [i]th subgoal of the
/// current focused proof.
pub fn DeclareProof::get_goal_context(
  pf : DeclareProof,
  i : Int32,
) -> (@engine.EvarMap, @kernel.Env) raise {
  let p = DeclareProof::get(pf)
  p.get_goal_context_gen(i)
}

///|
/// [Proof.get_current_context pf]: the context of the current focused goal.
pub fn DeclareProof::get_current_context(
  pf : DeclareProof,
) -> (@engine.EvarMap, @kernel.Env) raise {
  let p = DeclareProof::get(pf)
  p.get_proof_context()
}

// Admitting a lemma-like constant ---------------------------------------------

///|
let dcl_warn_admitted_proof : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="admitted-proof",
  category=@lib.CoreCategories::vernacular(),
  default=Disabled,
  _ => @lib.str("A proof was admitted."),
)

///|
let dcl_get_keep_admitted_vars : @library.Getter[Bool] = dcl_declare_option(
  ["Keep", "Admitted", "Variables"],
  true,
)

///|
fn dcl_compute_proof_using_for_admitted(
  pinfo : DclProofInfo,
  proof : DeclareProof,
  typs : @list.List[@kernel.Constr],
  iproof : @proofs.Proof,
) -> @sorted_set.SortedSet[String]? {
  if !(dcl_get_keep_admitted_vars.get)() || !@library.Lib::sections_are_opened() {
    None
  } else {
    match DeclareProof::get_used_variables(proof) {
      Some(_) as x => x
      None => {
        let pproofs = iproof.partial_proof()
        let env = @library.Global::env()
        let sigma = iproof.data().sigma
        let union_all = (l : @list.List[@sorted_set.SortedSet[String]]) => {
          let mut s : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
          for x in l {
            s = s.union(x)
          }
          s
        }
        let ids_def = union_all(
          pproofs.map(c => @engine.global_vars_set(env, sigma, c)),
        )
        let ids_typ = union_all(
          typs.map(c => @engine.global_vars_set(env, sigma, c)),
        )
        // [pproof] is evar-normalized by [partial_proof]. We don't count
        // variables appearing only in the type of evars.
        let vars = ids_def.union(ids_typ)
        let vars = match pinfo.possible_guard {
          Some(_) => {
            let mut recvars : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
            for c in pinfo.cinfo {
              recvars = recvars.insert(c.name)
            }
            vars.difference(recvars)
          }
          None => vars
        }
        Some(env.really_needed(vars))
      }
    }
  }
}

///|
fn dcl_check_type_evars_solved(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> Unit raise {
  let evars = @engine.undefined_evars_of_term(sigma, typ)
  if !evars.is_empty() {
    @lib.CErrors::user_err(
      @lib.str(
        "Cannot admit: the statement has unresolved existential variables.",
      ),
    )
  }
}

///|
fn dcl_finish_admitted(
  pm~ : OblState,
  pinfo~ : DclProofInfo,
  sec_vars~ : @sorted_set.SortedSet[String]?,
  typs : @list.List[(@kernel.Constr, @engine.UState)],
) -> OblState raise {
  dcl_warn_admitted_proof.warn(())
  // If the constant was an obligation we need to update the program map
  let { info, cinfo, .. } = pinfo
  match pinfo.proof_ending {
    DclEndObligation(oinfo) => {
      let declare_fun = (uctx : @engine.UState, typ : @kernel.Constr) => {
        let l = dcl_declare_possibly_mutual_parameters(
          info~,
          cinfo~,
          sec_vars~,
          @list.List([(typ, uctx)]),
        )
        match l.head() {
          Some(x) => x
          None => abort("List.hd")
        }
      }
      let (typ, uctx) = match typs {
        More(x, tail=Empty) => x
        _ => abort("Assertion failed: Declare.Proof.finish_admitted")
      }
      dcl_obligation_admitted_terminator(
        pm~,
        typ,
        oinfo,
        declare_fun,
        sec_vars,
        uctx,
      )
    }
    _ => {
      let _ = dcl_declare_possibly_mutual_parameters(
        info~,
        cinfo~,
        sec_vars~,
        typs,
      )
      pm
    }
  }
}

///|
/// [Proof.save_admitted ~pm ~proof]: admit a proof.
pub fn DeclareProof::save_admitted(
  pm~ : OblState,
  proof~ : DeclareProof,
) -> OblState raise {
  let iproof = DeclareProof::get(proof)
  let { entry, poly, .. } = iproof.data()
  let typs = @engine.initial_goals(entry).map(g => g.2)
  let sigma = @engine.EvarMap::from_ustate(proof.initial_euctx)
  let env = @library.Global::env()
  for typ in typs {
    dcl_check_type_evars_solved(env, sigma, typ)
  }
  let sec_vars = dcl_compute_proof_using_for_admitted(
    proof.pinfo,
    proof,
    typs,
    iproof,
  )
  let sigma = sigma.minimize_universes(poly~)
  let uctx = sigma.ustate()
  let typs = typs.map(typ => (@engine.to_constr(sigma, typ), uctx))
  dcl_finish_admitted(pm~, pinfo=proof.pinfo, sec_vars~, typs)
}

// Saving a lemma-like constant ----------------------------------------------

///|
fn dcl_finish_proved_equations(
  pm~ : OblState,
  kind~ : @interp.LogicalKind,
  hook~ : (OblState, @list.List[@kernel.KerName], @engine.EvarMap) -> OblState raise,
  i : String,
  entries : @list.List[ProofEntry],
  types : @list.List[
    (
      @kernel.Env,
      Int32,
      @engine.EvarInfo,
      @engine.ENamedContext,
      @kernel.Constr,
    ),
  ],
  sigma0 : @engine.EvarMap,
) -> (OblState, @list.List[@kernel.GlobRef]) raise {
  let mut obls = 1
  if types.length() != entries.length() {
    abort("List.fold_left2_map: lists of different lengths")
  }
  let mut sigma = sigma0
  let recobls : Array[@kernel.KerName] = []
  for te in types.zip(entries) {
    let ((_evar_env, ev, _evi, local_context, _type), entry) = te
    let id = match sigma0.evar_ident(ev) {
      Some(id) => @library.basename(id) // XXX: should deambiguate somehow
      None => {
        let n = obls
        obls = obls + 1
        @engine.add_suffix(i, "_obligation_" + n.to_string())
      }
    }
    let (body, opaque_) = match entry.proof_entry_body {
      Default(body~, opaque_~) => (body, opaque_)
      _ => abort("Assertion failed: Declare.Proof.finish_proved_equations")
    }
    let typ = match entry.proof_entry_type {
      None => abort("Assertion failed: Declare.Proof.finish_proved_equations")
      Some(typ) => typ
    }
    let (body, typ, args) = @proofs.shrink_entry(local_context, body, typ)
    let entry = {
      ..entry,
      proof_entry_body: Default(body~, opaque_~),
      proof_entry_type: Some(typ),
    }
    let cst = dcl_declare_constant_gen(
      loc=None,
      name=id,
      kind~,
      typing_flags=None,
      DefinitionEntry(entry),
    )
    // the unification levels of [sigma] are equal to the global levels
    // replacing them
    sigma = sigma.set_ustate(
      sigma.ustate().demote_global_univ_entry(entry.proof_entry_universes.0),
    )
    let (sigma2, app) = sigma.fresh_global(
      @library.Global::env(),
      ConstRef(cst),
    )
    sigma = sigma2.define(ev, @engine.applist(app, args))
    recobls.push(cst)
  }
  let recobls = @list.List(recobls)
  let pm = hook(pm, recobls, sigma)
  (pm, recobls.map(cst => @kernel.GlobRef::ConstRef(cst)))
}

///|
fn dcl_check_single_entry(
  entries : @list.List[(ProofEntry, @engine.UState)],
  label : String,
) -> (ProofEntry, @engine.UState) raise {
  match entries {
    More(eu, tail=Empty) => eu
    _ =>
      @lib.CErrors::anomaly(
        label~,
        @lib.str("close_proof returned more than one proof term"),
      )
  }
}

///|
fn dcl_finish_proof(
  pm~ : OblState,
  proof_obj : DclProofObject,
  proof_info : DclProofInfo,
) -> (OblState, @list.List[@kernel.GlobRef]) raise {
  let { info, cinfo, possible_guard, .. } = proof_info
  match proof_info.proof_ending {
    DclRegular => {
      // Unless this is a block of mutual fixpoint, we assume the statements,
      // if more than one, to form a telescope, as in Derive
      let is_telescope = possible_guard is None
      (
        pm,
        dcl_declare_possibly_mutual_definitions(
          info~,
          cinfo~,
          obls=@list.List([]),
          is_telescope~,
          proof_obj,
        ).0,
      )
    }
    DclEndObligation(oinfo) => {
      let (eff, entries) = dcl_process_proof(info~, proof_obj)
      let (entry, uctx) = dcl_check_single_entry(entries, "Obligation.save")
      dcl_obligation_terminator(pm~, entry~, eff~, uctx~, oinfo~)
    }
    DclEndEquations(hook~, i~, types~, sigma~) => {
      let kind = info.kind
      let (eff, entries) = dcl_process_proof(info~, proof_obj)
      // FIXME: this is probably not the right place to declare effects
      dcl_export_side_effects(eff)
      let entries = dcl_remove_declared_universes(eff, entries).map(e => e.0)
      dcl_finish_proved_equations(pm~, kind~, hook~, i, entries, types, sigma)
    }
  }
}

///|
fn[A] dcl_err_save_forbidden_in_place_of_qed() -> A raise {
  @lib.CErrors::user_err(
    @lib.str(
      "Cannot use Save with more than one constant or in this proof mode",
    ),
  )
}

///|
fn dcl_process_idopt_for_save(
  idopt~ : Lident?,
  info : DclProofInfo,
) -> DclProofInfo raise {
  match idopt {
    None => info
    Some({ v: save_name, .. }) => {
      // Save foo was used; we override the info in the first theorem
      let cinfo = match (info.cinfo, info.proof_ending) {
        (More(decl, tail=Empty), DclRegular) =>
          @list.List([{ ..decl, name: save_name, }])
        _ => dcl_err_save_forbidden_in_place_of_qed()
      }
      { ..info, cinfo, }
    }
  }
}

///|
/// [Proof.save ~pm ~proof ~opaque ~idopt]: Qed a proof.
pub fn DeclareProof::save(
  pm~ : OblState,
  proof~ : DeclareProof,
  opaque_~ : OpacityFlag,
  idopt~ : Lident?,
) -> (OblState, @list.List[@kernel.GlobRef]) raise {
  // Env and sigma are just used for error printing in
  // save_remaining_recthms
  let proof_obj = DeclareProof::close_proof(
    opaque_~,
    keep_body_ucst_separate=false,
    proof,
  )
  let proof_info = dcl_process_idopt_for_save(idopt~, proof.pinfo)
  dcl_finish_proof(pm~, proof_obj.proof_object, proof_info)
}

///|
/// [Proof.save_regular ~proof ~opaque ~idopt]: for proofs known to have
/// [Regular] ending, no need to touch program state.
pub fn DeclareProof::save_regular(
  proof~ : DeclareProof,
  opaque_~ : OpacityFlag,
  idopt~ : Lident?,
) -> @list.List[@kernel.GlobRef] raise {
  match proof.pinfo.proof_ending {
    DclRegular => {
      let (_, grs) = DeclareProof::save(
        pm=OblState::empty(),
        proof~,
        opaque_~,
        idopt~,
      )
      grs
    }
    _ =>
      @lib.CErrors::anomaly(@lib.str("save_regular: unexpected proof ending"))
  }
}

// Special case to close a lemma without forcing a proof ----------------------

///|
/// [Proof.save_lemma_admitted_delayed ~pm ~proof]: special case for delayed
/// proofs, in this case we must provide the proof information so the proof
/// won't be forced.
pub fn DeclareProof::save_lemma_admitted_delayed(
  pm~ : OblState,
  proof~ : ProofObject,
) -> OblState raise {
  let { proof_object, pinfo, } = proof
  // Drop side-effects, they will not be used anyway
  let (_eff, entries) = dcl_process_proof(info=pinfo.info, proof_object)
  let typs = entries.map(eu => {
    let (e, uctx) = eu
    let typ = match e.proof_entry_type {
      Some(t) => t
      None => abort("Option.get")
    }
    (typ, uctx)
  })
  // Note: an alternative would be to compute sec_vars of the partial proof
  // as a Future computation, as in compute_proof_using_for_admitted
  let sec_vars = if (dcl_get_keep_admitted_vars.get)() {
    match entries.head() {
      Some((e, _)) => dcl_get_using(e.proof_entry_secctx)
      None => abort("List.hd")
    }
  } else {
    None
  }
  // If the proof is partial, do we want to take the (restriction on visible
  // uvars of) uctx so far or (as done below) the initial ones that refers
  // to only the types
  dcl_finish_admitted(pm~, pinfo=proof.pinfo, sec_vars~, typs)
}

///|
/// [Proof.save_lemma_proved_delayed ~pm ~proof ~idopt]
pub fn DeclareProof::save_lemma_proved_delayed(
  pm~ : OblState,
  proof~ : ProofObject,
  idopt~ : Lident?,
) -> OblState raise {
  // vio2vo used to call this with invalid [pinfo], now it should work fine.
  let pinfo = dcl_process_idopt_for_save(idopt~, proof.pinfo)
  let (pm, _) = dcl_finish_proof(pm~, proof.proof_object, pinfo)
  pm
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(dcl_auto_clear)
  @clib.keep_alive(dcl_warn_remaining_shelved_goals)
  @clib.keep_alive(dcl_warn_given_up)
  @clib.keep_alive(dcl_warn_remaining_unresolved_evars)
}
