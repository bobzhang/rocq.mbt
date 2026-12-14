// Port of vernac/declare.ml (and declare.mli): declaration of constants,
// variables and assumptions, interactive proofs (Declare.Proof) and Program
// obligations (Declare.Obls). The module is split into declare.mbt (hooks,
// constant/variable declaration), declare_part2.mbt (proof objects,
// definitions, mutual definitions), declare_part3.mbt (the Program
// declarations [Obls_]), declare_part4.mbt (interactive proofs
// [Proof_ending], [Proof_info], [Proof_object], [Proof]; the hooks of
// [Ind_tables] are set there) and declare_part5.mbt ([Internal], the
// user-level obligation commands [Obls], the final aliases).
//
// Names (cross-module conventions of src/vernac):
// - [Hook.S.t] is [DeclareHookS]; ['a Hook.g] is [DeclareHookG[A]] and
//   [Hook.t] (= [unit Hook.g] upstream) is the separate type [DeclareHook]
//   ([DeclareHook::make], [call], [seq], [seqs]; [DeclareHookG::make_g],
//   [call_g]).
// - ['constr CInfo.t] is [CInfo[C]], [Info.t] is [DeclareInfo],
//   [Proof.t] is [DeclareProof], [Proof.proof_object] is [ProofObject],
//   [Proof.closed_proof_output] is [ClosedProofOutput], [Proof.late_init] is
//   [LateInit], [OblState.t] is [OblState] (its [View] types are
//   [OblStateView] / [OblStateViewObl]), [ProgramDecl.t] is [ProgramDecl],
//   [Obls.fixpoint_kind] is [OblsFixpointKind], the functions of [Obls] are
//   in the namespace [Obls::] and those of [Internal] in [DeclareInternal::].
// - [proof_entry] is [ProofEntry] (= [PProofEntry[DclProofBody[DclSideEff]]]),
//   [parameter_entry], [primitive_entry], [symbol_entry] and
//   [constant_entry] are [DeclareParameterEntry], [DeclarePrimitiveEntry],
//   [DeclareSymbolEntry] and [DeclareConstantEntry] (constructors
//   [DefinitionEntry], [ParameterEntry], [PrimitiveEntry], [SymbolEntry] as
//   upstream); [variable_declaration] is [VariableDeclaration] (field
//   [impl] is [impl_], a reserved word).
// - The exceptions [Proof.OpenProof] (not exported upstream) and
//   [Proof.NotGuarded] are the suberrors [DeclareOpenProof] (its
//   [open_proof_kind] is [DeclareOpenProofKind]) and [NotGuarded]; their
//   printers are registered in [fn init] (declare_part4.mbt), which also
//   installs [Ind_tables.declare_definition_scheme] and
//   [Ind_tables.register_definition_scheme].
// - The internal modules [Proof_ending] and [Proof_info] (not exported
//   upstream) are the private types [DclProofEnding] (constructors
//   [DclRegular], [DclEndObligation], [DclEndEquations]) and
//   [DclProofInfo]; [Proof.start_core] / [start_dependent] are the private
//   [dcl_start_core] / [dcl_start_dependent].
// - The functions of [Proof] take the proof where OCaml does (e.g.
//   [DeclareProof::by(env, tac, pf)], [DeclareProof::map(f~, pf)]);
//   [Proof.set_used_variables] (not exported upstream) is public too.
// - Private helpers and internal types carry the prefix [dcl_] / [Dcl].
//
// Deviations:
// - [CEphemeron] keys (hooks, program declarations in [OblState], proof
//   endings) are plain values: there is no marshalling, so
//   [CEphemeron.default k d] is always the value of [k].
// - [Hook.t] is not literally [unit Hook.g]: [DeclareHook] and
//   [DeclareHookG[A]] are two record types wrapping a closure (the
//   behaviour of [make], [call], [call_g], [seq], [seqs] is unchanged).
// - The GADT [effect_entry] of [section_context_of_opaque_proof_entry] /
//   [cast_opaque_proof_entry] is the private enum [DclEffectBody] holding
//   the body; the [PureEntry] case builds its own [OpaqueEntry[Constr]].
// - [Opaqueproof.repr o] (used to find the handle of a new opaque constant)
//   is [@kernel.opaque_handle_of_constant].
// - [Aux_file] (lib/aux_file.ml) is not ported (no file I/O): its
//   [recording] / [record_in_aux] are reached through the hook
//   [set_aux_file_recorder] (default: not recording, as upstream when no
//   aux file was opened).
// - [NewProfile.profile "close_proof"] is not ported (no profiler).
// - [Not_found] from [Cmap.find] is an [Option]; [assert false],
//   [Option.get] on [None], [List.hd []] and the [Invalid_argument] of
//   [List.map2]/[fold_left2] on lists of different lengths abort.
// - [Id.Map] (= [ProgMap]) iterations of [OblState] follow OCaml's
//   [String.compare] order ([@kernel.id_map_bindings]); [ProgMap.choose_opt]
//   is the first binding in that order.
// - [Proof.control_only_guard] uses [return] for OCaml's [raise Exit].
// - [Proof.OpenProof] caught by [Obls.program_inference_hook] is
//   [DeclareOpenProof] (as upstream, where [Proof] is Declare's own module).
// - OCaml evaluates tuple components and the operands of [++] right to left;
//   where both sides may raise or print, the right one is computed first.
// - EConstr terms are kernel [Constr]s (as everywhere in src/engine), so
//   [EConstr.of_constr], [EConstr.Unsafe.to_constr] and
//   [EConstr.ERelevance.make] are identities.

///|
/// [Hook.S.t]: the information passed to declaration hooks.
pub(all) struct DeclareHookS {
  /// universe constraints obtained when the term was closed, after the
  /// declaration: the unification levels replaced by global levels in a
  /// monomorphic declaration are defined to them
  uctx : @engine.UState
  /// association list between obligation name and the corresponding defined
  /// term (might be a constant, but also an arbitrary term in the Expand
  /// case of obligations)
  obls : @list.List[(String, @kernel.Constr)]
  /// Locality of the original declaration
  scope : @library.DefinitionScope
  /// identifier of the original declaration
  dref : @kernel.GlobRef
}

///|
/// ['a Hook.g]: a hook threading a value of type [A].
pub struct DeclareHookG[A] {
  priv hook : (DeclareHookS, A) -> A raise
}

///|
/// [Hook.t]: a hook run when a constant is saved.
pub struct DeclareHook {
  priv hook : (DeclareHookS) -> Unit raise
}

///|
/// [Hook.make_g]
pub fn[A] DeclareHookG::make_g(
  hook : (DeclareHookS, A) -> A raise,
) -> DeclareHookG[A] {
  { hook, }
}

///|
/// [Hook.make]
pub fn DeclareHook::make(hook : (DeclareHookS) -> Unit raise) -> DeclareHook {
  { hook, }
}

///|
/// [Hook.call_g ?hook x s]
pub fn[A] DeclareHookG::call_g(
  hook? : DeclareHookG[A],
  x : DeclareHookS,
  s : A,
) -> A raise {
  match hook {
    None => s
    Some(hook) => (hook.hook)(x, s)
  }
}

///|
/// [Hook.call ?hook x]
pub fn DeclareHook::call(hook? : DeclareHook, x : DeclareHookS) -> Unit raise {
  match hook {
    None => ()
    Some(hook) => (hook.hook)(x)
  }
}

///|
/// [Hook.seq h1 h2]
pub fn DeclareHook::seq(h1 : DeclareHook, h2 : DeclareHook) -> DeclareHook {
  DeclareHook::make(st => {
    DeclareHook::call(hook=h1, st)
    DeclareHook::call(hook=h2, st)
  })
}

///|
/// [Hook.seqs hs]
pub fn DeclareHook::seqs(hs : @list.List[DeclareHook]) -> DeclareHook {
  DeclareHook::make(st => {
    for hook in hs {
      DeclareHook::call(hook~, st)
    }
  })
}

///|
let dcl_warn_using_fallback_loc : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="using-fallback-loc",
  category=@lib.CoreCategories::internal(),
  default=Disabled,
  name => @lib.str("Using fallback loc for ") + @lib.str(name) + @lib.str("."),
)

///|
fn dcl_fallback_loc(
  warn~ : Bool = true,
  name : String,
  loc : @lib.Loc?,
) -> @lib.Loc? raise {
  match loc {
    Some(_) => loc
    None =>
      match @lib.Loc::get_current_command_loc() {
        None => None
        Some(_) as loc => {
          if warn {
            dcl_warn_using_fallback_loc.warn(name)
          }
          loc
        }
      }
  }
}

///|
/// ['constr CInfo.t]: information for a single top-level named constant.
pub struct CInfo[C] {
  /// Name of theorem
  name : String
  /// Type of theorem
  typ : C
  /// Names to pre-introduce
  args : @list.List[@kernel.Name]
  /// Explicitily declared implicit arguments
  impargs : @interp.ManualImplicits
  loc : @lib.Loc?
}

///|
/// [CInfo.make ?loc ~name ~typ ?args ?impargs ()]
pub fn[C] CInfo::make(
  loc? : @lib.Loc,
  name~ : String,
  typ~ : C,
  args~ : @list.List[@kernel.Name] = @list.List([]),
  impargs~ : @interp.ManualImplicits = @list.List([]),
) -> CInfo[C] raise {
  let loc = dcl_fallback_loc(name, loc)
  { name, typ, args, impargs, loc, }
}

///|
/// [CInfo.to_constr sigma thm]
pub fn CInfo::to_constr(
  sigma : @engine.EvarMap,
  thm : CInfo[@kernel.Constr],
) -> CInfo[@kernel.Constr] {
  { ..thm, typ: @engine.to_constr(sigma, thm.typ), }
}

///|
/// [CInfo.get_typ]
pub fn[C] CInfo::get_typ(self : CInfo[C]) -> C {
  self.typ
}

///|
/// [CInfo.get_name]
pub fn[C] CInfo::get_name(self : CInfo[C]) -> String {
  self.name
}

///|
fn[A, B] dcl_cinfo_with_typ(c : CInfo[A], typ : B) -> CInfo[B] {
  { name: c.name, typ, args: c.args, impargs: c.impargs, loc: c.loc, }
}

///|
/// [Info.t]: information for a declaration, interactive or not, includes
/// parameters shared by mutual constants.
pub struct DeclareInfo {
  poly : @engine.PolyFlags
  kind : @interp.LogicalKind
  udecl : @engine.UniverseDecl
  scope : @library.DefinitionScope
  /// always false for non Discharge scope
  clearbody : Bool
  hook : DeclareHook?
  typing_flags : @kernel.TypingFlags?
  user_warns : @lib.UserWarnWithQf[@library.ExtendedGlobalReference]?
  ntns : @list.List[NotationInterpretationDecl]
}

///|
/// [Info.make]. Note that [opaque] doesn't appear here as it is not known at
/// the start of the proof in the interactive case.
pub fn DeclareInfo::make(
  poly~ : @engine.PolyFlags = @engine.PolyFlags::default(),
  kind~ : @interp.LogicalKind = IsDefinition(Definition),
  udecl~ : @engine.UniverseDecl = @engine.default_univ_decl,
  scope~ : @library.DefinitionScope = @library.default_scope,
  clearbody~ : Bool = false,
  hook? : DeclareHook,
  typing_flags? : @kernel.TypingFlags,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  ntns~ : @list.List[NotationInterpretationDecl] = @list.List([]),
) -> DeclareInfo {
  { poly, kind, udecl, scope, hook, typing_flags, clearbody, user_warns, ntns, }
}

// SideEff -------------------------------------------------------------------

///|
/// [SideEff.t]: private constants of a proof, with the universes of the
/// side effects.
struct DclSideEff {
  private_ : @kernel.PrivateConstants
  data : @sorted_map.SortedMap[@kernel.Constant, @engine.NamedUniversesEntry?]
}

///|
fn dcl_side_eff_empty() -> DclSideEff {
  {
    private_: @kernel.empty_private_constants(),
    data: @sorted_map.SortedMap::empty(),
  }
}

///|
fn dcl_side_eff_make(eff : @engine.SideEffects) -> DclSideEff {
  let univs = @engine.seff_univs(eff)
  let private_ = @engine.seff_private(eff)
  let mut data : @sorted_map.SortedMap[
    @kernel.Constant,
    @engine.NamedUniversesEntry?,
  ] = @sorted_map.SortedMap::empty()
  for c in @kernel.constants_of_private(private_) {
    data = data.insert(c, univs.get(c))
  }
  { private_, data, }
}

///|
fn dcl_side_eff_concat(e1 : DclSideEff, e2 : DclSideEff) -> DclSideEff {
  // Cmap.union (fun _ x y -> Some x)
  let mut data = e2.data
  for k, v in e1.data {
    data = data.insert(k, v)
  }
  { private_: @kernel.concat_private(e1.private_, e2.private_), data, }
}

// Proof entries ---------------------------------------------------------------

///|
/// Opacity of default proofs, possibly with private universes.
enum DclBodyOpacity {
  /// udecl is for body+type; all universes are in proof_entry_universes
  DclTransparent
  /// if poly, the private uctx, udecl excludes the private uctx; if mono,
  /// the body uctx
  DclOpaque(@kernel.ContextSet, DclSideEff)
}

///|
/// ['eff proof_body]: a proof body is either immediate or deferred
/// (deferred proofs: monomorphic, opaque, and udecl is for body+type).
enum DclProofBody[E] {
  DeferredOpaque(
    body~ : Future[((@kernel.Constr, @kernel.ContextSet), E)],
    feedback_id~ : @lib.Stateid?,
  )
  Default(body~ : @kernel.Constr, opaque_~ : DclBodyOpacity)
}

///|
/// [proof_using]
enum DclProofUsing {
  ExplicitUsing(@sorted_set.SortedSet[String])
  /// loc of the [Proof] command if any
  MissingUsing(@lib.Loc?)
}

///|
fn dcl_make_using(using_ : @sorted_set.SortedSet[String]?) -> DclProofUsing {
  match using_ {
    Some(using_) => ExplicitUsing(using_)
    None => MissingUsing(None)
  }
}

///|
fn dcl_get_using(u : DclProofUsing) -> @sorted_set.SortedSet[String]? {
  match u {
    ExplicitUsing(using_) => Some(using_)
    MissingUsing(_) => None
  }
}

///|
/// ['body pproof_entry]: a proof entry, parameterized with its kind of proof
/// body.
struct PProofEntry[B] {
  proof_entry_body : B
  /// List of section variables
  proof_entry_secctx : DclProofUsing
  /// the initial type if deferred
  proof_entry_type : @kernel.Constr?
  /// refers to: the initial uctx if opaque deferred; the uctx of type only
  /// if opaque private; the full uctx otherwise
  proof_entry_universes : @engine.NamedUniversesEntry
  proof_entry_inline_code : Bool
}

///|
/// [proof_entry]: the most general form of proof entry.
pub type ProofEntry = PProofEntry[DclProofBody[DclSideEff]]

///|
/// [parameter_entry]
pub struct DeclareParameterEntry {
  parameter_entry_secctx : @sorted_set.SortedSet[String]?
  parameter_entry_type : @kernel.Constr
  parameter_entry_universes : @engine.NamedUniversesEntry
  parameter_entry_inline_code : Int32?
}

///|
/// [primitive_entry]
pub struct DeclarePrimitiveEntry {
  prim_entry_type : (@kernel.Constr, @engine.NamedUniversesEntry)?
  prim_entry_content : @kernel.OpOrType
}

///|
/// [symbol_entry]
pub struct DeclareSymbolEntry {
  symb_entry_type : @kernel.Constr
  symb_entry_unfold_fix : Bool
  symb_entry_universes : @engine.NamedUniversesEntry
}

///|
let dcl_default_univ_entry : @engine.UniversesEntry = MonomorphicEntry(
  @kernel.empty_context_set,
  @sorted_map.SortedMap::empty(),
)

///|
let dcl_default_named_univ_entry : @engine.NamedUniversesEntry = (
  dcl_default_univ_entry, @engine.empty_binders,
)

///|
fn dcl_subst_univs(
  usubst : @kernel.SortLevelSubst,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.subst_univs_level_constr(usubst, c)
}

///|
/// The substitution either abstracts the universes of a polymorphic entry or
/// globalizes the unification levels of a monomorphic one.
fn dcl_extract_monomorphic(
  e : @engine.UniversesEntry,
) -> (@kernel.SortLevelSubst, @kernel.UniversesEntry, @kernel.ContextSet) {
  match e {
    MonomorphicEntry(ctx, subst) =>
      (
        @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
        Monomorphic_entry,
        ctx,
      )
    PolymorphicEntry(uctx) => {
      let (uinst, auctx) = @kernel.abstract_universes(uctx)
      let usubst = @kernel.make_instance_subst(uinst)
      (usubst, Polymorphic_entry(auctx), @kernel.empty_context_set)
    }
  }
}

///|
fn dcl_instance_of_univs(u : @engine.NamedUniversesEntry) -> @kernel.Instance {
  match u.0 {
    MonomorphicEntry(_, _) => @kernel.empty_instance
    PolymorphicEntry(uctx) => uctx.instance
  }
}

///|
fn dcl_make_ubinders(
  uctx : @kernel.ContextSet,
  u : @engine.NamedUniversesEntry,
) -> @engine.NamedUniversesEntry {
  let (univs, ubinders) = u
  match univs {
    MonomorphicEntry(_, subst) => (MonomorphicEntry(uctx, subst), ubinders)
    PolymorphicEntry(_) => u
  }
}

///|
fn dcl_declare_option(
  key : Array[String],
  value : Bool,
) -> @library.Getter[Bool] {
  @library.declare_bool_option_and_ref(key~, value~) catch {
    e =>
      abort(
        "Declare: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
let dcl_private_poly_univs : @library.Getter[Bool] = dcl_declare_option(
  ["Private", "Polymorphic", "Universes"],
  true,
)

///|
/// [Vars.universes_of_constr ~init c]
fn dcl_universes_of_constr(
  init~ : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet::empty(),
  c : @kernel.Constr,
) -> @sorted_set.SortedSet[@kernel.Level] {
  init.union(@kernel.sort_and_universes_of_constr(c).1)
}

///|
fn dcl_universes_of_body_type(
  used_univs : @sorted_set.SortedSet[@kernel.Level],
  body : @kernel.Constr,
  typ : @kernel.Constr?,
) -> (
  @sorted_set.SortedSet[@kernel.Level],
  @sorted_set.SortedSet[@kernel.Level],
) {
  let used_univs_typ = match typ {
    None => used_univs
    Some(typ) => dcl_universes_of_constr(init=used_univs, typ)
  }
  let used_univs = dcl_universes_of_constr(body, init=used_univs_typ)
  (used_univs_typ, used_univs)
}

///|
fn dcl_make_univs_deferred_private_mono(
  initial_euctx~ : @engine.UState,
  uctx~ : @engine.UState,
  udecl~ : @engine.UniverseDecl,
  body : @kernel.Constr,
  typ : @kernel.Constr?,
) -> @kernel.ContextSet raise {
  let (_, used_univs) = dcl_universes_of_body_type(
    @sorted_set.SortedSet::empty(),
    body,
    typ,
  )
  let initial_levels = initial_euctx.universe_context_set().levels
  let uctx = uctx.constrain_variables(initial_levels)
  // For vi2vo compilation proofs are computed now but we need to complement
  // the univ constraints of the typ with the ones of the body. So we keep
  // the two sets distinct.
  let uctx_body = uctx.restrict(used_univs)
  let uctx_body = uctx_body.check_mono_univ_decl(udecl)
  let init : @kernel.ContextSet = {
    levels: initial_levels,
    constraints: @sorted_set.SortedSet::empty(),
  }
  uctx_body.diff(init)
}

///|
fn dcl_make_univs_immediate_private_mono(
  initial_euctx~ : @engine.UState,
  uctx~ : @engine.UState,
  udecl~ : @engine.UniverseDecl,
  eff~ : DclSideEff,
  used_univs~ : @sorted_set.SortedSet[@kernel.Level],
  body : @kernel.Constr,
  typ : @kernel.Constr?,
) -> (
  @engine.UState,
  @engine.NamedUniversesEntry,
  @sorted_set.SortedSet[@kernel.Level],
  DclProofBody[DclSideEff],
) raise {
  let utyp = initial_euctx.univ_entry(poly=@engine.PolyFlags::default())
  let (_, used_univs) = dcl_universes_of_body_type(used_univs, body, typ)
  let ubody = {
    let initial_levels = initial_euctx.universe_context_set().levels
    let uctx = uctx.constrain_variables(initial_levels)
    // For vi2vo compilation proofs are computed now but we need to
    // complement the univ constraints of the typ with the ones of the body.
    // So we keep the two sets distinct.
    let uctx_body = uctx.restrict(used_univs)
    let uctx_body = uctx_body.check_mono_univ_decl(udecl)
    let init : @kernel.ContextSet = {
      levels: initial_levels,
      constraints: @sorted_set.SortedSet::empty(),
    }
    uctx_body.diff(init)
  }
  (
    initial_euctx,
    utyp,
    used_univs,
    Default(body~, opaque_=DclOpaque(ubody, eff)),
  )
}

///|
fn dcl_make_univs_immediate_private_poly(
  poly~ : @engine.PolyFlags,
  uctx~ : @engine.UState,
  udecl~ : @engine.UniverseDecl,
  eff~ : DclSideEff,
  used_univs~ : @sorted_set.SortedSet[@kernel.Level],
  body : @kernel.Constr,
  typ : @kernel.Constr?,
) -> (
  @engine.UState,
  @engine.NamedUniversesEntry,
  @sorted_set.SortedSet[@kernel.Level],
  DclProofBody[DclSideEff],
) raise {
  let (used_univs_typ, used_univs) = dcl_universes_of_body_type(
    used_univs, body, typ,
  )
  let uctx2 = uctx.restrict(used_univs_typ)
  let utyp = uctx2.check_univ_decl(poly~, udecl)
  let ubody = {
    let uctx = uctx.restrict(used_univs)
    // XXX we don't check anything on sort variables
    let sc = uctx.sort_context_set()
    let sc2 = uctx2.sort_context_set()
    let us : @kernel.ContextSet = {
      levels: sc.levels,
      constraints: sc.csts.univs,
    }
    let us2 : @kernel.ContextSet = {
      levels: sc2.levels,
      constraints: sc2.csts.univs,
    }
    let uctx = us.diff(us2)
    // XXX we should have a more principled check somewhere
    if !sc.csts.elims.difference(sc2.csts.elims).is_empty() {
      abort("Assertion failed: Declare.make_univs_immediate_private_poly")
    }
    uctx
  }
  (uctx2, utyp, used_univs, Default(body~, opaque_=DclOpaque(ubody, eff)))
}

///|
fn dcl_make_univs_immediate_default(
  poly~ : @engine.PolyFlags,
  opaque_~ : Bool,
  uctx~ : @engine.UState,
  udecl~ : @engine.UniverseDecl,
  eff~ : DclSideEff,
  used_univs~ : @sorted_set.SortedSet[@kernel.Level],
  body : @kernel.Constr,
  typ : @kernel.Constr?,
) -> (
  @engine.UState,
  @engine.NamedUniversesEntry,
  @sorted_set.SortedSet[@kernel.Level],
  DclProofBody[DclSideEff],
) raise {
  let (_, used_univs) = dcl_universes_of_body_type(used_univs, body, typ)
  // Since the proof is computed now, we can simply have 1 set of
  // constraints in which we merge the ones for the body and the ones for
  // the typ. We recheck the declaration after restricting with the actually
  // used universes.
  // TODO: check if restrict is really necessary now.
  let uctx = uctx.restrict(used_univs)
  let utyp = uctx.check_univ_decl(poly~, udecl)
  let utyp : @engine.NamedUniversesEntry = match utyp.0 {
    PolymorphicEntry(_) => utyp
    MonomorphicEntry(uctx, subst) => {
      // the constraints from the body may depend on universes from the side
      // effects, so merge it all together.
      // Example failure if we don't is "l1" in
      // test-suite/success/rewrite.v.
      //
      // Not sure if it makes more sense to merge them in the ustate before
      // restrict/check_univ_decl or here. Since we only do it when
      // monomorphic it shouldn't really matter.
      let puctx = @kernel.universes_of_private(eff.private_)
      (MonomorphicEntry(uctx.union(puctx), subst), utyp.1)
    }
  }
  (
    uctx,
    utyp,
    used_univs,
    Default(
      body~,
      opaque_=if opaque_ {
        DclOpaque(@kernel.empty_context_set, eff)
      } else {
        DclTransparent
      },
    ),
  )
}

///|
fn dcl_make_univs_immediate(
  poly~ : @engine.PolyFlags,
  keep_body_ucst_separate? : @engine.UState,
  opaque_~ : Bool,
  uctx~ : @engine.UState,
  udecl~ : @engine.UniverseDecl,
  eff~ : DclSideEff,
  used_univs~ : @sorted_set.SortedSet[@kernel.Level],
  body : @kernel.Constr,
  typ : @kernel.Constr?,
) -> (
  @engine.UState,
  @engine.NamedUniversesEntry,
  @sorted_set.SortedSet[@kernel.Level],
  DclProofBody[DclSideEff],
) raise {
  // allow_deferred case
  match keep_body_ucst_separate {
    Some(initial_euctx) if !poly.univ_poly() =>
      dcl_make_univs_immediate_private_mono(
        initial_euctx~,
        uctx~,
        udecl~,
        eff~,
        used_univs~,
        body,
        typ,
      )
    _ =>
      // private_poly_univs case
      if poly.univ_poly() && opaque_ && (dcl_private_poly_univs.get)() {
        dcl_make_univs_immediate_private_poly(
          poly~,
          uctx~,
          udecl~,
          eff~,
          used_univs~,
          body,
          typ,
        )
      } else {
        dcl_make_univs_immediate_default(
          poly~,
          opaque_~,
          uctx~,
          udecl~,
          eff~,
          used_univs~,
          body,
          typ,
        )
      }
  }
}

///|
/// [definition_entry_core]: [univsbody] are universe-constraints attached to
/// the body-only, used in vio-delayed opaque constants and private poly
/// universes.
fn[B] dcl_definition_entry_core(
  using_? : DclProofUsing,
  inline~ : Bool = false,
  types? : @kernel.Constr,
  univs~ : @engine.NamedUniversesEntry = dcl_default_named_univ_entry,
  body : B,
) -> PProofEntry[B] {
  {
    proof_entry_body: body,
    proof_entry_secctx: using_.unwrap_or(MissingUsing(None)),
    proof_entry_type: types,
    proof_entry_universes: univs,
    proof_entry_inline_code: inline,
  }
}

///|
fn dcl_pure_definition_entry(
  using_? : DclProofUsing,
  inline? : Bool,
  types? : @kernel.Constr,
  univs? : @engine.NamedUniversesEntry,
  body : @kernel.Constr,
) -> PProofEntry[@kernel.Constr] {
  dcl_definition_entry_core(using_?, inline?, types?, univs?, body)
}

///|
/// [definition_entry ?opaque ?using ?inline ?types ?univs body]
pub fn definition_entry(
  opaque_~ : Bool = false,
  using_? : @sorted_set.SortedSet[String],
  inline? : Bool,
  types? : @kernel.Constr,
  univs? : @engine.NamedUniversesEntry,
  body : @kernel.Constr,
) -> ProofEntry {
  let opaque_ = if opaque_ {
    DclOpaque(@kernel.empty_context_set, dcl_side_eff_empty())
  } else {
    DclTransparent
  }
  dcl_definition_entry_core(
    using_=dcl_make_using(using_),
    inline?,
    types?,
    univs?,
    Default(body~, opaque_~),
  )
}

///|
fn dcl_delayed_definition_entry(
  feedback_id? : @lib.Stateid,
  using_? : DclProofUsing,
  univs~ : @engine.NamedUniversesEntry,
  types? : @kernel.Constr,
  body : Future[((@kernel.Constr, @kernel.ContextSet), DclSideEff)],
) -> ProofEntry {
  dcl_definition_entry_core(
    using_?,
    types?,
    univs~,
    DeferredOpaque(body~, feedback_id~),
  )
}

///|
/// [parameter_entry ?inline ?univs typ]
pub fn parameter_entry(
  inline? : Int32,
  univs~ : @engine.NamedUniversesEntry = dcl_default_named_univ_entry,
  typ : @kernel.Constr,
) -> DeclareParameterEntry {
  {
    parameter_entry_secctx: None,
    parameter_entry_type: typ,
    parameter_entry_universes: univs,
    parameter_entry_inline_code: inline,
  }
}

///|
/// [primitive_entry ?types c]
pub fn primitive_entry(
  types? : (@kernel.Constr, @engine.NamedUniversesEntry),
  c : @kernel.OpOrType,
) -> DeclarePrimitiveEntry {
  { prim_entry_type: types, prim_entry_content: c, }
}

///|
/// [symbol_entry ?univs ~unfold_fix typ]
pub fn symbol_entry(
  univs~ : @engine.NamedUniversesEntry = dcl_default_named_univ_entry,
  unfold_fix~ : Bool,
  symb_entry_type : @kernel.Constr,
) -> DeclareSymbolEntry {
  {
    symb_entry_universes: univs,
    symb_entry_unfold_fix: unfold_fix,
    symb_entry_type,
  }
}

///|
/// [constant_entry]: declaration of global constructions, i.e.
/// Definition/Theorem/Axiom/Parameter/...
pub(all) enum DeclareConstantEntry {
  DefinitionEntry(ProofEntry)
  ParameterEntry(DeclareParameterEntry)
  PrimitiveEntry(DeclarePrimitiveEntry)
  SymbolEntry(DeclareSymbolEntry)
}

// ProofEntry -----------------------------------------------------------------

///|
fn dcl_map_entry_body(
  f : (@kernel.Constr) -> @kernel.Constr raise,
  b : DclProofBody[DclSideEff],
) -> DclProofBody[DclSideEff] raise {
  match b {
    Default(body~, opaque_~) => Default(body=f(body), opaque_~)
    DeferredOpaque(body~, feedback_id~) => {
      let body = body.chain(x => {
        let ((b, c), eff) = x
        ((f(b), c), eff)
      })
      DeferredOpaque(body~, feedback_id~)
    }
  }
}

///|
fn dcl_map_entry(
  f : (@kernel.Constr) -> @kernel.Constr raise,
  entry : ProofEntry,
) -> ProofEntry raise {
  let proof_entry_type = match entry.proof_entry_type {
    None => None
    Some(t) => Some(f(t))
  }
  {
    ..entry,
    proof_entry_body: dcl_map_entry_body(f, entry.proof_entry_body),
    proof_entry_type,
  }
}

///|
fn dcl_get_opacity(entry : ProofEntry) -> Bool {
  match entry.proof_entry_body {
    Default(opaque_=DclTransparent, ..) => false
    Default(opaque_=DclOpaque(_, _), ..) => true
    DeferredOpaque(_) => true
  }
}

///|
fn dcl_force_entry_body(
  entry : ProofEntry,
) -> (@kernel.Constr, DclBodyOpacity) raise {
  match entry.proof_entry_body {
    Default(body~, opaque_~) => (body, opaque_)
    DeferredOpaque(feedback_id=Some(_), ..) =>
      @lib.CErrors::anomaly(@lib.str("Forcing a proof with feedback"))
    DeferredOpaque(body~, feedback_id=None) => {
      let ((body, uctx), eff) = body.force()
      (body, DclOpaque(uctx, eff))
    }
  }
}

///|
fn dcl_force_extract_body(
  entry : ProofEntry,
) -> (((@kernel.Constr, @kernel.ContextSet), DclSideEff), Bool, @lib.Stateid?) raise {
  match entry.proof_entry_body {
    Default(body~, opaque_=DclTransparent) =>
      (((body, @kernel.empty_context_set), dcl_side_eff_empty()), false, None)
    Default(body~, opaque_=DclOpaque(uctx, eff)) =>
      (((body, uctx), eff), true, None)
    DeferredOpaque(body~, feedback_id~) => (body.force(), true, feedback_id)
  }
}

// Constants -------------------------------------------------------------------

///|
let dcl_local_csts : Ref[@sorted_set.SortedSet[@kernel.Constant]] = @library.Summary::ref_(
  name="local-csts",
  @sorted_set.SortedSet::empty(),
)

///|
/// [is_local_constant c]: [true] on constants declared Local and not from
/// the current interactive module (or its parents).
pub fn is_local_constant(c : @kernel.Constant) -> Bool {
  dcl_local_csts.val.contains(c)
}

///|
/// [constant_obj] (= [Internal.Constant.t])
pub struct DclConstantObj {
  cst_kind : @interp.LogicalKind
  cst_locl : @library.ImportStatus
  cst_warn : @lib.UserWarnWithQf[@library.ExtendedGlobalReference]?
  cst_loc : @lib.Loc?
}

///|
fn dcl_load_constant(
  i : Int32,
  oname : (@library.FullPath, @kernel.KerName),
  obj : DclConstantObj,
) -> Unit raise {
  let (sp, kn) = oname
  if @library.Nametab::exists_cci(sp) {
    raise AlreadyDeclared(None, @library.basename(sp))
  }
  let con = @library.Global::constant_of_kn(kn)
  let gr : @kernel.GlobRef = ConstRef(con)
  @library.Nametab::push(user_warns?=obj.cst_warn, Until(i), sp, gr)
  @interp.add_constant_kind(@library.Global::env(), con, obj.cst_kind)
  match obj.cst_loc {
    Some(loc) => @library.Nametab::set_cci_src_loc(TrueGlobal(gr), loc)
    None => ()
  }
  match obj.cst_locl {
    ImportNeedQualified => dcl_local_csts.val = dcl_local_csts.val.insert(con)
    ImportDefaultBehavior => ()
  }
}

///|
/// Opening means making the name without its module qualification available.
fn dcl_open_constant(
  i : Int32,
  oname : (@library.FullPath, @kernel.KerName),
  obj : DclConstantObj,
) -> Unit raise {
  // Never open a local definition
  match obj.cst_locl {
    ImportNeedQualified => ()
    ImportDefaultBehavior => {
      let (sp, kn) = oname
      let con = @library.Global::constant_of_kn(kn)
      @library.Nametab::push(Exactly(i), sp, ConstRef(con))
    }
  }
}

///|
fn dcl_exists_name(id : String) -> Bool {
  @interp.variable_exists(id) || @library.Global::exists_objlabel(id)
}

///|
/// [check_exists id]: raises [AlreadyDeclared] if [id] is a section variable
/// or a label of the current structure.
pub fn check_exists(id : String) -> Unit raise {
  if dcl_exists_name(id) {
    raise AlreadyDeclared(None, id)
  }
}

///|
fn dcl_cache_constant(
  oname : (@library.FullPath, @kernel.KerName),
  obj : DclConstantObj,
) -> Unit raise {
  let (sp, kn) = oname
  let kn = @library.Global::constant_of_kn(kn)
  let gr : @kernel.GlobRef = ConstRef(kn)
  @library.Nametab::push(user_warns?=obj.cst_warn, Until(1), sp, gr)
  @interp.add_constant_kind(@library.Global::env(), kn, obj.cst_kind)
  match obj.cst_loc {
    Some(loc) => @library.Nametab::set_cci_src_loc(TrueGlobal(gr), loc)
    None => ()
  }
}

///|
/// [objConstant]
let dcl_obj_constant : @clib.DynTag[(String, DclConstantObj)] = @library.declare_named_object_full({
    ..@library.default_object("CONSTANT"),
    cache_function: o => dcl_cache_constant(o.0, o.1),
    load_function: (i, o) => dcl_load_constant(i, o.0, o.1),
    open_function: @library.filtered_open((
      i,
      o : ((@library.FullPath, @kernel.KerName), DclConstantObj),
    ) => dcl_open_constant(i, o.0, o.1)),
    classify_function: _ => Substitute,
    subst_function: @library.ident_subst_function,
    discharge_function: obj => Some(obj),
  },
)

///|
fn dcl_in_constant(v : (String, DclConstantObj)) -> @library.Obj {
  @clib.Dyn::inj(v, dcl_obj_constant)
}

///|
/// Register the libobjects attached to the constants.
fn dcl_register_constant(
  loc : @lib.Loc?,
  cst : @kernel.Constant,
  kind : @interp.LogicalKind,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  local : @library.ImportStatus,
) -> Unit raise {
  // Register the declaration
  let id = cst.get_label()
  let loc = dcl_fallback_loc(id, loc)
  let o = dcl_in_constant(
    (
      id,
      { cst_kind: kind, cst_locl: local, cst_warn: user_warns, cst_loc: loc, },
    ),
  )
  @library.Lib::add_leaf(o)
  // Register associated data
  @interp.declare_constant_implicits(cst)
  @interp.declare_ref_arguments_scope(ConstRef(cst))
}

///|
fn dcl_register_side_effect(
  x : (@kernel.Constant, @kernel.ExportedOpaque?, @engine.NamedUniversesEntry?),
) -> Unit raise {
  let (c, body, univs) = x
  // Register the body in the opaque table
  match body {
    None => ()
    Some(opaque_) => declare_private_opaque(opaque_)
  }
  let id = c.get_label()
  dcl_register_constant(
    dcl_fallback_loc(warn=false, id, None),
    c,
    IsProof(Theorem),
    ImportDefaultBehavior,
  )
  match univs {
    None => ()
    Some(univs) => declare_univ_binders(ConstRef(c), univs)
  }
}

///|
fn dcl_get_univs(
  export : Array[(@kernel.Constant, @kernel.ExportedOpaque?)],
  eff : DclSideEff,
) -> Array[
  (@kernel.Constant, @kernel.ExportedOpaque?, @engine.NamedUniversesEntry?),
] {
  let eff = eff.data
  export.map(cb => {
    let (c, body) = cb
    let univs = match eff.get(c) {
      Some(u) => u
      None => None
    }
    (c, body, univs)
  })
}

///|
/// This globally defines the side-effects in the environment and registers
/// their libobjects.
fn dcl_export_side_effects(eff : DclSideEff) -> Unit raise {
  let export = @library.Global::export_private_constants(eff.private_)
  let export = dcl_get_univs(export, eff)
  for x in export {
    dcl_register_side_effect(x)
  }
}

///|
/// This is different from [export_side_effects] as the former properly
/// declares the body of opaque constants whereas this function keeps them as
/// axioms, see below.
fn dcl_register_side_effects(
  pf : @proofs.Proof,
) -> (@proofs.Proof, DclSideEff) raise {
  let (pf, eff) = pf.purge_side_effects()
  @library.Global::reset_safe_env(@engine.get_senv_side_effects(eff))
  // We do not have to register the opaque proofs because opaque private
  // constants have no body in the environment, see
  // {!Safe_typing.add_private_constant}.
  for kn in @kernel.constants_of_private(@engine.seff_private(eff)) {
    let gr : @kernel.GlobRef = ConstRef(kn)
    let id = kn.get_label()
    let sp = @library.Lib::make_path(id)
    @library.Nametab::push(Until(1), sp, gr)
  }
  (pf, dcl_side_eff_make(eff))
}

// Aux_file --------------------------------------------------------------------

///|
let dcl_aux_file_recorder : Ref[((String, String) -> Unit)?] = Ref(None)

///|
/// Installs the [Aux_file] recorder ([Aux_file.recording ()] is [true] when
/// a recorder is installed; [Aux_file.record_in_aux key value] calls it).
/// lib/aux_file.ml is not ported (no file I/O): a toplevel layer writing
/// [.aux] files installs this hook.
pub fn set_aux_file_recorder(f : ((String, String) -> Unit)?) -> Unit {
  dcl_aux_file_recorder.val = f
}

///|
fn dcl_record_aux(
  env : @kernel.Env,
  s_ty : @sorted_set.SortedSet[String],
  s_bo : @sorted_set.SortedSet[String],
) -> Unit {
  let in_ty = env.keep_hyps(s_ty)
  let v : Array[String] = []
  for decl in env.keep_hyps(s_bo) {
    let id = decl.id()
    if !in_ty.iter().any(d => d.id() == id) {
      v.push(id)
    }
  }
  match dcl_aux_file_recorder.val {
    Some(f) => f("context_used", v.join(" "))
    None => ()
  }
}

// Casting entries for the kernel ------------------------------------------------

///|
fn dcl_cast_pure_proof_entry(
  e : PProofEntry[@kernel.Constr],
) -> (@kernel.DefinitionEntry, @kernel.ContextSet) {
  let (usubst, univ_entry, ctx) = dcl_extract_monomorphic(
    e.proof_entry_universes.0,
  )
  (
    {
      definition_entry_body: dcl_subst_univs(usubst, e.proof_entry_body),
      definition_entry_secctx: dcl_get_using(e.proof_entry_secctx),
      definition_entry_type: e.proof_entry_type.map(c => {
        dcl_subst_univs(usubst, c)
      }),
      definition_entry_universes: univ_entry,
      definition_entry_inline_code: e.proof_entry_inline_code,
    },
    ctx,
  )
}

///|
/// The body of an opaque entry, by kind of effect entry
/// ([ImmediateEffectEntry], [DeferredEffectEntry], [PureEntry]).
enum DclEffectBody {
  ImmediateEffect(@kernel.ProofOutput[@kernel.PrivateConstants])
  DeferredEffect(Future[@kernel.ProofOutput[@kernel.PrivateConstants]])
  PureBody(@kernel.Constr)
}

///|
fn dcl_section_context_of_opaque_proof_entry(
  entry : DclEffectBody,
  typ : @kernel.Constr,
) -> @sorted_set.SortedSet[String] raise {
  let env = @library.Global::env()
  let (hyp_typ, hyp_def) = if env.named_context().is_empty() {
    (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty())
  } else {
    let ids_typ = env.global_vars_set(typ)
    let (pf, env) = match entry {
      PureBody(body) => (body, env)
      ImmediateEffect(body) => {
        let ((pf, _), eff) = body
        let env = @kernel.push_private_constants(env, eff)
        (pf, env)
      }
      DeferredEffect(body) => {
        let ((pf, _), eff) = body.force()
        let env = @kernel.push_private_constants(env, eff)
        (pf, env)
      }
    }
    let vars = env.global_vars_set(pf)
    (ids_typ, vars)
  }
  if dcl_aux_file_recorder.val is Some(_) {
    dcl_record_aux(env, hyp_typ, hyp_def)
  }
  env.really_needed(hyp_typ.union(hyp_def))
}

///|
fn[A] dcl_cast_opaque_proof_entry(
  entry : DclEffectBody,
  e : PProofEntry[A],
) -> (@kernel.OpaqueEntry[Unit], @kernel.SortLevelSubst, @kernel.ContextSet) raise {
  let typ = match e.proof_entry_type {
    None => abort("Assertion failed: Declare.cast_opaque_proof_entry")
    Some(typ) => typ
  }
  let secctx = match e.proof_entry_secctx {
    MissingUsing(_) => dcl_section_context_of_opaque_proof_entry(entry, typ)
    ExplicitUsing(hyps) => hyps
  }
  let (usubst, univ_entry, ctx) = dcl_extract_monomorphic(
    e.proof_entry_universes.0,
  )
  (
    {
      opaque_entry_body: (),
      opaque_entry_secctx: secctx,
      opaque_entry_type: dcl_subst_univs(usubst, typ),
      opaque_entry_universes: univ_entry,
    },
    usubst,
    ctx,
  )
}

///|
fn dcl_subst_delayed_body(
  usubst : @kernel.SortLevelSubst,
  x : @kernel.ProofOutput[@kernel.PrivateConstants],
) -> @kernel.ProofOutput[@kernel.PrivateConstants] {
  let ((body, ctx), eff) = x
  // the universes of the body which are not the ones of the type become
  // global ones
  let (ctx, levels) = @engine.globalize_context_set(subst=usubst.levels, ctx)
  let body = dcl_subst_univs(
    @kernel.SortLevelSubst::make(usubst.quals, levels),
    body,
  )
  ((body, ctx), eff)
}

///|
fn dcl_feedback_axiom() -> Unit {
  @lib.Feedback::feedback(AddedAxiom)
}

///|
fn dcl_is_unsafe_typing_flags(flags : @kernel.TypingFlags?) -> Bool {
  let flags = match flags {
    Some(f) => f
    None => @library.Global::typing_flags()
  }
  !(flags.check_universes && flags.check_guarded && flags.check_positive)
}

///|
fn dcl_declare_constant_gen(
  loc~ : @lib.Loc?,
  local~ : @library.ImportStatus = ImportDefaultBehavior,
  name~ : String,
  kind~ : @interp.LogicalKind,
  typing_flags~ : @kernel.TypingFlags?,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  cd : DeclareConstantEntry,
) -> @kernel.Constant raise {
  let before_univs = @library.Global::universes()
  // Logically define the constant and its subproofs, no libobject tampering
  fn make_constant(
    cd : DeclareConstantEntry,
  ) -> (
    @kernel.ConstantEntry,
    Bool,
    @engine.NamedUniversesEntry,
    (Future[@kernel.ProofOutput[@kernel.PrivateConstants]], @lib.Stateid?)?,
    @kernel.ContextSet,
  ) raise {
    match cd {
      DefinitionEntry(de) =>
        // We deal with side effects
        match de.proof_entry_body {
          Default(body~, opaque_=DclTransparent) => {
            let de : PProofEntry[@kernel.Constr] = {
              proof_entry_body: body,
              proof_entry_secctx: de.proof_entry_secctx,
              proof_entry_type: de.proof_entry_type,
              proof_entry_universes: de.proof_entry_universes,
              proof_entry_inline_code: de.proof_entry_inline_code,
            }
            let (e, ctx) = dcl_cast_pure_proof_entry(de)
            let ubinders = dcl_make_ubinders(ctx, de.proof_entry_universes)
            (DefinitionEntry(e), false, ubinders, None, ctx)
          }
          Default(body~, opaque_=DclOpaque(body_uctx, eff)) => {
            let body = ((body, body_uctx), eff.private_)
            let (cd, usubst, ctx) = dcl_cast_opaque_proof_entry(
              ImmediateEffect(body),
              de,
            )
            let ubinders = dcl_make_ubinders(ctx, de.proof_entry_universes)
            let body = dcl_subst_delayed_body(usubst, body)
            (
              OpaqueEntry(cd),
              false,
              ubinders,
              Some((Future::from_val(body), None)),
              ctx,
            )
          }
          DeferredOpaque(body~, feedback_id~) => {
            let body = body.chain(x => {
              let (body, eff) = x
              (body, eff.private_)
            })
            let (cd, usubst, ctx) = dcl_cast_opaque_proof_entry(
              DeferredEffect(body),
              de,
            )
            let ubinders = dcl_make_ubinders(ctx, de.proof_entry_universes)
            (
              OpaqueEntry(cd),
              false,
              ubinders,
              Some(
                (
                  body.chain(x => dcl_subst_delayed_body(usubst, x)),
                  feedback_id,
                ),
              ),
              ctx,
            )
          }
        }
      ParameterEntry(e) => {
        let (usubst, univ_entry, ctx) = dcl_extract_monomorphic(
          e.parameter_entry_universes.0,
        )
        let ubinders = dcl_make_ubinders(ctx, e.parameter_entry_universes)
        let e : @kernel.ParameterEntry = {
          parameter_entry_secctx: e.parameter_entry_secctx,
          parameter_entry_type: dcl_subst_univs(usubst, e.parameter_entry_type),
          parameter_entry_universes: univ_entry,
          parameter_entry_inline_code: e.parameter_entry_inline_code,
        }
        (
          ParameterEntry(e),
          !@library.Lib::is_modtype_strict(),
          ubinders,
          None,
          ctx,
        )
      }
      PrimitiveEntry(e) => {
        let (typ, univ_entry, ctx) : (
          (@kernel.Constr, @kernel.UniversesEntry)?,
          @engine.NamedUniversesEntry,
          @kernel.ContextSet,
        ) = match e.prim_entry_type {
          None =>
            (None, dcl_default_named_univ_entry, @kernel.empty_context_set)
          Some((typ, entry_univs)) => {
            let (usubst, univ_entry, ctx) = dcl_extract_monomorphic(
              entry_univs.0,
            )
            (Some((dcl_subst_univs(usubst, typ), univ_entry)), entry_univs, ctx)
          }
        }
        let e : @kernel.PrimitiveEntry = {
          prim_entry_type: typ,
          prim_entry_content: e.prim_entry_content,
        }
        let ubinders = dcl_make_ubinders(ctx, univ_entry)
        (PrimitiveEntry(e), false, ubinders, None, ctx)
      }
      SymbolEntry(
        {
          symb_entry_type: typ,
          symb_entry_unfold_fix: un_fix,
          symb_entry_universes: entry_univs,
        },
      ) => {
        let (usubst, univ_entry, ctx) = dcl_extract_monomorphic(entry_univs.0)
        let e : @kernel.SymbolEntry = {
          symb_entry_type: dcl_subst_univs(usubst, typ),
          symb_entry_unfold_fix: un_fix,
          symb_entry_universes: univ_entry,
        }
        let ubinders = dcl_make_ubinders(ctx, entry_univs)
        (SymbolEntry(e), false, ubinders, None, ctx)
      }
    }
  }

  fn declare_opaque(
    kn : @kernel.Constant,
    d : (Future[@kernel.ProofOutput[@kernel.PrivateConstants]], @lib.Stateid?)?,
  ) -> Unit raise {
    match d {
      None => ()
      Some((body, feedback_id)) =>
        match @library.Global::lookup_constant(kn).const_body {
          OpaqueDef(_) => {
            let i = match
              @kernel.opaque_handle_of_constant(kn, @library.Global::safe_env()) {
              Some(i) => i
              None => abort("Assertion failed: Declare.declare_opaque")
            }
            declare_defined_opaque(feedback_id?, i, body)
          }
          Def(_) | Undef(_) | Primitive(_) | Symbol(_) =>
            abort("Assertion failed: Declare.declare_opaque")
        }
    }
  }

  check_exists(name)
  let (decl, unsafe_, ubinders, delayed, ctx) = make_constant(cd)
  @library.Global::push_context_set(ctx)
  let kn = @library.Global::add_constant(typing_flags?, name, decl)
  {
    let is_new_constraint = (c : @kernel.UnivConstraint) => {
      match
        before_univs.check_declared_universes(
          @sorted_set.SortedSet::from_array([c.left, c.right]),
        ) {
        Ok(_) => !before_univs.check_constraint(c)
        Err(_) => true
      }
    }
    let ctx : @kernel.ContextSet = {
      ..ctx,
      constraints: ctx.constraints.filter(is_new_constraint),
    }
    add_constraint_source(ConstRef(kn), ctx)
  }
  declare_univ_binders(ConstRef(kn), ubinders)
  declare_opaque(kn, delayed)
  dcl_register_constant(loc, kn, kind, user_warns?, local)
  if unsafe_ || dcl_is_unsafe_typing_flags(typing_flags) {
    dcl_feedback_axiom()
  }
  kn
}

///|
/// [declare_constant ?loc ?local ~name ~kind ?typing_flags ?user_warns cd]
/// declares a global declaration (constant/parameter) with name [name] in
/// the current section; it returns the full path of the declaration.
pub fn declare_constant(
  loc? : @lib.Loc,
  local~ : @library.ImportStatus = ImportDefaultBehavior,
  name~ : String,
  kind~ : @interp.LogicalKind,
  typing_flags? : @kernel.TypingFlags,
  user_warns? : @lib.UserWarnWithQf[@library.ExtendedGlobalReference],
  cd : DeclareConstantEntry,
) -> @kernel.Constant raise {
  dcl_declare_constant_gen(
    loc~,
    local~,
    name~,
    kind~,
    typing_flags~,
    user_warns?,
    cd,
  )
}

///|
fn dcl_declare_private_constant(
  ts? : @kernel.Oracle,
  name~ : String,
  opaque_~ : Bool,
  de : PProofEntry[@kernel.Constr],
  effs : @engine.SideEffects,
) -> (@kernel.Constant, @engine.SideEffects) raise {
  let (de, ctx) : (@kernel.SideEffectDeclaration, @kernel.ContextSet) = if !opaque_ {
    let (de, ctx) = dcl_cast_pure_proof_entry(de)
    (DefinitionEff(de), ctx)
  } else {
    let (cd, usubst, ctx) = dcl_cast_opaque_proof_entry(
      PureBody(de.proof_entry_body),
      de,
    )
    let de : @kernel.OpaqueEntry[@kernel.Constr] = {
      opaque_entry_body: dcl_subst_univs(usubst, de.proof_entry_body),
      opaque_entry_secctx: cd.opaque_entry_secctx,
      opaque_entry_type: cd.opaque_entry_type,
      opaque_entry_universes: cd.opaque_entry_universes,
    }
    (OpaqueEff(de), ctx)
  }
  @engine.push_side_effects(ts?, name, de, ctx, effs)
}

///|
fn dcl_inline_private_constants(
  uctx~ : @engine.UState,
  env : @kernel.Env,
  x : ((@kernel.Constr, @kernel.ContextSet), DclSideEff),
) -> (@kernel.Constr, @engine.UState) raise {
  let (body, eff) = x
  let (body, ctx) = @kernel.inline_private_constants(env, (body, eff.private_))
  let uctx = uctx.merge_universe_context_set(
    sideff=true,
    @engine.univ_rigid,
    ctx,
  )
  (body, uctx)
}

// Variables ----------------------------------------------------------------------

///|
/// [variable_declaration]: declaration of section variables and local
/// definitions.
pub(all) enum VariableDeclaration {
  SectionLocalDef(clearbody~ : Bool, entry~ : ProofEntry)
  SectionLocalAssum(
    typ~ : @kernel.Constr,
    impl_~ : @pretyping.BindingKind,
    univs~ : @engine.NamedUniversesEntry,
  )
}

///|
/// [objVariable]: this object is only for things which iterate over objects
/// to find variables (only Prettyp.print_context AFAICT).
let dcl_obj_variable : @clib.DynTag[String] = @library.declare_object_full({
  ..@library.default_object("VARIABLE"),
  classify_function: _ => Dispose,
})

///|
fn dcl_in_variable(v : String) -> @library.Obj {
  @clib.Dyn::inj(v, dcl_obj_variable)
}

///|
/// [declare_variable ~name ~kind ~typing_flags d]: declaration of local
/// constructions (Variable/Hypothesis/Local).
pub fn declare_variable(
  name~ : String,
  kind~ : @interp.LogicalKind,
  typing_flags~ : @kernel.TypingFlags?,
  d : VariableDeclaration,
) -> Unit raise {
  // Variables are distinguished by only short names
  if @interp.variable_exists(name) {
    raise AlreadyDeclared(None, name)
  }
  let (impl_, opaque_) : (@pretyping.BindingKind, Bool) = match d { // Fails if not well-typed
    SectionLocalAssum(typ~, impl_~, univs~) => {
      let subst = match univs.0 {
        MonomorphicEntry(uctx, subst) => {
          // XXX [snd univs] is ignored, should we use it?
          name_mono_section_univs(uctx.levels)
          @library.Global::push_context_set(uctx)
          subst
        }
        PolymorphicEntry(uctx) => {
          let (uctx, subst) = @engine.globalize_section_context(uctx)
          @library.Global::push_section_context(uctx)
          subst
        }
      }
      let typ = @kernel.subst_univs_level_constr(
        @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
        typ,
      )
      @library.Global::push_named_assum((name, typ))
      (impl_, true)
    }
    SectionLocalDef(clearbody~, entry=de) => {
      // The body should already have been forced upstream because it is a
      // section-local definition, but it's not enforced by typing
      let (((body, body_uctx), eff), opaque_, feedback_id) = dcl_force_extract_body(
        de,
      )
      dcl_export_side_effects(eff)
      // We must declare the universe constraints before type-checking the
      // term.
      let (univs, subst) : (
        @engine.NamedUniversesEntry,
        @sorted_map.SortedMap[@kernel.Level, @kernel.Level],
      ) = match de.proof_entry_universes.0 {
        MonomorphicEntry(uctx, subst) => {
          let (body_uctx, subst) = @engine.globalize_context_set(
            subst~,
            body_uctx,
          )
          name_mono_section_univs(uctx.levels)
          @library.Global::push_context_set(uctx.union(body_uctx))
          (dcl_default_named_univ_entry, subst)
        }
        PolymorphicEntry(uctx) => {
          let (uctx, subst) = @engine.globalize_section_context(uctx)
          @library.Global::push_section_context(uctx)
          let (body_uctx, subst) = @engine.globalize_context_set(
            subst~,
            body_uctx,
          )
          let mk_anon_names = (u : @kernel.Instance) => {
            let qs = u.quals
            let us = u.univs
            @kernel.BoundNames::{
              quals: Array::make(qs.length(), @kernel.Name::Anonymous),
              univs: Array::make(us.length(), @kernel.Name::Anonymous),
            }
          }
          @library.Global::push_section_context(
            @kernel.UContext::of_context_set(
              mk_anon_names,
              @sorted_set.SortedSet::empty(),
              @sorted_set.SortedSet::empty(),
              body_uctx.levels,
              body_uctx.constraints,
            ),
          )
          (
            (PolymorphicEntry(@kernel.empty_ucontext), @engine.empty_binders),
            subst,
          )
        }
      }
      let glob = (c : @kernel.Constr) => {
        @kernel.subst_univs_level_constr(
          @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
          c,
        )
      }
      let body = glob(body)
      let typ = de.proof_entry_type.map(glob)
      let se : @kernel.SectionDefEntry = if opaque_ {
        let cname = name + "_subproof"
        let cname = @engine.next_global_ident_away(
          @library.Global::safe_env(),
          cname,
          @sorted_set.SortedSet::empty(),
        )
        let de : ProofEntry = {
          proof_entry_body: DeferredOpaque(
            body=Future::from_val(
              ((body, @kernel.empty_context_set), dcl_side_eff_empty()),
            ),
            feedback_id~,
          ),
          proof_entry_secctx: MissingUsing(None), // de.proof_entry_secctx is NOT respected
          proof_entry_type: typ,
          proof_entry_universes: univs,
          proof_entry_inline_code: de.proof_entry_inline_code,
        }
        let kn = dcl_declare_constant_gen(
          name=cname,
          loc=None,
          local=ImportNeedQualified,
          kind=IsProof(Lemma),
          typing_flags~,
          DefinitionEntry(de),
        )
        { secdef_body: Const(kn, @kernel.empty_instance), secdef_type: None, }
      } else {
        { secdef_body: body, secdef_type: typ, }
      }
      @library.Global::push_named_def((name, se))
      // opaque implies clearbody, so we don't see useless "foo :=
      // foo_subproof" in the context
      (Explicit, opaque_ || clearbody)
    }
  }
  @library.Nametab::push(
    Until(1),
    @library.make_path(@kernel.DirPath::empty(), name),
    VarRef(name),
  )
  @interp.add_variable_data(name, { opaque_, kind, })
  @library.Lib::add_leaf(dcl_in_variable(name))
  @interp.declare_var_implicits(name, impl_~)
  @interp.declare_ref_arguments_scope(VarRef(name))
}

// Declaration messages ---------------------------------------------------------------

///|
fn dcl_pr_rank(i : Int32) -> @lib.Pp {
  @lib.pr_nth(i + 1)
}

///|
fn dcl_msg_info_if_verbose(pp : @lib.Pp) -> Unit {
  @lib.Flags::if_verbose(x => @lib.Feedback::msg_info(x), pp)
}

///|
/// [fixpoint_message indexes l]
pub fn fixpoint_message(
  indexes : Array[Int32]?,
  l : @list.List[String],
) -> Unit raise {
  let pp = match l {
    Empty => @lib.CErrors::anomaly(@lib.str("no recursive definition."))
    More(id, tail=Empty) =>
      @lib.str(id) +
      @lib.str(" is recursively defined") +
      (match indexes {
        Some([i]) =>
          @lib.str(" (guarded on ") + dcl_pr_rank(i) + @lib.str(" argument)")
        _ => @lib.mt()
      })
    l =>
      @lib.hov(
        0,
        @lib.prlist_with_sep(@lib.pr_comma, x => @lib.str(x), l) +
        @lib.spc() +
        @lib.str("are recursively defined") +
        (match indexes {
          Some(a) =>
            @lib.spc() +
            @lib.str("(guarded respectively on ") +
            @lib.prvect_with_sep(@lib.pr_comma, dcl_pr_rank, a) +
            @lib.str(" arguments)")
          None => @lib.mt()
        }),
      )
  }
  dcl_msg_info_if_verbose(pp)
}

///|
/// [cofixpoint_message l]
pub fn cofixpoint_message(l : @list.List[String]) -> Unit raise {
  let pp = match l {
    Empty => @lib.CErrors::anomaly(@lib.str("No corecursive definition."))
    More(id, tail=Empty) => @lib.str(id) + @lib.str(" is corecursively defined")
    l =>
      @lib.hov(
        0,
        @lib.prlist_with_sep(@lib.pr_comma, x => @lib.str(x), l) +
        @lib.spc() +
        @lib.str("are corecursively defined"),
      )
  }
  dcl_msg_info_if_verbose(pp)
}

///|
/// [recursive_message indexes l]
pub fn recursive_message(
  indexes : Array[Int32]?,
  l : @list.List[String],
) -> Unit raise {
  match indexes {
    None => cofixpoint_message(l)
    Some(indexes) => fixpoint_message(Some(indexes), l)
  }
}

///|
/// [definition_message id]
pub fn definition_message(id : String) -> Unit {
  dcl_msg_info_if_verbose(@lib.str(id) + @lib.str(" is defined"))
}

///|
/// [assumption_message id]
pub fn assumption_message(id : String) -> Unit {
  // Changing "assumed" to "declared", "assuming" referring more to the type
  // of the object than to the name of the object (see discussion on coqdev:
  // "Chapter 4 of the Reference Manual", 8/10/2015)
  dcl_msg_info_if_verbose(@lib.str(id) + @lib.str(" is declared"))
}
