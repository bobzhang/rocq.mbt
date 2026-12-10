// Port of tactics/ind_tables.ml: registering inductive scheme builders,
// declaring schemes and generating them on demand.
//
// Deviations:
// * ['a scheme_kind] (a string with a phantom type) is [SchemeKind[A]],
//   with the empty phantom types [Mutual] and [Individual].
// * [handle] (the record [schemes]) is [Handle]; its role map ([Cmap]) is
//   a sorted map on [@kernel.KerName] (HMap order, as upstream). The
//   [String.Map] of scheme kinds of [redeclare_schemes] is iterated in
//   OCaml's [String.compare] order ([@kernel.id_map_bindings]).
// * [Hashtbl.find scheme_object_table] on an unknown key ([Not_found],
//   uncaught upstream) and the [assert false] on a kind of the wrong
//   variety abort.
// * [Locmap] is the struct [Locmap] with static functions
//   [Locmap::default], [Locmap::make] and [Locmap::lookup].
// * [declare_definition_scheme] and [register_definition_scheme] are
//   settable references, set by vernac/declare.ml upstream. Since vernac is
//   not ported yet, their default values port the behaviour of
//   [Declare.declare_definition_scheme] (a transparent private constant
//   pushed with [Evd.push_side_effects]) and of
//   [Declare.register_definition_scheme] (the "CONSTANT" library object
//   pushing the name in the name table, [Decls.add_constant_kind], implicit
//   arguments and argument scopes, the universe names of
//   [DeclareUniv.declare_univ_binders], [Dumpglob.dump_definition] and the
//   "... is defined" message) instead of an anomaly: see the end of this
//   file. Their library objects are named "IND_TABLES-SCHEME-CONSTANT" and
//   "IND_TABLES-SCHEME-UNIV-NAMES" so as not to clash with the ones of a
//   future port of vernac/declare.ml, which should set the two references
//   instead. Universe names are invented in the [Level.Set.fold] order
//   (the [Compare] order of [@kernel.Level], OCaml's HMap order).
// * The [?loc] argument of [register_definition_scheme] is [loc?]; the
//   reference holds an uncurried closure with an explicit [Loc?].
// * [UVars.abstract_universes] / [UVars.make_instance_subst] of
//   src/kernel/uvars.mbt return the abstract instance and the
//   variable-to-level substitution, unlike upstream (the original instance
//   and the level-to-variable substitution). The level-to-variable
//   substitution of upstream is computed here by [indtab_abstract_subst]
//   (also used by all_scheme.mbt).

///|
/// Phantom type of the mutual scheme kinds ([Ind_tables.mutual]).
pub enum Mutual {}

///|
/// Phantom type of the individual scheme kinds ([Ind_tables.individual]).
pub enum Individual {}

///|
/// ['a scheme_kind]
#derive(Eq, Debug)
pub struct SchemeKind[A] {
  priv key : String
}

///|
/// [side_effect_role]
priv enum IndtabSideEffectRole {
  Schema(@kernel.Inductive, String)
}

///|
/// [handle] (= the record [schemes]).
pub struct Handle {
  priv sch_eff : @engine.SideEffects
  priv sch_roles : @sorted_map.SortedMap[@kernel.KerName, IndtabSideEffectRole]
  priv sch_reg : @list.List[
    (String, @kernel.KerName, @lib.Loc?, @engine.NamedUniversesEntry),
  ]
}

///|
/// [push_handle eff]: emits the side effects of the handle in the evar map.
pub fn push_handle(eff : Handle) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    let sigma = sigma.emit_side_effects(eff.sch_eff)
    @engine.PvUnsafe::tcl_evars(sigma)
  })
}

///|
/// [mutual_scheme_object_function]
pub type MutualSchemeObjectFunction = (@kernel.Env, Handle, @kernel.KerName) -> (
  Array[@kernel.Constr],
  @engine.UState,
) raise

///|
/// [individual_scheme_object_function]
pub type IndividualSchemeObjectFunction = (
  @kernel.Env,
  Handle,
  @kernel.Inductive,
) -> (@kernel.Constr, @engine.UState) raise

///|
/// [pr_scheme_kind]
pub fn[A] pr_scheme_kind(kind : SchemeKind[A]) -> @lib.Pp {
  @lib.str(kind.key)
}

// The table of scheme building functions ---------------------------------------

///|
/// [scheme_dependency]
pub(all) enum SchemeDependency {
  SchemeMutualDep(@kernel.KerName, SchemeKind[Mutual])
  SchemeIndividualDep(@kernel.Inductive, SchemeKind[Individual])
}

///|
/// [scheme_object_function]
priv enum IndtabSchemeObjectFunction {
  MutualSchemeFunction(
    MutualSchemeObjectFunction,
    ((@kernel.Env, @kernel.KerName) -> @list.List[SchemeDependency] raise)?
  )
  IndividualSchemeFunction(
    IndividualSchemeObjectFunction,
    ((@kernel.Env, @kernel.Inductive) -> @list.List[SchemeDependency] raise)?
  )
}

///|
/// [scheme_object_table]
let indtab_scheme_object_table : @hashmap.HashMap[
  String,
  (String, IndtabSchemeObjectFunction),
] = @hashmap.HashMap([], capacity=17)

///|
fn indtab_declare_scheme_object(
  key : String,
  suff? : String,
  f : IndtabSchemeObjectFunction,
) -> String raise {
  let suff = match suff {
    Some(s) => s
    None => key
  }
  if !(@clib.Unicode::ident_refutation("ind_" + suff) is None) {
    @lib.user_err(@lib.str("Illegal induction scheme suffix: " + suff))
  }
  if indtab_scheme_object_table.contains(key) {
    @lib.user_err(
      @lib.str("Scheme object ") + @lib.str(key) + @lib.str(" already declared."),
    )
  } else {
    indtab_scheme_object_table.set(key, (suff, f))
    key
  }
}

///|
/// [declare_mutual_scheme_object key ?suff ?deps f]
pub fn declare_mutual_scheme_object(
  key : String,
  suff? : String,
  deps? : (@kernel.Env, @kernel.KerName) -> @list.List[SchemeDependency] raise,
  f : MutualSchemeObjectFunction,
) -> SchemeKind[Mutual] raise {
  { key: indtab_declare_scheme_object(key, suff?, MutualSchemeFunction(f, deps)) }
}

///|
/// [declare_individual_scheme_object key ?suff ?deps f]
pub fn declare_individual_scheme_object(
  key : String,
  suff? : String,
  deps? : (@kernel.Env, @kernel.Inductive) -> @list.List[SchemeDependency] raise,
  f : IndividualSchemeObjectFunction,
) -> SchemeKind[Individual] raise {
  {
    key: indtab_declare_scheme_object(
      key,
      suff?,
      IndividualSchemeFunction(f, deps),
    ),
  }
}

///|
/// [is_declared_scheme_object key]
pub fn is_declared_scheme_object(key : String) -> Bool {
  indtab_scheme_object_table.contains(key)
}

///|
/// [scheme_kind_name key]
pub fn[A] scheme_kind_name(key : SchemeKind[A]) -> String {
  key.key
}

// Defining/retrieving schemes ---------------------------------------------------

///|
fn indtab_is_visible_name(id : String) -> Bool {
  try {
    ignore(@library.Nametab::locate(@library.qualid_of_ident(id)))
    true
  } catch {
    @library.NotFound =>
      // FIXME: due to private constant declaration being imperative, we have
      // to also check in the global env
      @library.Global::exists_objlabel(id)
    e => abort("Ind_tables.is_visible_name: " + e.to_string())
  }
}

///|
fn indtab_compute_name(
  internal : Bool,
  id : String,
  avoid : @sorted_set.SortedSet[String],
) -> String {
  if internal {
    let visible = (id : String) => indtab_is_visible_name(id) ||
      avoid.contains(id)
    @engine.next_ident_away_from(@engine.add_prefix("internal_", id), visible)
  } else {
    id
  }
}

///|
/// [declare_definition_scheme]: declares a private definition for a scheme
/// (set by vernac/declare.ml upstream; see the header for the default).
pub let declare_definition_scheme : Ref[
  (@engine.NamedUniversesEntry, String, @engine.SideEffects, @kernel.Constr) -> (
    @kernel.KerName,
    @engine.SideEffects,
  ) raise,
] = Ref(indtab_default_declare_definition_scheme)

///|
/// [register_definition_scheme]: [(internal, name, const, univs, loc)]
/// registers the library objects of a scheme (set by vernac/declare.ml
/// upstream; see the header for the default).
pub let register_definition_scheme : Ref[
  (Bool, String, @kernel.KerName, @engine.NamedUniversesEntry, @lib.Loc?) -> Unit raise,
] = Ref(indtab_default_register_definition_scheme)

///|
/// [lookup_scheme kind ind]
pub fn[A] lookup_scheme(
  kind : SchemeKind[A],
  ind : @kernel.Inductive,
) -> @kernel.GlobRef? {
  @pretyping.lookup_scheme(kind.key, IndRef(ind)) catch {
    @library.NotFound => None
  } noraise {
    c => Some(c)
  }
}

///|
fn indtab_lookup_scheme_key(
  kind : String,
  ind : @kernel.Inductive,
) -> @kernel.GlobRef? {
  @pretyping.lookup_scheme(kind, IndRef(ind)) catch {
    @library.NotFound => None
  } noraise {
    c => Some(c)
  }
}

///|
fn indtab_empty_schemes(eff : @engine.SideEffects) -> Handle {
  {
    sch_eff: eff,
    sch_reg: @list.List([]),
    sch_roles: @sorted_map.SortedMap::empty(),
  }
}

///|
fn indtab_redeclare_schemes(sch : Handle) -> Unit raise {
  let mut schemes : @sorted_map.SortedMap[
    String,
    @list.List[(@kernel.GlobRef, @kernel.GlobRef)],
  ] = @sorted_map.SortedMap::empty()
  for c, role in sch.sch_roles {
    let Schema(ind, kind) = role
    match indtab_lookup_scheme_key(kind, ind) {
      Some(_) => ()
      None => {
        let old = match schemes.get(kind) {
          Some(l) => l
          None => @list.List([])
        }
        schemes = schemes.insert(
          kind,
          old.prepend((IndRef(ind), ConstRef(c))),
        )
      }
    }
  }
  // String.Map order
  for kind_defs in @kernel.id_map_bindings(schemes) {
    let (kind, defs) = kind_defs
    for def in defs {
      @pretyping.declare_scheme(SuperGlobal, kind, def)
    }
  }
}

///|
/// [local_lookup_scheme handle kind ind]: to be used by scheme-generating
/// functions when looking for a subscheme.
pub fn[A] local_lookup_scheme(
  handle : Handle,
  kind : SchemeKind[A],
  ind : @kernel.Inductive,
) -> @kernel.GlobRef? {
  indtab_local_lookup_scheme_key(handle, kind.key, ind)
}

///|
fn indtab_local_lookup_scheme_key(
  handle : Handle,
  kind : String,
  ind : @kernel.Inductive,
) -> @kernel.GlobRef? {
  match indtab_lookup_scheme_key(kind, ind) {
    Some(_) as ans => ans
    None => {
      // Inefficient O(n), but the number of locally declared schemes is
      // small and this is very rarely called
      for c, role in handle.sch_roles {
        let Schema(i, k) = role
        if k == kind && i == ind {
          return Some(ConstRef(c))
        }
      }
      None
    }
  }
}

///|
fn indtab_local_check_scheme(
  kind : String,
  ind : @kernel.Inductive,
  eff : Handle,
) -> Bool {
  indtab_local_lookup_scheme_key(eff, kind, ind) is Some(_)
}

///|
fn indtab_define(
  loc? : @lib.Loc,
  internal : Bool,
  role : IndtabSideEffectRole,
  id : String,
  c : @kernel.Constr,
  poly : @engine.PolyFlags,
  uctx : @engine.UState,
  sch : Handle,
) -> (@kernel.KerName, Handle) raise {
  let avoid = @kernel.constants_of_private(@engine.seff_private(sch.sch_eff))
  let avoid = @sorted_set.SortedSet::from_iter(
    avoid.iter().map(cst => cst.get_label()),
  )
  let id = indtab_compute_name(internal, id, avoid)
  let uctx = uctx.collapse_sort_variables(only_above_prop=true)
  let uctx = uctx.normalize_variables()
  let uctx = uctx.minimize()
  let c = uctx.nf_universes(c)
  let uctx = uctx.restrict(@kernel.sort_and_universes_of_constr(c).1)
  let univs = uctx.univ_entry(poly~)
  let effs = sch.sch_eff
  let (cst, effs) = (declare_definition_scheme.val)(univs, id, effs, c)
  let reg = sch.sch_reg.prepend((id, cst, loc, univs))
  let roles = sch.sch_roles.insert(cst, role)
  (cst, { sch_eff: effs, sch_reg: reg, sch_roles: roles })
}

///|
/// [Ind_tables.Locmap.t]
pub struct Locmap {
  priv default_ : @lib.Loc?
  priv mind : @kernel.KerName?
  priv ind_to_loc : @sorted_map.SortedMap[Int, @lib.Loc]
}

///|
/// [Locmap.lookup ~locmap ind]
pub fn Locmap::lookup(locmap~ : Locmap, ind : @kernel.Inductive) -> @lib.Loc? {
  match locmap.mind {
    None => ()
    Some(mind) => if !(mind == ind.mind) { abort("Locmap.lookup: assert") }
  }
  match locmap.ind_to_loc.get(ind.idx) {
    Some(_) as loc => loc
    None => locmap.default_
  }
}

///|
/// [Locmap.default default]
pub fn Locmap::default(default_ : @lib.Loc?) -> Locmap {
  { default_, ind_to_loc: @sorted_map.SortedMap::empty(), mind: None }
}

///|
/// [Locmap.make ?default mind locs]: the default is the loc of the first
/// inductive, if passed; [locs] must follow the order of the block.
pub fn Locmap::make(
  default_? : @lib.Loc,
  mind : @kernel.KerName,
  locs : @list.List[@lib.Loc?],
) -> Locmap {
  let mut default_ = default_
  let mut m : @sorted_map.SortedMap[Int, @lib.Loc] = @sorted_map.SortedMap::empty()
  for i, loc in locs {
    match loc {
      None => ()
      Some(loc) => m = m.insert(i, loc)
    }
    if default_ is None {
      default_ = loc
    }
  }
  { default_, ind_to_loc: m, mind: Some(mind) }
}

///|
fn indtab_get_env(sch : Handle) -> @kernel.Env raise {
  @kernel.env_of_safe_env(@engine.get_senv_side_effects(sch.sch_eff))
}

///|
fn indtab_globally_declare_schemes(sch : Handle) -> Unit raise {
  @library.Global::reset_safe_env(@engine.get_senv_side_effects(sch.sch_eff))
}

///|
fn indtab_find_scheme_object(
  kind : String,
) -> (String, IndtabSchemeObjectFunction) {
  match indtab_scheme_object_table.get(kind) {
    Some(x) => x
    None => abort("Ind_tables: unknown scheme kind " + kind)
  }
}

///|
/// Assumes that dependencies are already defined.
fn indtab_define_individual_scheme_base(
  loc? : @lib.Loc,
  poly~ : @engine.PolyFlags,
  kind : String,
  suff : String,
  f : IndividualSchemeObjectFunction,
  internal~ : Bool,
  idopt : String?,
  ind : @kernel.Inductive,
  eff : Handle,
) -> (@kernel.KerName, Handle) raise {
  let env = indtab_get_env(eff)
  let (c, ctx) = f(env, eff, ind)
  let mib = env.lookup_mind(ind.mind)
  let id = match idopt {
    Some(id) => id
    None =>
      @engine.add_suffix(mib.mind_packets[ind.idx].mind_typename, "_" + suff)
  }
  let role = Schema(ind, kind)
  indtab_define(loc?, internal, role, id, c, poly, ctx, eff)
}

///|
fn indtab_define_individual_scheme(
  loc? : @lib.Loc,
  poly~ : @engine.PolyFlags,
  kind : String,
  internal~ : Bool,
  names : String?,
  ind : @kernel.Inductive,
  eff : Handle,
) -> Handle raise {
  match indtab_find_scheme_object(kind) {
    (_, MutualSchemeFunction(_)) => abort("Ind_tables.define_individual_scheme")
    (s, IndividualSchemeFunction(f, deps)) => {
      let env = indtab_get_env(eff)
      let deps = match deps {
        None => @list.List([])
        Some(deps) => deps(env, ind)
      }
      let mut eff = eff
      for dep in deps {
        eff = indtab_declare_scheme_dependence(poly~, eff, dep)
      }
      let (_, eff) = indtab_define_individual_scheme_base(
        loc?,
        poly~,
        kind,
        s,
        f,
        internal~,
        names,
        ind,
        eff,
      )
      eff
    }
  }
}

///|
/// Assumes that dependencies are already defined.
fn indtab_define_mutual_scheme_base(
  locmap? : Locmap,
  poly~ : @engine.PolyFlags,
  kind : String,
  suff : String,
  f : MutualSchemeObjectFunction,
  internal~ : Bool,
  names : @list.List[(Int, String)],
  mind : @kernel.KerName,
  eff : Handle,
) -> (Array[@kernel.KerName], Handle) raise {
  let locmap = match locmap {
    Some(l) => l
    None => Locmap::default(None)
  }
  let env = indtab_get_env(eff)
  let (cl, ctx) = f(env, eff, mind)
  let mib = env.lookup_mind(mind)
  let ids = Array::makei(mib.mind_packets.length(), i => {
    match names.lookup(i) {
      Some(id) => id
      None =>
        @engine.add_suffix(mib.mind_packets[i].mind_typename, "_" + suff)
    }
  })
  if ids.length() != cl.length() {
    abort("Ind_tables.define_mutual_scheme: Array.fold_left2_map_i")
  }
  let mut effs = eff
  let consts = []
  for i in 0..<ids.length() {
    let role = Schema({ mind, idx: i }, kind)
    let loc = Locmap::lookup(locmap~, { mind, idx: i })
    let (cst, effs1) = indtab_define(
      loc?,
      internal,
      role,
      ids[i],
      cl[i],
      poly,
      ctx,
      effs,
    )
    effs = effs1
    consts.push(cst)
  }
  (consts, effs)
}

///|
fn indtab_define_mutual_scheme(
  locmap? : Locmap,
  poly~ : @engine.PolyFlags,
  kind : String,
  internal~ : Bool,
  names : @list.List[(Int, String)],
  mind : @kernel.KerName,
  eff : Handle,
) -> Handle raise {
  match indtab_find_scheme_object(kind) {
    (_, IndividualSchemeFunction(_)) => abort("Ind_tables.define_mutual_scheme")
    (s, MutualSchemeFunction(f, deps)) => {
      let env = indtab_get_env(eff)
      let deps = match deps {
        None => @list.List([])
        Some(deps) => deps(env, mind)
      }
      let mut eff = eff
      for dep in deps {
        eff = indtab_declare_scheme_dependence(poly~, eff, dep)
      }
      let (_, eff) = indtab_define_mutual_scheme_base(
        locmap?,
        poly~,
        kind,
        s,
        f,
        internal~,
        names,
        mind,
        eff,
      )
      eff
    }
  }
}

///|
fn indtab_declare_scheme_dependence(
  poly~ : @engine.PolyFlags,
  eff : Handle,
  sd : SchemeDependency,
) -> Handle raise {
  match sd {
    SchemeIndividualDep(ind, kind) =>
      if indtab_local_check_scheme(kind.key, ind, eff) {
        eff
      } else {
        indtab_define_individual_scheme(
          poly~,
          kind.key,
          internal=true,
          None,
          ind,
          eff,
        )
      }
    SchemeMutualDep(mind, kind) =>
      if indtab_local_check_scheme(kind.key, { mind, idx: 0 }, eff) {
        eff
      } else {
        indtab_define_mutual_scheme(
          kind.key,
          poly~,
          internal=true,
          @list.List([]),
          mind,
          eff,
        )
      }
  }
}

///|
fn indtab_register_schemes(sch : Handle) -> Unit raise {
  for reg in sch.sch_reg.rev() {
    let (id, kn, loc, univs) = reg
    (register_definition_scheme.val)(false, id, kn, univs, loc)
  }
}

///|
/// [define_individual_scheme ?loc ~poly kind names ind]: forces the
/// generation of a scheme, possibly with a user-level name.
pub fn define_individual_scheme(
  loc? : @lib.Loc,
  poly~ : @engine.PolyFlags,
  kind : SchemeKind[Individual],
  names : String?,
  ind : @kernel.Inductive,
) -> Unit raise {
  let sch = indtab_empty_schemes(@engine.empty_side_effects)
  let eff = indtab_define_individual_scheme(
    loc?,
    poly~,
    kind.key,
    internal=false,
    names,
    ind,
    sch,
  )
  indtab_globally_declare_schemes(eff)
  indtab_register_schemes(eff)
  indtab_redeclare_schemes(eff)
}

///|
/// [define_mutual_scheme ?locmap ~poly kind names mind]
pub fn define_mutual_scheme(
  locmap? : Locmap,
  poly~ : @engine.PolyFlags,
  kind : SchemeKind[Mutual],
  names : @list.List[(Int, String)],
  mind : @kernel.KerName,
) -> Unit raise {
  let sch = indtab_empty_schemes(@engine.empty_side_effects)
  let eff = indtab_define_mutual_scheme(
    locmap?,
    poly~,
    kind.key,
    internal=false,
    names,
    mind,
    sch,
  )
  indtab_globally_declare_schemes(eff)
  indtab_register_schemes(eff)
  indtab_redeclare_schemes(eff)
}

// Default declaration functions (vernac/declare.ml) -----------------------------
//
// Ports of the parts of vernac/declare.ml and vernac/declareUniv.ml that the
// two hooks above stand for, used until vernac is ported.

///|
/// [Declare.declare_definition_scheme ~univs ~name ~effs c]:
/// [declare_private_constant ~name ~opaque:false (pure_definition_entry
/// ~univs c) effs].
fn indtab_default_declare_definition_scheme(
  univs : @engine.NamedUniversesEntry,
  name : String,
  effs : @engine.SideEffects,
  c : @kernel.Constr,
) -> (@kernel.KerName, @engine.SideEffects) raise {
  // cast_pure_proof_entry / extract_monomorphic
  let (usubst, univ_entry, ctx) : (
    @kernel.SortLevelSubst,
    @kernel.UniversesEntry,
    @kernel.ContextSet,
  ) = match univs.0 {
    MonomorphicEntry(ctx, subst) =>
      (
        @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
        Monomorphic_entry,
        ctx,
      )
    PolymorphicEntry(uctx) => {
      let (_, auctx) = @kernel.abstract_universes(uctx)
      let usubst = indtab_abstract_subst(uctx.instance)
      (usubst, Polymorphic_entry(auctx), @kernel.empty_context_set)
    }
  }
  let body = @kernel.subst_univs_level_constr(usubst, c)
  let de : @kernel.DefinitionEntry = {
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: univ_entry,
    definition_entry_inline_code: false,
  }
  @engine.push_side_effects(name, DefinitionEff(de), ctx, effs)
}

///|
/// [Declare.constant_obj] restricted to what schemes use (the import
/// status is always [ImportDefaultBehavior] and there are no user
/// warnings).
priv struct IndtabConstantObj {
  cst_kind : @interp.LogicalKind
  cst_loc : @lib.Loc?
}

///|
priv suberror IndtabAlreadyDeclared {
  IndtabAlreadyDeclared(String?, String)
}

///|
fn indtab_cache_constant(
  oname : (@library.FullPath, @kernel.KerName),
  obj : IndtabConstantObj,
) -> Unit raise {
  let (sp, kn) = oname
  let gr : @kernel.GlobRef = ConstRef(kn)
  @library.Nametab::push(Until(1), sp, gr)
  @interp.add_constant_kind(@library.Global::env(), kn, obj.cst_kind)
  match obj.cst_loc {
    Some(loc) => @library.Nametab::set_cci_src_loc(TrueGlobal(gr), loc)
    None => ()
  }
}

///|
fn indtab_load_constant(
  i : Int,
  oname : (@library.FullPath, @kernel.KerName),
  obj : IndtabConstantObj,
) -> Unit raise {
  let (sp, kn) = oname
  if @library.Nametab::exists_cci(sp) {
    raise IndtabAlreadyDeclared(None, sp.basename())
  }
  let gr : @kernel.GlobRef = ConstRef(kn)
  @library.Nametab::push(Until(i), sp, gr)
  @interp.add_constant_kind(@library.Global::env(), kn, obj.cst_kind)
  match obj.cst_loc {
    Some(loc) => @library.Nametab::set_cci_src_loc(TrueGlobal(gr), loc)
    None => ()
  }
}

///|
fn indtab_open_constant(
  i : Int,
  oname : (@library.FullPath, @kernel.KerName),
  _obj : IndtabConstantObj,
) -> Unit raise {
  let (sp, kn) = oname
  @library.Nametab::push(Exactly(i), sp, ConstRef(kn))
}

///|
/// [objConstant]
let indtab_in_constant : (String, IndtabConstantObj) -> @library.Obj = @library.declare_named_object(
  {
    ..@library.default_object("IND_TABLES-SCHEME-CONSTANT"),
    cache_function: o => indtab_cache_constant(o.0, o.1),
    load_function: (i, o) => indtab_load_constant(i, o.0, o.1),
    open_function: @library.filtered_open((i, o : (
      (@library.FullPath, @kernel.KerName),
      IndtabConstantObj,
    )) => indtab_open_constant(i, o.0, o.1)),
    subst_function: @library.ident_subst_function,
    classify_function: _ => Substitute,
    discharge_function: o => Some(o),
  },
)

///|
/// [Declare.register_constant loc cst kind local] (with [local =
/// ImportDefaultBehavior] and no user warnings).
fn indtab_register_constant(
  loc : @lib.Loc?,
  cst : @kernel.KerName,
  kind : @interp.LogicalKind,
) -> Unit raise {
  let id = cst.get_label()
  @library.Lib::add_leaf(indtab_in_constant(id, { cst_kind: kind, cst_loc: loc }))
  @interp.declare_constant_implicits(cst)
  @interp.declare_ref_arguments_scope(ConstRef(cst))
}

///|
/// [DeclareUniv.universe_name_decl] with the [QualifiedUniv] source.
priv struct IndtabUnivNames {
  qual : @kernel.DirPath
  univs : Array[(String, @kernel.UGlobal)]
}

///|
fn indtab_do_univ_name(
  check~ : Bool,
  i : @library.Visibility,
  dp : @library.FullPath,
  qual : @kernel.DirPath,
  idu : (String, @kernel.UGlobal),
) -> Unit raise {
  let (id, univ) = idu
  // qualify_univ
  let path = @library.append_path(dp, qual)
  let i = @library.map_visibility(n => n + qual.ids.length(), i)
  let sp = @library.add_path_suffix(path, id)
  if check && @library.Nametab::exists_universe(sp) {
    raise IndtabAlreadyDeclared(Some("Universe"), sp.basename())
  }
  @library.Nametab::push_universe(i, sp, univ)
}

///|
/// [DeclareUniv.input_univ_names]
let indtab_input_univ_names : (IndtabUnivNames) -> @library.Obj = @library.declare_named_object_gen(
  {
    ..@library.default_object("IND_TABLES-SCHEME-UNIV-NAMES"),
    cache_function: po => {
      let (prefix, o) = po
      let depth = @library.Lib::sections_depth()
      let dp = @library.path_pop_n_suffixes(depth, prefix.obj_path) catch {
        _ => abort("DeclareUniv.cache_univ_names: path_pop_n_suffixes")
      }
      for u in o.univs {
        indtab_do_univ_name(check=true, Until(1), dp, o.qual, u)
      }
    },
    load_function: (i, po) => {
      let (prefix, o) = po
      for u in o.univs {
        indtab_do_univ_name(check=false, Until(i), prefix.obj_path, o.qual, u)
      }
    },
    open_function: @library.filtered_open((i : Int, po : (
      @library.ObjectPrefix,
      IndtabUnivNames,
    )) => {
      let (prefix, o) = po
      for u in o.univs {
        indtab_do_univ_name(check=false, Exactly(i), prefix.obj_path, o.qual, u)
      }
    }),
    discharge_function: o => Some(o),
    classify_function: _ => Escape,
  },
)

///|
/// [DeclareUniv.declare_univ_binders (ConstRef kn) univs]
fn indtab_declare_univ_binders(
  kn : @kernel.KerName,
  univs : @engine.NamedUniversesEntry,
) -> Unit raise {
  let l = kn.get_label()
  match univs.0 {
    PolymorphicEntry(_) => ()
    MonomorphicEntry(ctx, _) => {
      let pl = univs.1
      if !pl.qbinders.is_empty() {
        abort("DeclareUniv.declare_univ_binders: assert")
      }
      // First the explicitly named universes
      let mut named : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet::empty()
      let mut univs_named : @list.List[(String, @kernel.UGlobal)] = @list.List([])
      // Id.Map order
      for id_univ in @kernel.id_map_bindings(pl.ubinders) {
        let (id, univ) = id_univ
        match univ.name() {
          None =>
            // having Prop/Set/Var as binders is nonsense, unification levels
            // are the ones that were not part of the entry
            if !univ.is_unif() {
              abort("DeclareUniv.declare_univ_binders: assert")
            }
          Some(g) => univs_named = univs_named.prepend((id, g))
        }
        named = named.insert(univ)
      }
      // then invent names for the rest
      let prefix = @library.add_path_suffix(
        @library.Lib::cwd_except_section(),
        l,
      )
      let mut names = pl.ubinders
      let mut cnt = 0
      let mut all = univs_named
      for univ in ctx.levels.difference(named) {
        // invent_name
        let mut i = cnt
        let mut na = ""
        while true {
          na = "u" + i.to_string()
          let sp = @library.add_path_suffix(prefix, na)
          if names.contains(na) || @library.Nametab::exists_universe(sp) {
            i = i + 1
          } else {
            break
          }
        }
        names = names.insert(na, univ)
        cnt = i + 1
        let g = match univ.name() {
          Some(g) => g
          None => abort("DeclareUniv.declare_univ_binders: Option.get")
        }
        all = all.prepend((na, g))
      }
      if !all.is_empty() {
        @library.Lib::add_leaf(
          indtab_input_univ_names({
            qual: @kernel.DirPath::make([l]),
            univs: all.to_array(),
          }),
        )
      }
    }
  }
}

///|
/// [Declare.register_definition_scheme ~internal ~name ~const ~univs ?loc ()]
fn indtab_default_register_definition_scheme(
  internal : Bool,
  name : String,
  kn : @kernel.KerName,
  univs : @engine.NamedUniversesEntry,
  loc : @lib.Loc?,
) -> Unit raise {
  let kind : @interp.LogicalKind = IsDefinition(Scheme)
  // fallback_loc ~warn:false name None
  let floc = @lib.Loc::get_current_command_loc()
  indtab_register_constant(floc, kn, kind)
  indtab_declare_univ_binders(kn, univs)
  @interp.dump_definition(@lib.CAst::make(kn.get_label(), loc?), false, "scheme")
  if !internal {
    @lib.Flags::if_verbose(
      (x : @lib.Pp) => @lib.Feedback::msg_info(x),
      @lib.str(name) + @lib.str(" is defined"),
    )
  }
}

///|
fn init {
  @lib.CErrors::register_handler(e => match e {
    IndtabAlreadyDeclared(kind, id) =>
      Some(
        (match kind {
          None => @lib.mt()
          Some(s) => @lib.str(s) + @lib.spc()
        }) +
        @lib.str(id) +
        @lib.str(" already exists."),
      )
    _ => None
  })
}

///|
/// Upstream [UVars.make_instance_subst inst]: the substitution mapping the
/// [i]-th quality (resp. level) of [inst] to the [i]-th bound variable, as
/// used together with [UVars.abstract_universes].
fn indtab_abstract_subst(inst : @kernel.Instance) -> @kernel.SortLevelSubst {
  let mut quals : @sorted_map.SortedMap[@kernel.QVar, @kernel.Quality] = @sorted_map.SortedMap::empty()
  for i, q in inst.quals {
    match q {
      QVar(v) => quals = quals.insert(v, QVar(QV(i)))
      _ => abort("UVars.make_instance_subst: assert")
    }
  }
  let mut levels : @sorted_map.SortedMap[@kernel.Level, @kernel.Level] = @sorted_map.SortedMap::empty()
  for i, l in inst.univs {
    levels = levels.insert(l, @kernel.Level::make_var(i))
  }
  @kernel.SortLevelSubst::make(quals, levels)
}
