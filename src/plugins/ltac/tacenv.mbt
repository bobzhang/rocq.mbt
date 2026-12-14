// Port of plugins/ltac/tacenv.ml: centralizes the various ways of
// registering tactics.
//
// Deviations:
// * [TacStore = Store.Make ()] is the struct [TacStore] (fields are
//   [@clib.DynTag]s created by [TacStore::field]).
// * [?warn:(?loc:Loc.t -> unit -> unit)] is [warn? : (@lib.Loc?) -> Unit raise] (warnings may be errors).
// * [TacticTab = Nametab.EasyNoWarn(TacticV)()] is the
//   [@library.ImperativeNametab[KerName]] [tenv_tactic_tab] (summary
//   "ltac1tab", stage Interp). [push_tactic] raises (OCaml: the
//   "Cannot mask the absolute name" user error of [Nametab.push] escapes
//   too). [exists_tactic] cannot raise: [Nametab.exists] only catches
//   [Not_found], the only error its lookup raises (anything else aborts).
// * [Tacenv.register_ltac] is [tacenv_register_ltac] (the name
//   [register_ltac] is [Tacentries.register_ltac]).
// * [KerName.Map]s are [@sorted_map.SortedMap[KerName, _]] (the [Compare]
//   of [KerName] is the HMap order, see PORTING.md). The ML tactic table
//   ([MLTacMap], a plain [ref], not a summary) is a builtin [Map]: only
//   [mem]/[find]/[add]/[remove] are used, so its order is not observable.
// * [Not_found] of [interp_ltac], [is_ltac_for_ml_tactic] and of
//   [KerName.Map.modify] in [replace] is [@library.NotFound].
// * The anomaly "Cannot redeclare tactic ..." of [register_ml_tactic]
//   aborts (the function cannot raise; its callers run from [fn init]).
// * [Lib.make_oname] is [@library.Lib::make_oname].

// Tactic naming -------------------------------------------------------------

///|
/// [TacticTab = Nametab.EasyNoWarn(TacticV)()]
let tenv_tactic_tab : @library.ImperativeNametab[@kernel.KerName] = @library.ImperativeNametab::easy_no_warn(
  stage=Interp,
  summary_name="ltac1tab",
)

///|
/// [push_tactic vis sp kn]
pub fn push_tactic(
  vis : @library.Visibility,
  sp : @library.FullPath,
  kn : @kernel.KerName,
) -> Unit raise {
  tenv_tactic_tab.push(vis, sp, kn)
}

///|
/// [locate_tactic qid]: raises [@library.NotFound].
pub fn locate_tactic(qid : @library.Qualid) -> @kernel.KerName raise {
  tenv_tactic_tab.locate(qid)
}

///|
/// [locate_extended_all_tactic qid]
pub fn locate_extended_all_tactic(
  qid : @library.Qualid,
) -> @list.List[@kernel.KerName] {
  @list.List(tenv_tactic_tab.locate_all(qid))
}

///|
/// [exists_tactic sp]
pub fn exists_tactic(sp : @library.FullPath) -> Bool {
  tenv_tactic_tab.exists(sp) catch {
    e => abort("Tacenv.exists_tactic: unexpected error " + e.to_string())
  }
}

///|
/// [path_of_tactic kn]: raises [@library.NotFound].
pub fn path_of_tactic(kn : @kernel.KerName) -> @library.FullPath raise {
  tenv_tactic_tab.to_path(kn)
}

///|
/// [shortest_qualid_of_tactic kn]: raises [@library.NotFound].
pub fn shortest_qualid_of_tactic(kn : @kernel.KerName) -> @library.Qualid raise {
  tenv_tactic_tab.shortest_qualid(@sorted_set.SortedSet::empty(), kn)
}

// Tactic notations ----------------------------------------------------------

///|
/// [alias]: type of tactic alias, used in the [TacAlias] node.
pub type Alias = @kernel.KerName

///|
/// [alias_tactic]: contents of a tactic notation.
pub(all) struct AliasTactic {
  alias_args : @list.List[String]
  alias_body : GlobTacticExpr
  alias_deprecation : @lib.Deprecation?
  alias_is_ml : MlTacticEntry?
}

///|
/// [alias_map]
let tenv_alias_map : Ref[@sorted_map.SortedMap[@kernel.KerName, AliasTactic]] = @library.Summary::ref_(
  name="tactic-alias",
  @sorted_map.SortedMap::empty(),
)

///|
/// [register_alias key tac]: register a tactic alias.
pub fn register_alias(key : @kernel.KerName, tac : AliasTactic) -> Unit {
  tenv_alias_map.val = tenv_alias_map.val.insert(key, tac)
}

///|
/// [interp_alias key]: recover the body of an alias. Raises an anomaly if it
/// does not exist.
pub fn interp_alias(key : @kernel.KerName) -> AliasTactic raise {
  match tenv_alias_map.val.get(key) {
    Some(t) => t
    None =>
      @lib.anomaly(
        @lib.str("Unknown tactic alias: ") + key.print() + @lib.str("."),
      )
  }
}

///|
/// [check_alias key]: whether an alias is defined.
pub fn check_alias(key : @kernel.KerName) -> Bool {
  tenv_alias_map.val.contains(key)
}

// Rocq tactic definitions ---------------------------------------------------

///|
/// [ltac_entry]
pub(all) struct LtacEntry {
  /// Whether the tactic is defined from ML-side
  tac_for_ml : Bool
  /// The current body of the tactic
  tac_body : GlobTacticExpr
  /// List of modules redefining the tactic in reverse chronological order
  tac_redef : @list.List[@kernel.ModPath]
  /// Deprecation notice to be printed when the tactic is used
  tac_deprecation : @lib.Deprecation?
}

///|
/// [mactab]
let tenv_mactab : Ref[@sorted_map.SortedMap[@kernel.KerName, LtacEntry]] = @library.Summary::ref_(
  name="tactic-definition",
  @sorted_map.SortedMap::empty(),
)

///|
/// [ltac_entries ()]: low-level access to all Ltac entries currently
/// defined ([KerName.Map]: iterated in the HMap order of [KerName]).
pub fn ltac_entries() -> @sorted_map.SortedMap[@kernel.KerName, LtacEntry] {
  tenv_mactab.val
}

///|
/// [interp_ltac kn]: find a user-defined tactic by name. Raises
/// [@library.NotFound] if it is absent.
pub fn interp_ltac(kn : @kernel.KerName) -> GlobTacticExpr raise {
  match tenv_mactab.val.get(kn) {
    Some(e) => e.tac_body
    None => raise @library.NotFound
  }
}

///|
/// [is_ltac_for_ml_tactic kn]: whether the tactic is defined from ML-side.
/// Raises [@library.NotFound] if it is absent.
pub fn is_ltac_for_ml_tactic(kn : @kernel.KerName) -> Bool raise {
  match tenv_mactab.val.get(kn) {
    Some(e) => e.tac_for_ml
    None => raise @library.NotFound
  }
}

///|
/// [add ~depr kn b t]
fn tenv_add(
  depr : @lib.Deprecation?,
  kn : @kernel.KerName,
  b : Bool,
  t : GlobTacticExpr,
) -> Unit {
  let entry = {
    tac_for_ml: b,
    tac_body: t,
    tac_redef: @list.List([]),
    tac_deprecation: depr,
  }
  tenv_mactab.val = tenv_mactab.val.insert(kn, entry)
}

///|
/// [replace kn path t]: [KerName.Map.modify] raises [Not_found] on an
/// unknown name.
fn tenv_replace(
  kn : @kernel.KerName,
  path : @kernel.ModPath,
  t : GlobTacticExpr,
) -> Unit raise {
  match tenv_mactab.val.get(kn) {
    None => raise @library.NotFound
    Some(e) =>
      tenv_mactab.val = tenv_mactab.val.insert(kn, {
        ..e,
        tac_body: t,
        tac_redef: e.tac_redef.prepend(path),
      })
  }
}

///|
/// [tac_deprecation kn]: the tactic deprecation notice, if any.
pub fn tac_deprecation(kn : @kernel.KerName) -> @lib.Deprecation? {
  match tenv_mactab.val.get(kn) {
    Some(e) => e.tac_deprecation
    None => None
  }
}

///|
/// [tacdef]
priv struct TenvTacdef {
  local_ : Bool
  id : String
  for_ml : Bool
  expr : GlobTacticExpr
  depr : @lib.Deprecation?
}

///|
/// [load_md i (prefix, tacdef)]
fn tenv_load_md(
  i : Int32,
  p : (@library.ObjectPrefix, TenvTacdef),
) -> Unit raise {
  let (prefix, d) = p
  let (sp, kn) = @library.Lib::make_oname(prefix, d.id)
  if !d.local_ {
    push_tactic(Until(i), sp, kn)
  }
  tenv_add(d.depr, kn, d.for_ml, d.expr)
}

///|
/// [open_md i (prefix, tacdef)]
fn tenv_open_md(
  i : Int32,
  p : (@library.ObjectPrefix, TenvTacdef),
) -> Unit raise {
  // todo: generate a warning when non-unique, record choices for non-unique
  // mappings
  let (prefix, d) = p
  let (sp, kn) = @library.Lib::make_oname(prefix, d.id)
  if !d.local_ {
    push_tactic(Exactly(i), sp, kn)
  }
}

///|
/// [cache_md (prefix, tacdef)]
fn tenv_cache_md(p : (@library.ObjectPrefix, TenvTacdef)) -> Unit raise {
  let (prefix, d) = p
  let (sp, kn) = @library.Lib::make_oname(prefix, d.id)
  push_tactic(Until(1), sp, kn)
  tenv_add(d.depr, kn, d.for_ml, d.expr)
}

///|
/// [subst_md (subst, tacdef)]
fn tenv_subst_md(subst : @kernel.Substitution, d : TenvTacdef) -> TenvTacdef {
  { ..d, expr: subst_tactic(subst, d.expr), }
}

///|
/// [inMD]
let tenv_in_md : (TenvTacdef) -> @library.Obj = @library.declare_named_object_gen({
    ..@library.default_object("TAC-DEFINITION"),
    cache_function: tenv_cache_md,
    load_function: tenv_load_md,
    open_function: @library.filtered_open((i, p) => tenv_open_md(i, p)),
    subst_function: tenv_subst_md,
    classify_function: _ => Substitute,
  },
)

///|
/// [Tacenv.register_ltac for_ml local ?deprecation id tac] (the name
/// [register_ltac] is [Tacentries.register_ltac]): register a new Ltac
/// with the given name and body ([for_ml]: done from the ML side; [local]:
/// local definition). It also puts the Ltac name in the nametab, so that it
/// can be used unqualified.
pub fn tacenv_register_ltac(
  for_ml : Bool,
  local_ : Bool,
  deprecation? : @lib.Deprecation,
  id : String,
  tac : GlobTacticExpr,
) -> Unit raise {
  @library.Lib::add_leaf(
    tenv_in_md({ local_, id, for_ml, expr: tac, depr: deprecation, }),
  )
}

///|
/// [tacreplace]
priv struct TenvTacreplace {
  repl_local : @library.Locality
  repl_tac : @kernel.KerName
  repl_expr : GlobTacticExpr
}

///|
/// [load_replace i (prefix, tacreplace)]
fn tenv_load_replace(
  _i : Int32,
  p : (@library.ObjectPrefix, TenvTacreplace),
) -> Unit raise {
  let (prefix, r) = p
  match r.repl_local {
    Local | Export => ()
    SuperGlobal => tenv_replace(r.repl_tac, prefix.obj_mp, r.repl_expr)
  }
}

///|
/// [open_replace i (prefix, tacreplace)]
fn tenv_open_replace(
  _i : Int32,
  p : (@library.ObjectPrefix, TenvTacreplace),
) -> Unit raise {
  let (prefix, r) = p
  match r.repl_local {
    Local | SuperGlobal => ()
    Export => tenv_replace(r.repl_tac, prefix.obj_mp, r.repl_expr)
  }
}

///|
/// [cache_replace (prefix, tacreplace)]
fn tenv_cache_replace(
  p : (@library.ObjectPrefix, TenvTacreplace),
) -> Unit raise {
  let (prefix, r) = p
  tenv_replace(r.repl_tac, prefix.obj_mp, r.repl_expr)
}

///|
/// [subst_replace (subst, tacreplace)]
fn tenv_subst_replace(
  subst : @kernel.Substitution,
  r : TenvTacreplace,
) -> TenvTacreplace {
  // OCaml evaluates the record fields right to left (no observable effect).
  let repl_expr = subst_tactic(subst, r.repl_expr)
  let repl_tac = @kernel.subst_kn(subst, r.repl_tac)
  { repl_local: r.repl_local, repl_tac, repl_expr, }
}

///|
/// [classify_replace o]
fn tenv_classify_replace(o : TenvTacreplace) -> @library.Substitutivity {
  match o.repl_local {
    Local => Dispose
    Export | SuperGlobal => Substitute
  }
}

///|
/// [inReplace]
let tenv_in_replace : (TenvTacreplace) -> @library.Obj = @library.declare_named_object_gen({
    ..@library.default_object("TAC-REDEFINITION"),
    cache_function: tenv_cache_replace,
    load_function: tenv_load_replace,
    // should this be simple_open ie only redefine when importing the module
    // containing the redef instead of a parent?
    open_function: @library.filtered_open((i, p) => tenv_open_replace(i, p)),
    subst_function: tenv_subst_replace,
    classify_function: tenv_classify_replace,
  },
)

///|
/// [redefine_ltac local kn tac]: replace a Ltac with the given name and body.
pub fn redefine_ltac(
  local_ : @library.Locality,
  kn : @kernel.KerName,
  tac : GlobTacticExpr,
) -> Unit raise {
  @library.Lib::add_leaf(
    tenv_in_replace({ repl_local: local_, repl_tac: kn, repl_expr: tac, }),
  )
}

// ML tactic extensions ------------------------------------------------------

///|
/// [TacStore.t]
pub struct TacStore {
  priv map : @sorted_map.SortedMap[Int32, @clib.Dyn]
}

///|
let tacenv_store_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [TacStore.field name]: declares a new field of the store. Names must be
/// unique.
pub fn[A] TacStore::field(name : String) -> @clib.DynTag[A] {
  tacenv_store_registry.create(name) catch {
    _ => abort("Store.field: field \{name} already declared")
  }
}

///|
/// [TacStore.empty]
pub fn TacStore::empty() -> TacStore {
  { map: @sorted_map.SortedMap::empty(), }
}

///|
/// [TacStore.set]
pub fn[A] TacStore::set(
  self : TacStore,
  field : @clib.DynTag[A],
  v : A,
) -> TacStore {
  { map: self.map.insert(field.id(), @clib.Dyn::inj(v, field)), }
}

///|
/// [TacStore.get]
pub fn[A] TacStore::get(self : TacStore, field : @clib.DynTag[A]) -> A? {
  match self.map.get(field.id()) {
    None => None
    Some(d) => d.prj(field)
  }
}

///|
/// [TacStore.remove]
pub fn[A] TacStore::remove(
  self : TacStore,
  field : @clib.DynTag[A],
) -> TacStore {
  { map: self.map.remove(field.id()), }
}

///|
/// [TacStore.merge s1 s2]: adds all the fields of [s1] (= [self]) into
/// [s2] (= [other]), so the bindings of the first store take precedence.
pub fn TacStore::merge(self : TacStore, other : TacStore) -> TacStore {
  let mut m = other.map
  for k, v in self.map {
    m = m.insert(k, v)
  }
  { map: m, }
}

///|
/// [TacStore.is_empty]
pub fn TacStore::is_empty(self : TacStore) -> Bool {
  self.map.is_empty()
}

///|
/// [interp_sign]
pub(all) struct InterpSign {
  lfun : @sorted_map.SortedMap[String, @pretyping.Val]
  poly : @engine.PolyFlags
  extra : TacStore
}

///|
/// [ml_tactic]: type of external tactics, used by [TacML].
pub type MlTactic = (@list.List[@pretyping.Val], InterpSign) -> @engine.Tactic[
  Unit,
] raise

///|
/// [pr_tacname t]
fn tenv_pr_tacname(t : MlTacticName) -> @lib.Pp {
  @lib.str(t.mltac_plugin) + @lib.str("::") + @lib.str(t.mltac_tactic)
}

///|
/// [tac_tab]: the ML tactic table.
let tenv_tac_tab : Map[MlTacticName, (((@lib.Loc?) -> Unit raise)?, Array[MlTactic])] = Map([],
)

///|
/// [register_ml_tactic ?overwrite ?warn s t]: register an external tactic.
pub fn register_ml_tactic(
  overwrite~ : Bool = false,
  warn? : (@lib.Loc?) -> Unit raise,
  s : MlTacticName,
  t : Array[MlTactic],
) -> Unit {
  if tenv_tac_tab.contains(s) {
    if overwrite {
      tenv_tac_tab.remove(s)
    } else {
      abort(
        "Anomaly: " +
        @lib.string_of_ppcmds(
          @lib.str("Cannot redeclare tactic ") +
          tenv_pr_tacname(s) +
          @lib.str("."),
        ),
      )
    }
  }
  tenv_tac_tab[s] = (warn, t)
}

///|
/// The error "The tactic ... is not installed."
fn tenv_not_installed(s : MlTacticName) -> @lib.Pp {
  @lib.str("The tactic ") + tenv_pr_tacname(s) + @lib.str(" is not installed.")
}

///|
/// [intern_check_ml_tac_alias ?loc e]
pub fn intern_check_ml_tac_alias(
  loc? : @lib.Loc,
  e : MlTacticEntry,
) -> Unit raise {
  let s = e.mltac_name
  match tenv_tac_tab.get(s) {
    Some((warn, _tacs)) =>
      match warn {
        Some(w) => w(loc)
        None => ()
      }
    None => @lib.user_err(tenv_not_installed(s), loc?)
  }
}

///|
/// [interp_ml_tactic e]: get the named tactic. Raises a user error if it
/// does not exist.
pub fn interp_ml_tactic(e : MlTacticEntry) -> MlTactic raise {
  let s = e.mltac_name
  let i = e.mltac_index
  match tenv_tac_tab.get(s) {
    Some((_warn, tacs)) if i < tacs.length() => tacs[i]
    _ => @lib.user_err(tenv_not_installed(s))
  }
}
