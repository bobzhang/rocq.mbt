// Port of interp/genintern.ml: internalization of generic arguments.
//
// Deviations:
// * [Store = Store.Make ()] is the type [Store] of this package (a fresh
//   extensible heterogeneous map with its own field registry, as
//   [Evd.Store] in src/engine): [Store.field] is [Store::field],
//   [Store.empty] is [Store::empty()], [set]/[get]/[remove]/[merge]/
//   [is_empty] are methods; [Store.field] is [StoreField[A]]
//   (= [@clib.DynTag[A]]). Declaring a field name twice is an anomaly.
// * Registries follow src/pretyping/genarg.mbt and gensubst.mbt: the
//   [Intern] registry ([Genarg.Register]) stores erased functions on raw /
//   globalized [GenericArgument]s; [register_intern0] / [intern] convert
//   with the witness. As in OCaml, only base ([ExtraArg]) generic types can
//   be registered or looked up ([intern] of a composite type, or
//   [generic_intern] of a composite argument, is an anomaly), and looking
//   up an unregistered type is an anomaly ("intern function not found").
// * The [CIntern], [InternPat] and [NtnSubst] registries
//   ([GenConstr.Register]) store erased functions on [GenConstrRaw] /
//   [GenConstrGlb]. [CIntern.get] / [NtnSubst.get] on an unregistered tag is
//   [assert false] (an abort); [generic_intern_pat] reports an unregistered
//   tag with a user error, as in OCaml.
// * Function types: [intern_fun] is [InternFun[R, G]] (a raising closure,
//   since interning reports user errors); [constr_intern_fun] is
//   [ConstrInternFun[R, G]] where OCaml's optional [?loc] is an explicit
//   first argument of type [@lib.Loc?]; [ntn_subst_fun] is [NtnSubstFun[G]]
//   whose substitution callback may raise ("may raise an exception if it
//   fails"). [generic_intern_constr] / [generic_intern_pat] take [loc?]
//   as a MoonBit optional argument (placed last).
// * [Util.Empty.t] is [@pretyping.Empty].
// * [with_used_ntnvars] restores the [ntnvar_used] stacks when [f] raises
//   (OCaml re-raises after [List.tl]), using [defer]; [f] is
//   error-polymorphic ([raise?]).

///|
let gint_store_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [Store.field]
pub type StoreField[A] = @clib.DynTag[A]

///|
/// [Store.t]: extra information carried by [glob_sign].
pub struct Store {
  priv map : @sorted_map.SortedMap[Int, @clib.Dyn]
}

///|
/// [Store.field name]: declares a new field of the store. Names must be
/// unique.
pub fn[A] Store::field(name : String) -> @clib.DynTag[A] {
  gint_store_registry.create(name) catch {
    _ => abort("Store.field: field \{name} already declared")
  }
}

///|
/// [Store.empty]
pub fn Store::empty() -> Store {
  { map: @sorted_map.SortedMap::empty() }
}

///|
/// [Store.set]
pub fn[A] Store::set(self : Store, field : @clib.DynTag[A], v : A) -> Store {
  { map: self.map.insert(field.id(), @clib.Dyn::inj(v, field)) }
}

///|
/// [Store.get]
pub fn[A] Store::get(self : Store, field : @clib.DynTag[A]) -> A? {
  match self.map.get(field.id()) {
    None => None
    Some(d) => d.prj(field)
  }
}

///|
/// [Store.remove]
pub fn[A] Store::remove(self : Store, field : @clib.DynTag[A]) -> Store {
  { map: self.map.remove(field.id()) }
}

///|
/// [Store.merge]: the bindings of the second store take precedence.
pub fn Store::merge(self : Store, other : Store) -> Store {
  let mut m = self.map
  for k, v in other.map {
    m = m.insert(k, v)
  }
  { map: m }
}

///|
/// [Store.is_empty]
pub fn Store::is_empty(self : Store) -> Bool {
  self.map.is_empty()
}

///|
/// [ntnvar_status]
pub(all) struct NtnvarStatus {
  /// list so that we can separate using a variable in different subterms
  mut ntnvar_used : @list.List[Bool]
  mut ntnvar_used_as_binder : Bool
  mut ntnvar_scopes : Subscopes?
  mut ntnvar_binding_ids : NotationVarBinders?
  mut ntnvar_is_only_in_constr : Bool
  ntnvar_typ : NotationVarInternalizationType
}

///|
/// [intern_variable_status]
pub(all) struct InternVariableStatus {
  intern_ids : @sorted_set.SortedSet[String]
  intern_univs : @engine.UniverseBinders
  notation_variable_status : @sorted_map.SortedMap[String, NtnvarStatus]
}

///|
/// [glob_sign]
pub(all) struct GlobSign {
  ltacvars : @sorted_set.SortedSet[String]
  genv : @kernel.Env
  extra : Store
  intern_sign : InternVariableStatus
  strict_check : Bool
}

///|
fn gint_empty_intern_sign(
  univs : @engine.UniverseBinders,
) -> InternVariableStatus {
  {
    intern_ids: @sorted_set.SortedSet::empty(),
    intern_univs: univs,
    notation_variable_status: @sorted_map.SortedMap::empty(),
  }
}

///|
/// [empty_glob_sign ~strict env univs]
pub fn empty_glob_sign(
  strict~ : Bool,
  env : @kernel.Env,
  univs : @engine.UniverseBinders,
) -> GlobSign {
  {
    ltacvars: @sorted_set.SortedSet::empty(),
    genv: env,
    extra: Store::empty(),
    intern_sign: gint_empty_intern_sign(univs),
    strict_check: strict,
  }
}

///|
/// [glob_constr_and_expr]: in globalize tactics, we need to keep the
/// initial [constr_expr] to recompute in the environment by the effective
/// calls to Intro, Inversion, etc. The [constr_expr] field is [None] in
/// TacDef though.
pub type GlobConstrAndExpr = (@pretyping.GlobConstr, ConstrExpr?)

///|
/// [glob_constr_pattern_and_expr]
pub type GlobConstrPatternAndExpr = (
  @sorted_set.SortedSet[String],
  GlobConstrAndExpr,
  @pretyping.UninstantiatedPattern,
)

///|
/// [('raw, 'glb) intern_fun]: the type of functions used for internalizing
/// generic arguments.
pub type InternFun[R, G] = (GlobSign, R) -> (GlobSign, G) raise

///|
/// [('glb) ntn_subst_fun]: [ntnvar_status Id.Map.t] are the surrounding
/// notation variables; [id -> glob_constr option] is the substitution for
/// previous notation variables (may raise an exception if it fails, [None]
/// for recursive part variables).
pub type NtnSubstFun[G] = (
  @sorted_map.SortedMap[String, NtnvarStatus],
  (String) -> @pretyping.GlobConstr? raise,
  G,
) -> G raise

///|
/// [('raw, 'glb) constr_intern_fun]: [?loc] is the first argument.
pub type ConstrInternFun[R, G] = (@lib.Loc?, GlobSign, R) -> G raise

///|
/// [constr_intern_info]
#derive(Eq, Debug)
pub(all) struct ConstrInternInfo {
  passthrough_impls : Bool
}

///|
let gint_default_info : ConstrInternInfo = { passthrough_impls: false }

///|
fn[R, G] gint_wrap_constr_intern(
  tag : @pretyping.GenConstrTag[R, G],
  f : (@lib.Loc?, GlobSign, R) -> G raise,
) -> (@lib.Loc?, GlobSign, R) -> (@pretyping.GlobConstr, ConstrInternInfo) raise {
  (loc, ist, v) => {
    let v = f(loc, ist, v)
    (
      @lib.DAst::make(GGenarg(@pretyping.GenConstr::glb(tag, v)), loc?),
      gint_default_info,
    )
  }
}

// Registries -----------------------------------------------------------------

///|
/// [Intern = Register (InternObj)], with erased objects.
let gint_intern_register : @pretyping.GenRegister[
  (GlobSign, @pretyping.GenericArgument[@pretyping.RLevel]) -> (
    GlobSign,
    @pretyping.GenericArgument[@pretyping.GLevel],
  ) raise,
] = @pretyping.GenRegister::new("intern")

///|
/// Erased [CInternObj] / [InternPatObj] functions.
type GintCInternFun = (@lib.Loc?, GlobSign, @pretyping.GenConstrRaw) -> (
  @pretyping.GlobConstr,
  ConstrInternInfo,
) raise

///|
/// [CIntern = GenConstr.Register (CInternObj)]
let gint_cintern_register : @pretyping.GenConstrRegister[GintCInternFun] = @pretyping.GenConstrRegister::new()

///|
/// [InternPat = GenConstr.Register (InternPatObj)]
let gint_intern_pat_register : @pretyping.GenConstrRegister[GintCInternFun] = @pretyping.GenConstrRegister::new()

///|
/// Erased [NtnSubstObj] functions.
type GintNtnSubstFun = (
  @sorted_map.SortedMap[String, NtnvarStatus],
  (String) -> @pretyping.GlobConstr? raise,
  @pretyping.GenConstrGlb,
) -> @pretyping.GenConstrGlb raise

///|
/// [NtnSubst = GenConstr.Register (NtnSubstObj)]
let gint_ntn_subst_register : @pretyping.GenConstrRegister[GintNtnSubstFun] = @pretyping.GenConstrRegister::new()

///|
/// [intern wit]: the internalization function of a base generic type.
pub fn[R, G, T] intern(
  wit : @pretyping.GenargType[R, G, T],
) -> (GlobSign, R) -> (GlobSign, G) raise {
  let f = gint_intern_register.obj(wit)
  let rw = @pretyping.Genarg::rawwit(wit)
  let gw = @pretyping.Genarg::glbwit(wit)
  (ist, x) => {
    let (ist, g) = f(ist, @pretyping.Genarg::in_gen(rw, x))
    (ist, @pretyping.Genarg::out_gen(gw, g))
  }
}

///|
/// [register_intern0 wit f]
pub fn[R, G, T] register_intern0(
  wit : @pretyping.GenargType[R, G, T],
  f : (GlobSign, R) -> (GlobSign, G) raise,
) -> Unit {
  let rw = @pretyping.Genarg::rawwit(wit)
  let gw = @pretyping.Genarg::glbwit(wit)
  gint_intern_register.register0(wit, (ist, g) => {
    let (ist, v) = f(ist, @pretyping.Genarg::out_gen(rw, g))
    (ist, @pretyping.Genarg::in_gen(gw, v))
  })
}

///|
fn[R, G] gint_cintern_register_tag(
  tag : @pretyping.GenConstrTag[R, G],
  f : (@lib.Loc?, GlobSign, R) -> (@pretyping.GlobConstr, ConstrInternInfo) raise,
) -> Unit {
  gint_cintern_register.register(tag.to_any(), (loc, ist, raw) => {
    let v = match raw.prj(tag) {
      Some(v) => v
      None => abort("Anomaly: Genintern.generic_intern_constr: ill-typed term")
    }
    f(loc, ist, v)
  })
}

///|
fn[R, G] gint_intern_pat_register_tag(
  tag : @pretyping.GenConstrTag[R, G],
  f : (@lib.Loc?, GlobSign, R) -> (@pretyping.GlobConstr, ConstrInternInfo) raise,
) -> Unit {
  gint_intern_pat_register.register(tag.to_any(), (loc, ist, raw) => {
    let v = match raw.prj(tag) {
      Some(v) => v
      None => abort("Anomaly: Genintern.generic_intern_pat: ill-typed term")
    }
    f(loc, ist, v)
  })
}

///|
/// [register_intern_constr_gen tag f]
pub fn[R] register_intern_constr_gen(
  tag : @pretyping.GenConstrTag[R, @pretyping.Empty],
  f : (@lib.Loc?, GlobSign, R) -> (@pretyping.GlobConstr, ConstrInternInfo) raise,
) -> Unit {
  gint_cintern_register_tag(tag, f)
}

///|
/// [register_intern_constr tag f]
pub fn[R, G] register_intern_constr(
  tag : @pretyping.GenConstrTag[R, G],
  f : (@lib.Loc?, GlobSign, R) -> G raise,
) -> Unit {
  gint_cintern_register_tag(tag, gint_wrap_constr_intern(tag, f))
}

///|
/// [generic_intern ist (GenArg (Rawwit wit, v))]
pub fn generic_intern(
  ist : GlobSign,
  g : @pretyping.GenericArgument[@pretyping.RLevel],
) -> (GlobSign, @pretyping.GenericArgument[@pretyping.GLevel]) raise {
  match @pretyping.Genarg::genarg_tag(g) {
    ExtraArgType(s) => (gint_intern_register.obj_of_tag(s))(ist, g)
    _ => abort("Assert_failure: Genarg.get_arg_tag on a non-base type")
  }
}

///|
/// [generic_intern_constr ?loc ist (GenConstr.Raw (tag, v))]
pub fn generic_intern_constr(
  ist : GlobSign,
  raw : @pretyping.GenConstrRaw,
  loc? : @lib.Loc,
) -> (@pretyping.GlobConstr, ConstrInternInfo) raise {
  let internf = gint_cintern_register.get(raw.tag())
  internf(loc, ist, raw)
}

// Internalization in tactic patterns --------------------------------------------

///|
/// [register_intern_pat_gen tag f]
pub fn[R] register_intern_pat_gen(
  tag : @pretyping.GenConstrTag[R, @pretyping.Empty],
  f : (@lib.Loc?, GlobSign, R) -> (@pretyping.GlobConstr, ConstrInternInfo) raise,
) -> Unit {
  gint_intern_pat_register_tag(tag, f)
}

///|
/// [register_intern_pat tag f]
pub fn[R, G] register_intern_pat(
  tag : @pretyping.GenConstrTag[R, G],
  f : (@lib.Loc?, GlobSign, R) -> G raise,
) -> Unit {
  gint_intern_pat_register_tag(tag, gint_wrap_constr_intern(tag, f))
}

///|
/// [generic_intern_pat ?loc ist (GenConstr.Raw (tag, v))]
pub fn generic_intern_pat(
  ist : GlobSign,
  raw : @pretyping.GenConstrRaw,
  loc? : @lib.Loc,
) -> (@pretyping.GlobConstr, ConstrInternInfo) raise {
  match gint_intern_pat_register.find_opt(raw.tag()) {
    None => {
      let name = raw.tag().repr()
      @lib.user_err(
        loc?,
        @lib.str("This quotation is not supported in tactic patterns (") +
        @lib.str(name) +
        @lib.str(")."),
      )
    }
    Some(internf) => internf(loc, ist, raw)
  }
}

// Notation substitution ------------------------------------------------------

///|
/// [substitute_notation tag]
pub fn[R, G] substitute_notation(
  tag : @pretyping.GenConstrTag[R, G],
) -> (
  @sorted_map.SortedMap[String, NtnvarStatus],
  (String) -> @pretyping.GlobConstr? raise,
  G,
) -> G raise {
  let f = gint_ntn_subst_register.get(tag.to_any())
  (avoid, env, v) => {
    let g = f(avoid, env, @pretyping.GenConstr::glb(tag, v))
    match g.prj(tag) {
      Some(v) => v
      None =>
        abort("Anomaly: Genintern.substitute_notation: ill-typed result")
    }
  }
}

///|
/// [register_ntn_subst0 tag f]
pub fn[R, G] register_ntn_subst0(
  tag : @pretyping.GenConstrTag[R, G],
  f : (
    @sorted_map.SortedMap[String, NtnvarStatus],
    (String) -> @pretyping.GlobConstr? raise,
    G,
  ) -> G raise,
) -> Unit {
  gint_ntn_subst_register.register(tag.to_any(), (avoid, env, orig) => {
    let v = match orig.prj(tag) {
      Some(v) => v
      None => abort("Anomaly: Genintern.substitute_notation: ill-typed term")
    }
    let v2 = f(avoid, env, v)
    if physical_equal(v2, v) {
      orig
    } else {
      @pretyping.GenConstr::glb(tag, v2)
    }
  })
}

///|
/// [generic_substitute_notation avoid env (Glb (tag, v) as orig)]
pub fn generic_substitute_notation(
  avoid : @sorted_map.SortedMap[String, NtnvarStatus],
  env : (String) -> @pretyping.GlobConstr? raise,
  orig : @pretyping.GenConstrGlb,
) -> @pretyping.GenConstrGlb raise {
  let f = gint_ntn_subst_register.get(orig.tag())
  f(avoid, env, orig)
}

///|
/// [with_used_ntnvars ntnvars f]: used to compute the set of used notation
/// variables during internalization.
pub fn[A] with_used_ntnvars(
  ntnvars : @sorted_map.SortedMap[String, NtnvarStatus],
  f : () -> A raise?,
) -> (@sorted_set.SortedSet[String], A) raise? {
  for _, status in ntnvars {
    status.ntnvar_used = status.ntnvar_used.prepend(false)
  }
  let mut finished = false
  defer {
    if !finished {
      // exception case: pop the pushed marks before re-raising
      for _, status in ntnvars {
        status.ntnvar_used = match status.ntnvar_used {
          More(_, tail=rest) => rest
          Empty => abort("Failure: tl")
        }
      }
    }
  }
  let v = f()
  finished = true
  let mut used : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  for id, status in ntnvars {
    match status.ntnvar_used {
      Empty => abort("Assert_failure: Genintern.with_used_ntnvars")
      More(false, tail=rest) => status.ntnvar_used = rest
      More(true, tail=rest) => {
        let rest = match rest {
          Empty | More(true, tail=_) => rest
          More(false, tail=rest) => rest.prepend(true)
        }
        status.ntnvar_used = rest
        used = used.insert(id)
      }
    }
  }
  (used, v)
}

///|
/// [create_uniform_genconstr name]: registers trivial intern and subst
/// functions. Other registers should be done by the caller.
pub fn[A : @clib.VoCodec] create_uniform_genconstr(
  name : String,
) -> @pretyping.GenConstrTag[A, A] {
  let tag : @pretyping.GenConstrTag[A, A] = @pretyping.GenConstr::create(name)
  register_intern_constr(tag, (_, _, v) => v)
  @pretyping.Gensubst::register_constr_subst(tag, (_, v) => v)
  tag
}
