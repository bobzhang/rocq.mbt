// Port of vernac/comCoercion.ml (+ comCoercion.mli): declaration of
// coercions (Coercion, Identity Coercion, SubClass, the [:>] of assumptions
// and definitions) and of their libobject "COERCION".
//
// Deviations:
// - The private exception [CoercionError of coercion_error_kind] is the
//   private suberror [CcoeCoercionError(CcoeErrorKind)]; the polymorphic
//   variants [`LOCAL]/[`GLOBAL] are the private enum [CcoeStrength].
// - [Coercionops.find_class_type] answers an [Option] ([None] for
//   [Not_found]); where upstream lets that [Not_found] escape (the name of
//   an identity coercion, [build_id_coercion]) [@library.NotFound] is
//   raised.
// - The libobject [inCoercion] and the category [coe_cat] are top-level
//   values (eagerly registered, as OCaml's module-level [let]s). Libobject
//   substitution functions cannot raise here: an error raised by
//   [Coercionops.subst_coercion] (only possible on a broken environment)
//   aborts.
// - [Printer.pr_global] raising [Not_found] inside the [uniform-inheritance]
//   warning printer (impossible for a declared reference) aborts, since
//   warning printers cannot raise.
// - [assert false] (a [Discharge] scope in the hooks) aborts.
// - OCaml evaluates the operands of [++] right to left: where two operands
//   may raise, the right one is computed first.

///|
/// [coercion_error_kind]
priv enum CcoeErrorKind {
  AlreadyExists
  NotAFunction
  NoSource(@pretyping.ClTyp?)
  ForbiddenSourceClass(@pretyping.ClTyp)
  NoTarget
  WrongTarget(@pretyping.ClTyp, @pretyping.ClTyp)
  NotAClass(@kernel.GlobRef)
}

///|
/// [exception CoercionError of coercion_error_kind]
priv suberror CcoeCoercionError {
  CcoeCoercionError(CcoeErrorKind)
}

///|
/// [`LOCAL] / [`GLOBAL]
priv enum CcoeStrength {
  CcoeLocal
  CcoeGlobal
}

///|
fn ccoe_strength_min(l : Array[CcoeStrength]) -> CcoeStrength {
  if l.iter().any(s => s is CcoeLocal) {
    CcoeLocal
  } else {
    CcoeGlobal
  }
}

///|
fn ccoe_loc_of_bool(b : Bool) -> CcoeStrength {
  if b {
    CcoeLocal
  } else {
    CcoeGlobal
  }
}

// Errors

///|
fn ccoe_explain_coercion_error(
  g : @kernel.GlobRef,
  e : CcoeErrorKind,
) -> @lib.Pp raise {
  match e {
    AlreadyExists => @printing.pr_global(g) + @lib.str(" is already a coercion")
    NotAFunction => @printing.pr_global(g) + @lib.str(" is not a function")
    NoSource(Some(cl)) => {
      let pg = @printing.pr_global(g)
      let pc = @pretyping.pr_class(cl)
      @lib.str("Cannot recognize ") +
      pc +
      @lib.str(" as a source class of ") +
      pg
    }
    NoSource(None) =>
      @lib.str(": cannot find the source class of ") + @printing.pr_global(g)
    ForbiddenSourceClass(cl) =>
      @pretyping.pr_class(cl) + @lib.str(" cannot be a source class")
    NoTarget => @lib.str("Cannot find the target class")
    WrongTarget(clt, cl) => {
      let pclt = @pretyping.pr_class(clt)
      let pcl = @pretyping.pr_class(cl)
      @lib.str("Found target class ") + pcl + @lib.str(" instead of ") + pclt
    }
    NotAClass(ref_) =>
      @lib.str("Type of ") +
      @printing.pr_global(ref_) +
      @lib.str(" does not end with a sort")
  }
}

// Verifications pour l'ajout d'une classe

///|
fn ccoe_check_reference_arity(ref_ : @kernel.GlobRef) -> Unit raise {
  let env = @library.Global::env()
  let (c, _) = @kernel.type_of_global_in_context(env, ref_)
  // FIXME
  if !@pretyping.is_arity(env, @engine.EvarMap::from_env(env), c) {
    raise CcoeCoercionError(NotAClass(ref_))
  }
}

///|
fn ccoe_check_arity(env : @kernel.Env, cl : @pretyping.ClTyp) -> Unit raise {
  match cl {
    CL_FUN | CL_SORT => ()
    CL_CONST(cst) => ccoe_check_reference_arity(ConstRef(cst))
    CL_PROJ(p) =>
      ccoe_check_reference_arity(ConstRef(env.projection_repr_constant(p)))
    CL_SECVAR(id) => ccoe_check_reference_arity(VarRef(id))
    CL_IND(kn) => ccoe_check_reference_arity(IndRef(kn))
  }
}

// Coercions

///|
/// check that the computed target is the provided one
fn ccoe_check_target(
  clt : @pretyping.ClTyp,
  cl : @pretyping.ClTyp?,
) -> Unit raise {
  match cl {
    Some(cl) if !@pretyping.cl_typ_eq(cl, clt) =>
      raise CcoeCoercionError(WrongTarget(clt, cl))
    _ => ()
  }
}

///|
/// condition d'heritage uniforme
fn ccoe_uniform_cond(
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
  lt : @list.List[@kernel.Constr],
) -> Bool {
  let inst = ctx.instance(0)
  let lt = lt.to_array()
  if lt.length() != inst.length() {
    return false
  }
  for i in 0..<lt.length() {
    if !@engine.eq_constr_e(sigma, lt[i], inst[i]) {
      return false
    }
  }
  true
}

///|
/// [class_of_global]
pub fn class_of_global(gr : @kernel.GlobRef) -> @pretyping.ClTyp raise {
  match gr {
    ConstRef(sp) =>
      match @pretyping.PrimitiveProjections::find_opt(sp) {
        Some(p) => CL_PROJ(p)
        None => CL_CONST(sp)
      }
    IndRef(sp) => CL_IND(sp)
    VarRef(id) => CL_SECVAR(id)
    ConstructRef(_) as c =>
      @lib.user_err(
        @lib.str("Constructors, such as ") +
        @printing.pr_global(c) +
        @lib.str(", cannot be used as a class."),
      )
  }
}

///|
/// [get_source env lp source]: [lp] is the (reversed) list of the
/// arguments of the coercion; returns the source class, the context of the
/// arguments it depends on, its arguments and the index of the source class
/// in [lp]. [None] stands for [Not_found].
fn ccoe_get_source(
  env : @kernel.Env,
  lp : @kernel.RelContext,
  source : @pretyping.ClTyp?,
) -> (@pretyping.ClTyp, @kernel.RelContext, @list.List[@kernel.Constr], Int32)? raise {
  match source {
    None => {
      // Take the latest non let-in argument
      let mut l = lp.decls
      while true {
        match l {
          Empty => return None
          More(LocalDef(_), tail=lt) => l = lt
          More(LocalAssum(_, t1), tail=lt) => {
            let lt : @kernel.RelContext = { decls: lt, }
            match
              @pretyping.find_class_type(
                env.push_rel_context(lt),
                @engine.EvarMap::empty(),
                t1,
              ) {
              None => return None
              Some((cl1, _u1, lv1)) => return Some((cl1, lt, lv1, 1))
            }
          }
        }
      }
      None
    }
    Some(cl) => {
      // Take the first argument that matches
      let mut env = env
      let mut acc : @kernel.RelContext = @kernel.empty_rel_context
      let mut l = lp.decls.rev()
      while true {
        match l {
          Empty => return None
          More(LocalDef(_) as decl, tail=lt) => {
            env = env.push_rel(decl)
            acc = acc.push(decl)
            l = lt
          }
          More(LocalAssum(_, t1) as decl, tail=lt) => {
            match
              @pretyping.find_class_type(env, @engine.EvarMap::empty(), t1) {
              Some((cl1, _u1, lv1)) if @pretyping.cl_typ_eq(cl, cl1) => {
                let lt_ctx : @kernel.RelContext = { decls: lt, }
                return Some((cl1, acc, lv1, lt_ctx.nhyps() + 1))
              }
              _ => ()
            }
            env = env.push_rel(decl)
            acc = acc.push(decl)
            l = lt
          }
        }
      }
      None
    }
  }
}

///|
/// [get_target env lp t ind]; [None] stands for [Not_found].
fn ccoe_get_target(
  env : @kernel.Env,
  lp : @kernel.RelContext,
  t : @kernel.Constr,
  ind : Int32,
) -> @pretyping.ClTyp? raise {
  if ind > 1 {
    Some(CL_FUN)
  } else {
    match
      @pretyping.find_class_type(
        env.push_rel_context(lp),
        @engine.EvarMap::empty(),
        t,
      ) {
      None => None
      Some((CL_CONST(p), _, _)) if @pretyping.PrimitiveProjections::mem(p) =>
        match @pretyping.PrimitiveProjections::find_opt(p) {
          Some(pr) => Some(CL_PROJ(pr))
          None => abort("Option.get")
        }
      Some((x, _, _)) => Some(x)
    }
  }
}

///|
fn ccoe_strength_of_cl(cl : @pretyping.ClTyp) -> CcoeStrength {
  match cl {
    CL_CONST(_) => CcoeGlobal
    CL_SECVAR(_) => CcoeLocal
    _ => CcoeGlobal
  }
}

///|
fn ccoe_strength_of_global(gr : @kernel.GlobRef) -> CcoeStrength {
  match gr {
    VarRef(_) => CcoeLocal
    _ => CcoeGlobal
  }
}

///|
fn ccoe_get_strength(
  stre : CcoeStrength,
  ref_ : @kernel.GlobRef,
  cls : @pretyping.ClTyp,
  clt : @pretyping.ClTyp,
) -> CcoeStrength {
  let stres = ccoe_strength_of_cl(cls)
  let stret = ccoe_strength_of_cl(clt)
  let stref = ccoe_strength_of_global(ref_)
  ccoe_strength_min([stre, stres, stret, stref])
}

///|
fn ccoe_ident_key_of_class(env : @kernel.Env, cl : @pretyping.ClTyp) -> String {
  match cl {
    CL_FUN => "Funclass"
    CL_SORT => "Sortclass"
    CL_CONST(sp) => sp.get_label()
    CL_PROJ(sp) => env.projection_repr_label(sp)
    CL_IND(sp) => sp.mind.get_label()
    CL_SECVAR(id) => id
  }
}

// Identity coercion

///|
fn[T] ccoe_error_not_transparent(source : @pretyping.ClTyp) -> T raise {
  @lib.user_err(
    @pretyping.pr_class(source) + @lib.str(" must be a transparent constant."),
  )
}

///|
fn ccoe_build_id_coercion(
  loc? : @lib.Loc,
  idf_opt : String?,
  source : @pretyping.ClTyp,
  poly : @engine.PolyFlags,
) -> @kernel.GlobRef raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, vs) = match source {
    CL_CONST(sp) => sigma.fresh_global(env, ConstRef(sp))
    _ => ccoe_error_not_transparent(source)
  }
  let c = match vs {
    Const(kn, u) =>
      match env.constant_opt_value_in(kn, u) {
        Some(c) => c
        None => ccoe_error_not_transparent(source)
      }
    _ => raise @engine.DestKO
  }
  let (lams, t) = @engine.decompose_lambda_decls(sigma, c)
  let vs_app = @engine.applist(vs, @list.List(lams.instance(0)))
  let r = @pretyping.relevance_of_type(
    @engine.push_rel_context(lams, env),
    sigma,
    vs_app,
  )
  let val_f = @kernel.it_mk_lambda_or_letin(
    @engine.mk_lambda(
      @kernel.BinderAnnot::make(Name(@engine.default_dependent_ident), r),
      vs_app,
      Rel(1),
    ),
    lams,
  )
  let typ_f = lams.decls.fold(
    init=@engine.mk_prod(
      @kernel.BinderAnnot::make(Anonymous, r),
      vs_app,
      @kernel.lift(1, t),
    ),
    (d, c) => @engine.mk_prod_wo_letin(c, d),
  )
  // juste pour verification
  let (sigma, val_t) = @pretyping.type_of(env, sigma, val_f)
  if !@pretyping.is_conv_leq(env, sigma, val_t, typ_f) {
    @lib.user_err(
      @lib.strbrk(
        "Cannot be defined as coercion (maybe a bad number of arguments).",
      ),
    )
  }
  let name = match idf_opt {
    Some(idf) => idf
    None => {
      let cl = match @pretyping.find_class_type(env, sigma, t) {
        Some((cl, _, _)) => cl
        None => raise @library.NotFound
      }
      "Id_" +
      ccoe_ident_key_of_class(env, source) +
      "_" +
      ccoe_ident_key_of_class(env, cl)
    }
  }
  let univs = sigma.univ_entry(poly~)
  let val_f = @engine.to_constr(sigma, val_f)
  let typ_f = @engine.to_constr(sigma, typ_f)
  // Cast is necessary to express [val_f] is identity
  let constr_entry = DefinitionEntry(
    definition_entry(
      types=typ_f,
      univs~,
      inline=true,
      Cast(val_f, DEFAULTcast, typ_f),
    ),
  )
  let kind : @interp.LogicalKind = IsDefinition(IdentityCoercion)
  let kn = declare_constant(loc?, name~, kind~, constr_entry)
  ConstRef(kn)
}

///|
fn ccoe_check_source(s : @pretyping.ClTyp?) -> Unit raise {
  match s {
    Some(CL_FUN as s) => raise CcoeCoercionError(ForbiddenSourceClass(s))
    _ => ()
  }
}

///|
fn ccoe_cache_coercion(
  update~ : Bool = false,
  c : @pretyping.CoeInfoTyp,
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @pretyping.declare_coercion(env, sigma, update~, c)
}

///|
fn ccoe_discharge_coercion(
  c : @pretyping.CoeInfoTyp,
) -> @pretyping.CoeInfoTyp? raise {
  if c.coe_local {
    None
  } else {
    let n = @library.Global::section_instance(c.coe_value).length() catch {
      e if @lib.Loc::strip(e) is @library.NotFound => 0
      e => raise e
    }
    let nc = {
      ..c,
      coe_param: n + c.coe_param,
      coe_is_projection: c.coe_is_projection.map(p => {
        @library.Global::discharge_proj_repr(p)
      }),
    }
    Some(nc)
  }
}

///|
fn ccoe_classify_coercion(
  obj : @pretyping.CoeInfoTyp,
) -> @library.Substitutivity {
  if obj.coe_local {
    Dispose
  } else {
    Substitute
  }
}

///|
let ccoe_coe_cat : @library.Category = @library.create_category("coercions")

///|
let ccoe_in_coercion : (@pretyping.CoeInfoTyp) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("COERCION"),
    open_function: @library.simple_open(cat=ccoe_coe_cat, c => {
      ccoe_cache_coercion(c)
    }),
    cache_function: c => ccoe_cache_coercion(c),
    subst_function: (subst, c) => {
      @pretyping.subst_coercion(subst, c) catch {
        _ => abort("Coercionops.subst_coercion")
      }
    },
    classify_function: ccoe_classify_coercion,
    discharge_function: c => ccoe_discharge_coercion(c),
  },
)

///|
fn ccoe_declare_coercion(
  coef : @kernel.GlobRef,
  local_~ : Bool = false,
  reversible~ : Bool,
  isid~ : Bool,
  src~ : @pretyping.ClTyp,
  target~ : @pretyping.ClTyp,
  params~ : Int32,
) -> Unit raise {
  let isproj = match coef {
    ConstRef(c) =>
      match @pretyping.PrimitiveProjections::find_opt(c) {
        Some(p) if p.npars == params => Some(p)
        _ => None
      }
    _ => None
  }
  let c : @pretyping.CoeInfoTyp = {
    coe_value: coef,
    coe_local: local_,
    coe_reversible: reversible,
    coe_is_identity: isid,
    coe_is_projection: isproj,
    coe_source: src,
    coe_target: target,
    coe_param: params,
  }
  @library.Lib::add_leaf(ccoe_in_coercion(c))
}

///|
let ccoe_warn_uniform_inheritance : @lib.WarnMsg[@kernel.GlobRef] = @lib.CWarnings::create(
  name="uniform-inheritance",
  category=@lib.CoreCategories::coercions(),
  g => {
    let pr = @printing.pr_global(g) catch {
      _ => abort("Printer.pr_global: Not_found")
    }
    pr + @lib.strbrk(" does not respect the uniform inheritance condition.")
  },
)

///|
/// [add_new_coercion_core coef stre ~reversible source target isid]:
/// [source] is [None] only if [target] is [None].
fn ccoe_add_new_coercion_core(
  coef : @kernel.GlobRef,
  stre : CcoeStrength,
  reversible~ : Bool,
  source : @pretyping.ClTyp?,
  target : @pretyping.ClTyp?,
  isid : Bool,
) -> Unit raise {
  ccoe_check_source(source)
  let env = @library.Global::env()
  let (t, _) = @kernel.type_of_global_in_context(env, coef)
  if @pretyping.coercion_exists(coef) {
    raise CcoeCoercionError(AlreadyExists)
  }
  let (lp, tg) = @kernel.decompose_prod_decls(t)
  let llp = lp.length()
  if llp == 0 {
    raise CcoeCoercionError(NotAFunction)
  }
  let (cls, ctx, lvs, ind) = match ccoe_get_source(env, lp, source) {
    Some(r) => r
    None => raise CcoeCoercionError(NoSource(source))
  }
  ccoe_check_source(Some(cls))
  // FIXME - for when possibly called with unresolved evars in the future
  if !ccoe_uniform_cond(@engine.EvarMap::empty(), ctx, lvs) {
    ccoe_warn_uniform_inheritance.warn(coef)
  }
  let clt = match ccoe_get_target(env, lp, tg, ind) {
    Some(clt) => clt
    None => raise CcoeCoercionError(NoTarget)
  }
  ccoe_check_target(clt, target)
  ccoe_check_arity(env, cls)
  ccoe_check_arity(env, clt)
  let local_ = match ccoe_get_strength(stre, coef, cls, clt) {
    CcoeLocal => true
    CcoeGlobal => false
  }
  let params = ctx.nhyps()
  ccoe_declare_coercion(
    coef,
    local_~,
    reversible~,
    isid~,
    src=cls,
    target=clt,
    params~,
  )
}

///|
fn ccoe_try_add_new_coercion_core(
  ref_ : @kernel.GlobRef,
  local_~ : Bool,
  reversible~ : Bool,
  d : @pretyping.ClTyp?,
  e : @pretyping.ClTyp?,
  isid : Bool,
) -> Unit raise {
  ccoe_add_new_coercion_core(
    ref_,
    ccoe_loc_of_bool(local_),
    reversible~,
    d,
    e,
    isid,
  ) catch {
    err =>
      match @lib.Loc::strip(err) {
        CcoeCoercionError(k) =>
          @lib.user_err(ccoe_explain_coercion_error(ref_, k) + @lib.str("."))
        _ => raise err
      }
  }
}

///|
/// [try_add_new_coercion ref ~local ~reversible] declares [ref], assumed to
/// be of type [(x1:T1)...(xn:Tn)src->tg], as a coercion from [src] to [tg].
pub fn try_add_new_coercion(
  ref_ : @kernel.GlobRef,
  local_~ : Bool,
  reversible~ : Bool,
) -> Unit raise {
  ccoe_try_add_new_coercion_core(ref_, local_~, reversible~, None, None, false)
}

///|
/// [try_add_new_coercion_subclass ?loc cl ~local ~poly ~reversible] expects
/// that [cl] denotes a transparent constant which unfolds to some class
/// [tg]; it declares an identity coercion from [cl] to [tg], named
/// something like ["Id_cl_tg"].
pub fn try_add_new_coercion_subclass(
  loc? : @lib.Loc,
  cl : @pretyping.ClTyp,
  local_~ : Bool,
  poly~ : @engine.PolyFlags,
  reversible~ : Bool,
) -> Unit raise {
  let coe_ref = ccoe_build_id_coercion(loc?, None, cl, poly)
  ccoe_try_add_new_coercion_core(
    coe_ref,
    local_~,
    reversible~,
    Some(cl),
    None,
    true,
  )
}

///|
/// [try_add_new_coercion_with_target ref ~local ~reversible ~source
/// ~target] declares [ref] as a coercion from [source] to [target].
pub fn try_add_new_coercion_with_target(
  ref_ : @kernel.GlobRef,
  local_~ : Bool,
  reversible~ : Bool,
  source~ : @pretyping.ClTyp,
  target~ : @pretyping.ClTyp,
) -> Unit raise {
  ccoe_try_add_new_coercion_core(
    ref_,
    local_~,
    reversible~,
    Some(source),
    Some(target),
    false,
  )
}

///|
/// [try_add_new_identity_coercion id ~local ~poly ~source ~target] enriches
/// the environment with a new definition of name [id] declared as an
/// identity coercion from [source] to [target].
pub fn try_add_new_identity_coercion(
  id : @lib.CAst[String],
  local_~ : Bool,
  poly~ : @engine.PolyFlags,
  source~ : @pretyping.ClTyp,
  target~ : @pretyping.ClTyp,
) -> Unit raise {
  let ref_ = ccoe_build_id_coercion(loc?=id.loc, Some(id.v), source, poly)
  ccoe_try_add_new_coercion_core(
    ref_,
    local_~,
    reversible=true,
    Some(source),
    Some(target),
    true,
  )
}

///|
/// [try_add_new_coercion_with_source ref ~local ~reversible ~source]
/// declares [ref] as a coercion from [source] to the target inferred from
/// the type of [ref].
pub fn try_add_new_coercion_with_source(
  ref_ : @kernel.GlobRef,
  local_~ : Bool,
  reversible~ : Bool,
  source~ : @pretyping.ClTyp,
) -> Unit raise {
  ccoe_try_add_new_coercion_core(
    ref_,
    local_~,
    reversible~,
    Some(source),
    None,
    false,
  )
}

///|
/// [coercion_hook ~reversible]: the declaration hook of
/// [Definition f :> ...] / [Coercion f := ...].
pub fn coercion_hook(reversible~ : Bool) -> DeclareHook {
  DeclareHook::make(fn(s : DeclareHookS) -> Unit raise {
    let local_ = match s.scope {
      // Local Coercion in section behaves like Local Definition
      Discharge => abort("coercion_hook: Discharge")
      Global(ImportNeedQualified) => true
      Global(ImportDefaultBehavior) => false
    }
    try_add_new_coercion(s.dref, local_~, reversible~)
    let msg = @library.Nametab::pr_global_env(
        @sorted_set.SortedSet::empty(),
        s.dref,
      ) +
      @lib.str(" is now a coercion")
    @lib.Flags::if_verbose(m => @lib.Feedback::msg_info(m), msg)
  })
}

///|
/// [subclass_hook ~poly ~reversible]: the declaration hook of
/// [SubClass].
pub fn subclass_hook(
  poly~ : @engine.PolyFlags,
  reversible~ : Bool,
) -> DeclareHook {
  DeclareHook::make(fn(s : DeclareHookS) -> Unit raise {
    let stre = match s.scope {
      // Local Subclass in section behaves like Local Definition
      Discharge => abort("subclass_hook: Discharge")
      Global(ImportNeedQualified) => true
      Global(ImportDefaultBehavior) => false
    }
    let cl = class_of_global(s.dref)
    let loc = @library.Nametab::cci_src_loc(TrueGlobal(s.dref))
    try_add_new_coercion_subclass(loc?, cl, local_=stre, poly~, reversible~)
  })
}

///|
let ccoe_warn_reverse_no_change : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="reversible-no-change",
  category=@lib.CoreCategories::coercions(),
  _ => @lib.str("The reversible attribute is unchanged."),
)

///|
/// [change_reverse ref ~reversible]: [#[reversible] Coercion ref.] on an
/// existing coercion.
pub fn change_reverse(ref_ : @kernel.GlobRef, reversible~ : Bool) -> Unit raise {
  if !@pretyping.coercion_exists(ref_) {
    @lib.user_err(@printing.pr_global(ref_) + @lib.str(" is not a coercion."))
  }
  let coe_info = match @pretyping.coercion_info(ref_) {
    Some(i) => i
    None => raise @library.NotFound
  }
  if reversible == coe_info.coe_reversible {
    ccoe_warn_reverse_no_change.warn(())
  } else {
    ccoe_cache_coercion(update=true, { ..coe_info, coe_reversible: reversible, })
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(ccoe_coe_cat)
  @clib.keep_alive(ccoe_in_coercion)
  @clib.keep_alive(ccoe_warn_uniform_inheritance)
  @clib.keep_alive(ccoe_warn_reverse_no_change)
}
