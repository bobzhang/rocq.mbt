// Port of pretyping/globEnv.ml: the pretyping environment.
//
// This provides a level of abstraction for the kind of environment used for
// type inference (so-called pretyping); in particular:
// - it supports that term variables can be interpreted as Ltac variables
//   pointing to the effective expected name;
// - it incrementally and lazily computes the renaming of rel variables used
//   to build purely-named evar contexts.
//
// Deviations:
// * [GlobEnv.t] is the struct [GlobEnv]; the module functions are methods
//   with the environment as first argument (OCaml passes it last for
//   [push_rel], [push_rel_context], [push_rec_types], [hide_variable]):
//   [GlobEnv::make], [env], [renamed_env], [lfun], [vars_of_env],
//   [push_rel], [push_rel_context], [push_rec_types], [new_evar],
//   [new_type_evar], [lookup_renamed], [hide_variable],
//   [interp_ltac_variable], [interp_ltac_id], [interp_glob_genarg].
// * [extra : ext_named_context Lazy.t] is a private memoising cell.
// * [interp_ltac_variable] raises [Not_found] in OCaml when the identifier
//   is not an Ltac variable; it returns [None] here. As in OCaml (where the
//   caller's handler catches it), a [Not_found] ([@library.NotFound])
//   escaping the typing function of an untyped-term Ltac variable also
//   gives [None] (see the "spiwack" comment upstream).
// * [obj_interp_fun] is [ObjInterpFun[A]]; [register_constr_interp0]
//   stores an erased closure working on [GenConstrGlb] (see genconstr.mbt).
//   [interp_glob_genarg] on an unregistered tag is an [abort] (OCaml:
//   [assert false] in [GenConstr.Register.get]).

///|
/// Memoised [ext_named_context Lazy.t].
struct GlobEnvLazyExt {
  mut value : @engine.ExtNamedContext?
  thunk : () -> @engine.ExtNamedContext raise @library.NotFound
}

///|
fn GlobEnvLazyExt::make(
  thunk : () -> @engine.ExtNamedContext raise @library.NotFound,
) -> GlobEnvLazyExt {
  { value: None, thunk }
}

///|
/// Forcing re-raises the error of a failed computation (as OCaml [Lazy]).
fn GlobEnvLazyExt::force(
  self : GlobEnvLazyExt,
) -> @engine.ExtNamedContext raise @library.NotFound {
  match self.value {
    Some(v) => v
    None => {
      let v = (self.thunk)()
      self.value = Some(v)
      v
    }
  }
}

///|
/// [GlobEnv.t]: an environment extended with naming and Ltac interpretation
/// data.
pub struct GlobEnv {
  /// For locating indices.
  priv static_env : @kernel.Env
  /// For name management.
  priv renamed_env : @kernel.Env
  /// Delay the computation of the evar extended environment.
  priv extra : GlobEnvLazyExt
  priv lvar : LtacVarMap
}

///|
/// [make env sigma lvar]: build a pretyping environment from an Ltac
/// environment.
pub fn GlobEnv::make(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lvar : LtacVarMap,
) -> GlobEnv {
  {
    static_env: env,
    renamed_env: env,
    extra: GlobEnvLazyExt::make(() => @engine.ext_named_context_of_env(
      env, sigma,
    )),
    lvar,
  }
}

///|
/// [env]: the underlying environment.
pub fn GlobEnv::env(self : GlobEnv) -> @kernel.Env {
  self.static_env
}

///|
/// [renamed_env]
pub fn GlobEnv::renamed_env(self : GlobEnv) -> @kernel.Env {
  self.renamed_env
}

///|
/// [lfun]
pub fn GlobEnv::lfun(self : GlobEnv) -> UnboundLtacVarMap {
  self.lvar.ltac_genargs
}

///|
/// The Ltac variable map (OCaml accesses the field [lvar] directly inside
/// the module).
pub fn GlobEnv::lvar(self : GlobEnv) -> LtacVarMap {
  self.lvar
}

///|
/// [vars_of_env]
pub fn GlobEnv::vars_of_env(self : GlobEnv) -> @sorted_set.SortedSet[String] {
  let mut s = @engine.vars_of_env(self.static_env)
  for kv in self.lvar.ltac_genargs {
    s = s.insert(kv.0)
  }
  s
}

///|
/// [ltac_interp_id lvar id]
fn globenv_ltac_interp_id(lvar : LtacVarMap, id : String) -> String raise {
  match lvar.ltac_idents.get(id) {
    Some(id2) => id2
    None =>
      if lvar.ltac_genargs.contains(id) {
        @lib.user_err(
          @lib.str("Ltac variable") +
          @lib.spc() +
          @lib.str(id) +
          @lib.spc() +
          @lib.str("is not bound to an identifier.") +
          @lib.spc() +
          @lib.str("It cannot be used in a binder."),
        )
      } else {
        id
      }
  }
}

///|
/// [ltac_interp_name lvar] (= [Nameops.Name.map (ltac_interp_id lvar)])
fn globenv_ltac_interp_name(
  lvar : LtacVarMap,
  na : @kernel.Name,
) -> @kernel.Name raise {
  match na {
    Anonymous => Anonymous
    Name(id) => Name(globenv_ltac_interp_id(lvar, id))
  }
}

///|
/// [Context.Rel.Declaration.map_name]
fn globenv_map_decl_name(
  d : @kernel.RelDecl,
  f : (@kernel.Name) -> @kernel.Name raise,
) -> @kernel.RelDecl raise {
  match d {
    LocalAssum(na, t) => {
      let n = f(na.name)
      if physical_equal(n, na.name) {
        d
      } else {
        LocalAssum({ ..na, name: n }, t)
      }
    }
    LocalDef(na, b, t) => {
      let n = f(na.name)
      if physical_equal(n, na.name) {
        d
      } else {
        LocalDef({ ..na, name: n }, b, t)
      }
    }
  }
}

///|
/// [push_rel sigma d env]: returns the declaration with interpreted names.
pub fn GlobEnv::push_rel(
  self : GlobEnv,
  sigma : @engine.EvarMap,
  d : @kernel.RelDecl,
) -> (@kernel.RelDecl, GlobEnv) raise {
  let lvar = self.lvar
  let d2 = globenv_map_decl_name(d, na => globenv_ltac_interp_name(lvar, na))
  let renamed = self.renamed_env
  let extra = self.extra
  let env : GlobEnv = {
    static_env: self.static_env.push_rel(d),
    renamed_env: self.renamed_env.push_rel(d2),
    extra: GlobEnvLazyExt::make(() => @engine.push_rel_decl_to_named_context(
      renamed,
      sigma,
      d2,
      extra.force(),
    )),
    lvar,
  }
  (d2, env)
}

///|
/// [push_rel_context ?force_names sigma ctx env]
pub fn GlobEnv::push_rel_context(
  self : GlobEnv,
  force_names? : Bool = false,
  sigma : @engine.EvarMap,
  ctx : @kernel.RelContext,
) -> (@kernel.RelContext, GlobEnv) raise {
  let lvar = self.lvar
  let mut changed = false
  let decls = []
  for d in ctx.decls {
    let d2 = globenv_map_decl_name(d, na => globenv_ltac_interp_name(lvar, na))
    if !physical_equal(d, d2) {
      changed = true
    }
    decls.push(d2)
  }
  let ctx2 : @kernel.RelContext = if changed {
    { decls: @list.List(decls) }
  } else {
    ctx
  }
  let ctx2 = if force_names {
    @engine.name_context(self.renamed_env, sigma, ctx2)
  } else {
    ctx2
  }
  let renamed = self.renamed_env
  let extra = self.extra
  let env : GlobEnv = {
    static_env: self.static_env.push_rel_context(ctx),
    renamed_env: self.renamed_env.push_rel_context(ctx2),
    extra: GlobEnvLazyExt::make(() => {
      // [List.fold_right (fun d acc -> push_rel_decl_to_named_context ...)
      //   ctx' (Lazy.force env.extra)]
      let arr = ctx2.decls.to_array()
      let mut acc = extra.force()
      for i = arr.length() - 1; i >= 0; i = i - 1 {
        acc = @engine.push_rel_decl_to_named_context(renamed, sigma, arr[i], acc)
      }
      acc
    }),
    lvar,
  }
  (ctx2, env)
}

///|
/// [push_rec_types sigma (lna, typarray) env]
pub fn GlobEnv::push_rec_types(
  self : GlobEnv,
  sigma : @engine.EvarMap,
  lna_typarray : (Array[@kernel.BinderAnnot], Array[@kernel.Constr]),
) -> (Array[@kernel.BinderAnnot], GlobEnv) raise {
  let (lna, typarray) = lna_typarray
  if lna.length() != typarray.length() {
    raise @clib.InvalidArgument("Array.map2")
  }
  let mut env = self
  let res = []
  for i in 0..<lna.length() {
    let assum : @kernel.RelDecl = LocalAssum(
      lna[i],
      @kernel.lift(i, typarray[i]),
    )
    let (d, e) = env.push_rel(sigma, assum)
    env = e
    res.push(d.annot())
  }
  (res, env)
}

///|
/// [new_evar env sigma ?src ?rrpat ?naming ?relevance typ]: declare an evar
/// using renaming information.
pub fn GlobEnv::new_evar(
  self : GlobEnv,
  sigma : @engine.EvarMap,
  src? : (@lib.Loc?, @engine.EvarKind),
  rrpat? : Bool,
  naming? : @engine.IntroPatternNamingExpr = IntroAnonymous,
  relevance? : @kernel.Relevance,
  typ : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let ext = self.extra.force()
  let instance = @engine.default_ext_instance(ext)
  let typ2 = @engine.csubst_subst(sigma, @engine.ext_csubst(ext), typ)
  let name = @engine.next_evar_name(naming)
  let relevance = match relevance {
    Some(r) => r
    None => relevance_of_type(self.static_env, sigma, typ)
  }
  let typeclass_candidate = is_maybe_class_type(self.static_env, sigma, typ2)
  let (sigma, evk) = @engine.new_pure_evar(
    typeclass_candidate~,
    @engine.ext_named_context_val(ext),
    sigma,
    typ2,
    src?,
    rrpat?,
    relevance~,
    name?,
  )
  (sigma, @engine.mk_evar((evk, instance)))
}

///|
/// [new_type_evar env sigma ~src]
pub fn GlobEnv::new_type_evar(
  self : GlobEnv,
  sigma : @engine.EvarMap,
  src~ : (@lib.Loc?, @engine.EvarKind),
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, s) = sigma.new_sort_variable(@engine.univ_flexible_alg)
  self.new_evar(sigma, src~, @engine.mk_sort(s), relevance=Relevant)
}

///|
/// [hide_variable env id]: hide the binding of [id] in the Ltac part of
/// [env].
pub fn GlobEnv::hide_variable(self : GlobEnv, id : String) -> GlobEnv {
  let lvar = self.lvar
  if lvar.ltac_genargs.contains(id) {
    // We are typically in a situation [match id return P with ... end]
    // with [id] bound to a non-variable term [c]. We interpret as
    // [match c as id return P with ... end], and hide [id] while
    // interpreting [P], since it has become a binder and cannot be anymore
    // be substituted by a variable coming from the Ltac substitution.
    let lvar : LtacVarMap = {
      ..lvar,
      ltac_uconstrs: lvar.ltac_uconstrs.remove(id),
      ltac_constrs: lvar.ltac_constrs.remove(id),
      ltac_genargs: lvar.ltac_genargs.remove(id),
    }
    { ..self, lvar, }
  } else {
    self
  }
}

///|
/// [invert_ltac_bound_name env id0 id]
fn globenv_invert_ltac_bound_name(
  env : GlobEnv,
  id0 : String,
  id : String,
) -> @kernel.Constr raise {
  let (n, _, _) = @engine.lookup_rel_id(id, env.static_env.rel_context()) catch {
    @library.NotFound =>
      @lib.user_err(
        @lib.str("Ltac variable ") +
        @lib.str(id0) +
        @lib.str(" depends on pattern variable name ") +
        @lib.str(id) +
        @lib.str(" which is not bound in current context."),
      )
  }
  @engine.mk_rel(n)
}

///|
/// [interp_ltac_variable ?loc typing_fun env sigma id]: in case a variable
/// is not bound by a term binder, look if it has an interpretation as a
/// term in the Ltac variable map; [None] stands for OCaml's [Not_found].
pub fn GlobEnv::interp_ltac_variable(
  loc? : @lib.Loc,
  typing_fun : (GlobEnv, GlobConstr) -> (@engine.EvarMap, @kernel.Judgment) raise,
  self : GlobEnv,
  sigma : @engine.EvarMap,
  id : String,
) -> (@engine.EvarMap, @kernel.Judgment)? raise {
  // Check if [id] is an ltac variable
  match self.lvar.ltac_constrs.get(id) {
    Some((ids, c)) => {
      let subst = ids.map(x => globenv_invert_ltac_bound_name(self, id, x))
      let c = @kernel.substl(subst.to_array(), c)
      return Some(
        (
          sigma,
          {
            uj_val: c,
            uj_type: reinterpret_get_type_of(
              src=id,
              self.renamed_env,
              sigma,
              c,
            ),
          },
        ),
      )
    }
    None => ()
  }
  match self.lvar.ltac_uconstrs.get(id) {
    Some({ closure, term }) => {
      let lvar : LtacVarMap = {
        ltac_constrs: closure.typed,
        ltac_uconstrs: closure.untyped,
        ltac_idents: closure.idents,
        ltac_genargs: closure.genargs,
      }
      // spiwack: I'm catching [Not_found] potentially too eagerly here, as
      // the call to the main pretyping function is caught inside the try
      // but I want to avoid refactoring this function too much for now.
      return Some(
        typing_fun({ ..self, lvar, static_env: self.renamed_env }, term) catch {
          // a [Not_found] escaping the pretyper may have been located
          e if @lib.Loc::strip(e) is @library.NotFound => return None
          e => raise e
        },
      )
    }
    None => ()
  }
  // Check if [id] is a ltac variable not bound to a term and build a nice
  // error message
  match self.lvar.ltac_idents.get(id) {
    Some(bnd) =>
      @lib.user_err(
        loc?,
        @lib.str("Variable ") +
        @lib.str(id) +
        @lib.str(" should be bound to a term but is bound to the identifier ") +
        @lib.quote(@lib.str(bnd)) +
        @lib.str("."),
      )
    None => ()
  }
  match self.lvar.ltac_genargs.get(id) {
    Some(v) =>
      @lib.user_err(
        loc?,
        @lib.str("Variable ") +
        @lib.str(id) +
        @lib.str(" should be bound to a term but is bound to a ") +
        @lib.str(v.typ_repr()) +
        @lib.str("."),
      )
    None => ()
  }
  None
}

///|
/// [interp_ltac_id env id]: interpret an identifier as an Ltac variable
/// bound to an identifier, or as the identifier itself.
pub fn GlobEnv::interp_ltac_id(self : GlobEnv, id : String) -> String raise {
  globenv_ltac_interp_id(self.lvar, id)
}

///|
/// [lookup_renamed globenv id]: the term (Var or Rel) valid in
/// [renamed_env] that an evar of this environment would use for [id].
pub fn GlobEnv::lookup_renamed(self : GlobEnv, id : String) -> @kernel.Constr raise {
  let env = self.renamed_env
  // optimization: if id is in the original named context it will be the
  // same in the extended context
  match @engine.lookup_named(id, env) {
    Some(_) => @engine.mk_var(id)
    None => @engine.ext_rev_subst(self.extra.force(), id)
  }
}

///|
/// ['a obj_interp_fun = ?loc:Loc.t -> poly:PolyFlags.t -> t -> evar_map ->
/// Evardefine.type_constraint -> 'a -> unsafe_judgment * evar_map]
pub type ObjInterpFun[A] = (
  @lib.Loc?,
  @engine.PolyFlags,
  GlobEnv,
  @engine.EvarMap,
  TypeConstraint,
  A,
) -> (@kernel.Judgment, @engine.EvarMap) raise

///|
/// [ConstrInterp = GenConstr.Register(ConstrInterpObj)] (erased objects).
let globenv_constr_interp : GenConstrRegister[ObjInterpFun[GenConstrGlb]] = GenConstrRegister::new()

///|
/// [register_constr_interp0 tag f]
pub fn[R, G] register_constr_interp0(
  tag : GenConstrTag[R, G],
  f : ObjInterpFun[G],
) -> Unit {
  globenv_constr_interp.register(tag.any, (loc, poly, env, sigma, ty, o) => {
    let v = match o.prj(tag) {
      Some(v) => v
      None => abort("Anomaly: GlobEnv.interp_glob_genarg: ill-typed term")
    }
    f(loc, poly, env, sigma, ty, v)
  })
}

///|
/// [interp_glob_genarg ?loc ~poly env sigma ty arg]: interpret a generic
/// argument (typically "ltac:(...)"), taking the renaming into account.
pub fn GlobEnv::interp_glob_genarg(
  loc? : @lib.Loc,
  poly~ : @engine.PolyFlags,
  self : GlobEnv,
  sigma : @engine.EvarMap,
  ty : TypeConstraint,
  arg : GenConstrGlb,
) -> (@kernel.Judgment, @engine.EvarMap) raise {
  let interp = globenv_constr_interp.get(arg.tag())
  interp(loc, poly, self, sigma, ty, arg)
}
