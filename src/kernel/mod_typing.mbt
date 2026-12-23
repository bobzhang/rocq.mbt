// Port of kernel/mod_typing.ml: type-checking of module declarations
// (module entries, module type entries, functor applications, [with]
// constraints and [Include]).
//
// Simplifications with respect to the OCaml code:
// * VM code is compiled on demand (PORTING.md, Virtual machine): the
//   ['b vm_state] argument and result (bytecode of
//   [with Definition] bodies, [const_body_code]) are dropped.
// * The universe state is generic as in OCaml ([SubtypingState[S]]);
//   universe/quality failures carry their [GraphInconsistency].
// * [Not_found] from looking up a structure label is reported as
//   [NoSuchLabel] exactly where OCaml catches it (in [check_with_def] and
//   [check_with_mod]). Elsewhere a missing module path escapes as
//   [@clib.NotFound], as OCaml's [Not_found] does.
// * [Modops.subst_signature]/[subst_structure] are [modops_subst_*].

///|
/// Mod_typing.mp_from_mexpr
fn mp_from_mexpr(e : ModuleAlgExpr) -> ModPath {
  match e {
    MEident(mp) => mp
    MEapply(expr, _) => mp_from_mexpr(expr)
    MEwith(expr, _) => mp_from_mexpr(expr)
  }
}

///|
fn is_modular(b : StructureFieldBody) -> Bool {
  match b {
    SFBmodule(_) | SFBmodtype(_) => true
    SFBconst(_) | SFBmind(_) | SFBrules(_) => false
  }
}

///|
/// Mod_typing.split_struc: split a structure at the label [k] of a modular
/// ([m = true]) or non-modular field. [None] plays the role of [Not_found].
fn split_struc(
  k : String,
  m : Bool,
  struc : StructureBody,
) -> (StructureBody, StructureFieldBody, StructureBody)? {
  for i, field in struc {
    let (k2, b) = field
    if k == k2 && is_modular(b) == m {
      return Some((struc[0:i].to_owned(), b, struc[i + 1:].to_owned()))
    }
  }
  None
}

///|
/// The fields [after] a [with Definition], with fresh [ConstantBody] records
/// (deviation). The VM caches the code and the value of a constant per
/// declaration record ([Vmlibrary.constant_body_code] and
/// [Vmsymtable.slot_for_getglobal]), compiled on demand in the environment of
/// the caller, where the code may depend on the other constants (argument
/// erasure, inlining, their values). Upstream compiles the code at
/// declaration time and gives every constant added to an environment a fresh
/// cache key ([Environ.add_constant_key]). The fields after the redefined
/// one may refer to it: sharing their records with the original signature
/// would let code cached in the environment of one [with Definition] be
/// reused in another, where the redefined constant has a different body.
fn mod_typing_fresh_struc(struc : StructureBody) -> StructureBody {
  struc.map(field => {
    match field {
      (l, SFBconst(cb)) => (l, SFBconst({ ..cb, const_body: cb.const_body, }))
      (l, SFBmodule(mb)) =>
        match mb.mod_type {
          NoFunctor(s) =>
            (
              l,
              SFBmodule({
                ..mb,
                mod_type: NoFunctor(mod_typing_fresh_struc(s)),
              }),
            )
          _ => field
        }
      _ => field
    }
  })
}

///|
/// [before @ (lab, field) :: after]
fn mod_typing_rebuild_struc(
  before : StructureBody,
  lab : String,
  field : StructureFieldBody,
  after : StructureBody,
) -> StructureBody {
  let res = before.copy()
  res.push((lab, field))
  res.append(after)
  res
}

///|
fn mod_typing_lookup_module(
  env : Env,
  mp : ModPath,
) -> ModuleBody raise @clib.NotFound {
  match env.lookup_module(mp) {
    Some(mb) => mb
    None => raise @clib.NotFound
  }
}

///|
fn mod_typing_lookup_modtype(
  env : Env,
  mp : ModPath,
) -> ModuleTypeBody raise @clib.NotFound {
  match env.lookup_modtype(mp) {
    Some(mtb) => mtb
    None => raise @clib.NotFound
  }
}

///|
fn discr_resolver(mp : ModPath, mtb : ModuleBody) -> DeltaResolver {
  match mod_type(mtb) {
    NoFunctor(_) => mod_delta(mtb)
    MoreFunctor(_) => empty_delta_resolver(mp)
  }
}

///|
fn[S] infer_gen_conv(
  state : SubtypingState[S],
  env : Env,
  c1 : Constr,
  c2 : Constr,
) -> Result[S, GraphInconsistency?] raise {
  generic_conv(
    CONV,
    l2r=false,
    transparent_state_full,
    env,
    state.0,
    state.1,
    c1,
    c2,
  )
}

///|
fn[S] infer_gen_conv_leq(
  state : SubtypingState[S],
  env : Env,
  c1 : Constr,
  c2 : Constr,
) -> Result[S, GraphInconsistency?] raise {
  generic_conv(
    CUMUL,
    l2r=false,
    transparent_state_full,
    env,
    state.0,
    state.1,
    c1,
    c2,
  )
}

///|
/// Mod_typing.with_body (without bytecode)
priv struct WithBody {
  w_def : Constr
  w_univs : Universes
}

///|
/// Mod_typing.error_univ_mismatch
fn[A] error_univ_mismatch(
  lab : String,
  env : Env,
  t1 : Constr,
  t2 : Constr,
  e : GraphInconsistency,
) -> A raise ModuleTypingError {
  match e {
    Univ(err) =>
      raise ModuleTypingError(
        IncorrectWithConstraint(
          lab,
          WithSignatureMismatch(IncompatibleUniverses(err~, env~, t1~, t2~)),
        ),
      )
    Qual(err) =>
      raise ModuleTypingError(
        IncorrectWithConstraint(
          lab,
          WithSignatureMismatch(IncompatibleQualities(err~, env~, t1~, t2~)),
        ),
      )
  }
}

///|
/// Mod_typing.check_with_def: [with Definition idl := wth] in the structure
/// [struc] living at [mp] with resolver [reso].
fn[S] check_with_def(
  state : SubtypingState[S],
  env : Env,
  struc : StructureBody,
  idl : ArrayView[String],
  wth : WithBody,
  mp : ModPath,
  reso : DeltaResolver,
) -> (StructureBody, S) raise {
  let (cst, ustate) = state
  guard idl is [lab, .. idl] else { abort("check_with_def: empty path") }
  let error = (why : WithConstraintError) => {
    ModuleTypingError(IncorrectWithConstraint(lab, why))
  }
  let modular = !idl.is_empty()
  guard split_struc(lab, modular, struc) is Some((before, spec, after)) else {
    error_no_such_label(lab, mp)
  }
  let env1 = add_structure(mp, before, reso, env)
  if idl.is_empty() {
    // Toplevel definition
    let cb = match spec {
      SFBconst(cb) => cb
      _ => error_not_a_constant(lab)
    }
    // In the spirit of subtyping.check_constant, we accept any
    // implementations of parameters and opaque terms, as long as they have
    // the right type
    let ((univs, typ), ctx1) = match (cb.const_universes, wth.w_univs) {
      (Monomorphic, Monomorphic) => {
        let j = infer(env1, wth.w_def)
        match cb.const_body {
          Undef(_) | OpaqueDef(_) => {
            let typ = cb.const_type
            match infer_gen_conv_leq(state, env1, j.uj_type, typ) {
              Ok(cst) => ((cb.const_universes, cb.const_type), cst)
              Err(None) =>
                raise error(
                  WithSignatureMismatch(
                    NotConvertibleTypeField(env1, j.uj_type, typ),
                  ),
                )
              Err(Some(e)) => error_univ_mismatch(lab, env1, j.uj_type, typ, e)
            }
          }
          Def(c2) =>
            match infer_gen_conv(state, env1, wth.w_def, c2) {
              Ok(cst) => ((cb.const_universes, cb.const_type), cst)
              Err(None) =>
                raise error(
                  WithSignatureMismatch(
                    NotConvertibleBodyField(Some((env1, wth.w_def, c2))),
                  ),
                )
              Err(Some(e)) => error_univ_mismatch(lab, env1, wth.w_def, c2, e)
            }
          Primitive(_) => raise error(WithCannotConstrainPrimitive)
          Symbol(_) => raise error(WithCannotConstrainSymbol)
        }
      }
      (Polymorphic(uctx), Polymorphic(ctx)) => {
        if !check_polymorphic_universes(env, uctx, ctx) {
          raise error(
            WithSignatureMismatch(
              IncompatibleUnivConstraints(env~, got=ctx, expect=uctx),
            ),
          )
        }
        // Terms are compared in a context with De Bruijn universe indices
        env.check_ucontext(uctx.repr())
        let j = {
          // Use 1. the external environment with 2. the with Definition
          // constraints
          let jenv = env.push_context(ctx.repr(), strict=false)
          infer(jenv, wth.w_def)
        }
        let env1 = env1.push_context(uctx.repr(), strict=false)
        match cb.const_body {
          Undef(_) | OpaqueDef(_) => {
            let typ = cb.const_type
            if !conv_leq(env1, j.uj_type, typ) {
              raise error(
                WithSignatureMismatch(
                  NotConvertibleTypeField(env1, typ, j.uj_type),
                ),
              )
            }
          }
          Def(c2) =>
            if !conv(env1, wth.w_def, c2) {
              raise error(
                WithSignatureMismatch(
                  NotConvertibleBodyField(Some((env1, wth.w_def, c2))),
                ),
              )
            }
          Primitive(_) => raise error(WithCannotConstrainPrimitive)
          Symbol(_) => raise error(WithCannotConstrainSymbol)
        }
        ((cb.const_universes, cb.const_type), cst)
      }
      (Monomorphic, Polymorphic(_)) =>
        raise error(WithSignatureMismatch(PolymorphicStatusExpected(true)))
      (Polymorphic(_), Monomorphic) =>
        raise error(WithSignatureMismatch(PolymorphicStatusExpected(false)))
    }
    // Here we have two choices for the type of the constant: either pick
    // the type T from module constant or the type U from the with
    // Definition constant, including their universe constraints. In
    // general, we only have U ≤ T, so the corresponding module types will
    // only satisfy MU ≤ MT. Some code out there depends on picking MT, so
    // we enshrine this decision here.
    let cb1 = {
      ..cb,
      const_body: Def(wth.w_def),
      const_type: typ,
      const_universes: univs,
    }
    (
      mod_typing_rebuild_struc(
        before,
        lab,
        SFBconst(cb1),
        mod_typing_fresh_struc(after),
      ),
      ctx1,
    )
  } else {
    // Definition inside a sub-module
    let mb = match spec {
      SFBmodule(mb) => mb
      _ => error_not_a_module_label(lab)
    }
    match mod_expr(mb) {
      Abstract => {
        let struc = destr_nofunctor(MPdot(mp, lab), mod_type(mb))
        let (struc1, cst) = check_with_def(
          (cst, ustate),
          env1,
          struc,
          idl,
          wth,
          MPdot(mp, lab),
          mod_delta(mb),
        )
        let mb1 = replace_module_body(struc1, mod_delta(mb), mb)
        (
          mod_typing_rebuild_struc(
            before,
            lab,
            SFBmodule(mb1),
            mod_typing_fresh_struc(after),
          ),
          cst,
        )
      }
      _ => error_abstract_module_expected(lab)
    }
  }
}

///|
/// Mod_typing.check_with_mod: [mp] is the ambient modpath of [struc],
/// [new_mp] is the path of the module to replace [idl] with.
fn[S] check_with_mod(
  state : SubtypingState[S],
  env : Env,
  struc : StructureBody,
  idl : ArrayView[String],
  new_mp : ModPath,
  mp : ModPath,
  reso : DeltaResolver,
) -> (StructureBody, DeltaResolver, S) raise {
  let (cst, ustate) = state
  guard idl is [lab, .. idl] else { abort("check_with_mod: empty path") }
  guard split_struc(lab, true, struc) is Some((before, spec, after)) else {
    error_no_such_label(lab, mp)
  }
  let env1 = add_structure(mp, before, reso, env)
  let old = match spec {
    SFBmodule(mb) => mb
    _ => error_not_a_module_label(lab)
  }
  if idl.is_empty() {
    // Toplevel module definition
    let new_mb = match env.lookup_module(new_mp) {
      Some(mb) => mb
      None => error_no_such_label(lab, mp)
    }
    let cst = match mod_expr(old) {
      Abstract => {
        let mtb_old = module_type_of_module(old)
        check_subtypes((cst, ustate), env1, new_mp, MPdot(mp, lab), mtb_old)
      }
      _ => error_abstract_module_expected(lab)
    }
    let mp1 = MPdot(mp, lab)
    let new_mb = strengthen_and_subst_module_body(new_mp, new_mb, mp1, false)
    // TODO (upstream): check this is fine when new_mb is a functor
    let new_mb1 = strengthen_module_body(
      src=new_mp,
      mod_type(new_mb),
      mod_delta(new_mb),
      new_mb,
    )
    let subreso = mod_delta(new_mb)
    // we propagate the new equality in the rest of the signature with the
    // identity substitution accompanied by the new resolver
    let id_subst = map_mp(mp1, mp1, of_body_delta_resolver(subreso))
    let new_after = modops_subst_structure(id_subst, mp, after)
    (
      mod_typing_rebuild_struc(before, lab, SFBmodule(new_mb1), new_after),
      of_body_delta_resolver(subreso),
      cst,
    )
  } else {
    // Module definition of a sub-module
    let mp1 = MPdot(mp, lab)
    match mod_expr(old) {
      Abstract => {
        let struc = destr_nofunctor(mp1, mod_type(old))
        let (struc1, subreso, cst) = check_with_mod(
          (cst, ustate),
          env1,
          struc,
          idl,
          new_mp,
          mp1,
          of_body_delta_resolver(mod_delta(old)),
        )
        let reso1 = add_delta_resolver(
          of_body_delta_resolver(mod_delta(old)),
          upcast_delta_resolver(mp1, subreso),
        )
        // [old] is a submodule, so [reso1] carries no inlining declaration.
        let new_mb = replace_module_body(
          struc1,
          forget_inline_delta_resolver(reso1),
          old,
        )
        let id_subst = map_mp(mp1, mp1, forget_inline_delta_resolver(reso1))
        let new_after = modops_subst_structure(id_subst, mp, after)
        (
          mod_typing_rebuild_struc(before, lab, SFBmodule(new_mb), new_after),
          subreso,
          cst,
        )
      }
      _ => error_abstract_module_expected(lab)
    }
  }
}

///|
/// Mod_typing.check_with: apply the [with] constraint [wd] to the
/// signature [sign] living at [mp].
pub fn[S] check_with(
  ustate : UniverseCompare[S, GraphInconsistency],
  env : Env,
  mp : ModPath,
  acc : (ModuleSignature, DeltaResolver, S),
  wd : WithDeclaration,
) -> (ModuleSignature, DeltaResolver, S) raise {
  let (sign, reso, cst) = acc
  match wd {
    WithDef(idl, (c, ctx)) => {
      let struc = destr_nofunctor(mp, sign)
      let univs = match ctx {
        None => Monomorphic
        Some(uctx) => Polymorphic(uctx)
      }
      let body = { w_def: c, w_univs: univs, }
      let (struc1, cst) = check_with_def(
        (cst, ustate),
        env,
        struc,
        idl[:],
        body,
        mp,
        reso,
      )
      (NoFunctor(struc1), reso, cst)
    }
    WithMod(idl, new_mp) => {
      let struc = destr_nofunctor(mp, sign)
      let (struc1, subreso, cst) = check_with_mod(
        (cst, ustate),
        env,
        struc,
        idl[:],
        new_mp,
        mp,
        reso,
      )
      let reso1 = add_delta_resolver(reso, upcast_delta_resolver(mp, subreso))
      (NoFunctor(struc1), reso1, cst)
    }
  }
}

///|
fn[S] check_with_alg(
  ustate : UniverseCompare[S, GraphInconsistency],
  env : Env,
  mp : ModPath,
  acc : (ModuleSignature, ModuleAlgExpr, DeltaResolver, S),
  wd : WithDeclaration,
) -> (ModuleSignature, ModuleAlgExpr, DeltaResolver, S) raise {
  let (sign, alg, reso, cst) = acc
  let (struc, reso, cst) = check_with(ustate, env, mp, (sign, reso, cst), wd)
  (struc, MEwith(alg, wd), reso, cst)
}

///|
/// Mod_typing.translate_apply: apply the functor signature [sign] (living
/// at [mp]) to the module paths [args], checking each argument against the
/// corresponding parameter.
pub fn[S] translate_apply(
  ustate : UniverseCompare[S, GraphInconsistency],
  env : Env,
  inl : Int32?,
  mp : ModPath,
  subst : Substitution,
  acc : (ModuleSignature, DeltaResolver, S),
  args : ArrayView[ModPath],
) -> (ModuleSignature, DeltaResolver, S) raise {
  let (sign, reso, cst) = acc
  match args {
    [] => {
      let sign = modops_subst_signature(subst, mp, sign)
      let reso = subst_codom_delta_resolver(subst, reso)
      (sign, reso, cst)
    }
    [mp1, .. args] => {
      let (farg_id, farg_b, sign) = destr_functor(sign)
      let farg_b = if is_empty_subst(subst) {
        farg_b
      } else {
        subst_modtype(subst_codom, subst, mp_bound(farg_id), farg_b)
      }
      let cst = check_subtypes(
        (cst, ustate),
        env,
        mp1,
        mp_bound(farg_id),
        farg_b,
      )
      let mp_delta = discr_resolver(mp1, mod_typing_lookup_module(env, mp1))
      let mp_delta = inline_delta_resolver(env, inl, mp1, farg_b, mp_delta)
      let nsubst = map_mbid(farg_id, mp1, mp_delta)
      let subst = join(subst, nsubst)
      translate_apply(ustate, env, inl, mp, subst, (sign, reso, cst), args)
    }
  }
}

///|
/// Mod_typing.decompose_apply: the head and the arguments (in application
/// order) of an application.
fn decompose_apply(me : ModuleAlgExpr) -> (ModuleAlgExpr, Array[ModPath]) {
  let args = []
  let mut f = me
  while f is MEapply(g, arg) {
    args.push(arg)
    f = g
  }
  args.rev_in_place()
  (f, args)
}

///|
/// Mod_typing.translate_mse: translation of a module struct entry. We
/// translate to a module when a module path [mpo] is given, otherwise to a
/// module type. The first output is the expanded signature, the second the
/// algebraic expression (kept for extraction).
fn[S] translate_mse(
  state : SubtypingState[S],
  env : Env,
  mpo : ModPath?,
  inl : Int32?,
  me : ModuleStructEntry,
) -> (ModuleSignature, ModuleAlgExpr, DeltaResolver, S) raise {
  let (cst, ustate) = state
  match me {
    MEident(mp1) => {
      let (sign, reso) = match mpo {
        Some(mp) => {
          let mb = strengthen_and_subst_module_body(
            mp1,
            mod_typing_lookup_module(env, mp1),
            mp,
            false,
          )
          (mod_type(mb), of_body_delta_resolver(mod_delta(mb)))
        }
        None => {
          // Keep the inlining declarations of [mp1]: they are part of the
          // module type being elaborated.
          let mt = mod_typing_lookup_modtype(env, mp1)
          (mod_type(mt), mod_delta(mt))
        }
      }
      (sign, me, reso, cst)
    }
    MEapply(_) => {
      let (fe, args) = decompose_apply(me)
      let (sign, alg, reso, cst) = translate_mse(
        (cst, ustate),
        env,
        mpo,
        inl,
        fe,
      )
      let mp = match mpo {
        Some(mp) => mp
        None => mp_from_mexpr(fe)
      }
      let (sign, reso, cst) = translate_apply(
        ustate,
        env,
        inl,
        mp,
        empty_subst,
        (sign, reso, cst),
        args[:],
      )
      let alg = args.fold(init=alg, (accu, arg) => MEapply(accu, arg))
      (sign, alg, reso, cst)
    }
    MEwith(me, with_decl) => {
      // No 'with' syntax for modules
      guard mpo is None else { abort("translate_mse: 'with' on a module") }
      let mp = mp_from_mexpr(me)
      check_with_alg(
        ustate,
        env,
        mp,
        translate_mse((cst, ustate), env, None, inl, me),
        with_decl,
      )
    }
  }
}

///|
/// Mod_typing.mk_modtype
pub fn mk_modtype(
  sign : ModuleSignature,
  reso : DeltaResolver,
) -> ModuleTypeBody {
  make_module_type(sign, reso)
}

///|
fn[S] translate_mse_funct(
  state : SubtypingState[S],
  env : Env,
  is_mod~ : Bool,
  mp : ModPath,
  inl : Int32?,
  mse : ModuleStructEntry,
  params : ArrayView[(MBId, ModuleStructEntry, Int32?)],
) -> (ModuleSignature, ModuleExpression, DeltaResolver, S) raise {
  let (cst, ustate) = state
  match params {
    [] => {
      let (sign, alg, reso, cst) = translate_mse(
        (cst, ustate),
        env,
        if is_mod {
          Some(mp)
        } else {
          None
        },
        inl,
        mse,
      )
      let (sign, reso) = if is_mod {
        (sign, reso)
      } else {
        subst_modtype_signature_and_resolver(mp_from_mexpr(mse), mp, sign, reso)
      }
      (sign, MENoFunctor(alg), reso, cst)
    }
    [(mbid, ty, ty_inl), .. params] => {
      let mp_id = mp_bound(mbid)
      let (mtb, cst) = translate_modtype(
        (cst, ustate),
        env,
        mp_id,
        ty_inl,
        ([], ty),
      )
      let env1 = add_module_parameter(mbid, mtb, env)
      let (sign, alg, reso, cst) = translate_mse_funct(
        (cst, ustate),
        env1,
        is_mod~,
        mp,
        inl,
        mse,
        params,
      )
      (MoreFunctor(mbid, mtb, sign), MEMoreFunctor(alg), reso, cst)
    }
  }
}

///|
/// Mod_typing.translate_modtype: produces a [module_type_body] whose
/// [mod_type_alg] is never [None].
pub fn[S] translate_modtype(
  state : SubtypingState[S],
  env : Env,
  mp : ModPath,
  inl : Int32?,
  entry : ModuleTypeEntry,
) -> (ModuleTypeBody, S) raise {
  let (params, mte) = entry
  let (sign, alg, reso, cst) = translate_mse_funct(
    state,
    env,
    is_mod=false,
    mp,
    inl,
    mte,
    params[:],
  )
  let mtb = mk_modtype(sign, reso)
  (set_algebraic_type(mtb, alg), cst)
}

///|
/// Mod_typing.finalize_module_alg: from an already-translated (or
/// interactive) implementation and an optional signature entry, produces a
/// final [module_body].
fn[S] finalize_module_alg(
  state : SubtypingState[S],
  env : Env,
  mp : ModPath,
  impl_ : (ModuleSignature, ModuleExpression?, DeltaResolver),
  restype : (ModuleTypeEntry, Int32?)?,
) -> (ModuleBody, S) raise {
  let (cst, ustate) = state
  let (sign, alg, reso) = impl_
  match restype {
    None => {
      let impl_ = match alg {
        Some(e) => Algebraic(e)
        None => FullStruct
      }
      let mb = make_module_body(sign, forget_inline_delta_resolver(reso))
      let mb = set_implementation(impl_, mb)
      (mb, cst)
    }
    Some((params_mte, inl)) => {
      let (res_mtb, cst) = translate_modtype(
        (cst, ustate),
        env,
        mp,
        inl,
        params_mte,
      )
      let auto_mtb = make_module_body(sign, forget_inline_delta_resolver(reso))
      // This function is supposed to be called in a state where the current
      // module is about to be closed, so all subcomponents of the module are
      // already part of the environment. We only need to add the toplevel
      // module entry.
      let env = env.shallow_add_module(mp, auto_mtb)
      let cst = check_subtypes((cst, ustate), env, mp, mp, res_mtb)
      let impl_ = match alg {
        Some(e) => Algebraic(e)
        None => {
          let sign = match sign {
            NoFunctor(s) => s
            // All non-algebraic callers enforce this
            MoreFunctor(_) => abort("finalize_module: functor")
          }
          Struct(forget_inline_delta_resolver(reso), sign)
        }
      }
      let mb = module_body_of_type(res_mtb)
      let mb = set_implementation(impl_, mb)
      // constraints from module body typing + subtyping + module type.
      (mb, cst)
    }
  }
}

///|
/// Mod_typing.finalize_module: from an already-translated (or interactive)
/// implementation and an (optional) signature entry, produces a final
/// [module_body].
pub fn[S] finalize_module(
  state : SubtypingState[S],
  env : Env,
  mp : ModPath,
  impl_ : (ModuleSignature, DeltaResolver),
  typ : (ModuleTypeEntry, Int32?)?,
) -> (ModuleBody, S) raise {
  let (sign, reso) = impl_
  finalize_module_alg(state, env, mp, (sign, None, reso), typ)
}

///|
/// Mod_typing.translate_module: produces a [module_body] out of a
/// [module_entry]. [mod_expr] is [Abstract] for a [MType] entry, or
/// [Algebraic] for [MExpr]; [mod_type_alg] is [None] only for a [MExpr]
/// without explicit signature.
///
/// The second component is the resolver an enclosing module type inherits
/// from this declaration, or [None] if the module is a functor. It is the
/// resolver of the module's type rather than of its body.
pub fn[S] translate_module(
  state : SubtypingState[S],
  env : Env,
  mp : ModPath,
  inl : Int32?,
  entry : ModuleEntry,
) -> ((ModuleBody, DeltaResolver?), S) raise {
  let (cst, ustate) = state
  match entry {
    MType(params, ty) => {
      let (mtb, cst) = translate_modtype(
        (cst, ustate),
        env,
        mp,
        inl,
        (params, ty),
      )
      // [Declare Module M : T] inside a module type is a specification, not
      // an implementation: an enclosing module type inherits the inlining
      // declarations of [T], which the module body itself cannot hold.
      ((module_body_of_type(mtb), mod_global_delta(mtb)), cst)
    }
    MExpr(params, mse, oty) => {
      let (sg, alg, reso, cst) = translate_mse_funct(
        (cst, ustate),
        env,
        is_mod=true,
        mp,
        inl,
        mse,
        params[:],
      )
      let restype = oty.map(ty => ((params, ty), inl))
      // finalize_module_alg expects the subcomponents to be part of the
      // environment
      let env = match sg {
        NoFunctor(struc) => add_structure(mp, struc, reso, env)
        MoreFunctor(_) => env
      }
      let (mb, cst) = finalize_module_alg(
        (cst, ustate),
        env,
        mp,
        (sg, Some(alg), reso),
        restype,
      )
      let delta = mod_global_delta(mb).map(of_body_delta_resolver)
      ((mb, delta), cst)
    }
  }
}

// We now forbid any Include of functors with restricted signatures.
// Otherwise, we could end with the creation of undesired axioms (see
// #3746). Note that restricted non-functorized modules are ok, thanks to
// strengthening.

///|
fn unfunct(
  env : Env,
  me : Functorize[ModuleTypeBody, ModuleAlgExpr],
) -> (Env, ModuleAlgExpr) raise {
  match me {
    NoFunctor(me) => (env, me)
    MoreFunctor(mbid, mtb, me) => {
      let env = add_module_parameter(mbid, mtb, env)
      unfunct(env, me)
    }
  }
}

///|
fn forbid_incl_signed_functor(env : Env, me : ModuleAlgExpr) -> Unit raise {
  match me {
    MEapply(fe, _) => forbid_incl_signed_functor(env, fe)
    // No 'with' syntax for modules
    MEwith(_) => abort("forbid_incl_signed_functor: 'with' on a module")
    MEident(mp1) => {
      let mb = mod_typing_lookup_module(env, mp1)
      match (mod_type(mb), mod_type_alg(mb), mod_expr(mb)) {
        // functor + restricted signature = error
        (MoreFunctor(_), Some(_), _) => error_include_restricted_functor(mp1)
        // functor, no signature yet, a definition which may be restricted
        (MoreFunctor(_) as sign, None, Algebraic(me)) => {
          let me = annotate_module_expression(me, sign)
          let (env, me) = unfunct(env, me)
          forbid_incl_signed_functor(env, me)
        }
        _ => ()
      }
    }
  }
}

///|
/// Mod_typing.translate_mse_include_module. An [Include] must never make the
/// includer the key of a delta-equivalence, it is not the module it
/// includes.
fn[S] translate_mse_include_module(
  state : SubtypingState[S],
  env : Env,
  mp : ModPath,
  inl : Int32?,
  me : ModuleStructEntry,
) -> (ModuleSignature, ModPath?, DeltaResolver, S) raise {
  let (cst, ustate) = state
  match me {
    MEident(mp1) => {
      let mb = mod_typing_lookup_module(env, mp1)
      match mod_type(mb) {
        NoFunctor(_) => {
          // A module of the environment: strengthen it and copy its fields.
          let mb = strengthen_and_subst_module_body(mp1, mb, mp, true)
          let sign = clean_bounded_mod_expr(mod_type(mb))
          (sign, None, of_body_delta_resolver(mod_delta(mb)), cst)
        }
        MoreFunctor(_) => {
          // [Include Self]: the parameters of [mp1] are instantiated with
          // the module being built, which only that module's own declaration
          // can do. We let the caller copy the fields once it has
          // instantiated them.
          let sign = clean_bounded_mod_expr(mod_type(mb))
          (sign, Some(mp1), of_body_delta_resolver(mod_delta(mb)), cst)
        }
      }
    }
    MEapply(_) => {
      let (fe, args) = decompose_apply(me)
      let mp_f = mp_from_mexpr(fe)
      let mb_f = mod_typing_lookup_module(env, mp_f)
      let reso = of_body_delta_resolver(mod_delta(mb_f))
      let (sign, reso, cst) = translate_apply(
        ustate,
        env,
        inl,
        mp_f,
        empty_subst,
        (mod_type(mb_f), reso, cst),
        args[:],
      )
      // The application stays at [mp_f].
      let sign = clean_bounded_mod_expr(sign)
      (sign, Some(mp_f), reso, cst)
    }
    // No 'with' syntax for modules
    MEwith(_) => abort("translate_mse_include_module: 'with' on a module")
  }
}

///|
/// Mod_typing.translate_mse_include [is_mod state env mp self inl me]:
/// translates the module ([is_mod]) or module type expression [me] given
/// to an [Include] inside the module [mp] whose current body is [self_mb].
pub fn[S] translate_mse_include(
  is_mod : Bool,
  state : SubtypingState[S],
  env : Env,
  mp : ModPath,
  self_mb : ModuleBody,
  inl : Int32?,
  me : ModuleStructEntry,
) -> (StructureBody, DeltaResolver, S) raise {
  let (cst, ustate) = state
  let (sign, origin, reso, cst) = if is_mod {
    forbid_incl_signed_functor(env, me)
    translate_mse_include_module((cst, ustate), env, mp, inl, me)
  } else {
    let (mtb, cst) = translate_modtype((cst, ustate), env, mp, inl, ([], me))
    let sign = clean_bounded_mod_expr(mod_type(mtb))
    (sign, None, mod_delta(mtb), cst)
  }
  // The fields of [self] are already in [env], only [mp] itself is missing.
  let env_self = env.shallow_add_module(mp, self_mb)
  let mut sign = sign
  let mut reso = reso
  let mut cst = cst
  // instantiate
  while sign is MoreFunctor(mbid, mtb, str) {
    cst = check_subtypes((cst, ustate), env_self, mp, mp_bound(mbid), mtb)
    let delta = inline_delta_resolver(env, inl, mp, mtb, mod_delta(self_mb))
    let subst = map_mbid(mbid, mp, delta)
    reso = subst_codom_delta_resolver(subst, reso)
    sign = modops_subst_signature(subst, mp, str)
  }
  guard sign is NoFunctor(str) else { abort("unreachable") }
  // Copy the fields of transient functor applications
  let (str, reso) = match origin {
    None => (str, reso)
    Some(mp_f) => {
      let reso = forget_inline_delta_resolver(reso)
      let (str, reso) = include_applied_structure(mp_f, str, reso, mp)
      (str, of_body_delta_resolver(reso))
    }
  }
  guard !mp_is_alias(reso, mp) else {
    abort("translate_mse_include: the includer became an alias")
  }
  (str, reso, cst)
}
