// Port of pretyping/vnorm.ml: the readback of the values of the bytecode
// virtual machine into terms, and [cbv_vm], the implementation of
// [vm_compute].
//
// Deviations / notes:
// * The local record [env] of vnorm.ml is the private struct [VnormEnv]
//   (fields [env], [norm_params]); its [push_rel], [push_rel_context],
//   [push_rels_assum], [push_rec_types] are methods of it and [!!] is the
//   field access [.env].
// * [vm_flags] is [VmFlags]; [default_vm_flags] is public (upstream keeps
//   it internal) so that callers can write [{ ..default_vm_flags, ... }].
// * [nf_evar] and [nf_fix] are [vnorm_nf_evar] and [vnorm_nf_fix] (the
//   names are taken by Reductionops.nf_evar and by the pretyper in this
//   package).
// * The values come from src/kernel/vmvalues.mbt: [Vmvalues.whd_val] is
//   [@kernel.vm_whd_val], the zippers are [VZapp] / [VZfix] / [VZswitch] /
//   [VZproj], the id keys [IdConstKey] / [IdVarKey] / [IdRelKey] /
//   [IdEvarKey], [nargs] / [arg] / [dom] / [codom] are [vm_nargs] /
//   [vm_arg] / [vm_dom] / [vm_codom]. [Vconst] carries an [Int64] (constant
//   constructor tags and unsigned 63-bit integers alike, as upstream on
//   64-bit platforms, so there is no [Vint64] case); a constructor tag is
//   read with [.to_int()], an integer as the [Int64] itself.
// * [mip.mind_reloc_tbl] is [@kernel.mind_reloc_tbl(mip)] (the port's
//   inductive bodies have no VM fields).
// * EConstr and Constr are the same type here, so [EConstr.of_constr],
//   [EConstr.Unsafe.to_constr], [to_relevance], [to_instance] and
//   [to_binder_annot] are the identity.
// * Exceptions: [Not_found] (from [invert_tag], [find_rectype_a], a
//   [find_mrectype] that fails, [lookup_named]) is [@clib.NotFound],
//   [DestKO] is [@kernel.DestKO], [CErrors.anomaly] is [@lib.anomaly],
//   [assert false] and failed [assert]s are [abort]. Every function raises
//   (the VM raises [@lib.Break], the accessors [@clib.InvalidArgument]).
//   [Array.sub], [Array.chop], [List.chop] and [List.firstn] on too short
//   arguments (which upstream reports with [Invalid_argument] / [Failure])
//   cannot happen on well-typed values and abort here.
// * Deliberate fix of an upstream bug (pretyping/vnorm.ml, [nf_cofix]):
//   upstream reads the bodies of a cofixpoint with the types [cft.(i)]
//   unlifted although they live under the cofixpoints pushed by
//   [push_rec_types], so under outer binders the readback has wrong de
//   Bruijn indices (e.g. [Eval vm_compute in fun (A : Type) (x : A) =>
//   cofix g (y : A) : Stream A := SCons A x (g y)] prints the ill-typed
//   [cofix Fcofix (x0 : x) : Stream A := SCons x x (Fcofix x0)]). Here
//   they are read with [lift (Array.length cft) t], as [nf_fix] does.
// * Stack use: [nf_stk] tail-calls itself once per zipper, which MoonBit
//   turns into a loop; [nf_telescope] (hence [nf_args]) and [nf_bargs] are
//   loops, as upstream ([Array.init] and the tail-recursive [norm]). The
//   rest recurses on the structure of the values / normal forms, as
//   upstream.

///|
/// [e_whd_all env sigma t]
fn e_whd_all(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  let kind = @engine.kind(sigma, t)
  match kind {
    Sort(_)
    | Meta(_)
    | Ind(_)
    | Construct(_)
    | Prod(_)
    | Lambda(_)
    | Fix(_)
    | CoFix(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_) => @engine.of_kind(kind) // ensure head evar normalization
    App(c, _) =>
      match @engine.kind(sigma, c) {
        Ind(_)
        | Construct(_)
        | Meta(_)
        | Int(_)
        | Float(_)
        | String(_)
        | Array(_) => @engine.of_kind(kind)
        Sort(_)
        | Rel(_)
        | Var(_)
        | Evar(_)
        | Cast(_)
        | Prod(_)
        | Lambda(_)
        | LetIn(_)
        | App(_)
        | Const(_)
        | Case(_)
        | Fix(_)
        | CoFix(_)
        | Proj(_) => clos_whd_flags(@kernel.red_all, env, sigma, t)
      }
    Rel(_)
    | Evar(_)
    | Cast(_)
    | LetIn(_)
    | Case(_)
    | Proj(_)
    | Const(_)
    | Var(_) => clos_whd_flags(@kernel.red_all, env, sigma, t)
  }
}

///|
/// [crazy_type]
let crazy_type : @kernel.Constr = @kernel.mk_set

///|
/// [decompose_prod env sigma t]
fn decompose_prod(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr) raise @kernel.DestKO {
  match e_whd_all(env, sigma, t) {
    Prod(name, dom, codom) => {
      let name : @kernel.BinderAnnot = match name.name {
        Anonymous => { ..name, name: @kernel.Name::Name("x"), }
        Name(_) => name
      }
      (name, dom, codom)
    }
    _ => raise @kernel.DestKO
  }
}

///|
/// [invert_tag cst tag reloc_tbl]: the number of the constructor of tag
/// [tag] ([cst] = true for a constant constructor), counted from 1.
fn invert_tag(
  cst : Bool,
  tag : Int32,
  reloc_tbl : Array[(Int32, Int32)],
) -> Int32 raise @clib.NotFound {
  for j in 0..<reloc_tbl.length() {
    let (tagj, arity) = reloc_tbl[j]
    let no_arity = arity == 0
    if tag == tagj && ((cst && no_arity) || !(cst || no_arity)) {
      return j + 1
    }
  }
  raise @clib.NotFound
}

///|
/// [app_type env sigma c]
fn app_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr]) {
  let t = e_whd_all(env, sigma, c)
  @kernel.decompose_app(t)
}

///|
/// [find_rectype_a env sigma c]
fn find_rectype_a(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), Array[@kernel.Constr]) raise @clib.NotFound {
  let (t, l) = app_type(env, sigma, c)
  match t {
    Ind(ind, u) => ((ind, u), l)
    _ => raise @clib.NotFound
  }
}

///|
/// The record [env] of vnorm.ml.
priv struct VnormEnv {
  env : @kernel.Env
  norm_params : Bool
}

///|
/// [push_rel decl env]
fn VnormEnv::push_rel(self : VnormEnv, decl : @kernel.RelDecl) -> VnormEnv {
  { ..self, env: self.env.push_rel(decl), }
}

///|
/// [push_rel_context ctx env]
fn VnormEnv::push_rel_context(
  self : VnormEnv,
  ctx : @kernel.RelContext,
) -> VnormEnv {
  { ..self, env: self.env.push_rel_context(ctx), }
}

///|
/// [push_rels_assum ctx env]: [ctx] lists the binders innermost first.
fn VnormEnv::push_rels_assum(
  self : VnormEnv,
  ctx : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> VnormEnv {
  let decls = ctx.to_array()
  let mut accu = self.env
  for i = decls.length() - 1; i >= 0; i = i - 1 {
    let (na, t) = decls[i]
    accu = accu.push_rel(LocalAssum(na, t))
  }
  { ..self, env: accu, }
}

///|
/// [push_rec_types rdef env]
fn VnormEnv::push_rec_types(
  self : VnormEnv,
  rdef : @kernel.RecDecl,
) -> VnormEnv {
  { ..self, env: self.env.push_rec_types(rdef), }
}

///|
/// [type_constructor mind mib mip i u params]: instantiate inductives and
/// parameters in constructor type.
fn type_constructor(
  _mind : @kernel.KerPair,
  mib : @kernel.MutualInductiveBody,
  mip : @kernel.OneInductiveBody,
  i : Int32,
  u : @kernel.Instance,
  params : Array[@kernel.Constr],
) -> (@kernel.RelContext, @kernel.Constr) {
  let (ctx, typ) = mip.mind_nf_lc[i]
  let ndecls = mib.mind_params_ctxt.length()
  if ndecls == 0 {
    (
      @kernel.subst_instance_context(u, ctx),
      @kernel.subst_instance_constr(u, typ),
    )
  } else {
    let ctx = ctx.firstn(mip.mind_consnrealdecls[i])
    let ctyp = @kernel.it_mk_prod_or_letin(typ, ctx)
    let ctyp = @kernel.subst_instance_constr(u, ctyp)
    let ctyp = @kernel.substl(
      @kernel.subst_of_rel_context_instance(mib.mind_params_ctxt, params),
      ctyp,
    )
    @kernel.decompose_prod_decls(ctyp)
  }
}

///|
/// [Array.sub a 0 n]
fn vnorm_array_prefix(
  a : Array[@kernel.Constr],
  n : Int32,
) -> Array[@kernel.Constr] {
  guard n >= 0 && n <= a.length() else { abort("Array.sub") }
  a[0:n].to_owned()
}

///|
/// [construct_of_constr_block env sigma tag typ]
fn construct_of_constr_block(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  tag : Int32,
  typ : @kernel.Constr,
) -> (@kernel.Constr, (@kernel.RelContext, @kernel.Constr)) raise {
  let (t, allargs) = app_type(env.env, sigma, typ)
  match t {
    Ind(ind, u) => {
      let mind = ind.mind
      let (mib, mip) = @kernel.lookup_mind_specif(env.env, ind)
      let nparams = mib.mind_nparams
      let i = invert_tag(false, tag, @kernel.mind_reloc_tbl(mip))
      let params = if mip.mind_nrealargs == 0 {
        allargs
      } else {
        vnorm_array_prefix(allargs, nparams)
      }
      let ctyp = type_constructor(mind, mib, mip, i - 1, u, params)
      let params = if env.norm_params {
        params.map(c => nf_all(env.env, sigma, c))
      } else {
        params
      }
      (@kernel.mk_app(Construct({ ind, idx: i, }, u), params), ctyp)
    }
    _ => {
      guard @kernel.eq_constr(t, @kernel.type_of_int(env.env)) else {
        abort("Vnorm.construct_of_constr_block")
      }
      (@kernel.Constr::Int(tag.to_int64()), (@kernel.empty_rel_context, t))
    }
  }
}

///|
/// [construct_of_constr_const env sigma tag typ]
fn construct_of_constr_const(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  tag : Int64,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  let (t, allargs) = app_type(env.env, sigma, typ)
  match t {
    Ind(ind, u) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env.env, ind)
      let nparams = mib.mind_nparams
      let i = invert_tag(true, tag.to_int(), @kernel.mind_reloc_tbl(mip))
      let params = if mip.mind_nrealargs == 0 {
        allargs
      } else {
        vnorm_array_prefix(allargs, nparams)
      }
      let params = if env.norm_params {
        params.map(c => nf_all(env.env, sigma, c))
      } else {
        params
      }
      @kernel.mk_app(Construct({ ind, idx: i, }, u), params)
    }
    _ => {
      guard @kernel.eq_constr(t, @kernel.type_of_int(env.env)) else {
        abort("Vnorm.construct_of_constr_const")
      }
      @kernel.Constr::Int(tag)
    }
  }
}

///|
/// [type_of_ind env (ind, u)]
fn type_of_ind(
  env : @kernel.Env,
  pind : (@kernel.Inductive, @kernel.Instance),
) -> @kernel.Constr {
  let (ind, u) = pind
  @kernel.type_of_inductive(@kernel.lookup_mind_specif(env, ind), u)
}

///|
/// [get_case_annot decls]
fn get_case_annot(decls : @kernel.RelContext) -> Array[@kernel.BinderAnnot] {
  decls.oldest_first().map(decl => decl.annot())
}

///|
/// [build_branches_type env sigma ind mib mip u params (pctx, p)]: for each
/// constructor, the binders of its arguments (innermost first), the names
/// of the branch, the lift that skips its let-ins and the type of the
/// branch body.
fn build_branches_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  mib : @kernel.MutualInductiveBody,
  mip : @kernel.OneInductiveBody,
  u : @kernel.Instance,
  params : Array[@kernel.Constr],
  pp : (@kernel.RelContext, @kernel.Constr),
) -> Array[
  (
    @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
    Array[@kernel.BinderAnnot],
    @kernel.Lift,
    @kernel.Constr,
  ),
] raise {
  let mind = ind.mind
  let (pctx, p) = pp
  let rtbl = @kernel.mind_reloc_tbl(mip)
  // [build_one_branch i cty] builds the type of the [i]-th branch (counted
  // from 0) and the lambdas of the real arguments
  let p = @kernel.it_mk_lambda_or_letin(p, pctx) // TODO: prevent useless cut?
  let build_one_branch = (i : Int32, cty : (@kernel.RelContext, @kernel.Constr)) => {
    let typi = type_constructor(mind, mib, mip, i, u, params)
    let typi = @kernel.it_mk_prod_or_letin(typi.1, typi.0)
    let (decl, indapp) = whd_decompose_prod(env, sigma, typi)
    let ((ind, u), cargs) = find_rectype_a(env, sigma, indapp)
    let nparams = params.length()
    let carity = rtbl[i].1
    guard nparams <= cargs.length() else { abort("Array.sub") }
    let crealargs = cargs[nparams:].to_owned()
    let codom = {
      let ndecl = decl.length()
      let papp = @kernel.mk_app(@kernel.lift(ndecl, p), crealargs)
      let cstr : @kernel.Constructor = { ind, idx: i + 1, }
      let relargs : Array[@kernel.Constr] = Array::makei(carity, i => {
        Rel(carity - i)
      })
      let params = params.map(c => @kernel.lift(ndecl, c))
      let dep_cstr = @kernel.mk_app(
        @kernel.mk_app(Construct(cstr, u), params),
        relargs,
      )
      @kernel.mk_app(papp, [dep_cstr])
    }
    let decl_with_letin = cty.0.firstn(mip.mind_consnrealdecls[i])
    let nas = get_case_annot(decl_with_letin)
    let nas = nas.map(na => {
      ..na,
      relevance: @kernel.subst_instance_relevance(u, na.relevance),
    })
    // [get_lift decls], computed from the oldest declaration
    let mut lft = @kernel.el_id
    for d in decl_with_letin.oldest_first() {
      lft = match d {
        LocalDef(_) => @kernel.el_shft(1, @kernel.el_lift(lft))
        LocalAssum(_) => @kernel.el_lift(lft)
      }
    }
    (decl, nas, lft, codom)
  }
  let res = []
  for i, cty in mip.mind_nf_lc {
    res.push(build_one_branch(i, cty))
  }
  res
}

///|
/// [build_case_type (pctx, p) realargs c]
fn build_case_type(
  pp : (@kernel.RelContext, @kernel.Constr),
  realargs : Array[@kernel.Constr],
  c : @kernel.Constr,
) -> @kernel.Constr {
  let (pctx, p) = pp
  let p = @kernel.it_mk_lambda_or_letin(p, pctx) // TODO: prevent useless cut?
  @kernel.mk_app(@kernel.mk_app(p, realargs), [c])
}

// The normalisation function ---------------------------------------------------

///|
/// [nf_val env sigma v t]
fn nf_val(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  v : @kernel.Value,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  nf_whd(env, sigma, @kernel.vm_whd_val(v), t)
}

///|
/// [nf_vtype env sigma v]
fn nf_vtype(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  v : @kernel.Value,
) -> @kernel.Constr raise {
  nf_val(env, sigma, v, crazy_type)
}

///|
/// [nf_whd env sigma whd typ]
fn nf_whd(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  whd : @kernel.VKind,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  match whd {
    Vprod(p) => {
      let dom = nf_vtype(env, sigma, @kernel.vm_dom(p))
      let name = @kernel.Name::Name("x")
      let vc = @kernel.reduce_fun(env.env.nb_rel(), @kernel.vm_codom(p))
      let r = relevance_of_type(env.env, sigma, dom)
      let name : @kernel.BinderAnnot = { name, relevance: r, }
      let codom = nf_vtype(env.push_rel(LocalAssum(name, dom)), sigma, vc)
      Prod(name, dom, codom)
    }
    Vfun(f) => nf_fun(env, sigma, f, typ)
    Vfix(f, None) => vnorm_nf_fix(env, sigma, f)
    Vfix(f, Some(vargs)) => nf_fix_app(env, sigma, f, vargs).0
    Vcofix(cf, _, None) => nf_cofix(env, sigma, cf)
    Vcofix(cf, _, Some(vargs)) => {
      let cfd = nf_cofix(env, sigma, cf)
      guard cfd is CoFix({ index: i, decl: { types: ta, .. }, }) else {
        abort("destCoFix")
      }
      let t = ta[i]
      let (_, args) = nf_args(env, sigma, vargs, t)
      @kernel.mk_app(cfd, args)
    }
    Vconst(n) => construct_of_constr_const(env, sigma, n, typ)
    Vblock(_) => nf_blocks(env, sigma, whd, typ)
    Vfloat64(f) => Float(f)
    Vstring(s) => String(s)
    Varray(t) => nf_array(env, sigma, t, typ)
    Vaccu(Aid(idkey), stk) => constr_type_of_idkey(env, sigma, idkey, stk)
    Vaccu(Aind(ind), stk) => {
      let mib = env.env.lookup_mind(ind.mind)
      let nb_univs = @kernel.inductive_polymorphic_context(mib).size()
      let mk : (@kernel.Instance) -> (@kernel.Constr, @kernel.Constr) raise = u => {
        let pind = (ind, u)
        (@kernel.Constr::Ind(ind, u), type_of_ind(env.env, pind))
      }
      nf_univ_args(nb_univs, mk, env, sigma, stk)
    }
    Vaccu(Asort(s), stk) => {
      guard stk.is_empty() else { abort("Vnorm.nf_whd: Asort") }
      Sort(s)
    }
  }
}

///|
/// [nf_univ_args ~nb_univs mk env sigma stk]
fn nf_univ_args(
  nb_univs : (Int32, Int32),
  mk : (@kernel.Instance) -> (@kernel.Constr, @kernel.Constr) raise,
  env : VnormEnv,
  sigma : @engine.EvarMap,
  stk : @list.List[@kernel.VZipper],
) -> @kernel.Constr raise {
  let u = if @kernel.eq_sizes(nb_univs, (0, 0)) {
    @kernel.empty_instance
  } else {
    match stk {
      More(VZapp(args), tail=_) => {
        let inst = @kernel.vm_arg(args, 0)
        let inst = @kernel.uni_instance(inst)
        guard @kernel.eq_sizes(inst.length(), nb_univs) else {
          abort("Vnorm.nf_univ_args")
        }
        inst
      }
      _ => abort("Vnorm.nf_univ_args")
    }
  }
  let (t, ty) = mk(u)
  let from = if u.is_empty() { 0 } else { 1 }
  nf_stk(env, sigma, t, ty, stk, from~)
}

///|
/// [nf_evar env sigma evk stk]
fn vnorm_nf_evar(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  evk : Int32,
  stk : @list.List[@kernel.VZipper],
) -> @kernel.Constr raise {
  let evi = sigma.find_undefined(evk) catch {
    _ => abort("Vnorm.nf_evar: undefined evar")
  }
  let hyps = @engine.evar_filtered_hyps(evi).env_named_ctx
  if hyps.is_empty() {
    let concl = @engine.to_constr(
      abort_on_undefined_evars=false,
      sigma,
      @engine.evar_concl(evi),
    )
    nf_stk(env, sigma, Evar(evk, @clib.SList::empty()), concl, stk)
  } else {
    match stk {
      More(VZapp(args), tail=stk) => {
        // We assume that there is no consecutive Zapp nodes in a VM stack.
        // Is that really an invariant?
        // Let-bound arguments are present in the evar arguments but not in
        // the type, so we turn the let into a product.
        let concl = @engine.evar_concl(evi)
        let hyps = hyps.map(d => {
          match d {
            NLocalDef(id, r, _, t) => @kernel.NamedDecl::NLocalAssum(id, r, t)
            NLocalAssum(_) => d
          }
        })
        let t = hyps.fold(init=concl, (accu, d) => {
          @engine.mk_named_prod_or_letin(sigma, d, accu)
        })
        let t = @engine.to_constr(abort_on_undefined_evars=false, sigma, t)
        let (t, args) = nf_args(env, sigma, args, t)
        let nhyps = hyps.length()
        guard nhyps <= args.length() else { abort("Array.chop") }
        let inst = args[0:nhyps].to_owned()
        let args = args[nhyps:].to_owned()
        // Evar instances are reversed w.r.t. argument order
        inst.rev_in_place()
        let ev = @engine.mk_levar(sigma, evk, inst)
        let c = @kernel.mk_app(ev, args)
        nf_stk(env, sigma, c, t, stk)
      }
      _ =>
        @lib.anomaly(
          @lib.str("Argument size mismatch when decompiling an evar"),
        )
    }
  }
}

///|
/// [constr_type_of_idkey env sigma idkey stk]
fn constr_type_of_idkey(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  idkey : @kernel.IdKey,
  stk : @list.List[@kernel.VZipper],
) -> @kernel.Constr raise {
  match idkey {
    IdConstKey(cst) => {
      let cbody = @engine.lookup_constant(env.env, sigma, cst)
      let nb_univs = @kernel.constant_polymorphic_context(cbody).size()
      let mk : (@kernel.Instance) -> (@kernel.Constr, @kernel.Constr) raise = u => {
        let ty = @kernel.subst_instance_constr(u, cbody.const_type)
        (@kernel.Constr::Const(cst, u), ty)
      }
      nf_univ_args(nb_univs, mk, env, sigma, stk)
    }
    IdVarKey(id) => {
      let ty = match env.env.lookup_named(id) {
        Some(d) => d.get_type()
        None => raise @clib.NotFound
      }
      nf_stk(env, sigma, Var(id), ty, stk)
    }
    IdRelKey(i) => {
      let n = env.env.nb_rel() - i
      let ty = env.env.lookup_rel(n).get_type()
      nf_stk(env, sigma, Rel(n), @kernel.lift(n, ty), stk)
    }
    IdEvarKey(evk) => vnorm_nf_evar(env, sigma, evk, stk)
  }
}

///|
/// [nf_stk ?from env sigma c t stk]. The recursive calls are self tail
/// calls (one per zipper), compiled to a loop.
fn nf_stk(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
  stk : @list.List[@kernel.VZipper],
  from~ : Int32 = 0,
) -> @kernel.Constr raise {
  nf_stk_from(from, env, sigma, c, t, stk)
}

///|
fn nf_stk_from(
  from : Int32,
  env : VnormEnv,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
  stk : @list.List[@kernel.VZipper],
) -> @kernel.Constr raise {
  match stk {
    Empty => c
    More(VZapp(vargs), tail=stk) => {
      let nargs = @kernel.vm_nargs(vargs)
      if nargs >= from {
        let (t, args) = nf_args(env, sigma, vargs, t, from~)
        nf_stk_from(0, env, sigma, @kernel.mk_app(c, args), t, stk)
      } else {
        let rest = from - nargs
        nf_stk_from(rest, env, sigma, c, t, stk)
      }
    }
    More(VZfix(f, vargs), tail=stk) => {
      guard from == 0 else { abort("Vnorm.nf_stk: Zfix") }
      let (fa, typ) = nf_fix_app(env, sigma, f, vargs)
      let (_, _, codom) = decompose_prod(env.env, sigma, typ)
      nf_stk_from(
        0,
        env,
        sigma,
        @kernel.mk_app(fa, [c]),
        @kernel.subst1(c, codom),
        stk,
      )
    }
    More(VZswitch(sw), tail=stk) => {
      guard from == 0 else { abort("Vnorm.nf_stk: Zswitch") }
      let ((ind, u), allargs) = find_rectype_a(env.env, sigma, t)
      let (mib, mip) = @kernel.lookup_mind_specif(env.env, ind)
      let nparams = mib.mind_nparams
      guard nparams <= allargs.length() else { abort("Array.chop") }
      let params = allargs[0:nparams].to_owned()
      let realargs = allargs[nparams:].to_owned()
      let pctx = {
        let realdecls = mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls)
        // NB expand_arity doesn't look at the relevances in nas
        let nas = get_case_annot(realdecls)
        nas.push({ name: Name("c"), relevance: Relevant, })
        @kernel.expand_arity(mib, mip, ind, u, params, nas)
      }
      let (p, relevance) = nf_predicate(
        env,
        sigma,
        (ind, u),
        mip,
        params,
        @kernel.type_of_switch(sw),
        pctx,
      )
      // Computing the type of the branches
      let btypes = build_branches_type(
        env.env,
        sigma,
        ind,
        mib,
        mip,
        u,
        params,
        (pctx, p),
      )
      // Computing the branches
      let bsw = @kernel.branch_of_switch(env.env.nb_rel(), sw)
      let branchs : Array[@kernel.CaseBranch] = []
      for i, nv in bsw {
        let (_, v) = nv
        let (decl, nas, lft, codom) = btypes[i]
        let b = nf_val(env.push_rels_assum(decl), sigma, v, codom)
        // No let-ins in [codom], so we have to ignore the ones from the
        // branch
        let b = @kernel.exliftn(lft, b)
        branchs.push({ names: nas, body: b, })
      }
      let tcase = build_case_type((pctx, p), realargs, c)
      let p : @kernel.CaseReturn = {
        names: get_case_annot(pctx),
        body: p,
        relevance,
      }
      let ci = make_case_info(env.env, ind, MatchStyle)
      let iv : @kernel.CaseInvert = if internal_should_invert_case(
          env.env,
          sigma,
          relevance,
          ci,
        ) {
        CaseInvert(realargs)
      } else {
        NoInvert
      }
      nf_stk_from(
        0,
        env,
        sigma,
        Case(ci, u, params, p, iv, c, branchs),
        tcase,
        stk,
      )
    }
    More(VZproj(p), tail=stk) => {
      guard from == 0 else { abort("Vnorm.nf_stk: Zproj") }
      let ((ind, u), args) = match find_mrectype(env.env, sigma, t) {
        Some(r) => r
        None => raise @clib.NotFound
      }
      let (mib, mip) = @kernel.lookup_mind_specif(env.env, ind)
      guard mib.mind_nparams <= args.length() else { abort("List.firstn") }
      let pars = args.take(mib.mind_nparams)
      let ty = match mip.mind_record {
        NotRecord | FakeRecord => abort("Vnorm.nf_stk: Zproj")
        PrimRecord(tys~, ..) => {
          let ty = @kernel.subst_instance_constr(u, tys[p])
          let subst = [c]
          subst.push_iter(pars.rev().iter())
          @kernel.substl(subst, ty)
        }
      }
      let (p, r) = @kernel.inductive_make_projection(ind, mib, proj_arg=p)
      let p : @kernel.Projection = { repr: p, unfolded: true, }
      let r = @kernel.subst_instance_relevance(u, r)
      nf_stk_from(0, env, sigma, Proj(p, r, c), ty, stk)
    }
  }
}

///|
/// [nf_predicate env sigma ind mip params v pctx]
fn nf_predicate(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  _ind : (@kernel.Inductive, @kernel.Instance),
  _mip : @kernel.OneInductiveBody,
  _params : Array[@kernel.Constr],
  v : @kernel.Value,
  pctx : @kernel.RelContext,
) -> (@kernel.Constr, @kernel.Relevance) raise {
  // TODO: we should expose some variant of Vm.mkrel_vstack
  let mut k = env.env.nb_rel()
  let mut v = v
  for decl in pctx.oldest_first() {
    match decl {
      LocalDef(_) => k = k + 1
      LocalAssum(_) =>
        match @kernel.vm_whd_val(v) {
          Vfun(f) => {
            v = @kernel.reduce_fun(k, f)
            k = k + 1
          }
          _ => abort("Vnorm.nf_predicate")
        }
    }
  }
  let env = env.push_rel_context(pctx)
  let body = nf_vtype(env, sigma, v)
  let rel = relevance_of_type(env.env, sigma, body)
  (body, rel)
}

///|
/// [nf_telescope env sigma len f typ]
fn nf_telescope(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  len : Int32,
  f : (Int32) -> @kernel.Value raise,
  typ : @kernel.Constr,
) -> (@kernel.FConstr, Array[@kernel.Constr]) raise {
  let mut t = @kernel.inject(typ)
  let infos = @engine.create_clos_infos(env.env, sigma, @kernel.red_all)
  let tab = @kernel.create_tab()
  let args = []
  for i in 0..<len {
    let (typ, stk) = @kernel.whd_stack(infos, tab, t, @list.List([]))
    let typ = @kernel.zip(typ, stk)
    match typ.fterm_of() {
      FProd(_, dom, codom, e) => {
        let arg = f(i)
        let dom = @kernel.term_of_fconstr(dom)
        let arg = nf_val(env, sigma, arg, dom)
        t = @kernel.mk_clos(@kernel.usubs_cons(@kernel.inject(arg), e), codom)
        args.push(arg)
      }
      _ => abort("Vnorm.nf_telescope")
    }
  }
  (t, args)
}

///|
/// [nf_args env sigma vargs ?from t]
fn nf_args(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  vargs : @kernel.Value,
  t : @kernel.Constr,
  from~ : Int32 = 0,
) -> (@kernel.Constr, Array[@kernel.Constr]) raise {
  let len = @kernel.vm_nargs(vargs) - from
  let fargs : (Int32) -> @kernel.Value raise = i => {
    @kernel.vm_arg(vargs, from + i)
  }
  let (typ, args) = nf_telescope(env, sigma, len, fargs, t)
  (@kernel.term_of_fconstr(typ), args)
}

///|
/// The [Vblock] case of [nf_whd] (deviation: a loop). Upstream reads the
/// fields of a constructor block with [nf_bargs], each by a recursive
/// [nf_val]: a value such as a unary [nat], a list or a [positive] is read
/// with a recursion as deep as the value, which overflows the small stack
/// of a browser's worker after a few hundred levels. Here the last field
/// (the tail [n] of [S n], [l] of [cons x l]) is read by this loop when it
/// is itself a block: the readback goes down the spine, keeping the
/// constructor and the other fields of each level, and the terms are built
/// on the way back. The fields are read in the same order as upstream, with
/// the same types.
fn nf_blocks(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  whd : @kernel.VKind,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  let spine : Array[(@kernel.Constr, Array[@kernel.Constr])] = []
  let mut whd = whd
  let mut typ = typ
  let mut result : @kernel.Constr? = None
  while result is None {
    guard whd is Vblock(b) else {
      result = Some(nf_whd(env, sigma, whd, typ))
      break
    }
    let tag = @kernel.btag(b)
    let (tag, ofs) = if tag == @kernel.LAST_NON_CONSTANT_CONSTRUCTOR_TAG {
      match @kernel.vm_whd_val(@kernel.bfield(b, 0)) {
        Vconst(tag) =>
          (tag.to_int() + @kernel.LAST_NON_CONSTANT_CONSTRUCTOR_TAG, 1)
        _ => abort("Vnorm.nf_whd: Vblock")
      }
    } else {
      (tag, 0)
    }
    let (capp, ctyp) = construct_of_constr_block(env, sigma, tag, typ)
    match nf_bargs_but_last(env, sigma, b, ofs, ctyp) {
      (args, None) => result = Some(@kernel.mk_app(capp, args))
      (args, Some((v, dom))) => {
        spine.push((capp, args))
        whd = @kernel.vm_whd_val(v)
        typ = dom
      }
    }
  }
  let mut c = result.unwrap()
  while spine.pop() is Some((capp, args)) {
    args.push(c)
    c = @kernel.mk_app(capp, args)
  }
  c
}

///|
/// [nf_bargs], except that the value of the last field and its type are
/// returned unread (see [nf_blocks]) when the block has fields.
fn nf_bargs_but_last(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  b : @kernel.Value,
  ofs : Int32,
  ctyp : (@kernel.RelContext, @kernel.Constr),
) -> (Array[@kernel.Constr], (@kernel.Value, @kernel.Constr)?) raise {
  let (ctx, _) = ctyp
  let decls = ctx.oldest_first()
  let mut last = -1
  for k, decl in decls {
    if decl is LocalAssum(_, _) {
      last = k
    }
  }
  let ans = []
  let mut i = 0
  let mut subst : @kernel.Subs[@kernel.Constr] = @kernel.subs_id(0)
  for k, decl in decls {
    match decl {
      LocalAssum(_, dom) => {
        let dom = @kernel.esubst_constr(subst, dom)
        if k == last {
          return (ans, Some((@kernel.bfield(b, i + ofs), dom)))
        }
        let arg = nf_val(env, sigma, @kernel.bfield(b, i + ofs), dom)
        subst = @kernel.subs_cons(arg, subst)
        ans.push(arg)
        i = i + 1
      }
      LocalDef(_, def, _) => {
        let def = @kernel.esubst_constr(subst, def)
        subst = @kernel.subs_cons(def, subst)
      }
    }
  }
  (ans, None)
}

///|
/// [nf_fun env sigma f typ]
fn nf_fun(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  f : @kernel.Value,
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  let k = env.env.nb_rel()
  let vb = @kernel.reduce_fun(k, f)
  let (name, dom, codom) = decompose_prod(env.env, sigma, typ) catch {
    @kernel.DestKO =>
      @lib.anomaly(
        @lib.strbrk("Returned a functional value in type ") +
        @engine.Internal::print_constr_env(env.env, sigma, typ),
      )
  }
  let body = nf_val(env.push_rel(LocalAssum(name, dom)), sigma, vb, codom)
  Lambda(name, dom, body)
}

///|
/// [nf_fix env sigma f]
fn vnorm_nf_fix(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  f : @kernel.Value,
) -> @kernel.Constr raise {
  let init = @kernel.current_fix(f)
  let rec_args = @kernel.rec_args(f)
  let k = env.env.nb_rel()
  let (vb, vt) = @kernel.reduce_fix(k, f)
  let ndef = vt.length()
  let ft = vt.map(v => nf_val(env, sigma, v, crazy_type))
  let name = @kernel.Name::Name("Ffix")
  let names = ft.map(t => @kernel.BinderAnnot::{
    name,
    relevance: relevance_of_type(env.env, sigma, t),
  })
  // Body argument of the tuple is ignored by push_rec_types
  let env = env.push_rec_types({ names, types: ft, bodies: ft, })
  // We lift here because the types of arguments (in tt) will be evaluated
  // in an environment where the fixpoints have been pushed
  let fb = []
  for i, v in vb {
    fb.push(nf_fun(env, sigma, v, @kernel.lift(ndef, ft[i])))
  }
  Fix({
    recindxs: rec_args,
    index: init,
    decl: { names, types: ft, bodies: fb, },
  })
}

///|
/// [nf_fix_app env sigma f vargs]
fn nf_fix_app(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  f : @kernel.Value,
  vargs : @kernel.Value,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let fd = vnorm_nf_fix(env, sigma, f)
  guard fd is Fix({ index: i, decl: { types: ta, .. }, .. }) else {
    abort("destFix")
  }
  let t = ta[i]
  let (t, args) = nf_args(env, sigma, vargs, t)
  (@kernel.mk_app(fd, args), t)
}

///|
/// [nf_cofix env sigma cf]
fn nf_cofix(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  cf : @kernel.Value,
) -> @kernel.Constr raise {
  let init = @kernel.current_cofix(cf)
  let k = env.env.nb_rel()
  let (vb, vt) = @kernel.reduce_cofix(k, cf)
  let cft = vt.map(v => nf_val(env, sigma, v, crazy_type))
  let name = @kernel.Name::Name("Fcofix")
  let names = cft.map(t => @kernel.BinderAnnot::{
    name,
    relevance: relevance_of_type(env.env, sigma, t),
  })
  let env = env.push_rec_types({ names, types: cft, bodies: cft, })
  // Deliberate fix of an upstream bug: the bodies live under the
  // cofixpoints, so their types are lifted as in [nf_fix] (upstream reads
  // them with the unlifted [cft.(i)], see the header).
  let ndef = cft.length()
  let cfb = []
  for i, v in vb {
    cfb.push(nf_val(env, sigma, v, @kernel.lift(ndef, cft[i])))
  }
  CoFix({ index: init, decl: { names, types: cft, bodies: cfb, }, })
}

///|
/// [nf_array env sigma t typ]
fn nf_array(
  env : VnormEnv,
  sigma : @engine.EvarMap,
  t : @kernel.Parray[@kernel.Value],
  typ : @kernel.Constr,
) -> @kernel.Constr raise {
  let (ty, allargs) = app_type(env.env, sigma, typ)
  let typ_elem = allargs[0]
  let vdef = t.default()
  // Do not cast into an array out of fear that floats may sneak in
  let elems = []
  for i in 0..<t.length_int() {
    elems.push(nf_val(env, sigma, t.get(i.to_int64()), typ_elem))
  }
  let u = match ty {
    Const(_, u) => u
    _ => raise @kernel.DestKO
  }
  Array(u, elems, nf_val(env, sigma, vdef, typ_elem), typ_elem)
}

///|
/// [evars_of_evar_map sigma]
fn evars_of_evar_map(sigma : @engine.EvarMap) -> @kernel.GenlambdaEvars {
  { evars_val: sigma.evar_handler(), }
}

///|
/// [vm_flags]
pub(all) struct VmFlags {
  /// Whether inductive parameters are normalized when reifying
  vm_normalize_params : Bool
  /// Whether structured values are shared when compiling
  vm_share_values : Bool
}

///|
/// [default_vm_flags]
pub let default_vm_flags : VmFlags = {
  vm_normalize_params: false,
  vm_share_values: true,
}

///|
/// [cbv_vm ?flags env sigma c t]: the normal form of [c] of type [t],
/// computed by the bytecode virtual machine.
pub fn cbv_vm(
  flags~ : VmFlags = default_vm_flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  if !env.typing_flags().enable_VM {
    @lib.user_err(@lib.str("vm_compute reduction has been disabled."))
  }
  if @engine.occur_meta(sigma, c) {
    @lib.user_err(@lib.str("vm_compute does not support metas."))
  }
  // This evar-normalizes terms beforehand
  let share = flags.vm_share_values
  let v = @kernel.vm_val_of_constr(share~, env, evars_of_evar_map(sigma), c)
  let env = { env, norm_params: flags.vm_normalize_params, }
  nf_val(env, sigma, v, t)
}
