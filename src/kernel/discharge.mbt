// Port of kernel/discharge.ml: generalization of constants and inductive
// types over the section variables and universes they depend on.
//
// Opaque proofs: OCaml records the cooking information in the indirect
// opaque proof handle and applies it when the proof is forced. Our
// proofs of the current library ([OpaqueRepr]'s [Here]) are cooked eagerly;
// the result is the same.

///|
fn lift_univs(
  info : CookingInfo,
  univ_hyps : Instance,
  univs : Universes,
) -> (CookingInfo, Instance, Universes) {
  match univs {
    Monomorphic => {
      guard! univ_hyps.is_empty()
      (info, univ_hyps, Monomorphic)
    }
    Polymorphic(auctx) => {
      let (info, (qn, un), auctx) = lift_poly_univs(info, auctx)
      let qs = univ_hyps.quals
      let us = univ_hyps.univs
      let univ_hyps : Instance = {
        quals: qs[0:qs.length() - qn].to_owned(),
        univs: us[0:us.length() - un].to_owned(),
      }
      (info, univ_hyps, Polymorphic(auctx))
    }
  }
}

///|
/// Discharging an opaque proof term.
fn discharge_opaque(
  info : CookingInfo,
  univs : Universes,
  o : OpaqueProof,
) -> OpaqueProof {
  let body = match o.local_body() {
    None => None
    Some(c) => Some(abstract_as_body(create_cache(info), c))
  }
  let private_univs = match univs {
    Monomorphic => lift_private_mono_univs(info, o.get_private_univs())
    Polymorphic(_) => {
      let (levels, constraints) = o.get_private_univs()
      let ctx = lift_private_poly_univs(info, { levels, constraints, })
      (ctx.levels, ctx.constraints)
    }
  }
  OpaqueProof::make(body, private_univs, o.handle)
}

///|
/// Discharge.cook_constant
pub fn cook_constant(
  env : Env,
  info : CookingInfo,
  cb : ConstantBody,
) -> ConstantBody {
  // Adjust the info so that it is meaningful under the block of quantified
  // universe binders
  let orig_univs = cb.const_universes
  let (info, univ_hyps, univs) = lift_univs(
    info,
    cb.const_univ_hyps,
    cb.const_universes,
  )
  let cache = create_cache(info)
  let body = match cb.const_body {
    Undef(_) as x => x
    Def(cs) => Def(abstract_as_body(cache, cs))
    OpaqueDef(o) => OpaqueDef(discharge_opaque(info, orig_univs, o))
    Primitive(_) => abort("Primitives cannot be cooked")
    Symbol(_) => abort("Symbols cannot be cooked")
  }
  let typ = abstract_as_type(cache, cb.const_type)
  let names = names_info(info)
  let hyps = cb.const_hyps.filter(d => !names.contains(d.id()))
  guard! cb.const_aliasing is None
  {
    const_hyps: hyps,
    const_univ_hyps: univ_hyps,
    const_body: body,
    const_type: typ,
    const_aliasing: None,
    const_universes: univs,
    const_relevance: lift_relevance(info, cb.const_relevance),
    const_inline_code: cb.const_inline_code,
    const_typing_flags: cb.const_typing_flags,
    const_def_height: Some(env.constant_definitional_height(body)),
  }
}

///|
/// Dealing with substitutions between contexts is too annoying, so we reify
/// [ctx] into a big [forall] term and work on that.
fn cook_rel_context_with(cache : CookingCache, ctx : RelContext) -> RelContext {
  let t = it_mk_prod_or_letin(mk_prop, ctx)
  let t = abstract_as_type(cache, t)
  let (ctx, t) = decompose_prod_decls(t)
  guard! t == mk_prop
  ctx
}

///|
fn cook_projection(
  cache : CookingCache,
  params : RelContext,
  t : Constr,
) -> Constr {
  // dummy type standing in for the inductive
  let t = Constr::Prod(anon_relevant(), mk_prop, t)
  let params = smash_rel_context(params)
  let t = it_mk_prod_or_letin(t, params)
  let t = abstract_as_type(cache, t)
  let nrels = rel_context_of_cooking_cache(cache).nhyps()
  decompose_prod_n_decls(params.length() + 1 + nrels, t).1
}

///|
fn lift_squashed(info : CookingInfo, s : SquashInfo) -> SquashInfo {
  match s {
    AlwaysSquashed => AlwaysSquashed
    SometimesSquashed(s) => {
      let mut out = @sorted_set.SortedSet::empty()
      for x in s {
        out = out.insert(lift_quality(info, x))
      }
      SometimesSquashed(out)
    }
  }
}

///|
fn cook_one_ind(
  info : CookingInfo,
  cache : CookingCache,
  params : RelContext,
  mip : OneInductiveBody,
) -> OneInductiveBody {
  let mind_user_arity = abstract_as_type(cache, mip.mind_user_arity)
  let mind_sort = abstract_as_sort(cache, mip.mind_sort)
  let mind_arity_ctxt = cook_rel_context_with(cache, mip.mind_arity_ctxt)
  let mind_user_lc = mip.mind_user_lc.map(c => abstract_as_type(cache, c))
  let mind_nf_lc = mip.mind_nf_lc.map(x => {
    let lc = it_mk_prod_or_letin(x.1, x.0)
    decompose_prod_decls(abstract_as_type(cache, lc))
  })
  let mind_record = match mip.mind_record {
    NotRecord => NotRecord
    FakeRecord => FakeRecord
    PrimRecord(id~, projections~, relevances~, tys~, has_eta~) =>
      PrimRecord(
        id~,
        projections~,
        relevances=relevances.map(r => lift_relevance(info, r)),
        tys=tys.map(t => cook_projection(cache, params, t)),
        has_eta~,
      )
  }
  {
    ..mip,
    mind_record,
    mind_arity_ctxt,
    mind_user_arity,
    mind_sort,
    mind_user_lc,
    mind_squashed: mip.mind_squashed.map(s => lift_squashed(info, s)),
    mind_nf_lc,
    mind_relevance: lift_relevance(info, mip.mind_relevance),
  }
}

///|
/// Discharge.cook_inductive
pub fn cook_inductive(
  info : CookingInfo,
  mib : MutualInductiveBody,
) -> MutualInductiveBody {
  let (info, univ_hyps, mind_universes) = lift_univs(
    info,
    mib.mind_univ_hyps,
    mib.mind_universes,
  )
  let cache = create_cache(info)
  let nnewparams = rel_context_of_cooking_cache(cache).nhyps()
  let mind_params_ctxt = cook_rel_context_with(cache, mib.mind_params_ctxt)
  let mind_packets = mib.mind_packets.map(mip => {
    cook_one_ind(info, cache, mib.mind_params_ctxt, mip)
  })
  let names = names_info(info)
  let mind_hyps = mib.mind_hyps.filter(d => !names.contains(d.id()))
  let (mind_variance, mind_sec_variance) = match
    (mib.mind_variance, mib.mind_sec_variance) {
    (None, None) => (None, None)
    (None, Some(_)) | (Some(_), None) => abort("cook_inductive: variance")
    (Some(variance), Some(sec_variance)) => {
      // no variance for qualities
      let ulen = universe_context_of_cooking_info(info).size().1
      let cut = sec_variance.length() - ulen
      let newvariance = sec_variance[cut:].to_owned()
      (Some(newvariance + variance), Some(sec_variance[:cut].to_owned()))
    }
  }
  let mind_template = match mib.mind_template {
    None => None
    Some(t) => {
      let n = rel_context_of_cooking_cache(cache).nhyps()
      let sec_levels : Array[Sort?] = Array::make(n, None)
      Some({
        ..t,
        template_param_arguments: sec_levels + t.template_param_arguments,
      })
    }
  }
  guard! mib.mind_aliasing is None
  {
    mind_packets,
    mind_aliasing: None,
    mind_finite: mib.mind_finite,
    mind_hyps,
    mind_univ_hyps: univ_hyps,
    mind_nparams: mib.mind_nparams + nnewparams,
    mind_nparams_rec: mib.mind_nparams_rec + nnewparams,
    mind_params_ctxt,
    mind_universes,
    mind_template,
    mind_variance,
    mind_sec_variance,
    mind_private: mib.mind_private,
    mind_typing_flags: mib.mind_typing_flags,
  }
}

///|
/// Discharge.cook_rel_context
pub fn cook_rel_context(info : CookingInfo, ctx : RelContext) -> RelContext {
  cook_rel_context_with(create_cache(info), ctx)
}
