// Port of pretyping/templateArity.ml: template arities.
//
// Deviations: [assert false] is an [abort]; the OCaml types are
// [TemplateBinder] and [TemplateArity] (constructor [IndType] is
// [TAIndType] to avoid clashing with [Inductiveops.IndType]).

///|
/// [template_binder]
#derive(Debug)
pub(all) struct TemplateBinder {
  bind_sort : @kernel.Sort
  default : @kernel.Sort
}

///|
/// [template_arity]
#derive(Debug)
pub(all) enum TemplateArity {
  NonTemplateArg(@kernel.BinderAnnot, @kernel.Constr, TemplateArity)
  TemplateArg(
    @kernel.BinderAnnot,
    @kernel.RelContext,
    TemplateBinder,
    TemplateArity,
  )
  DefParam(@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr, TemplateArity)
  CtorType(@kernel.TemplateUniverses, @kernel.Constr)
  TAIndType(@kernel.TemplateUniverses, @kernel.RelContext, @kernel.Sort)
}

///|
/// [get_template_arity env ind ~ctoropt]
pub fn get_template_arity(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  ctoropt~ : Int32?,
) -> TemplateArity {
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
  let template = match mib.mind_template {
    None => abort("Assert_failure: TemplateArity.get_template_arity")
    Some(t) => t
  }
  let nparams_ctxt = mib.mind_params_ctxt.length()
  let type_after_params = match ctoropt {
    None => {
      let n = mip.mind_arity_ctxt.length() - nparams_ctxt
      let ctx : @kernel.RelContext = {
        decls: mip.mind_arity_ctxt.decls.take(n),
      }
      TAIndType(template, ctx, template.template_concl)
    }
    Some(ctor) => {
      let ctyp = mip.mind_user_lc[ctor - 1]
      let (_, ctyp) = @kernel.decompose_prod_n_decls(nparams_ctxt, ctyp)
      // don't bother with Prop for constructors
      CtorType(template, ctyp)
    }
  }
  fn aux(
    is_template : @list.List[@kernel.Sort?],
    params : @list.List[@kernel.RelDecl],
  ) -> TemplateArity {
    match (is_template, params) {
      (_, More(LocalDef(na, v, t), tail=params)) => {
        let codom = aux(is_template, params)
        DefParam(na, v, t, codom)
      }
      (Empty, Empty) => type_after_params
      (More(_), Empty) | (Empty, More(LocalAssum(_), tail=_)) =>
        abort("Assert_failure: TemplateArity.get_template_arity")
      (More(None, tail=is_template), More(LocalAssum(na, t), tail=params)) => {
        let codom = aux(is_template, params)
        NonTemplateArg(na, t, codom)
      }
      (
        More(Some(bind_sort), tail=is_template),
        More(LocalAssum(na, t), tail=params),
      ) => {
        let (ctx, _) = @kernel.decompose_prod_decls(t)
        let codom = aux(is_template, params)
        let default = @kernel.subst_instance_sort(
          template.template_defaults,
          bind_sort,
        )
        let binder = { bind_sort, default, }
        TemplateArg(na, ctx, binder, codom)
      }
    }
  }

  aux(
    @list.List(template.template_param_arguments),
    mib.mind_params_ctxt.decls.rev(),
  )
}
