// Port of vernac/record.ml (+ record.mli), second part: interpretation of
// the parameters and fields of a record ([interp_fields_evars],
// [typecheck_params_and_fields]), [RecordEntry], [Ast], [Record_decl],
// declaration of the structure / definitional class and of the type class
// information, [declare_existing_class] and [definition_structure].
// See record.mbt for the names and deviations.
//
// Deviations (this part):
// - [Structure.find_projections] raising [Not_found] (impossible on a
//   record that was just declared) raises [@library.NotFound].
// - The printer of the warning "already-existing-class" cannot raise: if
//   the reference is not in the name table ([Printer.pr_global] raising
//   [Not_found], impossible for a declared class) it aborts.
// - [Term.decompose_lambda_decls] is the private [rec_decompose_lambda_decls].

// ---------------------------------------------------------------------------
// Interpretation of the fields
// ---------------------------------------------------------------------------

///|
/// [check_add_elim_constraint ~primitive_proj ~collapse_sort_variables env
/// sigma record_quality fld_sort]: only adding elimination constraints for
/// primitive projections if the sort poly flag is enabled, for now.
fn rec_check_add_elim_constraint(
  primitive_proj~ : Bool,
  collapse_sort_variables~ : Bool,
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  record_quality : @kernel.Quality,
  fld_sort : @kernel.Sort,
) -> @engine.EvarMap raise {
  if primitive_proj && !collapse_sort_variables {
    let fld_quality = @engine.ESorts::quality(sigma, fld_sort)
    if sigma.elim_graph().eliminates_to(record_quality, fld_quality) {
      sigma
    } else {
      sigma.set_elim_to(record_quality, fld_quality)
    }
  } else {
    sigma
  }
}

///|
/// [interp_fields_evars ~primitive_proj ~poly env sigma ~ninds ~nparams
/// record_sort impls_env nots l]: returns the implicit arguments and
/// locations of the fields (last field first) and the fields as a rel
/// context.
fn rec_interp_fields_evars(
  primitive_proj~ : Bool,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ninds~ : Int32,
  nparams~ : Int32,
  record_sort : @kernel.Sort,
  impls_env : @interp.InternalizationEnv,
  nots : @list.List[@list.List[NotationInterpretationDecl]],
  l : @list.List[LocalDeclExpr],
) -> (
  @engine.EvarMap,
  (
    @list.List[@interp.ManualImplicits],
    @list.List[@lib.Loc?],
    @kernel.RelContext,
  ),
) raise {
  let record_quality = @engine.ESorts::quality(sigma, record_sort)
  let nots = nots.to_array()
  let l = l.to_array()
  if nots.length() != l.length() {
    abort("Record.interp_fields_evars: List.fold_left2")
  }
  let mut env1 = env
  let mut sigma = sigma
  let mut uimpls : @list.List[@interp.ManualImplicits] = @list.List([])
  let mut locs : @list.List[@lib.Loc?] = @list.List([])
  let mut params : @list.List[@kernel.RelDecl] = @list.List([])
  let mut impls_env = impls_env
  for k in 0..<l.length() {
    let no = nots[k]
    let env = env1
    let (sigma1, (i, b, t), impl_, loc) = match l[k] {
      AssumExpr({ v: id, loc, }, bl, t) => {
        // Temporary compatibility with the type-classes heuristics
        // which are applied after the interpretation of bl and
        // before the one of t otherwise (see #13166)
        let t = if bl.is_empty() { t } else { @interp.mk_cprod_n(bl, t) }
        let (sigma, t, impl_) = interp_assumption(
          program_mode=false,
          poly~,
          env,
          sigma,
          impls_env,
          @list.List([]),
          t,
        )
        let fld_sort = @pretyping.get_sort_of(env, sigma, t)
        let sigma = rec_check_add_elim_constraint(
          primitive_proj~,
          collapse_sort_variables=poly.collapse_sort_variables(),
          env,
          sigma,
          record_quality,
          fld_sort,
        )
        (sigma, (id, None, t), impl_, loc)
      }
      DefExpr({ v: id, loc, }, bl, b, t) => {
        let (sigma, (b, t), impl_) = interp_definition(
          program_mode=false,
          poly~,
          env,
          sigma,
          impls_env,
          bl,
          None,
          b,
          t,
        )
        let t = match t {
          Some(t) => t
          None => @pretyping.get_type_of(env, sigma, b)
        }
        (sigma, (id, Some(b), t), impl_, loc)
      }
    }
    sigma = sigma1
    let r = @pretyping.relevance_of_type(env, sigma, t)
    impls_env = match i {
      Anonymous => impls_env
      Name(id) =>
        impls_env.insert(
          id,
          @interp.compute_internalization_data(
            env,
            sigma,
            id,
            RefMethod,
            t,
            impl_,
          ),
        )
    }
    let d : @kernel.RelDecl = match b {
      None => LocalAssum({ name: i, relevance: r, }, t)
      Some(b) => LocalDef({ name: i, relevance: r, }, b, t)
    }
    for n in no {
      set_notation_for_interpretation(env, impls_env, n)
    }
    env1 = @engine.push_rel(d, env)
    uimpls = uimpls.prepend(impl_)
    locs = locs.prepend(loc)
    params = params.prepend(d)
  }
  let newfs : @kernel.RelContext = { decls: params, }
  // [Context.Rel.fold_outside]: from the outermost field
  let mut env2 = env
  let mut k = 0
  for f in params.rev() {
    let f1 = (sigma : @engine.EvarMap, c : @kernel.Constr) => {
      maybe_unify_params_in(env2, sigma, ninds~, nparams~, binders=k, c)
    }
    sigma = match f {
      LocalAssum(_, t) => f1(sigma, t)
      LocalDef(_, v, t) => f1(f1(sigma, v), t)
    }
    env2 = @engine.push_rel(f, env2)
    k = k + 1
  }
  (sigma, (uimpls, locs, newfs))
}

///|
/// [check_anonymous_type ind]
fn rec_check_anonymous_type(ind : @interp.ConstrExpr) -> Bool {
  match ind.v {
    CSort(s) => @interp.sort_expr_eq(@interp.expr_type_sort, s)
    _ => false
  }
}

///|
/// [error_parameters_must_be_named bk name]
fn rec_error_parameters_must_be_named(
  bk : @interp.BinderKind,
  lname : Lname,
) -> Unit raise {
  match (bk, lname.v) {
    (Default(_), Anonymous) =>
      @lib.user_err(
        loc?=lname.loc,
        @lib.str("Record parameters must be named."),
      )
    _ => ()
  }
}

///|
/// [check_parameters_must_be_named]
fn rec_check_parameters_must_be_named(
  b : @interp.LocalBinderExpr,
) -> Unit raise {
  match b {
    CLocalDef(b, _, _, _) =>
      rec_error_parameters_must_be_named(@interp.default_binder_kind, b)
    CLocalAssum(ls, _, bk, _ce) =>
      for l in ls {
        rec_error_parameters_must_be_named(bk, l)
      }
    CLocalPattern(p) =>
      @lib.Loc::raise_with_loc(
        @gramlib.ParseError(
          "pattern with quote not allowed in record parameters",
        ),
        loc?=p.loc,
      )
  }
}

///|
/// [DataI.t]: the information used in record interpretation, a strict
/// subset of [Ast.t].
priv struct RecDataI {
  name : @lib.CAst[String]
  constructor_name : String
  /// declared sort for the record
  arity : @interp.ConstrExpr?
  /// notations for fields
  nots : @list.List[@list.List[NotationInterpretationDecl]]
  fs : @list.List[LocalDeclExpr]
  default_inhabitant_id : String?
}

///|
/// [is_sort_variable sigma s]: is [s] a single local level (type or
/// qsort)? If so return it.
fn rec_is_sort_variable(
  sigma : @engine.EvarMap,
  s : @kernel.Sort,
) -> @kernel.Level? {
  match @engine.ESorts::kind(sigma, s) {
    SProp | Prop | Set => None
    Type(u) | GSort(_, u) | VSort(_, u) =>
      match u.level() {
        None => None
        Some(l) =>
          if sigma.universe_context_set().levels.contains(l) {
            Some(l)
          } else {
            None
          }
      }
  }
}

///|
/// [build_type_telescope ~unconstrained_sorts newps env0 sigma data]
fn rec_build_type_telescope(
  unconstrained_sorts~ : Bool,
  newps : @kernel.RelContext,
  env0 : @kernel.Env,
  sigma : @engine.EvarMap,
  data : RecDataI,
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Sort)) raise {
  match data.arity {
    None => {
      let (sigma, s) = sigma.new_sort_variable(@engine.univ_flexible_alg)
      (sigma, (Sort(s), s))
    }
    Some({ v: CSort(s), loc, }) if @interp.sort_expr_eq(
        @interp.expr_type_sort, s,
      ) => {
      // special case: the user wrote ": Type". We want to allow it to
      // become algebraic (and Prop but that may change in the future)
      let (sigma, s) = sigma.new_sort_variable(loc?, @engine.univ_flexible_alg)
      (sigma, (Sort(s), s))
    }
    Some(t) => {
      let env = env0.push_rel_context(newps)
      let impls = @interp.empty_internalization_env
      let (sigma, s) = {
        let t = @interp.intern_gen(IsType, env, sigma, t, impls~)
        let t = match
          ComInductiveInternal::make_anonymous_conclusion_flexible(t) {
          Some(t) => t
          None => t
        }
        let flags : @pretyping.InferenceFlags = {
          ..@pretyping.all_no_fail_flags,
          program_mode: false,
          unconstrained_sorts,
        }
        @pretyping.understand_tcc(flags~, env, sigma, expected_type=IsType, t)
      }
      let sred = @pretyping.whd_allnolet(env, sigma, s)
      match @engine.kind(sigma, sred) {
        Sort(s1) => (sigma, (s, s1))
        _ =>
          @lib.user_err(loc?=@interp.constr_loc(t), @lib.str("Sort expected."))
      }
    }
  }
}

///|
/// [DefClassEntry.t]
priv struct RecDefClassEntry {
  univs : @engine.NamedUniversesEntry
  name : @lib.CAst[String]
  projname : @lib.CAst[String]
  params : @kernel.RelContext
  sort : @kernel.Sort
  /// NB: typ is convertible to sort
  typ : @kernel.Constr
  projtyp : @kernel.Constr
  inhabitant_id : String
  impls : @interp.ManualImplicits
  projimpls : @interp.ManualImplicits
}

///|
/// [RecordEntry.one_ind_info]
pub(all) struct RecordOneIndInfo {
  /// inhabitant_id not redundant with the entry in non prim record case
  inhabitant_id : String
  default_dep_elim : DefaultDepElim
  /// implfs includes the param and principal argument info
  implfs : @list.List[@interp.ManualImplicits]
  fieldlocs : @list.List[@lib.Loc?]
}

///|
/// [RecordEntry.make_ind_infos id elims implfs fieldlocs]
fn rec_make_ind_infos(
  id : String,
  elims : DefaultDepElim,
  implfs : @list.List[@interp.ManualImplicits],
  fieldlocs : @list.List[@lib.Loc?],
) -> RecordOneIndInfo {
  { inhabitant_id: id, default_dep_elim: elims, implfs, fieldlocs, }
}

///|
/// [RecordEntry.t]
pub(all) struct RecordEntry {
  global_univs : @kernel.ContextSet
  ubinders : @engine.NamedUniversesEntry
  mie : @kernel.MutualInductiveEntry
  ind_infos : @list.List[RecordOneIndInfo]
  param_impls : @interp.ManualImplicits
}

///|
/// [defclass_or_record]
priv enum RecDefclassOrRecord {
  RecDefclassEntry(RecDefClassEntry)
  RecRecordEntry(RecordEntry)
}

///|
/// [def_class_levels ~def ~env_ar_params sigma aritysorts ctors]: we
/// currently don't check that defclasses are nonrecursive until we try to
/// declare the definition in the kernel so we do need [env_ar_params]
/// (instead of [env_params]) to avoid unbound rel anomalies.
fn rec_def_class_levels(
  def~ : Bool,
  env_ar_params~ : @kernel.Env,
  sigma : @engine.EvarMap,
  aritysorts : @list.List[@kernel.Sort],
  ctors : @list.List[@kernel.RelContext],
) -> (@engine.EvarMap, @kernel.Sort, @kernel.Constr) raise {
  ignore(def)
  let (s, ctor) = match (aritysorts, ctors) {
    (More(s, tail=Empty), More(ctor, tail=Empty)) =>
      match ctor.decls {
        More(LocalAssum(_na, t), tail=Empty) => (s, t)
        _ => abort("Record.def_class_levels: assert false")
      }
    _ =>
      @lib.user_err(@lib.str("Mutual definitional classes are not supported."))
  }
  let ctor_sort = @pretyping.get_sort_of(env_ar_params, sigma, ctor)
  let is_prop_ctor = @engine.ESorts::is_prop(sigma, ctor_sort)
  let sigma = sigma.set_leq_sort(ctor_sort, s)
  let flexible = match rec_is_sort_variable(sigma, s) {
    None => false
    Some(l) => sigma.is_flexible_level(l)
  }
  if flexible && is_prop_ctor {
    // We assume that the level in aritysort is not constrained
    // and clear it, if it is flexible
    let sigma = sigma.set_eq_sort(@engine.ESorts::set(), s)
    (sigma, @engine.ESorts::prop(), ctor)
  } else {
    (sigma, s, ctor)
  }
}

///|
/// [Term.decompose_lambda_decls]
fn rec_decompose_lambda_decls(
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) {
  let mut l : @list.List[@kernel.RelDecl] = @list.List([])
  let mut c = c
  while true {
    match c {
      Lambda(x, t, b) => {
        l = l.prepend(LocalAssum(x, t))
        c = b
      }
      LetIn(x, b, t, body) => {
        l = l.prepend(LocalDef(x, b, t))
        c = body
      }
      Cast(c1, _, _) => c = c1
      _ => break
    }
  }
  ({ decls: l, }, c)
}

///|
/// [finalize_def_class ~poly env sigma ~params ~sort ~projtyp]
fn rec_finalize_def_class(
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  params~ : @kernel.RelContext,
  sort~ : @kernel.Sort,
  projtyp~ : @kernel.Constr,
) -> (
  @engine.EvarMap,
  @kernel.RelContext,
  @kernel.Sort,
  @kernel.Constr,
  @kernel.Constr,
) raise {
  let (sigma, (params, sort, typ, projtyp)) = @engine.finalize(
    abort_on_undefined_evars=false,
    poly~,
    sigma,
    nf => {
      let typ = @kernel.it_mk_prod_or_letin(Sort(sort), params)
      let typ = nf(typ)
      // we know the context is exactly the params because we built typ
      // from mkSort
      let (params, typ) = @kernel.decompose_prod_decls(typ)
      let projtyp = nf(projtyp)
      let sort = match nf(Sort(sort)) {
        Sort(s) => s
        _ => abort("Record.finalize_def_class: destSort")
      }
      (params, sort, typ, projtyp)
    },
  )
  let ce = (t : @kernel.Constr) => @pretyping.check_evars(env, sigma, t)
  // no need to check evars in typ which is guaranteed to be a sort
  for d in params.decls {
    match d {
      LocalAssum(_, t) => ce(t)
      LocalDef(_, v, t) => {
        ce(v)
        ce(t)
      }
    }
  }
  ce(projtyp)
  if !@kernel.closedn(params.length(), projtyp) {
    @lib.user_err(@lib.str("Definitional classes cannot be recursive."))
  }
  (sigma, params, sort, typ, projtyp)
}

///|
/// [adjust_field_implicits ~isclass (params,param_impls) impls]
fn rec_adjust_field_implicits(
  isclass~ : Bool,
  params : @kernel.RelContext,
  param_impls : @interp.ManualImplicits,
  impls : @interp.ManualImplicits,
) -> @interp.ManualImplicits {
  let main_arg : (@kernel.Name, Bool)? = if isclass {
    Some((Anonymous, true))
  } else {
    None
  }
  let param_impls = if isclass {
    let l : Array[@lib.CAst[(@kernel.Name, Bool)?]] = []
    for d in params.decls {
      match d {
        LocalDef(_) => ()
        LocalAssum(_) => l.push(@lib.CAst::make(Some((d.name(), true))))
      }
    }
    @list.List::from_iter(l.iter()).rev()
  } else {
    param_impls
  }
  param_impls.concat(impls.prepend(@lib.CAst::make(main_arg)))
}

///|
/// [kind_class]
#derive(Eq)
priv enum RecKindClass {
  NotClass
  RecordClass
  DefClass
}

///|
/// [inhabitant_id ~isclass bound_names ind data]
fn[I] rec_inhabitant_id(
  isclass~ : Bool,
  bound_names : (I) -> @sorted_set.SortedSet[String],
  ind : I,
  data : RecDataI,
) -> String {
  match data.default_inhabitant_id {
    Some(id) => id
    None => {
      let canonical_inhabitant_id = canonical_inhabitant_id(
        isclass~,
        data.name.v,
      )
      // In the type of every projection, the record is bound to a variable
      // named using the first character of the record type. We rename it
      // to avoid collisions with names already used in the field types.
      @engine.next_ident_away(canonical_inhabitant_id, bound_names(ind))
    }
  }
}

///|
/// [fix_entry_record ~isclass ~primitive_proj records mie]
fn rec_fix_entry_record(
  isclass~ : Bool,
  primitive_proj~ : Bool,
  records : @list.List[RecDataI],
  mie : @kernel.MutualInductiveEntry,
) -> (@list.List[String], @kernel.MutualInductiveEntry) {
  let records = records.to_array()
  if records.length() != mie.mind_entry_inds.length() {
    abort("Record.fix_entry_record: List.map2")
  }
  let ids = mie.mind_entry_inds.mapi((k, ind) => {
    rec_inhabitant_id(isclass~, rec_bound_names_ind_entry, ind, records[k])
  })
  if !primitive_proj {
    (
      @list.List::from_iter(ids.iter()),
      { ..mie, mind_entry_record: Some(None), },
    )
  } else {
    (
      @list.List::from_iter(ids.iter()),
      { ..mie, mind_entry_record: Some(Some(ids)), },
    )
  }
}

///|
/// [typecheck_params_and_fields ~kind ~flags ~primitive_proj udecl params
/// records]
fn rec_typecheck_params_and_fields(
  kind~ : RecKindClass,
  flags~ : ComInductiveFlags,
  primitive_proj~ : Bool,
  udecl : @interp.CumulUnivDeclExpr?,
  params : @list.List[@interp.LocalBinderExpr],
  records : @list.List[RecDataI],
) -> RecDefclassOrRecord raise {
  let def = kind == DefClass
  let isclass = kind != NotClass
  let env0 = @library.Global::env()
  // Special case elaboration for template-polymorphic inductives, lower
  // bound on introduced universes is Prop so that we do not miss any
  // Set <= i constraint for universes that might actually be instantiated
  // with Prop.
  let is_template = records.any(r => {
    match r.arity {
      None => true
      Some(a) => rec_check_anonymous_type(a)
    }
  })
  let unconstrained_sorts = !flags.poly.univ_poly() && !def && is_template
  let (sigma, udecl, variances) = @interp.interp_cumul_univ_decl_opt(
    env0, udecl,
  )
  for p in params {
    rec_check_parameters_must_be_named(p)
  }
  let (sigma, (impls_env, ((_env1, params), impls, _paramlocs))) = @interp.interp_context_evars(
    program_mode=false,
    unconstrained_sorts~,
    poly=flags.poly,
    env0,
    sigma,
    params,
  )
  let mut sigma = sigma
  let typs_arr : Array[(@kernel.Constr, @kernel.Sort)] = []
  for r in records {
    let (sigma1, t) = rec_build_type_telescope(
      unconstrained_sorts~,
      params,
      env0,
      sigma,
      r,
    )
    sigma = sigma1
    typs_arr.push(t)
  }
  let typs = @list.List::from_iter(typs_arr.iter().map(p => p.0))
  let aritysorts = @list.List::from_iter(typs_arr.iter().map(p => p.1))
  let arities = typs.map(typ => @kernel.it_mk_prod_or_letin(typ, params))
  let relevances = aritysorts.map(s => @engine.ESorts::relevance_of_sort(s))
  let env_ar = {
    let mut accu = env0
    for k, r in records.to_array() {
      let arity = arities.nth(k).unwrap()
      let rel = relevances.nth(k).unwrap()
      accu = @engine.push_rel(
        LocalAssum({ name: Name(r.name.v), relevance: rel, }, arity),
        accu,
      )
    }
    accu
  }
  let env_ar_params = env_ar.push_rel_context(params)
  let impls_env = {
    let ids = records.map(r => r.name.v)
    let impls = arities.map(_ => impls)
    @interp.compute_internalization_env(
      env0,
      sigma,
      impls=impls_env,
      RefInductive,
      ids,
      arities,
      impls,
    )
  }
  let ninds = arities.length()
  let nparams = params.length()
  let fields_arr : Array[
    (
      @list.List[@interp.ManualImplicits],
      @list.List[@lib.Loc?],
      @kernel.RelContext,
    ),
  ] = []
  for k, r in records.to_array() {
    let record_sort = aritysorts.nth(k).unwrap()
    let (sigma1, f) = rec_interp_fields_evars(
      primitive_proj~,
      poly=flags.poly,
      env_ar_params,
      sigma,
      ninds~,
      nparams~,
      record_sort,
      impls_env,
      r.nots,
      r.fs,
    )
    sigma = sigma1
    fields_arr.push(f)
  }
  let field_impls = @list.List::from_iter(fields_arr.iter().map(f => f.0))
  let locs = @list.List::from_iter(fields_arr.iter().map(f => f.1))
  let fields = @list.List::from_iter(fields_arr.iter().map(f => f.2))
  let field_impls = field_impls.map(l => {
    l.map(i => rec_adjust_field_implicits(isclass~, params, impls, i))
  })
  let sigma = @pretyping.solve_remaining_evars(
    @pretyping.all_and_fail_flags, env_ar_params, sigma,
  )
  if def {
    // XXX to fix: if we enter [Class Foo : typ := Bar : nat.], [typ] will
    // get unfolded here
    let (sigma, sort, projtyp) = rec_def_class_levels(
      def~,
      env_ar_params~,
      sigma,
      aritysorts,
      fields,
    )
    // named and rel context in the env don't matter here (they will be
    // replaced by the ones of the unsolved evars in the error message
    // which is the env's only use)
    let (sigma, params, sort, typ, projtyp) = rec_finalize_def_class(
      poly=flags.poly,
      env_ar_params,
      sigma,
      params~,
      sort~,
      projtyp~,
    )
    let (name, projname) = match records {
      More(
        { name, fs: More(AssumExpr(projname, _, _), tail=Empty), .. },
        tail=Empty,
      ) => (name, projname)
      _ => abort("Record.typecheck_params_and_fields: assert false")
    }
    let projname = projname.map(n => @engine.name_get_id(n))
    let univs = sigma.check_univ_decl(poly=flags.poly, udecl)
    // definitional classes are encoded as 1 constructor with 1 field whose
    // type is the projection type
    let projimpls = match field_impls {
      More(More(x, tail=Empty), tail=Empty) => x
      _ => abort("Record.typecheck_params_and_fields: assert false")
    }
    let inhabitant_id = rec_inhabitant_id(
      isclass~,
      c => rec_add_bound_names_constr(@sorted_set.SortedSet::empty(), c),
      projtyp,
      records.head().unwrap(),
    )
    RecDefclassEntry({
      univs,
      name,
      projname,
      params,
      sort,
      typ,
      projtyp,
      inhabitant_id,
      impls,
      projimpls,
    })
  } else {
    // each inductive has one constructor
    let ninds = arities.length()
    let nparams = params.length()
    let constructors = @list.List::from_iter(
      records
      .to_array()
      .mapi((i, record) => {
        let fields = fields.nth(i).unwrap()
        let nfields = fields.length()
        let ind_args = params.instance(nfields)
        let ind = @kernel.mk_app(Rel(ninds - i + nparams + nfields), ind_args)
        let ctor = @kernel.it_mk_prod_or_letin(ind, fields)
        (@list.List([record.constructor_name]), @list.List([ctor]))
      })
      .iter(),
    )
    let indnames = records.map(x => x.name.v)
    let arities_explicit = records.map(x => x.arity is Some(_))
    let template_syntax = typs.map(typ => {
      if @engine.is_arity_e(sigma, typ) {
        SyntaxAllowsTemplatePoly
      } else {
        SyntaxNoTemplatePoly
      }
    })
    let env_ar = env_ar_params.pop_rel_context(nparams)
    let (default_dep_elim, mie, ubinders, global_univs) = interp_mutual_inductive_constr(
      sigma~,
      flags~,
      udecl~,
      variances~,
      ctx_params=params,
      indnames~,
      arities_explicit~,
      arities=typs,
      constructors~,
      template_syntax~,
      env_ar~,
      private_ind=false,
    )
    let (ids, mie) = rec_fix_entry_record(
      isclass~,
      primitive_proj~,
      records,
      mie,
    )
    let ids = ids.to_array()
    let default_dep_elim = default_dep_elim.to_array()
    let field_impls = field_impls.to_array()
    let locs = locs.to_array()
    if ids.length() != default_dep_elim.length() ||
      ids.length() != field_impls.length() ||
      ids.length() != locs.length() {
      abort("Record.typecheck_params_and_fields: List.map4")
    }
    RecRecordEntry({
      mie,
      global_univs,
      ubinders,
      ind_infos: @list.List::from_iter(
        ids
        .mapi((k, id) => {
          rec_make_ind_infos(id, default_dep_elim[k], field_impls[k], locs[k])
        })
        .iter(),
      ),
      param_impls: impls,
    })
  }
}

// ---------------------------------------------------------------------------
// Record_decl, Ast
// ---------------------------------------------------------------------------

///|
/// [Record_decl.t]: a record is an inductive [mie] with extra metadata.
pub(all) struct RecordDecl {
  entry : RecordEntry
  records : @list.List[RecordData]
  projections_kind : @interp.DefinitionObjectKind
  indlocs : Indlocs
}

///|
/// [Record.Ast.t]
pub(all) struct RecordAst {
  name : @lib.CAst[String]
  is_coercion : CoercionFlag
  binders : @list.List[@interp.LocalBinderExpr]
  cfs : @list.List[
    (LocalDeclExpr, RecordProjectionFlags, @list.List[NotationDeclaration]),
  ]
  idbuild : @lib.CAst[String]
  sort : @interp.ConstrExpr?
  default_inhabitant_id : String?
}

///|
/// [Ast.to_datai]
fn rec_to_datai(r : RecordAst) -> RecDataI raise {
  let fs = r.cfs.map(c => c.0)
  {
    name: r.name,
    constructor_name: r.idbuild.v,
    arity: r.sort,
    nots: r.cfs.map(c => c.2.map(n => prepare_where_notation(n))),
    fs,
    default_inhabitant_id: r.default_inhabitant_id,
  }
}

///|
/// [CList.duplicates Id.equal l]
fn rec_duplicates(l : @list.List[String]) -> @list.List[String] {
  match l {
    Empty => @list.List([])
    More(x, tail=l) => {
      let l1 = rec_duplicates(l)
      if l.contains(x) {
        if l1.contains(x) {
          l1
        } else {
          l1.prepend(x)
        }
      } else {
        l1
      }
    }
  }
}

///|
/// [check_unique_names ~def records]
fn rec_check_unique_names(
  def~ : Bool,
  records : @list.List[RecordAst],
) -> Indlocs raise {
  let extract_name = (
    acc : @list.List[String],
    c : (LocalDeclExpr, RecordProjectionFlags, @list.List[NotationDeclaration]),
  ) => {
    match c.0 {
      AssumExpr({ v: Name(id), .. }, _, _) => acc.prepend(id)
      DefExpr({ v: Name(id), .. }, _, _, _) => acc.prepend(id)
      _ => acc
    }
  }
  let indlocs = records.map(r => (r.name, r.idbuild))
  let fields_names = records.fold(init=@list.List([]), (acc, r) => {
    r.cfs.fold(init=acc, extract_name)
  })
  let allnames = {
    // we don't check the name of the constructor when [def] because
    // definitional class are encoded as 1 constructor of 1 field sharing
    // the same name.
    let indnames = indlocs.flat_map(p => {
      let (x, y) = p
      if def {
        @list.List([x.v])
      } else {
        @list.List([x.v, y.v])
      }
    })
    fields_names.concat(indnames)
  }
  match rec_duplicates(allnames) {
    Empty => indlocs.map(p => (p.0.loc, @list.List([p.1.loc])))
    More(id, ..) =>
      @lib.user_err(
        @lib.str("Two objects have the same name") +
        @lib.spc() +
        @lib.quote(@lib.str(id)) +
        @lib.str("."),
      )
  }
}

///|
/// [kind_class]
fn rec_kind_class(k : InductiveKind) -> RecKindClass {
  match k {
    Class(true) => DefClass
    Class(false) => RecordClass
    Inductive_kw | CoInductive | Variant | Record | Structure => NotClass
  }
}

///|
/// [extract_record_data records]
fn rec_extract_record_data(
  records : @list.List[RecordAst],
) -> (
  @list.List[@interp.LocalBinderExpr],
  @list.List[RecDataI],
  @list.List[RecordData],
) raise {
  let data = records.map(r => rec_to_datai(r))
  let decl_data = records.map(r => {
    let proj_flags = r.cfs.map(c => c.1)
    { is_coercion: r.is_coercion, proj_flags, }
  })
  let ps = match records {
    Empty => @lib.anomaly(@lib.str("Empty record block."))
    More(r, tail=rem) => {
      let eq_local_binders = (
        bl1 : @list.List[@interp.LocalBinderExpr],
        bl2 : @list.List[@interp.LocalBinderExpr],
      ) => {
        bl1.length() == bl2.length() &&
        bl1.zip(bl2).iter().all(p => @interp.local_binder_eq(p.0, p.1))
      }
      match rem.find(r1 => !eq_local_binders(r.binders, r1.binders)) {
        None => r.binders
        Some(r1) =>
          ComInductiveInternal::error_differing_params(
            kind="record",
            (r.name, (r.binders, None)),
            (r1.name, (r1.binders, None)),
          )
      }
    }
  }
  (ps, data, decl_data)
}

///|
/// [pre_process_structure udecl kind ~flags ~primitive_proj records]
fn rec_pre_process_structure(
  udecl : @interp.CumulUnivDeclExpr?,
  kind : InductiveKind,
  flags~ : ComInductiveFlags,
  primitive_proj~ : Bool,
  records : @list.List[RecordAst],
) -> (
  RecDefclassOrRecord,
  @interp.DefinitionObjectKind,
  @list.List[RecordData],
  Indlocs,
) raise {
  let def = kind == Class(true)
  let indlocs = rec_check_unique_names(def~, records)
  let (ps, interp_data, decl_data) = rec_extract_record_data(records)
  // In theory we should be able to use
  // [Notation.with_notation_protection], due to the call to
  // Metasyntax.set_notation_for_interpretation, however something is
  // messing state beyond that.
  let entry = VernacstateSystem::protect(
    _ => {
      rec_typecheck_params_and_fields(
        primitive_proj~,
        kind=rec_kind_class(kind),
        flags~,
        udecl,
        ps,
        interp_data,
      )
    },
    (),
  )
  let projections_kind : @interp.DefinitionObjectKind = match
    rec_kind_class(kind) {
    NotClass => StructureComponent
    _ => Method
  }
  (entry, projections_kind, decl_data, indlocs)
}

///|
/// [interp_structure_core entry ~projections_kind ~indlocs data]
fn rec_interp_structure_core(
  entry : RecordEntry,
  projections_kind~ : @interp.DefinitionObjectKind,
  indlocs~ : Indlocs,
  data : @list.List[RecordData],
) -> RecordDecl {
  { entry, projections_kind, records: data, indlocs, }
}

///|
/// [Record.interp_structure ~flags udecl kind ~primitive_proj records]:
/// [Ast.t list] at the constr level.
pub fn interp_structure(
  flags~ : ComInductiveFlags,
  udecl : @interp.CumulUnivDeclExpr?,
  kind : InductiveKind,
  primitive_proj~ : Bool,
  records : @list.List[RecordAst],
) -> RecordDecl raise {
  guard kind != Class(true) else {
    abort("Record.interp_structure: assert false")
  }
  let (entry, projections_kind, data, indlocs) = rec_pre_process_structure(
    udecl,
    kind,
    flags~,
    primitive_proj~,
    records,
  )
  match entry {
    RecDefclassEntry(_) => abort("Record.interp_structure: assert false")
    RecRecordEntry(entry) =>
      rec_interp_structure_core(entry, projections_kind~, indlocs~, data)
  }
}

// ---------------------------------------------------------------------------
// Declaration
// ---------------------------------------------------------------------------

///|
/// [Declared.t]
priv enum RecDeclared {
  DeclaredDefclass(class_kn~ : @kernel.KerName, proj_kn~ : @kernel.KerName)
  DeclaredRecord(@kernel.KerName)
}

///|
/// [declare_structure ~poly decl ~schemes]: prepares and declares the
/// low-level (mutual) inductive corresponding to [decl], then the
/// corresponding record projections (mainly taken care of by
/// [declare_projections]).
fn rec_declare_structure(
  poly~ : @engine.PolyFlags,
  decl : RecordDecl,
  schemes~ : DeclareSchemes,
) -> (RecDeclared, @list.List[@kernel.GlobRef]) raise {
  let global_univs = match decl.entry.ubinders.0 {
    MonomorphicEntry(_, subst) =>
      @engine.globalize_context_set(subst~, decl.entry.global_univs).0
    PolymorphicEntry(_) => decl.entry.global_univs
  }
  @library.Global::push_context_set(global_univs)
  // XXX no implicit arguments for constructors?
  let impls = @list.List::from_iter(
    Array::make(
      decl.entry.mie.mind_entry_inds.length(),
      (decl.entry.param_impls, @list.List([])),
    ).iter(),
  )
  let default_dep_elim = decl.entry.ind_infos.map(x => x.default_dep_elim)
  let kn = declare_mutual_inductive_with_eliminations(
    decl.entry.mie,
    decl.entry.ubinders,
    impls,
    poly~,
    indlocs=decl.indlocs,
    default_dep_elim~,
    schemes~,
  )
  let ind_infos = decl.entry.ind_infos.to_array()
  let records = decl.records.to_array()
  if ind_infos.length() != records.length() {
    abort("Record.declare_structure: List.combine")
  }
  let inds : Array[@kernel.GlobRef] = []
  for i in 0..<ind_infos.length() {
    let { inhabitant_id, implfs, fieldlocs, .. } = ind_infos[i]
    let { is_coercion, proj_flags, } = records[i]
    let rsp : @kernel.Inductive = { mind: kn, idx: i, } // This is ind path of idstruc
    let cstr : @kernel.Constructor = { ind: rsp, idx: 1, }
    let kind = decl.projections_kind
    let projections = rec_declare_projections(
      rsp,
      kind~,
      inhabitant_id~,
      proj_flags,
      fieldlocs~,
      implfs,
    )
    let build = @kernel.GlobRef::ConstructRef(cstr)
    match is_coercion {
      NoCoercion => ()
      AddCoercion => try_add_new_coercion(build, local_=false, reversible=false)
    }
    let struc = @pretyping.Structure::make(
      @library.Global::env(),
      rsp,
      projections,
    )
    rec_declare_structure_entry(struc)
    inds.push(IndRef(rsp))
  }
  (DeclaredRecord(kn), @list.List::from_iter(inds.iter()))
}

///|
/// [declare_class_constant entry data]: declare definitional class
/// (typeclasses that are not record). [data.is_coercion] must be
/// [NoCoercion] and [data.proj_flags] must have exactly 1 element.
fn rec_declare_class_constant(
  entry : RecDefClassEntry,
  data : RecordData,
) -> (RecDeclared, @list.List[@kernel.GlobRef]) raise {
  let {
    univs,
    name,
    projname,
    params,
    sort,
    typ,
    projtyp,
    inhabitant_id,
    impls,
    projimpls,
  } = entry
  let { is_coercion, proj_flags, } = data
  let proj_flags = match proj_flags {
    More(x, tail=Empty) => x
    _ => abort("Record.declare_class_constant: assert false")
  }
  // should be ensured by caller
  match is_coercion {
    NoCoercion => ()
    AddCoercion => abort("Record.declare_class_constant: assert false")
  }
  let class_body = @kernel.it_mk_lambda_or_letin(projtyp, params)
  let class_type = @kernel.it_mk_prod_or_letin(typ, params)
  let class_entry = definition_entry(types=class_type, univs~, class_body)
  let cst = declare_constant(
    loc?=name.loc,
    name=name.v,
    DefinitionEntry(class_entry),
    kind=IsDefinition(Definition),
  )
  let (inst, univs) : (@kernel.Instance, @engine.NamedUniversesEntry) = match
    univs {
    (MonomorphicEntry(_, subst), ubinders) =>
      // the universes are declared with the class, the projection shares
      // them
      (
        @kernel.empty_instance,
        (MonomorphicEntry(@kernel.empty_context_set, subst), ubinders),
      )
    (PolymorphicEntry(uctx), _) => (uctx.instance, univs)
  }
  let binder : @kernel.BinderAnnot = {
    name: Name(inhabitant_id),
    relevance: sort.relevance(),
  }
  let inst_type = @kernel.mk_app(Const(cst, inst), params.instance(0))
  let proj_type = @kernel.it_mk_prod_or_letin(
    Prod(binder, inst_type, @kernel.lift(1, projtyp)),
    params,
  )
  let proj_body = @kernel.it_mk_lambda_or_letin(
    Lambda(binder, inst_type, Rel(1)),
    params,
  )
  let proj_entry = definition_entry(types=proj_type, univs~, proj_body)
  let proj_cst = declare_constant(
    loc?=projname.loc,
    name=projname.v,
    DefinitionEntry(proj_entry),
    kind=IsDefinition(Definition),
  )
  let cref = @kernel.GlobRef::ConstRef(cst)
  @interp.declare_manual_implicits(false, cref, impls)
  @interp.declare_manual_implicits(false, ConstRef(proj_cst), projimpls)
  set_typeclass_transparency(
    locality=SuperGlobal,
    @list.List([EvalConstRef(cst)]),
    false,
  )
  rec_declare_proj_coercion_instance(flags=proj_flags, ConstRef(proj_cst), cref)
  (DeclaredDefclass(class_kn=cst, proj_kn=proj_cst), @list.List([cref]))
}

///|
/// [set_class_mode ref mode ctx]
fn rec_set_class_mode(
  ref_ : @kernel.GlobRef,
  mode : @list.List[@tactics.HintMode]?,
  ctx : @kernel.RelContext,
) -> Unit raise {
  let modes = match mode {
    Some(m) => Some(m)
    None => {
      let ctxl = ctx.nhyps()
      let def = (rec_typeclasses_default_mode.get)()
      let mode = match def {
        ModeOutput => None
        ModeFrozen | ModeInput | ModeNoHeadEvar =>
          Some(@list.List::from_iter(Array::make(ctxl, def).iter()))
      }
      let wm = @list.List::from_iter(Array::make(ctxl, def).iter())
      warn_default_mode.warn((ref_, wm))
      mode
    }
  }
  match modes {
    None => ()
    Some(modes) => set_typeclass_mode(locality=SuperGlobal, ref_, modes)
  }
}

///|
/// [declare_class ?mode declared]: declares the typeclass information for
/// a [Class] declaration. NB: [Class] syntax does not allow [with].
fn rec_declare_class(
  mode? : @list.List[@tactics.HintMode],
  declared : RecDeclared,
) -> Unit raise {
  let env = @library.Global::env()
  let (impl_, univs, params, fields, projs) : (
    @kernel.GlobRef,
    @kernel.AbstractContext,
    @kernel.RelContext,
    @kernel.RelContext,
    @list.List[@pretyping.ClassMethod],
  ) = match declared {
    DeclaredDefclass(class_kn~, proj_kn~) => {
      let class_cb = env.lookup_constant(class_kn)
      let proj_cb = env.lookup_constant(proj_kn)
      let univs = @kernel.constant_polymorphic_context(class_cb)
      let class_body = match class_cb.const_body {
        Def(c) => c
        Undef(_) | OpaqueDef(_) | Primitive(_) | Symbol(_) =>
          abort("Record.declare_class: assert false")
      }
      let (params, field) = rec_decompose_lambda_decls(class_body)
      let fname = @kernel.Name::Name(proj_kn.label)
      let frelevance = proj_cb.const_relevance
      let fields : @kernel.RelContext = {
        decls: @list.List([
          LocalAssum({ name: fname, relevance: frelevance, }, field),
        ]),
      }
      let proj : @pretyping.ClassMethod = {
        meth_name: fname,
        meth_const: Some(proj_kn),
      }
      (ConstRef(class_kn), univs, params, fields, @list.List([proj]))
    }
    DeclaredRecord(mind) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env, { mind, idx: 0, })
      let univs = @kernel.inductive_polymorphic_context(mib)
      let (ctor_args, _) = mip.mind_nf_lc[0]
      let fields = ctor_args.firstn(mip.mind_consnrealdecls[0])
      let found = match
        @pretyping.Structure::find_projections(env, { mind, idx: 0, }) {
        Some(l) => l
        None => raise @library.NotFound
      }
      let rfields = fields.decls.rev()
      if rfields.length() != found.length() {
        abort("Record.declare_class: List.map2")
      }
      let projs = rfields
        .zip(found)
        .map(p => {
          let (decl, kn) = p
          @pretyping.ClassMethod::{ meth_name: decl.name(), meth_const: kn, }
        })
      (IndRef({ mind, idx: 0, }), univs, mib.mind_params_ctxt, fields, projs)
    }
  }
  let k : @pretyping.Typeclass = {
    cl_univs: univs,
    cl_impl: impl_,
    cl_strict: (rec_typeclasses_strict.get)(),
    cl_unique: (rec_typeclasses_unique.get)(),
    cl_context: params,
    cl_trivial: fields.decls.is_empty(),
    cl_props: fields,
    cl_projs: projs,
  }
  add_class(mode?, k)
  rec_set_class_mode(impl_, mode, params)
}

///|
/// [add_constant_class cst]
fn rec_add_constant_class(cst : @kernel.KerName) -> Unit raise {
  let env = @library.Global::env()
  let (ty, univs) = @kernel.type_of_global_in_context(env, ConstRef(cst))
  let r = env.lookup_constant(cst).const_relevance
  let (ctx, _) = @kernel.decompose_prod_decls(ty)
  let args = ctx.instance(0)
  let t = @kernel.mk_app(
    Const(cst, @kernel.make_abstract_instance(univs)),
    args,
  )
  let tc : @pretyping.Typeclass = {
    cl_univs: univs,
    cl_impl: ConstRef(cst),
    cl_context: ctx,
    cl_trivial: false,
    cl_props: {
      decls: @list.List([LocalAssum({ name: Anonymous, relevance: r, }, t)]),
    },
    cl_projs: @list.List([]),
    cl_strict: (rec_typeclasses_strict.get)(),
    cl_unique: (rec_typeclasses_unique.get)(),
  }
  add_class(tc)
  set_typeclass_transparency(
    locality=SuperGlobal,
    @list.List([EvalConstRef(cst)]),
    false,
  )
}

///|
/// [add_inductive_class ind]
fn rec_add_inductive_class(ind : @kernel.Inductive) -> Unit raise {
  let env = @library.Global::env()
  let (mind, oneind) = @kernel.lookup_mind_specif(env, ind)
  let ctx = oneind.mind_arity_ctxt
  let univs = @kernel.inductive_polymorphic_context(mind)
  let (props, projs) : (@kernel.RelContext, @list.List[@pretyping.ClassMethod]) = match
    @pretyping.Structure::find(env, ind) {
    None => {
      let r = oneind.mind_relevance
      let args = ctx.instance(0)
      let ty = @kernel.mk_app(
        Ind(ind, @kernel.make_abstract_instance(univs)),
        args,
      )
      (
        {
          decls: @list.List([LocalAssum({ name: Anonymous, relevance: r, }, ty)]),
        },
        @list.List([]),
      )
    }
    Some(s) => {
      let (props, _) = oneind.mind_nf_lc[0]
      let props = props.firstn(oneind.mind_consnrealdecls[0])
      let projs = s.projections.map(p => @pretyping.ClassMethod::{
        meth_name: p.proj_name,
        meth_const: p.proj_body,
      })
      (props, projs)
    }
  }
  let k : @pretyping.Typeclass = {
    cl_univs: univs,
    cl_impl: IndRef(ind),
    cl_context: ctx,
    cl_trivial: false,
    cl_props: props,
    cl_projs: projs,
    cl_strict: (rec_typeclasses_strict.get)(),
    cl_unique: (rec_typeclasses_unique.get)(),
  }
  add_class(k)
}

///|
/// [warn_already_existing_class]
let rec_warn_already_existing_class : @lib.WarnMsg[@kernel.GlobRef] = @lib.CWarnings::create(
  name="already-existing-class",
  category=@lib.CoreCategories::automation(),
  g => {
    let pr = @printing.pr_global(g) catch {
      _ => abort("Record: already-existing-class: Not_found")
    }
    pr + @lib.str(" is already declared as a typeclass.")
  },
)

///|
/// [Record.declare_existing_class g]: [Existing Class g].
pub fn declare_existing_class(g : @kernel.GlobRef) -> Unit raise {
  if @pretyping.is_class(@library.Global::env(), g) {
    rec_warn_already_existing_class.warn(g)
  } else {
    match g {
      ConstRef(x) => rec_add_constant_class(x)
      IndRef(x) => rec_add_inductive_class(x)
      _ =>
        @lib.user_err(
          @lib.str(
            "Unsupported class type, only constants and inductives are allowed.",
          ),
        )
    }
  }
}

///|
/// [Record.definition_structure ~flags udecl kind ~primitive_proj records]:
/// declares the records (or the definitional class) of [records]; the
/// fields and parameters are interpreted, the inductive type (or constant)
/// declared together with the projections, and the type class information
/// when [kind] is a class.
pub fn definition_structure(
  flags~ : ComInductiveFlags,
  udecl : @interp.CumulUnivDeclExpr?,
  kind : InductiveKind,
  primitive_proj~ : Bool,
  records : @list.List[RecordAst],
) -> @list.List[@kernel.GlobRef] raise {
  let (entry, projections_kind, data, indlocs) = rec_pre_process_structure(
    udecl,
    kind,
    flags~,
    primitive_proj~,
    records,
  )
  let (declared, inds) = match entry {
    RecDefclassEntry(entry) => {
      let data = match data {
        More(x, tail=Empty) => x
        _ => abort("Record.definition_structure: assert false")
      }
      rec_declare_class_constant(entry, data)
    }
    RecRecordEntry(entry) => {
      let structure = rec_interp_structure_core(
        entry,
        projections_kind~,
        indlocs~,
        data,
      )
      rec_declare_structure(poly=flags.poly, structure, schemes=flags.schemes)
    }
  }
  if rec_kind_class(kind) != NotClass {
    rec_declare_class(mode?=flags.mode, declared)
  }
  inds
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(rec_warn_already_existing_class)
}
