// Port of vernac/comInductive.ml (+ comInductive.mli), first part: the
// interpretation of the arities and constructors of a mutual inductive
// block, the computation of its universe levels (lowering to Prop,
// template polymorphism) and of its universe entry. The second part
// (com_inductive_part2.mbt) builds the inductive entry, interprets the
// parameters, and holds the entry points of the Inductive/CoInductive
// commands ([do_mutual_inductive], [interp_mutual_inductive]),
// [make_cases] and [Internal].
//
// Names: [flags] is [ComInductiveFlags]; [Mind_decl.t] is [MindDecl];
// [uniform_inductive_flag] is [UniformInductiveFlag];
// [syntax_allows_template_poly] is [SyntaxAllowsTemplatePoly] (with the
// constructors [SyntaxAllowsTemplatePoly] and [SyntaxNoTemplatePoly]); the
// submodule [Internal] is the namespace [ComInductiveInternal::]. The
// exception [DifferingParams] (not exported upstream) is the
// package-private suberror [DifferingParams], with its printer registered
// in [fn init]. Private helpers carry the prefix [cind_].
//
// Deviations:
// - EConstr terms are kernel [Constr]s (as everywhere in src/engine):
//   [EConstr.Vars.lift]/[liftn]/[substl]/[substnl] are the kernel ones, and
//   [EConstr.to_constr sigma c] is the evar-normalisation
//   [@engine.to_constr].
// - The local exception [Same] of [check_all_names_different] is an
//   [Option] (it cannot escape).
// - [let+] on [result] is written with explicit matches; the [Error]
//   messages are [String]s as upstream.
// - [CVars.subst_univs_level_context] is the private helper
//   [cind_subst_univs_level_context] (same definition).
// - [assert false]s and [List.combine3]/[map2]/[map3]/[fold_left2_map]
//   on lists of different lengths abort.
// - The printer of [DifferingParams] returns [None] (the next printer is
//   tried, as [CErrors.print] does when a printer raises) if printing the
//   binders fails.

///|
/// [ComInductive.flags]
pub(all) struct ComInductiveFlags {
  poly : @engine.PolyFlags
  template : Bool?
  finite : @kernel.RecursivityKind
  mode : @list.List[@tactics.HintMode]?
  schemes : DeclareSchemes
}

///|
/// Namespace of [ComInductive.Internal] (internal API, exported for
/// Record).
pub enum ComInductiveInternal {}

// 3b| Mutual inductive definitions

///|
let cind_warn_auto_template : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="auto-template",
  default=Disabled,
  id => {
    @lib.strbrk("Automatically declaring ") +
    @lib.str(id) +
    @lib.strbrk(" as template polymorphic. Use attributes or ") +
    @lib.strbrk("disable Auto Template Polymorphism to avoid this warning.")
  },
)

///|
/// Option "Auto Template Polymorphism".
let cind_auto_template : Ref[Bool] = Ref(true)

///|
fn init {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Auto", "Template", "Polymorphism"],
    optread: () => cind_auto_template.val,
    optwrite: b => cind_auto_template.val = b,
  }) catch {
    e =>
      abort(
        "ComInductive: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
fn cind_should_auto_template(id : String, would_auto : Bool) -> Bool raise {
  let b = cind_auto_template.val && would_auto
  if b {
    cind_warn_auto_template.warn(id)
  }
  b
}

///|
fn cind_push_types(
  env : @kernel.Env,
  idl : @list.List[String],
  rl : @list.List[@kernel.Relevance],
  tl : @list.List[@kernel.Constr],
) -> @kernel.Env {
  let ids = idl.to_array()
  let rs = rl.to_array()
  let ts = tl.to_array()
  if ids.length() != rs.length() || ids.length() != ts.length() {
    abort("ComInductive.push_types: List.fold_left3")
  }
  let mut env = env
  for i, id in ids {
    env = @engine.push_rel(
      LocalAssum({ name: Name(id), relevance: rs[i], }, ts[i]),
      env,
    )
  }
  env
}

///|
/// [structured_one_inductive_expr]
priv struct CindStructuredOneInductiveExpr {
  ind_name : String
  ind_arity_explicit : Bool
  ind_arity : @interp.ConstrExpr
  ind_lc : @list.List[(String, @interp.ConstrExpr)]
}

///|
/// [elements l]: the set of [l], or [Some id] ([Same id] upstream) if
/// [id] occurs twice (scanning from the end, as upstream).
fn cind_elements(
  l : @list.List[String],
) -> Result[@sorted_set.SortedSet[String], String] {
  let a = l.to_array()
  let mut s : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  for i = a.length() - 1; i >= 0; i = i - 1 {
    let id = a[i]
    if s.contains(id) {
      return Err(id)
    }
    s = s.insert(id)
  }
  Ok(s)
}

///|
fn cind_check_all_names_different(
  env : @kernel.Env,
  indl : @list.List[CindStructuredOneInductiveExpr],
) -> Unit raise {
  let ind_names = indl.map(ind => ind.ind_name)
  let cstr_names = indl.flat_map(ind => ind.ind_lc.map(x => x.0))
  let ind_names = match cind_elements(ind_names) {
    Ok(s) => s
    Err(t) => raise @kernel.InductiveError(env, SameNamesTypes(t))
  }
  let cstr_names = match cind_elements(cstr_names) {
    Ok(s) => s
    Err(c) => raise @kernel.InductiveError(env, SameNamesConstructors(c))
  }
  let l = ind_names.intersection(cstr_names)
  if !l.is_empty() {
    raise @kernel.InductiveError(
      env,
      SameNamesOverlap(@kernel.id_set_elements(l)),
    )
  }
}

///|
/// Make the arity conclusion flexible to avoid generating an upper bound
/// universe now, only if the universe does not appear anywhere else. This
/// is really a hack to stay compatible with the semantics of template
/// polymorphic inductives which are recognized when a "Type" appears at
/// the end of the conlusion in the source syntax.
fn cind_check_type_conclusion(ind : @pretyping.GlobConstr) -> Bool {
  match ind.get() {
    GSort(s) =>
      // not sure what this check is expected to be exactly
      match s {
        // should have been made flexible
        (None, UAnonymous(rigid=UnivRigid)) =>
          abort("ComInductive.check_type_conclusion: assert false")
        (None, UAnonymous(rigid=UnivFlexible(_))) => false
        _ => true
      }
    GProd(_, _, _, _, e) | GLetIn(_, _, _, _, e) =>
      cind_check_type_conclusion(e)
    _ => false
  }
}

///|
fn cind_make_anonymous_conclusion_flexible(
  ind : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr? {
  match ind.get() {
    GSort(
      (
        None
        | Some(GLocalQVar({ v: Anonymous, .. })) as q,
        UAnonymous(rigid=UnivRigid),
      ),
    ) =>
      Some(
        @lib.DAst::make(
          GSort((q, UAnonymous(rigid=UnivFlexible(true)))),
          loc?=ind.loc,
        ),
      )
    GSort(_) => None
    GProd(a, b, c, d, e) =>
      match cind_make_anonymous_conclusion_flexible(e) {
        None => None
        Some(e) => Some(@lib.DAst::make(GProd(a, b, c, d, e), loc?=ind.loc))
      }
    GLetIn(a, b, c, d, e) =>
      match cind_make_anonymous_conclusion_flexible(e) {
        None => None
        Some(e) => Some(@lib.DAst::make(GLetIn(a, b, c, d, e), loc?=ind.loc))
      }
    _ => None
  }
}

///|
/// [ComInductive.syntax_allows_template_poly]
#derive(Eq, Debug)
pub(all) enum SyntaxAllowsTemplatePoly {
  SyntaxAllowsTemplatePoly
  SyntaxNoTemplatePoly
}

///|
fn cind_intern_ind_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : CindStructuredOneInductiveExpr,
) -> (
  @lib.Loc?,
  @pretyping.GlobConstr,
  @interp.ManualImplicits,
  SyntaxAllowsTemplatePoly,
) raise {
  let c = @interp.intern_gen(IsType, env, sigma, ind.ind_arity)
  let impls = @interp.implicits_of_glob_constr(with_products=true, c)
  let (pseudo_poly, c) = match cind_make_anonymous_conclusion_flexible(c) {
    None => (cind_check_type_conclusion(c), c)
    Some(c) => (true, c)
  }
  let template_syntax : SyntaxAllowsTemplatePoly = if pseudo_poly {
    SyntaxAllowsTemplatePoly
  } else {
    SyntaxNoTemplatePoly
  }
  (@interp.constr_loc(ind.ind_arity), c, impls, template_syntax)
}

///|
fn cind_pretype_ind_arity(
  unconstrained_sorts~ : Bool,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : (
    @lib.Loc?,
    @pretyping.GlobConstr,
    @interp.ManualImplicits,
    SyntaxAllowsTemplatePoly,
  ),
) -> (
  @engine.EvarMap,
  (
    @kernel.Constr,
    @kernel.Relevance,
    SyntaxAllowsTemplatePoly,
    @interp.ManualImplicits,
  ),
) raise {
  let (loc, c, impls, template_syntax) = x
  let flags = { ..@pretyping.all_no_fail_flags, unconstrained_sorts, poly, }
  let (sigma, t) = @pretyping.understand_tcc(
    flags~,
    env,
    sigma,
    expected_type=IsType,
    c,
  )
  let s = @pretyping.sort_of_arity(env, sigma, t) catch {
    @kernel.NotArity => @lib.user_err(loc?, @lib.str("Not an arity"))
    e => raise e
  }
  (sigma, (t, @pretyping.relevance_of_sort(s), template_syntax, impls))
}

///|
/// [model_conclusion env sigma ind_rel params n arity_indices]: [ind_rel]
/// is the Rel for this inductive in the context without params. [n] is
/// how many arguments there are in the constructor.
fn cind_model_conclusion(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind_rel : Int32,
  params : @kernel.RelContext,
  n : Int32,
  arity_indices : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let model_head = @engine.mk_rel(n + params.length() + ind_rel)
  let model_params = params.instance(n)
  // List.fold_right
  let idx = arity_indices.to_array()
  let mut sigma = sigma
  let mut subst : @list.List[@kernel.Constr] = @list.List([])
  for i = idx.length() - 1; i >= 0; i = i - 1 {
    let (_, t) = idx[i]
    let t = @kernel.substl(
      subst.to_array(),
      @kernel.liftn(n, subst.length() + 1, t),
    )
    let typeclass_candidate = @pretyping.is_maybe_class_type(env, sigma, t)
    let (sigma_, c) = @engine.new_evar(typeclass_candidate~, env, sigma, t)
    sigma = sigma_
    subst = subst.prepend(c)
  }
  let model_indices = subst.rev().to_array()
  (
    sigma,
    @kernel.mk_app(@kernel.mk_app(model_head, model_params), model_indices),
  )
}

///|
fn cind_interp_cstrs(
  env : @kernel.Env,
  sigma_ind_rel : (@engine.EvarMap, Int32),
  impls : @interp.InternalizationEnv,
  params : @kernel.RelContext,
  ind : CindStructuredOneInductiveExpr,
  arity : @kernel.Constr,
) -> (
  (@engine.EvarMap, Int32),
  (
    @list.List[String],
    @list.List[@kernel.Constr],
    @list.List[@interp.ManualImplicits],
  ),
) raise {
  let (sigma, ind_rel) = sigma_ind_rel
  let (cnames, ctyps) = ind.ind_lc.unzip()
  let (arity_indices, _cstr_sort) = @pretyping.splay_arity(env, sigma, arity)
  // Interpret the constructor types
  let interp_cstr = (sigma : @engine.EvarMap, ctyp : @interp.ConstrExpr) => {
    let flags = {
      ..@pretyping.all_no_fail_flags,
      use_typeclasses: UseTCForConv,
      solve_unification_constraints: false,
    }
    let (sigma, (ctyp, cimpl)) = @interp.interp_type_evars_impls(
      flags~,
      env,
      sigma,
      impls~,
      ctyp,
    )
    let (ctx, concl) = @pretyping.whd_decompose_prod_decls(env, sigma, ctyp)
    let concl_env = @engine.push_rel_context(ctx, env)
    let (sigma_with_model_evars, model) = cind_model_conclusion(
      concl_env,
      sigma,
      ind_rel,
      params,
      ctx.length(),
      arity_indices,
    )
    // unify the expected with the provided conclusion
    let sigma = @pretyping.unify(
      concl_env,
      sigma_with_model_evars,
      CONV,
      concl,
      model,
    ) catch {
      e =>
        match @lib.Loc::strip(e) {
          @pretyping.UnableToUnify(sigma, e) =>
            @lib.user_err(
              explain_pretype_error(
                concl_env,
                sigma,
                CannotUnify(concl, model, Some(e)),
              ),
            )
          _ => raise e
        }
    }
    (sigma, (ctyp, cimpl))
  }
  let mut sigma = sigma
  let res = ctyps.map(ctyp => {
    let (sigma_, r) = interp_cstr(sigma, ctyp)
    sigma = sigma_
    r
  })
  let (ctyps, cimpls) = res.unzip()
  ((sigma, ind_rel - 1), (cnames, ctyps, cimpls))
}

// Generate constraints from constructor arguments

///|
fn cind_compute_constructor_levels(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  sign : @kernel.RelContext,
) -> @list.List[@kernel.Sort] raise {
  // List.fold_right over the context: oldest declaration first
  let decls = sign.decls.to_array()
  let mut lev : @list.List[@kernel.Sort] = @list.List([])
  let mut env = env
  for i = decls.length() - 1; i >= 0; i = i - 1 {
    let d = decls[i]
    match d {
      LocalDef(_, _, _) => env = @engine.push_rel(d, env)
      LocalAssum(_, _) => {
        let s = @pretyping.get_sort_of(env, evd, d.get_type())
        lev = lev.prepend(s)
        env = @engine.push_rel(d, env)
      }
    }
  }
  lev
}

///|
fn cind_is_flexible_sort(evd : @engine.EvarMap, s : @kernel.Sort) -> Bool {
  let s = @engine.ESorts::kind(evd, s)
  match s.univ().level() {
    Some(l) => evd.is_flexible_level(l)
    None => false
  }
}

///|
fn[A] cind_less_than_2(l : @list.List[A]) -> Bool {
  match l {
    Empty | More(_, tail=Empty) => true
    More(_, tail=More(_, tail=_)) => false
  }
}

///|
fn[A] cind_option_list_cons(x : A?, l : @list.List[A]) -> @list.List[A] {
  match x {
    None => l
    Some(x) => l.prepend(x)
  }
}

///|
type CindIndLevels = (
  @kernel.Constr,
  (@kernel.RelContext, @kernel.Sort),
  @list.List[@kernel.Sort]?,
  @list.List[@list.List[@kernel.Sort]],
)

///|
fn cind_in_candidates(
  evd : @engine.EvarMap,
  s : @kernel.Sort,
  candidates : @list.List[@kernel.Sort],
) -> Bool {
  candidates.any(x => @engine.ESorts::equal(evd, s, x))
}

///|
fn cind_is_prop_candidate_size(
  evd : @engine.EvarMap,
  candidates : @list.List[@kernel.Sort],
  ind : CindIndLevels,
) -> Bool {
  let (_, _, indices, ctors) = ind
  cind_option_list_cons(indices, ctors).all(l => {
    l.all(s => {
      match @engine.ESorts::kind(evd, s) {
        SProp | Prop => true
        Set | GSort(_, _) => false
        Type(_) | VSort(_, _) =>
          !evd.check_leq(@engine.ESorts::set(), s) &&
          cind_in_candidates(evd, s, candidates)
      }
    })
  })
}

///|
fn cind_prop_lowering_candidates(
  evd : @engine.EvarMap,
  arities_explicit~ : @list.List[Bool],
  inds : @list.List[CindIndLevels],
) -> @list.List[@kernel.Sort] {
  // handle automatic lowering to Prop: we repeatedly add information about
  // which inductives should not be Prop until no more progress can be made
  let is_prop_candidate_arity = (ind : CindIndLevels) => {
    let (raw_arity, (_, s), _indices, ctors) = ind
    cind_less_than_2(ctors) &&
    @engine.is_arity_e(evd, raw_arity) &&
    cind_is_flexible_sort(evd, s) &&
    !evd.check_leq(@engine.ESorts::set(), s)
  }
  let explicits = arities_explicit.to_array()
  let indsa = inds.to_array()
  if explicits.length() != indsa.length() {
    abort("ComInductive.prop_lowering_candidates: List.combine")
  }
  let mut candidates : @list.List[@kernel.Sort] = @list.List([])
  for i = indsa.length() - 1; i >= 0; i = i - 1 {
    let ind = indsa[i]
    if !explicits[i] && is_prop_candidate_arity(ind) {
      candidates = candidates.prepend(ind.1.1)
    }
  }
  // spread_nonprop
  while true {
    let mut changed = false
    let mut cands = candidates
    for ind in inds {
      if cind_is_prop_candidate_size(evd, cands, ind) {
        // still a Prop candidate
        ()
      } else if cind_in_candidates(evd, ind.1.1, cands) {
        let s = ind.1.1
        changed = true
        cands = cands.filter(y => !@engine.ESorts::equal(evd, s, y))
      }
    }
    candidates = cands
    if !changed {
      break
    }
  }
  candidates
}

///|
fn cind_include_constructor_argument(
  evd : @engine.EvarMap,
  poly~ : @engine.PolyFlags,
  ctor_sort~ : @kernel.Sort,
  inductive_sort~ : @kernel.Sort,
) -> @engine.EvarMap raise {
  if poly.univ_poly() {
    // We ignore the quality when comparing the sorts: it has an impact on
    // squashing in the kernel but cannot cause a universe error.
    let univ_of_sort = (s : @kernel.Sort) => {
      match @engine.ESorts::kind(evd, s) {
        SProp | Prop => None
        Set => Some(@kernel.type0)
        Type(u) | GSort(_, u) | VSort(_, u) => Some(u)
      }
    }
    match (univ_of_sort(ctor_sort), univ_of_sort(inductive_sort)) {
      // This function is only called when [s] is not impredicative
      (_, None) =>
        abort("ComInductive.include_constructor_argument: assert false")
      (None, Some(_)) => evd
      (Some(uctor), Some(uind)) => {
        let mk = (u : @kernel.Universe) => {
          @engine.ESorts::make(@kernel.Sort::of_univ(u))
        }
        evd.set_leq_sort(mk(uctor), mk(uind))
      }
    }
  } else {
    match @engine.ESorts::kind(evd, ctor_sort) {
      SProp | Prop => evd
      Set | Type(_) | GSort(_, _) | VSort(_, _) =>
        evd.set_leq_sort(ctor_sort, inductive_sort)
    }
  }
}

///|
fn cind_inductive_levels(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  poly~ : @engine.PolyFlags,
  indnames~ : @list.List[String],
  arities_explicit~ : @list.List[Bool],
  arities : @list.List[@kernel.Constr],
  ctors : @list.List[@list.List[@kernel.RelContext]],
) -> (@engine.EvarMap, (@list.List[DefaultDepElim], @list.List[@kernel.Constr])) raise {
  let aritiesa = arities.to_array()
  let ctorsa = ctors.to_array()
  if aritiesa.length() != ctorsa.length() {
    abort("ComInductive.inductive_levels: List.map2")
  }
  let inds0 : Array[
    (
      @kernel.Constr,
      (@kernel.RelContext, @kernel.Sort),
      @list.List[@list.List[@kernel.Sort]],
    ),
  ] = []
  for i, x in aritiesa {
    let (ctx, s) = @pretyping.dest_arity(env, evd, x)
    let levs = ctorsa[i].map(c => cind_compute_constructor_levels(env, evd, c))
    inds0.push((x, (ctx, s), levs))
  }
  // Inductives explicitly put in an impredicative sort can be squashed, so
  // there are no constraints to get from them.
  let is_impredicative_sort = (evd : @engine.EvarMap, s : @kernel.Sort) => {
    env.is_impredicative_sort(@engine.ESorts::kind(evd, s))
  }
  // Inductives with >= 2 constructors are >= Set
  let mut evd = evd
  for x in inds0 {
    let (_, (_, s), ctors) = x
    if cind_less_than_2(ctors) || is_impredicative_sort(evd, s) {
      ()
    } else {
      // >=2 constructors is like having a bool argument
      evd = cind_include_constructor_argument(
        evd,
        poly~,
        ctor_sort=@engine.ESorts::set(),
        inductive_sort=s,
      )
    }
  }
  // If indices_matter, the index telescope acts like an extra constructor
  // except for constructor count checks.
  let inds : @list.List[CindIndLevels] = @list.List(
    inds0.map(x => {
      let (raw_arity, (ctx, _) as arity, ctors) = x
      let indices = if env.indices_matter() {
        Some(cind_compute_constructor_levels(env, evd, ctx))
      } else {
        None
      }
      (raw_arity, arity, indices, ctors)
    }),
  )
  // Or should inductive_levels be cut off earlier, e.g. at L646 ?
  let candidates = if !poly.collapse_sort_variables() {
    @list.List([])
  } else {
    cind_prop_lowering_candidates(evd, arities_explicit~, inds)
  }
  // Do the lowering. We forget about the generated universe for the
  // lowered inductive and rely on universe restriction to get rid of it.
  //
  // NB: it would probably be less hacky to use the sort polymorphism system
  // ie lowering to Prop by setting a qvar equal to prop.
  //
  // However this means we wouldn't lower "Inductive foo : Type := ." as
  // "Type" doesn't produce a qvar.
  //
  // Perhaps someday we can stop lowering these explicit ": Type".
  let namesa = indnames.to_array()
  let explicita = arities_explicit.to_array()
  let indsa = inds.to_array()
  if namesa.length() != explicita.length() || namesa.length() != indsa.length() {
    abort("ComInductive.inductive_levels: List.map3")
  }
  let inds = indsa.map(x => {
    let (raw_arity, (ctx, s), indices, ctors) = x
    if cind_in_candidates(evd, s, candidates) {
      // NB: is_prop_candidate requires is_flexible_sort so in this branch
      // we know s <> Prop
      (
        (PropButDepElim, @engine.mk_arity_e(ctx, @engine.ESorts::prop())),
        @engine.ESorts::prop(),
        indices,
        ctors,
      )
    } else {
      ((DefaultElim, raw_arity), s, indices, ctors)
    }
  })
  // Add constraints from constructor arguments and indices. We must do
  // this after Prop lowering as otherwise we risk unifying sorts eg on
  // "Box (A:Type)" we risk unifying the parameter sort and the output sort
  // then ESorts.equal would make us believe that the constructor argument
  // is a lowering candidate.
  for x in inds {
    let (_, s, indices, ctors) = x
    if is_impredicative_sort(evd, s) {
      ()
    } else {
      for l in cind_option_list_cons(indices, ctors) {
        for ctor_sort in l {
          evd = cind_include_constructor_argument(
            evd,
            poly~,
            ctor_sort~,
            inductive_sort=s,
          )
        }
      }
    }
  }
  let arities = @list.List(inds.map(x => x.0))
  (evd, arities.unzip())
}

// Template poly

///|
fn cind_check_named(na : @lib.CAst[@kernel.Name]) -> Unit raise {
  match na.v {
    Name(_) => ()
    Anonymous => {
      let msg = @lib.str("Parameters must be named.")
      @lib.user_err(loc?=na.loc, msg)
    }
  }
}

///|
fn cind_get_template_binding_arity(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.QVar?, @kernel.Level)? {
  let (decls, c) = @engine.decompose_prod_decls_e(sigma, c)
  match @engine.kind(sigma, c) {
    Sort(s) =>
      match @engine.ESorts::kind(sigma, s) {
        GSort(_, u) | Type(u) =>
          if u.is_type0() {
            None
          } else {
            match u.level() {
              Some(l) => Some((decls, None, l))
              None => None
            }
          }
        VSort(q, u) =>
          match u.level() {
            Some(l) => if l.is_set() { None } else { Some((decls, Some(q), l)) }
            None => None
          }
        SProp | Prop | Set => None
      }
    _ => None
  }
}

///|
fn cind_non_template_levels(
  sigma : @engine.EvarMap,
  params~ : @kernel.RelContext,
  arity~ : @kernel.Constr,
  constructors~ : @list.List[@kernel.Constr],
) -> Result[
  (@sorted_set.SortedSet[@kernel.Quality], @sorted_set.SortedSet[@kernel.Level]),
  String,
] raise {
  let (ctx, u) = @engine.dest_arity_e(sigma, arity)
  // locally making the conclusion qvar above_prop means its appearances in
  // relevance marks aren't counted
  let sigma = match @engine.ESorts::kind(sigma, u) {
    VSort(q, _) =>
      if q.is_unif() {
        sigma.set_above_prop(q, BelowType)
      } else {
        return Err(
          "Cannot handle template polymorphism when the conclusion is a global sort.",
        )
      }
    GSort(_, _) =>
      return Err(
        "Cannot handle template polymorphism when the conclusion is a global sort.",
      )
    _ => sigma
  }
  let add_levels = (
    c : @kernel.Constr,
    levels : (
      @sorted_set.SortedSet[@kernel.Quality],
      @sorted_set.SortedSet[@kernel.Level],
    ),
  ) => @engine.universes_of_constr_e(init=levels, sigma, c)
  let levels = (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty())
  let fold_params = (
    levels : (
      @sorted_set.SortedSet[@kernel.Quality],
      @sorted_set.SortedSet[@kernel.Level],
    ),
    d : @kernel.RelDecl,
  ) => {
    match d {
      LocalDef(_, b, t) => add_levels(b, add_levels(t, levels))
      LocalAssum(_, t) =>
        match cind_get_template_binding_arity(sigma, t) {
          None => add_levels(t, levels)
          Some((decls, _, _)) =>
            add_levels(
              @engine.it_mk_prod_or_letin_e(@kernel.mk_prop, decls),
              levels,
            )
        }
    }
  }
  // Levels in LocalDef params, on the left of the context in LocalAssum
  // params, in the indices and in the constructor types are not allowed to
  // be template. (partly to guarantee Irrelevant variance, and partly to
  // simplify universe substitution code)
  let levels = params.decls.fold(init=levels, fold_params)
  let levels = add_levels(
    @engine.mk_arity_e(ctx, @engine.ESorts::prop()),
    levels,
  )
  let levels = constructors.fold(init=levels, (levels, c) => {
    add_levels(c, levels)
  })
  let (qvars, ulevels) = levels
  // levels with nonzero increment in the conclusion may not be template
  // (until constraint checking can handle arbitrary +k, cf #19230)
  let concl_univs = match @engine.ESorts::kind(sigma, u) {
    VSort(_, u) | GSort(_, u) | Type(u) => u.repr()
    SProp | Prop | Set => []
  }
  let ulevels = concl_univs.fold(init=ulevels, (ulevels, x) => {
    let (u, n) = x
    if n == 0 {
      ulevels
    } else {
      ulevels.insert(u)
    }
  })
  Ok((qvars, ulevels))
}

///|
/// [linearity]
priv enum CindLinearity {
  Linear(@kernel.QVar?)
  NonLinear
}

///|
fn cind_pseudo_sort_poly(
  non_template_qvars~ : @sorted_set.SortedSet[@kernel.Quality],
  template_univs~ : @sorted_map.SortedMap[@kernel.Level, @kernel.QVar?],
  sigma : @engine.EvarMap,
  arity : @kernel.Constr,
) -> @kernel.QVar? {
  // to be pseudo sort poly, every univ in the conclusion must be bound at a
  // free quality
  // XXX maybe should be anomaly (ie directly call destArity)
  if !@engine.is_arity_e(sigma, arity) {
    None
  } else {
    let (_ctx, s) = @engine.dest_arity_e(sigma, arity)
    match @engine.ESorts::kind(sigma, s) {
      SProp | Prop | Set => None
      VSort(q, u) =>
        if !non_template_qvars.contains(QVar(q)) &&
          u.for_all(x => {
            match template_univs.get(x.0) {
              None | Some(None) => false
              Some(Some(q_)) => q == q_
            }
          }) {
          Some(q)
        } else {
          None
        }
      GSort(_, _) | Type(_) => None
    }
  }
}

///|
fn cind_unbounded_from_below(
  u : @kernel.Level,
  cstrs : @sorted_set.SortedSet[@kernel.UnivConstraint],
) -> Bool {
  cstrs
  .iter()
  .all(c => {
    match c.kind {
      Eq | Lt => !(c.left == u) && !(c.right == u)
      Le => !(c.right == u)
    }
  })
}

///|
/// Returns the list [x_1, ..., x_n] of levels contributing to template
/// polymorphism. The elements x_k is None if the k-th parameter (starting
/// from the most recent and ignoring let-definitions) is not template or is
/// Some u_k if its level is u_k and is template.
fn cind_template_polymorphic_univs(
  sigma : @engine.EvarMap,
  params~ : @kernel.RelContext,
  arity~ : @kernel.Constr,
  constructors~ : @list.List[@kernel.Constr],
) -> Result[(@kernel.QVar?, @sorted_set.SortedSet[@kernel.Level]), String] raise {
  let (non_template_qvars, non_template_levels) = match
    cind_non_template_levels(sigma, params~, arity~, constructors~) {
    Ok(x) => x
    Err(msg) => return Err(msg)
  }
  let fold_params = (
    accu : @sorted_map.SortedMap[@kernel.Level, CindLinearity],
    decl : @kernel.RelDecl,
  ) => {
    match decl {
      LocalAssum(_, p) =>
        match cind_get_template_binding_arity(sigma, p) {
          Some((_, qopt, l)) =>
            match accu.get(l) {
              None => accu.insert(l, Linear(qopt))
              Some(_) => accu.insert(l, NonLinear)
            }
          None => accu
        }
      LocalDef(_, _, _) => accu
    }
  }
  let paramslevels = params.decls.fold(
    init=@sorted_map.SortedMap::empty(),
    fold_params,
  )
  // already minimized and restricted
  let uctx = sigma.universe_context_set()
  let mut template_univs : @sorted_map.SortedMap[@kernel.Level, @kernel.QVar?] = @sorted_map.SortedMap::empty()
  for u, lin in paramslevels {
    match lin {
      NonLinear => ()
      Linear(qopt) => {
        if u.is_set() {
          abort("ComInductive.template_polymorphic_univs: assert")
        }
        if uctx.levels.contains(u) &&
          cind_unbounded_from_below(u, uctx.constraints) &&
          !non_template_levels.contains(u) {
          template_univs = template_univs.insert(u, qopt)
        }
      }
    }
  }
  let pseudo_sort_poly = cind_pseudo_sort_poly(
    non_template_qvars~,
    template_univs~,
    sigma,
    arity,
  )
  let template_univs = @sorted_set.SortedSet::from_iter(template_univs.keys())
  Ok((pseudo_sort_poly, template_univs))
}

///|
fn cind_split_universe_context(
  subset : @sorted_set.SortedSet[@kernel.Level],
  ctx : @kernel.ContextSet,
) -> (@kernel.ContextSet, @kernel.ContextSet) {
  let rem = ctx.levels.difference(subset)
  let mut subcst : @sorted_set.SortedSet[@kernel.UnivConstraint] = @sorted_set.SortedSet::empty()
  let mut remcst : @sorted_set.SortedSet[@kernel.UnivConstraint] = @sorted_set.SortedSet::empty()
  for c in ctx.constraints {
    if subset.contains(c.right) {
      abort("ComInductive.split_universe_context: assert")
    }
    if subset.contains(c.left) {
      subcst = subcst.insert(c)
    } else {
      remcst = remcst.insert(c)
    }
  }
  (
    { levels: subset, constraints: subcst, },
    { levels: rem, constraints: remcst, },
  )
}

///|
let cind_warn_no_template_universe : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="no-template-universe",
  _ => @lib.str("This inductive type has no template universes."),
)

///|
/// [should_template]
priv enum CindShouldTemplate {
  MaybeTemplate(force_template~ : Bool)
  NotTemplate
}

///|
type CindUnivEntry = (
  @engine.EvarMap,
  @kernel.InductiveUniversesEntry,
  @engine.NamedUniversesEntry,
  @kernel.Instance,
  @kernel.ContextSet,
)

///|
fn cind_nontemplate_univ_entry(
  poly~ : @engine.PolyFlags,
  sigma : @engine.EvarMap,
  udecl : @engine.UniverseDecl,
) -> CindUnivEntry raise {
  let sigma = sigma.collapse_sort_variables(
    only_above_prop=!poly.collapse_sort_variables(),
  )
  let (uentry, _) as ubinders = sigma.check_univ_decl(poly~, udecl)
  let (uentry, uinst, global) : (
    @kernel.InductiveUniversesEntry,
    @kernel.Instance,
    @kernel.ContextSet,
  ) = match uentry {
    PolymorphicEntry(uctx) => {
      let (uinst, auctx) = @kernel.abstract_universes(uctx)
      (Polymorphic_ind_entry(auctx), uinst, @kernel.empty_context_set)
    }
    MonomorphicEntry(uctx, _) =>
      (Monomorphic_ind_entry, @kernel.empty_instance, uctx)
  }
  (sigma, uentry, ubinders, uinst, global)
}

///|
fn cind_template_univ_entry(
  sigma : @engine.EvarMap,
  udecl : @engine.UniverseDecl,
  template_univs~ : @sorted_set.SortedSet[@kernel.Level],
  pseudo_sort_poly : @kernel.QVar?,
) -> CindUnivEntry raise {
  let template_qvars : @sorted_set.SortedSet[@kernel.QVar] = match
    pseudo_sort_poly {
    Some(q) => @sorted_set.SortedSet::singleton(q)
    None => @sorted_set.SortedSet::empty()
  }
  let sigma = sigma.collapse_sort_variables(
    except=template_qvars,
    only_above_prop=false,
  )
  let sigma = template_qvars.fold(init=sigma, (sigma, q) => {
    sigma.set_above_prop(q, BelowType)
  })
  let uctx = sigma.ustate().check_template_univ_decl(template_qvars~, udecl)
  let ubinders = @engine.monomorphic_entry(uctx, sigma.universe_binders())
  let (template_univs, global) = cind_split_universe_context(
    template_univs, uctx,
  )
  let ustate = sigma.ustate()
  let uctx = @kernel.UContext::of_context_set(
    inst => ustate.compute_instance_binders(inst),
    template_qvars,
    @sorted_set.SortedSet::empty(),
    template_univs.levels,
    template_univs.constraints,
  )
  let default_univs : @kernel.Instance = {
    let inst = uctx.instance
    { quals: inst.quals.map(_ => @kernel.qtype), univs: inst.univs, }
  }
  let (uinst, auctx) = @kernel.abstract_universes(uctx)
  (
    sigma,
    Template_ind_entry(uctx=auctx, default_univs~),
    ubinders,
    uinst,
    global,
  )
}

///|
fn cind_should_template(
  user_template~ : Bool?,
  poly~ : @engine.PolyFlags,
) -> CindShouldTemplate raise {
  match (user_template, poly.univ_poly()) {
    (Some(true), true) =>
      @lib.user_err(
        @lib.strbrk(
          "Template-polymorphism and universe polymorphism are not compatible.",
        ),
      )
    (Some(false), _) | (None, true) => NotTemplate
    (Some(true), false) => MaybeTemplate(force_template=true)
    (None, false) => MaybeTemplate(force_template=false)
  }
}

///|
fn cind_inductive_univs(
  sigma : @engine.EvarMap,
  user_template~ : Bool?,
  poly~ : @engine.PolyFlags,
  udecl : @engine.UniverseDecl,
  indnames~ : @list.List[String],
  ctx_params~ : @kernel.RelContext,
  arities~ : @list.List[@kernel.Constr],
  constructors~ : @list.List[(@list.List[String], @list.List[@kernel.Constr])],
  template_syntax : @list.List[SyntaxAllowsTemplatePoly],
) -> CindUnivEntry raise {
  match cind_should_template(user_template~, poly~) {
    NotTemplate => cind_nontemplate_univ_entry(poly~, sigma, udecl)
    MaybeTemplate(force_template~) => {
      let ar = arities.to_array()
      let cs = constructors.to_array()
      let ts = template_syntax.to_array()
      if ar.length() != cs.length() || ar.length() != ts.length() {
        abort("ComInductive.inductive_univs: List.combine3")
      }
      let info = match ar.length() {
        1 =>
          match ts[0] {
            SyntaxAllowsTemplatePoly =>
              cind_template_polymorphic_univs(
                sigma,
                params=ctx_params,
                arity=ar[0],
                constructors=cs[0].1,
              )
            SyntaxNoTemplatePoly =>
              Err(
                "Template polymorphism needs a syntactic sort for the inductive's conclusion.",
              )
          }
        0 => abort("ComInductive.inductive_univs: assert false")
        _ => Err("Template-polymorphism not allowed with mutual inductives.")
      }
      match (info, force_template) {
        (Err(_), false) => cind_nontemplate_univ_entry(poly~, sigma, udecl)
        (Err(msg), true) => @lib.user_err(@lib.str(msg))
        (Ok((pseudo_sort_poly, template_univs)), _) => {
          let has_template = !template_univs.is_empty()
          let hd = match indnames {
            More(x, tail=_) => x
            Empty => abort("ComInductive.inductive_univs: List.hd")
          }
          if force_template || cind_should_auto_template(hd, has_template) {
            if !has_template {
              cind_warn_no_template_universe.warn(())
            }
            cind_template_univ_entry(
              sigma,
              udecl,
              template_univs~,
              pseudo_sort_poly,
            )
          } else {
            cind_nontemplate_univ_entry(poly~, sigma, udecl)
          }
        }
      }
    }
  }
}

///|
fn cind_check_param(p : @interp.LocalBinderExpr) -> Unit raise {
  match p {
    CLocalDef(na, _, _, _) => cind_check_named(na)
    CLocalAssum(nas, _, Default(_), _) => nas.each(cind_check_named)
    CLocalAssum(_, _, Generalized(_, _), _) => ()
    CLocalPattern(p) =>
      @lib.Loc::raise_with_loc(
        @gramlib.ParseError("pattern with quote not allowed here"),
        loc?=p.loc,
      )
  }
}

///|
fn cind_restrict_inductive_universes(
  sigma : @engine.EvarMap,
  ctx_params : @kernel.RelContext,
  arities : @list.List[@kernel.Constr],
  constructors : @list.List[(@list.List[String], @list.List[@kernel.Constr])],
) -> @engine.EvarMap raise {
  let merge_universes_of_constr = (
    c : @kernel.Constr,
    acc : @sorted_set.SortedSet[@kernel.Level],
  ) => acc.union(@engine.universes_of_constr_e(sigma, c).1)
  let mut uvars : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet::empty()
  for d in ctx_params.decls {
    uvars = match d {
      LocalAssum(_, ty) => merge_universes_of_constr(ty, uvars)
      LocalDef(_, v, ty) =>
        merge_universes_of_constr(ty, merge_universes_of_constr(v, uvars))
    }
  }
  for c in arities {
    uvars = merge_universes_of_constr(c, uvars)
  }
  for x in constructors {
    for c in x.1 {
      uvars = merge_universes_of_constr(c, uvars)
    }
  }
  sigma.restrict_ustate(uvars)
}

///|
fn cind_check_trivial_variances(
  variances : Array[@kernel.Variance?],
) -> Unit raise {
  for v in variances {
    match v {
      None | Some(VInvariant) => ()
      Some(_) =>
        @lib.user_err(
          @lib.strbrk(
            "Universe variance was specified but this inductive will not be cumulative.",
          ),
        )
    }
  }
}

///|
/// [ComInductive.variance_of_entry ~cumulative ~variances uctx]: will
/// return None if non-cumulative, and resize if there are more universes
/// than originally specified. If monomorphic, [cumulative] is treated as
/// [false].
pub fn variance_of_entry(
  cumulative~ : Bool,
  variances~ : Array[@kernel.Variance?],
  uctx : @kernel.InductiveUniversesEntry,
) -> Array[@kernel.Variance?]? raise {
  match uctx {
    Monomorphic_ind_entry | Template_ind_entry(..) => {
      cind_check_trivial_variances(variances)
      None
    }
    Polymorphic_ind_entry(uctx) =>
      if !cumulative {
        cind_check_trivial_variances(variances)
        None
      } else {
        let lvs = variances.length()
        let (_, lus) = uctx.size()
        if !(lvs <= lus) {
          abort("ComInductive.variance_of_entry: assert")
        }
        let res = variances.copy()
        for _ in 0..<(lus - lvs) {
          res.push(None)
        }
        Some(res)
      }
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(cind_warn_auto_template)
  @clib.keep_alive(cind_warn_no_template_universe)
}
