// Port of pretyping/inductiveops.ml.
//
// Deviations:
// * [Not_found] (the [find_*] / [extract_mrectype] functions) and
//   [Invalid_argument] ([type_of_projection_knowing_arg]) are expressed
//   with options; [assert false] / [anomaly] are [abort].
// * [EConstr.check_hyps_inclusion] (an engine function absent from
//   src/engine) is defined here.
// * [Rtree.Kind.t] is the kernel [Rtree]; [dest_recarg] / [dest_subterms]
//   abort on a [Var] node (OCaml: [assert false]).
// * [UnivGen.QualityOrSet.t] is [@engine.QualityOrSet].
// * [Inductive.pexpanded_case] (the [pred] of [make_case_or_project]) is a
//   pair of the return clause (a term) and its relevance.
// * [control_only_guard]: the traversal callback cannot raise, so the first
//   guard error is kept in a cell and re-raised (as a [PretypeError]) after
//   the traversal.

///|
/// [inductive_nparams]: number of parameters (without local definitions).
pub fn inductive_nparams(env : @kernel.Env, ind : @kernel.Inductive) -> Int32 {
  let (mib, _) = @kernel.lookup_mind_specif(env, ind)
  mib.mind_nparams
}

///|
/// [inductive_nrealdecls]: number of real arguments (with local
/// definitions).
pub fn inductive_nrealdecls(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Int32 {
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  mip.mind_nrealdecls
}

///|
/// [EConstr.check_hyps_inclusion env c sign]
pub fn check_hyps_inclusion(
  env : @kernel.Env,
  c : @kernel.GlobRef,
  sign : @list.List[@kernel.NamedDecl],
) -> Unit raise @kernel.TypeError {
  for d in sign {
    let id = d.id()
    let ok = match env.var_status(id) {
      SecVar => true
      ProofVar => false
    }
    if !ok {
      @kernel.error_reference_variables(env, id, c)
    }
  }
}

///|
/// [e_type_of_inductive env sigma (ind, u)]
pub fn e_type_of_inductive(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  u : @kernel.Instance,
) -> @kernel.Constr raise @kernel.TypeError {
  let (mib, _) as specif = @kernel.lookup_mind_specif(env, ind)
  check_hyps_inclusion(env, IndRef(ind), mib.mind_hyps)
  let t = @kernel.type_of_inductive(specif, u)
  rename_type(env, t, IndRef(ind))
}

///|
/// [e_type_of_constructor env sigma (cstr, u)]
pub fn e_type_of_constructor(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  cstr : @kernel.Constructor,
  u : @kernel.Instance,
) -> @kernel.Constr raise @kernel.TypeError {
  let (mib, _) as specif = @kernel.lookup_mind_specif(env, cstr.ind)
  check_hyps_inclusion(env, ConstructRef(cstr), mib.mind_hyps)
  let t = @kernel.type_of_constructor(cstr, u, specif)
  rename_type(env, t, ConstructRef(cstr))
}

///|
/// [type_of_inductive env (ind, u)]
pub fn type_of_inductive(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  u : @kernel.Instance,
) -> @kernel.Constr raise @kernel.TypeError {
  let (mib, _) as specif = @kernel.lookup_mind_specif(env, ind)
  check_hyps_inclusion(env, IndRef(ind), mib.mind_hyps)
  let t = @kernel.type_of_inductive(specif, u)
  rename_type(env, t, IndRef(ind))
}

///|
/// [type_of_constructor env (cstr, u)]: the type as quoted by the user.
pub fn type_of_constructor(
  env : @kernel.Env,
  cstr : @kernel.Constructor,
  u : @kernel.Instance,
) -> @kernel.Constr raise @kernel.TypeError {
  let (mib, _) as specif = @kernel.lookup_mind_specif(env, cstr.ind)
  check_hyps_inclusion(env, ConstructRef(cstr), mib.mind_hyps)
  let t = @kernel.type_of_constructor(cstr, u, specif)
  rename_type(env, t, ConstructRef(cstr))
}

///|
/// [type_of_constructors env (ind, u)]: constructor types in user form.
pub fn type_of_constructors(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  u : @kernel.Instance,
) -> Array[@kernel.Constr] {
  let specif = @kernel.lookup_mind_specif(env, ind)
  @kernel.type_of_constructors(ind, u, specif)
}

///|
/// [arities_of_constructors env (ind, u)]: constructor types in normal
/// form.
pub fn arities_of_constructors(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  u : @kernel.Instance,
) -> Array[@kernel.Constr] {
  let specif = @kernel.lookup_mind_specif(env, ind)
  @kernel.arities_of_constructors(ind, u, specif)
}

///|
/// [inductive_family] = [inductive_instance] applied to global parameters.
pub type InductiveFamily = (
  (@kernel.Inductive, @kernel.Instance),
  @list.List[@kernel.Constr],
)

///|
/// [make_ind_family]
pub fn make_ind_family(
  mis : (@kernel.Inductive, @kernel.Instance),
  params : @list.List[@kernel.Constr],
) -> InductiveFamily {
  (mis, params)
}

///|
/// [dest_ind_family]
pub fn dest_ind_family(indf : InductiveFamily) -> InductiveFamily {
  indf
}

///|
/// [map_ind_family f indf]
pub fn map_ind_family(
  f : (@kernel.Constr) -> @kernel.Constr,
  indf : InductiveFamily,
) -> InductiveFamily {
  (indf.0, indf.1.map(f))
}

///|
/// [liftn_inductive_family n d indf]
pub fn liftn_inductive_family(
  n : Int32,
  d : Int32,
  indf : InductiveFamily,
) -> InductiveFamily {
  map_ind_family(c => @kernel.liftn(n, d, c), indf)
}

///|
/// [lift_inductive_family n indf]
pub fn lift_inductive_family(
  n : Int32,
  indf : InductiveFamily,
) -> InductiveFamily {
  liftn_inductive_family(n, 1, indf)
}

///|
/// [substnl_ind_family l n indf]
pub fn substnl_ind_family(
  l : @list.List[@kernel.Constr],
  n : Int32,
  indf : InductiveFamily,
) -> InductiveFamily {
  let l = l.to_array()
  map_ind_family(c => @engine.Vars::substnl(l, n, c), indf)
}

///|
/// [relevance_of_inductive env (ind, u)]
pub fn relevance_of_inductive(
  env : @kernel.Env,
  ind : (@kernel.Inductive, @kernel.Instance),
) -> @kernel.Relevance {
  @kernel.relevance_of_inductive(env, ind.0, ind.1)
}

///|
/// [relevance_of_inductive_family env indf]
pub fn relevance_of_inductive_family(
  env : @kernel.Env,
  indf : InductiveFamily,
) -> @kernel.Relevance {
  relevance_of_inductive(env, indf.0)
}

///|
/// [inductive_type]
#derive(Debug)
pub(all) enum InductiveType {
  IndType(InductiveFamily, @list.List[@kernel.Constr])
}

///|
/// [ind_of_ind_type]
pub fn ind_of_ind_type(t : InductiveType) -> @kernel.Inductive {
  let IndType(((ind, _), _), _) = t
  ind
}

///|
/// [make_ind_type]
pub fn make_ind_type(
  indf : InductiveFamily,
  realargs : @list.List[@kernel.Constr],
) -> InductiveType {
  IndType(indf, realargs)
}

///|
/// [dest_ind_type]
pub fn dest_ind_type(
  t : InductiveType,
) -> (InductiveFamily, @list.List[@kernel.Constr]) {
  let IndType(indf, realargs) = t
  (indf, realargs)
}

///|
/// [map_inductive_type f t]
pub fn map_inductive_type(
  f : (@kernel.Constr) -> @kernel.Constr,
  t : InductiveType,
) -> InductiveType {
  let IndType(indf, realargs) = t
  IndType(map_ind_family(f, indf), realargs.map(f))
}

///|
/// [liftn_inductive_type n d t]
pub fn liftn_inductive_type(
  n : Int32,
  d : Int32,
  t : InductiveType,
) -> InductiveType {
  map_inductive_type(c => @engine.Vars::liftn(n, d, c), t)
}

///|
/// [lift_inductive_type n t]
pub fn lift_inductive_type(n : Int32, t : InductiveType) -> InductiveType {
  liftn_inductive_type(n, 1, t)
}

///|
/// [substnl_ind_type l n t]
pub fn substnl_ind_type(
  l : @list.List[@kernel.Constr],
  n : Int32,
  t : InductiveType,
) -> InductiveType {
  let l = l.to_array()
  map_inductive_type(c => @engine.Vars::substnl(l, n, c), t)
}

///|
/// [relevance_of_inductive_type env t]
pub fn relevance_of_inductive_type(
  env : @kernel.Env,
  t : InductiveType,
) -> @kernel.Relevance {
  let IndType(indf, _) = t
  relevance_of_inductive_family(env, indf)
}

///|
/// [mkAppliedInd t]
pub fn mk_applied_ind(t : InductiveType) -> @kernel.Constr {
  let IndType(((ind, u), params), realargs) = t
  @engine.applist(@engine.mk_ind_u(ind, u), params.concat(realargs))
}

///|
/// [dest_recarg p]
pub fn dest_recarg(p : @kernel.Rtree[@kernel.Recarg]) -> @kernel.Recarg {
  @kernel.dest_recarg(p) catch {
    _ => abort("assert false: Inductiveops.dest_recarg")
  }
}

///|
/// [dest_subterms p]
pub fn dest_subterms(
  p : @kernel.Rtree[@kernel.Recarg],
) -> Array[Array[@kernel.Rtree[@kernel.Recarg]]] {
  @kernel.dest_subterms(p) catch {
    _ => abort("assert false: Inductiveops.dest_subterms")
  }
}

///|
/// [mis_is_recursive mip]
pub fn mis_is_recursive(mip : @kernel.OneInductiveBody) -> Bool {
  let ra = mip.mind_automaton
  let trans = ra.transitions(ra.initial())
  let check = (tr : Int32) => {
    match ra.data(tr) {
      Mrec(_) => true
      Norec => false
    }
  }
  trans.iter().any(v => v.iter().any(check))
}

///|
/// [mis_is_nested env kn mib]
pub fn mis_is_nested(
  _env : @kernel.Env,
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
) -> Bool {
  mib.mind_packets
  .iter()
  .any(mip => {
    let ra = mip.mind_automaton
    let trans = ra.transitions(ra.initial())
    trans
    .iter()
    .any(rvec => {
      rvec
      .iter()
      .any(tr => {
        match ra.data(tr) {
          Mrec(RecArgInd(kni)) => kn != kni.mind
          Mrec(RecArgPrim(_)) | Norec => false
        }
      })
    })
  })
}

///|
/// [mis_nf_constructor_type ((ind, j), u) (mib, mip)]
pub fn mis_nf_constructor_type(
  cstr : @kernel.Constructor,
  u : @kernel.Instance,
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
) -> @kernel.Constr raise @lib.UserError {
  let (_, mip) = specif
  let j = cstr.idx
  let nconstr = mip.mind_consnames.length()
  if j > nconstr {
    @lib.user_err(@lib.str("Not enough constructors in the type."))
  }
  let (ctx, cty) = mip.mind_nf_lc[j - 1]
  @engine.Vars::subst_instance_constr(
    u,
    @engine.it_mk_prod_or_letin_e(cty, ctx),
  )
}

///|
/// [nconstructors env ind]: number of constructors.
pub fn nconstructors(env : @kernel.Env, ind : @kernel.Inductive) -> Int32 {
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  mip.mind_consnames.length()
}

///|
/// [constructors_nrealargs env ind]: arity of constructors excluding
/// parameters, excluding local defs.
pub fn constructors_nrealargs(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Array[Int32] {
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  mip.mind_consnrealargs
}

///|
/// [constructors_nrealdecls env ind]: arity of constructors excluding
/// parameters, including local defs.
pub fn constructors_nrealdecls(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Array[Int32] {
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  mip.mind_consnrealdecls
}

///|
/// [constructor_nallargs env (ind, j)]: including parameters, excluding
/// local defs.
pub fn constructor_nallargs(
  env : @kernel.Env,
  c : @kernel.Constructor,
) -> Int32 {
  let (mib, mip) = @kernel.lookup_mind_specif(env, c.ind)
  mip.mind_consnrealargs[c.idx - 1] + mib.mind_nparams
}

///|
/// [constructor_nalldecls env (ind, j)]: including params, including local
/// defs.
pub fn constructor_nalldecls(
  env : @kernel.Env,
  c : @kernel.Constructor,
) -> Int32 {
  let (mib, mip) = @kernel.lookup_mind_specif(env, c.ind)
  mip.mind_consnrealdecls[c.idx - 1] + mib.mind_params_ctxt.length()
}

///|
/// [constructor_nrealargs env (ind, j)]: excluding params, excluding local
/// defs.
pub fn constructor_nrealargs(
  env : @kernel.Env,
  c : @kernel.Constructor,
) -> Int32 {
  let (_, mip) = @kernel.lookup_mind_specif(env, c.ind)
  mip.mind_consnrealargs[c.idx - 1]
}

///|
/// [constructor_nrealdecls env (ind, j)]: excluding params, including local
/// defs.
pub fn constructor_nrealdecls(
  env : @kernel.Env,
  c : @kernel.Constructor,
) -> Int32 {
  let (_, mip) = @kernel.lookup_mind_specif(env, c.ind)
  mip.mind_consnrealdecls[c.idx - 1]
}

///|
/// [inductive_nrealargs env ind]: length of arity, excluding params,
/// excluding local defs.
pub fn inductive_nrealargs(env : @kernel.Env, ind : @kernel.Inductive) -> Int32 {
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  mip.mind_nrealargs
}

///|
/// [inductive_nallargs env ind]: full length of arity (w/o local defs).
pub fn inductive_nallargs(env : @kernel.Env, ind : @kernel.Inductive) -> Int32 {
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
  mib.mind_nparams + mip.mind_nrealargs
}

///|
/// [inductive_nparamdecls env ind]: number of parameters (with local defs).
pub fn inductive_nparamdecls(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Int32 {
  let (mib, _) = @kernel.lookup_mind_specif(env, ind)
  mib.mind_params_ctxt.length()
}

///|
/// [inductive_nalldecls env ind]: full length of arity (with local defs).
pub fn inductive_nalldecls(env : @kernel.Env, ind : @kernel.Inductive) -> Int32 {
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
  mib.mind_params_ctxt.length() + mip.mind_nrealdecls
}

///|
/// [get_template_instance mib u]
pub fn get_template_instance(
  mib : @kernel.MutualInductiveBody,
  u : @kernel.Instance,
) -> @kernel.Instance {
  match mib.mind_template {
    None => u
    Some(templ) => {
      guard u.is_empty() else {
        abort("assert false: Inductiveops.get_template_instance")
      }
      templ.template_defaults
    }
  }
}

///|
/// [inductive_paramdecls env (ind, u)]
pub fn inductive_paramdecls_e(
  env : @kernel.Env,
  ind : (@kernel.Inductive, @kernel.Instance),
) -> @kernel.RelContext {
  let (mib, _) = @kernel.lookup_mind_specif(env, ind.0)
  @kernel.inductive_paramdecls(mib, ind.1)
}

///|
/// [inductive_alldecls env (ind, u)]
pub fn inductive_alldecls(
  env : @kernel.Env,
  ind : (@kernel.Inductive, @kernel.Instance),
) -> @kernel.RelContext {
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind.0)
  let u = get_template_instance(mib, ind.1)
  @engine.Vars::subst_instance_context(u, mip.mind_arity_ctxt)
}

///|
/// [Context.Rel.to_tags]: [true] for local definitions, oldest first.
fn rel_context_to_tags(ctx : @kernel.RelContext) -> @list.List[Bool] {
  ctx.decls.rev_map(d => {
    match d {
      LocalDef(_) => true
      LocalAssum(_) => false
    }
  })
}

///|
/// [inductive_alltags env ind]
pub fn inductive_alltags(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> @list.List[Bool] {
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  rel_context_to_tags(mip.mind_arity_ctxt)
}

///|
/// [constructor_alltags env (ind, j)]
pub fn constructor_alltags(
  env : @kernel.Env,
  c : @kernel.Constructor,
) -> @list.List[Bool] {
  let (_, mip) = @kernel.lookup_mind_specif(env, c.ind)
  rel_context_to_tags(mip.mind_nf_lc[c.idx - 1].0)
}

///|
/// [inductive_has_local_defs env ind]
pub fn inductive_has_local_defs(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Bool {
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
  let l1 = mib.mind_params_ctxt.length() + mip.mind_nrealdecls
  let l2 = mib.mind_nparams + mip.mind_nrealargs
  l1 != l2
}

///|
/// [squash_elim_sort sigma squash rtnsort]
pub fn squash_elim_sort(
  sigma : @engine.EvarMap,
  squash : @kernel.Squash,
  rtnsort : @kernel.Sort,
) -> @engine.EvarMap raise {
  let add_unif_if_cannot_elim_into = (
    pb : (@engine.EvarMap, @kernel.Sort, @kernel.Sort) -> @engine.EvarMap raise,
    starget : @kernel.Sort,
  ) => {
    let q = starget.quality()
    let q2 = @engine.ESorts::quality(sigma, rtnsort)
    if sigma.elim_graph().eliminates_to(q, q2) {
      sigma
    } else {
      pb(sigma, starget, rtnsort)
    }
  }
  match squash {
    SquashToSet =>
      // Squashed inductive in Set, only happens with impredicative Set
      add_unif_if_cannot_elim_into((s, a, b) => s.set_eq_sort(a, b), Set)
    SquashToQuality(QConstant(QProp)) =>
      // Squashed inductive in Prop, return sort must be Prop or SProp
      add_unif_if_cannot_elim_into((s, a, b) => s.set_eq_sort(a, b), Prop)
    SquashToQuality(QConstant(QSProp)) =>
      // Squashed inductive in SProp, return sort must be SProp.
      add_unif_if_cannot_elim_into((s, a, b) => s.set_eq_sort(a, b), SProp)
    SquashToQuality(QConstant(QType)) =>
      // Sort poly squash to type
      add_unif_if_cannot_elim_into((s, a, b) => s.set_leq_sort(a, b), Set)
    SquashToQuality(QGlobal(_) as q) =>
      // sort poly squash to global
      add_unif_if_cannot_elim_into(
        (s, a, b) => s.set_leq_sort(a, b),
        @kernel.Sort::make(q, @kernel.Universe::make(@kernel.Level::set())),
      )
    SquashToQuality(QVar(q)) => {
      let q2 = @engine.ESorts::quality(sigma, rtnsort)
      let g = sigma.elim_graph()
      if g.eliminates_to(QVar(q), q2) {
        sigma
      } else {
        sigma.set_elim_to(QVar(q), q2)
      }
    }
  }
}

///|
/// [is_squashed sigma (specif, u)]
pub fn is_squashed(
  sigma : @engine.EvarMap,
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  u : @kernel.Instance,
) -> @kernel.Squash? {
  let ust = sigma.ustate()
  @kernel.is_squashed_gen(sigma.elim_graph(), q => ust.nf_quality(q), specif, u)
}

///|
/// [is_allowed_elimination sigma (specif, u) s]
pub fn is_allowed_elimination(
  sigma : @engine.EvarMap,
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  u : @kernel.Instance,
  s : @kernel.Sort,
) -> Bool {
  let (_, mip) = specif
  match mip.mind_record {
    PrimRecord(_) => true
    NotRecord | FakeRecord => {
      let s = @engine.ESorts::kind(sigma, s)
      let g = sigma.elim_graph()
      let ust = sigma.ustate()
      @kernel.allowed_elimination_gen(
        g,
        q => ust.nf_quality(q),
        @kernel.is_allowed_elimination_actions(g, s),
        specif,
        u,
        s,
      )
    }
  }
}

///|
fn is_elim_or_univ_error(e : Error) -> Bool {
  match e {
    @kernel.EliminationErrorExn(_) => true
    e => is_universe_error(e)
  }
}

///|
fn make_allowed_elimination_actions(
  sigma : @engine.EvarMap,
  s : @kernel.Sort,
) -> @kernel.AllowEliminationActions[@engine.EvarMap?] raise {
  let squashed_to_set_above = Some(sigma.set_leq_sort(s, Set)) catch {
    e => if is_elim_or_univ_error(e) { None } else { raise e }
  }
  {
    not_squashed: Some(sigma),
    squashed_to_set_below: Some(sigma),
    squashed_to_set_above,
    squashed_to_quality: indq => {
      let sq = @engine.ESorts::quality(sigma, s)
      if sigma.elim_graph().eliminates_to(indq, sq) {
        Some(sigma)
      } else {
        Some(
          // OCaml lets other errors than elimination / universe errors
          // escape; [set_elim_to] only raises those.
          sigma.set_elim_to(indq, sq),
        ) catch {
          e =>
            if is_elim_or_univ_error(e) {
              None
            } else {
              abort("Inductiveops.make_allowed_elimination: \{e}")
            }
        }
      }
    },
  }
}

///|
/// [make_allowed_elimination sigma (specif, u) s]
pub fn make_allowed_elimination(
  sigma : @engine.EvarMap,
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  u : @kernel.Instance,
  s : @kernel.Sort,
) -> @engine.EvarMap? raise {
  let (_, mip) = specif
  match mip.mind_record {
    PrimRecord(_) => Some(sigma)
    NotRecord | FakeRecord => {
      let ust = sigma.ustate()
      @kernel.allowed_elimination_gen(
        sigma.elim_graph(),
        q => ust.nf_quality(q),
        make_allowed_elimination_actions(sigma, s),
        specif,
        u,
        @engine.ESorts::kind(sigma, s),
      )
    }
  }
}

///|
/// [elim_sort (mib, mip)] (questionable for sort poly inductives).
pub fn elim_sort(
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
) -> @engine.QualityOrSet {
  let (mib, mip) = specif
  let is_record = match mip.mind_record {
    NotRecord | FakeRecord => false
    PrimRecord(_) => true
  }
  fn types_prod(t : @kernel.Constr) -> @list.List[@kernel.Constr] {
    match t {
      Prod(_, ct, t) => types_prod(t).prepend(ct)
      _ => @list.List([])
    }
  }

  let has_args = () => {
    let field_types = types_prod(mip.mind_user_lc[0]).drop(mib.mind_nparams)
    field_types.any(t => types_prod(t).length() > 1)
  }
  // Allow large elimination on non-squashed inductives except when it's a
  // primitive record in SProp such that any of its "subconstructors" has
  // arguments.
  if mip.mind_squashed is None &&
    !(is_record && has_args() && mip.mind_sort.is_sprop()) {
    @engine.quality_or_set_qtype
  } else if mip.mind_sort.is_set() {
    QSet
  } else {
    @engine.QualityOrSet::of_quality(mip.mind_sort.quality())
  }
}

///|
/// [top_allowed_sort env ind]
pub fn top_allowed_sort(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> @engine.QualityOrSet {
  elim_sort(@kernel.lookup_mind_specif(env, ind))
}

///|
/// [constant_sorts_below top]
pub fn constant_sorts_below(
  top : @engine.QualityOrSet,
) -> @list.List[@engine.QualityOrSet] {
  @list.List(@engine.quality_or_set_all_constants).filter(q => {
    top.eliminates_to(q)
  })
}

///|
/// [sorts_for_schemes specif]
pub fn sorts_for_schemes(
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
) -> @list.List[@engine.QualityOrSet] {
  constant_sorts_below(elim_sort(specif))
}

///|
fn has_valid_relevance(
  sigma : @engine.EvarMap,
  ind_relevance : @kernel.Relevance,
  flds : Array[@kernel.Relevance],
) -> Bool {
  match @engine.ERelevance::kind(sigma, ind_relevance) {
    Irrelevant => true
    Relevant =>
      flds.iter().any(r => @engine.ERelevance::kind(sigma, r) is Relevant)
    RelevanceVar(qv) =>
      flds
      .iter()
      .all(r => {
        match @engine.ERelevance::kind(sigma, r) {
          Relevant => true
          Irrelevant => false
          RelevanceVar(qv2) => qv == qv2
        }
      })
  }
}

///|
/// [always_dependent_elim (mib, mip)]
pub fn always_dependent_elim(
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
) -> Bool {
  let (_, mip) = specif
  match mip.mind_record {
    NotRecord | FakeRecord => true
    PrimRecord(has_eta~, ..) =>
      match has_eta {
        AlwaysEta => true
        NoEta | MaybeEta => mip.mind_relevance is Irrelevant
      }
  }
}

///|
/// [has_dependent_elim sigma (mib, mip) u]
pub fn has_dependent_elim(
  sigma : @engine.EvarMap,
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  u : @kernel.Instance,
) -> Bool {
  let (_, mip) = specif
  match mip.mind_record {
    NotRecord | FakeRecord => true
    PrimRecord(has_eta~, relevances~, ..) =>
      match has_eta {
        AlwaysEta => true
        NoEta => {
          let ind_relevance = @engine.Vars::subst_instance_relevance(
            u,
            mip.mind_relevance,
          )
          @engine.ERelevance::is_irrelevant(sigma, ind_relevance)
        }
        MaybeEta => {
          let ind_relevance = @engine.Vars::subst_instance_relevance(
            u,
            mip.mind_relevance,
          )
          let flds = relevances.map(r => {
            @engine.Vars::subst_instance_relevance(u, r)
          })
          has_valid_relevance(sigma, ind_relevance, flds)
        }
      }
  }
}

///|
/// [make_case_info env ind style]: annotation for cases.
pub fn make_case_info(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  style : @kernel.CaseStyle,
) -> @kernel.CaseInfo {
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
  {
    ind,
    npar: mib.mind_nparams,
    cstr_ndecls: mip.mind_consnrealdecls,
    cstr_nargs: mip.mind_consnrealargs,
    style,
  }
}

///|
/// [constructor_summary]
pub(all) struct ConstructorSummary {
  cs_name : String
  cs_cstr : (@kernel.Constructor, @kernel.Instance)
  cs_params : @list.List[@kernel.Constr]
  cs_nargs : Int32
  cs_args : @kernel.RelContext
  cs_concl_realargs : Array[@kernel.Constr]
}

///|
/// [lift_constructor n cs]
pub fn lift_constructor(
  n : Int32,
  cs : ConstructorSummary,
) -> ConstructorSummary {
  {
    cs_name: cs.cs_name,
    cs_cstr: cs.cs_cstr,
    cs_params: cs.cs_params.map(c => @kernel.lift(n, c)),
    cs_nargs: cs.cs_nargs,
    cs_args: @engine.Vars::lift_rel_context(n, cs.cs_args),
    cs_concl_realargs: cs.cs_concl_realargs.map(c => {
      @kernel.liftn(n, cs.cs_nargs + 1, c)
    }),
  }
}

///|
/// [Context.Rel.chop_nhyps n ctx]: the [n] oldest assumptions (with the
/// let-ins among them) and the rest.
fn rel_context_chop_nhyps(
  n : Int32,
  ctx : @kernel.RelContext,
) -> (@kernel.RelContext, @kernel.RelContext) {
  // OCaml works on the list (most recent first) from its tail.
  let decls = ctx.decls.rev().to_array()
  let mut k = 0
  let mut i = 0
  while k < n {
    guard i < decls.length() else {
      abort("Context.Rel.chop_nhyps: not enough hypotheses")
    }
    if decls[i] is LocalAssum(_) {
      k = k + 1
    }
    i = i + 1
  }
  let before = @kernel.RelContext::of_oldest_first(decls[0:i].to_owned())
  let after = @kernel.RelContext::of_oldest_first(decls[i:].to_owned())
  (before, after)
}

///|
/// [subst_of_rel_context_instance_list sign params]
fn subst_of_rel_context_instance_list(
  sign : @kernel.RelContext,
  params : @list.List[@kernel.Constr],
) -> Array[@kernel.Constr] {
  @kernel.subst_of_rel_context_instance(sign, params.to_array())
}

///|
/// Accept either all parameters or only recursively uniform ones.
fn instantiate_params(
  t : @kernel.Constr,
  params : @list.List[@kernel.Constr],
  sign : @kernel.RelContext,
) -> @kernel.Constr {
  let nnonrecpar = sign.nhyps() - params.length()
  // Adjust the signature if recursively non-uniform parameters are not here
  let (_, sign) = rel_context_chop_nhyps(nnonrecpar, sign)
  let (_, t) = @kernel.decompose_prod_n_decls(sign.length(), t)
  let subst = subst_of_rel_context_instance_list(sign, params)
  @kernel.substl(subst, t)
}

///|
/// [instantiate_constructor_params (cstr, u) (mib, mip) params]
pub fn instantiate_constructor_params(
  cstr : @kernel.Constructor,
  u : @kernel.Instance,
  specif : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  params : @list.List[@kernel.Constr],
) -> @kernel.Constr raise @lib.UserError {
  let typi = mis_nf_constructor_type(cstr, u, specif)
  let ctx = @engine.Vars::subst_instance_context(u, specif.0.mind_params_ctxt)
  instantiate_params(typi, params, ctx)
}

///|
/// [get_constructor ((ind, u), mib, mip, params) j]
pub fn get_constructor(
  indu : (@kernel.Inductive, @kernel.Instance),
  mib : @kernel.MutualInductiveBody,
  mip : @kernel.OneInductiveBody,
  params : @list.List[@kernel.Constr],
  j : Int32,
) -> ConstructorSummary {
  let (ind, u) = indu
  guard j <= mip.mind_consnames.length() else {
    abort("assert false: Inductiveops.get_constructor")
  }
  let cstr : @kernel.Constructor = { ind, idx: j, }
  let typi = instantiate_constructor_params(cstr, u, (mib, mip), params) catch {
    _ => abort("Inductiveops.get_constructor: not enough constructors")
  }
  let (args, ccl) = @kernel.decompose_prod_decls(typi)
  let (_, allargs) = @kernel.decompose_app(ccl)
  let vargs = @list.List(allargs).drop(params.length())
  {
    cs_name: mip.mind_consnames[j - 1],
    cs_cstr: (cstr, u),
    cs_params: params,
    cs_nargs: args.length(),
    cs_args: args,
    cs_concl_realargs: vargs.to_array(),
  }
}

///|
/// [get_constructors env (ind, params)]
pub fn get_constructors(
  env : @kernel.Env,
  indf : InductiveFamily,
) -> Array[ConstructorSummary] {
  let (ind, params) = indf
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind.0)
  Array::makei(mip.mind_consnames.length(), j => {
    get_constructor(ind, mib, mip, params, j + 1)
  })
}

///|
/// [get_projections env ind]
pub fn get_projections(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Array[(@kernel.ProjRepr, @kernel.Relevance)]? {
  env.get_projections(ind)
}

///|
/// [Internal.nf_relevance sigma r]
fn internal_nf_relevance(
  sigma : @engine.EvarMap,
  r : @kernel.Relevance,
) -> @kernel.Relevance {
  match r {
    RelevanceVar(q) =>
      if sigma.ustate().is_above_prop(q) {
        Relevant
      } else {
        r
      }
    Irrelevant | Relevant => r
  }
}

///|
/// [Internal.should_invert_case env sigma r ci]
fn internal_should_invert_case(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.Relevance,
  ci : @kernel.CaseInfo,
) -> Bool {
  internal_nf_relevance(sigma, r) is Relevant &&
  ({
    let (mib, mip) = @kernel.lookup_mind_specif(env, ci.ind)
    // mind_relevance cannot be a pseudo sort poly variable so don't use
    // check_relevance
    mip.mind_relevance is Irrelevant &&
    (match mip.mind_nf_lc.length() {
      0 => true
      1 => mip.mind_nf_lc[0].0.length() == mib.mind_params_ctxt.length()
      _ => false
    })
  })
}

///|
/// [make_case_invert env sigma indt ~case_relevance ci]
pub fn make_case_invert(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indt : InductiveType,
  case_relevance~ : @kernel.Relevance,
  ci : @kernel.CaseInfo,
) -> @kernel.CaseInvert {
  let IndType(_, indices) = indt
  let r = @engine.ERelevance::kind(sigma, case_relevance)
  if internal_should_invert_case(env, sigma, r, ci) {
    CaseInvert(indices.to_array())
  } else {
    NoInvert
  }
}

///|
fn make_project(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  pred : @kernel.Constr,
  c : @kernel.Constr,
  branches : Array[@kernel.Constr],
  ps : Array[(@kernel.ProjRepr, @kernel.Relevance)],
) -> @kernel.Constr raise {
  guard branches.length() == 1 else {
    abort("assert false: Inductiveops.make_project")
  }
  let (na, ty, t) = @engine.dest_lambda(sigma, pred)
  let (_, u) = @engine.dest_ind(sigma, @engine.decompose_app_e(sigma, ty).0)
  let (_, mip) as specif = @kernel.lookup_mind_specif(env, ind)
  if !@engine.Vars::noccurn(sigma, 1, t) &&
    !has_dependent_elim(sigma, specif, u) {
    error_not_allowed_dependent_elimination(env, sigma, false, ind)
  }
  let branch = branches[0]
  let (ctx, br) = @engine.decompose_lambda_n_decls_e(
    sigma,
    mip.mind_consnrealdecls[0],
    branch,
  )
  let mk_proj = (i : Int32, c : @kernel.Constr) => {
    let (p, r) = ps[i]
    let r = @engine.Vars::subst_instance_relevance(u, r)
    @engine.mk_proj({ repr: p, unfolded: true, }, r, c)
  }
  let proj = match @engine.kind(sigma, br) {
    Rel(i) => {
      let decls = ctx.decls
      if i - 1 > decls.length() {
        None
      } else {
        match decls.drop(i - 1) {
          Empty => None
          // XXX Maybe we should produce the applied constant for this letin
          // pseudoprojection?
          More(LocalDef(_), ..) => None
          // This match is just a projection
          More(LocalAssum(_), tail=ctx2) =>
            Some(mk_proj(@kernel.RelContext::{ decls: ctx2, }.nhyps(), c))
        }
      }
    }
    _ => None
  }
  match proj {
    Some(proj) => proj
    None => {
      // List.fold_right over ctx (most recent first): process the oldest
      // declaration first.
      let mut i = 0
      let mut j = 1
      let mut ctx2 : @list.List[@kernel.RelDecl] = @list.List([])
      for decl in ctx.decls.rev() {
        match decl {
          LocalAssum(na, ty) => {
            let t = mk_proj(i, @engine.mk_rel(j))
            ctx2 = ctx2.prepend(LocalDef(na, t, @kernel.liftn(1, j, ty)))
            i = i + 1
            j = j + 1
          }
          LocalDef(na, b, ty) => {
            ctx2 = ctx2.prepend(
              LocalDef(na, @kernel.liftn(1, j, b), @kernel.liftn(1, j, ty)),
            )
            j = j + 1
          }
        }
      }
      @engine.mk_letin(
        na,
        c,
        ty,
        @engine.it_mk_lambda_or_letin_e(
          @kernel.liftn(1, mip.mind_consnrealdecls[0] + 1, br),
          { decls: ctx2, },
        ),
      )
    }
  }
}

///|
/// [simple_make_case_or_project env sigma ci pred invert c branches]
pub fn simple_make_case_or_project(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ci : @kernel.CaseInfo,
  pred : (@kernel.Constr, @kernel.Relevance),
  invert : @kernel.CaseInvert,
  c : @kernel.Constr,
  branches : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  let ind = ci.ind
  match get_projections(env, ind) {
    None =>
      @engine.contract_case_e(env, sigma, {
        ci,
        ret: pred.0,
        ret_relevance: pred.1,
        invert,
        scrutinee: c,
        branches,
      })
    Some(ps) => make_project(env, sigma, ind, pred.0, c, branches, ps)
  }
}

///|
/// [make_case_or_project env sigma indt ci pred c branches]
pub fn make_case_or_project(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indt : InductiveType,
  ci : @kernel.CaseInfo,
  pred : (@kernel.Constr, @kernel.Relevance),
  c : @kernel.Constr,
  branches : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  let ind = ind_of_ind_type(indt)
  match get_projections(env, ind) {
    None => {
      let invert = make_case_invert(env, sigma, indt, case_relevance=pred.1, ci)
      @engine.contract_case_e(env, sigma, {
        ci,
        ret: pred.0,
        ret_relevance: pred.1,
        invert,
        scrutinee: c,
        branches,
      })
    }
    Some(ps) => make_project(env, sigma, ind, pred.0, c, branches, ps)
  }
}

///|
/// [substnl_rel_context subst n sign]: substitution in a signature.
fn ind_substnl_rel_context(
  subst : Array[@kernel.Constr],
  n : Int32,
  sign : @kernel.RelContext,
) -> @kernel.RelContext {
  let oldest = sign.oldest_first()
  let res = []
  for k, d in oldest {
    res.push(@engine.Vars::substnl_decl(subst, n + k, d))
  }
  @kernel.RelContext::of_oldest_first(res)
}

///|
/// [get_arity env ((ind, u), params)]
pub fn get_arity(
  env : @kernel.Env,
  indf : InductiveFamily,
) -> @kernel.RelContext {
  let ((ind, u), params) = indf
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
  // Dynamically detect if called with an instance of recursively uniform
  // parameter only or also of recursively non-uniform parameters
  let nparams = params.length()
  let parsign = if nparams == mib.mind_nparams {
    @kernel.inductive_paramdecls(mib, u)
  } else {
    guard nparams == mib.mind_nparams_rec else {
      abort("assert false: Inductiveops.get_arity")
    }
    @kernel.inductive_nonrec_rec_paramdecls(mib, u).1
  }
  let arproperlength = mip.mind_arity_ctxt.length() - parsign.length()
  let arsign = mip.mind_arity_ctxt.firstn(arproperlength)
  let subst = subst_of_rel_context_instance_list(parsign, params)
  let arsign = @engine.Vars::subst_instance_context(u, arsign)
  ind_substnl_rel_context(subst, 0, arsign)
}

///|
/// [Context.Rel.instance_list mkRel 0 ctx]
fn rel_instance_list(ctx : @kernel.RelContext) -> @list.List[@kernel.Constr] {
  @list.List(ctx.instance(0))
}

///|
/// [build_dependent_constructor cs]
pub fn build_dependent_constructor(cs : ConstructorSummary) -> @kernel.Constr {
  @engine.applist(
    @engine.mk_construct_u(cs.cs_cstr.0, cs.cs_cstr.1),
    cs.cs_params
    .map(c => @kernel.lift(cs.cs_nargs, c))
    .concat(rel_instance_list(cs.cs_args)),
  )
}

///|
/// [build_dependent_inductive env indf]
pub fn build_dependent_inductive(
  env : @kernel.Env,
  indf : InductiveFamily,
) -> @kernel.Constr {
  let (ind, params) = indf
  let arsign = get_arity(env, indf)
  let nrealargs = arsign.length()
  @engine.applist(
    @engine.mk_ind_u(ind.0, ind.1),
    params
    .map(c => @kernel.lift(nrealargs, c))
    .concat(rel_instance_list(arsign)),
  )
}

///|
/// [make_arity_signature env sigma dep indf]: the arity of an elimination
/// predicate.
pub fn make_arity_signature(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  dep : Bool,
  indf : InductiveFamily,
) -> @kernel.RelContext raise {
  let arsign = get_arity(env, indf)
  let r = relevance_of_inductive(env, indf.0)
  let anon : @kernel.BinderAnnot = { name: Anonymous, relevance: r, }
  if dep {
    // We need names everywhere
    @engine.name_context(env, sigma, {
      decls: arsign.decls.prepend(
        LocalAssum(anon, build_dependent_inductive(env, indf)),
      ),
    })
  } else {
    // No need to enforce names
    arsign
  }
}

///|
/// [make_arity env sigma dep indf s]
pub fn make_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  dep : Bool,
  indf : InductiveFamily,
  s : @kernel.Sort,
) -> @kernel.Constr raise {
  @engine.it_mk_prod_or_letin_e(
    @engine.mk_sort(s),
    make_arity_signature(env, sigma, dep, indf),
  )
}

///|
/// [compute_projections env ind]: from a rel context describing the
/// constructor arguments, build an expansion function.
pub fn compute_projections(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Array[(@kernel.Constr, @kernel.Constr)] {
  let mib = env.lookup_mind(ind.mind)
  let u = @kernel.make_abstract_instance(
    @kernel.inductive_polymorphic_context(mib),
  )
  let pkt = mib.mind_packets[ind.idx]
  let x : @kernel.BinderAnnot = match pkt.mind_record {
    NotRecord | FakeRecord =>
      abort(
        "Anomaly: Trying to build primitive projections for a non-primitive record",
      )
    PrimRecord(id~, ..) => { name: Name(id), relevance: pkt.mind_relevance, }
  }
  let params = mib.mind_params_ctxt
  let (ctx0, _) = pkt.mind_nf_lc[0]
  let ctx = ctx0.firstn(pkt.mind_consnrealdecls[0])
  let paramslet = ctx0.skipn(pkt.mind_consnrealdecls[0])
  // [ty] = [Ind inst] is typed in context [params]
  let indty = {
    let inst = paramslet.instance(0)
    let indu = @engine.mk_ind_u(ind, u)
    @kernel.mk_app(indu, inst)
  }
  // List.fold_right over ctx: oldest declaration first.
  let mut proj_arg = 0
  let mut j = 1
  let pbs = []
  let subst = []
  for decl in ctx.oldest_first() {
    match decl {
      LocalDef(_, c, _) => {
        let c = @kernel.liftn(1, j, c)
        let sa = subst.copy()
        sa.rev_in_place()
        let c1 = @kernel.substl(sa, c)
        subst.push(c1)
        j = j + 1
      }
      LocalAssum(na, t) =>
        match na.name {
          Name(_) => {
            let proj_relevant = na.relevance
            let kn : @kernel.ProjRepr = {
              ind,
              npars: mib.mind_nparams,
              arg: proj_arg,
            }
            let t = @kernel.liftn(1, j, t)
            let sa = subst.copy()
            sa.rev_in_place()
            let ty = @kernel.substl(sa, t)
            let term = @engine.mk_proj(
              { repr: kn, unfolded: true, },
              proj_relevant,
              @engine.mk_rel(1),
            )
            let fterm = @engine.mk_proj(
              { repr: kn, unfolded: false, },
              proj_relevant,
              @engine.mk_rel(1),
            )
            let etab = @engine.it_mk_lambda_or_letin_e(
              @engine.mk_lambda(x, indty, term),
              params,
            )
            let etat = @engine.it_mk_prod_or_letin_e(
              @engine.mk_prod(x, indty, ty),
              params,
            )
            pbs.push((etab, etat))
            subst.push(fterm)
            proj_arg = proj_arg + 1
            j = j + 1
          }
          Anonymous =>
            abort(
              "Anomaly: Trying to build primitive projections for a non-primitive record",
            )
        }
    }
  }
  pbs
}

///|
/// [extract_mrectype sigma t]: [None] stands for [Not_found].
pub fn extract_mrectype(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])? {
  let (t, l) = @engine.decompose_app_list(sigma, t)
  match @engine.kind(sigma, t) {
    Ind(ind, u) => Some(((ind, u), l))
    _ => None
  }
}

///|
/// [find_mrectype_vect env sigma c]: [None] stands for [Not_found].
pub fn find_mrectype_vect(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), Array[@kernel.Constr])? raise {
  // a [Not_found] of the reduction is the [Not_found] of this function
  let c = whd_all(env, sigma, c) catch {
    @library.NotFound => return None
    e => raise e
  }
  let (t, l) = @engine.decompose_app_e(sigma, c)
  match @engine.kind(sigma, t) {
    Ind(ind, u) => Some(((ind, u), l))
    _ => None
  }
}

///|
/// [find_mrectype env sigma c]: [None] stands for [Not_found].
pub fn find_mrectype(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])? raise {
  find_mrectype_vect(env, sigma, c).map(p => (p.0, @list.List(p.1)))
}

///|
/// [find_rectype env sigma c]: [None] stands for [Not_found].
pub fn find_rectype(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> InductiveType? raise {
  // a [Not_found] of the reduction is the [Not_found] of this function
  let c = whd_all(env, sigma, c) catch {
    @library.NotFound => return None
    e => raise e
  }
  let (t, l) = @engine.decompose_app_list(sigma, c)
  match @engine.kind(sigma, t) {
    Ind(ind, u) => {
      let (mib, _) = @kernel.lookup_mind_specif(env, ind)
      if mib.mind_nparams > l.length() {
        return None
      }
      let par = l.take(mib.mind_nparams)
      let rargs = l.drop(mib.mind_nparams)
      Some(IndType(((ind, u), par), rargs))
    }
    _ => None
  }
}

///|
/// [type_of_projection_constant env (p, u)]
pub fn type_of_projection_constant(
  env : @kernel.Env,
  p : @kernel.Projection,
  u : @kernel.Instance,
) -> @kernel.Constr {
  let (_, pty) = env.lookup_projection(p)
  @kernel.subst_instance_constr(u, pty)
}

///|
/// [type_of_projection_knowing_arg env sigma p c ty]: [None] stands for
/// OCaml's [Invalid_argument "type_of_projection_knowing_arg_type: not an
/// inductive type"].
pub fn type_of_projection_knowing_arg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Projection,
  c : @kernel.Constr,
  ty : @kernel.Constr,
) -> @kernel.Constr? raise {
  guard find_rectype(env, sigma, ty) is Some(IndType(pars, _)) else {
    return None
  }
  let ((_, u), pars) = dest_ind_family(pars)
  let subst = [c] + pars.rev().to_array()
  Some(@kernel.substl(subst, type_of_projection_constant(env, p, u)))
}

///|
/// [find_inductive env sigma c]: [None] stands for [Not_found].
pub fn find_inductive(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])? raise {
  // a [Not_found] of the reduction is the [Not_found] of this function
  let c = whd_all(env, sigma, c) catch {
    @library.NotFound => return None
    e => raise e
  }
  let (t, l) = @engine.decompose_app_list(sigma, c)
  match @engine.kind(sigma, t) {
    Ind(ind, u) if !(@kernel.lookup_mind_specif(env, ind).0.mind_finite
      is CoFinite) => Some(((ind, u), l))
    _ => None
  }
}

///|
/// [find_coinductive env sigma c]: [None] stands for [Not_found].
pub fn find_coinductive(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])? raise {
  // a [Not_found] of the reduction is the [Not_found] of this function
  let c = whd_all(env, sigma, c) catch {
    @library.NotFound => return None
    e => raise e
  }
  let (t, l) = @engine.decompose_app_list(sigma, c)
  match @engine.kind(sigma, t) {
    Ind(ind, u) if @kernel.lookup_mind_specif(env, ind).0.mind_finite
      is CoFinite => Some(((ind, u), l))
    _ => None
  }
}

///|
/// [arity_of_case_predicate env (ind, params) dep k]: the type of Case
/// predicates.
pub fn arity_of_case_predicate(
  env : @kernel.Env,
  indf : InductiveFamily,
  dep : Bool,
  k : @kernel.Sort,
) -> @kernel.Constr {
  let arsign = get_arity(env, indf)
  let r = relevance_of_inductive(env, indf.0)
  let mind = build_dependent_inductive(env, indf)
  let concl = if dep {
    @engine.mk_arrow(mind, r, @engine.mk_sort(k))
  } else {
    @engine.mk_sort(k)
  }
  @engine.it_mk_prod_or_letin_e(concl, arsign)
}

///|
/// [control_only_guard env sigma c]: checks that a well-typed term
/// verifies the guard conditions of its fixpoints and cofixpoints.
pub fn control_only_guard(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Unit raise {
  let evars = sigma.evar_handler()
  let c = @engine.nf_evar(sigma, c)
  let failure : Ref[(@kernel.Env, @kernel.TypeErrorKind)?] = { val: None, }
  let check_fix_cofix = (e : @kernel.Env, c : @kernel.Constr) => {
    // [c] has already been normalized upfront
    try {
      match c {
        CoFix(cofix) => @kernel.check_cofix(e, cofix, evars~)
        Fix(fix) => @kernel.check_fix(e, fix, evars~)
        _ => ()
      }
    } catch {
      @kernel.TypeError(env, err) => failure.val = Some((env, err))
      err => raise err
    }
  }
  let push_rel : (@kernel.RelDecl, @kernel.Env) -> @kernel.Env raise = (d, env) => {
    @engine.push_rel(d, env)
  }
  fn iter(env : @kernel.Env, c : @kernel.Constr) -> Unit raise {
    if failure.val is Some(_) {
      return
    }
    check_fix_cofix(env, c)
    @engine.fold_constr_with_full_binders(
      env,
      sigma,
      push_rel,
      (env, _, c) => iter(env, c),
      env,
      (),
      c,
    )
  }

  iter(env, c)
  match failure.val {
    Some((env, e)) =>
      raise PretypeError(env, sigma, TypingError(of_type_error(e)))
    None => ()
  }
}

///|
/// [paramdecls_fresh_template sigma (mib, u)]: generalize template
/// polymorphic universe variables, substitute the instance, and return the
/// context of parameters, the new evar map, and the substitution for the
/// template variables if there is one.
pub fn paramdecls_fresh_template(
  sigma : @engine.EvarMap,
  mib : @kernel.MutualInductiveBody,
  u : @kernel.Instance,
) -> (@engine.EvarMap, @kernel.RelContext, @kernel.TemplateSubst?) raise {
  match mib.mind_template {
    None => {
      let params = @kernel.inductive_paramdecls(mib, u)
      (sigma, params, None)
    }
    Some(templ) => {
      guard u.is_empty() else {
        abort("assert false: Inductiveops.paramdecls_fresh_template")
      }
      let mut sigma = sigma
      let univs : Array[
        (@kernel.Sort) -> @kernel.TemplateUniv raise @kernel.TypeError,
      ] = []
      for arg in templ.template_param_arguments {
        match arg {
          None =>
            univs.push(_ => {
              abort("assert false: Inductiveops.paramdecls_fresh_template")
            })
          Some(s) => {
            let univ = match @kernel.template_bind_kind(s).1 {
              None => @kernel.Universe::make(@kernel.Level::set())
              Some(_) => {
                let (sigma2, l) = sigma.new_univ_level_variable(
                  @engine.univ_rigid,
                )
                sigma = sigma2
                @kernel.Universe::make(l)
              }
            }
            univs.push(_ => TemplateUniv(univ))
          }
        }
      }
      let (csts, params, sub) = @kernel.instantiate_template_universes(
        mib, univs,
      )
      let sigma = sigma.add_poly_constraints(src=Internal, csts)
      (sigma, params, Some(sub))
    }
  }
}
