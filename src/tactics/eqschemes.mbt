// Port of tactics/eqschemes.ml: the schemes related to equality inductive
// types (dependent rewriting, rewriting on arbitrary equality types,
// symmetry, congruence).
//
// See the upstream file for the design notes on the various rewriting
// schemes; the comments describing each scheme are kept below.
//
// Deviations:
// * The scheme kinds are top-level [let]s, as in OCaml; their declaration
//   cannot fail at initialisation, so an error there aborts.
// * Terms are kernel terms built with the kernel constructors;
//   [mkNamedLambda]/[mkNamedProd] are private helpers ([Term.mkNamed*]).
// * [Globnames.destIndRef] on [core.eq.type] and [destProd] on the type of
//   a scheme constant raise [Failure("destIndRef")] / [DestKO], as
//   upstream. The [List.chop], [List.nth] and [destConst] failures, which
//   cannot happen (see the sites), [assert false] and [anomaly] abort.
// * [Inductiveops.Internal.should_invert_case] is reached through
//   [@pretyping.make_case_invert], which builds the same [CaseInvert] from
//   the given indices.
// * [UnivGen.fresh_global_instance] cannot fail on a scheme constant (it
//   raises only on explicit instances of the wrong length); a failure
//   aborts.

///|
let eqsch_hid : String = "H"

///|
let eqsch_xid : String = "X"

///|
fn eqsch_default_id_of_sort(q : @kernel.Quality) -> String {
  match q {
    QConstant(QSProp) | QConstant(QProp) => eqsch_hid
    QConstant(QType) | QVar(_) | QGlobal(_) => eqsch_xid
  }
}

///|
fn eqsch_default_id_of_ind(
  ind : @kernel.Inductive,
  mip : @kernel.OneInductiveBody,
) -> String {
  eqsch_default_id_of_sort(pseudo_sort_quality_for_elim(ind, mip))
}

///|
fn eqsch_fresh(
  _env : @kernel.Env,
  id : String,
  avoid : @sorted_set.SortedSet[String],
) -> (String, @sorted_set.SortedSet[String]) {
  let freshid = @engine.next_global_ident_away(
    @library.Global::safe_env(),
    id,
    avoid,
  )
  (freshid, avoid.insert(freshid))
}

///|
/// The universes of a scheme are rigid universes of its universe state.
fn[A] eqsch_fresh_in(
  uctx : @engine.UState,
  f : (@engine.Supply) -> (@engine.Supply, (A, @engine.SortContextSet)),
) -> (@engine.UState, A) raise {
  uctx.with_fresh_context(UnivRigid, f)
}

///|
fn eqsch_enforce_leq(
  uctx : @engine.UState,
  u : @kernel.Universe,
  v : @kernel.Universe,
) -> @engine.UState raise {
  let csts = @engine.univ_subst_enforce_leq(u, v, @sorted_set.SortedSet::empty())
  uctx.merge_universe_context_set(sideff=false, UnivRigid, {
    levels: @sorted_set.SortedSet::empty(),
    constraints: csts,
  })
}

///|
fn eqsch_fresh_inductive(
  uctx : @engine.UState,
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> (@engine.UState, (@kernel.Inductive, @kernel.Instance)) raise {
  eqsch_fresh_in(uctx, s => @engine.fresh_inductive_instance(s, env, ind))
}

///|
/// [List.chop n ctx] on a rel context (most recent declarations first).
fn eqsch_chop_ctx(
  n : Int,
  ctx : @kernel.RelContext,
) -> (@kernel.RelContext, @kernel.RelContext) {
  if n < 0 || ctx.length() < n {
    abort("Eqschemes: List.chop")
  }
  (ctx.firstn(n), ctx.skipn(n))
}

///|
fn[A] eqsch_chop_array(n : Int, l : Array[A]) -> (Array[A], Array[A]) {
  if n < 0 || l.length() < n {
    abort("Eqschemes: List.chop")
  }
  (l[:n].to_owned(), l[n:].to_owned())
}

///|
fn eqsch_mk_ind_u(indu : (@kernel.Inductive, @kernel.Instance)) -> @kernel.Constr {
  Ind(indu.0, indu.1)
}

///|
/// [mkConstructUi (indu, 1)]
fn eqsch_mk_construct_ui(
  indu : (@kernel.Inductive, @kernel.Instance),
  i : Int,
) -> @kernel.Constr {
  Construct({ ind: indu.0, idx: i }, indu.1)
}

///|
fn eqsch_mk_lambda_or_letin(
  d : @kernel.RelDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match d {
    LocalAssum(na, t) => Lambda(na, t, c)
    LocalDef(na, b, t) => LetIn(na, b, t, c)
  }
}

///|
/// [Term.mkNamedLambda]
fn eqsch_mk_named_lambda(
  id : String,
  r : @kernel.Relevance,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  Lambda({ name: Name(id), relevance: r }, t, @kernel.subst_vars([id], c))
}

///|
/// [Term.mkNamedProd]
fn eqsch_mk_named_prod(
  id : String,
  r : @kernel.Relevance,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  Prod({ name: Name(id), relevance: r }, t, @kernel.subst_vars([id], c))
}

///|
/// [mkCase (Inductive.contract_case env (ci, (p, r), iv, c, br))]
fn eqsch_mk_case(
  env : @kernel.Env,
  ci : @kernel.CaseInfo,
  p : @kernel.Constr,
  r : @kernel.Relevance,
  iv : @kernel.CaseInvert,
  c : @kernel.Constr,
  br : Array[@kernel.Constr],
) -> @kernel.Constr {
  let (ci, u, pms, p, iv, c, br) = @kernel.contract_case(env, {
    ci,
    ret: p,
    ret_relevance: r,
    invert: iv,
    scrutinee: c,
    branches: br,
  })
  Case(ci, u, pms, p, iv, c, br)
}

///|
fn eqsch_applist(
  f : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @kernel.Constr {
  @kernel.mk_app(f, args)
}

///|
fn eqsch_build_dependent_inductive(
  ind : (@kernel.Inductive, @kernel.Instance),
  specif : @kernel.MindSpecif,
) -> @kernel.Constr {
  let (mib, mip) = specif
  let (realargs, _) = eqsch_chop_ctx(mip.mind_nrealdecls, mip.mind_arity_ctxt)
  eqsch_applist(
    eqsch_mk_ind_u(ind),
    mib.mind_params_ctxt.instance(mip.mind_nrealdecls) + realargs.instance(0),
  )
}

///|
/// [maybe_template_instance uctx (mib, mip) u]: for a template polymorphic
/// inductive, an instance with fresh levels (universes of the scheme) to
/// substitute into the contexts copied from the inductive declaration.
fn eqsch_maybe_template_instance(
  uctx : @engine.UState,
  specif : @kernel.MindSpecif,
  u : @kernel.Instance,
) -> (@engine.UState, @kernel.Instance) raise {
  let (mib, _) = specif
  match mib.mind_template {
    None => (uctx, u)
    Some(templ) => {
      if !u.is_empty() {
        abort("Eqschemes.maybe_template_instance: assert")
      }
      let qdefaults = templ.template_defaults.quals
      let (_, ulen) = templ.template_context.size()
      eqsch_fresh_in(uctx, s => {
        let mut s = s
        let uinst = []
        for _ in 0..<ulen {
          let (s1, l) = s.fresh_level()
          s = s1
          uinst.push(l)
        }
        let inst : @kernel.Instance = { quals: qdefaults, univs: uinst }
        let us = @sorted_set.SortedSet::from_iter(uinst.iter())
        let csts = templ.template_context.instantiate(inst)
        (
          s,
          (
            inst,
            {
              qvars: @sorted_set.SortedSet::empty(),
              levels: us,
              csts,
            },
          ),
        )
      })
    }
  }
}

///|
fn eqsch_named_hd(
  env : @kernel.Env,
  t : @kernel.Constr,
  na : @kernel.Name,
) -> @kernel.Name raise {
  @engine.named_hd(env, @engine.EvarMap::from_env(env), t, na)
}

///|
fn eqsch_name_assumption(
  env : @kernel.Env,
  d : @kernel.RelDecl,
) -> @kernel.RelDecl raise {
  match d {
    LocalAssum(na, t) =>
      LocalAssum({ ..na, name: eqsch_named_hd(env, t, na.name) }, t)
    LocalDef(na, c, t) =>
      LocalDef({ ..na, name: eqsch_named_hd(env, c, na.name) }, c, t)
  }
}

///|
fn eqsch_name_context(
  env : @kernel.Env,
  hyps : @kernel.RelContext,
) -> @kernel.RelContext raise {
  let mut env = env
  let mut acc : @list.List[@kernel.RelDecl] = @list.List([])
  for d in hyps.decls.rev() {
    let d2 = eqsch_name_assumption(env, d)
    env = env.push_rel(d2)
    acc = acc.prepend(d2)
  }
  { decls: acc }
}

///|
fn eqsch_my_it_mk_lambda_or_letin(
  s : @kernel.RelContext,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.it_mk_lambda_or_letin(c, s)
}

///|
fn eqsch_my_it_mk_prod_or_letin(
  s : @kernel.RelContext,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.it_mk_prod_or_letin(c, s)
}

///|
fn eqsch_my_it_mk_lambda_or_letin_name(
  env : @kernel.Env,
  s : @kernel.RelContext,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  s.decls.fold(init=c, (c, d) => {
    eqsch_mk_lambda_or_letin(eqsch_name_assumption(env, d), c)
  })
}

///|
fn eqsch_get_rocq_eq(
  env : @kernel.Env,
  uctx : @engine.UState,
) -> (@kernel.Constr, @kernel.Constr, @engine.UState) raise {
  let eq = match @library.lib_ref("core.eq.type") {
    IndRef(ind) => ind
    _ => raise Failure("destIndRef")
  }
  let (uctx, eq) = eqsch_fresh_in(uctx, s => {
    @engine.fresh_inductive_instance(s, env, eq)
  })
  (eqsch_mk_ind_u(eq), eqsch_mk_construct_ui(eq, 1), uctx)
}

///|
fn eqsch_univ_of_eq(
  env : @kernel.Env,
  eq : @kernel.Constr,
) -> @kernel.Universe raise {
  let sigma = @engine.EvarMap::from_env(env)
  match @engine.kind(sigma, @pretyping.get_type_of(env, sigma, eq)) {
    Prod(_, t, _) =>
      match @engine.kind(sigma, t) {
        Sort(k) =>
          match @engine.ESorts::kind(sigma, k) {
            Type(u) => u
            _ => abort("Eqschemes.univ_of_eq: assert")
          }
        _ => abort("Eqschemes.univ_of_eq: assert")
      }
    _ => abort("Eqschemes.univ_of_eq: assert")
  }
}

// Check if an inductive type [ind] has the form
//
//   I q1..qm,p1..pn a1..an with one constructor
//   C : I q1..qm,p1..pn p1..pn
//
// in which case, a symmetry lemma is definable

///|
fn eqsch_error(msg : String) -> Unit raise {
  @lib.user_err(@lib.str(msg))
}

///|
/// The data of [get_sym_eq_data].
priv struct EqschSymEqData {
  specif : @kernel.MindSpecif
  nrealargs : Int
  realsign : @kernel.RelContext
  paramsctxt : @kernel.RelContext
  paramsctxt1 : @kernel.RelContext
  uctx : @engine.UState
}

///|
fn eqsch_get_sym_eq_data(
  env : @kernel.Env,
  uctx : @engine.UState,
  indu : (@kernel.Inductive, @kernel.Instance),
) -> EqschSymEqData raise {
  let (ind, u) = indu
  let specif = @kernel.lookup_mind_specif(env, ind)
  let (mib, mip) = specif
  let (uctx, u) = eqsch_maybe_template_instance(uctx, specif, u)
  if mib.mind_packets.length() != 1 || mip.mind_nf_lc.length() != 1 {
    eqsch_error("Not an inductive type with a single constructor.")
  }
  let arityctxt = @kernel.subst_instance_context(u, mip.mind_arity_ctxt)
  let (realsign, _) = eqsch_chop_ctx(mip.mind_nrealdecls, arityctxt)
  if realsign.decls.any(d => !d.is_local_assum()) {
    eqsch_error(
      "Inductive equalities with local definitions in arity not supported.",
    )
  }
  let (constrsign, ccl) = mip.mind_nf_lc[0]
  let (_, constrargs) = @kernel.decompose_app(ccl)
  if constrsign.length() != mib.mind_params_ctxt.length() {
    eqsch_error("Constructor must have no arguments") // This can be relaxed...
  }
  let (params, constrargs) = eqsch_chop_array(mib.mind_nparams, constrargs)
  if mip.mind_nrealargs > mib.mind_nparams {
    eqsch_error("Constructors arguments must repeat the parameters.")
  }
  let (_, params2) = eqsch_chop_array(
    mib.mind_nparams - mip.mind_nrealargs,
    params,
  )
  let paramsctxt = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
  let (paramsctxt1, _) = eqsch_chop_ctx(
    mib.mind_nparams - mip.mind_nrealargs,
    paramsctxt,
  )
  if !(params2 == constrargs) {
    eqsch_error("Constructors arguments must repeat the parameters.")
  }
  // nrealargs_ctxt and nrealargs are the same here
  {
    specif,
    nrealargs: mip.mind_nrealargs,
    realsign,
    paramsctxt,
    paramsctxt1,
    uctx,
  }
}

// Check if an inductive type [ind] has the form
//
//   I q1..qm a1..an with one constructor
//   C : I q1..qm b1..bn
//
// in which case it expresses the equalities ai=bi, but not in a way such
// that symmetry is a priori definable

///|
/// The data of [get_non_sym_eq_data].
priv struct EqschNonSymEqData {
  specif : @kernel.MindSpecif
  constrargs : Array[@kernel.Constr]
  realsign : @kernel.RelContext
  paramsctxt : @kernel.RelContext
  nrealargs : Int
  uctx : @engine.UState
}

///|
fn eqsch_get_non_sym_eq_data(
  env : @kernel.Env,
  uctx : @engine.UState,
  indu : (@kernel.Inductive, @kernel.Instance),
) -> EqschNonSymEqData raise {
  let (ind, u) = indu
  let specif = @kernel.lookup_mind_specif(env, ind)
  let (mib, mip) = specif
  let (uctx, u) = eqsch_maybe_template_instance(uctx, specif, u)
  if mib.mind_packets.length() != 1 || mip.mind_nf_lc.length() != 1 {
    eqsch_error("Not an inductive type with a single constructor.")
  }
  let arityctxt = @kernel.subst_instance_context(u, mip.mind_arity_ctxt)
  let (realsign, _) = eqsch_chop_ctx(mip.mind_nrealdecls, arityctxt)
  if realsign.decls.any(d => !d.is_local_assum()) {
    eqsch_error(
      "Inductive equalities with local definitions in arity not supported",
    )
  }
  let (constrsign, ccl) = mip.mind_nf_lc[0]
  let (_, constrargs) = @kernel.decompose_app(ccl)
  if constrsign.length() != mib.mind_params_ctxt.length() {
    eqsch_error("Constructor must have no arguments")
  }
  let (_, constrargs) = eqsch_chop_array(mib.mind_nparams, constrargs)
  let constrargs = constrargs.map(c => @kernel.subst_instance_constr(u, c))
  let paramsctxt = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
  {
    specif,
    constrargs,
    realsign,
    paramsctxt,
    nrealargs: mip.mind_nrealargs,
    uctx,
  }
}

// Build the symmetry lemma associated to an inductive type
// I q1..qm,p1..pn a1..an with one constructor
// C : I q1..qm,p1..pn p1..pn
//
// sym := fun q1..qn p1..pn a1..an (H:I q1..qm p1..pn a1..an) =>
//        match H in I _.._ a1..an return I q1..qm a1..an p1..pn with
//            C => C
//        end
//      : forall q1..qm p1..pn a1..an I q1..qm p1..pn a1..an ->
//          I q1..qm a1..an p1..pn

///|
fn eqsch_build_sym_scheme(
  env : @kernel.Env,
  _handle : Handle,
  ind : @kernel.Inductive,
) -> (@kernel.Constr, @engine.UState) raise {
  let (uctx, indu) = eqsch_fresh_inductive(
    @engine.UState::from_env(env),
    env,
    ind,
  )
  let (ind, u) = indu
  let data = eqsch_get_sym_eq_data(env, uctx, indu)
  let { specif, nrealargs, realsign, paramsctxt, paramsctxt1, uctx } = data
  ignore(paramsctxt)
  let (mib, mip) = specif
  let cstr = (n : Int) => @kernel.mk_app(
    eqsch_mk_construct_ui(indu, 1),
    mib.mind_params_ctxt.instance(n),
  )
  let (var_h, _) = eqsch_fresh(
    env,
    eqsch_default_id_of_ind(ind, mip),
    @sorted_set.SortedSet::empty(),
  )
  let applied_ind = eqsch_build_dependent_inductive(indu, specif)
  let indr = @kernel.subst_instance_relevance(u, mip.mind_relevance)
  let realsign_ind = eqsch_name_context(
    env,
    realsign.push(LocalAssum({ name: Name(var_h), relevance: indr }, applied_ind)),
  )
  let rci : @kernel.Relevance = Relevant // TODO relevance
  let ci = @pretyping.make_case_info(env, ind, MatchStyle)
  let p = eqsch_my_it_mk_lambda_or_letin_name(
    env,
    @kernel.lift_rel_context(nrealargs + 1, realsign_ind),
    @kernel.mk_app(
      eqsch_mk_ind_u(indu),
      paramsctxt1.instance(3 * nrealargs + 2) +
      @engine.rel_vect(1, nrealargs) +
      @engine.rel_vect(2 * nrealargs + 2, nrealargs),
    ),
  )
  let c = eqsch_my_it_mk_lambda_or_letin(
    data.paramsctxt,
    eqsch_my_it_mk_lambda_or_letin_name(
      env,
      realsign_ind,
      eqsch_mk_case(env, ci, p, rci, NoInvert, Rel(1), [cstr(nrealargs + 1)]), // varH
    ),
  )
  (c, uctx)
}

///|
/// [sym_scheme_kind]: builds a symmetry scheme for a symmetrical equality
/// type.
pub let sym_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "sym",
  None,
  eqsch_build_sym_scheme,
)

///|
fn eqsch_declare(
  key : String,
  deps : ((@kernel.Env, @kernel.Inductive) -> @list.List[SchemeDependency] raise)?,
  f : IndividualSchemeObjectFunction,
) -> SchemeKind[Individual] {
  declare_individual_scheme_object(key, deps?, f) catch {
    e => abort("Eqschemes: " + e.to_string())
  }
}

// Build the involutivity of symmetry for an inductive type
// I q1..qm,p1..pn a1..an with one constructor
// C : I q1..qm,p1..pn p1..pn
//
// inv := fun q1..qn p1..pn a1..an (H:I q1..qm p1..pn a1..an) =>
//        match H in I _.._ a1..an return
//          sym q1..qm p1..pn a1..an (sym q1..qm a1..an p1..pn H) = H
//        with
//          C => refl_equal C
//        end
//      : forall q1..qm p1..pn a1..an (H:I q1..qm a1..an p1..pn),
//          sym q1..qm p1..pn a1..an (sym q1..qm a1..an p1..pn H) = H

///|
/// [enforce_scheme_param_univs env paramsctxt c uctx]: the universes
/// standing for the template universes of the inductive type are local to
/// each scheme (see [maybe_template_instance]); applying the constant [c]
/// of a previously declared scheme to the parameters of the scheme being
/// built requires the sorts of the parameters of the latter to fit in the
/// sorts of the corresponding binders of the type of [c].
fn eqsch_enforce_scheme_param_univs(
  env : @kernel.Env,
  paramsctxt : @kernel.RelContext,
  c : @kernel.Constr,
  uctx : @engine.UState,
) -> @engine.UState raise {
  let univ_of_param = (t : @kernel.Constr) => {
    let (_, s) = @kernel.decompose_prod_decls(t)
    match s {
      Sort(s) => Some(s.univ())
      _ => None
    }
  }
  let (kn, u) = match c {
    Const(kn, u) => (kn, u)
    _ => abort("Constr.destConst")
  }
  let mut uctx = uctx
  let mut t = @kernel.type_of_constant_in(env, kn, u)
  for d in paramsctxt.decls.rev() {
    match d {
      LocalDef(_) => ()
      LocalAssum(_, ty) => {
        let (cty, t1) = match t {
          Prod(_, cty, t1) => (cty, t1)
          _ => raise @kernel.DestKO
        }
        t = t1
        match (univ_of_param(ty), univ_of_param(cty)) {
          (Some(u), Some(cu)) =>
            // trivial constraints, i.e. between global universes shared by
            // the two schemes, are dropped by enforce_leq
            uctx = eqsch_enforce_leq(uctx, u, cu)
          _ => ()
        }
      }
    }
  }
  uctx
}

///|
fn eqsch_const_of_scheme(
  kind : SchemeKind[Individual],
  env : @kernel.Env,
  handle : Handle,
  ind : @kernel.Inductive,
  paramsctxt : @kernel.RelContext,
  uctx : @engine.UState,
) -> (@kernel.Constr, @engine.UState) raise {
  let sym_scheme = match local_lookup_scheme(handle, kind, ind) {
    Some(cst) => cst
    None => abort("Eqschemes.const_of_scheme: assert")
  }
  let (uctx, c) = eqsch_fresh_in(uctx, s => {
    @engine.fresh_global_instance(s, env, sym_scheme) catch {
      _ => abort("Eqschemes.const_of_scheme: fresh_global_instance")
    }
  })
  (c, eqsch_enforce_scheme_param_univs(env, paramsctxt, c, uctx))
}

///|
fn eqsch_build_sym_involutive_scheme(
  env : @kernel.Env,
  handle : Handle,
  ind : @kernel.Inductive,
) -> (@kernel.Constr, @engine.UState) raise {
  let (uctx, indu) = eqsch_fresh_inductive(
    @engine.UState::from_env(env),
    env,
    ind,
  )
  let (ind, u) = indu
  let data = eqsch_get_sym_eq_data(env, uctx, indu)
  let { specif, nrealargs, realsign, paramsctxt, paramsctxt1, uctx } = data
  let (mib, mip) = specif
  let (eq, eqrefl, uctx) = eqsch_get_rocq_eq(env, uctx)
  let (sym, uctx) = eqsch_const_of_scheme(
    sym_scheme_kind,
    env,
    handle,
    ind,
    paramsctxt,
    uctx,
  )
  let cstr = (n : Int) => @kernel.mk_app(
    eqsch_mk_construct_ui(indu, 1),
    paramsctxt.instance(n),
  )
  let indr = @kernel.subst_instance_relevance(u, mip.mind_relevance)
  let (var_h, _) = eqsch_fresh(
    env,
    eqsch_default_id_of_ind(ind, mip),
    @sorted_set.SortedSet::empty(),
  )
  let applied_ind = eqsch_build_dependent_inductive(indu, specif)
  let applied_ind_c = @kernel.mk_app(
    eqsch_mk_ind_u(indu),
    mib.mind_params_ctxt.instance(nrealargs + 1) +
    @engine.rel_vect(nrealargs + 1, nrealargs),
  )
  let realsign_ind = eqsch_name_context(
    env,
    realsign.push(LocalAssum({ name: Name(var_h), relevance: indr }, applied_ind)),
  )
  let rci : @kernel.Relevance = Relevant // TODO relevance
  let ci = @pretyping.make_case_info(env, ind, MatchStyle)
  let p = eqsch_my_it_mk_lambda_or_letin_name(
    env,
    @kernel.lift_rel_context(nrealargs + 1, realsign_ind),
    @kernel.mk_app(eq, [
      @kernel.mk_app(
        eqsch_mk_ind_u(indu),
        paramsctxt1.instance(3 * nrealargs + 2) +
        @engine.rel_vect(2 * nrealargs + 2, nrealargs) +
        @engine.rel_vect(1, nrealargs),
      ),
      @kernel.mk_app(
        sym,
        paramsctxt1.instance(3 * nrealargs + 2) +
        @engine.rel_vect(1, nrealargs) +
        @engine.rel_vect(2 * nrealargs + 2, nrealargs) +
        [
          @kernel.mk_app(
            sym,
            paramsctxt1.instance(3 * nrealargs + 2) +
            @engine.rel_vect(2 * nrealargs + 2, nrealargs) +
            @engine.rel_vect(1, nrealargs) +
            [Rel(1)],
          ),
        ],
      ),
      Rel(1),
    ]),
  )
  let c = eqsch_my_it_mk_lambda_or_letin(
    paramsctxt,
    eqsch_my_it_mk_lambda_or_letin_name(
      env,
      realsign_ind,
      eqsch_mk_case(
        env,
        ci,
        p,
        rci,
        NoInvert,
        Rel(1), // varH
        [@kernel.mk_app(eqrefl, [applied_ind_c, cstr(nrealargs + 1)])],
      ),
    ),
  )
  (c, uctx)
}

///|
/// [sym_involutive_scheme_kind]
pub let sym_involutive_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "sym_involutive",
  Some((_, ind) => @list.List([SchemeIndividualDep(ind, sym_scheme_kind)])),
  eqsch_build_sym_involutive_scheme,
)

// Build the left-to-right rewriting lemma for conclusion associated
// to an inductive type I q1..qm,p1..pn a1..an with one constructor
// C : I q1..qm,p1..pn p1..pn
// (symmetric equality in non-dependent and dependent cases)
//
// We could have defined the scheme in one match over a generalized
// type but this behaves badly wrt the guard condition, so we use
// symmetry instead; with commutative-cuts-aware guard condition a
// proof in the style of l2r_forward is also possible (see below)
//
// rew := fun q1..qm p1..pn a1..an
//          (P:forall p1..pn, I q1..qm p1..pn a1..an -> kind)
//          (HC:P a1..an C)
//          (H:I q1..qm p1..pn a1..an)  =>
//          match sym_involutive q1..qm p1..pn a1..an H as Heq
//                in _ = H return P p1..pn H
//          with
//            refl =>
//              match sym q1..qm p1..pn a1..an H as H
//                     in I _.._ p1..pn
//                    return P p1..pn (sym q1..qm a1..an p1..pn H)
//              with
//                C => HC
//              end
//          end
//      : forall q1..qn p1..pn a1..an
//          (P:forall p1..pn, I q1..qm p1..pn a1..an -> kind),
//          P a1..an C ->
//          forall (H:I q1..qm p1..pn a1..an), P p1..pn H
//
// where A1..An are the common types of p1..pn and a1..an
//
// Note: the symmetry is needed in the dependent case since the
// dependency is on the inner arguments (the indices in C) and these
// inner arguments need to be visible as parameters to be able to
// abstract over them in P.

///|
fn eqsch_build_l2r_rew_scheme(
  dep : Bool,
  env : @kernel.Env,
  handle : Handle,
  ind : @kernel.Inductive,
  kind : @engine.QualityOrSet,
) -> (@kernel.Constr, @engine.UState) raise {
  let (uctx, indu) = eqsch_fresh_inductive(
    @engine.UState::from_env(env),
    env,
    ind,
  )
  let (ind, u) = indu
  let data = eqsch_get_sym_eq_data(env, uctx, indu)
  let { specif, nrealargs, realsign, paramsctxt, paramsctxt1, uctx } = data
  let (_, mip) = specif
  let (sym, uctx) = eqsch_const_of_scheme(
    sym_scheme_kind,
    env,
    handle,
    ind,
    paramsctxt,
    uctx,
  )
  let (sym_involutive, uctx) = eqsch_const_of_scheme(
    sym_involutive_scheme_kind,
    env,
    handle,
    ind,
    paramsctxt,
    uctx,
  )
  let (eq, eqrefl, uctx) = eqsch_get_rocq_eq(env, uctx)
  ignore(eqrefl)
  let cstr = (n : Int, p : Int) => @kernel.mk_app(
    eqsch_mk_construct_ui(indu, 1),
    paramsctxt1.instance(n) + @engine.rel_vect(p, nrealargs),
  )
  let indr = @kernel.subst_instance_relevance(u, mip.mind_relevance)
  let (var_h, avoid) = eqsch_fresh(
    env,
    eqsch_default_id_of_ind(ind, mip),
    @sorted_set.SortedSet::empty(),
  )
  let (var_hc, avoid) = eqsch_fresh(env, "HC", avoid)
  let (var_p, _) = eqsch_fresh(env, "P", avoid)
  let applied_ind = eqsch_build_dependent_inductive(indu, specif)
  let applied_ind_p = @kernel.mk_app(
    eqsch_mk_ind_u(indu),
    paramsctxt1.instance(3 * nrealargs) +
    @engine.rel_vect(0, nrealargs) +
    @engine.rel_vect(nrealargs, nrealargs),
  )
  let applied_ind_g = @kernel.mk_app(
    eqsch_mk_ind_u(indu),
    paramsctxt1.instance(3 * nrealargs + 3) +
    @engine.rel_vect(nrealargs + 3, nrealargs) +
    @engine.rel_vect(0, nrealargs),
  )
  let realsign_p = @kernel.lift_rel_context(nrealargs, realsign)
  let realsign_ind_p = eqsch_name_context(
    env,
    realsign_p.push(
      LocalAssum({ name: Name(var_h), relevance: indr }, applied_ind_p),
    ),
  )
  let realsign_ind_g = eqsch_name_context(
    env,
    @kernel.lift_rel_context(nrealargs + 3, realsign).push(
      LocalAssum({ name: Name(var_h), relevance: indr }, applied_ind_g),
    ),
  )
  let applied_sym_c = (n : Int) => @kernel.mk_app(
    sym,
    mip.mind_arity_ctxt.instance(n) + [Var(var_h)],
  )
  let applied_sym_g = @kernel.mk_app(
    sym,
    paramsctxt1.instance(nrealargs * 3 + 4) +
    @engine.rel_vect(nrealargs + 4, nrealargs) +
    @engine.rel_vect(1, nrealargs) +
    [Rel(1)],
  )
  let (uctx, s) = eqsch_fresh_in(uctx, s => {
    @engine.fresh_sort_in_quality(s, kind)
  })
  let s : @kernel.Constr = Sort(s)
  let rci : @kernel.Relevance = Relevant // TODO relevance
  let ci = @pretyping.make_case_info(env, ind, MatchStyle)
  let cieq = @pretyping.make_case_info(
    env,
    match eq {
      Ind(i, _) => i
      _ => abort("Constr.destInd")
    },
    MatchStyle,
  )
  let applied_pc = @kernel.mk_app(
    Var(var_p),
    realsign.instance(1) +
    (if dep { [cstr(2 * nrealargs + 1, 1)] } else { [] }),
  )
  let applied_pg = @kernel.mk_app(
    Var(var_p),
    @engine.rel_vect(1, nrealargs) + (if dep { [applied_sym_g] } else { [] }),
  )
  let applied_pr = @kernel.mk_app(
    Var(var_p),
    @engine.rel_vect(nrealargs + 5, nrealargs) +
    (if dep { [Rel(2)] } else { [] }),
  )
  let applied_sym_sym = @kernel.mk_app(
    sym,
    paramsctxt1.instance(2 * nrealargs + 4) +
    @engine.rel_vect(4, nrealargs) +
    @engine.rel_vect(nrealargs + 4, nrealargs) +
    [
      @kernel.mk_app(
        sym,
        paramsctxt1.instance(2 * nrealargs + 4) +
        @engine.rel_vect(nrealargs + 4, nrealargs) +
        @engine.rel_vect(4, nrealargs) +
        [Rel(2)],
      ),
    ],
  )
  let main_body = eqsch_mk_case(
    env,
    ci,
    eqsch_my_it_mk_lambda_or_letin_name(env, realsign_ind_g, applied_pg),
    rci,
    NoInvert,
    applied_sym_c(3),
    [Var(var_hc)],
  )
  let inner = if dep {
    // we need a coercion
    eqsch_mk_case(
      env,
      cieq,
      Lambda(
        { name: Name(var_h), relevance: indr },
        @kernel.lift(3, applied_ind),
        Lambda(
          { name: Anonymous, relevance: indr },
          @kernel.mk_app(eq, [
            @kernel.lift(4, applied_ind),
            applied_sym_sym,
            Rel(1),
          ]),
          applied_pr,
        ),
      ),
      rci,
      NoInvert,
      @kernel.mk_app(
        sym_involutive,
        mip.mind_arity_ctxt.instance(3) + [Var(var_h)],
      ),
      [main_body],
    )
  } else {
    main_body
  }
  let c = eqsch_my_it_mk_lambda_or_letin(
    paramsctxt,
    eqsch_my_it_mk_lambda_or_letin_name(
      env,
      realsign,
      eqsch_mk_named_lambda(
        var_p,
        indr,
        eqsch_my_it_mk_prod_or_letin(
          if dep {
            realsign_ind_p
          } else {
            realsign_p
          },
          s,
        ),
        eqsch_mk_named_lambda(
          var_hc,
          indr,
          applied_pc,
          eqsch_mk_named_lambda(var_h, indr, @kernel.lift(2, applied_ind), inner),
        ),
      ),
    ),
  )
  (c, uctx)
}

// Build the left-to-right rewriting lemma for hypotheses associated
// to an inductive type I q1..qm,p1..pn a1..an with one constructor
// C : I q1..qm,p1..pn p1..pn
// (symmetric equality in non dependent and dependent cases)
//
// rew := fun q1..qm p1..pn a1..an (H:I q1..qm p1..pn a1..an)
//          match H in I _.._ a1..an
//                 return forall
//                  (P:forall p1..pn, I q1..qm p1..pn a1..an -> kind)
//                  (HC:P p1..pn H) =>
//                  P a1..an C
//          with
//             C => fun P HC => HC
//          end
//      : forall q1..qm p1..pn a1..an
//          (H:I q1..qm p1..pn a1..an)
//          (P:forall p1..pn, I q1..qm p1..pn a1..an ->kind),
//          P p1..pn H -> P a1..an C
//
// Note: the symmetry is needed in the dependent case since the
// dependency is on the inner arguments (the indices in C) and these
// inner arguments need to be visible as parameters to be able to
// abstract over them in P.

///|
fn eqsch_build_l2r_forward_rew_scheme(
  dep : Bool,
  env : @kernel.Env,
  ind : @kernel.Inductive,
  kind : @engine.QualityOrSet,
) -> (@kernel.Constr, @engine.UState) raise {
  let (uctx, indu) = eqsch_fresh_inductive(
    @engine.UState::from_env(env),
    env,
    ind,
  )
  let (ind, u) = indu
  let data = eqsch_get_sym_eq_data(env, uctx, indu)
  let { specif, nrealargs, realsign, paramsctxt, paramsctxt1, uctx } = data
  let (_, mip) = specif
  let cstr = (n : Int, p : Int) => @kernel.mk_app(
    eqsch_mk_construct_ui(indu, 1),
    paramsctxt1.instance(n) + @engine.rel_vect(p, nrealargs),
  )
  let indr = @kernel.subst_instance_relevance(u, mip.mind_relevance)
  let (var_h, avoid) = eqsch_fresh(
    env,
    eqsch_default_id_of_ind(ind, mip),
    @sorted_set.SortedSet::empty(),
  )
  let (var_hc, avoid) = eqsch_fresh(env, "HC", avoid)
  let (var_p, _) = eqsch_fresh(env, "P", avoid)
  let applied_ind = eqsch_build_dependent_inductive(indu, specif)
  let applied_ind_p = @kernel.mk_app(
    eqsch_mk_ind_u(indu),
    paramsctxt1.instance(4 * nrealargs + 2) +
    @engine.rel_vect(0, nrealargs) +
    @engine.rel_vect(nrealargs + 1, nrealargs),
  )
  let applied_ind_p2 = @kernel.mk_app(
    eqsch_mk_ind_u(indu),
    paramsctxt1.instance(3 * nrealargs + 1) +
    @engine.rel_vect(0, nrealargs) +
    @engine.rel_vect(2 * nrealargs + 1, nrealargs),
  )
  let realsign_p = (n : Int) => @kernel.lift_rel_context(
    nrealargs * n + n,
    realsign,
  )
  let realsign_ind = eqsch_name_context(
    env,
    realsign.push(LocalAssum({ name: Name(var_h), relevance: indr }, applied_ind)),
  )
  let realsign_ind_p = (n : Int, a_p : @kernel.Constr) => eqsch_name_context(
    env,
    realsign_p(n).push(LocalAssum({ name: Name(var_h), relevance: indr }, a_p)),
  )
  let (uctx, s) = eqsch_fresh_in(uctx, s => {
    @engine.fresh_sort_in_quality(s, kind)
  })
  let sr = s.relevance()
  let s : @kernel.Constr = Sort(s)
  let rci : @kernel.Relevance = Relevant
  let ci = @pretyping.make_case_info(env, ind, MatchStyle)
  let applied_pc = @kernel.mk_app(
    Var(var_p),
    @engine.rel_vect(nrealargs * 2 + 3, nrealargs) +
    (if dep { [Rel(2)] } else { [] }),
  )
  let applied_pc2 = @kernel.mk_app(
    Var(var_p),
    @engine.rel_vect(nrealargs + 2, nrealargs) +
    (if dep { [cstr(2 * nrealargs + 2, nrealargs + 2)] } else { [] }),
  )
  let applied_pg = @kernel.mk_app(
    Var(var_p),
    @engine.rel_vect(3, nrealargs) +
    (if dep { [cstr(3 * nrealargs + 4, 3)] } else { [] }),
  )
  let c = eqsch_my_it_mk_lambda_or_letin(
    paramsctxt,
    eqsch_my_it_mk_lambda_or_letin_name(
      env,
      realsign,
      eqsch_mk_named_lambda(
        var_h,
        indr,
        applied_ind,
        eqsch_mk_case(
          env,
          ci,
          eqsch_my_it_mk_lambda_or_letin_name(
            env,
            @kernel.lift_rel_context(nrealargs + 1, realsign_ind),
            eqsch_mk_named_prod(
              var_p,
              Relevant,
              eqsch_my_it_mk_prod_or_letin(
                if dep {
                  realsign_ind_p(2, applied_ind_p)
                } else {
                  realsign_p(2)
                },
                s,
              ),
              eqsch_mk_named_prod(var_hc, sr, applied_pc, applied_pg),
            ),
          ),
          rci,
          NoInvert,
          Var(var_h),
          [
            eqsch_mk_named_lambda(
              var_p,
              Relevant,
              eqsch_my_it_mk_prod_or_letin(
                if dep {
                  realsign_ind_p(1, applied_ind_p2)
                } else {
                  realsign_p(2)
                },
                s,
              ),
              eqsch_mk_named_lambda(var_hc, sr, applied_pc2, Var(var_hc)),
            ),
          ],
        ),
      ),
    ),
  )
  (c, uctx)
}

// Build the right-to-left rewriting lemma for hypotheses associated
// to an inductive type I q1..qm a1..an with one constructor
// C : I q1..qm b1..bn
// (arbitrary equality in non-dependent and dependent cases)
//
// rew := fun q1..qm a1..an (H:I q1..qm a1..an)
//          (P:forall a1..an, I q1..qm a1..an -> kind)
//          (HC:P a1..an H) =>
//          match H in I _.._ a1..an return P a1..an H -> P b1..bn C
//          with
//            C => fun x => x
//          end HC
//      : forall q1..pm a1..an (H:I q1..qm a1..an)
//          (P:forall a1..an, I q1..qm a1..an -> kind),
//          P a1..an H -> P b1..bn C
//
// Note that the dependent elimination here is not a dependency
// in the conclusion of the scheme but a dependency in the premise of
// the scheme. This is unfortunately incompatible with the standard
// pattern for schemes in Rocq which expects that the eliminated
// object is the last premise of the scheme. We then have no choice
// than following the more liberal pattern of having the eliminated
// object coming before the premises.
//
// Note that in the non-dependent case, this scheme (up to the order
// of premises) generalizes the (backward) l2r scheme above: same
// statement but no need for symmetry of the equality.

///|
fn eqsch_build_r2l_forward_rew_scheme(
  dep : Bool,
  env : @kernel.Env,
  ind : @kernel.Inductive,
  kind : @engine.QualityOrSet,
) -> (@kernel.Constr, @engine.UState) raise {
  let (uctx, indu) = eqsch_fresh_inductive(
    @engine.UState::from_env(env),
    env,
    ind,
  )
  let (ind, u) = indu
  let data = eqsch_get_non_sym_eq_data(env, uctx, indu)
  let { specif, constrargs, realsign, paramsctxt, nrealargs, uctx } = data
  let (mib, mip) = specif
  let cstr = (n : Int) => @kernel.mk_app(
    eqsch_mk_construct_ui(indu, 1),
    mib.mind_params_ctxt.instance(n),
  )
  let constrargs_cstr = constrargs + [cstr(0)]
  let indr = @kernel.relevance_of_ind_body(mip, u)
  let (var_h, avoid) = eqsch_fresh(
    env,
    eqsch_default_id_of_ind(ind, mip),
    @sorted_set.SortedSet::empty(),
  )
  let (var_hc, avoid) = eqsch_fresh(env, "HC", avoid)
  let (var_p, _) = eqsch_fresh(env, "P", avoid)
  let applied_ind = eqsch_build_dependent_inductive(indu, specif)
  let realsign_ind = eqsch_name_context(
    env,
    realsign.push(LocalAssum({ name: Name(var_h), relevance: indr }, applied_ind)),
  )
  let (uctx, s) = eqsch_fresh_in(uctx, s => {
    @engine.fresh_sort_in_quality(s, kind)
  })
  let sr = s.relevance()
  let s : @kernel.Constr = Sort(s)
  let ci = @pretyping.make_case_info(env, ind, MatchStyle)
  let iv = {
    // XXX is Evd.from_env correct?
    let (_, args) = @kernel.decompose_app(applied_ind)
    let (_, indices) = eqsch_chop_array(mib.mind_nparams, args)
    let indices = indices.map(c => @kernel.lift(3, c))
    @pretyping.make_case_invert(
      env,
      @engine.EvarMap::from_env(env),
      IndType(((ind, u), @list.List([])), @list.List(indices)),
      case_relevance=sr,
      ci,
    )
  }
  let applied_pc = @kernel.mk_app(
    Var(var_p),
    if dep {
      constrargs_cstr
    } else {
      constrargs
    },
  )
  let applied_pg = @kernel.mk_app(
    Var(var_p),
    if dep {
      realsign_ind.instance(0)
    } else {
      realsign.instance(1)
    },
  )
  let c = eqsch_my_it_mk_lambda_or_letin(
    paramsctxt,
    eqsch_my_it_mk_lambda_or_letin_name(
      env,
      realsign_ind,
      eqsch_mk_named_lambda(
        var_p,
        Relevant,
        eqsch_my_it_mk_prod_or_letin(
          @kernel.lift_rel_context(
            nrealargs + 1,
            if dep {
              realsign_ind
            } else {
              realsign
            },
          ),
          s,
        ),
        eqsch_mk_named_lambda(
          var_hc,
          sr,
          @kernel.lift(1, applied_pg),
          @kernel.mk_app(
            eqsch_mk_case(
              env,
              ci,
              eqsch_my_it_mk_lambda_or_letin_name(
                env,
                @kernel.lift_rel_context(nrealargs + 3, realsign_ind),
                @kernel.mk_arrow(
                  applied_pg,
                  sr,
                  @kernel.lift(2 * nrealargs + 5, applied_pc),
                ),
              ),
              sr,
              iv,
              Rel(3), // varH
              [
                Lambda(
                  { name: Name(var_hc), relevance: sr },
                  @kernel.lift(nrealargs + 3, applied_pc),
                  Rel(1),
                ),
              ],
            ),
            [Var(var_hc)],
          ),
        ),
      ),
    ),
  )
  (c, uctx)
}

// This function "repairs" the non-dependent r2l forward rewriting
// scheme by making it comply with the standard pattern of schemes
// in Rocq. Otherwise said, it turns a scheme of type
//
//  forall q1..pm a1..an, I q1..qm a1..an ->
//  forall (P: forall a1..an, kind),
//         P a1..an -> P b1..bn
//
// into a scheme of type
//
//  forall q1..pm (P:forall a1..an, kind),
//         P a1..an -> forall a1..an, I q1..qm a1..an -> P b1..bn

///|
fn eqsch_fix_r2l_forward_rew_scheme(
  env : @kernel.Env,
  cu : (@kernel.Constr, @engine.UState),
) -> (@kernel.Constr, @engine.UState) raise {
  let (c, uctx) = cu
  let sigma = @engine.EvarMap::from_env(env)
  let t = @pretyping.get_type_of(env, sigma, c)
  let (ctx, _) = @kernel.decompose_prod_decls(t)
  match ctx.decls {
    More(hp, tail=More(p, tail=More(ind, tail=indargs))) => {
      let indargs : @kernel.RelContext = { decls: indargs }
      let c2 = eqsch_my_it_mk_lambda_or_letin(
        indargs,
        eqsch_mk_lambda_or_letin(
          p.map(c => @kernel.liftn(-1, 1, c)),
          eqsch_mk_lambda_or_letin(
            hp.map(c => @kernel.liftn(-1, 2, c)),
            eqsch_mk_lambda_or_letin(
              ind.map(c => @kernel.lift(2, c)),
              @pretyping.whd_beta(
                env,
                sigma,
                eqsch_applist(c, indargs.instance(3) + [Rel(1), Rel(3), Rel(2)]),
              ),
            ),
          ),
        ),
      )
      (c2, uctx)
    }
    _ =>
      abort(
        "Anomaly: Ill-formed non-dependent left-to-right rewriting scheme.",
      )
  }
}

// Build the right-to-left rewriting lemma for conclusion associated
// to an inductive type I q1..qm a1..an with one constructor
// C : I q1..qm b1..bn
// (arbitrary equality in non-dependent and dependent case)
//
// This is actually the standard case analysis scheme
//
// rew := fun q1..qm a1..an
//          (P:forall a1..an, I q1..qm a1..an -> kind)
//          (H:I q1..qm a1..an)
//          (HC:P b1..bn C) =>
//          match H in I _.._ a1..an return P a1..an H with
//            C => HC
//          end
//      : forall q1..pm a1..an
//          (P:forall a1..an, I q1..qm a1..an -> kind)
//          (H:I q1..qm a1..an),
//          P b1..bn C -> P a1..an H

///|
fn eqsch_build_r2l_rew_scheme(
  dep : Bool,
  env : @kernel.Env,
  ind : @kernel.Inductive,
  k : @engine.QualityOrSet,
) -> (@kernel.Constr, @engine.UState) raise {
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, indu) = sigma.fresh_inductive_instance(env, ind)
  let (sigma, k) = sigma.fresh_sort_in_quality(rigid=UnivRigid, k)
  let (sigma, c, _) = @pretyping.build_case_analysis_scheme(
    env, sigma, indu, dep, k,
  )
  (c, sigma.ustate())
}

// Register the rewriting schemes ------------------------------------------------

///|
/// [rew_l2r_dep_scheme_kind]: dependent rewrite from left-to-right in
/// conclusion (symmetrical equality type only):
/// [Gamma |- P p1..pn H   ==>   Gamma |- P a1..an C]
/// with [H:I p1..pn a1..an] in Gamma.
pub let rew_l2r_dep_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "rew_r_dep",
  Some((_, ind) => @list.List([
    SchemeIndividualDep(ind, sym_scheme_kind),
    SchemeIndividualDep(ind, sym_involutive_scheme_kind),
  ])),
  (env, handle, ind) => eqsch_build_l2r_rew_scheme(
    true,
    env,
    handle,
    ind,
    @engine.quality_or_set_qtype,
  ),
)

///|
/// [rew_r2l_dep_scheme_kind]: dependent rewrite from right-to-left in
/// conclusion: [Gamma |- P a1..an H   ==>   Gamma |- P b1..bn C]
/// with [H:I a1..an] in Gamma (non symmetric case) or [H:I b1..bn a1..an]
/// in Gamma (symmetric case).
pub let rew_r2l_dep_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "rew_dep",
  None,
  (env, _, ind) => eqsch_build_r2l_rew_scheme(
    true,
    env,
    ind,
    @engine.quality_or_set_qtype,
  ),
)

///|
/// [rew_r2l_forward_dep_scheme_kind]: dependent rewrite from right-to-left
/// in hypotheses: [Gamma, P a1..an H |- D   ==>   Gamma, P b1..bn C |- D]
/// with [H:I a1..an] in Gamma (non symmetric case) or [H:I b1..bn a1..an]
/// in Gamma (symmetric case).
pub let rew_r2l_forward_dep_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "rew_fwd_dep",
  None,
  (env, _, ind) => eqsch_build_r2l_forward_rew_scheme(
    true,
    env,
    ind,
    @engine.quality_or_set_qtype,
  ),
)

///|
/// [rew_l2r_forward_dep_scheme_kind]: dependent rewrite from left-to-right
/// in hypotheses (symmetrical equality type only):
/// [Gamma, P p1..pn H |- D   ==>   Gamma, P a1..an C |- D]
/// with [H:I p1..pn a1..an] in Gamma.
pub let rew_l2r_forward_dep_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "rew_fwd_r_dep",
  None,
  (env, _, ind) => eqsch_build_l2r_forward_rew_scheme(
    true,
    env,
    ind,
    @engine.quality_or_set_qtype,
  ),
)

///|
/// [rew_l2r_scheme_kind]: non-dependent rewrite from either left-to-right
/// in conclusion or right-to-left in hypotheses: both l2r_rew and
/// r2l_forward_rew are potential candidates. Since l2r_rew needs a
/// symmetrical equality, we adopt r2l_forward_rew (this one introduces a
/// blocked beta-expansion but since the guard condition supports
/// commutative cuts this is not a problem; we need though a fix to adjust
/// it to the standard form of schemes in Rocq).
pub let rew_l2r_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "rew_r",
  None,
  (env, _, ind) => eqsch_fix_r2l_forward_rew_scheme(
    env,
    eqsch_build_r2l_forward_rew_scheme(
      false,
      env,
      ind,
      @engine.quality_or_set_qtype,
    ),
  ),
)

///|
/// [rew_r2l_scheme_kind]: non-dependent rewrite from either right-to-left
/// in conclusion or left-to-right in hypotheses: both r2l_rew and
/// l2r_forward_rew but since r2l_rew works in the non-symmetric case as
/// well as without introducing commutative cuts, we adopt it.
pub let rew_r2l_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "rew",
  None,
  (env, _, ind) => eqsch_build_r2l_rew_scheme(
    false,
    env,
    ind,
    @engine.quality_or_set_qtype,
  ),
)

// End of rewriting schemes

// Build the congruence lemma associated to an inductive type
// I p1..pn a with one constructor C : I q1..qn b
//
// congr := fun p1..pn (B:Type) (f:A->B) a (H:I p1..pn a) =>
//          match H in I _.._ a' return f b = f a' with
//            C => eq_refl (f b)
//          end
//       : forall p1..pn (B:Type) (f:A->B) a, I p1..pn a -> f b = f a
//
// where A is the common type of a and b

// TODO: extend it to types with more than one index

///|
fn eqsch_build_congr(
  env : @kernel.Env,
  eq_refl_uctx : (@kernel.Constr, @kernel.Constr, @engine.UState),
  ind : @kernel.Inductive,
) -> (@kernel.Constr, @engine.UState) raise {
  let (eq, refl, uctx) = eq_refl_uctx
  let (uctx, indu) = eqsch_fresh_inductive(uctx, env, ind)
  let (ind, u) = indu
  let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
  let (uctx, u) = eqsch_maybe_template_instance(uctx, (mib, mip), u)
  if mib.mind_packets.length() != 1 || mip.mind_nf_lc.length() != 1 {
    eqsch_error("Not an inductive type with a single constructor.")
  }
  if mip.mind_nrealargs != 1 {
    eqsch_error("Expect an inductive type with one predicate parameter.")
  }
  let i = 1
  let arityctxt = @kernel.subst_instance_context(u, mip.mind_arity_ctxt)
  let paramsctxt = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
  let (realsign, _) = eqsch_chop_ctx(mip.mind_nrealdecls, arityctxt)
  if realsign.decls.any(d => !d.is_local_assum()) {
    eqsch_error(
      "Inductive equalities with local definitions in arity not supported.",
    )
  }
  let env_with_arity = env.push_rel_context(arityctxt)
  let (ty, tyr) = {
    let decl = env_with_arity.lookup_rel(mip.mind_nrealargs - i + 1)
    (decl.get_type(), decl.relevance())
  }
  let (constrsign, ccl) = mip.mind_nf_lc[0]
  let (_, constrargs) = @kernel.decompose_app(ccl)
  if constrsign.length() != mib.mind_params_ctxt.length() {
    eqsch_error("Constructor must have no arguments")
  }
  let b = match constrargs.get(i + mib.mind_nparams - 1) {
    Some(b) => b
    None => abort("Eqschemes.build_congr: List.nth")
  }
  let (var_b, avoid) = eqsch_fresh(env, "B", @sorted_set.SortedSet::empty())
  let (var_h, avoid) = eqsch_fresh(env, "H", avoid)
  let (varf, _) = eqsch_fresh(env, "f", avoid)
  let rci : @kernel.Relevance = Relevant // TODO relevance
  let ci = @pretyping.make_case_info(env, ind, MatchStyle)
  let (uctx, lvl) = uctx.with_supply(s => s.fresh_level())
  let uctx = uctx.merge_universe_context_set(
    sideff=false,
    UnivRigid,
    @kernel.ContextSet::singleton(lvl),
  )
  let uni = @kernel.Universe::make(lvl)
  let uctx = eqsch_enforce_leq(uctx, uni, eqsch_univ_of_eq(env, eq))
  let nrealargs = mip.mind_nrealargs
  let nrealdecls = mip.mind_nrealdecls
  let c = eqsch_my_it_mk_lambda_or_letin(
    paramsctxt,
    eqsch_mk_named_lambda(
      var_b,
      Relevant,
      @kernel.mk_type(uni),
      eqsch_mk_named_lambda(
        varf,
        Relevant,
        @kernel.mk_arrow(@kernel.lift(1, ty), tyr, Var(var_b)),
        eqsch_my_it_mk_lambda_or_letin_name(
          env,
          @kernel.lift_rel_context(2, realsign),
          eqsch_mk_named_lambda(
            var_h,
            Relevant,
            eqsch_applist(
              eqsch_mk_ind_u(indu),
              paramsctxt.instance(nrealargs + 2) + realsign.instance(0),
            ),
            eqsch_mk_case(
              env,
              ci,
              eqsch_my_it_mk_lambda_or_letin_name(
                env,
                @kernel.lift_rel_context(nrealargs + 3, realsign),
                Lambda(
                  { name: Anonymous, relevance: Relevant },
                  eqsch_applist(
                    eqsch_mk_ind_u(indu),
                    paramsctxt.instance(2 * nrealdecls + 3) +
                    realsign.instance(0),
                  ),
                  @kernel.mk_app(eq, [
                    Var(var_b),
                    @kernel.mk_app(Var(varf), [
                      @kernel.lift(2 * nrealdecls + 4, b),
                    ]),
                    @kernel.mk_app(Var(varf), [Rel(nrealargs - i + 2)]),
                  ]),
                ),
              ),
              rci,
              NoInvert,
              Var(var_h),
              [
                @kernel.mk_app(refl, [
                  Var(var_b),
                  @kernel.mk_app(Var(varf), [@kernel.lift(nrealargs + 3, b)]),
                ]),
              ],
            ),
          ),
        ),
      ),
    ),
  )
  (c, uctx)
}

///|
/// [congr_scheme_kind]: builds a congruence scheme for an equality type.
pub let congr_scheme_kind : SchemeKind[Individual] = eqsch_declare(
  "congr",
  None,
  (env, _, ind) => {
    // May fail if equality is not defined
    eqsch_build_congr(
      env,
      eqsch_get_rocq_eq(env, @engine.UState::from_env(env)),
      ind,
    )
  },
)

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(congr_scheme_kind)
}
