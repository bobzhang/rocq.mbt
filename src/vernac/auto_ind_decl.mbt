// Port of vernac/auto_ind_decl.ml (and auto_ind_decl.mli), first part: the
// exceptions, the shared helpers and the synthesis of Boolean equalities
// (the scheme kind "beq"). The Boolean->Leibniz ("dec_bl"),
// Leibniz->Boolean ("dec_lb") and decidable equality ("eq_dec") schemes are
// in auto_ind_decl_part2.mbt.
//
// This file is about the automatic generation of schemes about decidable
// equality, created by Vincent Siles, Oct 2007.
//
// Deviations:
// * The exceptions are [pub(all)] suberrors with their OCaml names
//   ([EqNotFound], [EqUnknown], [UndefinedCst], [InductiveWithProduct],
//   [InductiveWithSort], [ParameterWithoutEquality], [NonSingletonProp],
//   [DecidabilityMutualNotSupported], [NoDecidabilityCoInductive],
//   [ConstructorWithNonParametricInductiveType],
//   [DecidabilityIndicesNotSupported], [InternalDependencies]); as
//   upstream, they have no registered printer (Indschemes explains them).
// * The forward references [beq_scheme_kind_aux], [bl_scheme_kind_aux] and
//   [lb_scheme_kind_aux] are [Ref]s set in [fn init] blocks (OCaml sets
//   them right after declaring the kinds). The scheme kinds are top-level
//   [let]s (as in OCaml); their declaration cannot fail at initialisation,
//   so an error there aborts.
// * EConstr and Constr are the same type here: [EConstr.of_constr],
//   [EConstr.Unsafe.to_constr], [EInstance.make]/[kind] are the identity;
//   [Environ.QMutInd]/[QInd]/[QGlobRef.equal] are [==] (the canonical
//   equalities).
// * The local mutually recursive translation functions of
//   [build_beq_scheme] ([translate_type_eq], [translate_term_eq],
//   [translate_context_eq], [translate_arguments_eq], ...) are top-level
//   private functions ([aid_translate_*]) taking the environment and the
//   scheme handle as a private struct [AidBeq]; [eq_status] and [env_lift]
//   are the private types [AidEqStatus] and [AidEnvLift].
// * The [assert false]s, [Option.get None], [Array.sub]/[List.chop] out of
//   bounds and [get_scheme] on a missing scheme abort. The array accesses
//   [avoid.(n-i)] of [do_arg] and [ca.(i)] of the "dec_bl"/"dec_lb" tactics
//   raise [@clib.InvalidArgument("index out of bounds")] (noncritical,
//   as OCaml's [Invalid_argument]) via [aid_array_get].
// * Where OCaml evaluates the components of a tuple right to left and both
//   may raise ([translate_context_eq], the [Cast] case of
//   [translate_term_eq], the argument arrays of [do_replace_lb]/
//   [do_replace_bl]), the right component is computed first. The
//   [Rocqlib] constants ([eq ()], [bb ()], ...) inside a single [mkApp] are
//   looked up left to right (they can only fail when the prelude does not
//   register them).

// ---------------------------------------------------------------------------
// Exceptions
// ---------------------------------------------------------------------------

///|
pub(all) suberror EqNotFound {
  EqNotFound(@kernel.Inductive)
}

///|
pub(all) suberror EqUnknown {
  EqUnknown(String)
}

///|
pub(all) suberror UndefinedCst {
  UndefinedCst(String)
}

///|
pub(all) suberror InductiveWithProduct

///|
pub(all) suberror InductiveWithSort

///|
pub(all) suberror ParameterWithoutEquality {
  ParameterWithoutEquality(@kernel.GlobRef)
}

///|
pub(all) suberror NonSingletonProp {
  NonSingletonProp(@kernel.Inductive)
}

///|
pub(all) suberror DecidabilityMutualNotSupported

///|
pub(all) suberror NoDecidabilityCoInductive

///|
pub(all) suberror ConstructorWithNonParametricInductiveType {
  ConstructorWithNonParametricInductiveType(@kernel.Inductive)
}

///|
pub(all) suberror DecidabilityIndicesNotSupported

///|
pub(all) suberror InternalDependencies

// ---------------------------------------------------------------------------
// Generic helpers
// ---------------------------------------------------------------------------

///|
fn aid_named_hd(
  env : @kernel.Env,
  t : @kernel.Constr,
  na : @kernel.Name,
) -> @kernel.Name raise {
  @engine.named_hd(env, @engine.EvarMap::from_env(env), t, na)
}

///|
fn aid_name_assumption(
  env : @kernel.Env,
  d : @kernel.RelDecl,
) -> @kernel.RelDecl raise {
  match d {
    LocalAssum(na, t) =>
      LocalAssum({ ..na, name: aid_named_hd(env, t, na.name), }, t)
    LocalDef(na, c, t) =>
      LocalDef({ ..na, name: aid_named_hd(env, c, na.name), }, c, t)
  }
}

///|
fn aid_name_context(
  env : @kernel.Env,
  ctxt : @kernel.RelContext,
) -> @kernel.RelContext raise {
  let mut env = env
  let mut hyps : @list.List[@kernel.RelDecl] = @list.List([])
  for d in ctxt.oldest_first() {
    let d_ = aid_name_assumption(env, d)
    env = env.push_rel(d_)
    hyps = hyps.prepend(d_)
  }
  { decls: hyps, }
}

// Some pre declaration of constant we are going to use. We avoid to use
// lazy as the binding of constants can change.

///|
fn aid_global(name : String) -> @kernel.Constr raise {
  @engine.constr_of_monomorphic_global(
    @library.Global::env(),
    @library.lib_ref(name),
  )
}

///|
fn aid_andb_prop() -> @kernel.Constr raise {
  aid_global("core.bool.andb_prop")
}

///|
fn aid_andb_true_intro() -> @kernel.Constr raise {
  aid_global("core.bool.andb_true_intro")
}

///|
fn aid_bb() -> @kernel.Constr raise {
  aid_global("core.bool.type")
}

///|
fn aid_tt() -> @kernel.Constr raise {
  aid_global("core.bool.true")
}

///|
fn aid_ff() -> @kernel.Constr raise {
  aid_global("core.bool.false")
}

///|
fn aid_eq() -> @kernel.Constr raise {
  aid_global("core.eq.type")
}

///|
fn aid_int63_eqb() -> @kernel.Constr raise {
  aid_global("num.int63.eqb")
}

///|
fn aid_float64_eqb() -> @kernel.Constr raise {
  aid_global("num.float.leibniz.eqb")
}

///|
fn aid_sumbool() -> @kernel.Constr raise {
  aid_global("core.sumbool.type")
}

///|
fn aid_andb() -> @kernel.Constr raise {
  aid_global("core.bool.andb")
}

///|
type AidIntroPattern = @lib.CAst[
  @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr],
]

///|
fn aid_induct_on(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let typ = @pretyping.get_type_of(env, sigma, c)
    let ((ind, u), _) = @pretyping.reduce_to_atomic_ind(env, sigma, typ)
    let (_, mip) = @kernel.lookup_mind_specif(env, ind)
    if mip.mind_sort.is_prop() {
      // Hijack the induction scheme to force the dependent one
      let (sigma, elim) = @pretyping.build_induction_scheme(
        env,
        sigma,
        (ind, u),
        true,
        Prop,
      )
      let id = @tactics.fresh_id_in_env(
        @sorted_set.SortedSet::empty(),
        "elim",
        env,
      )
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_evars(sigma),
        @engine.tcl_then(
          @tactics.pose_tac(Name(id), elim),
          @engine.tcl_then(
            @tactics.induction(
              false,
              None,
              c,
              None,
              Some((Var(id), @proofs.NoBindings)),
            ),
            @tactics.clear(@list.List([id])),
          ),
        ),
      )
    } else {
      @tactics.induction(false, None, c, None, None)
    }
  })
}

///|
fn aid_destruct_on(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @tactics.destruct(false, None, c, None, None)
}

///|
fn aid_destruct_on_using(
  c : @kernel.Constr,
  id : String,
) -> @engine.Tactic[Unit] {
  let p1 : AidIntroPattern = @lib.CAst::make(
    @proofs.IntroNaming(IntroAnonymous),
  )
  let p2 : AidIntroPattern = @lib.CAst::make(
    @proofs.IntroNaming(IntroIdentifier(id)),
  )
  @tactics.destruct(
    false,
    None,
    c,
    Some(
      @lib.CAst::make(
        @proofs.IntroOrPattern(@list.List([@list.List([p1]), @list.List([p2])])),
      ),
    ),
    None,
  )
}

///|
fn aid_destruct_on_as(
  c : @kernel.Constr,
  l : @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr],
) -> @engine.Tactic[Unit] {
  @tactics.destruct(false, None, c, Some(@lib.CAst::make(l)), None)
}

///|
let aid_inj_flags : @tactics.InjFlags? = Some({
  keep_proof_equalities: true, // necessary
  injection_pattern_l2r_order: true, // does not matter here
})

///|
fn aid_my_discr_tac() -> @engine.Tactic[Unit] raise {
  @tactics.discr_tac(false, None)
}

///|
fn aid_my_inj_tac(x : String) -> @engine.Tactic[Unit] {
  @tactics.inj(aid_inj_flags, None, false, None, (Var(x), @proofs.NoBindings))
}

///|
/// [mkFullInd]: reconstruct the inductive with the correct de Bruijn
/// indexes.
fn aid_mk_full_ind(
  env : @kernel.Env,
  indu : (@kernel.Inductive, @kernel.Instance),
  n : Int32,
) -> @kernel.Constr {
  let mib = env.lookup_mind(indu.0.mind)
  @kernel.mk_app(Ind(indu.0, indu.1), mib.mind_params_ctxt.instance(n))
}

///|
fn aid_mk_partial_ind(
  env : @kernel.Env,
  indu : (@kernel.Inductive, @kernel.Instance),
  n : Int32,
) -> @kernel.Constr {
  let mib = env.lookup_mind(indu.0.mind)
  let (_, recparams_ctx) = @kernel.inductive_nonrec_rec_paramdecls(mib, indu.1)
  @kernel.mk_app(Ind(indu.0, indu.1), recparams_ctx.instance(n))
}

///|
let aid_name_x : @kernel.BinderAnnot = { name: Name("X"), relevance: Relevant, }

///|
let aid_name_y : @kernel.BinderAnnot = { name: Name("Y"), relevance: Relevant, }

///|
let aid_anon_r : @kernel.BinderAnnot = { name: Anonymous, relevance: Relevant, }

///|
fn aid_mk_eqb_over(u : @kernel.Constr) -> @kernel.Constr raise {
  Prod(aid_name_x, u, Prod(aid_name_y, @kernel.lift(1, u), aid_bb()))
}

///|
fn aid_check_bool_is_defined() -> Unit raise {
  if !@library.has_ref("core.bool.type") {
    raise UndefinedCst("bool")
  }
}

///|
fn aid_check_no_indices(mib : @kernel.MutualInductiveBody) -> Unit raise {
  if mib.mind_packets.any(mip => mip.mind_nrealargs != 0) {
    raise DecidabilityIndicesNotSupported
  }
}

///|
fn aid_is_irrelevant(env : @kernel.Env, c : @kernel.Constr) -> Bool raise {
  match @pretyping.get_type_of(env, @engine.EvarMap::from_env(env), c) {
    Sort(SProp) => true
    _ => false
  }
}

///|
fn aid_expand_letins(
  ctx : @kernel.RelContext,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let mut i = 1
  let mut c = c
  for d in ctx.decls {
    match d {
      LocalAssum(_) => ()
      LocalDef(_, b, _) =>
        c = @kernel.substnl(
          [@kernel.lift(1, b)],
          i - 1,
          @kernel.liftn(1, i + 1, c),
        )
    }
    i = i + 1
  }
  c
}

///|
fn[A] aid_get_scheme(
  handle : @tactics.Handle,
  k : @tactics.SchemeKind[A],
  ind : @kernel.Inductive,
) -> @kernel.GlobRef {
  match @tactics.local_lookup_scheme(handle, k, ind) {
    None => abort("Auto_ind_decl.get_scheme: assertion failed")
    Some(c) => c
  }
}

///|
/// [Constant.change_label kn lbl]
fn aid_change_label(kn : @kernel.MutInd, lbl : String) -> @kernel.MutInd {
  kn.change_label(lbl)
}

///|
fn aid_deps_aux(
  kn : @kernel.MutInd,
  sigma : @engine.EvarMap,
  env : @kernel.Env,
  accu : @list.List[@kernel.Constant],
  c : @kernel.Constr,
) -> @list.List[@kernel.Constant] raise {
  let (c, a) = @pretyping.whd_all_stack(env, sigma, c)
  let fold_args = (accu : @list.List[@kernel.Constant]) => {
    let mut accu = accu
    for x in a {
      accu = aid_deps_aux(kn, sigma, env, accu, x)
    }
    accu
  }
  match @engine.kind(sigma, c) {
    Cast(x, _, _) =>
      aid_deps_aux(kn, sigma, env, accu, @kernel.mk_app(x, a.to_array()))
    App(_) => abort("Auto_ind_decl.get_inductive_deps: assertion failed")
    Ind(ind, _) =>
      if kn == ind.mind {
        // Example: Inductive T A := C : T (option A) -> T A.
        fold_args(accu)
      } else {
        let (_, mip) = @kernel.lookup_mind_specif(env, ind)
        // Types in SProp have trivial equality and are skipped
        // XXX should be substituting polymorphic universes
        if mip.mind_sort.is_sprop() {
          fold_args(accu)
        } else {
          fold_args(accu.prepend(ind.mind))
        }
      }
    Const(kn_, u) =>
      match env.constant_opt_value_in(kn_, u) {
        Some(c) =>
          aid_deps_aux(kn, sigma, env, accu, @kernel.mk_app(c, a.to_array()))
        None => accu
      }
    Rel(_)
    | Var(_)
    | Sort(_)
    | Prod(_)
    | Lambda(_)
    | LetIn(_)
    | Proj(_)
    | Construct(_)
    | Case(_)
    | CoFix(_)
    | Fix(_)
    | Meta(_)
    | Evar(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_) => {
      let g : (@kernel.RelDecl, @kernel.Env) -> @kernel.Env raise = (d, e) => {
        e.push_rel(d)
      }
      @engine.fold_constr_with_full_binders(
        env,
        sigma,
        g,
        (e, acc, c) => aid_deps_aux(kn, sigma, e, acc, c),
        env,
        fold_args(accu),
        c,
      )
    }
  }
}

///|
fn aid_get_inductive_deps(
  noprop~ : Bool,
  env : @kernel.Env,
  kn : @kernel.MutInd,
) -> @list.List[@kernel.Constant] raise {
  // fetching the mutual inductive body
  let mib = env.lookup_mind(kn)
  // number of params in the type
  aid_check_no_indices(mib)
  let env = env.push_rel_context(mib.mind_params_ctxt)
  let sigma = @engine.EvarMap::from_env(env)
  // This function is only trying to recursively compute the inductive
  // types appearing as arguments of the constructors. This is done to
  // support equality decision over hereditarily first-order types. It could
  // be performed in a much cleaner way, e.g. using the kernel normal form of
  // constructor types and kernel whd_all for the argument types.
  let mut accu : @list.List[@kernel.Constant] = @list.List([])
  for mip in mib.mind_packets {
    for i, lc in mip.mind_nf_lc {
      let (constr_ctx, _) = lc
      let n = mip.mind_consnrealdecls[i]
      if constr_ctx.length() < n {
        abort("List.chop")
      }
      let constr_ctx = constr_ctx.firstn(n)
      let mut env = env
      for decl in constr_ctx.oldest_first() {
        let t = decl.get_type()
        if !(noprop && aid_is_irrelevant(env, t)) {
          accu = aid_deps_aux(kn, sigma, env, accu, t)
        }
        env = env.push_rel(decl)
      }
    }
  }
  accu
}

// ---------------------------------------------------------------------------
// A compact data structure to remember for each declaration of the context
// if it is a type and comes with a Boolean equality; if it comes with an
// equality we remember the integer to subtract to the de Bruijn indices of
// the binder to get the equality.
// ---------------------------------------------------------------------------

///|
/// [eq_status]
priv enum AidEqStatus {
  AidEnd
  /// the number of consecutive declarations without an equality
  AidWithoutEq(Int32, AidEqStatus)
  /// the list of shifts for consecutive declarations with an equality
  AidWithEq(@list.List[Int32], AidEqStatus)
}

///|
fn aid_add_eq_status_no(s : AidEqStatus) -> AidEqStatus {
  match s {
    AidWithEq(_) | AidEnd => AidWithoutEq(1, s)
    AidWithoutEq(n, s) => AidWithoutEq(n + 1, s)
  }
}

///|
fn aid_set_eq_status_yes_aux(
  n : Int32,
  q : Int32,
  s : AidEqStatus,
) -> AidEqStatus {
  match s {
    AidWithoutEq(p, AidEnd) if n == p =>
      AidWithoutEq(p - 1, AidWithEq(@list.List([q]), AidEnd))
    AidWithoutEq(p, AidWithEq(l, s)) if n == p =>
      AidWithoutEq(p - 1, AidWithEq(l.prepend(q), s))
    AidWithoutEq(p, s) if n < p =>
      AidWithoutEq(n - 1, AidWithEq(@list.List([q]), AidWithoutEq(p - n, s)))
    AidWithoutEq(p, s) if n == 1 =>
      AidWithEq(@list.List([q]), AidWithoutEq(p - 1, s))
    AidWithoutEq(p, s) =>
      AidWithoutEq(p, aid_set_eq_status_yes_aux(n - p, q, s))
    AidWithEq(l, s) =>
      AidWithEq(l, aid_set_eq_status_yes_aux(n - l.length(), q, s))
    AidEnd => abort("Auto_ind_decl.set_eq_status_yes: assertion failed")
  }
}

///|
fn aid_has_decl_equality(n : Int32, status : AidEqStatus) -> Int32? {
  match status {
    AidWithEq(l, _) if n <= l.length() =>
      match l.nth(n - 1) {
        Some(x) => Some(x)
        None => abort("List.nth")
      }
    AidWithEq(l, s) => aid_has_decl_equality(n - l.length(), s)
    AidWithoutEq(p, _) if n <= p => None
    AidWithoutEq(p, s) => aid_has_decl_equality(n - p, s)
    AidEnd => abort("Auto_ind_decl.has_decl_equality: assertion failed")
  }
}

///|
/// The reallocation of variables to be done during the translation:
/// [env] is the current env at the corresponding step of the translation;
/// [lift] is the lift for the original variables; [eq_status] tells how to
/// get the equality associated with a variable if any; [ind_pos] tells the
/// position of recursive calls (it could have been avoided by replacing the
/// recursive occurrences of ind in an inductive definition by variables).
priv struct AidEnvLift {
  env : @kernel.Env // Gamma
  lift : @kernel.Lift // lift : Gamma + Gamma_eq |- Gamma
  eq_status : AidEqStatus
  ind_pos : ((@kernel.Constant, Int32, @kernel.RelContext, Int32), Int32)?
}

///|
fn aid_lift_ind_pos(
  n : Int32,
  p : ((@kernel.Constant, Int32, @kernel.RelContext, Int32), Int32)?,
) -> ((@kernel.Constant, Int32, @kernel.RelContext, Int32), Int32)? {
  p.map(x => (x.0, x.1 + n))
}

///|
fn aid_empty_env_lift(env : @kernel.Env) -> AidEnvLift {
  { env, lift: @kernel.el_id, eq_status: AidEnd, ind_pos: None, }
}

///|
fn aid_push_env_lift(decl : @kernel.RelDecl, el : AidEnvLift) -> AidEnvLift {
  {
    env: el.env.push_rel(decl),
    lift: @kernel.el_lift(el.lift),
    eq_status: aid_add_eq_status_no(el.eq_status),
    ind_pos: aid_lift_ind_pos(1, el.ind_pos),
  }
}

///|
fn aid_set_replicate(n : Int32, q : Int32, el : AidEnvLift) -> AidEnvLift {
  {
    env: el.env,
    lift: el.lift,
    eq_status: aid_set_eq_status_yes_aux(n, q, el.eq_status),
    ind_pos: el.ind_pos,
  }
}

///|
fn aid_shiftn_env_lift(n : Int32, el : AidEnvLift) -> AidEnvLift {
  {
    ..el,
    lift: @kernel.el_shft(n, @kernel.el_liftn(n, el.lift)),
    ind_pos: aid_lift_ind_pos(n, el.ind_pos),
  }
}

///|
fn aid_find_ind_env_lift(
  el : AidEnvLift,
  ind : @kernel.Inductive,
) -> (Int32, @kernel.RelContext, Int32)? {
  match el.ind_pos {
    Some(((mind_, nrecparams, recparamsctx, nb_ind), n)) if ind.mind == mind_ =>
      Some((nrecparams, recparamsctx, n + nb_ind - ind.idx))
    _ => None
  }
}

///|
fn aid_shift_fix_env_lift(
  ind : @kernel.MutInd,
  nrecparams : Int32,
  recparamsctx : @kernel.RelContext,
  nb_ind : Int32,
  el : AidEnvLift,
) -> AidEnvLift {
  {
    env: el.env,
    lift: @kernel.el_shft(nb_ind, el.lift),
    eq_status: el.eq_status,
    ind_pos: Some(((ind, nrecparams, recparamsctx, nb_ind), 0)),
  }
}

///|
fn aid_push_rec_env_lift(
  recdef : @kernel.RecDecl,
  el : AidEnvLift,
) -> AidEnvLift {
  let n = recdef.names.length()
  {
    env: el.env.push_rec_types(recdef),
    lift: @kernel.el_liftn(n, el.lift),
    eq_status: aid_add_eq_status_no(el.eq_status),
    ind_pos: aid_lift_ind_pos(n, el.ind_pos),
  }
}

///|
fn aid_dest_lam_assum_expand(
  env : @kernel.Env,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) raise {
  let (ctx, c) = env.whd_decompose_lambda_decls(c)
  if ctx.length() == 0 {
    (ctx, c)
  } else {
    let t = @pretyping.get_type_of(
      env.push_rel_context(ctx),
      @engine.EvarMap::from_env(env),
      c,
    )
    let (ctx_, _) = env.whd_decompose_prod_decls(t)
    (
      ctx.append(ctx_),
      @kernel.mk_app(@kernel.lift(ctx_.length(), c), ctx_.instance(0)),
    )
  }
}

///|
fn aid_pred_context(
  env : @kernel.Env,
  ci : @kernel.CaseInfo,
  params : Array[@kernel.Constr],
  u : @kernel.Instance,
  nas : Array[@kernel.BinderAnnot],
) -> @kernel.RelContext {
  let (mib, mip) = @kernel.lookup_mind_specif(env, ci.ind)
  let paramdecl = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
  let paramsubst = @kernel.subst_of_rel_context_instance(paramdecl, params)
  if mip.mind_arity_ctxt.length() < mip.mind_nrealdecls {
    abort("List.chop")
  }
  let realdecls = mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls)
  let self_ = {
    let args = mip.mind_arity_ctxt.instance(0)
    let (lq, lu) = u.length()
    let inst = @kernel.Instance::abstract_instance(lq, lu)
    @kernel.mk_app(Ind(ci.ind, inst), args)
  }
  let na : @kernel.BinderAnnot = {
    name: Anonymous,
    relevance: mip.mind_relevance,
  }
  let realdecls = realdecls.push(LocalAssum(na, self_))
  @kernel.instantiate_context(u, paramsubst, nas, realdecls)
}

///|
fn aid_branch_context(
  env : @kernel.Env,
  ci : @kernel.CaseInfo,
  params : Array[@kernel.Constr],
  u : @kernel.Instance,
  nas : Array[@kernel.BinderAnnot],
  i : Int32,
) -> @kernel.RelContext {
  let (mib, mip) = @kernel.lookup_mind_specif(env, ci.ind)
  let paramdecl = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
  let paramsubst = @kernel.subst_of_rel_context_instance(paramdecl, params)
  let full = mip.mind_nf_lc[i].0
  if full.length() < mip.mind_consnrealdecls[i] {
    abort("List.chop")
  }
  let ctx = full.firstn(mip.mind_consnrealdecls[i])
  @kernel.instantiate_context(u, paramsubst, nas, ctx)
}

///|
/// [List.fold_right push_env_lift ctx env_lift]
fn aid_push_ctx_env_lift(
  ctx : @kernel.RelContext,
  el : AidEnvLift,
) -> AidEnvLift {
  let mut el = el
  for d in ctx.oldest_first() {
    el = aid_push_env_lift(d, el)
  }
  el
}

///|
fn aid_map_invert(
  f : (@kernel.Constr) -> @kernel.Constr,
  iv : @kernel.CaseInvert,
) -> @kernel.CaseInvert {
  match iv {
    NoInvert => NoInvert
    CaseInvert(a) => CaseInvert(a.map(f))
  }
}

///|
/// [beq_scheme_kind_aux]: forward reference to [beq_scheme_kind] (set in
/// [fn init]).
let aid_beq_scheme_kind_aux : Ref[
  () -> @tactics.SchemeKind[@tactics.Mutual] raise,
] = Ref(() => raise Failure("Undefined"))

///|
fn aid_build_beq_scheme_deps(
  env : @kernel.Env,
  kn : @kernel.MutInd,
) -> @list.List[@tactics.SchemeDependency] raise {
  let inds = aid_get_inductive_deps(noprop=true, env, kn)
  inds.map(ind => SchemeMutualDep(ind, (aid_beq_scheme_kind_aux.val)()))
}

// ---------------------------------------------------------------------------
// The Boolean equality translation
//
// The Boolean equality translation is a parametricity translation where
// each type T is interpreted as the pair of:
// - a (possibly degenerate) predicate T_R in Type over T (i.e. T_R :
//   T->Type)
// - when T is decidable, a Boolean equality T_E over (i.e. T_E : option
//   (T->T->bool) where None means not decidable, that is, at worst, unknown
//   to be decidable)
//
// This generalizes into an interpretation of each term M:T as:
// - an inhabitant [|M|] of T_R M
// by setting for sort s:
// - s_R := \T:s.{R:T->s ; E:option (T->T->bool)} and
// - s_E := None
// so that types T:s are indeed interpreted as a pair, namely by:
// - [|T|] := {R:=T_R; E:=T_E} : s_R T
// and, in particular:
// - [|Type(n)|] := {R:=Type(n)_R; E:=Type(n)_E) : Type(n+1)_R Type(n)
//
// In practice, to have simpler schemes, we won't support here the full
// hierarchy of sorts. That is, we assume that type parameters of a type
// will be instantiated only by small types (i.e. not containing sorts).
// This makes sense since equality on large types is anyway not decidable in
// the general case [*].
//
// Now, it happens that several parts of the translation are degenerate. For
// instance, if T is a small type (not containing sorts), then T_R M, which
// expresses that M realizes T, is a singleton for all M (we assume
// functional extensionality to treat the case of dependent product types).
// Therefore, M_T does not need to be defined in this case. Conversely, if T
// is not small, it is not decidable and T_E will be None.
//
// This means that at least T_R is degenerate or T_E is None and this also
// means that for M:T with degenerate T_R, we don't need to compute [|M|].R
//
// This further means that when translating a variable x:T with T small, it
// can just be translated to x:T without requiring the trivial information
// that T_R x is inhabited.
//
// Similarly for types T of the form [forall X, (forall Y ...) ... Y args]
// based on the assumption [*] that Y is instantiated only by small
// functorial types for which (Y args)_R would be degenerate.
//
// Similarly, based on the restriction above [*] that parameters are
// instantiated by small types, when translating a variable x:T with T an
// arity, i.e. of the form [... -> Type] (or at worst [... -> Type*Type]
// etc.), we can assume x to be instantiated by a small functorial type
// whose R translation is degenerate.
//
// It remains the declarations of the form X:T for T of the form
// [forall X, ... X args] where X is in negative position of a dependent
// product. If such X is instantiated by a large type in the definition, as
// in [Inductive I (F:forall X:Type, X->X) (B:F Type nat) := C : B -> I F B],
// we give up. Otherwise said, we support only the case when `X`is
// instantiated by a small type.
//
// Eventually, we thus need two translations:
// - T_R when T is large and it does not need to go under applicative
//   subterms since subterms [X args] are considered small by assumption [*]
// - T_E when T is small which needs to go under subterms and which thus
//   needs to be generalized into a translation M_E : T_R.E whenever T is
//   detected as decidable (in which case, T_R.E is typically of the form
//   T->T->bool or of the form (T.1->T.1->bool)*(T.2->T.2->bool), etc.)
//
// Below, the first translation is called [translate_type_eq] and the second
// [translate_term_eq]. Additionally, there is a copy-cat translation called
// "translate_term" that lifts M in the typing context of M_R.
//
// The function [translate_type_eq] takes as input a type T and a term M of
// type T and it returns T_R M.
//
// For M of type T, the function [translate_term_eq M] returns an object of
// type term T_R M, that is, when M is itself some type U, an object of type
// U->U->bool.
//
// Note that we don't use an option type for non-decidable types but instead
// raises an exception whenever a type is not detected as decidable.
//
// Future work might support:
// - exotic types such as
//   [Inductive I (F:forall X:Type, X->X) (B:F Type nat) := C : B -> I F B]
// - types with invertible indices like listn
// - dependent products over finite types (e.g. over bool->bool), and more
//   generally compact types whose equality is decidable (see Escardo-Oliva)
// ---------------------------------------------------------------------------

///|
/// The parameters of the local functions of [build_beq_scheme].
priv struct AidBeq {
  env : @kernel.Env
  handle : @tactics.Handle
}

///|
/// [eqName]
fn aid_eq_name(na : @kernel.BinderAnnot) -> @kernel.BinderAnnot {
  {
    ..na,
    name: match na.name {
      Name(s) => Name("eq_" + s)
      Anonymous => Name("eq_A")
    },
  }
}

///|
/// [translate_type_eq env_lift na c t]
fn aid_translate_type_eq(
  b : AidBeq,
  env_lift : AidEnvLift,
  na : @kernel.BinderAnnot,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> @kernel.Constr? raise {
  let (ctx, t) = b.env.whd_decompose_prod_decls(t)
  let (env_lift_, ctx_eq) = aid_translate_context_eq(b, env_lift, ctx)
  let inst = ctx.instance(0).map(x => aid_translate_term(env_lift_, x))
  let env_lift__ = aid_shiftn_env_lift(ctx_eq.length(), env_lift)
  let c = @kernel.mk_app(aid_translate_term(env_lift__, c), inst)
  let c : @kernel.Constr? = match t {
    Sort(_) => Some(aid_mk_eqb_over(c))
    Prod(_) | LetIn(_) =>
      abort("Auto_ind_decl.translate_type_eq: assertion failed")
    // [s] is necessaritly a sort
    Cast(t, k, _) =>
      match aid_translate_type_eq(b, env_lift_, na, c, t) {
        None => None
        Some(t) => Some(Cast(t, k, Prod(na, t, c)))
      }
    // TODO: take into account situations like (P:Type * Type) which could
    // be translated into (fst P->fst P>bool)*(snd P->snd P->bool); to be
    // done in parallel with preserving the types in Proj/Construct/CoFix
    Ind(_) => None
    Array(_) => None
    // We assume references to be references to small types and thus to
    // types with singleton realizability predicate; to support references
    // to large types, see comments above for the full translation
    App(_) | Rel(_) | Var(_) | Const(_) => None
    // The restricted translation translates only types
    Lambda(_) | Construct(_) =>
      abort("Auto_ind_decl.translate_type_eq: assertion failed")
    Case(ci, u, pms, ret, iv, tm, lbr) => {
      let { names: pnames, body: p, relevance: r, } = ret
      let env_lift_pred = aid_shiftn_env_lift(pnames.length(), env_lift)
      let t : @kernel.Constr = Case(
        ci,
        u,
        pms.map(x => aid_translate_term(env_lift_pred, x)),
        {
          names: pnames,
          body: aid_translate_term_with_binders(env_lift_pred, pnames, p),
          relevance: r,
        },
        aid_map_invert(x => aid_translate_term(env_lift_pred, x), iv),
        Rel(1),
        lbr.map(br => {
          names: br.names,
          body: aid_translate_term_with_binders(
            env_lift_pred,
            br.names,
            br.body,
          ),
        }),
      )
      // in the restricted translation, only types are translated and the
      // return predicate is necessarily a type
      let p : @kernel.Constr = Prod(aid_anon_r, t, p)
      let lbr_ : Array[@kernel.CaseBranch?] = []
      for i, br in lbr {
        let ctx = aid_branch_context(b.env, ci, pms, u, br.names, i)
        let env_lift_ = aid_push_ctx_env_lift(ctx, env_lift)
        lbr_.push(
          match aid_translate_type_eq(b, env_lift_, na, Rel(1), br.body) {
            None => None
            Some(t_eq) =>
              Some({ names: br.names, body: Lambda(na, br.body, t_eq), })
          },
        )
      }
      if lbr_.all(x => x is Some(_)) {
        let lbr = lbr_.map(x => x.unwrap())
        let case_ : @kernel.Constr = Case(
          ci,
          u,
          pms,
          { names: pnames, body: p, relevance: r, },
          iv,
          aid_translate_term(env_lift, tm),
          lbr,
        )
        Some(@kernel.mk_app(case_, [c]))
      } else {
        None
      }
    }
    // TODO: in parallel with traversing Fix in translate_term_eq to look
    // for types, traverse Fix to look for Type here
    Fix(_) => None
    // Not building a type
    Proj(_) | CoFix(_) | Int(_) | Float(_) | String(_) => None
    Meta(_) | Evar(_) =>
      abort("Auto_ind_decl.translate_type_eq: assertion failed") // kernel terms
  }
  c.map(c => @kernel.it_mk_prod_or_letin(c, ctx_eq))
}

///|
/// [translate_term_eq env_lift c]
fn aid_translate_term_eq(
  b : AidBeq,
  env_lift : AidEnvLift,
  c : @kernel.Constr,
) -> @kernel.Constr? raise {
  let env = b.env
  let (ctx, c) = aid_dest_lam_assum_expand(env_lift.env, c)
  let (env_lift, ctx) = aid_translate_context_eq(b, env_lift, ctx)
  let c : @kernel.Constr? = match c {
    Rel(x) =>
      match aid_has_decl_equality(x, env_lift.eq_status) {
        Some(n) => Some(Rel(@kernel.reloc_rel(x, env_lift.lift) - n))
        None => None
      }
    Var(x) =>
      if env.is_arity(@kernel.type_of_variable(env, x)) {
        // Support for working in a context with "eq_x : x -> x -> bool"
        let eid = "eq_" + x
        if env.lookup_named(eid) is None {
          raise ParameterWithoutEquality(VarRef(x))
        }
        Some(Var(eid))
      } else {
        None
      }
    Cast(c, k, t) => {
      // [match translate_term_eq .., translate_type_eq .. with]: the
      // scrutinee of a match on a tuple is evaluated from the left
      let c_ = aid_translate_term_eq(b, env_lift, c)
      let t_ = aid_translate_type_eq(b, env_lift, aid_anon_r, c, t)
      match (c_, t_) {
        (Some(c), Some(t)) => Some(Cast(c, k, t))
        (None, None) => None
        _ => abort("Auto_ind_decl.translate_term_eq: assertion failed")
      }
    }
    Lambda(_) | LetIn(_) =>
      abort("Auto_ind_decl.translate_term_eq: assertion failed")
    App(f, args) => {
      let (f, args) : (@kernel.Constr?, Array[@kernel.Constr]) = match f {
        Ind(ind_, _) =>
          match aid_find_ind_env_lift(env_lift, ind_) {
            Some((nrecparams, _, n)) if args.length() >= nrecparams =>
              (Some(Rel(n)), args[nrecparams:].to_owned())
            _ => (aid_translate_term_eq(b, env_lift, f), args)
          }
        Const(kn, u) =>
          match env.constant_opt_value_in(kn, u) {
            Some(c) =>
              (aid_translate_term_eq(b, env_lift, @kernel.mk_app(c, args)), [])
            None => (aid_translate_term_eq(b, env_lift, f), args)
          }
        _ => (aid_translate_term_eq(b, env_lift, f), args)
      }
      match f {
        Some(f) =>
          Some(@kernel.mk_app(f, aid_translate_arguments_eq(b, env_lift, args)))
        None => None
      }
    }
    Ind(ind_, u) =>
      match aid_find_ind_env_lift(env_lift, ind_) {
        Some((_, recparamsctx, n)) =>
          Some(
            @kernel.it_mk_lambda_or_letin(
              Rel(n),
              aid_translate_context(env_lift, recparamsctx),
            ),
          )
        None =>
          Some(
            @kernel.mk_ref(
              aid_get_scheme(b.handle, (aid_beq_scheme_kind_aux.val)(), ind_),
              u,
            ),
          )
      }
    Const(kn, u) =>
      if env.is_int63_type(kn) {
        Some(aid_int63_eqb())
      } else if env.is_float64_type(kn) {
        Some(aid_float64_eqb())
      } else if env.is_array_type(kn) {
        // TODO
        raise ParameterWithoutEquality(ConstRef(kn))
      } else {
        match env.constant_opt_value_in(kn, u) {
          Some(c) => aid_translate_term_eq(b, env_lift, c)
          None =>
            if env.is_arity(@kernel.type_of_constant_in(env, kn, u)) {
              // Support for working in a context with "eq_x : x -> x -> bool"
              // Needs Hints, see test suite
              let eq_lbl = "eq_" + kn.get_label()
              let kneq = aid_change_label(kn, eq_lbl)
              if env.mem_constant(kneq) {
                ignore(env.constant_opt_value_in(kneq, u))
                Some(Const(kneq, u))
              } else {
                raise ParameterWithoutEquality(ConstRef(kn))
              }
            } else {
              None
            }
        }
      }
    // TODO: in parallel with preserving Type for Ind in translate_type_eq,
    // preserve the types in Construct/CoFix
    Proj(_) | Construct(_) | CoFix(_) => None
    Case(ci, u, pms, ret, iv, tm, lbr) => {
      let { names: pnames, body: p, relevance: r, } = ret
      let pctx = aid_pred_context(env, ci, pms, u, pnames)
      let env_lift_pred = aid_push_ctx_env_lift(pctx, env_lift)
      let n = pnames.length()
      let c : @kernel.Constr = Case(
        ci,
        u,
        pms.map(x => @kernel.lift(n, x)),
        { names: pnames, body: @kernel.liftn(n, n + 1, p), relevance: r, },
        aid_map_invert(x => @kernel.lift(n, x), iv),
        Rel(1),
        lbr.map(br => {
          let q = br.names.length()
          { names: br.names, body: @kernel.liftn(n, n + q + 1, br.body), }
        }),
      )
      let p = aid_translate_type_eq(b, env_lift_pred, aid_anon_r, c, p)
      let lbr_ : Array[@kernel.CaseBranch?] = []
      for i, br in lbr {
        let ctx = aid_branch_context(env, ci, pms, u, br.names, i)
        let env_lift_ = aid_push_ctx_env_lift(ctx, env_lift)
        lbr_.push(
          match aid_translate_term_eq(b, env_lift_, br.body) {
            None => None
            Some(t_eq) => Some({ names: br.names, body: t_eq, })
          },
        )
      }
      match p {
        Some(p) if lbr_.all(x => x is Some(_)) => {
          let lbr = lbr_.map(x => x.unwrap())
          Some(
            Case(
              ci,
              u,
              pms,
              { names: pnames, body: p, relevance: r, },
              iv,
              aid_translate_term(env_lift, tm),
              lbr,
            ),
          )
        }
        _ => None
      }
    }
    Fix(fix) => {
      // Almost work: would need:
      // 1. that the generated fix has an eq_status registration telling
      //    that an original recursive call should be interpreted as the
      //    pair of the whole fix and of the translated recursive call
      //    building the equality
      // 2. something to do around either packaging the type with its
      //    equality, or begin able for a match to have a return predicate
      //    different though convertible to itself, namely here a fix of
      //    match (see test-suite)
      let { recindxs, decl: recdef, .. } = fix
      let mkfix = (j : Int32) => {
        @kernel.Constr::Fix({ recindxs, index: j, decl: recdef, })
      }
      let typarray : Array[@kernel.Constr?] = []
      for i, t in recdef.types {
        typarray.push(
          aid_translate_type_eq(b, env_lift, aid_anon_r, mkfix(i), t),
        )
      }
      let env_lift_types = aid_push_rec_env_lift(recdef, env_lift)
      let bodies : Array[@kernel.Constr?] = []
      for body in recdef.bodies {
        bodies.push(aid_translate_term_eq(b, env_lift_types, body))
      }
      // the translated fixpoint (when all parts are translated) is
      // discarded, as upstream
      None
    }
    Sort(_) => raise InductiveWithSort // would require a more sophisticated translation
    Prod(_) => raise InductiveWithProduct // loss of decidable if uncountable domain
    Meta(_) | Evar(_) => None // assert false!
    Int(_) | Float(_) | String(_) | Array(_) => None
  }
  c.map(c => @kernel.it_mk_lambda_or_letin(c, ctx))
}

///|
/// [translate_context_eq env_lift ctx]: translate context by adding a
/// context of Boolean equalities for each type argument.
///
/// Example of translated context:
/// (F : (U -> U) -> nat -> U)
/// (eq_F : forall G, (forall A, eq A -> eq (G A)) -> nat -> eq (F G))
fn aid_translate_context_eq(
  b : AidBeq,
  env_lift : AidEnvLift,
  ctx : @kernel.RelContext,
) -> (AidEnvLift, @kernel.RelContext) raise {
  let ctx = aid_name_context(env_lift.env, ctx)
  let mut el = env_lift
  let mut n = ctx.length()
  let mut ctx_with_eq = ctx.decls
  for decl in ctx.oldest_first() {
    let el_pushed = aid_push_env_lift(decl, el)
    let env_lift_ = aid_shiftn_env_lift(n - 1, el_pushed)
    match decl {
      LocalDef(na, c, t) => {
        // [match translate_term_eq .., translate_type_eq .. with]: the
        // scrutinee of a match on a tuple is evaluated from the left
        let eq_c = aid_translate_term_eq(b, env_lift_, @kernel.lift(1, c))
        let eq_typ = aid_translate_type_eq(
          b,
          env_lift_,
          na,
          Rel(1),
          @kernel.lift(1, t),
        )
        match (eq_c, eq_typ) {
          (Some(eq_c), Some(eq_typ)) => {
            el = aid_set_replicate(1, n, el_pushed)
            ctx_with_eq = ctx_with_eq.prepend(
              LocalDef(aid_eq_name(na), eq_c, eq_typ),
            )
          }
          (None, None) => {
            el = el_pushed
            n = n - 1
          }
          _ => abort("Auto_ind_decl.translate_context_eq: assertion failed")
        }
      }
      LocalAssum(na, t) =>
        match
          aid_translate_type_eq(b, env_lift_, na, Rel(1), @kernel.lift(1, t)) {
          Some(eq_typ) => {
            el = aid_set_replicate(1, n, el_pushed)
            ctx_with_eq = ctx_with_eq.prepend(
              LocalAssum(aid_eq_name(na), eq_typ),
            )
          }
          None => {
            el = el_pushed
            n = n - 1
          }
        }
    }
  }
  (aid_shiftn_env_lift(n, el), { decls: ctx_with_eq, })
}

///|
/// [translate_arguments_eq env_lift args]: translate arguments by adding
/// Boolean equality when relevant.
///
/// Examples of translated applications:
/// F (fun A => A) 0
/// eq_F (fun A => A) (fun A eq_A => eq_A) 0
///
/// F (fun A => list A) 0
/// eq_F (fun A => list A) (fun A eq_A => eq_list A eq_A) 0
fn aid_translate_arguments_eq(
  b : AidBeq,
  env_lift : AidEnvLift,
  args : Array[@kernel.Constr],
) -> Array[@kernel.Constr] raise {
  let args_ = args.map(x => aid_translate_term(env_lift, x))
  let eq_args : Array[@kernel.Constr] = []
  for a in args {
    match aid_translate_term_eq(b, env_lift, a) {
      Some(e) => eq_args.push(e)
      None => ()
    }
  }
  args_ + eq_args
}

///|
/// [translate_term env_lift c]: copy-cat translation with relocation.
fn aid_translate_term(
  env_lift : AidEnvLift,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.exliftn(env_lift.lift, c)
}

///|
/// [translate_context env_lift ctx]
/// ([Context.Rel.map_with_binders]: [f] gets [length ctx] for the most
/// recent declaration, down to [1] for the oldest one).
fn aid_translate_context(
  env_lift : AidEnvLift,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  let decls = ctx.to_array()
  let len = decls.length()
  let out : Array[@kernel.RelDecl] = []
  for j, d in decls {
    let k = len - j
    out.push(
      d.map(c => aid_translate_term(aid_shiftn_env_lift(k, env_lift), c)),
    )
  }
  { decls: @list.List(out), }
}

///|
/// [translate_term_with_binders env_lift (names, c)]
fn aid_translate_term_with_binders(
  env_lift : AidEnvLift,
  names : Array[@kernel.BinderAnnot],
  c : @kernel.Constr,
) -> @kernel.Constr {
  aid_translate_term(aid_shiftn_env_lift(names.length(), env_lift), c)
}

///|
/// [make_andb_list]
fn aid_make_andb_list(l : @list.List[@kernel.Constr]) -> @kernel.Constr raise {
  match l {
    Empty => aid_tt()
    More(eq, tail=eqs) => {
      let mut acc = eq
      for e in eqs {
        acc = @kernel.mk_app(aid_andb(), [e, acc])
      }
      acc
    }
  }
}

///|
/// [List.lastn n ctx] on a rel context (the [n] oldest declarations).
fn aid_lastn_ctx(n : Int32, ctx : @kernel.RelContext) -> @kernel.RelContext {
  let len = ctx.length()
  if n < 0 || n > len {
    abort("List.lastn")
  }
  ctx.skipn(len - n)
}

///|
/// [build_beq_scheme env handle kn]
fn aid_build_beq_scheme(
  env : @kernel.Env,
  handle : @tactics.Handle,
  kn : @kernel.MutInd,
) -> (Array[@kernel.Constr], @engine.UState) raise {
  aid_check_bool_is_defined()
  // predef coq's boolean type
  // here I leave the Naming thingy so that the type of the function is more
  // readable for the user
  let b : AidBeq = { env, handle, }
  // Starting translating the inductive block to Boolean equalities;
  // Morally corresponds to the Ind case of translate_term_eq

  // fetching the mutual inductive body
  let mib = env.lookup_mind(kn)
  // Setting universes
  let auctx = @kernel.universes_context(mib.mind_universes)
  let (uctx, u) = @engine.UState::from_env(env).fresh_instance(
    @engine.univ_rigid, auctx,
  )
  // number of inductives in the mutual
  let nb_ind = mib.mind_packets.length()
  let truly_recursive = mib.mind_packets.any(@pretyping.mis_is_recursive)
  // params context divided
  let (nonrecparams_ctx, recparams_ctx) = @kernel.inductive_nonrec_rec_paramdecls(
    mib, u,
  )
  let params_ctx = recparams_ctx.append(nonrecparams_ctx)
  let nparamsdecls = params_ctx.length()
  aid_check_no_indices(mib)
  let (env_lift_recparams, recparams_ctx_with_eqs) = aid_translate_context_eq(
    b,
    aid_empty_env_lift(env),
    recparams_ctx,
  )
  let (env_lift_recparams_fix, names, types) : (
    AidEnvLift,
    Array[@kernel.BinderAnnot],
    Array[@kernel.Constr],
  ) = match mib.mind_finite {
    CoFinite => raise NoDecidabilityCoInductive
    // Hum, there exist non-recursive mutual types...
    Finite if truly_recursive || nb_ind > 1 => {
      // rec name
      let rec_name = (i : Int32) => mib.mind_packets[i].mind_typename + "_eqrec"
      let names : Array[@kernel.BinderAnnot] = Array::makei(nb_ind, i => {
        name: Name(rec_name(i)),
        relevance: Relevant,
      })
      let types : Array[@kernel.Constr] = []
      for i in 0..<nb_ind {
        let t = aid_translate_type_eq(
          b,
          env_lift_recparams,
          aid_anon_r,
          aid_mk_partial_ind(env, ({ mind: kn, idx: i, }, u), 0),
          // any sort:
          @kernel.it_mk_prod_or_letin(@kernel.mk_set, nonrecparams_ctx),
        )
        match t {
          Some(t) => types.push(t)
          None => abort("Option.get")
        }
      }
      (
        aid_shift_fix_env_lift(
          kn,
          mib.mind_nparams_rec,
          recparams_ctx,
          nb_ind,
          env_lift_recparams,
        ),
        names,
        types,
      )
    }
    Finite | BiFinite => (env_lift_recparams, [], [])
  }
  let (env_lift_recparams_fix_nonrecparams, nonrecparams_ctx_with_eqs) = aid_translate_context_eq(
    b, env_lift_recparams_fix, nonrecparams_ctx,
  )
  let make_one_eq = (cur : Int32) => {
    // construct the "fun A B ... N, eqA eqB eqC ... N => fixpoint" part
    let ind : @kernel.Inductive = { mind: kn, idx: cur, }
    let indu = (ind, u)
    let tomatch_ctx : @kernel.RelContext = {
      decls: @list.List([
        LocalAssum(
          aid_name_y,
          aid_translate_term(
            aid_shiftn_env_lift(1, env_lift_recparams_fix_nonrecparams),
            aid_mk_full_ind(env, indu, 0),
          ),
        ),
        LocalAssum(
          aid_name_x,
          aid_translate_term(
            env_lift_recparams_fix_nonrecparams,
            aid_mk_full_ind(env, indu, 0),
          ),
        ),
      ]),
    }
    let env_lift_recparams_fix_nonrecparams_tomatch = aid_shiftn_env_lift(
      2, env_lift_recparams_fix_nonrecparams,
    )
    // current inductive we are working on
    let pred = {
      let cur_packet = mib.mind_packets[cur]
      // Inductive toto : [rettyp] :=
      let rettyp = @kernel.type_of_inductive((mib, cur_packet), u)
      // split rettyp in a list without the non rec params and the last ->
      // e.g. Inductive vec (A:Set) : nat -> Set := ... will do [nat]
      let (_, rettyp) = @kernel.decompose_prod_n_decls(nparamsdecls, rettyp)
      let (rettyp_l, _) = @kernel.decompose_prod_decls(rettyp)
      // construct the predicate for the Case part
      @kernel.it_mk_lambda_or_letin(
        Lambda(
          aid_anon_r,
          aid_mk_full_ind(env, indu, rettyp_l.length()),
          aid_bb(),
        ),
        rettyp_l,
      )
    }
    // make_one_eq
    // do the [| C1 ... =>  match Y with ... end
    //           ...
    //           Cn => match Y with ... end |]  part
    let rci : @kernel.Relevance = Relevant // returning a boolean, hence relevant
    let constrs = {
      let params = @list.List(params_ctx.instance(0))
      @pretyping.get_constructors(
        env,
        @pretyping.make_ind_family((ind, u), params),
      )
    }
    let body = match env.get_projections(ind) {
      Some(projs) => {
        // A primitive record
        let cs_args = constrs[0].cs_args
        let nb_cstr_args = cs_args.length()
        let mut ndx = nb_cstr_args
        let mut el = env_lift_recparams_fix_nonrecparams_tomatch
        let mut l : @list.List[@kernel.Constr] = @list.List([])
        for decl in cs_args.oldest_first() {
          let env_lift_ = aid_push_env_lift(decl, el)
          match decl {
            LocalDef(_) => ()
            LocalAssum(_, cc) =>
              if !aid_is_irrelevant(el.env, cc) {
                let prev = aid_lastn_ctx(nb_cstr_args - ndx, cs_args)
                let cc = aid_expand_letins(prev, cc)
                if @kernel.noccur_between(1, nb_cstr_args - ndx, cc) {
                  let cc = @kernel.lift(ndx - nb_cstr_args, cc)
                  match
                    aid_translate_term_eq(
                      b, env_lift_recparams_fix_nonrecparams_tomatch, cc,
                    ) {
                    None => raise EqUnknown("type") // A supported type should have an eq
                    Some(eqA) => {
                      let (proj, relevance) = projs[prev.nhyps()]
                      let proj : @kernel.Projection = {
                        repr: proj,
                        unfolded: true,
                      }
                      l = l.prepend(
                        @kernel.mk_app(eqA, [
                          Proj(proj, relevance, Rel(2)),
                          Proj(proj, relevance, Rel(1)),
                        ]),
                      )
                    }
                  }
                } else {
                  raise InternalDependencies
                }
              }
          }
          ndx = ndx - 1
          el = env_lift_
        }
        aid_make_andb_list(l)
      }
      None => {
        // An inductive type
        let ci = @pretyping.make_case_info(env, ind, MatchStyle)
        let nconstr = constrs.length()
        let ar : Array[@kernel.Constr] = []
        for i in 0..<nconstr {
          let nb_cstr_args = constrs[i].cs_args.length()
          let env_lift_recparams_fix_nonrecparams_tomatch_csargsi = aid_shiftn_env_lift(
            nb_cstr_args, env_lift_recparams_fix_nonrecparams_tomatch,
          )
          let ar2 : Array[@kernel.Constr] = []
          for j in 0..<nconstr {
            let env_lift_recparams_fix_nonrecparams_tomatch_csargsij = aid_shiftn_env_lift(
              nb_cstr_args, env_lift_recparams_fix_nonrecparams_tomatch_csargsi,
            )
            let cc = if i == j {
              let cs_args = constrs[j].cs_args
              let mut ndx = nb_cstr_args
              let mut el = env_lift_recparams_fix_nonrecparams_tomatch_csargsij
              let mut l : @list.List[@kernel.Constr] = @list.List([])
              for decl in cs_args.oldest_first() {
                let env_lift_ = aid_push_env_lift(decl, el)
                match decl {
                  LocalDef(_) => ()
                  LocalAssum(_, cc) =>
                    if !aid_is_irrelevant(el.env, cc) {
                      let cc = aid_expand_letins(
                        aid_lastn_ctx(nb_cstr_args - ndx, cs_args),
                        cc,
                      )
                      if @kernel.noccur_between(1, nb_cstr_args - ndx, cc) {
                        let cc = @kernel.lift(ndx - nb_cstr_args, cc)
                        match
                          aid_translate_term_eq(
                            b, env_lift_recparams_fix_nonrecparams_tomatch_csargsij,
                            cc,
                          ) {
                          None => raise EqUnknown("type") // A supported type should have an eq
                          Some(eqA) =>
                            l = l.prepend(
                              @kernel.mk_app(eqA, [
                                Rel(ndx + nb_cstr_args),
                                Rel(ndx),
                              ]),
                            )
                        }
                      } else {
                        raise InternalDependencies
                      }
                    }
                }
                ndx = ndx - 1
                el = env_lift_
              }
              aid_make_andb_list(l)
            } else {
              aid_ff()
            }
            let cs_argsj = aid_translate_context(
              env_lift_recparams_fix_nonrecparams_tomatch_csargsi,
              constrs[j].cs_args,
            )
            ar2.push(@kernel.it_mk_lambda_or_letin(cc, cs_argsj))
          }
          let predj = aid_translate_term(
            env_lift_recparams_fix_nonrecparams_tomatch_csargsi, pred,
          )
          let case_ = @pretyping.simple_make_case_or_project(
            env,
            @engine.EvarMap::from_env(env),
            ci,
            (predj, rci),
            NoInvert,
            Rel(nb_cstr_args + 1),
            ar2,
          )
          let cs_argsi = aid_translate_context(
            env_lift_recparams_fix_nonrecparams_tomatch,
            constrs[i].cs_args,
          )
          ar.push(@kernel.it_mk_lambda_or_letin(case_, cs_argsi))
        }
        let predi = aid_translate_term(
          env_lift_recparams_fix_nonrecparams_tomatch, pred,
        )
        @pretyping.simple_make_case_or_project(
          env,
          @engine.EvarMap::from_env(env),
          ci,
          (predi, rci),
          NoInvert,
          Rel(2),
          ar,
        )
      }
    }
    @kernel.it_mk_lambda_or_letin(
      @kernel.it_mk_lambda_or_letin(body, tomatch_ctx),
      nonrecparams_ctx_with_eqs,
    )
  }
  // build_beq_scheme
  let check_elim = (i : Int32) => {
    let kelim = @pretyping.elim_sort((mib, mib.mind_packets[i]))
    if !env.qualities().eliminates_to(kelim.quality(), QConstant(QType)) {
      raise NonSingletonProp({ mind: kn, idx: i, })
    }
  }
  let res : Array[@kernel.Constr] = match mib.mind_finite {
    CoFinite => raise NoDecidabilityCoInductive
    // Hum...
    Finite if truly_recursive || nb_ind > 1 => {
      let cores : Array[@kernel.Constr] = []
      for i in 0..<nb_ind {
        cores.push(make_one_eq(i))
      }
      let res : Array[@kernel.Constr] = []
      for i in 0..<nb_ind {
        check_elim(i)
        let decr_arg = nonrecparams_ctx_with_eqs.length()
        let fix : @kernel.Constr = Fix({
          recindxs: Array::make(nb_ind, decr_arg),
          index: i,
          decl: { names, types, bodies: cores, },
        })
        res.push(@kernel.it_mk_lambda_or_letin(fix, recparams_ctx_with_eqs))
      }
      res
    }
    Finite | BiFinite => {
      if nb_ind != 1 {
        abort("Auto_ind_decl.build_beq_scheme: assertion failed")
      }
      // If the inductive type is not recursive, the fixpoint is not used,
      // so let's replace it with garbage
      check_elim(0)
      [@kernel.it_mk_lambda_or_letin(make_one_eq(0), recparams_ctx_with_eqs)]
    }
  }
  let uctx = {
    // infer univ constraints
    // For instance template poly inductive produces a univ monomorphic
    // scheme which when applied needs to constrain the universe of its
    // argument
    let mut sigma = @engine.EvarMap::from_ustate(uctx)
    for c in res {
      sigma = @pretyping.type_of(env, sigma, c).0
    }
    sigma.ustate()
  }
  (res, uctx)
}

///|
/// [beq_scheme_kind]: the scheme kind "beq" of Boolean equalities of a
/// block of mutual inductive types.
pub let beq_scheme_kind : @tactics.SchemeKind[@tactics.Mutual] = @tactics.declare_mutual_scheme_object(
  "beq",
  deps=aid_build_beq_scheme_deps,
  aid_build_beq_scheme,
) catch {
  e =>
    abort(
      "Auto_ind_decl: cannot declare scheme beq: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
fn init_auto_ind_decl() -> Unit {
  aid_beq_scheme_kind_aux.val = () => beq_scheme_kind
}
