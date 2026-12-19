// Port of vernac/leminv.ml (+ leminv.mli): inversion lemmas ([Derive
// Inversion] and friends) and their application ([inversion ... using]).
//
// Deviations:
// - [lemInv_clause] is [lem_inv_clause]; the private functions are
//   prefixed by [linv_] ([lemInv] is [linv_lem_inv], ...).
// - [Not_found] of [find_rectype] is an [Option].
// - The [assert] that the computed inversion goal is closed in the
//   initial signature aborts; so does [List.hd] on an empty partial proof.
// - The handler [Failure _ | UserError _] of [lemInv] looks through
//   located errors and re-raises the other errors.

///|
/// The message of the error raised when no inductive predicate is found.
fn linv_no_inductive_inconstr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  constr : @kernel.Constr,
) -> @lib.Pp raise {
  @lib.str("Cannot recognize an inductive predicate in ") +
  @printing.pr_leconstr_env(env, sigma, constr) +
  @lib.str(".") +
  @lib.spc() +
  @lib.str("If there is one, may be the structure of the arity") +
  @lib.spc() +
  @lib.str("or of the type of constructors") +
  @lib.spc() +
  @lib.str("is hidden by constant definitions.")
}

// Inversion stored in lemmas
//
// ALGORITHM:
//
// An inversion stored in a lemma is computed from a term-pattern, in a
// signature, as follows:
//
// Suppose we have an inductive relation, (I abar), in a signature Gamma:
//
//     Gamma |- (I abar)
//
// Then we compute the free-variables of abar. Suppose that Gamma is thinned
// out to only include these.
//
// [We need technically to require that all free-variables of the types of
// the free variables of abar are themselves free-variables of abar. This
// needs to be checked, but it should not pose a problem - it is hard to
// imagine cases where it would not hold.]
//
// Now, we pose the goal:
//
//     (P:(Gamma)Prop)(Gamma)(I abar)->(P vars[Gamma]).
//
// We execute the tactic:
//
// REPEAT Intro THEN (OnLastHyp (Inv NONE false o outSOME))
//
// This leaves us with some subgoals. All the assumptions after "P" in these
// subgoals are new assumptions. I.e. if we have a subgoal,
//
//     P:(Gamma)Prop, Gamma, Hbar:Tbar |- (P ybar)
//
// then the assumption we needed to have was
//
//    (Hbar:Tbar)(P ybar)
//
// So we construct all the assumptions we need, and rebuild the goal with
// these assumptions. Then, we can re-apply the same tactic as above, but
// instead of stopping after the inversion, we just apply the respective
// assumption in each subgoal.

///|
/// [add_prods_sign env sigma t]
fn linv_add_prods_sign(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Env, @kernel.Constr) raise {
  match @engine.kind(sigma, @pretyping.whd_all(env, sigma, t)) {
    Prod(na, c1, b) => {
      let id = @engine.id_of_name_using_hdchar(env, sigma, t, na.name)
      let b2 = @kernel.subst1(Var(id), b)
      linv_add_prods_sign(
        @engine.push_named(ProofVar, NLocalAssum(id, na.relevance, c1), env),
        sigma,
        b2,
      )
    }
    LetIn(na, c1, t1, b) => {
      let id = @engine.id_of_name_using_hdchar(env, sigma, t, na.name)
      let b2 = @kernel.subst1(Var(id), b)
      linv_add_prods_sign(
        @engine.push_named(ProofVar, NLocalDef(id, na.relevance, c1, t1), env),
        sigma,
        b2,
      )
    }
    _ => (env, t)
  }
}

///|
/// [compute_first_inversion_scheme env sigma ind sort dep_option]
///
/// [dep_option] indicates whether the inversion lemma is dependent or not.
/// If it is dependent and I is of the form (x_bar:T_bar)(I t_bar) then the
/// stated goal will be (x_bar:T_bar)(H:(I t_bar))(P t_bar H) where
/// P:(x_bar:T_bar)(H:(I x_bar))[sort]. The generalisation of such a goal at
/// the moment of the dependent case should be easy.
///
/// If it is non dependent, then if [I]=(I t_bar) and (x_bar:T_bar) are the
/// variables occurring in [I], then the stated goal will be:
/// (x_bar:T_bar)(I t_bar)->(P x_bar) where P: P:(x_bar:T_bar)[sort].
fn linv_compute_first_inversion_scheme(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @pretyping.InductiveType,
  sort : @kernel.Sort,
  dep_option : Bool,
) -> (@kernel.Env, @kernel.Constr) raise {
  let (indf, realargs) = @pretyping.dest_ind_type(ind)
  let allvars = @engine.vars_of_env(env)
  let p = @engine.next_ident_away("P", allvars)
  let (pty, goal) = if dep_option {
    let pty = @pretyping.make_arity(env, sigma, true, indf, sort)
    let r = @pretyping.relevance_of_inductive_type(env, ind)
    let goal = @kernel.Constr::Prod(
      @kernel.BinderAnnot::make(Anonymous, r),
      @pretyping.mk_applied_ind(ind),
      @engine.applist(Var(p), realargs.concat(@list.List([Rel(1)]))),
    )
    (pty, goal)
  } else {
    let i = @pretyping.mk_applied_ind(ind)
    let ivars = @engine.global_vars_set(env, sigma, i)
    let (revargs, ownsign) = env.fold_named_context(
      (
        _,
        _,
        d,
        acc : (@list.List[@kernel.Constr], @list.List[@kernel.NamedDecl]),
      ) => {
        let (revargs, hyps) = acc
        let id = d.id()
        if ivars.contains(id) {
          (revargs.prepend(Var(id)), hyps.prepend(d))
        } else {
          (revargs, hyps)
        }
      },
      init=(@list.List([]), @list.List([])),
    )
    let pty = @engine.it_mk_named_prod_or_letin(sigma, Sort(sort), ownsign)
    let goal = @engine.mk_arrow(
      i,
      Relevant,
      @engine.applist(Var(p), revargs.rev()),
    )
    (pty, goal)
  }
  let npty = @pretyping.nf_all(env, sigma, pty)
  let extenv = @engine.push_named(ProofVar, NLocalAssum(p, Relevant, npty), env)
  (extenv, goal)
}

///|
/// [fill_holes c] of [inversion_scheme] (with its side effects on
/// [ownSign] and [avoid]).
fn linv_fill_holes(
  sigma : @engine.EvarMap,
  own_sign : Ref[@list.List[@kernel.NamedDecl]],
  avoid : Ref[@sorted_set.SortedSet[String]],
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, c) {
    Evar(e, args) => {
      let h = @engine.next_ident_away("H", avoid.val)
      let (ty, inst) = @engine.generalize_evar_over_rels(sigma, (e, args))
      avoid.val = avoid.val.insert(h)
      own_sign.val = own_sign.val.prepend(NLocalAssum(h, Relevant, ty))
      @engine.applist(Var(h), inst)
    }
    // (not in upstream: deep applications by a loop)
    App(_) as tv =>
      @kernel.map_app_spine_view(tv, c => @engine.kind(sigma, c), _ => true, c => {
        linv_fill_holes(sigma, own_sign, avoid, c)
      })
    _ =>
      @engine.map_e(sigma, c => linv_fill_holes(sigma, own_sign, avoid, c), c)
  }
}

///|
/// [inversion_scheme ~name ~poly env sigma t sort dep_option inv_op]
///
/// Given a local signature, [sign], and an instance of an inductive
/// relation, [I], inversion_scheme will prove the associated inversion
/// scheme on sort [sort]. Depending on the value of [dep_option] it will
/// build a dependent lemma or a non-dependent one.
fn linv_inversion_scheme(
  name~ : String,
  poly~ : @engine.PolyFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  sort : @kernel.Sort,
  dep_option : Bool,
  inv_op : (String) -> @engine.Tactic[Unit] raise,
) -> (@kernel.Constr, @engine.EvarMap) raise {
  let (env, i) = linv_add_prods_sign(env, sigma, t)
  let ind = match @pretyping.find_rectype(env, sigma, i) {
    Some(ind) => ind
    None => @lib.user_err(linv_no_inductive_inconstr(env, sigma, i))
  }
  let (inv_env, inv_goal) = linv_compute_first_inversion_scheme(
    env, sigma, ind, sort, dep_option,
  )
  let goal_vars = @engine.global_vars_set(env, sigma, inv_goal)
  let env_vars = inv_env.named_context_val().ids()
  if !goal_vars.iter().all(id => env_vars.contains(id)) {
    abort("Assert_failure vernac/leminv.ml: inversion_scheme")
  }
  let pf = @proofs.Proof::start(
    name~,
    poly~,
    @engine.EvarMap::from_ustate(sigma.ustate()),
    @list.List([(inv_env, inv_goal)]),
  )
  let (pf, _, _) = @proofs.Proof::run_tactic(
    env,
    @tactics.tcl_then(@tactics.intro(), @tactics.on_last_hyp_id(inv_op)),
    pf,
  )
  let pfterm = match pf.partial_proof() {
    More(c, ..) => c
    Empty => abort("Failure: hd")
  }
  let own_sign : Ref[@list.List[@kernel.NamedDecl]] = Ref(
    inv_env.fold_named_context(
      (_, status, d, sign : @list.List[@kernel.NamedDecl]) => {
        if status is SecVar {
          sign
        } else {
          sign.prepend(d)
        }
      },
      init=@list.List([]),
    ),
  )
  let avoid : Ref[@sorted_set.SortedSet[String]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  let sigma = pf.data().sigma
  let sigma = sigma.minimize_universes(poly~)
  let c = linv_fill_holes(sigma, own_sign, avoid, pfterm)
  // warning: side-effect on ownSign
  let inv_proof = @engine.it_mk_named_lambda_or_letin(sigma, c, own_sign.val)
  (inv_proof, sigma)
}

///|
/// [add_inversion_lemma ~poly name env sigma t sort dep inv_op]
fn linv_add_inversion_lemma(
  poly~ : @engine.PolyFlags,
  name : @lib.CAst[String],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  sort : @kernel.Sort,
  dep : Bool,
  inv_op : (String) -> @engine.Tactic[Unit] raise,
) -> Unit raise {
  let (inv_proof, sigma) = linv_inversion_scheme(
    name=name.v,
    poly~,
    env,
    sigma,
    t,
    sort,
    dep,
    inv_op,
  )
  let cinfo : CInfo[@kernel.Constr?] = CInfo::make(
    loc?=name.loc,
    name=name.v,
    typ=None,
  )
  let info = DeclareInfo::make(poly~, kind=IsProof(Lemma))
  let _ : @kernel.GlobRef = declare_definition(
    cinfo~,
    info~,
    opaque_=false,
    body=inv_proof,
    sigma,
  )
}

///|
/// [add_inversion_lemma_exn ~poly na com comsort bool tac]
///
/// inv_op = Inv (derives de complete inv. lemma)
/// inv_op = InvNoThining (derives de semi inversion lemma)
pub fn add_inversion_lemma_exn(
  poly~ : @engine.PolyFlags,
  na : @lib.CAst[String],
  com : @interp.ConstrExpr,
  comsort : @engine.QualityOrSet,
  bool : Bool,
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (c, uctx) = @interp.interp_type(env, sigma, com)
  let sigma = @engine.EvarMap::from_ustate(uctx)
  let (sigma, sort) = sigma.fresh_sort_in_quality(
    rigid=@engine.univ_rigid,
    comsort,
  )
  linv_add_inversion_lemma(poly~, na, env, sigma, c, sort, bool, tac)
}

// =================================
// Applying a given inversion lemma
// =================================

///|
/// [lemInv id c]
fn linv_lem_inv(id : String, c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gls => {
    let env = gls.env()
    let sigma = gls.sigma()
    let clause = @proofs.mk_clenv_from(
      env,
      sigma,
      (c, @pretyping.get_type_of(env, sigma, c)),
    )
    let mv = {
      let mvs = @proofs.clenv_arguments(clause)
      match mvs.last() {
        None =>
          @lib.user_err(
            @lib.hov(
              0,
              @printing.pr_econstr_env(env, sigma, c) +
              @lib.spc() +
              @lib.str("does not refer to an inversion lemma."),
            ),
          )
        Some(mv) => mv
      }
    }
    (fn() -> @engine.Tactic[Unit] raise {
      let clause = @proofs.clenv_instantiate(
        mv,
        clause,
        (Var(id), @pretyping.type_of_variable(env, id)),
      )
      @proofs.res_pf(clause, flags=@pretyping.elim_flags(), with_evars=false)
    })() catch {
      e =>
        match @lib.Loc::strip(e) {
          Failure(_) | @lib.UserError(_) =>
            @lib.user_err(
              @lib.str("Cannot refine current goal with the lemma ") +
              @printing.pr_leconstr_env(env, sigma, c) +
              @lib.str("."),
            )
          _ => raise e
        }
    }
  })
}

///|
/// [lemInv_gen id c]
fn linv_lem_inv_gen(
  id : @proofs.QuantifiedHypothesis,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] raise {
  @tactics.try_intros_until(id => linv_lem_inv(id, c), id)
}

///|
/// [lemInvIn id c ids]
fn linv_lem_inv_in(
  id : String,
  c : @kernel.Constr,
  ids : @list.List[String],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = ids.map(id => @proofs.pf_get_hyp(id, gl))
    let intros_replace_ids = {
      let concl = gl.concl()
      let sigma = gl.sigma()
      let nb_of_new_hyp = @engine.nb_prod(sigma, concl) - ids.length()
      if nb_of_new_hyp < 1 {
        @tactics.intros_replacing(ids)
      } else {
        @tactics.tcl_then(
          @tactics.tcl_do(nb_of_new_hyp, @tactics.intro()),
          @tactics.intros_replacing(ids),
        )
      }
    }
    @tactics.tcl_then(
      @tactics.tcl_then(@tactics.bring_hyps(hyps), linv_lem_inv(id, c)),
      intros_replace_ids,
    )
  })
}

///|
/// [lemInvIn_gen id c l]
fn linv_lem_inv_in_gen(
  id : @proofs.QuantifiedHypothesis,
  c : @kernel.Constr,
  l : @list.List[String],
) -> @engine.Tactic[Unit] raise {
  @tactics.try_intros_until(id => linv_lem_inv_in(id, c, l), id)
}

///|
/// [Leminv.lemInv_clause id c ids]
pub fn lem_inv_clause(
  id : @proofs.QuantifiedHypothesis,
  c : @kernel.Constr,
  ids : @list.List[String],
) -> @engine.Tactic[Unit] raise {
  match ids {
    Empty => linv_lem_inv_gen(id, c)
    l => linv_lem_inv_in_gen(id, c, l)
  }
}
