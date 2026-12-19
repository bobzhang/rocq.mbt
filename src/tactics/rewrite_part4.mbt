// Port of tactics/rewrite.ml, fourth part (lines 1874-2380 of the OCaml
// file): the strategy of a single rewrite ([rewrite_with]), the entry
// points [cl_rewrite_clause] ("setoid_rewrite"), [cl_rewrite_clause_strat]
// ("rewrite_strat") and [general_s_rewrite] ("rewrite" on a setoid
// relation), the [setoid_]{reflexivity,symmetry,transitivity} tactics,
// [get_*_proof], morphism signatures and [Rewrite.Internal].
//
// Names:
// * Private functions carry the prefix [rew2_]; the private 3-argument
//   [cl_rewrite_clause_strat] (shadowed upstream by the 2-argument public
//   one) is [rew2_cl_rewrite_clause_strat_gen].
// * The private exceptions [UnsolvedConstraints] and [RelationNotDeclared]
//   are the suberrors [Rew2UnsolvedConstraints] and
//   [Rew2RelationNotDeclared]; their printers are registered in [fn init].
// * [Rewrite.Internal] is the namespace [RewriteInternal].
// * The [Hook.set]s of [Equality.general_setoid_rewrite_clause] and of
//   [Tactics.setoid_reflexivity] / [setoid_symmetry] / [setoid_symmetry_in]
//   / [setoid_transitivity] are direct calls from equality.mbt and
//   tactics_part5.mbt to the functions of this file; the tactic values
//   [setoid_reflexivity], [setoid_symmetry] are functions of no argument.
//
// Deviations:
// * [Exninfo] is dropped (the [~info] of [tclZERO] / [tclFAIL]).
// * Handlers matching [PretypeError], [Not_found] or [NoEquationFound],
//   which may arrive located, look through [@lib.LocatedError]
//   ([@lib.Loc::strip]).
// * [List.hd] on an empty list ([Failure "hd"], caught as a noncritical
//   error by [setoid_proof]) is a MoonBit [Failure].
// * An error raised while printing [UnsolvedConstraints] or
//   [RelationNotDeclared] (OCaml: an exception escaping the printer) is
//   rendered as "<in exception printer>".
// * [Environ.named_type id env] on an unknown [id] ([Not_found] upstream,
//   turned into a tactic failure by [Goal.enter]) raises
//   [@library.NotFound].
// * The add_morphism / add_setoid commands are not in tactics/rewrite.ml in
//   this version of Rocq (they are in plugins/ltac/comRewrite.ml).

///|
/// [rewrite_with l2r flags c occs]: the strategy for a single rewrite,
/// dealing with occurrences.
fn rew2_rewrite_with(
  l2r : Bool,
  flags : @pretyping.UnificationFlags,
  c : @proofs.DelayedOpen[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
  occs : @pretyping.Occurrences,
) -> Strategy {
  {
    strategy: input => {
      let unify = (
        env : @kernel.Env,
        ext : @engine.ExtNamedContext,
        evars : Evars,
        t : @kernel.Constr,
      ) => {
        let (sigma, cstrs) = evars
        let (sigma, cbl) = c(env, sigma)
        let (sigma, rew) = rew_decompose_applied_relation(env, ext, sigma, cbl)
        rew_unify_eqn(rew, l2r, flags, env, (sigma, cstrs), None, t)
      }
      let app = rew_apply_rule(unify)
      let strat = Strategies::fix(aux => {
        Strategies::choice(
          Strategies::progress(app),
          rew2_subterm(true, rew_default_flags, aux),
        )
      })
      let (occs, res) = (strat.strategy)({
        state: @pretyping.initialize_occurrence_counter(occs),
        env: input.env,
        ext_ctx: input.ext_ctx,
        unfresh: input.unfresh,
        term1: input.term1,
        ty1: input.ty1,
        cstr: input.cstr,
        evars: input.evars,
      })
      @pretyping.check_used_occurrences(occs)
      ((), res)
    },
  }
}

///|
/// [apply_strategy s env ext_ctx unfresh concl (prop, cstr) evars]
pub fn apply_strategy(
  s : Strategy,
  env : @kernel.Env,
  ext_ctx : @engine.ExtNamedContext,
  unfresh : @sorted_set.SortedSet[String],
  concl : @kernel.Constr,
  cstr : (Bool, @kernel.Constr),
  evars : Evars,
) -> RewResult raise {
  let (prop, cstr) = cstr
  let (evars, ty) = rew_get_type_of_refresh(env, evars, concl)
  let (_, res) = (s.strategy)({
    state: (),
    env,
    ext_ctx,
    unfresh,
    term1: concl,
    ty1: ty,
    cstr: (prop, Some(cstr)),
    evars,
  })
  res
}

///|
/// [solve_constraints env (evars, cstrs)]: resolves the constraint evars
/// [cstrs] by typeclass resolution.
fn rew2_solve_constraints(
  env : @kernel.Env,
  evars_cstrs : Evars,
) -> @engine.EvarMap raise {
  let (evars, cstrs) = evars_cstrs
  let oldtcs = evars.get_typeclass_evars()
  let evars2 = evars.set_typeclass_evars(cstrs)
  let evars2 = @pretyping.resolve_typeclasses(
    filter=@pretyping.all_evars,
    fail=true,
    env,
    evars2,
  )
  evars2.set_typeclass_evars(oldtcs)
}

///|
/// [exception UnsolvedConstraints of Environ.env * evar_map * Evar.t]
priv suberror Rew2UnsolvedConstraints {
  Rew2UnsolvedConstraints(@kernel.Env, @engine.EvarMap, Int32)
}

///|
/// [exception RelationNotDeclared of Environ.env * Evd.evar_map * string *
/// EConstr.types]
priv suberror Rew2RelationNotDeclared {
  Rew2RelationNotDeclared(@kernel.Env, @engine.EvarMap, String, @kernel.Constr)
}

///|
fn init_rewrite_part4() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      Rew2UnsolvedConstraints(env, evars, ev) =>
        Some(
          (fn() -> @lib.Pp raise {
            @lib.str("Unsolved constraint remaining: ") +
            @lib.spc() +
            @engine.pr_evar_info(env, evars, evars.find_undefined(ev)) +
            @lib.str(".")
          })() catch {
            _ => @lib.str("<in exception printer>")
          },
        )
      _ => None
    }
  })
  @lib.CErrors::register_handler(e => {
    match e {
      Rew2RelationNotDeclared(env, sigma, ty, concl) =>
        Some(
          (fn() -> @lib.Pp raise {
            let (rel, _, _, _, _, _) = rew_decompose_app_rel_error(
              env, sigma, concl,
            )
            @lib.str(" The relation ") +
            @printing.pr_econstr_env(env, sigma, rel) +
            @lib.str(" is not a declared ") +
            @lib.str(ty) +
            @lib.str(
              " relation. Maybe you need to require the Corelib.Classes.RelationClasses library",
            )
          })() catch {
            _ => @lib.str("<in exception printer>")
          },
        )
      _ => None
    }
  })
}

///|
/// [cl_rewrite_clause_aux abs strat env sigma concl is_hyp]: [None] if the
/// strategy fails, [Some None] if it is the identity, otherwise
/// [Some (Some (evars, proof, new_concl))].
fn rew2_cl_rewrite_clause_aux(
  abs : RewProof?,
  strat : Strategy,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
  is_hyp : String?,
) -> (@engine.EvarMap, @kernel.Constr?, @kernel.Constr)?? raise {
  let sort = @pretyping.get_sort_of(env, sigma, concl)
  let evars : Evars = (sigma, @sorted_set.SortedSet::empty())
  let (evars, cstr) = {
    let (prop, (evars, arrow)) = if @engine.ESorts::is_prop(sigma, sort) {
      (true, rew_app_poly_sort(true, env, evars, rew_impl, []))
    } else {
      (false, rew_app_poly_sort(false, env, evars, TypeGlobal::arrow, []))
    }
    match is_hyp {
      None => {
        let (evars, t) = rew_poly_inverse(
          prop,
          env,
          evars,
          @engine.mk_sort(sort),
          arrow,
        )
        (evars, (prop, t))
      }
      Some(_) => (evars, (prop, arrow))
    }
  }
  let ext = @engine.ext_named_context_of_env(env, rew_goalevars(evars))
  let eq = apply_strategy(
    strat,
    env,
    ext,
    @sorted_set.SortedSet::empty(),
    concl,
    cstr,
    evars,
  )
  match eq {
    Fail => None
    Identity => Some(None)
    Success(res) => {
      let is_prop = @engine.ESorts::is_prop(res.rew_evars.0, sort)
      let evars = match res.rew_prf {
        RewCast(_) => evars
        RewPrf(_) => res.rew_evars
      }
      let (evars, abs) = match abs {
        None => (evars, None)
        Some(p) => {
          let (evars, p) = rew_eval_proof(env, ext, evars, is_prop, p)
          let ty = @pretyping.get_type_of(env, rew_goalevars(evars), p)
          (evars, Some((p, ty)))
        }
      }
      let (evars, prf) = match res.rew_prf {
        RewCast(_) => (evars, None)
        RewPrf(_, p) => {
          let penv = match abs {
            None => env
            Some((_, ty)) =>
              @engine.push_rel(
                LocalAssum(
                  {
                    name: Name("lemma"),
                    relevance: @engine.ERelevance::relevant(),
                  },
                  ty,
                ),
                env,
              )
          }
          let (evars, p) = rew_eval_proof(penv, ext, evars, is_prop, p)
          (evars, Some(p))
        }
      }
      let (_, cstrs) = evars
      let evars = rew2_solve_constraints(env, evars)
      for ev in cstrs {
        if !evars.is_defined(ev) {
          raise Rew2UnsolvedConstraints(env, evars, ev)
        }
      }
      let newt = res.rew_to
      let (evars, res) = match prf {
        None => (evars, None)
        Some(p) => {
          // if abs is [Some t] with t : T, [p] lives in an extended rel
          // context Γ, x : T
          let (evars, term) = match abs {
            None => (evars, p)
            Some((t, ty)) =>
              @pretyping.checked_appvect(
                env,
                evars,
                @engine.mk_lambda(
                  {
                    name: Name("lemma"),
                    relevance: @engine.ERelevance::relevant(),
                  },
                  ty,
                  p,
                ),
                [t],
              )
          }
          let (evars, proof) = match is_hyp {
            None => (evars, term)
            Some(id) => {
              let (evars, proof) = @pretyping.checked_appvect(
                env,
                evars,
                term,
                [@engine.mk_var(id)],
              )
              let j = @kernel.make_judge(
                proof,
                @pretyping.get_type_of(env, evars, proof),
              )
              let evars = @pretyping.check_actual_type(env, evars, j, newt)
              (evars, proof)
            }
          }
          (evars, Some(proof))
        }
      }
      Some(Some((evars, res, newt)))
    }
  }
}

///|
/// [assert_replacing id newt tac]
fn rew2_assert_replacing(
  id : String,
  newt : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  let prf = assert_after_replacing(id, newt)
  @engine.tcl_then(prf, @engine.tcl_focus(2, 2, tac))
}

///|
/// [newfail n s]
fn rew2_newfail(n : Int32, s : @lib.Pp) -> @engine.Tactic[Unit] {
  @engine.tcl_zero(FailError(n, () => s))
}

///|
/// [cl_rewrite_clause_newtac ?origsigma ~progress abs strat clause]
fn rew2_cl_rewrite_clause_newtac(
  origsigma? : @engine.EvarMap,
  progress~ : Bool,
  abs : RewProof?,
  strat : Strategy,
  clause : String?,
) -> @engine.Tactic[Unit] {
  // For compatibility
  let beta = reduct_in_concl(
    cast=false,
    check=false,
    ((env, sigma, c) => @pretyping.nf_betaiota(env, sigma, c), DEFAULTcast),
  )
  let beta_hyp = (id : String) => {
    reduct_in_hyp(
      check=false,
      reorder=false,
      (env, sigma, c) => @pretyping.nf_betaiota(env, sigma, c),
      (id, InHyp),
    )
  }
  let treat = (
    sigma : @engine.EvarMap,
    res : (@engine.EvarMap, @kernel.Constr?, @kernel.Constr)??,
    state : @engine.Store,
  ) => {
    match res {
      None => rew2_newfail(0, @lib.str("Nothing to rewrite"))
      Some(None) =>
        if progress {
          rew2_newfail(0, @lib.str("Failed to progress"))
        } else {
          @engine.tcl_unit(())
        }
      Some(Some(res)) => {
        let (undef, prf, newt) = res
        let gls = undef.fold_undefined(
          (ev, _, accu : @list.List[Int32]) => {
            if sigma.mem(ev) {
              accu
            } else {
              accu.prepend(ev)
            }
          },
          @list.List([]),
        )
        let gls = gls.rev()
        let gls = gls.map(gl => @engine.goal_with_state(gl, state))
        match (clause, prf) {
          (Some(id), Some(p)) => {
            let tac = tcl_thenlist(
              @list.List([
                @proofs.refine(typecheck=false, h => (h, p)),
                @engine.PvUnsafe::tcl_newgoals(gls),
              ]),
            )
            @engine.tcl_then(
              @engine.PvUnsafe::tcl_evars(undef),
              tcl_thenfirst(rew2_assert_replacing(id, newt, tac), beta_hyp(id)),
            )
          }
          (Some(id), None) =>
            @engine.tcl_then(
              @engine.tcl_then(
                @engine.PvUnsafe::tcl_evars(undef),
                convert_hyp(
                  check=false,
                  reorder=false,
                  NLocalAssum(id, @engine.ERelevance::relevant(), newt),
                ),
              ),
              beta_hyp(id),
            )
          (None, Some(p)) =>
            @engine.tcl_then(
              @engine.PvUnsafe::tcl_evars(undef),
              @engine.Goal::enter(gl => {
                let env = gl.env()
                let concl = gl.concl()
                let make = (sigma : @engine.EvarMap) => {
                  let (sigma, ev) = @engine.new_evar(env, sigma, newt)
                  let (sigma, c) = @pretyping.checked_appvect(env, sigma, p, [
                    ev,
                  ])
                  let j = @kernel.make_judge(
                    c,
                    @pretyping.get_type_of(env, sigma, c),
                  )
                  let sigma = @pretyping.check_actual_type(env, sigma, j, concl)
                  (sigma, c)
                }
                @engine.tcl_then(
                  @proofs.refine(typecheck=false, make),
                  @engine.PvUnsafe::tcl_newgoals(gls),
                )
              }),
            )
          (None, None) =>
            @engine.tcl_then(
              @engine.PvUnsafe::tcl_evars(undef),
              convert_concl(cast=false, check=false, newt, DEFAULTcast),
            )
        }
      }
    }
  }
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    let env = gl.env()
    let state = gl.state()
    let sigma = gl.sigma()
    let ty = match clause {
      None => concl
      Some(id) =>
        match env.named_type(id) {
          Some(t) => @engine.of_constr(t)
          None => raise @library.NotFound
        }
    }
    let env = match clause {
      None => env
      Some(id) => {
        // Only consider variables not depending on [id]
        let ctx = env.named_context_val().named_context_with_status()
        let occur = (ids : @sorted_set.SortedSet[String], c : @kernel.Constr) => {
          fn occur(c : @kernel.Constr) -> Bool {
            match @engine.kind(sigma, c) {
              Evar(_, _) => false
              _ =>
                try @engine.dest_ref(sigma, c) catch {
                  _ => {
                    let found = Ref(false)
                    @engine.iter_e(
                      sigma,
                      c => if !found.val && occur(c) { found.val = true },
                      c,
                    )
                    found.val
                  }
                } noraise {
                  (gr, _) =>
                    !ids.intersection(env.vars_of_global(gr)).is_empty()
                }
            }
          }

          occur(c)
        }
        let (nctx, _) = ctx
          .to_array()
          .rev_fold(
            init=(@list.List([]), @sorted_set.SortedSet::singleton(id)),
            (acc, d) => {
              let (nctx, ids) = acc
              let (_, decl) = d
              let ex = match decl {
                NLocalAssum(_, _, ty) => occur(ids, ty)
                NLocalDef(_, _, v, ty) => occur(ids, v) || occur(ids, ty)
              }
              if ex {
                (nctx, ids.insert(decl.id()))
              } else {
                (nctx.prepend(d), ids)
              }
            },
          )
        env.reset_with_named_context(@kernel.val_of_named_context(nctx))
      }
    }
    try {
      let res = rew2_cl_rewrite_clause_aux(abs, strat, env, sigma, ty, clause)
      let sigma = match origsigma {
        None => sigma
        Some(sigma) => sigma
      }
      @engine.tcl_then(
        @engine.tcl_then(treat(sigma, res, state), beta),
        // For compatibility
        @engine.shelve_unifiable(),
      )
    } catch {
      e =>
        match @lib.Loc::strip(e) {
          @pretyping.PretypeError(env, evd, UnsatisfiableConstraints(_, _) as k) =>
            if rew_do_rewrite_output_constraints() {
              let gls = evd.fold_undefined(
                (ev, _, accu : @list.List[Int32]) => accu.prepend(ev),
                @list.List([]),
              )
              let gls = gls.rev()
              let gls = gls.map(gl => @engine.goal_with_state(gl, state))
              @engine.tcl_then(
                @engine.PvUnsafe::tcl_evars(evd),
                @engine.PvUnsafe::tcl_newgoals(gls),
              )
            } else {
              raise RewriteFailure(env, evd, k)
            }
          _ => raise e
        }
    }
  })
}

///|
/// [tactic_init_rewrite ()]
fn rew2_tactic_init_rewrite() -> @engine.Tactic[Unit] {
  try {
    rew_init_rewrite()
    @engine.tcl_unit(())
  } catch {
    e =>
      if @lib.CErrors::noncritical(e) {
        tcl_fail(@lib.str("Setoid library not loaded"))
      } else {
        abort(@lib.string_of_ppcmds(@lib.CErrors::print(e)))
      }
  }
}

///|
/// [cl_rewrite_clause_strat progress strat clause] (the 3-argument version,
/// shadowed upstream by the public one).
fn rew2_cl_rewrite_clause_strat_gen(
  progress : Bool,
  strat : Strategy,
  clause : String?,
) -> @engine.Tactic[Unit] {
  let tac = @engine.tcl_or(
    rew2_cl_rewrite_clause_newtac(progress~, None, strat, clause),
    e => {
      match e {
        FailError(n, pp) =>
          tcl_failn(n, @lib.str("setoid rewrite failed: ") + pp())
        e => @engine.tcl_zero(e)
      }
    },
  )
  @engine.tcl_then(
    rew2_tactic_init_rewrite(),
    if progress {
      @engine.tcl_progress(tac)
    } else {
      tac
    },
  )
}

///|
/// [cl_rewrite_clause c l2r occs clause]: entry point for user-level
/// "setoid_rewrite".
pub fn cl_rewrite_clause(
  l : @proofs.DelayedOpen[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
  left2right : Bool,
  occs : @pretyping.Occurrences,
  clause : String?,
) -> @engine.Tactic[Unit] raise {
  let strat = rew2_rewrite_with(
    left2right,
    rew_general_rewrite_unif_flags(),
    l,
    occs,
  )
  rew2_cl_rewrite_clause_strat_gen(true, strat, clause)
}

///|
/// [cl_rewrite_clause_strat strat clause]: entry point for user-level
/// "rewrite_strat".
pub fn cl_rewrite_clause_strat(
  strat : Strategy,
  clause : String?,
) -> @engine.Tactic[Unit] {
  rew2_cl_rewrite_clause_strat_gen(false, strat, clause)
}

///|
/// [proper_projection env sigma r ty]
fn rew2_proper_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.Constr,
  ty : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let rel_vect = (n : Int32, m : Int32) => {
    Array::makei(m, i => @engine.mk_rel(n + m - i))
  }
  let (ctx, inst) = @engine.decompose_prod_decls_e(sigma, ty)
  let (_mor, args) = @engine.dest_app(sigma, inst) catch {
    _ => abort("Rewrite.proper_projection: destApp")
  }
  let instarg = @kernel.mk_app(r, rel_vect(0, ctx.length()))
  let (sigma, proj) = sigma.fresh_global(env, PropGlobal::proper_proj())
  let app = @kernel.mk_app(proj, args + [instarg])
  (sigma, @engine.it_mk_lambda_or_letin_e(app, ctx))
}

///|
/// [build_morphism_signature env sigma m]
fn rew2_build_morphism_signature(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @interp.ConstrExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (m, ctx) = @interp.interp_constr(env, sigma, m)
  let sigma = @engine.EvarMap::from_ustate(ctx)
  let t = @pretyping.get_type_of(env, sigma, m)
  let cstrs : @list.List[(@kernel.Constr, @kernel.Constr?)?] = {
    fn aux(
      t : @kernel.Constr,
    ) -> @list.List[(@kernel.Constr, @kernel.Constr?)?] {
      match @engine.kind(sigma, t) {
        Prod(_, _, b) => aux(b).prepend(None)
        _ => @list.List([])
      }
    }

    aux(t)
  }
  let ext = @engine.ext_named_context_of_env(env, sigma)
  let (evars, _t2, sig_, cstrs) = PropGlobal::build_signature(
    (sigma, @sorted_set.SortedSet::empty()),
    env,
    ext,
    t,
    cstrs,
    None,
  )
  let evd = Ref(evars)
  cstrs.each(tyrel => {
    let (ty, rel) = tyrel
    match rel {
      None => ()
      Some(rel) => {
        let default = rew_e_app_poly(env, evd, rew_default_relation, [ty, rel])
        let (evd2, _t) = rew_new_cstr_evar(evd.val, ext, default)
        evd.val = evd2
      }
    }
  })
  let morph = rew_e_app_poly(env, evd, PropGlobal::proper_type, [t, sig_, m])
  let evd = rew2_solve_constraints(env, evd.val)
  (evd, morph)
}

///|
/// [default_morphism env sigma sign m]
fn rew2_default_morphism(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : (
    @list.List[(@kernel.Constr, @kernel.Constr?)?],
    (@kernel.Constr, @kernel.Constr?)?,
  ),
  m : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  let t = @pretyping.get_type_of(env, sigma, m)
  let ext = @engine.ext_named_context_of_env(env, sigma)
  let (sigma, _, sign, _cstrs) = PropGlobal::build_signature(
    (sigma, @sorted_set.SortedSet::empty()),
    env,
    ext,
    t,
    sign.0,
    sign.1,
  )
  let (sigma, morph) = rew_app_poly_check(env, sigma, PropGlobal::proper_type, [
    t, sign, m,
  ])
  let (sigma, mor) = resolve_one_typeclass(env, rew_goalevars(sigma), morph)
  let (sigma, proj) = rew2_proper_projection(env, sigma, mor, morph)
  (sigma, mor, proj)
}

// Bind to "rewrite" too

///|
/// [unification_rewrite l2r c1 c2 sigma prf car rel where but env]: find a
/// subterm which matches the pattern to rewrite for "rewrite".
fn rew2_unification_rewrite(
  l2r : Bool,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
  sigma : @engine.EvarMap,
  prf : RewProof,
  car : @kernel.Constr,
  rel : @kernel.Constr,
  where_ : String?,
  but : @kernel.Constr,
  env : @kernel.Env,
) -> (
  RewProof,
  @engine.EvarMap,
  (@kernel.Constr, @kernel.Constr, @kernel.Constr, @kernel.Constr),
  Bool,
) raise {
  let ((_, sigma), c2_) = @pretyping.w_unify_to_subterm(
    env,
    sigma,
    where_?,
    flags=rew_rewrite_unif_flags,
    (if l2r { c1 } else { c2 }, but),
  ) catch {
    // ~flags:(false,true) to allow to mark occurrences that must not be
    // rewritten simply by replacing them with let-defined definitions in
    // the context
    ex =>
      if @pretyping.precatchable_exception(ex) {
        // ~flags:(true,true) to make Ring work (since it really exploits
        // conversion)
        @pretyping.w_unify_to_subterm(
          env,
          sigma,
          where_?,
          flags=rew_rewrite_conv_unif_flags,
          (if l2r { c1 } else { c2 }, but),
        )
      } else {
        raise ex
      }
  }
  let nf = (c : @kernel.Constr) => @pretyping.nf_evar(sigma, c)
  let c1 = if l2r { nf(c2_) } else { nf(c1) }
  let c2 = if l2r { nf(c2) } else { nf(c2_) }
  let car = nf(car)
  let rel = nf(rel)
  let sort = rew_sort_of_rel(env, sigma, but)
  (prf, sigma, (car, rel, c1, c2), sort.is_prop())
}

///|
/// [get_hyp gl (c, l) clause l2r]
fn rew2_get_hyp(
  gl : @engine.Goal,
  cl : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
  clause : String?,
  l2r : Bool,
) -> (
  RewProof,
  @engine.EvarMap,
  (@kernel.Constr, @kernel.Constr, @kernel.Constr, @kernel.Constr),
  Bool,
) raise {
  let env = gl.env()
  let sigma = gl.sigma()
  let concl = gl.concl()
  let ext = @engine.ext_named_context_of_env(env, sigma)
  let (sigma, hi) = rew_decompose_applied_relation(env, ext, sigma, cl)
  let but = match clause {
    Some(id) => @proofs.pf_get_hyp_typ(id, gl)
    None => @pretyping.nf_evar(sigma, concl)
  }
  rew2_unification_rewrite(
    l2r,
    hi.c1,
    hi.c2,
    sigma,
    hi.prf,
    hi.car,
    hi.rel,
    clause,
    but,
    env,
  )
}

///|
/// [general_rewrite_flags]
let rew2_general_rewrite_flags : RewriteFlags = {
  under_lambdas: false,
  on_morphisms: true,
}

///|
/// [general_s_rewrite cl l2r occs (c, l) ~new_goals]: setoid rewriting when
/// called with "rewrite" (the [Equality.general_setoid_rewrite_clause]
/// hook upstream).
pub fn general_s_rewrite(
  cl : String?,
  l2r : Bool,
  occs : @pretyping.Occurrences,
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
  new_goals~ : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  ignore(new_goals)
  @engine.Goal::enter(gl => {
    let (abs, evd, res, sort) = rew2_get_hyp(gl, cb, cl, l2r)
    let unify = (
      env : @kernel.Env,
      _ext : @engine.ExtNamedContext,
      evars : Evars,
      t : @kernel.Constr,
    ) => rew_unify_abs(res, l2r, sort, env, evars, t)
    let app = rew_apply_rule(unify)
    let recstrat = (aux : PureStrategy[@pretyping.OccurrencesCount]) => {
      Strategies::choice(
        app,
        rew2_subterm(true, rew2_general_rewrite_flags, aux),
      )
    }
    let substrat = Strategies::fix(recstrat)
    let strat : Strategy = {
      strategy: input => {
        let (occs, res) = (substrat.strategy)({
          state: @pretyping.initialize_occurrence_counter(occs),
          env: input.env,
          ext_ctx: input.ext_ctx,
          unfresh: input.unfresh,
          term1: input.term1,
          ty1: input.ty1,
          cstr: input.cstr,
          evars: input.evars,
        })
        @pretyping.check_used_occurrences(occs)
        ((), res)
      },
    }
    let origsigma = gl.sigma()
    @engine.tcl_then(
      rew2_tactic_init_rewrite(),
      @engine.tcl_or(
        tcl_progress(
          tcl_then(
            @engine.PvUnsafe::tcl_evars(evd),
            rew2_cl_rewrite_clause_newtac(
              progress=true,
              Some(abs),
              origsigma~,
              strat,
              cl,
            ),
          ),
        ),
        e => @engine.tcl_zero(e),
      ),
    )
  })
}

// [setoid_]{reflexivity,symmetry,transitivity} tactics

///|
/// [not_declared ~info env sigma ty concl]
fn rew2_not_declared(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : String,
  concl : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.tcl_zero(Rew2RelationNotDeclared(env, sigma, ty, concl))
}

///|
/// [setoid_proof ty fn fallback]
fn rew2_setoid_proof(
  ty : String,
  fn_ : (@kernel.Env, @engine.EvarMap, @kernel.Constr, @kernel.Constr) -> @engine.Tactic[
    Unit,
  ] raise,
  fallback : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    @engine.tcl_orelse(
      try {
        let (rel, _, _, _, _, _) = rew_decompose_app_rel_error(
          env, sigma, concl,
        )
        let (sigma, t) = @pretyping.type_of(env, sigma, rel)
        let car = match @pretyping.whd_decompose_prod(env, sigma, t).0 {
          More((_, c), ..) => c
          Empty => fail("hd")
        }
        rew_init_relation_classes() catch {
          e =>
            if @lib.CErrors::noncritical(e) {
              raise @library.NotFound
            } else {
              raise e
            }
        }
        fn_(env, sigma, car, rel)
      } catch {
        e =>
          if @lib.CErrors::noncritical(e) {
            // XXX what is the right test here as to whether e can be
            // converted ?
            @engine.tcl_zero(e)
          } else {
            raise e
          }
      },
      e => {
        @engine.tcl_orelse(fallback, e2 => {
          match @lib.Loc::strip(e2) {
            NoEquationFound =>
              match @lib.Loc::strip(e) {
                @library.NotFound => rew2_not_declared(env, sigma, ty, concl)
                _ => @engine.tcl_zero(e)
              }
            _ => @engine.tcl_zero(e2)
          }
        })
      },
    )
  })
}

///|
/// [tac_open ((evm, _), c) tac]
fn rew2_tac_open(
  ec : (Evars, @kernel.Constr),
  tac : (@kernel.Constr) -> @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  let ((evm, _), c) = ec
  tcl_then(@engine.PvUnsafe::tcl_evars(evm), tac(c))
}

///|
/// [poly_proof getp gett env evm car rel]
fn rew2_poly_proof(
  getp : (@kernel.Env, Evars, @kernel.Constr, @kernel.Constr) -> (
    Evars,
    @kernel.Constr,
  ) raise,
  gett : (@kernel.Env, Evars, @kernel.Constr, @kernel.Constr) -> (
    Evars,
    @kernel.Constr,
  ) raise,
  env : @kernel.Env,
  evm : @engine.EvarMap,
  car : @kernel.Constr,
  rel : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  if rew_sort_of_rel(env, evm, rel).is_prop() {
    getp(env, (evm, @sorted_set.SortedSet::empty()), car, rel)
  } else {
    gett(env, (evm, @sorted_set.SortedSet::empty()), car, rel)
  }
}

///|
/// [setoid_reflexivity]: [reflexivity] on a declared [Reflexive] relation
/// (the [Tactics.setoid_reflexivity] hook upstream).
pub fn setoid_reflexivity() -> @engine.Tactic[Unit] {
  rew2_setoid_proof(
    "reflexive",
    (env, evm, car, rel) => {
      rew2_tac_open(
        rew2_poly_proof(
          (env, evars, car, rel) => {
            PropGlobal::get_reflexive_proof(env, evars, car, rel)
          },
          (env, evars, car, rel) => {
            TypeGlobal::get_reflexive_proof(env, evars, car, rel)
          },
          env,
          evm,
          car,
          rel,
        ),
        c => tcl_complete(apply(c)),
      )
    },
    reflexivity_red(true),
  )
}

///|
/// [setoid_symmetry]: [symmetry] on a declared [Symmetric] relation.
pub fn setoid_symmetry() -> @engine.Tactic[Unit] {
  rew2_setoid_proof(
    "symmetric",
    (env, evm, car, rel) => {
      rew2_tac_open(
        rew2_poly_proof(
          (env, evars, car, rel) => {
            PropGlobal::get_symmetric_proof(env, evars, car, rel)
          },
          (env, evars, car, rel) => {
            TypeGlobal::get_symmetric_proof(env, evars, car, rel)
          },
          env,
          evm,
          car,
          rel,
        ),
        c => apply(c),
      )
    },
    symmetry_red(true),
  )
}

///|
/// [setoid_transitivity c]: [transitivity c] (or [etransitivity]) on a
/// declared [Transitive] relation.
pub fn setoid_transitivity(c : @kernel.Constr?) -> @engine.Tactic[Unit] {
  rew2_setoid_proof(
    "transitive",
    (env, evm, car, rel) => {
      rew2_tac_open(
        rew2_poly_proof(
          (env, evars, car, rel) => {
            PropGlobal::get_transitive_proof(env, evars, car, rel)
          },
          (env, evars, car, rel) => {
            TypeGlobal::get_transitive_proof(env, evars, car, rel)
          },
          env,
          evm,
          car,
          rel,
        ),
        proof => {
          match c {
            None => eapply(proof)
            Some(c) =>
              apply_with_bindings((proof, ImplicitBindings(@list.List([c]))))
          }
        },
      )
    },
    transitivity_red(true, c),
  )
}

///|
/// [setoid_symmetry_in id]: [symmetry in id] on a declared [Symmetric]
/// relation.
pub fn setoid_symmetry_in(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let ctype = @pretyping.get_type_of(env, sigma, @engine.mk_var(id))
    let (binders, concl) = @engine.decompose_prod_decls_e(sigma, ctype)
    let (equiv, args) = @engine.decompose_app_list(sigma, concl)
    fn split_last_two(
      l : @list.List[@kernel.Constr],
    ) -> (@list.List[@kernel.Constr], (@kernel.Constr, @kernel.Constr)) raise {
      match l {
        More(c1, tail=More(c2, tail=Empty)) => (@list.List([]), (c1, c2))
        More(x, tail=More(_, tail=More(_, ..)) as yz) => {
          let (l, res) = split_last_two(yz)
          (l.prepend(x), res)
        }
        _ =>
          @lib.CErrors::user_err(
            @lib.str("Cannot find an equivalence relation to rewrite."),
          )
      }
    }

    let (others, (c1, c2)) = split_last_two(args)
    let he = @kernel.mk_app(equiv, others.to_array())
    let new_hyp2 = @kernel.mk_app(he, [c2, c1])
    let new_hyp = @engine.it_mk_prod_or_letin_e(new_hyp2, binders)
    tcl_thenlast(
      assert_after_replacing(id, new_hyp),
      tcl_thenlist(
        @list.List([
          intros(),
          setoid_symmetry(),
          apply(@engine.mk_var(id)),
          assumption(),
        ]),
      ),
    )
  })
}

///|
/// [get_lemma_proof f env evm x y]
fn rew2_get_lemma_proof(
  f : (@kernel.Env, Evars, @kernel.Constr, @kernel.Constr) -> (
    Evars,
    @kernel.Constr,
  ) raise,
  env : @kernel.Env,
  evm : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let ((evm, _), c) = f(env, (evm, @sorted_set.SortedSet::empty()), x, y)
  (evm, c)
}

///|
/// [get_reflexive_proof env evm car rel]: a proof of [Reflexive car rel]'s
/// [reflexivity] (raises [@library.NotFound] if there is none).
pub fn get_reflexive_proof(
  env : @kernel.Env,
  evm : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  rew2_get_lemma_proof(
    (env, evars, x, y) => PropGlobal::get_reflexive_proof(env, evars, x, y),
    env,
    evm,
    x,
    y,
  )
}

///|
/// [get_symmetric_proof env evm car rel]
pub fn get_symmetric_proof(
  env : @kernel.Env,
  evm : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  rew2_get_lemma_proof(
    (env, evars, x, y) => PropGlobal::get_symmetric_proof(env, evars, x, y),
    env,
    evm,
    x,
    y,
  )
}

///|
/// [get_transitive_proof env evm car rel]
pub fn get_transitive_proof(
  env : @kernel.Env,
  evm : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  rew2_get_lemma_proof(
    (env, evars, x, y) => PropGlobal::get_transitive_proof(env, evars, x, y),
    env,
    evm,
    x,
    y,
  )
}

///|
/// [Rewrite.Internal]
pub(all) struct RewriteInternal {}

///|
/// [Internal.build_signature env sigma m cstr finalcstr]
pub fn RewriteInternal::build_signature(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Constr,
  cstr : @list.List[(@kernel.Constr, @kernel.Constr?)?],
  finalcstr : (@kernel.Constr, @kernel.Constr?)?,
) -> (
  @engine.EvarMap,
  @kernel.Constr,
  @list.List[(@kernel.Constr, @kernel.Constr?)],
) raise {
  let evars : Evars = (sigma, @sorted_set.SortedSet::empty())
  let ext = @engine.ext_named_context_of_env(env, sigma)
  let ((sigma, _), _, sig_, cstr) = PropGlobal::build_signature(
    evars, env, ext, m, cstr, finalcstr,
  )
  (sigma, sig_, cstr)
}

///|
/// [Internal.build_morphism_signature env sigma m]
pub fn RewriteInternal::build_morphism_signature(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @interp.ConstrExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  rew2_build_morphism_signature(env, sigma, m)
}

///|
/// [Internal.default_morphism env sigma sign m]
pub fn RewriteInternal::default_morphism(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : (
    @list.List[(@kernel.Constr, @kernel.Constr?)?],
    (@kernel.Constr, @kernel.Constr?)?,
  ),
  m : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  rew2_default_morphism(env, sigma, sign, m)
}
