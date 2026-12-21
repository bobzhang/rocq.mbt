// Port of pretyping/unification.ml (part 3): merging of instances
// ([w_merge]), typed unification ([w_unify] & co.), abstraction over
// subterms ([make_abstraction]) and subterm unification
// ([w_unify_to_subterm] & co.). See the header of unification.mbt for the
// deviations (all are listed there).

///|
let unif_left : Bool = true

///|
let unif_right : Bool = false

///|
fn unif_unify_with_eta(
  metas : Meta,
  keptside : Bool,
  flags : CoreUnifyFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> (Bool, Subst0) raise {
  // Question: try whd_all on ci if not two lambdas?
  match (@engine.kind(sigma, c1), @engine.kind(sigma, c2)) {
    (Lambda(na, t1, c1p), Lambda(_, t2, c2p)) => {
      let env1 = @engine.push_rel_assum((na, t1), env)
      let substn = unif_unify_0(metas, env, sigma, CONV, flags, t1, t2)
      let {
        subst_sigma: sigma,
        subst_metas: metas,
        subst_evars: evars,
        subst_metam: metas0,
      } = substn
      let (side, s2) = unif_unify_with_eta(
        metas0, keptside, flags, env1, sigma, c1p, c2p,
      )
      (
        side,
        {
          subst_sigma: s2.subst_sigma,
          subst_metas: metas.concat(s2.subst_metas),
          subst_evars: evars.concat(s2.subst_evars),
          subst_metam: s2.subst_metam,
        },
      )
    }
    (Lambda(na, t, c1p), _) => {
      let env1 = @engine.push_rel_assum((na, t), env)
      let side = unif_left // expansion on the right: we keep the left side
      unif_unify_with_eta(
        metas,
        side,
        flags,
        env1,
        sigma,
        c1p,
        @engine.mk_app_e(@engine.Vars::lift(1, c2), [@engine.mk_rel(1)]),
      )
    }
    (_, Lambda(na, t, c2p)) => {
      let env1 = @engine.push_rel_assum((na, t), env)
      let side = unif_right // expansion on the left: we keep the right side
      unif_unify_with_eta(
        metas,
        side,
        flags,
        env1,
        sigma,
        @engine.mk_app_e(@engine.Vars::lift(1, c1), [@engine.mk_rel(1)]),
        c2p,
      )
    }
    _ => (keptside, unif_unify_0(metas, env, sigma, CONV, flags, c1, c2))
  }
}

///|
/// [merge_instances]: we solved problems [?n =_pb u] and [?n =_pb' u'], we
/// now compute the problem on [u =? u'] and decide which of [u] or [u'] is
/// kept.
fn unif_merge_instances(
  metas : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : CoreUnifyFlags,
  st1 : InstanceConstraint,
  st2 : InstanceConstraint,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> (Bool, InstanceConstraint, Subst0) raise {
  match (unif_opp_status(st1), st2) {
    (Conv, Conv) => {
      let side = unif_left // arbitrary choice, but agrees with compatibility
      let (side, res) = unif_unify_with_eta(
        metas, side, flags, env, sigma, c1, c2,
      )
      (side, Conv, res)
    }
    (IsSubType | Conv as oppst1, IsSubType | Conv) => {
      let res = unif_unify_0(metas, env, sigma, CUMUL, flags, c2, c1)
      if oppst1 == st2 {
        (unif_left, st1, res) // arbitrary choice
      } else if st2 == IsSubType {
        (unif_left, st1, res)
      } else {
        (unif_right, st2, res)
      }
    }
    (IsSuperType | Conv as oppst1, IsSuperType | Conv) => {
      let res = unif_unify_0(metas, env, sigma, CUMUL, flags, c1, c2)
      if oppst1 == st2 {
        (unif_left, st1, res) // arbitrary choice
      } else if st2 == IsSuperType {
        (unif_left, st1, res)
      } else {
        (unif_right, st2, res)
      }
    }
    (IsSuperType, IsSubType) =>
      (
        unif_left,
        IsSubType,
        unif_unify_0(metas, env, sigma, CUMUL, flags, c2, c1),
      ) catch {
        e if @lib.CErrors::noncritical(e) =>
          (
            unif_right,
            IsSubType,
            unif_unify_0(metas, env, sigma, CUMUL, flags, c1, c2),
          )
        e => raise e
      }
    (IsSubType, IsSuperType) =>
      (
        unif_left,
        IsSuperType,
        unif_unify_0(metas, env, sigma, CUMUL, flags, c1, c2),
      ) catch {
        e if @lib.CErrors::noncritical(e) =>
          (
            unif_right,
            IsSuperType,
            unif_unify_0(metas, env, sigma, CUMUL, flags, c2, c1),
          )
        e => raise e
      }
  }
}

///|
/// [applyHead ~metas env evd c cl]
fn unif_apply_head(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
  cl : Array[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let mh = metas.meta_handler()
  fn apprec(
    c : @kernel.Constr,
    cl : @list.List[@kernel.Constr],
    cty : @kernel.Constr,
    evd : @engine.EvarMap,
  ) -> (@engine.EvarMap, @kernel.Constr) raise {
    match cl {
      Empty => (evd, c)
      More(a, tail=cl) =>
        match @engine.kind(evd, whd_all(env, evd, cty, metas=mh)) {
          Prod(_, c1, c2) => {
            let src = match @engine.kind(evd, a) {
              Meta(mv) => Meta::evar_source_of_meta(mv, metas)
              // Does not matter, the evar will be later instantiated by [a]
              _ => (None, InternalHole)
            }
            let typeclass_candidate = is_maybe_class_type(env, evd, c1)
            let (evd, evar) = @engine.new_evar(
              typeclass_candidate~,
              src~,
              env,
              evd,
              c1,
            )
            apprec(
              @engine.mk_app_e(c, [evar]),
              cl,
              @engine.Vars::subst1(evar, c2),
              evd,
            )
          }
          _ => @lib.user_err(@lib.str("Apply_Head_Then"))
        }
    }
  }

  let (evd, t) = type_of(env, evd, c)
  apprec(c, @list.List(cl), t, evd)
}

///|
fn unif_is_mimick_head(
  sigma : @engine.EvarMap,
  ts : @kernel.TransparentState,
  f : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, f) {
    Const(c, _) => !PrimitiveProjections::is_transparent_constant(ts, c)
    Var(id) => !ts.is_transparent_variable(id)
    Rel(_) | Construct(_) | Ind(_) => true
    _ => false
  }
}

///|
fn unif_try_to_coerce(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
  cty : @kernel.Constr,
  tycon : @kernel.Constr,
) -> (@engine.EvarMap, Meta, @kernel.Constr) raise {
  let j = @kernel.make_judge(c, cty)
  let (evd1, j1, _trace) = inh_conv_coerce_rigid_to(
    program_mode=false,
    resolve_tc=true,
    env,
    evd,
    j,
    tycon,
  )
  let evd1 = solve_unif_constraints_with_heuristics(env, evd1)
  let metas = Meta::map_metas_fvalue(c => @engine.nf_evar(evd1, c), metas)
  (evd1, metas, j1.uj_val)
}

///|
fn unif_w_coerce_to_type(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
  cty : @kernel.Constr,
  mvty : @kernel.Constr,
) -> (@engine.EvarMap, Meta, @kernel.Constr) raise {
  let (evd, metas, tycon) = pose_all_metas_as_evars(metas~, env, evd, mvty)
  unif_try_to_coerce(metas, env, evd, c, cty, tycon) catch {
    e if precatchable_exception(e) => {
      // inh_conv_coerce_rigid_to should have reasoned modulo reduction but
      // there are cases where it though it was not rigid (like in fst
      // (nat,nat)) and stops while it could have seen that it is rigid
      let cty = hnf_constr(env, evd, cty)
      unif_try_to_coerce(metas, env, evd, c, cty, tycon)
    }
    e => raise e
  }
}

///|
fn unif_w_coerce(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  mv : Int32,
  c : @kernel.Constr,
) -> (@engine.EvarMap, Meta, @kernel.Constr) raise {
  let cty = get_type_of(env, evd, c)
  let mvty = metas.meta_type(env, evd, mv)
  unif_w_coerce_to_type(metas, env, evd, c, cty, mvty)
}

///|
fn unif_nf_meta(
  metas : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let freemetas = metavars_of(c)
  if freemetas.is_empty() {
    c
  } else {
    metas.meta_instance(env, sigma, c)
  }
}

///|
fn unif_unify_to_type(
  metas : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : CoreUnifyFlags,
  c : @kernel.Constr,
  _status : InstanceConstraint,
  u : @kernel.Constr,
) -> Subst0 raise {
  let (sigma, c) = refresh_universes(
    status=@engine.univ_flexible,
    onlyalg=true,
    Some(false),
    env,
    sigma,
    c,
  )
  let c = unif_nf_meta(metas, env, sigma, c)
  let t = unif_get_type_of_with_metas(metas, lax=true, env, sigma, c) catch {
    RetypeError(_) => error_cannot_unify(env, sigma, (c, u))
    e => raise e
  }
  let t = nf_betaiota(env, sigma, unif_nf_meta(metas, env, sigma, t))
  unif_unify_0(metas, env, sigma, CUMUL, flags, t, u)
}

///|
fn unif_unify_type(
  metas : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : CoreUnifyFlags,
  mv : Int32,
  status : InstanceConstraint,
  c : @kernel.Constr,
) -> Subst0 raise {
  let mvty = metas.meta_type(env, sigma, mv)
  let mvty = unif_nf_meta(metas, env, sigma, mvty)
  unif_unify_to_type(
    metas,
    env,
    sigma,
    unif_set_flags_for_type(flags),
    c,
    status,
    mvty,
  )
}

///|
/// [order_metas]: move metas that may need coercion at the end of the list
/// of instances.
fn unif_order_metas(metas : @list.List[Metabinding]) -> @list.List[Metabinding] {
  let early = metas.filter(m => !(m.2.1 is CoerceToType))
  let late = metas.filter(m => m.2.1 is CoerceToType)
  early.concat(late)
}

///|
/// [solve_simple_evar_eqn flags env evd ev rhs]: solve an equation
/// [?n[x1=u1..xn=un] = t] where [?n] is an evar.
fn unif_solve_simple_evar_eqn(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  rhs : @kernel.Constr,
) -> @engine.EvarMap raise {
  match
    solve_simple_eqn(
      (f, k, e, s, p, a, b) => evar_unify(f, k, e, s, p, a, b),
      flags,
      env,
      evd,
      (None, ev, rhs),
    ) {
    UnifFailure(evd, reason) =>
      error_cannot_unify(env, evd, reason~, (@engine.mk_evar(ev), rhs))
    Success(evd) => evd
  }
}

///|
/// The values the inner functions of [w_merge] close over.
priv struct WMCtx {
  env : @kernel.Env
  with_types : Bool
  flags : CoreUnifyFlags
  eflags : UnifyFlags
}

///|
fn wm_merge_rec(
  ctx : WMCtx,
  metas0 : Meta,
  evd : @engine.EvarMap,
  metas : @list.List[Metabinding],
  evars : U0Evars,
  eqns : @list.List[(Int32, InstanceConstraint, @kernel.Constr)],
) -> (Meta, @engine.EvarMap) raise {
  let env = ctx.env
  let flags = ctx.flags
  // Process evars
  match evars {
    More(((curenv, nb), (evk, _) as ev, rhs), tail=evars1) =>
      if evd.is_defined(evk) {
        let v = @engine.mk_evar(ev)
        let s = unif_unify_0(metas0, curenv, evd, CONV, flags, rhs, v)
        wm_merge_rec(
          ctx,
          s.subst_metam,
          s.subst_sigma,
          s.subst_metas.concat(metas),
          s.subst_evars.concat(evars1),
          eqns,
        )
      } else {
        // This can make rhs' ill-typed if metas are
        let rhs1 = unif_subst_meta_instances(evd, metas, rhs)
        match @engine.kind(evd, rhs) {
          App(f, cl) if @engine.occur_meta(evd, rhs1) => {
            if @engine.occur_evar(evd, evk, rhs1) {
              error_occur_check(curenv, evd, evk, rhs1)
            }
            if unif_is_mimick_head(evd, flags.modulo_delta, f) {
              let (metas0, evd1) = wm_mimick_undefined_evar(
                ctx, metas0, evd, flags, f, cl, evk,
              )
              wm_merge_rec(ctx, metas0, evd1, metas, evars, eqns)
            } else {
              let env1 = curenv.pop_rel_context(nb)
              let (evd1, metas0, rhs2) = pose_all_metas_as_evars(
                metas=metas0,
                env1,
                evd,
                rhs1,
              )
              let evd2 = unif_solve_simple_evar_eqn(
                ctx.eflags,
                curenv,
                evd1,
                ev,
                rhs2,
              ) catch {
                RetypeError(_) =>
                  error_cannot_unify(curenv, evd1, (@engine.mk_evar(ev), rhs2))
                e => raise e
              }
              wm_merge_rec(ctx, metas0, evd2, metas, evars1, eqns)
            }
          }
          _ => {
            let (evd1, metas0, rhs2) = pose_all_metas_as_evars(
              metas=metas0,
              env,
              evd,
              rhs1,
            )
            let evd2 = unif_solve_simple_evar_eqn(
              ctx.eflags,
              curenv,
              evd1,
              ev,
              rhs2,
            ) catch {
              RetypeError(_) =>
                error_cannot_unify(curenv, evd1, (@engine.mk_evar(ev), rhs2))
              e => raise e
            }
            wm_merge_rec(ctx, metas0, evd2, metas, evars1, eqns)
          }
        }
      }
    Empty =>
      // Process metas
      match metas {
        More((mv, c, (status, to_type)), tail=metas1) => {
          let (((evd, metas0, c), (metas2, evars2)), eqns) : (
            (
              (@engine.EvarMap, Meta, @kernel.Constr),
              (@list.List[Metabinding], U0Evars),
            ),
            @list.List[(Int32, InstanceConstraint, @kernel.Constr)],
          ) = if ctx.with_types && to_type != TypeProcessed {
            match to_type {
              CoerceToType =>
                // Some coercion may have to be inserted
                (
                  (
                    unif_w_coerce(metas0, env, evd, mv, c),
                    (@list.List([]), @list.List([])),
                  ),
                  eqns,
                )
              _ =>
                // No coercion needed: delay the unification of types
                (
                  ((evd, metas0, c), (@list.List([]), @list.List([]))),
                  eqns.prepend((mv, status, c)),
                )
            }
          } else {
            (((evd, metas0, c), (@list.List([]), @list.List([]))), eqns)
          }
          match metas0.meta_opt_fvalue0(mv) {
            Some(Some((c1, (status1, _)))) => {
              let (take_left, st, s) = unif_merge_instances(
                metas0,
                env,
                evd,
                flags,
                status1,
                status,
                c1.rebus,
                c,
              )
              let metas0 = if take_left {
                s.subst_metam
              } else {
                Meta::meta_reassign(mv, (c, (st, TypeProcessed)), s.subst_metam)
              }
              wm_merge_rec(
                ctx,
                metas0,
                s.subst_sigma,
                s.subst_metas.concat(metas1).concat(metas2),
                s.subst_evars.concat(evars2),
                eqns,
              )
            }
            Some(None) => {
              let (evd1, metas0) = if unif_occur_meta_evd(metas0, evd, mv, c) {
                let mh = metas0.meta_handler()
                if @engine.is_meta_of(evd, mv, whd_all(env, evd, c, metas=mh)) {
                  (evd, metas0)
                } else {
                  error_cannot_unify(env, evd, (@engine.mk_meta(mv), c))
                }
              } else {
                Meta::meta_assign0(
                  mv,
                  (c, (status, TypeProcessed)),
                  metas0,
                  evd,
                )
              }
              wm_merge_rec(
                ctx,
                metas0,
                evd1,
                metas2.concat(metas1),
                evars2,
                eqns,
              )
            }
            None => raise @library.NotFound
          }
        }
        Empty => {
          // Process type eqns
          fn process_eqns(
            failures : @list.List[
              ((Int32, InstanceConstraint, @kernel.Constr), Error),
            ],
            eqns : @list.List[(Int32, InstanceConstraint, @kernel.Constr)],
          ) -> (Meta, @engine.EvarMap) raise {
            match eqns {
              More((mv, status, c), tail=eqns1) => {
                let r : Result[Subst0, Error] = try
                  unif_unify_type(metas0, env, evd, flags, mv, status, c)
                catch {
                  e if @lib.CErrors::noncritical(e) => Err(e)
                  e => raise e
                } noraise {
                  s => Ok(s)
                }
                match r {
                  Err(e) =>
                    process_eqns(failures.prepend(((mv, status, c), e)), eqns1)
                  Ok(s) =>
                    wm_merge_rec(
                      ctx,
                      s.subst_metam,
                      s.subst_sigma,
                      s.subst_metas,
                      s.subst_evars,
                      failures.map(x => x.0).concat(eqns1),
                    )
                }
              }
              Empty =>
                match failures {
                  Empty => (metas0, evd)
                  More((_, e), ..) => raise e
                }
            }
          }

          process_eqns(@list.List([]), eqns)
        }
      }
  }
}

///|
fn wm_mimick_undefined_evar(
  ctx : WMCtx,
  metas0 : Meta,
  evd : @engine.EvarMap,
  flags : CoreUnifyFlags,
  hdc : @kernel.Constr,
  args : Array[@kernel.Constr],
  sp : Int32,
) -> (Meta, @engine.EvarMap) raise {
  let ev = evd.find_undefined(sp)
  let sp_env = ctx.env.reset_with_named_context(@engine.evar_filtered_hyps(ev))
  let (evd1, c) = unif_apply_head(metas0, sp_env, evd, hdc, args)
  let s = unif_unify_0(
    metas0,
    sp_env,
    evd1,
    CUMUL,
    flags,
    get_type_of(sp_env, evd1, c),
    @engine.evar_concl(ev),
  )
  let (metas0, evd3) = wm_merge_rec(
    ctx,
    s.subst_metam,
    s.subst_sigma,
    s.subst_metas,
    s.subst_evars,
    @list.List([]),
  )
  if physical_equal(evd1, evd3) { // FIXME ?
    (metas0, evd3.define_(sp, c))
  } else {
    (metas0, evd3.define_(sp, @engine.nf_evar(evd3, c)))
  }
}

///|
/// [w_merge env with_types flags substn]: merges common instances in metas
/// or in evars, possibly generating new unification problems; if
/// [with_types] is true, unification of types of metas is required.
fn unif_w_merge(
  env : @kernel.Env,
  with_types : Bool,
  flags : CoreUnifyFlags,
  substn : Subst0,
) -> (Meta, @engine.EvarMap) raise {
  let eflags = default_flags_of(flags.modulo_delta_types)
  let ctx : WMCtx = { env, with_types, flags, eflags, }
  let check_types = (metas : Meta, evd : @engine.EvarMap) => {
    let eqns = metas.map.fold(init=@list.List([]), (acc, mv, b) => {
      match b {
        Clval(_, (t, (c, TypeNotProcessed)), _) => acc.prepend((mv, c, t.rebus))
        _ => acc
      }
    })
    wm_merge_rec(ctx, metas, evd, @list.List([]), @list.List([]), eqns.rev())
  }
  let {
    subst_sigma: evd,
    subst_metas: metas,
    subst_evars: evars,
    subst_metam: metas0,
  } = substn
  // merge constraints
  let (metas0, res) = wm_merge_rec(
    ctx,
    metas0,
    evd,
    unif_order_metas(metas),
    // Assign evars in the order of assignments during unification
    evars.rev(),
    @list.List([]),
  )
  if with_types {
    check_types(metas0, res)
  } else {
    (metas0, res)
  }
}

///|
/// [w_unify_meta_types ?metas env ?flags evd]
pub fn w_unify_meta_types(
  metas~ : Meta = Meta::empty(),
  env : @kernel.Env,
  flags~ : UnificationFlags = default_unify_flags(),
  evd : @engine.EvarMap,
) -> (Meta, @engine.EvarMap) raise {
  let (metas1, metas0) = Meta::retract_coercible_metas(metas)
  unif_w_merge(env, true, flags.merge_unify_flags, {
    subst_sigma: evd,
    subst_metas: metas1,
    subst_evars: @list.List([]),
    subst_metam: metas0,
  })
}

///|
fn unif_head_app(
  metas : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Constr,
) -> @kernel.Constr raise {
  let mh = metas.meta_handler()
  whd_nored_state(env, sigma, (m, @list.List([])), metas=mh).0
}

///|
fn unif_is_evar_or_meta(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, c) {
    Evar(_) | Meta(_) => true
    _ => false
  }
}

///|
fn unif_check_types(
  env : @kernel.Env,
  flags : CoreUnifyFlags,
  subst : Subst0,
  m : @kernel.Constr,
  n : @kernel.Constr,
) -> Subst0 raise {
  let sigma = subst.subst_sigma
  let metas = subst.subst_metam
  let with_types = (f : (@kernel.Constr, @kernel.Constr) -> Subst0 raise) => {
    let getty = (x : @kernel.Constr) => {
      unif_get_type_of_with_metas(metas, lax=true, env, sigma, x)
    }
    let r : (@kernel.Constr, @kernel.Constr)? = Some((getty(m), getty(n))) catch {
      RetypeError(_) => None
      e => raise e
    }
    match r {
      None => subst
      Some((tm, tn)) => f(tm, tn)
    }
  }
  try {
    if unif_is_evar_or_meta(sigma, unif_head_app(metas, env, sigma, m)) {
      with_types((tm, tn) => {
        unif_unify_0_with_initial_metas(
          subst,
          true,
          env,
          CUMUL,
          flags,
          (tn, Unknown),
          (tm, Unknown),
        )
      })
    } else if unif_is_evar_or_meta(sigma, unif_head_app(metas, env, sigma, n)) {
      with_types((tm, tn) => {
        unif_unify_0_with_initial_metas(
          subst,
          true,
          env,
          CUMUL,
          flags,
          (tm, Unknown),
          (tn, Unknown),
        )
      })
    } else {
      subst
    }
  } catch {
    RetypeError(_) => subst
    e => raise e
  }
}

///|
fn unif_try_resolve_typeclasses(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flag : Bool,
) -> @engine.EvarMap raise {
  if flag {
    resolve_typeclasses(filter=no_goals, fail=true, env, evd)
  } else {
    evd
  }
}

///|
fn unif_w_unify_core_0(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  with_types : Bool,
  cv_pb : @kernel.ConvPb,
  flags : UnificationFlags,
  m : (@kernel.Constr, MaybeGround),
  n : (@kernel.Constr, MaybeGround),
) -> (Meta, @engine.EvarMap) raise {
  let (mc1, metas0) = Meta::retract_coercible_metas(metas)
  let substn = unif_check_types(
    env,
    unif_set_flags_for_type(flags.core_unify_flags),
    {
      subst_sigma: evd,
      subst_metas: mc1,
      subst_evars: @list.List([]),
      subst_metam: metas0,
    },
    m.0,
    n.0,
  )
  let subst2 = unif_unify_0_with_initial_metas(
    substn,
    false,
    env,
    cv_pb,
    flags.core_unify_flags,
    m,
    n,
  )
  let (metas, evd) = unif_w_merge(
    env,
    with_types,
    flags.merge_unify_flags,
    subst2,
  )
  (metas, unif_try_resolve_typeclasses(env, evd, flags.resolve_evars))
}

///|
fn unif_w_typed_unify(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cv_pb : @kernel.ConvPb,
  flags : UnificationFlags,
  m : (@kernel.Constr, MaybeGround),
  n : (@kernel.Constr, MaybeGround),
) -> (Meta, @engine.EvarMap) raise {
  unif_w_unify_core_0(metas, env, evd, true, cv_pb, flags, m, n)
}

///|
fn unif_w_typed_unify_array(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags : UnificationFlags,
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> (Meta, @engine.EvarMap) raise {
  let (f1, l1, f2, l2) = @engine.adjust_app_array_size(f1, l1, f2, l2)
  let (_, metas0) = Meta::retract_coercible_metas(metas)
  let fold_subst = (subst : Subst0, m : @kernel.Constr, n : @kernel.Constr) => {
    unif_unify_0_with_initial_metas(
      subst,
      true,
      env,
      CONV,
      flags.core_unify_flags,
      (m, Unknown),
      (n, Unknown),
    )
  }
  let subst = fold_subst(
    {
      subst_sigma: evd,
      subst_metas: @list.List([]),
      subst_evars: @list.List([]),
      subst_metam: metas0,
    },
    f1,
    f2,
  )
  let subst = unif_array_fold2(l1, l2, subst, fold_subst)
  let (metas, evd) = unif_w_merge(env, true, flags.merge_unify_flags, subst)
  (metas, unif_try_resolve_typeclasses(env, evd, flags.resolve_evars))
}

// make_abstraction: a variant of w_unify_to_subterm which works on
// contexts, with evars, and possibly with occurrences

///|
fn unif_named_decl_exists(
  f : (@kernel.Constr) -> Bool,
  d : @kernel.NamedDecl,
) -> Bool {
  match d {
    NLocalAssum(_, _, ty) => f(ty)
    NLocalDef(_, _, b, ty) => f(b) || f(ty)
  }
}

///|
fn unif_named_decl_equal(
  sigma : @engine.EvarMap,
  d1 : @kernel.NamedDecl,
  d2 : @kernel.NamedDecl,
) -> Bool {
  match (d1, d2) {
    (NLocalAssum(id1, r1, t1), NLocalAssum(id2, r2, t2)) =>
      id1 == id2 &&
      @engine.ERelevance::equal(sigma, r1, r2) &&
      @engine.eq_constr_e(sigma, t1, t2)
    (NLocalDef(id1, r1, b1, t1), NLocalDef(id2, r2, b2, t2)) =>
      id1 == id2 &&
      @engine.ERelevance::equal(sigma, r1, r2) &&
      @engine.eq_constr_e(sigma, b1, b2) &&
      @engine.eq_constr_e(sigma, t1, t2)
    _ => false
  }
}

///|
fn unif_indirectly_dependent(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  d : @kernel.NamedDecl,
  decls : @list.List[@kernel.NamedDecl],
) -> Bool {
  !@engine.is_var(sigma, c) &&
  // This test is not needed if the original term is a variable, but it is
  // needed otherwise, as e.g. when abstracting over "2" in
  // "forall H:0=2, H=H:>(0=1+1) -> 0=2."
  decls.any(d1 => {
    unif_named_decl_exists(c => @engine.local_occur_var(sigma, d1.id(), c), d)
  })
}

///|
fn unif_default_matching_core_flags(sigma : @engine.EvarMap) -> CoreUnifyFlags {
  let ts = @kernel.transparent_state_full
  {
    modulo_conv_on_closed_terms: Some(@kernel.transparent_state_empty),
    use_metas_eagerly_in_conv_on_closed_terms: false,
    use_evars_eagerly_in_conv_on_closed_terms: false,
    modulo_delta: @kernel.transparent_state_empty,
    modulo_delta_types: ts,
    check_applied_meta_types: true,
    use_pattern_unification: false,
    use_meta_bound_pattern_unification: false,
    allowed_evars: unif_allow_new_evars(sigma),
    restrict_conv_on_strict_subterms: false,
    modulo_betaiota: false,
    modulo_eta: false,
  }
}

///|
fn unif_default_matching_merge_flags(sigma : @engine.EvarMap) -> CoreUnifyFlags {
  let ts = @kernel.transparent_state_full
  let flags = unif_default_matching_core_flags(sigma)
  {
    ..flags,
    modulo_conv_on_closed_terms: Some(ts),
    modulo_delta: ts,
    modulo_betaiota: true,
    modulo_eta: true,
    use_pattern_unification: true,
  }
}

///|
fn unif_default_matching_flags(sigma : @engine.EvarMap) -> UnificationFlags {
  let flags = unif_default_matching_core_flags(sigma)
  {
    core_unify_flags: flags,
    merge_unify_flags: unif_default_matching_merge_flags(sigma),
    subterm_unify_flags: flags, // does not matter
    resolve_evars: false,
    allow_K_in_toplevel_higher_order_unification: false,
  }
}

///|
/// [exception PatternNotFound]
pub(all) suberror PatternNotFound

///|
/// [exception NotUnifiable] (local to [make_pattern_test])
priv suberror UnifNotUnifiable

///|
type UnifPatState = (
  @engine.EvarMap,
  @kernel.Constr,
  @list.List[@kernel.Constr],
)

///|
/// [make_pattern_test from_prefix_of_ind is_correct_type env sigma
/// (pending, c)]: supports search of occurrences of term from a pattern.
fn unif_make_pattern_test(
  from_prefix_of_ind : Bool,
  is_correct_type : (@kernel.Constr) -> Bool raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pc : (@engine.EvarMap?, @kernel.Constr),
) -> (
  TestingFunction[UnifPatState?, UnifPatState],
  (TestingFunction[UnifPatState?, UnifPatState]) -> (
    @engine.EvarMap,
    @kernel.Constr,
  )?,
) {
  let (pending, c) = pc
  let flags = if from_prefix_of_ind {
    let flags = unif_default_matching_flags(
      pending.unwrap_or(@engine.EvarMap::empty()),
    )
    {
      ..flags,
      core_unify_flags: {
        ..flags.core_unify_flags,
        modulo_conv_on_closed_terms: Some(@kernel.transparent_state_full),
        restrict_conv_on_strict_subterms: true,
      },
    }
  } else {
    unif_default_matching_flags(pending.unwrap_or(@engine.EvarMap::empty()))
  }
  let n = @engine.decompose_app_e(sigma, c).1.length()
  let cgnd = if unif_occur_meta_or_undefined_evar(sigma, c) {
    NotGround
  } else {
    Ground
  }
  let cty_memo : Ref[@kernel.Constr?] = { val: None, }
  let cty = () => {
    match cty_memo.val {
      Some(t) => t
      None => {
        let t = get_type_of(env, sigma, c)
        cty_memo.val = Some(t)
        t
      }
    }
  }
  let matching_fun = (k : Int32, _ : UnifPatState?, t : @kernel.Constr) => {
    // make_pattern_test is only ever called with an empty rel context
    if 0 < k && !@engine.Vars::closed0(sigma, t) {
      return Err(())
    }
    try {
      let (t1, l2) = if from_prefix_of_ind {
        // We check for fully applied subterms of the form "u u1 .. un" of
        // inductive type knowing only a prefix "u u1 .. ui"
        let (t, l) = @engine.decompose_app_list(sigma, t)
        let la = l.to_array()
        if la.length() < n {
          raise UnifNotUnifiable
        }
        let l1 = @list.List(la[:n].to_owned())
        let l2 = @list.List(la[n:].to_owned())
        if !l2.all(c => @engine.Vars::closed0(sigma, c)) {
          raise UnifNotUnifiable
        } else {
          (@engine.applist(t, l1), l2)
        }
      } else {
        (t, @list.List([]))
      }
      let (sigma, ty) = match cgnd {
        Ground if !from_prefix_of_ind => {
          let ts = flags.core_unify_flags.modulo_conv_on_closed_terms.unwrap_or(
            @kernel.transparent_state_empty,
          )
          match infer_conv(pb=CONV, ts~, env, sigma, c, t1) {
            None => raise UnifNotUnifiable
            Some(sigma) => {
              let ty = get_type_of(env, sigma, t)
              match infer_conv(pb=CONV, env, sigma, cty(), ty) {
                Some(sigma) => (sigma, ty)
                None => raise UnifNotUnifiable
              }
            }
          }
        }
        _ => {
          let metas = Meta::empty() // FIXME ?
          let sigma = unif_w_typed_unify(
              metas,
              env,
              sigma,
              CONV,
              flags,
              (c, cgnd),
              (t1, Unknown),
            ).1
          (sigma, get_type_of(env, sigma, t))
        }
      }
      if is_correct_type(ty) {
        Ok((sigma, t, l2))
      } else {
        Err(())
      }
    } catch {
      PretypeError(_, _, CannotUnify(_, _, Some(_))) => Err(())
      UnifNotUnifiable => Err(())
      // MS: This is pretty bad, it catches Not_found for example
      e if @lib.CErrors::noncritical(e) => Err(())
      e => raise e
    }
  }
  let merge_fun = (c1 : UnifPatState, c2 : UnifPatState?) => {
    match c2 {
      Some((evd, c2, _)) => {
        let (_, c1, x) = c1
        match infer_conv(pb=CONV, env, evd, c1, c2) {
          Some(evd) => {
            let t1 = get_type_of(env, evd, c1)
            let t2 = get_type_of(env, evd, c2)
            match infer_conv(pb=CONV, env, evd, t1, t2) {
              Some(evd) => Ok(Some((evd, c1, x)))
              None => Err(())
            }
          }
          None => Err(())
        }
      }
      None => Ok(Some(c1))
    }
  }
  let tst : TestingFunction[UnifPatState?, UnifPatState] = {
    match_fun: matching_fun,
    merge_fun,
    testing_state: None,
    last_found: None,
  }
  let out = (tst : TestingFunction[UnifPatState?, UnifPatState]) => {
    match tst.testing_state {
      None => None
      Some((sigma, _, l)) => {
        let metas = Meta::empty() // FIXME ?
        // (not in upstream: deep applications by a loop)
        fn strong_whd_meta(t : @kernel.Constr) -> @kernel.Constr {
          @engine.map_e_whd(sigma, t => unif_whd_meta(metas, sigma, t), t)
        }

        let c = @engine.applist(strong_whd_meta(c), l)
        Some((sigma, c))
      }
    }
  }
  (tst, out)
}

///|
fn unif_make_eq_test(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> (
  TestingFunction[@engine.EvarMap, @engine.EvarMap],
  (TestingFunction[@engine.EvarMap, @engine.EvarMap]) -> (
    @engine.EvarMap,
    @kernel.Constr,
  )?,
) {
  let out = (cstr : TestingFunction[@engine.EvarMap, @engine.EvarMap]) => {
    match cstr.last_found {
      None => None
      _ => Some((cstr.testing_state, c))
    }
  }
  (make_eq_univs_test(env, evd, c), out)
}

///|
fn unif_get_rigid_evars(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @sorted_set.SortedSet[String] {
  fn aux(
    vars : @sorted_set.SortedSet[String],
    c : @kernel.Constr,
  ) -> @sorted_set.SortedSet[String] {
    match @engine.kind(sigma, c) {
      Var(id) => vars.insert(id)
      Evar(_) => vars // do not take evar instances into account
      // (not in upstream: deep applications by a loop)
      App(_) =>
        @kernel.fold_app_spine(c => @engine.kind(sigma, c), aux, vars, c)
      _ => @engine.fold_e(sigma, aux, vars, c)
    }
  }

  aux(@sorted_set.SortedSet::empty(), c)
}

///|
/// [type prefix_of_inductive_support_flag = bool]
pub type PrefixOfInductiveSupportFlag = Bool

///|
/// [abstraction_request]
pub(all) enum AbstractionRequest {
  AbstractPattern(
    PrefixOfInductiveSupportFlag,
    (@kernel.Constr) -> Bool raise,
    @kernel.Name,
    (@engine.EvarMap?, @kernel.Constr),
    Clause,
  )
  AbstractExact(@kernel.Name, @kernel.Constr, @kernel.Constr?, Clause, Bool)
}

///|
/// ['r abstraction_result] (the type parameter is phantom): the id used for
/// the abstraction, the new named context, the declarations depending on
/// the term, the most recent hyp before which there is no dependency, the
/// abstracted conclusion and the term or pattern fully instantiated.
pub type AbstractionResult = (
  String,
  @kernel.NamedContextVal,
  @list.List[@kernel.NamedDecl],
  String?,
  @kernel.Constr,
  (@engine.EvarMap, @kernel.Constr)?,
)

///|
/// XXX should we lose section variable status in the push newdecl cases?
fn[A, B] unif_make_abstraction_core(
  name : @kernel.Name,
  tst_out : (
    TestingFunction[A, B],
    (TestingFunction[A, B]) -> (@engine.EvarMap, @kernel.Constr)?,
  ),
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  ty : @kernel.Constr?,
  occs : Clause,
  check_occs : Bool,
  concl : @kernel.Constr,
) -> AbstractionResult raise {
  let (tst, out) = tst_out
  let id = {
    let t = match ty {
      Some(t) => t
      None => get_type_of(env, sigma, c)
    }
    let x = @engine.id_of_name_using_hdchar(env, sigma, t, name)
    let ids = env.named_context_val().ids()
    if name is Anonymous {
      @engine.next_ident_away_in_goal(env, x, ids)
    } else if @engine.mem_named_context_val(x, env.named_context_val()) {
      @lib.user_err(
        @lib.str("The variable ") +
        @lib.str(x) +
        @lib.str(" is already declared."),
      )
    } else {
      x
    }
  }
  let likefirst = clause_with_generic_occurrences(occs)
  let mkvarid : () -> @kernel.Constr raise = () => @engine.mk_var(id)
  let compute_dependency = (
    _ : @kernel.Env,
    status : @kernel.VarStatus,
    d : @kernel.NamedDecl,
    acc : (
      @sorted_set.SortedSet[String],
      @kernel.NamedContextVal,
      @list.List[@kernel.NamedDecl],
    ),
  ) => {
    let (remvars, sign, depdecls) = acc
    let hyp = d.id()
    if remvars.is_empty() {
      match occurrences_of_hyp(hyp, occs) {
        (NoOccurrences, InHyp) => (remvars, sign.push(status, d), depdecls)
        (AllOccurrences | AtLeastOneOccurrence as o, InHyp) => {
          let occ : OrLikeFirst[(Occurrences, HypLocationFlag)] = if likefirst {
            LikeFirst
          } else {
            AtOccs((o, InHyp))
          }
          let newdecl = replace_term_occ_decl_modulo(
            env, sigma, occ, tst, mkvarid, d,
          )
          if unif_named_decl_equal(sigma, d, newdecl) &&
            !unif_indirectly_dependent(sigma, c, d, depdecls) {
            if check_occs && !in_every_hyp(occs) {
              raise PretypeError(env, sigma, NoOccurrenceFound(c, Some(hyp)))
            } else {
              (remvars, sign.push(status, d), depdecls)
            }
          } else {
            (remvars, sign.push(status, newdecl), depdecls.prepend(newdecl))
          }
        }
        occ => {
          // There are specific occurrences, hence not like first
          let newdecl = replace_term_occ_decl_modulo(
            env,
            sigma,
            AtOccs(occ),
            tst,
            mkvarid,
            d,
          )
          (remvars, sign.push(status, newdecl), depdecls.prepend(newdecl))
        }
      }
    } else {
      // Skip declarations if all rigid variables have not been introduced
      let remvars = remvars.remove(hyp)
      (remvars, sign.push(status, d), depdecls)
    }
  }
  let vars = unif_get_rigid_evars(sigma, c)
  try {
    let (_, sign, depdecls) = env.fold_named_context(
      compute_dependency,
      init=(vars, @kernel.empty_named_context_val, @list.List([])),
    )
    let ccl = match occurrences_of_goal(occs) {
      NoOccurrences => concl
      occ => {
        let occ : OrLikeFirst[Occurrences] = if likefirst {
          LikeFirst
        } else {
          AtOccs(occ)
        }
        replace_term_occ_modulo(env, sigma, occ, tst, mkvarid, concl)
      }
    }
    let lastlhyp = match depdecls.last() {
      None => None
      Some(d) => Some(d.id())
    }
    let res = match out(tst) {
      None => None
      Some((sigma, c)) => Some((sigma, c))
    }
    (id, sign, depdecls, lastlhyp, ccl, res)
  } catch {
    SubtermUnificationError(e) =>
      raise PretypeError(env, sigma, CannotUnifyOccurrences(e))
    e => raise e
  }
}

///|
/// [make_abstraction env evd ccl abs]: the main entry point to abstract over
/// a term or pattern at some occurrences.
pub fn make_abstraction(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ccl : @kernel.Constr,
  abs : AbstractionRequest,
) -> AbstractionResult raise {
  match abs {
    AbstractPattern(from_prefix, check, name, c, occs) =>
      unif_make_abstraction_core(
        name,
        unif_make_pattern_test(from_prefix, check, env, evd, c),
        env,
        evd,
        c.1,
        None,
        occs,
        false,
        ccl,
      )
    AbstractExact(name, c, ty, occs, check_occs) =>
      unif_make_abstraction_core(
        name,
        unif_make_eq_test(env, evd, c),
        env,
        evd,
        c,
        ty,
        occs,
        check_occs,
        ccl,
      )
  }
}

///|
fn unif_keyed_unify(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  kop : Key?,
) -> (@kernel.Constr) -> Bool {
  if !is_keyed_unification() {
    _ => true
  } else {
    match kop {
      None => _ => true
      Some(kop) =>
        cl => {
          match constr_key(env, c => @engine.kind(evd, c), cl) {
            None => false
            Some(kc) => equiv_keys(kop, kc)
          }
        }
    }
  }
}

// AConstr: hash-consed terms annotated with their maximal free de Bruijn
// index and the shape of their type --------------------------------------

///|
/// ['aconstr akind]
priv enum AKind {
  AApp(AConstr, Array[AConstr])
  ACast(AConstr) // only the main term
  AOther(Array[AConstr])
}

///|
/// [atyp]
priv enum ATyp {
  ATySort
  ATyProd
  ATyOther
}

///|
/// [AConstr.t]
priv struct AConstr {
  proj : @kernel.Constr
  akind : AKind
  data : Int32
  /// Shape of the type of [proj], assuming its well-typedness
  atyp : ATyp
  hash : Int32
  /// Unique identifier for hashconsing
  tuid : Int32
}

///|
/// [AConstr.Self.equal0]: only look at the term surface.
fn aconstr_equal0(t1 : @kernel.Constr, t2 : @kernel.Constr) -> Bool {
  match (t1, t2) {
    (Rel(n1), Rel(n2)) => n1 == n2
    (Meta(m1), Meta(m2)) => m1 == m2
    (Var(id1), Var(id2)) => id1 == id2
    (Int(i1), Int(i2)) => i1 == i2
    (Float(f1), Float(f2)) => @kernel.float64_equal(f1, f2)
    (String(s1), String(s2)) => s1 == s2
    (Sort(s1), Sort(s2)) => s1 == s2
    (Prod(_), Prod(_)) => true
    (Lambda(_), Lambda(_)) => true
    (LetIn(_), LetIn(_)) => true
    (App(_), App(_)) => true
    (Proj(p1, _, _), Proj(p2, _, _)) => p1.user_equal(p2)
    (Evar(e1, _), Evar(e2, _)) => e1 == e2
    (Const(c1, u1), Const(c2, u2)) => c1.user_equal(c2) && u1 == u2
    (Ind(c1, u1), Ind(c2, u2)) => c1.user_equal(c2) && u1 == u2
    (Construct(c1, u1), Construct(c2, u2)) => c1.user_equal(c2) && u1 == u2
    (Fix(f1), Fix(f2)) => f1.index == f2.index && f1.recindxs == f2.recindxs
    (CoFix(f1), CoFix(f2)) => f1.index == f2.index
    (Array(u1, _, _, _), Array(u2, _, _, _)) => u1 == u2
    (Cast(_, k1, _), Cast(_, k2, _)) => cast_kind_eq(k1, k2)
    (Case(ci1, u1, _, _, _, _, _), Case(ci2, u2, _, _, _, _, _)) =>
      ci1.ind.user_equal(ci2.ind) && u1 == u2
    _ => false
  }
}

///|
fn aconstr_equal_kind(k1 : AKind, k2 : AKind) -> Bool {
  match (k1, k2) {
    (ACast(c1), ACast(c2)) => c1.tuid == c2.tuid
    (AApp(c1, v1), AApp(c2, v2)) =>
      c1.tuid == c2.tuid &&
      v1.length() == v2.length() &&
      v1.mapi((i, c) => c.tuid == v2[i].tuid).iter().all(b => b)
    (AOther(v1), AOther(v2)) =>
      v1.length() == v2.length() &&
      v1.mapi((i, c) => c.tuid == v2[i].tuid).iter().all(b => b)
    _ => false
  }
}

///|
/// Special handling due to dropped subterms
fn aconstr_missing_equal(t1 : @kernel.Constr, t2 : @kernel.Constr) -> Bool {
  match (t1, t2) {
    (Cast(_, _, t1), Cast(_, _, t2)) => @kernel.eq_constr(t1, t2)
    (LetIn(_, _, t1, _), LetIn(_, _, t2, _)) => @kernel.eq_constr(t1, t2)
    (Evar(_, l1), Evar(_, l2)) => l1.equal(l2, @kernel.eq_constr)
    (Case(_, _, pms1, p1, _, _, _), Case(_, _, pms2, p2, _, _, _)) =>
      @kernel.eq_constr(p1.body, p2.body) &&
      pms1.length() == pms2.length() &&
      pms1.mapi((i, c) => @kernel.eq_constr(c, pms2[i])).iter().all(b => b)
    _ => true
  }
}

///|
impl Eq for AConstr with fn equal(c1, c2) {
  aconstr_equal0(c1.proj, c2.proj) &&
  aconstr_equal_kind(c1.akind, c2.akind) &&
  aconstr_missing_equal(c1.proj, c2.proj)
}

///|
impl Hash for AConstr with fn hash_combine(self, hasher) {
  hasher.combine_int(self.hash)
}

///|
/// [AConstr.table]
priv struct ATable {
  mut curid : Int32
  table : Map[AConstr, AConstr]
}

///|
fn aconstr_empty_table() -> ATable {
  { curid: 0, table: Map([]), }
}

///|
/// [Hashset.Combine.combine]
fn aconstr_combine(x : Int32, y : Int32) -> Int32 {
  x * 65599 + y
}

///|
fn aconstr_hnode(akind : AKind, proj : @kernel.Constr) -> Int32 {
  match akind {
    AApp(hd, args) => {
      let h = args.fold(init=hd.hash, (accu, c) => aconstr_combine(accu, c.hash))
      aconstr_combine(0, h)
    }
    ACast(c) => aconstr_combine(1, c.hash)
    AOther([]) => @engine.ConstrData::hash(proj)
    AOther(oth) => {
      let h = oth.fold(init=0, (accu, c) => aconstr_combine(accu, c.hash))
      aconstr_combine(2, h)
    }
  }
}

///|
fn aconstr_node(
  table : ATable,
  proj : @kernel.Constr,
  akind : AKind,
  data : Int32,
  atyp : ATyp,
) -> AConstr {
  let hash = aconstr_hnode(akind, proj)
  let tmp : AConstr = { proj, akind, data, hash, tuid: 0, atyp, }
  match table.table.get(tmp) {
    None => {
      let tuid = table.curid
      table.curid = tuid + 1
      let ans : AConstr = { proj, akind, data, hash, tuid, atyp, }
      table.table.set(ans, ans)
      ans
    }
    Some(ans) => ans
  }
}

///|
fn aconstr_max(i : Int32, j : Int32) -> Int32 {
  if i < j {
    j
  } else {
    i
  }
}

///|
fn aconstr_max_array(a : Array[AConstr]) -> Int32 {
  a.fold(init=0, (n, v) => aconstr_max(v.data, n))
}

///|
fn aconstr_lift(i : Int32) -> Int32 {
  if i == 0 {
    0
  } else {
    i - 1
  }
}

///|
fn aconstr_liftn(k : Int32, i : Int32) -> Int32 {
  if i < k {
    0
  } else {
    i - k
  }
}

///|
/// [AConstr.mkApp table atyp (c, al)]
fn aconstr_mk_app(
  table : ATable,
  atyp : ATyp,
  c : AConstr,
  al : Array[AConstr],
) -> AConstr {
  if al.is_empty() {
    c
  } else {
    let proj = @engine.mk_app_e(c.proj, al.map(x => x.proj))
    let data = aconstr_max(c.data, aconstr_max_array(al))
    match c.akind {
      AApp(c0, al0) => aconstr_node(table, proj, AApp(c0, al0 + al), data, atyp)
      _ => aconstr_node(table, proj, AApp(c, al), data, atyp)
    }
  }
}

///|
fn aconstr_get_max_rel(sigma : @engine.EvarMap, c : @kernel.Constr) -> Int32 {
  fn aux(n : Int32, accu : Int32, c : @kernel.Constr) -> Int32 {
    match @engine.kind(sigma, c) {
      Rel(i) => if i <= n { accu } else { aconstr_max(accu, i - n) }
      // (not in upstream: deep applications by a loop)
      App(_) =>
        @kernel.fold_app_spine(
          c => @engine.kind(sigma, c),
          (acc, c) => aux(n, acc, c),
          accu,
          c,
        )
      _ => @engine.fold_with_binders_e(sigma, k => k + 1, aux, n, accu, c)
    }
  }

  aux(0, 0, c)
}

///|
fn aconstr_get_max_rel_array(
  sigma : @engine.EvarMap,
  v : Array[@kernel.Constr],
) -> Int32 {
  v.fold(init=0, (accu, c) => aconstr_max(accu, aconstr_get_max_rel(sigma, c)))
}

///|
let aconstr_anorec : AKind = AOther([])

///|
fn aconstr_make0(
  table : ATable,
  atyp : ATyp,
  sigma : @engine.EvarMap,
  c0 : @kernel.Constr,
) -> AConstr {
  // Not as upstream, which recurses into every argument: the last argument
  // of an application is followed by a loop, so that deep terms do not
  // exhaust a small stack (a browser's); the steps are the same, in the
  // same order.
  let spine : Array[(@kernel.Constr, ATyp, AConstr, Int32, Array[AConstr])] = []
  let leaf = for atyp = atyp, c0 = c0 {
    match @engine.kind(sigma, c0) {
      App(c, al) if al.length() > 0 => {
        let c = aconstr_make0(table, ATyProd, sigma, c)
        // [aconstr_make_array], but for the last argument
        let n = al.length()
        let mut accu = 0
        let res : Array[AConstr] = []
        for a in al[:n - 1] {
          let a = aconstr_make(table, sigma, a)
          accu = aconstr_max(accu, a.data)
          res.push(a)
        }
        spine.push((c0, atyp, c, accu, res))
        continue ATyOther, al[n - 1]
      }
      _ => break aconstr_make0_node(table, atyp, sigma, c0)
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (c0, atyp, c, accu, al) = spine[i]
    let ald = aconstr_max(accu, r.data)
    al.push(r)
    r = aconstr_node(table, c0, AApp(c, al), aconstr_max(c.data, ald), atyp)
  }
  r
}

///|
/// The steps of [aconstr_make0] (see there).
fn aconstr_make0_node(
  table : ATable,
  atyp : ATyp,
  sigma : @engine.EvarMap,
  c0 : @kernel.Constr,
) -> AConstr {
  match @engine.kind(sigma, c0) {
    Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_) => aconstr_node(table, c0, aconstr_anorec, 0, atyp)
    Rel(n) => aconstr_node(table, c0, aconstr_anorec, n, atyp)
    Cast(c, _, t) => {
      let c = aconstr_make(table, sigma, c)
      // unification doesn't recurse in the type
      let td = aconstr_get_max_rel(sigma, t)
      aconstr_node(table, c0, ACast(c), aconstr_max(c.data, td), atyp)
    }
    Lambda(_, t, c) => {
      let t = aconstr_make0(table, ATySort, sigma, t)
      let c = aconstr_make(table, sigma, c)
      aconstr_node(
        table,
        c0,
        AOther([t, c]),
        aconstr_max(t.data, aconstr_lift(c.data)),
        atyp,
      )
    }
    Prod(_, t, c) => {
      let t = aconstr_make0(table, ATySort, sigma, t)
      let c = aconstr_make0(table, ATySort, sigma, c)
      aconstr_node(
        table,
        c0,
        AOther([t, c]),
        aconstr_max(t.data, aconstr_lift(c.data)),
        atyp,
      )
    }
    LetIn(_, b, t, c) => {
      let b = aconstr_make(table, sigma, b)
      // unification doesn't recurse in the type
      let td = aconstr_get_max_rel(sigma, t)
      let c = aconstr_make(table, sigma, c)
      aconstr_node(
        table,
        c0,
        AOther([b, c]),
        aconstr_max(b.data, aconstr_max(td, aconstr_lift(c.data))),
        atyp,
      )
    }
    App(c, al) => {
      let c = aconstr_make0(table, ATyProd, sigma, c)
      let (ald, al) = aconstr_make_array(table, sigma, al)
      aconstr_node(table, c0, AApp(c, al), aconstr_max(c.data, ald), atyp)
    }
    Proj(_, _, t) => {
      let t = aconstr_make(table, sigma, t)
      aconstr_node(table, c0, AOther([t]), t.data, atyp)
    }
    Evar(_, al) => {
      // Unification doesn't recurse on the subterms in evar instances
      let data = al.skip_fold(init=0, (accu, v) => {
        aconstr_max(accu, aconstr_get_max_rel(sigma, v))
      })
      aconstr_node(table, c0, aconstr_anorec, data, atyp)
    }
    Case(_, _, pms, p, iv, c, bl) => {
      let pmsd = aconstr_get_max_rel_array(sigma, pms)
      let pd = aconstr_liftn(
        p.names.length(),
        aconstr_get_max_rel(sigma, p.body),
      )
      let ivd = match iv {
        NoInvert => 0
        CaseInvert(indices) => aconstr_get_max_rel_array(sigma, indices)
      }
      let c = aconstr_make(table, sigma, c)
      let mut bld = 0
      let bla : Array[AConstr] = []
      for br in bl {
        let p = aconstr_make(table, sigma, br.body)
        bld = aconstr_max(bld, aconstr_liftn(br.names.length(), p.data))
        bla.push(p)
      }
      let data = aconstr_max(
        pmsd,
        aconstr_max(pd, aconstr_max(ivd, aconstr_max(c.data, bld))),
      )
      // Unification only recurses on the discriminee and the branches
      aconstr_node(table, c0, AOther([c] + bla), data, atyp)
    }
    Fix({ decl: { types: tl, bodies: bl, .. }, .. })
    | CoFix({ decl: { types: tl, bodies: bl, .. }, .. }) => {
      let (tld, tl1) = aconstr_make_array(table, sigma, tl)
      let (bld, bl1) = aconstr_make_array(table, sigma, bl)
      let data = aconstr_max(tld, aconstr_liftn(tl.length(), bld))
      aconstr_node(table, c0, AOther(tl1 + bl1), data, atyp)
    }
    Array(_, t, def, ty) => {
      let (td, t) = aconstr_make_array(table, sigma, t)
      let def = aconstr_make(table, sigma, def)
      let ty = aconstr_make(table, sigma, ty)
      let data = aconstr_max(td, aconstr_max(def.data, ty.data))
      aconstr_node(table, c0, AOther([def, ty] + t), data, atyp)
    }
  }
}

///|
fn aconstr_make_array(
  table : ATable,
  sigma : @engine.EvarMap,
  v : Array[@kernel.Constr],
) -> (Int32, Array[AConstr]) {
  let mut accu = 0
  let res : Array[AConstr] = []
  for c in v {
    let c = aconstr_make(table, sigma, c)
    accu = aconstr_max(accu, c.data)
    res.push(c)
  }
  (accu, res)
}

///|
/// [AConstr.make table sigma c]
fn aconstr_make(
  table : ATable,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> AConstr {
  aconstr_make0(table, ATyOther, sigma, c)
}

///|
/// [head_kind]
priv enum HeadKind {
  HeadSort
  HeadProd
  HeadInd
  HeadOther
}

///|
fn unif_get_head_kind(
  metas : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> HeadKind raise {
  let ty = unif_get_type_of_with_metas(metas, env, sigma, c)
  let (hd, _) = @engine.decompose_app_e(sigma, ty)
  match @engine.kind(sigma, hd) {
    Prod(_) => HeadProd
    Sort(_) => HeadSort
    Ind(_) => HeadInd
    _ => {
      // We try again after reduction, this may be a bit expensive but it
      // also reduces the subterm search space later on
      let mh = metas.meta_handler()
      let ty = whd_all(env, sigma, ty, metas=mh)
      let (hd, _) = @engine.decompose_app_e(sigma, ty)
      match @engine.kind(sigma, hd) {
        Prod(_) => HeadProd
        Sort(_) => HeadSort
        Ind(_) => HeadInd
        _ => HeadOther
      }
    }
  }
}

///|
/// [fast_head_check sigma knd c]: can [c] have a type of the same shape as
/// [knd]?
fn unif_fast_head_check(
  sigma : @engine.EvarMap,
  knd : HeadKind,
  c : @kernel.Constr,
) -> Bool {
  match (@engine.kind(sigma, c), knd) {
    (Lambda(_), HeadInd | HeadSort) => false
    (Sort(_), HeadInd | HeadProd) => false
    (Construct(_), HeadSort) => false
    (Prod(_), HeadInd | HeadProd) => false
    (Ind(_), HeadInd) => false
    (App(hd, _), _) =>
      match (@engine.kind(sigma, hd), knd) {
        (Construct(_), HeadSort) => false
        (Ind(_), HeadInd) => false
        _ => true
      }
    _ => true
  }
}

///|
fn unif_fast_atyp_check(knd : HeadKind, atyp : ATyp) -> Bool {
  match (knd, atyp) {
    (HeadInd, ATyProd | ATySort) | (HeadSort, ATyProd) | (HeadProd, ATySort) =>
      false
    _ => true
  }
}

///|
fn aconstr_strip_outer_cast(c : AConstr) -> AConstr {
  match c.akind {
    ACast(c) => aconstr_strip_outer_cast(c)
    _ => c
  }
}

///|
/// [w_unify_to_subterm ~metas env evd ?where ?flags (op, table, cl)]: tries
/// to find an instance of term [cl] in term [op]. Unifies [cl] to every
/// subterm of [op] until it finds a match. Fails if no match is found.
fn unif_w_unify_to_subterm_table(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  where_ : String?,
  flags : UnificationFlags,
  arg : (@kernel.Constr, ATable, AConstr),
) -> ((Meta, @engine.EvarMap), @kernel.Constr) raise {
  let (op, table, cl) = arg
  let bestexn : Ref[Error?] = { val: None, }
  let kop = constr_key(env, c => @engine.kind(evd, c), op)
  let opgnd = if unif_occur_meta_or_undefined_evar(evd, op) {
    NotGround
  } else {
    Ground
  }
  let knd = unif_get_head_kind(metas, env, evd, op)
  let cache : Map[Int32, Unit] = Map([])
  let keyed = unif_keyed_unify(env, evd, kop)
  fn matchrec(
    cl : AConstr,
  ) -> ((Meta, @engine.EvarMap), @kernel.Constr)? raise {
    let cl = aconstr_strip_outer_cast(cl)
    if cache.contains(cl.tuid) {
      // No need to traverse subterms
      None
    } else {
      cache.set(cl.tuid, ())
      let ans = {
        let is_closed = cl.data == 0
        let atyp = cl.atyp
        let clp = cl.proj
        if is_closed &&
          !@engine.is_evar(evd, clp) &&
          keyed(clp) &&
          unif_fast_head_check(evd, knd, clp) &&
          unif_fast_atyp_check(knd, atyp) {
          try {
            if is_keyed_unification() {
              let (f1, l1) = @engine.decompose_app_e(evd, op)
              let (f2, l2) = @engine.decompose_app_e(evd, clp)
              Some(
                (
                  unif_w_typed_unify_array(
                    metas, env, evd, flags, f1, l1, f2, l2,
                  ),
                  clp,
                ),
              )
            } else {
              Some(
                (
                  unif_w_typed_unify(
                    metas,
                    env,
                    evd,
                    CONV,
                    flags,
                    (op, opgnd),
                    (clp, Unknown),
                  ),
                  clp,
                ),
              )
            }
          } catch {
            ex if precatchable_exception(ex) => {
              if unsatisfiable_exception(ex) {
                bestexn.val = Some(ex)
              }
              None
            }
            ex => raise ex
          }
        } else {
          None
        }
      }
      match ans {
        Some(_) => ans
        None =>
          match cl.akind {
            ACast(_) =>
              abort("assertion failed (Unification.w_unify_to_subterm)") // just got stripped
            AApp(f, args) =>
              match knd {
                HeadInd | HeadSort =>
                  // If an application matches, then assuming
                  // well-typedness no longer application could match
                  match matchrec(f) {
                    Some(_) as ans => ans
                    None => {
                      for a in args {
                        match matchrec(a) {
                          Some(_) as ans => return ans
                          None => ()
                        }
                      }
                      None
                    }
                  }
                HeadProd | HeadOther => {
                  let n = args.length()
                  guard n > 0 else {
                    abort("assertion failed (Unification.w_unify_to_subterm)")
                  }
                  // [c1] has necessarily a product type here because it is
                  // applied to [c2]
                  let c1 = aconstr_mk_app(
                    table,
                    ATyProd,
                    f,
                    args[0:n - 1].to_owned(),
                  )
                  let c2 = args[n - 1]
                  match matchrec(c1) {
                    Some(_) as ans => ans
                    None => matchrec(c2)
                  }
                }
              }
            AOther(a) => {
              for x in a {
                match matchrec(x) {
                  Some(_) as ans => return ans
                  None => ()
                }
              }
              None
            }
          }
      }
    }
  }

  match matchrec(cl) {
    Some(ans) => ans
    None =>
      match bestexn.val {
        None => raise PretypeError(env, evd, NoOccurrenceFound(op, where_))
        Some(e) => raise e
      }
  }
}

///|
type UnifSubtermAll = @list.List[((Meta, @engine.EvarMap), @kernel.Constr)]

///|
/// [w_unify_to_subterm_all ~metas env evd ?flags (op, cl)]: tries to find
/// all instances of term [cl] in term [op].
fn unif_w_unify_to_subterm_all(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags : UnificationFlags,
  opcl : (@kernel.Constr, @kernel.Constr),
) -> @list.List[(Meta, @engine.EvarMap)] raise {
  let (op, cl) = opcl
  let return_ = (
    a : () -> ((Meta, @engine.EvarMap), @kernel.Constr) raise,
    b : UnifSubtermAll,
  ) => {
    let a = a()
    let (_, c) = a
    if b.any(x => @engine.eq_constr_e(x.0.1, c, x.1)) {
      b
    } else {
      b.prepend(a)
    }
  }
  let fail : (String, UnifSubtermAll) -> UnifSubtermAll raise = (str, _) => {
    @lib.user_err(@lib.str(str))
  }
  let bind = (
    f : (UnifSubtermAll) -> UnifSubtermAll raise,
    g : (UnifSubtermAll) -> UnifSubtermAll raise,
    a : UnifSubtermAll,
  ) => {
    let a1 = f(a) catch {
      ex if precatchable_exception(ex) => a
      ex => raise ex
    }
    g(a1) catch {
      ex if precatchable_exception(ex) => a1
      ex => raise ex
    }
  }
  let bind2 = (
    f : (UnifSubtermAll) -> UnifSubtermAll raise,
    g : (UnifSubtermAll) -> UnifSubtermAll raise,
  ) => (a : UnifSubtermAll) => bind(f, g, a)
  let bind_iter = (
    f : (@kernel.Constr) -> (UnifSubtermAll) -> UnifSubtermAll raise,
    a : Array[@kernel.Constr],
  ) => {
    let n = a.length()
    fn ffail(i : Int32) -> (UnifSubtermAll) -> UnifSubtermAll raise {
      if i == n {
        a => a
      } else {
        bind2(f(a[i]), ffail(i + 1))
      }
    }

    ffail(0)
  }
  let opgnd = if unif_occur_meta_or_undefined_evar(evd, op) {
    NotGround
  } else {
    Ground
  }
  fn matchrec(cl : @kernel.Constr) -> (UnifSubtermAll) -> UnifSubtermAll raise {
    let cl = @engine.strip_outer_cast(evd, cl)
    let mr = (c : @kernel.Constr) => matchrec(c)
    bind2(
      if @engine.Vars::closed0(evd, cl) {
        b => {
          return_(
            () => {
              (
                unif_w_typed_unify(
                  metas,
                  env,
                  evd,
                  CONV,
                  flags,
                  (op, opgnd),
                  (cl, Unknown),
                ),
                cl,
              )
            },
            b,
          )
        }
      } else {
        b => fail("Bound 1", b)
      },
      match @engine.kind(evd, cl) {
        App(f, args) => {
          let n = args.length()
          guard n > 0 else {
            abort("assertion failed (Unification.w_unify_to_subterm_all)")
          }
          let c1 = @engine.mk_app_e(f, args[0:n - 1].to_owned())
          let c2 = args[n - 1]
          bind2(matchrec(c1), matchrec(c2))
        }
        Case(_, _, _, _, _, c, lf) =>
          // does not search in the predicate
          bind2(matchrec(c), bind_iter(mr, lf.map(b => b.body)))
        Proj(_, _, c) => matchrec(c)
        LetIn(_, c1, _, c2) => bind2(matchrec(c1), matchrec(c2))
        Fix({ decl: { types, bodies, .. }, .. }) =>
          bind2(bind_iter(mr, types), bind_iter(mr, bodies))
        CoFix({ decl: { types, bodies, .. }, .. }) =>
          bind2(bind_iter(mr, types), bind_iter(mr, bodies))
        Prod(_, t, c) => bind2(matchrec(t), matchrec(c))
        Lambda(_, t, c) => bind2(matchrec(t), matchrec(c))
        Array(_, t, def, ty) =>
          bind2(bind2(bind_iter(mr, t), matchrec(def)), matchrec(ty))
        Cast(_) => b => fail("Match_subterm", b) // Is this expected?
        Rel(_)
        | Var(_)
        | Meta(_)
        | Evar(_)
        | Sort(_)
        | Const(_)
        | Ind(_)
        | Construct(_)
        | Int(_)
        | Float(_)
        | String(_) => b => fail("Match_subterm", b)
      },
    )
  }

  let res = matchrec(cl)(@list.List([]))
  match res {
    Empty => raise PretypeError(env, evd, NoOccurrenceFound(op, None))
    _ => res.map(x => x.0)
  }
}

///|
fn unif_w_unify_to_subterm_list(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags : UnificationFlags,
  hdmeta : Int32,
  oplist : @list.List[@kernel.Constr],
  t : @kernel.Constr,
) -> (Meta, @engine.EvarMap, @list.List[@kernel.Constr]) raise {
  let mut acc = (metas, evd, @list.List([]))
  for op in oplist.to_array().rev() {
    let (metas, evd, l) = acc
    let op = unif_whd_meta(metas, evd, op)
    if @engine.is_meta(evd, op) {
      if flags.allow_K_in_toplevel_higher_order_unification {
        acc = (metas, evd, l.prepend(op))
      } else {
        let hdname = metas.meta_name(hdmeta)
        let argname = metas.meta_name(
          @engine.dest_meta(evd, op) catch {
            _ => abort("Unification.w_unify_to_subterm_list: destMeta")
          },
        )
        error_abstraction_over_meta(env, evd, hdname, argname)
      }
    } else {
      let allow_K = flags.allow_K_in_toplevel_higher_order_unification
      let flags = if is_keyed_unification() ||
        @engine.occur_meta_or_existential(evd, op) {
        // This is up to delta for subterms w/o metas ...
        flags
      } else {
        // up to Nov 2014, unification was bypassed on evar/meta-free terms;
        // now it is called in a minimalistic way, at least to possibly
        // unify pre-existing non frozen evars of the goal or of the pattern
        unif_set_no_delta_flags(flags)
      }
      let table = aconstr_empty_table()
      let t1 = (
        @engine.strip_outer_cast(evd, op),
        table,
        aconstr_make(table, evd, t),
      )
      let ((metas1, evd1), cl) = try {
        if is_keyed_unification() {
          try {
            // First try finding a subterm w/o conversion on open terms
            let flags = unif_set_no_delta_open_flags(flags)
            unif_w_unify_to_subterm_table(metas, env, evd, None, flags, t1)
          } catch {
            e if @lib.CErrors::noncritical(e) =>
              // If this fails, try with full conversion
              unif_w_unify_to_subterm_table(metas, env, evd, None, flags, t1)
            e => raise e
          }
        } else {
          unif_w_unify_to_subterm_table(metas, env, evd, None, flags, t1)
        }
      } catch {
        // w_unify_to_subterm does not go through evars, so the next step,
        // which was already in <= 8.4, is needed at least for compatibility
        // of rewrite
        e if @lib.Loc::strip(e) is PretypeError(_, _, NoOccurrenceFound(_)) &&
          (allow_K || @engine.dependent(evd, op, t)) => ((metas, evd), op)
        e => raise e
      }
      if !allow_K &&
        // ensure we found a different instance
        l.any(op => @engine.eq_constr_e(evd1, op, cl)) {
        let hdname = metas1.meta_name(hdmeta)
        error_non_linear_unification(env, evd, hdname, cl)
      } else {
        acc = (metas1, evd1, l.prepend(cl))
      }
    }
  }
  acc
}

///|
fn unif_second_order_abstraction(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags : UnificationFlags,
  typ : @kernel.Constr,
  poplist : (Int32, @list.List[@kernel.Constr]),
) -> (Meta, @engine.EvarMap) raise {
  let (p, oplist) = poplist
  // Remove delta when looking for a subterm
  let flags = { ..flags, core_unify_flags: flags.subterm_unify_flags, }
  let (metas, evd1, cllist) = unif_w_unify_to_subterm_list(
    metas, env, evd, flags, p, oplist, typ,
  )
  let typp = metas.meta_type(env, evd1, p)
  let (evd1, (pred, predtyp)) = abstract_list_all(env, evd1, typp, typ, cllist)
  match infer_conv(pb=CUMUL, env, evd1, predtyp, typp) {
    None =>
      error_wrong_abstraction_type(
        env,
        evd1,
        metas.meta_name(p),
        pred,
        typp,
        predtyp,
      )
    Some(evd1) =>
      unif_w_merge(env, false, flags.merge_unify_flags, {
        subst_sigma: evd1,
        subst_metas: @list.List([(p, pred, (Conv, TypeProcessed))]),
        subst_evars: @list.List([]),
        subst_metam: metas,
      })
  }
}

///|
fn unif_second_order_dependent_abstraction(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags : UnificationFlags,
  typ : @kernel.Constr,
  poplist : (Int32, @list.List[@kernel.Constr]),
) -> (Meta, @engine.EvarMap) raise {
  let (p, oplist) = poplist
  let typp = metas.meta_type(env, evd, p)
  let (evd, pred) = unif_abstract_list_all_with_dependencies(
    env, evd, typp, typ, oplist,
  )
  unif_w_merge(env, false, flags.merge_unify_flags, {
    subst_sigma: evd,
    subst_metas: @list.List([(p, pred, (Conv, TypeProcessed))]),
    subst_evars: @list.List([]),
    subst_metam: metas,
  })
}

///|
fn unif_second_order_abstraction_algo(
  dep : Bool,
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags : UnificationFlags,
  typ : @kernel.Constr,
  poplist : (Int32, @list.List[@kernel.Constr]),
) -> (Meta, @engine.EvarMap) raise {
  if dep {
    unif_second_order_dependent_abstraction(
      metas, env, evd, flags, typ, poplist,
    )
  } else {
    unif_second_order_abstraction(metas, env, evd, flags, typ, poplist)
  }
}

///|
fn unif_w_unify2(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags : UnificationFlags,
  dep : Bool,
  _cv_pb : @kernel.ConvPb,
  ty1 : @kernel.Constr,
  ty2 : @kernel.Constr,
) -> (Meta, @engine.EvarMap) raise {
  let mh = metas.meta_handler()
  let (c1, oplist1) = whd_nored_stack(env, evd, ty1, metas=mh)
  let (c2, oplist2) = whd_nored_stack(env, evd, ty2, metas=mh)
  match (@engine.kind(evd, c1), @engine.kind(evd, c2)) {
    (Meta(p1), _) =>
      // Find the predicate
      unif_second_order_abstraction_algo(
        dep,
        metas,
        env,
        evd,
        flags,
        ty2,
        (p1, oplist1),
      )
    (_, Meta(p2)) =>
      // Find the predicate
      unif_second_order_abstraction_algo(
        dep,
        metas,
        env,
        evd,
        flags,
        ty1,
        (p2, oplist2),
      )
    _ => @lib.user_err(@lib.str("w_unify2"))
  }
}

///|
/// The unique unification algorithm works like this: if the pattern is
/// flexible, and the goal has a lambda-abstraction at the head, then we do
/// a first-order unification. If the pattern is not flexible, then we do a
/// first-order unification, too. If the pattern is flexible, and the goal
/// doesn't have a lambda-abstraction head, then we second-order
/// unification.
fn unif_w_unify(
  metas : Meta,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cv_pb : @kernel.ConvPb,
  flags : UnificationFlags,
  ty1 : @kernel.Constr,
  ty2 : @kernel.Constr,
) -> (Meta, @engine.EvarMap) raise {
  let mh = metas.meta_handler()
  let (hd1, l1) = @engine.decompose_app_e(
    evd,
    whd_nored(env, evd, ty1, metas=mh),
  )
  let (hd2, l2) = @engine.decompose_app_e(
    evd,
    whd_nored(env, evd, ty2, metas=mh),
  )
  let is_empty1 = l1.is_empty()
  let is_empty2 = l2.is_empty()
  match
    (@engine.kind(evd, hd1), !is_empty1, @engine.kind(evd, hd2), !is_empty2) {
    // Pattern case
    (Meta(_), true, Lambda(_), _) | (Lambda(_), _, Meta(_), true) if l1.length() ==
      l2.length() =>
      unif_w_typed_unify_array(metas, env, evd, flags, hd1, l1, hd2, l2) catch {
        ex if precatchable_exception(ex) =>
          unif_w_unify2(metas, env, evd, flags, false, cv_pb, ty1, ty2)
        ex => raise ex
      }
    // Second order case
    (Meta(_), true, _, _) | (_, _, Meta(_), true) =>
      unif_w_unify2(metas, env, evd, flags, false, cv_pb, ty1, ty2) catch {
        ex =>
          if @lib.Loc::strip(ex) is PretypeError(_, _, NoOccurrenceFound(_)) {
            raise ex
          } else if precatchable_exception(ex) {
            unif_w_typed_unify_array(metas, env, evd, flags, hd1, l1, hd2, l2) catch {
              ex1 if precatchable_exception(ex1) =>
                // Last chance, use pattern-matching with typed dependencies
                // (done late for compatibility)
                unif_w_unify2(metas, env, evd, flags, true, cv_pb, ty1, ty2) catch {
                  ex2 if precatchable_exception(ex2) => raise ex
                  ex2 => raise ex2
                }
              ex1 => raise ex1
            }
          } else {
            raise ex
          }
      }
    // General case: try first order
    _ =>
      unif_w_typed_unify(
        metas,
        env,
        evd,
        cv_pb,
        flags,
        (ty1, Unknown),
        (ty2, Unknown),
      )
  }
}

///|
/// [w_unify ?metas env evd cv_pb ?flags ty1 ty2]: the "unique" unification
/// function.
pub fn w_unify(
  metas~ : Meta = Meta::empty(),
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cv_pb : @kernel.ConvPb,
  flags~ : UnificationFlags = default_unify_flags(),
  ty1 : @kernel.Constr,
  ty2 : @kernel.Constr,
) -> (Meta, @engine.EvarMap) raise {
  unif_w_unify(metas, env, evd, cv_pb, flags, ty1, ty2)
}

///|
/// [w_unify_to_subterm ?metas env evd ?where ?flags (c, t)]: unification of
/// [c] with a subterm of [t]. Constraints are added to the evar map and the
/// matched subterm of [t] is also returned.
pub fn w_unify_to_subterm(
  metas~ : Meta = Meta::empty(),
  env : @kernel.Env,
  evd : @engine.EvarMap,
  where_? : String,
  flags~ : UnificationFlags = default_unify_flags(),
  ct : (@kernel.Constr, @kernel.Constr),
) -> ((Meta, @engine.EvarMap), @kernel.Constr) raise {
  let (c, t) = ct
  let table = aconstr_empty_table()
  unif_w_unify_to_subterm_table(
    metas,
    env,
    evd,
    where_,
    flags,
    (c, table, aconstr_make(table, evd, t)),
  )
}

///|
/// [w_unify_to_subterm_all ?metas env evd ?flags (op, cl)]
pub fn w_unify_to_subterm_all(
  metas~ : Meta = Meta::empty(),
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags~ : UnificationFlags = default_unify_flags(),
  arg : (@kernel.Constr, @kernel.Constr),
) -> @list.List[(Meta, @engine.EvarMap)] raise {
  unif_w_unify_to_subterm_all(metas, env, evd, flags, arg)
}

///|
/// [w_coerce_to_type ?metas env evd c ctyp typ]: tries to coerce [c] of
/// type [ctyp] so that its gets type [typ]; [typ] may contain metavariables.
pub fn w_coerce_to_type(
  metas~ : Meta = Meta::empty(),
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
  cty : @kernel.Constr,
  mvty : @kernel.Constr,
) -> (@engine.EvarMap, Meta, @kernel.Constr) raise {
  unif_w_coerce_to_type(metas, env, evd, c, cty, mvty)
}
