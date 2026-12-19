// Port of tactics/rewrite.ml, third part (lines 1294-1872 of the OCaml
// file): the congruence strategy [subterm], [transitivity] of rewrite
// steps and the [Strategies] module of rewriting strategies. The type
// definitions are in rewrite.mbt; the entry points (setoid_rewrite,
// rewrite_strat, general_s_rewrite, setoid_reflexivity, ...) are in
// rewrite_part4.mbt.
//
// Names:
// * [subterm] and [transitivity] are private upstream: [rew2_subterm],
//   [rew2_transitivity] ([transitivity] is Tactics' tactic here).
// * [Rewrite.Strategies] is the namespace [Strategies] (a struct without
//   fields) with static functions; the strategy values of OCaml ([fail],
//   [id], [refl]) are functions of no argument. The private helpers of the
//   module ([check_interrupt], [make_tactic_goal], [extract_proof],
//   [inj_open], [run_fold_in]) are [rew2_*] functions.
// * [Strategies.tactic_call]'s labelled closure arguments [~env ~carrier
//   ~lhs ~rel] are positional (MoonBit closure types have no labels).
//
// Deviations:
// * ['a pure_strategy] closures cannot be error-polymorphic (they are
//   stored in a record): they raise any [Error], as OCaml strategies may
//   raise any exception.
// * The [lazy] dependency array of [subterm] is computed on first use
//   through a mutable cell.
// * [Not_found] from [fold_match] is [@library.NotFound] (see rewrite.mbt).
// * [Control.check_for_interrupt] is [@lib.Control::check_for_interrupt].

///|
/// [subterm all flags s]: congruence strategy, applying [s] to the
/// immediate subterms of the term (all of them if [all], otherwise the
/// first one where [s] succeeds or is the identity).
fn[A] rew2_subterm(
  all : Bool,
  flags : RewriteFlags,
  s : PureStrategy[A],
) -> PureStrategy[A] {
  let aux = (input : StrategyInput[A]) => {
    let state = input.state
    let env = input.env
    let ext_ctx = input.ext_ctx
    let unfresh = input.unfresh
    let t = input.term1
    let ty = input.ty1
    let (prop, cstr) = input.cstr
    let evars = input.evars
    let cstr2 : (@kernel.Constr, @kernel.Constr?)? = match cstr {
      None => None
      Some(c) => Some((ty, Some(c)))
    }
    match @engine.kind(rew_goalevars(evars), t) {
      App(m, args) => {
        let deps_cell : Ref[Array[Bool]?] = Ref(None)
        let force_deps = () => {
          match deps_cell.val {
            Some(d) => d
            None => {
              let d = rew_dependent_arguments(
                env,
                rew_goalevars(evars),
                m,
                args,
              )
              deps_cell.val = Some(d)
              d
            }
          }
        }
        let rewrite_args = (state : A, success : Bool?) => {
          let mut state = state
          let mut acc : @list.List[RewriteResultInfo?] = @list.List([])
          let mut evars1 = evars
          let mut progress = success
          for i, arg in args {
            if progress is Some(_) && !all {
              acc = acc.prepend(None)
            } else {
              let (evars2, argty) = rew_get_type_of_refresh(env, evars1, arg)
              let (state2, res) = (s.strategy)({
                state,
                env,
                ext_ctx,
                unfresh,
                term1: arg,
                ty1: argty,
                cstr: (prop, None),
                evars: evars2,
              })
              state = state2
              match res {
                Identity => {
                  if progress is None {
                    progress = Some(false)
                  }
                  acc = acc.prepend(None)
                  evars1 = evars2
                }
                Success(r) =>
                  if !rew_is_rew_cast(r.rew_prf) && force_deps()[i] {
                    acc = acc.prepend(None)
                    evars1 = evars2
                  } else {
                    acc = acc.prepend(Some(r))
                    evars1 = r.rew_evars
                    progress = Some(true)
                  }
                Fail => {
                  acc = acc.prepend(None)
                  evars1 = evars2
                }
              }
            }
          }
          let res : RewResult = match progress {
            None => RewResult::Fail
            Some(false) => RewResult::Identity
            Some(true) => {
              let args2 = acc.rev().to_array()
              if args2
                .iter()
                .any(a => {
                  match a {
                    None => false
                    Some(r) => !rew_is_rew_cast(r.rew_prf)
                  }
                }) {
                let (evars3, prf, _car, rel, c2) = rew_resolve_morphism(
                  env,
                  ext_ctx,
                  m,
                  args,
                  args2,
                  (prop, cstr2),
                  evars1,
                )
                RewResult::Success({
                  rew_car: ty,
                  rew_from: t,
                  rew_to: c2,
                  rew_prf: RewPrf(rel, prf),
                  rew_evars: evars3,
                })
              } else {
                let args3 = args.mapi((i, aorig) => {
                  match args2[i] {
                    None => aorig
                    Some(r) => r.rew_to
                  }
                })
                RewResult::Success({
                  rew_car: ty,
                  rew_from: t,
                  rew_to: @kernel.mk_app(m, args3),
                  rew_prf: RewCast(DEFAULTcast),
                  rew_evars: evars1,
                })
              }
            }
          }
          (state, res)
        }
        if flags.on_morphisms {
          let (evars0, mty0) = rew_get_type_of_refresh(env, evars, m)
          let argsl0 = @list.List(args)
          let lifted = if prop {
            PropGlobal::lift_cstr(env, ext_ctx, evars0, argsl0, m, mty0, None)
          } else {
            TypeGlobal::lift_cstr(env, ext_ctx, evars0, argsl0, m, mty0, None)
          }
          let (evars4, cstr4, m4, mty4, argsl4, args4) = match lifted {
            Some((evars4, cstr4, m4, mty4, args4)) =>
              (evars4, Some(cstr4), m4, mty4, args4, args4.to_array())
            None => (evars0, None, m, mty0, argsl0, args)
          }
          let (state, m2) = (s.strategy)({
            state,
            env,
            ext_ctx,
            unfresh,
            term1: m4,
            ty1: mty4,
            cstr: (prop, cstr4),
            evars: evars4,
          })
          match m2 {
            // Standard path, try rewrite on arguments
            Fail => rewrite_args(state, None)
            Identity => rewrite_args(state, Some(false))
            Success(r) => {
              // We rewrote the function and get a proof of pointwise rel
              // for the arguments. We just apply it.
              let prf = match r.rew_prf {
                RewPrf(rel, prf) => {
                  let prf = PrfFun(prf~, args=args4)
                  let rel = if prop {
                    PropGlobal::apply_pointwise(
                      env,
                      rew_goalevars(evars4),
                      rel,
                      argsl4,
                    )
                  } else {
                    TypeGlobal::apply_pointwise(
                      env,
                      rew_goalevars(evars4),
                      rel,
                      argsl4,
                    )
                  }
                  RewPrf(rel, prf)
                }
                x => x
              }
              let res : RewriteResultInfo = {
                rew_car: @pretyping.hnf_prod_appvect(
                  env,
                  rew_goalevars(evars4),
                  r.rew_car,
                  args4,
                ),
                rew_from: @kernel.mk_app(r.rew_from, args4),
                rew_to: @kernel.mk_app(r.rew_to, args4),
                rew_prf: prf,
                rew_evars: r.rew_evars,
              }
              let res : RewResult = match prf {
                RewPrf(rel, prf) =>
                  RewResult::Success(
                    rew_apply_constraint(
                      env,
                      res.rew_car,
                      rel,
                      prf,
                      (prop, cstr),
                      res,
                    ),
                  )
                _ => RewResult::Success(res)
              }
              (state, res)
            }
          }
        } else {
          rewrite_args(state, None)
        }
      }
      Proj(p, r, arg) => {
        let expanded = @pretyping.expand_projection(
          env,
          evars.0,
          p,
          arg,
          @list.List([]),
        )
        let (hd, args) = @engine.dest_app(evars.0, expanded) catch {
          _ => abort("Rewrite.subterm: destApp")
        }
        let arg = args[args.length() - 1]
        let (evars, argty) = rew_get_type_of_refresh(env, evars, arg)
        let input2 : StrategyInput[A] = {
          state,
          env,
          ext_ctx,
          unfresh,
          term1: arg,
          ty1: argty,
          cstr: (prop, None),
          evars,
        }
        let (state, res) = (s.strategy)(input2)
        let res : RewResult = match res {
          Fail => RewResult::Fail
          Identity => RewResult::Identity
          Success(res) => {
            let evars = res.rew_evars
            if rew_is_rew_cast(res.rew_prf) {
              RewResult::Success({
                rew_car: ty,
                rew_from: t,
                rew_to: @engine.mk_proj(p, r, res.rew_to),
                rew_prf: RewCast(DEFAULTcast),
                rew_evars: evars,
              })
            } else {
              let args2 : Array[RewriteResultInfo?] = Array::make(
                args.length(),
                None,
              )
              args2[args.length() - 1] = Some(res)
              let (evars, prf, _, rel, c2) = rew_resolve_morphism(
                env,
                ext_ctx,
                hd,
                args,
                args2,
                (prop, cstr2),
                evars,
              )
              let (_, args) = @engine.dest_app(rew_goalevars(evars), c2) catch {
                _ => abort("Rewrite.subterm: destApp")
              }
              RewResult::Success({
                rew_car: ty,
                rew_from: t,
                rew_to: @engine.mk_proj(p, r, args[args.length() - 1]),
                rew_prf: RewPrf(rel, prf),
                rew_evars: evars,
              })
            }
          }
        }
        (state, res)
      }
      Prod(n, x, b) if @engine.Vars::noccurn(rew_goalevars(evars), 1, b) => {
        let b = @engine.Vars::subst1(@engine.mk_prop, b)
        let (evars, tx) = rew_get_type_of_refresh(env, evars, x)
        let (evars, tb) = rew_get_type_of_refresh(env, evars, b)
        let ((evars2, mor), unfold) = if prop {
          PropGlobal::arrow_morphism(env, evars, n.name, tx, tb, x, b)
        } else {
          TypeGlobal::arrow_morphism(env, evars, n.name, tx, tb, x, b)
        }
        let (state, res) = (s.strategy)({
          state,
          env,
          ext_ctx,
          unfresh,
          term1: mor,
          ty1: ty,
          cstr: (prop, cstr),
          evars: evars2,
        })
        let res : RewResult = match res {
          Success(r) =>
            RewResult::Success({
              ..r,
              rew_to: unfold(rew_goalevars(r.rew_evars), r.rew_to),
            })
          Fail | Identity => res
        }
        (state, res)
      }
      Prod(n, dom, codom) => {
        let lam = @engine.mk_lambda(n, dom, codom)
        let ((evars2, app), unfold) = if @engine.eq_constr_e(
            evars.0,
            ty,
            @engine.mk_prop,
          ) {
          (
            rew_app_poly_check(env, evars, rew_rocq_all, [dom, lam]),
            (sigma : @engine.EvarMap, c : @kernel.Constr) => {
              TypeGlobal::unfold_all(n, sigma, c)
            },
          )
        } else {
          let forall = if prop {
            PropGlobal::rocq_forall
          } else {
            TypeGlobal::rocq_forall
          }
          (
            rew_app_poly_check(env, evars, forall, [dom, lam]),
            (sigma : @engine.EvarMap, c : @kernel.Constr) => {
              TypeGlobal::unfold_forall(n, sigma, c)
            },
          )
        }
        let (state, res) = (s.strategy)({
          state,
          env,
          ext_ctx,
          unfresh,
          term1: app,
          ty1: ty,
          cstr: (prop, cstr),
          evars: evars2,
        })
        let res : RewResult = match res {
          Success(r) =>
            RewResult::Success({
              ..r,
              rew_to: unfold(rew_goalevars(r.rew_evars), r.rew_to),
            })
          Fail | Identity => res
        }
        (state, res)
      }
      // TODO: real rewriting under binders: introduce x x' (H : R x x') and
      // rewrite with H at any occurrence of x. Ask for (R ==> R') for the
      // lambda. Formalize this. B. Barras' idea is to have a context of
      // relations, of length 1, with Σ for gluing dependent relations and
      // using projections to get them out.
      Lambda(n, t1, b) if flags.under_lambdas => {
        let (unfresh, n2) = {
          let id = match n.name {
            Anonymous => @engine.default_dependent_ident
            Name(id) => id
          }
          let id = fresh_id_in_env(unfresh, id, env)
          (unfresh.insert(id), { ..n, name: Name(id), })
        }
        let unfresh = match n2.name {
          Anonymous => unfresh
          Name(id) => unfresh.insert(id)
        }
        let env2 = @engine.push_rel(LocalAssum(n2, t1), env)
        let ext_ctx = @engine.push_rel_decl_to_named_context(
          env,
          rew_goalevars(evars),
          LocalAssum(n2, t1),
          ext_ctx,
        )
        let bty = @pretyping.get_type_of(env2, rew_goalevars(evars), b)
        let ucstr = if prop {
          PropGlobal::unlift_cstr(env, evars, cstr)
        } else {
          TypeGlobal::unlift_cstr(env, evars, cstr)
        }
        let (state, b2) = (s.strategy)({
          state,
          env: env2,
          ext_ctx,
          unfresh,
          term1: b,
          ty1: bty,
          cstr: (prop, ucstr),
          evars,
        })
        let res : RewResult = match b2 {
          Success(r) => {
            let r = match r.rew_prf {
              RewPrf(rel, prf) => {
                let (evars, rel) = if prop {
                  PropGlobal::pointwise_or_dep_relation(
                    env,
                    r.rew_evars,
                    n2.name,
                    t1,
                    r.rew_car,
                    rel,
                  )
                } else {
                  TypeGlobal::pointwise_or_dep_relation(
                    env,
                    r.rew_evars,
                    n2.name,
                    t1,
                    r.rew_car,
                    rel,
                  )
                }
                let prf = PrfLam(name=n2, dom=t1, prf~)
                { ..r, rew_prf: RewPrf(rel, prf), rew_evars: evars, }
              }
              _ => r
            }
            RewResult::Success({
              ..r,
              rew_car: @engine.mk_prod(n, t1, r.rew_car),
              rew_from: @engine.mk_lambda(n, t1, r.rew_from),
              rew_to: @engine.mk_lambda(n, t1, r.rew_to),
            })
          }
          Fail | Identity => b2
        }
        (state, res)
      }
      Case(_, _, _, p, _, _, _) => {
        let nas = p.names
        let pbody = p.body
        let scrutinee_indep = @engine.Vars::noccurn(
          rew_goalevars(evars),
          1,
          pbody,
        )
        let return_indep = @engine.Vars::noccur_between(
          rew_goalevars(evars),
          1,
          nas.length(),
          pbody,
        )
        let ec = @engine.expand_case_e(env, rew_goalevars(evars), t)
        let c = ec.scrutinee
        let brs = ec.branches
        let cty = @pretyping.get_type_of(env, rew_goalevars(evars), c)
        let (evars2, eqty) = rew_app_poly_sort(prop, env, evars, rew_rocq_eq, [
          cty,
        ])
        let cstr3 = Some(eqty)
        let (state, c2) = (s.strategy)({
          state,
          env,
          ext_ctx,
          unfresh,
          term1: c,
          ty1: cty,
          cstr: (prop, cstr3),
          evars: evars2,
        })
        let lifted_invert = rew2_map_invert_lift1(ec.invert)
        let (state, res) : (A, RewResult) = match c2 {
          Success(r) if scrutinee_indep || rew_is_rew_cast(r.rew_prf) => {
            let case_ = @engine.contract_case_e(env, rew_goalevars(evars), {
              ci: ec.ci,
              ret: @engine.Vars::lift(1, ec.ret),
              ret_relevance: ec.ret_relevance,
              invert: lifted_invert,
              scrutinee: @engine.mk_rel(1),
              branches: brs.map(br => @engine.Vars::lift(1, br)),
            })
            let res = rew_make_leibniz_proof(env, case_, ty, r)
            (state, RewResult::Success(rew_coerce(env, (prop, cstr), res)))
          }
          Success(_) => (state, RewResult::Fail)
          Fail | Identity =>
            if ec.ci.cstr_ndecls.iter().all(n => n == 0) {
              let (_evars3, eqty) = rew_app_poly_sort(
                prop,
                env,
                evars,
                rew_rocq_eq,
                [ty],
              )
              let cstr5 = Some(eqty)
              let mut state = state
              let mut found : RewriteResultInfo? = None
              let brs2 : Array[@kernel.Constr] = []
              for br in brs {
                if found is Some(_) {
                  brs2.push(@engine.Vars::lift(1, br))
                } else {
                  let (state2, res) = (s.strategy)({
                    state,
                    env,
                    ext_ctx,
                    unfresh,
                    term1: br,
                    ty1: ty,
                    cstr: (prop, cstr5),
                    evars,
                  })
                  state = state2
                  match res {
                    Success(r) => {
                      found = Some(r)
                      brs2.push(@engine.mk_rel(1))
                    }
                    Fail | Identity => brs2.push(@engine.Vars::lift(1, br))
                  }
                }
              }
              match found {
                Some(r) if return_indep || rew_is_rew_cast(r.rew_prf) => {
                  let ctxc = @engine.contract_case_e(
                    env,
                    rew_goalevars(evars),
                    {
                      ci: ec.ci,
                      ret: @engine.Vars::lift(1, ec.ret),
                      ret_relevance: ec.ret_relevance,
                      invert: lifted_invert,
                      scrutinee: @engine.Vars::lift(1, c),
                      branches: brs2,
                    },
                  )
                  (
                    state,
                    RewResult::Success(rew_make_leibniz_proof(env, ctxc, ty, r)),
                  )
                }
                Some(_) | None => (state, c2)
              }
            } else {
              let folded = Some(rew_fold_match(env, rew_goalevars(evars), t)) catch {
                @library.NotFound => None
                e => raise e
              }
              match folded {
                None => (state, c2)
                Some((sigma, cst, t2)) => {
                  let (state, res) = (s.strategy)({
                    state,
                    env,
                    ext_ctx,
                    unfresh,
                    term1: t2,
                    ty1: ty,
                    cstr: (prop, cstr),
                    evars: (sigma, rew_cstrevars(evars)),
                  })
                  let res : RewResult = match res {
                    Success(prf) =>
                      RewResult::Success({
                        ..prf,
                        rew_from: t,
                        rew_to: rew_unfold_match(
                          env,
                          rew_goalevars(evars),
                          cst,
                          prf.rew_to,
                        ),
                      })
                    _ => c2
                  }
                  (state, res)
                }
              }
            }
        }
        let res : RewResult = match res {
          Success(r) => RewResult::Success(rew_coerce(env, (prop, cstr), r))
          Fail | Identity => res
        }
        (state, res)
      }
      _ => (state, RewResult::Fail)
    }
  }
  { strategy: aux, }
}

///|
/// [map_invert (lift 1) iv]
fn rew2_map_invert_lift1(iv : @kernel.CaseInvert) -> @kernel.CaseInvert {
  match iv {
    NoInvert => NoInvert
    CaseInvert(a) => CaseInvert(a.map(c => @engine.Vars::lift(1, c)))
  }
}

///|
/// [transitivity state env ext_ctx unfresh cstr res next]: requires
/// transitivity of the rewrite step, if not a reduction. Not
/// tail-recursive.
fn[A] rew2_transitivity(
  state : A,
  env : @kernel.Env,
  ext_ctx : @engine.ExtNamedContext,
  unfresh : @sorted_set.SortedSet[String],
  cstr : (Bool, @kernel.Constr?),
  res : RewriteResultInfo,
  next : PureStrategy[A],
) -> (A, RewResult) raise {
  let cstr = match cstr {
    (_, Some(_)) => cstr
    (prop, None) => (prop, rew_get_opt_rew_rel(res.rew_prf))
  }
  let (state, nextres) = (next.strategy)({
    state,
    env,
    ext_ctx,
    unfresh,
    cstr,
    term1: res.rew_to,
    ty1: res.rew_car,
    evars: res.rew_evars,
  })
  let res : RewResult = match nextres {
    Fail => RewResult::Fail
    Identity => RewResult::Success(res)
    Success(res2) =>
      match res.rew_prf {
        RewCast(_) => RewResult::Success({ ..res2, rew_from: res.rew_from, })
        RewPrf(rew_rel, rew_prf) =>
          match res2.rew_prf {
            RewCast(_) => RewResult::Success({ ..res, rew_to: res2.rew_to, })
            RewPrf(res2_rel, res2_prf) => {
              let prf = PrfTrans(
                car=res.rew_car,
                rel=rew_rel,
                lft=res.rew_from,
                mid=res2.rew_from,
                rgt=res2.rew_to,
                fst=rew_prf,
                snd=res2_prf,
              )
              RewResult::Success({
                ..res2,
                rew_from: res.rew_from,
                rew_prf: RewPrf(res2_rel, prf),
              })
            }
          }
      }
  }
  (state, res)
}

// Rewriting strategies.
//
// Inspired by ELAN's rewriting strategies:
// http://citeseerx.ist.psu.edu/viewdoc/summary?doi=10.1.1.21.4049

///|
/// [Rewrite.Strategies]
pub(all) struct Strategies {}

///|
/// [Strategies.fail]
pub fn[A] Strategies::fail() -> PureStrategy[A] {
  { strategy: input => (input.state, RewResult::Fail), }
}

///|
/// [Strategies.id]
pub fn[A] Strategies::id() -> PureStrategy[A] {
  { strategy: input => (input.state, RewResult::Identity), }
}

///|
/// [Strategies.refl]
pub fn[A] Strategies::refl() -> PureStrategy[A] {
  {
    strategy: input => {
      let state = input.state
      let env = input.env
      let ext_ctx = input.ext_ctx
      let t = input.term1
      let ty = input.ty1
      let (prop, cstr) = input.cstr
      let evars = input.evars
      let (evars, rel) = match cstr {
        None => {
          let (evars, rty) = if prop {
            PropGlobal::mk_relation(env, evars, ty)
          } else {
            TypeGlobal::mk_relation(env, evars, ty)
          }
          rew_new_cstr_evar(evars, ext_ctx, rty)
        }
        Some(r) => (evars, r)
      }
      let prf = PrfProperProxy(car=ty, rel~, trm=t)
      let res = RewResult::Success({
        rew_car: ty,
        rew_from: t,
        rew_to: t,
        rew_prf: RewPrf(rel, prf),
        rew_evars: evars,
      })
      (state, res)
    },
  }
}

///|
/// [Strategies.progress s]
pub fn[A] Strategies::progress(s : PureStrategy[A]) -> PureStrategy[A] {
  {
    strategy: input => {
      let (state, res) = (s.strategy)(input)
      match res {
        Fail => (state, RewResult::Fail)
        Identity => (state, RewResult::Fail)
        Success(r) => (state, RewResult::Success(r))
      }
    },
  }
}

///|
/// [Strategies.seq first snd]
pub fn[A] Strategies::seq(
  first : PureStrategy[A],
  snd : PureStrategy[A],
) -> PureStrategy[A] {
  {
    strategy: input => {
      let (state, res) = (first.strategy)(input)
      match res {
        Fail => (state, RewResult::Fail)
        Identity => (snd.strategy)({ ..input, state, })
        Success(res) =>
          rew2_transitivity(
            state,
            input.env,
            input.ext_ctx,
            input.unfresh,
            input.cstr,
            res,
            snd,
          )
      }
    },
  }
}

///|
/// [Strategies.seqs strs]
pub fn[A] Strategies::seqs(
  strs : @list.List[PureStrategy[A]],
) -> PureStrategy[A] {
  strs.fold(init=Strategies::id(), (acc, s) => Strategies::seq(acc, s))
}

///|
/// [Strategies.choice fst snd]
pub fn[A] Strategies::choice(
  fst : PureStrategy[A],
  snd : PureStrategy[A],
) -> PureStrategy[A] {
  {
    strategy: input => {
      let (state, res) = (fst.strategy)(input)
      match res {
        Fail => (snd.strategy)({ ..input, state, })
        Identity | Success(_) => (state, res)
      }
    },
  }
}

///|
/// [Strategies.choices strs]
pub fn[A] Strategies::choices(
  strs : @list.List[PureStrategy[A]],
) -> PureStrategy[A] {
  strs.fold(init=Strategies::fail(), (acc, s) => Strategies::choice(acc, s))
}

///|
/// [Strategies.try_ str]
pub fn[A] Strategies::try_(str : PureStrategy[A]) -> PureStrategy[A] {
  Strategies::choice(str, Strategies::id())
}

///|
/// [check_interrupt str input]
fn[A] rew2_check_interrupt(
  str : (StrategyInput[A]) -> (A, RewResult) raise,
  input : StrategyInput[A],
) -> (A, RewResult) raise {
  @lib.Control::check_for_interrupt()
  str(input)
}

///|
/// [Strategies.fix f]: the fixpoint of [f].
pub fn[A] Strategies::fix(
  f : (PureStrategy[A]) -> PureStrategy[A],
) -> PureStrategy[A] {
  let aux_ref : Ref[(StrategyInput[A]) -> (A, RewResult) raise] = Ref(_ => {
    abort("Rewrite.Strategies.fix: uninitialised")
  })
  let aux = (input : StrategyInput[A]) => {
    (f({ strategy: input => rew2_check_interrupt(aux_ref.val, input), }).strategy)(
      input,
    )
  }
  aux_ref.val = aux
  { strategy: aux, }
}

///|
/// [Strategies.fix_tac f]: the fixpoint of a strategy built by a tactic.
pub fn[A] Strategies::fix_tac(
  f : (PureStrategy[A]) -> @engine.Tactic[PureStrategy[A]] raise,
) -> @engine.Tactic[PureStrategy[A]] raise {
  let forward_def : Ref[(StrategyInput[A]) -> (A, RewResult) raise] = {
    // The error below happens if you do
    // [rewrite_strat (fix (fun s => rewrite_strat s None; s)) None]
    let err_msg = @lib.str(
      "Rewrite strategy fixed-point variables cannot be executed by \"rewrite_strat\" inside of fix.",
    )
    Ref(_ => @lib.CErrors::user_err(err_msg))
  }
  @engine.tcl_bind(
    f({ strategy: input => rew2_check_interrupt(forward_def.val, input), }),
    f => {
      forward_def.val = f.strategy
      @engine.tcl_unit(f)
    },
  )
}

///|
/// [Strategies.all_subterms s]
pub fn[A] Strategies::all_subterms(s : PureStrategy[A]) -> PureStrategy[A] {
  rew2_subterm(true, rew_default_flags, s)
}

///|
/// [Strategies.one_subterm s]
pub fn[A] Strategies::one_subterm(s : PureStrategy[A]) -> PureStrategy[A] {
  rew2_subterm(false, rew_default_flags, s)
}

///|
/// [Strategies.any s]
pub fn[A] Strategies::any(s : PureStrategy[A]) -> PureStrategy[A] {
  Strategies::fix(any => Strategies::try_(Strategies::seq(s, any)))
}

///|
/// [Strategies.repeat s]
pub fn[A] Strategies::repeat(s : PureStrategy[A]) -> PureStrategy[A] {
  Strategies::seq(s, Strategies::any(s))
}

///|
/// [Strategies.bottomup s]
pub fn[A] Strategies::bottomup(s : PureStrategy[A]) -> PureStrategy[A] {
  Strategies::fix(s2 => {
    Strategies::seq(
      Strategies::choice(Strategies::progress(Strategies::all_subterms(s2)), s),
      Strategies::try_(s2),
    )
  })
}

///|
/// [Strategies.topdown s]
pub fn[A] Strategies::topdown(s : PureStrategy[A]) -> PureStrategy[A] {
  Strategies::fix(s2 => {
    Strategies::seq(
      Strategies::choice(s, Strategies::progress(Strategies::all_subterms(s2))),
      Strategies::try_(s2),
    )
  })
}

///|
/// [Strategies.innermost s]
pub fn[A] Strategies::innermost(s : PureStrategy[A]) -> PureStrategy[A] {
  Strategies::fix(ins => Strategies::choice(Strategies::one_subterm(ins), s))
}

///|
/// [Strategies.outermost s]
pub fn[A] Strategies::outermost(s : PureStrategy[A]) -> PureStrategy[A] {
  Strategies::fix(out => Strategies::choice(s, Strategies::one_subterm(out)))
}

///|
/// [Strategies.one_lemma c l2r by occs]
pub fn Strategies::one_lemma(
  c : @proofs.DelayedOpenConstr,
  l2r : Bool,
  by : GlobGenericTactic?,
  occs : @pretyping.Occurrences,
) -> Strategy raise {
  rew_apply_lemma(l2r, rew_general_rewrite_unif_flags(), c, by, occs)
}

///|
/// [Strategies.lemmas cs]
pub fn Strategies::lemmas(
  cs : @list.List[(@proofs.DelayedOpenConstr, Bool, GlobGenericTactic?)],
) -> Strategy {
  cs.fold(init=Strategies::fail(), (tac, cl2rby) => {
    let (c, l2r, by) = cl2rby
    Strategies::choice(
      tac,
      rew_apply_lemma(l2r, rew_rewrite_unif_flags, c, by, AllOccurrences),
    )
  })
}

///|
/// [Strategies.matches p]
pub fn Strategies::matches(p : @pretyping.ConstrPattern) -> PureStrategy[Unit] {
  let strategy : (StrategyInput[Unit]) -> (Unit, RewResult) raise = input => {
    if @pretyping.is_matching(
        input.env,
        rew_goalevars(input.evars),
        p,
        input.term1,
      ) {
      (input.state, RewResult::Identity)
    } else {
      (input.state, RewResult::Fail)
    }
  }
  { strategy, }
}

///|
/// [make_tactic_goal env ext evars prop cstr carrier lhs]: produces the type
/// [existsT (R : relation carrier), R lhs ?rhs].
fn rew2_make_tactic_goal(
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  evars : Evars,
  prop : Bool,
  cstr : @kernel.Constr?,
  carrier : @kernel.Constr,
  lhs : @kernel.Constr,
) -> (Evars, @kernel.Constr, @kernel.Constr, @kernel.Constr) raise {
  let (evars, rhs) = rew_new_cstr_evar(evars, ext, carrier)
  let (evars, rev) = match cstr {
    Some(rel) => (evars, rel)
    None => {
      let (evars, rty) = if prop {
        PropGlobal::mk_relation(env, evars, carrier)
      } else {
        TypeGlobal::mk_relation(env, evars, carrier)
      }
      rew_new_cstr_evar(evars, ext, rty)
    }
  }
  (evars, rev, rhs, @engine.applist(rev, @list.List([lhs, rhs])))
}

///|
/// [extract_proof env sigma rel prf]
fn rew2_extract_proof(
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  rel : @kernel.Constr,
  prf : @kernel.Constr,
) -> RewriteProof {
  // TODO: handle properly the cast case, it currently loses evars
  RewPrf(rel, PrfExtern(prf))
}

///|
/// [Strategies.ltac1_tactic_call tac]
pub fn[A] Strategies::ltac1_tactic_call(
  tac : @engine.Tactic[Unit],
) -> PureStrategy[A] {
  let strategy = (input : StrategyInput[A]) => {
    let env = input.env
    let t = input.term1
    let ty = input.ty1
    let (prop, cstr) = input.cstr
    let (evars, rev, rhsev, goalty) = rew2_make_tactic_goal(
      env,
      input.ext_ctx,
      input.evars,
      prop,
      cstr,
      ty,
      t,
    )
    let (entry, pv) = @engine.proofview_init(
      rew_goalevars(evars),
      @list.List([(env, goalty)]),
    )
    let res = Some(
      @engine.apply(
        name="rewrite",
        poly=@engine.PolyFlags::default(),
        env,
        tac,
        pv,
      ),
    ) catch {
      e =>
        match @lib.Loc::strip(e) {
          @engine.TacticFailure(_) => None
          _ => raise e
        }
    }
    match res {
      None => (input.state, RewResult::Fail)
      Some((_, pv, _, _, _)) => {
        let sigma = @engine.proofview_return(pv)
        let prf = match @engine.partial_proof(entry, pv) {
          More(c, tail=Empty) => rew2_extract_proof(env, sigma, rev, c)
          _ => abort("Rewrite.Strategies.ltac1_tactic_call: assert false")
        }
        let rinfo : RewriteResultInfo = {
          rew_car: ty,
          rew_from: t,
          rew_to: rhsev,
          rew_prf: prf,
          rew_evars: (sigma, rew_cstrevars(evars)),
        }
        (input.state, RewResult::Success(rinfo))
      }
    }
  }
  { strategy, }
}

///|
/// [Strategies.tactic_call tac]: [tac env carrier lhs rel] computes the
/// result ([~env ~carrier ~lhs ~rel] upstream).
pub fn[A] Strategies::tactic_call(
  tac : (@kernel.Env, @kernel.Constr, @kernel.Constr, @kernel.Constr?) -> @engine.Tactic[
    RewriteResult,
  ],
) -> PureStrategy[A] {
  let strategy = (input : StrategyInput[A]) => {
    let env = input.env
    let t = input.term1
    let ty = input.ty1
    let (_, cstr) = input.cstr
    let evars = input.evars
    let sigma = rew_goalevars(evars)
    let (_entry, pv) = @engine.proofview_init(sigma, @list.List([]))
    let secenv = env.reset_with_named_context(
      @library.Global::named_context_val(),
    )
    let (res, pv, _, _, _) = @engine.apply(
      name="rewrite",
      poly=@engine.PolyFlags::default(),
      secenv,
      tac(env, ty, t, cstr),
      pv,
    )
    match res {
      RewriteResult::Identity => (input.state, RewResult::Identity)
      RewriteResult::Fail => (input.state, RewResult::Fail)
      RewriteResult::Success({ rew_to, rew_prf, rew_rel, }) => {
        let sigma = @engine.proofview_return(pv)
        let (sigma, _) = @pretyping.type_of(env, sigma, rew_rel)
        let sigma = @pretyping.check(env, sigma, rew_to, ty)
        let (sigma, prfty) = @pretyping.checked_appvect(env, sigma, rew_rel, [
          t, rew_to,
        ])
        let sigma = @pretyping.check(env, sigma, rew_prf, prfty)
        let rew_prf = rew2_extract_proof(env, sigma, rew_rel, rew_prf)
        let rinfo : RewriteResultInfo = {
          rew_car: ty,
          rew_from: t,
          rew_to,
          rew_prf,
          rew_evars: (sigma, rew_cstrevars(evars)),
        }
        (input.state, RewResult::Success(rinfo))
      }
    }
  }
  { strategy, }
}

///|
/// [inj_open hint]: the (freshly instantiated) lemma of a rewrite hint, as
/// a delayed open constr.
fn rew2_inj_open(hint : RewRule) -> @proofs.DelayedOpenConstr {
  (_env, sigma) => {
    let (ctx, lemma) = RewRule::rew_lemma(hint)
    // XXX suspicious: the other refreshings of hint instances (autorewrite,
    // hints, clenv) make the fresh levels flexible, not rigid
    let (sigma, subst) = sigma.fresh_sort_context_instance(
      rigid=@engine.univ_rigid,
      ctx,
    )
    let lemma = @engine.Vars::subst_univs_level_constr(
      subst,
      @engine.of_constr(lemma),
    )
    (sigma, lemma)
  }
}

///|
/// [Strategies.old_hints db]
pub fn Strategies::old_hints(db : String) -> Strategy raise {
  let rules = find_rewrites(db)
  Strategies::lemmas(
    rules.map(hint => {
      (rew2_inj_open(hint), RewRule::rew_l2r(hint), RewRule::rew_tac(hint))
    }),
  )
}

///|
/// [Strategies.hints db]
pub fn Strategies::hints(db : String) -> Strategy {
  {
    strategy: input => {
      let t = @engine.Unsafe::to_constr(input.term1)
      let rules = find_matches(input.env, db, t)
      let lemma = (hint : RewRule) => {
        (rew2_inj_open(hint), RewRule::rew_l2r(hint), RewRule::rew_tac(hint))
      }
      let lems = rules.map(lemma)
      (Strategies::lemmas(lems).strategy)(input)
    },
  }
}

///|
/// [Strategies.reduce r]
pub fn[A] Strategies::reduce(r : RedExpr) -> PureStrategy[A] {
  {
    strategy: input => {
      let state = input.state
      let env = input.env
      let t = input.term1
      let ty = input.ty1
      let evars = input.evars
      let (rfn, ckind) = reduction_of_red_expr(env, r)
      let sigma = rew_goalevars(evars)
      let (sigma, t2) = rfn(env, sigma, t)
      if @engine.eq_constr(env, sigma, t2, t) {
        (state, RewResult::Identity)
      } else {
        (
          state,
          RewResult::Success({
            rew_car: ty,
            rew_from: t,
            rew_to: t2,
            rew_prf: RewCast(ckind),
            rew_evars: (sigma, rew_cstrevars(evars)),
          }),
        )
      }
    },
  }
}

///|
/// [run_fold_in env evars c term typ]
fn rew2_run_fold_in(
  env : @kernel.Env,
  evars : Evars,
  c : @kernel.Constr,
  term : @kernel.Constr,
  typ : @kernel.Constr,
) -> RewResult raise {
  let unfolded = match @pretyping.red_product(env, rew_goalevars(evars), c) {
    None =>
      @lib.CErrors::user_err(@lib.str("fold: the term is not unfoldable!"))
    Some(c) => c
  }
  try {
    let (_, sigma) = @pretyping.w_unify(
      env,
      rew_goalevars(evars),
      CONV,
      flags=@pretyping.elim_flags(),
      unfolded,
      term,
    )
    let c2 = @pretyping.nf_evar(sigma, c)
    RewResult::Success({
      rew_car: typ,
      rew_from: term,
      rew_to: c2,
      rew_prf: RewCast(DEFAULTcast),
      rew_evars: (sigma, rew_cstrevars(evars)),
    })
  } catch {
    e => if @lib.CErrors::noncritical(e) { RewResult::Fail } else { raise e }
  }
}

///|
/// [Strategies.fold c]
pub fn[A] Strategies::fold(c : @kernel.Constr) -> PureStrategy[A] {
  {
    strategy: input => {
      (
        input.state,
        rew2_run_fold_in(input.env, input.evars, c, input.term1, input.ty1),
      )
    },
  }
}

///|
/// [Strategies.fold_glob c]
pub fn[A] Strategies::fold_glob(c : @pretyping.GlobConstr) -> PureStrategy[A] {
  {
    strategy: input => {
      let evars = input.evars
      let (sigma, c) = @pretyping.understand_tcc(
        input.env,
        rew_goalevars(evars),
        c,
      )
      (
        input.state,
        rew2_run_fold_in(
          input.env,
          (sigma, rew_cstrevars(evars)),
          c,
          input.term1,
          input.ty1,
        ),
      )
    },
  }
}

///|
/// [Strategies.with_env f]
pub fn Strategies::with_env(
  f : (@kernel.Env, @engine.EvarMap) -> (@engine.EvarMap, Strategy) raise,
) -> Strategy {
  {
    strategy: input => {
      let (sigma, s) = f(input.env, rew_goalevars(input.evars))
      (s.strategy)({ ..input, evars: (sigma, rew_cstrevars(input.evars)), })
    },
  }
}
