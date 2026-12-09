// Port of pretyping/reductionops.ml: partial — completed in stage 2.
//
// Only what the stage-1 files need is ported here.
//
// Deviations:
// * [whd_all] is implemented with the closure machine
//   ([clos_whd_flags red_all]) instead of the Reductionops stack machine;
//   both compute a weak-head normal form for the same reduction flags (the
//   result may differ syntactically on stuck fixpoints/cofixpoints, which
//   the stack machine leaves partially unfolded). The physical-equality
//   fast path of [red_of_state_red] is kept.
// * [whd_beta] is the faithful stack machine of [local_whd_state_gen
//   RedFlags.beta] (only the beta-relevant cases are reachable with those
//   flags: zeta, match, fix and cofix reductions are disabled).
// * [clos_norm_flags] does not convert closure-machine anomalies into the
//   "Tried to normalize ill-typed term" user error: the kernel closure
//   machine reports invariant violations with (uncatchable) [abort].
// * [is_fconv]: the kernel conversion does not raise (kernel anomalies are
//   [abort]s), so [AnomalyInConversion] is never raised by this port; the
//   suberror is kept for [Pretype_errors.precatchable_exception].
// * [sort_of_arity] / [dest_arity] / [splay_arity] use the kernel
//   reduction with the evar map's handler.

///|
/// [AnomalyInConversion]
pub(all) suberror AnomalyInConversion {
  AnomalyInConversion(Error)
}

///|
fn init {
  @lib.CErrors::register_handler(e => match e {
    AnomalyInConversion(e) =>
      Some(
        @lib.str("Conversion test raised an anomaly:") +
        @lib.spc() +
        @lib.CErrors::print(e),
      )
    _ => None
  })
}

///|
/// [clos_norm_flags flgs env sigma t]
pub fn clos_norm_flags(
  flgs : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.norm_term(
    @engine.create_clos_infos(env, sigma, flgs),
    @kernel.create_tab(),
    { subs: @kernel.subs_id(0), univs: @kernel.empty_instance },
    t,
  )
}

///|
/// [clos_whd_flags flgs env sigma t]
pub fn clos_whd_flags(
  flgs : @kernel.Reds,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  @kernel.whd_val(
    @engine.create_clos_infos(env, sigma, flgs),
    @kernel.create_tab(),
    @kernel.inject(t),
  )
}

///|
/// [nf_beta]
pub fn nf_beta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  clos_norm_flags(@kernel.red_beta, env, sigma, t)
}

///|
/// [nf_betaiotazeta]
pub fn nf_betaiotazeta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  clos_norm_flags(@kernel.red_betaiotazeta, env, sigma, t)
}

///|
/// [nf_all]
pub fn nf_all(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  clos_norm_flags(@kernel.red_all, env, sigma, t)
}

///|
fn is_whnf_constr(delta : Bool, c : @kernel.Constr) -> Bool {
  match c {
    Const(_) | Var(_) => !delta
    Construct(_) | Ind(_) | Int(_) | Float(_) | String(_) | Sort(_) | Prod(_) =>
      true
    App(h, _) => is_whnf_constr(delta, h)
    _ => false
  }
}

///|
/// [whd_all env sigma c] (see the header for the implementation).
pub fn whd_all(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  if is_whnf_constr(true, c) {
    c
  } else {
    clos_whd_flags(@kernel.red_all, env, sigma, c)
  }
}

///|
/// Stack items of the Reductionops stack machine reachable with the beta
/// flags.
priv enum BetaStackItem {
  SApp(@kernel.Constr)
  SCase(
    @kernel.CaseInfo,
    @kernel.Instance,
    Array[@kernel.Constr],
    @kernel.CaseReturn,
    @kernel.CaseInvert,
    Array[@kernel.CaseBranch]
  )
  SProj(@kernel.Projection, @kernel.Relevance)
  SFix(@kernel.Fixpoint, @list.List[@kernel.Constr])
}

///|
fn beta_stack_zip(
  x : @kernel.Constr,
  stack : @list.List[BetaStackItem],
) -> @kernel.Constr {
  let mut x = x
  let mut stack = stack
  while true {
    match stack {
      Empty => break
      More(SApp(_), tail=_) => {
        let args = []
        while stack is More(SApp(a), tail=rest) {
          args.push(a)
          stack = rest
        }
        x = @engine.mk_app_e(x, args)
      }
      More(SCase(ci, u, pms, p, iv, br), tail=rest) => {
        x = Case(ci, u, pms, p, iv, x, br)
        stack = rest
      }
      More(SProj(p, r), tail=rest) => {
        x = Proj(p, r, x)
        stack = rest
      }
      More(SFix(f, bef), tail=rest) => {
        let args = bef.to_array()
        args.push(x)
        x = @engine.mk_app_e(Fix(f), args)
        stack = rest
      }
    }
  }
  x
}

///|
/// [Stack.strip_n_app n stack]
fn beta_strip_n_app(
  n : Int,
  stack : @list.List[BetaStackItem],
) -> (@list.List[@kernel.Constr], @kernel.Constr, @list.List[BetaStackItem])? {
  let bef = []
  let mut s = stack
  for _ in 0..<n {
    match s {
      More(SApp(a), tail=rest) => {
        bef.push(a)
        s = rest
      }
      _ => return None
    }
  }
  match s {
    More(SApp(a), tail=rest) => Some((@list.List(bef), a, rest))
    _ => None
  }
}

///|
/// [whd_beta env sigma c]: [local_whd_state_gen RedFlags.beta] zipped.
pub fn whd_beta(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  if is_whnf_constr(false, c) {
    return c
  }
  let flags = @kernel.red_beta
  let mut x = c
  let mut stack : @list.List[BetaStackItem] = @list.List([])
  while true {
    let c0 = @engine.kind(sigma, x)
    match c0 {
      Cast(c, _, _) => x = c
      App(f, cl) => {
        for i = cl.length() - 1; i >= 0; i = i - 1 {
          stack = stack.prepend(SApp(cl[i]))
        }
        x = f
      }
      Lambda(_, _, body) =>
        match stack {
          More(SApp(a), tail=m) => {
            // [apply_subst [a] sigma c m]: substitute successive lambdas
            let env = [a]
            let mut body = body
            let mut m = m
            while true {
              match (@engine.kind(sigma, body), m) {
                (Lambda(_, _, b), More(SApp(a2), tail=m2)) => {
                  env.push(a2)
                  body = b
                  m = m2
                }
                _ => break
              }
            }
            env.rev_in_place()
            x = @kernel.substl(env, body)
            stack = m
          }
          _ => break
        }
      Proj(p, r, c) if flags.red_projection(p) => {
        stack = stack.prepend(SProj(p, r))
        x = c
      }
      Case(ci, u, pms, p, iv, d, lf) => {
        stack = stack.prepend(SCase(ci, u, pms, p, iv, lf))
        x = d
      }
      Fix(f) =>
        match beta_strip_n_app(f.recindxs[f.index], stack) {
          None => break
          Some((bef, arg, s2)) => {
            stack = s2.prepend(SFix(f, bef))
            x = arg
          }
        }
      _ => {
        x = c0
        break
      }
    }
  }
  beta_stack_zip(x, stack)
}

///|
/// [dest_arity env sigma c]
pub fn dest_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Sort) raise @kernel.NotArity {
  env.dest_arity(evars=sigma.evar_handler(), c)
}

///|
/// [sort_of_arity env sigma c]
pub fn sort_of_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Sort raise @kernel.NotArity {
  dest_arity(env, sigma, c).1
}

///|
/// [CheckUnivs.checked_universes] on evar maps.
fn checked_universes_evd() -> @kernel.UniverseCompare[@engine.EvarMap, Unit] {
  let check_cumul_contraints = (
    sigma : @engine.EvarMap,
    cst : (
      @sorted_set.SortedSet[(@kernel.Quality, @kernel.Quality)],
      @sorted_set.SortedSet[@kernel.UnivConstraint],
    ),
  ) => sigma.check_univ_constraints(cst.1) &&
    sigma.check_quality_constraints(cst.0.to_array())
  {
    compare_sorts: (pb, s0, s1, univs) => {
      let ok = match pb {
        CUMUL => univs.check_leq(s0, s1)
        CONV => univs.check_eq(s0, s1)
      }
      if ok {
        Ok(univs)
      } else {
        Err(None)
      }
    },
    compare_instances: (_, u, u2, univs) => {
      let cst = @kernel.enforce_eq_instances(u, u2, (
        @sorted_set.SortedSet::empty(),
        @sorted_set.SortedSet::empty(),
      ))
      if check_cumul_contraints(univs, cst) {
        Ok(univs)
      } else {
        Err(None)
      }
    },
    compare_cumul_instances: (pb, variance, u1, u2, univs) => {
      let cst = @kernel.get_cumulativity_constraints(pb, variance, u1, u2)
      if check_cumul_contraints(univs, cst) {
        Ok(univs)
      } else {
        Err(None)
      }
    },
  }
}

///|
/// [is_fconv ?reds pb env sigma t1 t2]
pub fn is_fconv(
  reds? : @kernel.TransparentState = @kernel.transparent_state_full,
  pb : @kernel.ConvPb,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool {
  let univs = sigma.universes()
  let b = match pb {
    CUMUL => @kernel.leq_constr_univs(univs, t1, t2)
    CONV => @kernel.eq_constr_univs(univs, t1, t2)
  }
  if b {
    true
  } else {
    let evars = sigma.evar_handler()
    let env = env.set_universes(sigma.universes())
    let r = @kernel.generic_conv(
      pb,
      l2r=false,
      reds,
      env,
      evars~,
      sigma,
      checked_universes_evd(),
      t1,
      t2,
    )
    match r {
      Ok(_) => true
      Err(None) => false
      Err(Some(_)) => abort("Empty.abort: Reductionops.is_fconv")
    }
  }
}

///|
/// [is_conv]
pub fn is_conv(
  reds? : @kernel.TransparentState = @kernel.transparent_state_full,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> Bool {
  is_fconv(reds~, CONV, env, sigma, x, y)
}

///|
/// [is_conv_leq]
pub fn is_conv_leq(
  reds? : @kernel.TransparentState = @kernel.transparent_state_full,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> Bool {
  is_fconv(reds~, CUMUL, env, sigma, x, y)
}
