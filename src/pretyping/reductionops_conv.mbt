// Port of pretyping/reductionops.ml, second part: conversion
// ([is_conv], [infer_conv], [CheckUnivs], [Infer]), special-purpose
// reductions ([hnf_prod_app], [whd_decompose_*], arities) and the
// heuristic [whd_betaiota_deltazeta_for_iota_state].
//
// Deviations:
// * OCaml's [genconv] record holds a rank-2 polymorphic function; MoonBit
//   has no rank-2 types, so [Genconv] holds its two instantiations used by
//   [infer_conv_gen] (universe-problem state and evar-map state). The error
//   type of both states is [Error] (a universe inconsistency).
// * The evar-map universe state ([sigma_univ_state]) calls [Evd] functions
//   that may raise other errors than the ones it turns into results (OCaml
//   lets them escape [Conversion.generic_conv]); since the
//   [UniverseCompare] callbacks cannot raise, such an error is stored in a
//   cell, the conversion is stopped with [Err(None)] and the error is
//   re-raised after [generic_conv] returns.
// * [Reduction.NotArity] is [@kernel.NotArity] (read-only outside the
//   kernel: the raised value is obtained once from [Environ.dest_arity]); [Invalid_argument] of the
//   [whd_decompose_*_n*] functions is [InvalidArgument].

///|
/// [is_transparent e k]
pub fn is_transparent(e : @kernel.Env, k : EvaluableRef) -> Bool {
  match e.oracle().get_strategy(evaluable_to_kevaluable(k)) {
    Opaque => false
    _ => true
  }
}

///|
/// [conversion_test]
pub type ConversionTest = (@sorted_set.SortedSet[@kernel.UnivConstraint]) -> @sorted_set.SortedSet[
  @kernel.UnivConstraint,
]

// CheckUnivs ----------------------------------------------------------------

///|
fn check_cumul_contraints(
  sigma : @engine.EvarMap,
  cst : (
    @sorted_set.SortedSet[(@kernel.Quality, @kernel.Quality)],
    @sorted_set.SortedSet[@kernel.UnivConstraint],
  ),
) -> Bool {
  sigma.check_univ_constraints(cst.1) &&
  sigma.check_quality_constraints(cst.0.to_array())
}

///|
/// [CheckUnivs.checked_universes] (the error type is OCaml's [Empty.t]: no
/// error payload is ever produced).
fn check_univs_checked_universes() -> @kernel.UniverseCompare[
  @engine.EvarMap,
  Unit,
] {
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
      let cst = @kernel.enforce_eq_instances(
        u,
        u2,
        (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty()),
      )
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
/// [report_anomaly]: the conversion of ill-typed terms may raise anomalies
/// (see the comment of [AnomalyInConversion] upstream), which tactics catch
/// under this name.
fn[T] report_anomaly(e : Error) -> T raise {
  if @lib.CErrors::is_sync_anomaly(e) {
    raise AnomalyInConversion(e)
  } else {
    raise e
  }
}

///|
/// [is_fconv ?reds pb env sigma t1 t2]
pub fn is_fconv(
  reds~ : @kernel.TransparentState = @kernel.transparent_state_full,
  pb : @kernel.ConvPb,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool raise {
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
    let res = @kernel.generic_conv(
      pb,
      l2r=false,
      reds,
      env,
      evars~,
      sigma,
      check_univs_checked_universes(),
      t1,
      t2,
    ) catch {
      e => report_anomaly(e)
    }
    match res {
      Ok(_) => true
      Err(None) => false
      Err(Some(_)) => abort("Empty.abort: Reductionops.is_fconv")
    }
  }
}

///|
/// [is_conv ?reds env sigma x y]
pub fn is_conv(
  reds~ : @kernel.TransparentState = @kernel.transparent_state_full,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> Bool raise {
  is_fconv(reds~, CONV, env, sigma, x, y)
}

///|
/// [is_conv_leq ?reds env sigma x y]
pub fn is_conv_leq(
  reds~ : @kernel.TransparentState = @kernel.transparent_state_full,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> Bool raise {
  is_fconv(reds~, CUMUL, env, sigma, x, y)
}

///|
/// [is_conv_nounivs ?reds env sigma t1 t2]
pub fn is_conv_nounivs(
  reds~ : @kernel.TransparentState = @kernel.transparent_state_full,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool raise {
  if @engine.eq_constr_nounivs(sigma, t1, t2) {
    true
  } else {
    let evars = sigma.evar_handler()
    let env = env.set_universes(sigma.universes())
    let ignore_univs : @kernel.UniverseCompare[Unit, Unit] = {
      compare_sorts: (_, _, _, _) => Ok(()),
      compare_instances: (_, _, _, _) => Ok(()),
      compare_cumul_instances: (_, _, _, _, _) => Ok(()),
    }
    let res = @kernel.generic_conv(
      CONV,
      l2r=false,
      reds,
      env,
      evars~,
      (),
      ignore_univs,
      t1,
      t2,
    ) catch {
      e => report_anomaly(e)
    }
    match res {
      Ok(_) => true
      Err(None) => false
      Err(Some(_)) => abort("Empty.abort: Reductionops.is_conv_nounivs")
    }
  }
}

// Universe states for inference ---------------------------------------------

///|
/// [sigma_univ_state] (see the header: errors that OCaml lets escape are
/// stored in [pending]).
fn sigma_univ_state(
  pending : Ref[Error?],
) -> @kernel.UniverseCompare[@engine.EvarMap, Error] {
  {
    compare_sorts: (pb, s0, s1, sigma) => {
      // an escaping error stops the conversion at once in OCaml: keep the first
      if pending.val is Some(_) {
        return Err(None)
      }
      let r = try {
        match pb {
          CONV => sigma.set_eq_sort(s0, s1)
          CUMUL => sigma.set_leq_sort(s0, s1)
        }
      } catch {
        err =>
          if is_universe_error(err) {
            return Err(Some(err))
          } else {
            pending.val = Some(err)
            return Err(None)
          }
      }
      Ok(r)
    },
    compare_instances: (flex, i0, i1, sigma) => {
      // an escaping error stops the conversion at once in OCaml: keep the first
      if pending.val is Some(_) {
        return Err(None)
      }
      let r = sigma.set_eq_instances(flex~, i0, i1) catch {
        @engine.UniversesDiffer => return Err(None)
        err =>
          if is_universe_error(err) {
            return Err(Some(err))
          } else {
            pending.val = Some(err)
            return Err(None)
          }
      }
      Ok(r)
    },
    compare_cumul_instances: (cv_pb, variance, u1, u2, sigma) => {
      // an escaping error stops the conversion at once in OCaml: keep the first
      if pending.val is Some(_) {
        return Err(None)
      }
      let r = @engine.evarutil_compare_cumulative_instances(
        cv_pb, variance, u1, u2, sigma,
      ) catch {
        e => {
          pending.val = Some(e)
          return Err(None)
        }
      }
      match r {
        Ok(sigma) => Ok(sigma)
        Err(err) => {
          let e : Error = err
          Err(Some(e))
        }
      }
    },
  }
}

///|
/// [univproblem_univ_state]
fn univproblem_univ_state() -> @kernel.UniverseCompare[
  @engine.UnivProblemSet,
  Error,
] {
  {
    compare_sorts: (pb, s0, s1, uset) => {
      match pb {
        CONV => Ok(uset.add(UEq(s0, s1)))
        CUMUL => Ok(uset.add(ULe(s0, s1)))
      }
    },
    compare_instances: (flex, i0, i1, uset) => {
      Ok(@engine.enforce_eq_instances_univs(flex, i0, i1, uset))
    },
    compare_cumul_instances: (cv_pb, variance, u1, u2, uset) => {
      Ok(@engine.compare_cumulative_instances(cv_pb, variance, u1, u2, uset))
    },
  }
}

///|
/// [genconv]: a conversion function parametrised by the universe state;
/// see the header for its two instantiations.
pub(all) struct Genconv {
  genconv_problems : (
    @kernel.ConvPb,
    Bool,
    @engine.EvarMap,
    @kernel.TransparentState,
    @kernel.Env,
    @engine.UnivProblemSet,
    @kernel.UniverseCompare[@engine.UnivProblemSet, Error],
    @kernel.Constr,
    @kernel.Constr,
  ) -> Result[@engine.UnivProblemSet, Error?] raise
  genconv_sigma : (
    @kernel.ConvPb,
    Bool,
    @engine.EvarMap,
    @kernel.TransparentState,
    @kernel.Env,
    @engine.EvarMap,
    @kernel.UniverseCompare[@engine.EvarMap, Error],
    @kernel.Constr,
    @kernel.Constr,
  ) -> Result[@engine.EvarMap, Error?] raise
}

///|
fn is_universe_error(e : Error) -> Bool {
  match e {
    @kernel.UniverseInconsistency(_) => true
    _ => false
  }
}

///|
/// [infer_conv_gen conv_fun ?catch_incon ?pb ?ts env sigma x y]
pub fn infer_conv_gen(
  conv_fun : Genconv,
  catch_incon~ : Bool = true,
  pb~ : @kernel.ConvPb = CUMUL,
  ts~ : @kernel.TransparentState = @kernel.transparent_state_full,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.EvarMap? raise {
  try {
    let ans = match pb {
      CUMUL => @engine.leq_constr_universes(env, sigma, x, y)
      CONV => @engine.eq_constr_universes(env, sigma, x, y)
    }
    let ans = match ans {
      None => None
      Some(cstr) =>
        Some(sigma.add_constraints(cstr)) catch {
          e =>
            match e {
              @engine.UniversesDiffer | @kernel.EliminationErrorExn(_) => None
              e => if is_universe_error(e) { None } else { raise e }
            }
        }
    }
    match ans {
      Some(_) => ans
      None => {
        let env = env
          .set_qualities(sigma.elim_graph())
          .set_universes(sigma.universes())
        // First try conversion with postponed universe problems as a kind
        // of FO approximation.
        let ans = match
          (conv_fun.genconv_problems)(
            pb,
            false,
            sigma,
            ts,
            env,
            @engine.UnivProblemSet::empty(),
            univproblem_univ_state(),
            x,
            y,
          ) {
          Ok(cstr) => Some(cstr)
          Err(None) => None
          Err(Some(_)) => abort("Empty.abort: Reductionops.infer_conv_gen")
        }
        match ans {
          None => None
          Some(cstr) => {
            let added = Some(sigma.add_constraints(cstr)) catch {
              e =>
                match e {
                  @engine.UniversesDiffer => None
                  e => if is_universe_error(e) { None } else { raise e }
                }
            }
            match added {
              Some(sigma) => Some(sigma)
              None => {
                // Retry with local universe checking, which may imply
                // constant unfolding
                let pending : Ref[Error?] = { val: None, }
                let r = (conv_fun.genconv_sigma)(
                  pb,
                  false,
                  sigma,
                  ts,
                  env,
                  sigma,
                  sigma_univ_state(pending),
                  x,
                  y,
                )
                if pending.val is Some(e) {
                  raise e
                }
                match r {
                  Ok(sigma) => Some(sigma)
                  Err(None) => None
                  Err(Some(e)) => raise e
                }
              }
            }
          }
        }
      }
    }
  } catch {
    e =>
      match e {
        @kernel.EliminationErrorExn(_) if catch_incon => None
        e =>
          if catch_incon && is_universe_error(e) {
            None
          } else {
            report_anomaly(e)
          }
      }
  }
}

///|
fn default_genconv() -> Genconv {
  {
    genconv_problems: (pb, l2r, sigma, ts, env, st, cmp, x, y) => {
      @kernel.generic_conv(
        pb,
        l2r~,
        ts,
        env,
        evars=sigma.evar_handler(),
        st,
        cmp,
        x,
        y,
      )
    },
    genconv_sigma: (pb, l2r, sigma, ts, env, st, cmp, x, y) => {
      @kernel.generic_conv(
        pb,
        l2r~,
        ts,
        env,
        evars=sigma.evar_handler(),
        st,
        cmp,
        x,
        y,
      )
    },
  }
}

///|
/// [infer_conv ?catch_incon ?pb ?ts env sigma x y]: adds the necessary
/// universe constraints to the evar map. Raises a universe inconsistency
/// iff [catch_incon] is false.
pub fn infer_conv(
  catch_incon~ : Bool = true,
  pb~ : @kernel.ConvPb = CUMUL,
  ts~ : @kernel.TransparentState = @kernel.transparent_state_full,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.EvarMap? raise {
  infer_conv_gen(default_genconv(), catch_incon~, pb~, ts~, env, sigma, x, y)
}

///|
/// [vm_infer_conv ?pb env sigma t1 t2]
pub fn vm_infer_conv(
  pb~ : @kernel.ConvPb = CUMUL,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> @engine.EvarMap? raise {
  let vm_genconv : Genconv = {
    genconv_problems: (pb, _l2r, sigma, _ts, env, st, cmp, x, y) => {
      @kernel.vm_conv_gen(pb, evars_of_evar_map(sigma), env, st, cmp, x, y)
    },
    genconv_sigma: (pb, _l2r, sigma, _ts, env, st, cmp, x, y) => {
      @kernel.vm_conv_gen(pb, evars_of_evar_map(sigma), env, st, cmp, x, y)
    },
  }
  infer_conv_gen(vm_genconv, catch_incon=true, pb~, env, sigma, t1, t2)
}

///|
/// [Nativeconv.native_conv_gen pb (evars_of_evar_map sigma)]: the native
/// compiler of src/nativecomp when it is enabled in the typing flags and a
/// WebAssembly engine is installed, otherwise upstream's fallback (a
/// warning and the VM conversion, [@kernel.native_conv_gen]).
fn[S] native_conv_generic(
  pb : @kernel.ConvPb,
  sigma : @engine.EvarMap,
  env : @kernel.Env,
  st : S,
  cmp : @kernel.UniverseCompare[S, Error],
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> Result[S, Error?] raise {
  let evars = evars_of_evar_map(sigma)
  if env.typing_flags().enable_native_compiler && @nativecomp.runner_available() {
    @nativecomp.native_conv_gen(pb, evars, env, st, cmp, x, y) catch {
      @nativecomp.NativeError(_) as e if e.is_stack_overflow() => {
        // not upstream: the VM conversion (see
        // [@nativecomp.warn_stack_overflow])
        @nativecomp.warn_stack_overflow.warn(())
        @kernel.vm_conv_gen(pb, evars, env, st, cmp, x, y)
      }
      @nativecomp.NativeError(s) => raise @lib.UserError(None, @lib.str(s))
      e => raise e
    }
  } else {
    @kernel.native_conv_gen(pb, evars, env, st, cmp, x, y)
  }
}

///|
/// [native_infer_conv ?pb env sigma t1 t2]
pub fn native_infer_conv(
  pb~ : @kernel.ConvPb = CUMUL,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> @engine.EvarMap? raise {
  let genconv : Genconv = {
    genconv_problems: (pb, _, sigma, _, env, st, cmp, x, y) => {
      native_conv_generic(pb, sigma, env, st, cmp, x, y)
    },
    genconv_sigma: (pb, _, sigma, _, env, st, cmp, x, y) => {
      native_conv_generic(pb, sigma, env, st, cmp, x, y)
    },
  }
  infer_conv_gen(genconv, catch_incon=true, pb~, env, sigma, t1, t2)
}

// Special-purpose reduction -------------------------------------------------

///|
/// [hnf_prod_app env sigma t n]
pub fn hnf_prod_app(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  n : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, whd_all(env, sigma, t)) {
    Prod(_, _, b) => @kernel.subst1(n, b)
    _ => @lib.anomaly(@lib.str("Need a product."), label="hnf_prod_app")
  }
}

///|
/// [hnf_prod_appvect env sigma t nl]
pub fn hnf_prod_appvect(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  nl : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  nl.fold(init=t, (acc, t) => hnf_prod_app(env, sigma, acc, t))
}

///|
/// [hnf_prod_applist env sigma t nl]
pub fn hnf_prod_applist(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  nl : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  nl.fold(init=t, (acc, t) => hnf_prod_app(env, sigma, acc, t))
}

///|
/// [hnf_lam_app env sigma t n]
pub fn hnf_lam_app(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  n : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, whd_all(env, sigma, t)) {
    Lambda(_, _, b) => @kernel.subst1(n, b)
    _ => @lib.anomaly(@lib.str("Need an abstraction."), label="hnf_lam_app")
  }
}

///|
/// [hnf_lam_appvect env sigma t nl]
pub fn hnf_lam_appvect(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  nl : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  nl.fold(init=t, (acc, t) => hnf_lam_app(env, sigma, acc, t))
}

///|
/// [hnf_lam_applist env sigma t nl]
pub fn hnf_lam_applist(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  nl : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  nl.fold(init=t, (acc, t) => hnf_lam_app(env, sigma, acc, t))
}

///|
/// [whd_decompose_prod env sigma t]: products (innermost first) and the
/// head-normal conclusion.
pub fn whd_decompose_prod(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  let mut env = env
  let mut hyps = @list.List([])
  let mut c = c
  while true {
    let t = whd_all(env, sigma, c)
    match @engine.kind(sigma, t) {
      Prod(n, a, c0) => {
        env = @engine.push_rel(LocalAssum(n, a), env)
        hyps = hyps.prepend((n, a))
        c = c0
      }
      _ => return (hyps, t)
    }
  }
  abort("unreachable")
}

///|
/// [whd_decompose_lambda env sigma t]
pub fn whd_decompose_lambda(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  let mut env = env
  let mut hyps = @list.List([])
  let mut c = c
  while true {
    let t = whd_all(env, sigma, c)
    match @engine.kind(sigma, t) {
      Lambda(n, a, c0) => {
        env = @engine.push_rel(LocalAssum(n, a), env)
        hyps = hyps.prepend((n, a))
        c = c0
      }
      _ => return (hyps, t)
    }
  }
  abort("unreachable")
}

///|
/// [whd_decompose_prod_n env sigma n t]; raises [InvalidArgument] if not
/// enough products.
pub fn whd_decompose_prod_n(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  let mut env = env
  let mut hyps = @list.List([])
  let mut c = c
  // as OCaml: a negative n never reaches 0 and fails on the first non-prod
  let mut m = n
  while m != 0 {
    match @engine.kind(sigma, whd_all(env, sigma, c)) {
      Prod(na, a, c0) => {
        env = @engine.push_rel(LocalAssum(na, a), env)
        hyps = hyps.prepend((na, a))
        c = c0
        m -= 1
      }
      _ => raise @clib.InvalidArgument("whd_decompose_prod_n")
    }
  }
  (hyps, c)
}

///|
/// [whd_decompose_lambda_n env sigma n t]; raises [InvalidArgument] if not
/// enough lambdas.
pub fn whd_decompose_lambda_n(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  let mut env = env
  let mut hyps = @list.List([])
  let mut c = c
  // as OCaml: a negative n never reaches 0 and fails on the first non-lambda
  let mut m = n
  while m != 0 {
    match @engine.kind(sigma, whd_all(env, sigma, c)) {
      Lambda(na, a, c0) => {
        env = @engine.push_rel(LocalAssum(na, a), env)
        hyps = hyps.prepend((na, a))
        c = c0
        m -= 1
      }
      _ => raise @clib.InvalidArgument("whd_decompose_lambda_n")
    }
  }
  (hyps, c)
}

///|
fn rel_context_add(
  d : @kernel.RelDecl,
  l : @kernel.RelContext,
) -> @kernel.RelContext {
  { decls: l.decls.prepend(d), }
}

///|
/// [whd_decompose_prod_decls env sigma t]: a context and a conclusion not
/// starting with a product or let-in.
pub fn whd_decompose_prod_decls(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) raise {
  let mut env = env
  let mut l = @kernel.empty_rel_context
  let mut c = c
  while true {
    let t = whd_allnolet(env, sigma, c)
    match @engine.kind(sigma, t) {
      Prod(x, t, c2) => {
        let d : @kernel.RelDecl = LocalAssum(x, t)
        env = @engine.push_rel(d, env)
        l = rel_context_add(d, l)
        c = c2
      }
      LetIn(x, b, t, c2) => {
        // note: there is a compromise in situations such as
        // "let x:=forall y, P in x": expose the let-in and stop looking for
        // products or ignore the let and find a new product
        let d : @kernel.RelDecl = LocalDef(x, b, t)
        env = @engine.push_rel(d, env)
        l = rel_context_add(d, l)
        c = c2
      }
      _ => {
        // deal with situations of the form "(let x:=t in fun y => u) v",
        // or even "(let x:=fun y => u in x) v", ...
        let t2 = whd_all(env, sigma, t)
        if @engine.eq_constr_e(sigma, t, t2) {
          return (l, t)
        } else {
          c = t2
        }
      }
    }
  }
  abort("unreachable")
}

///|
/// [splay_arity env sigma c]: decompose an arity reducing let-ins.
pub fn splay_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Sort) raise {
  let (l, c) = whd_decompose_prod(env, sigma, c)
  match @engine.kind(sigma, c) {
    Sort(s) => (l, s)
    _ => raise not_arity_exn
  }
}

///|
/// The [@kernel.NotArity] value ([NotArity] is read-only outside the kernel:
/// it is obtained once from [Environ.dest_arity] on a non-arity).
let not_arity_exn : Error = try {
  ignore(@kernel.Env::empty().dest_arity(Int(0L)))
  abort("Reductionops: dest_arity accepted a non-arity")
} catch {
  e => e
}

///|
/// [dest_arity env sigma c]: decompose an arity preserving let-ins.
pub fn dest_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Sort) raise {
  let (l, c) = whd_decompose_prod_decls(env, sigma, c)
  match @engine.kind(sigma, c) {
    Sort(s) => (l, s)
    _ => raise not_arity_exn
  }
}

///|
/// [sort_of_arity env sigma c]
pub fn sort_of_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Sort raise {
  dest_arity(env, sigma, c).1
}

///|
fn whd_decompose_n_decls_gen(
  what : String,
  count_lets : Bool,
  lambda : Bool,
  nolet : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) raise {
  let mut env = env
  let mut m = n
  let mut ctx = @kernel.empty_rel_context
  let mut c = c
  while m != 0 {
    let r = if nolet {
      whd_allnolet(env, sigma, c)
    } else {
      whd_all(env, sigma, c)
    }
    match @engine.kind(sigma, r) {
      Prod(na, a, c0) if !lambda => {
        let d : @kernel.RelDecl = LocalAssum(na, a)
        env = @engine.push_rel(d, env)
        ctx = rel_context_add(d, ctx)
        c = c0
        m = m - 1
      }
      Lambda(na, a, c0) if lambda => {
        let d : @kernel.RelDecl = LocalAssum(na, a)
        env = @engine.push_rel(d, env)
        ctx = rel_context_add(d, ctx)
        c = c0
        m = m - 1
      }
      LetIn(x, b, t, c0) => {
        let d : @kernel.RelDecl = LocalDef(x, b, t)
        env = @engine.push_rel(d, env)
        ctx = rel_context_add(d, ctx)
        c = c0
        if count_lets {
          m = m - 1
        }
      }
      _ => {
        // deal with situations of the form "(let x:=t in fun y => u) v",
        // or even "(let x:=fun y => u in x) v", ...
        let c2 = whd_all(env, sigma, c)
        if @engine.eq_constr_e(sigma, c, c2) {
          raise @clib.InvalidArgument(what)
        } else {
          c = c2
        }
      }
    }
  }
  (ctx, c)
}

///|
/// [whd_decompose_prod_n_assum env sigma n t]: the [n] first products,
/// preserving let-ins (but not counting them).
pub fn whd_decompose_prod_n_assum(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) raise {
  whd_decompose_n_decls_gen(
    "whd_decompose_prod_n_assum", false, false, true, env, sigma, n, c,
  )
}

///|
/// [whd_decompose_prod_n_decls env sigma n t]: the [n] first products,
/// counting and preserving let-ins.
pub fn whd_decompose_prod_n_decls(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) raise {
  whd_decompose_n_decls_gen(
    "whd_decompose_prod_n_decls", true, false, false, env, sigma, n, c,
  )
}

///|
/// [whd_decompose_lambda_n_assum env sigma n t]: the [n] first lambdas,
/// preserving let-ins (but not counting them).
pub fn whd_decompose_lambda_n_assum(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) raise {
  whd_decompose_n_decls_gen(
    "whd_decompose_lambda_n_assum", false, true, true, env, sigma, n, c,
  )
}

///|
/// [is_sort env sigma t]
pub fn is_sort(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  match @engine.kind(sigma, whd_all(env, sigma, t)) {
    Sort(_) => true
    _ => false
  }
}

///|
fn is_symbol(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constant,
) -> Bool raise {
  let cb = @engine.lookup_constant(env, sigma, c)
  match cb.const_body {
    Symbol(_) => true
    _ => false
  }
}

///|
/// [whd_betaiota_deltazeta_for_iota_state ts ?metas env sigma s]:
/// reduction to head-normal form allowing delta/zeta only in argument of
/// case/fix (heuristic used by evarconv).
pub fn whd_betaiota_deltazeta_for_iota_state(
  ts : @kernel.TransparentState,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : State,
  metas? : MetaHandler,
) -> State raise {
  let all2 = @kernel.red_all.add_transparent(ts)
  // Unset the sharing flag to get a call-by-name reduction. This matters
  // for the shape of the generated term.
  let env2 = env.set_typing_flags({
    ..env.typing_flags(),
    share_reduction: false,
  })
  let whd_opt = (c : State) => {
    let infos = @engine.create_clos_infos(env2, sigma, all2)
    let tab = @kernel.create_tab()
    // The kernel machine does not know the values of metas: it is resumed
    // on the value of a meta it gets stuck on
    let mut fc = @kernel.inject(stack_zip(sigma, c))
    let mut stk : @list.List[@kernel.StackMember] = @list.List([])
    while true {
      let (c2, stk2) = @kernel.whd_stack(infos, tab, fc, stk)
      fc = c2
      stk = stk2
      match (c2.fterm_of(), metas) {
        (FAtom(Meta(mv)), Some(metas)) =>
          match (metas.meta_value)(mv) {
            Some(v) => fc = @kernel.inject(v)
            None => break
          }
        _ => break
      }
    }
    match fc.fterm_of() {
      FConstruct(_) | FCoFix(_) => {
        // Non-neutral normal, can trigger reduction below
        let c = @kernel.term_of_process(fc, stk)
        Some(@engine.decompose_app_e(sigma, c))
      }
      _ => None
    }
  }
  let mut s = s
  while true {
    let (t, stack) = whd_state_gen(@kernel.red_betaiota, env, sigma, s, metas?)
    s = (t, stack)
    let rewrite_step = match @engine.kind(sigma, t) {
      Const(cst, u) if is_symbol(env, sigma, cst) => {
        let r = match env.lookup_rewrite_rules(cst) {
          Some(r) => r
          None => abort("Not_found: Environ.lookup_rewrite_rules")
        }
        let red_fun = (ctx : @kernel.RelContext, st : State) => {
          whd_state_gen(
            @kernel.red_all,
            @engine.push_rel_context(ctx, env),
            sigma,
            st,
            metas?,
          )
        }
        Some(apply_rules(red_fun, env, sigma, u, r, stack)) catch {
          PatternFailure => None
          e => raise e
        }
      }
      _ => None
    }
    match rewrite_step {
      Some(r) => {
        s = r
        continue
      }
      None => ()
    }
    match stack_strip_app(stack) {
      (args, More(SCase(_), tail=_) as stack2) =>
        match whd_opt((t, args)) {
          Some((t_o, args)) if reducible_mind_case(sigma, t_o) =>
            s = (t_o, stack_append_app(args, stack2))
          _ => return s
        }
      (args, More(SFix(_), tail=_) as stack2) =>
        match whd_opt((t, args)) {
          Some((t_o, args)) if @engine.is_construct(sigma, t_o) =>
            s = (t_o, stack_append_app(args, stack2))
          _ => return s
        }
      (args, More(SProj(p, _), tail=stack3)) =>
        match whd_opt((t, args)) {
          Some((t_o, args)) if @engine.is_construct(sigma, t_o) =>
            s = (args[p.npars() + p.arg()], stack3)
          _ => return s
        }
      _ => return s
    }
  }
  s
}

///|
/// [find_conclusion env sigma c]
pub fn find_conclusion(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let mut env = env
  let mut c = c
  while true {
    let t = whd_all(env, sigma, c)
    match @engine.kind(sigma, t) {
      Prod(x, t, c0) | Lambda(x, t, c0) => {
        env = @engine.push_rel(LocalAssum(x, t), env)
        c = c0
      }
      t => return t
    }
  }
  abort("unreachable")
}

///|
/// [is_arity env sigma c]
pub fn is_arity(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool raise {
  match find_conclusion(env, sigma, c) {
    Sort(_) => true
    _ => false
  }
}

// Infer ---------------------------------------------------------------------

///|
/// The universe state of [inferred_universes]: a graph and the gathered
/// constraints.
pub type InferState = (
  @kernel.UGraph,
  @sorted_set.SortedSet[@kernel.UnivConstraint],
)

///|
fn infer_enforce_eq_sort(
  s1 : @kernel.Sort,
  s2 : @kernel.Sort,
  ucsts : @sorted_set.SortedSet[@kernel.UnivConstraint],
) -> @sorted_set.SortedSet[@kernel.UnivConstraint] raise @kernel.UniverseInconsistency {
  if s1.quality() == s2.quality() {
    @engine.univ_subst_enforce_eq(s1.univ(), s2.univ(), ucsts)
  } else {
    raise @kernel.make_universe_inconsistency(Eq, s1, s2, None)
  }
}

///|
fn infer_enforce_leq_alg_sort(
  s1 : @kernel.Sort,
  s2 : @kernel.Sort,
  g : @kernel.UGraph,
) -> (@sorted_set.SortedSet[@kernel.UnivConstraint], @kernel.UGraph) raise {
  match (s1, s2) {
    (Prop, Set | Type(_)) => (@sorted_set.SortedSet::empty(), g)
    _ =>
      if s1.quality() == s2.quality() {
        g.enforce_leq_alg(s1.univ(), s2.univ())
      } else {
        raise @kernel.make_universe_inconsistency(Le, s1, s2, None)
      }
  }
}

///|
fn infer_check_eq_qualities(
  qcst : @sorted_set.SortedSet[(@kernel.Quality, @kernel.Quality)],
) -> Bool {
  qcst.iter().all(q => q.0 == q.1)
}

///|
fn infer_eq(
  cuniv : InferState,
  s : @kernel.Sort,
  s2 : @kernel.Sort,
) -> Result[InferState, @kernel.GraphInconsistency?] {
  let (univs, cstrs) = cuniv
  if univs.check_eq_sort((q1, q2) => q1 == q2, s, s2) {
    Ok(cuniv)
  } else {
    try {
      let ucstrs2 = infer_enforce_eq_sort(s, s2, @sorted_set.SortedSet::empty())
      Ok((univs.merge_constraints(ucstrs2), cstrs.union(ucstrs2)))
    } catch {
      @kernel.UniverseInconsistency(_) as err => Err(Some(Univ(err)))
      // the anomaly upstream lets escape (undeclared level); these record
      // callbacks cannot raise
      err => abort("Infer: \{err}")
    }
  }
}

///|
fn infer_leq(
  cuniv : InferState,
  s : @kernel.Sort,
  s2 : @kernel.Sort,
) -> Result[InferState, @kernel.GraphInconsistency?] {
  let (univs, cstrs) = cuniv
  if univs.check_leq_sort((q1, q2) => q1 == q2, s, s2) {
    Ok(cuniv)
  } else {
    try infer_enforce_leq_alg_sort(s, s2, univs) catch {
      @kernel.UniverseInconsistency(_) as err => Err(Some(Univ(err)))
      // the anomaly upstream lets escape (undeclared level); these record
      // callbacks cannot raise
      err => abort("Infer: \{err}")
    } noraise {
      (ucsts, _) => Ok((univs, cstrs.union(ucsts)))
    }
  }
}

///|
fn infer_convert_instances(
  flex : Bool,
  u : @kernel.Instance,
  u2 : @kernel.Instance,
  cuniv : InferState,
) -> Result[InferState, @kernel.GraphInconsistency?] {
  let (univs, cstrs) = cuniv
  if flex {
    if univs.check_eq_instances((q1, q2) => q1 == q2, u, u2) {
      Ok(cuniv)
    } else {
      Err(None)
    }
  } else {
    let (qcstrs, ucstrs) = @kernel.enforce_eq_instances(
      u,
      u2,
      (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty()),
    )
    if infer_check_eq_qualities(qcstrs) {
      Ok((univs.merge_constraints(ucstrs), cstrs.union(ucstrs))) catch {
        @kernel.UniverseInconsistency(_) as err => Err(Some(Univ(err)))
        // the anomaly upstream lets escape (undeclared level); these record
        // callbacks cannot raise
        err => abort("Infer: \{err}")
      }
    } else {
      Err(None)
    }
  }
}

///|
fn infer_inductive_instances(
  cv_pb : @kernel.ConvPb,
  variance : Array[@kernel.Variance],
  u1 : @kernel.Instance,
  u2 : @kernel.Instance,
  cuniv : InferState,
) -> Result[InferState, @kernel.GraphInconsistency?] {
  let (univs, csts) = cuniv
  let (qcsts, csts2) = @kernel.get_cumulativity_constraints(
    cv_pb, variance, u1, u2,
  )
  if infer_check_eq_qualities(qcsts) {
    Ok((univs.merge_constraints(csts2), csts.union(csts2))) catch {
      @kernel.UniverseInconsistency(_) as err => Err(Some(Univ(err)))
      // the anomaly upstream lets escape (undeclared level); these record
      // callbacks cannot raise
      err => abort("Infer: \{err}")
    }
  } else {
    Err(None)
  }
}

///|
/// [inferred_universes]: just gathers the constraints.
pub let inferred_universes : @kernel.UniverseCompare[
  InferState,
  @kernel.GraphInconsistency,
] = {
  compare_sorts: (pb, s0, s1, cuniv) => {
    match pb {
      CUMUL => infer_leq(cuniv, s0, s1)
      CONV => infer_eq(cuniv, s0, s1)
    }
  },
  compare_instances: infer_convert_instances,
  compare_cumul_instances: infer_inductive_instances,
}

///|
/// [eta_expand env sigma t ty]
pub fn eta_expand(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  ty : @kernel.Constr,
) -> @kernel.Constr raise {
  env.eta_expand(evars=sigma.evar_handler(), t, ty)
}

///|
/// [eta_expand_instantiation env sigma inst ctxt]: eta-expand the
/// instantiation of a context.
pub fn eta_expand_instantiation(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  inst : Array[@kernel.Constr],
  ctxt : @kernel.RelContext,
) -> Array[@kernel.Constr] raise {
  @engine.eta_expand_instantiation(evars=sigma.evar_handler(), env, inst, ctxt)
}
