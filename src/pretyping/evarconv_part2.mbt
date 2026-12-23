// Port of pretyping/evarconv.ml (part 2): the main unification algorithm
// [evar_conv_x] / [evar_eqappr_x] / [conv_record] / [eta_constructor] and
// the [evar_conv_x] wrappers ([evar_unify], [set_evar_conv]).
//
// See evarconv.mbt for the deviations. In addition:
// * The mutually recursive [evar_conv_x] / [evar_eqappr_x] of OCaml are
//   [evar_conv_x_rec] / [evar_eqappr_x_rec]; the local functions of
//   [evar_eqappr_x] are closures defined in the same order (each one only
//   uses the ones defined before it). As in OCaml, the closures defined
//   before [let keys = cs_keys] use the [keys] argument.
// * [get_cs]'s [try ... with _ -> Inr false] catches every error. Its
//   inner [with Not_found -> default] is the [None] result of
//   [check_conv_record] together with [@library.NotFound].
// * [List.skipn] failure ([Failure _]) in [eta_constructor] is a length
//   test.
// * [NewProfile.profile] is not ported (the profiled [evar_conv_x] is the
//   hooked one).

///|
/// [Inl x] / [Inr b] results of [get_cs].
priv enum CsOutcome {
  CsResult(UnificationResult)
  CsNoResult(Bool)
}

///|
/// The [conv_fun evar_conv_x] unifier used inside the main algorithm.
fn evar_conv_x_unifier() -> Unifier {
  conv_fun((flags, env, evd, pbty, t1, t2) => {
    evar_conv_x_rec(flags, env, evd, pbty, t1, t2)
  })
}

///|
/// [evar_conv_x flags env evd pbty term1 term2] (the recursive core).
fn evar_conv_x_rec(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : @kernel.ConvPb,
  term1 : @kernel.Constr,
  term2 : @kernel.Constr,
) -> UnificationResult raise {
  let term1 = @engine.whd_head_evar(evd, term1)
  let term2 = @engine.whd_head_evar(evd, term2)
  // Maybe convertible but since reducing can erase evars which
  // [evar_apprec] could have found, we do it only if the terms are free of
  // evar. Note: incomplete heuristic...
  let ground_test = if @engine.is_ground_term(evd, term1) &&
    @engine.is_ground_term(evd, term2) {
    infer_conv_noticing_evars(
      pb=pbty,
      ts=flags.closed_ts,
      env,
      evd,
      term1,
      term2,
    )
  } else {
    None
  }
  match ground_test {
    Some(result) => result
    None => {
      // Until pattern-unification is used consistently, use nohdbeta to
      // not destroy beta-redexes that can be used for 1st-order unification
      let term1 = apprec_nohdbeta(flags, env, evd, term1)
      let term2 = apprec_nohdbeta(flags, env, evd, term2)
      let default_ = () => {
        let hd1 = whd_nored_state(env, evd, (term1, stack_empty()))
        let hd2 = whd_nored_state(env, evd, (term2, stack_empty()))
        match
          evar_eqappr_x_rec(
            rhs_is_already_stuck=false,
            tried_proj=None,
            flags,
            env,
            evd,
            pbty,
            CsKeysCache::empty(),
            None,
            { left: hd1, right: hd2, },
            hd1,
            hd2,
          ) {
          UnifFailure(_) as x =>
            if is_term_irrelevant(env, evd, term1) ||
              is_term_irrelevant(env, evd, term2) {
              Success(evd)
            } else {
              x
            }
          Success(_) as x => x
        }
      }
      match (@engine.kind(evd, term1), @engine.kind(evd, term2)) {
        (Evar(evk, args), _) if evd.is_undefined(evk) &&
          is_evar_allowed(flags, evd, evk) =>
          match
            solve_simple_eqn(
              evar_conv_x_unifier(),
              flags,
              env,
              evd,
              (position_problem(true, pbty), (evk, args), term2),
            ) {
            UnifFailure(_, OccurCheck(_, _) | NotClean(_, _, _)) =>
              // Eta-expansion might apply
              // OccurCheck: eta-expansion could solve
              //   ?X = {| foo := ?X.(foo) |}
              // NotClean: pruning in solve_simple_eqn is incomplete wrt
              //   Miller patterns
              default_()
            x => x
          }
        (_, Evar(evk, args)) if evd.is_undefined(evk) &&
          is_evar_allowed(flags, evd, evk) =>
          match
            solve_simple_eqn(
              evar_conv_x_unifier(),
              flags,
              env,
              evd,
              (position_problem(false, pbty), (evk, args), term1),
            ) {
            UnifFailure(_, OccurCheck(_, _) | NotClean(_, _, _)) =>
              // OccurCheck: eta-expansion could solve
              //   ?X = {| foo := ?X.(foo) |}
              // NotClean: pruning in solve_simple_eqn is incomplete wrt
              //   Miller patterns
              default_()
            x => x
          }
        _ => default_()
      }
    }
  }
}

///|
/// [evar_eqappr_x ?rhs_is_already_stuck ?tried_proj flags env evd pbty
/// keys lastUnfolded orig (term1, sk1) (term2, sk2)]: [keys] is the
/// canonical structure keys cache; [last_unfolded] tells which side was
/// last unfolded, if any, where [true] means RHS.
fn evar_eqappr_x_rec(
  rhs_is_already_stuck~ : Bool,
  tried_proj~ : (Stack, Stack)?,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : @kernel.ConvPb,
  keys : CsKeysCache,
  last_unfolded : Bool?,
  orig : Orig,
  appr1 : State,
  appr2 : State,
) -> UnificationResult raise {
  let (term1, sk1) = appr1
  let (term2, sk2) = appr2
  let conv_f : StackUnifier = (env, i, pb, a, b) => {
    evar_conv_x_rec(flags, env, i, pb, a, b)
  }
  let quick_fail = (i : @engine.EvarMap) => UnifFailure(i, NotSameHead) // not costly, loses info
  // Evar must be undefined since we have flushed evars
  let cs_keys = keys.add(env, evd, true, appr1)
  let cs_keys = cs_keys.add(env, evd, false, appr2)
  let get_cs = (
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    l2r : Bool,
    keys : CsKeysCache,
    nokey : Bool,
    appr1 : State,
    appr2 : State,
  ) => {
    let (appr1, appr2) = if l2r { (appr1, appr2) } else { (appr2, appr1) }
    try {
      guard decompose_proj(env, sigma, appr1) is Some(p1) else {
        raise @library.NotFound
      }
      let (_, (_, c1, _)) = p1
      let (kill, reduce) = {
        // The record is only normalized to tell if it is a constructor or
        // ground: the problem is solved on the record as it is, whose head
        // is the one the canonical instances are looked up for, and whose
        // arguments are the ones of the user.
        let c1 = whd_all(env, sigma, c1)
        // [proj (ctor ...)]: don't use CS
        match @engine.kind(sigma, c1) {
          App(h, _) if @engine.is_construct(sigma, h) => (true, true)
          Construct(_) => (true, true)
          _ => (!@engine.has_undefined_evars_or_metas(sigma, c1), false)
        }
      }
      let check_key = (default_ : UnificationResult, appr : State) => {
        try check_conv_record(env, sigma, p1, appr) catch {
          @library.NotFound => default_
          e => raise e
        } noraise {
          None => default_
          Some(s) =>
            if kill {
              quick_fail(sigma)
            } else {
              conv_record(flags, env, s) catch {
                @library.NotFound => default_
                e => raise e
              }
            }
        }
      }
      let x = if nokey {
        check_key(UnifFailure(sigma, NoCanonicalStructure), appr2)
      } else {
        let x = keys.fold(
          !l2r,
          (r, appr) => {
            match r {
              Success(_) => r
              _ => check_key(r, appr)
            }
          },
          UnifFailure(sigma, NoCanonicalStructure),
        )
        // If t is not a key, it was not added to the keys cache, so we take
        // care of it now.
        match x {
          UnifFailure(_) if !CsKeysCache::is_key(env, sigma, appr2) =>
            check_key(x, appr2)
          _ => x
        }
      }
      if kill {
        CsNoResult(reduce && !(x is UnifFailure(_, NoCanonicalStructure)))
      } else {
        // The projection constant will not change, so there is no point in
        // keeping the keys anymore.
        keys.clear(!l2r)
        match x {
          Success(_) => CsResult(x)
          _ => CsNoResult(false)
        }
      }
    } catch {
      // even anomalies (test-suite/bugs/bug_17188.v)
      e => if @lib.CErrors::is_async(e) { raise e } else { CsNoResult(false) }
    }
  }
  // Canonical structure inference for [apprF = E[?n[inst]]] when [E] starts
  // with an unfolded primitive projection, which cannot be unfolded
  // further: it is tried as for a projection constant before its
  // unfolding, i.e. after first-order unification and before unfolding the
  // other side. It was already tried if that side was just unfolded from a
  // projection.
  let cs_stuck_proj = (
    l2r : Bool,
    apprF : State,
    apprO : State,
    i : @engine.EvarMap,
  ) => {
    let (_, skF) = apprF
    if flags.with_cs && has_stuck_proj(skF) && last_unfolded != Some(!l2r) {
      let (a1, a2) = if l2r { (apprF, apprO) } else { (apprO, apprF) }
      match get_cs(env, i, l2r, cs_keys, last_unfolded == Some(l2r), a1, a2) {
        CsResult(x) => x
        CsNoResult(_) => UnifFailure(i, NoCanonicalStructure)
      }
    } else {
      UnifFailure(i, NoCanonicalStructure)
    }
  }
  let miller_pfenning = (
    l2r : Bool,
    fallback : () -> UnificationResult raise,
    ev : (Int32, @clib.SList[@kernel.Constr]),
    lF : @list.List[@kernel.Constr],
    tM : @kernel.Constr,
    evd : @engine.EvarMap,
  ) => {
    match is_unification_pattern_evar(env, evd, ev, lF, tM) {
      None => fallback()
      Some(l1p) => {
        // Miller-Pfenning's patterns unification
        let t2 = tM
        let t2 = solve_pattern_eqn(env, evd, l1p, t2)
        solve_simple_eqn(
          evar_conv_x_unifier(),
          flags,
          env,
          evd,
          (position_problem(l2r, pbty), ev, t2),
        )
      }
    }
  }
  let consume_stack = (
    l2r : Bool,
    apprF : State,
    apprO : State,
    evd : @engine.EvarMap,
  ) => {
    let (termF, skF) = apprF
    let (termO, skO) = apprO
    let not_only_app = stack_not_purely_applicative(skO)
    let res = if l2r {
      ise_stack2(not_only_app, env, evd, conv_f, skF, skO)
    } else {
      ise_stack2(not_only_app, env, evd, conv_f, skO, skF)
    }
    let switch_conv = (
      i2 : @engine.EvarMap,
      a : @kernel.Constr,
      b : @kernel.Constr,
    ) => {
      if l2r {
        evar_conv_x_rec(flags, env, i2, pbty, a, b)
      } else {
        evar_conv_x_rec(flags, env, i2, pbty, b, a)
      }
    }
    match res {
      (Some((l, r)), Success(i2)) if l2r && (not_only_app || l.is_empty()) =>
        // E[?n]=E'[redex] reduces to either l[?n]=r[redex] with
        // case/fix/proj in E' (why?) or ?n=r[redex]
        switch_conv(i2, stack_zip(evd, (termF, l)), stack_zip(evd, (termO, r)))
      (Some((r, l)), Success(i2)) if !l2r && (not_only_app || l.is_empty()) =>
        // E'[redex]=E[?n] reduces to either r[redex]=l[?n] with
        // case/fix/proj in E' (why?) or r[redex]=?n
        switch_conv(i2, stack_zip(evd, (termF, l)), stack_zip(evd, (termO, r)))
      (None, Success(i2)) => switch_conv(i2, termF, termO)
      (_, UnifFailure(_) as x) => x
      (Some(_), _) => UnifFailure(evd, NotSameArgSize)
    }
  }
  let eta_lambda = (
    env : @kernel.Env,
    evd : @engine.EvarMap,
    onleft : Bool,
    term : @kernel.Constr,
    apprp : State,
  ) => {
    // Reduces an equation [env |- <(fun na:c1 => c'1)|empty> =
    // <term'|sk'>] to [env, na:c1 |- c'1 = sk'[term'] (with some
    // additional reduction)
    let (termp, skp) = apprp
    let (na, c1, c1p) = @engine.dest_lambda(evd, term)
    let env2 = env.push_rel(LocalAssum(na, c1))
    let out1 = whd_betaiota_deltazeta_for_iota_state(
      flags.open_ts,
      env2,
      evd,
      (c1p, stack_empty()),
    )
    let out2 = whd_nored_state(
      env2,
      evd,
      (
        @engine.Vars::lift(1, stack_zip(evd, (termp, skp))),
        stack_append_app([@engine.mk_rel(1)], stack_empty()),
      ),
    )
    if onleft {
      evar_eqappr_x_rec(
        rhs_is_already_stuck=false,
        tried_proj=None,
        flags,
        env2,
        evd,
        CONV,
        keys,
        None,
        { left: out1, right: out2, },
        out1,
        out2,
      )
    } else {
      evar_eqappr_x_rec(
        rhs_is_already_stuck=false,
        tried_proj=None,
        flags,
        env2,
        evd,
        CONV,
        keys.flip(),
        None,
        { left: out2, right: out1, },
        out2,
        out1,
      )
    }
  }
  let rigids = (
    env : @kernel.Env,
    evd : @engine.EvarMap,
    sk : Stack,
    term : @kernel.Constr,
    skp : Stack,
    termp : @kernel.Constr,
  ) => {
    let nargs = stack_args_size(sk)
    let nargsp = stack_args_size(skp)
    if nargs != nargsp {
      UnifFailure(evd, NotSameArgSize)
    } else {
      ise_and(evd, [
        i => {
          compare_heads_gen(pbty, env, i, nargs=NumArgs(nargs), term, termp) catch {
            @kernel.UniverseInconsistency(_) as p =>
              UnifFailure(i, UnifUnivInconsistency(p))
            e => raise e
          }
        },
        i => exact_ise_stack2(env, i, conv_f, sk, skp),
      ])
    }
  }
  let consume = (l2r : Bool, apprF : State, apprM : State, i : @engine.EvarMap) => {
    if !(stack_is_empty(apprF.1) && stack_is_empty(apprM.1)) {
      consume_stack(l2r, apprF, apprM, i)
    } else {
      quick_fail(i)
    }
  }
  let miller = (
    l2r : Bool,
    ev : (Int32, @clib.SList[@kernel.Constr]),
    apprF : State,
    apprM : State,
    i : @engine.EvarMap,
  ) => {
    let (_, skF) = apprF
    let (_, skM) = apprM
    let not_only_app = stack_not_purely_applicative(skM)
    match stack_list_of_app_stack(skF) {
      None => quick_fail(evd)
      Some(lF) => {
        let tM = stack_zip(evd, apprM)
        miller_pfenning(
          l2r,
          () => {
            if not_only_app {
              // Postpone the use of an heuristic
              let tF = stack_zip(evd, apprF)
              let (x, y) = if l2r { (tF, tM) } else { (tM, tF) }
              Success(@engine.add_unification_pb((pbty, env, x, y), i))
            } else {
              quick_fail(i)
            }
          },
          ev,
          lF,
          tM,
          i,
        )
      }
    }
  }
  let flex_maybeflex = (
    l2r : Bool,
    ev : (Int32, @clib.SList[@kernel.Constr]),
    apprF : State,
    apprM : State,
    vskM : State,
  ) => {
    // Problem: E[?n[inst]] = E'[redex] (see the OCaml comment for the
    // strategy)
    let (_, skF) = apprF
    let (termM, skM) = apprM
    let switch_eqappr = (i : @engine.EvarMap, orig : Orig, a : State, b : State) => {
      if l2r {
        evar_eqappr_x_rec(
          rhs_is_already_stuck=false,
          tried_proj=None,
          flags,
          env,
          i,
          pbty,
          keys,
          None,
          orig,
          a,
          b,
        )
      } else {
        evar_eqappr_x_rec(
          rhs_is_already_stuck=false,
          tried_proj=None,
          flags,
          env,
          i,
          pbty,
          keys,
          None,
          orig,
          b,
          a,
        )
      }
    }
    let delta : IseStep = i => {
      let vskM = match
        eval_flexible_term(flags.open_ts, env, evd, vskM.0, vskM.1) {
        Some(v) => v
        None => abort("Evarconv.flex_maybeflex: Option.get")
      }
      let apprMp = whd_betaiota_deltazeta_for_iota_state(
        flags.open_ts,
        env,
        i,
        vskM,
      )
      // We cheat here. Unfolding here means that we should not go back to
      // the heads when rediscovering the problem ?e=t, so we put the
      // unfolded term in place of the head.
      let orig : Orig = { left: apprMp, right: apprMp, }
      switch_eqappr(i, orig, apprF, apprMp)
    }
    let default_ : IseStep = i => {
      ise_try(i, [
        i => miller(l2r, ev, apprF, apprM, i),
        i => consume(l2r, apprF, apprM, i),
        i => cs_stuck_proj(l2r, apprF, apprM, i),
        delta,
      ])
    }
    match @engine.kind(evd, termM) {
      Proj(p, _, c) if !stack_is_empty(skF) => {
        // Might be ?X args = p.c args', and we have to eta-expand the
        // primitive projection if |args| >= |args'|+1.
        let nargsF = stack_args_size(skF)
        let nargsM = stack_args_size(skM)
        // ?X argsF' ~= (p.c ..) argsM' -> ?X ~= (p.c ..), no need to expand
        if nargsF <= nargsM {
          default_(evd)
        } else {
          let f : IseStep = try {
            let termMp = expand_projection(env, evd, p, c, @list.List([]))
            let apprMp = whd_betaiota_deltazeta_for_iota_state(
              flags.open_ts,
              env,
              evd,
              (termMp, skM),
            )
            // We cheat here. Unfolding here means that we should not go
            // back to the heads when rediscovering the problem ?e=t, so we
            // put the unfolded term in place of the head.
            let orig : Orig = if l2r {
              { left: orig.right, right: apprMp, }
            } else {
              { left: apprMp, right: orig.left, }
            }
            let deltap : IseStep = i => switch_eqappr(i, orig, apprF, apprMp)
            i => {
              ise_try(i, [
                i => miller(l2r, ev, apprF, apprMp, i),
                i => consume(l2r, apprF, apprMp, i),
                i => cs_stuck_proj(l2r, apprF, apprMp, i),
                deltap,
              ])
            }
          } catch {
            RetypeError(_) =>
              // Happens thanks to w_unify building ill-typed terms
              default_
            e => raise e
          }
          f(evd)
        }
      }
      _ => default_(evd)
    }
  }
  let flex_rigid = (
    l2r : Bool,
    ev : (Int32, @clib.SList[@kernel.Constr]),
    apprF : State,
    apprR : State,
  ) => {
    // Problem: E[?n[inst]] = E'[M] with M blocking computation (in theory)
    // (see the OCaml comment for the strategy)
    let (_, skF) = apprF
    let (termR, skR) = apprR
    let eta : IseStep = evd => {
      match @engine.kind(evd, termR) {
        Lambda(_) if skR.is_empty() => // if ever problem is ill-typed
          eta_lambda(env, evd, false, termR, apprF)
        Construct(cstr, cu) =>
          eta_constructor(flags, env, evd, (cstr, cu), skR, apprF)
        _ => UnifFailure(evd, NotSameHead)
      }
    }
    match stack_list_of_app_stack(skF) {
      None =>
        ise_try(evd, [
          i => consume_stack(l2r, apprF, apprR, i),
          i => cs_stuck_proj(l2r, apprF, apprR, i),
          eta,
        ])
      Some(lF) => {
        let tR = stack_zip(evd, apprR)
        miller_pfenning(
          l2r,
          () => {
            ise_try(evd, [
              eta,
              // Postpone the use of an heuristic
              i => {
                if !occur_rigidly(flags, env, i, ev, tR) {
                  let (i, tF) = if @engine.is_rel(i, tR) ||
                    @engine.is_var(i, tR) {
                    // Optimization so as to generate candidates
                    let (i, ev) = evar_absorb_arguments(env, i, ev, lF)
                    (i, @engine.mk_evar(ev))
                  } else {
                    (i, stack_zip(evd, apprF))
                  }
                  let (x, y) = if l2r { (tF, tR) } else { (tR, tF) }
                  Success(@engine.add_unification_pb((pbty, env, x, y), i))
                } else {
                  UnifFailure(evd, OccurCheck(ev.0, tR))
                }
              },
            ])
          },
          ev,
          lF,
          tR,
          evd,
        )
      }
    }
  }
  let first_order = (
    env : @kernel.Env,
    i : @engine.EvarMap,
    t1 : @kernel.Constr,
    t2 : @kernel.Constr,
    sk1 : Stack,
    sk2 : Stack,
    orig : Orig,
  ) => {
    // Try first-order unification
    match ise_stack2(false, env, i, conv_f, sk1, sk2) {
      (None, Success(i2)) => {
        // We do have sk1[] = sk2[]: we now unify ?ev1 and ?ev2
        // Note that ?ev1 and ?ev2, may have been instantiated in the
        // meantime
        let ev1p = @engine.whd_evar(i2, t1)
        if @engine.is_evar(i2, ev1p) {
          solve_simple_eqn(
            evar_conv_x_unifier(),
            flags,
            env,
            i2,
            (position_problem(true, pbty), @engine.dest_evar(i2, ev1p), term2),
          )
        } else {
          // HH: Why not to drop sk1 and sk2 since they unified
          evar_eqappr_x_rec(
            rhs_is_already_stuck=false,
            tried_proj=None,
            flags,
            env,
            evd,
            pbty,
            keys,
            None,
            orig,
            (ev1p, sk1),
            (term2, sk2),
          )
        }
      }
      (Some((r, Empty)), Success(i2)) => {
        // We have sk1'[] = sk2[] for some sk1' s.t. sk1[]=sk1'[r[]]
        // we now unify r[?ev1] and ?ev2
        let ev2p = @engine.whd_evar(i2, t2)
        if @engine.is_evar(i2, ev2p) {
          solve_simple_eqn(
            evar_conv_x_unifier(),
            flags,
            env,
            i2,
            (
              position_problem(false, pbty),
              @engine.dest_evar(i2, ev2p),
              stack_zip(i2, (term1, r)),
            ),
          )
        } else {
          evar_eqappr_x_rec(
            rhs_is_already_stuck=false,
            tried_proj=None,
            flags,
            env,
            evd,
            pbty,
            keys,
            None,
            orig,
            (ev2p, sk1),
            (term2, sk2),
          )
        }
      }
      (Some((Empty, r)), Success(i2)) => {
        // Symmetrically
        // We have sk1[] = sk2'[] for some sk2' s.t. sk2[]=sk2'[r[]]
        // we now unify ?ev1 and r[?ev2]
        let ev1p = @engine.whd_evar(i2, t1)
        if @engine.is_evar(i2, ev1p) {
          solve_simple_eqn(
            evar_conv_x_unifier(),
            flags,
            env,
            i2,
            (
              position_problem(true, pbty),
              @engine.dest_evar(i2, ev1p),
              stack_zip(i2, (term2, r)),
            ),
          )
        } else {
          // HH: Why not to drop sk1 and sk2 since they unified
          evar_eqappr_x_rec(
            rhs_is_already_stuck=false,
            tried_proj=None,
            flags,
            env,
            evd,
            pbty,
            keys,
            None,
            orig,
            (ev1p, sk1),
            (term2, sk2),
          )
        }
      }
      (None, UnifFailure(_) as x) =>
        // sk1 and sk2 have no common outer part
        if stack_not_purely_applicative(sk2) {
          // Ad hoc compatibility with 8.4 which treated non-app as rigid
          flex_rigid(true, @engine.dest_evar(evd, t1), appr1, appr2)
        } else if stack_not_purely_applicative(sk1) {
          // Ad hoc compatibility with 8.4 which treated non-app as rigid
          flex_rigid(false, @engine.dest_evar(evd, t2), appr2, appr1)
        } else {
          // We could instead try Miller unification, then postpone to see
          // if other equations help, as in:
          // [Check fun a b : unit => (eqᵣefl : _ a = _ a b)]
          x
        }
      (Some(_), Success(_)) =>
        // sk1 and sk2 have a common outer part
        if stack_not_purely_applicative(sk2) {
          // Ad hoc compatibility with 8.4 which treated non-app as rigid
          flex_rigid(true, @engine.dest_evar(evd, t1), appr1, appr2)
        } else if stack_not_purely_applicative(sk1) {
          // Ad hoc compatibility with 8.4 which treated non-app as rigid
          flex_rigid(false, @engine.dest_evar(evd, t2), appr2, appr1)
        } else {
          // We could instead try Miller unification, then postpone to see
          // if other equations help, as in:
          // [Check fun a b c : unit => (eq_refl : _ a b = _ c a b)]
          UnifFailure(i, NotSameArgSize)
        }
      (_, _) => @lib.anomaly(@lib.str("Unexpected result from ise_stack2."))
    }
  }
  let app_empty = sk1.is_empty() && sk2.is_empty()
  // The recursive calls above do not use the keys of the current states
  let keys = cs_keys
  debug_unification(() => {
    @lib.v(
      0,
      pr_state(env, evd, appr1) +
      @lib.cut() +
      pr_state(env, evd, appr2) +
      @lib.cut(),
    )
  })
  match
    (
      flex_kind_of_term(flags, env, evd, term1, sk1),
      flex_kind_of_term(flags, env, evd, term2, sk2),
    ) {
    (Flexible((sp1, al1)), Flexible((sp2, al2))) => {
      let k1 = if last_unfolded == Some(true) &&
        !stack_not_purely_applicative(sk1) {
        let (t, sk) = orig.left
        flex_kind_of_term(flags, env, evd, t, sk)
      } else {
        Flexible((sp1, al1))
      }
      let k2 = if last_unfolded == Some(false) &&
        !stack_not_purely_applicative(sk2) {
        let (t, sk) = orig.right
        flex_kind_of_term(flags, env, evd, t, sk)
      } else {
        Flexible((sp2, al2))
      }
      match (k1, k2) {
        (Flexible(ev1), MaybeFlexible(_)) =>
          flex_maybeflex(true, ev1, appr1, orig.right, orig.right)
        (MaybeFlexible(_), Flexible(ev2)) =>
          flex_maybeflex(false, ev2, appr2, orig.left, orig.left)
        (_, FkRigid) | (FkRigid, _) =>
          @lib.anomaly(@lib.str("flexible terms cannot fold to rigid ones"))
        _ => {
          // Problem: E₁[?n₁[inst₁]] = E₂[?n₂[inst₂]]; the strategy is
          // first-order unification (see the OCaml comment).
          let f1 : IseStep = i => {
            first_order(env, i, term1, term2, sk1, sk2, orig)
          }
          let f2 : IseStep = i => {
            if sp1 == sp2 {
              match ise_stack2(false, env, i, conv_f, sk1, sk2) {
                (None, Success(i2)) =>
                  Success(
                    solve_refl(
                      (flags, p, env, i, pbty, a1, a2) => {
                        let flags = match p {
                          TypeUnification => default_flags(env)
                          TermUnification => flags
                        }
                        is_success(evar_conv_x_rec(flags, env, i, pbty, a1, a2))
                      },
                      flags,
                      env,
                      i2,
                      position_problem(true, pbty),
                      sp1,
                      al1,
                      al2,
                    ),
                  )
                (_, UnifFailure(_) as x) => x
                (Some(_), _) => UnifFailure(i, NotSameArgSize)
              }
            } else {
              UnifFailure(i, NotSameHead)
            }
          }
          let f3 : IseStep = i => miller(true, (sp1, al1), appr1, appr2, i)
          let f4 : IseStep = i => miller(false, (sp2, al2), appr2, appr1, i)
          let f5 : IseStep = i => {
            // We ensure failure of consuming the stacks does not propagate
            // an error about unification of the stacks while the heads
            // themselves cannot be unified, so we return NotSameHead.
            match consume(true, appr1, appr2, i) {
              Success(_) as x => x
              UnifFailure(_) => quick_fail(i)
            }
          }
          let f6 : IseStep = i => {
            // Both sides are stuck projections: [f1] tried the left one as
            // a canonical projection, try the right one
            if has_stuck_proj(sk1) {
              cs_stuck_proj(false, appr2, appr1, i)
            } else {
              quick_fail(i)
            }
          }
          ise_try(evd, [f1, f2, f3, f4, f5, f6])
        }
      }
    }
    (Flexible(ev1), MaybeFlexible(_)) =>
      flex_maybeflex(
        true,
        ev1,
        appr1,
        appr2,
        if stack_not_purely_applicative(sk1) {
          appr2
        } else {
          orig.right
        },
      )
    (MaybeFlexible(_), Flexible(ev2)) =>
      flex_maybeflex(
        false,
        ev2,
        appr2,
        appr1,
        if stack_not_purely_applicative(sk2) {
          appr1
        } else {
          orig.left
        },
      )
    (MaybeFlexible(vsk1p), MaybeFlexible(vsk2p)) => {
      let (v2p, sk2p) = vsk2p
      let (_, sk1p) = vsk1p
      match (@engine.kind(evd, term1), @engine.kind(evd, term2)) {
        (LetIn(na1, b1, t1, c1p), LetIn(na2, b2, t2, c2p)) => {
          let f1 : IseStep = i => {
            ise_and(i, [
              i => {
                ise_try(i, [
                  i => evar_conv_x_rec(flags, env, i, CUMUL, t1, t2),
                  i => evar_conv_x_rec(flags, env, i, CUMUL, t2, t1),
                ])
              },
              i => evar_conv_x_rec(flags, env, i, CONV, b1, b2),
              i => {
                let b = nf_evar(i, b1)
                let t = nf_evar(i, t1)
                let na = @engine.name_pick_annot(na1, na2)
                evar_conv_x_rec(
                  flags,
                  env.push_rel(LocalDef(na, b, t)),
                  i,
                  pbty,
                  c1p,
                  c2p,
                )
              },
              i => exact_ise_stack2(env, i, conv_f, sk1, sk2),
            ])
          }
          let f2 : IseStep = i => {
            let out1 = whd_betaiota_deltazeta_for_iota_state(
              flags.open_ts,
              env,
              i,
              vsk1p,
            )
            let out2 = whd_betaiota_deltazeta_for_iota_state(
              flags.open_ts,
              env,
              i,
              vsk2p,
            )
            evar_eqappr_x_rec(
              rhs_is_already_stuck=false,
              tried_proj=None,
              flags,
              env,
              i,
              pbty,
              keys,
              None,
              orig,
              out1,
              out2,
            )
          }
          ise_try(evd, [f1, f2])
        }
        (Proj(p, _, c), Proj(pp, _, cp)) if p.repr == pp.repr => {
          let stacks_failed : Ref[(Stack, Stack)?] = Ref(None)
          let f1 : IseStep = i => {
            if known_stack_failure(tried_proj, sk1, sk2) {
              quick_fail(i)
            } else {
              ise_and(i, [
                i => evar_conv_x_rec(flags, env, i, CONV, c, cp),
                i => {
                  match exact_ise_stack2(env, i, conv_f, sk1, sk2) {
                    Success(_) as x => x
                    UnifFailure(_) as x => {
                      stacks_failed.val = Some((sk1, sk2))
                      x
                    }
                  }
                },
              ])
            }
          }
          let f2 : IseStep = i => {
            let tried_proj = match stacks_failed.val {
              None => tried_proj
              x => x
            }
            let out1 = whd_betaiota_deltazeta_for_iota_state(
              flags.open_ts,
              env,
              i,
              vsk1p,
            )
            let out2 = whd_betaiota_deltazeta_for_iota_state(
              flags.open_ts,
              env,
              i,
              vsk2p,
            )
            // A projection stuck on an evar is kept folded while the other
            // side is unfolded (see the OCaml comment).
            let canonical = CSTable::has_canonical_instances(env, i, p, c) ||
              CSTable::has_canonical_instances(env, i, pp, cp)
            let stuck = (st : State) => {
              canonical && @engine.is_evar(i, st.0) && has_stuck_proj(st.1)
            }
            if stuck(out2) && !stuck(out1) {
              evar_eqappr_x_rec(
                rhs_is_already_stuck=false,
                tried_proj~,
                flags,
                env,
                i,
                pbty,
                keys,
                Some(false),
                orig,
                out1,
                appr2,
              )
            } else if stuck(out1) && !stuck(out2) {
              evar_eqappr_x_rec(
                rhs_is_already_stuck=false,
                tried_proj~,
                flags,
                env,
                i,
                pbty,
                keys,
                Some(true),
                orig,
                appr1,
                out2,
              )
            } else {
              evar_eqappr_x_rec(
                rhs_is_already_stuck=false,
                tried_proj~,
                flags,
                env,
                i,
                pbty,
                keys,
                None,
                orig,
                out1,
                out2,
              )
            }
          }
          ise_try(evd, [f1, f2])
        }
        // Catch the p.c ~= p c' cases
        (Proj(p, _, c), Const(pp, _)) if env.projection_repr_constant(p.repr) ==
          pp => {
          let res = Some(
            @engine.dest_app(
              evd,
              expand_projection(env, evd, p, c, @list.List([])),
            ),
          ) catch {
            RetypeError(_) => None
            e => raise e
          }
          match res {
            Some((f1, args1)) =>
              evar_eqappr_x_rec(
                rhs_is_already_stuck=false,
                tried_proj=None,
                flags,
                env,
                evd,
                pbty,
                keys,
                None,
                orig,
                (f1, stack_append_app(args1, sk1)),
                appr2,
              )
            None => UnifFailure(evd, NotSameHead)
          }
        }
        (Const(p, _), Proj(pp, _, cp)) if p ==
          env.projection_repr_constant(pp.repr) => {
          let res = Some(
            @engine.dest_app(
              evd,
              expand_projection(env, evd, pp, cp, @list.List([])),
            ),
          ) catch {
            RetypeError(_) => None
            e => raise e
          }
          match res {
            Some((f2, args2)) =>
              evar_eqappr_x_rec(
                rhs_is_already_stuck=false,
                tried_proj=None,
                flags,
                env,
                evd,
                pbty,
                keys,
                None,
                orig,
                appr1,
                (f2, stack_append_app(args2, sk2)),
              )
            None => UnifFailure(evd, NotSameHead)
          }
        }
        (_, _) => {
          // We remember if the LHS is a reducible projection to decide if
          // we unfold left first.
          let no_cs1 : Ref[Bool] = Ref(false)
          // We remember the stacks of a pending projection which failed to
          // unify: they are not unified again while the records under the
          // projection are unfolded.
          let stacks_failed : Ref[(Stack, Stack)?] = Ref(None)
          let tried_next = () => {
            match stacks_failed.val {
              None => tried_proj
              x => x
            }
          }
          let f1 : IseStep = i => {
            // Gather the universe constraints that would make term1 and
            // term2 equal. If these only involve unifications of flexible
            // universes to other universes, allow this identification
            // (first-order unification of universes). Otherwise fallback to
            // unfolding.
            let univs = @engine.eq_constr_universes(env, evd, term1, term2)
            match univs {
              Some(univs) =>
                ise_and(i, [
                  i => {
                    Success(i.add_constraints(univs)) catch {
                      @engine.UniversesDiffer => UnifFailure(i, NotSameHead)
                      @kernel.UniverseInconsistency(_) as p =>
                        UnifFailure(i, UnifUnivInconsistency(p))
                      e => raise e
                    }
                  },
                  i => exact_ise_stack2(env, i, conv_f, sk1, sk2),
                ])
              None => UnifFailure(i, NotSameHead)
            }
          }
          let f2 : IseStep = i => {
            // The same primitive projection on both sides, one of them at
            // least unfolded, i.e. pending on the stack: without
            // parameters, they can only be related by unifying their
            // records.
            let as_proj = (appr : State) => {
              let (t, sk) = appr
              // the projection of the stack is applied to the head
              match refold_proj(i, appr) {
                Some((t, sk)) => {
                  let (p, _, c) = @engine.dest_proj(i, t)
                  Some((p, c, sk))
                }
                None =>
                  match @engine.kind(i, t) {
                    Proj(p, _, c) => Some((p, c, sk))
                    _ => None
                  }
              }
            }
            match (as_proj(appr1), as_proj(appr2)) {
              (Some((p, c, sk)), Some((pp, cp, skp))) if p.repr == pp.repr &&
                (
                  CSTable::has_canonical_instances(env, i, p, c) ||
                  CSTable::has_canonical_instances(env, i, pp, cp)
                ) => {
                // The parameters of the projections are the ones of the
                // types of the records: they are unified first, as the
                // parameters of a projection constant would be.
                let params : IseStep = i => {
                  let tys = Some(
                    (
                      get_type_of(lax=true, env, i, c),
                      get_type_of(lax=true, env, i, cp),
                    ),
                  ) catch {
                    RetypeError(_) => None
                    e => raise e
                  }
                  match tys {
                    Some((ty, typ)) =>
                      evar_conv_x_rec(flags, env, i, CONV, ty, typ)
                    None => Success(i)
                  }
                }
                if known_stack_failure(tried_proj, sk, skp) {
                  quick_fail(i)
                } else {
                  ise_and(i, [
                    params,
                    i => evar_conv_x_rec(flags, env, i, CONV, c, cp),
                    i => {
                      match exact_ise_stack2(env, i, conv_f, sk, skp) {
                        Success(_) as x => x
                        UnifFailure(_) as x => {
                          stacks_failed.val = Some((sk, skp))
                          x
                        }
                      }
                    },
                  ])
                }
              }
              _ => quick_fail(i)
            }
          }
          let f3 : IseStep = i => {
            if !flags.with_cs {
              UnifFailure(i, NoCanonicalStructure)
            } else {
              match
                get_cs(
                  env,
                  i,
                  true,
                  keys,
                  last_unfolded == Some(true),
                  appr1,
                  appr2,
                ) {
                CsResult(x) => x
                CsNoResult(b) => {
                  no_cs1.val = b
                  match
                    get_cs(
                      env,
                      i,
                      false,
                      keys,
                      last_unfolded == Some(false),
                      appr1,
                      appr2,
                    ) {
                    CsResult(x) => x
                    CsNoResult(_) => UnifFailure(i, NoCanonicalStructure)
                  }
                }
              }
            }
          }
          let f4 : IseStep = i => {
            // heuristic: unfold second argument first, exception made if
            // the first argument is a beta-redex (expand a constant only if
            // necessary) or the second argument is potentially usable as a
            // canonical projection or canonical value
            fn is_unnamed(st : State) -> Bool raise {
              let (hd, args) = st
              match @engine.kind(i, hd) {
                Var(_)
                | Construct(_)
                | Ind(_)
                | Const(_)
                | Prod(_)
                | Sort(_)
                | Int(_)
                | Float(_)
                | String(_)
                | Array(_) => stack_not_purely_applicative(args)
                CoFix(_) | Meta(_) | Rel(_) => true
                Evar(_) => stack_not_purely_applicative(args)
                // false (* immediate solution without Canon Struct *)
                Lambda(_) => {
                  guard args.is_empty() else {
                    abort("Evarconv.evar_eqappr_x: is_unnamed")
                  }
                  true
                }
                LetIn(_, b, _, c) =>
                  is_unnamed(
                    whd_betaiota_deltazeta_for_iota_state(
                      flags.open_ts,
                      env,
                      i,
                      (@engine.Vars::subst1(b, c), args),
                    ),
                  )
                Fix(_) => true // Partially applied fix can be the result of a whd call
                Proj(p, _, _) =>
                  p.unfolded || stack_not_purely_applicative(args)
                Case(_) | App(_) | Cast(_) =>
                  abort("Evarconv.evar_eqappr_x: is_unnamed")
              }
            }

            let rhs_is_stuck_and_unnamed = () => {
              let applicative_stack = stack_strip_app(sk2p).0
              is_unnamed(
                whd_betaiota_deltazeta_for_iota_state(
                  flags.open_ts,
                  env,
                  i,
                  (v2p, applicative_stack),
                ),
              )
            }
            let rhs_is_already_stuck = rhs_is_already_stuck ||
              rhs_is_stuck_and_unnamed()
            let b = @engine.is_lambda(i, term1) ||
              (rhs_is_already_stuck && !stack_not_purely_applicative(sk1p))
            ise_try(i, [
              i => {
                if b || no_cs1.val {
                  evar_eqappr_x_rec(
                    rhs_is_already_stuck=false,
                    tried_proj=tried_next(),
                    flags,
                    env,
                    i,
                    pbty,
                    keys,
                    Some(false),
                    orig,
                    whd_betaiota_deltazeta_for_iota_state(
                      flags.open_ts,
                      env,
                      i,
                      vsk1p,
                    ),
                    appr2,
                  )
                } else {
                  quick_fail(i)
                }
              },
              i => {
                if b {
                  quick_fail(i)
                } else {
                  evar_eqappr_x_rec(
                    rhs_is_already_stuck=false,
                    tried_proj=tried_next(),
                    flags,
                    env,
                    i,
                    pbty,
                    keys,
                    Some(true),
                    orig,
                    appr1,
                    whd_betaiota_deltazeta_for_iota_state(
                      flags.open_ts,
                      env,
                      i,
                      vsk2p,
                    ),
                  )
                }
              },
            ])
          }
          ise_try(evd, [f1, f2, f3, f4])
        }
      }
    }
    (FkRigid, FkRigid) if @engine.is_lambda(evd, term1) &&
      @engine.is_lambda(evd, term2) => {
      let (na1, c1, c1p) = @engine.dest_lambda(evd, term1)
      let (na2, c2, c2p) = @engine.dest_lambda(evd, term2)
      ise_and(evd, [
        i => evar_conv_x_rec(flags, env, i, CONV, c1, c2),
        i => {
          let c = nf_evar(i, c1)
          let na = @engine.name_pick_annot(na1, na2)
          evar_conv_x_rec(
            flags,
            env.push_rel(LocalAssum(na, c)),
            i,
            CONV,
            c1p,
            c2p,
          )
        },
        // When in modulo_betaiota = false case, lambda's are not reduced
        i => exact_ise_stack2(env, i, conv_f, sk1, sk2),
      ])
    }
    (Flexible(ev1), FkRigid) =>
      if stack_not_purely_applicative(sk1) {
        flex_rigid(true, ev1, appr1, appr2)
      } else {
        let appr2 = orig.right
        let (t2, sk2) = appr2
        match flex_kind_of_term(flags, env, evd, t2, sk2) {
          Flexible(_) =>
            @lib.anomaly(@lib.str("rigid terms can not fold to flexible ones"))
          MaybeFlexible(_) => flex_maybeflex(true, ev1, appr1, appr2, appr2)
          FkRigid => flex_rigid(true, ev1, appr1, appr2)
        }
      }
    (FkRigid, Flexible(ev2)) =>
      if stack_not_purely_applicative(sk2) {
        flex_rigid(false, ev2, appr2, appr1)
      } else {
        let appr1 = orig.left
        let (t1, sk1) = appr1
        match flex_kind_of_term(flags, env, evd, t1, sk1) {
          Flexible(_) =>
            @lib.anomaly(@lib.str("rigid terms can not fold to flexible ones"))
          MaybeFlexible(_) => flex_maybeflex(false, ev2, appr2, appr1, appr1)
          FkRigid => flex_rigid(false, ev2, appr2, appr1)
        }
      }
    (MaybeFlexible(vsk1p), FkRigid) => {
      let f3 : IseStep = i => {
        if !flags.with_cs {
          UnifFailure(i, NoCanonicalStructure)
        } else {
          match get_cs(env, i, true, keys, false, appr1, appr2) {
            CsResult(x) => x
            CsNoResult(_) => UnifFailure(i, NoCanonicalStructure)
          }
        }
      }
      let f4 : IseStep = i => {
        evar_eqappr_x_rec(
          rhs_is_already_stuck=false,
          tried_proj=None,
          flags,
          env,
          i,
          pbty,
          keys,
          Some(false),
          orig,
          whd_betaiota_deltazeta_for_iota_state(flags.open_ts, env, i, vsk1p),
          appr2,
        )
      }
      ise_try(evd, [f3, f4])
    }
    (FkRigid, MaybeFlexible(vsk2p)) => {
      let f3 : IseStep = i => {
        if !flags.with_cs {
          UnifFailure(i, NoCanonicalStructure)
        } else {
          match get_cs(env, i, false, keys, false, appr1, appr2) {
            CsResult(x) => x
            CsNoResult(_) => UnifFailure(i, NoCanonicalStructure)
          }
        }
      }
      let f4 : IseStep = i => {
        evar_eqappr_x_rec(
          rhs_is_already_stuck=false,
          tried_proj=None,
          flags,
          env,
          i,
          pbty,
          keys,
          Some(true),
          orig,
          appr1,
          whd_betaiota_deltazeta_for_iota_state(flags.open_ts, env, i, vsk2p),
        )
      }
      ise_try(evd, [f3, f4])
    }
    // Eta-expansion
    (FkRigid, _) if @engine.is_lambda(evd, term1) && sk1.is_empty() => // if ever ill-typed
      eta_lambda(env, evd, true, term1, (term2, sk2))
    (_, FkRigid) if @engine.is_lambda(evd, term2) && sk2.is_empty() => // if ever ill-typed
      eta_lambda(env, evd, false, term2, (term1, sk1))
    (FkRigid, FkRigid) =>
      match (@engine.kind(evd, term1), @engine.kind(evd, term2)) {
        (Sort(s1), Sort(s2)) if app_empty =>
          try {
            let evdp = if pbty is CONV {
              evd.set_eq_sort(s1, s2)
            } else {
              evd.set_leq_sort(s1, s2)
            }
            Success(evdp)
          } catch {
            @kernel.UniverseInconsistency(_) as p =>
              UnifFailure(evd, UnifUnivInconsistency(p))
            e if @lib.CErrors::noncritical(e) => UnifFailure(evd, NotSameHead)
            e => raise e
          }
        (Prod(n1, c1, c1p), Prod(n2, c2, c2p)) if app_empty =>
          ise_and(evd, [
            i => evar_conv_x_rec(flags, env, i, CONV, c1, c2),
            i => {
              let c = nf_evar(i, c1)
              let na = @engine.name_pick_annot(n1, n2)
              evar_conv_x_rec(
                flags,
                env.push_rel(LocalAssum(na, c)),
                i,
                pbty,
                c1p,
                c2p,
              )
            },
          ])
        (Rel(x1), Rel(x2)) =>
          if x1 == x2 {
            exact_ise_stack2(env, evd, conv_f, sk1, sk2)
          } else {
            UnifFailure(evd, NotSameHead)
          }
        (Var(var1), Var(var2)) =>
          if var1 == var2 {
            exact_ise_stack2(env, evd, conv_f, sk1, sk2)
          } else {
            UnifFailure(evd, NotSameHead)
          }
        (Const(_), Const(_))
        | (Ind(_), Ind(_))
        | (Construct(_), Construct(_))
        | (Int(_), Int(_))
        | (Float(_), Float(_))
        | (String(_), String(_))
        | (Array(_), Array(_)) => rigids(env, evd, sk1, term1, sk2, term2)
        (Evar(sp1, al1), Evar(sp2, al2)) =>
          // Frozen evars
          if sp1 == sp2 {
            match ise_stack2(false, env, evd, conv_f, sk1, sk2) {
              (None, Success(i2)) => {
                let al1 = @engine.expand_existential(i2, (sp1, al1))
                let al2 = @engine.expand_existential(i2, (sp2, al2))
                ise_inst2(
                  i2,
                  (i2, a, b) => evar_conv_x_rec(flags, env, i2, CONV, a, b),
                  al1,
                  al2,
                )
              }
              (_, UnifFailure(_) as x) => x
              (Some(_), _) => UnifFailure(evd, NotSameArgSize)
            }
          } else {
            UnifFailure(evd, NotSameHead)
          }
        (Construct(cstr, cu), _) =>
          eta_constructor(flags, env, evd, (cstr, cu), sk1, (term2, sk2))
        (_, Construct(cstr, cu)) =>
          eta_constructor(flags, env, evd, (cstr, cu), sk2, (term1, sk1))
        (Fix(fix1), Fix(fix2)) =>
          // Partially applied fixs
          if fix1.index == fix2.index && fix1.recindxs == fix2.recindxs {
            ise_and(evd, [
              i => {
                ise_array2(
                  i,
                  (ip, a, b) => evar_conv_x_rec(flags, env, ip, CONV, a, b),
                  fix1.decl.types,
                  fix2.decl.types,
                )
              },
              i => {
                ise_array2(
                  i,
                  (ip, a, b) => {
                    evar_conv_x_rec(
                      flags,
                      env.push_rec_types(fix1.decl),
                      ip,
                      CONV,
                      a,
                      b,
                    )
                  },
                  fix1.decl.bodies,
                  fix2.decl.bodies,
                )
              },
              i => exact_ise_stack2(env, i, conv_f, sk1, sk2),
            ])
          } else {
            UnifFailure(evd, NotSameHead)
          }
        (CoFix(cofix1), CoFix(cofix2)) =>
          if cofix1.index == cofix2.index {
            ise_and(evd, [
              i => {
                ise_array2(
                  i,
                  (i, a, b) => evar_conv_x_rec(flags, env, i, CONV, a, b),
                  cofix1.decl.types,
                  cofix2.decl.types,
                )
              },
              i => {
                ise_array2(
                  i,
                  (i, a, b) => {
                    evar_conv_x_rec(
                      flags,
                      env.push_rec_types(cofix1.decl),
                      i,
                      CONV,
                      a,
                      b,
                    )
                  },
                  cofix1.decl.bodies,
                  cofix2.decl.bodies,
                )
              },
              i => exact_ise_stack2(env, i, conv_f, sk1, sk2),
            ])
          } else {
            UnifFailure(evd, NotSameHead)
          }
        (Meta(_), _) | (_, Meta(_)) =>
          match ise_stack2(true, env, evd, conv_f, sk1, sk2) {
            (_, UnifFailure(_) as x) => x
            (None, Success(i2)) =>
              evar_conv_x_rec(flags, env, i2, CONV, term1, term2)
            (Some((sk1p, sk2p)), Success(i2)) =>
              evar_conv_x_rec(
                flags,
                env,
                i2,
                CONV,
                stack_zip(i2, (term1, sk1p)),
                stack_zip(i2, (term2, sk2p)),
              )
          }
        (Proj(p1, _, c1), Proj(p2, _, c2)) if p1.repr == p2.repr =>
          match ise_stack2(true, env, evd, conv_f, sk1, sk2) {
            (_, UnifFailure(_) as x) => x
            (None, Success(i2)) => evar_conv_x_rec(flags, env, i2, CONV, c1, c2)
            (Some(_), Success(_)) => UnifFailure(evd, NotSameHead)
          }
        // Catch the c.(p) ~= p c' cases
        (Proj(p1, _, c1), Const(p2, _)) if env.projection_repr_constant(p1.repr) ==
          p2 => {
          let c1 = Some(
            @engine.dest_app(
              evd,
              expand_projection(env, evd, p1, c1, @list.List([])),
            ),
          ) catch {
            RetypeError(_) => None
            e => raise e
          }
          match c1 {
            Some((c1, new_args)) =>
              rigids(env, evd, stack_append_app(new_args, sk1), c1, sk2, term2)
            None => UnifFailure(evd, NotSameHead)
          }
        }
        (Const(p1, _), Proj(p2, _, c2)) if p1 ==
          env.projection_repr_constant(p2.repr) => {
          let c2 = Some(
            @engine.dest_app(
              evd,
              expand_projection(env, evd, p2, c2, @list.List([])),
            ),
          ) catch {
            RetypeError(_) => None
            e => raise e
          }
          match c2 {
            Some((c2, new_args)) =>
              rigids(env, evd, sk1, term1, stack_append_app(new_args, sk2), c2)
            None => UnifFailure(evd, NotSameHead)
          }
        }
        (
          Ind(_)
          | Sort(_)
          | Prod(_)
          | CoFix(_)
          | Fix(_)
          | Rel(_)
          | Var(_)
          | Const(_)
          | Int(_)
          | Float(_)
          | String(_)
          | Array(_)
          | Evar(_)
          | Lambda(_),
          _,
        ) => UnifFailure(evd, NotSameHead)
        (
          _,
          Ind(_)
          | Sort(_)
          | Prod(_)
          | CoFix(_)
          | Fix(_)
          | Rel(_)
          | Var(_)
          | Const(_)
          | Int(_)
          | Array(_)
          | Evar(_)
          | Lambda(_),
        ) => UnifFailure(evd, NotSameHead)
        (Case(_), _) => UnifFailure(evd, NotSameHead)
        (Proj(_), _) => UnifFailure(evd, NotSameHead)
        (App(_) | Cast(_), _) => abort("Evarconv.evar_eqappr_x: App/Cast")
        (LetIn(_), _) => abort("Evarconv.evar_eqappr_x: LetIn")
      }
  }
}

///|
/// [conv_record flags env (evd,(h1,h2),c,bs,(params,params1),(us,us2),
/// (sk1,sk2),c1,(n,t2))]: tries to unify the states
/// (proji params1 c1 | sk1) = (proji params2 (c (?xs:bs)) | sk2) and the
/// terms h us = h2 us2 (see the OCaml comment).
fn conv_record(
  flags : UnifyFlags,
  env : @kernel.Env,
  s : ConvRecordResult,
) -> UnificationResult raise {
  let (
    evd,
    (h1, h2),
    c,
    bs,
    (params, params1),
    (us, us2),
    (sk1, sk2),
    c1,
    (n, t2),
  ) = s
  debug_canonical_unification(() => {
    @lib.v(
      0,
      @lib.str("solve canonical projection") +
      @lib.fnl() +
      pr_cs_field("instance", pr_cs_constr(env, evd, c)) +
      @lib.fnl() +
      pr_cs_field("registered head", pr_cs_constr(env, evd, h1)) +
      @lib.fnl() +
      pr_cs_field("rhs head", pr_cs_constr(env, evd, h2)) +
      @lib.fnl() +
      pr_cs_field("stored key args", pr_cs_constr_list(env, evd, us)) +
      @lib.fnl() +
      pr_cs_field("matched rhs args", pr_cs_constr_list(env, evd, us2)) +
      @lib.fnl() +
      pr_cs_field("projection stack", pr_cs_stack(env, evd, sk1)) +
      @lib.fnl() +
      pr_cs_field("rhs stack", pr_cs_stack(env, evd, sk2)),
    )
  })
  let conv_f : StackUnifier = (env, i, pb, a, b) => {
    evar_conv_x_rec(flags, env, i, pb, a, b)
  }
  let result = if stack_compare_shape(sk1, sk2) {
    let mut i = evd
    let mut ks : @list.List[@kernel.Constr] = @list.List([])
    let mut m = bs.length()
    let mut test_step : IseStep = i => Success(i)
    for b in bs {
      if n == Some(m) {
        let ty = get_type_of(env, i, t2)
        let ksb = ks
        test_step = i => {
          evar_conv_x_rec(
            flags,
            env,
            i,
            CUMUL,
            ty,
            @engine.Vars::substl(ksb.to_array(), b),
          )
        }
        ks = ks.prepend(t2)
        m = m - 1
      } else {
        let dloc : (@lib.Loc?, @engine.EvarKind) = (None, InternalHole)
        let ty = @engine.Vars::substl(ks.to_array(), b)
        let typeclass_candidate = is_maybe_class_type(env, i, ty)
        let (i2, ev) = @engine.new_evar(
          typeclass_candidate~,
          env,
          i,
          src=dloc,
          ty,
        )
        i = i2
        ks = ks.prepend(ev)
        m = m - 1
      }
    }
    let evdp = i
    let ks = ks
    let test_step = test_step
    let ksa = ks.to_array()
    let app = @kernel.mk_app(c, ksa.rev())
    let unif_params : Array[IseStep] = match params1 {
      None => []
      Some(params1) =>
        [
          i => {
            ise_list2(
              i,
              (ip, x1, x) => {
                evar_conv_x_rec(
                  flags,
                  env,
                  ip,
                  CONV,
                  x1,
                  @engine.Vars::substl(ksa, x),
                )
              },
              params1,
              params,
            )
          },
        ]
    }
    let steps : Array[IseStep] = [
      i => {
        ise_list2(
          i,
          (ip, u1, u) => {
            evar_conv_x_rec(
              flags,
              env,
              ip,
              CONV,
              u1,
              @engine.Vars::substl(ksa, u),
            )
          },
          us2,
          us,
        )
      },
      i => evar_conv_x_rec(flags, env, i, CONV, c1, app),
      i => exact_ise_stack2(env, i, conv_f, sk1, sk2),
      test_step,
      i => {
        evar_conv_x_rec(
          flags,
          env,
          i,
          CONV,
          h2,
          @engine.decompose_app_e(i, @engine.Vars::substl(ksa, h1)).0,
        )
      },
    ]
    let all_steps = unif_params.copy()
    all_steps.append(steps)
    ise_and(evdp, all_steps)
  } else {
    UnifFailure(evd, NotSameHead) // dummy
  }
  debug_canonical_unification(() => {
    match result {
      Success(_) => @lib.str("canonical projection solved")
      UnifFailure(_) => @lib.str("canonical projection failed")
    }
  })
  result
}

///|
/// [eta_constructor flags env evd ((ind, i), u) sk1 (term2,sk2)]: reduces
/// an equation <Construct(ind,i)|sk1> == <term2|sk2> to the equations
/// [arg_i = Proj_i (sk2[term2])] where [sk1] is [params args].
fn eta_constructor(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cu : (@kernel.Constructor, @kernel.Instance),
  sk1 : Stack,
  appr2 : State,
) -> UnificationResult raise {
  let (cstr, u) = cu
  let (term2, sk2) = appr2
  let ind = cstr.ind
  let mib = env.lookup_mind(ind.mind)
  match env.get_projections(ind) {
    Some(projs) if mib.mind_finite is BiFinite => {
      let pars = mib.mind_nparams
      match stack_list_of_app_stack(sk1) {
        None => UnifFailure(evd, NotSameHead)
        Some(l1) =>
          // [List.skipn]: partially applied constructor
          if l1.length() < pars {
            UnifFailure(evd, NotSameHead)
          } else {
            let l1p = l1.drop(pars)
            let l2p = {
              let term = stack_zip(evd, (term2, sk2))
              @list.List(
                projs.map(pr => {
                  let (p, r) = pr
                  let r = @engine.Vars::subst_instance_relevance(
                    u,
                    @engine.ERelevance::make(r),
                  )
                  @engine.mk_proj({ repr: p, unfolded: false, }, r, term)
                }),
              )
            }
            let f = (
              i : @engine.EvarMap,
              t1 : @kernel.Constr,
              t2 : @kernel.Constr,
            ) => {
              evar_conv_x_rec(
                { ..flags, with_cs: false, },
                env,
                i,
                CONV,
                t1,
                t2,
              )
            }
            ise_list2(evd, f, l1p, l2p)
          }
      }
    }
    _ => UnifFailure(evd, NotSameHead)
  }
}

///|
/// [evar_eqappr_x ?rhs_is_already_stuck flags env evd pbty keys
/// lastUnfolded orig appr1 appr2] (exposed for debugging).
pub fn evar_eqappr_x(
  rhs_is_already_stuck~ : Bool = false,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : @kernel.ConvPb,
  keys : CsKeysCache,
  last_unfolded : Bool?,
  orig : Orig,
  appr1 : State,
  appr2 : State,
) -> UnificationResult raise {
  evar_eqappr_x_rec(
    rhs_is_already_stuck~,
    tried_proj=None,
    flags,
    env,
    evd,
    pbty,
    keys,
    last_unfolded,
    orig,
    appr1,
    appr2,
  )
}

///|
/// The [evar_conv_x] with debug messages (before the hook).
fn evar_conv_x_debug(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : @kernel.ConvPb,
  term1 : @kernel.Constr,
  term2 : @kernel.Constr,
) -> UnificationResult raise {
  debug_unification(() => {
    @lib.str("Starting unification:") +
    @lib.spc() +
    @engine.Internal::print_constr_env(env, evd, term1) +
    (match pbty {
      CONV => @lib.strbrk(" =~= ")
      CUMUL => @lib.strbrk(" <~= ")
    }) +
    @engine.Internal::print_constr_env(env, evd, term2)
  })
  let res = evar_conv_x_rec(flags, env, evd, pbty, term1, term2)
  debug_unification(() => {
    let success = match res {
      Success(_) => "success"
      UnifFailure(_) => "failure"
    }
    @lib.str("Leaving unification with ") + @lib.str(success)
  })
  res
}

///|
/// [evar_unify]: [conv_fun evar_conv_x] (an [Evarsolve.unifier]).
pub fn evar_unify(
  flags : UnifyFlags,
  kind : UnificationKind,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : @kernel.ConvPb,
  term1 : @kernel.Constr,
  term2 : @kernel.Constr,
) -> UnificationResult raise {
  conv_fun((flags, env, evd, pbty, t1, t2) => {
    evar_conv_x_debug(flags, env, evd, pbty, t1, t2)
  })(flags, kind, env, evd, pbty, term1, term2)
}

///|
/// [evar_unify] as an [Evarsolve.unifier] value.
fn evar_unify_unifier() -> Unifier {
  (flags, kind, env, evd, pbty, t1, t2) => {
    evar_unify(flags, kind, env, evd, pbty, t1, t2)
  }
}

///|
/// [evar_conv_hook]
let evar_conv_hook : Ref[UnifyFun] = Ref((flags, env, evd, pbty, t1, t2) => {
  evar_conv_x_debug(flags, env, evd, pbty, t1, t2)
})

///|
/// [set_evar_conv f]: override the default [evar_conv_x] algorithm.
pub fn set_evar_conv(f : UnifyFun) -> Unit {
  evar_conv_hook.val = f
}

///|
/// [evar_conv_x flags env evd pbty term1 term2]: the default unification
/// algorithm with evars and universes (through [set_evar_conv]'s hook).
pub fn evar_conv_x(
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : @kernel.ConvPb,
  term1 : @kernel.Constr,
  term2 : @kernel.Constr,
) -> UnificationResult raise {
  (evar_conv_hook.val)(flags, env, evd, pbty, term1, term2)
}
