// Port of pretyping/unification.ml (part 2): first-order unification
// ([unify_0_with_initial_metas]) and its inner functions. See the header of
// unification.mbt for the deviations; the inner functions are the
// top-level functions [u0_*] taking the context [U0Ctx].

///|
/// The values the inner functions of [unify_0_with_initial_metas] close
/// over.
priv struct U0Ctx {
  subst : Subst0
  env : @kernel.Env
  flags : CoreUnifyFlags
  m : (@kernel.Constr, MaybeGround)
  n : (@kernel.Constr, MaybeGround)
}

///|
type U0Evars = @list.List[
  ((@kernel.Env, Int32), (Int32, @clib.SList[@kernel.Constr]), @kernel.Constr),
]

///|
/// [Array.fold_left2 f init a1 a2] (raises [Invalid_argument]).
fn[A, B, C] unif_array_fold2(
  a1 : Array[A],
  a2 : Array[B],
  init : C,
  f : (C, A, B) -> C raise,
) -> C raise {
  guard a1.length() == a2.length() else {
    raise @clib.InvalidArgument("Array.fold_left2")
  }
  let mut acc = init
  for i in 0..<a1.length() {
    acc = f(acc, a1[i], a2[i])
  }
  acc
}

///|
/// [Id.Pred.subset] & co.
fn[A : Compare] unif_pred_subset(
  p1 : @kernel.Pred[A],
  p2 : @kernel.Pred[A],
) -> Bool {
  match (p1, p2) {
    (Finite(s1), Finite(s2)) => s1.is_subset(s2)
    (Finite(s1), Cofinite(s2)) => s1.is_disjoint(s2)
    (Cofinite(_), Finite(_)) => false
    (Cofinite(s1), Cofinite(s2)) => s2.is_subset(s1)
  }
}

///|
fn u0_mk_expand_subst(
  ctx : U0Ctx,
  substn : Subst0,
) -> (Meta, @list.List[Metabinding], U0Evars) {
  let metasubst = if ctx.flags.use_metas_eagerly_in_conv_on_closed_terms {
    substn.subst_metas
  } else {
    ctx.subst.subst_metas
  }
  let evarsubst = if ctx.flags.use_evars_eagerly_in_conv_on_closed_terms {
    substn.subst_evars
  } else {
    ctx.subst.subst_evars
  }
  (substn.subst_metam, metasubst, evarsubst)
}

///|
/// Conversion of [cM] and [cN] when they are closed, up to the instances of
/// metas and evars known initially (or currently, depending on the flags).
fn u0_conv_on_closed_terms(
  ctx : U0Ctx,
  curenv : @kernel.Env,
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  cM : @kernel.Constr,
  cN : @kernel.Constr,
) -> Subst0? raise {
  let flags = ctx.flags
  let sigma = substn.subst_sigma
  if unif_subterm_restriction(opt, flags) {
    return None
  }
  match flags.modulo_conv_on_closed_terms {
    None => None
    Some(convflags) => {
      let subst = u0_mk_expand_subst(ctx, substn)
      match unif_subst_defined_metas_evars(sigma, subst, cM) {
        None => None // some undefined Metas in cM
        Some(m1) =>
          match unif_subst_defined_metas_evars(sigma, subst, cN) {
            None => None // some undefined Metas in cN
            Some(n1) => {
              // No subterm restriction there, too much incompatibilities
              if opt.with_types {
                try {
                  // Ensure we call conversion on terms of the same type
                  let tyM = get_type_of(curenv, lax=true, sigma, m1)
                  let tyN = get_type_of(curenv, lax=true, sigma, n1)
                  unif_check_compatibility_nounivs(
                    curenv, flags, substn, tyM, tyN,
                  )
                } catch {
                  // Renounce, maybe metas/evars prevents typing
                  RetypeError(_) => ()
                  e => raise e
                }
              }
              match infer_conv(pb~, ts=convflags, curenv, sigma, m1, n1) {
                Some(sigma) => Some(unif_push_sigma(sigma, substn))
                None =>
                  if @engine.is_ground_term(sigma, m1) &&
                    @engine.is_ground_term(sigma, n1) {
                    error_cannot_unify(curenv, sigma, (cM, cN))
                  } else {
                    None
                  }
              }
            }
          }
      }
    }
  }
}

///|
/// [unirec_rec ?orig curenvnb pb opt substn ?nargs curm curn]: [orig]
/// holds, for each side, the term it was before it got reduced or unfolded,
/// if that term was headed by a primitive projection whose record may
/// matter for canonical structure inference.
fn u0_unirec_rec(
  ctx : U0Ctx,
  orig : UnifOrig,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  nargs : Int32,
  curm : @kernel.Constr,
  curn : @kernel.Constr,
) -> Subst0 raise {
  match orig {
    (NoOrig | UsedOrig, NoOrig | UsedOrig, _) =>
      u0_unirec_body(ctx, curenvnb, pb, opt, substn, nargs, orig, curm, curn)
    (origm, orign, tried) => {
      let sigma = substn.subst_sigma
      let is_flexible = (c : @kernel.Constr) => {
        let c = @engine.whd_head_evar(sigma, c)
        match @engine.kind(sigma, @engine.decompose_app_e(sigma, c).0) {
          Meta(_) => true
          Evar(evk, _) => unif_is_evar_allowed(sigma, ctx.flags, evk)
          _ => false
        }
      }
      let flexm = is_flexible(curm)
      let flexn = is_flexible(curn)
      match (origm, orign) {
        (_, Orig(origN)) if flexm && !flexn => {
          let orig = (origm, UsedOrig, tried)
          u0_unirec_body(
            ctx, curenvnb, pb, opt, substn, nargs, orig, curm, origN,
          ) catch {
            ex if precatchable_exception(ex) =>
              u0_unirec_body(
                ctx, curenvnb, pb, opt, substn, nargs, orig, curm, curn,
              )
            ex => raise ex
          }
        }
        (Orig(origM), _) if flexn && !flexm => {
          let orig = (UsedOrig, orign, tried)
          u0_unirec_body(
            ctx, curenvnb, pb, opt, substn, nargs, orig, origM, curn,
          ) catch {
            ex if precatchable_exception(ex) =>
              u0_unirec_body(
                ctx, curenvnb, pb, opt, substn, nargs, orig, curm, curn,
              )
            ex => raise ex
          }
        }
        _ =>
          u0_unirec_body(
            ctx, curenvnb, pb, opt, substn, nargs, orig, curm, curn,
          )
      }
    }
  }
}

///|
fn u0_is_pattern_head(
  ctx : U0Ctx,
  sigma : @engine.EvarMap,
  nb : Int32,
  f : @kernel.Constr,
  l : Array[@kernel.Constr],
) -> Bool {
  (
    @engine.is_meta(sigma, f) &&
    unif_use_metas_pattern_unification(sigma, ctx.flags, nb, l)
  ) ||
  (
    unif_use_evars_pattern_unification(ctx.flags) &&
    unif_is_allowed_evar(sigma, ctx.flags, f)
  )
}

///|
fn u0_unirec_body(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  nargs : Int32,
  orig : UnifOrig,
  curm : @kernel.Constr,
  curn : @kernel.Constr,
) -> Subst0 raise {
  let flags = ctx.flags
  let (curenv, nb) = curenvnb
  let sigma = substn.subst_sigma
  let cM = @engine.whd_head_evar(sigma, curm)
  let cN = @engine.whd_head_evar(sigma, curn)
  unif_debug_tactic_unification(() => {
    @engine.Internal::print_constr_env(curenv, sigma, cM) +
    @lib.strbrk(" ~= ") +
    @engine.Internal::print_constr_env(curenv, sigma, cN)
  })
  match (@engine.kind(sigma, cM), @engine.kind(sigma, cN)) {
    (Meta(k1), Meta(k2)) =>
      if k1 == k2 {
        substn
      } else {
        let (stM, stN) = unif_extract_instance_status(pb)
        let sigma = if opt.with_types && flags.check_applied_meta_types {
          let tyM = substn.subst_metam.meta_type(curenv, sigma, k1)
          let tyN = substn.subst_metam.meta_type(curenv, sigma, k2)
          let (l, r) = if k2 < k1 { (tyN, tyM) } else { (tyM, tyN) }
          unif_check_compatibility(curenv, CUMUL, flags, substn, l, r)
        } else {
          sigma
        }
        if k2 < k1 {
          unif_push_metas(sigma, (k1, cN, stN), substn)
        } else {
          unif_push_metas(sigma, (k2, cM, stM), substn)
        }
      }
    (Meta(k), _) if !@engine.occur_metavariable(sigma, k, cN) => {
      // helps early trying alternatives
      let sigma = if opt.with_types && flags.check_applied_meta_types {
        try {
          let tyM = substn.subst_metam.meta_type(curenv, sigma, k)
          let tyN = unif_get_type_of_with_metas(
            substn.subst_metam,
            lax=true,
            curenv,
            sigma,
            cN,
          )
          unif_check_compatibility(curenv, CUMUL, flags, substn, tyN, tyM)
        } catch {
          // Renounce, maybe metas/evars prevents typing
          RetypeError(_) => sigma
          e => raise e
        }
      } else {
        sigma
      }
      // Here we check that [cN] does not contain any local variables
      if nb == 0 {
        unif_push_metas(
          sigma,
          (k, cN, unif_extract_instance_status(pb).1),
          substn,
        )
      } else if @engine.Vars::noccur_between(sigma, 1, nb, cN) {
        unif_push_metas(
          sigma,
          (k, @engine.Vars::lift(-nb, cN), unif_extract_instance_status(pb).1),
          substn,
        )
      } else {
        unif_error_cannot_unify_local(curenv, sigma, (ctx.m, ctx.n, cN))
      }
    }
    (_, Meta(k)) if !@engine.occur_metavariable(sigma, k, cM) => {
      // helps early trying alternatives
      let sigma = if opt.with_types && flags.check_applied_meta_types {
        try {
          let tyM = unif_get_type_of_with_metas(
            substn.subst_metam,
            lax=true,
            curenv,
            sigma,
            cM,
          )
          let tyN = substn.subst_metam.meta_type(curenv, sigma, k)
          unif_check_compatibility(curenv, CUMUL, flags, substn, tyM, tyN)
        } catch {
          // Renounce, maybe metas/evars prevents typing
          RetypeError(_) => sigma
          e => raise e
        }
      } else {
        sigma
      }
      // Here we check that [cM] does not contain any local variables
      if nb == 0 {
        unif_push_metas(
          sigma,
          (k, cM, unif_extract_instance_status(pb).0),
          substn,
        )
      } else if @engine.Vars::noccur_between(sigma, 1, nb, cM) {
        unif_push_metas(
          sigma,
          (k, @engine.Vars::lift(-nb, cM), unif_extract_instance_status(pb).0),
          substn,
        )
      } else {
        unif_error_cannot_unify_local(curenv, sigma, (ctx.m, ctx.n, cM))
      }
    }
    (Evar(evk, args), Evar(evk1, _)) if unif_is_evar_allowed(sigma, flags, evk) &&
      evk == evk1 =>
      match unif_constr_cmp(pb, ctx.env, sigma, flags, cM, cN) {
        Some(sigma) => unif_push_sigma(sigma, substn)
        None => unif_push_evars(sigma, (curenvnb, (evk, args), cN), substn)
      }
    (Evar(evk, args), _) if unif_is_evar_allowed(sigma, flags, evk) &&
      !@engine.occur_evar(sigma, evk, cN) => {
      let cmvars = @engine.free_rels(sigma, cM)
      let cnvars = @engine.free_rels(sigma, cN)
      if cnvars.is_subset(cmvars) {
        unif_push_evars(sigma, (curenvnb, (evk, args), cN), substn)
      } else {
        unif_error_cannot_unify_local(curenv, sigma, (ctx.m, ctx.n, cN))
      }
    }
    (_, Evar(evk, args)) if unif_is_evar_allowed(sigma, flags, evk) &&
      !@engine.occur_evar(sigma, evk, cM) => {
      let cmvars = @engine.free_rels(sigma, cM)
      let cnvars = @engine.free_rels(sigma, cN)
      if cmvars.is_subset(cnvars) {
        unif_push_evars(sigma, (curenvnb, (evk, args), cM), substn)
      } else {
        unif_error_cannot_unify_local(curenv, sigma, (ctx.m, ctx.n, cN))
      }
    }
    (Sort(s1), Sort(s2)) =>
      try {
        let sigma1 = if pb == CUMUL {
          sigma.set_leq_sort(s1, s2)
        } else {
          sigma.set_eq_sort(s1, s2)
        }
        unif_push_sigma(sigma1, substn)
      } catch {
        e if @lib.CErrors::noncritical(e) =>
          error_cannot_unify(curenv, sigma, (ctx.m.0, ctx.n.0))
        e => raise e
      }
    (Lambda(na, t1, c1), Lambda(_, t2, c2)) =>
      u0_unirec_rec(
        ctx,
        unif_no_orig,
        unif_push((na, t1), curenvnb),
        CONV,
        { ..opt, at_top: true, },
        u0_unirec_rec(
          ctx,
          unif_no_orig,
          curenvnb,
          CONV,
          { ..opt, at_top: true, with_types: false, },
          substn,
          0,
          t1,
          t2,
        ),
        0,
        c1,
        c2,
      )
    (Prod(na, t1, c1), Prod(_, t2, c2)) =>
      u0_unirec_rec(
        ctx,
        unif_no_orig,
        unif_push((na, t1), curenvnb),
        pb,
        { ..opt, at_top: true, },
        u0_unirec_rec(
          ctx,
          unif_no_orig,
          curenvnb,
          CONV,
          { ..opt, at_top: true, with_types: false, },
          substn,
          0,
          t1,
          t2,
        ),
        0,
        c1,
        c2,
      )
    (LetIn(_, a, _, c), _) =>
      u0_unirec_rec(
        ctx,
        orig,
        curenvnb,
        pb,
        opt,
        substn,
        0,
        @engine.Vars::subst1(a, c),
        cN,
      )
    (_, LetIn(_, a, _, c)) =>
      u0_unirec_rec(
        ctx,
        orig,
        curenvnb,
        pb,
        opt,
        substn,
        0,
        cM,
        @engine.Vars::subst1(a, c),
      )
    // Fast path for projections.
    (Proj(p1, _, c1), Proj(p2, _, c2)) if ctx.env.projection_repr_constant(
        p1.repr,
      ) ==
      ctx.env.projection_repr_constant(p2.repr) =>
      u0_unify_same_proj(
        ctx,
        curenvnb,
        CONV,
        { ..opt, at_top: true, },
        substn,
        c1,
        c2,
      ) catch {
        ex if precatchable_exception(ex) =>
          u0_unify_not_same_head(
            ctx, curenvnb, pb, opt, substn, nargs, orig, cM, cN,
          )
        ex => raise ex
      }
    // eta-expansion
    (Lambda(na, t1, c1), _) if flags.modulo_eta =>
      u0_unirec_rec(
        ctx,
        unif_no_orig,
        unif_push((na, t1), curenvnb),
        CONV,
        { ..opt, at_top: true, },
        substn,
        0,
        c1,
        @engine.mk_app_e(@engine.Vars::lift(1, cN), [@engine.mk_rel(1)]),
      )
    (_, Lambda(na, t2, c2)) if flags.modulo_eta =>
      u0_unirec_rec(
        ctx,
        unif_no_orig,
        unif_push((na, t2), curenvnb),
        CONV,
        { ..opt, at_top: true, },
        substn,
        0,
        @engine.mk_app_e(@engine.Vars::lift(1, cM), [@engine.mk_rel(1)]),
        c2,
      )
    // For records
    (App(f1, l1), _) if flags.modulo_eta &&
      // This ensures cN is an evar, meta or irreducible constant/variable
      // and not a constructor.
      unif_is_eta_constructor_app(curenv, sigma, flags.modulo_delta, f1, l1, cN) =>
      try {
        let opt1 = { ..opt, at_top: true, with_cs: false, }
        let substn = u0_check_type_eta_constructor_app(
          ctx, curenvnb, opt1, substn, cM, cN,
        )
        let sigma = substn.subst_sigma
        let (l1p, l2p) = unif_eta_constructor_app(curenv, sigma, f1, l1, cN)
        unif_array_fold2(l1p, l2p, substn, (s, a, b) => {
          u0_unirec_rec(ctx, unif_no_orig, curenvnb, CONV, opt1, s, 0, a, b)
        })
      } catch {
        ex if precatchable_exception(ex) =>
          match @engine.kind(sigma, cN) {
            App(f2, l2) if u0_is_pattern_head(ctx, sigma, nb, f2, l2) =>
              u0_unify_app_pattern(
                ctx, false, curenvnb, pb, opt, substn, orig, cM, f1, l1, cN, f2,
                l2,
              )
            _ => raise ex
          }
        ex => raise ex
      }
    (_, App(f2, l2)) if flags.modulo_eta &&
      unif_is_eta_constructor_app(curenv, sigma, flags.modulo_delta, f2, l2, cM) =>
      try {
        let opt1 = { ..opt, at_top: true, with_cs: false, }
        let substn = u0_check_type_eta_constructor_app(
          ctx, curenvnb, opt1, substn, cN, cM,
        )
        let sigma = substn.subst_sigma
        let (l2p, l1p) = unif_eta_constructor_app(curenv, sigma, f2, l2, cM)
        unif_array_fold2(l1p, l2p, substn, (s, a, b) => {
          u0_unirec_rec(ctx, unif_no_orig, curenvnb, CONV, opt1, s, 0, a, b)
        })
      } catch {
        ex if precatchable_exception(ex) =>
          match @engine.kind(sigma, cM) {
            App(f1, l1) if u0_is_pattern_head(ctx, sigma, nb, f1, l1) =>
              u0_unify_app_pattern(
                ctx, true, curenvnb, pb, opt, substn, orig, cM, f1, l1, cN, f2, l2,
              )
            _ => raise ex
          }
        ex => raise ex
      }
    (Case(ci1, _, pms1, _, _, _, _), Case(ci2, _, pms2, p2, _, c2, cl2)) =>
      try {
        if ci1.ind != ci2.ind {
          error_cannot_unify(curenv, sigma, (cM, cN))
        }
        let opt1 = { ..opt, at_top: true, with_types: false, }
        let substn = unif_array_fold2(pms1, pms2, substn, (s, a, b) => {
          u0_unirec_rec(ctx, unif_no_orig, curenvnb, CONV, opt1, s, 0, a, b)
        })
        let (_, _, _, (p1, _), _, c1, cl1) = @engine.annotate_case(
          ctx.env,
          sigma,
          cM,
        )
        let unif = (
          substn : Subst0,
          ctxc1 : (@kernel.RelContext, @kernel.Constr),
          c2 : @kernel.Constr,
        ) => {
          let (ctx1, c1) = ctxc1
          let mut curenvnb1 = curenvnb
          for d in ctx1.decls.to_array().rev() {
            curenvnb1 = (curenvnb1.0.push_rel(d), curenvnb1.1 + 1)
          }
          u0_unirec_rec(
            ctx,
            unif_no_orig,
            curenvnb1,
            CONV,
            opt1,
            substn,
            0,
            c1,
            c2,
          )
        }
        let substn = unif(substn, p1, p2.body)
        let substn = u0_unirec_rec(
          ctx,
          unif_no_orig,
          curenvnb,
          CONV,
          opt1,
          substn,
          0,
          c1,
          c2,
        )
        // [unif {opt with at_top = true}]: [unif] ignores its [opt]
        unif_array_fold2(cl1, cl2, substn, (s, a, b) => unif(s, a, b.body))
      } catch {
        ex if precatchable_exception(ex) =>
          u0_reduce(
            ctx,
            None,
            { val: None, },
            curenvnb,
            pb,
            opt,
            substn,
            orig,
            cM,
            cN,
          )
        ex => raise ex
      }
    (Fix(fx1), Fix(fx2)) if fx1.index == fx2.index &&
      fx1.recindxs == fx2.recindxs =>
      try {
        let opt1 = { ..opt, at_top: true, with_types: false, }
        let lna1 = fx1.decl.names
        let tl1 = fx1.decl.types
        let mut curenvnb1 = curenvnb
        for i = lna1.length() - 1; i >= 0; i = i - 1 {
          curenvnb1 = unif_push((lna1[i], tl1[i]), curenvnb1)
        }
        let s = unif_array_fold2(tl1, fx2.decl.types, substn, (s, a, b) => {
          u0_unirec_rec(ctx, unif_no_orig, curenvnb, CONV, opt1, s, 0, a, b)
        })
        unif_array_fold2(fx1.decl.bodies, fx2.decl.bodies, s, (s, a, b) => {
          u0_unirec_rec(ctx, unif_no_orig, curenvnb1, CONV, opt1, s, 0, a, b)
        })
      } catch {
        ex if precatchable_exception(ex) =>
          u0_reduce(
            ctx,
            None,
            { val: None, },
            curenvnb,
            pb,
            opt,
            substn,
            orig,
            cM,
            cN,
          )
        ex => raise ex
      }
    (CoFix(fx1), CoFix(fx2)) if fx1.index == fx2.index =>
      try {
        let opt1 = { ..opt, at_top: true, with_types: false, }
        let lna1 = fx1.decl.names
        let tl1 = fx1.decl.types
        let mut curenvnb1 = curenvnb
        for i = lna1.length() - 1; i >= 0; i = i - 1 {
          curenvnb1 = unif_push((lna1[i], tl1[i]), curenvnb1)
        }
        let s = unif_array_fold2(tl1, fx2.decl.types, substn, (s, a, b) => {
          u0_unirec_rec(ctx, unif_no_orig, curenvnb, CONV, opt1, s, 0, a, b)
        })
        unif_array_fold2(fx1.decl.bodies, fx2.decl.bodies, s, (s, a, b) => {
          u0_unirec_rec(ctx, unif_no_orig, curenvnb1, CONV, opt1, s, 0, a, b)
        })
      } catch {
        ex if precatchable_exception(ex) =>
          u0_reduce(
            ctx,
            None,
            { val: None, },
            curenvnb,
            pb,
            opt,
            substn,
            orig,
            cM,
            cN,
          )
        ex => raise ex
      }
    (App(f1, l1), _) if u0_is_pattern_head(ctx, sigma, nb, f1, l1) =>
      u0_unify_app_pattern(
        ctx,
        true,
        curenvnb,
        pb,
        opt,
        substn,
        orig,
        cM,
        f1,
        l1,
        cN,
        cN,
        [],
      )
    (_, App(f2, l2)) if u0_is_pattern_head(ctx, sigma, nb, f2, l2) =>
      u0_unify_app_pattern(
        ctx,
        false,
        curenvnb,
        pb,
        opt,
        substn,
        orig,
        cM,
        cM,
        [],
        cN,
        f2,
        l2,
      )
    (App(f1, l1), App(f2, l2)) =>
      u0_unify_app(ctx, curenvnb, pb, opt, substn, orig, cM, f1, l1, cN, f2, l2)
    (App(f1, l1), Proj(_)) =>
      u0_unify_app(ctx, curenvnb, pb, opt, substn, orig, cM, f1, l1, cN, cN, [])
    (Proj(_), App(f2, l2)) =>
      u0_unify_app(ctx, curenvnb, pb, opt, substn, orig, cM, cM, [], cN, f2, l2)
    _ =>
      u0_unify_not_same_head(
        ctx, curenvnb, pb, opt, substn, nargs, orig, cM, cN,
      )
  }
}

///|
fn u0_check_type_eta_constructor_app(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  opt : UnirecFlags,
  substn : Subst0,
  other : @kernel.Constr,
  term : @kernel.Constr,
) -> Subst0 raise {
  let (env, _) = curenvnb
  let sigma = substn.subst_sigma
  let metas = substn.subst_metam
  let (cstr, _) = @engine.dest_construct(
    sigma,
    @engine.decompose_app_e(sigma, other).0,
  ) catch {
    _ => abort("Unification.check_type_eta_constructor_app: destConstruct")
  }
  let ind = cstr.ind
  // ensure that we only eta expand if we are at the same inductive (we
  // accept that univs params and indices may be different)
  let tterm = unif_get_type_of_with_metas(metas, lax=true, env, sigma, term) catch {
    RetypeError(_) => error_cannot_unify(env, sigma, (other, term))
    e => raise e
  }
  let tterm1 = whd_all(env, sigma, tterm, metas=metas.meta_handler())
  match @engine.kind(sigma, @engine.decompose_app_e(sigma, tterm1).0) {
    Ind(ind1, _) if ind == ind1 => substn
    _ => {
      let tother = unif_get_type_of_with_metas(
        metas,
        lax=true,
        env,
        sigma,
        other,
      ) catch {
        RetypeError(_) => error_cannot_unify(env, sigma, (other, term))
        e => raise e
      }
      u0_unirec_rec(
        ctx,
        unif_no_orig,
        curenvnb,
        CONV,
        opt,
        substn,
        0,
        tother,
        tterm,
      )
    }
  }
}

///|
fn u0_unify_app_pattern(
  ctx : U0Ctx,
  dir : Bool,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  orig : UnifOrig,
  cM : @kernel.Constr,
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  cN : @kernel.Constr,
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> Subst0 raise {
  let sigma = substn.subst_sigma
  let (f, l, t) = if dir { (f1, l1, cN) } else { (f2, l2, cM) }
  match is_unification_pattern(curenvnb, sigma, f, @list.List(l), t) {
    None =>
      match @engine.kind(sigma, t) {
        App(f3, l3) =>
          if dir {
            u0_unify_app(
              ctx, curenvnb, pb, opt, substn, orig, cM, f1, l1, t, f3, l3,
            )
          } else {
            u0_unify_app(
              ctx, curenvnb, pb, opt, substn, orig, t, f3, l3, cN, f2, l2,
            )
          }
        Proj(_) =>
          u0_unify_app(
            ctx, curenvnb, pb, opt, substn, orig, cM, f1, l1, cN, f2, l2,
          )
        _ =>
          // XXX nargs could be better?
          u0_unify_not_same_head(
            ctx, curenvnb, pb, opt, substn, 0, orig, cM, cN,
          )
      }
    Some(l) => unif_solve_pattern_eqn_array(curenvnb, f, l, t, substn)
  }
}

///|
fn u0_unify_app(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  orig : UnifOrig,
  cM : @kernel.Constr,
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  cN : @kernel.Constr,
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> Subst0 raise {
  u0_unify_app_fo(ctx, curenvnb, pb, opt, substn, cM, f1, l1, cN, f2, l2) catch {
    ex if precatchable_exception(ex) =>
      u0_unify_app_no_fo(
        ctx, curenvnb, pb, opt, substn, orig, cM, f1, l1, cN, f2, l2,
      )
    ex => raise ex
  }
}

///|
fn u0_unify_app_no_fo(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  orig : UnifOrig,
  cM : @kernel.Constr,
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  cN : @kernel.Constr,
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> Subst0 raise {
  let reduced : Ref[(Side, @kernel.Constr, @kernel.Constr)?] = { val: None, }
  u0_reduce(
    ctx,
    None,
    reduced,
    curenvnb,
    pb,
    { ..opt, with_types: false, },
    substn,
    orig,
    cM,
    cN,
  ) catch {
    ex if precatchable_exception(ex) =>
      u0_canonical_projections(ctx, curenvnb, pb, opt, cM, cN, substn) catch {
        ex if precatchable_exception(ex) =>
          u0_expand(
            ctx,
            true,
            reduced.val,
            curenvnb,
            pb,
            { ..opt, with_types: false, },
            substn,
            orig,
            cM,
            f1,
            l1,
            cN,
            f2,
            l2,
          )
        ex => raise ex
      }
    ex => raise ex
  }
}

///|
/// The problem comes from one on which every step failed, by unfolding the
/// folded projection of [side]: this changes neither the first-order
/// problem, nor canonical structure inference, nor conversion, nor the
/// reduction of the other side. [prev] is the reduction which failed, if
/// any.
fn u0_unify_app_unfolded(
  ctx : U0Ctx,
  side : Side,
  prev : (Side, @kernel.Constr, @kernel.Constr)?,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  orig : UnifOrig,
  cM : @kernel.Constr,
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  cN : @kernel.Constr,
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> Subst0 raise {
  let reduced : Ref[(Side, @kernel.Constr, @kernel.Constr)?] = { val: None, }
  u0_reduce(ctx, Some(side), reduced, curenvnb, pb, opt, substn, orig, cM, cN) catch {
    ex if precatchable_exception(ex) => {
      let reduced = match reduced.val {
        None => prev
        r => r
      }
      // An unfolded projection which does not reduce is not reduced again
      // while the other side is unfolded
      let orig = match (reduced, orig) {
        (None, (om, on, None)) if ctx.flags.modulo_betaiota &&
          !unif_subterm_restriction(opt, ctx.flags) => (om, on, Some(side))
        _ => orig
      }
      u0_expand(
        ctx, false, reduced, curenvnb, pb, opt, substn, orig, cM, f1, l1, cN, f2,
        l2,
      )
    }
    ex => raise ex
  }
}

///|
/// First-order unification of two applications
fn u0_unify_app_fo(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  cM : @kernel.Constr,
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  cN : @kernel.Constr,
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> Subst0 raise {
  let (curenv, _) = curenvnb
  let sigma = substn.subst_sigma
  let needs_expansion = (p : @kernel.Projection, c1 : @kernel.Constr) => {
    match @engine.kind(sigma, c1) {
      Meta(_) => true
      Evar(_) => true
      Const(c, _) => c == ctx.env.projection_repr_constant(p.repr)
      _ => false
    }
  }
  let expand_proj = (
    c : @kernel.Constr,
    c1 : @kernel.Constr,
    l : Array[@kernel.Constr],
  ) => {
    match @engine.kind(sigma, c) {
      Proj(p, _, t) if !p.unfolded && needs_expansion(p, c1) =>
        try
          unif_expand_projection_with_metas(
            substn.subst_metam,
            curenv,
            sigma,
            p,
            t,
            @list.List(l),
          )
        catch {
          // Unification can be called on ill-typed terms, due to FO and eta
          // in particular, fail gracefully in that case
          RetypeError(_) => (c, l)
          e => raise e
        } noraise {
          e =>
            @engine.dest_app(sigma, e) catch {
              _ => abort("Unification.unify_app_fo: destApp")
            }
        }
      _ => (c, l)
    }
  }
  let (f1, l1) = expand_proj(f1, f2, l1)
  let (f2, l2) = expand_proj(f2, f1, l2)
  let opta = { ..opt, at_top: true, with_types: false, }
  let optf = { ..opt, at_top: true, with_types: true, }
  let (f1, l1, f2, l2) = @engine.adjust_app_array_size(f1, l1, f2, l2)
  if l1.length() == 0 {
    error_cannot_unify(curenvnb.0, sigma, (cM, cN))
  } else {
    unif_array_fold2(
      l1,
      l2,
      u0_unirec_rec(
        ctx,
        unif_no_orig,
        curenvnb,
        pb,
        optf,
        substn,
        l1.length(),
        f1,
        f2,
      ),
      (s, a, b) => {
        u0_unirec_rec(ctx, unif_no_orig, curenvnb, CONV, opta, s, 0, a, b)
      },
    )
  }
}

///|
fn u0_unify_same_proj(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  cv_pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Subst0 raise {
  let (curenv, _) = curenvnb
  let substn = u0_unirec_rec(
    ctx,
    unif_no_orig,
    curenvnb,
    CONV,
    opt,
    substn,
    0,
    c1,
    c2,
  )
  let metas = substn.subst_metam
  try {
    // Force unification of the types to fill in parameters
    let ty1 = unif_get_type_of_with_metas(
      metas,
      lax=true,
      curenv,
      substn.subst_sigma,
      c1,
    )
    let ty2 = unif_get_type_of_with_metas(
      metas,
      lax=true,
      curenv,
      substn.subst_sigma,
      c2,
    )
    unif_unify_0_with_initial_metas(
      substn,
      true,
      curenv,
      cv_pb,
      {
        ..ctx.flags,
        modulo_conv_on_closed_terms: Some(@kernel.transparent_state_full),
        modulo_delta: @kernel.transparent_state_full,
        modulo_eta: true,
        modulo_betaiota: true,
      },
      (ty1, Unknown),
      (ty2, Unknown),
    )
  } catch {
    RetypeError(_) => substn
    e => raise e
  }
}

///|
fn u0_unify_not_same_head(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  nargs : Int32,
  orig : UnifOrig,
  cM : @kernel.Constr,
  cN : @kernel.Constr,
) -> Subst0 raise {
  let sigma = substn.subst_sigma
  u0_canonical_projections(ctx, curenvnb, pb, opt, cM, cN, substn) catch {
    ex if precatchable_exception(ex) =>
      match unif_constr_cmp(pb, ctx.env, sigma, ctx.flags, nargs~, cM, cN) {
        Some(sigma) => unif_push_sigma(sigma, substn)
        None => {
          let reduced : Ref[(Side, @kernel.Constr, @kernel.Constr)?] = {
            val: None,
          }
          u0_reduce(ctx, None, reduced, curenvnb, pb, opt, substn, orig, cM, cN) catch {
            ex if precatchable_exception(ex) => {
              let (f1, l1) = match @engine.kind(sigma, cM) {
                App(f, l) => (f, l)
                _ => (cM, [])
              }
              let (f2, l2) = match @engine.kind(sigma, cN) {
                App(f, l) => (f, l)
                _ => (cN, [])
              }
              u0_expand(
                ctx,
                true,
                reduced.val,
                curenvnb,
                pb,
                opt,
                substn,
                orig,
                cM,
                f1,
                l1,
                cN,
                f2,
                l2,
              )
            }
            ex => raise ex
          }
        }
      }
    ex => raise ex
  }
}

///|
/// [reduce ?only ?reduced curenvnb pb opt substn ~orig cM cN]: [reduced] is
/// set to the side which got reduced and the problem the reduction led to,
/// if any. A kept projection whose reduction was already tried is not
/// reduced, see [expand].
fn u0_reduce(
  ctx : U0Ctx,
  only : Side?,
  reduced : Ref[(Side, @kernel.Constr, @kernel.Constr)?],
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  orig : UnifOrig,
  cM : @kernel.Constr,
  cN : @kernel.Constr,
) -> Subst0 raise {
  let flags = ctx.flags
  let sigma = substn.subst_sigma
  let metas = substn.subst_metam
  let (_, _, tried) = orig
  let do_reduce = (side : Side, c : @kernel.Constr) => {
    let skip = match (tried, side) {
      (Some(SideM), SideM) | (Some(SideN), SideN) =>
        unif_is_canonical_projection(ctx.env, sigma, c)
      _ => false
    }
    let skip = skip ||
      (match (only, side) {
        (Some(SideM), SideN) | (Some(SideN), SideM) => true
        _ => false
      })
    if skip {
      c
    } else {
      unif_do_reduce(metas, flags.modulo_delta, curenvnb, sigma, c)
    }
  }
  if flags.modulo_betaiota && !unif_subterm_restriction(opt, flags) {
    let cM1 = do_reduce(SideM, cM)
    if !@engine.eq_constr_e(sigma, cM, cM1) {
      reduced.val = Some((SideM, cM1, cN))
      u0_unirec_rec(
        ctx,
        unif_orig_left(ctx.env, sigma, orig, cM),
        curenvnb,
        pb,
        opt,
        substn,
        0,
        cM1,
        cN,
      )
    } else {
      let cN1 = do_reduce(SideN, cN)
      if !@engine.eq_constr_e(sigma, cN, cN1) {
        reduced.val = Some((SideN, cM, cN1))
        u0_unirec_rec(
          ctx,
          unif_orig_right(ctx.env, sigma, orig, cN),
          curenvnb,
          pb,
          opt,
          substn,
          0,
          cM,
          cN1,
        )
      } else {
        error_cannot_unify(curenvnb.0, sigma, (cM, cN))
      }
    }
  } else {
    error_cannot_unify(curenvnb.0, sigma, (cM, cN))
  }
}

///|
/// [expand ?conv ?reduced curenvnb pb opt substn ~orig cM f1 l1 cN f2 l2]:
/// last step, conversion of closed terms, then expansion of the key of one
/// side, in the order given by the oracle. [reduced] is the side [reduce]
/// reduced and the problem it led to from this one, before failing.
fn u0_expand(
  ctx : U0Ctx,
  conv : Bool,
  reduced : (Side, @kernel.Constr, @kernel.Constr)?,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  orig : UnifOrig,
  cM : @kernel.Constr,
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  cN : @kernel.Constr,
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> Subst0 raise {
  let flags = ctx.flags
  let (curenv, _) = curenvnb
  let sigma = substn.subst_sigma
  let closed = if conv {
    u0_conv_on_closed_terms(ctx, curenv, pb, opt, substn, cM, cN)
  } else {
    None
  }
  match closed {
    Some(substn) => substn
    None => {
      let metas = substn.subst_metam
      let cf1 = unif_key_of(curenv, sigma, opt, flags, f1)
      let cf2 = unif_key_of(curenv, sigma, opt, flags, f2)
      // The expansion of the head of [side], if it has a key which can be
      // expanded. Returned with the side and the key it comes from.
      let expand_side = (side : Side) => {
        let (cf, l) = match side {
          SideM => (cf1, l1)
          SideN => (cf2, l2)
        }
        match unif_expand_key(metas, flags.modulo_delta, curenv, sigma, l, cf) {
          Some(fl) => Some((side, cf, fl))
          None => None
        }
      }
      // The side to expand: the one the oracle prefers if its head can be
      // expanded, the other one otherwise.
      let expansion = match unif_oracle_order(curenv, sigma, cf1, cf2) {
        None => None
        Some(true) =>
          match expand_side(SideM) {
            None => expand_side(SideN)
            e => e
          }
        Some(false) =>
          match expand_side(SideN) {
            None => expand_side(SideM)
            e => e
          }
      }
      match expansion {
        None => error_cannot_unify(curenv, sigma, (cM, cN))
        Some((side, cf, fl)) =>
          u0_unify_expanded(
            ctx, reduced, curenvnb, pb, opt, substn, orig, side, cf, fl, cM, f1,
            l1, cN, f2, l2,
          )
      }
    }
  }
}

///|
/// The problem [cM = cN] once [side] is expanded to [f l], from the key
/// [cf]. The problems which failed already are not tried again (see the
/// OCaml comment of [unify_expanded]).
fn u0_unify_expanded(
  ctx : U0Ctx,
  reduced : (Side, @kernel.Constr, @kernel.Constr)?,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  orig : UnifOrig,
  side : Side,
  cf : UnifKey?,
  fl : (@kernel.Constr, Array[@kernel.Constr]),
  cM : @kernel.Constr,
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  cN : @kernel.Constr,
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> Subst0 raise {
  let (f, l) = fl
  let (curenv, _) = curenvnb
  let sigma = substn.subst_sigma
  let fail : () -> Subst0 raise = () => {
    error_cannot_unify(curenv, sigma, (cM, cN))
  }
  let (_, _, tried) = orig
  let tried = match reduced {
    Some((side, _, _)) => Some(side)
    None => tried
  }
  let c1 = whd_betaiotazeta(
    curenv,
    sigma,
    @engine.mk_app_e(f, l),
    metas=substn.subst_metam.meta_handler(),
  )
  if unif_only_unfolds(ctx.env, sigma, cf) {
    let (orig, prev) = unif_unfolded_orig(
      ctx.env,
      sigma,
      tried,
      reduced,
      side,
      c1,
      orig,
      cM,
      cN,
    )
    match side {
      SideM =>
        u0_unify_app_unfolded(
          ctx, side, prev, curenvnb, pb, opt, substn, orig, c1, f, l, cN, f2, l2,
        )
      SideN =>
        u0_unify_app_unfolded(
          ctx, side, prev, curenvnb, pb, opt, substn, orig, cM, f1, l1, c1, f, l,
        )
    }
  } else {
    let orig = unif_expanded_orig(ctx.env, sigma, tried, side, orig, cM, cN)
    let unify : (@kernel.Constr, @kernel.Constr) -> Subst0 raise = (cM1, cN1) => {
      match reduced {
        Some((_, rM, rN)) if @engine.eq_constr_e(sigma, rM, cM1) &&
          @engine.eq_constr_e(sigma, rN, cN1) => fail()
        _ => u0_unirec_rec(ctx, orig, curenvnb, pb, opt, substn, 0, cM1, cN1)
      }
    }
    let other = match side {
      SideM => cN
      SideN => cM
    }
    let pending = match tried {
      Some(s) =>
        unif_same_side(s, unif_other_side(side)) &&
        unif_is_kept_projection(ctx.env, sigma, other)
      None => false
    }
    if pending {
      u0_unify_pending_projection(
        ctx, curenvnb, pb, opt, substn, side, unify, fail, other, c1,
      )
    } else {
      match side {
        SideM => unify(c1, cN)
        SideN => unify(cM, c1)
      }
    }
  }
}

///|
/// The reduction of the projection heading [kept] is pending, see
/// [expand], and [c] is an unfolding of the other side, which is [side].
/// [unify] runs all the steps on a problem, and [fail] reports the failure
/// of the problem [c] comes from.
fn u0_unify_pending_projection(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  substn : Subst0,
  side : Side,
  unify : (@kernel.Constr, @kernel.Constr) -> Subst0 raise,
  fail : () -> Subst0 raise,
  kept : @kernel.Constr,
  c : @kernel.Constr,
) -> Subst0 raise {
  let flags = ctx.flags
  let env = ctx.env
  let (curenv, _) = curenvnb
  let sigma = substn.subst_sigma
  let metas = substn.subst_metam
  let mh = metas.meta_handler()
  let unify1 = (c : @kernel.Constr) => {
    match side {
      SideM => unify(c, kept)
      SideN => unify(kept, c)
    }
  }
  let whd = (c : @kernel.Constr) => whd_betaiotazeta(curenv, sigma, c, metas=mh)
  let reduce = (c : @kernel.Constr) => {
    if flags.modulo_betaiota && !unif_subterm_restriction(opt, flags) {
      let c1 = unif_do_reduce(metas, flags.modulo_delta, curenvnb, sigma, c)
      if @engine.eq_constr_e(sigma, c, c1) {
        None
      } else {
        Some(c1)
      }
    } else {
      None
    }
  }
  let unfold : (@kernel.Constr) -> @kernel.Constr? raise = c => {
    let (f, l) = @engine.decompose_app_e(sigma, c)
    match
      unif_expand_key(
        metas,
        flags.modulo_delta,
        curenv,
        sigma,
        l,
        unif_key_of(curenv, sigma, opt, flags, f),
      ) {
      Some((f, l)) => Some(whd(@engine.mk_app_e(f, l)))
      None => None
    }
  }
  let kept_cst = match
    @engine.kind(sigma, @engine.decompose_app_e(sigma, kept).0) {
    Proj(p, _, _) => Some(env.projection_repr_constant(p.repr))
    _ => None
  }
  let relevance = (c : @kernel.Constr) => {
    let canonical = (cst : @kernel.Constant) => {
      if kept_cst == Some(cst) {
        ExposesSame
      } else if CanonicalSolution::is_open_canonical_projection(
          curenv,
          sigma,
          c,
          metas=mh,
        ) {
        ExposesRelevant
      } else {
        ExposesNothing
      }
    }
    match @engine.kind(sigma, @engine.decompose_app_e(sigma, c).0) {
      Meta(_) | Evar(_) => ExposesRelevant
      Proj(p, _, r) if CSTable::has_canonical_instances(env, sigma, p, r) =>
        canonical(env.projection_repr_constant(p.repr))
      Const(cst, _) if CSTable::is_canonical_projection(env, cst) =>
        canonical(cst)
      _ => ExposesNothing
    }
  }
  // The next reduct or unfolding of [c] which matters, if any
  fn skip(c : @kernel.Constr) -> (@kernel.Constr, ExposedHead) raise {
    match relevance(c) {
      ExposesSame as r => (c, r)
      ExposesRelevant as r => (c, r)
      ExposesNothing =>
        match reduce(c) {
          Some(c1) => skip(c1)
          None =>
            match unfold(c) {
              Some(c1) => skip(c1)
              None => (c, ExposesNothing)
            }
        }
    }
  }

  // When the other side exposes the pending projection itself, only
  // first-order unification and canonical structure inference are new.
  let same_proj = (c : @kernel.Constr) => {
    let (cM, cN) = match side {
      SideM => (c, kept)
      SideN => (kept, c)
    }
    match (@engine.kind(sigma, cM), @engine.kind(sigma, cN)) {
      (App(f1, l1), App(f2, l2)) =>
        u0_unify_app_fo(ctx, curenvnb, pb, opt, substn, cM, f1, l1, cN, f2, l2) catch {
          ex if precatchable_exception(ex) =>
            u0_canonical_projections(ctx, curenvnb, pb, opt, cM, cN, substn)
          ex => raise ex
        }
      _ => unify1(c)
    }
  }
  let step = (c : @kernel.Constr) => {
    match reduce(c) {
      Some(_) as r => r
      None =>
        match unfold(c) {
          Some(c1) if unif_is_kept_projection(env, sigma, c1) &&
            !unif_is_kept_projection(env, sigma, c) => reduce(c1)
          r => r
        }
    }
  }
  fn exposed(c : @kernel.Constr) -> Subst0 raise {
    match skip(c) {
      (c1, ExposesRelevant) => unify1(c1)
      (c1, ExposesSame) =>
        same_proj(c1) catch {
          ex if precatchable_exception(ex) =>
            match step(c1) {
              Some(c2) => exposed(c2)
              None => raise ex
            }
          ex => raise ex
        }
      (_, ExposesNothing) => fail()
    }
  }

  exposed(c)
}

///|
fn u0_canonical_projections(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  cM : @kernel.Constr,
  cN : @kernel.Constr,
  substn : Subst0,
) -> Subst0 raise {
  let flags = ctx.flags
  let (curenv, _) = curenvnb
  let sigma = substn.subst_sigma
  let metas = substn.subst_metam
  let f1 = () => {
    if unif_is_app_or_proj(sigma, cM) {
      if CanonicalSolution::is_open_canonical_projection(
          curenv,
          sigma,
          cM,
          metas=metas.meta_handler(),
        ) {
        u0_solve_canonical_projection(ctx, curenvnb, pb, opt, cM, cN, substn)
      } else {
        error_cannot_unify(curenvnb.0, sigma, (cM, cN))
      }
    } else {
      error_cannot_unify(curenvnb.0, sigma, (cM, cN))
    }
  }
  if !opt.with_cs ||
    (match flags.modulo_conv_on_closed_terms {
      None => true
      Some(_) => unif_subterm_restriction(opt, flags)
    }) {
    error_cannot_unify(curenvnb.0, sigma, (cM, cN))
  } else {
    f1() catch {
      e if precatchable_exception(e) =>
        if unif_is_app_or_proj(sigma, cN) {
          if CanonicalSolution::is_open_canonical_projection(
              curenv,
              sigma,
              cN,
              metas=metas.meta_handler(),
            ) {
            u0_solve_canonical_projection(
              ctx, curenvnb, pb, opt, cN, cM, substn,
            )
          } else {
            error_cannot_unify(curenvnb.0, sigma, (cM, cN))
          }
        } else {
          error_cannot_unify(curenvnb.0, sigma, (cM, cN))
        }
      e => raise e
    }
  }
}

///|
fn u0_solve_canonical_projection(
  ctx : U0Ctx,
  curenvnb : (@kernel.Env, Int32),
  pb : @kernel.ConvPb,
  opt : UnirecFlags,
  cM : @kernel.Constr,
  cN : @kernel.Constr,
  substn : Subst0,
) -> Subst0 raise {
  let env = curenvnb.0
  let sigma = substn.subst_sigma
  let metas = substn.subst_metam
  unif_debug_canonical_tactic_unification(() => {
    @lib.v(
      0,
      @lib.str("try canonical projection") +
      @lib.fnl() +
      unif_pr_cs_field("projection side", unif_pr_cs_constr(env, sigma, cM)) +
      @lib.fnl() +
      unif_pr_cs_field("rhs side", unif_pr_cs_constr(env, sigma, cN)),
    )
  })
  let f1l1 = whd_nored_state(
    env,
    sigma,
    (cM, @list.List([])),
    metas=metas.meta_handler(),
  )
  let f2l2 = whd_nored_state(
    env,
    sigma,
    (cN, @list.List([])),
    metas=metas.meta_handler(),
  )
  let metasfn = (substn : Subst0) => {
    (mv : Int32) => {
      match substn.subst_metam.map.get(mv) {
        Some(Cltyp(_, b)) => Some(b.rebus)
        Some(Clval(_, _, b)) => Some(b.rebus)
        None => None
      }
    }
  }
  let solve = () => {
    let res = match decompose_proj(metas=metasfn(substn), env, sigma, f1l1) {
      None => None
      Some(dp) => check_conv_record(env, sigma, dp, f2l2)
    }
    let (sigma, t, c, bs, (params, params1), (us, us2), (ts, ts1), c1, (n, t2)) = match
      res {
      Some(r) => r
      None => {
        unif_debug_canonical_tactic_unification(() => {
          @lib.str("no canonical entry selected")
        })
        error_cannot_unify(env, sigma, (cM, cN))
      }
    }
    if stack_compare_shape(ts, ts1) {
      let substn = unif_push_sigma(sigma, substn)
      let id_test : (Subst0) -> Subst0 raise = s => s
      let (substn, ks, _, tst) = bs.fold(
        init=(substn, @list.List([]), bs.length(), id_test),
        (acc, b) => {
          let (substn, ks, m, tst) = acc
          if (match n {
              Some(n) => m == n
              None => false
            }) {
            // Enforce unification of type of the projected parameter and
            // the projection's argument type
            let t2ty = get_type_of(
              lax=true,
              metas=metasfn(substn),
              curenvnb.0,
              sigma,
              t2,
            ) catch {
              RetypeError(_) => error_cannot_unify(curenvnb.0, sigma, (cM, cN))
              e => raise e
            }
            let ksa = ks.to_array()
            let test1 : (Subst0) -> Subst0 raise = substn => {
              u0_unirec_rec(
                ctx,
                unif_no_orig,
                curenvnb,
                CUMUL,
                opt,
                substn,
                0,
                t2ty,
                @engine.Vars::substl(ksa, b),
              )
            }
            (substn, ks.prepend(t2), m - 1, test1)
          } else {
            let mv = @engine.new_meta()
            let metas = Meta::meta_declare(
              mv,
              @engine.Vars::substl(ks.to_array(), b),
              substn.subst_metam,
            )
            (
              { ..substn, subst_metam: metas, },
              ks.prepend(@engine.mk_meta(mv)),
              m - 1,
              tst,
            )
          }
        },
      )
      try {
        let opt1 = { ..opt, with_types: false, }
        let ksa = ks.to_array()
        let fold = (u1 : @kernel.Constr, u : @kernel.Constr, s : Subst0) => {
          u0_unirec_rec(
            ctx,
            unif_no_orig,
            curenvnb,
            pb,
            opt1,
            s,
            0,
            u1,
            @engine.Vars::substl(ksa, u),
          )
        }
        let foldl = (
          acc : Subst0,
          l1 : @list.List[@kernel.Constr],
          l2 : @list.List[@kernel.Constr],
        ) => {
          let a1 = l1.to_array()
          let a2 = l2.to_array()
          // check_conv_record ensures lengths coincide
          guard a1.length() == a2.length() else {
            abort("assertion failed (Unification.solve_canonical_projection)")
          }
          let mut acc = acc
          for i = a1.length() - 1; i >= 0; i = i - 1 {
            acc = fold(a1[i], a2[i], acc)
          }
          acc
        }
        let substn = foldl(substn, us2, us)
        let substn = match params1 {
          None => substn
          Some(params1) => foldl(substn, params1, params)
        }
        let substn = stack_fold2(
          (s, u1, u2) => {
            u0_unirec_rec(ctx, unif_no_orig, curenvnb, pb, opt1, s, 0, u1, u2)
          },
          substn,
          ts,
          ts1,
        )
        let app = @engine.mk_app_e(c, ks.rev().to_array())
        let substn = u0_unirec_rec(
          ctx, unif_no_orig, curenvnb, pb, opt1, substn, 0, c1, app,
        )
        let substn = tst(substn)
        let substn = u0_unirec_rec(
          ctx,
          unif_no_orig,
          curenvnb,
          pb,
          opt1,
          substn,
          0,
          t.1,
          @engine.decompose_app_e(
            substn.subst_sigma,
            @engine.Vars::substl(ksa, t.0),
          ).0,
        )
        // The arguments of the canonical instance may have got several
        // instances, which are otherwise only compared once the whole
        // unification is over: an inconsistent solution has to be rejected
        // here for the other unification steps to be tried.
        let nb = curenvnb.1
        let consistent = (substn : Subst0, k : @kernel.Constr) => {
          match @engine.kind(substn.subst_sigma, k) {
            Meta(mv) =>
              match substn.subst_metas.filter(x => x.0 == mv) {
                More((_, c, _), tail=rest) if rest is More(_) =>
                  rest.fold(init=substn, (substn, x) => {
                    u0_unirec_rec(
                      ctx,
                      unif_no_orig,
                      curenvnb,
                      CONV,
                      opt1,
                      substn,
                      0,
                      @engine.Vars::lift(nb, x.1),
                      @engine.Vars::lift(nb, c),
                    )
                  })
                _ => substn
              }
            _ => substn
          }
        }
        ks.fold(init=substn, consistent)
      } catch {
        IncompatibleFold2 => {
          unif_debug_canonical_tactic_unification(() => {
            @lib.str("reject canonical projection: incompatible stacks")
          })
          error_cannot_unify(env, sigma, (cM, cN))
        }
        e => raise e
      }
    } else {
      unif_debug_canonical_tactic_unification(() => {
        @lib.str("reject canonical projection: different stack shapes")
      })
      error_cannot_unify(env, sigma, (cM, cN))
    }
  }
  try {
    let substn = solve()
    unif_debug_canonical_tactic_unification(() => {
      @lib.str("canonical projection solved")
    })
    substn
  } catch {
    e if precatchable_exception(e) => {
      unif_debug_canonical_tactic_unification(() => {
        @lib.str("canonical projection failed")
      })
      raise e
    }
    e => raise e
  }
}

///|
/// [unify_0_with_initial_metas subst conv_at_top env pb flags m n]:
/// first-order unification of [m] and [n] (order-0 unification); returns
/// the instances of the metas ([subst_metas]) and of the evars
/// ([subst_evars]) found. There is no unification between the different
/// instances of a same meta or evar: there can remain duplicates.
fn unif_unify_0_with_initial_metas(
  subst : Subst0,
  conv_at_top : Bool,
  env : @kernel.Env,
  pb : @kernel.ConvPb,
  flags : CoreUnifyFlags,
  m : (@kernel.Constr, MaybeGround),
  n : (@kernel.Constr, MaybeGround),
) -> Subst0 raise {
  let ctx : U0Ctx = { subst, env, flags, m, n, }
  let sigma = subst.subst_sigma
  unif_debug_tactic_unification(() => {
    @lib.str("Starting unification:") +
    @lib.spc() +
    @engine.Internal::print_constr_env(env, sigma, m.0) +
    @lib.strbrk(" ~= ") +
    @engine.Internal::print_constr_env(env, sigma, n.0)
  })
  let opt : UnirecFlags = {
    at_top: conv_at_top,
    with_types: false,
    with_cs: true,
  }
  try {
    let res = if unif_subterm_restriction(opt, flags) ||
      unif_fast_occur_meta_or_undefined_evar(sigma, m) ||
      unif_fast_occur_meta_or_undefined_evar(sigma, n) {
      None
    } else {
      let (m, _) = m
      let (n, _) = n
      let ans = match flags.modulo_conv_on_closed_terms {
        Some(convflags) =>
          unif_careful_infer_conv(pb~, ts=convflags, env, sigma, m, n)
        _ => unif_constr_cmp(pb, env, sigma, flags, m, n)
      }
      match ans {
        Some(_) => ans
        None =>
          if (match (flags.modulo_conv_on_closed_terms, flags.modulo_delta) {
              (Some(cv), dl) =>
                unif_pred_subset(dl.tr_var, cv.tr_var) &&
                unif_pred_subset(dl.tr_cst, cv.tr_cst)
              (None, dl) => dl.is_empty()
            }) {
            error_cannot_unify(env, sigma, (m, n))
          } else {
            None
          }
      }
    }
    let a = match res {
      Some(sigma) => unif_push_sigma(sigma, subst)
      None =>
        u0_unirec_rec(ctx, unif_no_orig, (env, 0), pb, opt, subst, 0, m.0, n.0)
    }
    unif_debug_tactic_unification(() => {
      @lib.str("Leaving unification with success")
    })
    a
  } catch {
    e => {
      unif_debug_tactic_unification(() => {
        @lib.str("Leaving unification with failure")
      })
      raise e
    }
  }
}

///|
fn unif_unify_0(
  metas : Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pb : @kernel.ConvPb,
  flags : CoreUnifyFlags,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> Subst0 raise {
  unif_unify_0_with_initial_metas(
    {
      subst_sigma: sigma,
      subst_metas: @list.List([]),
      subst_evars: @list.List([]),
      subst_metam: metas,
    },
    true,
    env,
    pb,
    flags,
    (c1, Unknown),
    (c2, Unknown),
  )
}
