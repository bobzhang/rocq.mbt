// Port of plugins/ssr/ssripats.ml (+ ssripats.mli), second part: the
// generalisation lists with the defective case ([with_dgens]), the
// [elim], [case] and [move] tactics with the [:] pseudo-tactical and the
// equation generation ([elim_intro_tac], [tclLAST_GEN],
// [tacVIEW_THEN_GRAB], [ssrelimtac], [ssrcasetac], [ssrmovetac]) and
// [abstract:] ([ssrabstract], [examine_abstract], [find_abstract_proof]).
// See ssripats.mbt for the deviations.

///|
/// [with_defective maintac deps clr]: common code to handle generalization
/// lists along with the defective case.
fn ssrip_with_defective(
  maintac : (
    @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
    ((SsrHyps?, SsrOcc), @ssrmatching.Cpattern),
  ) -> @engine.Tactic[Unit] raise,
  deps : @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
  clr : SsrClear,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let concl = g.concl()
    let top_id_ = match @engine.kind_of_type(sigma, concl) {
      ProdType({ name: Name(id), .. }, _, _) if is_discharged_id(id) => id
      _ => top_id
    }
    let top_gen = (mkclr(clr), @ssrmatching.cpattern_of_id(top_id_))
    let t = maintac(deps, top_gen)
    @engine.tcl_then(tcl_intro_id(top_id_), t)
  })
}

///|
/// [with_dgens { dgens; gens; clr } maintac]
fn ssrip_with_dgens(
  dg : SsrDgens,
  maintac : (
    @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
    ((SsrHyps?, SsrOcc), @ssrmatching.Cpattern),
  ) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  match dg.gens {
    Empty => ssrip_with_defective(maintac, dg.dgens, dg.clr)
    More(gen, tail=gens) => {
      let t = maintac(dg.dgens, gen)
      @engine.tcl_then(genstac((gens, dg.clr)), t)
    }
  }
}

///|
/// [mkCoqEq env sigma]
fn ssrip_mk_coq_eq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@kernel.Constr, @engine.EvarMap) raise {
  let eq = @library.build_rocq_eq_data().eq
  let (sigma, eq) = @engine.fresh_global_e(env, sigma, eq)
  (eq, sigma)
}

///|
/// [mkCoqRefl t c env sigma]
fn ssrip_mk_coq_refl(
  t : @kernel.Constr,
  c : @kernel.Constr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@kernel.Constr, @engine.EvarMap) raise {
  let refl = @library.build_rocq_eq_data().refl
  let (sigma, refl) = @engine.fresh_global_e(env, sigma, refl)
  (@engine.mk_app_e(refl, [t, c]), sigma)
}

///|
/// [elim_intro_tac]'s [intro_eq ()] (the non-recursive case): introduces
/// the protected equation as [ipat], the other premises anonymously.
fn ssrip_intro_eq(ipat : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let env = g.env()
    let concl = g.concl()
    match @engine.kind_of_type(sigma, concl) {
      ProdType(_, src, _) =>
        match @engine.kind_of_type(sigma, src) {
          AtomicType(hd, _) if is_protect(hd, env, sigma) =>
            @engine.tcl_then(unprotecttac, tcl_intro_id(ipat))
          _ => {
            let k = ssrip_intro_eq(ipat)
            @engine.tcl_then(tcl_intro_anon(), k)
          }
        }
      _ => errorstrm(@lib.str("Too many names in intro pattern"))
    }
  })
}

///|
/// [elim_intro_tac]'s [gen_eq_tac ()] (the recursive case): generalizes an
/// equation between the eliminated term and a fresh variable.
fn ssrip_gen_eq_tac() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let env = g.env()
    let concl = g.concl()
    let (sigma, eq) = @engine.fresh_global_e(
      env,
      sigma,
      @library.lib_ref("core.eq.type"),
    )
    let (_ctx, last) = @engine.decompose_prod_decls_e(sigma, concl)
    let args = match @engine.kind_of_type(sigma, last) {
      AtomicType(hd, args) =>
        if is_protect(hd, env, sigma) {
          args
        } else {
          errorstrm(@lib.str("Too many names in intro pattern"))
        }
      _ => abort("Ssripats.elim_intro_tac: not an atomic type")
    }
    let case = ssrip_array_get(args, args.length() - 1)
    if !@engine.Vars::closed0(sigma, case) {
      let k = ssrip_gen_eq_tac()
      @engine.tcl_then(tcl_intro_anon(), k)
    } else {
      @engine.tcl_bind(tac_typeof(case), case_ty => {
        let refl = @engine.mk_app_e(eq, [
          @engine.Vars::lift(1, case_ty),
          @engine.mk_rel(1),
          @engine.Vars::lift(1, case),
        ])
        let name = mk_anon_id("K", env.named_context_val())
        let new_concl = @engine.mk_prod(
          @kernel.BinderAnnot::make(Name(name), Relevant),
          case_ty,
          @engine.mk_arrow(refl, Relevant, @engine.Vars::lift(2, concl)),
        )
        let (erefl, sigma) = ssrip_mk_coq_refl(case_ty, case, env, sigma)
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @tactics.apply_type(
            typecheck=true,
            new_concl,
            @list.List([case, erefl]),
          ),
        )
      })
    }
  })
}

///|
/// [elim_intro_tac ipats ?seed what eqid ssrelim is_rec clr]: intro
/// patterns processing for the elim tactic, in particular when used in
/// conjunction with equation generation as in [elim E: x].
fn ssrip_elim_intro_tac(
  ipats : SsrIpats,
  seed : Array[@list.List[@kernel.Name]]?,
  what : ElimWhat,
  eqid : SsrIpat?,
  ssrelim : @engine.Tactic[Unit],
  is_rec : Bool,
  clr : SsrHyps,
) -> @engine.Tactic[Unit] raise {
  let intro_eq = match eqid {
    Some(IPatId(ipat)) if !is_rec => ssrip_intro_eq(ipat)
    Some(IPatId(ipat)) => {
      let intro_lhs = @engine.Goal::enter(g => {
        let env = g.env()
        let sigma = g.sigma()
        let elim_name = match (clr, what) {
          (More(SsrHyp((_, x)), tail=Empty), _) => x
          (_, EConstr(_, _, t)) if @engine.is_var(sigma, t) =>
            @engine.dest_var(sigma, t)
          _ => mk_anon_id("K", env.named_context_val())
        }
        @tactics.tcl_first(
          @list.List([tcl_intro_id(elim_name), tcl_intro_anon(seed="K")]),
        )
      })
      @engine.tcl_then(
        @engine.tcl_then(ssrip_gen_eq_tac(), intro_lhs),
        tcl_intro_id(ipat),
      )
    }
    _ => @engine.tcl_unit(())
  }
  let unprotect = if eqid is Some(_) && is_rec {
    unprotecttac
  } else {
    @engine.tcl_unit(())
  }
  let ipat_tac = ssrip_tcl_ipat_eq(@engine.tcl_then(intro_eq, unprotect), ipats)
  @engine.tcl_then(
    match seed {
      None => ssrelim
      Some(s) => ssrip_tcl_seed_subgoals(s, ssrelim)
    },
    ipat_tac,
  )
}

///|
/// [mkEq dir cl c t n env sigma]
fn ssrip_mk_eq(
  dir : SsrDir,
  cl : @kernel.Constr,
  c : @kernel.Constr,
  t : @kernel.Constr,
  n : Int32,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@kernel.Constr, @kernel.Constr, @engine.EvarMap) raise {
  let eqargs = [t, c, c]
  eqargs[dir_org(dir)] = @engine.mk_rel(n)
  let (eq, sigma) = ssrip_mk_coq_eq(env, sigma)
  let (refl, sigma) = ssrip_mk_coq_refl(t, c, env, sigma)
  (
    @engine.mk_arrow(
      @engine.mk_app_e(eq, eqargs),
      Relevant,
      @engine.Vars::lift(1, cl),
    ),
    refl,
    sigma,
  )
}

///|
/// [Context.Named.lookup id hyps] ([Not_found] is [@clib.NotFound]).
fn ssrip_named_lookup(
  id : String,
  hyps : @list.List[@kernel.NamedDecl],
) -> @kernel.NamedDecl raise @clib.NotFound {
  match hyps.find(d => d.id() == id) {
    Some(d) => d
    None => raise @clib.NotFound
  }
}

///|
/// [tclLAST_GEN ~to_ind ((oclr, occ), t) conclusion]: in [tac/v: last
/// gens..] the first (last to be run) generalization is "special" in that
/// it is also the main argument of [tac] and is eventually to be processed
/// forward with view [v]. The behavior implemented is very close to [tac:
/// (v last) gens..] but:
/// - [v last] may use a view adaptor
/// - eventually clear for [last] is taken into account
/// - [tac/v {clr}] is also supported, and [{clr}] is to be run later
/// The code here does not "grab" [v last] nor apply [v] to [last], see the
/// [tacVIEW_THEN_GRAB] combinator.
fn ssrip_tcl_last_gen(
  to_ind~ : Bool,
  gen : ((SsrHyps?, SsrOcc), @ssrmatching.Cpattern),
  conclusion : ((Bool, @kernel.Constr, @kernel.Constr, SsrHyps)) -> @engine.Tactic[
    Unit,
  ] raise,
) -> @engine.Tactic[Unit] {
  let ((oclr, occ), t) = gen
  @engine.tcl_bind(
    @engine.tcl_independentl(
      @engine.Goal::enter_one(loc="plugins/ssr/ssripats.ml tclLAST_GEN", gl => {
        let cl0 = gl.concl()
        let env = gl.env()
        let sigma = gl.sigma()
        let hyps = gl.hyps()
        let sigma0 = sigma
        let pat = @ssrmatching.interp_cpattern(env, sigma, t, None)
        let cl = @engine.nf_evar(sigma, cl0)
        let (sigma, c, cl) = @ssrmatching.fill_rel_occ_pattern(
          env, sigma, cl, pat, occ,
        )
        let clr = interp_clr(
          sigma,
          (oclr, (@ssrmatching.tag_of_cpattern(t), c)),
        )
        // Historically in Rocq, and hence in ssr, [case t] accepts [t] of
        // type [A.. -> Ind] and opens new goals for [A..] as well as for the
        // branches of [Ind], see the [~to_ind] argument
        if !@engine.occur_existential(sigma, c) {
          if @ssrmatching.tag_of_cpattern(t) == WithAt {
            if !@engine.is_var(sigma, c) {
              errorstrm(@lib.str("@ can be used with variables only"))
            } else {
              match ssrip_named_lookup(@engine.dest_var(sigma, c), hyps) {
                NLocalAssum(_, _, _) =>
                  errorstrm(@lib.str("@ can be used with let-ins only"))
                NLocalDef(name, r, b, ty) =>
                  @engine.tcl_then(
                    @engine.PvUnsafe::tcl_evars(sigma),
                    @engine.tcl_unit(
                      (
                        true,
                        @engine.mk_letin(
                          @kernel.BinderAnnot::make(Name(name), r),
                          b,
                          ty,
                          cl,
                        ),
                        c,
                        clr,
                      ),
                    ),
                  )
              }
            }
          } else {
            @engine.tcl_bind(
              @engine.tcl_then(
                @engine.PvUnsafe::tcl_evars(sigma),
                tac_mkprod(c, cl),
              ),
              ccl => @engine.tcl_unit((false, ccl, c, clr)),
            )
          }
        } else if to_ind && occ is None {
          // [sigma] already contains the universe state of [pat]
          let (p, _, _) = abs_evars(env, sigma0, (pat.pat_sigma, c))
          @engine.tcl_bind(
            @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), tac_typeof(p)),
            pty => {
              // TODO: check bug: cl0 no lift?
              let ccl = @engine.mk_prod(
                @kernel.BinderAnnot::make(constr_name(sigma, c), Relevant),
                pty,
                cl0,
              )
              @engine.tcl_unit((false, ccl, p, clr))
            },
          )
        } else {
          errorstrm(@lib.str("generalized term didn't match"))
        }
      }),
    ),
    infos => @engine.tcl_dispatch(infos.map(conclusion)),
  )
}

///|
/// [generalize_term sigma t concl]
fn ssrip_generalize_term(
  _sigma : @engine.EvarMap,
  t : @kernel.Constr,
  concl : @kernel.Constr,
) -> @engine.Tactic[@kernel.Constr] {
  @engine.Goal::enter_one(g => {
    let sigma = g.sigma()
    let env = g.env()
    let (concl_, sigma_) = @pretyping.subst_closed_term_occ(
      env,
      sigma,
      AtOccs(AllOccurrences),
      t,
      concl,
    )
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma_),
      @engine.tcl_unit(concl_),
    )
  })
}

///|
/// [tacVIEW_THEN_GRAB ?(simple_types=true) vs ~conclusion (is_letin,
/// new_concl, c, clear)]: a typical mate of [tclLAST_GEN] doing the job of
/// applying the views [vs] to [c] and generalizing the resulting term.
fn ssrip_tac_view_then_grab(
  vs : SsrView,
  conclusion~ : (Bool, @kernel.Constr, SsrHyps, @kernel.Constr) -> @engine.Tactic[
    Unit,
  ] raise,
  info : (Bool, @kernel.Constr, @kernel.Constr, SsrHyps),
  simple_types~ : Bool = true,
) -> @engine.Tactic[Unit] {
  let (is_letin, new_concl, c, clear) = info
  tcl_with_fwd_views(simple_types~, subject=c, views=vs, conclusion=t => {
    @engine.tcl_bind(tac_constr_name(c), name => {
      @engine.Goal::enter_one(loc="plugins/ssr/ssripats.ml tacVIEW_THEN_GRAB", g => {
        let sigma = g.sigma()
        @engine.tcl_bind(
          // NOTE: we grab t here
          ssrip_generalize_term(
            sigma,
            t,
            @engine.prod_applist(sigma, new_concl, [c]),
          ),
          gt => {
            @engine.tcl_bind(tac_mkprod(t, gt, name~), ccl => {
              conclusion(is_letin, t, clear, ccl)
            })
          },
        )
      })
    })
  })
}

// Elim views are elimination lemmas, so the eliminated term is not added
// to the dependent terms as for "case", unless it actually occurs in the
// goal, the "all occurrences" {+} switch is used, or the equation switch
// is used and there are no dependents.

///|
/// [ssrelimtac (view, (eqid, (dgens, ipats)))]: the [elim] tactic.
pub fn ssrelimtac(arg : SsrMoveArg[SsrDgens]) -> @engine.Tactic[Unit] raise {
  let (view, (eqid, (dgens, ipats))) = arg
  let elim_intro_tac = (
    seed : Array[@list.List[@kernel.Name]]?,
    what : ElimWhat,
    eqid : SsrIpat?,
    ssrelim : @engine.Tactic[Unit],
    is_rec : Bool,
    clr : SsrHyps,
  ) => ssrip_elim_intro_tac(ipats, seed, what, eqid, ssrelim, is_rec, clr)
  let ndefectelimtac = (
    deps : @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
    gen : ((SsrHyps?, SsrOcc), @ssrmatching.Cpattern),
  ) => {
    match view {
      More(v, tail=Empty) =>
        @engine.tcl_bind(tcl_interp_ast_closure_term_as_constr(v), cs => {
          @engine.tcl_dispatch(
            cs.map(elim => ssrelim(deps, EGen(gen), elim~, eqid, elim_intro_tac)),
          )
        })
      Empty =>
        @engine.tcl_independent(ssrelim(deps, EGen(gen), eqid, elim_intro_tac))
      _ =>
        errorstrm(@lib.str("elim: only one elimination lemma can be provided"))
    }
  }
  ssrip_with_dgens(dgens, ndefectelimtac)
}

///|
/// [ssrcasetac (view, (eqid, (dgens, ipats)))]: the [case] tactic.
pub fn ssrcasetac(arg : SsrMoveArg[SsrDgens]) -> @engine.Tactic[Unit] raise {
  let (view, (eqid, (dgens, ipats))) = arg
  let elim_intro_tac = (
    seed : Array[@list.List[@kernel.Name]]?,
    what : ElimWhat,
    eqid : SsrIpat?,
    ssrelim : @engine.Tactic[Unit],
    is_rec : Bool,
    clr : SsrHyps,
  ) => ssrip_elim_intro_tac(ipats, seed, what, eqid, ssrelim, is_rec, clr)
  let ndefectcasetac : (
    @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
    ((SsrHyps?, SsrOcc), @ssrmatching.Cpattern),
  ) -> @engine.Tactic[Unit] raise = (deps, gen) => {
    let ((_, occ), _) = gen
    ssrip_tcl_last_gen(to_ind=true, gen, info => {
      let (_, _cl, c, clear) = info
      let conclusion : (Bool, @kernel.Constr, SsrHyps, @kernel.Constr) -> @engine.Tactic[
        Unit,
      ] raise = (_, vc, _clear, _cl) => {
        @engine.tcl_bind(tac_is_injection_case(vc), inj => {
          let simple = eqid is None && deps.is_empty() && occ is None
          if simple && inj {
            let ipat_tac = tcl_ipat_ssr(ipats)
            @engine.tcl_then(
              @engine.tcl_then(
                perform_injection(vc),
                @tactics.clear(clear.map(hyp_id)),
              ),
              ipat_tac,
            )
          } else {
            // macro for "case/v E: x" ---> "case E: x / (v x)"
            let (deps, clear, occ) = if !view.is_empty() &&
              eqid is Some(_) &&
              deps.is_empty() {
              (@list.List([gen]), @list.List([]), None)
            } else {
              (deps, clear, occ)
            }
            ssrelim(
              is_case=true,
              deps,
              EConstr(clear, occ, vc),
              eqid,
              elim_intro_tac,
            )
          }
        })
      }
      if view.is_empty() {
        conclusion(false, c, clear, c)
      } else {
        ssrip_tac_view_then_grab(simple_types=false, view, conclusion~, info)
      }
    })
  }
  ssrip_with_dgens(dgens, ndefectcasetac)
}

///|
/// [ssrscasetoptac]: [case] on the top assumption.
pub let ssrscasetoptac : @engine.Tactic[Unit] = tcl_withtop(c => {
  ssrscase_or_inj_tac(c)
})

///|
/// [ssrselimtoptac]: [elim] on the top assumption.
pub let ssrselimtoptac : @engine.Tactic[Unit] = tcl_withtop(c => elimtac(c))

// [move]

///|
/// [pushmoveeqtac cl c]
fn ssrip_pushmoveeqtac(
  cl : @kernel.Constr,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let env = g.env()
    let sigma = g.sigma()
    let (x, t, cl1) = @engine.dest_prod(sigma, cl)
    let (cl2, eqc, sigma) = ssrip_mk_eq(R2L, cl1, c, t, 1, env, sigma)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.apply_type(
        typecheck=true,
        @engine.mk_prod(x, t, cl2),
        @list.List([c, eqc]),
      ),
    )
  })
}

///|
/// [eqmovetac _ gen]
fn ssrip_eqmovetac(
  _deps : @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
  gen : ((SsrHyps?, SsrOcc), @ssrmatching.Cpattern),
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let (sigma, (cl, c, _)) = interp_gen(env, sigma, concl~, false, gen)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      ssrip_pushmoveeqtac(cl, c),
    )
  })
}

///|
/// [eqmoveipats eqpat ipats]
fn ssrip_eqmoveipats(eqpat : Ssriops, ipats : Ssriops) -> Ssriops {
  match ipats {
    More(IOpSimpl(_) | IOpClear(_, _) as ipat, tail=ipats) =>
      ssrip_eqmoveipats(eqpat, ipats).prepend(ipat)
    More(IOpInaccessibleAll, tail=_) | Empty =>
      eqpat.concat(ipats).prepend(IOpInaccessible(None))
    More(ipat, tail=ipats) => eqpat.concat(ipats).prepend(ipat)
  }
}

///|
/// [ssrsmovetac]: [move] without arguments (head normalizes the goal if it
/// is not a product or a let-in).
pub let ssrsmovetac : @engine.Tactic[Unit] = @engine.Goal::enter(g => {
  let sigma = g.sigma()
  let concl = g.concl()
  match @engine.kind(sigma, concl) {
    Prod(_, _, _) | LetIn(_, _, _, _) => @engine.tcl_unit(())
    _ => @tactics.hnf_in_concl()
  }
})

///|
/// [ssrmovetac (view, (eqid, (dgens, ipats)))]: the [move] tactic.
pub fn ssrmovetac(arg : SsrMoveArg[SsrDgens]) -> @engine.Tactic[Unit] raise {
  match arg {
    (
      More(_, tail=_) as view,
      (_, ({ gens: More(lastgen, tail=gens), clr, .. }, ipats)),
    ) => {
      let gentac = genstac((gens, @list.List([])))
      let conclusion : (Bool, @kernel.Constr, SsrHyps, @kernel.Constr) -> @engine.Tactic[
        Unit,
      ] raise = (_, t, clear, ccl) => {
        @engine.tcl_then(
          @tactics.apply_type(typecheck=true, ccl, @list.List([t])),
          @tactics.clear(clear.map(hyp_id)),
        )
      }
      let ipat_tac = tcl_ipat(
        tcl_compile_ipats(ipats).prepend(IOpClear(clr, None)),
      )
      @engine.tcl_then(
        @engine.tcl_then(
          gentac,
          ssrip_tcl_last_gen(to_ind=false, lastgen, info => {
            ssrip_tac_view_then_grab(view, conclusion~, info)
          }),
        ),
        ipat_tac,
      )
    }
    (More(_, tail=_) as view, (_, ({ gens: Empty, clr, .. }, ipats))) =>
      tcl_ipat(
        tcl_compile_ipats(ipats)
        .prepend(IOpClear(clr, None))
        .prepend(IOpView(None, view)),
      )
    (_, (Some(pat), (dgens, ipats))) => {
      let dgentac = ssrip_with_dgens(dgens, (deps, gen) => {
        ssrip_eqmovetac(deps, gen)
      })
      let ipats = tcl_compile_ipats(ipats)
      let pat = tcl_compile_ipats(@list.List([pat]))
      @engine.tcl_then(dgentac, tcl_ipat(ssrip_eqmoveipats(pat, ipats)))
    }
    (_, (_, ({ gens: More(_, tail=_) as gens, dgens: Empty, clr, }, ipats))) => {
      let gentac = genstac((gens, clr))
      @engine.tcl_then(gentac, tcl_ipat(tcl_compile_ipats(ipats)))
    }
    (_, (_, ({ clr, .. }, ipats))) => {
      let ipat_tac = tcl_ipat(tcl_compile_ipats(ipats))
      @tactics.tcl_thenlist(
        @list.List([ssrsmovetac, @tactics.clear(clr.map(hyp_id)), ipat_tac]),
      )
    }
  }
}

// [abstract: absvar gens]

///|
/// [is_Evar_or_CastedMeta sigma x]
fn ssrip_is_evar_or_casted_meta(
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> Bool {
  @engine.is_evar(sigma, x) ||
  @engine.is_meta(sigma, x) ||
  (
    @engine.is_cast(sigma, x) &&
    (match @engine.kind(sigma, x) {
      Cast(c, _, _) => ssrip_is_evar_or_casted_meta(sigma, c)
      _ => false
    })
  )
}

///|
/// The local [Not_found] of [occur_existential_or_casted_meta].
priv suberror SsripFound

///|
/// [occur_existential_or_casted_meta sigma c]
fn ssrip_occur_existential_or_casted_meta(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  fn occrec(c : @kernel.Constr) -> Unit raise SsripFound {
    match @engine.kind(sigma, c) {
      Evar(_) => raise SsripFound
      Cast(m, _, _) if @engine.is_meta(sigma, m) => raise SsripFound
      _ => @engine.iter_e(sigma, occrec, c)
    }
  }

  try {
    occrec(c)
    false
  } catch {
    SsripFound => true
  }
}

///|
/// [Internal.examine_abstract env sigma id]: checks that [id] is an unused
/// abstract constant; returns its type and the arguments of [abstract] in
/// that type.
pub fn examine_abstract(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : @kernel.Constr,
) -> (@engine.EvarMap, (@kernel.Constr, Array[@kernel.Constr])) raise {
  let (sigma, tid) = @pretyping.type_of(env, sigma, id)
  let abstract_ = mk_ssr_ref("abstract")
  let err = () => {
    errorstrm(
      @lib.strbrk("not a proper abstract constant: ") +
      @printing.pr_econstr_env(env, sigma, id),
    )
  }
  if !@engine.is_app(sigma, tid) {
    err()
  }
  let (hd, args_id) = @engine.dest_app(sigma, tid)
  if !@engine.is_ref_x(env, sigma, abstract_, hd) {
    err()
  }
  if args_id.length() != 3 {
    err()
  }
  if !ssrip_is_evar_or_casted_meta(sigma, args_id[2]) {
    errorstrm(
      @lib.strbrk("abstract constant ") +
      @printing.pr_econstr_env(env, sigma, id) +
      @lib.str(" already used"),
    )
  }
  (sigma, (tid, args_id))
}

///|
/// [tacEXAMINE_ABSTRACT id]
fn ssrip_tac_examine_abstract(
  id : @kernel.Constr,
) -> @engine.Tactic[(@kernel.Constr, Array[@kernel.Constr])] {
  @engine.Goal::enter_one(loc="plugins/ssr/ssripats.ml tacEXAMINE_ABSTRACT", g => {
    let sigma = g.sigma()
    let env = g.env()
    let (sigma, ans) = examine_abstract(env, sigma, id)
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(ans))
  })
}

///|
/// [Internal.find_abstract_proof env sigma check_lock abstract_n]: the
/// (unique) undefined evar whose type is [abstract _ abstract_n _].
pub fn find_abstract_proof(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  check_lock : Bool,
  abstract_n : @kernel.Constr,
) -> Int32 raise {
  let abstract_ = mk_ssr_ref("abstract")
  let l = sigma.fold_undefined(
    (e, ei, l : @list.List[Int32]) => {
      match @engine.kind(sigma, @engine.evar_concl(ei)) {
        App(hd, [ty, n, lock]) if (
            !check_lock ||
            (
              ssrip_occur_existential_or_casted_meta(sigma, ty) &&
              ssrip_is_evar_or_casted_meta(sigma, lock)
            )
          ) &&
          @engine.is_ref_x(env, sigma, abstract_, hd) &&
          @engine.eq_constr_nounivs(sigma, n, abstract_n) => l.prepend(e)
        _ => l
      }
    },
    @list.List([]),
  )
  match l {
    More(e, tail=Empty) => e
    _ =>
      errorstrm(
        @lib.strbrk("abstract constant ") +
        @printing.pr_econstr_env(env, sigma, abstract_n) +
        @lib.strbrk(" not found in the evar map exactly once. ") +
        @lib.strbrk("Did you tamper with it?"),
      )
  }
}

///|
/// [tacFIND_ABSTRACT_PROOF check_lock abstract_n]
fn ssrip_tac_find_abstract_proof(
  check_lock : Bool,
  abstract_n : @kernel.Constr,
) -> @engine.Tactic[Int32] {
  @engine.Goal::enter_one(
    loc="plugins/ssr/ssripats.ml tacFIND_ABSTRACT_PROOF",
    g => {
      let sigma = g.sigma()
      let env = g.env()
      @engine.tcl_unit(find_abstract_proof(env, sigma, check_lock, abstract_n))
    },
  )
}

///|
/// [ssrabstract]'s [main _ (_, cid)]
fn ssrip_abstract_main(
  _deps : @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
  gen : ((SsrHyps?, SsrOcc), @ssrmatching.Cpattern),
) -> @engine.Tactic[Unit] {
  let (_, cid) = gen
  @engine.tcl_bind(tac_mk_ssr_const("abstract"), abstract_ => {
    @engine.tcl_bind(tac_mk_ssr_const("abstract_key"), abstract_key => {
      @engine.tcl_bind(tac_interp_cpattern(cid), cid => {
        @engine.Goal::enter(g => {
          let id = match @ssrmatching.id_of_pattern(g.sigma(), cid) {
            None => errorstrm(@lib.strbrk("argument is not a hypothesis"))
            Some(id) => @engine.mk_var(id)
          }
          @engine.tcl_bind(ssrip_tac_examine_abstract(id), ans => {
            let (idty, args_id) = ans
            let abstract_n = args_id[1]
            @engine.tcl_bind(ssrip_tac_find_abstract_proof(true, abstract_n), abstract_proof => {
              let tac_find_hole = @engine.Goal::enter_one(
                loc="plugins/ssr/ssripats.ml ssrabstract",
                g => {
                  let sigma = g.sigma()
                  let env = g.env()
                  let concl = g.concl()
                  let t = args_id[0]
                  match @engine.kind(sigma, t) {
                    Evar(_) | Meta(_) =>
                      @engine.tcl_then(
                        tac_unify(concl, t),
                        @engine.tcl_unit(id),
                      )
                    Cast(m, _, _) if @engine.is_evar(sigma, m) ||
                      @engine.is_meta(sigma, m) =>
                      @engine.tcl_then(
                        tac_unify(concl, t),
                        @engine.tcl_unit(id),
                      )
                    _ =>
                      errorstrm(
                        @lib.strbrk("abstract constant ") +
                        @printing.pr_econstr_env(env, sigma, abstract_n) +
                        @lib.strbrk(
                          " has an unexpected shape. Did you tamper with it?",
                        ),
                      )
                  }
                },
              )
              @engine.tcl_bind(tac_find_hole, proof => {
                @engine.tcl_bind(
                  @engine.tcl_then(
                    tac_unify(abstract_key, args_id[2]),
                    tac_typeof(idty),
                  ),
                  _ => {
                    @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), goals => {
                      // Here we jump in the proof tree: we move from the
                      // current goal to the evar that inhabits the
                      // abstract variable with the current goal
                      @engine.tcl_then(
                        @engine.PvUnsafe::tcl_setgoals(
                          goals.concat(
                            @list.List([
                              @engine.with_empty_state(abstract_proof),
                            ]),
                          ),
                        ),
                        @engine.tcl_dispatch(
                          @list.List([
                            @tactics.tcl_solve(
                              @list.List([@tactics.apply(proof)]),
                            ),
                            unfold(@list.List([abstract_, abstract_key])),
                          ]),
                        ),
                      )
                    })
                  },
                )
              })
            })
          })
        })
      })
    })
  })
}

///|
/// [ssrabstract dgens]: [abstract: absvar gens].
pub fn ssrabstract(dgens : SsrDgens) -> @engine.Tactic[Unit] {
  let interp_gens = (
    dg : SsrDgens,
    conclusion : (SsrIpats) -> @engine.Tactic[Unit] raise,
  ) => {
    @engine.Goal::enter(gl => {
      let sigma = gl.sigma()
      let env = gl.env()
      let tl = match dg.gens {
        More(_, tail=tl) => tl
        Empty => raise Failure("tl")
      }
      let ipats = tl.map(gen => {
        let (_, cp) = gen
        match
          @ssrmatching.id_of_pattern(
            sigma,
            @ssrmatching.interp_cpattern(env, sigma, cp, None),
          ) {
          None => IPatAnon(One(None))
          Some(id) => IPatId(id)
        }
      })
      conclusion(ipats)
    })
  }
  interp_gens(dgens, ipats => {
    let ipat_tac = tcl_ipat_ssr(ipats)
    @engine.tcl_then(
      ssrip_with_dgens(dgens, (deps, gen) => ssrip_abstract_main(deps, gen)),
      ipat_tac,
    )
  })
}
