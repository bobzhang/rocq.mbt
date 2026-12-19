// Port of plugins/ssr/ssrelim.ml (+ ssrelim.mli), part 2: the generation of
// the elimination predicate ([generate_pred]), the computation of the
// patterns ([compute_patterns]), the tactics [ssrelim], [elimtac],
// [casetac] and the injection tactics ([revtoptac], [equality_inj],
// [perform_injection], [ssrscase_or_inj_tac]).
//
// Deviations: see the list in ssrelim.mbt.

///|
/// [generate_pred env sigma0 ~concl patterns predty eqid is_rec deps
/// elim_args n_elim_args c_is_head_p clr sigma]: matches the patterns
/// against the conclusion and builds the elimination predicate, together
/// with the tactic generalising the equation named by [eqid].
fn ssrelim_generate_pred(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  concl~ : @kernel.Constr,
  patterns : @list.List[
    (Int32, @ssrmatching.PatternExtension, @kernel.Constr, @ssrmatching.Occ),
  ],
  predty : @kernel.Constr,
  eqid : SsrIpat?,
  is_rec : Bool,
  deps : @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
  elim_args : @list.List[(Int32, @kernel.Constr, @kernel.Constr)],
  n_elim_args : Int32,
  c_is_head_p : Bool,
  clr : SsrHyps,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr, @engine.Tactic[Unit], SsrHyps) raise {
  let concl0 = concl
  let error = (
    sigma : @engine.EvarMap,
    t : @kernel.Constr,
    inf_t : @kernel.Constr,
  ) => {
    errorstrm(
      @lib.str("The given pattern matches the term") +
      @lib.spc() +
      @printing.pr_econstr_env(env, sigma, t) +
      @lib.spc() +
      @lib.str("while the inferred pattern") +
      @lib.spc() +
      @ssrmatching.pr_econstr_pat(env, sigma, ssrelim_fire_subst(sigma, inf_t)) +
      @lib.spc() +
      @lib.str("doesn't"),
    )
  }
  // Each pattern is added to the current [sigma], and only the universe
  // state of the result is kept: the evars of the pattern are not added to
  // [sigma], so that a postponed pattern can be added again later.
  let match_or_postpone = (
    acc : (
      @kernel.Constr,
      @engine.EvarMap,
      @list.List[
        (Int32, @ssrmatching.PatternExtension, @kernel.Constr, @ssrmatching.Occ),
      ],
    ),
    pat : (
      Int32,
      @ssrmatching.PatternExtension,
      @kernel.Constr,
      @ssrmatching.Occ,
    ),
  ) => {
    let (cl, sigma, post) = acc
    let (h, pext, inf_t, occ) = pat
    let p = ssrelim_unif_redex(env, sigma0, sigma, pext, inf_t)
    if ssrelim_is_undef_pat(p) {
      debug_ssr(() => @lib.str("postponing ") + @ssrmatching.pp_pattern(env, p))
      (cl, sigma, post.concat(@list.List::singleton(pat)))
    } else {
      try {
        let (c, cl, ucst) = ssrelim_match_pat(env, sigma0, p, occ, h, cl)
        // [ucst] extends the universe state of [p], which extends [sigma]
        let sigma = sigma.set_ustate(ucst)
        let sigma = @ssrmatching.unify_HO(env, sigma, inf_t, c) catch {
          exn if @lib.CErrors::noncritical(exn) => error(sigma, c, inf_t)
          exn => raise exn
        }
        (cl, sigma, post)
      } catch {
        e =>
          match @lib.Loc::strip(e) {
            @ssrmatching.NoMatch | @ssrmatching.NoProgress => {
              let (e, ucst) = ssrelim_redex_of_pattern(env, p)
              let sigma = sigma.set_ustate(ucst)
              let (e, evs, _ucst) = abs_evars(env, sigma, (p.pat_sigma, e))
              let (e, _, _, sigma) = saturate(
                beta=true,
                env,
                sigma,
                e,
                evs.length(),
              )
              let sigma = @ssrmatching.unify_HO(env, sigma, inf_t, e) catch {
                exn if @lib.CErrors::noncritical(exn) => error(sigma, e, inf_t)
                exn => raise exn
              }
              (cl, sigma, post)
            }
            _ => raise e
          }
      }
    }
  }
  fn match_all(
    concl : @kernel.Constr,
    sigma : @engine.EvarMap,
    patterns : @list.List[
      (Int32, @ssrmatching.PatternExtension, @kernel.Constr, @ssrmatching.Occ),
    ],
  ) -> (@kernel.Constr, @engine.EvarMap) raise {
    let (concl, sigma, postponed) = patterns.fold(
      init=(concl, sigma, @list.List([])),
      match_or_postpone,
    )
    if postponed.is_empty() {
      (concl, sigma)
    } else if postponed.length() == patterns.length() {
      errorstrm(
        @lib.str("Some patterns are undefined even after all") +
        @lib.spc() +
        @lib.str("the defined ones matched"),
      )
    } else {
      match_all(concl, sigma, postponed)
    }
  }

  let (concl, sigma) = match_all(concl, sigma, patterns)
  let pred_rctx = @engine.decompose_prod_decls_e(
      sigma,
      ssrelim_fire_subst(sigma, predty),
    ).0
  let penv = @engine.push_rel_context(pred_rctx, env)
  let (sigma, _) = @pretyping.recheck_against(
    penv,
    sigma,
    @engine.Vars::lift(pred_rctx.length(), concl0),
    concl,
  )
  let (sigma, concl, gen_eq_tac, clr) = match eqid {
    Some(IPatId(_)) if !is_rec => {
      let k = deps.length()
      let c = ssrelim_fire_subst(
        sigma,
        ssrelim_get_nth_arg(n_elim_args - k - 1, elim_args),
      )
      let t = ssrelim_get_nth_arg_type(n_elim_args - k - 1, elim_args)
      let (sigma, eq) = ssrelim_get_eq_type(env, sigma)
      let (sigma, gen_eq_tac, eq_ty) = {
        let refl = @engine.mk_app_e(eq, [t, c, c])
        let new_concl = @engine.mk_arrow(
          refl,
          Relevant,
          @engine.Vars::lift(1, concl0),
        )
        let new_concl = ssrelim_fire_subst(sigma, new_concl)
        let (sigma, erefl) = mk_refl(env, sigma, t, c)
        let erefl = ssrelim_fire_subst(sigma, erefl)
        let eq_ty = @pretyping.get_type_of(env, sigma, refl)
        let ucst = sigma.ustate()
        let evds = []
        for e in @engine.evars_of_term(sigma, new_concl) {
          evds.push((e, sigma.find_undefined(e)))
        }
        let gen_eq_tac = @engine.Goal::enter(s => {
          let sigma = s.sigma()
          // This tactic runs first on the goal of [ssrelim], whose evar map
          // is [sigma0], hence [ucst] extends its universe state
          let sigma = sigma.set_ustate(ucst)
          let mut sigma = sigma
          let mut shelve : @list.List[Int32] = @list.List([])
          for ei in evds {
            let (e, info) = ei
            if !sigma.mem(e) {
              sigma = sigma.add(e, info)
              shelve = shelve.prepend(e)
            }
          }
          @engine.tcl_then(
            @engine.PvUnsafe::tcl_evars(sigma),
            @engine.tcl_then(
              @engine.shelve_goals(shelve),
              @tactics.apply_type(
                typecheck=true,
                new_concl,
                @list.List::singleton(erefl),
              ),
            ),
          )
        })
        (sigma, gen_eq_tac, eq_ty)
      }
      let rel = k + (if c_is_head_p { 1 } else { 0 })
      let sigma = @pretyping.check(penv, sigma, @engine.mk_rel(rel), t)
      let (sigma, src) = mk_prot(
        env,
        sigma,
        eq_ty,
        @engine.mk_app_e(eq, [t, c, @engine.mk_rel(rel)]),
      )
      let concl = @engine.mk_arrow(src, Relevant, @engine.Vars::lift(1, concl))
      let clr = if !deps.is_empty() { clr } else { @list.List([]) }
      (sigma, concl, gen_eq_tac, clr)
    }
    _ => (sigma, concl, @tactics.tcl_idtac(), clr)
  }
  let mk_lam = (t : @kernel.Constr, r : @kernel.RelDecl) => {
    @engine.mk_lambda_or_letin(r, t)
  }
  let concl = pred_rctx.decls.fold(init=concl, mk_lam)
  let (sigma, concl) = if eqid is Some(_) && is_rec {
    let concls = @pretyping.get_type_of(env, sigma, concl)
    mk_prot(env, sigma, concls, concl)
  } else {
    (sigma, concl)
  }
  (sigma, concl, gen_eq_tac, clr)
}

///|
/// [List.mem]-style structural equality of hypotheses (OCaml's polymorphic
/// equality: location and name).
fn ssrelim_hyp_equal(h1 : SsrHyp, h2 : SsrHyp) -> Bool {
  let SsrHyp((l1, id1)) = h1
  let SsrHyp((l2, id2)) = h2
  l1 == l2 && id1 == id2
}

///|
/// [Util.List.uniquize l]: removes the duplicates of [l], keeping the first
/// occurrences.
fn ssrelim_uniquize(l : SsrHyps) -> SsrHyps {
  let seen : Array[SsrHyp] = []
  for h in l {
    if !seen.iter().any(h_ => ssrelim_hyp_equal(h_, h)) {
      seen.push(h)
    }
  }
  @list.List(seen)
}

///|
/// [compute_patterns env sigma0 what c_is_head_p cty deps inf_deps_r occ
/// orig_clr eqid sigma]: the patterns for the indexes of the inductive type
/// to be bound in the predicate, computed from the ones provided by the
/// user and the ones inferred from the type of the elimination principle.
fn ssrelim_compute_patterns(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  what : ElimWhat,
  c_is_head_p : Bool,
  cty : (@kernel.Constr, @kernel.Constr, @ssrmatching.PatternExtension)?,
  deps : @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
  inf_deps_r : @list.List[@kernel.Constr],
  occ : @ssrmatching.Occ,
  orig_clr : SsrHyps,
  eqid : SsrIpat?,
  sigma : @engine.EvarMap,
) -> (
  @engine.EvarMap,
  @list.List[
    (Int32, @ssrmatching.PatternExtension, @kernel.Constr, @ssrmatching.Occ),
  ],
  SsrHyps,
) raise {
  fn loop_(
    patterns : @list.List[
      (Int32, @ssrmatching.PatternExtension, @kernel.Constr, @ssrmatching.Occ),
    ],
    clr : SsrHyps,
    i : Int32,
    l : (
      @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
      @list.List[@kernel.Constr],
    ),
  ) -> (
    @list.List[
      (Int32, @ssrmatching.PatternExtension, @kernel.Constr, @ssrmatching.Occ),
    ],
    SsrHyps,
    @engine.EvarMap,
  ) raise {
    match l {
      (Empty, Empty) => (patterns, clr, sigma)
      (More(((oclr, occ), t), tail=deps), More(inf_t, tail=inf_deps)) => {
        let p = @ssrmatching.interp_cpattern(
          env,
          @ssrmatching.in_extension_namespace(sigma0),
          t,
          None,
        )
        let clr_t = interp_clr(
          sigma,
          (
            oclr,
            (
              @ssrmatching.tag_of_cpattern(t),
              ssrelim_redex_of_pattern(env, p).0,
            ),
          ),
        )
        // if we are the index for the equation we do not clear
        let clr_t = if deps.is_empty() && eqid is Some(_) {
          @list.List([])
        } else {
          clr_t
        }
        let p = if ssrelim_is_undef_pat(p) {
          @ssrmatching.pattern_extension(
            env~,
            base=sigma,
            ssrelim_mk_tpat(env, sigma0, (sigma, inf_t)),
          )
        } else {
          @ssrmatching.pattern_extension(env~, base=sigma0, p)
        }
        loop_(
          patterns.concat(@list.List::singleton((i, p, inf_t, occ))),
          clr_t.concat(clr),
          i + 1,
          (deps, inf_deps),
        )
      }
      (Empty, More(c, tail=inf_deps)) => {
        debug_ssr(() => {
          @lib.str("adding inf pattern ") +
          @ssrmatching.pr_econstr_pat(env, sigma, c)
        })
        let p = @ssrmatching.pattern_extension(
          env~,
          base=sigma,
          ssrelim_mk_tpat(env, sigma0, (sigma, c)),
        )
        loop_(
          patterns.concat(@list.List::singleton((i, p, c, allocc))),
          clr,
          i + 1,
          (@list.List([]), inf_deps),
        )
      }
      (More(_, ..), Empty) =>
        errorstrm(@lib.str("Too many dependent abstractions"))
    }
  }

  let (deps, head_p, inf_deps_r) = match (what, c_is_head_p, cty) {
    (EConstr(_), _, None) => anomaly("Simple elim with no term")
    (_, false, _) => (deps, @list.List([]), inf_deps_r)
    (EGen(gen), true, None) =>
      (deps.concat(@list.List::singleton(gen)), @list.List([]), inf_deps_r)
    (_, true, Some((_, _, pc))) => {
      let occ = if occ is None { allocc } else { occ }
      // OCaml evaluates the pair from the right: [List.tl] first
      let (inf_p, inf_deps_r) = match inf_deps_r {
        More(x, tail=rest) => (x, rest)
        Empty => raise Failure("tl")
      }
      (deps, @list.List::singleton((1, pc, inf_p, occ)), inf_deps_r)
    }
  }
  let (patterns, clr, sigma) = loop_(
    @list.List([]),
    orig_clr,
    head_p.length() + 1,
    (deps.rev(), inf_deps_r),
  )
  (sigma, head_p.concat(patterns), ssrelim_uniquize(clr))
}

///|
/// [ssrelim ?(is_case=false) deps what ?elim eqid elim_intro_tac]: the
/// "elim" (or "case", if [is_case]) tactic: eliminates [what] with the
/// eliminator [elim] (the standard one if omitted), abstracting the
/// dependent terms [deps]; [elim_intro_tac seed what eqid elim_tac is_rec
/// clr] builds the final tactic from the elimination tactic [elim_tac].
pub fn ssrelim(
  deps : @list.List[((SsrHyps?, SsrOcc), @ssrmatching.Cpattern)],
  what : ElimWhat,
  eqid : SsrIpat?,
  elim_intro_tac : (
    Array[@list.List[@kernel.Name]]?,
    ElimWhat,
    SsrIpat?,
    @engine.Tactic[Unit],
    Bool,
    SsrHyps,
  ) -> @engine.Tactic[Unit] raise,
  is_case~ : Bool = false,
  elim? : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      // some sanity checks
      ssrelim_check_elim(sigma, elim is Some(_), what)
    }),
    checked => {
      let (oc, orig_clr, occ, c_gen) = checked
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let concl = gl.concl()
        let sigma0 = sigma
        debug_ssr(() => @lib.str(if is_case { "==CASE==" } else { "==ELIM==" }))
        // finds the eliminator applies it to evars and c saturated as needed
        // obtaining "elim ??? (c ???)". pred is the higher order evar
        // cty is None when the user writes _ (hence we can't make a pattern)
        // `seed` represents the array of types from which we derive the name
        // seeds for the block intro patterns
        let {
          sigma,
          seed,
          cty,
          elim,
          elimty,
          elim_args,
          n_elim_args,
          elim_is_dep,
          is_rec,
          pred,
          predty,
        } = ssrelim_find_eliminator(
          env,
          sigma,
          concl~,
          is_case~,
          elim?,
          oc,
          c_gen,
        )
        debug_ssr(() => {
          @lib.str("elim= ") + @ssrmatching.pr_econstr_pat(env, sigma, elim)
        })
        debug_ssr(() => {
          @lib.str("elimty= ") + @ssrmatching.pr_econstr_pat(env, sigma, elimty)
        })
        let inf_deps_r = match @engine.kind_of_type(sigma, elimty) {
          AtomicType(_, args) => @list.List(args).rev()
          _ => abort("Ssrelim.ssrelim: assert false")
        }
        // Here we try to understand if the main pattern/term the user gave is
        // the first pattern to be matched (i.e. if elimty ends in P t1 .. tn,
        // wether tn is the t the user wrote in 'elim: t'
        let (sigma, c_is_head_p) = ssrelim_get_head_pattern(
          env, sigma, elim_is_dep, elim_args, n_elim_args, inf_deps_r, cty,
        )
        debug_ssr(() => @lib.str("c_is_head_p= ") + @lib.bool(c_is_head_p))
        // Patterns for the inductive types indexes to be bound in pred are
        // computed looking at the ones provided by the user and the inferred
        // ones looking at the type of the elimination principle
        let (sigma, patterns, clr) = ssrelim_compute_patterns(
          env, sigma0, what, c_is_head_p, cty, deps, inf_deps_r, occ, orig_clr, eqid,
          sigma,
        )
        let pp_pat = (
          p : (
            Int32,
            @ssrmatching.PatternExtension,
            @kernel.Constr,
            @ssrmatching.Occ,
          ),
        ) => {
          let (_, p, _, occ) = p
          pr_occ(occ) + @ssrmatching.pp_pattern_extension(env, p)
        }
        let pp_inf_pat = (
          p : (
            Int32,
            @ssrmatching.PatternExtension,
            @kernel.Constr,
            @ssrmatching.Occ,
          ),
        ) => {
          let (_, _, t, _) = p
          @ssrmatching.pr_econstr_pat(env, sigma, ssrelim_fire_subst(sigma, t))
        }
        debug_ssr(() => pp_concat(@lib.str("patterns="), patterns.map(pp_pat)))
        debug_ssr(() => {
          pp_concat(@lib.str("inf. patterns="), patterns.map(pp_inf_pat))
        })
        // Predicate generation, and (if necessary) tactic to generalize the
        // equation asked by the user
        let (sigma, elim_pred, gen_eq_tac, clr) = ssrelim_generate_pred(
          env,
          sigma0,
          concl~,
          patterns,
          predty,
          eqid,
          is_rec,
          deps,
          elim_args,
          n_elim_args,
          c_is_head_p,
          clr,
          sigma,
        )
        debug_ssr(() => {
          @lib.str("elim_pred=") +
          @printing.pr_econstr_env(env, sigma, elim_pred)
        })
        debug_ssr(() => {
          @lib.str("elim_pred_ty=") +
          @printing.pr_econstr_env(
            env,
            sigma,
            @pretyping.get_type_of(env, sigma, elim_pred),
          )
        })
        let sigma = @ssrmatching.unify_HO(env, sigma, pred, elim_pred)
        let elim = ssrelim_fire_subst(sigma, elim)
        let sigma = resolve_typeclasses(env, sigma, where_=elim, fail=false)
        // check that the patterns do not contain non instantiated dependent
        // metas
        ssrelim_check_pattern_instantiated(env, sigma, patterns)
        // the elim tactic, with the eliminator and the predicated we computed
        let elim = (sigma, elim)
        let seed = seed.map(ty => {
          let ctx = @engine.decompose_prod_decls_e(sigma, ty).0
          ctx.decls.rev_map(d => d.name())
        })
        let elim_tac = @tactics.tcl_thenlist(
          @list.List([refine_with(with_evars=false, elim), cleartac(clr)]),
        )
        @tactics.tcl_thenlist(
          @list.List([
            gen_eq_tac,
            elim_intro_tac(Some(seed), what, eqid, elim_tac, is_rec, clr),
          ]),
        )
      })
    },
  )
}

///|
/// [elimtac x]: [elim x] with the standard eliminator.
pub fn elimtac(x : @kernel.Constr) -> @engine.Tactic[Unit] {
  ssrelim(
    is_case=false,
    @list.List([]),
    EConstr(@list.List([]), None, x),
    None,
    (_seed, _what, _eqid, elim_tac, _is_rec, _clr) => elim_tac,
  )
}

///|
/// [casetac x k]: [case x], the elimination tactic being passed (with the
/// name seeds) to [k].
pub fn casetac(
  x : @kernel.Constr,
  k : (Array[@list.List[@kernel.Name]]?, @engine.Tactic[Unit]) -> @engine.Tactic[
    Unit,
  ] raise,
) -> @engine.Tactic[Unit] {
  ssrelim(
    is_case=true,
    @list.List([]),
    EConstr(@list.List([]), None, x),
    None,
    (seed, _what, _eqid, elim_tac, _is_rec, _clr) => k(seed, elim_tac),
  )
}

///|
/// [rev_id] (= [mk_internal_id "rev concl"]): registers the internal name
/// (see init_order.mbt).
let rev_id : String = mk_internal_id("rev concl")

///|
/// [injecteq_id] (= [mk_internal_id "injection equation"]): registers the
/// internal name (see init_order.mbt).
let injecteq_id : String = mk_internal_id("injection equation")

///|
/// [revtoptac n0]: reverts the order of the premises of the goal beyond the
/// first [n0] ones.
fn ssrelim_revtoptac(n0 : Int32) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    let env = gl.env()
    let n = @engine.nb_prod(sigma, concl) - n0
    let (dc, cl) = @engine.decompose_prod_n_decls_e(sigma, n, concl)
    let ty = @engine.it_mk_prod_or_letin_e(cl, { decls: dc.decls.rev(), })
    let dc_ : @kernel.RelContext = {
      decls: dc.decls.concat(
        @list.List::singleton(
          LocalAssum(@kernel.BinderAnnot::make(Name(rev_id), Relevant), ty),
        ),
      ),
    }
    @proofs.refine(typecheck=true, sigma => {
      let f = @engine.it_mk_lambda_or_letin_e(
        mk_eta_app(@engine.mk_rel(n + 1), -n, 1),
        dc_,
      )
      let (sigma, ev) = @engine.new_evar(env, sigma, ty)
      (sigma, @engine.mk_app_e(f, [ev]))
    })
  })
}

///|
/// The warning [spurious-ssr-injection] (registered at initialisation, see
/// init_order.mbt).
let nothing_to_inject : @lib.WarnMsg[
  (@engine.EvarMap, @kernel.Env, @kernel.Constr),
] = @lib.CWarnings::create(
  name="spurious-ssr-injection",
  category=@lib.CoreCategories::ssr(),
  x => {
    let (sigma, env, ty) = x
    let pty = @printing.pr_econstr_env(env, sigma, ty) catch {
      _ => @engine.Internal::print_constr_env(env, sigma, ty)
    }
    @lib.str("SSReflect: cannot obtain new equations out of") +
    @lib.fnl() +
    @lib.str("  ") +
    pty +
    @lib.fnl() +
    @lib.str("Did you write an extra [] in the intro pattern?")
  },
)

///|
/// [equality_inj l b id c]: [injection c], warning (and discharging [id])
/// if there is nothing to inject.
fn ssrelim_equality_inj(
  l : @list.List[
    @lib.CAst[
      @proofs.IntroPatternExpr[
        (@kernel.Env, @engine.EvarMap) -> (@engine.EvarMap, @kernel.Constr) raise,
      ],
    ],
  ]?,
  b : Bool,
  id : String,
  c : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    @engine.tcl_orelse(
      @tactics.inj(None, injection_in_context=false, l, b, None, c),
      e => {
        match @lib.Loc::strip(e) {
          @tactics.NothingToInject =>
            @engine.tcl_bind(tac_typeof(@engine.mk_var(id)), ty => {
              nothing_to_inject.warn((gl.sigma(), gl.env(), ty))
              discharge_hyp((id, (id, "")))
            })
          _ => @engine.tcl_zero(e)
        }
      },
    )
  })
}

///|
/// [injectidl2rtac id c]
fn ssrelim_injectidl2rtac(
  id : String,
  c : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    @tactics.tcl_then(
      ssrelim_equality_inj(None, true, id, c),
      ssrelim_revtoptac(@engine.nb_prod(sigma, concl)),
    )
  })
}

///|
/// [injectl2rtac sigma c]
fn ssrelim_injectl2rtac(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  match @engine.kind(sigma, c) {
    Var(id) => ssrelim_injectidl2rtac(id, (@engine.mk_var(id), NoBindings))
    _ => {
      let id = injecteq_id
      let xhavetac = (id : String, c : @kernel.Constr) => {
        @tactics.pose_proof(Name(id), c)
      }
      @tactics.tcl_thenlist(
        @list.List([
          xhavetac(id, c),
          ssrelim_injectidl2rtac(id, (@engine.mk_var(id), NoBindings)),
          @tactics.clear(@list.List::singleton(id)),
        ]),
      )
    }
  }
}

///|
/// [is_injection_case env sigma c]: is the type of [c] an equality?
pub fn is_injection_case(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool raise {
  let (sigma, cty) = @pretyping.type_of(env, sigma, c)
  let (mind, _) = @pretyping.eval_to_quantified_ind(env, sigma, cty)
  @library.check_ref("core.eq.type", IndRef(mind))
}

///|
/// [perform_injection c]: injection of the (possibly quantified) equation
/// [c], the new equations being pushed on the goal.
pub fn perform_injection(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, cty) = @pretyping.type_of(env, sigma, c)
    let (_mind, t) = @pretyping.reduce_to_quantified_ind(env, sigma, cty)
    let (dc, eqt) = @engine.decompose_prod_e(sigma, t)
    if dc.is_empty() {
      return ssrelim_injectl2rtac(sigma, c)
    }
    if !@engine.Vars::closed0(sigma, eqt) {
      @lib.user_err(@lib.str("can't decompose a quantified equality"))
    }
    let cl = gl.concl()
    let n = dc.length()
    let c_eq = mk_eta_app(c, n, 2)
    let cl1 = @engine.mk_lambda(
      @kernel.BinderAnnot::make(Anonymous, Relevant),
      @engine.mk_arrow(eqt, Relevant, cl),
      @engine.mk_app_e(@engine.mk_rel(1), [c_eq]),
    )
    let id = injecteq_id
    let id_with_ebind : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]) = (
      @engine.mk_var(id),
      NoBindings,
    )
    let injtac = @tactics.tcl_then(
      introid(id),
      ssrelim_injectidl2rtac(id, id_with_ebind),
    )
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.tcl_thenlast(
        @tactics.apply(@engine.it_mk_lambda(cl1, dc)),
        injtac,
      ),
    )
  })
}

///|
/// [ssrscase_or_inj_tac c]: injection if [c] is an equation, case analysis
/// otherwise.
pub fn ssrscase_or_inj_tac(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    if is_injection_case(env, sigma, c) {
      perform_injection(c)
    } else {
      casetac(c, (_seed, k) => k)
    }
  })
}
