// Port of plugins/ssr/ssrfwd.ml (+ ssrfwd.mli), second part: [wlog] /
// [gen have] ([wlogtac]), [suff] ([sufftac]) and [under] / [over]
// ([undertac], [overtac]). See ssrfwd.mbt for the deviations.

///|
/// [destProd_or_LetIn sigma c]
fn ssrf_dest_prod_or_letin(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.RelDecl, @kernel.Constr) raise @kernel.DestKO {
  match @engine.kind(sigma, c) {
    Prod(n, ty, c) => (LocalAssum(n, ty), c)
    LetIn(n, bo, ty, c) => (LocalDef(n, bo, ty), c)
    _ => raise @kernel.DestKO
  }
}

///|
/// The polymorphic variant [[ `Gen of Id.t option option | `NoGen ]] of
/// [wlogtac]'s last argument: [gen have] (with the name of the general
/// hypothesis: [Some (Some id)] for a given name, [Some None] for a
/// temporary one) or [wlog] / [suff].
pub(all) enum SsrGhave {
  Gen(String??)
  NoGen
}

///|
/// [wlogtac ist (((clr0, pats), _), _) (gens, (_, ct)) hint suff ghave]:
/// the [wlog] / [without loss] tactic ([suff] for [suff wlog], [ghave]
/// for [gen have]).
pub fn[A, B, C] wlogtac(
  ist : Ist,
  arg : (((SsrClear?, SsrIpats), A), B),
  fwd : (@list.List[Wgen], (C, AstClosureTerm)),
  hint : SsrHint[@ltac.TacValue],
  suff : Bool,
  ghave : SsrGhave,
) -> @engine.Tactic[Unit] {
  let (((clr0, pats), _), _) = arg
  let (gens, (_, ct)) = fwd
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let clr0 = clr0.unwrap_or(@list.List([]))
    let pats = tcl_compile_ipats(pats)
    let mkclr = (gen : Wgen, clrs : @list.List[@engine.Tactic[Unit]]) => {
      clr_of_wgen(gen, clrs)
    }
    let mkpats = (gen : Wgen, pats : Ssriops) => {
      match gen {
        (_, Some(((x, _), _))) => pats.prepend(IOpId(hoi_id(x)))
        _ => pats
      }
    }
    let ct = match ssrterm_of_ast_closure_term(ct) {
      (a, (b, Some(ct))) =>
        match ct.v {
          CCast(_, Some(DEFAULTcast), cty) => (a, (b, Some(cty)))
          _ => anomaly("wlog: ssr cast hole deleted by typecheck")
        }
      (a, (t, None)) =>
        match t.get() {
          GCast(_, Some(DEFAULTcast), cty) => (a, (cty, None))
          _ => anomaly("wlog: ssr cast hole deleted by typecheck")
        }
    }
    let cut_implies_goal = !(suff || !(ghave is NoGen))
    let (c, args, ct, sigma) = {
      let gens = gens.filter(g => g.1 is Some(_))
      let c = @engine.mk_prop
      let c = if cut_implies_goal {
        @engine.mk_arrow(c, Relevant, concl)
      } else {
        c
      }
      let mkabs = (
        gen : Wgen,
        acc : (@engine.EvarMap, @list.List[@kernel.Constr], @kernel.Constr),
      ) => {
        let (sigma, args, c) = acc
        abs_wgen(env, sigma, false, x => x, gen, (args, c))
      }
      let (sigma, args, c) = gens
        .rev()
        .fold(init=(sigma, @list.List([]), c), (acc, gen) => mkabs(gen, acc))
      let (env, _) = gens.fold(init=(env, c), (acc, _) => {
        let (env, c) = acc
        let (rd, c) = ssrf_dest_prod_or_letin(sigma, c)
        (@engine.push_rel(rd, env), c)
      })
      let (sigma, _, ct, _) = pf_interp_ty(env, sigma, ist, ct)
      fn var2rel(
        c : @kernel.Constr,
        g : @list.List[Wgen],
        s : @list.List[String],
      ) -> @kernel.Constr raise {
        match (@engine.kind(sigma, c), g) {
          (Prod({ name: Anonymous, .. } as x, _, c), Empty) =>
            @engine.mk_prod(
              x,
              @engine.Vars::subst_vars(sigma, s.to_array(), ct),
              c,
            )
          (Sort(_), Empty) => @engine.Vars::subst_vars(sigma, s.to_array(), ct)
          (LetIn({ name: Name(id), .. } as n, b, ty, c), More(_, tail=g)) =>
            @engine.mk_letin(n, b, ty, var2rel(c, g, s.prepend(id)))
          (Prod({ name: Name(id), .. } as n, ty, c), More(_, tail=g)) =>
            @engine.mk_prod(n, ty, var2rel(c, g, s.prepend(id)))
          _ =>
            @lib.anomaly(
              @lib.str("SSR: wlog: var2rel: ") +
              @printing.pr_econstr_env(env, sigma, c),
            )
        }
      }

      let c = var2rel(c, gens, @list.List([]))
      fn pired(
        c : @kernel.Constr,
        args : @list.List[@kernel.Constr],
      ) -> @kernel.Constr raise {
        match args {
          Empty => c
          More(t, tail=ts) =>
            match @engine.kind(sigma, c) {
              Prod(_, _, c) => pired(@engine.Vars::subst1(t, c), ts)
              LetIn(id, b, ty, c) => @engine.mk_letin(id, b, ty, pired(c, args))
              _ =>
                @lib.anomaly(
                  @lib.str("SSR: wlog: pired: ") +
                  @printing.pr_econstr_env(env, sigma, c),
                )
            }
        }
      }

      (c, args, pired(c, args), sigma)
    }
    let tacipat = (pats : Ssriops) => ssrf_introstac(pats)
    let tacigens = @tactics.tcl_then(
      @tactics.tcl_thenlist(
        gens
        .rev()
        .fold(init=@list.List([cleartac(clr0)]), (acc, gen) => mkclr(gen, acc))
        .rev(),
      ),
      ssrf_introstac(
        gens.rev().fold(init=@list.List([]), (acc, gen) => mkpats(gen, acc)),
      ),
    )
    let hinttac = hinttac(ist, true, hint)
    let (cut_kind, fst_goal_tac, snd_goal_tac) = match (suff, ghave) {
      (true, NoGen) =>
        (Suff, @tactics.tcl_then(hinttac, tacipat(pats)), tacigens)
      (false, NoGen) =>
        (Suff, hinttac, @tactics.tcl_then(tacigens, tacipat(pats)))
      (true, Gen(_)) => abort("Ssrfwd.wlogtac: suff gen have")
      (false, Gen(id)) => {
        if gens.is_empty() {
          errorstrm(@lib.str("gen have requires some generalizations"))
        }
        let clear0 = cleartac(clr0)
        let (id, name_general_hyp, cleanup, pats) = match (id, pats) {
          (None, More(IOpId(id) as ip, tail=pats)) =>
            (Some(id), tacipat(@list.List([ip])), clear0, pats)
          (None, _) => (None, @tactics.tcl_idtac(), clear0, pats)
          (Some(Some(id)), _) => (Some(id), introid(id), clear0, pats)
          (Some(_), _) => {
            let id = mk_anon_id("tmp", env.named_context_val())
            (
              Some(id),
              introid(id),
              @tactics.tcl_then(clear0, @tactics.clear(@list.List([id]))),
              pats,
            )
          }
        }
        let tac_specialize = match id {
          None => @tactics.tcl_idtac()
          Some(id) =>
            if pats.is_empty() {
              @tactics.tcl_idtac()
            } else {
              let args = args.to_array()
              debug_ssr(() => {
                @lib.str("specialized=") +
                @printing.pr_econstr_env(
                  env,
                  sigma,
                  @engine.mk_app_e(@engine.mk_var(id), args),
                )
              })
              debug_ssr(() => {
                @lib.str("specialized_ty=") +
                @printing.pr_econstr_env(env, sigma, ct)
              })
              @tactics.tcl_thens(
                basecuttac(Have, ct),
                @list.List([
                  @tactics.apply(@engine.mk_app_e(@engine.mk_var(id), args)),
                  @tactics.tcl_idtac(),
                ]),
              )
            }
        }
        (
          Have,
          if hint.0 == false && hint.1.is_empty() {
            tacigens
          } else {
            hinttac
          },
          @tactics.tcl_thenlist(
            @list.List([
              name_general_hyp,
              tac_specialize,
              tacipat(pats),
              cleanup,
            ]),
          ),
        )
      }
    }
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.tcl_thens(
        basecuttac(cut_kind, c),
        @list.List([fst_goal_tac, snd_goal_tac]),
      ),
    )
  })
}

// The "suffice" tactic

///|
/// [sufftac ist ((((clr, pats), binders), simpl), ((_, c), hint))]: the
/// [suff] / [suffices] tactic.
pub fn[A] sufftac(
  ist : Ist,
  arg : (
    (((SsrClear?, SsrIpats), @list.List[SsrIpat]), @list.List[SsrIpat]),
    ((A, AstClosureTerm), SsrHint[@ltac.TacValue]),
  ),
) -> @engine.Tactic[Unit] raise {
  let ((((clr, pats), binders), simpl), ((_, c), hint)) = arg
  let clr = clr.unwrap_or(@list.List([]))
  let pats = tcl_compile_ipats(pats)
  let binders = tcl_compile_ipats(binders)
  let simpl = tcl_compile_ipats(simpl)
  let htac = @tactics.tcl_then(ssrf_introstac(pats), hinttac(ist, true, hint))
  let c = match ssrterm_of_ast_closure_term(c) {
    (a, (b, Some(ct))) =>
      match ct.v {
        CCast(_, Some(DEFAULTcast), cty) => (a, (b, Some(cty)))
        _ => anomaly("suff: ssr cast hole deleted by typecheck")
      }
    (a, (t, None)) =>
      match t.get() {
        GCast(_, Some(DEFAULTcast), cty) => (a, (cty, None))
        _ => anomaly("suff: ssr cast hole deleted by typecheck")
      }
  }
  let ctac = @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let (sigma, _, ty, _) = pf_interp_ty(env, sigma, ist, c)
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), basesufftac(ty))
  })
  @tactics.tcl_thens(
    ctac,
    @list.List([
      htac,
      @tactics.tcl_then(cleartac(clr), ssrf_introstac(binders.concat(simpl))),
    ]),
  )
}

///|
/// [is_app_evar sigma t]
fn ssrf_is_app_evar(sigma : @engine.EvarMap, t : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, t) {
    Evar(_) => true
    App(t, _) =>
      match @engine.kind(sigma, t) {
        Evar(_) => true
        _ => false
      }
    _ => false
  }
}

///|
/// [ncons n e]
fn[A] ssrf_ncons(n : Int32, e : A) -> @list.List[A] raise {
  if n == 0 {
    @list.List([])
  } else if n > 0 {
    ssrf_ncons(n - 1, e).prepend(e)
  } else {
    raise Failure("ncons")
  }
}

///|
/// [Array.sub a ofs len]
fn[A] ssrf_array_sub(a : Array[A], ofs : Int32, len : Int32) -> Array[A] raise {
  if ofs < 0 || len < 0 || ofs > a.length() - len {
    raise @clib.InvalidArgument("Array.sub")
  }
  Array::makei(len, i => a[ofs + i])
}

///|
/// [intro_lock]'s [protect_subgoal env sigma hd args]
fn ssrf_protect_subgoal(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  hd : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(tac_mk_ssr_const("Under_rel"), under_rel => {
    @engine.tcl_bind(tac_mk_ssr_const("Under_rel_from_rel"), under_from_rel => {
      @tactics.refine(typecheck=true, sigma => {
        let lm2 = args.length() - 2
        let (sigma, carrier) = @pretyping.type_of(
          env,
          sigma,
          ssrip_array_get(args, lm2),
        )
        let rel = @engine.mk_app_e(hd, ssrf_array_sub(args, 0, lm2))
        let rel_args = ssrf_array_sub(args, lm2, 2)
        let under_rel_args = [carrier, rel] + rel_args
        let ty = @engine.mk_app_e(under_rel, under_rel_args)
        let (sigma, t) = @engine.new_evar(env, sigma, ty)
        (sigma, @engine.mk_app_e(under_from_rel, under_rel_args + [t]))
      })
    })
  })
}

///|
/// [intro_lock]'s [lock_eq ()]
fn ssrf_lock_eq() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_ => {
    @engine.tcl_orelse(
      tcl_ipat(@list.List([IOpTemporay, IOpEqGen(ssrf_lock_eq())])),
      _exn => {
        @engine.Goal::enter(gl => {
          let c = gl.concl()
          let sigma = gl.sigma()
          let env = gl.env()
          match @engine.kind_of_type(sigma, c) {
            AtomicType(hd, args) if (
                args.length() >= 2 &&
                ssrf_is_app_evar(sigma, args[args.length() - 1]) &&
                ssr_is_setoid(env, sigma, hd, args)
              ) ||
              // if the last condition above [ssr_is_setoid ...] holds then
              // [Corelib.Classes.RelationClasses] has been required
              // if this is not the case, the tactic can still succeed when
              // the considered relation is [Corelib.Init.Logic.iff]
              (
                is_const_ref(env, sigma, hd, @library.lib_ref("core.iff.type")) &&
                args.length() == 2 &&
                ssrf_is_app_evar(sigma, args[1])
              ) => ssrf_protect_subgoal(env, sigma, hd, args)
            _ => {
              let t = @pretyping.whd_all(env, sigma, c)
              match @engine.kind_of_type(sigma, t) {
                AtomicType(hd, args) if is_ind_ref(
                    env,
                    sigma,
                    hd,
                    @library.lib_ref("core.eq.type"),
                  ) &&
                  args.length() == 3 &&
                  ssrf_is_app_evar(sigma, args[2]) =>
                  ssrf_protect_subgoal(env, sigma, hd, args)
                _ => {
                  debug_ssr(() => {
                    @lib.str("under: stop:") +
                    @printing.pr_econstr_env(env, sigma, t)
                  })
                  @engine.tcl_unit(())
                }
              }
            }
          }
        })
      },
    )
  })
}

///|
/// [intro_lock ipats]
fn ssrf_intro_lock(ipats : SsrIpats) -> @engine.Tactic[Unit] raise {
  let hnf_ = @engine.tcl_bind(@engine.numgoals(), ng => {
    @engine.tcl_dispatch(
      ssrf_ncons(ng - 1, ssrsmovetac).concat(@list.List([@engine.tcl_unit(())])),
    )
  })
  let lock = ssrf_lock_eq()
  let ipat_tac = tcl_ipat_ssr(ipats)
  @engine.tcl_then(@engine.tcl_then(hnf_, ipat_tac), lock)
}

///|
/// [pretty_rename evar_map term varnames]
fn ssrf_pretty_rename(
  evar_map : @engine.EvarMap,
  term : @kernel.Constr,
  varnames : @list.List[@kernel.Name],
) -> @kernel.Constr {
  fn aux(
    term : @kernel.Constr,
    vars : @list.List[@kernel.Name],
  ) -> @kernel.Constr {
    try {
      match vars {
        Empty => term
        More(Anonymous, tail=varnames) => {
          let (name, types, body) = @engine.dest_lambda(evar_map, term)
          let res = aux(body, varnames)
          @engine.mk_lambda(name, types, res)
        }
        More(Name(_) as name, tail=varnames) => {
          let ({ relevance: r, .. }, types, body) = @engine.dest_lambda(
            evar_map, term,
          )
          let res = aux(body, varnames)
          @engine.mk_lambda(@kernel.BinderAnnot::make(name, r), types, res)
        }
      }
    } catch {
      @kernel.DestKO => term
    }
  }

  aux(term, varnames)
}

///|
/// [overtac]: [over].
pub let overtac : @engine.Tactic[Unit] = ssr_n_tac("over", -1)

///|
/// [check_numgoals ?(minus = 0) nh]
fn ssrf_check_numgoals(nh : Int32, minus~ : Int32 = 0) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.numgoals(), ng => {
    if nh != ng {
      let errmsg = @lib.str("Incorrect number of tactics") +
        @lib.spc() +
        @lib.str("(expected ") +
        @lib.int(ng - minus) +
        @lib.str(@clib.CString::plural(ng, " tactic")) +
        @lib.str(", was given ") +
        @lib.int(nh - minus) +
        @lib.str(").")
      @lib.user_err(errmsg)
    } else {
      @engine.tcl_unit(())
    }
  })
}

///|
/// [undertac ?(pad_intro = false) ist ipats ((dir, _), _ as rule) hint]:
/// the [under] tactic. [pad_intro] indicates whether the intro pattern
/// [=> i..] must be turned into [=> [i..|i..|i..|]] (n+1 branches,
/// assuming there are n provided tactics in the [do [..|..|..]] hint; it
/// is useful when the intro pattern is [=> *]); otherwise [=> i..] is
/// turned into [=> [i..|]].
pub fn undertac(
  ist : Ist,
  ipats : SsrIpats?,
  rule : SsrRwarg,
  hint : SsrHint[@ltac.TacValue],
  pad_intro~ : Bool = false,
) -> @engine.Tactic[Unit] raise {
  let is_nullhint = hint.0 == true && hint.1.is_empty()
  let is_nohint = hint.0 == false && hint.1.is_empty()
  // total number of implied hints
  let nh = hint.1.length() + (if is_nullhint { 2 } else { 1 })
  let varnames = {
    fn aux(
      acc : @list.List[@kernel.Name],
      l : SsrIpats,
    ) -> @list.List[@kernel.Name] {
      match l {
        More(IPatId(id), tail=rest) => aux(acc.prepend(Name(id)), rest)
        More(IPatClear(_), tail=rest) => aux(acc, rest)
        More(IPatSimpl(_), tail=rest) => aux(acc, rest)
        More(IPatAnon(One(_) | Drop), tail=rest) =>
          aux(acc.prepend(Anonymous), rest)
        _ => acc.rev()
      }
    }

    aux(
      @list.List([]),
      match ipats {
        None => @list.List([])
        Some(More(IPatCase(Regular(More(l, tail=_))), tail=_)) => l
        Some(l) => l
      },
    )
  }
  // If we find a "=> [|]" we add 1 | to get "=> [||]" for the extra goal
  // (the one that is left once we run over)
  let ipats : SsrIpats = match ipats {
    None => @list.List([IPatNoop])
    Some(l) if pad_intro => {
      // typically, ipats = Some [IPatAnon All]
      let new_l = ssrf_ncons(nh - 1, l)
      @list.List([IPatCase(Regular(new_l.concat(@list.List([@list.List([])]))))])
    }
    Some(More(IPatCase(Regular(Empty)), tail=_) as ipats) => ipats
    // Erik: is the previous line correct/useful?
    Some(More(IPatCase(Regular(l)), tail=rest)) =>
      rest.prepend(IPatCase(Regular(l.concat(@list.List([@list.List([])])))))
    Some(More(IPatCase(Block(_)), tail=_) as l) => l
    Some(l) => @list.List([IPatCase(Regular(@list.List([l, @list.List([])])))])
  }
  let map_redex = (
    env : @kernel.Env,
    evar_map : @engine.EvarMap,
    _before : @kernel.Constr,
    t : @kernel.Constr,
  ) => {
    debug_ssr(() => {
      @lib.str("under vars: ") +
      varnames.fold(init=@lib.mt(), (acc, n) => acc + ssrip_pr_name(n))
    })
    let (evar_map, _ty) = @pretyping.type_of(env, evar_map, t)
    let new_t = (fn() raise {
      // pretty-rename the bound variables
      let (f, ar) = @engine.dest_app(evar_map, t)
      let lam = ar[ar.length() - 1]
      debug_ssr(() => {
        @lib.str("under: mapping:") +
        @printing.pr_econstr_env(env, evar_map, lam)
      })
      let new_lam = ssrf_pretty_rename(evar_map, lam, varnames)
      let (new_ar, len1) = (ar.copy(), ar.length() - 1)
      new_ar[len1] = new_lam
      @engine.mk_app_e(f, new_ar)
    })() catch {
      @kernel.DestKO => {
        debug_ssr(() => {
          @lib.str("under: cannot pretty-rename bound variables with destApp")
        })
        t
      }
      e => raise e
    }
    debug_ssr(() => {
      @lib.str("under: to:") + @printing.pr_econstr_env(env, evar_map, new_t)
    })
    (evar_map, new_t)
  }
  let undertacs = if is_nohint {
    @engine.tcl_unit(())
  } else {
    let betaiota = @tactics.reduct_in_concl(
      cast=false,
      check=false,
      ((env, sigma, c) => @pretyping.nf_betaiota(env, sigma, c), DEFAULTcast),
    )
    // Usefulness of check_numgoals: tclDISPATCH would be enough, except for
    // the error message w.r.t. the number of provided/expected tactics, as
    // the last one is implied
    let tacs = (if is_nullhint { @list.List([None]) } else { hint.1 }).map(x => {
      match x {
        None => overtac
        Some(e) => @engine.tcl_then(ssrevaltac(ist, e), overtac)
      }
    })
    @engine.tcl_then(
      ssrf_check_numgoals(minus=1, nh),
      @engine.tcl_dispatch(tacs.concat(@list.List([betaiota]))),
    )
  }
  let rew = ssrrewritetac(under=true, map_redex~, ist, @list.List([rule]))
  let lock = ssrf_intro_lock(ipats)
  @engine.tcl_then(@engine.tcl_then(rew, lock), undertacs)
}
