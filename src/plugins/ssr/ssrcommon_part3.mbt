// Port of plugins/ssr/ssrcommon.ml (+ ssrcommon.mli), part 3: the basic
// tactics ([introid], [intro_anon]), the multipliers ([tclMULT]),
// [cleartac], the generalisation tactics ([gentac], [genstac],
// [interp_gen], [abs_wgen]), [unfold], the "new code" tactics ([tclINTRO]
// & co., [tacTYPEOF], [tacMKPROD], ...), [unprotecttac], the per-goal
// state [MakeState] and the reference tests.
//
// Deviations: see the list in ssrcommon.mbt.

// Basic tactics

///|
/// [fst_prod red tac]: calls [tac] on the name of the first product (or
/// let-in) of the goal, head-reducing it once if needed.
fn ssrc_fst_prod(
  red : Bool,
  tac : (@kernel.Name) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    match @engine.kind(gl.sigma(), concl) {
      Prod(id, _, _) | LetIn(id, _, _, _) => tac(id.name)
      _ =>
        if red {
          @tactics.tcl_zeromsg(
            @lib.str("No product even after head-reduction."),
          )
        } else {
          @tactics.tcl_then(@tactics.hnf_in_concl(), ssrc_fst_prod(true, tac))
        }
    }
  })
}

///|
/// [introid ?(orig=ref Anonymous) name]: introduces the first premise under
/// the name [name] (after a beta step if the goal is a beta redex),
/// storing its original name in [orig].
pub fn introid(
  name : String,
  orig~ : Ref[@kernel.Name] = Ref(Anonymous),
) -> @engine.Tactic[Unit] {
  @engine.tcl_then(
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let g = gl.concl()
      match @engine.kind(sigma, g) {
        App(hd, _) if @engine.is_lambda(sigma, hd) =>
          convert_concl_no_check(@pretyping.whd_beta(env, sigma, g))
        _ => @tactics.tcl_idtac()
      }
    }),
    ssrc_fst_prod(false, id => {
      orig.val = id
      @tactics.intro_mustbe_force(name)
    }),
  )
}

///|
/// [anontac decl]: introduces [decl] under an inaccessible name.
fn ssrc_anontac(decl : @kernel.RelDecl) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let id = match decl.name() {
      Name(id) =>
        if is_discharged_id(id) {
          id
        } else {
          mk_anon_id(id, env.named_context_val())
        }
      _ => mk_anon_id(ssr_anon_hyp, env.named_context_val())
    }
    introid(id)
  })
}

///|
/// [intro_anon ()]
fn ssrc_intro_anon() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    let d = match @engine.decompose_prod_n_decls_e(sigma, 1, concl).0.decls {
      More(d, ..) => d
      Empty => raise Failure("hd")
    }
    @engine.tcl_orelse(ssrc_anontac(d), err0 => {
      @engine.tcl_orelse(
        @engine.tcl_then(@tactics.red_in_concl(), ssrc_intro_anon()),
        _ => @engine.tcl_zero(err0),
      )
    })
  })
}

///|
/// [intro_anon]: introduces the first premise under an inaccessible name
/// (reducing the goal if needed).
pub let intro_anon : @engine.Tactic[Unit] = ssrc_intro_anon()

///|
/// [is_pf_var sigma c]: is [c] a variable of the proof (not of a section)?
fn ssrc_is_pf_var(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, c) {
    Var(id) => not_section_id(id)
    _ => false
  }
}

///|
/// [hyp_of_var sigma v]
fn ssrc_hyp_of_var(sigma : @engine.EvarMap, v : @kernel.Constr) -> SsrHyp {
  match @engine.kind(sigma, v) {
    Var(id) => SsrHyp((None, id))
    _ => abort("Ssrcommon.hyp_of_var: not a variable")
  }
}

///|
/// [interp_clr sigma (oclr, (k, c))]: the clear switch, extended with the
/// variable [c] when it is a plain proof variable.
pub fn interp_clr(
  sigma : @engine.EvarMap,
  arg : (SsrHyps?, (SsrTermKind, @kernel.Constr)),
) -> SsrHyps {
  match arg {
    (Some(clr), (k, c)) if (k == NoFlag || k == WithAt) &&
      ssrc_is_pf_var(sigma, c) => clr.prepend(ssrc_hyp_of_var(sigma, c))
    (Some(clr), _) => clr
    (None, _) => @list.List([])
  }
}

// Basic tacticals: multipliers

///|
/// [tclID tac]
fn ssrc_tcl_id(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  tac
}

///|
/// [tclDOTRY n tac]
fn ssrc_tcl_dotry(
  n : Int32,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  if n <= 0 {
    return @tactics.tcl_idtac()
  }
  fn loop_(i : Int32) -> @engine.Tactic[Unit] {
    if i == n {
      @tactics.tcl_try(tac)
    } else {
      @tactics.tcl_try(@tactics.tcl_then(tac, loop_(i + 1)))
    }
  }

  loop_(1)
}

///|
/// [tclDO n tac]: [tac] [n] times, errors being prefixed with the
/// iteration.
fn ssrc_tcl_do(n : Int32, tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  let prefix = (i : Int32) => {
    @lib.str("At iteration ") + @lib.int(i) + @lib.str(": ")
  }
  let tac_err_at = (i : Int32) => {
    @engine.Goal::enter(_ => {
      @engine.tcl_orelse(tac, e => {
        match @lib.Loc::strip(e) {
          @lib.UserError(l, s) => {
            let e_ = @lib.UserError(l, prefix(i) + s)
            let e_ = match @lib.Loc::get_loc(e) {
              Some(loc) => @lib.Loc::add_loc(e_, loc)
              None => e_
            }
            @engine.tcl_zero(e_)
          }
          _ => @engine.tcl_zero(e)
        }
      })
    })
  }
  fn loop_(i : Int32) -> @engine.Tactic[Unit] {
    @engine.Goal::enter(_ => {
      if i == n {
        tac_err_at(i)
      } else {
        @tactics.tcl_then(tac_err_at(i), loop_(i + 1))
      }
    })
  }

  loop_(1)
}

///|
/// [tclAT_LEAST_ONCE t]
fn ssrc_tcl_at_least_once(t : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @tactics.tcl_then(t, @tactics.tcl_repeat(t))
}

///|
/// [tclMULT (n, mmod)]: the multiplier [n!] / [n?] / [!] / [?].
pub fn tcl_mult(
  m : (Int32, SsrMmod),
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  match m {
    (0, May) => @tactics.tcl_repeat(tac)
    (1, May) => @tactics.tcl_try(tac)
    (n, May) => ssrc_tcl_dotry(n, tac)
    (0, Must) => ssrc_tcl_at_least_once(tac)
    (n, Must) if n > 1 => ssrc_tcl_do(n, tac)
    _ => ssrc_tcl_id(tac)
  }
}

///|
/// [cleartac clr]
pub fn cleartac(clr : SsrHyps) -> @engine.Tactic[Unit] {
  @engine.tcl_then(
    ssrc_pf_check_hyps_uniq(@list.List([]), clr),
    @tactics.clear(hyps_ids(clr)),
  )
}

///|
/// [get_hyp env sigma id]
fn ssrc_get_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> @kernel.NamedDecl raise {
  match env.lookup_named(id) {
    Some(d) => @engine.of_named_decl(d)
    None => raise @proofs.RefinerError(env, sigma, NoSuchHyp(id))
  }
}

// Generalize tactic

///|
/// [pf_interp_gen_aux env sigma ~concl to_ind ((oclr, occ), t)]: the
/// conversion flag, the pattern, the generalized goal, the generalized
/// term, the clear switch and the evar map.
fn ssrc_pf_interp_gen_aux(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl~ : @kernel.Constr,
  to_ind : Bool,
  gen : ((SsrHyps?, @ssrmatching.Occ), @ssrmatching.Cpattern),
) -> (
  Bool,
  @ssrmatching.Pattern,
  @kernel.Constr,
  @kernel.Constr,
  SsrHyps,
  @engine.EvarMap,
) raise {
  let ((oclr, occ), t) = gen
  let pat = @ssrmatching.interp_cpattern(env, sigma, t, None) // UGLY API
  // The universe state of the pattern extends the one of [sigma], and
  // [fill_rel_occ_pattern] returns an extension of it
  let (sigma, c, cl) = @ssrmatching.fill_rel_occ_pattern(
    env, sigma, concl, pat, occ,
  )
  let clr = interp_clr(sigma, (oclr, (@ssrmatching.tag_of_cpattern(t), c)))
  if !@engine.occur_existential(sigma, c) {
    if @ssrmatching.tag_of_cpattern(t) == WithAt {
      match @engine.kind(sigma, c) {
        Var(x) =>
          match ssrc_get_hyp(env, sigma, x) {
            NLocalAssum(_, _, _) =>
              errorstrm(@lib.str("@ can be used with let-ins only"))
            NLocalDef(name, r, b, ty) =>
              (
                true,
                pat,
                @engine.mk_letin(
                  @kernel.BinderAnnot::make(Name(name), r),
                  b,
                  ty,
                  cl,
                ),
                c,
                clr,
                sigma,
              )
          }
        _ => errorstrm(@lib.str("@ can be used with variables only"))
      }
    } else {
      let (sigma, ccl) = ssrc_pf_mkprod(env, sigma, c, cl)
      (false, pat, ccl, c, clr, sigma)
    }
  } else if to_ind && occ is None {
    let (p, evs, _) = abs_evars(env, sigma, (pat.pat_sigma, c))
    if evs.is_empty() {
      anomaly("occur_existential but no evars")
    } else {
      let (sigma, pty, rp) = ssrc_pfe_type_relevance_of(env, sigma, p)
      (
        false,
        pat,
        @engine.mk_prod(
          @kernel.BinderAnnot::make(constr_name(sigma, c), rp),
          pty,
          concl,
        ),
        p,
        clr,
        sigma,
      )
    }
  } else {
    @lib.user_err(
      loc?=@ssrmatching.loc_of_cpattern(t),
      @lib.str("generalized term didn't match"),
    )
  }
}

///|
/// [genclrtac cl cs clr]: [apply_type cl cs] then clears [clr]. apply_type
/// may give a type error, but the useful message is the one of clear. You
/// type "move: x" and you get "x is used in hyp H" instead of "The term H
/// has type T x but is expected to have type T x0".
pub fn genclrtac(
  cl : @kernel.Constr,
  cs : @list.List[@kernel.Constr],
  clr : @list.List[SsrHyp],
) -> @engine.Tactic[Unit] {
  @engine.tcl_then(
    @engine.tcl_orelse(@tactics.apply_type(typecheck=true, cl, cs), type_err => {
      @engine.tcl_then(
        @tactics.exfalso(),
        @engine.tcl_then(cleartac(clr), @engine.tcl_zero(type_err)),
      )
    }),
    cleartac(clr),
  )
}

///|
/// [gentac gen]: generalizes the goal over the term matched by [gen].
pub fn gentac(gen : (SsrDocc, @ssrmatching.Cpattern)) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let (conv, _, cl, c, clr, sigma) = ssrc_pf_interp_gen_aux(
      env,
      sigma,
      concl~,
      false,
      gen,
    )
    debug_ssr(() => {
      @lib.str("c@gentac=") + @printing.pr_econstr_env(env, sigma, c)
    })
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      if conv {
        @tactics.tcl_then(convert_concl(check=true, cl), cleartac(clr))
      } else {
        genclrtac(cl, @list.List([c]), clr)
      },
    )
  })
}

///|
/// [genstac (gens, clr)]
pub fn genstac(
  arg : (
    @list.List[((@list.List[SsrHyp]?, @ssrmatching.Occ), @ssrmatching.Cpattern)],
    @list.List[SsrHyp],
  ),
) -> @engine.Tactic[Unit] {
  let (gens, clr) = arg
  @tactics.tcl_thenlist(gens.rev_map(gentac).prepend(cleartac(clr)))
}

///|
/// [interp_gen env sigma ~concl to_ind gen]: the generalized goal, the
/// generalized term and the clear switch.
pub fn interp_gen(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl~ : @kernel.Constr,
  to_ind : Bool,
  gen : ((@list.List[SsrHyp]?, @ssrmatching.Occ), @ssrmatching.Cpattern),
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr, @list.List[SsrHyp])) raise {
  let (_, _, a, b, c, sigma) = ssrc_pf_interp_gen_aux(
    env,
    sigma,
    concl~,
    to_ind,
    gen,
  )
  (sigma, (a, b, c))
}

///|
/// [is_protect hd env sigma]: is [hd] the constant [protect_term]?
pub fn is_protect(
  hd : @kernel.Constr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> Bool raise {
  let protect_c = mk_ssr_ref("protect_term")
  @engine.is_ref_x(env, sigma, protect_c, hd)
}

///|
/// [RelDecl.set_name na decl]
fn ssrc_rel_set_name(na : @kernel.Name, d : @kernel.RelDecl) -> @kernel.RelDecl {
  match d {
    LocalAssum(x, t) => LocalAssum({ ..x, name: na, }, t)
    LocalDef(x, b, t) => LocalDef({ ..x, name: na, }, b, t)
  }
}

///|
/// [abs_wgen env sigma keep_let f gen (args, c)]: abstracts the goal [c]
/// over the generalization [gen] (named [f x]); returns the evar map, the
/// arguments to apply and the new goal.
pub fn[A] abs_wgen(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  keep_let : Bool,
  f : (String) -> String,
  gen : (A, ((SsrHypOrId, String), @ssrmatching.Cpattern?)?),
  ac : (@list.List[@kernel.Constr], @kernel.Constr),
) -> (@engine.EvarMap, @list.List[@kernel.Constr], @kernel.Constr) raise {
  let (args, c) = ac
  let sigma_ = sigma
  let evar_closed = (t : @kernel.Constr, p : @ssrmatching.Cpattern) => {
    if @engine.occur_existential(sigma_, t) {
      @lib.user_err(
        loc?=@ssrmatching.loc_of_cpattern(p),
        @ssrmatching.pr_econstr_pat(env, sigma_, t) +
        @lib.str(" contains holes and matches no subterm of the goal."),
      )
    }
  }
  match gen {
    (_, Some(((x, mode), None))) if mode == "@" || (mode == " " && keep_let) => {
      let x = hoi_id(x)
      let decl = ssrc_get_hyp(env, sigma, x)
      let body = @engine.mk_prod_or_letin(
        ssrc_rel_set_name(Name(f(x)), decl.to_rel_decl()),
        @engine.Vars::subst_var(sigma, x, c),
      )
      (
        sigma,
        if decl.get_value() is Some(_) {
          args
        } else {
          args.prepend(@engine.mk_var(x))
        },
        body,
      )
    }
    (_, Some(((x, _), None))) => {
      let x = hoi_id(x)
      let hyp = ssrc_get_hyp(env, sigma, x)
      let x_ = @kernel.BinderAnnot::make(Name(f(x)), hyp.relevance())
      let prod = @engine.mk_prod(
        x_,
        hyp.get_type(),
        @engine.Vars::subst_var(sigma, x, c),
      )
      (sigma, args.prepend(@engine.mk_var(x)), prod)
    }
    (_, Some(((x, "@"), Some(p)))) => {
      let x = hoi_id(x)
      let cp = @ssrmatching.interp_cpattern(env, sigma, p, None)
      let (sigma, t, c) = @ssrmatching.fill_rel_occ_pattern(
        env,
        sigma,
        c,
        cp,
        None,
      )
      evar_closed(t, p)
      let ut = red_product_skip_id(env, sigma, t)
      let (sigma, ty, r) = ssrc_pfe_type_relevance_of(env, sigma, t)
      (
        sigma,
        args,
        @engine.mk_letin(@kernel.BinderAnnot::make(Name(f(x)), r), ut, ty, c),
      )
    }
    (_, Some(((x, _), Some(p)))) => {
      let x = hoi_id(x)
      let cp = @ssrmatching.interp_cpattern(env, sigma, p, None)
      let (sigma, t, c) = @ssrmatching.fill_rel_occ_pattern(
        env,
        sigma,
        c,
        cp,
        None,
      )
      evar_closed(t, p)
      let (sigma, ty, r) = ssrc_pfe_type_relevance_of(env, sigma, t)
      (
        sigma,
        args.prepend(t),
        @engine.mk_prod(@kernel.BinderAnnot::make(Name(f(x)), r), ty, c),
      )
    }
    _ => (sigma, args, c)
  }
}

///|
/// [clr_of_wgen gen clrs]: the clear tactics of a generalization.
pub fn[A, B] clr_of_wgen(
  gen : (SsrHyps, ((SsrHypOrId, A), B?)?),
  clrs : @list.List[@engine.Tactic[Unit]],
) -> @list.List[@engine.Tactic[Unit]] {
  match gen {
    (clr, Some(((x, _), None))) => {
      let x = hoi_id(x)
      clrs
      .prepend(cleartac(@list.List([SsrHyp((None, x))])))
      .prepend(cleartac(clr))
    }
    (clr, _) => clrs.prepend(cleartac(clr))
  }
}

///|
/// [reduct_in_concl ~check t]
fn ssrc_reduct_in_concl(
  check~ : Bool,
  t : ReductionFunction,
) -> @engine.Tactic[Unit] {
  @tactics.reduct_in_concl(cast=false, check~, (t, DEFAULTcast))
}

///|
/// [unfold cl]: unfolds the constants [cl] in the goal (with beta, match,
/// fix and cofix).
pub fn unfold(cl : @list.List[@kernel.Constr]) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    let flags = @kernel.mkflags([
      @kernel.fBETA, @kernel.fMATCH, @kernel.fFIX, @kernel.fCOFIX, @kernel.fDELTA,
    ])
    let flags = cl.fold(init=flags, (accu, c) => {
      accu.add(CONST(@engine.dest_const(sigma, c).0))
    })
    ssrc_reduct_in_concl(check=false, (env, sigma, c) => {
      @pretyping.clos_norm_flags(flags, env, sigma, c)
    })
  })
}

///|
/// [pf_apply f] (= [Goal.enter_one (fun gl -> f (Goal.env gl) (Goal.sigma
/// gl))])
fn[A] ssrc_pf_apply(
  f : (@kernel.Env, @engine.EvarMap) -> @engine.Tactic[A] raise,
) -> @engine.Tactic[A] {
  @engine.Goal::enter_one(loc="plugins/ssr/ssrcommon.ml pf_apply", gl => {
    f(gl.env(), gl.sigma())
  })
}

///|
/// [tclINTERP_AST_CLOSURE_TERM_AS_CONSTR c]: interprets [c] (in its
/// recorded Ltac context) in each goal.
pub fn tcl_interp_ast_closure_term_as_constr(
  c : AstClosureTerm,
) -> @engine.Tactic[@list.List[@kernel.Constr]] {
  @engine.tcl_independentl(
    ssrc_pf_apply((env, sigma) => {
      let old_ssrterm : @interp.GlobConstrAndExpr = (mk_r_hole, Some(c.body))
      let ist = option_assert_get(
        c.interp_env,
        @lib.str("tclINTERP_AST_CLOSURE_TERM_AS_CONSTR: term with no ist"),
      )
      let (sigma, t) = @ltac.interp_constr_gen(
        WithoutTypeConstraint,
        ist,
        env,
        sigma,
        old_ssrterm,
      )
      @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(t))
    }),
  )
}

///|
/// [tacEVAL_TO_QUANTIFIED_IND ty]
fn ssrc_tac_eval_to_quantified_ind(
  ty : @kernel.Constr,
) -> @engine.Tactic[(@kernel.Inductive, @kernel.Instance)] {
  ssrc_pf_apply((env, sigma) => {
    @engine.tcl_unit(@pretyping.eval_to_quantified_ind(env, sigma, ty)) catch {
      e if @lib.CErrors::noncritical(e) => @engine.tcl_zero(e)
      e => raise e
    }
  })
}

///|
/// [tacTYPEOF c]: the type of [c] (in the focused goal).
pub fn tac_typeof(c : @kernel.Constr) -> @engine.Tactic[@kernel.Constr] {
  @engine.Goal::enter_one(loc="plugins/ssr/ssrcommon.ml tacTYPEOF", g => {
    let (sigma, env) = (g.sigma(), g.env())
    let (sigma, ty) = @pretyping.type_of(env, sigma, c)
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(ty))
  })
}

///|
/// [unsafe_intro env decl ~relevance b]: this tactic creates a partial
/// proof realizing the introduction rule, but does not check anything.
fn ssrc_unsafe_intro(
  env : @kernel.Env,
  decl : @kernel.NamedDecl,
  relevance~ : @kernel.Relevance,
  b : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @proofs.refine_with_principal(typecheck=false, sigma => {
    let ctx = env.named_context_val()
    let nctx = ctx.push(ProofVar, decl)
    let inst = @engine.identity_subst_val(env.named_context_val())
    let ninst = @clib.SList::cons(@engine.mk_rel(1), inst)
    let nb = @engine.Vars::subst1(@engine.mk_var(decl.id()), b)
    let (sigma, ev) = @engine.new_pure_evar(nctx, sigma, relevance~, nb)
    (
      sigma,
      @engine.mk_named_lambda_or_letin(
        sigma,
        decl,
        @engine.mk_evar((ev, ninst)),
      ),
      Some(ev),
    )
  })
}

///|
/// [set_decl_id id decl]: the rel declaration [decl] as a named one.
fn ssrc_set_decl_id(id : String, d : @kernel.RelDecl) -> @kernel.NamedDecl {
  match d {
    LocalAssum(name, ty) => NLocalAssum(id, name.relevance, ty)
    LocalDef(name, ty, t) => NLocalDef(id, name.relevance, ty, t)
  }
}

///|
/// [decompose_assum env sigma orig_goal]: the first premise of the goal
/// (reducing its head with [whd_allnolet] if needed), the rest of the goal
/// and whether no reduction was needed.
fn ssrc_decompose_assum(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  orig_goal : @kernel.Constr,
) -> (@kernel.RelDecl, @kernel.Constr, Bool) raise {
  match @engine.kind(sigma, orig_goal) {
    Prod(name, ty, t) => (LocalAssum(name, ty), t, true)
    LetIn(name, ty, t1, t2) => (LocalDef(name, ty, t1), t2, true)
    _ => {
      let goal = @pretyping.whd_allnolet(env, sigma, orig_goal)
      match @engine.kind(sigma, goal) {
        Prod(name, ty, t) => (LocalAssum(name, ty), t, false)
        LetIn(name, ty, t1, t2) => (LocalDef(name, ty, t1), t2, false)
        App(hd, args) if @engine.kind(sigma, hd) is LetIn(_, v, _, b) => {
          // hack
          let (ctx, t, _) = ssrc_decompose_assum(
            env,
            sigma,
            @engine.mk_app_e(@engine.Vars::subst1(v, b), args),
          )
          (ctx, t, false)
        }
        _ =>
          @lib.user_err(
            @lib.str("No assumption in ") +
            @printing.pr_econstr_env(env, sigma, goal),
          )
      }
    }
  }
}

///|
/// [tclFULL_BETAIOTA]: beta-iota normalizes the goal.
fn ssrc_tcl_full_betaiota() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let (r, _) = @tactics.reduction_of_red_expr(
      gl.env(),
      Lazy({
        r_beta: true,
        r_match: true,
        r_fix: true,
        r_cofix: true,
        r_zeta: false,
        r_delta: false,
        r_const: @list.List([]),
        r_strength: Norm,
      }),
    )
    @tactics.e_reduct_in_concl(cast=false, check=false, (r, DEFAULTcast))
  })
}

///|
/// [intro_id]: the name to give to an introduced premise.
pub(all) enum IntroId {
  /// a name generated from the name of the premise
  Anon
  Id(String)
  /// a name generated from the seed
  Seed(String)
}

///|
/// [tclINTRO ~id ~conclusion:k]: introduces the first premise (product or
/// let-in) of the goal under the name [id], reducing the head of the goal
/// (using beta, iota, delta but not zeta) if necessary. If [id] is not an
/// [Id], a name is generated, that will not be user accessible. If the
/// goal does not start with a product or a let-in even after reduction, it
/// fails. In case of success, the original name and final id are passed to
/// the continuation [k] (as its two arguments) which gets evaluated.
pub fn tcl_intro(
  id~ : IntroId,
  conclusion~ : (@kernel.Name, String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    // OCaml evaluates the tuple from the right.
    let relevance = gl.relevance()
    let (env, sigma, g) = (gl.env(), gl.sigma(), gl.concl())
    let (decl, t, no_red) = ssrc_decompose_assum(env, sigma, g)
    let original_name = decl.name()
    let already_used = env.named_context_val()
    let id = match (id, original_name) {
      (Id(id), _) => id
      (Seed(id), _) => mk_anon_id(id, already_used)
      (Anon, Name(id)) =>
        if is_discharged_id(id) {
          id
        } else {
          mk_anon_id(id, already_used)
        }
      (Anon, Anonymous) => {
        let ids = env.named_context_val()
        mk_anon_id(ssr_anon_hyp, ids)
      }
    }
    if @engine.mem_named_context_val(id, already_used) {
      errorstrm(@lib.str(id) + @lib.str(" already used"))
    }
    // OCaml evaluates the operands of [<*>] from the right.
    let k = conclusion(original_name, id)
    let red = if no_red {
      @engine.tcl_unit(())
    } else {
      ssrc_tcl_full_betaiota()
    }
    @engine.tcl_then(
      @engine.tcl_then(
        ssrc_unsafe_intro(env, ssrc_set_decl_id(id, decl), relevance~, t),
        red,
      ),
      k,
    )
  })
}

///|
/// [return ~orig_name:_ ~new_name:_] (= [tclUNIT ()])
fn ssrc_return(_ : @kernel.Name, _ : String) -> @engine.Tactic[Unit] {
  @engine.tcl_unit(())
}

///|
/// [tclINTRO_ID id]
pub fn tcl_intro_id(id : String) -> @engine.Tactic[Unit] {
  tcl_intro(id=Id(id), conclusion=(o, n) => ssrc_return(o, n))
}

///|
/// [tclINTRO_ANON ?seed ()]
pub fn tcl_intro_anon(seed? : String) -> @engine.Tactic[Unit] {
  match seed {
    None => tcl_intro(id=Anon, conclusion=(o, n) => ssrc_return(o, n))
    Some(seed) =>
      tcl_intro(id=Seed(seed), conclusion=(o, n) => ssrc_return(o, n))
  }
}

///|
/// [tclRENAME_HD_PROD name]: renames the head product of the goal.
pub fn tcl_rename_hd_prod(name : @kernel.Name) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    let sigma = gl.sigma()
    match @engine.kind(sigma, concl) {
      Prod(x, src, tgt) =>
        convert_concl_no_check(@engine.mk_prod({ ..x, name, }, src, tgt))
      _ => @lib.anomaly(@lib.str("rename_hd_prod: no head product"))
    }
  })
}

///|
/// [tcl0G ~default tac]: calls the tactic only if there are more than 0
/// goals.
pub fn[A] tcl0g(default~ : A, tac : @engine.Tactic[A]) -> @engine.Tactic[A] {
  @engine.tcl_bind(@engine.numgoals(), ng => {
    if ng == 0 {
      @engine.tcl_unit(default)
    } else {
      tac
    }
  })
}

///|
/// [tclFIRSTa]: like [tclFIRST] but with ['a tactic].
pub fn[A] tcl_firsta(l : @list.List[@engine.Tactic[A]]) -> @engine.Tactic[A] {
  match l {
    Empty => @tactics.tcl_zeromsg(@lib.str("No applicable tactic."))
    More(tac, tail=rest) => @engine.tcl_orelse(tac, _ => tcl_firsta(rest))
  }
}

///|
/// [tclFIRSTi tac n]: the first of [tac 0], ..., [tac n] that succeeds.
pub fn[A] tcl_firsti(
  tac : (Int32) -> @engine.Tactic[A] raise,
  n : Int32,
) -> @engine.Tactic[A] {
  if n < 0 {
    @tactics.tcl_zeromsg(@lib.str("tclFIRSTi"))
  } else {
    @engine.tcl_orelse(tcl_firsti(tac, n - 1), _ => tac(n))
  }
}

///|
/// [tacCONSTR_NAME ?name c]: [name] if given, else the name of [c].
pub fn tac_constr_name(
  c : @kernel.Constr,
  name? : @kernel.Name,
) -> @engine.Tactic[@kernel.Name] {
  match name {
    Some(n) => @engine.tcl_unit(n)
    None =>
      @engine.Goal::enter_one(loc="plugins/ssr/ssrcommon.ml tacCONSTR_NAME", g => {
        let sigma = g.sigma()
        @engine.tcl_unit(constr_name(sigma, c))
      })
  }
}

///|
/// [tacMKPROD c ?name ctx] (where [ctx] is a term possibly containing an
/// unbound [Rel 1]) builds [forall name : ty_c, ctx].
pub fn tac_mkprod(
  c : @kernel.Constr,
  cl : @kernel.Constr,
  name? : @kernel.Name,
) -> @engine.Tactic[@kernel.Constr] {
  @engine.tcl_bind(tac_typeof(c), t => {
    @engine.tcl_bind(tac_constr_name(name?, c), name => {
      @engine.Goal::enter_one(loc="plugins/ssr/ssrcommon.ml tacMKPROD", g => {
        let (sigma, env) = (g.sigma(), g.env())
        let r = @pretyping.relevance_of_term(env, sigma, c)
        if !(name is Anonymous) || @engine.Vars::noccurn(sigma, 1, cl) {
          @engine.tcl_unit(
            @engine.mk_prod(@kernel.BinderAnnot::make(name, r), t, cl),
          )
        } else {
          let name = @engine.hdchar(env, sigma, t)
          @engine.tcl_unit(
            @engine.mk_prod(@kernel.BinderAnnot::make(Name(name), r), t, cl),
          )
        }
      })
    })
  })
}

///|
/// [tacINTERP_CPATTERN cp]
pub fn tac_interp_cpattern(
  cp : @ssrmatching.Cpattern,
) -> @engine.Tactic[@ssrmatching.Pattern] {
  ssrc_pf_apply((env, sigma) => {
    @engine.tcl_unit(@ssrmatching.interp_cpattern(env, sigma, cp, None))
  })
}

///|
/// [tacUNIFY a b]
pub fn tac_unify(
  a : @kernel.Constr,
  b : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  ssrc_pf_apply((env, sigma) => {
    let sigma = @ssrmatching.unify_HO(env, sigma, a, b)
    @engine.PvUnsafe::tcl_evars(sigma)
  })
}

///|
/// [tclOPTION o d]
fn[A] ssrc_tcl_option(o : A?, d : @engine.Tactic[A]) -> @engine.Tactic[A] {
  match o {
    None => @engine.tcl_bind(d, x => @engine.tcl_unit(x))
    Some(x) => @engine.tcl_unit(x)
  }
}

///|
/// [tacIS_INJECTION_CASE ?ty t]: if [(t : eq _ _ _)] then we can inject it.
pub fn tac_is_injection_case(
  t : @kernel.Constr,
  ty? : @kernel.Constr,
) -> @engine.Tactic[Bool] {
  @engine.tcl_bind(ssrc_tcl_option(ty, tac_typeof(t)), ty => {
    @engine.tcl_bind(ssrc_tac_eval_to_quantified_ind(ty), mi => {
      let (mind, _) = mi
      @engine.tcl_unit(@library.check_ref("core.eq.type", IndRef(mind)))
    })
  })
}

///|
/// [tclWITHTOP tac]: 1 shot, hands-on the top of the stack, eg for [=> ->].
pub fn tcl_withtop(
  tac : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let top = mk_anon_id("top_assumption", env.named_context_val())
    @engine.tcl_then(
      @engine.tcl_then(tcl_intro_id(top), tac(@engine.mk_var(top))),
      @tactics.clear(@list.List([top])),
    )
  })
}

///|
/// [tacMK_SSR_CONST name]
pub fn tac_mk_ssr_const(name : String) -> @engine.Tactic[@kernel.Constr] {
  @engine.tcl_bind(@engine.tcl_env(), env => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let (sigma, c) = mk_ssr_const(env, sigma, name) catch {
        e if @lib.CErrors::noncritical(e) =>
          return @engine.tcl_lift(@engine.NonLogical::raise_(e))
        e => raise e
      }
      @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(c))
    })
  })
}

///|
/// [tacDEST_CONST c]
fn ssrc_tac_dest_const(c : @kernel.Constr) -> @engine.Tactic[@kernel.KerName] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    let (c, _) = @engine.dest_const(sigma, c) catch {
      e if @lib.CErrors::noncritical(e) =>
        return @engine.tcl_lift(@engine.NonLogical::raise_(e))
      e => raise e
    }
    @engine.tcl_unit(c)
  })
}

///|
/// [unprotecttac]: unfolds [protect_term] everywhere. TASSI: This version
/// of unprotects inlines the unfold tactic definition, since we don't want
/// to wipe out let-ins, and it seems there is no flag to change that
/// behaviour in the standard unfold code.
pub let unprotecttac : @engine.Tactic[Unit] = @engine.tcl_bind(
  @engine.tcl_bind(tac_mk_ssr_const("protect_term"), c => ssrc_tac_dest_const(c)),
  prot => {
    let flags = @kernel.red_allnolet.add_transparent(
      @kernel.transparent_state_empty,
    )
    let flags = flags.add(CONST(prot))
    @tactics.on_clause(
      idopt => {
        let hyploc = match idopt {
          Some(id) => Some((id, @pretyping.InHyp))
          None => None
        }
        @tactics.reduct_option(
          check=false,
          (
            (env, sigma, c) => @pretyping.clos_norm_flags(flags, env, sigma, c),
            DEFAULTcast,
          ),
          hyploc,
        )
      },
      @pretyping.all_hyps_and_concl(),
    )
  },
)

// Per-goal state

///|
/// [module type StateType = sig type state val init : state val name :
/// string end]
pub(all) struct StateType[S] {
  init : S
  name : String
}

///|
/// [MakeState(S)]: a piece of state of type [S] attached to the goals (a
/// field of their [Proofview_monad.StateStore]), [S.init] when unset.
pub struct MakeState[S] {
  priv init : S
  priv state_field : @engine.StoreField[S]
}

///|
/// [module M = MakeState(S)]: declares the [StateStore] field [S.name]
/// (names must be unique).
pub fn[S] make_state(s : StateType[S]) -> MakeState[S] {
  { init: s.init, state_field: @engine.store_field(s.name), }
}

///|
/// [Option.default S.init (StateStore.get s state_field)]
fn[S] MakeState::get_or_init(self : MakeState[S], s : @engine.Store) -> S {
  match s.get(self.state_field) {
    Some(x) => x
    None => self.init
  }
}

///|
/// [lift_upd_state upd s] (FIXME: should not inject fresh_state, but
/// initialize it at the beginning)
fn[S] MakeState::lift_upd_state(
  self : MakeState[S],
  upd : (S) -> @engine.Tactic[S] raise,
  s : @engine.Store,
) -> @engine.Tactic[@engine.Store] raise {
  let old_state = self.get_or_init(s)
  @engine.tcl_bind(upd(old_state), new_state => {
    @engine.tcl_unit(s.set(self.state_field, new_state))
  })
}

///|
/// [M.tacUPDATE upd]: updates the state of the focused goal and gives the
/// result to all the goals.
pub fn[S] MakeState::tac_update(
  self : MakeState[S],
  upd : (S) -> @engine.Tactic[S] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let s0 = gl.state()
    @engine.tcl_bind(
      @engine.Goal::enter_one(loc="plugins/ssr/ssrcommon.ml tacUPDATE", _ => {
        self.lift_upd_state(upd, s0)
      }),
      s => {
        @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
          let gls = gls.map(gs => {
            let g = @engine.drop_state(gs)
            @engine.goal_with_state(g, s)
          })
          @engine.PvUnsafe::tcl_setgoals(gls)
        })
      },
    )
  })
}

///|
/// [M.tclGET k]: calls [k] on the state of each goal.
pub fn[S] MakeState::tcl_get(
  self : MakeState[S],
  k : (S) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => k(self.get_or_init(gl.state())))
}

///|
/// [M.tclGET1 k]: calls [k] on the state of the focused goal.
pub fn[S, A] MakeState::tcl_get1(
  self : MakeState[S],
  k : (S) -> @engine.Tactic[A] raise,
) -> @engine.Tactic[A] {
  @engine.Goal::enter_one(gl => k(self.get_or_init(gl.state())))
}

///|
/// [M.tclSET new_s]: sets the state of all the goals.
pub fn[S] MakeState::tcl_set(
  self : MakeState[S],
  new_s : S,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
    let gls = gls.map(gs => {
      let g = @engine.drop_state(gs)
      let s = @engine.get_state(gs)
      @engine.goal_with_state(g, s.set(self.state_field, new_s))
    })
    @engine.PvUnsafe::tcl_setgoals(gls)
  })
}

///|
/// [M.get g]: the state of the goal [g].
pub fn[S] MakeState::get(self : MakeState[S], g : @engine.Goal) -> S {
  self.get_or_init(g.state())
}

///|
/// [is_construct_ref env sigma c r]
pub fn is_construct_ref(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  r : @kernel.GlobRef,
) -> Bool {
  match @engine.kind(sigma, c) {
    Construct(ctor, _) => @kernel.GlobRef::ConstructRef(ctor) == r
    _ => false
  }
}

///|
/// [is_ind_ref env sigma c r]
pub fn is_ind_ref(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  r : @kernel.GlobRef,
) -> Bool {
  match @engine.kind(sigma, c) {
    Ind(ind, _) => @kernel.GlobRef::IndRef(ind) == r
    _ => false
  }
}

///|
/// [is_const_ref env sigma c r]
pub fn is_const_ref(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  r : @kernel.GlobRef,
) -> Bool {
  match @engine.kind(sigma, c) {
    Const(cst, _) => @kernel.GlobRef::ConstRef(cst) == r
    _ => false
  }
}
