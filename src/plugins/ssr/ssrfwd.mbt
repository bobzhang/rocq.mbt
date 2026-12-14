// Port of plugins/ssr/ssrfwd.ml (+ ssrfwd.mli): the forward chaining
// tactics of ssreflect: [pose] ([ssrposetac]), [set] ([ssrsettac]),
// [have] ([havetac], with the abstract variables of [have [: x] ...]),
// the cut ([basecuttac], [basesufftac]), [wlog] / [gen have]
// ([wlogtac]), [suff] ([sufftac]) and [under] / [over] ([undertac],
// [overtac]).
//
// The port is split in two files: ssrfwd.mbt ([pose], [set], the option
// [SsrHave NoTCResolution], the cut, [have]) and _part2 ([wlog], [suff],
// [under], [over]).
//
// Deviations:
// - Names are the snake_case of the OCaml ones; the type [cut_kind] is
//   [CutKind] (constructors [Have], [HaveTransp], [Suff]). Private helpers
//   are prefixed with [ssrf_] ([combineCG] is [ssrf_combine_cg],
//   [make_ct] [ssrf_make_ct], [drop_state] [ssrf_drop_state], ...).
// - The polymorphic variant [[ `Gen of Id.t option option | `NoGen ]] of
//   [wlogtac]'s last argument is the enum [SsrGhave] (constructors [Gen],
//   [NoGen]). The polymorphic components of the arguments of [havetac],
//   [wlogtac] and [sufftac] (['a], ['b], ['c]) are type parameters.
// - Optional arguments are MoonBit optional arguments placed last:
//   [undertac(ist, ipats, rule, hint, pad_intro?)], and the private
//   [check_numgoals(nh, minus?)]. The labelled arguments [~before] and
//   [~after] of the [map_redex] passed to [Ssrequality.ssrrewritetac] are
//   positional.
// - [sufftac] and [undertac] raise: OCaml evaluates [tclCompileIPats]
//   (whose debug printers may raise), the anomaly of [sufftac] and
//   [ssrevaltac] when building the tactic. [overtac] is a top-level value,
//   as upstream.
// - [hint = nohint] / [hint = nullhint] (OCaml's polymorphic equality on a
//   [bool * tacvalue option list] compared with [(false, [])] / [(true,
//   [])]) test the boolean and the emptiness of the list.
// - Errors: [CErrors.anomaly] / [Ssrcommon.anomaly] raise the critical
//   [Anomaly]; [assert false] and [Option.get] on [None] abort; [DestKO]
//   is [@kernel.DestKO]; [NoMatch] handlers look through
//   [@lib.LocatedError]; [failwith "ncons"] raises [Failure("ncons")];
//   out-of-bounds array accesses raise
//   [@clib.InvalidArgument("index out of bounds")] (resp.
//   [Invalid_argument "Array.sub"]).
// - The module-level effects: the summary reference
//   [ssrhaveNOtcresolution] is a registering top-level [let], and the
//   [let () = ...] declaring the option [SsrHave NoTCResolution] is
//   [init_ssrfwd] (see init_order.mbt).
// - Where OCaml evaluates the right operand of [<*>] (which may print a
//   debug message or raise) before the left one, the port binds it first.

// 8. Forward chaining tactics (pose, set, have, suffice, wlog)

///|
/// [ssrposetac (id, (_, t))]: [pose id := t].
pub fn ssrposetac(arg : (String, (SsrFwdFmt, AstClosureTerm))) -> @engine.Tactic[
  Unit,
] {
  let (id, (_, t)) = arg
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (ist, t) = match t.interp_env {
      Some(ist) => (ist, ssrterm_of_ast_closure_term(t))
      None => abort("Ssrfwd.ssrposetac: no interpretation environment")
    }
    let (sigma, t, _) = abs_ssrterm(ist, env, sigma, t)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @tactics.pose_tac(Name(id), t),
    )
  })
}

///|
/// [redex_of_pattern_tc env p]
fn ssrf_redex_of_pattern_tc(
  env : @kernel.Env,
  p : @ssrmatching.Pattern,
) -> (@kernel.Constr, @engine.UState) raise {
  let (sigma, e) = match @ssrmatching.redex_of_pattern(p) {
    None => @lib.anomaly(@lib.str("pattern without redex."))
    Some((sigma, e)) => (sigma, e)
  }
  let sigma = @pretyping.resolve_typeclasses(fail=false, env, sigma)
  (@engine.nf_evar(sigma, e), sigma.ustate())
}

///|
/// [ssrsettac id ((_, (pat, pty)), (_, occ))]: [set id := pat].
pub fn ssrsettac(
  id : String,
  arg : ((SsrFwdFmt, (@ssrmatching.Cpattern, AstClosureTerm?)), SsrDocc),
) -> @engine.Tactic[Unit] {
  let ((_, (pat, pty)), (_, occ)) = arg
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let cl = gl.concl()
    let pty = pty.map(t => {
      let ist = match t.interp_env {
        Some(ist) => ist
        None => abort("Ssrfwd.ssrsettac: no interpretation environment")
      }
      ((mk_r_hole, Some(t.body)), ist)
    })
    let pat = @ssrmatching.interp_cpattern(env, sigma, pat, pty)
    let ((c, ucst), cl) = @ssrmatching.fill_occ_pattern(
      raise_NoMatch=true,
      env,
      sigma,
      cl,
      pat,
      occ,
      1,
    ) catch {
      e if @lib.Loc::strip(e) is @ssrmatching.NoMatch =>
        (ssrf_redex_of_pattern_tc(env, pat), cl)
      e => raise e
    }
    // [ucst] extends the universe state of [pat], itself an extension of
    // [sigma]'s
    let sigma = sigma.set_ustate(ucst)
    if @engine.occur_existential(sigma, c) {
      errorstrm(
        @lib.str("The pattern") +
        @lib.spc() +
        @ssrmatching.pr_econstr_pat(env, sigma, c) +
        @lib.spc() +
        @lib.str("did not match and has holes.") +
        @lib.spc() +
        @lib.str("Did you mean pose?"),
      )
    } else {
      let (c, (sigma, cty)) = match @engine.kind(sigma, c) {
        Cast(t, DEFAULTcast, ty) => (t, (sigma, ty))
        _ => (c, @pretyping.type_of(env, sigma, c))
      }
      let cl_ = @engine.mk_letin(
        @kernel.BinderAnnot::make(Name(id), Relevant),
        c,
        cty,
        cl,
      )
      @engine.tcl_then(
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          convert_concl(check=true, cl_),
        ),
        introid(id),
      )
    }
  })
}

///|
/// [ssrhaveNOtcresolution]: the value of the option [SsrHave
/// NoTCResolution] (a summary reference, registered at initialisation).
let ssrf_ssrhave_no_tc_resolution : Ref[Bool] = @library.Summary::ref_(
  name="SSR:havenotcresolution",
  false,
)

///|
/// The [let () = ...] of ssrfwd.ml: declares the option [SsrHave
/// NoTCResolution].
pub fn init_ssrfwd() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optkey: ["SsrHave", "NoTCResolution"],
    optread: () => ssrf_ssrhave_no_tc_resolution.val,
    optdepr: None,
    optwrite: b => ssrf_ssrhave_no_tc_resolution.val = b,
  }) catch {
    e =>
      abort(
        "Ssrfwd: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [combineCG t1 t2 f g]
fn ssrf_combine_cg(
  t1 : SsrTerm,
  t2 : SsrTerm,
  f : (@interp.ConstrExpr, @interp.ConstrExpr) -> @interp.ConstrExpr,
  g : (@pretyping.GlobConstr, @pretyping.GlobConstr) -> @pretyping.GlobConstr,
) -> SsrTerm raise {
  match (t1, t2) {
    ((x, (t1, None)), (_, (t2, None))) => (x, (g(t1, t2), None))
    ((x, (_, Some(t1))), (_, (_, Some(t2)))) => (x, (mk_r_hole, Some(f(t1, t2))))
    (_, (_, (_, None))) => anomaly("have: mixed C-G constr")
    _ => anomaly("have: mixed G-C constr")
  }
}

///|
/// [cut_kind]: the kind of cut performed by [basecuttac].
pub(all) enum CutKind {
  Have
  HaveTransp
  Suff
}

///|
/// [basecuttac k c]: cuts [c]: opens a goal for [c] and one for the
/// current goal with [c] as an assumption (in this order for [Suff], the
/// other way round for [Have] / [HaveTransp]); [HaveTransp] keeps the
/// proof of [c] transparent (a let-in).
pub fn basecuttac(k : CutKind, c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let sort_res : Result[(@engine.EvarMap, @kernel.Sort), Error] = try
      Ok(@pretyping.sort_of(env, sigma, c))
    catch {
      e => Err(e)
    }
    match sort_res {
      Err(e) if @lib.CErrors::noncritical(e) =>
        @tactics.tcl_zeromsg(@lib.str("Not a proposition or a type."))
      Err(e) => raise e
      Ok((sigma, sc)) => {
        let r = @engine.ESorts::relevance_of_sort(sc)
        let (needs_typing, sigma, f, glf) = match k {
          HaveTransp => {
            let name = @kernel.BinderAnnot::make(Anonymous, r)
            let (sigma, p) = @engine.new_evar(env, sigma, c)
            let (sigma, f) = @engine.new_evar(
              env,
              sigma,
              @engine.mk_letin(name, p, c, @engine.Vars::lift(1, concl)),
            )
            let gp = @engine.with_empty_state(@engine.dest_evar(sigma, p).0)
            let gf = @engine.with_empty_state(@engine.dest_evar(sigma, f).0)
            (false, sigma, f, @list.List([gp, gf]))
          }
          _ => {
            let (sigma, sg) = @pretyping.sort_of(env, sigma, concl)
            let qc = @engine.ESorts::quality(sigma, sc)
            let qg = @engine.ESorts::quality(sigma, sg)
            match (qc, qg) {
              (QConstant(QProp), QConstant(QProp)) => {
                let f = @library.lib_ref("plugins.ssreflect.ssr_have")
                let (sigma, f) = @engine.fresh_global_e(env, sigma, f)
                let (sigma, step) = @engine.new_evar(env, sigma, c)
                let stepg = @engine.with_empty_state(
                  @engine.dest_evar(sigma, step).0,
                )
                let (sigma, rest) = @engine.new_evar(
                  env,
                  sigma,
                  @engine.mk_arrow(c, r, concl),
                )
                let restg = @engine.with_empty_state(
                  @engine.dest_evar(sigma, rest).0,
                )
                let glf = @list.List([stepg, restg])
                let f = @engine.mk_app_e(f, [c, concl, step, rest])
                (false, sigma, f, glf)
              }
              _ => {
                let f = @library.lib_ref("plugins.ssreflect.ssr_have_upoly")
                let (sigma, uc) = match qc {
                  QConstant(QSProp | QProp) => (sigma, @kernel.Level::set())
                  _ => sigma.new_univ_level_variable(@engine.univ_flexible)
                }
                let (sigma, ug) = match qg {
                  QConstant(QSProp | QProp) => (sigma, @kernel.Level::set())
                  _ => sigma.new_univ_level_variable(@engine.univ_flexible)
                }
                let names = @engine.EInstance::make({
                  quals: [qc, qg],
                  univs: [uc, ug],
                })
                let (sigma, f) = @engine.fresh_global_e(names~, env, sigma, f)
                let (sigma, step) = @engine.new_evar(env, sigma, c)
                let stepg = @engine.with_empty_state(
                  @engine.dest_evar(sigma, step).0,
                )
                let (sigma, rest) = @engine.new_evar(
                  env,
                  sigma,
                  @engine.mk_arrow(c, r, concl),
                )
                let restg = @engine.with_empty_state(
                  @engine.dest_evar(sigma, rest).0,
                )
                let glf = @list.List([stepg, restg])
                let f = @engine.mk_app_e(f, [c, concl, step, rest])
                (true, sigma, f, glf)
              }
            }
          }
        }
        @engine.tcl_bind(
          @engine.tcl_then(
            @engine.PvUnsafe::tcl_evars(sigma),
            if needs_typing {
              @engine.tcl_bind(tac_typeof(f), _ => @tactics.tcl_idtac())
            } else {
              @tactics.tcl_idtac()
            },
          ),
          _ => {
            @engine.tcl_bind(
              @engine.tcl_then(
                @tactics.eapply(with_classes=false, f),
                @engine.PvUnsafe::tcl_getgoals(),
              ),
              gl => {
                match k {
                  Suff =>
                    @engine.tcl_then(
                      @engine.PvUnsafe::tcl_setgoals(glf.rev().concat(gl)),
                      @engine.tcl_focus(
                        1,
                        glf.length(),
                        @tactics.reduce_after_refine(),
                      ),
                    )
                  Have | HaveTransp => {
                    let ngoals = gl.length() + 1
                    @engine.tcl_then(
                      @engine.PvUnsafe::tcl_setgoals(gl.concat(glf)),
                      @engine.tcl_focus(
                        ngoals,
                        ngoals + glf.length() - 1,
                        @tactics.reduce_after_refine(),
                      ),
                    )
                  }
                }
              },
            )
          },
        )
      }
    }
  })
}

///|
/// [basesufftac t]: [basecuttac Suff t].
pub fn basesufftac(t : @kernel.Constr) -> @engine.Tactic[Unit] {
  basecuttac(Suff, t)
}

///|
/// [introstac ipats]
fn ssrf_introstac(ipats : Ssriops) -> @engine.Tactic[Unit] {
  tcl_ipat(ipats)
}

///|
/// [make_ct t]: the term, its type and a hole of the [have] argument [t]
/// (a cast [(ct : cty)]), with the location of the cast.
fn ssrf_make_ct(t : AstClosureTerm) -> (SsrTerm, SsrTerm, SsrTerm, @lib.Loc?) {
  let mkt = (t : @interp.ConstrExpr) => mk_term(NoFlag, t)
  let mkl = (t : @pretyping.GlobConstr) => (
    @ssrmatching.SsrTermKind::NoFlag,
    (t, (None : @interp.ConstrExpr?)),
  )
  match ssrterm_of_ast_closure_term(t) {
    (_, (_, Some({ loc, v: CCast(ct, Some(DEFAULTcast), cty) }))) =>
      (mkt(ct), mkt(cty), mkt(mk_c_hole(None)), loc)
    (_, (_, Some(ct))) =>
      (mkt(ct), mkt(mk_c_hole(None)), mkt(mk_c_hole(None)), None)
    (_, (t, None)) =>
      match t.get() {
        GCast(ct, Some(DEFAULTcast), cty) =>
          (mkl(ct), mkl(cty), mkl(mk_r_hole), t.loc)
        _ => (mkl(t), mkl(mk_r_hole), mkl(mk_r_hole), None)
      }
  }
}

// FIXME: understand why we have to play with the goal states

///|
/// [drop_state]
fn ssrf_drop_state() -> @engine.Tactic[Unit] {
  let map = (gl : (Int, @engine.Store)) => {
    @engine.with_empty_state(@engine.drop_state(gl))
  }
  @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
    @engine.PvUnsafe::tcl_setgoals(gls.map(map))
  })
}

///|
/// [set_state s]
fn ssrf_set_state(s : @engine.Store) -> @engine.Tactic[Unit] {
  let map = (gl : (Int, @engine.Store)) => {
    @engine.goal_with_state(@engine.drop_state(gl), s)
  }
  @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
    @engine.PvUnsafe::tcl_setgoals(gls.map(map))
  })
}

///|
/// [assert_is_conv (ctx, concl)]
fn ssrf_assert_is_conv(
  ctx : @kernel.RelContext,
  concl : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    @engine.tcl_orelse(
      convert_concl(check=true, @engine.it_mk_prod_or_letin_e(concl, ctx)),
      _ => {
        @tactics.tcl_zeromsg(
          @lib.str("Given proof term is not of type ") +
          @printing.pr_econstr_env(
            gl.env(),
            gl.sigma(),
            @engine.mk_arrow(@engine.mk_var("_"), Relevant, concl),
          ),
        )
      },
    )
  })
}

///|
/// [push_goals gs]
fn ssrf_push_goals(gs : @list.List[Int]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    // FIXME: do we really want to preserve state?
    let gstate = gl.state()
    let map = (ev : Int) => @engine.goal_with_state(ev, gstate)
    @engine.PvUnsafe::tcl_setgoals(
      gs.concat(@list.List([gl.goal()])).map(map),
    )
  })
}

///|
/// [havetac ist (transp, ((((clr, orig_pats), binders), simpl), (((fk, _),
/// t), hint))) suff namefst]: the [have] tactic ([suff] for [suff have],
/// [namefst] when the intro pattern comes before the type).
pub fn[A] havetac(
  ist : Ist,
  arg : (
    Bool,
    (
      (((SsrClear?, @list.List[SsrIpat]), SsrIpats), SsrIpats),
      (((SsrFwdKind, A), AstClosureTerm), SsrHint[@ltac.TacValue]),
    ),
  ),
  suff : Bool,
  namefst : Bool,
) -> @engine.Tactic[Unit] {
  let (transp, ((((clr, orig_pats), binders), simpl), (((fk, _), t), hint))) = arg
  @engine.tcl_bind(tac_mk_ssr_const("abstract_key"), abstract_key => {
    @engine.tcl_bind(tac_mk_ssr_const("abstract"), abstract_ => {
      @engine.Goal::enter(gl => {
        let concl = gl.concl()
        let gstate = gl.state()
        let pats = tcl_compile_ipats(orig_pats)
        let binders = tcl_compile_ipats(binders)
        let simpl = tcl_compile_ipats(simpl)
        let skols = pats.filter(x => x is IOpAbstractVars(_))
        let pats = pats.filter(x => !(x is IOpAbstractVars(_)))
        let itac_mkabs = ssrf_introstac(skols)
        let (itac_c, clr) = match clr {
          None => (ssrf_introstac(pats), @list.List([]))
          Some(clr) =>
            (
              ssrf_introstac(
                tcl_compile_ipats(orig_pats.prepend(IPatClear(clr))),
              ),
              clr,
            )
        }
        let (itac, clr) = (ssrf_introstac(pats), cleartac(clr))
        let binderstac = (n : Int) => {
          let aux = @list.List::repeat(n, IOpInaccessible(None))
          @tactics.tcl_then(
            if !binders.is_empty() {
              ssrf_introstac(aux)
            } else {
              @tactics.tcl_idtac()
            },
            ssrf_introstac(binders),
          )
        }
        let simpltac = ssrf_introstac(simpl)
        let fixtc = !ssrf_ssrhave_no_tc_resolution.val &&
          (match fk {
            FwdHint(_, true) => false
            _ => true
          })
        let hint = hinttac(ist, true, hint)
        let cuttac = (t : @kernel.Constr) => {
          basecuttac(if transp { HaveTransp } else { Have }, t)
        }
        // Introduce now abstract constants, so that everything sees them
        let unlock_abs = (
          env : @kernel.Env,
          ia : (@kernel.Constr, Array[@kernel.Constr]),
          sigma : @engine.EvarMap,
        ) => {
          let (idty, args_id) = ia
          let (sigma, _) = @pretyping.type_of(env, sigma, idty)
          @ssrmatching.unify_HO(env, sigma, args_id[2], abstract_key)
        }
        @engine.tcl_then(
          @engine.tcl_then(
            ssrf_drop_state(),
            @tactics.tcl_thenfirst(
              itac_mkabs,
              @engine.Goal::enter(gl => {
                let env = gl.env()
                let sigma = gl.sigma()
                let interp = (
                  sigma : @engine.EvarMap,
                  rtc : Bool,
                  t : SsrTerm,
                ) => {
                  abs_ssrterm(resolve_typeclasses=rtc, ist, env, sigma, t)
                }
                let (ct, cty, hole, loc) = ssrf_make_ct(t)
                let (sigma, cut, itac1, itac2) = match (fk, namefst, suff) {
                  (FwdHave, true, true) =>
                    errorstrm(@lib.str("Suff have does not accept a proof term"))
                  (FwdHave, false, true) => {
                    let cty = ssrf_combine_cg(
                      cty,
                      hole,
                      (a, b) => mk_c_arrow(loc?, a, b),
                      mk_r_arrow,
                    )
                    let (sigma, t, _) = interp(
                      sigma,
                      false,
                      ssrf_combine_cg(
                        ct,
                        cty,
                        (a, b) => mk_c_cast(loc?, a, b),
                        mk_r_cast,
                      ),
                    )
                    let (sigma, ty) = @pretyping.type_of(env, sigma, t)
                    let (ctx, _) = @engine.decompose_prod_n_decls_e(
                      sigma,
                      1,
                      ty,
                    )
                    (
                      sigma,
                      ty,
                      @engine.tcl_then(
                        ssrf_assert_is_conv(ctx, concl),
                        @tactics.apply(t),
                      ),
                      itac_c,
                    )
                  }
                  (FwdHave, false, false) => {
                    let skols = skols
                      .map(x => {
                        match x {
                          IOpAbstractVars(ids) => ids
                          _ => abort("Ssrfwd.havetac: not IOpAbstractVars")
                        }
                      })
                      .flatten()
                    let skols_args = skols.map(id => {
                      // FIXME: evar leak
                      examine_abstract(env, sigma, @engine.mk_var(id)).1
                    })
                    let sigma = skols_args
                      .rev()
                      .fold(init=sigma, (sigma, ia) => unlock_abs(env, ia, sigma))
                    let (sigma, t, n_evars) = interp(
                      sigma,
                      false,
                      ssrf_combine_cg(
                        ct,
                        cty,
                        (a, b) => mk_c_cast(loc?, a, b),
                        mk_r_cast,
                      ),
                    )
                    if !skols.is_empty() && n_evars != 0 {
                      @lib.user_err(
                        @lib.strbrk(
                          "Automatic generalization of unresolved implicit " +
                          "arguments together with abstract variables is " +
                          "not supported",
                        ),
                      )
                    }
                    let gs = skols_args.map(ia => {
                      let (_, a) = ia
                      find_abstract_proof(env, sigma, false, a[1])
                    })
                    let tacopen_skols = ssrf_push_goals(gs)
                    let (sigma, ty) = @pretyping.type_of(env, sigma, t)
                    (
                      sigma,
                      ty,
                      @tactics.apply(t),
                      @engine.tcl_then(
                        @engine.tcl_then(
                          @engine.tcl_then(itac_c, simpltac),
                          tacopen_skols,
                        ),
                        unfold(@list.List([abstract_, abstract_key])),
                      ),
                    )
                  }
                  (_, true, true) => {
                    let (sigma, _, ty, _) = pf_interp_ty(
                      resolve_typeclasses=fixtc,
                      env,
                      sigma,
                      ist,
                      cty,
                    )
                    (
                      sigma,
                      @engine.mk_arrow(ty, Relevant, concl),
                      @engine.tcl_then(hint, itac),
                      clr,
                    )
                  }
                  (_, false, true) => {
                    let (sigma, _, ty, _) = pf_interp_ty(
                      resolve_typeclasses=fixtc,
                      env,
                      sigma,
                      ist,
                      cty,
                    )
                    (sigma, @engine.mk_arrow(ty, Relevant, concl), hint, itac_c)
                  }
                  (_, false, false) => {
                    let (sigma, n, cty, _) = pf_interp_ty(
                      resolve_typeclasses=fixtc,
                      env,
                      sigma,
                      ist,
                      cty,
                    )
                    (
                      sigma,
                      cty,
                      @engine.tcl_then(binderstac(n), hint),
                      @tactics.tcl_then(itac_c, simpltac),
                    )
                  }
                  (_, true, false) =>
                    abort("Ssrfwd.havetac: namefst without suff")
                }
                @engine.tcl_then(
                  @engine.PvUnsafe::tcl_evars(sigma),
                  @tactics.tcl_thens(cuttac(cut), @list.List([itac1, itac2])),
                )
              }),
            ),
          ),
          ssrf_set_state(gstate),
        )
      })
    })
  })
}
