// Port of plugins/ssr/ssrbwd.ml (+ ssrbwd.mli): the backward chaining
// tactics of ssreflect: [apply] (with views and the view hints of
// [Ssrview.AdaptorDb]) and [apply] of the top assumption.
//
// Deviations:
// - [apply_top_tac] is a top-level value ([pub let apply_top_tac]), as
//   upstream; [apply_rconstr ?ist t] is [ssrb_apply_rconstr(t, ist?)].
// - The private helpers are prefixed with [ssrb_] ([interp_agen],
//   [interp_nbargs], [interp_view_nbimps], [interp_agens],
//   [apply_rconstr], [mkRAppView], [refine_interp_apply_view]).
// - [List.hd ggenl] in [inner_ssrapplytac] is guarded by [ggenl <> []]:
//   the impossible failure aborts.
// - OCaml's right-to-left evaluation is kept where an error can observe
//   it: [List.fold_right] in [interp_agens] interprets the last argument
//   first.

///|
/// [interp_agen ist env sigma ((goclr, _), (k, gc as c)) (clr, rcs)]
fn ssrb_interp_agen(
  ist : @ltac.InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  agen : (SsrDocc, SsrTerm),
  acc : (@list.List[SsrHyp], @list.List[@pretyping.GlobConstr]),
) -> (@list.List[SsrHyp], @list.List[@pretyping.GlobConstr]) raise {
  let ((goclr, _), c) = agen
  let (k, _gc) = c
  let (clr, rcs) = acc
  let rc = intern_term(ist, env, c)
  let rcs_ = rcs.prepend(rc)
  match goclr {
    None => (clr, rcs_)
    Some(ghyps) => {
      let clr_ = interp_hyps(ist, env, sigma, ghyps).concat(clr)
      if k != NoFlag {
        (clr_, rcs_)
      } else {
        let loc = rc.loc
        match rc.get() {
          GVar(id) if not_section_id(id) =>
            (clr_.prepend(SsrHyp((loc, id))), rcs_)
          GRef(VarRef(id), _) if not_section_id(id) =>
            (clr_.prepend(SsrHyp((loc, id))), rcs_)
          _ => (clr_, rcs_)
        }
      }
    }
  }
}

///|
/// [interp_nbargs ist env sigma rc]
fn ssrb_interp_nbargs(
  ist : @ltac.InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rc : @pretyping.GlobConstr,
) -> Int32 raise {
  try {
    let rc6 = mk_r_app(rc, mk_r_holes(6))
    let t = interp_open_constr(env, sigma, ist, (rc6, None))
    6 + nbargs_open_constr(env, t)
  } catch {
    e if @lib.CErrors::noncritical(e) => 5
    e => raise e
  }
}

///|
/// [interp_view_nbimps ist env sigma rc]
fn ssrb_interp_view_nbimps(
  ist : @ltac.InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rc : @pretyping.GlobConstr,
) -> Int32 raise {
  try {
    let t = interp_open_constr(env, sigma, ist, (rc, None))
    let (pl, c) = splay_open_constr(env, t)
    if is_app_ind(env, sigma, c) {
      pl.length()
    } else {
      -pl.length()
    }
  } catch {
    e if @lib.CErrors::noncritical(e) => 0
    e => raise e
  }
}

///|
/// [interp_agens ist env sigma ~concl gagens]
fn ssrb_interp_agens(
  ist : @ltac.InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl~ : @kernel.Constr,
  gagens : @list.List[(SsrDocc, SsrTerm)],
) -> (@list.List[SsrHyp], (@engine.EvarMap, @kernel.Constr)) raise {
  let acc = gagens
    .rev()
    .fold(init=(@list.List([]), @list.List([])), (acc, agen) => {
      ssrb_interp_agen(ist, env, sigma, agen, acc)
    })
  match acc {
    (clr, More(rlemma, tail=args)) => {
      let n = ssrb_interp_nbargs(ist, env, sigma, rlemma) - args.length()
      fn loop_(i : Int32) -> (@engine.EvarMap, @kernel.Constr) raise {
        if i > n {
          errorstrm(
            @lib.str("Cannot apply lemma ") +
            @printing.pr_glob_constr_env(env, sigma, rlemma),
          )
        } else {
          interp_refine(
            env,
            sigma,
            ist,
            concl~,
            mk_r_app(rlemma, mk_r_holes(i).concat(args)),
          ) catch {
            e if @lib.CErrors::noncritical(e) => loop_(i + 1)
            e => raise e
          }
        }
      }

      (clr, loop_(0))
    }
    _ => abort("Ssrbwd.interp_agens: no lemma")
  }
}

///|
/// [apply_rconstr ?ist t]
fn ssrb_apply_rconstr(
  t : @pretyping.GlobConstr,
  ist? : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let cl = gl.concl()
    let n = match (ist, t.get()) {
      (None, GVar(id) | GRef(VarRef(id), _)) =>
        pf_nbargs(env, sigma, @engine.mk_var(id))
      (Some(ist), _) => ssrb_interp_nbargs(ist, env, sigma, t)
      _ => anomaly("apply_rconstr without ist and not RVar")
    }
    let mk_rlemma = (i : Int32) => mk_r_app(t, mk_r_holes(i))
    fn loop_(i : Int32) -> (@engine.EvarMap, @kernel.Constr) raise {
      if i > n {
        errorstrm(
          @lib.str("Cannot apply lemma ") +
          @printing.pr_glob_constr_env(env, sigma, t),
        )
      } else {
        @pretyping.understand_tcc(
          env,
          sigma,
          expected_type=OfType(cl),
          mk_rlemma(i),
        ) catch {
          e if @lib.CErrors::noncritical(e) => loop_(i + 1)
          e => raise e
        }
      }
    }

    refine_with(loop_(0))
  })
}

///|
/// [mkRAppView ist env sigma rv gv]
fn ssrb_mk_r_app_view(
  ist : @ltac.InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rv : @pretyping.GlobConstr,
  _gv : SsrTerm,
) -> @pretyping.GlobConstr raise {
  let nb_view_imps = ssrb_interp_view_nbimps(ist, env, sigma, rv)
  mk_r_app(rv, mk_r_holes(nb_view_imps.abs()))
}

///|
/// [refine_interp_apply_view dbl ist gv]
fn ssrb_refine_interp_apply_view(
  dbl : AdaptorKind,
  ist : @ltac.InterpSign,
  gv : SsrTerm,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    let pair = (i : AdaptorKind, l : @list.List[@pretyping.GlobConstr]) => {
      l.map(x => (i, x))
    }
    let rv = intern_term(ist, env, gv)
    let v = ssrb_mk_r_app_view(ist, env, sigma, rv, gv)
    let interp_with = (h : (AdaptorKind, @pretyping.GlobConstr)) => {
      let (dbl, hint) = h
      let i = if dbl == Equivalence { 2 } else { 1 }
      interp_refine(
        env,
        sigma,
        ist,
        concl~,
        mk_r_app(hint, mk_r_holes(i).prepend(v)),
      )
    }
    fn loop_(
      l : @list.List[(AdaptorKind, @pretyping.GlobConstr)],
    ) -> @engine.Tactic[Unit] raise {
      match l {
        Empty =>
          @engine.tcl_orelse(ssrb_apply_rconstr(ist~, rv), _ => {
            view_error("apply", gv)
          })
        More(h, tail=hs) => {
          let t = interp_with(h) catch {
            e if @lib.CErrors::noncritical(e) => return loop_(hs)
            e => raise e
          }
          @engine.tcl_orelse(refine_with(t), _ => loop_(hs))
        }
      }
    }

    let backward = if dbl == Equivalence {
      pair(Backward, AdaptorDb::get(Backward))
    } else {
      @list.List([])
    }
    loop_(pair(dbl, AdaptorDb::get(dbl)).concat(backward))
  })
}

///|
/// [apply_top_tac]: applies the top assumption of the goal (and clears
/// it).
pub let apply_top_tac : @engine.Tactic[Unit] = @engine.Goal::enter(_ => {
  @tactics.tcl_thenlist(
    @list.List([
      introid(top_id),
      ssrb_apply_rconstr(mk_r_var(top_id)),
      cleartac(@list.List([SsrHyp((None, top_id))])),
    ]),
  )
})

///|
/// [inner_ssrapplytac gviews (ggenl, gclr) ist]: the ssreflect [apply]
/// tactic: [apply/v1/v2], [apply: t args], or [apply] of the top
/// assumption.
pub fn inner_ssrapplytac(
  gviews : @list.List[SsrTerm],
  ggens : SsrAgens[SsrTerm],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  let (ggenl, gclr) = ggens
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let clr = interp_hyps(ist, env, sigma, gclr)
    let vtac = (gv : SsrTerm, i : AdaptorKind) => {
      ssrb_refine_interp_apply_view(i, ist, gv)
    }
    let (ggenl, tcl_gentac) = if !gviews.is_empty() && !ggenl.is_empty() {
      let ggenl = ggenl
        .head()
        .unwrap()
        .map(g => {
          let (x, (k, p)) = g
          (
            x,
            @ssrmatching.Cpattern::{
              kind: k,
              pattern: p,
              interpretation: Some(ist),
            },
          )
        })
      (
        @list.List([]),
        (tac : @engine.Tactic[Unit]) => {
          @tactics.tcl_then(genstac((ggenl, @list.List([]))), tac)
        },
      )
    } else {
      (ggenl, (tac : @engine.Tactic[Unit]) => tac)
    }
    tcl_gentac(
      @engine.Goal::enter(gl => {
        match (gviews, ggenl) {
          (More(v, tail=tl), Empty) => {
            let dbl = if tl.length() == 1 { Equivalence } else { Backward }
            @tactics.tcl_then(
              tl.fold(init=vtac(v, Backward), (acc, v) => {
                @tactics.tcl_thenlast(acc, vtac(v, dbl))
              }),
              cleartac(clr),
            )
          }
          (Empty, More(agens, tail=Empty)) => {
            let sigma = gl.sigma()
            let env = gl.env()
            let concl = gl.concl()
            let (clr_, lemma) = ssrb_interp_agens(
              ist,
              env,
              sigma,
              concl~,
              agens,
            )
            // [lemma] was interpreted in [sigma], so its universe state
            // extends it
            let sigma = sigma.set_ustate(lemma.0.ustate())
            @tactics.tcl_thenlist(
              @list.List([
                @engine.PvUnsafe::tcl_evars(sigma),
                refine_with(beta=true, lemma),
                cleartac(clr),
                cleartac(clr_),
              ]),
            )
          }
          _ => @tactics.tcl_thenlist(@list.List([apply_top_tac, cleartac(clr)]))
        }
      }),
    )
  })
}
