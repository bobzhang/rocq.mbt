// Port of plugins/ssr/ssrtacticals.ml (+ ssrtacticals.mli): the ssreflect
// tacticals: [first] / [last] ([tclSEQAT]), the "in" pseudo-tactical
// ([tclCLAUSES]), the [by] / [do] hints ([hinttac]) and the "do" tactical
// ([ssrdotac]).
//
// Deviations:
// - Names are the snake_case of the OCaml ones: [tclSEQAT] is
//   [tcl_seqat], [tclCLAUSES] [tcl_clauses]; the private helpers are
//   prefixed with [ssrt_] ([get_index], [tclPERM], [rot_hyps],
//   [check_wgen_uniq], [pf_clauseids], [hidden_clseq], [posetac],
//   [hidetacs], [endclausestac]).
// - [tcl_seqat] and [ssrdotac] raise: OCaml evaluates [ssrevaltac] (resp.
//   [get_index]) when building the tactic, so their errors escape before
//   the tactic is run.
// - The second (unreachable) case [L2R, [], [tac2] when atac3 = None ->
//   tclTHENLAST tac1 tac2] of [tclSEQAT]'s match is kept.
// - [Locus.or_var] is [@pretyping.OrVar]; [Tacarg.tacvalue] is
//   [@ltac.TacValue].

///|
/// [hidden_goal_tag]
let ssrt_hidden_goal_tag : String = "the_hidden_goal"

///|
/// [get_index]
fn ssrt_get_index(i : @pretyping.OrVar[Int32]) -> Int32 raise {
  match i {
    ArgArg(i) => i
    _ => anomaly("Uninterpreted index")
  }
}

// The "first" and "last" tacticals.

///|
/// [tclPERM perm tac]
fn ssrt_tcl_perm(
  perm : (@list.List[(Int32, @engine.Store)]) -> @list.List[
    (Int32, @engine.Store),
  ] raise,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_ => {
    @engine.tcl_then(
      tac,
      @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
        @engine.PvUnsafe::tcl_setgoals(perm(gls))
      }),
    )
  })
}

///|
/// [rot_hyps dir i hyps]
fn[A] ssrt_rot_hyps(
  dir : @ssrmatching.SsrDir,
  i : Int32,
  hyps : @list.List[A],
) -> @list.List[A] raise {
  let n = hyps.length()
  if i == 0 {
    hyps.rev()
  } else if i > n {
    @lib.user_err(@lib.str("Not enough goals"))
  } else {
    let i = match dir {
      L2R => i
      R2L => n - i
    }
    fn rot(i : Int32, l_hyps : @list.List[A], hyps : @list.List[A]) {
      match hyps {
        More(hyp, tail=hyps_) if i > 0 => rot(i - 1, l_hyps.prepend(hyp), hyps_)
        hyps_ => hyps_.concat(l_hyps.rev())
      }
    }

    rot(i, @list.List([]), hyps)
  }
}

///|
/// [tclSEQAT ist atac1 dir (ivar, ((_, atacs2), atac3))]: the [first] /
/// [last] tacticals ([tac1; first n tacs2 | tac3] & co.).
pub fn[A] tcl_seqat(
  ist : @ltac.InterpSign,
  atac1 : @ltac.TacValue,
  dir : @ssrmatching.SsrDir,
  arg : (
    @pretyping.OrVar[Int32],
    ((A, @list.List[@ltac.TacValue?]), @ltac.TacValue?),
  ),
) -> @engine.Tactic[Unit] raise {
  let (ivar, ((_, atacs2), atac3)) = arg
  let i = ssrt_get_index(ivar)
  let evtac = (t : @ltac.TacValue) => ssrevaltac(ist, t)
  let tac1 = evtac(atac1)
  if atacs2.is_empty() && atac3 is Some(_) {
    ssrt_tcl_perm(gls => ssrt_rot_hyps(dir, i, gls), tac1)
  } else {
    let evotac = (t : @ltac.TacValue?) => {
      match t {
        Some(atac) => evtac(atac)
        _ => @tactics.tcl_idtac()
      }
    }
    let tac3 = evotac(atac3)
    fn mk_pad(n : Int32) -> @list.List[@engine.Tactic[Unit]] {
      if n > 0 {
        mk_pad(n - 1).prepend(tac3)
      } else {
        @list.List([])
      }
    }

    // [match dir, mk_pad (i - 1), List.map evotac atacs2 with]: the
    // scrutinee of a match on a tuple is evaluated from the left
    let pad = mk_pad(i - 1)
    let tacs2 = atacs2.map(evotac)
    match (dir, pad, tacs2) {
      (L2R, Empty, More(tac2, tail=Empty)) if atac3 is None =>
        @tactics.tcl_thenfirst(tac1, tac2)
      (L2R, Empty, More(tac2, tail=Empty)) if atac3 is None =>
        @tactics.tcl_thenlast(tac1, tac2)
      (L2R, pad, tacs2) =>
        @tactics.tcl_thensfirstn(tac1, pad.concat(tacs2).to_array(), tac3)
      (R2L, pad, tacs2) =>
        @tactics.tcl_thenslastn(tac1, tac3, tacs2.concat(pad).to_array())
    }
  }
}

// The "in" pseudo-tactical

///|
/// [check_wgen_uniq gens]
fn ssrt_check_wgen_uniq(gens : @list.List[Wgen]) -> Unit raise {
  let clears = gens.map(g => g.0).flatten()
  check_hyps_uniq(@list.List([]), clears)
  let ids = gens.filter_map(g => {
    match g {
      (_, Some(((id, _), _))) => Some(hoi_id(id))
      _ => None
    }
  })
  fn check(ids : @list.List[String], l : @list.List[String]) -> Unit raise {
    match l {
      More(id, ..) if ids.contains(id) =>
        errorstrm(@lib.str("Duplicate generalization ") + @lib.str(id))
      More(id, tail=hyps) => check(ids.prepend(id), hyps)
      Empty => ()
    }
  }

  check(@list.List([]), ids)
}

///|
/// [pf_clauseids gens clseq]
fn ssrt_pf_clauseids(
  gens : @list.List[Wgen],
  clseq : SsrClseq,
) -> @list.List[Wgen] raise {
  let keep_clears = (l : @list.List[Wgen]) => l.map(x => (x.0, None))
  if !gens.is_empty() {
    ssrt_check_wgen_uniq(gens)
    gens
  } else if clseq != InAll && clseq != InAllHyps {
    keep_clears(gens)
  } else {
    @lib.user_err(@lib.str("assumptions should be named explicitly"))
  }
}

///|
/// [hidden_clseq]
fn ssrt_hidden_clseq(c : SsrClseq) -> Bool {
  match c {
    InHyps | InHypsSeq | InAllHyps => true
    _ => false
  }
}

///|
/// [posetac id cl]
fn ssrt_posetac(id : String, cl : @kernel.Constr) -> @engine.Tactic[Unit] {
  @tactics.pose_tac(Name(id), cl)
}

///|
/// [hidetacs clseq idhide cl0]
fn ssrt_hidetacs(
  clseq : SsrClseq,
  idhide : String,
  cl0 : @kernel.Constr,
) -> @list.List[@engine.Tactic[Unit]] {
  if !ssrt_hidden_clseq(clseq) {
    @list.List([])
  } else {
    @list.List([
      ssrt_posetac(idhide, cl0),
      convert_concl_no_check(@engine.mk_var(idhide)),
    ])
  }
}

///|
/// [endclausestac id_map clseq gl_id cl0]
fn ssrt_endclausestac(
  id_map : @list.List[(String, String)],
  clseq : SsrClseq,
  gl_id : String,
  cl0 : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    let mem_assoc = (id : String) => id_map.iter().any(p => p.0 == id)
    let not_hyp_ = (id : String) => !mem_assoc(id)
    let orig_id = (id : String) => {
      match id_map.lookup(id) {
        Some(id) => id
        None => id
      }
    }
    let (dc, c) = @engine.decompose_prod_decls_e(sigma, concl)
    let hide_goal = ssrt_hidden_clseq(clseq)
    let c_hidden = hide_goal &&
      @engine.eq_constr_e(sigma, c, @engine.mk_var(gl_id))
    fn fits(
      forced : Bool,
      p : (@list.List[(String, String)], @list.List[@kernel.RelDecl]),
    ) -> Bool {
      match p {
        (More((id, _), tail=ids), More(decl, tail=dc_)) if decl.name() ==
          Name(id) => fits(true, (ids, dc_))
        (ids, dc_) =>
          forced &&
          ids.is_empty() &&
          (!hide_goal || (dc_.is_empty() && c_hidden))
      }
    }

    fn unmark(c : @kernel.Constr) -> @kernel.Constr {
      match @engine.kind(sigma, c) {
        Var(id) if ssrt_hidden_clseq(clseq) && id == gl_id => cl0
        Prod({ name: Name(id), .. } as na, t, c_) if mem_assoc(id) =>
          @engine.mk_prod(
            { ..na, name: Name(orig_id(id)), },
            unmark(t),
            unmark(c_),
          )
        LetIn({ name: Name(id), .. } as na, v, t, c_) if mem_assoc(id) =>
          @engine.mk_letin(
            { ..na, name: Name(orig_id(id)), },
            unmark(v),
            unmark(t),
            unmark(c_),
          )
        // (not in upstream: deep applications by a loop)
        App(_) as tv =>
          @kernel.map_app_spine_view(
            tv,
            c => @engine.kind(sigma, c),
            _ => true,
            unmark,
          )
        _ => @engine.map_e(sigma, unmark, c)
      }
    }

    let utac = (hyp : @kernel.NamedDecl) => {
      @tactics.convert_hyp(check=false, reorder=false, hyp.map(unmark))
    }
    let utacs = gl.hyps().map(utac)
    let ugtac = @engine.Goal::enter(gl => {
      let concl = gl.concl()
      convert_concl_no_check(unmark(concl))
    })
    let ctacs = if hide_goal {
      @list.List([@tactics.clear(@list.List([gl_id]))])
    } else {
      @list.List([])
    }
    let mktac = (itacs : @list.List[@engine.Tactic[Unit]]) => {
      @tactics.tcl_thenlist(itacs.concat(utacs.concat(ctacs.prepend(ugtac))))
    }
    let itac = (p : (String, String)) => @tactics.introduction(p.1)
    if fits(false, (id_map, dc.decls.rev())) {
      mktac(id_map.map(itac))
    } else {
      let all_ids = @engine.ids_of_rel_context(dc).concat(
        @proofs.pf_ids_of_hyps(gl),
      )
      if all_ids.all(not_hyp_) && !c_hidden {
        mktac(@list.List([]))
      } else {
        errorstrm(
          @lib.str("tampering with discharged assumptions of \"in\" tactical"),
        )
      }
    }
  })
}

///|
/// [tclCLAUSES tac (gens, clseq)]: the "in" pseudo-tactical: runs [tac]
/// after discharging the generalised hypotheses [gens] (and the goal for
/// the [*] clauses), then reintroduces them.
pub fn tcl_clauses(
  tac : @engine.Tactic[Unit],
  clauses : (@list.List[Wgen], SsrClseq),
) -> @engine.Tactic[Unit] {
  let (gens, clseq) = clauses
  @engine.Goal::enter(gl => {
    let env = gl.env()
    if clseq == InGoal || clseq == InSeqGoal {
      tac
    } else {
      let clr_gens = ssrt_pf_clauseids(gens, clseq)
      let clear = @tactics.tcl_thenlist(
        clr_gens
        .rev()
        .fold(init=@list.List([]), (acc, g) => clr_of_wgen(g, acc))
        .rev(),
      )
      let gl_id = mk_anon_id(ssrt_hidden_goal_tag, env.named_context_val())
      let cl0 = gl.concl()
      let dtac = @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let c = gl.concl()
        let (sigma, args, c) = gens
          .rev()
          .fold(init=(sigma, @list.List([]), c), (acc, gen) => {
            let (sigma, args, c) = acc
            abs_wgen(env, sigma, true, mk_discharged_id, gen, (args, c))
          })
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @tactics.apply_type(typecheck=true, c, args),
        )
      })
      let endtac = {
        let id_map = gens.filter_map(g => {
          match g {
            (_, Some(((x, _), _))) => {
              let id = hoi_id(x)
              Some((mk_discharged_id(id), id))
            }
            (_, None) => None
          }
        })
        ssrt_endclausestac(id_map, clseq, gl_id, cl0)
      }
      @tactics.tcl_thenlist(
        ssrt_hidetacs(clseq, gl_id, cl0).concat(
          @list.List([dtac, clear, tac, endtac]),
        ),
      )
    }
  })
}

// The "do" tactical.

///|
/// [hinttac ist is_by (is_or, atacs)]: the tactic of a [by] / [do] hint
/// ([by [tac1 | tac2]] closes the goal with [done] after each tactic).
pub fn hinttac(
  ist : @ltac.InterpSign,
  is_by : Bool,
  hint : (Bool, @list.List[@ltac.TacValue?]),
) -> @engine.Tactic[Unit] {
  let (is_or, atacs) = hint
  @engine.Goal::enter(_ => {
    let dtac = if is_by { donetac(-1) } else { @tactics.tcl_idtac() }
    let mktac = (t : @ltac.TacValue?) => {
      match t {
        Some(atac) => @tactics.tcl_then(ssrevaltac(ist, atac), dtac)
        _ => dtac
      }
    }
    match atacs.map(mktac) {
      Empty => if is_or { dtac } else { @tactics.tcl_idtac() }
      More(tac, tail=Empty) => tac
      tacs => @tactics.tcl_first(tacs)
    }
  })
}

///|
/// [ssrdotac ist (((n, m), tac), clauses)]: the "do" tactical.
pub fn ssrdotac(
  ist : @ltac.InterpSign,
  arg : SsrDoArg[@ltac.TacValue],
) -> @engine.Tactic[Unit] raise {
  let (((n, m), tac), clauses) = arg
  let mul = (ssrt_get_index(n), m)
  tcl_clauses(tcl_mult(mul, hinttac(ist, false, tac)), clauses)
}
