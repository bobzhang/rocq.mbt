// Port of plugins/firstorder/rules.ml (+ rules.mli): the tactics of the
// propositional rules of the first-order solver.
//
// Deviations:
// - [seqtac = (Sequent.t -> tactic) -> Sequent.t -> tactic] and
//   [lseqtac = GlobRef.t -> seqtac] are not type aliases: the functions
//   take the continuation [cont] ([continue] is a reserved word in
//   MoonBit) of type [SeqCont] and the sequent as their last arguments;
//   ['a with_backtracking = tactic -> 'a] puts the [backtrack] tactic first
//   as upstream.
// - [Proofview.Notations] [<*>] / [>>=] are [@engine.tcl_then] /
//   [@engine.tcl_bind]; the tacticals opened from [Tacticals] are
//   [@tactics.tcl_*]. [CErrors.anomaly] aborts.
// - In [wrap], OCaml evaluates the arguments of [add_formula] right to
//   left: the hypotheses below the current one are added to the sequent
//   first, as upstream.
// - [List.nth l 0] on an empty list raises [Failure("nth")].

///|
/// [Sequent.t -> tactic], the continuation of the rules.
pub type SeqCont = (Sequent) -> @engine.Tactic[Unit] raise

///|
/// [wrap ~flags n b continue seq]
pub fn wrap(
  flags~ : Flags,
  n : Int32,
  b : Bool,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gls => {
    @lib.Control::check_for_interrupt()
    let nc = gls.hyps()
    let env = gls.env()
    let sigma = gls.sigma()
    let concl = gls.concl()
    fn aux(
      i : Int32,
      nc : @list.List[@kernel.NamedDecl],
      ctx : @list.List[@kernel.NamedDecl],
    ) -> Sequent raise {
      if i <= 0 {
        seq
      } else {
        match nc {
          Empty => abort("Anomaly: Not the expected number of hyps.")
          More(nd, tail=q) => {
            let id = nd.id()
            if @engine.occur_var(env, sigma, id, concl) ||
              ctx.iter().any(d => @engine.occur_var_in_decl(env, sigma, id, d)) {
              aux(i - 1, q, ctx.prepend(nd))
            } else {
              let rest = aux(i - 1, q, ctx.prepend(nd))
              rest.add_formula(
                flags~,
                hint=false,
                env,
                sigma,
                VarRef(id),
                nd.get_type(),
              )
            }
          }
        }
      }
    }

    let seq1 = aux(n, nc, @list.List([]))
    let seq2 = if b { seq1.add_concl(flags~, env, sigma, concl) } else { seq1 }
    cont(seq2)
  })
}

///|
/// [clear_global gr]
pub fn clear_global(gr : @kernel.GlobRef) -> @engine.Tactic[Unit] {
  match gr {
    VarRef(id) => @tactics.clear(@list.List([id]))
    _ => @tactics.tcl_idtac()
  }
}

// connection rules

///|
fn rules_find_hyp(
  flags : Flags,
  seq : Sequent,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> (@engine.EvarMap, String)? raise {
  let ts = flags.reds.transparent()
  fn find(
    conv : Bool,
    l : @list.List[@kernel.NamedDecl],
  ) -> (@engine.EvarMap, String)? raise {
    match l {
      Empty => None
      More(decl, tail=rest) => {
        let id = decl.id()
        let t = decl.get_type()
        if !seq.mem_hyp(id) {
          find(conv, rest)
        } else if conv {
          match @pretyping.infer_conv(ts~, pb=CUMUL, env, sigma, t, typ) {
            None => find(conv, rest)
            Some(sigma) => Some((sigma, id))
          }
        } else if @engine.eq_constr(env, sigma, t, typ) {
          Some((sigma, id))
        } else {
          find(conv, rest)
        }
      }
    }
  }

  let hyps = @engine.named_context(env)
  match find(false, hyps) {
    Some(ans) => Some(ans)
    None => find(true, hyps)
  }
}

///|
/// [axiom_tac ~flags seq]
pub fn axiom_tac(flags~ : Flags, seq : Sequent) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    match rules_find_hyp(flags, seq, env, sigma, concl) {
      Some((sigma, hyp)) =>
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @tactics.exact_no_check(@engine.mk_var(hyp)),
        )
      None => @tactics.tcl_fail(@lib.str("No axiom link"))
    }
  })
}

///|
/// [ll_atom_tac ~flags backtrack id continue seq]
pub fn ll_atom_tac(
  flags~ : Flags,
  backtrack : @engine.Tactic[Unit],
  id : @kernel.GlobRef,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  let tac = @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, id) = sigma.fresh_global(env, id)
    let typ = @pretyping.get_type_of(env, sigma, id)
    let typ = @pretyping.clos_whd_flags(flags.reds, env, sigma, typ)
    let (_, dom, _) = @engine.dest_prod(sigma, typ)
    match rules_find_hyp(flags, seq, env, sigma, dom) {
      Some((sigma, hyp)) =>
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @tactics.generalize(
            @list.List([@kernel.mk_app(id, [@engine.mk_var(hyp)])]),
          ),
        )
      None => @tactics.tcl_fail(@lib.str("No link"))
    }
  })
  @tactics.tcl_ifthenelse(
    @tactics.tcl_thenlist(@list.List([tac, clear_global(id), @tactics.intro()])),
    wrap(flags~, 1, false, cont, seq),
    backtrack,
  )
}

// right connectives rules

///|
/// [and_tac ~flags backtrack continue seq]
pub fn and_tac(
  flags~ : Flags,
  backtrack : @engine.Tactic[Unit],
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @tactics.tcl_ifthenelse(
    @tactics.simplest_split(),
    wrap(flags~, 0, true, cont, seq),
    backtrack,
  )
}

///|
/// [or_tac ~flags backtrack continue seq]
pub fn or_tac(
  flags~ : Flags,
  backtrack : @engine.Tactic[Unit],
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @tactics.tcl_orelse(
    @tactics.any_constructor(
      false,
      Some(@tactics.tcl_complete(wrap(flags~, 0, true, cont, seq))),
    ),
    backtrack,
  )
}

///|
/// [arrow_tac ~flags backtrack continue seq]
pub fn arrow_tac(
  flags~ : Flags,
  backtrack : @engine.Tactic[Unit],
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @tactics.tcl_ifthenelse(
    @tactics.intro(),
    wrap(flags~, 1, true, cont, seq),
    @tactics.tcl_orelse(
      @tactics.tcl_then(
        @tactics.introf(),
        @tactics.tcl_complete(wrap(flags~, 1, true, cont, seq)),
      ),
      backtrack,
    ),
  )
}

// left connectives rules

///|
fn rules_elim_global(id : @kernel.GlobRef) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@tactics.pf_constr_of_global(id), c => {
    @tactics.simplest_elim(c)
  })
}

///|
/// [left_and_tac ~flags ind backtrack id continue seq]
pub fn left_and_tac(
  flags~ : Flags,
  ind : (@kernel.Inductive, @kernel.Instance),
  backtrack : @engine.Tactic[Unit],
  id : @kernel.GlobRef,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let n = construct_nhyps(env, ind)[0]
    @tactics.tcl_ifthenelse(
      @tactics.tcl_thenlist(
        @list.List([
          rules_elim_global(id),
          clear_global(id),
          @tactics.tcl_do(n, @tactics.intro()),
        ]),
      ),
      wrap(flags~, n, false, cont, seq),
      backtrack,
    )
  })
}

///|
/// [left_or_tac ~flags ind backtrack id continue seq]
pub fn left_or_tac(
  flags~ : Flags,
  ind : (@kernel.Inductive, @kernel.Instance),
  backtrack : @engine.Tactic[Unit],
  id : @kernel.GlobRef,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let v = construct_nhyps(env, ind)
    let f = (n : Int32) => {
      @tactics.tcl_thenlist(
        @list.List([
          clear_global(id),
          @tactics.tcl_do(n, @tactics.intro()),
          wrap(flags~, n, false, cont, seq),
        ]),
      )
    }
    @tactics.tcl_ifthensvelse(rules_elim_global(id), v.map(f), backtrack)
  })
}

///|
/// [left_false_tac id]
pub fn left_false_tac(id : @kernel.GlobRef) -> @engine.Tactic[Unit] {
  rules_elim_global(id)
}

// left arrow connective rules

///|
/// [ll_ind_tac ~flags (ind, u) largs backtrack id continue seq]: we use this
/// function for false, and, or, exists.
pub fn ll_ind_tac(
  flags~ : Flags,
  indu : (@kernel.Inductive, @kernel.Instance),
  largs : @list.List[@kernel.Constr],
  backtrack : @engine.Tactic[Unit],
  id : @kernel.GlobRef,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  let (ind, u) = indu
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let rcs = ind_hyps(env, sigma, 0, indu, largs)
    let vargs = largs.to_array()
    // construire le terme H->B, le generaliser etc
    let myterm = (idc : @kernel.Constr, i : Int32) => {
      let rc = rcs[i]
      let p = rc.length()
      let u = @engine.EInstance::make(u)
      let cstr = @kernel.mk_app(
        @engine.mk_construct_u({ ind, idx: i + 1, }, u),
        vargs,
      )
      let vars = Array::makei(p, j => @engine.mk_rel(p - j))
      let capply = @kernel.mk_app(@kernel.lift(p, cstr), vars)
      let head = @kernel.mk_app(@kernel.lift(p, idc), [capply])
      @kernel.it_mk_lambda_or_letin(head, rc)
    }
    let lp = rcs.length()
    let newhyps = (idc : @kernel.Constr) => {
      @list.List(Array::makei(lp, i => myterm(idc, i)))
    }
    @tactics.tcl_ifthenelse(
      @tactics.tcl_thenlist(
        @list.List([
          @engine.tcl_bind(@tactics.pf_constr_of_global(id), idc => {
            @tactics.generalize(newhyps(idc))
          }),
          clear_global(id),
          @tactics.tcl_do(lp, @tactics.intro()),
        ]),
      ),
      wrap(flags~, lp, false, cont, seq),
      backtrack,
    )
  })
}

///|
fn rules_anonymous() -> @kernel.BinderAnnot {
  { name: Anonymous, relevance: @engine.ERelevance::relevant(), }
}

///|
/// [ll_arrow_tac ~flags a b c backtrack id continue seq]
pub fn ll_arrow_tac(
  flags~ : Flags,
  a : @kernel.Constr,
  b : @kernel.Constr,
  c : @kernel.Constr,
  backtrack : @engine.Tactic[Unit],
  id : @kernel.GlobRef,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  let cc = @engine.mk_prod(rules_anonymous(), a, @kernel.lift(1, b))
  let d = (idc : @kernel.Constr) => {
    @engine.mk_lambda(
      rules_anonymous(),
      b,
      @kernel.mk_app(idc, [
        @engine.mk_lambda(
          rules_anonymous(),
          @kernel.lift(1, a),
          @engine.mk_rel(2),
        ),
      ]),
    )
  }
  @tactics.tcl_orelse(
    @tactics.tcl_thens(
      @tactics.cut(c),
      @list.List([
        @tactics.tcl_thenlist(
          @list.List([
            @tactics.introf(),
            clear_global(id),
            wrap(flags~, 1, false, cont, seq),
          ]),
        ),
        @tactics.tcl_thens(
          @tactics.cut(cc),
          @list.List([
            @engine.tcl_bind(@tactics.pf_constr_of_global(id), c => {
              @tactics.exact_no_check(c)
            }),
            @tactics.tcl_thenlist(
              @list.List([
                @engine.tcl_bind(@tactics.pf_constr_of_global(id), idc => {
                  @tactics.generalize(@list.List([d(idc)]))
                }),
                clear_global(id),
                @tactics.introf(),
                @tactics.introf(),
                @tactics.tcl_complete(wrap(flags~, 2, true, cont, seq)),
              ]),
            ),
          ]),
        ),
      ]),
    ),
    backtrack,
  )
}

// quantifier rules (easy side)

///|
/// [forall_tac ~flags backtrack continue seq]
pub fn forall_tac(
  flags~ : Flags,
  backtrack : @engine.Tactic[Unit],
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @tactics.tcl_orelse(
    @tactics.tcl_ifthenelse(
      @tactics.intro(),
      wrap(flags~, 0, true, cont, seq),
      @tactics.tcl_orelse(
        @tactics.tcl_then(
          @tactics.introf(),
          @tactics.tcl_complete(wrap(flags~, 0, true, cont, seq)),
        ),
        backtrack,
      ),
    ),
    @tactics.tcl_fail(@lib.str("reversible in 1st order mode")),
  )
}

///|
/// [left_exists_tac ~flags ind backtrack id continue seq]
pub fn left_exists_tac(
  flags~ : Flags,
  ind : (@kernel.Inductive, @kernel.Instance),
  backtrack : @engine.Tactic[Unit],
  id : @kernel.GlobRef,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let n = construct_nhyps(env, ind)[0]
    @tactics.tcl_ifthenelse(
      rules_elim_global(id),
      @tactics.tcl_thenlist(
        @list.List([
          clear_global(id),
          @tactics.tcl_do(n, @tactics.intro()),
          wrap(n - 1, flags~, false, cont, seq),
        ]),
      ),
      backtrack,
    )
  })
}

///|
/// [List.nth (Tacmach.pf_ids_of_hyps gl) 0]
fn rules_first_hyp_id(gl : @engine.Goal) -> String raise {
  match @proofs.pf_ids_of_hyps(gl) {
    More(id0, tail=_) => id0
    Empty => raise Failure("nth")
  }
}

///|
/// [ll_forall_tac ~flags prod backtrack id continue seq]
pub fn ll_forall_tac(
  flags~ : Flags,
  prod : @kernel.Constr,
  backtrack : @engine.Tactic[Unit],
  id : @kernel.GlobRef,
  cont : SeqCont,
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @tactics.tcl_orelse(
    @tactics.tcl_thens(
      @tactics.cut(prod),
      @list.List([
        @tactics.tcl_thenlist(
          @list.List([
            @tactics.intro(),
            @engine.tcl_bind(@tactics.pf_constr_of_global(id), idc => {
              @engine.Goal::enter(gls => {
                let id0 = rules_first_hyp_id(gls)
                let term = @kernel.mk_app(idc, [@engine.mk_var(id0)])
                @tactics.tcl_then(
                  @tactics.generalize(@list.List([term])),
                  @tactics.clear(@list.List([id0])),
                )
              })
            }),
            clear_global(id),
            @tactics.intro(),
            @tactics.tcl_complete(wrap(flags~, 1, false, cont, seq.deepen())),
          ]),
        ),
        @tactics.tcl_complete(wrap(flags~, 0, true, cont, seq.deepen())),
      ]),
    ),
    backtrack,
  )
}

// rules for instantiation with unification moved to instances.ml
