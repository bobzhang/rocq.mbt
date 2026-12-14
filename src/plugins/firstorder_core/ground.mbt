// Port of plugins/firstorder/ground.ml (+ ground.mli): the proof-search
// engine of the first-order solver.
//
// Deviations:
// - The local recursive [toptac] of [ground_tac] is the top-level
//   [ground_toptac] (taking [flags] and [solver] explicitly).
// - [get_id hd] on a goal formula (a [Match_failure], excluded by the GADT
//   upstream) aborts.
// - Only [Heap.EmptyHeap] ([@clib.EmptyHeap]) is caught around the
//   selection of the rule, as upstream; other errors raised there propagate
//   to [Proofview.Goal.enter], which turns the noncritical ones into a
//   tactic failure.

///|
/// [get_flags ()]
pub fn get_flags() -> Flags {
  let f = (accu : @kernel.TransparentState, coe : @pretyping.CoeInfoTyp) => {
    match coe.coe_value {
      ConstRef(kn) => { ..accu, tr_cst: accu.tr_cst.remove(kn.canonical), }
      _ => accu
    }
  }
  let flags = @pretyping.coercions().fold(
    init=@kernel.transparent_state_full,
    f,
  )
  { reds: @kernel.red_all.add_transparent(flags), }
}

///|
fn ground_get_id(hd : Formula) -> @kernel.GlobRef {
  match hd.id {
    FormulaId(id) => id
    GoalId => abort("Match_failure: Ground.get_id")
  }
}

///|
fn ground_toptac(
  flags : Flags,
  solver : @engine.Tactic[Unit],
  skipped : @list.List[Formula],
  seq : Sequent,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let rest = try {
      let (hd, seq1) = seq.take_formula(env, sigma)
      let re_add = (s : Sequent) => s.re_add_formula_list(sigma, skipped)
      let cont : SeqCont = s => ground_toptac(flags, solver, @list.List([]), s)
      let backtrack = ground_toptac(flags, solver, skipped.prepend(hd), seq1)
      match hd.pat {
        RightPattern(rpat) =>
          match rpat {
            Rand => and_tac(flags~, backtrack, cont, re_add(seq1))
            Rforall => {
              let backtrack1 = @tactics.tcl_fail(
                @lib.str("reversible in 1st order mode"),
              )
              forall_tac(flags~, backtrack1, cont, re_add(seq1))
            }
            Rarrow => arrow_tac(flags~, backtrack, cont, re_add(seq1))
            Ror => or_tac(flags~, backtrack, cont, re_add(seq1))
            Rfalse => backtrack
            Rexists(_, _, _) => {
              let (lfp, seq2) = collect_quantified(env, sigma, seq)
              let backtrack2 = ground_toptac(
                flags,
                solver,
                lfp.concat(skipped),
                seq2,
              )
              if seq.has_fuel() {
                quantified_tac(flags~, lfp, backtrack2, cont, re_add(seq))
              } else {
                backtrack2 // need special backtracking
              }
            }
          }
        LeftPattern(lpat) =>
          match lpat {
            Lfalse => left_false_tac(ground_get_id(hd))
            Land(ind) =>
              left_and_tac(
                flags~,
                ind,
                backtrack,
                ground_get_id(hd),
                cont,
                re_add(seq1),
              )
            Lor(ind) =>
              left_or_tac(
                flags~,
                ind,
                backtrack,
                ground_get_id(hd),
                cont,
                re_add(seq1),
              )
            Lforall(_, _, _) => {
              let (lfp, seq2) = collect_quantified(env, sigma, seq)
              let backtrack2 = ground_toptac(
                flags,
                solver,
                lfp.concat(skipped),
                seq2,
              )
              if seq.has_fuel() {
                quantified_tac(flags~, lfp, backtrack2, cont, re_add(seq))
              } else {
                backtrack2 // need special backtracking
              }
            }
            Lexists(ind) =>
              left_exists_tac(
                flags~,
                ind,
                backtrack,
                ground_get_id(hd),
                cont,
                re_add(seq1),
              )
            LA(lap) => {
              let la_tac = match lap {
                LLatom => backtrack
                LLand(ind, largs) | LLor(ind, largs) | LLfalse(ind, largs) =>
                  ll_ind_tac(
                    flags~,
                    ind,
                    largs,
                    backtrack,
                    ground_get_id(hd),
                    cont,
                    re_add(seq1),
                  )
                LLforall(p) =>
                  if seq.has_fuel() {
                    ll_forall_tac(
                      flags~,
                      p,
                      backtrack,
                      ground_get_id(hd),
                      cont,
                      re_add(seq1),
                    )
                  } else {
                    backtrack
                  }
                LLexists(ind, l) =>
                  ll_ind_tac(
                    flags~,
                    ind,
                    l,
                    backtrack,
                    ground_get_id(hd),
                    cont,
                    re_add(seq1),
                  )
                LLarrow(a, b, c) =>
                  ll_arrow_tac(
                    flags~,
                    a,
                    b,
                    c,
                    backtrack,
                    ground_get_id(hd),
                    cont,
                    re_add(seq1),
                  )
              }
              ll_atom_tac(flags~, la_tac, ground_get_id(hd), cont, re_add(seq1))
            }
          }
      }
    } catch {
      @clib.EmptyHeap => solver
    }
    @tactics.tcl_orelse(axiom_tac(flags~, seq), rest)
  })
}

///|
/// [ground_tac ~flags solver startseq]
pub fn ground_tac(
  flags~ : Flags,
  solver : @engine.Tactic[Unit],
  startseq : ((Sequent) -> @engine.Tactic[Unit] raise) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let n = gl.hyps().length()
    startseq(seq => {
      wrap(
        flags~,
        n,
        true,
        s => ground_toptac(flags, solver, @list.List([]), s),
        seq,
      )
    })
  })
}
