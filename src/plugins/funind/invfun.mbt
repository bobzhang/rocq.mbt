// Port of plugins/funind/invfun.ml (+ invfun.mli): [functional inversion],
// the functional version of [inversion].
//
// Deviations:
// - [UnsafeMonomorphic.mkConst] (funind does not support universe
//   polymorphism) is [@kernel.mk_const] (empty instance).
// - [Environ.QMutInd.equal] is [==] on mutual inductive names (canonical
//   names, PORTING.md "Names").
// - [EConstr.eq_constr sigma] is [@engine.eq_constr_e]; the guarded match
//   cases [App (eq, args) when ...] are tested in the same order.
// - The local exception [NoFunction] of the second [invfun] is the private
//   suberror [InvfunNoFunction]; the [DestKO] that [destConst] cannot raise
//   there (it follows [isConst]) aborts. Array accesses [args.(1)],
//   [args.(2)] on an equality (three arguments) cannot fail.
// - The two upstream [invfun] are the private [invfun_of_ref] (the first)
//   and the public [invfun].
// - [Array.chop] (which raises [Failure "Array.chop"] on a negative length)
//   is a slice; [revert_graph] is only applied to graph hypotheses, whose
//   type has at least the result argument.

///|
/// [exception NoFunction] (local to [invfun])
priv suberror InvfunNoFunction

///|
/// [get_opt] (local to [invfun])
fn[A] invfun_get_opt(x : A?) -> A raise InvfunNoFunction {
  match x {
    None => raise InvfunNoFunction
    Some(v) => v
  }
}

///|
/// [revert_graph kn post_tac hid] transforms an hypothesis [hid] having type
/// [Ind(kn,num) t1 ... tn res] when [kn] denotes a graph block into
/// [f_num t1... tn = res] (by applying [f_complete] to the first type)
/// before applying [post_tac] on the result. If the type of the hypothesis
/// has not this form or if we cannot find the completeness lemma then we do
/// nothing.
fn revert_graph(
  kn : @kernel.KerPair,
  post_tac : (String) -> @engine.Tactic[Unit],
  hid : String,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let typ = @proofs.pf_get_hyp_typ(hid, gl)
    match @engine.kind(sigma, typ) {
      App(i, args) if @engine.is_ind(sigma, i) => {
        let (ind2, _u) = @engine.dest_ind(sigma, i)
        let kn2 = ind2.mind
        if kn == kn2 {
          // We have generated a graph hypothesis so that we must change it
          // if we can
          let info = match find_function_of_graph(ind2) {
            Some(info) => info
            None =>
              // The graphs are mutually recursive but we cannot find one of
              // them !
              @lib.anomaly(
                @lib.str("Cannot retrieve infos about a mutual block."),
              )
          }
          // if we can find a completeness lemma for this function then we
          // can come back to the functional form. If not, we do nothing
          match info.completeness_lemma {
            None => @tactics.tcl_idtac()
            Some(f_complete) => {
              let n = args.length() - 1
              let f_args = args[0:n].to_owned()
              let res = args[n:].to_owned()
              @tactics.tcl_thenlist(
                @list.List([
                  @tactics.generalize(
                    @list.List([
                      @engine.applist(
                        @kernel.mk_const(f_complete),
                        @list.List(f_args).concat(
                          @list.List([res[0], @engine.mk_var(hid)]),
                        ),
                      ),
                    ]),
                  ),
                  @tactics.clear(@list.List([hid])),
                  @tactics.Simple::intro(hid),
                  post_tac(hid),
                ]),
              )
            }
          }
        } else {
          @tactics.tcl_idtac()
        }
      }
      _ => @tactics.tcl_idtac()
    }
  })
}

///|
/// [functional_inversion kn hid fconst f_correct] is the functional
/// version of [inversion]: [hid] is the hypothesis to invert, [fconst] is
/// the function to invert and [f_correct] is the correctness lemma for
/// [fconst]. The sketch is the following:
/// 1. transform the hypothesis [hid] such that its type is now
///    [res = f t_1 ... t_n] (fails if it is not possible);
/// 2. replace [hid] with [R_f t_1 ... t_n res] using [f_correct];
/// 3. apply [inversion] on [hid];
/// 4. finally in each branch, replace each hypothesis [R_f ..] by [f ...]
///    using [f_complete] (whenever such a lemma exists).
fn functional_inversion(
  kn : @kernel.KerPair,
  hid : String,
  fconst : @kernel.Constr,
  f_correct : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let old_ids = @proofs.pf_ids_of_hyps(gl)
      .rev()
      .fold(init=@sorted_set.SortedSet::empty(), (acc, id) => acc.insert(id))
    let sigma = gl.sigma()
    let type_of_h = @proofs.pf_get_hyp_typ(hid, gl)
    match @engine.kind(sigma, type_of_h) {
      App(eq, args) if @engine.eq_constr_e(sigma, eq, make_eq()) => {
        let (pre_tac, f_args, res) : (
          (String) -> @engine.Tactic[Unit],
          Array[@kernel.Constr],
          @kernel.Constr,
        ) = match (@engine.kind(sigma, args[1]), @engine.kind(sigma, args[2])) {
          (App(f, f_args), _) if @engine.eq_constr_e(sigma, f, fconst) =>
            (
              hid => @tactics.intros_symmetry(@pretyping.on_hyp(hid)),
              f_args,
              args[2],
            )
          (_, App(f, f_args)) if @engine.eq_constr_e(sigma, f, fconst) =>
            (_ => @tactics.tcl_idtac(), f_args, args[1])
          _ => (_ => @tactics.tcl_failn(1, @lib.mt()), [], args[2])
        }
        let inv = @tactics.inv_clause(
          FullInversion,
          None,
          @list.List([]),
          NamedHyp(@lib.CAst::make(hid)),
        )
        @tactics.tcl_thenlist(
          @list.List([
            pre_tac(hid),
            @tactics.generalize(
              @list.List([
                @engine.applist(
                  f_correct,
                  @list.List(f_args).concat(
                    @list.List([res, @engine.mk_var(hid)]),
                  ),
                ),
              ]),
            ),
            @tactics.clear(@list.List([hid])),
            @tactics.Simple::intro(hid),
            inv,
            @engine.Goal::enter(gl => {
              let new_ids = @proofs.pf_ids_of_hyps(gl).filter(id => {
                !old_ids.contains(id)
              })
              @tactics.tcl_map(
                id => revert_graph(kn, pre_tac, id),
                new_ids.prepend(hid),
              )
            }),
          ]),
        )
      }
      _ => @tactics.tcl_failn(1, @lib.mt())
    }
  })
}

///|
/// [invfun qhyp f] (the first definition, on a global reference)
fn invfun_of_ref(
  qhyp : @proofs.QuantifiedHypothesis,
  f : @kernel.GlobRef,
) -> @engine.Tactic[Unit] raise {
  let f = match f {
    ConstRef(f) => f
    _ => @lib.user_err(@lib.str("Not a function"))
  }
  match find_function_infos(f) {
    None => @lib.user_err(@lib.str("No graph found"))
    Some(finfos) =>
      match finfos.correctness_lemma {
        None => @lib.user_err(@lib.str("Cannot use equivalence with graph!"))
        Some(f_correct) => {
          let kn = finfos.graph_ind.mind
          let f_correct = @kernel.mk_const(f_correct)
          @tactics.try_intros_until(
            hid => functional_inversion(kn, hid, @kernel.mk_const(f), f_correct),
            qhyp,
          )
        }
      }
  }
}

///|
/// [invfun qhyp f]
pub fn invfun(
  qhyp : @proofs.QuantifiedHypothesis,
  f : @kernel.GlobRef?,
) -> @engine.Tactic[Unit] raise {
  match f {
    Some(f) => invfun_of_ref(qhyp, f)
    None => {
      let tac_action : (String) -> @engine.Tactic[Unit] raise = hid => {
        @engine.Goal::enter(gl => {
          let sigma = gl.sigma()
          let hyp_typ = @proofs.pf_get_hyp_typ(hid, gl)
          match @engine.kind(sigma, hyp_typ) {
            App(eq, args) if @engine.eq_constr_e(sigma, eq, make_eq()) => {
              let (f1, _) = @engine.decompose_app_e(sigma, args[1])
              let first : @engine.Tactic[Unit]? = try {
                if !@engine.is_const(sigma, f1) {
                  raise InvfunNoFunction
                }
                let c1 = @engine.dest_const(sigma, f1).0 catch {
                    _ => abort("Invfun.invfun: destConst after isConst")
                  }
                let finfos = invfun_get_opt(find_function_infos(c1))
                let f_correct = @kernel.mk_const(
                  invfun_get_opt(finfos.correctness_lemma),
                )
                let kn = finfos.graph_ind.mind
                Some(functional_inversion(kn, hid, f1, f_correct))
              } catch {
                InvfunNoFunction => None
              }
              match first {
                Some(tac) => tac
                None => {
                  let (f2, _) = @engine.decompose_app_e(sigma, args[2])
                  if @engine.is_const(sigma, f2) {
                    let c2 = @engine.dest_const(sigma, f2).0 catch {
                        _ => abort("Invfun.invfun: destConst after isConst")
                      }
                    match find_function_infos(c2) {
                      None =>
                        if do_observe() {
                          @lib.user_err(
                            @lib.str("No graph found for any side of equality"),
                          )
                        } else {
                          @lib.user_err(
                            @lib.str(
                              "Cannot find inversion information for hypothesis ",
                            ) +
                            @printing.pr_id(hid),
                          )
                        }
                      Some(finfos) =>
                        match finfos.correctness_lemma {
                          None =>
                            if do_observe() {
                              @lib.user_err(
                                @lib.str(
                                  "Cannot use equivalence with graph for any side of the equality",
                                ),
                              )
                            } else {
                              @lib.user_err(
                                @lib.str(
                                  "Cannot find inversion information for hypothesis ",
                                ) +
                                @printing.pr_id(hid),
                              )
                            }
                          Some(f_correct) => {
                            // [let f_correct = ... and kn = ...]: right to left
                            let kn = finfos.graph_ind.mind
                            let f_correct = @kernel.mk_const(f_correct)
                            functional_inversion(kn, hid, f2, f_correct)
                          }
                        }
                    }
                  } else {
                    // NoFunction
                    @lib.user_err(
                      @lib.str("Hypothesis ") +
                      @printing.pr_id(hid) +
                      @lib.str(" must contain at least one Function"),
                    )
                  }
                }
              }
            }
            _ =>
              @lib.user_err(
                @printing.pr_id(hid) + @lib.str(" must be an equality "),
              )
          }
        })
      }
      @tactics.try_intros_until(tac_action, qhyp)
    }
  }
}
