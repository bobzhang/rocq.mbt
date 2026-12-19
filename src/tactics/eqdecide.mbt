// Port of tactics/eqdecide.ml: the tactics [decide equality] and
// [compare], by Eduardo Gimenez.
//
// This file contains the implementation of the tactics ``Decide
// Equality'' and ``Compare''. They can be used to decide the
// propositional equality of two objects that belongs to a small
// inductive datatype --i.e., an inductive set such that all the
// arguments of its constructors are non-functional sets.
//
// The procedure for proving (x,y:R){x=y}+{~x=y} can be scketched as
// follows:
// 1. Eliminate x and then y.
// 2. Try discrimination to solve those goals where x and y has
//    been introduced by different constructors.
// 3. If x and y have been introduced by the same constructor,
//    then analyse one by one the corresponding pairs of arguments.
//    If they are equal, rewrite one into the other. If they are
//    not, derive a contradiction from the injectiveness of the
//    constructor.
// 4. Once all the arguments have been rewritten, solve the remaining half
//    of the disjunction by reflexivity.
//
// Deviations:
// * [decideEqualityGoal] is [decide_equality_goal()] (a tactic constant is
//   a function of no argument); the private functions carry the prefix
//   [eqdec_] ([decideEquality] is [eqdec_decide_equality], ...); [dectype]
//   is the private struct [EqdecDectype].
// * [compare] raises: as in OCaml, [Rocqlib.lib_ref "core.sumbool.type"] is
//   evaluated when the tactic is built. [solveArg] on argument lists of
//   different lengths raises [@clib.InvalidArgument] (OCaml's
//   [invalid_arg "List.fold_right2"]). [List.skipn] on too short an argument
//   list raises [Failure("List.skipn")] as upstream. The [assert false] of
//   [match_eqdec] and [destEvar] of a fresh evar abort.
// * The [PatternMatchingFailure] of [Hipattern.match_eqdec] is
//   [@pretyping.PatternMatchingFailure]; [Exninfo] is dropped.

///|
fn eqdec_clear_last() -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    on_last_hyp(c => clear(@list.List::singleton(@engine.dest_var(sigma, c))))
  })
}

///|
fn eqdec_choose_eq(eqonleft : Bool) -> @engine.Tactic[Unit] {
  if eqonleft {
    left_with_bindings(false, NoBindings)
  } else {
    right_with_bindings(false, NoBindings)
  }
}

///|
fn eqdec_choose_noteq(eqonleft : Bool) -> @engine.Tactic[Unit] {
  if eqonleft {
    right_with_bindings(false, NoBindings)
  } else {
    left_with_bindings(false, NoBindings)
  }
}

// A surgical generalize which selects the right occurrences by hand
// This prevents issues where c2 is also a subterm of c1 (see e.g. #5449)

///|
/// [dectype]
priv struct EqdecDectype {
  eqonleft : Bool
  op : @kernel.Constr
  eq1 : @kernel.Constr
  eq2 : @kernel.Constr
  noteq : @kernel.Constr
}

///|
/// [mk_dectype dty t x y]
fn eqdec_mk_dectype(
  dty : EqdecDectype,
  t : @kernel.Constr,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @kernel.Constr {
  let { eqonleft, op, eq1, eq2, noteq, } = dty
  let eq = @kernel.mk_app(eq1, [t, x, y])
  let neq = @kernel.mk_app(noteq, [@kernel.mk_app(eq2, [t, x, y])])
  if eqonleft {
    @kernel.mk_app(op, [eq, neq])
  } else {
    @kernel.mk_app(op, [neq, eq])
  }
}

///|
/// [generalize_right dty typ c1 c2]
fn eqdec_generalize_right(
  dty : EqdecDectype,
  typ : @kernel.Constr,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    @proofs.refine_with_principal(typecheck=false, sigma => {
      let na : @kernel.Name = Name(
        @engine.next_name_away_with_default(
          "x",
          Anonymous,
          @engine.vars_of_env(env),
        ),
      )
      let r = @pretyping.relevance_of_type(env, sigma, typ)
      let newconcl : @kernel.Constr = Prod(
        { name: na, relevance: r, },
        typ,
        eqdec_mk_dectype(dty, typ, c1, Rel(1)),
      )
      let (sigma, x) = @engine.new_evar(env, sigma, newconcl)
      let ev = @engine.dest_evar(sigma, x) catch {
        _ => abort("Eqdecide.generalize_right: destEvar")
      }
      (sigma, @kernel.mk_app(x, [c2]), Some(ev.0))
    })
  })
}

///|
/// [mkBranches (dty, c1, c2, typ)]
fn eqdec_mk_branches(
  data : (EqdecDectype, @kernel.Constr, @kernel.Constr, @kernel.Constr),
) -> @engine.Tactic[Unit] {
  let (dty, c1, c2, typ) = data
  tcl_thenlist(
    @list.List([
      eqdec_generalize_right(dty, typ, c1, c2),
      Simple::elim(c1),
      intros(),
      on_last_hyp(c => Simple::case(c)),
      eqdec_clear_last(),
      intros(),
    ]),
  )
}

///|
/// [inj_flags]
let eqdec_inj_flags : InjFlags? = Some({
  keep_proof_equalities: true, // necessary
  injection_pattern_l2r_order: true, // does not matter here
})

///|
/// [discrHyp id]
fn eqdec_discr_hyp(id : String) -> @engine.Tactic[Unit] {
  let c : @proofs.DelayedOpenConstrWithBindings = (_env, sigma) => {
    (sigma, (@engine.mk_var(id), @proofs.NoBindings))
  }
  let tac = (c : (@kernel.Constr, @proofs.Bindings[@kernel.Constr])) => {
    discr_tac(false, Some((None, ElimOnConstr(c))))
  }
  tcl_delayedwithholes(false, c, tac)
}

///|
/// [solveNoteqBranch side]
fn eqdec_solve_noteq_branch(side : Bool) -> @engine.Tactic[Unit] {
  tcl_then(
    eqdec_choose_noteq(side),
    tcl_then(introf(), on_last_hyp_id(id => eqdec_discr_hyp(id))),
  )
}

///|
/// [mkDecideEqGoal eqonleft (op,eq,neg) rectype c1 c2]: constructs the type
/// [{c1=c2}+{~c1=c2}].
fn eqdec_mk_decide_eq_goal(
  eqonleft : Bool,
  ops : (@kernel.Constr, @kernel.Constr, @kernel.Constr),
  rectype : @kernel.Constr,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> @kernel.Constr {
  let (op, eq, neg) = ops
  let equality = @kernel.mk_app(eq, [rectype, c1, c2])
  let disequality = @kernel.mk_app(neg, [equality])
  if eqonleft {
    @kernel.mk_app(op, [equality, disequality])
  } else {
    @kernel.mk_app(op, [disequality, equality])
  }
}

///|
let eqdec_idx : String = "x"

///|
let eqdec_idy : String = "y"

///|
/// [mkGenDecideEqGoal rectype ops g]: constructs the type
/// [(x1,x2:R){x1=x2}+{~x1=x2}].
fn eqdec_mk_gen_decide_eq_goal(
  rectype : @kernel.Constr,
  ops : (@kernel.Constr, @kernel.Constr, @kernel.Constr),
  g : @engine.Goal,
) -> @kernel.Constr {
  let sigma = g.sigma()
  let hypnames = @proofs.pf_ids_set_of_hyps(g)
  let xname = @engine.next_ident_away(eqdec_idx, hypnames)
  let yname = @engine.next_ident_away(eqdec_idy, hypnames.insert(xname))
  @engine.mk_named_prod(
    sigma,
    xname,
    Relevant,
    rectype,
    @engine.mk_named_prod(
      sigma,
      yname,
      Relevant,
      rectype,
      eqdec_mk_decide_eq_goal(
        true,
        ops,
        rectype,
        @engine.mk_var(xname),
        @engine.mk_var(yname),
      ),
    ),
  )
}

///|
/// [rewrite_and_clear hyps]
fn eqdec_rewrite_and_clear(hyps : @list.List[String]) -> @engine.Tactic[Unit] {
  match hyps {
    Empty => @engine.tcl_unit(())
    More(id, tail=hyps) =>
      tcl_thenlist(
        @list.List([
          rewrite_lr(@engine.mk_var(id)),
          clear(@list.List::singleton(id)),
          eqdec_rewrite_and_clear(hyps),
        ]),
      )
  }
}

///|
/// [eqCase tac]
fn eqdec_eq_case(
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  tcl_then(intro(), on_last_hyp_id(tac))
}

///|
/// [injHyp id]
fn eqdec_inj_hyp(id : String) -> @engine.Tactic[Unit] {
  let c : @proofs.DelayedOpenConstrWithBindings = (_env, sigma) => {
    (sigma, (@engine.mk_var(id), @proofs.NoBindings))
  }
  let tac = (c : (@kernel.Constr, @proofs.Bindings[@kernel.Constr])) => {
    inj_clause(eqdec_inj_flags, None, false, Some((None, ElimOnConstr(c))))
  }
  tcl_delayedwithholes(false, c, tac)
}

///|
/// [diseqCase hyps eqonleft]
fn eqdec_diseq_case(
  hyps : @list.List[String],
  eqonleft : Bool,
) -> @engine.Tactic[Unit] {
  let diseq = "diseq"
  let absurd = "absurd"
  intro_using_then(diseq, diseq => {
    tcl_then(
      eqdec_choose_noteq(eqonleft),
      tcl_then(
        eqdec_rewrite_and_clear(hyps.rev()),
        tcl_then(
          red_in_concl(),
          intro_using_then(absurd, absurd => {
            tcl_then(
              Simple::apply(@engine.mk_var(diseq)),
              tcl_then(eqdec_inj_hyp(absurd), gen_trivial(@list.List([]), None)),
            )
          }),
        ),
      ),
    )
  })
}

///|
/// [match_eqdec env sigma c]: a [PatternMatchingFailure] wrapper around
/// [Hipattern.match_eqdec].
fn eqdec_match_eqdec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @engine.Tactic[
  (EqdecDectype, @kernel.Constr, @kernel.Constr, @kernel.Constr),
] raise {
  let (eqonleft, _, c1, c2, ty) = match_eqdec(env, sigma, c) catch {
    @pretyping.PatternMatchingFailure =>
      return @engine.tcl_zero(@pretyping.PatternMatchingFailure)
    e => raise e
  }
  let (op, eq1, noteq, eq2) = match @engine.kind(sigma, c) {
    App(op, [ty1, ty2]) => {
      let (ty1, ty2) = if eqonleft { (ty1, ty2) } else { (ty2, ty1) }
      match (@engine.kind(sigma, ty1), @engine.kind(sigma, ty2)) {
        (App(eq1, _), App(noteq, [neq])) =>
          match @engine.kind(sigma, neq) {
            App(eq2, _) => (op, eq1, noteq, eq2)
            _ => abort("Assert_failure: Eqdecide.match_eqdec")
          }
        _ => abort("Assert_failure: Eqdecide.match_eqdec")
      }
    }
    _ => abort("Assert_failure: Eqdecide.match_eqdec")
  }
  let dty = { eqonleft, op, eq1, eq2, noteq, }
  @engine.tcl_unit((dty, c1, c2, ty))
}

///|
/// [elim_type dty rectype a1 a2]
fn eqdec_elim_type(
  dty : EqdecDectype,
  rectype : @kernel.Constr,
  a1 : @kernel.Constr,
  a2 : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let (ind, _) = @pretyping.reduce_to_atomic_ind(env, sigma, dty.op)
    let s = @pretyping.get_sort_quality_or_set_of(env, sigma, concl)
    let elimc = lookup_eliminator(env, ind.0, s)
    // Eliminator type is expected to have (potentially non-dependent) shape
    // [forall A B (P : I A B -> Type), P _ -> P _ -> forall (s : I A B), P s]
    let (sigma, elimc) = @engine.fresh_global_e(env, sigma, elimc)
    let elimc = {
      let { eqonleft, eq1, eq2, noteq, .. } = dty
      let eq = @kernel.mk_app(eq1, [rectype, a1, a2])
      let neq = @kernel.mk_app(noteq, [@kernel.mk_app(eq2, [rectype, a1, a2])])
      if eqonleft {
        @kernel.mk_app(elimc, [eq, neq])
      } else {
        @kernel.mk_app(elimc, [neq, eq])
      }
    }
    let elimt = @pretyping.get_type_of(env, sigma, elimc)
    let clause = @proofs.mk_clenv_from(env, sigma, (elimc, elimt))
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @proofs.res_pf(with_evars=false, clause),
    )
  })
}

///|
/// [solveArg hyps dty largs rargs]
fn eqdec_solve_arg(
  hyps : @list.List[String],
  dty : EqdecDectype,
  largs : @list.List[@kernel.Constr],
  rargs : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] raise {
  match (largs, rargs) {
    (Empty, Empty) =>
      tcl_thenlist(
        @list.List([
          eqdec_choose_eq(dty.eqonleft),
          eqdec_rewrite_and_clear(hyps.rev()),
          intros_reflexivity(),
        ]),
      )
    (More(a1, tail=largs), More(a2, tail=rargs)) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (sigma, rectype) = @pretyping.type_of(env, sigma, a1)
        let tac = (hyp : String) => {
          eqdec_solve_arg(hyps.prepend(hyp), dty, largs, rargs)
        }
        let subtacs = if dty.eqonleft {
          @list.List([
            eqdec_eq_case(tac),
            eqdec_diseq_case(hyps, dty.eqonleft),
            default_auto(),
          ])
        } else {
          @list.List([
            eqdec_diseq_case(hyps, dty.eqonleft),
            eqdec_eq_case(tac),
            default_auto(),
          ])
        }
        tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          tcl_thens(eqdec_elim_type(dty, rectype, a1, a2), subtacs),
        )
      })
    _ => raise @clib.InvalidArgument("List.fold_right2")
  }
}

///|
/// [solveEqBranch rectype]
fn eqdec_solve_eq_branch(rectype : @kernel.Inductive) -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let concl = gl.concl()
      @engine.tcl_bind(eqdec_match_eqdec(env, sigma, concl), data => {
        let (dty, lhs, rhs, _) = data
        let (mib, _mip) = @kernel.lookup_mind_specif(env, rectype)
        let nparams = mib.mind_nparams
        let getargs = (l : @kernel.Constr) => {
          let args = @engine.decompose_app_list(sigma, l).1
          if args.length() < nparams {
            raise Failure("List.skipn")
          }
          args.drop(nparams)
        }
        // [let rargs = getargs rhs and largs = getargs lhs]
        let largs = getargs(lhs)
        let rargs = getargs(rhs)
        eqdec_solve_arg(@list.List([]), dty, largs, rargs)
      })
    }),
    e => {
      match e {
        @pretyping.PatternMatchingFailure =>
          tcl_zeromsg(@lib.str("Unexpected conclusion!"))
        e => @engine.tcl_zero(e)
      }
    },
  )
}

///|
/// [hd_app sigma c]: the tactic Decide Equality.
fn eqdec_hd_app(sigma : @engine.EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  match @engine.kind(sigma, c) {
    App(h, _) => h
    _ => c
  }
}

///|
/// [decideGralEquality]
fn eqdec_decide_gral_equality() -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let concl = gl.concl()
      @engine.tcl_bind(eqdec_match_eqdec(env, sigma, concl), data => {
        let (dty, _c1, _c2, typ) = data
        let headtyp = eqdec_hd_app(
          sigma,
          @pretyping.whd_compute(env, sigma, typ),
        )
        let rectype_tac : @engine.Tactic[@kernel.Inductive] = match
          @engine.kind(sigma, headtyp) {
          Ind(mi, _) => @engine.tcl_unit(mi)
          _ =>
            tcl_zeromsg(
              @lib.str(
                "This decision procedure only works for inductive objects.",
              ),
            )
        }
        @engine.tcl_bind(rectype_tac, rectype => {
          tcl_then(
            eqdec_mk_branches(data),
            tcl_orelse(
              eqdec_solve_noteq_branch(dty.eqonleft),
              eqdec_solve_eq_branch(rectype),
            ),
          )
        })
      })
    }),
    e => {
      match e {
        @pretyping.PatternMatchingFailure =>
          tcl_zeromsg(
            @lib.str(
              "The goal must be of the form {x<>y}+{x=y} or {x=y}+{x<>y}.",
            ),
          )
        e => @engine.tcl_zero(e)
      }
    },
  )
}

///|
/// [decideEqualityGoal]: [intros; decide equality] on a goal of the form
/// [{x=y}+{~x=y}] (or [{~x=y}+{x=y}]).
pub fn decide_equality_goal() -> @engine.Tactic[Unit] {
  tcl_then(intros(), eqdec_decide_gral_equality())
}

///|
/// [decideEquality rectype ops]
fn eqdec_decide_equality(
  rectype : @kernel.Constr,
  ops : (@kernel.Constr, @kernel.Constr, @kernel.Constr),
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let decide = eqdec_mk_gen_decide_eq_goal(rectype, ops, gl)
    tcl_thens(cut(decide), @list.List([default_auto(), decide_equality_goal()]))
  })
}

///|
/// [compare c1 c2]: the tactic Compare.
pub fn compare(
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> @engine.Tactic[Unit] raise {
  @engine.tcl_bind(pf_constr_of_global(@library.lib_ref("core.sumbool.type")), opc => {
    @engine.tcl_bind(pf_constr_of_global(@library.lib_ref("core.eq.type")), eqc => {
      @engine.tcl_bind(pf_constr_of_global(@library.lib_ref("core.not.type")), notc => {
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          let (sigma, rectype) = @pretyping.type_of(env, sigma, c1)
          let ops = (opc, eqc, notc)
          let decide = eqdec_mk_decide_eq_goal(true, ops, rectype, c1, c2)
          tcl_then(
            @engine.PvUnsafe::tcl_evars(sigma),
            tcl_thens(
              cut(decide),
              @list.List([
                tcl_then(
                  intro(),
                  tcl_then(
                    on_last_hyp(c => simplest_case(c)),
                    eqdec_clear_last(),
                  ),
                ),
                eqdec_decide_equality(rectype, ops),
              ]),
            ),
          )
        })
      })
    })
  })
}
