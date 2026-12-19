// Port of plugins/funind/recdef.ml (+ recdef.mli), second part: the
// equation proof, the termination and equation lemmas, and
// [recursive_definition]. See recdef.mbt for the deviations.

// Equation proof

///|
/// [equation_case next_step case expr_info continuation_tac infos]
fn recdef_equation_case(
  next_step : (RecdefCont, RecdefInfos[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
  case_ : @kernel.ExpandedCase,
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  recdef_observe_tac(
    (_, _) => @lib.str("equation case"),
    recdef_terminate_case(next_step, case_, expr_info, continuation_tac, infos),
  )
}

///|
/// [prove_le ()]
fn recdef_prove_le() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let env = g.env()
    let sigma = g.sigma()
    let (x, z) = {
      let (_, args) = @engine.decompose_app_list(sigma, g.concl())
      // OCaml evaluates the components of the pair right to left
      let z = recdef_list_hd(recdef_list_tl(args))
      let x = recdef_list_hd(args)
      (x, z)
    }
    // OCaml evaluates the list of [tclFIRST] right to left
    let third = try {
      let matching_fun = (decl : @kernel.NamedDecl) => {
        let t = decl.get_type()
        match @engine.kind(sigma, t) {
          App(c, [x0, _]) =>
            if @engine.is_var(sigma, x0) &&
              @engine.dest_var(sigma, x0) == @engine.dest_var(sigma, x) &&
              @engine.is_ref_x(env, sigma, recdef_le(), c) {
              Some((decl.id(), t))
            } else {
              None
            }
          _ => None
        }
      }
      let (h, t) = {
        let mut found : (String, @kernel.Constr)? = None
        for decl in @engine.named_context(env) {
          match matching_fun(decl) {
            Some(r) => {
              found = Some(r)
              break
            }
            None => ()
          }
        }
        match found {
          Some(r) => r
          None => raise @clib.NotFound
        }
      }
      let y = {
        let (_, args) = @engine.decompose_app_list(sigma, t)
        recdef_list_hd(recdef_list_tl(args))
      }
      recdef_observe_tcl_thenlist(
        (_, _) => @lib.str("prove_le"),
        @list.List([
          @tactics.apply(
            @engine.mk_app_e(recdef_le_trans(), [x, y, z, @engine.mk_var(h)]),
          ),
          recdef_observe_tac(
            (_, _) => @lib.str("prove_le (rec)"),
            recdef_prove_le(),
          ),
        ]),
      )
    } catch {
      e if @lib.Loc::strip(e) is @clib.NotFound => @tactics.tcl_fail(@lib.mt())
      e => raise e
    }
    let second = @tactics.apply(recdef_le_n())
    @tactics.tcl_first(@list.List([@tactics.assumption(), second, third]))
  })
}

///|
/// The [(k, def)] names of the hypothesis [hp] of type
/// [forall k, _ -> forall def, _] ([make_rewrite_list], [make_rewrite]).
fn recdef_k_def_names(
  sigma : @engine.EvarMap,
  t_eq : @kernel.Constr,
) -> (String, String) raise {
  let (k_na, _, t) = @engine.dest_prod(sigma, t_eq)
  let (_, _, t) = @engine.dest_prod(sigma, t)
  let (def_na, _, _) = @engine.dest_prod(sigma, t)
  // OCaml evaluates the components of the pair right to left
  let def = @engine.name_get_id(def_na.name)
  let k = @engine.name_get_id(k_na.name)
  (k, def)
}

///|
/// [make_rewrite_list expr_info max l]
fn recdef_make_rewrite_list(
  expr_info : RecdefInfos[@kernel.Constr],
  max : @kernel.Constr,
  l : @list.List[(String, String, String)],
) -> @engine.Tactic[Unit] raise {
  match l {
    Empty => @engine.tcl_unit(())
    More((_, p, hp), tail=l) => {
      // OCaml evaluates the list of [tclTHENS] right to left
      let second = recdef_observe_tcl_thenlist(
        (_, _) => @lib.str("make_rewrite_list"),
        @list.List([
          // x < S max proof
          @tactics.apply(recdef_le_lt_n_sm()),
          recdef_observe_tac(
            (_, _) => @lib.str("prove_le(2)"),
            recdef_prove_le(),
          ),
        ]),
      )
      let first = recdef_make_rewrite_list(expr_info, max, l)
      recdef_observe_tac(
        (_, _) => @lib.str("make_rewrite_list"),
        @tactics.tcl_thens(
          recdef_observe_tac(
            (_, _) => @lib.str("rewrite heq on ") + @lib.str(p),
            @engine.Goal::enter(g => {
              let sigma = g.sigma()
              let t_eq = @proofs.pf_get_hyp_typ(hp, g)
              let (k, def) = recdef_k_def_names(sigma, t_eq)
              let k_val = recdef_f_s(max)
              @tactics.general_rewrite(
                where_=None,
                l2r=false,
                AllOccurrences,
                freeze=true,
                // dep proofs also:
                dep=true,
                with_evars=false,
                (
                  @engine.mk_var(hp),
                  ExplicitBindings(
                    @list.List([
                      @lib.CAst::make(
                        (NamedHyp(@lib.CAst::make(def)), expr_info.f_constr),
                      ),
                      @lib.CAst::make((NamedHyp(@lib.CAst::make(k)), k_val)),
                    ]),
                  ),
                ),
              )
            }),
          ),
          @list.List([first, second]),
        ),
      )
    }
  }
}

///|
/// [make_rewrite expr_info l hp max]
fn recdef_make_rewrite(
  expr_info : RecdefInfos[@kernel.Constr],
  l : @list.List[(String, String, String)],
  hp : String,
  max : @kernel.Constr,
) -> @engine.Tactic[Unit] raise {
  // OCaml evaluates the arguments of [tclTHENFIRST] and the list of
  // [tclTHENS] right to left
  let second = recdef_observe_tcl_thenlist(
    (_, _) => @lib.str("make_rewrite1"),
    @list.List([
      // x < S (S max) proof
      @tactics.apply(@engine.of_constr(recdef_le_lt_ss())),
      recdef_observe_tac((_, _) => @lib.str("prove_le (3)"), recdef_prove_le()),
    ]),
  )
  let first = recdef_observe_tac(
    (_, _) => @lib.str("make_rewrite finalize"),
    // tclORELSE( h_reflexivity)
    recdef_observe_tcl_thenlist(
      (_, _) => @lib.str("make_rewrite"),
      @list.List([
        recdef_simpl_iter(@pretyping.on_concl()),
        recdef_observe_tac(
          (_, _) => @lib.str("unfold functional"),
          @tactics.unfold_in_concl(
            @list.List([
              (
                OnlyOccurrences(@list.List([1])),
                evaluable_of_global_reference(expr_info.func),
              ),
            ]),
          ),
        ),
        list_rewrite(true, expr_info.eqs.map(e => (@engine.mk_var(e), true))),
        recdef_observe_tac(
          (_, _) => @lib.str("h_reflexivity"),
          @tactics.intros_reflexivity(),
        ),
      ]),
    ),
  )
  let rewrite = recdef_observe_tac(
    (_, _) => @lib.str("make_rewrite"),
    @tactics.tcl_thens(
      @engine.Goal::enter(g => {
        let sigma = g.sigma()
        let t_eq = @proofs.pf_get_hyp_typ(hp, g)
        let (k, def) = recdef_k_def_names(sigma, t_eq)
        let k_val = recdef_f_s(recdef_f_s(max))
        recdef_observe_tac(
          (_, _) => @lib.str("general_rewrite_bindings"),
          @tactics.general_rewrite(
            where_=None,
            l2r=false,
            AllOccurrences,
            freeze=true,
            // dep proofs also:
            dep=true,
            with_evars=false,
            (
              @engine.mk_var(hp),
              ExplicitBindings(
                @list.List([
                  @lib.CAst::make(
                    (NamedHyp(@lib.CAst::make(def)), expr_info.f_constr),
                  ),
                  @lib.CAst::make((NamedHyp(@lib.CAst::make(k)), k_val)),
                ]),
              ),
            ),
          ),
        )
      }),
      @list.List([first, second]),
    ),
  )
  let rewrite_list = recdef_observe_tac(
    (_, _) => @lib.str("make_rewrite"),
    recdef_make_rewrite_list(expr_info, max, l),
  )
  @tactics.tcl_thenfirst(rewrite_list, rewrite)
}

///|
/// [compute_max rew_tac max l]
fn recdef_compute_max(
  rew_tac : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
  max : @kernel.Constr,
  l : @list.List[(String, String, String)],
) -> @engine.Tactic[Unit] raise {
  match l {
    Empty => rew_tac(max)
    More((_, p, _), tail=l) =>
      recdef_observe_tcl_thenlist(
        (_, _) => @lib.str("compute_max"),
        @list.List([
          @tactics.simplest_elim(
            @engine.mk_app_e(recdef_max_constr(), [max, @engine.mk_var(p)]),
          ),
          @tactics.tcl_do(3, @tactics.intro()),
          @tactics.on_n_last_hyps_id(3, lids => {
            match lids {
              More(_hle2, tail=More(_hle1, tail=More(pmax, tail=Empty))) =>
                recdef_compute_max(rew_tac, @engine.mk_var(pmax), l)
              _ => abort("Recdef.compute_max: assert false")
            }
          }),
        ]),
      )
  }
}

///|
/// [destruct_hex expr_info acc l]
fn recdef_destruct_hex(
  expr_info : RecdefInfos[@kernel.Constr],
  acc : @list.List[(String, String, String)],
  l : @list.List[(String, String)],
) -> @engine.Tactic[Unit] raise {
  match l {
    Empty =>
      match acc.rev() {
        Empty => @engine.tcl_unit(())
        More((_, p, hp), tail=tl) =>
          recdef_observe_tac(
            (_, _) => @lib.str("compute max "),
            recdef_compute_max(
              max => recdef_make_rewrite(expr_info, tl, hp, max),
              @engine.mk_var(p),
              tl,
            ),
          )
      }
    More((v, hex), tail=l) =>
      recdef_observe_tcl_thenlist(
        (_, _) => @lib.str("destruct_hex"),
        @list.List([
          @tactics.simplest_case(@engine.mk_var(hex)),
          @tactics.clear(@list.List([hex])),
          @tactics.tcl_do(2, @tactics.intro()),
          @tactics.on_nth_hyp_id(1, hp => {
            @tactics.on_nth_hyp_id(2, p => {
              recdef_observe_tac(
                (_, _) => {
                  @lib.str("destruct_hex after ") +
                  @lib.str(hp) +
                  @lib.spc() +
                  @lib.str(p)
                },
                recdef_destruct_hex(expr_info, @list.cons((v, p, hp), acc), l),
              )
            })
          }),
        ]),
      )
  }
}

///|
/// [intros_values_eq expr_info acc]
fn recdef_intros_values_eq(
  expr_info : RecdefInfos[@kernel.Constr],
  acc : @list.List[(String, String)],
) -> @engine.Tactic[Unit] raise {
  // OCaml evaluates the arguments of [tclORELSE] right to left
  let second = @tactics.tcl_complete(
    recdef_destruct_hex(expr_info, @list.List([]), acc),
  )
  @tactics.tcl_orelse(
    recdef_observe_tcl_thenlist(
      (_, _) => @lib.str("intros_values_eq"),
      @list.List([
        @tactics.tcl_do(2, @tactics.intro()),
        @tactics.on_nth_hyp_id(1, hex => {
          @tactics.on_nth_hyp_id(2, v => {
            recdef_intros_values_eq(expr_info, @list.cons((v, hex), acc))
          })
        }),
      ]),
    ),
    second,
  )
}

///|
/// [equation_others _ expr_info continuation_tac infos]
fn recdef_equation_others(
  _u : Unit,
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] raise {
  if expr_info.is_final && expr_info.is_main_branch {
    // OCaml evaluates the arguments of [tclTHEN] right to left
    let second = recdef_observe_tac(
      (env, sigma) => {
        @lib.str("intros_values_eq equation_others ") +
        @printing.pr_leconstr_env(env, sigma, expr_info.info)
      },
      recdef_intros_values_eq(expr_info, @list.List([])),
    )
    recdef_observe_tac(
      (env, sigma) => {
        @lib.str("equation_others (cont_tac +intros) ") +
        @printing.pr_leconstr_env(env, sigma, expr_info.info)
      },
      @tactics.tcl_then(continuation_tac(infos), second),
    )
  } else {
    recdef_observe_tac(
      (env, sigma) => {
        @lib.str("equation_others (cont_tac) ") +
        @printing.pr_leconstr_env(env, sigma, expr_info.info)
      },
      continuation_tac(infos),
    )
  }
}

///|
/// [equation_app f_and_args expr_info continuation_tac infos]
fn recdef_equation_app(
  _f_and_args : (@kernel.Constr, @list.List[@kernel.Constr]),
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] raise {
  if expr_info.is_final && expr_info.is_main_branch {
    recdef_observe_tac(
      (_, _) => @lib.str("intros_values_eq equation_app"),
      recdef_intros_values_eq(expr_info, @list.List([])),
    )
  } else {
    continuation_tac(infos)
  }
}

///|
/// [equation_app_rec (f, args) expr_info continuation_tac info]
fn recdef_equation_app_rec(
  fargs : (@kernel.Constr, @list.List[@kernel.Constr]),
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  _info : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let (_, args) = fargs
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    try {
      let v = recdef_assoc_args(sigma, args, expr_info.args_assoc)
      let new_infos = { ..expr_info, info: v, }
      recdef_observe_tac(
        (_, _) => @lib.str("app_rec found"),
        continuation_tac(new_infos),
      )
    } catch {
      e if @lib.Loc::strip(e) is @clib.NotFound =>
        if expr_info.is_final && expr_info.is_main_branch {
          // OCaml evaluates the list right to left
          let third = recdef_observe_tac(
            (_, _) => @lib.str("app_rec intros_values_eq"),
            recdef_intros_values_eq(expr_info, @list.List([])),
          )
          let second = continuation_tac({
            ..expr_info,
            args_assoc: @list.cons(
              (args, recdef_rocq_o()),
              expr_info.args_assoc,
            ),
          })
          recdef_observe_tcl_thenlist(
            (_, _) => @lib.str("equation_app_rec"),
            @list.List([
              @tactics.simplest_case(
                @engine.mk_app_e(expr_info.f_terminate, args.to_array()),
              ),
              second,
              third,
            ]),
          )
        } else {
          let second = recdef_observe_tac(
            (_, _) => @lib.str("app_rec not_found"),
            continuation_tac({
              ..expr_info,
              args_assoc: @list.cons(
                (args, recdef_rocq_o()),
                expr_info.args_assoc,
              ),
            }),
          )
          recdef_observe_tcl_thenlist(
            (_, _) => @lib.str("equation_app_rec1"),
            @list.List([
              @tactics.simplest_case(
                @engine.mk_app_e(expr_info.f_terminate, args.to_array()),
              ),
              second,
            ]),
          )
        }
      e => raise e
    }
  })
}

///|
/// [equation_info]
fn recdef_equation_info() -> RecdefJourneyInfo {
  {
    message: "prove_equation with term ",
    letin: (_, _, _) => abort("Recdef.equation_info: assert false"),
    case_: (ns, c, ei, k) => infos => recdef_equation_case(ns, c, ei, k, infos),
    others: (u, ei, k) => infos => recdef_equation_others(u, ei, k, infos),
    app: (fa, ei, k) => infos => recdef_equation_app(fa, ei, k, infos),
    app_rec: (fa, ei, k) => infos => recdef_equation_app_rec(fa, ei, k, infos),
  }
}

///|
/// [prove_eq]
fn recdef_prove_eq(
  continuation_tac : RecdefCont,
  expr_info : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  recdef_travel(recdef_equation_info(), continuation_tac, expr_info)
}

// wrappers

///|
/// [compute_terminate_type nb_args func]: computes the type of the
/// Definition [f_terminate] from the type of [f_F].
fn recdef_compute_terminate_type(
  nb_args : Int32,
  func : @kernel.GlobRef,
) -> @kernel.Constr raise {
  let a_arrow_b = match
    recdef_def_of_const(
      @engine.constr_of_monomorphic_global(@library.Global::env(), func),
    ) {
    Lambda(_, t, _) => t
    _ => raise @kernel.DestKO
  }
  let (rev_args, b) = @engine.decompose_prod_n(
    @engine.EvarMap::empty(),
    nb_args,
    a_arrow_b,
  )
  let left = {
    // OCaml evaluates the arguments of [mkApp] right to left
    let rels = []
    for i, _ in rev_args {
      rels.push(@engine.mk_rel(6 + i))
    }
    rels.rev_in_place()
    let args = [
      @kernel.lift(5, a_arrow_b),
      @engine.mk_rel(3),
      @engine.constr_of_monomorphic_global(@library.Global::env(), func),
      @engine.mk_rel(1),
    ]
    args.append(rels)
    @engine.mk_app_e(recdef_iter_rd(), args)
  }
  let right = @engine.mk_rel(5)
  let equality = @engine.mk_app_e(recdef_eq(), [@kernel.lift(5, b), left, right])
  let result = @engine.mk_prod(
    @kernel.BinderAnnot::make(Name(recdef_def_id), Relevant),
    @kernel.lift(4, a_arrow_b),
    equality,
  )
  let cond = @engine.mk_app_e(recdef_lt(), [
    @engine.mk_rel(2),
    @engine.mk_rel(1),
  ])
  let nb_iter = {
    // OCaml evaluates the arguments of [mkApp] right to left
    let nat = recdef_nat()
    let lam = @engine.mk_lambda(
      @kernel.BinderAnnot::make(Name(recdef_p_id), Relevant),
      nat,
      @engine.mk_prod(
        @kernel.BinderAnnot::make(Name(recdef_k_id), Relevant),
        nat,
        @engine.mk_arrow(cond, Relevant, result),
      ),
    )
    @engine.mk_app_e(recdef_ex(), [nat, lam])
  }
  let value = @engine.mk_app_e(
    @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      recdef_rocq_sig_ref(),
    ),
    [
      b,
      @engine.mk_lambda(
        @kernel.BinderAnnot::make(Name(recdef_v_id), Relevant),
        b,
        nb_iter,
      ),
    ],
  )
  compose_prod(rev_args, value)
}

///|
/// [List.chop n l]
fn[A] recdef_list_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  if n == 0 {
    (@list.List([]), l)
  } else {
    match l {
      Empty => raise Failure("List.chop")
      More(h, tail=t) => {
        let (l1, l2) = recdef_list_chop(n - 1, t)
        (@list.cons(h, l1), l2)
      }
    }
  }
}

///|
/// [termination_proof_header is_mes input_type ids args_id relation
/// rec_arg_num rec_arg_id tac wf_tac]
fn recdef_termination_proof_header(
  is_mes : Bool,
  input_type : @kernel.Constr,
  ids : @list.List[String],
  args_id : @list.List[String],
  relation : @kernel.Constr,
  rec_arg_num : Int32,
  rec_arg_id : String,
  tac : (String, String, String, () -> @kernel.Constr raise) -> @engine.Tactic[
    Unit,
  ] raise,
  wf_tac : (Bool, @list.List[String]?) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_g => {
    let nargs = args_id.length()
    let pre_rec_args = recdef_map_mk_var(
      recdef_list_chop(rec_arg_num - 1, args_id).0,
    ).rev()
    let relation = @engine.Vars::substl(pre_rec_args.to_array(), relation)
    let input_type = @engine.Vars::substl(pre_rec_args.to_array(), input_type)
    let wf_thm = recdef_next_ident_away_in_goal("wf_R", ids)
    let wf_rec_arg = recdef_next_ident_away_in_goal(
      "Acc_" + rec_arg_id,
      @list.cons(wf_thm, ids),
    )
    let hrec = recdef_next_ident_away_in_goal(
      hrec_id,
      @list.cons(wf_rec_arg, @list.cons(wf_thm, ids)),
    )
    let acc_inv = recdef_lazy(() => {
      @engine.mk_app_e(acc_inv_id(), [
        input_type,
        relation,
        @engine.mk_var(rec_arg_id),
      ])
    })
    // OCaml evaluates the lists of [tclTHENS] and the arguments right to left
    let rest_of_proof = recdef_observe_tcl_thenlist(
      (_, _) => @lib.str("rest of proof"),
      @list.List([
        recdef_observe_tac(
          (_, _) => @lib.str("generalize"),
          @tactics.on_n_last_hyps_id(nargs + 1, lids => {
            @tactics.tcl_map(
              id => {
                @tactics.tcl_then(
                  @tactics.generalize(@list.List([@engine.mk_var(id)])),
                  @tactics.clear(@list.List([id])),
                )
              },
              lids,
            )
          }),
        ),
        recdef_observe_tac(
          (_, _) => @lib.str("fix"),
          @tactics.fix(hrec, nargs + 1),
        ),
        h_intros(args_id),
        @tactics.Simple::intro(wf_rec_arg),
        recdef_observe_tac(
          (_, _) => @lib.str("tac"),
          tac(wf_rec_arg, hrec, wf_rec_arg, acc_inv),
        ),
      ]),
    )
    // this gives the accessibility argument
    let apply_wf_thm = recdef_observe_tac(
      (_, _) => @lib.str("apply wf_thm"),
      @tactics.Simple::apply(
        @engine.mk_app_e(@engine.mk_var(wf_thm), [@engine.mk_var(rec_arg_id)]),
      ),
    )
    // interactive proof that the relation is well_founded
    let wf_proof = recdef_observe_tac(
      (_, _) => @lib.str("wf_tac"),
      wf_tac(is_mes, Some(args_id)),
    )
    let second_assert = recdef_observe_tac(
      (_, _) => @lib.str("second assert"),
      @tactics.assert_before(
        Name(wf_thm),
        @engine.mk_app_e(well_founded(), [input_type, relation]),
      ),
    )
    // accessibility proof
    let accessibility = @tactics.tcl_thens(
      second_assert,
      @list.List([wf_proof, apply_wf_thm]),
    )
    let first_assert = recdef_observe_tac(
      (_, _) => @lib.str("first assert"),
      @tactics.assert_before(
        Name(wf_rec_arg),
        @engine.mk_app_e(acc_rel(), [
          input_type,
          relation,
          @engine.mk_var(rec_arg_id),
        ]),
      ),
    )
    @tactics.tcl_then(
      h_intros(args_id),
      @tactics.tcl_thens(
        first_assert,
        @list.List([accessibility, rest_of_proof]),
      ),
    )
  })
}

///|
/// [instantiate_lambda sigma t l]
fn recdef_instantiate_lambda(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  l : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  match l {
    Empty => t
    More(a, tail=l) => {
      let (_, _, body) = @engine.dest_lambda(sigma, t)
      recdef_instantiate_lambda(sigma, @engine.Vars::subst1(a, body), l)
    }
  }
}

///|
/// [whole_start concl_tac nb_args is_mes func input_type relation
/// rec_arg_num]
fn recdef_whole_start(
  concl_tac : @engine.Tactic[Unit],
  nb_args : Int32,
  is_mes : Bool,
  func : @kernel.GlobRef,
  input_type : @kernel.Constr,
  relation : @kernel.Constr,
  rec_arg_num : Int32,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let hyps = g.hyps()
    let ids = @engine.ids_of_named_context(hyps)
    let func_body = recdef_def_of_const(
      @engine.constr_of_monomorphic_global(@library.Global::env(), func),
    )
    let func_body = @engine.of_constr(func_body)
    let (f_name, _, body1) = @engine.dest_lambda(sigma, func_body)
    let f_id = match f_name.name {
      Name(f_id) => recdef_next_ident_away_in_goal(f_id, ids)
      Anonymous => @lib.anomaly(@lib.str("Anonymous function."))
    }
    let (n_names_types, _) = decompose_lambda_n(sigma, nb_args, body1)
    let (n_ids, ids) = {
      let mut n_ids = @list.List([])
      let mut ids = @list.cons(f_id, ids)
      for nt in n_names_types {
        match nt.0.name {
          Name(id) => {
            let n_id = recdef_next_ident_away_in_goal(id, ids)
            n_ids = @list.cons(n_id, n_ids)
            ids = @list.cons(n_id, ids)
          }
          _ => @lib.anomaly(@lib.str("anonymous argument."))
        }
      }
      (n_ids, ids)
    }
    let rec_arg_id = recdef_list_nth(n_ids, rec_arg_num - 1)
    let expr = recdef_instantiate_lambda(
      sigma,
      func_body,
      @list.cons(@engine.mk_var(f_id), recdef_map_mk_var(n_ids)),
    )
    recdef_termination_proof_header(
      is_mes,
      input_type,
      ids,
      n_ids,
      relation,
      rec_arg_num,
      rec_arg_id,
      (rec_arg_id, hrec, acc_id, acc_inv) => {
        recdef_prove_terminate(_infos => @engine.tcl_unit(()), {
          // we are on the main branche (i.e. still on a match ... with .... end
          is_main_branch: true,
          // and on leaf (more or less)
          is_final: true,
          f_terminate: recdef_rocq_o(),
          concl_tac,
          rec_arg_id,
          ih: hrec,
          f_id,
          f_constr: @engine.mk_var(f_id),
          func,
          info: expr,
          acc_inv,
          acc_id,
          values_and_bounds: @list.List([]),
          eqs: @list.List([]),
          forbidden_ids: @list.List([]),
          args_assoc: @list.List([]),
        })
      },
      (b, ids) => tcl_user_if_not_mes(concl_tac, b, ids),
    )
  })
}

///|
/// [abstract_type sigma gl]: the goal represented as a type, doesn't take
/// into account section variables.
fn recdef_abstract_type(
  sigma : @engine.EvarMap,
  gl : Int32,
) -> @kernel.Constr raise {
  let genv = @library.Global::env()
  let evi = sigma.find_undefined(gl)
  let env = @engine.evar_filtered_env(genv, evi)
  let is_proof_var = (decl : @kernel.NamedDecl) => {
    let found = @engine.lookup_named(decl.id(), genv)
    found is None
  }
  env.fold_named_context_reverse(
    (t, decl) => {
      if is_proof_var(decl) {
        @engine.mk_named_prod_or_letin(sigma, decl, t)
      } else {
        t
      }
    },
    init=@engine.evar_concl(evi),
  )
}

///|
/// [get_current_subgoals_types pstate]
fn recdef_get_current_subgoals_types(
  pstate : @vernac.DeclareProof,
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  let p = pstate.get()
  let data = @proofs.Proof::data(p)
  let sigma = data.sigma
  let sgs = data.goals
  let tys = []
  for gl in sgs {
    tys.push(recdef_abstract_type(sigma, gl))
  }
  (sigma, @list.List(tys))
}

///|
/// [EmptySubgoals]
priv suberror RecdefEmptySubgoals

///|
/// [build_and_l sigma l]
fn recdef_build_and_l(
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> (@kernel.Constr, @engine.Tactic[Unit], Int32) raise {
  let and_constr = @engine.constr_of_monomorphic_global(
    @library.Global::env(),
    @library.lib_ref("core.and.type"),
  )
  let conj_constr = @library.lib_ref("core.and.conj")
  let mk_and = (p1, p2) => {
    @engine.mk_app_e(@engine.of_constr(and_constr), [p1, p2])
  }
  fn is_well_founded(t : @kernel.Constr) -> Bool raise {
    match @engine.kind(sigma, t) {
      Prod(_, _, t2) => is_well_founded(t2)
      App(_, _) => {
        let (f, _) = @engine.decompose_app_e(sigma, t)
        @engine.eq_constr_e(sigma, f, well_founded())
      }
      _ => false
    }
  }

  // [List.sort compare l] with a two-class [compare]: a stable partition
  let l = {
    let not_wf = []
    let wf = []
    for t in l {
      if is_well_founded(t) {
        wf.push(t)
      } else {
        not_wf.push(t)
      }
    }
    not_wf.append(wf)
    @list.List(not_wf)
  }
  fn f(
    l : @list.List[@kernel.Constr],
  ) -> (@kernel.Constr, @engine.Tactic[Unit], Int32) raise {
    match l {
      Empty => raise RecdefEmptySubgoals
      More(p, tail=Empty) => (p, @tactics.tcl_idtac(), 1)
      More(p1, tail=pl) => {
        let (c, tac, nb) = f(pl)
        let tac2 = @tactics.tcl_thens(
          @tactics.apply(
            @engine.of_constr(
              @engine.constr_of_monomorphic_global(
                @library.Global::env(),
                conj_constr,
              ),
            ),
          ),
          @list.List([@tactics.tcl_idtac(), tac]),
        )
        (mk_and(p1, c), tac2, nb + 1)
      }
    }
  }

  f(l)
}

///|
/// [is_rec_res id]
fn recdef_is_rec_res(id : String) -> Bool {
  id.has_prefix(recdef_rec_res_id)
}

///|
/// [clear_goals sigma]
fn recdef_clear_goals(
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> @list.List[@kernel.Constr] {
  fn clear_goal(t : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(sigma, t) {
      Prod({ name: Name(id), .. } as na, t2, b) => {
        let b2 = clear_goal(b)
        if @engine.Vars::noccurn(sigma, 1, b2) && recdef_is_rec_res(id) {
          @engine.Vars::lift(-1, b2)
        } else if physical_equal(b2, b) {
          t
        } else {
          @engine.mk_prod(na, t2, b2)
        }
      }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(
          tv,
          c => @engine.kind(sigma, c),
          _ => true,
          clear_goal,
        )
      _ => @engine.map_e(sigma, clear_goal, t)
    }
  }

  l.map(clear_goal)
}

///|
/// [build_new_goal_type lemma]
fn recdef_build_new_goal_type(
  lemma : @vernac.DeclareProof,
) -> (@engine.EvarMap, (@kernel.Constr, @engine.Tactic[Unit], Int32)) raise {
  let (sigma, sub_gls_types) = recdef_get_current_subgoals_types(lemma)
  let sub_gls_types = recdef_clear_goals(sigma, sub_gls_types)
  let res = recdef_build_and_l(sigma, sub_gls_types)
  (sigma, res)
}

///|
/// [is_opaque_constant c]
fn recdef_is_opaque_constant(c : @kernel.KerPair) -> @vernac.OpacityFlag {
  let cb = @library.Global::lookup_constant(c)
  match cb.const_body {
    OpaqueDef(_) => Opaque
    Undef(_) => Opaque
    Def(_) => Transparent
    Primitive(_) => Opaque
    Symbol(_) => Opaque
  }
}

///|
/// [open_new_goal ~lemma build_proof sigma using_lemmas ref_ goal_name
/// (gls_type, decompose_and_tac, nb_goal)]
fn recdef_open_new_goal(
  lemma~ : @vernac.DeclareProof,
  build_proof : (
    @kernel.Env,
    @engine.EvarMap,
    @engine.Tactic[Unit],
    @engine.Tactic[Unit],
  ) -> @vernac.DeclareProof raise,
  sigma : @engine.EvarMap,
  using_lemmas : @list.List[@interp.ConstrExpr],
  ref_ : Ref[TccLemmaValue],
  goal_name : String?,
  gls : (@kernel.Constr, @engine.Tactic[Unit], Int32),
) -> @vernac.DeclareProof? raise {
  let (gls_type, decompose_and_tac, _nb_goal) = gls
  let current_proof_name = lemma.get_name()
  let name = match goal_name {
    Some(s) => s
    None => @engine.add_suffix(current_proof_name, "_subproof")
  }
  let na = @engine.next_global_ident_away(
    @library.Global::safe_env(),
    name,
    @sorted_set.SortedSet::empty(),
  )
  if @engine.occur_existential(sigma, gls_type) {
    @lib.user_err(@lib.str("\"abstract\" cannot handle existentials"))
  }
  let hook = (_ : @vernac.DeclareHookS) => {
    let opacity = {
      let na_ref = @library.qualid_of_ident(na)
      let na_global = @interp.global_with_alias(na_ref)
      match na_global {
        ConstRef(c) => recdef_is_opaque_constant(c)
        _ => @lib.anomaly(label="equation_lemma", @lib.str("not a constant."))
      }
    }
    // funind does not support univ poly
    let lemma = @kernel.mk_const(
      @kernel.KerPair::make1(@library.Lib::make_kn(na)),
    )
    ref_.val = Value(lemma)
    let lid : Ref[@list.List[String]] = { val: @list.List([]), }
    let h_num : Ref[Int32] = { val: -1, }
    let env = @library.Global::env()
    let start_tac = @engine.Goal::enter(gl => {
      let hid = recdef_next_ident_away_in_goal(h_id, @proofs.pf_ids_of_hyps(gl))
      recdef_observe_tcl_thenlist(
        (_, _) => @lib.mt(),
        @list.List([
          @tactics.generalize(@list.List([lemma])),
          @tactics.Simple::intro(hid),
          @engine.Goal::enter(gl => {
            let ids = @proofs.pf_ids_of_hyps(gl)
            @tactics.tcl_then(
              @tactics.h_decompose_and(@engine.mk_var(hid)),
              @engine.Goal::enter(gl => {
                let ids2 = @proofs.pf_ids_of_hyps(gl)
                lid.val = ids2.filter(id => !recdef_id_mem(id, ids)).rev()
                if lid.val.is_empty() {
                  lid.val = @list.List([hid])
                }
                @tactics.tcl_idtac()
              }),
            )
          }),
        ]),
      )
    })
    let end_tac = @engine.Goal::enter(gl => {
      let sigma = gl.sigma()
      let concl = gl.concl()
      let is_wf = match @engine.kind(sigma, concl) {
        App(f, _) => @engine.eq_constr_e(sigma, f, well_founded())
        _ => false
      }
      if is_wf {
        @tactics.gen_auto(None, @list.List([]), Some(@list.List([])))
      } else {
        h_num.val += 1
        // OCaml evaluates the list of [tclFIRST] right to left
        let second = @tactics.eauto_with_bases(
          depth=5,
          @list.List([(_, sigma) => (sigma, refl_equal())]),
          @list.List([
            @tactics.HintDb::empty(@kernel.transparent_state_empty, false),
          ]),
        )
        let first = @tactics.tcl_then(
          @tactics.eapply_with_bindings(
            (@engine.mk_var(recdef_list_nth(lid.val, h_num.val)), NoBindings),
          ),
          @tactics.e_assumption(),
        )
        @tactics.tcl_complete(@tactics.tcl_first(@list.List([first, second])))
      }
    })
    let lemma = build_proof(
      env,
      @engine.EvarMap::from_env(env),
      start_tac,
      end_tac,
    )
    let _ : @list.List[@kernel.GlobRef] = @vernac.DeclareProof::save_regular(
      proof=lemma,
      opaque_=opacity,
      idopt=None,
    )
  }
  let info = @vernac.DeclareInfo::make(hook=@vernac.DeclareHook::make(hook))
  let cinfo = @vernac.CInfo::make(name=na, typ=gls_type)
  let lemma = @vernac.DeclareProof::start(cinfo~, info~, sigma)
  let lemma = if is_strict_tcc() {
    @vernac.DeclareProof::by(
      @library.Global::env(),
      @tactics.tcl_idtac(),
      lemma,
    ).0
  } else {
    let alternatives = []
    for c in using_lemmas {
      alternatives.push(
        @tactics.tcl_thenlist(
          @list.List([
            @tactics.intros(),
            @tactics.Simple::apply(
              @interp.interp_constr(
                @library.Global::env(),
                @engine.EvarMap::empty(),
                c,
              ).0,
            ),
            //FIXME
            @tactics.tcl_complete(@tactics.default_auto()),
          ]),
        ),
      )
    }
    @vernac.DeclareProof::by(
      @library.Global::env(),
      @tactics.tcl_then(
        decompose_and_tac,
        @tactics.tcl_orelse(
          @tactics.tcl_first(@list.List(alternatives)),
          @tactics.tcl_idtac(),
        ),
      ),
      lemma,
    ).0
  }
  if lemma.get_open_goals() == 0 {
    recdef_defined(lemma)
    None
  } else {
    Some(lemma)
  }
}

///|
/// [com_terminate interactive_proof tcc_lemma_name tcc_lemma_ref is_mes
/// fonctional_ref input_type relation rec_arg_num thm_name using_lemmas
/// nb_args ctx hook]
fn recdef_com_terminate(
  interactive_proof : Bool,
  tcc_lemma_name : String,
  tcc_lemma_ref : Ref[TccLemmaValue],
  is_mes : Bool,
  fonctional_ref : @kernel.GlobRef,
  input_type : @kernel.Constr,
  relation : @kernel.Constr,
  rec_arg_num : Int32,
  thm_name : String,
  using_lemmas : @list.List[@interp.ConstrExpr],
  nb_args : Int32,
  ctx : @engine.EvarMap,
  hook : @vernac.DeclareHook,
) -> @vernac.DeclareProof? raise {
  let start_proof = (
    _env : @kernel.Env,
    ctx : @engine.EvarMap,
    tac_start : @engine.Tactic[Unit],
    tac_end : @engine.Tactic[Unit],
  ) => {
    let cinfo = @vernac.CInfo::make(
      name=thm_name,
      typ=@engine.of_constr(
        recdef_compute_terminate_type(nb_args, fonctional_ref),
      ),
    )
    let info = @vernac.DeclareInfo::make(hook~)
    let lemma = @vernac.DeclareProof::start(cinfo~, info~, ctx)
    let lemma = @vernac.DeclareProof::by(
        @library.Global::env(),
        recdef_observe_tac((_, _) => @lib.str("starting_tac"), tac_start),
        lemma,
      ).0
    @vernac.DeclareProof::by(
      @library.Global::env(),
      recdef_observe_tac(
        (_, _) => @lib.str("whole_start"),
        recdef_whole_start(
          tac_end, nb_args, is_mes, fonctional_ref, input_type, relation, rec_arg_num,
        ),
      ),
      lemma,
    ).0
  }
  let lemma = start_proof(
    @library.Global::env(),
    ctx,
    @tactics.tcl_idtac(),
    @tactics.tcl_idtac(),
  )
  try {
    let (sigma, new_goal_type) = recdef_build_new_goal_type(lemma)
    let sigma = @engine.EvarMap::from_ustate(sigma.ustate())
    recdef_open_new_goal(
      lemma~,
      start_proof,
      sigma,
      using_lemmas,
      tcc_lemma_ref,
      Some(tcc_lemma_name),
      new_goal_type,
    )
  } catch {
    RecdefEmptySubgoals => {
      // a non recursive function declared with measure !
      tcc_lemma_ref.val = NotNeeded
      if interactive_proof {
        Some(lemma)
      } else {
        recdef_defined(lemma)
        None
      }
    }
    e => raise e
  }
}

///|
/// [start_equation f term_f cont_tactic]
fn recdef_start_equation(
  f : @kernel.GlobRef,
  term_f : @kernel.GlobRef,
  cont_tactic : (@list.List[String]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let ids = @proofs.pf_ids_of_hyps(g)
    let terminate_constr = @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      term_f,
    )
    let terminate_constr = @engine.of_constr(terminate_constr)
    let nargs = @engine.nb_prod(
      sigma,
      @engine.of_constr(
        recdef_type_of_const(@library.Global::env(), sigma, terminate_constr),
      ),
    )
    let x = recdef_n_x_id(ids, nargs)
    // OCaml evaluates the list right to left
    let last = recdef_observe_tac(
      (_, _) => @lib.str("prove_eq"),
      cont_tactic(x),
    )
    recdef_observe_tac(
      (_, _) => @lib.str("start_equation"),
      recdef_observe_tcl_thenlist(
        (_, _) => @lib.str("start_equation"),
        @list.List([
          h_intros(x),
          @tactics.unfold_in_concl(
            @list.List([(AllOccurrences, evaluable_of_global_reference(f))]),
          ),
          recdef_observe_tac(
            (_, _) => @lib.str("simplest_case"),
            @tactics.simplest_case(
              @engine.mk_app_e(
                terminate_constr,
                recdef_map_mk_var(x).to_array(),
              ),
            ),
          ),
          last,
        ]),
      ),
    )
  })
}

///|
/// [com_eqn uctx nb_arg eq_name functional_ref f_ref terminate_ref
/// equation_lemma_type]
fn recdef_com_eqn(
  uctx : @engine.UState,
  _nb_arg : Int32,
  eq_name : String,
  functional_ref : @kernel.GlobRef,
  f_ref : @kernel.GlobRef,
  terminate_ref : @kernel.GlobRef,
  equation_lemma_type : @kernel.Constr,
) -> Unit raise {
  let opacity = match terminate_ref {
    ConstRef(c) => recdef_is_opaque_constant(c)
    _ => @lib.anomaly(label="terminate_lemma", @lib.str("not a constant."))
  }
  let evd = @engine.EvarMap::from_ustate(uctx)
  let f_constr = @engine.constr_of_monomorphic_global(
    @library.Global::env(),
    f_ref,
  )
  let equation_lemma_type = @kernel.subst1(f_constr, equation_lemma_type)
  let info = @vernac.DeclareInfo::make()
  let cinfo = @vernac.CInfo::make(
    name=eq_name,
    typ=@engine.of_constr(equation_lemma_type),
  )
  let lemma = @vernac.DeclareProof::start(cinfo~, evd, info~)
  let lemma = @vernac.DeclareProof::by(
      @library.Global::env(),
      recdef_start_equation(f_ref, terminate_ref, x => {
        let info = recdef_instantiate_lambda(
          @engine.EvarMap::empty(),
          @engine.of_constr(
            recdef_def_of_const(
              @engine.constr_of_monomorphic_global(
                @library.Global::env(),
                functional_ref,
              ),
            ),
          ),
          @list.cons(@engine.of_constr(f_constr), recdef_map_mk_var(x)),
        )
        let f_terminate = @engine.of_constr(
          @engine.constr_of_monomorphic_global(
            @library.Global::env(),
            terminate_ref,
          ),
        )
        recdef_prove_eq(_ => @engine.tcl_unit(()), {
          f_terminate,
          f_constr: @engine.of_constr(f_constr),
          concl_tac: @tactics.tcl_idtac(),
          func: functional_ref,
          info,
          is_main_branch: true,
          is_final: true,
          values_and_bounds: @list.List([]),
          eqs: @list.List([]),
          forbidden_ids: @list.List([]),
          acc_inv: recdef_lazy(() => abort("Recdef.com_eqn: assert false")),
          acc_id: "____",
          args_assoc: @list.List([]),
          f_id: "______",
          rec_arg_id: "______",
          ih: "______",
        })
      }),
      lemma,
    ).0
  @lib.Flags::silently(
    _ => {
      let _ : @list.List[@kernel.GlobRef] = @vernac.DeclareProof::save_regular(
        proof=lemma,
        opaque_=opacity,
        idopt=None,
      )
    },
    (),
  )
}

///|
/// [check_relation_type env evd relation]
fn recdef_check_relation_type(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  relation : @kernel.Constr,
) -> Unit raise {
  let err = () => {
    @lib.user_err(
      @lib.strbrk(
        "a well-founded relation is expected to be of type A->A->Prop for some type A.",
      ),
    )
  }
  let (evd, t) = @pretyping.type_of(env, evd, relation)
  match @engine.kind(evd, @pretyping.whd_all(env, evd, t)) {
    Prod(_, typ, _) => {
      let rel = @engine.mk_arrow_r(
        typ,
        @engine.mk_arrow_r(@engine.Vars::lift(1, typ), @engine.mk_prop),
      )
      if !@pretyping.is_conv(env, evd, rel, t) {
        err()
      }
    }
    _ => err()
  }
}

///|
/// [recursive_definition ~interactive_proof ~is_mes function_name rec_impls
/// type_of_f r rec_arg_num eq generate_induction_principle using_lemmas]
pub fn recursive_definition(
  interactive_proof~ : Bool,
  is_mes~ : Bool,
  function_name : String,
  rec_impls : @interp.InternalizationEnv,
  type_of_f : @interp.ConstrExpr,
  r : @interp.ConstrExpr,
  rec_arg_num : Int32,
  eq : @interp.ConstrExpr,
  generate_induction_principle : (
    (@kernel.KerPair, @kernel.Instance),
    Ref[TccLemmaValue],
    (@kernel.KerPair, @kernel.Instance),
    (@kernel.KerPair, @kernel.Instance),
    Int32,
    @kernel.Constr,
    Int32,
    @kernel.Constr,
  ) -> Unit raise,
  using_lemmas : @list.List[@interp.ConstrExpr],
) -> @vernac.DeclareProof? raise {
  let env = @library.Global::env()
  let evd = @engine.EvarMap::from_env(env)
  let (evd, function_type) = @interp.interp_type_evars(
    env,
    evd,
    type_of_f,
    program_mode=false,
  )
  let function_r : @kernel.Relevance = Relevant
  // TODO relevance
  let env = @engine.push_named(
    ProofVar,
    NLocalAssum(function_name, function_r, function_type),
    env,
  )
  let (evd, ty) = @interp.interp_type_evars(
    env,
    evd,
    eq,
    program_mode=false,
    impls=rec_impls,
  )
  let evd = evd.minimize_universes()
  let equation_lemma_type = @pretyping.nf_betaiotazeta(
    env,
    evd,
    @engine.nf_evar(evd, ty),
  )
  let function_type = @engine.to_constr(
    abort_on_undefined_evars=false,
    evd,
    function_type,
  )
  let (res_vars, eq2) = @engine.decompose_prod_e(
    @engine.EvarMap::empty(),
    equation_lemma_type,
  )
  let env_eq2 = env.push_rel_context({
    decls: res_vars.map(xy => @kernel.RelDecl::LocalAssum(xy.0, xy.1)),
  })
  let eq2 = @pretyping.nf_zeta(env_eq2, evd, eq2)
  let res = match eq2 {
    App(_, [_, _, eq_fix]) =>
      @engine.mk_lambda(
        @kernel.BinderAnnot::make(Name(function_name), Relevant),
        function_type,
        @kernel.subst_vars(
          [function_name],
          @kernel.compose_lam(res_vars, eq_fix),
        ),
      )
    _ => raise Failure("Recursive Definition (res not eq)")
  }
  let (pre_rec_args, function_type_before_rec_arg) = @engine.decompose_prod_n(
    @engine.EvarMap::empty(),
    rec_arg_num - 1,
    function_type,
  )
  let rec_arg_type = match function_type_before_rec_arg {
    Prod(_, t, _) => t
    _ => raise @kernel.DestKO
  }
  let (arg_ctx, _) = @kernel.decompose_prod_n_decls(
    res_vars.length(),
    function_type,
  )
  let equation_id = @engine.add_suffix(function_name, "_equation")
  let functional_id = @engine.add_suffix(function_name, "_F")
  let term_id = @engine.add_suffix(function_name, "_terminate")
  let functional_ref = {
    let univs = evd.univ_entry(poly=@engine.PolyFlags::default())
    recdef_declare_fun(functional_id, IsDefinition(Definition), univs~, res)
  }
  // Refresh the global universes, now including those of _F
  let evd = @engine.EvarMap::from_env(@library.Global::env())
  let env_with_pre_rec_args = env.push_rel_context({
    decls: pre_rec_args.map(xt => @kernel.RelDecl::LocalAssum(xt.0, xt.1)),
  })
  let (relation, evuctx) = @interp.interp_constr(env_with_pre_rec_args, evd, r)
  recdef_check_relation_type(env_with_pre_rec_args, evd, relation)
  let evd = @engine.EvarMap::from_ustate(evuctx)
  let tcc_lemma_name = @engine.add_suffix(function_name, "_tcc")
  let tcc_lemma_constr : Ref[TccLemmaValue] = { val: Undefined, }
  let hook = (s : @vernac.DeclareHookS) => {
    let uctx = s.uctx
    let dref = s.dref
    match dref {
      ConstRef(cst) =>
        if cst.get_label() != term_id {
          abort("Recdef.recursive_definition: assert false")
        }
      _ => abort("Recdef.recursive_definition: assert false")
    }
    let f_ref = recdef_declare_f(function_name, IsProof(Lemma), arg_ctx, dref)
    @extraction.extraction_inline(
      true,
      @list.List([@library.qualid_of_ident(term_id)]),
    )
    // message "start second proof";
    let stop = try {
      // XXX: What is the correct way to get sign at hook time
      recdef_com_eqn(
        uctx,
        res_vars.length(),
        equation_id,
        functional_ref,
        f_ref,
        dref,
        @kernel.subst_vars([function_name], equation_lemma_type),
      )
      false
    } catch {
      e if @lib.CErrors::noncritical(e) => {
        if do_observe() {
          @lib.Feedback::msg_debug(
            @lib.str("Cannot create equation Lemma ") +
            @lib.CErrors::print(e) +
            @lib.str("."),
          )
        } else {
          @lib.user_err(
            @lib.str("Cannot create equation lemma.") +
            @lib.spc() +
            @lib.str("This may be because the function is nested-recursive."),
          )
        }
        true
      }
      e => raise e
    }
    if !stop {
      let eq_ref = @library.Nametab::locate(
        @library.qualid_of_ident(equation_id),
      )
      // OCaml evaluates the [let ... and ...] bindings right to left
      let eq_ref = recdef_dest_const(
        @engine.constr_of_monomorphic_global(@library.Global::env(), eq_ref),
      )
      let functional_ref = recdef_dest_const(
        @engine.constr_of_monomorphic_global(
          @library.Global::env(),
          functional_ref,
        ),
      )
      let f_ref = recdef_dest_const(
        @engine.constr_of_monomorphic_global(@library.Global::env(), f_ref),
      )
      generate_induction_principle(
        f_ref,
        tcc_lemma_constr,
        functional_ref,
        eq_ref,
        rec_arg_num,
        @engine.of_constr(rec_arg_type),
        @engine.nb_prod(evd, @engine.of_constr(res)),
        relation,
      )
    }
  }
  // XXX STATE Why do we need this... why is the toplevel protection not enough
  funind_purify(
    _ => {
      recdef_com_terminate(
        interactive_proof,
        tcc_lemma_name,
        tcc_lemma_constr,
        is_mes,
        functional_ref,
        @engine.of_constr(rec_arg_type),
        relation,
        rec_arg_num,
        term_id,
        using_lemmas,
        res_vars.length(),
        evd,
        @vernac.DeclareHook::make(hook),
      )
    },
    (),
  )
}

///|
/// [Constr.destConst]
fn recdef_dest_const(
  c : @kernel.Constr,
) -> (@kernel.KerPair, @kernel.Instance) raise {
  match c {
    Const(kn, u) => (kn, u)
    _ => raise @kernel.DestKO
  }
}
