// Port of plugins/funind/gen_principle.ml (+ gen_principle.mli), part 2:
// the completeness proofs ([intros_with_rewrite],
// [reflexivity_with_destruct_cases], [prove_fun_complete]), the functional
// schemes of a block ([get_funs_constant], [make_scheme]) and the
// correctness/completeness lemmas ([derive_correctness],
// [derive_inversion]).
//
// Deviations: see gen_principle.mbt.

///|
/// [thin]
fn gp_thin(l : @list.List[String]) -> @engine.Tactic[Unit] {
  @tactics.clear(l)
}

///|
/// [tauto]: Corelib's [Tauto.tauto] Ltac definition, interpreted when the
/// tactic is run.
fn gp_tauto() -> @engine.Tactic[Unit] {
  // upstream's list ["Tauto"; "Init"; "Corelib"] is innermost first (the
  // order of OCaml's DirPath.make); the port's DirPath::make takes the
  // identifiers outermost first
  let dp = ["Corelib", "Init", "Tauto"]
  let mp = @kernel.ModPath::MPfile(@kernel.DirPath::make(dp))
  let kn = @kernel.KerName::make(mp, "tauto")
  @engine.tcl_bind(@engine.tcl_unit(()), _ => {
    let body = @ltac.interp_ltac(kn)
    @ltac.eval_tactic(body)
  })
}

///|
/// [generalize_dependent_of x hyp]: generalize every hypothesis which
/// depends of [x] but [hyp].
fn generalize_dependent_of(x : String, hyp : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    @tactics.tcl_map(
      (decl : @kernel.NamedDecl) => {
        match decl {
          NLocalAssum(id, _, t) if id != hyp &&
            @engine.occur_var(g.env(), g.sigma(), x, t) =>
            @tactics.tcl_then(
              @tactics.generalize(@list.List([@engine.mk_var(id)])),
              gp_thin(@list.List([id])),
            )
          _ => @engine.tcl_unit(())
        }
      },
      g.hyps(),
    )
  })
}

///|
/// [intros_with_rewrite ()]: do the intros in each branch and treat each
/// new hypothesis (unfolding, substituting, destructing cases ...).
fn intros_with_rewrite() -> @engine.Tactic[Unit] {
  gp_observe_tac("intros_with_rewrite", intros_with_rewrite_aux())
}

///|
/// [unfold_in_concl] then [unfold_in_hyp] in every hypothesis of the
/// variable [v] (the common part of two cases of [intros_with_rewrite_aux]).
fn gp_unfold_var_everywhere(
  g : @engine.Goal,
  v : String,
) -> @list.List[@engine.Tactic[Unit]] {
  @list.List([
    @tactics.unfold_in_concl(@list.List([(AllOccurrences, EvalVarRef(v))])),
    @tactics.tcl_map(
      _id => {
        @tactics.tcl_try(
          @tactics.unfold_in_hyp(
            @list.List([(AllOccurrences, EvalVarRef(v))]),
            (v, InHyp),
          ),
        )
      },
      @proofs.pf_ids_of_hyps(g),
    ),
  ])
}

///|
/// [intros_with_rewrite_aux ()]
fn intros_with_rewrite_aux() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let eq_ind = make_eq()
    let sigma = g.sigma()
    match @engine.kind(sigma, g.concl()) {
      Prod(_, t, _t1) => {
        let default = () => {
          let id = @proofs.pf_get_new_id("y", g)
          @tactics.tcl_thenlist(
            @list.List([gp_intro(id), intros_with_rewrite()]),
          )
        }
        match @engine.kind(sigma, t) {
          App(eq, args) if @engine.eq_constr_e(sigma, eq, eq_ind) =>
            if @pretyping.is_conv(g.env(), g.sigma(), args[1], args[2]) {
              let id = @proofs.pf_get_new_id("y", g)
              @tactics.tcl_thenlist(
                @list.List([
                  gp_intro(id),
                  gp_thin(@list.List([id])),
                  intros_with_rewrite(),
                ]),
              )
            } else if @engine.is_var(sigma, args[1]) &&
              g.env().evaluable_named(@engine.dest_var(sigma, args[1])) {
              let v = @engine.dest_var(sigma, args[1])
              @tactics.tcl_thenlist(
                gp_unfold_var_everywhere(g, v).concat(
                  @list.List([intros_with_rewrite()]),
                ),
              )
            } else if @engine.is_var(sigma, args[2]) &&
              g.env().evaluable_named(@engine.dest_var(sigma, args[2])) {
              let v = @engine.dest_var(sigma, args[2])
              @tactics.tcl_thenlist(
                gp_unfold_var_everywhere(g, v).concat(
                  @list.List([intros_with_rewrite()]),
                ),
              )
            } else if @engine.is_var(sigma, args[1]) {
              let id = @proofs.pf_get_new_id("y", g)
              @tactics.tcl_thenlist(
                @list.List([
                  gp_intro(id),
                  generalize_dependent_of(@engine.dest_var(sigma, args[1]), id),
                  @tactics.tcl_try(@tactics.rewrite_lr(@engine.mk_var(id))),
                  intros_with_rewrite(),
                ]),
              )
            } else if @engine.is_var(sigma, args[2]) {
              let id = @proofs.pf_get_new_id("y", g)
              @tactics.tcl_thenlist(
                @list.List([
                  gp_intro(id),
                  generalize_dependent_of(@engine.dest_var(sigma, args[2]), id),
                  @tactics.tcl_try(@tactics.rewrite_rl(@engine.mk_var(id))),
                  intros_with_rewrite(),
                ]),
              )
            } else {
              let id = @proofs.pf_get_new_id("y", g)
              @tactics.tcl_thenlist(
                @list.List([
                  gp_intro(id),
                  @tactics.tcl_try(@tactics.rewrite_lr(@engine.mk_var(id))),
                  intros_with_rewrite(),
                ]),
              )
            }
          Ind(_) => {
            let false_ = @engine.of_constr(
              @engine.constr_of_monomorphic_global(
                @library.Global::env(),
                @library.lib_ref("core.False.type"),
              ),
            )
            if @engine.eq_constr_e(sigma, t, false_) {
              gp_tauto()
            } else {
              default()
            }
          }
          Case(_, _, _, _, _, v, _) =>
            @tactics.tcl_thenlist(
              @list.List([@tactics.simplest_case(v), intros_with_rewrite()]),
            )
          LetIn(_) =>
            @tactics.tcl_thenlist(
              @list.List([gp_cbv_no_delta(), intros_with_rewrite()]),
            )
          _ => default()
        }
      }
      LetIn(_) =>
        @tactics.tcl_thenlist(
          @list.List([gp_cbv_no_delta(), intros_with_rewrite()]),
        )
      _ => @engine.tcl_unit(())
    }
  })
}

///|
/// [reflexivity_with_destruct_cases ()]
fn reflexivity_with_destruct_cases() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let destruct_case = () => {
      try {
        let (_, args) = @engine.dest_app(g.sigma(), g.concl())
        match @engine.kind(g.sigma(), gp_array_get(args, 2)) {
          Case(_, _, _, _, _, v, _) =>
            @tactics.tcl_thenlist(
              @list.List([
                @tactics.simplest_case(v),
                @tactics.intros(),
                gp_observe_tac(
                  "reflexivity_with_destruct_cases",
                  reflexivity_with_destruct_cases(),
                ),
              ]),
            )
          _ => @tactics.reflexivity()
        }
      } catch {
        e if @lib.CErrors::noncritical(e) => @tactics.reflexivity()
        e => raise e
      }
    }
    let eq_ind = make_eq()
    let my_inj_flags = Some(@tactics.InjFlags::{
      keep_proof_equalities: false,
      injection_pattern_l2r_order: false,
      // probably does not matter; except maybe with dependent hyps
    })
    let discr_inject = @tactics.on_all_hyps_and_concl(sc => {
      match sc {
        None => @engine.tcl_unit(())
        Some(id) =>
          @engine.Goal::enter(g => {
            match @engine.kind(g.sigma(), @proofs.pf_get_hyp_typ(id, g)) {
              App(eq, [_, _t1, _t2]) if @engine.eq_constr_e(
                  g.sigma(),
                  eq,
                  eq_ind,
                ) =>
                @tactics.tcl_first(
                  @list.List([
                    @tactics.discr_hyp(id),
                    @tactics.tcl_thenlist(
                      @list.List([
                        @tactics.inj_hyp(
                          my_inj_flags,
                          injection_in_context=false,
                          None,
                          id,
                        ),
                        gp_thin(@list.List([id])),
                        intros_with_rewrite(),
                      ]),
                    ),
                    @engine.tcl_unit(()),
                  ]),
                )
              _ => @engine.tcl_unit(())
            }
          })
      }
    })
    @tactics.tcl_first(
      @list.List([
        gp_observe_tac(
          "reflexivity_with_destruct_cases : reflexivity",
          @tactics.reflexivity(),
        ),
        gp_observe_tac(
          "reflexivity_with_destruct_cases : destruct_case",
          destruct_case(),
        ),
        // We reach this point ONLY if the same value is matched (at least)
        // two times along binding path. In this case, either we have a
        // discriminable hypothesis and we are done, either at least an
        // injectable one and we do the injection before continuing
        gp_observe_tac(
          "reflexivity_with_destruct_cases : others",
          @tactics.tcl_then(
            @tactics.tcl_progress(discr_inject),
            reflexivity_with_destruct_cases(),
          ),
        ),
      ]),
    )
  })
}

///|
/// [prove_fun_complete funcs graphs schemes lemmas_types_infos i]: the
/// tactic used to prove the completeness lemma of the [i]th function. The
/// lemma (generated by [generate_type], in zeta normal form) is
/// [forall (x_1:t_1)...(x_n:t_n), forall res, graph x_1...x_n res ->
/// res = f x_1...x_n]; the proof introduces up to
/// [H:graph x_1...x_n res], does [elim H] using [schemes.(i)], and in each
/// branch introduces the new hypotheses (substituting, rewriting or
/// destructing them); the conclusion is then a reflexive equality.
fn prove_fun_complete(
  funcs : Array[@kernel.Constr],
  graphs : Array[@kernel.OneInductiveBody],
  schemes : Array[@kernel.Constr],
  lemmas_types_infos : Array[
    (@kernel.Constr, (@list.List[@kernel.RelDecl], @kernel.Constr)),
  ],
  i : Int32,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    // We compute the types of the different mutually recursive lemmas in
    // zeta normal form
    let lemmas = lemmas_types_infos.map(info => {
      let (_, (ctxt, concl)) = info
      @pretyping.nf_zeta(
        g.env(),
        g.sigma(),
        @engine.it_mk_lambda_or_letin_e(concl, gp_rel(ctxt)),
      )
    })
    // We get the constant and the principle corresponding to this lemma
    let f = funcs[i]
    let graph_principle = @pretyping.nf_zeta(
      g.env(),
      g.sigma(),
      @engine.of_constr(schemes[i]),
    )
    @tactics.tcl_typeofthen(graph_principle, (sigma, princ_type) => {
      let princ_infos = @tactics.compute_elim_sig(sigma, princ_type)
      // Then we get the number of argument of the function and compute a
      // fresh name for each of them
      let nb_fun_args = @engine.nb_prod(sigma, g.concl()) - 2
      let args_names = generate_fresh_id("x", @list.List([]), nb_fun_args)
      let ids = args_names.concat(@proofs.pf_ids_of_hyps(g))
      // and fresh names for res H and the principle (cf bug bug #1174)
      let (res, hres, graph_principle_id) = match
        generate_fresh_id("z", ids, 3) {
        More(res, tail=More(hres, tail=More(graph_principle_id, tail=Empty))) =>
          (res, hres, graph_principle_id)
        _ => abort("Gen_principle.prove_fun_complete: assert false")
      }
      let ids = ids.prepend(graph_principle_id).prepend(hres).prepend(res)
      // we also compute fresh names for each hyptohesis of each branch of
      // the principle
      let branches = princ_infos.branches.decls.rev()
      let intro_pats = branches.map(decl => {
        generate_fresh_id("y", ids, @engine.nb_prod(g.sigma(), decl.get_type())).map(id =>
            id,
        )
      })
      // We will need to change the function by its body using [f_equation]
      // if it is recursive (that is the graph is infinite or unfold if the
      // graph is finite
      let rewrite_tac = (j : Int32, ids : @list.List[String]) => {
        let graph_def = gp_array_get(graphs, j)
        let infos = match
          find_function_infos(@engine.dest_const(g.sigma(), funcs[j]).0) {
          None => @lib.user_err(@lib.str("No graph found"))
          Some(infos) => infos
        }
        if infos.is_general || @pretyping.mis_is_recursive(graph_def) {
          let eq_lemma = match infos.equation_lemma {
            None => @lib.anomaly(@lib.str("Cannot find equation lemma."))
            Some(lemma) => lemma
          }
          @tactics.tcl_thenlist(
            @list.List([
              @tactics.tcl_map(gp_intro, ids),
              @tactics.rewrite_lr(@kernel.mk_const(eq_lemma)),
              // Don't forget to zeta normlize the term since the principles
              // have been zeta-normalized
              gp_cbv_no_delta(),
              @tactics.generalize(ids.map(@engine.mk_var)),
              gp_thin(ids),
            ]),
          )
        } else {
          @tactics.unfold_in_concl(
            @list.List([
              (AllOccurrences, EvalConstRef(@engine.dest_const(g.sigma(), f).0)),
            ]),
          )
        }
      }
      // The proof of each branche itself
      let ind_number = Ref(0)
      let min_constr_number = Ref(0)
      let prove_branch = (i : Int32, this_branche_ids : @list.List[String]) => {
        // we fist compute the inductive corresponding to the branch
        let this_ind_number = {
          let constructor_num = i - min_constr_number.val
          let length = gp_array_get(graphs, ind_number.val).mind_consnames.length()
          if constructor_num <= length {
            ind_number.val
          } else {
            ind_number.val += 1
            min_constr_number.val = min_constr_number.val + length
            ind_number.val
          }
        }
        @tactics.tcl_thenlist(
          @list.List([
            // we expand the definition of the function
            gp_observe_tac(
              "rewrite_tac",
              rewrite_tac(this_ind_number, this_branche_ids),
            ),
            // introduce hypothesis with some rewrite
            gp_observe_tac("intros_with_rewrite (all)", intros_with_rewrite()),
            // The proof is (almost) complete
            gp_observe_tac("reflexivity", reflexivity_with_destruct_cases()),
          ]),
        )
      }
      let params_names = gp_list_chop(princ_infos.nparams, args_names).0
      let params = params_names.map(@engine.mk_var)
      let branch_tacs = intro_pats.mapi((i0, pat) => {
        gp_observe_tac("prove_branch", prove_branch(i0 + 1, pat))
      })
      @tactics.tcl_thenlist(
        @list.List([
          @tactics.tcl_map(gp_intro, args_names.concat(@list.List([res, hres]))),
          gp_observe_tac(
            "h_generalize",
            @tactics.generalize(
              @list.List([
                @kernel.mk_app(
                  @engine.applist(graph_principle, params),
                  lemmas.map(c => @engine.applist(c, params)),
                ),
              ]),
            ),
          ),
          gp_intro(graph_principle_id),
          gp_observe_tac(
            "",
            @tactics.tcl_thens(
              gp_observe_tac(
                "elim",
                @tactics.elim(
                  false,
                  None,
                  (@engine.mk_var(hres), NoBindings),
                  Some((@engine.mk_var(graph_principle_id), NoBindings)),
                ),
              ),
              branch_tacs,
            ),
          ),
        ]),
      )
    })
  })
}

///|
/// [exception No_graph_found]: can be thrown by [build_scheme] and
/// [build_case_scheme].
pub suberror NoGraphFound

///|
/// [exception Not_Rec] (local to [get_funs_constant])
priv suberror GpNotRec

///|
/// [get_funs_constant mp const]: the constants of the mutual block of the
/// function [const] (with their index in the block).
fn get_funs_constant(
  mp : @kernel.ModPath,
  const_ : @kernel.KerPair,
) -> Array[(@kernel.KerPair, Int32)] raise {
  let get_funs_constant = (const_ : @kernel.KerPair, e : @kernel.Constr) => {
    match gp_strip_lam(e) {
      Fix({ decl: { names: na, .. }, .. }) =>
        na.mapi((i, na) => {
          match na.name {
            Name(id) => {
              let const_ = @kernel.KerPair::make2(mp, id)
              (const_, i)
            }
            Anonymous => @lib.anomaly(@lib.str("Anonymous fix."))
          }
        })
      _ => [(const_, 0)]
    }
  }
  let find_constant_body = (const_ : @kernel.KerPair) => {
    let env = @library.Global::env()
    let body = env.lookup_constant(const_)
    match body.const_body {
      Def(body) => {
        let body = @pretyping.cbv_norm_flags(
          @kernel.mkflags([@kernel.fZETA]),
          strong=true,
          env,
          @engine.EvarMap::from_env(env),
          @engine.of_constr(body),
        )
        let body = @engine.Unsafe::to_constr(body)
        body
      }
      Undef(_) | OpaqueDef(_) | Primitive(_) | Symbol(_) =>
        @lib.user_err(@lib.str("Cannot define a principle over an axiom "))
    }
  }
  let f = find_constant_body(const_)
  let l_const = get_funs_constant(const_, f)
  // We need to check that all the functions found are in the same block to
  // prevent Reset strange thing
  let l_bodies = @list.List(l_const.map(p => p.0)).map(find_constant_body)
  let (l_params, _l_fixes) = l_bodies.map(@kernel.decompose_lambda).unzip()
  // all the parameters must be equal
  let _check_params = {
    let first_params = gp_list_hd(l_params)
    l_params.each(params => {
      if !gp_list_equal(
          (
            p1 : (@kernel.BinderAnnot, @kernel.Constr),
            p2 : (@kernel.BinderAnnot, @kernel.Constr),
          ) => p1.0 == p2.0 && @kernel.eq_constr(p1.1, p2.1),
          first_params,
          params,
        ) {
        @lib.user_err(@lib.str("Not a mutal recursive block"))
      }
    })
  }
  // The bodies has to be very similar
  let _check_bodies = try {
    let extract_info = (is_first : Bool, body : @kernel.Constr) => {
      match body {
        Fix({ recindxs: idxs, decl: { names: na, types: ta, bodies: ca, }, .. }) =>
          (idxs, na, ta, ca)
        _ =>
          if is_first && l_bodies.length() == 1 {
            raise GpNotRec
          } else {
            @lib.user_err(@lib.str("Not a mutal recursive block"))
          }
      }
    }
    let first_infos = extract_info(true, gp_list_hd(l_bodies))
    let check = (body : @kernel.Constr) => {
      // Hope this is correct
      let eq_infos = (
        i1 : (
          Array[Int32],
          Array[@kernel.BinderAnnot],
          Array[@kernel.Constr],
          Array[@kernel.Constr],
        ),
        i2 : (
          Array[Int32],
          Array[@kernel.BinderAnnot],
          Array[@kernel.Constr],
          Array[@kernel.Constr],
        ),
      ) => {
        let (ia1, na1, ta1, ca1) = i1
        let (ia2, na2, ta2, ca2) = i2
        gp_array_equal((a, b) => a == b, ia1, ia2) &&
        gp_array_equal((a, b) => a == b, na1, na2) &&
        gp_array_equal(@kernel.eq_constr, ta1, ta2) &&
        gp_array_equal(@kernel.eq_constr, ca1, ca2)
      }
      if !eq_infos(first_infos, extract_info(false, body)) {
        @lib.user_err(@lib.str("Not a mutal recursive block"))
      }
    }
    l_bodies.each(check)
  } catch {
    GpNotRec => ()
    e => raise e
  }
  l_const
}

///|
/// [exception Found_type of int] (local to [make_scheme])
priv suberror GpFoundType {
  GpFoundType(Int32)
}

///|
/// [make_scheme evd fas]: the functional induction principles of the
/// functions [fas], with their opacity.
fn make_scheme(
  evd : Ref[@engine.EvarMap],
  fas : @list.List[((@kernel.KerPair, @kernel.Instance), @engine.QualityOrSet)],
) -> @list.List[
  (
    @kernel.Constr,
    @kernel.Constr,
    (@engine.UniversesEntry, @engine.UniverseBinders),
    @vernac.OpacityFlag,
  ),
] raise {
  let env = @library.Global::env()
  let funs = fas.map(p => p.0)
  let first_fun = gp_list_hd(funs)
  let funs_mp = first_fun.0.canonical.get_modpath()
  let first_fun_kn = match find_function_infos(first_fun.0) {
    None => raise NoGraphFound
    Some(finfos) => finfos.graph_ind.mind
  }
  let this_block_funs_indexes = get_funs_constant(funs_mp, first_fun.0)
  let this_block_funs = this_block_funs_indexes.map(p => (p.0, first_fun.1))
  let funs_indexes = {
    let this_block_funs_indexes = @list.List(this_block_funs_indexes)
    let eq = (c1 : @kernel.KerPair, c2 : @kernel.KerPair) => c1 == c2
    funs.map(cst => gp_assoc_f(eq, cst.0, this_block_funs_indexes))
  }
  let ind_list = funs_indexes.map(idx => {
    let ind = @kernel.Inductive::{ mind: first_fun_kn, idx, }
    (ind, true, @engine.ESorts::prop())
  })
  let (sigma, schemes) = @pretyping.build_mutual_induction_scheme(
    env,
    evd.val,
    ind_list,
    first_fun.1,
  )
  evd.val = sigma
  let l_schemes = schemes.map(c => {
    @engine.Unsafe::to_constr(@pretyping.get_type_of(env, sigma, c))
  })
  let i = Ref(-1)
  let sorts = fas.rev_map(p => {
    let (sigma, fs) = evd.val.fresh_sort_in_quality(p.1)
    evd.val = sigma
    fs
  })
  // We create the first principle by tactic
  let (first_type, other_princ_types) = match l_schemes {
    More(s, tail=l_schemes) => (s, l_schemes)
    _ => abort("Gen_principle.make_scheme: assert false")
  }
  let opaque_ : @vernac.OpacityFlag = {
    let finfos = match find_function_infos(first_fun.0) {
      None => raise @clib.NotFound
      Some(finfos) => finfos
    }
    match finfos.equation_lemma {
      None => Transparent // non recursive definition
      Some(equation) =>
        if @kernel.is_opaque(@library.Global::lookup_constant(equation)) {
          Opaque
        } else {
          Transparent
        }
    }
  }
  let fnames = funs.map(p => p.0).to_array()
  let (body, typ, univs, _hook, sigma0) = build_functional_principle(
    @library.Global::env(),
    evd.val,
    first_type,
    sorts.to_array(),
    this_block_funs,
    0,
    (all_funs, nparams) => {
      prove_princ_for_struct(evd, false, 0, fnames, all_funs, nparams)
    },
    (_, _) => (),
  ) catch {
    e if @lib.CErrors::noncritical(e) => raise DefiningPrinciple(e)
    e => raise e
  }
  evd.val = sigma0
  i.val += 1
  // The others are just deduced
  if other_princ_types.is_empty() {
    @list.List([(body, typ, univs, opaque_)])
  } else {
    let other_fun_princ_types = {
      let funs = this_block_funs.map(f => {
        @engine.to_constr(sigma, @engine.mk_const_u(f.0, f.1))
      })
      let sorts = sorts.to_array()
      let sorts = sorts.map(s => @engine.ESorts::kind(sigma, s))
      other_princ_types.map(t => {
        compute_new_princ_type_from_rel(@library.Global::env(), funs, sorts, t)
      })
    }
    let first_princ_body = body
    let (ctxt, fix) = gp_decompose_lambda_decls(first_princ_body)
    // the principle has for forall ...., fix .
    let (idxs, decl) = match fix {
      Fix({ recindxs, decl, .. }) => (recindxs, decl)
      _ => raise @kernel.DestKO
    }
    let ta = decl.types
    let other_result = other_fun_princ_types.map(scheme_type => {
      // we can now compute the other principles
      i.val += 1
      observe(() => @printing.pr_lconstr_env(env, sigma, scheme_type))
      let type_concl = gp_strip_prod_decls(scheme_type)
      let applied_f = gp_list_hd(gp_decompose_app_list(type_concl).1.rev())
      let f = @kernel.decompose_app(applied_f).0
      try {
        // we search the number of the function in the fix block (name of
        // the function)
        ta.eachi((j, t) => {
          let t = gp_strip_prod_decls(t)
          let applied_g = gp_list_hd(gp_decompose_app_list(t).1.rev())
          let g = @kernel.decompose_app(applied_g).0
          if @kernel.eq_constr(f, g) {
            raise GpFoundType(j)
          }
          observe(() => {
            let pg = @printing.pr_lconstr_env(env, sigma, g)
            let pf = @printing.pr_lconstr_env(env, sigma, f)
            pf + @lib.str(" <> ") + pg
          })
        })
        // If we reach this point, the two principle are not mutually
        // recursive. We fall back to the previous method
        let fun_num = i.val
        let (body, typ, univs, _hook, sigma0) = build_functional_principle(
          @library.Global::env(),
          evd.val,
          gp_list_nth(other_princ_types, i.val - 1),
          sorts.to_array(),
          this_block_funs,
          i.val,
          (all_funs, nparams) => {
            prove_princ_for_struct(
              evd, false, fun_num, fnames, all_funs, nparams,
            )
          },
          (_, _) => (),
        )
        evd.val = sigma0
        (body, typ, univs, opaque_)
      } catch {
        GpFoundType(i) => {
          let princ_body = @kernel.it_mk_lambda_or_letin(
            @engine.mk_fix(@kernel.Fixpoint::{ recindxs: idxs, index: i, decl, }),
            ctxt,
          )
          (princ_body, scheme_type, univs, opaque_)
        }
        e => raise e
      }
    })
    other_result.prepend((body, typ, univs, opaque_))
  }
}

///|
/// [demote_declared_univs sigma]
fn demote_declared_univs(sigma : @engine.EvarMap) -> @engine.EvarMap raise {
  let univs = sigma.universe_context_set().levels
  let declared = match
    @library.Global::env().universes().check_declared_universes(univs) {
    Ok(_) => univs
    Err(undeclared) => univs.difference(undeclared)
  }
  sigma.set_ustate(
    sigma
    .ustate()
    .demote_global_univs(@kernel.ContextSet::{
      levels: declared,
      constraints: @sorted_set.SortedSet::empty(),
    }),
  )
}

///|
/// [derive_correctness funs graphs]: creates the correctness and
/// completeness lemmas for each function in [funs] w.r.t. [graphs].
fn derive_correctness(
  funs : @list.List[(@kernel.KerPair, @kernel.Instance)],
  graphs : @list.List[@kernel.Inductive],
) -> Unit raise {
  guard !funs.is_empty() else {
    abort("Gen_principle.derive_correctness: assertion failed")
  }
  guard !graphs.is_empty() else {
    abort("Gen_principle.derive_correctness: assertion failed")
  }
  let funs = funs.to_array()
  let graphs = graphs.to_array()
  let funs_constr = funs.map(f => @engine.mk_const_u(f.0, f.1))
  // XXX STATE Why do we need this... why is the toplevel protection not
  // enough
  funind_purify(
    _ => {
      let env = @library.Global::env()
      let evd = Ref(@engine.EvarMap::from_env(env))
      let graphs_constr = graphs.map(@kernel.mk_ind)
      let lemmas_types_infos = gp_array_map2_i(
        (i, f_constr, graph) => {
          let (type_of_lemma_ctxt, type_of_lemma_concl, graph) = generate_type(
            env, evd, false, f_constr, graph,
          )
          let type_info = (type_of_lemma_ctxt, type_of_lemma_concl)
          graphs_constr[i] = graph
          let type_of_lemma = @engine.it_mk_prod_or_letin_e(
            type_of_lemma_concl,
            gp_rel(type_of_lemma_ctxt),
          )
          let (sigma, _) = @pretyping.type_of(env, evd.val, type_of_lemma)
          evd.val = sigma
          let type_of_lemma = @pretyping.nf_zeta(env, evd.val, type_of_lemma)
          observe(() => {
            @lib.str("type_of_lemma := ") +
            @printing.pr_leconstr_env(env, evd.val, type_of_lemma)
          })
          (type_of_lemma, type_info)
        },
        funs_constr,
        graphs_constr,
      )
      let schemes = try {
        // The functional induction schemes are computed and not saved if
        // there is more that one function if the block contains only one
        // function we can safely reuse [f_rect]
        if funs_constr.length() != 1 {
          raise @clib.NotFound
        }
        [find_induction_principle(env, evd, funs_constr[0])]
      } catch {
        e if @lib.Loc::strip(e) is @clib.NotFound =>
          make_scheme(
            evd,
            @list.List(funs).map(c => (c, @engine.quality_or_set_qtype)),
          )
          .map(bt => {
            let (body, typ, _opaque, _univs) = bt
            (@engine.of_constr(body), @engine.of_constr(typ))
          })
          .to_array()
        e => raise e
      }
      let proving_evd = evd.val
      let proving_tac = (i : Int32) => {
        prove_fun_correct(
          proving_evd, graphs_constr, schemes, lemmas_types_infos, i,
        )
      }
      funs.eachi((i, f_as_constant) => {
        let f_id = f_as_constant.0.get_label()
        // The next call to mk_correct_id is valid since we are constructing
        // the lemma. Ensures by: obvious
        let lem_id = mk_correct_id(f_id)
        let (typ, _) = lemmas_types_infos[i]
        let info = @vernac.DeclareInfo::make()
        let cinfo = @vernac.CInfo::make(name=lem_id, typ~)
        let lemma = @vernac.DeclareProof::start(cinfo~, info~, evd.val)
        let lemma = @vernac.DeclareProof::by(
            @library.Global::env(),
            proving_tac(i),
            lemma,
          ).0
        let _ : @list.List[@kernel.GlobRef] = @vernac.DeclareProof::save_regular(
          proof=lemma,
          opaque_=Transparent,
          idopt=None,
        )
        evd.val = demote_declared_univs(evd.val)
        let finfo = match find_function_infos(f_as_constant.0) {
          None => raise @clib.NotFound
          Some(finfo) => finfo
        }
        let (_, lem_cst_constr) = evd.val.fresh_global(
          @library.Global::env(),
          gp_option_get(
            @interp.locate_reference(@library.qualid_of_ident(lem_id)),
          ),
        )
        let (lem_cst, _) = @engine.dest_const(evd.val, lem_cst_constr)
        update_function({ ..finfo, correctness_lemma: Some(lem_cst), })
      })
      let env = @library.Global::env()
      let lemmas_types_infos = gp_array_map2_i(
        (i, f_constr, graph) => {
          let (type_of_lemma_ctxt, type_of_lemma_concl, graph) = generate_type(
            env, evd, true, f_constr, graph,
          )
          let type_info = (type_of_lemma_ctxt, type_of_lemma_concl)
          graphs_constr[i] = graph
          let type_of_lemma = @engine.it_mk_prod_or_letin_e(
            type_of_lemma_concl,
            gp_rel(type_of_lemma_ctxt),
          )
          let type_of_lemma = @pretyping.nf_zeta(env, evd.val, type_of_lemma)
          observe(() => {
            @lib.str("type_of_lemma := ") +
            @printing.pr_leconstr_env(env, evd.val, type_of_lemma)
          })
          (type_of_lemma, type_info)
        },
        funs_constr,
        graphs_constr,
      )
      let (graph_ind, u) = @engine.dest_ind(evd.val, graphs_constr[0])
      let kn = graph_ind.mind
      let (mib, _mip) = @kernel.lookup_mind_specif(env, graph_ind)
      let (sigma, scheme) = {
        let (sigma, inds) = @clib.CArray::fold_left_map_i(
          (i, sigma : @engine.EvarMap, _) => {
            let (sigma, s) = sigma.fresh_sort_in_quality(
              rigid=UnivRigid,
              @engine.quality_or_set_qtype,
            )
            (sigma, (@kernel.Inductive::{ mind: kn, idx: i, }, true, s))
          },
          evd.val,
          mib.mind_packets,
        )
        @pretyping.build_mutual_induction_scheme(
          env,
          sigma,
          @list.List(inds),
          u,
        )
      }
      let schemes = scheme.map(@engine.Unsafe::to_constr).to_array()
      let proving_tac = (i : Int32) => {
        prove_fun_complete(
          funs_constr,
          mib.mind_packets,
          schemes,
          lemmas_types_infos,
          i,
        )
      }
      let sigma = Ref(sigma)
      funs.eachi((i, f_as_constant) => {
        let f_id = f_as_constant.0.get_label()
        // The next call to mk_complete_id is valid since we are
        // constructing the lemma. Ensures by: obvious
        let lem_id = mk_complete_id(f_id)
        let info = @vernac.DeclareInfo::make()
        let cinfo = @vernac.CInfo::make(
          name=lem_id,
          typ=lemmas_types_infos[i].0,
        )
        let lemma = @vernac.DeclareProof::start(cinfo~, sigma.val, info~)
        let lemma = @vernac.DeclareProof::by(
            @library.Global::env(),
            gp_observe_tac("prove completeness (" + f_id + ")", proving_tac(i)),
            lemma,
          ).0
        let _ : @list.List[@kernel.GlobRef] = @vernac.DeclareProof::save_regular(
          proof=lemma,
          opaque_=Transparent,
          idopt=None,
        )
        sigma.val = demote_declared_univs(sigma.val)
        let finfo = match find_function_infos(f_as_constant.0) {
          None => raise @clib.NotFound
          Some(finfo) => finfo
        }
        let (_, lem_cst_constr) = evd.val.fresh_global(
          @library.Global::env(),
          gp_option_get(
            @interp.locate_reference(@library.qualid_of_ident(lem_id)),
          ),
        )
        let (lem_cst, _) = @engine.dest_const(evd.val, lem_cst_constr)
        update_function({ ..finfo, completeness_lemma: Some(lem_cst), })
      })
    },
    (),
  )
}

///|
/// [warn_funind_cannot_build_inversion]
let warn_funind_cannot_build_inversion : @lib.WarnMsg[Error] = @lib.CWarnings::create(
  name="funind-cannot-build-inversion",
  category=@lib.CoreCategories::funind(),
  e1 => {
    @lib.strbrk("Cannot build inversion information") +
    (if do_observe() {
      @lib.fnl() + @lib.CErrors::print(e1)
    } else {
      @lib.mt()
    })
  },
)

///|
/// [derive_inversion env fix_names]
fn derive_inversion(
  env : @kernel.Env,
  fix_names : @list.List[String],
) -> Unit raise {
  try {
    let evd1 = @engine.EvarMap::from_env(env)
    // we first transform the fix_names identifier into their corresponding
    // constant
    let (evd1, fix_names_as_constant) = fix_names
      .rev()
      .fold(init=(evd1, @list.List([])), (acc, id) => {
        let (evd, l) : (
          @engine.EvarMap,
          @list.List[(@kernel.KerPair, @kernel.Instance)],
        ) = acc
        let (evd, c) = evd.fresh_global(
          env,
          gp_option_get(@interp.locate_reference(@library.qualid_of_ident(id))),
        )
        (evd, l.prepend(@engine.dest_const(evd, c)))
      })
    // Then we check that the graphs have been defined. If one of the graphs
    // haven't been defined we do nothing
    fix_names_as_constant.each(c => ignore(find_function_infos(c.0)))
    try {
      let (_evd, lind) = fix_names
        .rev()
        .fold(init=(evd1, @list.List([])), (acc, id) => {
          let (evd, l) : (@engine.EvarMap, @list.List[@kernel.Inductive]) = acc
          let (evd, id) = evd.fresh_global(
            env,
            gp_option_get(
              @interp.locate_reference(@library.qualid_of_ident(mk_rel_id(id))),
            ),
          )
          (evd, l.prepend(@engine.dest_ind(evd, id).0))
        })
      derive_correctness(fix_names_as_constant, lind)
    } catch {
      e if @lib.CErrors::noncritical(e) =>
        warn_funind_cannot_build_inversion.warn(e)
      e => raise e
    }
  } catch {
    e if @lib.CErrors::noncritical(e) =>
      warn_funind_cannot_build_inversion.warn(e)
    e => raise e
  }
}
