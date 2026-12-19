// Port of plugins/funind/functional_principles_proofs.ml (+ .mli), second
// part: the proofs of the principles of structural functions
// ([prove_princ_for_struct]) and of general functions
// ([prove_principle_for_gen]). The deviations are listed in
// functional_principles_proofs.mbt.

// Proof of principles from structural functions

///|
/// [type static_fix_info]
priv struct FppStaticFixInfo {
  idx : Int32
  name : String
  types : @kernel.Constr
  nb_realargs : Int32
  body_with_param : @kernel.Constr
  num_in_block : Int32
}

///|
/// [prove_rec_hyp_for_struct fix_info eq_hyps]
fn fpp_prove_rec_hyp_for_struct(
  fix_info : FppStaticFixInfo,
  eq_hyps : @list.List[String],
) -> @engine.Tactic[Unit] {
  @tactics.tcl_then(
    fpp_rewrite_until_var(fix_info.idx, eq_hyps),
    @engine.Goal::enter(g => {
      let (_, pte_args) = @engine.dest_app(g.sigma(), g.concl())
      let rec_hyp_proof = @engine.mk_app_e(
        @engine.mk_var(fix_info.name),
        array_get_start(pte_args),
      )
      @tactics.exact_check(rec_hyp_proof)
    }),
  )
}

///|
/// [prove_rec_hyp fix_info]
fn fpp_prove_rec_hyp(fix_info : FppStaticFixInfo) -> FppPteInfo {
  {
    proving_tac: eq_hyps => fpp_prove_rec_hyp_for_struct(fix_info, eq_hyps),
    is_valid: _ => true,
  }
}

///|
/// [generalize_non_dep hyp]
fn fpp_generalize_non_dep(hyp : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    //   observe (str "rec id := " ++ Ppconstr.pr_id hyp);
    let hyps = @list.List([hyp])
    let env = g.env()
    let sigma = g.sigma()
    let hyp_typ = @proofs.pf_get_hyp_typ(hyp, g)
    let (to_revert, _) = env.fold_named_context_reverse(
      (
        acc : (@list.List[String], @list.List[@kernel.NamedDecl]),
        decl : @kernel.NamedDecl,
      ) => {
        let (clear, keep) = acc
        let decl = decl
        let hyp = decl.id()
        if hyps.contains(hyp) ||
          keep.any(d => @engine.occur_var_in_decl(env, sigma, hyp, d)) ||
          @engine.occur_var(env, sigma, hyp, hyp_typ) ||
          @engine.is_section_variable_env(env, hyp) {
          // should be dangerous
          (clear, @list.cons(decl, keep))
        } else {
          (@list.cons(hyp, clear), keep)
        }
      },
      init=(@list.List([]), @list.List([])),
    )
    //   observe (str "to_revert := " ++ prlist_with_sep spc Ppconstr.pr_id to_revert);
    @tactics.tcl_then(
      // observe_tac "h_generalize"
      @tactics.generalize(to_revert.map(@engine.mk_var)),
      // observe_tac "thin"
      @tactics.clear(to_revert),
    )
  })
}

///|
/// [id_of_decl = RelDecl.get_name %> Nameops.Name.get_id]
fn fpp_id_of_decl(decl : @kernel.RelDecl) -> String raise {
  @engine.name_get_id(decl.name())
}

///|
/// [var_of_decl = id_of_decl %> mkVar]
fn fpp_var_of_decl(decl : @kernel.RelDecl) -> @kernel.Constr raise {
  @engine.mk_var(fpp_id_of_decl(decl))
}

///|
/// [revert idl]
fn fpp_revert(idl : @list.List[String]) -> @engine.Tactic[Unit] {
  @tactics.tcl_then(
    @tactics.generalize(idl.map(@engine.mk_var)),
    @tactics.clear(idl),
  )
}

///|
/// [generate_equation_lemma env evd fnames f fun_num nb_params nb_args
///  rec_args_num]
fn fpp_generate_equation_lemma(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  fnames : Array[@kernel.Constr],
  f : @kernel.Constr,
  _fun_num : Int32,
  nb_params : Int32,
  nb_args : Int32,
  rec_args_num : Int32,
) -> @engine.EvarMap raise {
  //   observe (str "nb_args := " ++ str (string_of_int nb_args));
  //   observe (str "nb_params := " ++ str (string_of_int nb_params));
  //   observe (str "rec_args_num := " ++ str (string_of_int (rec_args_num + 1) ));
  let f_def = env.lookup_constant(@engine.dest_const(evd, f).0)
  let eq_lhs = @engine.mk_app_e(
    f,
    Array::makei(nb_params + nb_args, i => {
      @engine.mk_rel(nb_params + nb_args - i)
    }),
  )
  let f_body = match f_def.const_body {
    Def(d) => d
    OpaqueDef(_) | Primitive(_) | Symbol(_) | Undef(_) =>
      @lib.user_err(@lib.str("Definition without a body"))
  }
  let f_body = @engine.of_constr(f_body)
  let (params, f_body_with_params) = decompose_lambda_n(evd, nb_params, f_body)
  let fix_ = @engine.dest_fix(evd, f_body_with_params)
  let num = fix_.index
  let bodies = fix_.decl.bodies
  let fnames_with_params = {
    let params = Array::makei(nb_params, i => @engine.mk_rel(nb_params - i))
    let fnames = fnames.map(f => @engine.mk_app_e(f, params)).rev()
    fnames
  }
  //   observe (str "fnames_with_params " ++ prlist_with_sep fnl pr_lconstr fnames_with_params);
  //   observe (str "body " ++ pr_lconstr bodies.(num));
  let f_body_with_params_and_other_fun = @engine.Vars::substl(
    fnames_with_params,
    fpp_aget(bodies, num),
  )
  //   observe (str "f_body_with_params_and_other_fun " ++  pr_lconstr f_body_with_params_and_other_fun);
  let eq_rhs = @pretyping.nf_betaiotazeta(
    env,
    evd,
    @engine.mk_app_e(
      compose_lam(params, f_body_with_params_and_other_fun),
      Array::makei(nb_params + nb_args, i => {
        @engine.mk_rel(nb_params + nb_args - i)
      }),
    ),
  )
  //   observe (str "eq_rhs " ++  pr_lconstr eq_rhs);
  let ((type_ctxt, type_of_f), evd) = {
    let (evd, t) = @pretyping.type_of(refresh=true, env, evd, f)
    (@engine.decompose_prod_n_decls_e(evd, nb_params + nb_args, t), evd)
  }
  let eqn = @engine.mk_app_e(eq(), [type_of_f, eq_lhs, eq_rhs])
  let lemma_type = @engine.it_mk_prod_or_letin_e(eqn, type_ctxt)
  // Pp.msgnl (str "lemma type " ++ Printer.pr_lconstr lemma_type ++ fnl () ++ str "f_body " ++ Printer.pr_lconstr f_body);
  let f_id = @engine.dest_const(evd, f).0.get_label()
  let prove_replacement = @tactics.tcl_thenlist(
    @list.List([
      @tactics.tcl_do(nb_params + rec_args_num + 1, @tactics.intro()),
      fpp_observe_tac(
        "",
        @tactics.on_nth_hyp_id(1, rec_id => {
          @tactics.tcl_thenlist(
            @list.List([
              fpp_observe_tac(
                "generalize_non_dep in generate_equation_lemma",
                fpp_generalize_non_dep(rec_id),
              ),
              fpp_observe_tac(
                "h_case",
                @tactics.simplest_case(@engine.mk_var(rec_id)),
              ),
              @tactics.intros_reflexivity(),
            ]),
          )
        }),
      ),
    ]),
  )
  // The next call to mk_equation_id is valid since we are
  // constructing the lemma Ensures by: obvious
  let info = @vernac.DeclareInfo::make()
  let cinfo = @vernac.CInfo::make(name=mk_equation_id(f_id), typ=lemma_type)
  let lemma = @vernac.DeclareProof::start(cinfo~, info~, evd)
  let (lemma, _) = @vernac.DeclareProof::by(
    @library.Global::env(),
    prove_replacement,
    lemma,
  )
  let _ : @list.List[@kernel.GlobRef] = @vernac.DeclareProof::save_regular(
    proof=lemma,
    opaque_=Transparent,
    idopt=None,
  )
  evd
}

///|
/// [exception NoLemma]
priv suberror FppNoLemma

///|
/// [do_replace evd params rec_arg_num rev_args_id f fun_num all_funs]
fn fpp_do_replace(
  evd : Ref[@engine.EvarMap],
  params : @list.List[@kernel.RelDecl],
  rec_arg_num : Int32,
  rev_args_id : @list.List[String],
  f : @kernel.Constr,
  fun_num : Int32,
  all_funs : Array[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let env = g.env()
    let equation_lemma = {
      let lookup : Result[@kernel.Constr, Error] = {
        let kn = @engine.dest_const(evd.val, f).0 //FIXME
        match find_function_infos(kn) {
          None => Err(@clib.NotFound)
          Some(finfos) =>
            match finfos.equation_lemma {
              None => Err(FppNoLemma)
              Some(cst) => Ok(@kernel.mk_const(cst))
            }
        }
      }
      match lookup {
        Ok(c) => c
        Err(e) => {
          let f_id = @engine.dest_const(evd.val, f).0.get_label()
          // The next call to mk_equation_id is valid since we will construct the lemma
          // Ensures by: obvious
          let equation_lemma_id = mk_equation_id(f_id)
          evd.val = fpp_generate_equation_lemma(
            env,
            evd.val,
            all_funs,
            f,
            fun_num,
            params.length(),
            rev_args_id.length(),
            rec_arg_num,
          )
          match e {
            FppNoLemma => {
              let finfos = match
                find_function_infos(@engine.dest_const(evd.val, f).0) {
                None => raise @clib.NotFound
                Some(finfos) => finfos
              }
              let c = match
                @library.Nametab::locate(
                  @library.qualid_of_ident(equation_lemma_id),
                ) {
                ConstRef(c) => c
                _ => @lib.anomaly(@lib.str("Not a constant."))
              }
              update_function({ ..finfos, equation_lemma: Some(c), })
            }
            _ => ()
          }
          // let res = Constrintern.construct_reference (pf_hyps g) equation_lemma_id in
          let env = @library.Global::env()
          let gr = match
            @interp.locate_reference(
              @library.qualid_of_ident(equation_lemma_id),
            ) {
            Some(gr) => gr
            None => abort("Functional_principles_proofs.do_replace: Option.get")
          }
          let (evd_, res) = evd.val.fresh_global(env, gr)
          evd.val = evd_
          let (sigma, _) = @pretyping.type_of(refresh=true, env, evd.val, res)
          evd.val = sigma
          res
        }
      }
    }
    let nb_intro_to_do = @engine.nb_prod(g.sigma(), g.concl())
    @tactics.tcl_then(
      @tactics.tcl_do(nb_intro_to_do, @tactics.intro()),
      @engine.Goal::enter(g_ => {
        let just_introduced = @tactics.n_last_decls(g_, nb_intro_to_do)
        let just_introduced_id = just_introduced.map(d => d.id())
        // Hack to synchronize the goal with the global env
        @engine.tcl_then(
          @engine.tcl_then(
            @engine.PvUnsafe::tcl_setenv(@library.Global::env()),
            @tactics.rewrite_lr(equation_lemma),
          ),
          fpp_revert(just_introduced_id),
        )
      }),
    )
  })
}

///|
/// The fresh renaming of the declarations of an elimination scheme done by
/// [prove_princ_for_struct] and [prove_principle_for_gen]:
/// [{ princ_info with params = List.map fresh_decl princ_info.params; ... }]
/// (OCaml builds the record right to left).
fn fpp_fresh_princ_info(
  princ_info : @tactics.ElimScheme,
  fresh_id : (@kernel.Name) -> @kernel.Name,
) -> @tactics.ElimScheme {
  let fresh_decl = (decl : @kernel.RelDecl) => {
    match decl {
      LocalAssum(x, t) =>
        @kernel.RelDecl::LocalAssum({ ..x, name: fresh_id(x.name), }, t)
      LocalDef(x, v, t) => LocalDef({ ..x, name: fresh_id(x.name), }, v, t)
    }
  }
  let fresh_ctx = (ctx : @kernel.RelContext) => @kernel.RelContext::{
    decls: ctx.decls.map(fresh_decl),
  }
  let args = fresh_ctx(princ_info.args)
  let branches = fresh_ctx(princ_info.branches)
  let predicates = fresh_ctx(princ_info.predicates)
  let params = fresh_ctx(princ_info.params)
  { ..princ_info, params, predicates, branches, args, }
}

///|
/// The [fresh_id] closure of [prove_princ_for_struct] and
/// [prove_principle_for_gen].
fn fpp_make_fresh_id(gl : @engine.Goal) -> (@kernel.Name) -> @kernel.Name {
  let avoid = Ref(@proofs.pf_ids_of_hyps(gl))
  na => {
    let new_id = match na {
      Name(id) => fresh_id(avoid.val, id)
      Anonymous => fresh_id(avoid.val, "H")
    }
    avoid.val = @list.cons(new_id, avoid.val)
    Name(new_id)
  }
}

///|
/// [prove_princ_for_struct evd interactive_proof fun_num fnames all_funs
///  _nparams]
pub fn prove_princ_for_struct(
  evd : Ref[@engine.EvarMap],
  interactive_proof : Bool,
  fun_num : Int32,
  fnames : Array[@kernel.KerPair],
  all_funs : Array[@kernel.Constr],
  _nparams : Int32,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let princ_type = g.concl()
    let env = g.env()
    let sigma = g.sigma()
    // Pp.msgnl (str "princ_type " ++ Printer.pr_lconstr princ_type);
    // Pp.msgnl (str "all_funs ");
    // Array.iter (fun c -> Pp.msgnl (Printer.pr_lconstr c)) all_funs;
    let princ_info = @tactics.compute_elim_sig(sigma, princ_type)
    let fresh_id = fpp_make_fresh_id(g)
    let princ_info = fpp_fresh_princ_info(princ_info, fresh_id)
    let get_body = (const_ : @kernel.KerPair) => {
      let env = @library.Global::env()
      let body = env.lookup_constant(const_)
      match body.const_body {
        Def(body) => {
          let sigma = @engine.EvarMap::from_env(env)
          @pretyping.cbv_norm_flags(
            @kernel.mkflags([@kernel.fZETA]),
            strong=true,
            env,
            sigma,
            @engine.of_constr(body),
          )
        }
        Undef(_) | Primitive(_) | Symbol(_) | OpaqueDef(_) =>
          @lib.user_err(@lib.str("Cannot define a principle over an axiom "))
      }
    }
    let fbody = get_body(fpp_aget(fnames, fun_num))
    let (f_ctxt, f_body) = @engine.decompose_lambda_e(sigma, fbody)
    let f_ctxt_length = f_ctxt.length()
    let diff_params = princ_info.nparams - f_ctxt_length
    let (full_params, princ_params, fbody_with_full_params) = if diff_params > 0 {
      let (princ_params, full_params) = fpp_list_chop(
        diff_params,
        princ_info.params.decls,
      )
      (
        full_params, // real params
        princ_params, // the params of the principle which are not params of the function
        @engine.Vars::substl(
          // function instantiated with real params
          full_params.map(fpp_var_of_decl).to_array(),
          f_body,
        ),
      )
    } else {
      let (f_ctxt_other, _f_ctxt_params) = fpp_list_chop(-diff_params, f_ctxt)
      let f_body = compose_lam(f_ctxt_other, f_body)
      (
        princ_info.params.decls, // real params
        @list.List([]), // all params are full params
        @engine.Vars::substl(
          // function instantiated with real params
          princ_info.params.decls.map(fpp_var_of_decl).to_array(),
          f_body,
        ),
      )
    }
    observe(() => {
      @lib.str("full_params := ") +
      prlist_with_sep_r(
        @lib.spc,
        (d : @kernel.RelDecl) => @printing.pr_id(@engine.name_get_id(d.name())),
        full_params,
      )
    })
    observe(() => {
      @lib.str("princ_params := ") +
      prlist_with_sep_r(
        @lib.spc,
        (d : @kernel.RelDecl) => @printing.pr_id(@engine.name_get_id(d.name())),
        princ_params,
      )
    })
    observe(() => {
      @lib.str("fbody_with_full_params := ") +
      @printing.pr_leconstr_env(
        @library.Global::env(),
        evd.val,
        fbody_with_full_params,
      )
    })
    let all_funs_with_full_params = all_funs.map(f => {
      @engine.applist(f, full_params.rev_map(fpp_var_of_decl))
    })
    let fix_offset = princ_params.length()
    let (ptes_to_fix, infos) = match
      @engine.kind(sigma, fbody_with_full_params) {
      Fix(
        { recindxs: idxs, index: _, decl: { names, types: typess, bodies, }, },
      ) => {
        let bodies_with_all_params = bodies.map(body => {
          @pretyping.nf_betaiota(
            env,
            sigma,
            @engine.applist(
              @engine.Vars::substl(all_funs_with_full_params.rev(), body),
              princ_params.rev_map(fpp_var_of_decl),
            ),
          )
        })
        let info_array = typess.mapi((i, types) => {
          let types = @engine.prod_applist(
            sigma,
            types,
            princ_params.rev_map(fpp_var_of_decl).to_array(),
          )
          // OCaml builds the record right to left
          let num_in_block = i
          let body_with_param = fpp_aget(bodies_with_all_params, i)
          let nb_realargs = @engine.decompose_lambda_e(
              sigma,
              fpp_aget(bodies, i),
            ).0.length() -
            fix_offset
          let name = @engine.name_get_id(fresh_id(fpp_aget(names, i).name))
          let idx = fpp_aget(idxs, i) - fix_offset
          { idx, name, types, nb_realargs, body_with_param, num_in_block, }
        })
        let (pte_to_fix, rev_info) = {
          let mut acc = (@sorted_map.SortedMap::empty(), @list.List([]))
          let mut i = 0
          for decl in princ_info.predicates.decls.rev() {
            let (acc_map, acc_info) = acc
            let pte = decl.name()
            let infos = fpp_aget(info_array, i)
            let (type_args, _) = @engine.decompose_prod_e(sigma, infos.types)
            let nargs = type_args.length()
            let f = @engine.applist(
              @kernel.mk_const(fpp_aget(fnames, i)),
              princ_info.params.decls.rev_map(fpp_var_of_decl),
            )
            let first_args = Array::makei(nargs, i => @engine.mk_rel(nargs - i))
            let app_f = @engine.mk_app_e(f, first_args)
            let pte_args = @list.List(first_args).concat(@list.List([app_f]))
            let app_pte = @engine.applist(
              @engine.mk_var(@engine.name_get_id(pte)),
              pte_args,
            )
            let (body_with_param, num) = {
              let body = get_body(fpp_aget(fnames, i))
              let body_with_full_params = @pretyping.nf_betaiota(
                env,
                sigma,
                @engine.applist(body, full_params.rev_map(fpp_var_of_decl)),
              )
              match @engine.kind(sigma, body_with_full_params) {
                Fix({ index: num, decl: { bodies: bs, .. }, .. }) =>
                  (
                    @pretyping.nf_betaiota(
                      env,
                      sigma,
                      @engine.applist(
                        @engine.Vars::substl(
                          all_funs_with_full_params.rev(),
                          fpp_aget(bs, num),
                        ),
                        princ_params.rev_map(fpp_var_of_decl),
                      ),
                    ),
                    num,
                  )
                _ => @lib.user_err(@lib.str("Not a mutual block"))
              }
            }
            let info = {
              ..infos,
              types: compose_prod(type_args, app_pte),
              body_with_param,
              num_in_block: num,
            }
            //                 observe (str "binding " ++ Ppconstr.pr_id (Nameops.Name.get_id pte) ++
            //                            str " to " ++ Ppconstr.pr_id info.name);
            acc = (
              acc_map.insert(@engine.name_get_id(pte), info),
              @list.cons(info, acc_info),
            )
            i = i + 1
          }
          acc
        }
        (pte_to_fix, rev_info.rev())
      }
      _ => (@sorted_map.SortedMap::empty(), @list.List([]))
    }
    let mk_fixes : @engine.Tactic[Unit] = {
      let (pre_info, infos) = fpp_list_chop(fun_num, infos)
      match (pre_info, infos) {
        (_, Empty) => @engine.tcl_unit(())
        (_, More(this_fix_info, tail=others_infos)) => {
          let other_fix_infos = pre_info
            .concat(others_infos)
            .map(fi => (fi.name, fi.idx + 1, fi.types))
          if other_fix_infos.is_empty() {
            if this_fix_info.idx + 1 == 0 {
              @engine.tcl_unit(())
              // Someone  tries to defined a principle on a fully parametric definition declared as a fixpoint (strange but ....)
            } else {
              observe_tac(
                header=@lib.str("observation"),
                (_, _) => @lib.str("h_fix ") + @lib.int(this_fix_info.idx + 1),
                @tactics.fix(this_fix_info.name, this_fix_info.idx + 1),
              )
            }
          } else {
            @tactics.mutual_fix(
              this_fix_info.name,
              this_fix_info.idx + 1,
              other_fix_infos,
            )
          }
        }
      }
    }
    let first_tac : @engine.Tactic[
      Unit,
      // every operations until fix creations
      // names are already refreshed
    ] = @tactics.tcl_thenlist(
      @list.List([
        fpp_observe_tac(
          "introducing params",
          @tactics.intros_mustbe_force(
            princ_info.params.decls.rev_map(fpp_id_of_decl),
          ),
        ),
        fpp_observe_tac(
          "introducing predicates",
          @tactics.intros_mustbe_force(
            princ_info.predicates.decls.rev_map(fpp_id_of_decl),
          ),
        ),
        fpp_observe_tac(
          "introducing branches",
          @tactics.intros_mustbe_force(
            princ_info.branches.decls.rev_map(fpp_id_of_decl),
          ),
        ),
        fpp_observe_tac("building fixes", mk_fixes),
      ]),
    )
    let intros_after_fixes : @engine.Tactic[Unit] = @engine.Goal::enter(gl => {
      let sigma = gl.sigma()
      let ccl = gl.concl()
      let (ctxt, pte_app) = @engine.decompose_prod_decls_e(sigma, ccl)
      let (pte, pte_args) = @engine.decompose_app_list(sigma, pte_app)
      let pte = @engine.dest_var(sigma, pte) catch {
        @kernel.DestKO => @lib.anomaly(@lib.str("Property is not a variable."))
      }
      match ptes_to_fix.get(pte) {
        Some(fix_info) => {
          let nb_args = fix_info.nb_realargs
          @tactics.tcl_thenlist(
            @list.List([
              // observe_tac ("introducing args")
              @tactics.tcl_do(nb_args, @tactics.intro()),
              @engine.Goal::enter(g => {
                // replacement of the function by its body
                let args = @tactics.n_last_decls(g, nb_args)
                let fix_body = fix_info.body_with_param
                //               observe (str "fix_body := "++ pr_lconstr_env (pf_env gl) fix_body);
                let args_id = args.map(d => d.id())
                let dyn_infos : FppDynamicInfo[@kernel.Constr] = {
                  nb_rec_hyps: -100,
                  rec_hyps: @list.List([]),
                  info: @pretyping.nf_betaiota(
                    g.env(),
                    g.sigma(),
                    @engine.applist(fix_body, args_id.rev_map(@engine.mk_var)),
                  ),
                  eq_hyps: @list.List([]),
                }
                // OCaml evaluates the list right to left
                let instancing = {
                  let ptes = ptes_to_fix.map((_, v) => fpp_prove_rec_hyp(v))
                  let do_prove : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[
                    Unit,
                  ] raise = d => {
                    fpp_build_proof(
                      interactive_proof,
                      @list.List(fnames),
                      ptes,
                      d,
                    )
                  }
                  let prove_tac : (@list.List[String]) -> @engine.Tactic[Unit] raise = branches => {
                    let dyn_infos = {
                      ..dyn_infos,
                      rec_hyps: branches,
                      nb_rec_hyps: branches.length(),
                    }
                    fpp_observe_tac(
                      "cleaning",
                      fpp_clean_goal_with_heq(
                        ptes_to_fix.map((_, v) => fpp_prove_rec_hyp(v)),
                        do_prove,
                        dyn_infos,
                      ),
                    )
                  }
                  //                   observe (str "branches := " ++
                  //                              prlist_with_sep spc (fun decl -> Ppconstr.pr_id (id_of_decl decl)) princ_info.branches ++  fnl () ++
                  //                         str "args := " ++ prlist_with_sep spc Ppconstr.pr_id  args_id
                  //                         );
                  // observe_tac "instancing"
                  fpp_instantiate_hyps_with_args(
                    prove_tac,
                    princ_info.branches.decls.rev_map(fpp_id_of_decl),
                    args_id.rev(),
                  )
                }
                let replace = fpp_observe_tac(
                  "do_replace",
                  fpp_do_replace(
                    evd,
                    full_params,
                    fix_info.idx + princ_params.length(),
                    args_id.concat(
                      princ_params.map(d => @engine.name_get_id(d.name())),
                    ),
                    fpp_aget(all_funs, fix_info.num_in_block),
                    fix_info.num_in_block,
                    all_funs,
                  ),
                )
                @tactics.tcl_thenlist(@list.List([replace, instancing]))
              }),
            ]),
          )
        }
        None => {
          let nb_args = if princ_info.nargs < ctxt.length() {
            princ_info.nargs
          } else {
            ctxt.length()
          }
          @tactics.tcl_thenlist(
            @list.List([
              @tactics.tcl_do(nb_args, @tactics.intro()),
              @engine.Goal::enter(g => {
                let env = g.env()
                let sigma = g.sigma()
                // replacement of the function by its body
                let args = @tactics.n_last_decls(g, nb_args)
                let args_id = args.map(d => d.id())
                let dyn_infos : FppDynamicInfo[@kernel.Constr] = {
                  nb_rec_hyps: -100,
                  rec_hyps: @list.List([]),
                  info: @pretyping.nf_betaiota(
                    env,
                    sigma,
                    @engine.applist(
                      fbody_with_full_params,
                      princ_params
                      .rev_map(fpp_var_of_decl)
                      .concat(args_id.rev_map(@engine.mk_var)),
                    ),
                  ),
                  eq_hyps: @list.List([]),
                }
                let fname = @engine.dest_const(
                  sigma,
                  @engine.decompose_app_list(sigma, fpp_list_hd(pte_args.rev())).0,
                )
                // OCaml evaluates the list right to left
                let instancing = {
                  let ptes = ptes_to_fix.map((_, v) => fpp_prove_rec_hyp(v))
                  let do_prove : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[
                    Unit,
                  ] raise = d => {
                    fpp_build_proof(
                      interactive_proof,
                      @list.List(fnames),
                      ptes,
                      d,
                    )
                  }
                  let prove_tac : (@list.List[String]) -> @engine.Tactic[Unit] raise = branches => {
                    let dyn_infos = {
                      ..dyn_infos,
                      rec_hyps: branches,
                      nb_rec_hyps: branches.length(),
                    }
                    fpp_clean_goal_with_heq(
                      ptes_to_fix.map((_, v) => fpp_prove_rec_hyp(v)),
                      do_prove,
                      dyn_infos,
                    )
                  }
                  fpp_instantiate_hyps_with_args(
                    prove_tac,
                    princ_info.branches.decls.rev_map(fpp_id_of_decl),
                    args_id.rev(),
                  )
                }
                @tactics.tcl_thenlist(
                  @list.List([
                    @tactics.unfold_in_concl(
                      @list.List([(AllOccurrences, EvalConstRef(fname.0))]),
                    ),
                    instancing,
                  ]),
                )
              }),
            ]),
          )
        }
      }
    })
    @tactics.tcl_then(first_tac, intros_after_fixes)
  })
}

// Proof of principles of general functions
// let  hrec_id = Recdef.hrec_id
// and acc_inv_id = Recdef.acc_inv_id
// and ltof_ref = Recdef.ltof_ref
// and acc_rel = Recdef.acc_rel
// and well_founded = Recdef.well_founded
// and list_rewrite = Recdef.list_rewrite
// and evaluable_of_global_reference = Recdef.evaluable_of_global_reference

///|
/// [prove_with_tcc tcc_lemma_constr eqs]
fn fpp_prove_with_tcc(
  tcc_lemma_constr : Ref[TccLemmaValue],
  eqs : @list.List[(@kernel.Constr, Bool)],
) -> @engine.Tactic[Unit] raise {
  match tcc_lemma_constr.val {
    Undefined => @lib.anomaly(@lib.str("No tcc proof !!"))
    Value(_lemma) =>
      //        let hid = next_ident_away_in_goal h_id (pf_ids_of_hyps gls) in
      //        let ids = hid::pf_ids_of_hyps gls in
      @tactics.tcl_thenlist(
        @list.List([
          //            generalize [lemma];
          //            h_intro hid;
          //            Elim.h_decompose_and (mkVar hid);
          @tactics.tcl_try(list_rewrite(true, eqs)),
          //            (fun g ->
          //               let ids' = pf_ids_of_hyps g in
          //               let ids = List.filter (fun id -> not (List.mem id ids)) ids' in
          //               rewrite
          //            )
          @tactics.gen_eauto(depth=5, @list.List([]), Some(@list.List([]))),
        ]),
      )
    NotNeeded => @engine.tcl_unit(())
  }
}

///|
/// [backtrack_eqs_until_hrec hrec eqs]
fn fpp_backtrack_eqs_until_hrec(
  hrec : String,
  eqs : @list.List[String],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gls => {
    let sigma = gls.sigma()
    let eqs = eqs.map(@engine.mk_var)
    let rewrite = @tactics.tcl_first(eqs.map(@tactics.rewrite_rl))
    let (_, hrec_concl) = @engine.decompose_prod_e(
      sigma,
      @proofs.pf_get_hyp_typ(hrec, gls),
    )
    let f_app = fpp_array_last(@engine.dest_app(sigma, hrec_concl).1)
    let f = @engine.dest_app(sigma, f_app).0
    fn backtrack() -> @engine.Tactic[Unit] {
      @engine.Goal::enter(g => {
        let sigma = gls.sigma()
        let f_app = fpp_array_last(@engine.dest_app(sigma, g.concl()).1)
        match @engine.kind(sigma, f_app) {
          App(f_, _) if fpp_eq_constr(sigma, f_, f) => @engine.tcl_unit(())
          _ => @tactics.tcl_then(rewrite, backtrack())
        }
      })
    }

    backtrack()
  })
}

///|
/// [rewrite_eqs_in_eqs eqs]
fn fpp_rewrite_eqs_in_eqs(eqs : @list.List[String]) -> @engine.Tactic[Unit] {
  match eqs {
    Empty => @engine.tcl_unit(())
    More(eq, tail=eqs) =>
      @tactics.tcl_then(
        @tactics.tcl_map(
          id => {
            fpp_observe_tac(
              "rewrite \{eq} in \{id} ",
              @tactics.tcl_try(
                @tactics.general_rewrite(
                  where_=Some(id),
                  l2r=true,
                  AllOccurrences,
                  freeze=true,
                  // dep proofs also:
                  dep=true,
                  with_evars=false,
                  (@engine.mk_var(eq), NoBindings),
                ),
              ),
            )
          },
          eqs,
        ),
        fpp_rewrite_eqs_in_eqs(eqs),
      )
  }
}

///|
/// [new_prove_with_tcc is_mes acc_inv hrec tcc_hyps eqs]
fn fpp_new_prove_with_tcc(
  is_mes : Bool,
  acc_inv : () -> @kernel.Constr raise,
  hrec : String,
  tcc_hyps : @list.List[String],
  eqs : @list.List[String],
) -> @engine.Tactic[Unit] raise {
  // OCaml evaluates the list right to left
  let unfold_tac = if is_mes {
    @tactics.unfold_in_concl(
      @list.List([(AllOccurrences, evaluable_of_global_reference(ltof_ref()))]),
    )
  } else {
    @engine.tcl_unit(())
  }
  let acc_inv = acc_inv()
  @tactics.tcl_thenlist(
    @list.List([
      fpp_backtrack_eqs_until_hrec(hrec, eqs),
      // observe_tac ("new_prove_with_tcc ( applying "^(Id.to_string hrec)^" )" )
      @tactics.tcl_thens(
        // We must have exactly ONE subgoal !
        @tactics.apply(@engine.mk_var(hrec)),
        @list.List([
          @tactics.tcl_thenlist(
            @list.List([
              @tactics.keep(tcc_hyps.concat(eqs)),
              @tactics.apply(acc_inv),
              unfold_tac,
              fpp_observe_tac(
                "rew_and_finish",
                @tactics.tcl_thenlist(
                  @list.List([
                    @tactics.tcl_try(
                      list_rewrite(
                        false,
                        eqs.map(v => (@engine.mk_var(v), true)),
                      ),
                    ),
                    fpp_observe_tac(
                      "rewrite_eqs_in_eqs",
                      fpp_rewrite_eqs_in_eqs(eqs),
                    ),
                    fpp_observe_tac(
                      "finishing using",
                      @tactics.tcl_complete(
                        @tactics.eauto_with_bases(
                          depth=5,
                          @list.List([(_, sigma) => (sigma, refl_equal())]),
                          @list.List([
                            @tactics.HintDb::empty(
                              @kernel.transparent_state_empty, false,
                            ),
                          ]),
                        ),
                      ),
                    ),
                  ]),
                ),
              ),
            ]),
          ),
        ]),
      ),
    ]),
  )
}

///|
/// [is_valid_hypothesis sigma predicates_name]
fn fpp_is_valid_hypothesis(
  sigma : @engine.EvarMap,
  predicates_name : @list.List[String],
) -> (@kernel.Constr) -> Bool raise {
  let predicates_name = predicates_name
    .to_array()
    .rev_fold(init=@sorted_set.SortedSet::empty(), (s, id) => s.insert(id))
  let is_pte = (typ : @kernel.Constr) => {
    if @engine.is_app(sigma, typ) {
      let (pte, _) = @engine.dest_app(sigma, typ)
      if @engine.is_var(sigma, pte) {
        predicates_name.contains(@engine.dest_var(sigma, pte))
      } else {
        false
      }
    } else {
      false
    }
  }
  fn is_valid_hypothesis(typ : @kernel.Constr) -> Bool raise {
    is_pte(typ) ||
    (match @engine.kind(sigma, typ) {
      Prod(_, pte, typ_) => is_pte(pte) && is_valid_hypothesis(typ_)
      _ => false
    })
  }

  is_valid_hypothesis
}

///|
/// [prove_principle_for_gen (f_ref, functional_ref, eq_ref) tcc_lemma_ref
///  is_mes rec_arg_num rec_arg_type relation]
pub fn prove_principle_for_gen(
  refs : (@kernel.KerPair, @kernel.KerPair, @kernel.KerPair),
  tcc_lemma_ref : Ref[TccLemmaValue],
  is_mes : Bool,
  rec_arg_num : Int32,
  rec_arg_type : @kernel.Constr,
  relation : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  let (f_ref, _functional_ref, eq_ref) = refs
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let princ_type = gl.concl()
    let princ_info = @tactics.compute_elim_sig(sigma, princ_type)
    let fresh_id = fpp_make_fresh_id(gl)
    let princ_info = fpp_fresh_princ_info(princ_info, fresh_id)
    let wf_tac : (Bool) -> @engine.Tactic[Unit] raise = if is_mes {
      b => tcl_user_if_not_mes(@tactics.tcl_idtac(), b, None)
    } else {
      _ => fpp_prove_with_tcc(tcc_lemma_ref, @list.List([]))
    }
    let real_rec_arg_num = rec_arg_num - princ_info.nparams
    let npost_rec_arg = princ_info.nargs - real_rec_arg_num + 1
    //   observe (
    //     str "princ_type := " ++ pr_lconstr  princ_type ++ fnl () ++
    //     str "princ_info.nparams := " ++ int princ_info.nparams ++ fnl () ++
    //       str "princ_info.nargs := " ++ int princ_info.nargs ++ fnl () ++
    //     str "rec_arg_num := " ++ int rec_arg_num ++ fnl() ++
    //           str "real_rec_arg_num := " ++ int real_rec_arg_num ++ fnl () ++
    //           str "npost_rec_arg := " ++ int npost_rec_arg );
    let (post_rec_arg, pre_rec_arg) = fpp_chop(
      npost_rec_arg,
      princ_info.args.decls,
    )
    let rec_arg_id = match post_rec_arg.rev() {
      More(
        LocalAssum({ name: Name(id), .. }, _)
        | LocalDef({ name: Name(id), .. }, _, _),
        ..
      ) => id
      _ =>
        abort(
          "Functional_principles_proofs.prove_principle_for_gen: assert false",
        )
    }
    //   observe (str "rec_arg_id := " ++ pr_lconstr (mkVar rec_arg_id));
    let subst_constrs = pre_rec_arg
      .concat(princ_info.params.decls)
      .map(d => @engine.mk_var(@engine.name_get_id(d.name())))
      .to_array()
    let relation = @engine.Vars::substl(subst_constrs, relation)
    let input_type = @engine.Vars::substl(subst_constrs, rec_arg_type)
    let wf_thm_id = @engine.name_get_id(fresh_id(Name("wf_R")))
    let acc_rec_arg_id = @engine.name_get_id(
      fresh_id(Name("Acc_" + rec_arg_id)),
    )
    let revert = (l : @list.List[String]) => {
      @tactics.tcl_then(
        @tactics.generalize(l.map(@engine.mk_var)),
        @tactics.clear(l),
      )
    }
    let fix_id = @engine.name_get_id(fresh_id(Name(hrec_id)))
    let prove_rec_arg_acc = {
      // observe_tac "prove_rec_arg_acc"
      // OCaml evaluates the arguments right to left
      // observe_tac
      //                 "apply wf_thm"
      let apply_wf = @tactics.Simple::apply(
        @engine.mk_app_e(@engine.mk_var(wf_thm_id), [@engine.mk_var(rec_arg_id)]),
      )
      let wf = @tactics.tcl_complete(wf_tac(is_mes))
      @tactics.tcl_complete(
        @tactics.tcl_then(
          @tactics.assert_by(
            Name(wf_thm_id),
            @engine.mk_app_e(well_founded(), [input_type, relation]),
            // observe_tac "prove wf"
            wf,
          ),
          apply_wf,
        ),
      )
    }
    let args_ids = princ_info.args.decls.map(d => @engine.name_get_id(d.name()))
    let lemma = match tcc_lemma_ref.val {
      Undefined => @lib.user_err(@lib.str("No tcc proof !!"))
      Value(lemma) => @engine.of_constr(lemma)
      NotNeeded =>
        @engine.of_constr(
          @engine.constr_of_monomorphic_global(
            @library.Global::env(),
            @library.lib_ref("core.True.I"),
          ),
        )
    }
    //   let rec list_diff del_list check_list =
    //     match del_list with
    //          [] ->
    //            []
    //       | f::r ->
    //           if List.mem f check_list then
    //                list_diff r check_list
    //           else
    //                f::(list_diff r check_list)
    //   in
    let tcc_list : Ref[@list.List[String]] = Ref(@list.List([]))
    let start_tac = @engine.Goal::enter(gls => {
      let hyps = @proofs.pf_ids_of_hyps(gls)
      let hid = @engine.next_ident_away_in_goal(
        @library.Global::env(),
        "prov",
        @sorted_set.SortedSet::from_iter(hyps.iter()),
      )
      @tactics.tcl_thenlist(
        @list.List([
          @tactics.generalize(@list.List([lemma])),
          @tactics.Simple::intro(hid),
          @tactics.h_decompose_and(@engine.mk_var(hid)),
          @engine.Goal::enter(g => {
            let new_hyps = @proofs.pf_ids_of_hyps(g)
            let excluded = @list.cons(hid, hyps)
            tcc_list.val = new_hyps.filter(id => !excluded.contains(id)).rev()
            if tcc_list.val.is_empty() {
              tcc_list.val = @list.List([hid])
              @engine.tcl_unit(())
            } else {
              @tactics.clear(@list.List([hid]))
            }
          }),
        ]),
      )
    })
    // OCaml evaluates the list right to left
    let acc_rel = acc_rel()
    let intros = h_intros(
      princ_info.args.decls
      .concat(princ_info.branches.decls)
      .concat(princ_info.predicates.decls)
      .concat(princ_info.params.decls)
      .rev_map(d => @engine.name_get_id(d.name())),
    )
    @tactics.tcl_thenlist(
      @list.List([
        fpp_observe_tac("start_tac", start_tac),
        intros,
        @tactics.assert_by(
          Name(acc_rec_arg_id),
          @engine.mk_app_e(acc_rel, [
            input_type,
            relation,
            @engine.mk_var(rec_arg_id),
          ]),
          prove_rec_arg_acc,
        ),
        revert(@list.cons(acc_rec_arg_id, args_ids).rev()),
        @tactics.fix(fix_id, args_ids.length() + 1),
        h_intros(@list.cons(acc_rec_arg_id, args_ids).rev()),
        @tactics.rewrite_lr(@kernel.mk_const(eq_ref)),
        @engine.Goal::enter(gl_ => {
          let body = {
            let (_, args) = @engine.dest_app(gl_.sigma(), gl_.concl())
            fpp_array_last(args)
          }
          let body_info = (rec_hyps : @list.List[String]) => FppDynamicInfo::{
            nb_rec_hyps: rec_hyps.length(),
            rec_hyps,
            eq_hyps: @list.List([]),
            info: body,
          }
          let acc_inv = () => {
            @engine.mk_app_e(acc_inv_id(), [
              input_type,
              relation,
              @engine.mk_var(rec_arg_id),
            ])
          }
          let acc_inv = () => {
            @engine.mk_app_e(acc_inv(), [@engine.mk_var(acc_rec_arg_id)])
          }
          let predicates_names = princ_info.predicates.decls.map(d => {
            @engine.name_get_id(d.name())
          })
          let pte_info : FppPteInfo = {
            proving_tac: eqs => {
              //                msgnl (str "tcc_list := "++ prlist_with_sep spc Ppconstr.pr_id  !tcc_list);
              //                msgnl (str "princ_info.args := "++ prlist_with_sep spc Ppconstr.pr_id  (List.map  (fun (na,_,_) -> (Nameops.Name.get_id na)) princ_info.args));
              //                msgnl (str "princ_info.params := "++ prlist_with_sep spc Ppconstr.pr_id  (List.map  (fun (na,_,_) -> (Nameops.Name.get_id na)) princ_info.params));
              //                msgnl (str "acc_rec_arg_id := "++  Ppconstr.pr_id acc_rec_arg_id);
              //                msgnl (str "eqs := "++ prlist_with_sep spc Ppconstr.pr_id  eqs);

              // observe_tac "new_prove_with_tcc"
              fpp_new_prove_with_tcc(
                is_mes,
                acc_inv,
                fix_id,
                tcc_list.val
                .concat(
                  princ_info.args.decls
                  .concat(princ_info.params.decls)
                  .map(d => @engine.name_get_id(d.name())),
                )
                .concat(@list.List([acc_rec_arg_id])),
                eqs,
              )
            },
            is_valid: fpp_is_valid_hypothesis(gl_.sigma(), predicates_names),
          }
          let ptes_info : @sorted_map.SortedMap[String, FppPteInfo] = predicates_names.fold(
            init=@sorted_map.SortedMap::empty(),
            (map, pte_id) => map.insert(pte_id, pte_info),
          )
          let make_proof : (@list.List[String]) -> @engine.Tactic[Unit] raise = rec_hyps => {
            fpp_build_proof(
              false,
              @list.List([f_ref]),
              ptes_info,
              body_info(rec_hyps),
            )
          }
          // observe_tac "instantiate_hyps_with_args"
          fpp_instantiate_hyps_with_args(
            make_proof,
            princ_info.branches.decls.map(d => @engine.name_get_id(d.name())),
            args_ids.rev(),
          )
        }),
      ]),
    )
  })
}
