// Port of plugins/funind/gen_principle.ml (+ gen_principle.mli), part 3:
// well-founded and measure definitions ([register_wf], [register_mes]),
// the main entry point [do_generate_principle_aux], the warnings and error
// handlers, [Generate graph] ([make_graph]) and the statically typed entry
// points ([do_generate_principle_interactive], [do_generate_principle],
// [build_scheme], [build_case_scheme]).
//
// Deviations: see gen_principle.mbt.

///|
/// [register_wf interactive_proof ?(is_mes = false) fname rec_impls
/// wf_rel_expr wf_arg using_lemmas args ret_type body pre_hook]
fn register_wf(
  interactive_proof : Bool,
  is_mes~ : Bool = false,
  fname : String,
  rec_impls : @interp.InternalizationEnv,
  wf_rel_expr : @interp.ConstrExpr,
  wf_arg : String,
  using_lemmas : @list.List[@interp.ConstrExpr],
  args : @list.List[@interp.LocalBinderExpr],
  ret_type : @interp.ConstrExpr,
  body : @interp.ConstrExpr,
  pre_hook : (
    @list.List[(@kernel.KerPair, @kernel.Instance)],
    (Int32, Array[@kernel.KerPair], Array[@kernel.Constr], Int32) -> @engine.Tactic[
      Unit,
    ] raise,
  ) -> Unit raise,
) -> @vernac.DeclareProof? raise {
  let type_of_f = @interp.mk_cprod_n(args, ret_type)
  let rec_arg_num = {
    let names = @interp.names_of_local_assums(args).map(x => x.v)
    gp_list_index(Name(wf_arg), names)
  }
  let unbounded_eq = {
    let f_app_args = @lib.CAst::make(
      @interp.ConstrExprR::CAppExpl(
        (@library.qualid_of_ident(fname), None),
        @interp.names_of_local_assums(args).map(n => {
          match n.v {
            Anonymous => abort("Gen_principle.register_wf: assert false")
            Name(e) => @interp.mk_ident_c(e)
          }
        }),
      ),
    )
    @lib.CAst::make(
      @interp.ConstrExprR::CApp(
        @interp.mk_ref_c(@library.qualid_of_string("Logic.eq")),
        @list.List([(f_app_args, None), (body, None)]),
      ),
    )
  }
  let eq = @interp.mk_cprod_n(args, unbounded_eq)
  let hook = (
    fconst : (@kernel.KerPair, @kernel.Instance),
    tcc_lemma_ref : Ref[TccLemmaValue],
    functional : (@kernel.KerPair, @kernel.Instance),
    eq_c : (@kernel.KerPair, @kernel.Instance),
    rec_arg_num : Int32,
    rec_arg_type : @kernel.Constr,
    _nb_args : Int32,
    relation : @kernel.Constr,
  ) => {
    let (f_ref, _) = fconst
    let (functional_ref, _) = functional
    let (eq_ref, _) = eq_c
    try {
      pre_hook(@list.List([fconst]), (a, b, c, d) => {
        generate_correction_proof_wf(
          f_ref, tcc_lemma_ref, is_mes, functional_ref, eq_ref, rec_arg_num, rec_arg_type,
          relation, a, b, c, d,
        )
      })
      derive_inversion(@library.Global::env(), @list.List([fname]))
    } catch {
      e if @lib.CErrors::noncritical(e) => () // No proof done
      e => raise e
    }
  }
  recursive_definition(
    interactive_proof~,
    is_mes~,
    fname,
    rec_impls,
    type_of_f,
    wf_rel_expr,
    rec_arg_num,
    eq,
    hook,
    using_lemmas,
  )
}

///|
/// [register_mes interactive_proof fname rec_impls wf_mes_expr
/// wf_rel_expr_opt wf_arg using_lemmas args ret_type body]
fn register_mes(
  interactive_proof : Bool,
  fname : String,
  rec_impls : @interp.InternalizationEnv,
  wf_mes_expr : @interp.ConstrExpr,
  wf_rel_expr_opt : @interp.ConstrExpr?,
  wf_arg : String?,
  using_lemmas : @list.List[@interp.ConstrExpr],
  args : @list.List[@interp.LocalBinderExpr],
  ret_type : @interp.ConstrExpr,
  body : @interp.ConstrExpr,
  pre_hook : (
    @list.List[(@kernel.KerPair, @kernel.Instance)],
    (Int32, Array[@kernel.KerPair], Array[@kernel.Constr], Int32) -> @engine.Tactic[
      Unit,
    ] raise,
  ) -> Unit raise,
) -> @vernac.DeclareProof? raise {
  let (wf_arg_type, wf_arg) = match wf_arg {
    None =>
      match args {
        More(
          CLocalAssum(More({ v: Name(x), .. }, tail=Empty), _, _k, t),
          tail=Empty,
        ) => (t, x)
        _ => @lib.user_err(@lib.str("Recursive argument must be specified"))
      }
    Some(wf_args) => {
      let found = args.find(b => {
        match b {
          CLocalAssum(l, _, _k, _t) =>
            l.any(n => {
              match n.v {
                Name(id) => id == wf_args
                _ => false
              }
            })
          _ => false
        }
      })
      match found {
        Some(CLocalAssum(_, _, _k, t)) => (t, wf_args)
        Some(_) => abort("Gen_principle.register_mes: assert false")
        None => abort("Gen_principle.register_mes: assert false (Not_found)")
      }
    }
  }
  let (wf_rel_from_mes, is_mes) = match wf_rel_expr_opt {
    None => {
      let ltof = {
        // [DirPath.make (List.rev_map Id.of_string l)]: the port's
        // DirPath::make takes the identifiers outermost first
        let make_dir = (l : Array[String]) => @kernel.DirPath::make(l)
        @library.make_qualid(make_dir(["Arith", "Wf_nat"]), "ltof")
      }
      let fun_from_mes = {
        let applied_mes = @interp.mk_app_c(
          wf_mes_expr,
          @list.List([@interp.mk_ident_c(wf_arg)]),
        )
        @interp.mk_lambda_c(
          @list.List([@lib.CAst::make(@kernel.Name::Name(wf_arg))]),
          Default(Explicit),
          wf_arg_type,
          applied_mes,
        )
      }
      let wf_rel_from_mes = @interp.mk_app_c(
        @interp.mk_ref_c(ltof),
        @list.List([wf_arg_type, fun_from_mes]),
      )
      (wf_rel_from_mes, true)
    }
    Some(wf_rel_expr) => {
      let wf_rel_with_mes = {
        let a = "___a"
        let b = "___b"
        @interp.mk_lambda_c(
          @list.List([
            @lib.CAst::make(@kernel.Name::Name(a)),
            @lib.CAst::make(@kernel.Name::Name(b)),
          ]),
          Default(Explicit),
          wf_arg_type,
          @interp.mk_app_c(
            wf_rel_expr,
            @list.List([
              @interp.mk_app_c(wf_mes_expr, @list.List([@interp.mk_ident_c(a)])),
              @interp.mk_app_c(wf_mes_expr, @list.List([@interp.mk_ident_c(b)])),
            ]),
          ),
        )
      }
      (wf_rel_with_mes, false)
    }
  }
  register_wf(
    interactive_proof,
    is_mes~,
    fname,
    rec_impls,
    wf_rel_from_mes,
    wf_arg,
    using_lemmas,
    args,
    ret_type,
    body,
    pre_hook,
  )
}

///|
/// [do_generate_principle_aux pconstants on_error register_built
/// interactive_proof (rec_order, fixpoint_exprl as fix)]
fn do_generate_principle_aux(
  pconstants : @list.List[(@kernel.KerPair, @kernel.Instance)],
  on_error : (@list.List[String], Error) -> Unit raise,
  register_built : Bool,
  interactive_proof : Bool,
  fix : @vernac.FixpointsExpr,
) -> @vernac.DeclareProof? raise {
  let (rec_order, fixpoint_exprl) = fix
  fixpoint_exprl.each(fe => {
    if !fe.notations.is_empty() {
      @lib.user_err(@lib.str("Function does not support notations for now"))
    }
  })
  let (lemma, _is_struct) = match rec_order {
    More(Some({ v: CWfRec(wf_x, wf_rel), .. }), tail=Empty) => {
      let fixpoint_expr = match recompute_binder_list(fix) {
        More(e, tail=Empty) => name_anonymous_binders(@list.List([wf_rel]), e)
        _ => abort("Gen_principle.do_generate_principle_aux: assert false")
      }
      let fixpoint_exprl = @list.List([fixpoint_expr])
      let body = match fixpoint_expr.body_def {
        Some(body) => body
        None => @lib.user_err(@lib.str("Body of Function must be given."))
      }
      let (recdefs, rec_impls) = build_newrecursive(fixpoint_exprl)
      let using_lemmas = @list.List([])
      let pre_hook = (pconstants, continue_proof) => {
        generate_principle(
          Ref(@engine.EvarMap::from_env(@library.Global::env())),
          pconstants,
          on_error,
          true,
          register_built,
          fixpoint_exprl,
          recdefs,
          continue_proof,
        )
      }
      if register_built {
        (
          register_wf(
            interactive_proof,
            fixpoint_expr.fname.v,
            rec_impls,
            wf_rel,
            wf_x.v,
            using_lemmas,
            fixpoint_expr.binders,
            fixpoint_expr.rtype,
            body,
            pre_hook,
          ),
          false,
        )
      } else {
        (None, false)
      }
    }
    More(Some({ v: CMeasureRec(wf_x, wf_mes, wf_rel_opt), .. }), tail=Empty) => {
      let fixpoint_expr = match recompute_binder_list(fix) {
        More(e, tail=Empty) => {
          let extra = match wf_rel_opt {
            Some(r) => @list.List([r])
            None => @list.List([])
          }
          name_anonymous_binders(extra.prepend(wf_mes), e)
        }
        _ => abort("Gen_principle.do_generate_principle_aux: assert false")
      }
      let fixpoint_exprl = @list.List([fixpoint_expr])
      let (recdefs, rec_impls) = build_newrecursive(fixpoint_exprl)
      let using_lemmas = @list.List([])
      let body = match fixpoint_expr.body_def {
        Some(body) => body
        None => @lib.user_err(@lib.str("Body of Function must be given."))
      }
      let pre_hook = (pconstants, continue_proof) => {
        generate_principle(
          Ref(@engine.EvarMap::from_env(@library.Global::env())),
          pconstants,
          on_error,
          true,
          register_built,
          fixpoint_exprl,
          recdefs,
          continue_proof,
        )
      }
      if register_built {
        (
          register_mes(
            interactive_proof,
            fixpoint_expr.fname.v,
            rec_impls,
            wf_mes,
            wf_rel_opt,
            wf_x.map(x => x.v),
            using_lemmas,
            fixpoint_expr.binders,
            fixpoint_expr.rtype,
            body,
            pre_hook,
          ),
          true,
        )
      } else {
        (None, true)
      }
    }
    _ => {
      rec_order.each(o => {
        match o {
          Some({ v: CMeasureRec(_) | CWfRec(_), .. }) =>
            @lib.user_err(
              @lib.str(
                "Cannot use mutual definition with well-founded recursion or measure",
              ),
            )
          _ => ()
        }
      })
      let fixpoint_exprl = recompute_binder_list(fix)
      let fix_names = fixpoint_exprl.map(fe => fe.fname.v)
      // ok all the expressions are structural
      let (recdefs, _rec_impls) = build_newrecursive(fixpoint_exprl)
      let is_rec_ = recdefs.any(r => is_rec(fix_names, r))
      let (lemma, evd, pconstants) = if register_built {
        register_struct(is_rec_, (rec_order, fixpoint_exprl))
      } else {
        (None, @engine.EvarMap::from_env(@library.Global::env()), pconstants)
      }
      let evd = Ref(evd)
      generate_principle(
        Ref(evd.val),
        pconstants,
        on_error,
        false,
        register_built,
        fixpoint_exprl,
        recdefs,
        (fun_num, fnames, all_funs, nparams) => {
          prove_princ_for_struct(
            evd, interactive_proof, fun_num, fnames, all_funs, nparams,
          )
        },
      )
      if register_built {
        derive_inversion(@library.Global::env(), fix_names)
      }
      (lemma, true)
    }
  }
  lemma
}

///|
/// [warn_cannot_define_graph]
pub let warn_cannot_define_graph : @lib.WarnMsg[(@lib.Pp, @lib.Pp)] = @lib.CWarnings::create(
  name="funind-cannot-define-graph",
  category=@lib.CoreCategories::funind(),
  p => {
    let (names, error) = p
    @lib.strbrk("Cannot define graph(s) for ") + @lib.hv(1, names) + error
  },
)

///|
/// [warn_cannot_define_principle]
pub let warn_cannot_define_principle : @lib.WarnMsg[(@lib.Pp, @lib.Pp)] = @lib.CWarnings::create(
  name="funind-cannot-define-principle",
  category=@lib.CoreCategories::funind(),
  p => {
    let (names, error) = p
    @lib.strbrk("Cannot define induction principle(s) for ") +
    @lib.hv(1, names) +
    error
  },
)

///|
/// [e_explain e] (local to [warning_error] and [error_error])
fn gp_e_explain(e : Error) -> @lib.Pp {
  match @lib.Loc::strip(e) {
    ToShow(e) => @lib.spc() + @lib.CErrors::print(e)
    _ =>
      if do_observe() {
        @lib.spc() + @lib.CErrors::print(e)
      } else {
        @lib.mt()
      }
  }
}

///|
/// The names of the functions, separated by commas.
fn gp_pr_names(names : @list.List[String]) -> @lib.Pp {
  @lib.prlist_with_sep(() => @lib.str(",") + @lib.spc(), @printing.pr_id, names)
}

///|
/// [warning_error names e]
fn warning_error(names : @list.List[String], e : Error) -> Unit raise {
  match @lib.Loc::strip(e) {
    BuildingGraph(e) => {
      let names = gp_pr_names(names)
      warn_cannot_define_graph.warn((names, gp_e_explain(e)))
    }
    DefiningPrinciple(e) => {
      let names = gp_pr_names(names)
      warn_cannot_define_principle.warn((names, gp_e_explain(e)))
    }
    _ => raise e
  }
}

///|
/// [error_error names e]
fn error_error(names : @list.List[String], e : Error) -> Unit raise {
  match @lib.Loc::strip(e) {
    BuildingGraph(e) =>
      @lib.user_err(
        @lib.str("Cannot define graph(s) for ") +
        @lib.hv(1, gp_pr_names(names)) +
        gp_e_explain(e),
      )
    _ => raise e
  }
}

///|
/// [exception Stop of Constrexpr.constr_expr] (local to [chop_n_arrow])
priv suberror GpStop {
  GpStop(@interp.ConstrExpr)
}

///|
/// [chop_n_arrow n t]: chops the [n] first arrows in [t] (acts on
/// [Constrexpr.constr_expr]).
fn chop_n_arrow(n : Int32, t : @interp.ConstrExpr) -> @interp.ConstrExpr raise {
  if n <= 0 {
    t
    // If we have already removed all the arrows then return the type
  } else {
    // If not we check the form of [t]
    match t.v {
      CProdN(nal_ta1, t1) => {
        // If we have a forall, two results are possible : either we need to
        // discard more than the number of arrows contained in this product
        // declaration then we just recall [chop_n_arrow] on the remaining
        // number of arrow to chop and [t'] we discard it and recall
        // [chop_n_arrow], either this product contains more arrows than the
        // number we need to chop and then we return the new type
        fn aux(
          n : Int32,
          l : @list.List[@interp.LocalBinderExpr],
        ) -> Int32 raise {
          match l {
            Empty => n
            More(CLocalAssum(nal, _, k, t2), tail=nal_ta1) => {
              let nal_l = nal.length()
              if n >= nal_l {
                aux(n - nal_l, nal_ta1)
              } else {
                let new_t1 = @lib.CAst::make(
                  @interp.ConstrExprR::CProdN(
                    nal_ta1.prepend(
                      CLocalAssum(gp_list_chop(n, nal).1, None, k, t2),
                    ),
                    t1,
                  ),
                )
                raise GpStop(new_t1)
              }
            }
            _ => @lib.anomaly(@lib.str("Not enough products."))
          }
        }

        try {
          let new_n = aux(n, nal_ta1)
          chop_n_arrow(new_n, t1)
        } catch {
          GpStop(t) => t
          e => raise e
        }
      }
      _ => @lib.anomaly(@lib.str("Not enough products."))
    }
  }
}

///|
/// [add_args id new_args] on the binders of a [CProdN] / [CLambdaN].
fn add_args_binder(
  id : String,
  new_args : @list.List[@interp.ConstrExpr],
  b : @interp.LocalBinderExpr,
) -> @interp.LocalBinderExpr raise {
  match b {
    CLocalAssum(nal, r, k, b2) =>
      CLocalAssum(nal, r, k, add_args(id, new_args, b2))
    CLocalDef(na, r, b1, t) => {
      let t = match t {
        Some(t) => Some(add_args(id, new_args, t))
        None => None
      }
      let b1 = add_args(id, new_args, b1)
      CLocalDef(na, r, b1, t)
    }
    CLocalPattern(_) =>
      @lib.user_err(@lib.str("pattern with quote not allowed here."))
  }
}

///|
/// [add_args id new_args c]: replaces the occurrences of the identifier
/// [id] by [id new_args] (right to left, as OCaml evaluates the
/// constructor arguments).
fn add_args(
  id : String,
  new_args : @list.List[@interp.ConstrExpr],
  c : @interp.ConstrExpr,
) -> @interp.ConstrExpr raise {
  let add = (c : @interp.ConstrExpr) => add_args(id, new_args, c)
  let add_opt = (c : @interp.ConstrExpr?) => {
    match c {
      Some(c) => Some(add(c))
      None => None
    }
  }
  c.map(v => {
    match v {
      CRef(qid, _) as b =>
        if @library.qualid_is_ident(qid) && @library.qualid_basename(qid) == id {
          CAppExpl((qid, None), new_args)
        } else {
          b
        }
      CFix(_) | CCoFix(_) => @lib.anomaly(label="add_args ", @lib.str("todo."))
      CProdN(nal, b1) => {
        let b1 = add(b1)
        let nal = nal.map(b => add_args_binder(id, new_args, b))
        CProdN(nal, b1)
      }
      CLambdaN(nal, b1) => {
        let b1 = add(b1)
        let nal = nal.map(b => add_args_binder(id, new_args, b))
        CLambdaN(nal, b1)
      }
      CLetIn(na, b1, t, b2) => {
        let b2 = add(b2)
        let t = add_opt(t)
        let b1 = add(b1)
        CLetIn(na, b1, t, b2)
      }
      CAppExpl((qid, us), exprl) =>
        if @library.qualid_is_ident(qid) && @library.qualid_basename(qid) == id {
          CAppExpl((qid, us), new_args.concat(exprl.map(add)))
        } else {
          CAppExpl((qid, us), exprl.map(add))
        }
      CApp(b, bl) => {
        let bl = bl.map(eo => (add(eo.0), eo.1))
        let b = add(b)
        CApp(b, bl)
      }
      CProj(expl, f, bl, b) => {
        let b = add(b)
        let bl = bl.map(eo => (add(eo.0), eo.1))
        CProj(expl, f, bl, b)
      }
      CCases(sty, b_option, cel, cal) => {
        let cal = cal.map(br => br.map(p => (p.0, add(p.1))))
        let cel = cel.map(x => (add(x.0), x.1, x.2))
        let b_option = add_opt(b_option)
        CCases(sty, b_option, cel, cal)
      }
      CLetTuple(nal, (na, b_option), b1, b2) => {
        let b2 = add(b2)
        let b1 = add(b1)
        let b_option = add_opt(b_option)
        CLetTuple(nal, (na, b_option), b1, b2)
      }
      CIf(b1, (na, b_option), b2, b3) => {
        let b3 = add(b3)
        let b2 = add(b2)
        let b_option = add_opt(b_option)
        let b1 = add(b1)
        CIf(b1, (na, b_option), b2, b3)
      }
      CHole(_)
      | CGenarg(_)
      | CGenargGlob(_)
      | CPatVar(_)
      | CEvar(_)
      | CPrim(_)
      | CSort(_) as b => b
      CCast(b1, k, b2) => {
        let b2 = add(b2)
        let b1 = add(b1)
        CCast(b1, k, b2)
      }
      CRecord(def, pars) => {
        let pars = pars.map(p => (p.0, add(p.1)))
        let def = add_opt(def)
        CRecord(def, pars)
      }
      CNotation(_) => @lib.anomaly(label="add_args ", @lib.str("CNotation."))
      CGeneralization(_) =>
        @lib.anomaly(label="add_args ", @lib.str("CGeneralization."))
      CDelimiters(_) =>
        @lib.anomaly(label="add_args ", @lib.str("CDelimiters."))
      CArray(_) => @lib.anomaly(label="add_args ", @lib.str("CArray."))
    }
  })
}

///|
/// [get_args b t]
fn get_args(
  b : @interp.ConstrExpr,
  t : @interp.ConstrExpr,
) -> (
  @list.List[@interp.LocalBinderExpr],
  @interp.ConstrExpr,
  @interp.ConstrExpr,
) raise {
  match b.v {
    CLambdaN(More(CLocalAssum(nal, _, _k, _ta) as d, tail=rest), b1) => {
      let n = nal.length()
      let t1 = chop_n_arrow(n, t)
      let (nal_tas, b2, t2) = get_args(
        @lib.CAst::make(@interp.ConstrExprR::CLambdaN(rest, b1), loc?=b.loc),
        t1,
      )
      (nal_tas.prepend(d), b2, t2)
    }
    CLambdaN(Empty, b) => (@list.List([]), b, t)
    _ => (@list.List([]), b, t)
  }
}

///|
/// [make_graph f_ref]: the [Generate graph for f] command.
pub fn make_graph(f_ref : @kernel.GlobRef) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (c, c_body) = match f_ref {
    ConstRef(c) =>
      if env.mem_constant(c) {
        (c, env.lookup_constant(c))
      } else {
        @lib.user_err(
          @lib.str("Cannot find ") + @engine.pr_global_env(env, ConstRef(c)),
        )
      }
    _ => @lib.user_err(@lib.str("Not a function reference"))
  }
  match c_body.const_body {
    Undef(_) | Primitive(_) | Symbol(_) | OpaqueDef(_) =>
      @lib.user_err(@lib.str("Cannot build a graph over an axiom!"))
    Def(body) => {
      let (extern_body, extern_type) = {
        let flags = full_printing_flags()
        // OCaml evaluates the pair right to left
        let extern_type = @interp.extern_type(
          flags~,
          env,
          sigma,
          @engine.of_constr(c_body.const_type), // FIXME
        )
        let extern_body = @interp.extern_constr(
          flags~,
          env,
          sigma,
          @engine.of_constr(body),
        )
        (extern_body, extern_type)
      }
      let (nal_tas, b, t) = get_args(extern_body, extern_type)
      let expr_list : @list.List[
        (@lib.CAst[@interp.FixpointOrderExprR]?, @vernac.RecursiveExprGen),
      ] = match b.v {
        CFix(_l_id, fixexprl) => {
          let l = fixexprl.map(fe => {
            let (id, _, recexp, bl, t, b) = fe
            let { loc: _, v: rec_id, } = match gp_option_get(recexp).v {
              CStructRec(id) => id
              CWfRec(id, _) => id
              CMeasureRec(oid, _, _) => gp_option_get(oid)
            }
            let new_args = nal_tas
              .map(b => {
                match b {
                  CLocalDef(_) => @list.List([])
                  CLocalAssum(nal, _, _, _) =>
                    nal.map(n => {
                      @lib.CAst::make(
                        @interp.ConstrExprR::CRef(
                          @library.qualid_of_ident(
                            loc?=n.loc,
                            @engine.name_get_id(n.v),
                          ),
                          None,
                        ),
                        loc?=n.loc,
                      )
                    })
                  CLocalPattern(_) =>
                    abort("Gen_principle.make_graph: assert false")
                }
              })
              .flatten()
            let b1 = add_args(id.v, new_args, b)
            (
              Some(
                @lib.CAst::make(
                  @interp.FixpointOrderExprR::CStructRec(
                    @lib.CAst::make(rec_id),
                  ),
                ),
              ),
              @vernac.RecursiveExprGen::{
                fname: id,
                univs: None,
                binders: nal_tas.concat(bl),
                rtype: t,
                body_def: Some(b1),
                notations: @list.List([]),
              },
            )
          })
          l
        }
        _ => {
          let fname = @lib.CAst::make(c.get_label())
          @list.List([
            (
              None,
              @vernac.RecursiveExprGen::{
                fname,
                univs: None,
                binders: nal_tas,
                rtype: t,
                body_def: Some(b),
                notations: @list.List([]),
              },
            ),
          ])
        }
      }
      let mp = c.get_modpath()
      let expr_list = expr_list.unzip()
      let pstate = do_generate_principle_aux(
        @list.List([(c, @kernel.empty_instance)]),
        error_error,
        false,
        false,
        expr_list,
      )
      guard pstate is None else {
        abort("Gen_principle.make_graph: assertion failed")
      }
      // We register the infos
      expr_list.1.each(fe => {
        add_function(false, @kernel.KerPair::make2(mp, fe.fname.v))
      })
    }
  }
}

// *************** statically typed entrypoints *************************

///|
/// [do_generate_principle_interactive fixl]
pub fn do_generate_principle_interactive(
  fixl : @vernac.FixpointsExpr,
) -> @vernac.DeclareProof raise {
  match
    do_generate_principle_aux(@list.List([]), warning_error, true, true, fixl) {
    Some(lemma) => lemma
    None =>
      @lib.anomaly(
        @lib.str("indfun: leaving no open proof in interactive mode"),
      )
  }
}

///|
/// [do_generate_principle fixl]
pub fn do_generate_principle(fixl : @vernac.FixpointsExpr) -> Unit raise {
  match
    do_generate_principle_aux(@list.List([]), warning_error, true, false, fixl) {
    Some(_lemma) =>
      @lib.anomaly(
        @lib.str("indfun: leaving a goal open in non-interactive mode"),
      )
    None => ()
  }
}

///|
/// [build_scheme fas]: the [Functional Scheme] command.
pub fn build_scheme(
  fas : @list.List[(@lib.CAst[String], @library.Qualid, @engine.QualityOrSet)],
) -> Unit raise {
  let env = @library.Global::env()
  let evd = Ref(@engine.EvarMap::from_env(env))
  let pconstants = fas.map(fa => {
    let (_, f, sort) = fa
    let f_as_constant = @interp.global_with_alias(f) catch {
      e if @lib.Loc::strip(e) is @clib.NotFound =>
        @lib.user_err(
          @lib.str("Cannot find ") + @library.pr_qualid(f) + @lib.str("."),
        )
      e => raise e
    }
    let (evd1, f) = evd.val.fresh_global(env, f_as_constant)
    evd.val = evd1
    let (sigma, _) = @pretyping.type_of(refresh=true, env, evd.val, f)
    evd.val = sigma
    let (c, u) = @engine.dest_const(evd.val, f) catch {
      _ =>
        @lib.user_err(
          @printing.pr_econstr_env(env, evd.val, f) +
          @lib.spc() +
          @lib.str("should be the named of a globally defined function"),
        )
    }
    ((c, u), sort)
  })
  let bodies_types = make_scheme(evd, pconstants)
  gp_list_iter2(fas, bodies_types, (fa, bt) => {
    let (princ_id, _, _) = fa
    let (body, types, univs, opaque_) = bt
    let _ : @kernel.KerPair = {
      let opaque_ = opaque_ is Opaque
      let def_entry = @vernac.definition_entry(univs~, opaque_~, types~, body)
      @vernac.declare_constant(
        loc?=princ_id.loc,
        name=princ_id.v,
        kind=IsProof(Theorem),
        DefinitionEntry(def_entry),
      )
    }
    @vernac.definition_message(princ_id.v)
  })
}

///|
/// [build_case_scheme fa]: the [Functional Case] command.
pub fn build_case_scheme(
  fa : (@lib.CAst[String], @library.Qualid, @engine.QualityOrSet),
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let funs = {
    let (_, f, _) = fa
    try {
      match @interp.global_with_alias(f) {
        ConstRef(c) => c
        IndRef(_) | ConstructRef(_) | VarRef(_) =>
          abort("Gen_principle.build_case_scheme: assert false")
      }
    } catch {
      e if @lib.Loc::strip(e) is @clib.NotFound =>
        @lib.user_err(
          @lib.str("Cannot find ") + @library.pr_qualid(f) + @lib.str("."),
        )
      e => raise e
    }
  }
  let (sigma, (_, u)) = sigma.fresh_constant_instance(env, funs)
  let first_fun = funs
  let funs_mp = first_fun.get_modpath()
  let first_fun_kn = match find_function_infos(first_fun) {
    None => raise NoGraphFound
    Some(finfos) => finfos.graph_ind.mind
  }
  let this_block_funs_indexes = get_funs_constant(funs_mp, first_fun)
  let this_block_funs = this_block_funs_indexes.map(p => (p.0, u))
  let funs_indexes = {
    let this_block_funs_indexes = @list.List(this_block_funs_indexes)
    let eq = (c1 : @kernel.KerPair, c2 : @kernel.KerPair) => c1 == c2
    gp_assoc_f(eq, funs, this_block_funs_indexes)
  }
  let (ind, sf) = {
    let ind = @kernel.Inductive::{ mind: first_fun_kn, idx: funs_indexes, }
    ((ind, @engine.EInstance::empty()), @engine.ESorts::prop()) // FIXME
  }
  let dep = @tactics.default_case_analysis_dependence(env, ind.0)
  let (_sigma, _scheme, scheme_type) = @pretyping.build_case_analysis_scheme(
    env, sigma, ind, dep, sf,
  )
  let (evd, sorts) = @engine.EvarMap::from_env(@library.Global::env()).fresh_sort_in_quality(
    fa.2,
  )
  let princ_name = fa.0
  // OCaml evaluates the arguments right to left: the evar map reference of
  // the proof tactic is created first
  let proof_evd = Ref(@engine.EvarMap::from_env(@library.Global::env()))
  generate_functional_principle(
    Ref(evd),
    @engine.Unsafe::to_constr(scheme_type),
    Some([sorts]),
    Some(princ_name),
    this_block_funs,
    0,
    (all_funs, nparams) => {
      prove_princ_for_struct(proof_evd, false, 0, [funs], all_funs, nparams)
    },
  )
}
