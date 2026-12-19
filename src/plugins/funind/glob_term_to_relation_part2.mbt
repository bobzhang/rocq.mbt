// Port of plugins/funind/glob_term_to_relation.ml, second part: the
// reconstruction of the constructors ([rebuild_cons]), the parameter
// detection and [build_inductive]. See glob_term_to_relation.mbt for the
// deviations.

///|
/// [exception Continue]
priv suberror GtrContinue

///|
/// [is_res r]
fn gtr_is_res(r : @pretyping.GlobConstr) -> Bool {
  match r.get() {
    // [String.sub (Id.to_string id) 0 4 = "_res"], [false] on
    // [Invalid_argument]
    GVar(id) => id.has_prefix("_res")
    _ => false
  }
}

///|
/// [is_gr env c gr]
fn gtr_is_gr(
  env : @kernel.Env,
  c : @pretyping.GlobConstr,
  gr : @kernel.GlobRef,
) -> Bool {
  ignore(env)
  match c.get() {
    GRef(r, _) => r == gr
    _ => false
  }
}

///|
/// [is_gvar c]
fn gtr_is_gvar(c : @pretyping.GlobConstr) -> Bool {
  match c.get() {
    GVar(_) => true
    _ => false
  }
}

///|
/// [same_raw_term env rt1 rt2]
fn gtr_same_raw_term(
  env : @kernel.Env,
  rt1 : @pretyping.GlobConstr,
  rt2 : @pretyping.GlobConstr,
) -> Bool {
  ignore(env)
  match (rt1.get(), rt2.get()) {
    (GRef(r1, _), GRef(r2, _)) => r1 == r2
    (GHole(_), GHole(_)) => true
    _ => false
  }
}

///|
/// [decompose_raw_eq env lhs rhs]
fn gtr_decompose_raw_eq(
  env : @kernel.Env,
  lhs : @pretyping.GlobConstr,
  rhs : @pretyping.GlobConstr,
) -> @list.List[(@pretyping.GlobConstr, @pretyping.GlobConstr)] raise {
  fn decompose_raw_eq(
    lhs : @pretyping.GlobConstr,
    rhs : @pretyping.GlobConstr,
    acc : @list.List[(@pretyping.GlobConstr, @pretyping.GlobConstr)],
  ) -> @list.List[(@pretyping.GlobConstr, @pretyping.GlobConstr)] raise {
    let p_rhs = gtr_pr_glob_constr_env(env, rhs)
    let p_lhs = gtr_pr_glob_constr_env(env, lhs)
    gtr_observe(@lib.str("decomposing eq for ") + p_lhs + @lib.str(" ") + p_rhs)
    let (rhd, lrhs) = glob_decompose_app(rhs)
    let (lhd, llhs) = glob_decompose_app(lhs)
    gtr_observe(@lib.str("lhd := ") + gtr_pr_glob_constr_env(env, lhd))
    gtr_observe(@lib.str("rhd := ") + gtr_pr_glob_constr_env(env, rhd))
    gtr_observe(@lib.str("llhs := ") + @lib.int(llhs.length()))
    gtr_observe(@lib.str("lrhs := ") + @lib.int(lrhs.length()))
    let sllhs = llhs.length()
    let slrhs = lrhs.length()
    if gtr_same_raw_term(env, lhd, rhd) && sllhs == slrhs {
      gtr_list_fold_right2(decompose_raw_eq, llhs, lrhs, acc)
    } else {
      acc.prepend((lhs, rhs))
    }
  }

  decompose_raw_eq(lhs, rhs, @list.List([]))
}

///|
/// [EConstr.push_rel (LocalAssum (make_annot n ERelevance.relevant, t))
/// env] (TODO relevance)
fn gtr_push_rel_assum(
  env : @kernel.Env,
  n : @kernel.Name,
  t : @kernel.Constr,
) -> @kernel.Env {
  @engine.push_rel(
    LocalAssum(@kernel.BinderAnnot::make(n, @engine.ERelevance::relevant()), t),
    env,
  )
}

///|
/// [rebuild_cons env nb_args relname args crossed_types depth rt]: the
/// second phase, which reconstructs the real type of the constructor:
/// rebuild the globalized constructors expression, eliminates some
/// meaningless equalities, applies some rewrites...
fn gtr_rebuild_cons_aux(
  env : @kernel.Env,
  nb_args : Int32,
  relname : String,
  args : @list.List[@pretyping.GlobConstr],
  crossed_types : @list.List[@pretyping.GlobConstr],
  depth : Int32,
  rt : @pretyping.GlobConstr,
) -> (@pretyping.GlobConstr, @sorted_set.SortedSet[String]) raise {
  gtr_observe(@lib.str("rebuilding : ") + gtr_pr_glob_constr_env(env, rt))
  match rt.get() {
    GProd(n, _, _, t, b) => {
      let new_crossed_types = crossed_types.prepend(t)
      // the [_] case and the [with Continue] handler of the last [eq] case
      fn prod_default() -> (
        @pretyping.GlobConstr,
        @sorted_set.SortedSet[String],
      ) raise {
        gtr_observe(
          @lib.str("computing new type for prod : ") +
          gtr_pr_glob_constr_env(env, rt),
        )
        let (t1, _) = gtr_understand(env, t)
        let new_env = gtr_push_rel_assum(env, n, t1)
        let (new_b, id_to_exclude) = gtr_rebuild_cons_aux(
          new_env,
          nb_args,
          relname,
          args,
          new_crossed_types,
          depth + 1,
          b,
        )
        match n {
          Name(id) if id_to_exclude.contains(id) && depth >= nb_args =>
            (new_b, gtr_filter_not_free_in(t, id_to_exclude).remove(id))
          _ => (mk_gprod(n, t, new_b), gtr_filter_not_free_in(t, id_to_exclude))
        }
      }

      match t.get() {
        GApp(res_rt, args1) if gtr_is_res(res_rt) => {
          let (arg, args1_tl) = match args1 {
            More(a, tail=tl) => (a, tl)
            Empty => raise Failure("hd")
          }
          match arg.get() {
            GVar(this_relname) => {
              // The next call to mk_rel_id is valid since we are
              // constructing the graph. Ensures by: obvious
              let new_t = mk_gapp(
                mk_gvar(mk_rel_id(this_relname)),
                args1_tl.concat(@list.List([res_rt])),
              )
              let (t1, _) = gtr_understand(env, new_t)
              // TODO relevance
              let new_env = gtr_push_rel_assum(env, n, t1)
              let (new_b, id_to_exclude) = gtr_rebuild_cons_aux(
                new_env,
                nb_args,
                relname,
                args,
                new_crossed_types,
                depth + 1,
                b,
              )
              let s = gtr_filter_not_free_in(t, id_to_exclude)
              (mk_gprod(n, new_t, new_b), s)
            }
            // the first args is the name of the function!
            _ => abort("Glob_term_to_relation.rebuild_cons: assert false")
          }
        }
        GApp(eq_as_ref, More(ty, tail=More(id, tail=More(rt, tail=Empty)))) if gtr_is_gvar(
            id,
          ) &&
          gtr_is_gr(env, eq_as_ref, @library.lib_ref("core.eq.type")) &&
          n == Anonymous => {
          let loc1 = rt.loc
          let loc2 = eq_as_ref.loc
          let loc3 = id.loc
          let id = match id.get() {
            GVar(id) => id
            _ => abort("Glob_term_to_relation.rebuild_cons: assert false")
          }
          fn attempt() -> (@pretyping.GlobConstr, @sorted_set.SortedSet[String]) raise {
            gtr_observe(
              @lib.str("computing new type for eq : ") +
              gtr_pr_glob_constr_env(env, rt),
            )
            //FIXME
            let t1 = gtr_understand(env, t).0 catch {
                e if @lib.CErrors::noncritical(e) => raise GtrContinue
                e => raise e
              }
            let is_in_b = is_free_in(id, b)
            let _keep_eq = !args.any(a => is_free_in(id, a)) ||
              is_in_b ||
              crossed_types.any(a => is_free_in(id, a))
            let new_args = args.map(a => replace_var_by_term(id, rt, a))
            let subst_b = if is_in_b {
              b
            } else {
              replace_var_by_term(id, rt, b)
            }
            // TODO relevance
            let new_env = gtr_push_rel_assum(env, n, t1)
            let (new_b, id_to_exclude) = gtr_rebuild_cons_aux(
              new_env,
              nb_args,
              relname,
              new_args,
              new_crossed_types,
              depth + 1,
              subst_b,
            )
            (mk_gprod(n, t, new_b), id_to_exclude)
          }

          attempt() catch {
            GtrContinue => {
              let jmeq : @kernel.GlobRef = IndRef(
                @engine.dest_ind(@engine.EvarMap::empty(), jmeq()).0,
              )
              let (ty1, _) = gtr_understand(env, ty)
              let (ind, args1) = match
                @pretyping.find_inductive(
                  env,
                  @engine.EvarMap::from_env(env),
                  ty1,
                ) {
                Some(x) => x
                None => raise @clib.NotFound
              }
              let (mib, _) = @kernel.lookup_mind_specif(env, ind.0)
              let nparam = mib.mind_nparams
              let (params, arg1) = gtr_list_chop(nparam, args1)
              let holes = @list.List::repeat(
                args1.length() - nparam,
                mk_ghole(),
              )
              // XXX should we use full printing flags?
              let params_rt = params.map(p => {
                gtops_detype_now(env, @engine.EvarMap::from_env(env), p)
              })
              let rt_typ = gtops_mk(
                GApp(
                  gtops_mk(GRef(IndRef(ind.0), None)),
                  params_rt.concat(holes),
                ),
              )
              let eq1 = gtops_mk(
                GApp(
                  gtops_mk(GRef(jmeq, None), loc?=loc2),
                  @list.List([ty, gtops_mk(GVar(id), loc?=loc3), rt_typ, rt]),
                ),
                loc?=loc1,
              )
              gtr_observe(
                @lib.str("computing new type for jmeq : ") +
                gtr_pr_glob_constr_env(env, eq1),
              )
              let (eq1_as_constr, _) = gtr_understand(env, eq1)
              gtr_observe(@lib.str(" computing new type for jmeq : done"))
              let sigma = @engine.EvarMap::from_env(env)
              let new_args = match @engine.kind(sigma, eq1_as_constr) {
                App(_, [_, _, ty, _]) => {
                  let ty = @list.List(@engine.dest_app(sigma, ty).1)
                  let ty1 = gtr_list_chop(nparam, ty).1
                  gtr_list_fold_left2(
                    (
                      acc : @list.List[(String, @pretyping.GlobConstr)],
                      var_as_constr : @kernel.Constr,
                      arg : @kernel.Constr,
                    ) => {
                      if @engine.is_rel(sigma, var_as_constr) {
                        let na = env
                          .lookup_rel(@engine.dest_rel(sigma, var_as_constr))
                          .name()
                        match na {
                          Anonymous => acc
                          Name(id1) =>
                            acc.prepend(
                              (
                                id1,
                                // XXX should we use full printing flags?
                                gtops_detype_now(
                                  env,
                                  @engine.EvarMap::from_env(env),
                                  arg,
                                ),
                              ),
                            )
                        }
                      } else if @engine.is_var(sigma, var_as_constr) {
                        // XXX should we use full printing flags?
                        let arg_rt = gtops_detype_now(
                          env,
                          @engine.EvarMap::from_env(env),
                          arg,
                        )
                        acc.prepend(
                          (@engine.dest_var(sigma, var_as_constr), arg_rt),
                        )
                      } else {
                        acc
                      }
                    },
                    @list.List([]),
                    arg1,
                    ty1,
                  )
                }
                _ => abort("Glob_term_to_relation.rebuild_cons: assert false")
              }
              let is_in_b = is_free_in(id, b)
              let _keep_eq = !args.any(a => is_free_in(id, a)) ||
                is_in_b ||
                crossed_types.any(a => is_free_in(id, a))
              let new_args = new_args
                .prepend((id, rt))
                .fold(init=args, (args, x) => {
                  let (id, rt) = x
                  args.map(a => replace_var_by_term(id, rt, a))
                })
              let subst_b = if is_in_b {
                b
              } else {
                replace_var_by_term(id, rt, b)
              }
              let new_env = {
                let (t1, _) = gtr_understand(env, eq1)
                // TODO relevance
                gtr_push_rel_assum(env, n, t1)
              }
              let (new_b, id_to_exclude) = gtr_rebuild_cons_aux(
                new_env,
                nb_args,
                relname,
                new_args,
                new_crossed_types,
                depth + 1,
                subst_b,
              )
              (mk_gprod(n, eq1, new_b), id_to_exclude)
              // J.F:. keep this comment it explain how to remove some
              // meaningless equalities
              // if keep_eq then
              //   mkGProd(n,t,new_b),id_to_exclude
              // else new_b, Id.Set.add id id_to_exclude
            }
            e => raise e
          }
        }
        GApp(eq_as_ref, More(_, tail=More(rt1, tail=More(rt2, tail=Empty)))) if gtr_is_gr(
            env,
            eq_as_ref,
            @library.lib_ref("core.eq.type"),
          ) &&
          n == Anonymous => {
          fn attempt() -> (@pretyping.GlobConstr, @sorted_set.SortedSet[String]) raise {
            let l = gtr_decompose_raw_eq(env, rt1, rt2)
            if l.length() > 1 {
              let new_rt = l.fold(init=b, (acc, x) => {
                let (lhs, rhs) = x
                mk_gprod(
                  Anonymous,
                  mk_gapp(
                    mk_gref(@library.lib_ref("core.eq.type")),
                    @list.List([mk_ghole(), lhs, rhs]),
                  ),
                  acc,
                )
              })
              gtr_rebuild_cons_aux(
                env, nb_args, relname, args, crossed_types, depth, new_rt,
              )
            } else {
              raise GtrContinue
            }
          }

          attempt() catch {
            GtrContinue => prod_default()
            e => raise e
          }
        }
        _ => prod_default()
      }
    }
    GLambda(n, _, k, t, b) => {
      let new_crossed_types = crossed_types.prepend(t)
      gtr_observe(
        @lib.str("computing new type for lambda : ") +
        gtr_pr_glob_constr_env(env, rt),
      )
      let (t1, _) = gtr_understand(env, t)
      match n {
        Name(id) => {
          // TODO relevance
          let new_env = gtr_push_rel_assum(env, n, t1)
          let (new_b, id_to_exclude) = gtr_rebuild_cons_aux(
            new_env,
            nb_args,
            relname,
            args.concat(@list.List([mk_gvar(id)])),
            new_crossed_types,
            depth + 1,
            b,
          )
          if id_to_exclude.contains(id) && depth >= nb_args {
            (new_b, gtr_filter_not_free_in(t, id_to_exclude).remove(id))
          } else {
            let s = gtr_filter_not_free_in(t, id_to_exclude)
            (gtops_mk(GProd(n, None, k, t, new_b)), s)
          }
        }
        // We have renamed all the anonymous functions during alpha_renaming
        // phase
        _ =>
          @lib.anomaly(@lib.str("Should not have an anonymous function here."))
      }
    }
    GLetIn(n, _, v, t, b) => {
      let t = match t {
        None => v
        Some(t) => gtops_mk(GCast(v, Some(DEFAULTcast), t), loc?=rt.loc)
      }
      let evd = @engine.EvarMap::from_env(env)
      let (t1, ctx) = @pretyping.understand(env, evd, t)
      let evd = @engine.EvarMap::from_ustate(ctx)
      let type_t1 = @pretyping.get_type_of(env, evd, t1)
      let new_env = @engine.push_rel(
        LocalDef(
          @kernel.BinderAnnot::make(n, @engine.ERelevance::relevant()),
          t1,
          type_t1,
        ),
        env,
      )
      let (new_b, id_to_exclude) = gtr_rebuild_cons_aux(
        new_env,
        nb_args,
        relname,
        args,
        crossed_types.prepend(t),
        depth + 1,
        b,
      )
      match n {
        Name(id) if id_to_exclude.contains(id) && depth >= nb_args =>
          (new_b, gtr_filter_not_free_in(t, id_to_exclude).remove(id))
        _ => {
          // HOPING IT WOULD WORK
          let s = gtr_filter_not_free_in(t, id_to_exclude)
          (gtops_mk(GLetIn(n, None, t, None, new_b)), s)
        }
      }
    }
    GLetTuple(nal, (na, rto), t, b) => {
      if rto is Some(_) {
        abort("Glob_term_to_relation.rebuild_cons: assertion failed")
      }
      let (new_t, id_to_exclude1) = gtr_rebuild_cons_aux(
        env, nb_args, relname, args, crossed_types, depth, t,
      )
      let (t1, _) = gtr_understand(env, new_t)
      // TODO relevance
      let new_env = gtr_push_rel_assum(env, na, t1)
      let (new_b, id_to_exclude) = gtr_rebuild_cons_aux(
        new_env,
        nb_args,
        relname,
        args,
        crossed_types.prepend(t),
        depth + 1,
        b,
      )
      let s = gtr_filter_not_free_in(t, id_to_exclude.union(id_to_exclude1))
      (gtops_mk(GLetTuple(nal, (na, None), t, new_b)), s)
    }
    _ =>
      (
        mk_gapp(mk_gvar(relname), args.concat(@list.List([rt]))),
        @sorted_set.SortedSet::empty(),
      )
  }
}

///|
/// [rebuild_cons env nb_args relname args crossed_types rt] (debugging
/// wrapper)
fn gtr_rebuild_cons(
  env : @kernel.Env,
  nb_args : Int32,
  relname : String,
  args : @list.List[@pretyping.GlobConstr],
  crossed_types : @list.List[@pretyping.GlobConstr],
  rt : @pretyping.GlobConstr,
) -> (@pretyping.GlobConstr, @sorted_set.SortedSet[String]) raise {
  let res = gtr_rebuild_cons_aux(
    env, nb_args, relname, args, crossed_types, 0, rt,
  )
  res
}

///|
/// [compute_cst_params relnames params gt]: naive implementation of
/// parameter detection. A parameter is an argument which is only preceded
/// by parameters and whose calls are all syntactically equal.
///
/// TODO: Find a valid way to deal with implicit arguments here!
fn gtr_compute_cst_params(
  relnames : @sorted_set.SortedSet[String],
  params : @list.List[
    (@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?),
  ],
  gt : @pretyping.GlobConstr,
) -> @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)] raise {
  let rec_ = (params, x) => gtr_compute_cst_params(relnames, params, x)
  match gt.get() {
    GRef(_)
    | GVar(_)
    | GEvar(_)
    | GPatVar(_)
    | GInt(_)
    | GFloat(_)
    | GString(_) => params
    GApp(f, args) =>
      match f.get() {
        GVar(relname1) if relnames.contains(relname1) =>
          gtr_compute_cst_params_from_app(@list.List([]), params, args)
        _ => args.prepend(f).fold(init=params, rec_)
      }
    GProj(_, args, c) => args.concat(@list.List([c])).fold(init=params, rec_)
    GLambda(_, _, _, t, b) | GProd(_, _, _, t, b) | GLetTuple(_, _, t, b) => {
      let t_params = rec_(params, t)
      rec_(t_params, b)
    }
    GLetIn(_, _, v, t, b) => {
      let v_params = rec_(params, v)
      let t_params = match t {
        None => v_params
        Some(t) => rec_(v_params, t)
      }
      rec_(t_params, b)
    }
    // If there is still cases at this point they can only be
    // discrimination ones
    GCases(_) => params
    GSort(_) => params
    GHole(_) => params
    GGenarg(_) => params
    GIf(_) | GRec(_) | GCast(_) | GArray(_) =>
      @lib.user_err(@lib.str("Unhandled case."))
  }
}

///|
/// [compute_cst_params_from_app acc (params, rtl)]
fn gtr_compute_cst_params_from_app(
  acc : @list.List[
    (@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?),
  ],
  params : @list.List[
    (@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?),
  ],
  rtl : @list.List[@pretyping.GlobConstr],
) -> @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)] {
  let is_gid = (id : String, c : @pretyping.GlobConstr) => {
    match c.get() {
      GVar(id1) => id == id1
      _ => false
    }
  }
  match (params, rtl) {
    // the rel has at least nargs + 1 arguments !
    (More(_), Empty) =>
      abort("Glob_term_to_relation.compute_cst_params_from_app: assert false")
    (More((Name(id), _, None) as param, tail=params1), More(c, tail=rtl1)) if is_gid(
        id, c,
      ) => gtr_compute_cst_params_from_app(acc.prepend(param), params1, rtl1)
    _ => acc.rev()
  }
}

///|
/// [compute_params_name relnames args csts]
fn gtr_compute_params_name(
  relnames : @sorted_set.SortedSet[String],
  args : Array[
    @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)],
  ],
  csts : Array[@list.List[(String, @pretyping.GlobConstr)]],
) -> @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)] raise {
  let rels_params = []
  for i, args in args {
    rels_params.push(
      gtr_array_get(csts, i).fold(init=args, (params, x) => {
        let (_, cst) = x
        gtr_compute_cst_params(relnames, params, cst)
      }),
    )
  }
  let l : Ref[
    @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)],
  ] = { val: @list.List([]), }
  fn iter() -> Unit raise {
    for i, param in gtr_array_get(rels_params, 0) {
      let (n, nt, typ) = param
      let mut all = true
      for l in rels_params {
        let (n1, nt1, typ1) = match l.nth(i) {
          Some(x) => x
          None => raise Failure("nth")
        }
        let eq = n == n1 &&
          @pretyping.glob_constr_eq(nt, nt1) &&
          (match (typ, typ1) {
            (None, None) => true
            (Some(a), Some(b)) => @pretyping.glob_constr_eq(a, b)
            _ => false
          })
        if !eq {
          all = false
          break
        }
      }
      if all {
        l.val = l.val.prepend(param)
      }
    }
  }

  iter() catch {
    e if @lib.CErrors::noncritical(e) => ()
    e => raise e
  }
  l.val.rev()
}

///|
/// [CAst.make ?loc e] for constr expressions.
fn gtr_mk_cexpr(r : @interp.ConstrExprR, loc? : @lib.Loc) -> @interp.ConstrExpr {
  @lib.CAst::make(r, loc?)
}

///|
/// [rebuild_return_type rt]
fn gtr_rebuild_return_type(rt : @interp.ConstrExpr) -> @interp.ConstrExpr {
  let loc = rt.loc
  match rt.v {
    CProdN(n, t1) => gtr_mk_cexpr(CProdN(n, gtr_rebuild_return_type(t1)), loc?)
    CLetIn(na, v, t, t1) =>
      gtr_mk_cexpr(CLetIn(na, v, t, gtr_rebuild_return_type(t1)), loc?)
    _ =>
      gtr_mk_cexpr(
        CProdN(
          @list.List([
            CLocalAssum(
              @list.List([@lib.CAst::make(@kernel.Name::Anonymous)]),
              None,
              Default(Explicit),
              rt,
            ),
          ]),
          gtr_mk_cexpr(CSort(@interp.expr_type_sort)),
        ),
        loc?,
      )
  }
}

///|
/// [Constrextern.extern_glob_constr (extern_env_full_printing ()) t]
fn gtr_extern(t : @pretyping.GlobConstr) -> @interp.ConstrExpr raise {
  @interp.extern_glob_constr(extern_env_full_printing(), t)
}

///|
/// The arities of the graphs ([rel_arity] in [do_build_inductive]):
/// [rel_first_args] in front of [rebuild_return_type returned_type].
fn gtr_rel_arity(
  rel_first_args : @list.List[
    (@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?),
  ],
  returned_type : @interp.ConstrExpr,
) -> @interp.ConstrExpr raise {
  // the initial accumulator is evaluated first
  let init = gtr_rebuild_return_type(returned_type)
  rel_first_args
  .rev()
  .fold(init~, (acc, x) => {
    let (n, t, typ) = x
    match typ {
      Some(typ) => {
        // OCaml evaluates the tuple right to left
        let typ1 = gtr_extern(typ)
        let t1 = gtr_extern(t)
        gtr_mk_cexpr(CLetIn(@lib.CAst::make(n), t1, Some(typ1), acc))
      }
      None =>
        gtr_mk_cexpr(
          CProdN(
            @list.List([
              CLocalAssum(
                @list.List([@lib.CAst::make(n)]),
                None,
                @interp.default_binder_kind,
                gtr_extern(t),
              ),
            ]),
            acc,
          ),
        )
    }
  })
}

///|
/// The inductive declarations of [do_build_inductive] repacked as a
/// [VernacInductive] (for the error message).
fn gtr_repack_rel_inds(
  rel_inds : @list.List[
    (
      (
        @lib.CAst[String],
        (
          @list.List[@interp.LocalBinderExpr],
          @list.List[@interp.LocalBinderExpr]?,
        ),
        @interp.ConstrExpr?,
        @list.List[
          (
            (
              @list.List[@lib.CAst[(String, @vernac.VernacFlagValue)]],
              @vernac.CoercionFlag,
              @vernac.InstanceFlag,
            ),
            (@lib.CAst[String], @interp.ConstrExpr),
          ),
        ],
      ),
      @list.List[@vernac.NotationDeclaration],
    ),
  ],
) -> @vernac.VernacControl {
  let repacked_rel_inds = rel_inds.map(x => {
    let ((a, b, c, l), ntn) = x
    (
      (
        (@vernac.CoercionFlag::NoCoercion, (a, None)),
        b,
        c,
        @vernac.ConstructorListOrRecordDeclExpr::Constructors(l),
      ),
      ntn,
    )
  })
  @lib.CAst::make({
    control: @list.List([]),
    attrs: @list.List([]),
    expr: VernacSynPure(VernacInductive(Inductive_kw, repacked_rel_inds)),
  })
}

///|
/// [do_build_inductive evd funconstants funsargs returned_types rtl]
fn gtr_do_build_inductive(
  evd : @engine.EvarMap,
  funconstants : @list.List[(@kernel.KerPair, @kernel.Instance)],
  funsargs : @list.List[
    @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)],
  ],
  returned_types : @list.List[@interp.ConstrExpr],
  rtl : @list.List[@pretyping.GlobConstr],
) -> Unit raise {
  let funnames = funconstants.map(c => c.0.get_label())
  let funnames_as_set = funnames
    .rev()
    .fold(init=@sorted_set.SortedSet::empty(), (s, id) => s.insert(id))
  let funnames = funnames.to_array()
  let funsargs = funsargs.to_array()
  let returned_types = returned_types.to_array()
  // alpha_renaming of the body to prevent variable capture during
  // manipulation
  let rtl_alpha = rtl.map(rt => expand_as(alpha_rt(@list.List([]), rt)))
  let rta = rtl_alpha.to_array()
  // The next call to mk_rel_id is valid since we are constructing the
  // graph. Ensures by: obvious
  let relnames = funnames.map(mk_rel_id)
  let relnames_as_set = relnames.rev_fold(init=@sorted_set.SortedSet::empty(), (
    s,
    id,
  ) => s.insert(id))
  // Construction of the pseudo constructors
  let funconstants_a = funconstants.to_array()
  if funnames.length() != funconstants_a.length() {
    raise @clib.InvalidArgument("Array.fold_right2")
  }
  let mut evd = evd
  let mut env = @library.Global::env()
  for i = funnames.length() - 1; i >= 0; i = i - 1 {
    let id = funnames[i]
    let (c, u) = funconstants_a[i]
    let u = @engine.EInstance::make(u)
    let (evd1, t) = @pretyping.type_of(env, evd, @engine.mk_const_u(c, u))
    evd = evd1
    env = @engine.push_named(
      ProofVar,
      NLocalAssum(id, @engine.ERelevance::relevant(), t),
      env,
    )
  }
  let evd = evd
  let env = env
  // we solve and replace the implicits
  let rta = {
    let res = []
    for i, rt in rta {
      let (c, u) = gtr_array_get(funconstants_a, i)
      let (_, t) = @pretyping.type_of(env, evd, @engine.mk_const_u(c, u))
      res.push(resolve_and_replace_implicits(t, env, evd, rt))
    }
    res
  }
  let resa = []
  for rt in rta {
    resa.push(gtr_build_entry_lc(env, evd, funnames_as_set, @list.List([]), rt))
  }
  let env_with_graphs = {
    // We need to lift back our work topconstr but only with all
    // information. We mimic a Set Printing All. Then save the graphs and
    // reset Printing options to their primitive values
    let rel_arities = []
    for i, funargs in funsargs {
      // Rebuilding arities (with parameters)
      rel_arities.push(gtr_rel_arity(funargs, gtr_array_get(returned_types, i)))
    }
    if relnames.length() != rel_arities.length() {
      raise @clib.InvalidArgument("Array.fold_left2")
    }
    let mut env = env
    for i, rel_name in relnames {
      let rel_ar = rel_arities[i]
      let rex = @interp.interp_constr(env, evd, rel_ar).0
      // TODO relevance
      let r = @engine.ERelevance::relevant()
      env = @engine.push_named(ProofVar, NLocalAssum(rel_name, r, rex), env)
    }
    env
  }
  // and of the real constructors
  let constr = (i : Int32, res : GtrReturn[@pretyping.GlobConstr]) => {
    res.result.map(result => {
      let rt = gtr_compose_glob_context(result.context, result.value)
      let nb_args = gtr_array_get(funsargs, i).length()
      gtr_rebuild_cons(
        env_with_graphs,
        nb_args,
        gtr_array_get(relnames, i),
        @list.List([]),
        @list.List([]),
        rt,
      ).0
    })
  }
  // adding names to constructors
  let next_constructor_id : Ref[Int32] = { val: -1, }
  let mk_constructor_id = (i : Int32) => {
    next_constructor_id.val += 1
    // The next call to mk_rel_id is valid since we are constructing the
    // graph. Ensures by: obvious
    mk_rel_id(gtr_array_get(funnames, i)) +
    "_" +
    next_constructor_id.val.to_string()
  }
  let rel_constructors = []
  for i, rt in resa {
    next_constructor_id.val = -1
    let cs = constr(i, rt)
    rel_constructors.push(cs.map(constr => (mk_constructor_id(i), constr)))
  }
  // Computing the set of parameters if asked
  let rels_params = gtr_compute_params_name(
    relnames_as_set, funsargs, rel_constructors,
  )
  let nrel_params = rels_params.length()
  // Taking into account the parameters in constructors
  let rel_constructors = {
    let res = []
    for l in rel_constructors {
      res.push(
        l.map(x => {
          let (id, rt) = x
          (id, chop_rprod_n(nrel_params, rt).1)
        }),
      )
    }
    res
  }
  // We need to lift back our work topconstr but only with all information
  // We mimic a Set Printing All. Then save the graphs and reset Printing
  // options to their primitive values
  let rel_arities = []
  for i, funargs in funsargs {
    // Rebuilding arities (with parameters)
    let rel_first_args = gtr_list_chop(nrel_params, funargs).1
    rel_arities.push(
      gtr_rel_arity(rel_first_args, gtr_array_get(returned_types, i)),
    )
  }
  let rel_params_ids = rels_params.fold(init=@list.List([]), (acc, x) => {
    let (na, _, _) = x
    match na {
      Anonymous => acc
      Name(id) => acc.prepend(id)
    }
  })
  let rel_params : @list.List[@interp.LocalBinderExpr] = rels_params.map(x => {
    let (n, t, typ) = x
    match typ {
      Some(typ) => {
        // OCaml evaluates the tuple right to left
        let typ1 = gtr_extern(typ)
        let t1 = gtr_extern(t)
        CLocalDef(@lib.CAst::make(n), None, t1, Some(typ1))
      }
      None =>
        CLocalAssum(
          @list.List([@lib.CAst::make(n)]),
          None,
          @interp.default_binder_kind,
          gtr_extern(t),
        )
    }
  })
  let ext_rels_constructors = []
  for l in rel_constructors {
    ext_rels_constructors.push(
      l.map(x => {
        let (id, t) = x
        (
          (
            @list.List([]),
            @vernac.CoercionFlag::NoCoercion,
            @vernac.InstanceFlag::NoInstance,
          ),
          (
            @lib.CAst::make(id),
            @interp.extern_glob_type(
              extern_env_full_printing(),
              // zeta_normalize
              alpha_rt(rel_params_ids, t),
            ),
          ),
        )
      }),
    )
  }
  let rel_inds = {
    let res = []
    for i, ext_rel_constructors in ext_rels_constructors {
      res.push(
        (
          (
            @lib.CAst::make(gtr_array_get(relnames, i)),
            (rel_params, None),
            Some(gtr_array_get(rel_arities, i)),
            ext_rel_constructors,
          ),
          @list.List([]),
        ),
      )
    }
    @list.List(res)
  }
  try {
    let flags : @vernac.ComInductiveFlags = {
      poly: @engine.PolyFlags::default(),
      template: Some(false),
      finite: Finite,
      mode: None,
      schemes: DefaultSchemes,
    }
    without_implicit_declarations(() => {
      @lib.Flags::silently(
        _ => {
          @vernac.do_mutual_inductive(
            flags~,
            None,
            rel_inds,
            private_ind=false,
            uniform=NonUniformParameters,
          )
        },
        (),
      )
    })
  } catch {
    e =>
      match @lib.Loc::strip(e) {
        @lib.UserError(_, msg) => {
          let msg = @lib.str("while trying to define") +
            @lib.spc() +
            @vernac.pr_vernac(gtr_repack_rel_inds(rel_inds)) +
            @lib.fnl() +
            msg
          gtr_observe(msg)
          raise e
        }
        _ => {
          let msg = @lib.str("while trying to define") +
            @lib.spc() +
            @vernac.pr_vernac(gtr_repack_rel_inds(rel_inds)) +
            @lib.fnl() +
            @lib.CErrors::print(e)
          gtr_observe(msg)
          raise e
        }
      }
  }
}

///|
/// [build_inductive evd funconstants funsargs returned_types rtl]:
/// constructs and saves the graphs of the functions [funconstants] taking
/// [funsargs] as arguments and returning [returned_types] using bodies
/// [rtl].
pub fn build_inductive(
  evd : @engine.EvarMap,
  funconstants : @list.List[(@kernel.KerPair, @kernel.Instance)],
  funsargs : @list.List[
    @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)],
  ],
  returned_types : @list.List[@interp.ConstrExpr],
  rtl : @list.List[@pretyping.GlobConstr],
) -> Unit raise {
  // XXX pass functionally (is it just the marked XXX near Detype.current
  // calls?)
  let pu = @pretyping.print_universes.val
  try {
    @pretyping.print_universes.val = true
    gtr_do_build_inductive(evd, funconstants, funsargs, returned_types, rtl)
    @pretyping.print_universes.val = pu
  } catch {
    e if @lib.CErrors::noncritical(e) => {
      @pretyping.print_universes.val = pu
      raise BuildingGraph(e)
    }
    e => raise e
  }
}
