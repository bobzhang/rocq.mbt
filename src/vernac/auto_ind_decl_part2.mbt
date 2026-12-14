// Port of vernac/auto_ind_decl.ml, second part: the Boolean->Leibniz
// ("dec_bl"), Leibniz->Boolean ("dec_lb") and decidable equality
// ("eq_dec") schemes, and the installation of [eq_dec_scheme_kind] in
// Equality. See auto_ind_decl.mbt for the deviations.

///|
/// [destruct_ind env sigma c]: tries to get the [inductive] of a constr;
/// the constr should be [Ind i] or [App(Ind i,[|args|])].
fn aid_destruct_ind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), Array[@kernel.Constr]) raise {
  let (c, v) = @pretyping.whd_all_stack(env, sigma, c)
  (@engine.dest_ind(sigma, c), v.to_array())
}

///|
/// [bl_scheme_kind_aux]: forward reference to [bl_scheme_kind] (set in
/// [fn init]).
let aid_bl_scheme_kind_aux : Ref[
  () -> @tactics.SchemeKind[@tactics.Mutual] raise,
] = Ref(() => raise Failure("Undefined"))

///|
/// [lb_scheme_kind_aux]: forward reference to [lb_scheme_kind] (set in
/// [fn init]).
let aid_lb_scheme_kind_aux : Ref[
  () -> @tactics.SchemeKind[@tactics.Mutual] raise,
] = Ref(() => raise Failure("Undefined"))

// In the following, avoid is the list of names to avoid. If the args of the
// Inductive type are A1 ... An then avoid should be
// [| lb_An ... lb _A1  (resp. bl_An ... bl_A1)
//    eq_An .... eq_A1 An ... A1 |]
// so from Ai we can find the correct eq_Ai bl_ai or lb_ai

///|
/// OCaml's [a.(i)]: raises [Invalid_argument "index out of bounds"]
/// (noncritical) when [i] is out of bounds.
fn[T] aid_array_get(a : Array[T], i : Int32) -> T raise {
  if i < 0 || i >= a.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  a[i]
}

///|
/// The local [do_arg] of [do_replace_lb] ([suffix] = "_lb") and
/// [do_replace_bl] ([suffix] = "_bl").
fn aid_do_arg(
  suffix : String,
  avoid : Array[String],
  narg : Int32,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hd : (@kernel.Inductive, @kernel.Instance),
  v : @kernel.Constr,
  offset : Int32,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, v) {
    Var(s) => {
      let x = narg * offset
      let n = avoid.length()
      fn find(i : Int32) -> String raise {
        if aid_array_get(avoid, n - i) == s {
          aid_array_get(avoid, n - i - x)
        } else if i < n {
          find(i + 1)
        } else {
          @lib.user_err(
            @lib.str("Var ") + @lib.str(s) + @lib.str(" seems unknown."),
          )
        }
      }

      Var(find(1))
    }
    Const(cst, u) => {
      // Works in specific situations where the args have to be already
      // declared as a Parameter (see example "J" in test file
      // SchemeEquality.v); We assume the parameter to have the same
      // polymorphic arity as cst
      let lbl = cst.get_label()
      let newlbl = if offset == 1 { "eq_" + lbl } else { lbl + suffix }
      let newcst = aid_change_label(cst, newlbl)
      if env.mem_constant(newcst) {
        Const(newcst, u)
      } else {
        raise ConstructorWithNonParametricInductiveType(hd.0)
      }
    }
    _ => raise ConstructorWithNonParametricInductiveType(hd.0)
  }
}

///|
/// [Array.append (Array.append v (map do_arg 1)) (map do_arg 2)], with
/// OCaml's right-to-left evaluation of the arguments.
fn aid_scheme_args(
  suffix : String,
  avoid : Array[String],
  narg : Int32,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hd : (@kernel.Inductive, @kernel.Instance),
  v : Array[@kernel.Constr],
) -> Array[@kernel.Constr] raise {
  let args2 = v.map(x => aid_do_arg(suffix, avoid, narg, env, sigma, hd, x, 2))
  let args1 = v.map(x => aid_do_arg(suffix, avoid, narg, env, sigma, hd, x, 1))
  v + args1 + args2
}

///|
/// [do_replace_lb handle aavoid narg p q]: used in the leib -> bool side.
fn aid_do_replace_lb(
  handle : @tactics.Handle,
  aavoid : @list.List[String],
  narg : Int32,
  p : @kernel.Constr,
  q : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  let avoid = aavoid.to_array()
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let type_of_pq = @pretyping.get_type_of(env, sigma, p)
    let (indu, v) = aid_destruct_ind(env, sigma, type_of_pq)
    let c = aid_get_scheme(handle, (aid_lb_scheme_kind_aux.val)(), indu.0)
    let (sigma, lb_type_of_p) = sigma.fresh_global(env, c)
    let lb_args = aid_scheme_args("_lb", avoid, narg, env, sigma, indu, v)
    let app = if lb_args.is_empty() {
      lb_type_of_p
    } else {
      @kernel.mk_app(lb_type_of_p, lb_args)
    }
    @tactics.tcl_thenlist(
      @list.List([
        @engine.PvUnsafe::tcl_evars(sigma),
        @tactics.replace(p, q),
        @tactics.apply(app),
        @tactics.default_auto(),
      ]),
    )
  })
}

///|
/// The local [aux] of [do_replace_bl].
fn aid_replace_bl_aux(
  handle : @tactics.Handle,
  indu0 : (@kernel.Inductive, @kernel.Instance),
  avoid : Array[String],
  narg : Int32,
  l1 : @list.List[@kernel.Constr],
  l2 : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  match (l1, l2) {
    (More(t1, tail=q1), More(t2, tail=q2)) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        if @engine.eq_constr_e(sigma, t1, t2) {
          aid_replace_bl_aux(handle, indu0, avoid, narg, q1, q2)
        } else {
          let tt1 = @pretyping.get_type_of(env, sigma, t1)
          let (indu, v) = aid_destruct_ind(env, sigma, tt1) catch {
            // trick so that the good sequence is returned
            e =>
              if @lib.CErrors::noncritical(e) {
                (indu0, [])
              } else {
                raise e
              }
          }
          let ind_ = indu.0
          if ind_ == indu0.0 {
            @tactics.tcl_thenlist(
              @list.List([
                @tactics.replace(t1, t2),
                @tactics.default_auto(),
                aid_replace_bl_aux(handle, indu0, avoid, narg, q1, q2),
              ]),
            )
          } else {
            let c = aid_get_scheme(handle, (aid_bl_scheme_kind_aux.val)(), ind_)
            let (sigma, bl_t1) = sigma.fresh_global(env, c)
            let bl_args = aid_scheme_args(
              "_bl", avoid, narg, env, sigma, indu, v,
            )
            let app = if bl_args.is_empty() {
              bl_t1
            } else {
              @kernel.mk_app(bl_t1, bl_args)
            }
            @tactics.tcl_thenlist(
              @list.List([
                @engine.PvUnsafe::tcl_evars(sigma),
                @tactics.replace_by(
                  t1,
                  t2,
                  @tactics.tcl_then(
                    @tactics.apply(app),
                    @tactics.default_auto(),
                  ),
                ),
                aid_replace_bl_aux(handle, indu0, avoid, narg, q1, q2),
              ]),
            )
          }
        }
      })
    (Empty, Empty) => @engine.tcl_unit(())
    _ =>
      @tactics.tcl_zeromsg(
        @lib.str("Both side of the equality must have the same arity."),
      )
  }
}

///|
/// [destInd] or else the inductive of [destConstruct], for [do_replace_bl].
fn aid_ind_of_head(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @engine.Tactic[@kernel.Inductive] {
  @engine.tcl_unit(@engine.dest_ind(sigma, c).0) catch {
    @engine.DestKO =>
      @engine.tcl_unit(@engine.dest_construct(sigma, c).0.ind) catch {
        @engine.DestKO =>
          @tactics.tcl_zeromsg(
            @lib.str("The expected type is an inductive one."),
          )
      }
  }
}

///|
/// [do_replace_bl handle (ind,u) aavoid narg lft rgt]: used in the bool ->
/// leb side.
fn aid_do_replace_bl(
  handle : @tactics.Handle,
  indu : (@kernel.Inductive, @kernel.Instance),
  aavoid : @list.List[String],
  narg : Int32,
  lft : @kernel.Constr,
  rgt : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  let avoid = aavoid.to_array()
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    let dest_app = (c : @kernel.Constr) => {
      @engine.tcl_unit(@engine.dest_app(sigma, c)) catch {
        @engine.DestKO => @tactics.tcl_zeromsg(@lib.str("replace failed."))
      }
    }
    @engine.tcl_bind(dest_app(lft), app1 => {
      let (ind1, ca1) = app1
      @engine.tcl_bind(dest_app(rgt), app2 => {
        let (ind2, ca2) = app2
        @engine.tcl_bind(aid_ind_of_head(sigma, ind1), spi1 => {
          @engine.tcl_bind(aid_ind_of_head(sigma, ind2), spi2 => {
            @engine.tcl_bind(@engine.tcl_env(), _env => {
              if spi1.mind != spi2.mind || spi1.idx != spi2.idx {
                @tactics.tcl_zeromsg(@lib.str("Eq should be on the same type"))
              } else {
                aid_replace_bl_aux(
                  handle,
                  indu,
                  avoid,
                  narg,
                  @list.List(ca1),
                  @list.List(ca2),
                )
              }
            })
          })
        })
      })
    })
  })
}

///|
/// [list_id l]: create, from a list of ids [i1,i2,...,in] the list
/// [(in,eq_in,in_bl,in_al),,...,(i1,eq_i1,i1_bl_i1_al  )]
fn aid_list_id(
  l : @kernel.RelContext,
) -> @list.List[(String, String, String, String)] {
  let mut a : @list.List[(String, String, String, String)] = @list.List([])
  for decl in l.decls {
    if !decl.is_local_assum() {
      continue
    }
    let s_ = match decl.name() {
      Name(s) => s
      Anonymous => "A"
    }
    a = a.prepend((s_, "eq_" + s_, s_ + "_bl", s_ + "_lb"))
  }
  a
}

///|
/// [intros_params_using_then lnamesparrec ids k]
fn aid_intros_params_using_then(
  lnamesparrec : @kernel.RelContext,
  ids : @list.List[String],
  k : (@list.List[String]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  let params = lnamesparrec.decls.rev()
  let pids = params.map(decl => {
    match decl.name() {
      Name(s) => s
      Anonymous => "A"
    }
  })
  let filter = params.map(decl => decl.is_local_assum())
  let nassum = lnamesparrec.nhyps()
  if ids.length() < nassum {
    abort("List.chop")
  }
  let rest = ids.drop(nassum)
  @tactics.intros_using_then(pids.concat(rest), fresh => {
    let n = params.length()
    if fresh.length() < n {
      abort("List.chop")
    }
    let fparams = fresh.take(n)
    let frest = fresh.drop(n)
    // List.filter_with filter fparams
    let kept : Array[String] = []
    for i, f in filter.to_array() {
      if f {
        match fparams.nth(i) {
          Some(x) => kept.push(x)
          None => abort("List.filter_with")
        }
      }
    }
    k(@list.List(kept).concat(frest))
  })
}

///|
/// [Term.mkNamedProd]
fn aid_mk_named_prod(
  x : @kernel.BinderAnnot,
  id : String,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  Prod({ ..x, name: Name(id), }, t, @kernel.subst_vars([id], c))
}

///|
/// [Term.mkNamedProd] with a relevant binder.
fn aid_mk_named_prod_r(
  id : String,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  aid_mk_named_prod({ name: Name(id), relevance: Relevant, }, id, t, c)
}

///|
/// [mk_param_binder x decl a]
fn aid_mk_param_binder(
  x : @kernel.BinderAnnot,
  id : String,
  decl : @kernel.RelDecl,
  a : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    LocalAssum(_, t) => aid_mk_named_prod(x, id, t, a)
    LocalDef(_, b, t) =>
      // Term.mkNamedLetIn
      LetIn({ ..x, name: Name(id), }, b, t, @kernel.subst_vars([id], a))
  }
}

///|
fn aid_avoid_of_list_id(
  list_id : @list.List[(String, String, String, String)],
) -> @sorted_set.SortedSet[String] {
  let mut avoid : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  for x in list_id {
    let (s, seq, sbl, slb) = x
    for id in [s, seq, sbl, slb] {
      avoid = avoid.insert(id)
    }
  }
  avoid
}

///|
/// [eqI handle (ind,u) list_id]: build the right eq_I A B.. N eq_A .. eq_N
fn aid_eq_i(
  handle : @tactics.Handle,
  indu : (@kernel.Inductive, @kernel.Instance),
  list_id : @list.List[(String, String, String, String)],
) -> @kernel.Constr {
  let e_a : Array[@kernel.Constr] = list_id
    .map(x => @kernel.Constr::Var(x.0))
    .to_array() +
    list_id.map(x => @kernel.Constr::Var(x.1)).to_array()
  let e = @kernel.mk_ref(
    aid_get_scheme(handle, beq_scheme_kind, indu.0),
    indu.1,
  )
  @kernel.mk_app(e, e_a)
}

///|
fn aid_cast_if_primitive(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  c : @kernel.Constr,
  typ : @kernel.Constr,
) -> @kernel.Constr {
  if env.get_projections(ind) is Some(_) {
    Cast(c, DEFAULTcast, typ)
  } else {
    c
  }
}

///|
fn aid_unfold_beq_if_primitive(
  handle : @tactics.Handle,
  ind : @kernel.Inductive,
  loc : String?,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), env => {
    match env.get_projections(ind) {
      None => @engine.tcl_unit(())
      Some(_) =>
        match aid_get_scheme(handle, beq_scheme_kind, ind) {
          ConstRef(c) => {
            let cs : @list.List[
              (@pretyping.OccurrencesGen[Int32], @pretyping.EvaluableRef),
            ] = @list.List([(AllOccurrences, EvalConstRef(c))])
            match loc {
              None => @tactics.unfold_in_concl(cs)
              Some(id) =>
                @tactics.unfold_in_hyp(
                  cs,
                  (id, @pretyping.HypLocationFlag::InHyp),
                )
            }
          }
          _ => @engine.tcl_unit(())
        }
    }
  })
}

///|
/// [List.fold_left2 (fun a (_,...) b -> mkNamedProd (sel x) b a) c
/// (List.rev list_id) (List.rev typs)]
fn aid_fold_named_prods(
  c : @kernel.Constr,
  list_id : @list.List[(String, String, String, String)],
  sel : ((String, String, String, String)) -> String,
  typs : @list.List[@kernel.Constr],
) -> @kernel.Constr {
  let ids = list_id.rev().to_array()
  let typs = typs.rev().to_array()
  if ids.length() != typs.length() {
    abort("List.fold_left2")
  }
  let mut a = c
  for i, x in ids {
    a = aid_mk_named_prod_r(sel(x), typs[i], a)
  }
  a
}

///|
/// The final [List.fold_left (fun a decl -> mk_param_binder x decl a)
/// eq_input lnamesparrec] of the goals, [anon] naming the anonymous
/// parameters.
fn aid_fold_params(
  eq_input : @kernel.Constr,
  lnamesparrec : @kernel.RelContext,
  anon : () -> String,
) -> @kernel.Constr {
  let mut a = eq_input
  for decl in lnamesparrec.decls {
    let x = decl.annot()
    let id = match x.name {
      Name(s) => s
      Anonymous => anon()
    }
    a = aid_mk_param_binder(x, id, decl, a)
  }
  a
}

// ---------------------------------------------------------------------------
// Boolean->Leibniz
// ---------------------------------------------------------------------------

///|
fn aid_compute_bl_goal(
  env : @kernel.Env,
  handle : @tactics.Handle,
  indu : (@kernel.Inductive, @kernel.Instance),
  lnamesparrec : @kernel.RelContext,
  nparrec : Int32,
) -> @kernel.Constr raise {
  let list_id = aid_list_id(lnamesparrec)
  let eq_i = aid_eq_i(handle, indu, list_id)
  let avoid = aid_avoid_of_list_id(list_id)
  let x = @engine.next_ident_away("x", avoid)
  let y = @engine.next_ident_away("y", avoid.insert(x))
  let create_input = (c : @kernel.Constr) => {
    let bl_typ = list_id.map(sx => {
      let (s, seq, _, _) = sx
      aid_mk_named_prod_r(
        x,
        Var(s),
        aid_mk_named_prod_r(
          y,
          Var(s),
          @kernel.mk_arrow(
            @kernel.mk_app(aid_eq(), [
              aid_bb(),
              @kernel.mk_app(Var(seq), [Var(x), Var(y)]),
              aid_tt(),
            ]),
            Relevant,
            @kernel.mk_app(aid_eq(), [Var(s), Var(x), Var(y)]),
          ),
        ),
      )
    })
    let bl_input = aid_fold_named_prods(c, list_id, x => x.2, bl_typ)
    let eqs_typ = list_id.map(sx => {
      @kernel.Constr::Prod(
        aid_anon_r,
        Var(sx.0),
        Prod(aid_anon_r, Var(sx.0), aid_bb()),
      )
    })
    let eq_input = aid_fold_named_prods(bl_input, list_id, x => x.1, eqs_typ)
    aid_fold_params(eq_input, lnamesparrec, () => {
      @engine.next_ident_away("A", avoid)
    })
  }
  create_input(
    aid_mk_named_prod_r(
      x,
      aid_mk_full_ind(env, indu, 2 * nparrec),
      aid_mk_named_prod_r(
        y,
        aid_mk_full_ind(env, indu, 2 * nparrec + 1),
        @kernel.mk_arrow(
          @kernel.mk_app(aid_eq(), [
            aid_bb(),
            @kernel.mk_app(eq_i, [Var(x), Var(y)]),
            aid_tt(),
          ]),
          Relevant,
          @kernel.mk_app(aid_eq(), [
            aid_mk_full_ind(env, indu, 2 * nparrec + 3),
            Var(x),
            Var(y),
          ]),
        ),
      ),
    ),
  )
}

///|
fn aid_compute_bl_tact(
  handle : @tactics.Handle,
  indu : (@kernel.Inductive, @kernel.Instance),
  lnamesparrec : @kernel.RelContext,
  nparrec : Int32,
) -> @engine.Tactic[Unit] raise {
  let list_id = aid_list_id(lnamesparrec)
  let first_intros = list_id
    .map(x => x.0)
    .concat(list_id.map(x => x.1))
    .concat(list_id.map(x => x.2))
  @engine.tcl_then(
    @tactics.push_handle(handle),
    aid_intros_params_using_then(lnamesparrec, first_intros, fresh_first_intros => {
      @tactics.tcl_thenlist(
        @list.List([
          @tactics.intro_using_then("x", freshn => aid_induct_on(Var(freshn))),
          @tactics.intro_using_then("y", freshm => aid_destruct_on(Var(freshm))),
          @tactics.intro_using_then("Z", freshz => {
            let z_pat : AidIntroPattern = @lib.CAst::make(
              @proofs.IntroNaming(IntroFresh("Z")),
            )
            let freshz_pat : AidIntroPattern = @lib.CAst::make(
              @proofs.IntroNaming(IntroIdentifier(freshz)),
            )
            @tactics.tcl_thenlist(
              @list.List([
                @tactics.intros(),
                @tactics.tcl_try(
                  @tactics.tcl_orelse(
                    @tactics.reflexivity(),
                    aid_my_discr_tac(),
                  ),
                ),
                aid_unfold_beq_if_primitive(handle, indu.0, Some(freshz)),
                @tactics.simpl_in_hyp(
                  (freshz, @pretyping.HypLocationFlag::InHyp),
                ),
                // repeat ( apply andb_prop in z;let z1:= fresh "Z" in destruct z as [z1 z]).
                @tactics.tcl_repeat(
                  @tactics.tcl_thenlist(
                    @list.List([
                      @tactics.Simple::apply_in(freshz, aid_andb_prop()),
                      aid_destruct_on_as(
                        Var(freshz),
                        IntroOrPattern(
                          @list.List([@list.List([z_pat, freshz_pat])]),
                        ),
                      ),
                    ]),
                  ),
                ),
                // Ci a1 ... an = Ci b1 ... bn
                // replace bi with ai; auto || replace bi with ai by apply typeofbi_prod ; auto
                @engine.Goal::enter(gl => {
                  let env = gl.env()
                  let concl = gl.concl()
                  let sigma = gl.sigma()
                  match @engine.kind(sigma, concl) {
                    App(c, ca) =>
                      match @engine.kind(sigma, c) {
                        Ind(indeq, _) =>
                          if @kernel.GlobRef::IndRef(indeq) ==
                            @library.lib_ref("core.eq.type") {
                            ignore(env)
                            @tactics.tcl_then(
                              aid_do_replace_bl(
                                handle,
                                indu,
                                fresh_first_intros.rev(),
                                nparrec,
                                aid_array_get(ca, 2),
                                aid_array_get(ca, 1),
                              ),
                              @tactics.default_auto(),
                            )
                          } else {
                            @tactics.tcl_zeromsg(
                              @lib.str(
                                "Failure while solving Boolean->Leibniz.",
                              ),
                            )
                          }
                        _ =>
                          @tactics.tcl_zeromsg(
                            @lib.str(" Failure while solving Boolean->Leibniz."),
                          )
                      }
                    _ =>
                      @tactics.tcl_zeromsg(
                        @lib.str("Failure while solving Boolean->Leibniz."),
                      )
                  }
                }),
              ]),
            )
          }),
        ]),
      )
    }),
  )
}

///|
fn aid_make_bl_scheme(
  env : @kernel.Env,
  handle : @tactics.Handle,
  mind : @kernel.KerName,
) -> (Array[@kernel.Constr], @engine.UState) raise {
  let mib = env.lookup_mind(mind)
  if mib.mind_packets.length() != 1 {
    @lib.user_err(
      @lib.str("Automatic building of boolean->Leibniz lemmas not supported"),
    )
  }
  // Setting universes
  let auctx = @kernel.universes_context(mib.mind_universes)
  let (uctx, u) = @engine.UState::from_env(env).fresh_instance(
    @engine.univ_rigid, auctx,
  )
  let ind : @kernel.Inductive = { mind, idx: 0, }
  let nparrec = mib.mind_nparams_rec
  let (_lnonparrec, lnamesparrec) = @kernel.inductive_nonrec_rec_paramdecls(
    mib, u,
  )
  let bl_goal = aid_compute_bl_goal(
    env,
    handle,
    (ind, u),
    lnamesparrec,
    nparrec,
  )
  let univ_poly = @kernel.inductive_is_polymorphic(mib)
  let poly = @engine.PolyFlags::of_univ_poly(univ_poly) // FIXME cumulativity not handled
  let uctx = if univ_poly {
    @pretyping.sort_of(env, @engine.EvarMap::from_ustate(uctx), bl_goal).0.ustate()
  } else {
    uctx
  }
  let (ans, _, _, uctx) = @proofs.build_by_tactic(
    env,
    uctx~,
    poly~,
    typ=bl_goal,
    aid_compute_bl_tact(handle, (ind, u), lnamesparrec, nparrec),
  )
  let ans = aid_cast_if_primitive(env, ind, ans, bl_goal)
  ([ans], uctx)
}

///|
fn aid_make_bl_scheme_deps(
  env : @kernel.Env,
  ind : @kernel.KerName,
) -> @list.List[@tactics.SchemeDependency] raise {
  let inds = aid_get_inductive_deps(noprop=false, env, ind)
  let map = (ind : @kernel.KerName) => {
    @tactics.SchemeDependency::SchemeMutualDep(
      ind,
      (aid_bl_scheme_kind_aux.val)(),
    )
  }
  inds.map(map).prepend(SchemeMutualDep(ind, beq_scheme_kind))
}

///|
/// [bl_scheme_kind]: the scheme kind "dec_bl" (Boolean->Leibniz).
pub let bl_scheme_kind : @tactics.SchemeKind[@tactics.Mutual] = @tactics.declare_mutual_scheme_object(
  "dec_bl",
  deps=aid_make_bl_scheme_deps,
  aid_make_bl_scheme,
) catch {
  e =>
    abort(
      "Auto_ind_decl: cannot declare scheme dec_bl: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

// ---------------------------------------------------------------------------
// Leibniz->Boolean
// ---------------------------------------------------------------------------

///|
fn aid_compute_lb_goal(
  env : @kernel.Env,
  handle : @tactics.Handle,
  indu : (@kernel.Inductive, @kernel.Instance),
  lnamesparrec : @kernel.RelContext,
  nparrec : Int32,
) -> @kernel.Constr raise {
  let list_id = aid_list_id(lnamesparrec)
  let eq = aid_eq()
  let tt = aid_tt()
  let bb = aid_bb()
  let avoid = aid_avoid_of_list_id(list_id)
  let eq_i = aid_eq_i(handle, indu, list_id)
  let x = @engine.next_ident_away("x", avoid)
  let y = @engine.next_ident_away("y", avoid.insert(x))
  let create_input = (c : @kernel.Constr) => {
    let lb_typ = list_id.map(sx => {
      let (s, seq, _, _) = sx
      aid_mk_named_prod_r(
        x,
        Var(s),
        aid_mk_named_prod_r(
          y,
          Var(s),
          @kernel.mk_arrow(
            @kernel.mk_app(eq, [Var(s), Var(x), Var(y)]),
            Relevant,
            @kernel.mk_app(eq, [
              bb,
              @kernel.mk_app(Var(seq), [Var(x), Var(y)]),
              tt,
            ]),
          ),
        ),
      )
    })
    let lb_input = aid_fold_named_prods(c, list_id, x => x.3, lb_typ)
    let eqs_typ = list_id.map(sx => {
      @kernel.Constr::Prod(
        aid_anon_r,
        Var(sx.0),
        Prod(aid_anon_r, Var(sx.0), bb),
      )
    })
    let eq_input = aid_fold_named_prods(lb_input, list_id, x => x.1, eqs_typ)
    aid_fold_params(eq_input, lnamesparrec, () => "A")
  }
  create_input(
    aid_mk_named_prod_r(
      x,
      aid_mk_full_ind(env, indu, 2 * nparrec),
      aid_mk_named_prod_r(
        y,
        aid_mk_full_ind(env, indu, 2 * nparrec + 1),
        @kernel.mk_arrow(
          @kernel.mk_app(eq, [
            aid_mk_full_ind(env, indu, 2 * nparrec + 2),
            Var(x),
            Var(y),
          ]),
          Relevant,
          @kernel.mk_app(eq, [bb, @kernel.mk_app(eq_i, [Var(x), Var(y)]), tt]),
        ),
      ),
    ),
  )
}

///|
fn aid_compute_lb_tact(
  handle : @tactics.Handle,
  ind : @kernel.Inductive,
  lnamesparrec : @kernel.RelContext,
  nparrec : Int32,
) -> @engine.Tactic[Unit] raise {
  let list_id = aid_list_id(lnamesparrec)
  let first_intros = list_id
    .map(x => x.0)
    .concat(list_id.map(x => x.1))
    .concat(list_id.map(x => x.3))
  @engine.tcl_then(
    @tactics.push_handle(handle),
    aid_intros_params_using_then(lnamesparrec, first_intros, fresh_first_intros => {
      @tactics.tcl_thenlist(
        @list.List([
          @tactics.intro_using_then("x", freshn => aid_induct_on(Var(freshn))),
          @tactics.intro_using_then("y", freshm => aid_destruct_on(Var(freshm))),
          @tactics.intro_using_then("Z", freshz => {
            @tactics.tcl_thenlist(
              @list.List([
                @tactics.intros(),
                @tactics.tcl_try(
                  @tactics.tcl_orelse(
                    @tactics.reflexivity(),
                    aid_my_discr_tac(),
                  ),
                ),
                aid_my_inj_tac(freshz),
                @tactics.intros(),
                aid_unfold_beq_if_primitive(handle, ind, None),
                @tactics.simpl_in_concl(),
                @tactics.default_auto(),
                @tactics.tcl_repeat(
                  @tactics.tcl_thenlist(
                    @list.List([
                      @tactics.apply(aid_andb_true_intro()),
                      @tactics.simplest_split(),
                      @tactics.default_auto(),
                    ]),
                  ),
                ),
                @engine.Goal::enter(gls => {
                  let concl = gls.concl()
                  let sigma = gls.sigma()
                  // assume the goal to be eq (eq_type ...) = true
                  match @engine.kind(sigma, concl) {
                    App(_, ca) =>
                      match @engine.kind(sigma, aid_array_get(ca, 1)) {
                        App(_, ca_) => {
                          let n = ca_.length()
                          aid_do_replace_lb(
                            handle,
                            fresh_first_intros.rev(),
                            nparrec,
                            aid_array_get(ca_, n - 2),
                            aid_array_get(ca_, n - 1),
                          )
                        }
                        _ =>
                          @tactics.tcl_zeromsg(
                            @lib.str("Failure while solving Leibniz->Boolean."),
                          )
                      }
                    _ =>
                      @tactics.tcl_zeromsg(
                        @lib.str("Failure while solving Leibniz->Boolean."),
                      )
                  }
                }),
              ]),
            )
          }),
        ]),
      )
    }),
  )
}

///|
fn aid_make_lb_scheme(
  env : @kernel.Env,
  handle : @tactics.Handle,
  mind : @kernel.KerName,
) -> (Array[@kernel.Constr], @engine.UState) raise {
  let mib = env.lookup_mind(mind)
  if mib.mind_packets.length() != 1 {
    @lib.user_err(
      @lib.str("Automatic building of Leibniz->boolean lemmas not supported"),
    )
  }
  let ind : @kernel.Inductive = { mind, idx: 0, }
  // Setting universes
  let auctx = @kernel.universes_context(mib.mind_universes)
  let (uctx, u) = @engine.UState::from_env(env).fresh_instance(
    @engine.univ_rigid, auctx,
  )
  let nparrec = mib.mind_nparams_rec
  let (_lnonparrec, lnamesparrec) = @kernel.inductive_nonrec_rec_paramdecls(
    mib, u,
  )
  let lb_goal = aid_compute_lb_goal(
    env,
    handle,
    (ind, u),
    lnamesparrec,
    nparrec,
  )
  let poly = @kernel.inductive_is_polymorphic(mib)
  let uctx = if poly {
    @pretyping.sort_of(env, @engine.EvarMap::from_ustate(uctx), lb_goal).0.ustate()
  } else {
    uctx
  }
  let poly = @engine.PolyFlags::of_univ_poly(poly) // FIXME cumulativity not handled
  let (ans, _, _, ctx) = @proofs.build_by_tactic(
    env,
    uctx~,
    poly~,
    typ=lb_goal,
    aid_compute_lb_tact(handle, ind, lnamesparrec, nparrec),
  )
  let ans = aid_cast_if_primitive(env, ind, ans, lb_goal)
  ([ans], ctx)
}

///|
fn aid_make_lb_scheme_deps(
  env : @kernel.Env,
  ind : @kernel.KerName,
) -> @list.List[@tactics.SchemeDependency] raise {
  let inds = aid_get_inductive_deps(noprop=false, env, ind)
  let map = (ind : @kernel.KerName) => {
    @tactics.SchemeDependency::SchemeMutualDep(
      ind,
      (aid_lb_scheme_kind_aux.val)(),
    )
  }
  inds.map(map).prepend(SchemeMutualDep(ind, beq_scheme_kind))
}

///|
/// [lb_scheme_kind]: the scheme kind "dec_lb" (Leibniz->Boolean).
pub let lb_scheme_kind : @tactics.SchemeKind[@tactics.Mutual] = @tactics.declare_mutual_scheme_object(
  "dec_lb",
  deps=aid_make_lb_scheme_deps,
  aid_make_lb_scheme,
) catch {
  e =>
    abort(
      "Auto_ind_decl: cannot declare scheme dec_lb: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

// ---------------------------------------------------------------------------
// Decidable equality
// ---------------------------------------------------------------------------

///|
fn aid_check_not_is_defined() -> Unit raise {
  if !@library.has_ref("core.not.type") {
    raise UndefinedCst("not")
  }
}

///|
/// [compute_dec_goal]: the [{n=m}+{n<>m}] part.
fn aid_compute_dec_goal(
  env : @kernel.Env,
  indu : (@kernel.Inductive, @kernel.Instance),
  lnamesparrec : @kernel.RelContext,
  nparrec : Int32,
) -> @kernel.Constr raise {
  aid_check_not_is_defined()
  let eq = aid_eq()
  let tt = aid_tt()
  let bb = aid_bb()
  let list_id = aid_list_id(lnamesparrec)
  let avoid = aid_avoid_of_list_id(list_id)
  let x = @engine.next_ident_away("x", avoid)
  let y = @engine.next_ident_away("y", avoid.insert(x))
  let create_input = (c : @kernel.Constr) => {
    let lb_typ = list_id.map(sx => {
      let (s, seq, _, _) = sx
      aid_mk_named_prod_r(
        x,
        Var(s),
        aid_mk_named_prod_r(
          y,
          Var(s),
          @kernel.mk_arrow(
            @kernel.mk_app(eq, [Var(s), Var(x), Var(y)]),
            Relevant,
            @kernel.mk_app(eq, [
              bb,
              @kernel.mk_app(Var(seq), [Var(x), Var(y)]),
              tt,
            ]),
          ),
        ),
      )
    })
    let bl_typ = list_id.map(sx => {
      let (s, seq, _, _) = sx
      aid_mk_named_prod_r(
        x,
        Var(s),
        aid_mk_named_prod_r(
          y,
          Var(s),
          @kernel.mk_arrow(
            @kernel.mk_app(eq, [
              bb,
              @kernel.mk_app(Var(seq), [Var(x), Var(y)]),
              tt,
            ]),
            Relevant,
            @kernel.mk_app(eq, [Var(s), Var(x), Var(y)]),
          ),
        ),
      )
    })
    let lb_input = aid_fold_named_prods(c, list_id, x => x.3, lb_typ)
    let bl_input = aid_fold_named_prods(lb_input, list_id, x => x.2, bl_typ)
    let eqs_typ = list_id.map(sx => {
      @kernel.Constr::Prod(
        aid_anon_r,
        Var(sx.0),
        Prod(aid_anon_r, Var(sx.0), bb),
      )
    })
    let eq_input = aid_fold_named_prods(bl_input, list_id, x => x.1, eqs_typ)
    aid_fold_params(eq_input, lnamesparrec, () => "A")
  }
  let eqnm = @kernel.mk_app(eq, [
    aid_mk_full_ind(env, indu, 3 * nparrec + 2),
    Var(x),
    Var(y),
  ])
  let not_ = @engine.constr_of_monomorphic_global(
    @library.Global::env(),
    @library.lib_ref("core.not.type"),
  )
  create_input(
    aid_mk_named_prod_r(
      x,
      aid_mk_full_ind(env, indu, 3 * nparrec),
      aid_mk_named_prod_r(
        y,
        aid_mk_full_ind(env, indu, 3 * nparrec + 1),
        @kernel.mk_app(aid_sumbool(), [eqnm, @kernel.mk_app(not_, [eqnm])]),
      ),
    ),
  )
}

///|
fn aid_compute_dec_tact(
  handle : @tactics.Handle,
  indu : (@kernel.Inductive, @kernel.Instance),
  lnamesparrec : @kernel.RelContext,
  nparrec : Int32,
) -> @engine.Tactic[Unit] raise {
  let (ind, _) = indu
  let eq = aid_eq()
  let tt = aid_tt()
  let ff = aid_ff()
  let bb = aid_bb()
  let list_id = aid_list_id(lnamesparrec)
  ignore(aid_get_scheme(handle, beq_scheme_kind, ind)) // This is just an assertion?
  let _non_fresh_eq_i = aid_eq_i(handle, indu, list_id)
  let eqtrue = (x : @kernel.Constr) => @kernel.mk_app(eq, [bb, x, tt])
  let eqfalse = (x : @kernel.Constr) => @kernel.mk_app(eq, [bb, x, ff])
  let first_intros = list_id
    .map(x => x.0)
    .concat(list_id.map(x => x.1))
    .concat(list_id.map(x => x.2))
    .concat(list_id.map(x => x.3))
  let fresh_id = (s : String, gl : @engine.Goal) => {
    @tactics.fresh_id_in_env(@sorted_set.SortedSet::empty(), s, gl.env())
  }
  @engine.tcl_then(
    @tactics.push_handle(handle),
    aid_intros_params_using_then(lnamesparrec, first_intros, fresh_first_intros => {
      let eq_i = {
        let a = fresh_first_intros.to_array()
        let n = list_id.length()
        if a.length() != 4 * n {
          abort("Auto_ind_decl.compute_dec_tact: assertion failed")
        }
        let fresh_list_id = @list.List(
          Array::makei(n, i => (a[i], a[i + n], a[i + 2 * n], a[i + 3 * n])),
        )
        aid_eq_i(handle, indu, fresh_list_id)
      }
      @tactics.intro_using_then("x", freshn => {
        @tactics.intro_using_then("y", freshm => {
          @engine.Goal::enter(gl => {
            let fresh_h = fresh_id("H", gl)
            let eqbnm = @kernel.mk_app(eq_i, [Var(freshn), Var(freshm)])
            let arfresh = fresh_first_intros.to_array()
            if arfresh.length() < 2 * nparrec {
              abort("Array.sub")
            }
            let xargs = arfresh[0:2 * nparrec].to_owned()
            // univ polymorphic schemes may have extra constraints from using
            // univ monomorphic f_equal and the like
            let env = gl.env()
            let sigma = gl.sigma()
            let c = aid_get_scheme(handle, bl_scheme_kind, ind)
            let (sigma, bl_i) = sigma.fresh_global(env, c)
            let c = aid_get_scheme(handle, lb_scheme_kind, ind)
            let (sigma, lb_i) = sigma.fresh_global(env, c)
            @tactics.tcl_thenlist(
              @list.List([
                @engine.PvUnsafe::tcl_evars(sigma),
                // we do this so we don't have to prove the same goal twice
                @tactics.assert_by(
                  Name(fresh_h),
                  @kernel.mk_app(aid_sumbool(), [eqtrue(eqbnm), eqfalse(eqbnm)]),
                  @tactics.tcl_then(
                    aid_destruct_on(eqbnm),
                    @tactics.default_auto(),
                  ),
                ),
                @engine.Goal::enter(gl => {
                  let fresh_h2 = fresh_id("H", gl)
                  @tactics.tcl_thens(
                    aid_destruct_on_using(Var(fresh_h), fresh_h2),
                    @list.List([
                      // left
                      @tactics.tcl_thenlist(
                        @list.List([
                          @tactics.simplest_left(),
                          @tactics.apply(
                            @kernel.mk_app(
                              bl_i,
                              xargs.map(x => @kernel.Constr::Var(x)),
                            ),
                          ),
                          @tactics.default_auto(),
                        ]),
                      ),
                      // right
                      @engine.Goal::enter(gl => {
                        let fresh_h3 = fresh_id("H", gl)
                        @tactics.tcl_thenlist(
                          @list.List([
                            @tactics.simplest_right(),
                            @tactics.unfold_constr(
                              @library.lib_ref("core.not.type"),
                            ),
                            @tactics.intro(),
                            @tactics.subst_all(),
                            @tactics.assert_by(
                              Name(fresh_h3),
                              @kernel.mk_app(eq, [
                                bb,
                                @kernel.mk_app(eq_i, [Var(freshm), Var(freshm)]),
                                tt,
                              ]),
                              @tactics.tcl_thenlist(
                                @list.List([
                                  @tactics.apply(
                                    @kernel.mk_app(
                                      lb_i,
                                      xargs.map(x => @kernel.Constr::Var(x)),
                                    ),
                                  ),
                                  @tactics.default_auto(),
                                ]),
                              ),
                            ),
                            @tactics.general_rewrite(
                              where_=Some(fresh_h3),
                              l2r=true,
                              AllOccurrences,
                              freeze=true,
                              dep=false,
                              with_evars=true,
                              (Var(fresh_h2), @proofs.NoBindings),
                            ),
                            aid_my_discr_tac(),
                          ]),
                        )
                      }),
                    ]),
                  )
                }),
              ]),
            )
          })
        })
      })
    }),
  )
}

///|
fn aid_make_eq_decidability(
  env : @kernel.Env,
  handle : @tactics.Handle,
  mind : @kernel.KerName,
) -> (Array[@kernel.Constr], @engine.UState) raise {
  let mib = env.lookup_mind(mind)
  if mib.mind_packets.length() != 1 {
    raise DecidabilityMutualNotSupported
  }
  let ind : @kernel.Inductive = { mind, idx: 0, }
  let nparrec = mib.mind_nparams_rec
  // Setting universes
  let auctx = @kernel.universes_context(mib.mind_universes)
  let (uctx, u) = @engine.UState::from_env(env).fresh_instance(
    @engine.univ_rigid, auctx,
  )
  let (_lnonparrec, lnamesparrec) = @kernel.inductive_nonrec_rec_paramdecls(
    mib, u,
  )
  let dec_goal = aid_compute_dec_goal(env, (ind, u), lnamesparrec, nparrec)
  let univ_poly = @kernel.inductive_is_polymorphic(mib)
  // FIXME: cumulativity not handled
  let poly = @engine.PolyFlags::of_univ_poly(univ_poly)
  let uctx = if univ_poly {
    @pretyping.sort_of(env, @engine.EvarMap::from_ustate(uctx), dec_goal).0.ustate()
  } else {
    uctx
  }
  let (ans, _, _, ctx) = @proofs.build_by_tactic(
    env,
    uctx~,
    poly~,
    typ=dec_goal,
    aid_compute_dec_tact(handle, (ind, u), lnamesparrec, nparrec),
  )
  ([ans], ctx)
}

///|
/// [eq_dec_scheme_kind]: the scheme kind "eq_dec" (decidability of the
/// Leibniz equality).
pub let eq_dec_scheme_kind : @tactics.SchemeKind[@tactics.Mutual] = @tactics.declare_mutual_scheme_object(
  "eq_dec",
  deps=(_, ind) => {
    @list.List([
      SchemeMutualDep(ind, beq_scheme_kind),
      SchemeMutualDep(ind, bl_scheme_kind),
      SchemeMutualDep(ind, lb_scheme_kind),
    ])
  },
  aid_make_eq_decidability,
) catch {
  e =>
    abort(
      "Auto_ind_decl: cannot declare scheme eq_dec: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// The forward references, and [Equality.set_eq_dec_scheme_kind]: the
/// eq_dec_scheme proofs depend on the equality and discr tactics but the
/// inj tactics, that comes with discr, depends on the eq_dec_scheme...
fn init_auto_ind_decl_part2() -> Unit {
  aid_bl_scheme_kind_aux.val = () => bl_scheme_kind
  aid_lb_scheme_kind_aux.val = () => lb_scheme_kind
  @tactics.set_eq_dec_scheme_kind(eq_dec_scheme_kind)
}
