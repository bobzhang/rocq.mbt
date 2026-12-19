// Port of tactics/tactics.ml, third part (lines 1657-2200 of the OCaml
// file): resolution tactics (apply, eapply, apply ... in), exact tactics,
// assumption, modification of the local context (clear_body, keep, ...),
// apply_type and the constructor tactics. The rest of the file is in
// tactics_part4.mbt and tactics_part5.mbt; lines 1-1656 are in
// tactics.mbt / tactics_part2.mbt, whose private helpers are called by
// their [tac_] names.
//
// Deviations:
// * [general_apply], [apply_in_once], [constructor_core], ... (not
//   exported by tactics.mli) carry the prefix [tac2_]. The exception
//   [UnableToApply] is the private suberror [Tac2UnableToApply].
// * [Exninfo.info] is dropped; [Loc.add_loc info loc] on the error of
//   [general_apply] is [@lib.Loc::add_loc(exn0, loc)].
// * The trace printer of [general_apply] uses
//   [@engine.Internal::print_constr_env] (non-raising, as the trace
//   message of [Refine.refine]) instead of [Printer.pr_econstr_env].
// * [Vars.esubst Vars.lift_substituend] is [@kernel.esubst_constr].
// * [Id.Set.find_first_opt] of [clear_body] scans the identifiers in
//   OCaml's [String.compare] order ([@clib.CString::compare]).
// * Constant tactics ([assumption], [simplest_left], ...) are functions of
//   no argument.

///|
priv suberror Tac2UnableToApply

///|
fn tac2_noncritical_zero(e : Error) -> @engine.Tactic[Unit] raise {
  if @lib.CErrors::noncritical(e) {
    @engine.tcl_zero(e)
  } else {
    raise e
  }
}

///|
fn tac2_dest_var_opt(sigma : @engine.EvarMap, c : @kernel.Constr) -> String? {
  Some(@engine.dest_var(sigma, c)) catch {
    _ => None
  }
}

///|
fn tac2_apply_flags(
  env : @kernel.Env,
  respect_opaque : Bool,
  with_delta : Bool,
) -> @pretyping.UnificationFlags {
  let ts = if respect_opaque {
    env.oracle().get_transp_state()
  } else {
    @kernel.transparent_state_full
  }
  if with_delta {
    @pretyping.default_unify_flags()
  } else {
    @pretyping.default_no_delta_unify_flags(ts)
  }
}

// Resolution tactics ----------------------------------------------------------

///|
/// [general_apply ?with_classes ?respect_opaque with_delta with_destruct
/// with_evars clear_flag {loc; v=(c,lbind)}]
fn tac2_general_apply(
  with_classes~ : Bool = true,
  respect_opaque~ : Bool = false,
  with_delta : Bool,
  with_destruct : Bool,
  with_evars : Bool,
  clear_flag : Bool?,
  cb : @lib.CAst[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
) -> @engine.Tactic[Unit] {
  let loc = cb.loc
  let (c, lbind) = cb.v
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    let env = gl.env()
    let sigma = gl.sigma()
    let id = tac2_dest_var_opt(sigma, c)
    let concl_nprod = @engine.nb_prod_modulo_zeta(sigma, concl)
    fn try_main_apply(
      with_destruct : Bool,
      c : @kernel.Constr,
    ) -> @engine.Tactic[Unit] {
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let flags = tac2_apply_flags(env, respect_opaque, with_delta)
        // The actual type of the theorem. It will be matched against the
        // goal. If this fails, then the head constant will be unfolded step
        // by step.
        let thm_ty = @pretyping.nf_betaiota(
          env,
          sigma,
          @pretyping.get_type_of(env, sigma, c),
        )
        let (sigma, thm_ty) = @pretyping.refresh_universes(
          onlyalg=true,
          None,
          env,
          sigma,
          thm_ty,
        )
        fn try_apply(
          thm_ty : @kernel.Constr,
          nprod : Int32,
        ) -> @engine.Tactic[Unit] raise {
          try {
            let n = @engine.nb_prod_modulo_zeta(sigma, thm_ty) - nprod
            if n < 0 {
              not_enough_premises()
            }
            let clause = @proofs.make_clenv_binding_apply(
              env,
              sigma,
              Some(n),
              (c, thm_ty),
              lbind,
            )
            @proofs.res_pf(clause, with_classes~, with_evars~, flags~)
          } catch {
            e => tac2_noncritical_zero(e)
          }
        }

        fn try_red_apply(
          thm_ty : @kernel.Constr,
          exn0 : Error,
        ) -> @engine.Tactic[Unit] raise {
          match @pretyping.red_product(env, sigma, thm_ty) {
            Some(red_thm) =>
              // Try to head-reduce the conclusion of the theorem
              @engine.tcl_orelse(try_apply(red_thm, concl_nprod), _ => {
                try_red_apply(red_thm, exn0)
              })
            None => {
              // Last chance: if the head is a variable, apply may try
              // second order unification
              let exn0 = match loc {
                Some(loc) => @lib.Loc::add_loc(exn0, loc)
                None => exn0
              }
              let tac = if with_destruct {
                @engine.tcl_orelse(
                  tac_descend_in_conjunctions(
                    @sorted_set.SortedSet::empty(),
                    (_ : Error, b : Bool, id : String) => {
                      tcl_then(
                        try_main_apply(b, @engine.mk_var(id)),
                        clear(@list.List([id])),
                      )
                    },
                    exn0,
                    c,
                  ),
                  _ => @engine.tcl_zero(exn0),
                )
              } else {
                @engine.tcl_zero(exn0)
              }
              if concl_nprod != 0 {
                tcl_orelse0(try_apply(thm_ty, 0), tac)
              } else {
                tac
              }
            }
          }
        }

        @engine.tcl_orelse(try_apply(thm_ty, concl_nprod), e => {
          try_red_apply(thm_ty, e)
        })
      })
    }

    let trace = () => {
      @lib.hov(
        2,
        @lib.str("apply") +
        @lib.spc() +
        @engine.Internal::print_constr_env(env, sigma, c),
      )
    }
    tcl_then(
      try_main_apply(with_destruct, c),
      @engine.tcl_then(
        @engine.PvTrace::name_tactic(trace, @engine.tcl_unit(())),
        apply_clear_request(clear_flag, use_clear_hyp_by_default(), id),
      ),
    )
  })
}

///|
/// [apply_with_bindings_gen ?with_classes advanced with_evars [(c1, t1);
/// (c2, t2); ...]] is the most general version of [apply]. It applies
/// lemmas [t1], [t2], ... in order.
pub fn apply_with_bindings_gen(
  with_classes? : Bool,
  b : Bool,
  e : Bool,
  l : @list.List[
    (Bool?, @lib.CAst[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]),
  ],
) -> @engine.Tactic[Unit] {
  match l {
    Empty => @engine.tcl_unit(())
    More((k, cb), tail=Empty) =>
      tac2_general_apply(with_classes?, b, b, e, k, cb)
    More((k, cb), tail=cbl) =>
      tcl_thenlast(
        tac2_general_apply(with_classes?, b, b, e, k, cb),
        apply_with_bindings_gen(with_classes?, b, e, cbl),
      )
  }
}

///|
/// Variant of [apply_with_bindings_gen] in which the terms are produced by
/// tactics.
pub fn apply_with_delayed_bindings_gen(
  b : Bool,
  e : Bool,
  l : @list.List[
    (
      Bool?,
      @lib.CAst[
        @engine.Tactic[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
      ],
    ),
  ],
) -> @engine.Tactic[Unit] {
  let one = (
    k : Bool?,
    f : @lib.CAst[
      @engine.Tactic[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
    ],
  ) => {
    @engine.Goal::enter(_ => {
      tcl_runwithholes(e, f.v, cb => {
        tac2_general_apply(
          respect_opaque=!b,
          b,
          b,
          e,
          k,
          @lib.CAst::make(cb, loc?=f.loc),
        )
      })
    })
  }
  fn aux(
    l : @list.List[
      (
        Bool?,
        @lib.CAst[
          @engine.Tactic[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
        ],
      ),
    ],
  ) -> @engine.Tactic[Unit] {
    match l {
      Empty => @engine.tcl_unit(())
      More((k, f), tail=Empty) => one(k, f)
      More((k, f), tail=cbl) => tcl_thenlast(one(k, f), aux(cbl))
    }
  }

  aux(l)
}

///|
/// Variant of [apply] which takes a term with bindings (e.g.
/// [apply foo with (x := 42)]).
pub fn apply_with_bindings(
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @engine.Tactic[Unit] {
  apply_with_bindings_gen(
    false,
    false,
    @list.List([(None, @lib.CAst::make(cb))]),
  )
}

///|
/// Variant of [eapply] which takes a term with bindings.
pub fn eapply_with_bindings(
  with_classes? : Bool,
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @engine.Tactic[Unit] {
  apply_with_bindings_gen(
    with_classes?,
    false,
    true,
    @list.List([(None, @lib.CAst::make(cb))]),
  )
}

///|
/// [apply t] applies the lemma [t] to the conclusion.
pub fn apply(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  apply_with_bindings_gen(
    false,
    false,
    @list.List([(None, @lib.CAst::make((c, NoBindings)))]),
  )
}

///|
/// Variant of [apply] which allows creating new evars.
pub fn eapply(with_classes? : Bool, c : @kernel.Constr) -> @engine.Tactic[Unit] {
  apply_with_bindings_gen(
    with_classes?,
    false,
    true,
    @list.List([(None, @lib.CAst::make((c, NoBindings)))]),
  )
}

///|
/// [apply_list (c :: l)] is [apply_with_bindings (c, ImplicitBindings l)].
fn tac2_apply_list(l : @list.List[@kernel.Constr]) -> @engine.Tactic[Unit] {
  match l {
    More(c, tail=l) => apply_with_bindings((c, ImplicitBindings(l)))
    Empty => abort("assert false: apply_list")
  }
}

// [apply_in hyp c] replaces
//
//    hyp : forall y1, ti -> t             hyp : rho(u)
//    ========================    with     ============  and the =======
//    goal                                 goal                  rho(ti)
//
//    assuming that [c] has type [forall x1..xn -> t' -> u] for some [t]
//    unifiable with [t'] with unifier [rho]

///|
fn tac2_progress_with_clause(
  env : @kernel.Env,
  flags : @pretyping.UnificationFlags,
  idt : (String, @kernel.Constr),
  clause : @proofs.Clausenv,
  mvs : @list.List[Int32],
) -> @proofs.Clausenv raise {
  let (id, t) = idt
  let innerclause = @proofs.mk_clenv_from_n(
    env,
    @proofs.clenv_evd(clause),
    0,
    (@engine.mk_var(id), t),
  )
  if mvs.is_empty() {
    raise Tac2UnableToApply
  }
  let f = (mv : Int32) => {
    fn find(innerclause : @proofs.Clausenv) -> @proofs.Clausenv? raise {
      let metas = @proofs.clenv_meta_list(innerclause)
      let submetas = (@proofs.clenv_arguments(innerclause), metas)
      Some(
        @proofs.clenv_instantiate(
          mv,
          flags~,
          submetas~,
          clause,
          (@engine.mk_var(id), @proofs.clenv_type(innerclause)),
        ),
      ) catch {
        e =>
          if @lib.CErrors::noncritical(e) {
            match @proofs.clenv_push_prod(innerclause) {
              Some((_, _, innerclause)) => find(innerclause)
              None => None
            }
          } else {
            raise e
          }
      }
    }

    find(innerclause)
  }
  for mv in mvs {
    match f(mv) {
      Some(v) => return v
      None => ()
    }
  }
  raise Tac2UnableToApply
}

///|
fn tac2_apply_in_once_main(
  flags : @pretyping.UnificationFlags,
  idt : (String, @kernel.Constr),
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  arg : (@lib.Loc?, @kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @proofs.Clausenv raise {
  let (loc, d, lbind) = arg
  let (_, t) = idt
  let thm = @pretyping.nf_betaiota(
    env,
    sigma,
    @pretyping.get_type_of(env, sigma, d),
  )
  fn aux(
    clause : @proofs.Clausenv,
    mvs : @list.List[Int32],
  ) -> @proofs.Clausenv raise {
    tac2_progress_with_clause(env, flags, idt, clause, mvs) catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          match @proofs.clenv_push_prod(clause) {
            Some((mv, dep, clause)) =>
              aux(clause, if dep { @list.List([]) } else { @list.List([mv]) })
            None =>
              match e {
                Tac2UnableToApply =>
                  unable_to_apply_lemma(loc?, env, sigma, thm, t)
                _ => raise e
              }
          }
        } else {
          raise e
        }
    }
  }

  let clenv = @proofs.make_clenv_binding(env, sigma, (d, thm), lbind)
  let mvs = @proofs.clenv_independent(clenv).rev()
  aux(clenv, mvs)
}

///|
fn tac2_apply_in_once(
  respect_opaque~ : Bool = false,
  with_delta : Bool,
  with_destruct : Bool,
  with_evars : Bool,
  naming : TacNameFlag,
  id : String,
  arg : (Bool?, @lib.CAst[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]),
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  let (clear_flag, { loc, v: (d, lbind), }) = arg
  @engine.Goal::enter(gl => {
    let t2 = @proofs.pf_get_hyp_typ(id, gl)
    let targetid = tac_find_name(
      true,
      @kernel.RelDecl::LocalAssum(
        {
          name: @kernel.Name::Anonymous,
          relevance: @kernel.Relevance::Relevant,
        },
        t2,
      ),
      naming,
      gl,
    )
    let replace = id == targetid
    fn aux(
      err : Error?,
      idstoclear : @list.List[String],
      with_destruct : Bool,
      c : @kernel.Constr,
    ) -> @engine.Tactic[Unit] {
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let idc = tac2_dest_var_opt(gl.sigma(), c)
        let flags = tac2_apply_flags(env, respect_opaque, with_delta)
        try {
          let clause = tac2_apply_in_once_main(
            flags,
            (id, t2),
            env,
            sigma,
            (loc, c, lbind),
          )
          let cleartac = @engine.tcl_then(
            apply_clear_request(clear_flag, false, idc),
            clear(idstoclear),
          )
          let refine = tcl_thenfirst(
            tac_clenv_refine_in(
              with_evars, targetid, replace, env, sigma, clause,
            ),
            cleartac,
          )
          tcl_thenfirst(tac_replace_error_option(err, refine), tac(targetid))
        } catch {
          e =>
            if with_destruct && @lib.CErrors::noncritical(e) {
              let err = match err {
                Some(err) => err
                None => e
              }
              tac_descend_in_conjunctions(
                @sorted_set.SortedSet::singleton(targetid),
                (err, b, id) => {
                  aux(Some(err), idstoclear.prepend(id), b, @engine.mk_var(id))
                },
                err,
                c,
              )
            } else {
              raise e
            }
        }
      })
    }

    aux(None, @list.List([]), with_destruct, d)
  })
}

///|
fn tac2_apply_in_delayed_once(
  respect_opaque~ : Bool = false,
  with_delta : Bool,
  with_destruct : Bool,
  with_evars : Bool,
  naming : TacNameFlag,
  id : String,
  arg : (
    Bool?,
    @lib.CAst[
      @engine.Tactic[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])],
    ],
  ),
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  let (clear_flag, { loc, v: f, }) = arg
  @engine.Goal::enter(_ => {
    tcl_runwithholes(with_evars, f, c => {
      tac2_apply_in_once(
        respect_opaque~,
        with_delta,
        with_destruct,
        with_evars,
        naming,
        id,
        (clear_flag, @lib.CAst::make(c, loc?)),
        tac,
      )
    })
  })
}

// A useful resolution tactic which, if c:A->B, transforms |- C into
// |- B -> C and |- A
//
//  Ltac lapply c :=
//   let ty := check c in
//   match eval hnf in ty with
//     ?A -> ?B => cut B; [ idtac | apply c ]
//   end.

///|
/// [cut_and_apply t] (where [t] has type [A -> B]) transforms a goal
/// [ |- C ] into two goals [ |- B -> C ] and [ |- A ].
pub fn cut_and_apply(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let (sigma, t) = @pretyping.type_of(env, sigma, c)
    match @engine.kind(sigma, @pretyping.hnf_constr(env, sigma, t)) {
      Prod(_, c1, c2) if @engine.Vars::noccurn(sigma, 1, c2) =>
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @proofs.refine(typecheck=false, sigma => {
            let typ = @engine.mk_prod(
              { name: Anonymous, relevance: Relevant, },
              c2,
              concl,
            )
            let (sigma, f) = @engine.new_evar(env, sigma, typ)
            let (sigma, x) = @engine.new_evar(env, sigma, c1)
            (sigma, @kernel.mk_app(f, [@kernel.mk_app(c, [x])]))
          }),
        )
      _ => need_dependent_product()
    }
  })
}

// Exact tactics ------------------------------------------------------------

///|
/// [exact_no_check x] solves the goal with term [x]. It does not check that
/// the type of [x] is convertible to the conclusion.
pub fn exact_no_check(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @proofs.refine(typecheck=false, h => (h, c))
}

///|
/// [exact_check x] solves the goal with term [x]. Fails if the type of [x]
/// does not match the conclusion.
pub fn exact_check(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    // We do not need to normalize the goal because we just check
    // convertibility
    let concl = gl.concl()
    let env = gl.env()
    let (sigma, ct) = @pretyping.type_of(env, sigma, c)
    tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      tcl_then(convert_leq(ct, concl), exact_no_check(c)),
    )
  })
}

///|
fn tac2_cast_no_check(
  cast : @kernel.CastKind,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    exact_no_check(@engine.mk_cast(c, cast, concl))
  })
}

///|
/// [vm_cast_no_check new_concl] solves the goal by inserting a [VMcast]
/// around [new_concl]; it does not check the conversion.
pub fn vm_cast_no_check(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  tac2_cast_no_check(VMcast, c)
}

///|
/// Same as [vm_cast_no_check] but uses a [NATIVEcast].
pub fn native_cast_no_check(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  tac2_cast_no_check(NATIVEcast, c)
}

///|
/// [exact_proof x] internalizes the constr_expr [x] using the conclusion,
/// and solves the goal using the internalized term.
pub fn exact_proof(c : @interp.ConstrExpr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let concl = gl.concl()
    @proofs.refine(typecheck=false, sigma => {
      @interp.interp_casted_constr_evars(
        env,
        sigma,
        c,
        concl,
        flags=@pretyping.all_and_fail_flags,
      )
    })
  })
}

///|
/// [assumption] solves the goal if it is convertible to the type of a
/// hypothesis. For efficiency reasons we first try to find a hypothesis
/// whose type is syntactically equal to the goal. If this fails we retry
/// with full conversion.
pub fn assumption() -> @engine.Tactic[Unit] {
  fn arec(
    gl : @engine.Goal,
    only_eq : Bool,
    l : @list.List[@kernel.NamedDecl],
  ) -> @engine.Tactic[Unit] raise {
    match l {
      Empty =>
        if only_eq {
          let hyps = gl.hyps()
          arec(gl, false, hyps)
        } else {
          tcl_zeromsg(@lib.str("No such assumption."))
        }
      More(decl, tail=rest) => {
        let t = decl.get_type()
        let concl = gl.concl()
        let sigma = gl.sigma()
        let ans = if only_eq {
          if @engine.eq_constr_e(sigma, t, concl) {
            Some(sigma)
          } else {
            None
          }
        } else {
          let env = gl.env()
          @pretyping.infer_conv(env, sigma, t, concl)
        }
        match ans {
          Some(sigma) =>
            @engine.tcl_then(
              @engine.PvUnsafe::tcl_evars(sigma),
              exact_no_check(@engine.mk_var(decl.id())),
            )
          None => arec(gl, only_eq, rest)
        }
      }
    }
  }

  @engine.Goal::enter(gl => {
    let hyps = gl.hyps()
    arec(gl, true, hyps)
  })
}

// Modification of a local context -----------------------------------------

///|
fn tac2_check_is_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  idl : @list.List[String],
  ids : @sorted_set.SortedSet[String],
  ty : @kernel.Constr,
) -> @engine.EvarMap raise {
  try {
    let (sigma, _) = @pretyping.sort_of(env, sigma, ty)
    sigma
  } catch {
    e =>
      if @lib.CErrors::noncritical(e) {
        depends_on_body(idl, ids, None)
      } else {
        raise e
      }
  }
}

///|
fn tac2_check_decl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  idl : @list.List[String],
  ids : @sorted_set.SortedSet[String],
  decl : @kernel.NamedDecl,
) -> @engine.EvarMap raise {
  let ty = decl.get_type()
  try {
    let (sigma, _) = @pretyping.sort_of(env, sigma, ty)
    let sigma = match decl {
      NLocalAssum(_) => sigma
      NLocalDef(_, _, c, _) => @pretyping.check(env, sigma, c, ty)
    }
    sigma
  } catch {
    e =>
      if @lib.CErrors::noncritical(e) {
        let id = decl.id()
        depends_on_body(idl, ids, Some(id))
      } else {
        raise e
      }
  }
}

///|
fn tac2_is_depends_on_body(e : Error) -> Bool {
  match e {
    DependsOnBody(_) => true
    @lib.LocatedError(_, e) => tac2_is_depends_on_body(e)
    _ => false
  }
}

///|
/// [clear_body ids] removes the definitions (but not the declarations) of
/// hypotheses [ids] from the context.
pub fn clear_body(idl : @list.List[String]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let concl = gl.concl()
    let sigma = gl.sigma()
    let ctx = env.named_context_val().named_context_with_status()
    let ids = @sorted_set.SortedSet::from_iter(idl.iter())
    let sorted = ids.to_array()
    sorted.sort_by((a, b) => @clib.CString::compare(a, b))
    for v in sorted {
      if !env.mem_named(v) {
        variable_has_no_value(v)
      }
    }
    // We assume the context to respect dependencies
    fn fold(
      ids : @sorted_set.SortedSet[String],
      ctx : @list.List[(@kernel.VarStatus, @kernel.NamedDecl)],
    ) -> (@kernel.Env, @engine.EvarMap, @sorted_set.SortedSet[String]) raise {
      if ids.is_empty() {
        let base_env = env.reset_context()
        let env = base_env.push_named_context(ctx)
        (env, sigma, @sorted_set.SortedSet::empty())
      } else {
        match ctx {
          Empty => abort("assert false: clear_body")
          More((status, decl), tail=ctx) => {
            let (decl, ids, found) = match decl {
              NLocalAssum(id, _, _) => {
                if ids.contains(id) {
                  variable_has_no_value(id)
                }
                (decl, ids, false)
              }
              NLocalDef(id, r, _, t) =>
                if ids.contains(id) {
                  (
                    @kernel.NamedDecl::NLocalAssum(id, r, t),
                    ids.remove(id),
                    true,
                  )
                } else {
                  (decl, ids, false)
                }
            }
            let (env, sigma, ids) = fold(ids, ctx)
            if ids.any(id => @engine.occur_var_in_decl(env, sigma, id, decl)) {
              let sigma = tac2_check_decl(env, sigma, idl, ids, decl) // can sigma really change?
              let ids = ids.insert(decl.id())
              (env.push_named(status, decl), sigma, ids.insert(decl.id()))
            } else {
              (
                env.push_named(status, decl),
                sigma,
                if found {
                  ids.insert(decl.id())
                } else {
                  ids
                },
              )
            }
          }
        }
      }
    }

    try {
      let (env, sigma, ids) = fold(ids, ctx)
      let sigma = if ids.any(id => @engine.occur_var(env, sigma, id, concl)) {
        tac2_check_is_type(env, sigma, idl, ids, concl)
      } else {
        sigma
      }
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_evars(sigma),
        @proofs.refine_with_principal(typecheck=false, sigma => {
          let (sigma, ev) = @engine.new_evar(env, sigma, concl)
          (sigma, ev, Some(@engine.dest_evar(sigma, ev).0))
        }),
      )
    } catch {
      e =>
        if tac2_is_depends_on_body(e) {
          @engine.tcl_zero(e)
        } else {
          raise e
        }
    }
  })
}

///|
fn tac2_clear_wildcards(
  ids : @list.List[@lib.CAst[String]],
) -> @engine.Tactic[Unit] {
  tcl_map(
    (lid : @lib.CAst[String]) => {
      tac_clear_gen(
        (env, sigma, _id, err, inglobal) => {
          @lib.CErrors::user_err(
            loc?=lid.loc,
            clear_dependency_msg(env, sigma, None, err, inglobal),
          )
        },
        @list.List([lid.v]),
      )
    },
    ids,
  )
}

///|
/// [intros_clearing bs] introduces as many variables as booleans in [bs].
/// Each boolean indicates whether to clear the introduced variable (if
/// [true]) or to keep it (if [false]).
pub fn intros_clearing(l : @list.List[Bool]) -> @engine.Tactic[Unit] {
  match l {
    Empty => @engine.tcl_unit(())
    More(false, tail=tl) => tcl_then(intro(), intros_clearing(tl))
    More(true, tail=tl) =>
      tcl_thenlist(
        @list.List([
          intro(),
          on_last_hyp_id(id => clear(@list.List([id]))),
          intros_clearing(tl),
        ]),
      )
  }
}

///|
/// [keep ids] clears every hypothesis except: the hypotheses in [ids], the
/// hypotheses which occur in the conclusion, and the hypotheses which occur
/// in the type or body of a kept hypothesis.
pub fn keep(hyps : @list.List[String]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    @engine.tcl_bind(@engine.tcl_env(), env => {
      let ccl = gl.concl()
      let sigma = gl.sigma()
      let mut cl : @list.List[String] = @list.List([])
      let mut kept : @list.List[@kernel.NamedDecl] = @list.List([])
      // [fold_named_context_reverse]: from the most recent declaration
      for decl in gl.env().named_context_val().named_context_with_status() {
        let decl = @engine.of_named_decl(decl.1)
        let hyp = decl.id()
        if hyps.contains(hyp) ||
          kept.iter().any(d => @engine.occur_var_in_decl(env, sigma, hyp, d)) ||
          @engine.occur_var(env, sigma, hyp, ccl) {
          kept = kept.prepend(decl)
        } else {
          cl = cl.prepend(hyp)
        }
      }
      clear(cl)
    })
  })
}

// Basic generalization tactics ----------------------------------------------

///|
/// [apply_type ~typecheck newcl args]: given a type [T] convertible to
/// [forall x1..xn:A1..An(x1..xn-1), G(x1..xn)] and [a1..an:A1..An(a1..an-1)]
/// such that the goal is [G(a1..an)], this generalizes [hyps |- goal] into
/// [hyps |- T].
pub fn apply_type(
  typecheck~ : Bool,
  newcl : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let concl = gl.concl()
    @proofs.refine_with_principal(typecheck=false, sigma => {
      let newcl = @pretyping.nf_betaiota(env, sigma, newcl) // As in former Logic.refine
      let (sigma, ev) = @engine.new_evar(env, sigma, newcl)
      let (sigma, c) = if typecheck {
        let (sigma, _) = @pretyping.sort_of(env, sigma, newcl)
        let mk = (c : @kernel.Constr) => {
          @pretyping.get_judgment_of(env, sigma, c)
        }
        let jev : @kernel.Judgment = { uj_val: ev, uj_type: newcl, }
        let jargs = []
        for a in args {
          jargs.push(mk(a))
        }
        let (sigma, jf) = @pretyping.judge_of_apply(env, sigma, jev, jargs)
        let sigma = @pretyping.check_actual_type(env, sigma, jf, concl)
        (sigma, jf.uj_val)
      } else {
        (sigma, @engine.applist(ev, args))
      }
      (sigma, c, Some(@engine.dest_evar(sigma, ev).0))
    })
  })
}

// Introduction tactics -------------------------------------------------------

///|
fn tac2_check_number_of_constructors(
  expctdnumopt : Int32?,
  i : Int32,
  nconstr : Int32,
) -> Unit raise {
  if i == 0 {
    constructors_numbered_from_one()
  }
  match expctdnumopt {
    Some(n) if n != nconstr => not_right_number_constructors(n)
    _ => ()
  }
  if i > nconstr {
    not_enough_constructors()
  }
}

///|
fn tac2_constructor_core(
  with_evars : Bool,
  cstr : @kernel.Constructor,
  lbind : @proofs.Bindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let (sigma, cons) = sigma.fresh_constructor_instance(env, cstr)
    let cons = @engine.mk_construct_u(cons.0, cons.1)
    let apply_tac = tac2_general_apply(
      true,
      false,
      with_evars,
      None,
      @lib.CAst::make((cons, lbind)),
    )
    tcl_then(@engine.PvUnsafe::tcl_evars(sigma), apply_tac)
  })
}

///|
/// [constructor_tac with_evars expected_num_ctors i bindings] checks that
/// the goal is an inductive [ind] and applies the [i]-th constructor of
/// [ind].
pub fn constructor_tac(
  with_evars : Bool,
  expctdnumopt : Int32?,
  i : Int32,
  lbind : @proofs.Bindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let ((ind, _), redcl) = @pretyping.reduce_to_quantified_ind(
      env, sigma, concl,
    )
    let nconstr = @kernel.lookup_mind_specif(env, ind).1.mind_consnames.length()
    tac2_check_number_of_constructors(expctdnumopt, i, nconstr)
    tcl_thenlist(
      @list.List([
        convert_concl(cast=false, check=false, redcl, DEFAULTcast),
        intros(),
        tac2_constructor_core(with_evars, { ind, idx: i, }, lbind),
      ]),
    )
  })
}

///|
/// [one_constructor i bindings] is [constructor_tac false None i bindings].
pub fn one_constructor(
  i : Int32,
  lbind : @proofs.Bindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  constructor_tac(false, None, i, lbind)
}

///|
/// [any_constructor with_evars tac] checks that the goal is an inductive
/// [ind] and tries to apply the constructors of [ind] one by one (from
/// first to last), running [tac] after each of them.
pub fn any_constructor(
  with_evars : Bool,
  tacopt : @engine.Tactic[Unit]?,
) -> @engine.Tactic[Unit] {
  let tac = (cstr : @kernel.Constructor) => {
    tac2_constructor_core(with_evars, cstr, NoBindings)
  }
  let one_constr = match tacopt {
    None => tac
    Some(t) => (cstr : @kernel.Constructor) => tcl_then(tac(cstr), t)
  }
  fn any_constr(
    ind : @kernel.Inductive,
    n : Int32,
    i : Int32,
  ) -> @engine.Tactic[Unit] {
    if i == n {
      one_constr({ ind, idx: i, })
    } else {
      tcl_ord(one_constr({ ind, idx: i, }), () => any_constr(ind, n, i + 1))
    }
  }

  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let ((ind, _), redcl) = @pretyping.reduce_to_quantified_ind(
      env, sigma, concl,
    )
    let nconstr = @kernel.lookup_mind_specif(env, ind).1.mind_consnames.length()
    if nconstr == 0 {
      no_constructors()
    }
    tcl_thenlist(
      @list.List([
        convert_concl(cast=false, check=false, redcl, DEFAULTcast),
        intros(),
        any_constr(ind, nconstr, 1),
      ]),
    )
  })
}

///|
/// Variant of [simplest_left] which takes an evar flag and bindings.
pub fn left_with_bindings(
  with_evars : Bool,
  lbind : @proofs.Bindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  constructor_tac(with_evars, Some(2), 1, lbind)
}

///|
/// Variant of [simplest_right] which takes an evar flag and bindings.
pub fn right_with_bindings(
  with_evars : Bool,
  lbind : @proofs.Bindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  constructor_tac(with_evars, Some(2), 2, lbind)
}

///|
/// Variant of [simplest_split] which takes an evar flag and bindings.
pub fn split_with_bindings(
  with_evars : Bool,
  l : @list.List[@proofs.Bindings[@kernel.Constr]],
) -> @engine.Tactic[Unit] {
  tcl_map(b => constructor_tac(with_evars, Some(1), 1, b), l)
}

///|
/// Variant of [simplest_split] which takes an evar flag and delayed
/// bindings.
pub fn split_with_delayed_bindings(
  with_evars : Bool,
  bl : @list.List[@proofs.DelayedOpen[@proofs.Bindings[@kernel.Constr]]],
) -> @engine.Tactic[Unit] {
  tcl_mapdelayedwithholes(with_evars, bl, b => {
    constructor_tac(with_evars, Some(1), 1, b)
  })
}

///|
/// Variant of [simplest_left] which takes bindings.
pub fn left(lbind : @proofs.Bindings[@kernel.Constr]) -> @engine.Tactic[Unit] {
  left_with_bindings(false, lbind)
}

///|
/// [simplest_left] checks the goal is an inductive with two constructors
/// and applies the first constructor.
pub fn simplest_left() -> @engine.Tactic[Unit] {
  left(NoBindings)
}

///|
/// Variant of [simplest_right] which takes bindings.
pub fn right(lbind : @proofs.Bindings[@kernel.Constr]) -> @engine.Tactic[Unit] {
  right_with_bindings(false, lbind)
}

///|
/// [simplest_right] checks the goal is an inductive with two constructors
/// and applies the second constructor.
pub fn simplest_right() -> @engine.Tactic[Unit] {
  right(NoBindings)
}

///|
/// Variant of [simplest_split] which takes bindings.
pub fn split(lbind : @proofs.Bindings[@kernel.Constr]) -> @engine.Tactic[Unit] {
  constructor_tac(false, Some(1), 1, lbind)
}

///|
/// [simplest_split] checks the goal is an inductive with one constructor
/// and applies the (unique) constructor.
pub fn simplest_split() -> @engine.Tactic[Unit] {
  split(NoBindings)
}
