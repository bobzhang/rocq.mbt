// Port of tactics/tactics.ml, fifth part (lines 2907-3379 of the OCaml
// file): ad hoc unfold, [specialize_eqs], [exfalso], reflexivity /
// symmetry / transitivity, [constr_eq], [unify], [evarconv_unify],
// [with_set_strategy], the [Simple] and [Internal] modules and [refine].
//
// Deviations:
// * The hooks [setoid_reflexivity], [setoid_symmetry],
//   [setoid_symmetry_in] and [setoid_transitivity] (set by Rewrite
//   upstream) are direct calls to rewrite.mbt's functions of the same
//   names.
// * [Tactics.Simple] is the namespace [Simple], [Tactics.Internal] is
//   [TacticsInternal]. The deprecated re-exports at the end of the file
//   ([NotConvertible], [fix], [mutual_fix], [cofix], [mutual_cofix]) are
//   the TacticErrors / FixTactics ones and are not duplicated.
// * [Environ.lookup_named] raising [Not_found] in [unfold_body] raises
//   [@library.NotFound].
// * [with_set_strategy] computes the evaluable references when it is
//   applied, as OCaml does, so it raises the user error on inductive types
//   or constructors at that point ([... raise]).
// * [Evarconv.UnableToUnify] caught by [specialize_eqs] is matched also
//   when wrapped in [@lib.LocatedError].
// * Upstream oddity kept: [specialize_eqs] builds the reflexivity proofs
//   with [mkConstructUi (ind, 0)] (constructor index 0).

// Ad hoc unfold ----------------------------------------------------------

///|
/// [unfold_body id] unfolds the definition of the local variable [id] in
/// the conclusion and in all hypotheses. Fails if [id] does not have a
/// body.
pub fn unfold_body(x : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    // We normalize the given hypothesis immediately.
    let env = gl.env()
    let sigma = gl.sigma()
    let xval = match env.lookup_named(x) {
      None => raise @library.NotFound
      Some(NLocalAssum(_)) => variable_has_no_value(x)
      Some(NLocalDef(_, _, xval, _)) => xval
    }
    after_hyp(x, aft => {
      let hl : @list.List[@pretyping.HypLocation] = aft.map(decl => {
        (decl.id(), InHyp)
      })
      let rfun : TacticReduction = (_, _, c) => {
        @engine.Vars::replace_vars(sigma, @list.List([(x, xval)]), c)
      }
      let reducth = (h : @pretyping.HypLocation) => {
        reduct_in_hyp(check=false, reorder=false, rfun, h)
      }
      let reductc = reduct_in_concl(
        cast=false,
        check=false,
        (rfun, DEFAULTcast),
      )
      tcl_thenlist(@list.List([tcl_map(reducth, hl), reductc]))
    })
  })
}

///|
fn tac2_dest_intro_patterns(
  with_evars : Bool,
  avoid : @sorted_set.SortedSet[String],
  thin : @list.List[@lib.CAst[String]],
  dest : @proofs.MoveLocation[String],
  pat : @proofs.IntroPatterns,
  tac : (@list.List[String], @list.List[@lib.CAst[String]]) -> @engine.Tactic[
    Unit,
  ] raise,
) -> @engine.Tactic[Unit] raise {
  tac2_intro_patterns_core(
    with_evars,
    avoid,
    @list.List([]),
    thin,
    dest,
    None,
    0,
    tac,
    pat,
  )
}

///|
/// XXX share with generalize.ml?
fn tac2_rocq_heq_ref() -> @kernel.GlobRef raise {
  @library.lib_ref("core.JMeq.type")
}

///|
fn tac2_compare_upto_variables(
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> Bool {
  fn compare(x : @kernel.Constr, y : @kernel.Constr) -> Bool {
    if (@engine.is_var(sigma, x) || @engine.is_rel(sigma, x)) &&
      (@engine.is_var(sigma, y) || @engine.is_rel(sigma, y)) {
      true
    } else {
      @engine.compare_constr(sigma, compare, x, y)
    }
  }

  compare(x, y)
}

///|
fn tac2_is_unable_to_unify(e : Error) -> Bool {
  match e {
    @pretyping.UnableToUnify(_, _) => true
    @lib.LocatedError(_, e) => tac2_is_unable_to_unify(e)
    _ => false
  }
}

///|
fn tac2_specialize_eqs(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let ty = @proofs.pf_get_hyp_typ(id, gl)
    let evars = Ref(gl.sigma())
    let unif = (
      env : @kernel.Env,
      evars : Ref[@engine.EvarMap],
      c1 : @kernel.Constr,
      c2 : @kernel.Constr,
    ) => {
      tac2_compare_upto_variables(evars.val, c1, c2) &&
      (try {
        let sigma = @pretyping.unify_delay(env, evars.val, c1, c2)
        evars.val = sigma
        true
      } catch {
        e => if tac2_is_unable_to_unify(e) { false } else { raise e }
      })
    }
    fn aux(
      in_eqs : Bool,
      ctx : @list.List[@kernel.RelDecl],
      acc : @kernel.Constr,
      ty : @kernel.Constr,
    ) -> (@kernel.Constr, Bool, @list.List[@kernel.RelDecl], @kernel.Constr) raise {
      match @engine.kind(evars.val, ty) {
        Prod(na, t, b) => {
          let t_kind = @engine.kind(evars.val, t)
          let ctx_env = () => @engine.push_rel_context({ decls: ctx, }, env)
          match t_kind {
            App(eq, args) if args.length() == 3 &&
              @engine.is_lib_ref(env, evars.val, "core.eq.type", eq) => {
              let (eqty, x, y) = (args[0], args[1], args[2])
              let c = if @engine.Vars::noccur_between(
                  evars.val,
                  1,
                  ctx.length(),
                  x,
                ) {
                y
              } else {
                x
              }
              let pt = @kernel.mk_app(eq, [eqty, c, c])
              let ind = @engine.dest_ind(evars.val, eq)
              let p = @kernel.mk_app(@engine.mk_construct_ui(ind.0, ind.1, 0), [
                eqty, c,
              ])
              if unif(ctx_env(), evars, pt, t) {
                aux(
                  true,
                  ctx,
                  @kernel.mk_app(acc, [p]),
                  @engine.Vars::subst1(p, b),
                )
              } else {
                (acc, in_eqs, ctx, ty)
              }
            }
            App(heq, args) if args.length() == 4 &&
              @engine.is_ref_x(env, evars.val, tac2_rocq_heq_ref(), heq) => {
              let (eqty, x, eqty2, y) = (args[0], args[1], args[2], args[3])
              let (eqt, c) = if @engine.Vars::noccur_between(
                  evars.val,
                  1,
                  ctx.length(),
                  x,
                ) {
                (eqty2, y)
              } else {
                (eqty, x)
              }
              let pt = @kernel.mk_app(heq, [eqt, c, eqt, c])
              let ind = @engine.dest_ind(evars.val, heq)
              let p = @kernel.mk_app(@engine.mk_construct_ui(ind.0, ind.1, 0), [
                eqt, c,
              ])
              if unif(ctx_env(), evars, pt, t) {
                aux(
                  true,
                  ctx,
                  @kernel.mk_app(acc, [p]),
                  @engine.Vars::subst1(p, b),
                )
              } else {
                (acc, in_eqs, ctx, ty)
              }
            }
            _ =>
              if in_eqs {
                (acc, in_eqs, ctx, ty)
              } else {
                let typeclass_candidate = @pretyping.is_maybe_class_type(
                  env,
                  evars.val,
                  t,
                )
                let (sigma, e) = @engine.new_evar(
                  typeclass_candidate~,
                  ctx_env(),
                  evars.val,
                  t,
                )
                evars.val = sigma
                aux(
                  false,
                  ctx.prepend(LocalDef(na, e, t)),
                  @kernel.mk_app(@engine.Vars::lift(1, acc), [@engine.mk_rel(1)]),
                  b,
                )
              }
          }
        }
        _ => (acc, in_eqs, ctx, ty)
      }
    }

    let (acc, worked, ctx, ty) = aux(
      false,
      @list.List([]),
      @engine.mk_var(id),
      ty,
    )
    let ctx1 = @engine.nf_rel_context_evar(evars.val, { decls: ctx, })
    let ctx2 : @kernel.RelContext = {
      decls: ctx1.decls.map(decl => {
        match decl {
          LocalDef(n, k, t) if @engine.is_evar(evars.val, k) => LocalAssum(n, t)
          decl => decl
        }
      }),
    }
    let ty1 = @engine.it_mk_prod_or_letin_e(ty, ctx2)
    let acc1 = @engine.it_mk_lambda_or_letin_e(acc, ctx2)
    let ty1 = @pretyping.whd_simpl(env, evars.val, ty1)
    let acc1 = @pretyping.whd_simpl(env, evars.val, acc1)
    let ty1 = @engine.nf_evar(evars.val, ty1)
    if worked {
      tcl_thenfirst(
        tac_internal_cut(true, id, ty1),
        exact_no_check(acc1), // refresh_universes_strict
      )
    } else {
      tcl_fail(@lib.str("Nothing to do in hypothesis ") + @lib.str(id))
    }
  })
}

///|
/// [specialize_eqs id]
pub fn specialize_eqs(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_ => {
    let msg = @lib.str("Specialization not allowed on dependent hypotheses")
    @engine.tcl_bind(
      @engine.tcl_or(clear(@list.List([id])), _ => tcl_zeromsg(msg)),
      _ => tac2_specialize_eqs(id),
    )
  })
}

///|
/// [exfalso] changes the conclusion to [False].
pub fn exfalso() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, f) = sigma.fresh_global(
      env,
      @library.lib_ref("core.False.type"),
    )
    let (ind, _) = @pretyping.reduce_to_atomic_ind(env, sigma, f)
    let s = @pretyping.get_sort_quality_or_set_of(env, sigma, gl.concl())
    let (sigma, elimc) = tac_find_ind_eliminator(env, sigma, ind.0, s)
    let elimc = @engine.mk_const_u(elimc.0, elimc.1)
    let elimt = @pretyping.get_type_of(env, sigma, elimc)
    let clause = @proofs.mk_clenv_from(env, sigma, (elimc, elimt))
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @proofs.res_pf(clause, flags=@pretyping.elim_flags(), with_evars=false),
    )
  })
}

// Tactics related with logic connectives -------------------------------------

// Reflexivity tactics

///|
fn tac2_maybe_betadeltaiota_concl(
  allowred : Bool,
  gl : @engine.Goal,
) -> @kernel.Constr raise {
  let env = gl.env()
  let sigma = gl.sigma()
  let concl = gl.concl()
  if !allowred {
    concl
  } else {
    @pretyping.whd_all(env, sigma, concl)
  }
}

///|
/// [reflexivity_red reduce] solves a goal of the form [x = y].
pub fn reflexivity_red(allowred : Bool) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    // PL: usual reflexivity don't perform any reduction when searching for
    // an equality, but we may need to do some when called back from inside
    // setoid_reflexivity (see Optimize cases in setoid_replace.ml).
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = tac2_maybe_betadeltaiota_concl(allowred, gl)
    match match_with_equality_type(env, sigma, concl) {
      None => @engine.tcl_zero(NoEquationFound)
      Some(_) => one_constructor(1, NoBindings)
    }
  })
}

///|
/// Variant of [reflexivity_red] which does not perform reduction, and falls
/// back to [setoid_reflexivity] in case of failure.
pub fn reflexivity() -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(reflexivity_red(false), e => {
    match e {
      NoEquationFound => setoid_reflexivity()
      e => @engine.tcl_zero(e)
    }
  })
}

///|
/// [intros_reflexivity] performs [intros] followed by [reflexivity].
pub fn intros_reflexivity() -> @engine.Tactic[Unit] {
  tcl_then(intros(), reflexivity())
}

// Symmetry tactics

// This tactic first tries to apply a constant named sym_eq, where eq is the
// name of the equality predicate. If this constant is not defined and the
// conclusion is a=b, it solves the goal doing (Cut b=a;Intro H;Case
// H;Constructor 1)

///|
/// This is probably not very useful any longer
fn tac2_prove_symmetry(
  hdcncl : @kernel.Constr,
  eq_kind : EquationKind,
) -> @engine.Tactic[Unit] {
  let symc = match eq_kind {
    MonomorphicLeibnizEq(c1, c2) => @kernel.mk_app(hdcncl, [c2, c1])
    PolymorphicLeibnizEq(typ, c1, c2) => @kernel.mk_app(hdcncl, [typ, c2, c1])
    HeterogenousEq(t1, c1, t2, c2) => @kernel.mk_app(hdcncl, [t2, c2, t1, c1])
  }
  tcl_thenfirst(
    cut(symc),
    tcl_thenlist(
      @list.List([
        intro(),
        on_last_hyp(c => simplest_case(c)),
        one_constructor(1, NoBindings),
      ]),
    ),
  )
}

///|
fn tac2_match_with_equation(
  c : @kernel.Constr,
) -> @engine.Tactic[(@library.RocqEqData?, @kernel.Constr, EquationKind)] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    @engine.tcl_bind(@engine.tcl_env(), env => {
      let res = match_with_equation(env, sigma, c) catch {
        NoEquationFound => return @engine.tcl_zero(NoEquationFound)
        e => raise e
      }
      @engine.tcl_unit(res)
    })
  })
}

///|
/// [symmetry_red reduce] checks the goal is of the form [x = y] and changes
/// it to [y = x].
pub fn symmetry_red(allowred : Bool) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    // PL: usual symmetry don't perform any reduction when searching for an
    // equality, but we may need to do some when called back from inside
    // setoid_reflexivity (see Optimize cases in setoid_replace.ml).
    let concl = tac2_maybe_betadeltaiota_concl(allowred, gl)
    @engine.tcl_bind(tac2_match_with_equation(concl), with_eqn => {
      match with_eqn {
        (Some(eq_data), _, _) =>
          tcl_then(
            convert_concl(cast=false, check=false, concl, DEFAULTcast),
            @engine.tcl_bind(pf_constr_of_global(eq_data.sym), c => apply(c)),
          )
        (None, eq, eq_kind) => tac2_prove_symmetry(eq, eq_kind)
      }
    })
  })
}

///|
/// Variant of [symmetry_red] which does not perform reduction, and falls
/// back to [setoid_symmetry] in case of failure.
pub fn symmetry() -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(symmetry_red(false), e => {
    match e {
      NoEquationFound => setoid_symmetry()
      e => @engine.tcl_zero(e)
    }
  })
}

///|
/// [symmetry_in id] reverses the equality in the hypothesis [id].
fn tac2_symmetry_in(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, ctype) = @pretyping.type_of(env, sigma, @engine.mk_var(id))
    let (sign, t) = @engine.decompose_prod_decls_e(sigma, ctype)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @engine.tcl_orelse(
        @engine.tcl_bind(tac2_match_with_equation(t), r => {
          let (_, hdcncl, eq) = r
          let symccl = match eq {
            MonomorphicLeibnizEq(c1, c2) => @kernel.mk_app(hdcncl, [c2, c1])
            PolymorphicLeibnizEq(typ, c1, c2) =>
              @kernel.mk_app(hdcncl, [typ, c2, c1])
            HeterogenousEq(t1, c1, t2, c2) =>
              @kernel.mk_app(hdcncl, [t2, c2, t1, c1])
          }
          tcl_thens(
            cut(@engine.it_mk_prod_or_letin_e(symccl, sign)),
            @list.List([
              intro_replacing(id),
              tcl_thenlist(
                @list.List([
                  intros(),
                  symmetry(),
                  apply(@engine.mk_var(id)),
                  assumption(),
                ]),
              ),
            ]),
          )
        }),
        e => {
          match e {
            NoEquationFound => setoid_symmetry_in(id)
            e => @engine.tcl_zero(e)
          }
        },
      ),
    )
  })
}

///|
/// [intros_symmetry clause] performs [intros] followed by [symmetry] on all
/// the locations indicated by [clause].
pub fn intros_symmetry(cl : @pretyping.Clause) -> @engine.Tactic[Unit] {
  on_clause(
    o => {
      match o {
        None => tcl_then(intros(), symmetry())
        Some(id) => tac2_symmetry_in(id)
      }
    },
    cl,
  )
}

// Transitivity tactics

// This tactic first tries to apply a constant named eq_trans, where eq is
// the name of the equality predicate. If this constant is not defined and
// the conclusion is a=b, it solves the goal doing Cut x1=x2; [Cut x2=x3;
// [Intros e1 e2; Case e2;Assumption | Idtac] | Idtac] --Eduardo (19/8/97)

///|
/// This is probably not very useful any longer
fn tac2_prove_transitivity(
  hdcncl : @kernel.Constr,
  eq_kind : EquationKind,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let (eq1, eq2) = match eq_kind {
      MonomorphicLeibnizEq(c1, c2) =>
        (@kernel.mk_app(hdcncl, [c1, t]), @kernel.mk_app(hdcncl, [t, c2]))
      PolymorphicLeibnizEq(typ, c1, c2) =>
        (
          @kernel.mk_app(hdcncl, [typ, c1, t]),
          @kernel.mk_app(hdcncl, [typ, t, c2]),
        )
      HeterogenousEq(typ1, c1, typ2, c2) => {
        let env = gl.env()
        let sigma = gl.sigma()
        let typt = @pretyping.get_type_of(env, sigma, t)
        (
          @kernel.mk_app(hdcncl, [typ1, c1, typt, t]),
          @kernel.mk_app(hdcncl, [typt, t, typ2, c2]),
        )
      }
    }
    tcl_thenfirst(
      cut(eq2),
      tcl_thenfirst(
        cut(eq1),
        tcl_thenlist(
          @list.List([
            tcl_do(2, intro()),
            on_last_hyp(c => simplest_case(c)),
            assumption(),
          ]),
        ),
      ),
    )
  })
}

///|
/// [transitivity_red reduce t] checks the goal is of the form [x = y] and
/// changes it to [x = t] and [t = y].
pub fn transitivity_red(
  allowred : Bool,
  t : @kernel.Constr?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    // PL: usual transitivity don't perform any reduction when searching for
    // an equality, but we may need to do some when called back from inside
    // setoid_reflexivity (see Optimize cases in setoid_replace.ml).
    let concl = tac2_maybe_betadeltaiota_concl(allowred, gl)
    @engine.tcl_bind(tac2_match_with_equation(concl), with_eqn => {
      match with_eqn {
        (Some(eq_data), _, _) =>
          tcl_then(
            convert_concl(cast=false, check=false, concl, DEFAULTcast),
            match t {
              None =>
                @engine.tcl_bind(pf_constr_of_global(eq_data.trans), c => {
                  eapply(c)
                })
              Some(t) =>
                @engine.tcl_bind(pf_constr_of_global(eq_data.trans), trans => {
                  tac2_apply_list(@list.List([trans, t]))
                })
            },
          )
        (None, eq, eq_kind) =>
          match t {
            None =>
              tcl_zeromsg(
                @lib.str("etransitivity not supported for this relation."),
              )
            Some(t) => tac2_prove_transitivity(eq, eq_kind, t)
          }
      }
    })
  })
}

///|
fn tac2_transitivity_gen(t : @kernel.Constr?) -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(transitivity_red(false, t), e => {
    match e {
      NoEquationFound => setoid_transitivity(t)
      e => @engine.tcl_zero(e)
    }
  })
}

///|
/// Variant of [transitivity_red] which does not perform reduction, uses
/// [eapply eq_trans], and falls back to [setoid_transitivity] in case of
/// failure.
pub fn etransitivity() -> @engine.Tactic[Unit] {
  tac2_transitivity_gen(None)
}

///|
/// Variant of [transitivity_red] which does not perform reduction, uses
/// [apply eq_trans with t], and falls back to [setoid_transitivity] in case
/// of failure.
pub fn transitivity(t : @kernel.Constr) -> @engine.Tactic[Unit] {
  tac2_transitivity_gen(Some(t))
}

///|
/// [intros_transitivity t] performs [intros] followed by [transitivity t]
/// or [etransitivity].
pub fn intros_transitivity(n : @kernel.Constr?) -> @engine.Tactic[Unit] {
  tcl_then(intros(), tac2_transitivity_gen(n))
}

///|
/// [constr_eq ~strict x y] checks that [x] and [y] are syntactically equal
/// (i.e. alpha-equivalent), up to universes.
pub fn constr_eq(
  strict~ : Bool,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  let fail_ = () => tcl_fail(@lib.str("Not equal"))
  let fail_universes = () => tcl_fail(@lib.str("Not equal (due to universes)"))
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let evd = gl.sigma()
    match @engine.eq_constr_universes(env, evd, x, y) {
      Some(csts) =>
        if strict {
          if evd.ustate().check_constraints(csts) {
            @engine.tcl_unit(())
          } else {
            fail_universes()
          }
        } else {
          let csts = csts.force()
          let evd = evd.add_constraints(csts) catch {
            @kernel.UniverseInconsistency(_) => return fail_universes()
            e => raise e
          }
          @engine.PvUnsafe::tcl_evars(evd)
        }
      None => fail_()
    }
  })
}

///|
/// Legacy unification. Use [evarconv_unify] instead.
pub fn unify(
  state~ : @kernel.TransparentState = @kernel.transparent_state_full,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    try {
      let core_flags = {
        ..@pretyping.default_unify_flags().core_unify_flags,
        modulo_delta: state,
        modulo_conv_on_closed_terms: Some(state),
      }
      // What to do on merge and subterm flags??
      let flags = {
        ..@pretyping.default_unify_flags(),
        core_unify_flags: core_flags,
        merge_unify_flags: core_flags,
        subterm_unify_flags: {
          ..core_flags,
          modulo_delta: @kernel.transparent_state_empty,
        },
      }
      let (_, sigma) = @pretyping.w_unify(env, sigma, CONV, flags~, x, y)
      @engine.PvUnsafe::tcl_evars(sigma)
    } catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          @engine.tcl_zero(
            @pretyping.PretypeError(env, sigma, CannotUnify(x, y, None)),
          )
        } else {
          raise e
        }
    }
  })
}

///|
/// [evarconv_unify ?state ?with_ho x y] unifies [x] and [y], instantiating
/// evars and adding universe constraints as needed.
pub fn evarconv_unify(
  state~ : @kernel.TransparentState = @kernel.transparent_state_full,
  with_ho~ : Bool = true,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    try {
      let flags = @pretyping.default_flags_of(state)
      let sigma = @pretyping.unify(flags~, with_ho~, env, sigma, CONV, x, y)
      @engine.PvUnsafe::tcl_evars(sigma)
    } catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          @engine.tcl_zero(
            @pretyping.PretypeError(env, sigma, CannotUnify(x, y, None)),
          )
        } else {
          raise e
        }
    }
  })
}

///|
/// Tactic analogous to the [Strategy] vernacular, but only applied locally
/// to the tactic argument.
pub fn[A] with_set_strategy(
  lvl_ql : @list.List[(@kernel.OracleLevel, @list.List[@kernel.GlobRef])],
  k : @engine.Tactic[A],
) -> @engine.Tactic[A] raise {
  let glob_key = (r : @kernel.GlobRef) => {
    match r {
      ConstRef(sp) =>
        match @pretyping.PrimitiveProjections::find_opt(sp) {
          None => @pretyping.EvaluableRef::EvalConstRef(sp)
          Some(p) => EvalProjectionRef(p)
        }
      VarRef(id) => EvalVarRef(id)
      _ =>
        @lib.CErrors::user_err(
          @lib.str(
            "cannot set an inductive type or a constructor as transparent",
          ),
        )
    }
  }
  let get_strategy = (
    env : @kernel.Env,
    kl : @list.List[(@kernel.OracleLevel, @pretyping.EvaluableRef)],
  ) => {
    let ts = env.oracle()
    kl.map(lk => {
      (ts.get_strategy(@pretyping.evaluable_to_kevaluable(lk.1)), lk.1)
    })
  }
  let set_strategy = (
    env : @kernel.Env,
    kl : @list.List[(@kernel.OracleLevel, @pretyping.EvaluableRef)],
  ) => {
    let mut ts = env.oracle()
    for lk in kl {
      ts = ts.set_strategy(@pretyping.evaluable_to_kevaluable(lk.1), lk.0)
    }
    env.set_oracle(ts)
  }
  let kl0 = []
  for lq in lvl_ql {
    let (lvl, ql) = lq
    for q in ql {
      kl0.push((lvl, glob_key(q)))
    }
  }
  let kl = @list.List(kl0)
  @engine.tcl_bind(@engine.tcl_env(), env => {
    let orig_kl = get_strategy(env, kl)
    let env = set_strategy(env, kl)
    @engine.tcl_bind(@engine.tcl_then(@engine.PvUnsafe::tcl_setenv(env), k), res => {
      @engine.tcl_bind(@engine.tcl_env(), env => {
        let env = set_strategy(env, orig_kl)
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_setenv(env),
          @engine.tcl_unit(res),
        )
      })
    })
  })
}

///|
/// [Tactics.Simple]: simplified version of some of the above tactics.
pub(all) struct Simple {}

///|
pub fn Simple::intro(x : String) -> @engine.Tactic[Unit] {
  intro_move(Some(x), MoveLast)
}

///|
pub fn Simple::apply(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  apply_with_bindings_gen(
    false,
    false,
    @list.List([(None, @lib.CAst::make((c, NoBindings)))]),
  )
}

///|
pub fn Simple::eapply(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  apply_with_bindings_gen(
    false,
    true,
    @list.List([(None, @lib.CAst::make((c, NoBindings)))]),
  )
}

///|
pub fn Simple::elim(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  elim(false, None, (c, NoBindings), None)
}

///|
pub fn Simple::case(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  general_case_analysis(false, None, (c, NoBindings))
}

///|
pub fn Simple::apply_in(
  id : String,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  apply_in(
    false,
    false,
    id,
    @list.List([(None, @lib.CAst::make((c, NoBindings)))]),
    None,
  )
}

// Tacticals defined directly in term of Proofview ------------------------

///|
/// The reducing tactic called after [refine]. For backward compatibility
/// reasons, we do not contract let-ins, but we unfold them.
pub fn reduce_after_refine() -> @engine.Tactic[Unit] {
  let redfun : TacticReduction = (env, sigma, t) => {
    let flags = @kernel.red_allnolet.add_transparent(
      @kernel.transparent_state_empty,
    )
    @pretyping.clos_norm_flags(flags, env, sigma, t)
  }
  reduct_in_concl(cast=false, check=false, (redfun, DEFAULTcast))
}

///|
/// [refine ~typecheck c] is [Refine.refine ~typecheck c] followed by
/// beta-iota-reduction of the conclusion.
pub fn refine(
  typecheck~ : Bool,
  c : (@engine.EvarMap) -> (@engine.EvarMap, @kernel.Constr) raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_then(@proofs.refine(typecheck~, c), reduce_after_refine())
}

///|
/// [Tactics.Internal] (internals, do not use).
pub(all) struct TacticsInternal {}

///|
pub fn[C] TacticsInternal::explicit_intro_names(
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
) -> @sorted_set.SortedSet[String] {
  tac2_explicit_intro_names(l)
}

///|
pub fn[C] TacticsInternal::check_name_unicity(
  env : @kernel.Env,
  ok : @list.List[String],
  seen : @list.List[String],
  l : @list.List[@lib.CAst[@proofs.IntroPatternExpr[C]]],
) -> Unit raise {
  tac2_check_name_unicity(env, ok, seen, l)
}

///|
pub fn TacticsInternal::clear_gen(
  fail : (
    @kernel.Env,
    @engine.EvarMap,
    String,
    @engine.ClearDependencyErrorKind,
    @kernel.GlobRef?,
  ) -> (@engine.EvarMap, @kernel.NamedContextVal, @kernel.Constr) raise,
  ids : @list.List[String],
) -> @engine.Tactic[Unit] {
  tac_clear_gen(fail, ids)
}

///|
pub fn TacticsInternal::clear_wildcards(
  ids : @list.List[@lib.CAst[String]],
) -> @engine.Tactic[Unit] {
  tac2_clear_wildcards(ids)
}

///|
pub fn TacticsInternal::dest_intro_patterns(
  with_evars : Bool,
  avoid : @sorted_set.SortedSet[String],
  thin : @list.List[@lib.CAst[String]],
  dest : @proofs.MoveLocation[String],
  pat : @proofs.IntroPatterns,
  tac : (@list.List[String], @list.List[@lib.CAst[String]]) -> @engine.Tactic[
    Unit,
  ] raise,
) -> @engine.Tactic[Unit] raise {
  tac2_dest_intro_patterns(with_evars, avoid, thin, dest, pat, tac)
}
