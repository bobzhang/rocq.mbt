// Port of tactics/tactics.ml, lines 892-1656 (introduction tactics,
// quantified hypotheses, destruction arguments, the cut tactic and the
// elimination / case analysis tactics, up to the "Resolution tactics"
// banner). See tactics.mbt for the general deviations.
//
// Deviations:
// * [is_quantified_hypothesis] cannot raise: it looks for the hypothesis
//   without reduction, which raises nothing.
// * [try_intros_until], [on_induction_arg] and [clenv_refine_in] are
//   [raise] functions: the tactic they build applies the argument tactic
//   eagerly ([tac id]) or poses the dependent evars of the clause, which
//   may raise while the tactic is built, as in OCaml.
// * [Exception IsNonrec] is the private suberror [TacIsNonrec].
// * [destVar]/[destRef] followed by [with DestKO] are pattern matches on
//   [EConstr.kind].
// * [nth_arg] returns an option ([Failure]/[Invalid_argument] of
//   [List.last]/[List.nth] is [None]).

// Introduction tactics --------------------------------------------------------

///|
/// [find_intro_names env sigma ctx] returns the names that would be created
/// by [intros], without actually doing [intros].
///
/// This function is supposed to be compatible with an iteration of
/// [find_name] above. As [default_id] checks the sort of the type to build
/// hyp names, we maintain an environment to be able to type dependent
/// hyps.
pub fn find_intro_names(
  env0 : @kernel.Env,
  sigma : @engine.EvarMap,
  ctxt : @kernel.RelContext,
) -> @list.List[String] raise {
  // List.fold_right over the context: oldest declaration first
  let mut env = env0
  let mut idl : @list.List[String] = @list.List([])
  let mut avoid : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  for decl in ctxt.decls.to_array().rev() {
    let name = fresh_id_in_env(avoid, tac_default_id(env, sigma, decl), env0)
    env = @engine.push_rel(decl, env)
    idl = idl.prepend(name)
    avoid = avoid.insert(name)
  }
  idl.rev()
}

///|
/// [build_intro_tac id dest tac]
fn tac_build_intro_tac(
  id : String,
  dest : @proofs.MoveLocation[String],
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  match dest {
    MoveLast => tcl_then(introduction(id), tac(id))
    dest => {
      let t = tac(id)
      tcl_thenlist(@list.List([introduction(id), move_hyp(id, dest), t]))
    }
  }
}

///|
/// [intro_then_gen name_flag move_flag ~force ~dep tac]
fn tac_intro_then_gen(
  name_flag : TacNameFlag,
  move_flag : @proofs.MoveLocation[String],
  force~ : Bool,
  dep~ : Bool,
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    match @engine.kind(sigma, concl) {
      Prod(name, t, u) if !dep || !@engine.Vars::noccurn(sigma, 1, u) => {
        let name = tac_find_name(false, LocalAssum(name, t), name_flag, gl)
        tac_build_intro_tac(name, move_flag, tac)
      }
      LetIn(name, b, t, u) if !dep || !@engine.Vars::noccurn(sigma, 1, u) => {
        let name = tac_find_name(false, LocalDef(name, b, t), name_flag, gl)
        tac_build_intro_tac(name, move_flag, tac)
      }
      Evar(evk, args) if force => {
        let name = tac_find_name(
          false,
          LocalAssum({ name: Anonymous, relevance: Relevant, }, concl),
          name_flag,
          gl,
        )
        let (sigma, _t) = @pretyping.define_evar_as_product(
          env,
          sigma,
          name~,
          (evk, args),
        )
        tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          tac_intro_then_gen(name_flag, move_flag, force~, dep~, tac),
        )
      }
      _ =>
        @engine.tcl_then(
          if !force {
            @engine.tcl_zero(
              @proofs.RefinerError(env, sigma, IntroNeedsProduct),
            )
            // Note: red_in_concl includes betaiotazeta and this was like
            // this since at least V6.3 (a pity that intro do betaiotazeta
            // only when reduction is needed; and probably also a pity that
            // intro does zeta)
          } else {
            @engine.tcl_unit(())
          },
          @engine.tcl_orelse(
            tcl_then(
              hnf_in_concl(),
              tac_intro_then_gen(name_flag, move_flag, force=false, dep~, tac),
            ),
            e => {
              match tac_strip_loc(e) {
                @proofs.RefinerError(_, _, IntroNeedsProduct) =>
                  tcl_zeromsg(
                    loc?=tac_loc_of_error(e),
                    @lib.str("No product even after head-reduction."),
                  )
                _ => @engine.tcl_zero(e)
              }
            },
          ),
        )
    }
  })
}

///|
/// [drop_intro_name]
fn tac_drop_intro_name(_id : String) -> @engine.Tactic[Unit] {
  @engine.tcl_unit(())
}

///|
/// [intro_gen n m ~force ~dep]
fn tac_intro_gen(
  n : TacNameFlag,
  m : @proofs.MoveLocation[String],
  force~ : Bool,
  dep~ : Bool,
) -> @engine.Tactic[Unit] {
  tac_intro_then_gen(n, m, force~, dep~, id => tac_drop_intro_name(id))
}

///|
/// [intro_mustbe_force id] is the same as [introf] but the name [id] is
/// used instead of an automatically-generated name.
pub fn intro_mustbe_force(id : String) -> @engine.Tactic[Unit] {
  tac_intro_gen(
    NamingMustBe(@lib.CAst::make(id)),
    MoveLast,
    force=true,
    dep=false,
  )
}

///|
/// [intro_using_then id tac] introduces a single variable named [id]
/// (refreshed if needed), and applies [tac] to the resulting identifier.
pub fn intro_using_then(
  id : String,
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  tac_intro_then_gen(
    NamingBasedOn(id, @sorted_set.SortedSet::empty()),
    MoveLast,
    force=false,
    dep=false,
    tac,
  )
}

///|
/// [intro_using id]
fn tac_intro_using(id : String) -> @engine.Tactic[Unit] {
  intro_using_then(id, id => tac_drop_intro_name(id))
}

///|
/// [intro_then tac] introduces a single variable with an
/// automatically-generated name, and applies [tac] to it.
pub fn intro_then(
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  tac_intro_then_gen(
    NamingAvoid(@sorted_set.SortedSet::empty()),
    MoveLast,
    force=false,
    dep=false,
    tac,
  )
}

///|
/// [intro] introduces a single variable with an automatically-generated
/// name.
pub fn intro() -> @engine.Tactic[Unit] {
  intro_then(id => tac_drop_intro_name(id))
}

///|
/// [introf] is a more aggressive version of [intro].
pub fn introf() -> @engine.Tactic[Unit] {
  tac_intro_gen(
    NamingAvoid(@sorted_set.SortedSet::empty()),
    MoveLast,
    force=true,
    dep=false,
  )
}

///|
/// [intro_avoiding avoid]
pub fn intro_avoiding(
  l : @sorted_set.SortedSet[String],
) -> @engine.Tactic[Unit] {
  tac_intro_gen(NamingAvoid(l), MoveLast, force=false, dep=false)
}

///|
/// [intro_move_avoid id_opt avoid loc]
pub fn intro_move_avoid(
  idopt : String?,
  avoid : @sorted_set.SortedSet[String],
  hto : @proofs.MoveLocation[String],
) -> @engine.Tactic[Unit] {
  match idopt {
    None => tac_intro_gen(NamingAvoid(avoid), hto, force=true, dep=false)
    Some(id) =>
      tac_intro_gen(
        NamingMustBe(@lib.CAst::make(id)),
        hto,
        force=true,
        dep=false,
      )
  }
}

///|
/// [intro_move id_opt loc] introduces a single variable and moves it to
/// location [loc].
pub fn intro_move(
  idopt : String?,
  hto : @proofs.MoveLocation[String],
) -> @engine.Tactic[Unit] {
  intro_move_avoid(idopt, @sorted_set.SortedSet::empty(), hto)
}

// Multiple introduction tactics -----------------------------------------------

///|
/// Generalization of [intro_mustbe_force] to a list of variables.
pub fn intros_mustbe_force(l : @list.List[String]) -> @engine.Tactic[Unit] {
  match l {
    Empty => @engine.tcl_unit(())
    More(str, tail=l) =>
      tcl_then(intro_mustbe_force(str), intros_mustbe_force(l))
  }
}

///|
fn tac_intros_using_then_helper(
  tac : (@list.List[String]) -> @engine.Tactic[Unit] raise,
  acc : @list.List[String],
  l : @list.List[String],
) -> @engine.Tactic[Unit] raise {
  match l {
    Empty => tac(acc.rev())
    More(str, tail=l) =>
      intro_using_then(str, str2 => {
        tac_intros_using_then_helper(tac, acc.prepend(str2), l)
      })
  }
}

///|
/// Generalization of [intro_using_then] to a list of variables.
pub fn intros_using_then(
  l : @list.List[String],
  tac : (@list.List[String]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  tac_intros_using_then_helper(tac, @list.List([]), l)
}

///|
fn tac_is_overbound(bound : Int32?, n : Int32) -> Bool {
  match bound {
    None => false
    Some(p) => n >= p
  }
}

///|
/// [intro_forthcoming_last_then_gen avoid dep_flag bound n tac]
fn tac_intro_forthcoming_last_then_gen(
  avoid : @sorted_set.SortedSet[String],
  dep_flag : Bool,
  bound : Int32?,
  n : Int32,
  tac : (@list.List[String]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let relevance = gl.relevance()
    let avoid = {
      let avoid2 = env.named_context_val().ids()
      if avoid.is_empty() {
        avoid2
      } else {
        avoid2.union(avoid)
      }
    }
    // [decompose env avoid n concl subst decls ndecls]
    let subst0 : @kernel.Subs[@kernel.Constr] = @kernel.subs_id(0)
    let decls0 : @list.List[@kernel.RelDecl] = @list.List([])
    let ndecls0 : @list.List[@kernel.NamedDecl] = @list.List([])
    let (ndecls, decls, nconcl) = for denv = env, avoid = avoid, n = n, concl = concl, subst = subst0, decls = decls0, ndecls = ndecls0 {
      let decl : (@kernel.RelDecl, @kernel.Constr)? = if tac_is_overbound(
          bound, n,
        ) {
        None
      } else {
        match @engine.kind(sigma, concl) {
          Prod(na, t, u) if !dep_flag || !@engine.Vars::noccurn(sigma, 1, u) =>
            Some((LocalAssum(na, t), u))
          LetIn(na, b, t, u) if !dep_flag || !@engine.Vars::noccurn(sigma, 1, u) =>
            Some((LocalDef(na, b, t), u))
          _ => None
        }
      }
      match decl {
        None => break (ndecls, decls, @kernel.esubst_constr(subst, concl))
        Some((decl, concl)) => {
          let id = tac_default_id(denv, sigma, decl)
          let id = @engine.next_ident_away_in_goal(
            @library.Global::env(),
            id,
            avoid,
          )
          let avoid = avoid.insert(id)
          let denv = @engine.push_rel(decl, denv)
          let ndecl : @kernel.NamedDecl = match decl {
            LocalAssum(na, t) => NLocalAssum(id, na.relevance, t)
            LocalDef(na, b, t) => NLocalDef(id, na.relevance, b, t)
          }
          let ndecl = ndecl.map(c => @kernel.esubst_constr(subst, c))
          let subst = @kernel.subs_cons(@engine.mk_var(id), subst)
          continue denv,
            avoid,
            n + 1,
            concl,
            subst,
            decls.prepend(decl),
            ndecls.prepend(ndecl)
        }
      }
    }
    let ids = ndecls.map(d => d.id())
    if ids.is_empty() {
      tac(@list.List([]))
    } else {
      let t = tac(ids)
      @engine.tcl_then(
        @proofs.refine_with_principal(typecheck=false, sigma => {
          let ctx = env.named_context_val()
          let mut nctx = ctx
          for d in ndecls.to_array().rev() {
            nctx = nctx.push(ProofVar, d)
          }
          let inst : @clib.SList[@kernel.Constr] = @clib.SList::defaultn(
            env.named_context().length(),
            @clib.SList::empty(),
          )
          let mut ninst = inst
          for i = decls.length(); i >= 1; i = i - 1 {
            ninst = @clib.SList::cons(@engine.mk_rel(i), ninst)
          }
          let (sigma, ev) = @engine.new_pure_evar(
            nctx,
            sigma,
            relevance~,
            nconcl,
          )
          (
            sigma,
            @engine.it_mk_lambda_or_letin_e(@engine.mk_evar((ev, ninst)), {
              decls,
            }),
            Some(ev),
          )
        }),
        t,
      )
    }
  })
}

///|
/// [intros] keeps introducing variables while the goal is a product or a
/// let-in.
pub fn intros() -> @engine.Tactic[Unit] {
  tac_intro_forthcoming_last_then_gen(
    @sorted_set.SortedSet::empty(),
    false,
    None,
    0,
    _ => tcl_idtac(),
  )
}

///|
/// [intro_forthcoming_then_gen avoid move_flag ~dep bound n tac]
fn tac_intro_forthcoming_then_gen(
  avoid : @sorted_set.SortedSet[String],
  move_flag : @proofs.MoveLocation[String],
  dep~ : Bool,
  bound : Int32?,
  n : Int32,
  tac : (@list.List[String]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  match move_flag {
    MoveLast =>
      // Fast path
      tac_intro_forthcoming_last_then_gen(avoid, dep, bound, n, tac)
    MoveFirst | MoveAfter(_) | MoveBefore(_) => {
      fn aux(
        n : Int32,
        ids : @list.List[String],
      ) -> @engine.Tactic[Unit] raise {
        // Note: we always use the bound when there is one for "*" and "**"
        if !tac_is_overbound(bound, n) {
          @engine.tcl_orelse(
            tac_intro_then_gen(
              NamingAvoid(avoid),
              move_flag,
              force=false,
              dep~,
              id => aux(n + 1, ids.prepend(id)),
            ),
            e => {
              match tac_strip_loc(e) {
                @proofs.RefinerError(_, _, IntroNeedsProduct) => tac(ids)
                _ => @engine.tcl_zero(e)
              }
            },
          )
        } else {
          tac(ids)
        }
      }

      aux(n, @list.List([]))
    }
  }
}

///|
/// [intro_replacing id] introduces a single variable named [id], replacing
/// the previous declaration of [id].
pub fn intro_replacing(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let hyps = gl.hyps()
    let next_hyp = tac_get_next_hyp_position(env, sigma, id, hyps)
    tcl_thenlist(
      @list.List([
        tac_clear_for_replacing(@list.List([id])),
        introduction(id),
        move_hyp(id, next_hyp),
      ]),
    )
  })
}

///|
/// We have e.g. [x, y, y', x', y'' |- forall y y' y'', G] and want to
/// reintroduce y, y,' y''. Note that we have to clear y, y' and y'' before
/// introducing y because y' or y'' can e.g. depend on old y.
///
/// This version assumes that replacement is actually possible (ids given in
/// the introduction order). We keep a sub-optimality in cleaing for
/// compatibility with the behavior of inversion.
pub fn intros_possibly_replacing(
  ids : @list.List[String],
) -> @engine.Tactic[Unit] {
  let suboptimal = true
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let hyps = gl.hyps()
    let posl = ids.map(id => {
      (id, tac_get_next_hyp_position(env, sigma, id, hyps))
    })
    tcl_then(
      tcl_map(
        id => tcl_try(tac_clear_for_replacing(@list.List([id]))),
        if suboptimal {
          ids
        } else {
          ids.rev()
        },
      ),
      tcl_map(
        (idpos : (String, @proofs.MoveLocation[String])) => {
          tcl_orelse(
            intro_move(Some(idpos.0), idpos.1),
            tac_intro_using(idpos.0),
          )
        },
        posl,
      ),
    )
  })
}

///|
/// This version assumes that replacement is actually possible.
pub fn intros_replacing(ids : @list.List[String]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = gl.hyps()
    let env = gl.env()
    let sigma = gl.sigma()
    let posl = ids.map(id => {
      (id, tac_get_next_hyp_position(env, sigma, id, hyps))
    })
    tcl_then(
      tac_clear_for_replacing(ids),
      tcl_map(
        (idpos : (String, @proofs.MoveLocation[String])) => {
          intro_move(Some(idpos.0), idpos.1)
        },
        posl,
      ),
    )
  })
}

///|
/// The standard for implementing Automatic Introduction.
pub fn auto_intros_tac(ids : @list.List[@kernel.Name]) -> @engine.Tactic[Unit] {
  let used = ids.fold(init=@sorted_set.SortedSet::empty(), (used, na) => {
    match na {
      Name(id) => used.insert(id)
      Anonymous => used
    }
  })
  let avoid = NamingAvoid(used)
  let naming = (na : @kernel.Name) => {
    match na {
      Name(id) => NamingMustBe(@lib.CAst::make(id))
      Anonymous => avoid
    }
  }
  tcl_map(
    name => tac_intro_gen(naming(name), MoveLast, force=true, dep=false),
    ids.rev(),
  )
}

// User-level introduction tactics ---------------------------------------------

///|
fn tac_lookup_hypothesis_as_renamed(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ccl : @kernel.Constr,
  h : @proofs.QuantifiedHypothesis,
) -> Int32? {
  match h {
    AnonHyp(n) => @pretyping.lookup_index_as_renamed(env, sigma, ccl, n)
    NamedHyp(id) => @pretyping.lookup_name_as_displayed(env, sigma, ccl, id.v)
  }
}

///|
fn tac_lookup_hypothesis_as_renamed_gen(
  red : Bool,
  h : @proofs.QuantifiedHypothesis,
  gl : @engine.Goal,
) -> Int32? raise {
  let env = gl.env()
  for ccl = gl.concl() {
    match tac_lookup_hypothesis_as_renamed(env, gl.sigma(), ccl, h) {
      None if red =>
        match @pretyping.red_product(env, gl.sigma(), ccl) {
          None => break None
          Some(c) => continue c
        }
      x => break x
    }
  }
}

///|
/// [is_quantified_hypothesis id gl]
pub fn is_quantified_hypothesis(id : String, gl : @engine.Goal) -> Bool {
  let r = tac_lookup_hypothesis_as_renamed_gen(
    false,
    NamedHyp(@lib.CAst::make(id)),
    gl,
  ) catch {
    // no reduction: nothing can raise
    e =>
      abort(
        "Tactics.is_quantified_hypothesis: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
  match r {
    Some(_) => true
    None => false
  }
}

///|
let tac_warn_deprecated_intros_until_0 : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="deprecated-intros-until-0",
  category=@lib.CoreCategories::tactics(),
  (_ : Unit) => {
    @lib.strbrk(
      "\"intros until 0\" is deprecated, use \"intros *\"; instead of \"induction 0\" and \"destruct 0\" use explicitly a name.",
    )
  },
)

///|
fn tac_depth_of_quantified_hypothesis(
  red : Bool,
  h : @proofs.QuantifiedHypothesis,
  gl : @engine.Goal,
) -> Int32 raise {
  if h is AnonHyp(0) {
    tac_warn_deprecated_intros_until_0.warn(())
  }
  match tac_lookup_hypothesis_as_renamed_gen(red, h, gl) {
    Some(depth) => depth
    None => no_quantified_hypothesis(h, red)
  }
}

///|
fn tac_intros_until_gen(
  red : Bool,
  h : @proofs.QuantifiedHypothesis,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let n = tac_depth_of_quantified_hypothesis(red, h, gl)
    tcl_do(n, if red { introf() } else { intro() })
  })
}

///|
fn tac_intros_until_id(id : String) -> @engine.Tactic[Unit] {
  tac_intros_until_gen(false, NamedHyp(@lib.CAst::make(id)))
}

///|
fn tac_intros_until_n_gen(red : Bool, n : Int32) -> @engine.Tactic[Unit] {
  tac_intros_until_gen(red, AnonHyp(n))
}

///|
/// [intros_until hyp] is a variant of [intros] which stops when hypothesis
/// [hyp] is introduced.
pub fn intros_until(h : @proofs.QuantifiedHypothesis) -> @engine.Tactic[Unit] {
  tac_intros_until_gen(true, h)
}

///|
/// [intros_until_n n]
fn tac_intros_until_n(n : Int32) -> @engine.Tactic[Unit] {
  tac_intros_until_n_gen(true, n)
}

///|
/// [tclCHECKVAR id]
fn tac_tcl_checkvar(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let _ = @proofs.pf_get_hyp(id, gl)
    @engine.tcl_unit(())
  })
}

///|
/// [try_intros_until_id_check id]
fn tac_try_intros_until_id_check(id : String) -> @engine.Tactic[Unit] {
  tcl_orelse(tac_intros_until_id(id), tac_tcl_checkvar(id))
}

///|
/// [try_intros_until tac arg] first assumes that [arg] denotes a quantified
/// hypothesis (by name or by index) and tries to introduce it in context
/// before applying [tac], otherwise assumes the hypothesis is already in
/// context and directly applies [tac].
pub fn try_intros_until(
  tac : (String) -> @engine.Tactic[Unit] raise,
  h : @proofs.QuantifiedHypothesis,
) -> @engine.Tactic[Unit] raise {
  match h {
    NamedHyp({ v: id, .. }) =>
      tcl_then(tac_try_intros_until_id_check(id), tac(id))
    AnonHyp(n) => tcl_then(tac_intros_until_n(n), on_last_hyp_id(tac))
  }
}

///|
/// Generalization of [intro_move] to a list of variables and locations
/// (processed from left to right).
pub fn intros_move(
  l : @list.List[(String, @proofs.MoveLocation[String])],
) -> @engine.Tactic[Unit] {
  match l {
    Empty => @engine.tcl_unit(())
    More((hyp, destopt), tail=rest) =>
      tcl_then(
        tac_intro_gen(
          NamingMustBe(@lib.CAst::make(hyp)),
          destopt,
          force=false,
          dep=false,
        ),
        intros_move(rest),
      )
  }
}

// Apply a tactic on a quantified hypothesis, an hypothesis in context or a
// term with bindings

///|
/// [tactic_infer_flags with_evar]
fn tac_tactic_infer_flags(with_evar : Bool) -> @pretyping.InferenceFlags {
  {
    use_coercions: true,
    use_typeclasses: UseTC,
    solve_unification_constraints: true,
    fail_evar: !with_evar,
    expand_evars: true,
    program_mode: false,
    poly: @engine.PolyFlags::default(),
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
}

///|
/// true = pose evars, false = fail on evars
pub type EvarsFlag = Bool

///|
/// true = recursive, false = not recursive
pub type RecFlag = Bool

///|
/// true = advanced, false = basic
pub type AdvancedFlag = Bool

///|
/// true = clear hyp, false = keep hyp, None = use default
pub type ClearFlag = Bool?

///|
/// [core_destruction_arg]
pub(all) enum CoreDestructionArg[A] {
  ElimOnConstr(A)
  ElimOnIdent(@lib.CAst[String])
  ElimOnAnonHyp(Int32)
}

///|
/// [equality_position_on_elim]
pub(all) enum EqualityPositionOnElim {
  UnknownPosition
  AtPosition(Int32)
}

///|
/// [destruction_arg]
pub type DestructionArg[A] = (Bool?, CoreDestructionArg[A])

///|
/// [onInductionArg tac arg]: apply a tactic on a quantified hypothesis, an
/// hypothesis in context or a term with bindings.
pub fn on_induction_arg(
  tac : (Bool?, @proofs.WithBindings[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
  arg : DestructionArg[@proofs.WithBindings[@kernel.Constr]],
) -> @engine.Tactic[Unit] raise {
  match arg {
    (clear_flag, ElimOnConstr(cbl)) => tac(clear_flag, cbl)
    (clear_flag, ElimOnAnonHyp(n)) =>
      tcl_then(
        tac_intros_until_n(n),
        on_last_hyp(c => tac(clear_flag, (c, NoBindings))),
      )
    (clear_flag, ElimOnIdent({ v: id, .. })) =>
      // A quantified hypothesis
      tcl_then(
        tac_try_intros_until_id_check(id),
        tac(clear_flag, (@engine.mk_var(id), NoBindings)),
      )
  }
}

///|
fn[A, B] tac_map_destruction_arg(
  f : (@engine.EvarMap, A) -> (@engine.EvarMap, B) raise,
  sigma : @engine.EvarMap,
  arg : DestructionArg[A],
) -> (@engine.EvarMap, DestructionArg[B]) raise {
  match arg {
    (clear_flag, ElimOnConstr(g)) => {
      let (sigma, x) = f(sigma, g)
      (sigma, (clear_flag, ElimOnConstr(x)))
    }
    (clear_flag, ElimOnAnonHyp(n)) => (sigma, (clear_flag, ElimOnAnonHyp(n)))
    (clear_flag, ElimOnIdent(id)) => (sigma, (clear_flag, ElimOnIdent(id)))
  }
}

///|
/// [finish_evar_resolution ?flags env sigma (pending, c)]
pub fn finish_evar_resolution(
  flags~ : @pretyping.InferenceFlags = @pretyping.all_and_fail_flags,
  env : @kernel.Env,
  current_sigma : @engine.EvarMap,
  pc : (@engine.EvarMap?, @kernel.Constr),
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (pending, c) = pc
  let sigma = @pretyping.solve_remaining_evars(
    flags,
    env,
    initial?=pending,
    current_sigma,
  )
  (sigma, @pretyping.nf_evar(sigma, c))
}

///|
fn tac_finish_delayed_evar_resolution(
  with_evars : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : @proofs.DelayedOpenConstrWithBindings,
) -> (@engine.EvarMap, @proofs.WithBindings[@kernel.Constr]) raise {
  let (sigma2, (c, lbind)) = f(env, sigma)
  let flags = tac_tactic_infer_flags(with_evars)
  let (sigma2, c) = finish_evar_resolution(
    flags~,
    env,
    sigma2,
    (Some(sigma), c),
  )
  (sigma2, (c, lbind))
}

///|
/// [force_destruction_arg with_evars env sigma c]
pub fn force_destruction_arg(
  with_evars : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : DestructionArg[@proofs.DelayedOpenConstrWithBindings],
) -> (@engine.EvarMap, DestructionArg[@proofs.WithBindings[@kernel.Constr]]) raise {
  tac_map_destruction_arg(
    (sigma, f) => tac_finish_delayed_evar_resolution(with_evars, env, sigma, f),
    sigma,
    c,
  )
}

// tactic "cut" (actually modus ponens) ----------------------------------------

///|
/// Implements the tactic [cut], actually a modus ponens rule.
pub fn cut(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    // Backward compat: ensure that [c] is well-typed. Plus we need to know
    // the relevance
    let res : Result[(@engine.EvarMap, @kernel.Sort), Error] = Ok(
      @pretyping.sort_of(env, sigma, c),
    ) catch {
      e => if @lib.CErrors::noncritical(e) { Err(e) } else { raise e }
    }
    match res {
      Err(e) =>
        tcl_zeromsg(
          loc?=tac_loc_of_error(e),
          @lib.str("Not a proposition or a type."),
        )
      Ok((sigma, s)) => {
        let r = @engine.ESorts::relevance_of_sort(s)
        let id = @engine.next_name_away_with_default(
          "H",
          Anonymous,
          @proofs.pf_ids_set_of_hyps(gl),
        )
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @proofs.refine_with_principal(typecheck=false, h => {
            let (h, f) = @engine.new_evar(env, h, @engine.mk_arrow(c, r, concl))
            let ev = @engine.dest_evar(h, f).0
            let (h, x) = @engine.new_evar(env, h, c)
            let f = @engine.mk_letin(
              { name: Name(id), relevance: r, },
              x,
              c,
              @kernel.mk_app(f, [@engine.mk_rel(1)]),
            )
            (h, f, Some(ev))
          }),
        )
      }
    }
  })
}

///|
/// [check_unresolved_evars_of_metas sigma clenv]
fn tac_check_unresolved_evars_of_metas(
  sigma : @engine.EvarMap,
  clenv : @proofs.Clausenv,
) -> Unit raise {
  // This checks that Metas turned into Evars by
  // Refiner.pose_all_metas_as_evars are resolved
  let metas = @proofs.clenv_meta_list(clenv)
  let iter = (mv : Int32, _u : Unit) => {
    match metas.meta_opt_fvalue(mv) {
      Some(c) =>
        match @engine.Unsafe::to_constr(c.rebus) {
          Evar(evk, _) if @proofs.clenv_evd(clenv).is_undefined(evk) &&
            !sigma.mem(evk) => {
            let na = metas.meta_name(mv)
            let id = match na {
              Name(id) => id
              _ => abort("Anomaly: unnamed dependent meta.")
            }
            cannot_find_instance(id)
          }
          _ => ()
        }
      None => ()
    }
  }
  metas.fold(iter, ())
}

///|
/// [do_replace id naming]
fn tac_do_replace(id : String?, naming : TacNameFlag) -> Bool {
  match naming {
    NamingMustBe({ v: id2, .. }) if id == Some(id2) => true
    _ => false
  }
}

///|
/// For a clenv expressing some lemma [C[?1:T1,...,?n:Tn] : P] and some goal
/// [G], [clenv_refine_in] returns [n+1] subgoals, the [n] last ones (resp
/// [n] first ones if [sidecond_first] is [true]) being the [Ti] and the
/// first one (resp last one) being [G] whose hypothesis [id] is replaced by
/// P using the proof given by [tac].
fn tac_clenv_refine_in(
  with_evars : Bool,
  targetid : String,
  replace : Bool,
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  clenv : @proofs.Clausenv,
) -> @engine.Tactic[Unit] raise {
  let clenv = @proofs.clenv_pose_dependent_evars(with_evars~, clenv)
  let evd = @pretyping.resolve_typeclasses(
    fail=!with_evars,
    env,
    @proofs.clenv_evd(clenv),
  )
  let clenv = @proofs.update_clenv_evd(
    clenv,
    evd,
    @proofs.clenv_meta_list(clenv),
  )
  let new_hyp_typ = @proofs.clenv_type(clenv)
  if !with_evars {
    tac_check_unresolved_evars_of_metas(sigma0, clenv)
  }
  let exact_tac = @proofs.ClenvInternal::refiner(clenv)
  let naming = NamingMustBe(@lib.CAst::make(targetid))
  @engine.tcl_then(
    @engine.PvUnsafe::tcl_evars(evd),
    @engine.Goal::enter(gl => {
      let id = tac_find_name(
        replace,
        LocalAssum({ name: Anonymous, relevance: Relevant, }, new_hyp_typ),
        naming,
        gl,
      )
      tcl_thenlast(
        @engine.tcl_then(
          tac_internal_cut(replace, id, new_hyp_typ),
          @engine.cycle(1),
        ),
        exact_tac,
      )
    }),
  )
}

// Elimination tactics ---------------------------------------------------------

///|
/// [nth_arg i c] ([None] for OCaml's [Failure]/[Invalid_argument])
fn tac_nth_arg(i : Int32?, c : @list.List[Int32]) -> Int32? {
  match i {
    None => c.last()
    Some(i) => if i < 0 { None } else { c.nth(i) }
  }
}

///|
/// [index_of_ind_arg sigma t]
fn tac_index_of_ind_arg(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Int32 raise {
  let i0 : Int32? = None
  for i = i0, j = 0, t = t {
    match @engine.kind(sigma, t) {
      LetIn(_, _, _, t) => continue i, j, t
      Prod(_, t, u) =>
        // heuristic
        if @engine.is_ind(sigma, @engine.decompose_app_e(sigma, t).0) {
          continue Some(j), j + 1, u
        } else {
          continue i, j + 1, u
        }
      _ =>
        match i {
          Some(i) => break i
          None => break cannot_find_inductive_argument()
        }
    }
  }
}

///|
/// Elimination tactic with bindings and using an arbitrary elimination
/// constant called elimc. This constant should end with a clause
/// (x:I)(P .. ), where P is a bound variable. The term c is of type t,
/// which is a product ending with a type matching I, lbindc are the
/// expected terms for c arguments ([eliminator]).
pub(all) enum TacEliminator {
  /// Constant generated by a scheme function
  ElimConstant(@kernel.Constr, EqualityPositionOnElim)
  /// Arbitrary expression provided by the user
  ElimClause(@proofs.WithBindings[@kernel.Constr])
}

///|
/// [general_elim_clause0 with_evars flags (submetas, c, ty) elim]
fn tac_general_elim_clause0(
  with_evars : Bool,
  flags : @pretyping.UnificationFlags,
  arg : ((@list.List[Int32], @pretyping.Meta), @kernel.Constr, @kernel.Constr),
  elim : TacEliminator,
) -> @engine.Tactic[Unit] {
  let (submetas, c, ty) = arg
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (clause, bindings, index) = match elim {
      ElimConstant(elimc, i) => {
        let elimt = @pretyping.get_type_of(env, sigma, elimc)
        let elimt = @pretyping.whd_all(env, sigma, elimt)
        let i = match i {
          AtPosition(i) => i
          UnknownPosition => tac_index_of_ind_arg(sigma, elimt)
        }
        ((elimc, elimt), @proofs.Bindings::NoBindings, Some(i))
      }
      ElimClause((elimc, lbindelimc)) => {
        let elimt = @pretyping.get_type_of(env, sigma, elimc)
        ((elimc, elimt), lbindelimc, None)
      }
    }
    let elimclause = @proofs.make_clenv_binding(env, sigma, clause, bindings)
    let indmv = match tac_nth_arg(index, @proofs.clenv_arguments(elimclause)) {
      Some(mv) => mv
      None => ill_formed_elimination_type()
    }
    let elimclause = @proofs.clenv_instantiate(
      flags~,
      submetas~,
      indmv,
      elimclause,
      (c, ty),
    )
    @proofs.res_pf(elimclause, with_evars~, with_classes=true, flags~)
  })
}

///|
/// [general_elim_clause_in0 with_evars flags id (submetas, c, ty) elimc
/// indarg]
fn tac_general_elim_clause_in0(
  with_evars : Bool,
  flags : @pretyping.UnificationFlags,
  id : String,
  arg : ((@list.List[Int32], @pretyping.Meta), @kernel.Constr, @kernel.Constr),
  elimc : @kernel.Constr,
  indarg : EqualityPositionOnElim,
) -> @engine.Tactic[Unit] {
  let (submetas, c, ty) = arg
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let elimt = @pretyping.get_type_of(env, sigma, elimc)
    let elimt = @pretyping.whd_all(env, sigma, elimt)
    let i = match indarg {
      AtPosition(i) => i
      UnknownPosition => tac_index_of_ind_arg(sigma, elimt)
    }
    let elimclause = @proofs.mk_clenv_from(env, sigma, (elimc, elimt))
    let indmv = match
      tac_nth_arg(Some(i), @proofs.clenv_arguments(elimclause)) {
      Some(mv) => mv
      None => ill_formed_elimination_type()
    }
    // Assumes that the metas of [c] are part of [sigma] already
    let hypmv = match
      @proofs.clenv_independent(elimclause).filter(m => m != indmv) {
      More(a, tail=Empty) => a
      _ => ill_formed_elimination_type()
    }
    let elimclause = @proofs.clenv_instantiate(
      flags~,
      submetas~,
      indmv,
      elimclause,
      (c, ty),
    )
    let hyp = @engine.mk_var(id)
    let hyp_typ = @pretyping.get_type_of(env, sigma, hyp)
    let elimclause = @proofs.clenv_instantiate(
      flags~,
      hypmv,
      elimclause,
      (hyp, hyp_typ),
    ) catch {
      e =>
        // Set the hypothesis name in the message
        match tac_strip_loc(e) {
          @pretyping.PretypeError(env, evd, NoOccurrenceFound(op, _)) => {
            let e2 : Error = @pretyping.PretypeError(
              env,
              evd,
              NoOccurrenceFound(op, Some(id)),
            )
            match tac_loc_of_error(e) {
              Some(loc) => raise @lib.LocatedError(loc, e2)
              None => raise e2
            }
          }
          _ => raise e
        }
    }
    let new_hyp_typ = @proofs.clenv_type(elimclause)
    if @engine.eq_constr_e(sigma, hyp_typ, new_hyp_typ) {
      nothing_to_rewrite(id)
    }
    tac_clenv_refine_in(with_evars, id, true, env, sigma, elimclause)
  })
}

///|
/// [general_elim with_evars clear_flag (c, lbindc) elim]
fn tac_general_elim(
  with_evars : Bool,
  clear_flag : Bool?,
  cx : @proofs.WithBindings[@kernel.Constr],
  elim : TacEliminator,
) -> @engine.Tactic[Unit] {
  let (c, lbindc) = cx
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let ct = @pretyping.get_type_of(env, sigma, c)
    let id = match @engine.kind(sigma, c) {
      Var(id) => Some(id)
      _ => None
    }
    let t = @pretyping.reduce_to_quantified_ind(env, sigma, ct).1 catch {
        e =>
          match tac_strip_loc(e) {
            @lib.UserError(_) => ct
            _ => raise e
          }
      }
    let indclause = @proofs.make_clenv_binding(env, sigma, (c, t), lbindc)
    let flags = @pretyping.elim_flags()
    let metas = @proofs.clenv_meta_list(indclause)
    let submetas = (@proofs.clenv_arguments(indclause), metas)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(@proofs.clenv_evd(indclause)),
      tcl_then(
        tac_general_elim_clause0(
          with_evars,
          flags,
          (submetas, c, @proofs.clenv_type(indclause)),
          elim,
        ),
        apply_clear_request(clear_flag, use_clear_hyp_by_default(), id),
      ),
    )
  })
}

///|
/// [general_elim_clause with_evars flags where arg elim indarg]
pub fn general_elim_clause(
  with_evars : Bool,
  flags : @pretyping.UnificationFlags,
  where_ : String?,
  arg : ((@list.List[Int32], @pretyping.Meta), @kernel.Constr, @kernel.Constr),
  elim : @kernel.Constr,
  indarg : EqualityPositionOnElim,
) -> @engine.Tactic[Unit] {
  match where_ {
    None =>
      tac_general_elim_clause0(
        with_evars,
        flags,
        arg,
        ElimConstant(elim, indarg),
      )
    Some(id) =>
      tac_general_elim_clause_in0(with_evars, flags, id, arg, elim, indarg)
  }
}

// Case analysis tactics -------------------------------------------------------

///|
fn tac_general_case_analysis_in_context(
  with_evars : Bool,
  clear_flag : Bool?,
  cx : @proofs.WithBindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let (c, lbindc) = cx
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    let state = gl.state()
    let ct = @pretyping.get_type_of(env, sigma, c)
    let ((mind, _), t) = @pretyping.reduce_to_quantified_ind(env, sigma, ct)
    let dep = if @engine.dependent(sigma, c, concl) {
      true
    } else {
      default_case_analysis_dependence(env, mind)
    }
    let id = match @engine.kind(sigma, c) {
      Var(id) => Some(id)
      _ => None
    }
    let indclause = @proofs.make_clenv_binding(env, sigma, (c, t), lbindc)
    let indclause = @proofs.clenv_pose_dependent_evars(
      with_evars=true,
      indclause,
    )
    let argtype = @proofs.clenv_type(indclause) // Guaranteed to be meta-free
    let tac = @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let sigma = sigma.push_future_goals()
      let (sigma, ev) = @engine.new_evar(env, sigma, argtype)
      let (_, sigma) = sigma.pop_future_goals()
      let (evk, _) = @engine.dest_evar(sigma, ev)
      let indclause = @proofs.update_clenv_evd(
        indclause,
        sigma,
        @proofs.clenv_meta_list(indclause),
      )
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_evars(sigma),
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_newgoals(
            before=true,
            @list.List([@engine.goal_with_state(evk, state)]),
          ),
          @engine.tcl_then(
            @engine.tcl_dispatch(
              @list.List([
                @proofs.res_pf(with_evars=true, indclause),
                tcl_idtac(),
              ]),
            ),
            @engine.tcl_extend(
              @list.List([]),
              tcl_idtac(),
              @list.List([@proofs.case_pf(with_evars~, dep~, (ev, argtype))]),
            ),
          ),
        ),
      )
    })
    let sigma = @proofs.clenv_evd(indclause)
    tcl_thenlist(
      @list.List([
        tcl_withholes(with_evars, tac, sigma),
        apply_clear_request(clear_flag, use_clear_hyp_by_default(), id),
      ]),
    )
  })
}

///|
/// [general_case_analysis with_evars clear (t, bindings)] performs case
/// analysis on [t].
pub fn general_case_analysis(
  with_evars : Bool,
  clear_flag : Bool?,
  cx : @proofs.WithBindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let (c, lbindc) = cx
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Var(id) if lbindc is NoBindings =>
        tcl_then(
          tac_try_intros_until_id_check(id),
          tac_general_case_analysis_in_context(with_evars, clear_flag, cx),
        )
      _ => tac_general_case_analysis_in_context(with_evars, clear_flag, cx)
    }
  })
}

///|
/// [simplest_case t] performs case analysis on [t].
pub fn simplest_case(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  general_case_analysis(false, None, (c, NoBindings))
}

///|
/// [simplest_ecase c]
fn tac_simplest_ecase(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  general_case_analysis(true, None, (c, NoBindings))
}

// Elimination tactic with bindings but using the default elimination
// constant associated with the type.

///|
/// [exception IsNonrec]
priv suberror TacIsNonrec

///|
fn tac_is_nonrec(env : @kernel.Env, mind : @kernel.Inductive) -> Bool {
  env.lookup_mind(mind.mind).mind_finite is BiFinite
}

///|
/// [find_ind_eliminator env sigma ind s]
fn tac_find_ind_eliminator(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  s : @engine.QualityOrSet,
) -> (@engine.EvarMap, (@kernel.Constant, @kernel.Instance)) raise {
  let c = lookup_eliminator(env, ind, s)
  let (sigma, c) = @engine.fresh_global_e(env, sigma, c)
  (sigma, @engine.dest_const(sigma, c))
}

///|
/// Variant of [elim] which uses the default eliminator.
pub fn default_elim(
  with_evars : Bool,
  clear_flag : Bool?,
  cx : @proofs.WithBindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let (c, _) = cx
  @engine.tcl_orelse(
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let concl = gl.concl()
      let (sigma, t) = @pretyping.type_of(env, sigma, c)
      let (ind, _u) = @pretyping.eval_to_quantified_ind(env, sigma, t)
      if tac_is_nonrec(env, ind) {
        raise TacIsNonrec
      }
      let (sigma, elim) = tac_find_ind_eliminator(
        env,
        sigma,
        ind,
        @pretyping.get_sort_quality_or_set_of(env, sigma, concl),
      )
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_evars(sigma),
        tac_general_elim(
          with_evars,
          clear_flag,
          cx,
          ElimConstant(@engine.mk_const_u(elim.0, elim.1), UnknownPosition),
        ),
      )
    }),
    e => {
      match e {
        TacIsNonrec =>
          // For records, induction principles aren't there by default
          // anymore. Instead, we do a case analysis.
          general_case_analysis(with_evars, clear_flag, cx)
        e => @engine.tcl_zero(e)
      }
    },
  )
}

///|
fn tac_elim_in_context(
  with_evars : Bool,
  clear_flag : Bool?,
  c : @proofs.WithBindings[@kernel.Constr],
  elim : @proofs.WithBindings[@kernel.Constr]?,
) -> @engine.Tactic[Unit] {
  match elim {
    Some(elim) => tac_general_elim(with_evars, clear_flag, c, ElimClause(elim))
    None => default_elim(with_evars, clear_flag, c)
  }
}

///|
/// [elim with_evars clear t eliminator] eliminates [t].
pub fn elim(
  with_evars : Bool,
  clear_flag : Bool?,
  cx : @proofs.WithBindings[@kernel.Constr],
  elim : @proofs.WithBindings[@kernel.Constr]?,
) -> @engine.Tactic[Unit] {
  let (c, lbindc) = cx
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    match @engine.kind(sigma, c) {
      Var(id) if lbindc is NoBindings =>
        tcl_then(
          tac_try_intros_until_id_check(id),
          tac_elim_in_context(with_evars, clear_flag, cx, elim),
        )
      _ => tac_elim_in_context(with_evars, clear_flag, cx, elim)
    }
  })
}

///|
/// The simplest elimination tactic, with no substitutions at all.
pub fn simplest_elim(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  default_elim(false, None, (c, NoBindings))
}

// Elimination in hypothesis
// Typically, elimclause := (eq_ind ?x ?P ?H ?y ?Heq : ?P ?y)
//            indclause : forall ..., hyps -> a=b    (to take place of ?Heq)
//            id : phi(a)                            (to take place of ?H)
//    and the result is to overwrite id with the proof of phi(b)
//
// but this generalizes to any elimination scheme with one constructor
// (e.g. it could replace id:A->B->C by id:C, knowing A/\B)

// Apply a tactic below the products of the conclusion of a lemma

///|
/// [conjunction_status]
priv enum TacConjunctionStatus {
  DefinedRecord(@list.List[@kernel.Constant?])
  NotADefinedRecordUseScheme
}

///|
/// [make_projection env sigma params cstr sign elim i n c (ind, u)]
fn tac_make_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  params : @list.List[@kernel.Constr],
  cstr : @pretyping.ConstructorSummary,
  sign : @kernel.RelContext,
  elim : TacConjunctionStatus,
  i : Int32,
  n : Int32,
  c : @kernel.Constr,
  indu : (@kernel.Inductive, @kernel.Instance),
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr)? raise {
  let (ind, u) = indu
  match elim {
    NotADefinedRecordUseScheme => {
      // bugs: goes from right to left when i increases!
      let cs_args = cstr.cs_args
      let decl = match cs_args.decls.nth(i) {
        Some(d) => d
        None => abort("Failure: List.nth")
      }
      let t = decl.get_type()
      let b = match decl {
        LocalAssum(_, _) => @engine.mk_rel(i + 1)
        LocalDef(_, b, _) => b
      }
      // excludes dependent projection types
      if @engine.Vars::noccur_between(sigma, 1, n - i - 1, t) &&
        // to avoid surprising unifications, excludes flexible projection
        // types or lambda which will be instantiated by Meta/Evar
        !@engine.is_evar(sigma, @pretyping.whd_betaiota_stack(env, sigma, t).0) &&
        !@engine.is_rel(sigma, t) {
        let specif = @kernel.lookup_mind_specif(env, ind)
        let (_, mip) = specif
        let t = @engine.Vars::lift(i + 1 - n, t)
        let ksort = @pretyping.get_sort_quality_or_set_of(
          @engine.push_rel_context(sign, env),
          sigma,
          t,
        )
        if @pretyping.elim_sort(specif).eliminates_to(ksort) {
          let arity = mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls)
          let mknas = (ctx : @kernel.RelContext) => {
            ctx.decls.rev().map(d => d.annot()).to_array()
          }
          let ci = @pretyping.make_case_info(env, ind, MatchStyle)
          let br : Array[@kernel.CaseBranch] = [
            { names: mknas(cs_args), body: b, },
          ]
          let args = sign.instance(0)
          let indr = @engine.ERelevance::make(
            @kernel.relevance_of_ind_body(mip, @engine.Unsafe::to_instance(u)),
          )
          let pnas = mknas(@engine.of_rel_context(arity))
          pnas.push({ name: Anonymous, relevance: indr, })
          let p_body = @engine.Vars::lift(pnas.length(), t)
          let c = @kernel.Constr::Case(
            ci,
            u,
            params.to_array(),
            { names: pnas, body: p_body, relevance: decl.relevance(), },
            NoInvert,
            @kernel.mk_app(c, args),
            br,
          )
          Some(
            (
              sigma,
              @engine.it_mk_lambda_or_letin_e(c, sign),
              @engine.it_mk_prod_or_letin_e(t, sign),
            ),
          )
        } else {
          None
        }
      } else {
        None
      }
    }
    DefinedRecord(l) =>
      // goes from left to right when i increases!
      match l.nth(i) {
        Some(Some(proj)) => {
          let args = sign.instance(0)
          let (sigma, proj) = match
            @pretyping.PrimitiveProjections::find_opt_with_relevance((proj, u)) {
            Some((proj, r)) =>
              (
                sigma,
                @engine.mk_proj(
                  { repr: proj, unfolded: false, },
                  r,
                  @kernel.mk_app(c, args),
                ),
              )
            None => {
              let env = @engine.push_rel_context(sign, env)
              let args = params.to_array()
              args.push(@kernel.mk_app(c, sign.instance(0)))
              @pretyping.checked_appvect(
                env,
                sigma,
                @engine.mk_const_u(proj, u),
                args,
              )
            }
          }
          let app = @engine.it_mk_lambda_or_letin_e(proj, sign)
          let t = @pretyping.get_type_of(env, sigma, app)
          Some((sigma, app, t))
        }
        Some(None) => None
        None => abort("Failure: List.nth")
      }
  }
}

///|
/// [descend_in_conjunctions avoid tac (err, info) c]
fn tac_descend_in_conjunctions(
  avoid : @sorted_set.SortedSet[String],
  tac : (Error, Bool, String) -> @engine.Tactic[Unit] raise,
  err : Error,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let body = () => {
      let t = @pretyping.get_type_of(env, sigma, c)
      let ((ind, u), t) = @pretyping.reduce_to_quantified_ind(env, sigma, t)
      let (sign, ccl) = @engine.decompose_prod_decls_e(sigma, t)
      match match_with_tuple(env, sigma, ccl) {
        Some((_, _, isrec)) => {
          // At this point, ind is known to be an index-free one-constructor
          // inductive type, potentially recursive.
          let n = @pretyping.constructors_nrealdecls(env, ind)[0]
          let indf = match @pretyping.find_rectype(env, sigma, ccl) {
            Some(IndType(indf, _)) => indf
            None => abort("Not_found: Inductiveops.find_rectype")
          }
          let ((_, _inst), params) = @pretyping.dest_ind_family(indf)
          let cstr = @pretyping.get_constructors(env, indf)[0]
          let elim : TacConjunctionStatus = match
            @pretyping.Structure::find_projections(env, ind) {
            Some(l) => DefinedRecord(l)
            None => NotADefinedRecordUseScheme
          }
          fn alt(i : Int32, err : Error) -> @engine.Tactic[Unit] {
            if i >= n {
              @engine.tcl_zero(err)
            } else {
              @engine.tcl_orelse(
                @engine.Goal::enter(gl => {
                  let env = gl.env()
                  let sigma = gl.sigma()
                  match
                    tac_make_projection(
                      env,
                      sigma,
                      params,
                      cstr,
                      sign,
                      elim,
                      i,
                      n,
                      c,
                      (ind, u),
                    ) {
                    None => @engine.tcl_zero(err)
                    Some((sigma, p, pt)) =>
                      @engine.tcl_then(
                        @engine.PvUnsafe::tcl_evars(sigma),
                        tcl_thens(
                          @engine.tcl_orelse(
                            tac_assert_before_gen(false, NamingAvoid(avoid), pt),
                            _ => @engine.tcl_zero(err),
                          ),
                          @list.List([
                            @engine.tcl_orelse(
                              @proofs.refine(typecheck=false, h => (h, p)),
                              _ => @engine.tcl_zero(err),
                            ),
                            // Might be ill-typed due to forbidden elimination.
                            on_last_hyp_id(id => tac(err, !isrec, id)),
                          ]),
                        ),
                      )
                  }
                }),
                e => alt(i + 1, e),
              )
            }
          }

          alt(0, err)
        }
        None => @engine.tcl_zero(err)
      }
    }
    body() catch {
      e =>
        match tac_strip_loc(e) {
          @proofs.RefinerError(_) | @lib.UserError(_) => @engine.tcl_zero(err)
          _ => raise e
        }
    }
  })
}
