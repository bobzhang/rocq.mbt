// Port of tactics/evar_tactics.ml: instantiation of existential variables
// ([instantiate]) and [evar] (let_evar).
//
// Deviations:
// * [define_and_solve_constraints], [w_refine], [instantiate_evar] and
//   [evar_list] carry the prefix [evtac_].
// * [Evd.find_undefined] / [Evd.evar_key] raising [Not_found] are the
//   [Option]-returning [find_undefined_opt] / [evar_key].
// * [Environ.lookup_named id env] raising an uncaught [Not_found] (which,
//   inside [Proofview.Goal.enter], becomes a tactic failure) raises
//   [@library.NotFound].
// * [List.nth] on a too short list cannot happen (the length is checked
//   just before); it aborts.

///|
fn evtac_define_and_solve_constraints(
  evk : Int32,
  c : @kernel.Constr,
  env : @kernel.Env,
  evd : @engine.EvarMap,
) -> @engine.EvarMap raise {
  if @engine.occur_evar(evd, evk, c) {
    @pretyping.error_occur_check(env, evd, evk, c)
  }
  let evd = evd.define_(evk, c)
  let (evd, pbs) = evd.extract_changed_conv_pbs_from(
    Some(@sorted_set.SortedSet::singleton(evk)),
  )
  let res = pbs.fold(init=@pretyping.UnificationResult::Success(evd), (p, pb) => {
    let (pbty, env, t1, t2) = pb
    match p {
      Success(evd) =>
        @pretyping.evar_conv_x(
          @pretyping.default_flags_of(@kernel.transparent_state_full),
          env,
          evd,
          pbty,
          t1,
          t2,
        )
      UnifFailure(_) as x => x
    }
  })
  match res {
    Success(evd) => evd
    UnifFailure(_) =>
      @lib.CErrors::user_err(
        @lib.str("Instance does not satisfy the constraints."),
      )
  }
}

///|
fn evtac_w_refine(
  evk : Int32,
  rawc : @pretyping.ClosedGlobConstr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @engine.EvarMap raise {
  let evi = match sigma.find_undefined_opt(evk) {
    Some(evi) => evi
    None => {
      guard sigma.mem(evk) else { abort("Assert_failure: evar_tactics.ml") }
      @lib.CErrors::user_err(
        @lib.str("Instantiate called on already-defined evar"),
      )
    }
  }
  let env = @engine.evar_filtered_env(env, evi)
  let (sigma2, typed_c) = {
    let flags : @pretyping.InferenceFlags = {
      use_coercions: true,
      use_typeclasses: UseTC,
      solve_unification_constraints: true,
      fail_evar: false,
      expand_evars: true,
      program_mode: false,
      poly: @engine.PolyFlags::default(),
      undeclared_evars_rr: false,
      unconstrained_sorts: false,
    }
    let expected_type = @pretyping.TypingConstraint::OfType(
      @engine.evar_concl(evi),
    )
    @pretyping.understand_uconstr(flags~, expected_type~, env, sigma, rawc) catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          let loc = @pretyping.loc_of_glob_constr(rawc.term)
          @lib.CErrors::user_err(
            loc?,
            @lib.str("Instance is not well-typed in the environment of ") +
            @engine.pr_existential_key(env, sigma, evk) +
            @lib.str("."),
          )
        } else {
          raise e
        }
    }
  }
  evtac_define_and_solve_constraints(evk, typed_c, env, sigma2)
}

// The instantiate tactic

///|
fn evtac_instantiate_evar(
  evk : Int32,
  rawc : @pretyping.ClosedGlobConstr,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), env => {
    @engine.Goal::enter(gl => {
      let sigma = gl.sigma()
      let sigma2 = evtac_w_refine(evk, rawc, env, sigma)
      @engine.PvUnsafe::tcl_evars(sigma2)
    })
  })
}

///|
fn evtac_evar_list(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @list.List[(Int32, @clib.SList[@kernel.Constr])] {
  fn evrec(
    acc : @list.List[(Int32, @clib.SList[@kernel.Constr])],
    c : @kernel.Constr,
  ) -> @list.List[(Int32, @clib.SList[@kernel.Constr])] {
    match @engine.kind(sigma, c) {
      Evar(evk, args) => acc.prepend((evk, args))
      _ => @engine.fold_e(sigma, evrec, acc, c)
    }
  }

  evrec(@list.List([]), c)
}

///|
/// [instantiate_tac n c ido]: instantiates the [n]-th existential variable
/// (counted from the right) of the conclusion, or of the hypothesis [ido],
/// with [c].
pub fn instantiate_tac(
  n : Int32,
  c : @pretyping.ClosedGlobConstr,
  ido : (String, @pretyping.HypLocationFlag)?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    let evl = match ido {
      None => evtac_evar_list(sigma, concl)
      Some((id, hloc)) => {
        let decl = match @engine.lookup_named(id, env) {
          Some(d) => d
          None => raise @library.NotFound
        }
        match hloc {
          InHyp =>
            match decl {
              NLocalAssum(_, _, typ) => evtac_evar_list(sigma, typ)
              _ =>
                @lib.CErrors::user_err(
                  @lib.str("Please be more specific: in type or value?"),
                )
            }
          InHypTypeOnly => evtac_evar_list(sigma, decl.get_type())
          InHypValueOnly =>
            match decl {
              NLocalDef(_, _, body, _) => evtac_evar_list(sigma, body)
              _ => @lib.CErrors::user_err(@lib.str("Not a defined hypothesis."))
            }
        }
      }
    }
    if evl.length() < n {
      @lib.CErrors::user_err(
        @lib.str("Not enough uninstantiated existential variables."),
      )
    }
    if n <= 0 {
      @lib.CErrors::user_err(@lib.str("Incorrect existential variable index."))
    }
    let (evk, _) = match evl.nth(n - 1) {
      Some(x) => x
      None => abort("Failure: List.nth")
    }
    evtac_instantiate_evar(evk, c)
  })
}

///|
/// [instantiate_tac_by_name id c]: instantiates the existential variable
/// named [id] with [c].
pub fn instantiate_tac_by_name(
  id : String,
  c : @pretyping.ClosedGlobConstr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let id = @library.make_qualid(@kernel.DirPath::empty(), id)
    let evk = match sigma.evar_key(id) {
      Some(evk) => evk
      None => @lib.CErrors::user_err(@lib.str("Unknown existential variable."))
    }
    evtac_instantiate_evar(evk, c)
  })
}

///|
/// [let_evar name typ]: introduces a local definition [name := ?e : typ]
/// for a fresh goal-evar [?e].
pub fn let_evar(
  name : @kernel.Name,
  typ : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  let src : (@lib.Loc?, @engine.EvarKind) = (None, GoalEvar)
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let (sigma, _) = @pretyping.sort_of(env, sigma, typ)
    let id = match name {
      Anonymous => {
        let id = @engine.id_of_name_using_hdchar(env, sigma, typ, name)
        @engine.next_ident_away_in_goal(env, id, @engine.vars_of_env(env))
      }
      Name(id) => id
    }
    let typeclass_candidate = @pretyping.is_maybe_class_type(env, sigma, typ)
    let (sigma, evar) = @engine.new_evar(
      typeclass_candidate~,
      env,
      sigma,
      src~,
      naming=IntroFresh(id),
      typ,
    )
    tcl_then(@engine.PvUnsafe::tcl_evars(sigma), pose_tac(Name(id), evar))
  })
}
