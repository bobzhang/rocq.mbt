// Port of proofs/refine.ml: the primitive refine tactic used to fill the
// holes in partial proofs, and [solve_constraints].
//
// Deviations:
// - [solve_constraints] (an OCaml value of type [unit tactic]) is a
//   function of no argument, like the other tactic values of the port.
// - [Exninfo] information is dropped ([tcl_zero] takes the error only).
// - The physical equality [d1 == d2] of [extract_prefix] is
//   [physical_equal].

///|
fn extract_prefix(env : @kernel.Env, info : @engine.EvarInfo) -> Int32 {
  let ctx1 = @engine.named_context(env).rev()
  let ctx2 = @engine.evar_context(info).rev()
  fn share(
    l1 : @list.List[@kernel.NamedDecl],
    l2 : @list.List[@kernel.NamedDecl],
  ) -> Int32 {
    match (l1, l2) {
      (More(d1, tail=l1), More(d2, tail=l2)) =>
        if physical_equal(d1, d2) {
          share(l1, l2)
        } else {
          1 + l2.length()
        }
      _ => l2.length()
    }
  }

  share(ctx1, ctx2)
}

///|
fn recheck_hyps(
  n : Int32,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @kernel.NamedContextVal,
) -> @engine.EvarMap raise {
  if n == 0 {
    sigma
  } else {
    match @engine.match_named_context_val(sign) {
      None => abort("Refine.recheck_hyps: context too short")
      Some((_, decl, sign2)) => {
        let sigma = recheck_hyps(n - 1, env, sigma, sign2)
        let env = env.reset_with_named_context(sign2)
        let t = decl.get_type()
        let (sigma, _) = @pretyping.sort_of(env, sigma, t)
        match decl {
          NLocalAssum(_) => sigma
          NLocalDef(_, _, body, _) => @pretyping.check(env, sigma, body, t)
        }
      }
    }
  }
}

///|
fn typecheck_evar(
  ev : Int32,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @engine.EvarMap raise {
  let info = sigma.find_undefined(ev)
  // optim: avoid checking unchanged hyps
  let changed = extract_prefix(env, info)
  // Typecheck the hypotheses.
  let sign = @engine.evar_hyps(info)
  let sigma = recheck_hyps(changed, env, sigma, sign)
  // Typecheck the conclusion
  let env = env.reset_with_named_context(sign)
  let (sigma, _) = @pretyping.sort_of(env, sigma, @engine.evar_concl(info))
  sigma
}

///|
/// Refine.generic_refine: the general version of refine.
pub fn[A] generic_refine(
  typecheck~ : Bool,
  f : @engine.Tactic[(A, @kernel.Constr, Int32?)],
  gl : @engine.Goal,
) -> @engine.Tactic[A] {
  let sigma = @engine.Goal::sigma(gl)
  let env = @engine.Goal::env(gl)
  let concl = @engine.Goal::concl(gl)
  let state = @engine.Goal::state(gl)
  // Save the [future_goals] state to restore them after the refinement.
  let sigma = sigma.push_future_goals()
  // Create the refinement term
  @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
    @engine.tcl_bind(f, vcp => {
      let (v, c, principal) = vcp
      @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
        @engine.wrap_exceptions(() => {
          // Check that the introduced evars are well-typed
          let sigma = if typecheck {
            sigma.fold_future_goals((accu, ev) => typecheck_evar(ev, env, accu))
          } else {
            sigma
          }
          // Check that the refined term is typesafe
          let sigma = if typecheck {
            @pretyping.check(env, sigma, c, concl)
          } else {
            sigma
          }
          // Check that the goal itself does not appear in the refined term
          let self_ = @engine.Goal::goal(gl)
          if @engine.occur_evar_upto(sigma, self_, c) {
            @pretyping.error_occur_check(env, sigma, self_, c)
          }
          // Restore the [future goals] state.
          let (future_goals, sigma) = sigma.pop_future_goals()
          // Select the goals
          let future_goals = future_goals.map_filter(ev => {
            @engine.PvUnsafe::advance(sigma, ev)
          })
          let future_goals = future_goals.filter(ev => !sigma.mem_shelf(ev))
          // Proceed to the refinement
          let sigma = match @engine.PvUnsafe::advance(sigma, self_) {
            // Nothing to do, the goal has been solved by side-effect
            None => sigma
            Some(self_) => {
              let sigma = match principal {
                None => sigma
                Some(evk) => sigma.transfer_name(self_, evk)
              }
              sigma.define_(self_, c)
            }
          }
          // Mark goals
          let fg = future_goals.comb()
          let sigma = @engine.PvUnsafe::mark_as_goals(sigma, @list.List(fg))
          let comb = @list.List(fg).rev_map(x => {
            @engine.goal_with_state(x, state)
          })
          let trace = () => {
            @lib.hov(
              2,
              @lib.str("simple refine") +
              @lib.spc() +
              @engine.Internal::print_constr_env(env, sigma, c),
            )
          }
          @engine.tcl_bind(
            @engine.PvTrace::name_tactic(trace, @engine.tcl_unit(v)),
            v => {
              @engine.tcl_then(
                @engine.PvUnsafe::tcl_evars(sigma),
                @engine.tcl_then(
                  @engine.PvUnsafe::tcl_setgoals(comb),
                  @engine.tcl_unit(v),
                ),
              )
            },
          )
        })
      })
    })
  })
}

///|
fn[A] refine_lift(
  c : (@engine.EvarMap) -> (@engine.EvarMap, A) raise,
) -> @engine.Tactic[A] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    @engine.wrap_exceptions(() => {
      let (sigma, c) = c(sigma)
      @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
        @engine.tcl_unit(c)
      })
    })
  })
}

///|
fn[A] make_refine_enter(
  typecheck~ : Bool,
  f : (@engine.EvarMap) -> (@engine.EvarMap, (A, @kernel.Constr, Int32?)) raise,
  gl : @engine.Goal,
) -> @engine.Tactic[A] {
  generic_refine(typecheck~, refine_lift(f), gl)
}

///|
/// Refine.refine: [refine ~typecheck t] uses the term with holes [t] as a
/// partial solution for the current goal; the new holes created by [t]
/// become the new subgoals. Errors raised during the interpretation of [t]
/// result in tactic failures. If [typecheck] is [true] [t] is type-checked
/// beforehand.
pub fn refine(
  typecheck~ : Bool,
  f : (@engine.EvarMap) -> (@engine.EvarMap, @kernel.Constr) raise,
) -> @engine.Tactic[Unit] {
  let f = (evd : @engine.EvarMap) => {
    let (evd, c) = f(evd)
    (evd, ((), c, None))
  }
  @engine.Goal::enter(gl => make_refine_enter(typecheck~, f, gl))
}

///|
/// Refine.refine_with_principal: like [refine], but if the [Evar.t option]
/// is [Some ev] then [ev] inherits properties (the name) of the goal.
pub fn refine_with_principal(
  typecheck~ : Bool,
  f : (@engine.EvarMap) -> (@engine.EvarMap, @kernel.Constr, Int32?) raise,
) -> @engine.Tactic[Unit] {
  let f = (evd : @engine.EvarMap) => {
    let (evd, c, principal) = f(evd)
    (evd, ((), c, principal))
  }
  @engine.Goal::enter(gl => make_refine_enter(typecheck~, f, gl))
}

///|
/// Refine.solve_constraints: ensure no remaining unification problems are
/// left (applying heuristics). Run at every "." by default.
pub fn solve_constraints() -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), env => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let sigma = @pretyping.solve_unif_constraints_with_heuristics(env, sigma) catch {
        e =>
          if @lib.CErrors::noncritical(e) {
            return @engine.tcl_zero(e)
          } else {
            raise e
          }
      }
      @engine.PvUnsafe::tcl_evarsadvance(sigma)
    })
  })
}
