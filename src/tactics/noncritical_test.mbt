// Noncritical OCaml exceptions ([Not_found], [Failure], [Invalid_argument],
// [DestKO]) raised by tactics code are catchable errors (PORTING.md, Whole
// port, Errors): a sample of converted sites, called directly and through
// the tactic monad ([Goal.enter] turns them into tactic failures, caught by
// [tclTRY] / [tclORELSE]).

///|
/// A generic tactic tag with nothing registered for it.
let nc_unregistered_tag : @tactics.GentacticTag[Unit, Int32] = @tactics.Gentactic::make(
  "noncritical_test:unregistered",
)

///|
fn nc_describe(e : Error) -> String {
  match @lib.Loc::strip(e) {
    @clib.NotFound => "Not_found"
    Failure(s) => "Failure(\{s})"
    @clib.InvalidArgument(s) => "Invalid_argument(\{s})"
    @kernel.DestKO => "DestKO"
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
/// Runs [tac] on the goal [True]: "success", or the error it fails with.
fn nc_run(tac : @engine.Tactic[Unit]) -> String raise {
  ignore(tt_setup())
  let pr = tt_start(tt_c("True"))
  try {
    ignore(tt_run(pr, tac))
    "success"
  } catch {
    @engine.TacticFailure(e) => "fails: " + nc_describe(e)
    e => raise e
  }
}

///|
test "noncritical: Gentactic registries raise Not_found for a missing entry" {
  let env = @kernel.env_of_safe_env(@kernel.empty_environment())
  let sigma = @engine.EvarMap::from_env(env)
  let glb = @tactics.Gentactic::glb(nc_unregistered_tag, 3)
  let raw = @tactics.Gentactic::of_raw(nc_unregistered_tag, ())
  let r = try @tactics.Gentactic::interp(glb) catch {
    e => nc_describe(e)
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Not_found")
  let r = try @tactics.Gentactic::subst(@kernel.empty_subst, glb) catch {
    e => nc_describe(e)
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Not_found")
  let r = try @tactics.Gentactic::print_raw(env, sigma, raw) catch {
    e => nc_describe(e)
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Not_found")
}

///|
test "noncritical: Gentactic Not_found is a tactic failure caught by tclTRY/tclORELSE" {
  let glb = @tactics.Gentactic::glb(nc_unregistered_tag, 3)
  let tac = @engine.Goal::enter(_ => @tactics.Gentactic::interp(glb))
  inspect(nc_run(tac), content="fails: Not_found")
  inspect(nc_run(@tactics.tcl_try(tac)), content="success")
  let seen : Ref[String] = Ref("")
  let handled = @engine.tcl_orelse(tac, e => {
    seen.val = nc_describe(e)
    @engine.tcl_unit(())
  })
  inspect(nc_run(handled), content="success")
  inspect(seen.val, content="Not_found")
  inspect(
    nc_run(@tactics.tcl_orelse(tac, @engine.tcl_unit(()))),
    content="success",
  )
}

///|
test "noncritical: cbn on an unbound Rel / unknown Var raises Not_found" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let r = try
    @tactics.whd_cbn(@kernel.red_all, env, sigma, @engine.mk_rel(5))
  catch {
    e => nc_describe(e)
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Not_found")
  let r = try
    @tactics.norm_cbn(@kernel.red_all, env, sigma, @engine.mk_var("nc_unknown"))
  catch {
    e => nc_describe(e)
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Not_found")
  // inside a tactic: a failure of the enclosing [Goal.enter]
  let tac = @engine.Goal::enter(gl => {
    ignore(
      @tactics.whd_cbn(@kernel.red_all, gl.env(), gl.sigma(), @engine.mk_rel(5)),
    )
    @engine.tcl_unit(())
  })
  inspect(nc_run(tac), content="fails: Not_found")
  inspect(nc_run(@tactics.tcl_try(tac)), content="success")
}

///|
test "noncritical: match_with_nodep_ind on a partially applied inductive" {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  // [@eq nat]: [eq] has 2 parameters, 1 index and a non-dependent constructor
  let r = try
    @tactics.match_with_nodep_ind(env, sigma, tt_app(tt_c("eq"), [tt_nat()]))
  catch {
    e => nc_describe(e)
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Failure(List.chop)")
  // fully applied: matches
  let r = @tactics.match_with_nodep_ind(
    env,
    sigma,
    tt_eq_nat(tt_num(0), tt_num(1)),
  )
  guard r is Some((_, _, nrealargs)) else { fail("no match") }
  inspect(nrealargs, content="1")
}

///|
test "noncritical: pr_with_occurrences on NoOccurrences raises Failure" {
  let pr : (Int32) -> @lib.Pp raise = n => @lib.int(n)
  let r = try
    @tactics.pr_with_occurrences(pr, pr, s => @lib.str(s), (NoOccurrences, 1))
  catch {
    e => nc_describe(e)
  } noraise {
    _ => "no error"
  }
  inspect(r, content="Failure(pr_with_occurrences: no occurrences)")
  let ok = @tactics.pr_with_occurrences(
    pr,
    pr,
    s => @lib.str(s),
    (OnlyOccurrences(@list.List([2])), 1),
  )
  inspect(@lib.string_of_ppcmds(ok), content="1 at 2")
}

///|
test "noncritical: an AbstractPattern test that raises is a non-match" {
  // [make_pattern_test] turns a noncritical error of the test into a
  // non-match ([e when noncritical e -> Error ()]), as for the test of
  // [Induction.check_enough_applied]
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let ccl = tt_eq_nat(tt_num(0), tt_num(0))
  let occs : @pretyping.Clause = {
    onhyps: Some(@list.List([])),
    concl_occs: AllOccurrences,
  }
  let abstract_with = (check : (@kernel.Constr) -> Bool raise) => {
    let abs = @pretyping.AbstractionRequest::AbstractPattern(
      false,
      check,
      Name("x"),
      (None, tt_num(0)),
      occs,
    )
    let (_, _, _, _, _, res) = @pretyping.make_abstraction(env, sigma, ccl, abs)
    res is Some(_)
  }
  inspect(abstract_with(_ => true), content="true")
  inspect(abstract_with(_ => raise Failure("check")), content="false")
  inspect(abstract_with(_ => raise @clib.NotFound), content="false")
}
