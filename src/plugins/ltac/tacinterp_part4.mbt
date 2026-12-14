// Port of plugins/ltac/tacinterp.ml (fourth part): entry points, the [Value]
// FFI, globalization + interpretation, [hide_interp] and the registrations
// of the standard arguments, of [wit_ltac], [wit_ltac_in_term] and of the
// options.
//
// Deviations: see tacinterp.mbt. Besides:
// * The [let () = ...] registration blocks are the [fn init] block of this
//   file; [ComTactic.register_tactic_interpreter "ltac1"] is run when the
//   top-level [tinterp_ltac1_interpreter] is initialised (a second
//   registration of the name is an anomaly, as upstream).
// * The [assert (Id.Set.subset used_ntnvars (Id.Map.domain lfun))] of the
//   interpretation of [wit_ltac_in_term] is an abort.

///|
/// [default_ist ()]: initial call for interpretation.
pub fn default_ist() -> InterpSign {
  let extra = TacStore::empty().set(f_debug, get_debug())
  {
    lfun: @sorted_map.SortedMap::empty(),
    poly: @engine.poly_flags_default,
    extra,
  }
}

///|
/// [eval_tactic t]
pub fn eval_tactic(t : GlobTacticExpr) -> @engine.Tactic[Unit] raise {
  if get_debug() != DebugOff {
    // delay for [default_ist]
    @engine.tcl_bind(@engine.tcl_unit(()), _ => {
      // the operands of [<*>] are evaluated right to left: the tactic is
      // interpreted before [db_initialize true] runs
      let tac = tinterp_eval_tactic_ist(default_ist(), t)
      @engine.tcl_then(@engine.tcl_lift(db_initialize(true)), tac)
    })
  } else {
    // delay for [default_ist]
    @engine.tcl_bind(@engine.tcl_unit(()), _ => {
      tinterp_eval_tactic_ist(default_ist(), t)
    })
  }
}

///|
/// [eval_tactic_ist ist t]
pub fn eval_tactic_ist(
  ist : InterpSign,
  t : GlobTacticExpr,
) -> @engine.Tactic[Unit] raise {
  let tac = tinterp_eval_tactic_ist(ist, t)
  @engine.tcl_then(@engine.tcl_lift(db_initialize(false)), tac)
}

///|
/// [val_interp ist tac k]: interprets any expression.
pub fn val_interp(
  ist : InterpSign,
  tac : GlobTacticExpr,
  k : (@pretyping.Val) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  ftactic_run(tinterp_val_interp(ist, tac), k)
}

///|
/// [interp_ltac_constr ist c k]: interprets an expression that evaluates to
/// a constr.
pub fn interp_ltac_constr(
  ist : InterpSign,
  c : GlobTacticExpr,
  k : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  ftactic_run(tinterp_interp_ltac_constr(ist, c), k)
}

///|
/// [interp_strategy ist env sigma s]
pub fn interp_strategy(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : GlobStrategy,
) -> @tactics.Strategy raise {
  let interp_redexpr = fn(
    r : @tactics.GlobRedExpr,
  ) -> @proofs.DelayedOpen[@tactics.RedExpr] raise {
    let f : @proofs.DelayedOpen[@tactics.RedExpr] = (env, sigma) => {
      interp_red_expr(ist, env, sigma, r)
    }
    f
  }
  let interp_constr = fn(
    c : @interp.GlobConstrAndExpr,
  ) -> (@pretyping.GlobConstr, @proofs.DelayedOpenConstr) raise {
    let f : @proofs.DelayedOpenConstr = (env, sigma) => {
      interp_open_constr(ist, env, sigma, c)
    }
    (c.0, f)
  }
  let interp_pattern = (p : @interp.GlobConstrPatternAndExpr) => {
    let (_, _, up) = p
    @pretyping.interp_pattern(env, sigma, @pretyping.empty_lvar, up)
  }
  let s = map_strategy(
    interp_constr,
    interp_pattern,
    interp_redexpr,
    fn(x : String) -> String raise { x },
    fn(t : GlobTacticExpr) -> @engine.Tactic[Unit] raise {
      tinterp_interp_tactic(ist, t)
    },
    s,
  )
  strategy_of_ast(s)
}

// FFI ---------------------------------------------------------------------------

///|
/// [Value.closure ist tac]
pub fn Value::closure(ist : InterpSign, tac : GlobTacticExpr) -> TacValue {
  tinterp_of_tacvalue_v(
    VFun(
      UnnamedAppl,
      tinterp_extract_trace(ist),
      None,
      ist.lfun,
      @list.List([]),
      tac,
    ),
  )
}

///|
/// [Value.of_closure ist tac]
pub fn Value::of_closure(
  ist : InterpSign,
  tac : GlobTacticExpr,
) -> @pretyping.Val {
  let closure = Value::closure(ist, tac)
  Value::of_tacvalue(closure)
}

///|
/// [Value.apply_expr f args]
fn tinterp_apply_expr(
  f : TacValue,
  args : @list.List[@pretyping.Val],
) -> (InterpSign, GlobTacticExpr) {
  // [List.fold_right fold args (0, [], Id.Map.empty)]
  let mut i = 0
  let mut vars : @list.List[GlobTacticArg] = @list.List([])
  let mut lfun : @sorted_map.SortedMap[String, @pretyping.Val] = @sorted_map.SortedMap::empty()
  for arg in args.rev() {
    let id = "x" + i.to_string()
    let x : GlobTacticArg = Reference(ArgVar(@lib.CAst::make(id)))
    i = i + 1
    vars = vars.prepend(x)
    lfun = lfun.insert(id, arg)
  }
  let lfun = lfun.insert("F", Value::of_tacvalue(f))
  let ist = { ..default_ist(), lfun, }
  (
    ist,
    @lib.CAst::make(
      TacArg(TacCall(@lib.CAst::make((ArgVar(@lib.CAst::make("F")), vars)))),
    ),
  )
}

///|
/// [Value.apply f args]: apply toplevel tactic values.
pub fn Value::apply(
  f : TacValue,
  args : @list.List[@pretyping.Val],
) -> @engine.Tactic[Unit] raise {
  let (ist, tac) = tinterp_apply_expr(f, args)
  eval_tactic_ist(ist, tac)
}

///|
/// [Value.apply_val f args]
pub fn Value::apply_val(
  f : TacValue,
  args : @list.List[@pretyping.Val],
) -> Ftactic[@pretyping.Val] raise {
  let (ist, tac) = tinterp_apply_expr(f, args)
  tinterp_val_interp(ist, tac)
}

// Globalization + interpretation --------------------------------------------------

///|
/// [interp_tac_gen lfun avoid_ids debug t]
pub fn interp_tac_gen(
  lfun : @sorted_map.SortedMap[String, @pretyping.Val],
  avoid_ids : @sorted_set.SortedSet[String],
  debug : DebugInfo,
  t : RawTacticExpr,
) -> @engine.Tactic[Unit] raise {
  @engine.tcl_bind(@engine.tcl_proof_info(), info => {
    let (_name, poly) = info
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let extra = TacStore::empty().set(f_debug, debug)
      let extra = extra.set(f_avoid_ids, avoid_ids)
      let ist : InterpSign = { lfun, poly, extra, }
      let ltacvars = tinterp_domain(lfun)
      let univs = sigma.universe_binders()
      let te = intern_pure_tactic(
        { ..@interp.empty_glob_sign(strict=false, env, univs), ltacvars, },
        t,
      )
      eval_tactic_ist(ist, te)
    })
  })
}

///|
/// [interp t]
pub fn interp(t : RawTacticExpr) -> @engine.Tactic[Unit] raise {
  interp_tac_gen(
    @sorted_map.SortedMap::empty(),
    @sorted_set.SortedSet::empty(),
    get_debug(),
    t,
  )
}

///|
/// [ltac_expr] (MUST be marshallable!)
pub(all) struct LtacExpr {
  global : Bool
  ast : RawTacticExpr
}

///|
/// [hide_interp {global; ast}]: used to hide interpretation for
/// pretty-print, now just launch tactics. [global] means that [t] should be
/// internalized outside of goals.
fn tinterp_hide_interp(e : LtacExpr) -> @engine.Tactic[Unit] raise {
  let { global, ast, } = e
  let hide_interp = (env : @kernel.Env, sigma : @engine.EvarMap) => {
    let ist = @interp.empty_glob_sign(
      strict=false,
      env,
      sigma.universe_binders(),
    )
    let te = intern_pure_tactic(ist, ast)
    let t = eval_tactic(te)
    t
  }
  if global {
    @engine.tcl_bind(@engine.tcl_env(), env => {
      @engine.tcl_bind(@engine.tcl_evarmap(), sigma => hide_interp(env, sigma))
    })
  } else {
    @engine.Goal::enter(gl => hide_interp(gl.env(), gl.sigma()))
  }
}

///|
/// [let ComTactic.Interpreter hide_interp = ComTactic.register_tactic_interpreter
/// "ltac1" hide_interp]
let tinterp_ltac1_interpreter : @vernac.TacticInterpreter[LtacExpr] = @vernac.register_tactic_interpreter(
  "ltac1",
  e => tinterp_hide_interp(e),
) catch {
  _ =>
    abort(
      "Anomaly: Dyn.create: the tactic interpreter ltac1 is already registered",
    )
}

///|
/// [hide_interp e]
pub fn hide_interp(e : LtacExpr) -> @vernac.Interpretable {
  match tinterp_ltac1_interpreter {
    Interpreter(f) => f(e)
  }
}

// Register standard arguments -------------------------------------------------------

///|
/// [def_interp ist x]
fn[A] tinterp_def_interp(_ist : InterpSign, x : A) -> Ftactic[A] {
  ftactic_return(x)
}

///|
/// [declare_uniform t]
fn[A] tinterp_declare_uniform(t : @pretyping.GenargType[A, A, A]) -> Unit {
  @interp.register_intern0(t, (ist, x) => (ist, x))
  @pretyping.Gensubst::register_subst0(t, (_, x) => x)
  register_interp0(t, (ist, x) => tinterp_def_interp(ist, x))
}

///|
/// [lift f]
fn[G, T] tinterp_lift(
  f : (InterpSign, @kernel.Env, @engine.EvarMap, G) -> T raise,
) -> InterpFun[G, T] {
  (ist, x) => {
    ftactic_enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      ftactic_return(f(ist, env, sigma, x))
    })
  }
}

///|
/// [lifts f]
fn[G, T] tinterp_lifts(
  f : (InterpSign, @kernel.Env, @engine.EvarMap, G) -> (@engine.EvarMap, T) raise,
) -> InterpFun[G, T] {
  (ist, x) => {
    ftactic_enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let (sigma, v) = f(ist, env, sigma, x)
      @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), ftactic_return(v))
    })
  }
}

///|
/// [interp_pre_ident ist env sigma s]
fn tinterp_interp_pre_ident(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : String,
) -> String raise {
  interp_ident(ist, env, sigma, tinterp_id_of_string(s))
}

///|
fn init_tacinterp_part4() -> Unit {
  tinterp_declare_uniform(@tactics.wit_unit)
  tinterp_declare_uniform(@tactics.wit_int)
  tinterp_declare_uniform(@tactics.wit_nat)
  tinterp_declare_uniform(@tactics.wit_bool)
  tinterp_declare_uniform(@tactics.wit_string)
  register_interp0(@tactics.wit_int_or_var, (ist, n) => {
    ftactic_return(interp_int_or_var(ist, n))
  })
  register_interp0(@tactics.wit_nat_or_var, (ist, n) => {
    ftactic_return(tinterp_interp_nat_or_var(ist, n))
  })
  register_interp0(
    @tactics.wit_smart_global,
    tinterp_lift(tinterp_interp_reference),
  )
  register_interp0(@tactics.wit_ref, tinterp_lift(tinterp_interp_reference))
  register_interp0(
    @tactics.wit_pre_ident,
    tinterp_lift(tinterp_interp_pre_ident),
  )
  register_interp0(@tactics.wit_ident, tinterp_lift(interp_ident))
  register_interp0(@tactics.wit_hyp, tinterp_lift(interp_hyp))
  register_interp0(wit_intropattern, tinterp_lift(interp_intro_pattern))
  register_interp0(wit_simple_intropattern, tinterp_lift(interp_intro_pattern))
  register_interp0(
    @tactics.wit_clause_dft_concl,
    tinterp_lift(tinterp_interp_clause),
  )
  register_interp0(@tactics.wit_constr, tinterp_lifts(tinterp_interp_constr))
  register_interp0(@tactics.wit_red_expr, tinterp_lifts(interp_red_expr))
  register_interp0(
    wit_quant_hyp,
    tinterp_lift(tinterp_interp_declared_or_quantified_hypothesis),
  )
  register_interp0(
    @tactics.wit_open_constr,
    tinterp_lifts((ist, env, sigma, c) => interp_open_constr(ist, env, sigma, c)),
  )
  register_interp0(wit_bindings, (ist, bl) => {
    let f : @proofs.DelayedOpen[@proofs.Bindings[@kernel.Constr]] = (env, sigma) => {
      interp_bindings(ist, env, sigma, bl)
    }
    ftactic_return(f)
  })
  register_interp0(wit_constr_with_bindings, (ist, c) => {
    let f : @proofs.DelayedOpenConstrWithBindings = (env, sigma) => {
      tinterp_interp_constr_with_bindings(ist, env, sigma, c)
    }
    ftactic_return(f)
  })
  register_interp0(wit_open_constr_with_bindings, (ist, c) => {
    let f : @proofs.DelayedOpenConstrWithBindings = (env, sigma) => {
      interp_open_constr_with_bindings(ist, env, sigma, c)
    }
    ftactic_return(f)
  })
  register_interp0(wit_destruction_arg, (ist, c) => {
    ftactic_enter(gl => {
      ftactic_return(tinterp_interp_destruction_arg(ist, gl, c))
    })
  })
  register_interp0(wit_tactic, (ist, tac) => {
    ftactic_return(Value::closure(ist, tac))
  })
  @tactics.Gentactic::register_interp(wit_ltac, (lfun, tac) => {
    @engine.tcl_bind(@engine.tcl_proof_info(), info => {
      let (_name, poly) = info
      let ist : InterpSign = { lfun, poly, extra: TacStore::empty(), }
      eval_tactic_ist(ist, tac)
    })
  })
  register_interp0(@tactics.wit_uconstr, (ist, c) => {
    ftactic_enter(gl => {
      ftactic_return(interp_uconstr(ist, gl.env(), gl.sigma(), c))
    })
  })
  // Backwarding recursive needs of tactic glob/interp/eval functions
  @pretyping.register_constr_interp0(wit_ltac_in_term, (
    loc,
    poly,
    env,
    sigma,
    tycon,
    x,
  ) => {
    let (used_ntnvars, tac) = x
    let lfun = env.lfun()
    let dom = tinterp_domain(lfun)
    if !used_ntnvars.iter().all(id => dom.contains(id)) {
      abort("Assert_failure: Tacinterp (wit_ltac_in_term)")
    }
    let extra = TacStore::empty().set(f_debug, get_debug())
    let ist : InterpSign = { lfun, poly, extra, }
    let tac = eval_tactic_ist(ist, tac)
    // EJGA: We should also pass the proof name if desired, for now poly
    // seems like enough to get reasonable behavior in practice
    let name = "ltac_gen"
    let (sigma, ty) = match tycon {
      Some(ty) => (sigma, ty)
      None => env.new_type_evar(sigma, src=(loc, InternalHole))
    }
    let inline = @tactics.get_inline_abstract_subproof()
    let (c, sigma) = @proofs.refine_by_tactic(
      inline~,
      name~,
      poly~,
      env.renamed_env(),
      sigma,
      ty,
      tac,
    )
    let j : @kernel.Judgment = { uj_val: c, uj_type: ty, }
    (j, sigma)
  })
  @library.declare_bool_option({
    optstage: @library.Stage::Interp,
    optdepr: None,
    optkey: ["Ltac", "Debug"],
    optread: () => get_debug() != DebugOff,
    optwrite: b => set_debug(if b { DebugOn(0) } else { DebugOff }),
  }) catch {
    _ => abort("Tacinterp: declaring the option Ltac Debug")
  }
  @library.declare_bool_option({
    optstage: @library.Stage::Interp,
    optdepr: None,
    optkey: ["Ltac", "Backtrace"],
    optread: () => tinterp_log_trace.val,
    optwrite: b => tinterp_log_trace.val = b,
  }) catch {
    _ => abort("Tacinterp: declaring the option Ltac Backtrace")
  }
  pptactic_pr_tacvalue_ref.val = tinterp_pr_tacvalue
}
