// Port of plugins/ltac/tacinterp.ml (second part): interpretation of
// terms ([interp_gen] and its variants, [interp_glob_closure], compound
// lists), of reduction expressions, [may_eval] expressions, messages,
// intro patterns, bindings, destruction arguments and match rules.
//
// Deviations: see tacinterp.mbt.

// Interpretation of constructions ------------------------------------------------

///|
/// [extract_ltac_constr_values ist env]: extract the constr list from lfun.
pub fn extract_ltac_constr_values(
  ist : InterpSign,
  env : @kernel.Env,
) -> @sorted_map.SortedMap[String, @pretyping.ConstrUnderBinders] raise {
  let mut accu : @sorted_map.SortedMap[String, @pretyping.ConstrUnderBinders] = @sorted_map.SortedMap::empty()
  for id, v in ist.lfun {
    try {
      let c = coerce_to_constr(env, v)
      accu = accu.insert(id, c)
    } catch {
      e if tinterp_is_cannot_coerce(e) => ()
      e => raise e
    }
  }
  accu
}

///|
/// [intropattern_ids accu {loc; v = pat}]: extract the identifier list from
/// lfun: join all branches (what to do else?)
fn tinterp_intropattern_ids(
  accu : @sorted_set.SortedSet[String],
  pat : IntroPattern,
) -> @sorted_set.SortedSet[String] {
  match pat.v {
    IntroNaming(IntroIdentifier(id)) => accu.insert(id)
    IntroAction(IntroOrAndPattern(IntroAndPattern(l))) =>
      l.fold(init=accu, tinterp_intropattern_ids)
    IntroAction(IntroOrAndPattern(IntroOrPattern(ll))) =>
      ll.flatten().fold(init=accu, tinterp_intropattern_ids)
    IntroAction(IntroInjection(l)) =>
      l.fold(init=accu, tinterp_intropattern_ids)
    IntroAction(IntroApplyOn(_, pat)) => tinterp_intropattern_ids(accu, pat)
    IntroNaming(IntroAnonymous | IntroFresh(_))
    | IntroAction(IntroWildcard | IntroRewrite(_))
    | IntroForthcoming(_) => accu
  }
}

///|
/// [extract_ids ids lfun accu]
fn tinterp_extract_ids(
  ids : @list.List[String],
  lfun : @sorted_map.SortedMap[String, @pretyping.Val],
  accu : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  let wit = @pretyping.Genarg::topwit(wit_intropattern)
  let mut accu = accu
  for id, v in lfun {
    if tinterp_has_type(v, wit) {
      let ipat = tinterp_out_gen(wit, v).v
      if !ids.contains(id) {
        accu = tinterp_intropattern_ids(accu, @lib.CAst::make(ipat))
      }
    }
  }
  accu
}

///|
/// [default_fresh_id]
let tinterp_default_fresh_id : String = "H"

///|
/// [Id.of_string s]: checks that [s] is a valid identifier.
fn tinterp_id_of_string(s : String) -> String raise {
  match @clib.Unicode::ident_refutation(s) {
    None => s
    Some((_, msg)) => @lib.user_err(@lib.str(msg))
  }
}

///|
/// [interp_fresh_id ist env sigma l]
fn tinterp_interp_fresh_id(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@pretyping.OrVar[String]],
) -> String raise {
  let extract_ident = (id : String) => {
    tinterp_try_interp_ltac_var(
      v => coerce_to_ident_not_fresh(sigma, v),
      ist,
      Some((env, sigma)),
      @lib.CAst::make(id),
    ) catch {
      e if tinterp_is_not_found(e) => id
      e => raise e
    }
  }
  let ids = l.filter_map(x => {
    match x {
      ArgVar({ v: id, .. }) => Some(id)
      _ => None
    }
  })
  let avoid = match ist.extra.get(f_avoid_ids) {
    None => @sorted_set.SortedSet::empty()
    Some(l) => l
  }
  let avoid = tinterp_extract_ids(ids, ist.lfun, avoid)
  let id = if l.is_empty() {
    tinterp_default_fresh_id
  } else {
    let parts = l.map(x => {
      match x {
        ArgArg(s) => s
        ArgVar({ v: id, .. }) => extract_ident(id)
      }
    })
    let s = parts.fold(init="", (acc, s) => acc + s)
    let s = if @parsing.CLexer::is_keyword(
        @parsing.Procq::get_keyword_state(),
        s,
      ) {
      s + "0"
    } else {
      s
    }
    tinterp_id_of_string(s)
  }
  @tactics.fresh_id_in_env(avoid, id, env)
}

///|
/// The domain of a map of identifiers ([Id.Map.domain]).
fn[V] tinterp_domain(
  m : @sorted_map.SortedMap[String, V],
) -> @sorted_set.SortedSet[String] {
  let mut s = @sorted_set.SortedSet::empty()
  for id, _ in m {
    s = s.insert(id)
  }
  s
}

///|
/// [extract_ltac_constr_context ist env sigma]: extract the uconstr list
/// from lfun.
fn tinterp_extract_ltac_constr_context(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @pretyping.Closure raise {
  let mut idents : @sorted_map.SortedMap[String, String] = @sorted_map.SortedMap::empty()
  let mut typed : @sorted_map.SortedMap[String, @pretyping.ConstrUnderBinders] = @sorted_map.SortedMap::empty()
  let mut untyped : @sorted_map.SortedMap[String, @pretyping.ClosedGlobConstr] = @sorted_map.SortedMap::empty()
  for id, v in ist.lfun {
    try {
      idents = idents.insert(id, coerce_var_to_ident(false, env, sigma, v))
    } catch {
      e if tinterp_is_cannot_coerce(e) => ()
      e => raise e
    }
    try {
      typed = typed.insert(id, coerce_to_constr(env, v))
    } catch {
      e if tinterp_is_cannot_coerce(e) => ()
      e => raise e
    }
    try {
      untyped = untyped.insert(id, coerce_to_uconstr(v))
    } catch {
      e if tinterp_is_cannot_coerce(e) => ()
      e => raise e
    }
  }
  { idents, typed, untyped, genargs: ist.lfun, }
}

///|
/// [interp_glob_closure ist env sigma ?kind ?pattern_mode (term,
/// term_expr_opt)]: significantly simpler than [interp_constr], to interpret
/// an untyped constr, it suffices to adjoin a closure environment.
pub fn interp_glob_closure(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  kind~ : @pretyping.TypingConstraint = WithoutTypeConstraint,
  pattern_mode~ : Bool = false,
  c : @interp.GlobConstrAndExpr,
) -> @pretyping.ClosedGlobConstr raise {
  let (term, term_expr_opt) = c
  let closure = tinterp_extract_ltac_constr_context(ist, env, sigma)
  match term_expr_opt {
    None => { closure, term, }
    Some(term_expr) => {
      // If at toplevel (term_expr_opt<>None), the error can be due to an
      // incorrect context at globalization time: we retype with the now
      // known intros/lettac/inversion hypothesis names
      let constr_context = tinterp_domain(closure.typed).union(
        tinterp_domain(closure.untyped),
      )
      let ltacvars : @interp.LtacSign = {
        ltac_vars: constr_context,
        ltac_bound: tinterp_domain(ist.lfun),
        ltac_extra: @interp.Store::empty(),
      }
      {
        closure,
        term: @interp.intern_gen(
          kind,
          env,
          sigma,
          term_expr,
          strict_check=false,
          pattern_mode~,
          ltacvars~,
        ),
      }
    }
  }
}

///|
/// [interp_uconstr ist env sigma c]
pub fn interp_uconstr(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> @pretyping.ClosedGlobConstr raise {
  interp_glob_closure(ist, env, sigma, c)
}

///|
/// [interp_gen kind ist pattern_mode flags env sigma c]
fn tinterp_interp_gen(
  kind : @pretyping.TypingConstraint,
  ist : InterpSign,
  pattern_mode : Bool,
  flags : @pretyping.InferenceFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let kind_for_intern : @pretyping.TypingConstraint = match kind {
    OfType(_) => WithoutTypeConstraint
    _ => kind
  }
  let { closure: constrvars, term, } = interp_glob_closure(
    ist,
    env,
    sigma,
    kind=kind_for_intern,
    pattern_mode~,
    c,
  )
  let vars : @pretyping.LtacVarMap = {
    ltac_constrs: constrvars.typed,
    ltac_uconstrs: constrvars.untyped,
    ltac_idents: constrvars.idents,
    ltac_genargs: ist.lfun,
  }
  let loc = @pretyping.loc_of_glob_constr(term)
  let trace = tinterp_push_trace(
    (loc, LtacConstrInterp(env, sigma, term, vars)),
    ist,
  )
  let (stack, _) = trace
  // save and restore the current trace info because the called routine
  // later starts with an empty trace
  push_chunk(trace)
  try {
    let (evd, c) = tinterp_catch_error_with_trace_loc(
      loc,
      stack,
      term => @pretyping.understand_ltac(flags, env, sigma, vars, kind, term),
      term,
    )
    // spiwack: to avoid unnecessary modifications of tacinterp, as this
    // function already use effect, I call [run] hoping it doesn't mess up
    // with any assumption.
    @engine.NonLogical::run(db_constr(tinterp_curr_debug(ist), env, evd, c))
    pop_chunk()
    (evd, c)
  } catch {
    reraise => {
      pop_chunk()
      raise reraise
    }
  }
}

///|
/// [constr_flags ()]
fn tinterp_constr_flags() -> @pretyping.InferenceFlags {
  {
    use_coercions: true,
    use_typeclasses: UseTC,
    solve_unification_constraints: true,
    fail_evar: true,
    expand_evars: true,
    program_mode: false,
    poly: @engine.poly_flags_default,
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
}

///|
/// [interp_constr_gen kind ist env sigma c]: interprets a constr; expects
/// evars to be solved.
pub fn interp_constr_gen(
  kind : @pretyping.TypingConstraint,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let flags = { ..tinterp_constr_flags(), poly: ist.poly, }
  tinterp_interp_gen(kind, ist, false, flags, env, sigma, c)
}

///|
/// [interp_constr]
fn tinterp_interp_constr(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  interp_constr_gen(WithoutTypeConstraint, ist, env, sigma, c)
}

///|
/// [interp_type]
fn tinterp_interp_type(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  interp_constr_gen(IsType, ist, env, sigma, c)
}

///|
/// [open_constr_use_classes_flags ()]
fn tinterp_open_constr_use_classes_flags() -> @pretyping.InferenceFlags {
  {
    use_coercions: true,
    use_typeclasses: UseTC,
    solve_unification_constraints: true,
    fail_evar: false,
    expand_evars: false,
    program_mode: false,
    poly: @engine.poly_flags_default,
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
}

///|
/// [open_constr_no_classes_flags ()]
fn tinterp_open_constr_no_classes_flags() -> @pretyping.InferenceFlags {
  {
    use_coercions: true,
    use_typeclasses: NoUseTC,
    solve_unification_constraints: true,
    fail_evar: false,
    expand_evars: false,
    program_mode: false,
    poly: @engine.poly_flags_default,
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
}

///|
/// [pure_open_constr_flags]
let tinterp_pure_open_constr_flags : @pretyping.InferenceFlags = {
  use_coercions: true,
  use_typeclasses: NoUseTC,
  solve_unification_constraints: true,
  fail_evar: false,
  expand_evars: false,
  program_mode: false,
  poly: @engine.poly_flags_default,
  undeclared_evars_rr: false,
  unconstrained_sorts: false,
}

///|
/// [interp_open_constr ?expected_type ?flags ist env sigma c]: interprets an
/// open constr.
pub fn interp_open_constr(
  expected_type~ : @pretyping.TypingConstraint = WithoutTypeConstraint,
  flags? : @pretyping.InferenceFlags,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let flags = match flags {
    Some(f) => f
    None => tinterp_open_constr_no_classes_flags()
  }
  tinterp_interp_gen(expected_type, ist, false, flags, env, sigma, c)
}

///|
/// [interp_open_constr_with_classes ?expected_type ist env sigma c]
pub fn interp_open_constr_with_classes(
  expected_type~ : @pretyping.TypingConstraint = WithoutTypeConstraint,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  tinterp_interp_gen(
    expected_type,
    ist,
    false,
    tinterp_open_constr_use_classes_flags(),
    env,
    sigma,
    c,
  )
}

///|
/// [interp_pure_open_constr ist]
fn tinterp_interp_pure_open_constr(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  tinterp_interp_gen(
    WithoutTypeConstraint,
    ist,
    false,
    tinterp_pure_open_constr_flags,
    env,
    sigma,
    c,
  )
}

///|
/// [interp_typed_pattern ist env sigma c]
fn tinterp_interp_typed_pattern(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> @pretyping.ConstrPattern raise {
  let (sigma, c) = tinterp_interp_gen(
    WithoutTypeConstraint,
    ist,
    true,
    tinterp_pure_open_constr_flags,
    env,
    sigma,
    c,
  )
  // FIXME: it is necessary to be unsafe here because of the way we handle
  // evars in the pretyper. Sometimes they get solved eagerly.
  @pretyping.legacy_bad_pattern_of_constr(env, sigma, c)
}

///|
/// [interp_constr_in_compound_list inj_fun dest_fun interp_fun ist env sigma
/// l]: interprets a constr expression.
fn[X, Y] tinterp_interp_constr_in_compound_list(
  inj_fun : (@kernel.Constr) -> Y,
  dest_fun : (X) -> @interp.GlobConstrAndExpr raise,
  interp_fun : (InterpSign, @kernel.Env, @engine.EvarMap, X) -> (
    @engine.EvarMap,
    Y,
  ) raise,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[X],
) -> (@engine.EvarMap, @list.List[Y]) raise {
  let try_expand_ltac_var = (sigma : @engine.EvarMap, x : X) => {
    try {
      match dest_fun(x).0.get() {
        GVar(id) => {
          let v = match ist.lfun.get(id) {
            Some(v) => v
            None => raise @library.NotFound
          }
          (sigma, coerce_to_constr_list(env, v).map(inj_fun))
        }
        _ => raise @library.NotFound
      }
    } catch {
      e if tinterp_is_cannot_coerce(e) || tinterp_is_not_found(e) => {
        // dest_fun, List.assoc may raise Not_found
        let (sigma, c) = interp_fun(ist, env, sigma, x)
        (sigma, @list.List::singleton(c))
      }
      e => raise e
    }
  }
  let mut sigma = sigma
  let res = []
  for x in l {
    let (s, ys) = try_expand_ltac_var(sigma, x)
    sigma = s
    res.push(ys)
  }
  (sigma, @list.List(res).flatten())
}

///|
/// [interp_constr_list ist env sigma c]
fn tinterp_interp_constr_list(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @list.List[@interp.GlobConstrAndExpr],
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  tinterp_interp_constr_in_compound_list(
    x => x,
    x => x,
    tinterp_interp_constr,
    ist,
    env,
    sigma,
    c,
  )
}

///|
/// [interp_genarg_constr_list ist lc]
fn tinterp_interp_genarg_constr_list(
  ist : InterpSign,
  lc : @list.List[@interp.GlobConstrAndExpr],
) -> Ftactic[@list.List[@kernel.Constr]] {
  ftactic_enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (sigma, lc) = tinterp_interp_constr_list(ist, env, sigma, lc)
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), ftactic_return(lc))
  })
}

///|
/// [interp_open_constr_list]
fn tinterp_interp_open_constr_list(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @list.List[@interp.GlobConstrAndExpr],
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  tinterp_interp_constr_in_compound_list(
    x => x,
    x => x,
    (ist, env, sigma, c) => interp_open_constr(ist, env, sigma, c),
    ist,
    env,
    sigma,
    c,
  )
}

///|
/// [interp_constr_with_occurrences ist env sigma (occs, c)]
fn tinterp_interp_constr_with_occurrences(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  oc : (
    @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]],
    @interp.GlobConstrAndExpr,
  ),
) -> (@engine.EvarMap, (@pretyping.OccurrencesGen[Int32], @kernel.Constr)) raise {
  let (occs, c) = oc
  let (sigma, c_interp) = tinterp_interp_constr(ist, env, sigma, c)
  (sigma, (tinterp_interp_occurrences(ist, occs), c_interp))
}

///|
/// [interp_evaluable_or_pattern ist env sigma r]
fn tinterp_interp_evaluable_or_pattern(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : GCst,
) -> @clib.Union[@pretyping.EvaluableRef, @pretyping.ConstrPattern] raise {
  match r {
    ArgVar({ loc, v: id, }) => {
      // This is the encoding of an ltac var supposed to be bound prioritary
      // to an evaluable reference and otherwise to a constr (it is an
      // encoding to satisfy the "union" type given to Simpl)
      let coerce_eval_ref_or_constr = (x : @pretyping.Val) => {
        (
          Inl(coerce_to_evaluable_ref(env, sigma, x)) :
          @clib.Union[@pretyping.EvaluableRef, @pretyping.ConstrPattern]) catch {
          e if tinterp_is_cannot_coerce(e) => {
            let c = coerce_to_closed_constr(env, x)
            Inr(@pretyping.pattern_of_constr(env, sigma, c))
          }
          e => raise e
        }
      }
      tinterp_try_interp_ltac_var(
        coerce_eval_ref_or_constr,
        ist,
        Some((env, sigma)),
        @lib.CAst::make(id, loc?),
      ) catch {
        e if tinterp_is_not_found(e) =>
          @library.Nametab::error_global_not_found(
            @library.qualid_of_ident(id, loc?),
          )
        e => raise e
      }
    }
    ArgArg(_) as b => Inl(tinterp_interp_evaluable(ist, env, sigma, b))
  }
}

///|
/// [interp_constr_with_occurrences_and_name_as_list]
fn tinterp_interp_constr_with_occurrences_and_name_as_list(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[
    (
      (
        @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]],
        @interp.GlobConstrAndExpr,
      ),
      @kernel.Name,
    ),
  ],
) -> (
  @engine.EvarMap,
  @list.List[((@pretyping.OccurrencesGen[Int32], @kernel.Constr), @kernel.Name)],
) raise {
  tinterp_interp_constr_in_compound_list(
    c => ((AllOccurrences, c), Anonymous),
    (
      x : (
        (
          @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]],
          @interp.GlobConstrAndExpr,
        ),
        @kernel.Name,
      ),
    ) => {
      match x {
        ((AllOccurrences, c), Anonymous) => c
        _ => raise @library.NotFound
      }
    },
    (ist, env, sigma, x) => {
      let (occ_c, na) = x
      let (sigma, c_interp) = tinterp_interp_constr_with_occurrences(
        ist, env, sigma, occ_c,
      )
      (sigma, (c_interp, tinterp_interp_name(ist, env, sigma, na)))
    },
    ist,
    env,
    sigma,
    l,
  )
}

///|
/// [interp_red_expr ist env sigma r]
pub fn interp_red_expr(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @tactics.GlobRedExpr,
) -> (@engine.EvarMap, @tactics.RedExpr) raise {
  let rist : @tactics.RedexprInterpEnv[
    @interp.GlobConstrAndExpr,
    GCst,
    @interp.GlobConstrAndExpr,
  ] = {
    interp_occurrence_var: x => {
      tinterp_interp_int_list(ist, @list.List::singleton(ArgVar(x)))
    },
    interp_constr: (env, sigma, c) => tinterp_interp_constr(ist, env, sigma, c),
    interp_constr_list: (env, sigma, c) => {
      tinterp_interp_constr_list(ist, env, sigma, @list.List::singleton(c))
    },
    interp_evaluable: (env, sigma, c) => {
      tinterp_interp_evaluable(ist, env, sigma, c)
    },
    interp_pattern: (env, sigma, c) => {
      tinterp_interp_typed_pattern(ist, env, sigma, c)
    },
    interp_evaluable_or_pattern: (env, sigma, c) => {
      tinterp_interp_evaluable_or_pattern(ist, env, sigma, c)
    },
  }
  @tactics.RedexprInterp::interp_red_expr(rist, env, sigma, r)
}

///|
/// The type of the [may_eval] expressions of globalized tactics.
type TinterpGlobMayEval = MayEval[
  GTrm,
  GCst,
  GTrm,
  GOccvar,
  @tactics.UserRedExpr[@pretyping.GLevel],
]

///|
/// [interp_may_eval f ist env sigma e]
fn tinterp_interp_may_eval(
  f : (InterpSign, @kernel.Env, @engine.EvarMap, GTrm) -> (
    @engine.EvarMap,
    @kernel.Constr,
  ) raise,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : TinterpGlobMayEval,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match e {
    ConstrEval(r, c) => {
      let (sigma, redexp) = interp_red_expr(ist, env, sigma, r)
      let (sigma, c_interp) = f(ist, env, sigma, c)
      let (redfun, _) = @tactics.reduction_of_red_expr(env, redexp)
      redfun(env, sigma, c_interp)
    }
    ConstrContext({ loc, v: s, }, c) => {
      let (sigma, ic) = f(ist, env, sigma, c)
      let ctxt = tinterp_try_interp_ltac_var(
        v => coerce_to_constr_context(v),
        ist,
        Some((env, sigma)),
        @lib.CAst::make(s, loc?),
      ) catch {
        e if tinterp_is_not_found(e) =>
          @lib.user_err(
            @lib.str("Unbound context identifier") + @lib.str(s) + @lib.str("."),
            loc?,
          )
        e => raise e
      }
      let c = @pretyping.instantiate_context(ctxt, ic)
      @pretyping.solve_evars(env, sigma, c)
    }
    ConstrTypeOf(c) => {
      let (sigma, c_interp) = f(ist, env, sigma, c)
      let (sigma, t) = @pretyping.type_of(refresh=true, env, sigma, c_interp)
      (sigma, t)
    }
    ConstrTerm(c) =>
      f(ist, env, sigma, c) catch {
        reraise => {
          // spiwack: to avoid unnecessary modifications of tacinterp, as this
          // function already use effect, I call [run] hoping it doesn't mess
          // up with any assumption.
          @engine.NonLogical::run(
            tinterp_debugging_exception_step(ist, false, reraise, () => {
              @lib.str("interpretation of term ") +
              @printing.pr_glob_constr_env(env, sigma, c.0)
            }),
          )
          raise reraise
        }
      }
  }
}

///|
/// [interp_constr_may_eval ist env sigma c]: interprets a constr expression
/// possibly to first evaluate.
fn tinterp_interp_constr_may_eval(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : TinterpGlobMayEval,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, csr) = tinterp_interp_may_eval(
    tinterp_interp_constr, ist, env, sigma, c,
  ) catch {
    reraise => {
      // spiwack: to avoid unnecessary modifications of tacinterp, as this
      // function already use effect, I call [run] hoping it doesn't mess up
      // with any assumption.
      @engine.NonLogical::run(
        tinterp_debugging_exception_step(ist, false, reraise, () => {
          @lib.str("evaluation of term")
        }),
      )
      raise reraise
    }
  }
  // spiwack: to avoid unnecessary modifications of tacinterp, as this
  // function already use effect, I call [run] hoping it doesn't mess up with
  // any assumption.
  @engine.NonLogical::run(db_constr(tinterp_curr_debug(ist), env, sigma, csr))
  (sigma, csr)
}

///|
/// [message_of_value v] (TODO upstream: should use dedicated printers).
fn tinterp_message_of_value(v : @pretyping.Val) -> Ftactic[@lib.Pp] raise {
  let pr_with_env = (pr : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise) => {
    ftactic_enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      ftactic_return(pr(env, sigma))
    })
  }
  match @printing.generic_val_print(v) {
    TopPrinterBasic(pr) => ftactic_return(pr())
    TopPrinterNeedsContext(pr) => pr_with_env(pr)
    TopPrinterNeedsContextAndLevel({ default_ensure_surrounded, printer, .. }) =>
      pr_with_env((env, sigma) => printer(env, sigma, default_ensure_surrounded))
  }
}

///|
/// [interp_message_token ist tok]
fn tinterp_interp_message_token(
  ist : InterpSign,
  tok : MessageToken[GNam],
) -> Ftactic[@lib.Pp] raise {
  match tok {
    MsgString(s) => ftactic_return(@lib.str(s))
    MsgInt(n) => ftactic_return(@lib.int(n))
    MsgIdent({ v: id, .. }) => {
      let v = ist.lfun.get(id)
      match v {
        None =>
          ftactic_lift(
            @tactics.tcl_zeromsg(@lib.str(id) + @lib.str(" not found.")),
          )
        Some(v) => tinterp_message_of_value(v)
      }
    }
  }
}

///|
/// [interp_message ist l]
fn tinterp_interp_message(
  ist : InterpSign,
  l : @list.List[MessageToken[GNam]],
) -> Ftactic[@lib.Pp] raise {
  ftactic_bind(
    ftactic_list_map(tok => tinterp_interp_message_token(ist, tok), l),
    l => ftactic_return(@lib.prlist_with_sep(@lib.spc, x => x, l)),
  )
}

// Intro patterns -----------------------------------------------------------------

///|
/// The type of globalized intro patterns.
type TinterpGlobIntroPattern = @lib.CAst[
  @proofs.IntroPatternExpr[@interp.GlobConstrAndExpr],
]

///|
/// [interp_intro_pattern ist env sigma p]
pub fn interp_intro_pattern(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @lib.CAst[@proofs.IntroPatternExpr[@interp.GlobConstrAndExpr]],
) -> IntroPattern raise {
  let loc = p.loc
  match p.v {
    IntroAction(pat) => {
      let pat = tinterp_interp_intro_pattern_action(ist, env, sigma, pat)
      @lib.CAst::make(IntroAction(pat), loc?)
    }
    IntroNaming(IntroIdentifier(id)) =>
      @lib.CAst::make(
        tinterp_interp_intro_pattern_var(loc, ist, env, sigma, id),
        loc?,
      )
    IntroNaming(pat) =>
      @lib.CAst::make(
        IntroNaming(
          tinterp_interp_intro_pattern_naming(loc, ist, env, sigma, pat),
        ),
        loc?,
      )
    IntroForthcoming(b) => @lib.CAst::make(IntroForthcoming(b), loc?)
  }
}

///|
/// [interp_intro_pattern_naming loc ist env sigma pat]
fn tinterp_interp_intro_pattern_naming(
  loc : @lib.Loc?,
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : @engine.IntroPatternNamingExpr,
) -> @engine.IntroPatternNamingExpr raise {
  match pat {
    IntroFresh(id) => IntroFresh(interp_ident(ist, env, sigma, id))
    IntroIdentifier(id) =>
      tinterp_interp_intro_pattern_naming_var(loc, ist, env, sigma, id)
    IntroAnonymous as x => x
  }
}

///|
/// [interp_intro_pattern_action ist env sigma pat]
fn tinterp_interp_intro_pattern_action(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : @proofs.IntroPatternActionExpr[@interp.GlobConstrAndExpr],
) -> @proofs.IntroPatternActionExpr[@proofs.DelayedOpenConstr] raise {
  match pat {
    IntroOrAndPattern(l) => {
      let l = tinterp_interp_or_and_intro_pattern(ist, env, sigma, l)
      IntroOrAndPattern(l)
    }
    IntroInjection(l) => {
      let l = tinterp_interp_intro_pattern_list_as_list(ist, env, sigma, l)
      IntroInjection(l)
    }
    IntroApplyOn({ loc, v: c, }, ipat) => {
      let c : @proofs.DelayedOpenConstr = (env, sigma) => {
        interp_open_constr(ist, env, sigma, c)
      }
      let ipat = interp_intro_pattern(ist, env, sigma, ipat)
      IntroApplyOn(@lib.CAst::make(c, loc?), ipat)
    }
    IntroWildcard => IntroWildcard
    IntroRewrite(b) => IntroRewrite(b)
  }
}

///|
/// [interp_or_and_intro_pattern ist env sigma pat]
fn tinterp_interp_or_and_intro_pattern(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : @proofs.OrAndIntroPatternExpr[@interp.GlobConstrAndExpr],
) -> @proofs.OrAndIntroPatternExpr[@proofs.DelayedOpenConstr] raise {
  match pat {
    IntroAndPattern(l) => {
      let l = l.map(p => interp_intro_pattern(ist, env, sigma, p))
      IntroAndPattern(l)
    }
    IntroOrPattern(ll) => {
      let ll = ll.map(l => {
        tinterp_interp_intro_pattern_list_as_list(ist, env, sigma, l)
      })
      IntroOrPattern(ll)
    }
  }
}

///|
/// [interp_intro_pattern_list_as_list ist env sigma l]
fn tinterp_interp_intro_pattern_list_as_list(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[TinterpGlobIntroPattern],
) -> IntroPatterns raise {
  match l {
    More({ loc, v: IntroNaming(IntroIdentifier(id)), }, tail=Empty) =>
      try {
        match ist.lfun.get(id) {
          None => raise @library.NotFound
          Some(v) => coerce_to_intro_pattern_list(loc?, sigma, v)
        }
      } catch {
        e if tinterp_is_not_found(e) || tinterp_is_cannot_coerce(e) =>
          l.map(p => interp_intro_pattern(ist, env, sigma, p))
        e => raise e
      }
    l => l.map(p => interp_intro_pattern(ist, env, sigma, p))
  }
}

///|
/// [interp_intro_pattern_naming_option ist env sigma p]
fn tinterp_interp_intro_pattern_naming_option(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @lib.CAst[@engine.IntroPatternNamingExpr]?,
) -> @lib.CAst[@engine.IntroPatternNamingExpr]? raise {
  match p {
    None => None
    Some(lpat) =>
      Some(
        @lib.CAst::make(
          tinterp_interp_intro_pattern_naming(lpat.loc, ist, env, sigma, lpat.v),
          loc?=lpat.loc,
        ),
      )
  }
}

///|
/// [interp_or_and_intro_pattern_option ist env sigma p]
fn tinterp_interp_or_and_intro_pattern_option(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @pretyping.OrVar[
    @lib.CAst[@proofs.OrAndIntroPatternExpr[@interp.GlobConstrAndExpr]],
  ]?,
) -> @proofs.OrAndIntroPattern? raise {
  match p {
    None => None
    Some(ArgVar({ loc, v: id, })) =>
      match tinterp_interp_intro_pattern_var(loc, ist, env, sigma, id) {
        IntroAction(IntroOrAndPattern(l)) => Some(@lib.CAst::make(l, loc?))
        _ =>
          @lib.user_err(
            @lib.str("Cannot coerce to a disjunctive/conjunctive pattern."),
            loc?,
          )
      }
    Some(ArgArg({ loc, v: l, })) => {
      let l = tinterp_interp_or_and_intro_pattern(ist, env, sigma, l)
      Some(@lib.CAst::make(l, loc?))
    }
  }
}

///|
/// [interp_intro_pattern_option ist env sigma p]
fn tinterp_interp_intro_pattern_option(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : TinterpGlobIntroPattern?,
) -> IntroPattern? raise {
  match p {
    None => None
    Some(ipat) => {
      let ipat = interp_intro_pattern(ist, env, sigma, ipat)
      Some(ipat)
    }
  }
}

///|
/// [interp_in_hyp_as ist env sigma (id, ipat)]
fn tinterp_interp_in_hyp_as(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : (GNam, TinterpGlobIntroPattern?),
) -> (String, IntroPattern?) raise {
  let (id, ipat) = x
  let ipat = tinterp_interp_intro_pattern_option(ist, env, sigma, ipat)
  (interp_hyp(ist, env, sigma, id), ipat)
}

// Bindings ----------------------------------------------------------------------

///|
/// [interp_binding_name ist env sigma h]
fn tinterp_interp_binding_name(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  h : @proofs.QuantifiedHypothesis,
) -> @proofs.QuantifiedHypothesis raise {
  match h {
    AnonHyp(n) => AnonHyp(n)
    NamedHyp(id) =>
      // If a name is bound, it has to be a quantified hypothesis; user has to
      // use other names for variables if these ones clash with a name
      // intended to be used as a (non-variable) identifier
      tinterp_try_interp_ltac_var(
        v => coerce_to_quantified_hypothesis(sigma, v),
        ist,
        Some((env, sigma)),
        id,
      ) catch {
        e if tinterp_is_not_found(e) => NamedHyp(id)
        e => raise e
      }
  }
}

///|
/// [interp_declared_or_quantified_hypothesis ist env sigma h]
fn tinterp_interp_declared_or_quantified_hypothesis(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  h : @proofs.QuantifiedHypothesis,
) -> @proofs.QuantifiedHypothesis raise {
  match h {
    AnonHyp(n) => AnonHyp(n)
    NamedHyp(id) =>
      tinterp_try_interp_ltac_var(
        v => coerce_to_decl_or_quant_hyp(sigma, v),
        ist,
        Some((env, sigma)),
        id,
      ) catch {
        e if tinterp_is_not_found(e) => NamedHyp(id)
        e => raise e
      }
  }
}

///|
/// [interp_binding ist env sigma {loc; v = (b, c)}]
fn tinterp_interp_binding(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  b : @lib.CAst[(@proofs.QuantifiedHypothesis, @interp.GlobConstrAndExpr)],
) -> (
  @engine.EvarMap,
  @lib.CAst[(@proofs.QuantifiedHypothesis, @kernel.Constr)],
) raise {
  let (h, c) = b.v
  let (sigma, c) = interp_open_constr(ist, env, sigma, c)
  (
    sigma,
    @lib.CAst::make(
      (tinterp_interp_binding_name(ist, env, sigma, h), c),
      loc?=b.loc,
    ),
  )
}

///|
/// [interp_bindings ist env sigma bl]
pub fn interp_bindings(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  bl : @proofs.Bindings[@interp.GlobConstrAndExpr],
) -> (@engine.EvarMap, @proofs.Bindings[@kernel.Constr]) raise {
  match bl {
    NoBindings => (sigma, NoBindings)
    ImplicitBindings(l) => {
      let (sigma, l) = tinterp_interp_open_constr_list(ist, env, sigma, l)
      (sigma, ImplicitBindings(l))
    }
    ExplicitBindings(l) => {
      let mut sigma = sigma
      let res = []
      for b in l {
        let (s, b) = tinterp_interp_binding(ist, env, sigma, b)
        sigma = s
        res.push(b)
      }
      (sigma, ExplicitBindings(@list.List(res)))
    }
  }
}

///|
/// [interp_constr_with_bindings ist env sigma (c, bl)]
fn tinterp_interp_constr_with_bindings(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cb : @proofs.WithBindings[@interp.GlobConstrAndExpr],
) -> (@engine.EvarMap, @proofs.WithBindings[@kernel.Constr]) raise {
  let (c, bl) = cb
  let (sigma, bl) = interp_bindings(ist, env, sigma, bl)
  let (sigma, c) = tinterp_interp_constr(ist, env, sigma, c)
  (sigma, (c, bl))
}

///|
/// [interp_open_constr_with_bindings ist env sigma (c, bl)]
pub fn interp_open_constr_with_bindings(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cb : @proofs.WithBindings[@interp.GlobConstrAndExpr],
) -> (@engine.EvarMap, @proofs.WithBindings[@kernel.Constr]) raise {
  let (c, bl) = cb
  let (sigma, bl) = interp_bindings(ist, env, sigma, bl)
  let (sigma, c) = interp_open_constr(ist, env, sigma, c)
  (sigma, (c, bl))
}

///|
/// [loc_of_bindings bl]
fn tinterp_loc_of_bindings(
  bl : @proofs.Bindings[@interp.GlobConstrAndExpr],
) -> @lib.Loc? raise {
  match bl {
    NoBindings => None
    ImplicitBindings(l) =>
      match l.last() {
        Some(c) => @pretyping.loc_of_glob_constr(c.0)
        None => raise Failure("List.last")
      }
    ExplicitBindings(l) =>
      match l.last() {
        Some(b) => b.loc
        None => raise Failure("List.last")
      }
  }
}

///|
/// [interp_open_constr_with_bindings_loc ist ((c, _), bl as cb)]
fn tinterp_interp_open_constr_with_bindings_loc(
  ist : InterpSign,
  cb : @proofs.WithBindings[@interp.GlobConstrAndExpr],
) -> (@lib.Loc?, @proofs.DelayedOpenConstrWithBindings) raise {
  let ((c, _), bl) = cb
  let loc1 = @pretyping.loc_of_glob_constr(c)
  let loc2 = tinterp_loc_of_bindings(bl)
  let loc = @lib.Loc::merge_opt(loc1, loc2)
  let f : @proofs.DelayedOpenConstrWithBindings = (env, sigma) => {
    interp_open_constr_with_bindings(ist, env, sigma, cb)
  }
  (loc, f)
}

///|
/// [interp_destruction_arg ist gl arg]
fn tinterp_interp_destruction_arg(
  ist : InterpSign,
  gl : @engine.Goal,
  arg : @tactics.DestructionArg[@proofs.WithBindings[@interp.GlobConstrAndExpr]],
) -> @tactics.DestructionArg[@proofs.DelayedOpenConstrWithBindings] raise {
  match arg {
    (keep, ElimOnConstr(c)) =>
      (
        keep,
        ElimOnConstr((env, sigma) => {
          interp_open_constr_with_bindings(ist, env, sigma, c)
        }),
      )
    (keep, ElimOnAnonHyp(n)) => (keep, ElimOnAnonHyp(n))
    (keep, ElimOnIdent({ loc, v: id, })) => {
      let error = () => {
        @lib.user_err(
          @lib.strbrk("Cannot coerce ") +
          @lib.str(id) +
          @lib.strbrk(" neither to a quantified hypothesis nor to a term."),
          loc?,
        )
      }
      let try_cast_id = (id_ : String) => {
        if @tactics.is_quantified_hypothesis(id_, gl) {
          (
            keep,
            (
              ElimOnIdent(@lib.CAst::make(id_, loc?)) :
              @tactics.CoreDestructionArg[@proofs.DelayedOpenConstrWithBindings]),
          )
        } else {
          (
            keep,
            ElimOnConstr((env, sigma) => {
              let c = tinterp_constr_of_id(env, id_) catch {
                e if tinterp_is_not_found(e) =>
                  @lib.user_err(
                    @lib.str(id) +
                    @lib.strbrk(" binds to ") +
                    @lib.str(id_) +
                    @lib.strbrk(
                      " which is neither a declared nor a quantified hypothesis.",
                    ),
                    loc?,
                  )
                e => raise e
              }
              (sigma, (c, NoBindings))
            }),
          )
        }
      }
      match ist.lfun.get(id) {
        Some(v) => {
          // FIXME: should be moved to taccoerce
          let wit_ipat = @pretyping.Genarg::topwit(wit_intropattern)
          let wit_hyp = @pretyping.Genarg::topwit(@tactics.wit_hyp)
          let wit_int = @pretyping.Genarg::topwit(@tactics.wit_int)
          if tinterp_has_type(v, wit_ipat) {
            let v = tinterp_out_gen(wit_ipat, v)
            match v.v {
              IntroNaming(IntroIdentifier(id)) => try_cast_id(id)
              _ => error()
            }
          } else if tinterp_has_type(v, wit_hyp) {
            let id = tinterp_out_gen(wit_hyp, v)
            try_cast_id(id)
          } else if tinterp_has_type(v, wit_int) {
            (keep, ElimOnAnonHyp(tinterp_out_gen(wit_int, v)))
          } else {
            match Value::to_constr(v) {
              None => error()
              Some(c) =>
                (keep, ElimOnConstr((_, sigma) => (sigma, (c, NoBindings))))
            }
          }
        }
        None =>
          // We were in non strict (interactive) mode
          if @tactics.is_quantified_hypothesis(id, gl) {
            (keep, ElimOnIdent(@lib.CAst::make(id, loc?)))
          } else {
            let c : @interp.GlobConstrAndExpr = (
              @lib.DAst::make(GVar(id), loc?),
              Some(
                @lib.CAst::make(CRef(@library.qualid_of_ident(id, loc?), None)),
              ),
            )
            let f : @proofs.DelayedOpenConstrWithBindings = (env, sigma) => {
              let (sigma, c) = interp_open_constr(ist, env, sigma, c)
              (sigma, (c, NoBindings))
            }
            (keep, ElimOnConstr(f))
          }
      }
    }
  }
}

///|
/// [head_with_value (lvar, lval)]: associates variables with values and
/// gives the remaining variables and values.
fn tinterp_head_with_value(
  lvar : @list.List[@kernel.Name],
  lval : @list.List[@pretyping.Val],
) -> (
  @list.List[(String, @pretyping.Val)],
  @list.List[@kernel.Name],
  @list.List[@pretyping.Val],
) {
  let mut lacc : @list.List[(String, @pretyping.Val)] = @list.List([])
  let mut lvar = lvar
  let mut lval = lval
  while true {
    match (lvar, lval) {
      (More(vr, tail=tvr), More(ve, tail=tve)) => {
        match vr {
          Anonymous => ()
          Name(v) => lacc = lacc.prepend((v, ve))
        }
        lvar = tvr
        lval = tve
      }
      (vr, Empty) => return (lacc, vr, @list.List([]))
      (Empty, ve) => return (lacc, @list.List([]), ve)
    }
  }
  abort("unreachable")
}

///|
/// [eval_pattern ist env sigma (bvars, _, pat)]
fn tinterp_eval_pattern(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : GPat,
) -> (@pretyping.BindingBoundVars, @pretyping.ConstrPattern) raise {
  let (bvars, _, pat) = p
  let closure = tinterp_extract_ltac_constr_context(ist, env, sigma)
  let lvars : @pretyping.LtacVarMap = {
    ltac_constrs: closure.typed,
    ltac_uconstrs: closure.untyped,
    ltac_idents: closure.idents,
    ltac_genargs: closure.genargs,
  }
  (bvars, @pretyping.interp_pattern(env, sigma, lvars, pat))
}

///|
/// [read_pattern ist env sigma p]
fn tinterp_read_pattern(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : MatchPattern[GPat],
) -> MatchPattern[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern)] raise {
  match p {
    Subterm(ido, c) => Subterm(ido, tinterp_eval_pattern(ist, env, sigma, c))
    Term(c) => Term(tinterp_eval_pattern(ist, env, sigma, c))
  }
}

///|
/// [cons_and_check_name id l]: reads the hypotheses of a Match Context rule.
fn tinterp_cons_and_check_name(
  id : String,
  l : @list.List[String],
) -> @list.List[String] raise {
  if l.contains(id) {
    @lib.user_err(
      @lib.str("Hypothesis pattern-matching variable ") +
      @lib.str(id) +
      @lib.str(" used twice in the same pattern."),
    )
  } else {
    l.prepend(id)
  }
}

///|
/// [Name.fold_right cons_and_check_name na lidh]
fn tinterp_name_cons_and_check(
  na : @kernel.Name,
  lidh : @list.List[String],
) -> @list.List[String] raise {
  match na {
    Name(id) => tinterp_cons_and_check_name(id, lidh)
    Anonymous => lidh
  }
}

///|
/// [read_match_goal_hyps ist env sigma lidh hyps]
fn tinterp_read_match_goal_hyps(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lidh : @list.List[String],
  hyps : @list.List[MatchContextHyps[GPat]],
) -> @list.List[
  MatchContextHyps[(@pretyping.BindingBoundVars, @pretyping.ConstrPattern)],
] raise {
  match hyps {
    More(Hyp(locna, mp), tail=tl) => {
      let lidh_ = tinterp_name_cons_and_check(locna.v, lidh)
      // OCaml evaluates the arguments of [::] right to left
      let rest = tinterp_read_match_goal_hyps(ist, env, sigma, lidh_, tl)
      rest.prepend(Hyp(locna, tinterp_read_pattern(ist, env, sigma, mp)))
    }
    More(Def(locna, mv, mp), tail=tl) => {
      let lidh_ = tinterp_name_cons_and_check(locna.v, lidh)
      let rest = tinterp_read_match_goal_hyps(ist, env, sigma, lidh_, tl)
      let mp = tinterp_read_pattern(ist, env, sigma, mp)
      let mv = tinterp_read_pattern(ist, env, sigma, mv)
      rest.prepend(Def(locna, mv, mp))
    }
    Empty => @list.List([])
  }
}

///|
/// [read_match_rule ist env sigma rules]: reads the rules of a Match
/// Context or a Match.
fn tinterp_read_match_rule(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rules : @list.List[MatchRule[GPat, GlobTacticExpr]],
) -> TacMatchRules raise {
  match rules {
    More(All(tc), tail=tl) => {
      let rest = tinterp_read_match_rule(ist, env, sigma, tl)
      rest.prepend(All(tc))
    }
    More(Pat(rl, mp, tc), tail=tl) => {
      // OCaml evaluates the arguments of [::] and of [Pat] right to left
      let rest = tinterp_read_match_rule(ist, env, sigma, tl)
      let mp = tinterp_read_pattern(ist, env, sigma, mp)
      let rl = tinterp_read_match_goal_hyps(ist, env, sigma, @list.List([]), rl)
      rest.prepend(Pat(rl, mp, tc))
    }
    Empty => @list.List([])
  }
}

///|
/// [type_uconstr ?flags ?expected_type ist c]: fully evaluate an untyped
/// constr.
pub fn type_uconstr(
  flags? : @pretyping.InferenceFlags,
  expected_type~ : @pretyping.TypingConstraint = WithoutTypeConstraint,
  ist : InterpSign,
  c : @pretyping.ClosedGlobConstr,
) -> @proofs.DelayedOpen[@kernel.Constr] {
  let flags = match flags {
    Some(f) => f
    None => tinterp_constr_flags()
  }
  let flags = { ..flags, poly: ist.poly, }
  (env, sigma) => {
    @pretyping.understand_uconstr(flags~, expected_type~, env, sigma, c)
  }
}
