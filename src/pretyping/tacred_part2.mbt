// Port of pretyping/tacred.ml (part 2): special purpose reduction
// strategies (red, hnf, simpl), reduction at specific subterms, unfold,
// fold, call-by-value wrappers, pattern and the reduce_to_* functions.
// See the header of tacred.mbt for the deviations.

// Special Purpose Reduction Strategies --------------------------------------

///|
/// [try_red_product]: one step of delta reduction + full
/// beta-iota-fix-cofix-zeta-cast at the head of the conclusion of a
/// sequence of products; fails if no delta redex is around.
fn tacred_try_red_product(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> TacredFixResult[@kernel.Constr] raise {
  let simpfun = c => clos_norm_flags(@kernel.red_betaiotazeta, env, sigma, c)
  let cache : TacredCacheTable[@kernel.Constr?] = Map([])
  fn redrec(
    env : @kernel.Env,
    x : @kernel.Constr,
  ) -> TacredFixResult[@kernel.Constr] raise {
    let x = whd_betaiota(env, sigma, x)
    match @engine.kind(sigma, x) {
      App(f, l) =>
        match @engine.kind(sigma, f) {
          Fix(fix) =>
            match tacred_fix_recarg(fix, @list.List(l)) {
              None => NotReducible
              Some((recargnum, recarg)) => {
                guard redrec(env, recarg) is Reduced(recarg2) else {
                  return NotReducible
                }
                let l = l.copy()
                l[recargnum] = recarg2
                Reduced(simpfun(@engine.mk_app_e(f, l)))
              }
            }
          _ => {
            guard redrec(env, f) is Reduced(r) else { return NotReducible }
            Reduced(simpfun(@engine.mk_app_e(r, l)))
          }
        }
      Cast(c, _, _) => redrec(env, c)
      Prod(x, a, b) => {
        guard redrec(@engine.push_rel(LocalAssum(x, a), env), b) is Reduced(b) else {
          return NotReducible
        }
        Reduced(@engine.mk_prod(x, a, b))
      }
      LetIn(_, a, _, t) => redrec(env, @engine.Vars::subst1(a, t))
      Case(ci, u, pms, p, iv, d, lf) => {
        guard redrec(env, d) is Reduced(d) else { return NotReducible }
        Reduced(simpfun(Case(ci, u, pms, p, iv, d, lf)))
      }
      Proj(p, r, c) => {
        let c2 = match @engine.kind(sigma, c) {
          Construct(_, _) | CoFix(_) => Reduced(c)
          _ => redrec(env, c)
        }
        guard c2 is Reduced(c2) else { return NotReducible }
        let npars = p.npars()
        match
          tacred_contract_projection(
            env,
            sigma,
            None,
            (p, r),
            npars~,
            whd_betaiotazeta_stack(env, sigma, c2),
          ) {
          Reduced(c) => Reduced(simpfun(c))
          NotReducible => NotReducible
        }
      }
      _ =>
        match tacred_match_eval_ref(env, sigma, x, @list.List([])) {
          EvEval(ref_, u) =>
            // TO DO: re-fold fixpoints after expansion
            // to get true one-step reductions
            match tacred_reference_opt_value(cache, env, sigma, ref_, u) {
              None => NotReducible
              Some(c) => Reduced(c)
            }
          EvSymbol | EvPrim(_) | EvNone => NotReducible
        }
    }
  }

  redrec(env, c)
}

///|
/// [red_product env sigma c]: Red (returns None if nothing reducible).
pub fn red_product(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr? raise {
  match tacred_try_red_product(env, sigma, c) {
    Reduced(c) => Some(c)
    NotReducible => None
  }
}

///|
/// [whd_simpl_orelse_delta_but_fix]: same as [whd_simpl] but also reduces
/// constants that do not hide a reducible fix, but does this reduction of
/// constants only until it immediately hides a non reducible fix or a
/// cofix.
fn tacred_whd_simpl_orelse_delta_but_fix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : (@kernel.Constr, @list.List[@kernel.Constr]),
) -> @kernel.Constr raise {
  let infos = tacred_make_simpl_infos(tacred_make_hnf_reds(env))
  let mut s = c
  while true {
    let s2 = tacred_whd_simpl_stack(infos, env, sigma, s)
    let (constr, stack) = s2
    match tacred_match_eval_ref_value(env, sigma, constr, stack) {
      Some(c) =>
        match @engine.kind(sigma, @engine.decompose_lambda_e(sigma, c).1) {
          CoFix(_) | Fix(_) => return @engine.applist(s2.0, s2.1)
          Proj(p, _, _) if (match @engine.kind(sigma, constr) {
              Const(c2, _) => env.projection_repr_constant(p.repr) == c2
              _ => false
            }) => {
            let npars = p.npars()
            if stack.length() <= npars {
              // Do not show the eta-expanded form
              return @engine.applist(s2.0, s2.1)
            } else {
              s = (c, stack)
            }
          }
          _ => s = (c, stack)
        }
      None => return @engine.applist(s2.0, s2.1)
    }
  }
  abort("unreachable")
}

///|
/// [hnf_constr0]: variant of [hnf_constr] that does not perform nf-βι.
pub fn hnf_constr0(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  tacred_whd_simpl_orelse_delta_but_fix(env, sigma, (c, @list.List([])))
}

///|
/// [hnf_constr]: like [whd_simpl] but force delta-reduction of constants
/// that do not immediately hide a non reducible fix or cofix.
pub fn hnf_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let c = tacred_whd_simpl_orelse_delta_but_fix(env, sigma, (c, @list.List([])))
  clos_norm_flags(@kernel.red_betaiota, env, sigma, c)
}

///|
/// [whd_simpl_with_reds]
fn tacred_whd_simpl_with_reds(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let (hd, args) = tacred_whd_simpl_stack(
    infos,
    env,
    sigma,
    (c, @list.List([])),
  )
  @engine.applist(hd, args)
}

///|
/// [whd_simpl]: Simpl only at the head.
pub fn whd_simpl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> @kernel.Constr raise {
  let infos = tacred_make_simpl_infos(tacred_make_simpl_reds(env))
  tacred_whd_simpl_with_reds(infos, env, sigma, x)
}

///|
/// [simpl]: the "simpl" reduction tactic.
pub fn simpl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let infos = tacred_make_simpl_infos(tacred_make_simpl_reds(env))
  let push : (@kernel.RelDecl, @kernel.Env) -> @kernel.Env raise = (d, env) => {
    @engine.push_rel(d, env)
  }
  fn strongrec(env : @kernel.Env, t : @kernel.Constr) -> @kernel.Constr raise {
    // (not in upstream: deep applications by a loop)
    let node = (t : @kernel.Constr) => {
      @engine.map_constr_with_full_binders(env, sigma, push, strongrec, env, t)
    }
    let t = @engine.kind(
      sigma,
      tacred_whd_simpl_with_reds(infos, env, sigma, t),
    )
    match t {
      App(_) =>
        @kernel.map_app_spine_pre(
          t,
          t => {
            @engine.kind(
              sigma,
              tacred_whd_simpl_with_reds(infos, env, sigma, t),
            )
          },
          t => strongrec(env, t),
          node,
        )
      _ => node(t)
    }
  }

  strongrec(env, c)
}

// Reduction at specific subterms --------------------------------------------

///|
/// [matches_head]
fn tacred_matches_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ConstrPattern,
  t : @kernel.Constr,
) -> PatvarMap raise {
  let (t, l) = @engine.decompose_app_e(sigma, t)
  match (@engine.kind(sigma, t), l.is_empty()) {
    (Proj(p, _, _), _) =>
      matches(
        env,
        sigma,
        c,
        @engine.mk_const_u(
          env.projection_repr_constant(p.repr),
          @engine.EInstance::empty(),
        ),
      )
    (_, false) => matches(env, sigma, c, t)
    _ => raise PatternMatchingFailure
  }
}

///|
/// [change_map_constr_with_binders_left_to_right]: specific function to
/// handle projections: it ignores what happens on the parameters. This is
/// a temporary fix while rewrite etc... are not up to equivalence of the
/// projection and its eta expanded form (FIXME upstream).
fn tacred_change_map_constr_with_binders_left_to_right(
  changed : Ref[Bool],
  g : (@kernel.RelDecl, (@kernel.Env, ConstrPattern)) -> (
    @kernel.Env,
    ConstrPattern,
  ) raise,
  f : ((@kernel.Env, ConstrPattern), @kernel.Constr) -> @kernel.Constr raise,
  acc : (@kernel.Env, ConstrPattern),
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let env = acc.0
  match @engine.kind(sigma, c) {
    Proj(p, r, v) => {
      // Treat specially for partial applications
      let t = expand_projection(env, sigma, p, v, @list.List([]))
      let (hdf, al) = @engine.dest_app(sigma, t)
      let n = al.length()
      let a = al[n - 1]
      let app = @engine.mk_app_e(hdf, al[0:n - 1].to_owned())
      let app2 = f(acc, app)
      let a2 = f(acc, a)
      let (hdf2, _) = @engine.decompose_app_e(sigma, app2)
      if physical_equal(hdf2, hdf) {
        // Still the same projection, we ignore the change in parameters
        @engine.mk_proj(p, r, a2)
      } else {
        changed.val = true
        @engine.mk_app_e(app2, [a2])
      }
    }
    _ => @engine.map_constr_with_binders_left_to_right(env, sigma, g, f, acc, c)
  }
}

///|
/// The state of [e_contextually].
priv struct TacredContextState {
  byhead : Bool
  sigma : @engine.EvarMap
  f : (PatvarMap) -> ChangeFunction
  mut count : OccurrencesCount
  mut evd : @engine.EvarMap
  changed : Ref[Bool]
}

///|
/// [traverse] of [e_contextually]
fn tacred_ctx_traverse(
  st : TacredContextState,
  nested : Int32?,
  envc : (@kernel.Env, ConstrPattern),
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  if occurrences_done(st.count) {
    // Shortcut
    return t
  }
  let (env, c) = envc
  try {
    let subst = if st.byhead {
      tacred_matches_head(env, st.sigma, c, t)
    } else {
      matches(env, st.sigma, c, t)
    }
    let (ok, count2) = update_occurrence_counter(st.count)
    st.count = count2
    if ok {
      if nested is Some(n) {
        @lib.user_err(
          @lib.str("The subterm at occurrence ") +
          @lib.int(n) +
          @lib.str(" overlaps with the subterm at occurrence ") +
          @lib.int(current_occurrence(st.count)) +
          @lib.str("."),
        )
      }
      // Skip inner occurrences for stable counting of occurrences
      if more_specific_occurrences(st.count) {
        ignore(
          tacred_ctx_traverse_below(
            st,
            Some(current_occurrence(st.count)),
            envc,
            t,
          ),
        )
      }
      match (st.f)(subst)(env, st.evd, t) {
        NoChange => t
        Changed((evm, t)) => {
          st.changed.val = true
          st.evd = evm
          t
        }
      }
    } else {
      tacred_ctx_traverse_below(st, nested, envc, t)
    }
  } catch {
    PatternMatchingFailure => tacred_ctx_traverse_below(st, nested, envc, t)
    e => raise e
  }
}

///|
/// [traverse_below] of [e_contextually]
fn tacred_ctx_traverse_below(
  st : TacredContextState,
  nested : Int32?,
  envc : (@kernel.Env, ConstrPattern),
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  // when byhead, find other occurrences without matching again partial
  // application with same head
  match @engine.kind(st.evd, t) {
    App(f, l) if st.byhead => {
      let l2 = []
      for a in l {
        l2.push(tacred_ctx_traverse(st, nested, envc, a))
      }
      @engine.mk_app_e(f, l2)
    }
    Proj(p, r, c) if st.byhead =>
      @engine.mk_proj(p, r, tacred_ctx_traverse(st, nested, envc, c))
    _ =>
      tacred_change_map_constr_with_binders_left_to_right(
        st.changed,
        (d, envc) => (@engine.push_rel(d, envc.0), lift_pattern(1, envc.1)),
        (envc, t) => tacred_ctx_traverse(st, nested, envc, t),
        envc,
        st.sigma,
        t,
      )
  }
}

///|
/// [e_contextually byhead (occs, c) f]
pub fn e_contextually(
  byhead : Bool,
  occs_c : (Occurrences, ConstrPattern),
  f : (PatvarMap) -> ChangeFunction,
) -> ChangeFunction {
  let (occs, c) = occs_c
  (env, sigma, t) => {
    let st : TacredContextState = {
      byhead,
      sigma,
      f,
      count: initialize_occurrence_counter(occs),
      // FIXME (upstream): we do suspicious things with this evarmap
      evd: sigma,
      changed: { val: false, },
    }
    let t2 = tacred_ctx_traverse(st, None, (env, c), t)
    check_used_occurrences(st.count)
    if st.changed.val {
      Changed((st.evd, t2))
    } else {
      NoChange
    }
  }
}

///|
/// [contextually byhead occs f]
pub fn contextually(
  byhead : Bool,
  occs : (Occurrences, ConstrPattern),
  f : (PatvarMap) -> (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @kernel.Constr raise,
) -> (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @kernel.Constr raise {
  let f2 = (subst : PatvarMap) => {
    let g : ChangeFunction = (env, sigma, t) => {
      Changed((sigma, f(subst)(env, sigma, t)))
    }
    g
  }
  (env, sigma, t) => {
    match e_contextually(byhead, occs, f2)(env, sigma, t) {
      Changed((_, t)) => t
      NoChange => t
    }
  }
}

// Linear bindings (following pretty-printer) of the value of name in c.
// n is the number of the next occurrence of name. ol is the occurrence
// list to find.

///|
/// [match_value_constr_evaluable_ref]
fn tacred_match_value_constr_evaluable_ref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  evref : EvaluableRef,
) -> (() -> @kernel.Constr raise)? {
  match (@engine.kind(sigma, c), evref) {
    (Const(c, u), EvalConstRef(c2)) if c == c2 =>
      Some(() => @engine.constant_value_in(env, sigma, (c, u)))
    (Proj(p, r, c), EvalProjectionRef(p2)) if p.repr == p2 =>
      Some(() => @engine.mk_proj(p.unfold(), r, c))
    (Var(id), EvalVarRef(id2)) if id == id2 =>
      Some(() => {
        match @engine.lookup_named(id, env) {
          Some(d) =>
            match d.get_value() {
              Some(v) => v
              None => abort("Option.get")
            }
          None => raise @library.NotFound
        }
      })
    _ => None
  }
}

///|
/// [substlin]
fn tacred_substlin(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evalref : EvaluableRef,
  occs : Occurrences,
  c : @kernel.Constr,
) -> (Int32, @kernel.Constr) raise {
  let count : Ref[OccurrencesCount] = {
    val: initialize_occurrence_counter(occs),
  }
  let unit_binder : (@kernel.RelDecl, Unit) -> Unit raise = (_, _) => ()
  fn substrec(u : Unit, c : @kernel.Constr) -> @kernel.Constr raise {
    if occurrences_done(count.val) {
      c
    } else {
      match tacred_match_value_constr_evaluable_ref(env, sigma, c, evalref) {
        Some(v) => {
          let (ok, count2) = update_occurrence_counter(count.val)
          count.val = count2
          if ok {
            v()
          } else {
            c
          }
        }
        None =>
          @engine.map_constr_with_binders_left_to_right(
            env, sigma, unit_binder, substrec, u, c,
          )
      }
    }
  }

  let t2 = substrec((), c)
  check_used_occurrences(count.val)
  (current_occurrence(count.val), t2)
}

///|
/// [Projection.Repr.to_string]
fn tacred_proj_repr_to_string(p : @kernel.ProjRepr) -> String {
  "\{p.ind.mind.to_string()}.\{p.ind.idx}.(\{p.arg})"
}

///|
/// [string_of_evaluable_ref]
fn tacred_string_of_evaluable_ref(
  env : @kernel.Env,
  e : EvaluableRef,
) -> String raise {
  match e {
    EvalVarRef(id) => id
    EvalConstRef(kn) =>
      @library.string_of_qualid(
        @library.Nametab::shortest_qualid_of_global(
          @engine.vars_of_env(env),
          ConstRef(kn),
        ),
      )
    EvalProjectionRef(p) => tacred_proj_repr_to_string(p)
  }
}

///|
/// [unfold_side_flags]: removing fZETA for finer behaviour would break
/// many developments.
let tacred_unfold_side_flags : Array[@kernel.RedKind] = [
  @kernel.fBETA, @kernel.fMATCH, @kernel.fFIX, @kernel.fCOFIX, @kernel.fZETA,
]

///|
/// [unfold_side_red]
let tacred_unfold_side_red : @kernel.Reds = @kernel.mkflags(
  tacred_unfold_side_flags,
)

///|
/// [unfold_red]
fn tacred_unfold_red(env : @kernel.Env, kn : EvaluableRef) -> @kernel.Reds {
  let flags = [@kernel.fDELTA, ..tacred_unfold_side_flags]
  let flags = match kn {
    EvalVarRef(id) => [@kernel.RedKind::VAR(id), ..flags]
    EvalConstRef(sp) =>
      match PrimitiveProjections::find_opt(sp) {
        None => [@kernel.RedKind::CONST(sp), ..flags]
        Some(p) =>
          [@kernel.RedKind::CONST(sp), @kernel.RedKind::PROJ(p), ..flags]
      }
    EvalProjectionRef(p) =>
      [
        @kernel.RedKind::PROJ(p),
        @kernel.RedKind::CONST(env.projection_repr_constant(p)),
        ..flags,
      ]
  }
  @kernel.mkflags(flags)
}

///|
/// [unfold]
fn tacred_unfold(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  name : EvaluableRef,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  if is_evaluable(env, sigma, name) {
    clos_norm_flags(tacred_unfold_red(env, name), env, sigma, c)
  } else {
    @lib.user_err(
      @lib.str(tacred_string_of_evaluable_ref(env, name) + " is opaque."),
    )
  }
}

///|
/// [unfoldoccs]: unfolds the constant name in a term c following a list of
/// occurrences occl. If occ_list is empty, unfold all occurrences.
/// Performs a betaiota reduction after unfolding.
fn tacred_unfoldoccs(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  occname : (Occurrences, EvaluableRef),
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let (occs, name) = occname
  match occs {
    NoOccurrences => c
    AllOccurrences => tacred_unfold(env, sigma, name, c)
    OnlyOccurrences(_) | AllOccurrencesBut(_) | AtLeastOneOccurrence => {
      match name {
        EvalConstRef(cst) if !tacred_evaluable_constant(env, sigma, cst) =>
          @lib.user_err(
            @lib.str(tacred_string_of_evaluable_ref(env, name) + " is opaque."),
          )
        EvalVarRef(id) if !env.evaluable_named(id) =>
          @lib.user_err(
            @lib.str(tacred_string_of_evaluable_ref(env, name) + " is opaque."),
          )
        EvalConstRef(_) | EvalVarRef(_) | EvalProjectionRef(_) => ()
      }
      let (occ, uc) = tacred_substlin(env, sigma, name, occs, c)
      if occ == 0 {
        @lib.user_err(
          @lib.str(
            tacred_string_of_evaluable_ref(env, name) + " does not occur.",
          ),
        )
      }
      nf_betaiotazeta(env, sigma, uc)
    }
  }
}

///|
/// [unfoldn loccname env sigma c]: the Unfold reduction tactic.
pub fn unfoldn(
  loccname : @list.List[(Occurrences, EvaluableRef)],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let mut c = c
  for occname in loccname {
    c = tacred_unfoldoccs(env, sigma, occname, c)
  }
  c
}

///|
/// [fold_one_com]: re-folding constants tactics: refold com in term c.
fn tacred_fold_one_com(
  com : @kernel.Constr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let rcom = match red_product(env, sigma, com) {
    None => @lib.user_err(@lib.str("No head constant to reduce."))
    Some(c) => c
  }
  // Reason first on the beta-iota-zeta normal form of the constant as
  // unfold produces it, so that the "unfold f; fold f" configuration works
  // to refold fix expressions
  let a = @engine.subst_term(
    sigma,
    clos_norm_flags(tacred_unfold_side_red, env, sigma, rcom),
    c,
  )
  if !@engine.eq_constr_e(sigma, a, c) {
    @engine.Vars::subst1(com, a)
  } else {
    // Then reason on the non beta-iota-zeta form for compatibility - even
    // if it is probably a useless configuration
    let a = @engine.subst_term(sigma, rcom, c)
    @engine.Vars::subst1(com, a)
  }
}

///|
/// [fold_commands cl env sigma c]: Fold.
pub fn fold_commands(
  cl : @list.List[@kernel.Constr],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  // List.fold_right (fun com c -> fold_one_com com env sigma c) (List.rev cl) c
  let mut c = c
  for com in cl {
    c = tacred_fold_one_com(com, env, sigma, c)
  }
  c
}

// Call by value reduction functions -----------------------------------------

///|
/// [cbv_norm_flags flags ~strong env sigma t]: call by value strategy
/// (uses Closures).
pub fn cbv_norm_flags(
  flags : @kernel.Reds,
  strong~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  cbv_norm(create_cbv_infos(flags, strong~, env, sigma), t)
}

///|
/// [cbv_beta]
pub fn cbv_beta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  cbv_norm_flags(@kernel.red_beta, strong=true, env, sigma, t)
}

///|
/// [cbv_betaiota]
pub fn cbv_betaiota(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  cbv_norm_flags(@kernel.red_betaiota, strong=true, env, sigma, t)
}

///|
/// [cbv_betadeltaiota]
pub fn cbv_betadeltaiota(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  cbv_norm_flags(@kernel.red_all, strong=true, env, sigma, t)
}

///|
/// [whd_compute] (= [whd_cbv_betadeltaiota])
pub fn whd_compute(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  cbv_norm_flags(@kernel.red_all, strong=false, env, sigma, t)
}

///|
/// [compute] (= [cbv_betadeltaiota])
pub fn compute(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  cbv_betadeltaiota(env, sigma, t)
}

// Pattern -------------------------------------------------------------------

///|
/// [abstract_scheme]: gives [na:ta]c' such that c converts to
/// ([na:ta]c' a), abstracting only the specified occurrences.
fn tacred_abstract_scheme(
  env : @kernel.Env,
  la : (Occurrences, @kernel.Constr),
  cs : (@kernel.Constr, @engine.EvarMap),
) -> (@kernel.Constr, @engine.EvarMap) raise {
  let (locc, a) = la
  let (c, sigma) = cs
  let ta = get_type_of(env, sigma, a)
  let r = relevance_of_term(env, sigma, a)
  let (sigma, ta) = evarsolve_refresh_universes(
    onlyalg=true,
    Some(false),
    env,
    sigma,
    ta,
  )
  let na = @engine.named_hd(env, sigma, ta, Anonymous)
  let na : @kernel.BinderAnnot = { name: na, relevance: r, }
  if @engine.occur_meta(sigma, ta) {
    @lib.user_err(@lib.str("Cannot find a type for the generalisation."))
  }
  if @engine.occur_meta(sigma, a) {
    (@engine.mk_lambda(na, ta, c), sigma)
  } else {
    let (c2, sigma) = subst_closed_term_occ(env, sigma, AtOccs(locc), a, c)
    (@engine.mk_lambda(na, ta, c2), sigma)
  }
}

///|
/// [pattern_occs loccs_trm]: Pattern.
pub fn pattern_occs(
  loccs_trm : @list.List[(Occurrences, @kernel.Constr)],
) -> ChangeFunction {
  (env, sigma, c) => {
    // List.fold_right (abstract_scheme env) loccs_trm (c, sigma)
    let mut acc = (c, sigma)
    for la in loccs_trm.rev() {
      acc = tacred_abstract_scheme(env, la, acc)
    }
    let (abstr_trm, sigma) = acc
    try type_of(env, sigma, abstr_trm) catch {
      @kernel.TypeError(env2, t) =>
        raise ReductionTacticError(
          InvalidAbstraction(env, sigma, abstr_trm, (env2, t)),
        )
      e => raise e
    } noraise {
      (sigma, _) =>
        // TODO (upstream): fast path
        Changed((sigma, @engine.applist(abstr_trm, loccs_trm.map(p => p.1))))
    }
  }
}

// Used in several tactics ---------------------------------------------------

///|
/// [check_privacy env ind]: errors if the inductive is not allowed for
/// pattern-matching.
pub fn check_privacy(env : @kernel.Env, ind : @kernel.Inductive) -> Unit raise {
  let spec = @kernel.lookup_mind_specif(env, ind)
  if @kernel.is_private(spec) {
    @lib.user_err(@lib.str("case analysis on a private type is not allowed."))
  }
}

///|
/// [reduce_to_ind_gen]: put t as t'=(x1:A1)..(xn:An)B with B an inductive
/// definition of name name; return name, B and t'.
fn tacred_reduce_to_ind_gen(
  allow_product : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance)?, @kernel.Constr) raise {
  fn elimrec(
    env : @kernel.Env,
    t : @kernel.Constr,
    l : @list.List[@kernel.RelDecl],
  ) -> ((@kernel.Inductive, @kernel.Instance)?, @kernel.Constr) raise {
    let t = hnf_constr0(env, sigma, t)
    match @engine.kind(sigma, @engine.decompose_app_e(sigma, t).0) {
      Ind(ind, u) => {
        let t = nf_betaiota(env, sigma, t)
        check_privacy(env, ind)
        (Some((ind, u)), @engine.it_mk_prod_or_letin_e(t, { decls: l, }))
      }
      Prod(n, ty, t2) =>
        if allow_product {
          let ty = nf_betaiota(env, sigma, ty)
          elimrec(
            @engine.push_rel(LocalAssum(n, ty), env),
            t2,
            l.prepend(LocalAssum(n, ty)),
          )
        } else {
          (None, @engine.it_mk_prod_or_letin_e(t, { decls: l, }))
        }
      _ => {
        // Last chance: we allow to bypass the Opaque flag (as it was
        // partially the case between V5.10 and V8.1
        let t2 = whd_all(env, sigma, t)
        match @engine.kind(sigma, @engine.decompose_app_e(sigma, t2).0) {
          Ind(ind, u) => {
            check_privacy(env, ind)
            (Some((ind, u)), @engine.it_mk_prod_or_letin_e(t2, { decls: l, }))
          }
          _ => (None, @engine.it_mk_prod_or_letin_e(t, { decls: l, }))
        }
      }
    }
  }

  elimrec(env, t, @list.List([]))
}

///|
/// [reduce_to_quantified_ind env sigma t]: puts [t] in the form
/// [t'=(x1:A1)..(xn:An)(I args)] with [I] an inductive definition; returns
/// [I] and [t'] or fails with a user error.
pub fn reduce_to_quantified_ind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @kernel.Constr) raise {
  match tacred_reduce_to_ind_gen(true, env, sigma, c) {
    (None, _) => @lib.user_err(@lib.str("Not an inductive definition."))
    (Some(i), t) => (i, t)
  }
}

///|
/// [reduce_to_atomic_ind env sigma t]: puts [t] in the form [t'=(I args)]
/// with [I] an inductive definition; returns [I] and [t'] or fails with a
/// user error.
pub fn reduce_to_atomic_ind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @kernel.Constr) raise {
  match tacred_reduce_to_ind_gen(false, env, sigma, c) {
    (None, _) => @lib.user_err(@lib.str("Not an inductive definition."))
    (Some(i), t) => (i, t)
  }
}

///|
/// [eval_to_quantified_ind]: same as [reduce_to_quantified_ind] but more
/// efficient because it does not return the normalized type.
pub fn eval_to_quantified_ind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Inductive, @kernel.Instance) raise {
  let mut env = env
  let mut t = t
  while true {
    let t1 = hnf_constr0(env, sigma, t)
    match @engine.kind(sigma, @engine.decompose_app_e(sigma, t1).0) {
      Ind(ind, u) => {
        check_privacy(env, ind)
        return (ind, u)
      }
      Prod(n, ty, t2) => {
        env = @engine.push_rel(LocalAssum(n, ty), env)
        t = t2
      }
      _ => {
        // Last chance: we allow to bypass the Opaque flag (as it was
        // partially the case between V5.10 and V8.1
        let t2 = whd_all(env, sigma, t1)
        match @engine.kind(sigma, @engine.decompose_app_e(sigma, t2).0) {
          Ind(ind, u) => {
            check_privacy(env, ind)
            return (ind, u)
          }
          _ =>
            // NB We print t not t' in the error
            raise NotInductive(env, sigma, t1)
        }
      }
    }
  }
  abort("unreachable")
}

///|
/// [find_hnf_rectype]
pub fn find_hnf_rectype(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr]) raise {
  let (ind, t) = reduce_to_atomic_ind(env, sigma, t)
  (ind, @engine.decompose_app_list(sigma, t).1)
}

///|
/// [one_step_reduce]: reduce the weak-head redex
/// [beta,iota/fix/cofix[all],cast,zeta,simpl/delta] or raise
/// [NotStepReducible] if not a weak-head redex.
fn tacred_one_step_reduce(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let infos = tacred_make_simpl_infos(
    (
      ReductionBehaviourDb::empty(),
      @kernel.red_betadeltazeta,
      @kernel.red_betadeltazeta,
    ),
  )
  fn redrec(
    x : @kernel.Constr,
    stack : @list.List[@kernel.Constr],
  ) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
    match @engine.kind(sigma, x) {
      Lambda(_, _, c) =>
        match stack {
          Empty => raise TacredNotStepReducible
          More(a, tail=rest) => (@engine.Vars::subst1(a, c), rest)
        }
      App(f, cl) => redrec(f, @list.List(cl).concat(stack))
      LetIn(_, f, _, cl) => (@engine.Vars::subst1(f, cl), stack)
      Cast(c, _, _) => redrec(c, stack)
      Case(ci, u, pms, p, iv, c, lf) =>
        match tacred_reduce_case(infos, env, sigma, ci, u, pms, p, iv, c, lf) {
          Reduced(c) => (c, stack)
          NotReducible => raise TacredNotStepReducible
        }
      Fix(fix) =>
        match tacred_reduce_fix(infos, env, sigma, None, fix, stack) {
          Reduced(s) => s
          NotReducible => raise TacredNotStepReducible
        }
      // Why not treating Proj? (upstream)
      _ =>
        if tacred_is_eval_ref(env, sigma, x) {
          let (ref_, u) = tacred_dest_eval_ref_u(sigma, x)
          match tacred_red_elim_const(infos, env, sigma, ref_, u, stack) {
            Reduced((c, _)) => c
            NotReducible =>
              match
                tacred_reference_opt_value(
                  infos.constant_body_cache,
                  env,
                  sigma,
                  ref_,
                  u,
                ) {
                Some(d) => (d, stack)
                None => raise TacredNotStepReducible
              }
          }
        } else {
          raise TacredNotStepReducible
        }
    }
  }

  let (hd, args) = redrec(c, @list.List([]))
  @engine.applist(hd, args)
}

///|
/// [error_cannot_recognize]
fn[A] tacred_error_cannot_recognize(r : @kernel.GlobRef) -> A raise {
  @lib.user_err(
    @lib.str("Cannot recognize a statement based on ") +
    @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), r) +
    @lib.str("."),
  )
}

///|
/// [reduce_to_ref_gen]
fn tacred_reduce_to_ref_gen(
  allow_failure : Bool,
  allow_product : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.GlobRef,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  match r {
    IndRef(mind2) => {
      let (i, t) = tacred_reduce_to_ind_gen(allow_product, env, sigma, t)
      if allow_failure {
        t
      } else {
        match i {
          Some((mind, _)) if mind == mind2 => t
          _ => tacred_error_cannot_recognize(r)
        }
      }
    }
    _ => {
      // lazily reduces to match the head of [t] with the expected [ref]
      fn elimrec(
        env : @kernel.Env,
        t : @kernel.Constr,
        l : @list.List[@kernel.RelDecl],
      ) -> @kernel.Constr raise {
        let (c, _) = @engine.decompose_app_e(sigma, t)
        match @engine.kind(sigma, c) {
          Prod(n, ty, t2) =>
            if allow_product {
              elimrec(
                @engine.push_rel(LocalAssum(n, ty), env),
                t2,
                l.prepend(LocalAssum(n, ty)),
              )
            } else if allow_failure {
              @engine.it_mk_prod_or_letin_e(t, { decls: l, })
            } else {
              tacred_error_cannot_recognize(r)
            }
          _ =>
            if @engine.is_ref_x(env, sigma, r, c) {
              @engine.it_mk_prod_or_letin_e(t, { decls: l, })
            } else {
              try {
                let t2 = nf_betaiota(
                  env,
                  sigma,
                  tacred_one_step_reduce(env, sigma, t),
                )
                elimrec(env, t2, l)
              } catch {
                TacredNotStepReducible =>
                  if allow_failure {
                    @engine.it_mk_prod_or_letin_e(t, { decls: l, })
                  } else {
                    tacred_error_cannot_recognize(r)
                  }
                e => raise e
              }
            }
        }
      }

      elimrec(env, t, @list.List([]))
    }
  }
}

///|
/// [reduce_to_quantified_ref ?allow_failure env sigma ref t]: try to put
/// [t] in the form [t'=(x1:A1)..(xn:An)(ref args)]. When this is not
/// possible, if [allow_failure] is specified, [t] is unfolded until the
/// point where this impossibility is plainly visible. Otherwise, it fails
/// with user error.
pub fn reduce_to_quantified_ref(
  allow_failure~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.GlobRef,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  tacred_reduce_to_ref_gen(allow_failure, true, env, sigma, r, t)
}

///|
/// [reduce_to_atomic_ref ?allow_failure env sigma ref t]
pub fn reduce_to_atomic_ref(
  allow_failure~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.GlobRef,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  tacred_reduce_to_ref_gen(allow_failure, false, env, sigma, r, t)
}
