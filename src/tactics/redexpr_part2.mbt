// Port of tactics/redexpr.ml (part 2): the [Intern] and [Interp]
// submodules (namespaces [RedexprIntern] and [RedexprInterp]) and
// [interp_redexp_no_ltac].
//
// Deviations:
// * [Intern.intern_env] is [RedexprInternEnv[C, R, P]]; its closure
//   [global_ref : ?short:lident -> Evaluable.t -> 'ref] takes the optional
//   short name positionally ([@lib.CAst[String]?]). The interning closures
//   raise.
// * [Interp.interp_env] is [RedexprInterpEnv[C, E, P]]: the phantom type
//   parameter ['usr] of OCaml is dropped, so [without_ltac] is the function
//   [RedexprInterp::without_ltac()] (a [let] cannot be generic).
// * [Not_found] of [Global.lookup_named] / [Smartlocate.locate_global_with_alias]
//   is [@library.NotFound]; it is caught exactly where OCaml catches it.
//   [Dumpglob.add_glob] may raise [NotFound] too (uncaught, as in OCaml).
// * OCaml evaluates constructor and tuple arguments right to left: the
//   occurrence clause of [Simpl] is interned / interpreted before the flags,
//   and the reference of an [Unfold] item before its occurrences.
//   [Evd.Monad.List.map_right] interprets the [Pattern] items from the last
//   one.

///|
/// [Intern.intern_env]
pub(all) struct RedexprInternEnv[C, R, P] {
  strict_check : Bool
  local_ref : (@library.Qualid) -> R? raise
  global_ref : (@lib.CAst[String]?, @pretyping.EvaluableRef) -> R raise
  intern_constr : (@interp.ConstrExpr) -> C raise
  ltac_sign : @interp.LtacSign
  intern_pattern : (@interp.ConstrExpr) -> P raise
  pattern_of_glob : (@pretyping.GlobConstr) -> P raise
}

///|
/// Namespace of OCaml's [Redexpr.Intern].
pub enum RedexprIntern {}

///|
/// [evalref_of_globref ?loc r]
fn redexpr_evalref_of_globref(
  loc? : @lib.Loc,
  r : @kernel.GlobRef,
) -> @pretyping.EvaluableRef raise {
  // only dump section variables not proof context variables
  // (broken if variables got renamed)
  let is_proof_variable = match r {
    VarRef(x) =>
      try {
        ignore(@library.Global::lookup_named(x))
        false
      } catch {
        @library.NotFound => true
      }
    _ => false
  }
  if !is_proof_variable {
    @interp.add_glob(loc?, r)
  }
  @pretyping.evaluable_of_global_reference(loc?, r)
}

///|
/// [intern_global_reference ist qid]
fn[C, R, P] redexpr_intern_global_reference(
  ist : RedexprInternEnv[C, R, P],
  qid : @library.Qualid,
) -> R raise {
  match (ist.local_ref)(qid) {
    Some(v) => v
    None => {
      let r = @interp.locate_global_with_alias(head=true, qid) catch {
        @library.NotFound =>
          if !ist.strict_check && @library.qualid_is_ident(qid) {
            let id = @library.qualid_basename(qid)
            VarRef(id)
          } else {
            @library.Nametab::error_global_not_found(qid)
          }
        e => raise e
      }
      let short = if @library.qualid_is_ident(qid) && !ist.strict_check {
        Some(@lib.CAst::make(@library.qualid_basename(qid), loc?=qid.loc))
      } else {
        None
      }
      let r = redexpr_evalref_of_globref(loc?=qid.loc, r)
      (ist.global_ref)(short, r)
    }
  }
}

///|
/// [intern_evaluable ist r]
fn[C, R, P] redexpr_intern_evaluable(
  ist : RedexprInternEnv[C, R, P],
  r : @interp.OrByNotation[@library.Qualid],
) -> R raise {
  match r.v {
    AN(qid) => redexpr_intern_global_reference(ist, qid)
    ByNotation((ntn, sc)) => {
      let loc = r.loc
      let check = (r : @kernel.GlobRef) => r is (ConstRef(_) | VarRef(_))
      let r = @interp.interp_notation_as_global_reference(
        loc?,
        head=true,
        check,
        ntn,
        sc,
      )
      let r = redexpr_evalref_of_globref(loc?, r)
      (ist.global_ref)(None, r)
    }
  }
}

///|
/// [interp_ref r] of [intern_typed_pattern_or_ref_with_occurrences]
fn[C, R, P] redexpr_intern_interp_ref(
  ist : RedexprInternEnv[C, R, P],
  r : @interp.OrByNotation[@library.Qualid],
) -> @clib.Union[R, P] raise {
  Inl(redexpr_intern_evaluable(ist, r)) catch {
    e => {
      if !@lib.CErrors::noncritical(e) {
        raise e
      }
      // Compatibility. In practice, this means that the code above is
      // useless. Still the idea of having either an evaluable ref or a
      // pattern seems interesting, with "head" reduction in case of an
      // evaluable ref, and "strong" reduction in the subterm matched when
      // a pattern
      let r = match r.v {
        AN(r) => r
        _ =>
          @library.qualid_of_path(
            loc?=r.loc,
            @library.Nametab::path_of_global(@interp.smart_global(r)),
          )
      }
      let loc = r.loc
      let c = @interp.interp_reference(ist.ltac_sign, r)
      match c.get() {
        GRef(r, None) => {
          let r = redexpr_evalref_of_globref(loc?, r)
          Inl((ist.global_ref)(None, r))
        }
        GVar(id) => {
          let r = redexpr_evalref_of_globref(VarRef(id))
          Inl((ist.global_ref)(None, r))
        }
        _ => Inr((ist.pattern_of_glob)(c))
      }
    }
  }
}

///|
/// [intern_typed_pattern_or_ref_with_occurrences ist (l, p)]
fn[C, R, P, O] redexpr_intern_typed_pattern_or_ref_with_occurrences(
  ist : RedexprInternEnv[C, R, P],
  lp : (O, @clib.Union[RCst, RPat]),
) -> (O, @clib.Union[R, P]) raise {
  let (l, p) = lp
  let p = match p {
    Inl(r) => redexpr_intern_interp_ref(ist, r)
    Inr({ v: CAppExpl((r, None), Empty), .. }) =>
      // We interpret similarly @ref and ref
      redexpr_intern_interp_ref(ist, @lib.CAst::make(AN(r)))
    Inr(c) => Inr((ist.intern_pattern)(c))
  }
  (l, p)
}

///|
/// [intern_flag ist red]
fn[C, R, P] redexpr_intern_flag(
  ist : RedexprInternEnv[C, R, P],
  red : GlobRedFlag[RCst],
) -> GlobRedFlag[R] raise {
  {
    r_strength: red.r_strength,
    r_beta: red.r_beta,
    r_match: red.r_match,
    r_fix: red.r_fix,
    r_cofix: red.r_cofix,
    r_zeta: red.r_zeta,
    r_delta: red.r_delta,
    r_const: red.r_const.map(r => redexpr_intern_evaluable(ist, r)),
  }
}

///|
/// [Intern.intern_red_expr ist e]
pub fn[C, R, P] RedexprIntern::intern_red_expr(
  ist : RedexprInternEnv[C, R, P],
  e : RawRedExpr,
) -> RedExprGen[
  C,
  R,
  P,
  @pretyping.OrVar[Int32],
  UserRedExpr[@pretyping.GLevel],
] raise {
  match e {
    Unfold(l) => Unfold(l.map(x => (x.0, redexpr_intern_evaluable(ist, x.1))))
    Fold(l) => Fold(l.map(c => (ist.intern_constr)(c)))
    Cbv(f) => Cbv(redexpr_intern_flag(ist, f))
    Cbn(f) => Cbn(redexpr_intern_flag(ist, f))
    Lazy(f) => Lazy(redexpr_intern_flag(ist, f))
    Pattern(l) => Pattern(l.map(x => (x.0, (ist.intern_constr)(x.1))))
    Simpl(f, o) => {
      let o = match o {
        None => None
        Some(x) =>
          Some(redexpr_intern_typed_pattern_or_ref_with_occurrences(ist, x))
      }
      Simpl(redexpr_intern_flag(ist, f), o)
    }
    CbvVm(o) =>
      CbvVm(
        match o {
          None => None
          Some(x) =>
            Some(redexpr_intern_typed_pattern_or_ref_with_occurrences(ist, x))
        },
      )
    CbvNative(o) =>
      CbvNative(
        match o {
          None => None
          Some(x) =>
            Some(redexpr_intern_typed_pattern_or_ref_with_occurrences(ist, x))
        },
      )
    Red => Red
    Hnf => Hnf
    ExtraRedExpr(s) => ExtraRedExpr(s)
    UserRed(usr) => UserRed(redexpr_intern_user_red_expr(ist.ltac_sign, usr))
  }
}

///|
/// [Intern.intern_constr env c]
fn redexpr_intern_constr(
  env : @kernel.Env,
  c : @interp.ConstrExpr,
) -> @pretyping.GlobConstr raise {
  @interp.intern_gen(
    WithoutTypeConstraint,
    strict_check=true,
    env,
    @engine.EvarMap::from_env(env),
    c,
  )
}

///|
/// [Intern.intern_pattern env c]
fn redexpr_intern_pattern(
  env : @kernel.Env,
  c : @interp.ConstrExpr,
) -> @pretyping.GlobConstr raise {
  @interp.intern_gen(
    WithoutTypeConstraint,
    strict_check=true,
    pattern_mode=true,
    env,
    @engine.EvarMap::from_env(env),
    c,
  )
}

///|
/// [Intern.from_env env]
pub fn RedexprIntern::from_env(
  env : @kernel.Env,
) -> RedexprInternEnv[
  @pretyping.GlobConstr,
  @pretyping.EvaluableRef,
  @pretyping.GlobConstr,
] {
  {
    strict_check: true,
    local_ref: _ => None,
    global_ref: (_, r) => r,
    intern_constr: c => redexpr_intern_constr(env, c),
    ltac_sign: @interp.empty_ltac_sign,
    pattern_of_glob: c => c,
    intern_pattern: c => redexpr_intern_pattern(env, c),
  }
}

// Interp ----------------------------------------------------------------------

///|
/// [Interp.interp_env]
pub(all) struct RedexprInterpEnv[C, E, P] {
  interp_occurrence_var : (@lib.CAst[String]) -> @list.List[Int32] raise
  interp_constr : (@kernel.Env, @engine.EvarMap, C) -> (
    @engine.EvarMap,
    @kernel.Constr,
  ) raise
  interp_constr_list : (@kernel.Env, @engine.EvarMap, C) -> (
    @engine.EvarMap,
    @list.List[@kernel.Constr],
  ) raise
  interp_evaluable : (@kernel.Env, @engine.EvarMap, E) -> @pretyping.EvaluableRef raise
  interp_pattern : (@kernel.Env, @engine.EvarMap, P) -> @pretyping.ConstrPattern raise
  interp_evaluable_or_pattern : (@kernel.Env, @engine.EvarMap, E) -> @clib.Union[
    @pretyping.EvaluableRef,
    @pretyping.ConstrPattern,
  ] raise
}

///|
/// Namespace of OCaml's [Redexpr.Interp].
pub enum RedexprInterp {}

///|
/// [interp_occurrences ist occs]
fn[C, E, P] redexpr_interp_occurrences(
  ist : RedexprInterpEnv[C, E, P],
  occs : @pretyping.OccurrencesExpr,
) -> @pretyping.Occurrences raise {
  @pretyping.occurrences_map(
    (l : @list.List[@pretyping.OrVar[Int32]]) => {
      // List.concat_map
      let res = []
      for x in l {
        match x {
          ArgArg(x) => res.push(x)
          ArgVar(lid) =>
            for y in (ist.interp_occurrence_var)(lid) {
              res.push(y)
            }
        }
      }
      @list.List(res)
    },
    occs,
  )
}

///|
/// [interp_constr_with_occurrences ist env sigma (occs, c)]
fn[C, E, P] redexpr_interp_constr_with_occurrences(
  ist : RedexprInterpEnv[C, E, P],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  oc : (@pretyping.OccurrencesExpr, C),
) -> (@engine.EvarMap, (@pretyping.Occurrences, @kernel.Constr)) raise {
  let (occs, c) = oc
  let (sigma, c_interp) = (ist.interp_constr)(env, sigma, c)
  (sigma, (redexpr_interp_occurrences(ist, occs), c_interp))
}

///|
/// [interp_closed_typed_pattern_with_occurrences ist env sigma (occs, p)]
fn[C, E, P] redexpr_interp_closed_typed_pattern_with_occurrences(
  ist : RedexprInterpEnv[C, E, P],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  op : (@pretyping.OccurrencesExpr, @clib.Union[E, P]),
) -> (
  @pretyping.Occurrences,
  @clib.Union[@pretyping.EvaluableRef, @pretyping.ConstrPattern],
) raise {
  let (occs, p) = op
  let p : @clib.Union[@pretyping.EvaluableRef, @pretyping.ConstrPattern] = match
    p {
    Inr(p) => Inr((ist.interp_pattern)(env, sigma, p))
    Inl(r) => (ist.interp_evaluable_or_pattern)(env, sigma, r)
  }
  (redexpr_interp_occurrences(ist, occs), p)
}

///|
/// [Option.map (interp_closed_typed_pattern_with_occurrences ist env sigma) o]
fn[C, E, P] redexpr_interp_context(
  ist : RedexprInterpEnv[C, E, P],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  o : RedContext[E, P, @pretyping.OrVar[Int32]],
) -> RedContext[@pretyping.EvaluableRef, @pretyping.ConstrPattern, Int32] raise {
  match o {
    None => None
    Some(x) =>
      Some(
        redexpr_interp_closed_typed_pattern_with_occurrences(ist, env, sigma, x),
      )
  }
}

///|
/// [interp_unfold ist env sigma (occs, qid)]
fn[C, E, P] redexpr_interp_unfold(
  ist : RedexprInterpEnv[C, E, P],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  oq : (@pretyping.OccurrencesExpr, E),
) -> (@pretyping.Occurrences, @pretyping.EvaluableRef) raise {
  let (occs, qid) = oq
  // tuple components are evaluated right to left
  let r = (ist.interp_evaluable)(env, sigma, qid)
  (redexpr_interp_occurrences(ist, occs), r)
}

///|
/// [interp_flag ist env sigma red]
fn[C, E, P] redexpr_interp_flag(
  ist : RedexprInterpEnv[C, E, P],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  red : GlobRedFlag[E],
) -> GlobRedFlag[@pretyping.EvaluableRef] raise {
  {
    r_strength: red.r_strength,
    r_beta: red.r_beta,
    r_match: red.r_match,
    r_fix: red.r_fix,
    r_cofix: red.r_cofix,
    r_zeta: red.r_zeta,
    r_delta: red.r_delta,
    r_const: red.r_const.map(r => (ist.interp_evaluable)(env, sigma, r)),
  }
}

///|
/// [Interp.interp_red_expr ist env sigma e]
pub fn[C, E, P] RedexprInterp::interp_red_expr(
  ist : RedexprInterpEnv[C, E, P],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : RedExprGen[
    C,
    E,
    P,
    @pretyping.OrVar[Int32],
    UserRedExpr[@pretyping.GLevel],
  ],
) -> (@engine.EvarMap, RedExpr) raise {
  match e {
    Unfold(l) =>
      (sigma, Unfold(l.map(x => redexpr_interp_unfold(ist, env, sigma, x))))
    Fold(l) => {
      // List.fold_left_map (ist.interp_constr_list env) sigma l
      let mut sigma = sigma
      let res = []
      for c in l {
        let (sigma2, cs) = (ist.interp_constr_list)(env, sigma, c)
        sigma = sigma2
        res.push(cs)
      }
      let flat = []
      for cs in res {
        for c in cs {
          flat.push(c)
        }
      }
      (sigma, Fold(@list.List(flat)))
    }
    Cbv(f) => (sigma, Cbv(redexpr_interp_flag(ist, env, sigma, f)))
    Cbn(f) => (sigma, Cbn(redexpr_interp_flag(ist, env, sigma, f)))
    Lazy(f) => (sigma, Lazy(redexpr_interp_flag(ist, env, sigma, f)))
    Pattern(l) => {
      // Evd.Monad.List.map_right: from the last element
      let mut sigma = sigma
      let mut l_interp : @list.List[(@pretyping.Occurrences, @kernel.Constr)] = @list.List([],
      )
      for c in l.rev() {
        let (sigma2, x) = redexpr_interp_constr_with_occurrences(
          ist, env, sigma, c,
        )
        sigma = sigma2
        l_interp = l_interp.prepend(x)
      }
      (sigma, Pattern(l_interp))
    }
    Simpl(f, o) => {
      let o = redexpr_interp_context(ist, env, sigma, o)
      (sigma, Simpl(redexpr_interp_flag(ist, env, sigma, f), o))
    }
    CbvVm(o) => (sigma, CbvVm(redexpr_interp_context(ist, env, sigma, o)))
    CbvNative(o) =>
      (sigma, CbvNative(redexpr_interp_context(ist, env, sigma, o)))
    Red => (sigma, Red)
    Hnf => (sigma, Hnf)
    ExtraRedExpr(s) => (sigma, ExtraRedExpr(s))
    UserRed(u) => (sigma, UserRed(u))
  }
}

///|
/// [Interp.interp_constr env sigma c]
fn redexpr_interp_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let flags = @pretyping.all_and_fail_flags
  @pretyping.understand_ltac(
    flags,
    env,
    sigma,
    @pretyping.empty_lvar,
    WithoutTypeConstraint,
    c,
  )
}

///|
/// [Interp.interp_constr_list env sigma c]
fn redexpr_interp_constr_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.GlobConstr,
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  let (sigma, c) = redexpr_interp_constr(env, sigma, c)
  (sigma, @list.singleton(c))
}

///|
/// [Interp.interp_pattern env sigma c]
fn redexpr_interp_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @pretyping.GlobConstr,
) -> @pretyping.ConstrPattern raise {
  let flags = {
    ..@pretyping.no_classes_no_fail_inference_flags,
    expand_evars: false,
  }
  let (sigma, c) = @pretyping.understand_ltac(
    flags,
    env,
    sigma,
    @pretyping.empty_lvar,
    WithoutTypeConstraint,
    c,
  )
  @pretyping.legacy_bad_pattern_of_constr(env, sigma, c)
}

///|
/// [Interp.without_ltac]
pub fn RedexprInterp::without_ltac() -> RedexprInterpEnv[
  @pretyping.GlobConstr,
  @pretyping.EvaluableRef,
  @pretyping.GlobConstr,
] {
  {
    interp_occurrence_var: lid => {
      @lib.CErrors::user_err(
        loc?=lid.loc,
        @lib.str("Unbound variable ") + @lib.str(lid.v) + @lib.str("."),
      )
    },
    interp_constr: redexpr_interp_constr,
    interp_constr_list: redexpr_interp_constr_list,
    interp_evaluable: (_, _, x) => x,
    interp_pattern: redexpr_interp_pattern,
    interp_evaluable_or_pattern: (_, _, r) => Inl(r),
  }
}

///|
/// [interp_redexp_no_ltac env sigma r]
pub fn interp_redexp_no_ltac(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : RawRedExpr,
) -> (@engine.EvarMap, RedExpr) raise {
  let r = RedexprIntern::intern_red_expr(RedexprIntern::from_env(env), r)
  RedexprInterp::interp_red_expr(RedexprInterp::without_ltac(), env, sigma, r)
}
