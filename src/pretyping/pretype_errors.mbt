// Port of pretyping/pretype_errors.ml: errors of the pretyper.
//
// Deviations:
// * [exception PretypeError] is the suberror [PretypeError]; the error
//   functions return any type ([A]) and raise. Locations are attached with
//   [@lib.Loc::raise_with_loc], i.e. the error is wrapped in
//   [@lib.LocatedError] when a location is given.
// * [precatchable_exception] looks through [LocatedError] (OCaml keeps the
//   location in the exception info, not in the exception itself).
// * [type_error] is the kernel [TypeErrorKind] (EConstr and Constr are the
//   same type here), so [of_type_error] is the identity.
// * [error_actual_type ?info]: the exception info is not modelled; only
//   the location is attached.
// * [UnifUnivInconsistency] carries the kernel [UniverseInconsistency]
//   error.

///|
/// [unification_error]
pub(all) enum UnificationError {
  OccurCheck(Int32, @kernel.Constr)
  // Constr is a variable not in scope
  NotClean((Int32, @clib.SList[@kernel.Constr]), @kernel.Env, @kernel.Constr)
  NotSameArgSize
  NotSameHead
  NoCanonicalStructure
  // Non convertible closed terms
  ConversionFailed(@kernel.Env, @kernel.Constr, @kernel.Constr)
  IncompatibleInstances(
    @kernel.Env,
    (Int32, @clib.SList[@kernel.Constr]),
    @kernel.Constr,
    @kernel.Constr,
  )
  MetaOccurInBody(Int32)
  InstanceNotSameType(Int32, @kernel.Env, @kernel.Constr?, @kernel.Constr)
  InstanceNotFunctionalType(Int32, @kernel.Env, @kernel.Constr, @kernel.Constr)
  UnifUnivInconsistency(@kernel.UniverseInconsistency)
  CannotSolveConstraint(@engine.EvarConstraint, UnificationError)
  ProblemBeyondCapabilities
}

///|
/// [position]
pub type Position = (String, HypLocationFlag)?

///|
/// [position_reporting]
pub type PositionReporting = ((Position, Int32), @kernel.Constr)

///|
/// [subterm_unification_error]
pub type SubtermUnificationError = (Bool, PositionReporting, PositionReporting)

///|
/// [type_error]
pub type PTypeError = @kernel.TypeErrorKind

///|
/// [of_type_error]: the identity (see the header).
pub fn of_type_error(e : @kernel.TypeErrorKind) -> PTypeError {
  e
}

///|
/// [pcant_apply_bad_type]
pub type CantApplyBadType = (
  (Int32, @kernel.Constr, @kernel.Constr),
  @kernel.Judgment,
  Array[@kernel.Judgment],
)

///|
/// [pretype_error]
pub(all) enum PretypeErrorKind {
  // Old Case
  CantFindCaseType(@kernel.Constr)
  // Type inference unification
  ActualTypeNotCoercible(@kernel.Judgment, @kernel.Constr, UnificationError)
  // Tactic unification
  UnifOccurCheck(Int32, @kernel.Constr)
  UnsolvableImplicit(Int32, @engine.UnsolvabilityExplanation?)
  CannotUnify(@kernel.Constr, @kernel.Constr, UnificationError?)
  CannotUnifyLocal(@kernel.Constr, @kernel.Constr, @kernel.Constr)
  CannotUnifyBindingType(@kernel.Constr, @kernel.Constr)
  CannotGeneralize(@kernel.Constr)
  NoOccurrenceFound(@kernel.Constr, String?)
  CannotFindWellTypedAbstraction(
    @kernel.Constr,
    @list.List[@kernel.Constr],
    (@kernel.Env, PretypeErrorKind)?,
  )
  WrongAbstractionType(
    @kernel.Name,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Constr,
  )
  AbstractionOverMeta(@kernel.Name, @kernel.Name)
  NonLinearUnification(@kernel.Name, @kernel.Constr)
  // Pretyping
  VarNotFound(String)
  EvarNotFound(String)
  UnexpectedType(@kernel.Constr, @kernel.Constr, UnificationError)
  NotProduct(@kernel.Constr)
  TypingError(PTypeError)
  CantApplyBadTypeExplained(CantApplyBadType, UnificationError)
  CannotUnifyOccurrences(SubtermUnificationError)
  UnsatisfiableConstraints(
    (Int32, @engine.EvarKind)?,
    @sorted_set.SortedSet[Int32],
  )
  NotAllowedSProp
  // Elimination
  NotAllowedElimination(
    Bool,
    @kernel.Sort,
    (@kernel.Inductive, @kernel.Instance),
  )
  NotAllowedDependentElimination(Bool, @kernel.Inductive)
}

///|
/// [exception PretypeError of env * Evd.evar_map * pretype_error]
pub(all) suberror PretypeError {
  PretypeError(@kernel.Env, @engine.EvarMap, PretypeErrorKind)
}

///|
/// [precatchable_exception e]
pub fn precatchable_exception(e : Error) -> Bool {
  match e {
    @lib.LocatedError(_, e) => precatchable_exception(e)
    @lib.UserError(_)
    | @kernel.TypeError(_)
    | PretypeError(_)
    | AnomalyInConversion(_)
    | @library.GlobalizationError(_) => true
    _ => false
  }
}

///|
/// [raise_pretype_error ?loc (env, sigma, te)]
pub fn[A] raise_pretype_error(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  te : PretypeErrorKind,
) -> A raise {
  @lib.Loc::raise_with_loc(PretypeError(env, sigma, te), loc?)
}

///|
/// [raise_type_error ?loc (env, sigma, te)]
pub fn[A] raise_type_error(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  te : PTypeError,
) -> A raise {
  @lib.Loc::raise_with_loc(PretypeError(env, sigma, TypingError(te)), loc?)
}

///|
/// [error_actual_type ?loc env sigma j expty reason]
pub fn[A] error_actual_type(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
  expty : @kernel.Constr,
  reason : UnificationError,
) -> A raise {
  raise_pretype_error(
    loc?,
    env,
    sigma,
    ActualTypeNotCoercible(j, expty, reason),
  )
}

///|
/// [error_actual_type_core ?loc env sigma j expty]
pub fn[A] error_actual_type_core(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
  expty : @kernel.Constr,
) -> A raise {
  raise_type_error(loc?, env, sigma, ActualType(j, expty))
}

///|
/// [error_cant_apply_not_functional ?loc env sigma rator randl]
pub fn[A] error_cant_apply_not_functional(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rator : @kernel.Judgment,
  randl : Array[@kernel.Judgment],
) -> A raise {
  raise_type_error(loc?, env, sigma, CantApplyNonFunctional(rator, randl))
}

///|
/// [error_cant_apply_bad_type ?loc env sigma ?error (n, c, t) rator randl]
pub fn[A] error_cant_apply_bad_type(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  error? : UnificationError,
  nct : (Int32, @kernel.Constr, @kernel.Constr),
  rator : @kernel.Judgment,
  randl : Array[@kernel.Judgment],
) -> A raise {
  let v = (nct, rator, randl)
  match error {
    None =>
      raise_type_error(loc?, env, sigma, CantApplyBadType(nct, rator, randl))
    Some(e) =>
      raise_pretype_error(loc?, env, sigma, CantApplyBadTypeExplained(v, e))
  }
}

///|
/// [error_ill_formed_branch ?loc env sigma c i actty expty]
pub fn[A] error_ill_formed_branch(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  i : (@kernel.Constructor, @kernel.Instance),
  actty : @kernel.Constr,
  expty : @kernel.Constr,
) -> A raise {
  raise_type_error(loc?, env, sigma, IllFormedBranch(c, i.0, i.1, actty, expty))
}

///|
/// [error_number_branches ?loc env sigma cj expn]
pub fn[A] error_number_branches(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cj : @kernel.Judgment,
  expn : Int32,
) -> A raise {
  raise_type_error(loc?, env, sigma, NumberBranches(cj, expn))
}

///|
/// [error_case_not_inductive ?loc env sigma cj]
pub fn[A] error_case_not_inductive(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cj : @kernel.Judgment,
) -> A raise {
  raise_type_error(loc?, env, sigma, CaseNotInductive(cj))
}

///|
/// [error_ill_typed_rec_body ?loc env sigma i na jl tys]
pub fn[A] error_ill_typed_rec_body(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  i : Int32,
  na : Array[@kernel.BinderAnnot],
  jl : Array[@kernel.Judgment],
  tys : Array[@kernel.Constr],
) -> A raise {
  raise_type_error(loc?, env, sigma, IllTypedRecBody(i, na, jl, tys))
}

///|
/// [error_elim_arity ?loc env sigma pi c a]
pub fn[A] error_elim_arity(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pi : (@kernel.Inductive, @kernel.Instance),
  c : @kernel.Constr,
  a : @kernel.Sort?,
) -> A raise {
  raise_type_error(loc?, env, sigma, ElimArity(pi.0, pi.1, c, a))
}

///|
/// [error_not_a_type ?loc env sigma j]
pub fn[A] error_not_a_type(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> A raise {
  raise_type_error(loc?, env, sigma, NotAType(j))
}

///|
/// [error_assumption ?loc env sigma j]
pub fn[A] error_assumption(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> A raise {
  raise_type_error(loc?, env, sigma, BadAssumption(j))
}

// Implicit arguments synthesis errors. It is hard to find a precise
// location.

///|
/// [error_occur_check ?loc env sigma ev c]
pub fn[A] error_occur_check(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ev : Int32,
  c : @kernel.Constr,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, UnifOccurCheck(ev, c))
}

///|
/// [error_unsolvable_implicit ?loc env sigma evk explain]
pub fn[A] error_unsolvable_implicit(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evk : Int32,
  explain : @engine.UnsolvabilityExplanation?,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, UnsolvableImplicit(evk, explain))
}

///|
/// [error_cannot_unify ?loc env sigma ?reason (m, n)]
pub fn[A] error_cannot_unify(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  reason? : UnificationError,
  mn : (@kernel.Constr, @kernel.Constr),
) -> A raise {
  raise_pretype_error(loc?, env, sigma, CannotUnify(mn.0, mn.1, reason))
}

///|
/// [error_cannot_unify_local ?loc env sigma (m, n, sn)]
pub fn[A] error_cannot_unify_local(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mnsn : (@kernel.Constr, @kernel.Constr, @kernel.Constr),
) -> A raise {
  raise_pretype_error(
    loc?,
    env,
    sigma,
    CannotUnifyLocal(mnsn.0, mnsn.1, mnsn.2),
  )
}

///|
/// [error_cannot_coerce ?loc env sigma (m, n)]
pub fn[A] error_cannot_coerce(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mn : (@kernel.Constr, @kernel.Constr),
) -> A raise {
  raise_pretype_error(loc?, env, sigma, CannotUnify(mn.0, mn.1, None))
}

///|
/// [error_cannot_find_well_typed_abstraction ?loc env sigma p l e]
pub fn[A] error_cannot_find_well_typed_abstraction(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Constr,
  l : @list.List[@kernel.Constr],
  e : (@kernel.Env, PretypeErrorKind)?,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, CannotFindWellTypedAbstraction(p, l, e))
}

///|
/// [error_wrong_abstraction_type ?loc env sigma na a p l]
pub fn[A] error_wrong_abstraction_type(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  na : @kernel.Name,
  a : @kernel.Constr,
  p : @kernel.Constr,
  l : @kernel.Constr,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, WrongAbstractionType(na, a, p, l))
}

///|
/// [error_abstraction_over_meta ?loc env sigma m n]
pub fn[A] error_abstraction_over_meta(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Name,
  n : @kernel.Name,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, AbstractionOverMeta(m, n))
}

///|
/// [error_non_linear_unification ?loc env sigma m t]
pub fn[A] error_non_linear_unification(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Name,
  t : @kernel.Constr,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, NonLinearUnification(m, t))
}

///|
/// [error_cant_find_case_type ?loc env sigma expr]
pub fn[A] error_cant_find_case_type(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  expr : @kernel.Constr,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, CantFindCaseType(expr))
}

///|
/// [error_unexpected_type ?loc env sigma actty expty e]
pub fn[A] error_unexpected_type(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  actty : @kernel.Constr,
  expty : @kernel.Constr,
  e : UnificationError,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, UnexpectedType(actty, expty, e))
}

///|
/// [error_not_product ?loc env sigma c]
pub fn[A] error_not_product(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, NotProduct(c))
}

///|
/// [error_var_not_found ?loc env sigma s]
pub fn[A] error_var_not_found(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : String,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, VarNotFound(s))
}

///|
/// [error_evar_not_found ?loc env sigma id]
pub fn[A] error_evar_not_found(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, EvarNotFound(id))
}

///|
/// [error_not_allowed_sprop ?loc env sigma]
pub fn[A] error_not_allowed_sprop(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, NotAllowedSProp)
}

///|
/// [error_not_allowed_elimination ?loc env sigma is_rec s pind]
pub fn[A] error_not_allowed_elimination(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  is_rec : Bool,
  s : @kernel.Sort,
  pind : (@kernel.Inductive, @kernel.Instance),
) -> A raise {
  raise_pretype_error(loc?, env, sigma, NotAllowedElimination(is_rec, s, pind))
}

///|
/// [error_not_allowed_dependent_elimination ?loc env sigma s pind]
pub fn[A] error_not_allowed_dependent_elimination(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : Bool,
  pind : @kernel.Inductive,
) -> A raise {
  raise_pretype_error(loc?, env, sigma, NotAllowedDependentElimination(s, pind))
}

///|
/// [unsatisfiable_constraints env evd ev comp]
pub fn[A] unsatisfiable_constraints(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ev : Int32?,
  comp : @sorted_set.SortedSet[Int32],
) -> A raise {
  match ev {
    None => {
      let err = UnsatisfiableConstraints(None, comp)
      raise PretypeError(env, evd, err)
    }
    Some(ev) => {
      let (loc, kind) = @engine.evar_source(evd.find_undefined(ev))
      let err = UnsatisfiableConstraints(Some((ev, kind)), comp)
      @lib.Loc::raise_with_loc(PretypeError(env, evd, err), loc?)
    }
  }
}

///|
/// [unsatisfiable_exception exn] (looks through [LocatedError]).
pub fn unsatisfiable_exception(exn : Error) -> Bool {
  match exn {
    @lib.LocatedError(_, e) => unsatisfiable_exception(e)
    PretypeError(_, _, UnsatisfiableConstraints(_)) => true
    _ => false
  }
}
