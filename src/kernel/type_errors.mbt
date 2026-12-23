// Port of kernel/type_errors.ml. The OCaml types are parameterised by the
// term representation so that the pretyper can reuse them with EConstr;
// here they are specialised to kernel terms.

///|
/// Type_errors.fix_guard_error
pub(all) enum FixGuardError {
  NotEnoughAbstractionInFixBody(Int32)
  RecCallInFixBinderType
  RecursionNotOnInductiveType(Constr)
  RecursionOnIllegalTerm(
    Int32,
    (Env, Constr),
    () -> (Array[Int32], Array[Int32]) raise,
  )
  NotEnoughArgumentsForFixCall(Int32)
  FixpointOnNonEliminable(Sort, Sort)
}

///|
/// Type_errors.cofix_guard_error
pub(all) enum CoFixGuardError {
  CodomainNotInductiveType(Constr)
  NestedRecursiveOccurrences
  UnguardedRecursiveCall(Constr)
  RecCallInTypeOfAbstraction(Constr)
  RecCallInNonRecArgOfConstructor(Constr)
  RecCallInTypeOfDef(Constr)
  RecCallInNonMainMutual(Constr)
  RecCallInCaseFun(Constr)
  RecCallInCaseArg(Constr)
  RecCallInCasePred(Constr)
  NotGuardedForm(Constr)
  ReturnPredicateNotCoInductive(Constr)
}

///|
/// Type_errors.guard_error
pub(all) enum GuardError {
  FixGuardError(FixGuardError)
  CoFixGuardError(CoFixGuardError)
}

///|
/// Type_errors.type_error
pub(all) enum TypeErrorKind {
  UnboundRel(Int32)
  UnboundVar(String)
  NotAType(Judgment)
  BadAssumption(Judgment)
  ReferenceVariables(String, GlobRef)
  ElimArity(Inductive, Instance, Constr, Sort?)
  CaseNotInductive(Judgment)
  CaseOnPrivateInd(Inductive)
  WrongCaseInfo(Inductive, Instance, CaseInfo)
  NumberBranches(Judgment, Int32)
  IllFormedCaseParams
  IllFormedBranch(Constr, Constructor, Instance, Constr, Constr)
  BadProjType(Judgment, Projection)
  Generalization((Name, Constr), Judgment)
  ActualType(Judgment, Constr)
  IncorrectPrimitive(OpOrType, Constr, Constr)
  CantApplyBadType((Int32, Constr, Constr), Judgment, Array[Judgment])
  CantApplyNonFunctional(Judgment, Array[Judgment])
  IllFormedRecBody(GuardError, Array[BinderAnnot], Int32, Env, Array[Judgment])
  IllTypedRecBody(Int32, Array[BinderAnnot], Array[Judgment], Array[Constr])
  UnsatisfiedUnivConstraints(@sorted_set.SortedSet[UnivConstraint])
  UnsatisfiedPConstraints(PConstraints)
  UndeclaredQualities(Array[Quality])
  UndeclaredUniverses(Array[Level])
  NotAllowedSProp
  BadBinderRelevance(Relevance, RelDecl)
  BadCaseRelevance(Relevance, Constr)
  BadInvert
  BadVariance(Level, Variance, Variance) // level, expected, actual
  UndeclaredUsedVariables(Array[String], Array[String], Array[String]) // declared, type, inferred
  IllFormedConstant(Constant, KerName)
  IllFormedInductive(MutInd, KerName)
  TooLargeArrayLiteral(Int32)
}

///|
/// Type_errors.TypeError
pub suberror TypeError {
  TypeError(Env, TypeErrorKind)
}

///|
/// Type_errors.inductive_error
pub(all) enum InductiveErrorKind {
  NonPos(Constr, Constr)
  NotEnoughArgs(Constr, Constr)
  NotConstructor(String, Constr, Constr, Int32, Int32)
  NonPar(Constr, Int32, Constr, Constr)
  SameNamesTypes(String)
  SameNamesConstructors(String)
  SameNamesOverlap(Array[String])
  NotAnArity(Constr)
  BadEntry
  LargeNonPropInductiveNotInType
  MissingUnivConstraints(Array[Sort], Sort)
}

///|
pub(all) suberror InductiveError {
  InductiveError(Env, InductiveErrorKind)
}

///|
pub fn error_unbound_rel(env : Env, n : Int32) -> Unit raise TypeError {
  raise TypeError(env, UnboundRel(n))
}

///|
pub fn error_unbound_var(env : Env, v : String) -> Unit raise TypeError {
  raise TypeError(env, UnboundVar(v))
}

///|
pub fn error_not_type(env : Env, j : Judgment) -> Unit raise TypeError {
  raise TypeError(env, NotAType(j))
}

///|
pub fn error_assumption(env : Env, j : Judgment) -> Unit raise TypeError {
  raise TypeError(env, BadAssumption(j))
}

///|
pub fn error_actual_type(
  env : Env,
  j : Judgment,
  expty : Constr,
) -> Unit raise TypeError {
  raise TypeError(env, ActualType(j, expty))
}

///|
pub fn error_cant_apply_not_functional(
  env : Env,
  rator : Judgment,
  randl : Array[Judgment],
) -> Unit raise TypeError {
  raise TypeError(env, CantApplyNonFunctional(rator, randl))
}

///|
pub fn error_cant_apply_bad_type(
  env : Env,
  t : (Int32, Constr, Constr),
  rator : Judgment,
  randl : Array[Judgment],
) -> Unit raise TypeError {
  raise TypeError(env, CantApplyBadType(t, rator, randl))
}

///|
pub fn error_ill_formed_rec_body(
  env : Env,
  why : GuardError,
  lna : Array[BinderAnnot],
  i : Int32,
  fixenv : Env,
  vdefj : Array[Judgment],
) -> Unit raise TypeError {
  raise TypeError(env, IllFormedRecBody(why, lna, i, fixenv, vdefj))
}

///|
pub fn error_ill_typed_rec_body(
  env : Env,
  i : Int32,
  lna : Array[BinderAnnot],
  vdefj : Array[Judgment],
  vargs : Array[Constr],
) -> Unit raise TypeError {
  raise TypeError(env, IllTypedRecBody(i, lna, vdefj, vargs))
}

///|
pub fn error_not_allowed_sprop(env : Env) -> Unit raise TypeError {
  raise TypeError(env, NotAllowedSProp)
}

///|
pub fn error_bad_binder_relevance(
  env : Env,
  rlv : Relevance,
  decl : RelDecl,
) -> Unit raise TypeError {
  raise TypeError(env, BadBinderRelevance(rlv, decl))
}

///|
pub fn error_bad_case_relevance(
  env : Env,
  rlv : Relevance,
  case_ : Constr,
) -> Unit raise TypeError {
  raise TypeError(env, BadCaseRelevance(rlv, case_))
}

///|
pub fn TypeErrorKind::name(self : TypeErrorKind) -> String {
  match self {
    UnboundRel(n) => "UnboundRel(\{n})"
    UnboundVar(v) => "UnboundVar(\{v})"
    NotAType(_) => "NotAType"
    BadAssumption(_) => "BadAssumption"
    ReferenceVariables(id, _) => "ReferenceVariables(\{id})"
    ElimArity(_, _, _, _) => "ElimArity"
    CaseNotInductive(_) => "CaseNotInductive"
    CaseOnPrivateInd(_) => "CaseOnPrivateInd"
    WrongCaseInfo(_, _, _) => "WrongCaseInfo"
    NumberBranches(_, n) => "NumberBranches(\{n})"
    IllFormedCaseParams => "IllFormedCaseParams"
    IllFormedBranch(_, _, _, _, _) => "IllFormedBranch"
    BadProjType(_, _) => "BadProjType"
    Generalization(_, _) => "Generalization"
    ActualType(_, _) => "ActualType"
    IncorrectPrimitive(_, _, _) => "IncorrectPrimitive"
    CantApplyBadType((i, _, _), _, _) => "CantApplyBadType(\{i})"
    CantApplyNonFunctional(_, _) => "CantApplyNonFunctional"
    IllFormedRecBody(_, _, i, _, _) => "IllFormedRecBody(\{i})"
    IllTypedRecBody(i, _, _, _) => "IllTypedRecBody(\{i})"
    UnsatisfiedUnivConstraints(_) => "UnsatisfiedUnivConstraints"
    UnsatisfiedPConstraints(_) => "UnsatisfiedPConstraints"
    UndeclaredQualities(_) => "UndeclaredQualities"
    UndeclaredUniverses(_) => "UndeclaredUniverses"
    NotAllowedSProp => "NotAllowedSProp"
    BadBinderRelevance(_, _) => "BadBinderRelevance"
    BadCaseRelevance(_, _) => "BadCaseRelevance"
    BadInvert => "BadInvert"
    BadVariance(_, _, _) => "BadVariance"
    UndeclaredUsedVariables(_, _, _) => "UndeclaredUsedVariables"
    IllFormedConstant(_, _) => "IllFormedConstant"
    IllFormedInductive(_, _) => "IllFormedInductive"
    TooLargeArrayLiteral(n) => "TooLargeArrayLiteral(\{n})"
  }
}
