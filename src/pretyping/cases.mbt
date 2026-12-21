// Port of pretyping/cases.ml: compilation of pattern-matching (part 1:
// errors, problem structures, matrix and predicate utilities).
// Part 2 (cases_part2.mbt): the compilation descent, inversion predicates
// and [prepare_predicate]; part 3 (cases_part3.mbt): Program cases and the
// entry point [compile_cases].
//
// Deviations:
// * [exception PatternMatchingError of env * evar_map * pattern_matching_error]
//   is the suberror [PatternMatchingError]; the error type is
//   [PatternMatchingErrorKind]. Locations are attached with
//   [@lib.Loc::raise_with_loc] (a [@lib.LocatedError] wrapper), so the
//   handlers of [list_try_compile] look through [@lib.LocatedError].
// * The record types are [Rhs[A]], [Equation[A]] and
//   [PatternMatchingProblem[A]]; [matrix] is [@list.List[Equation[A]]];
//   [tomatch_type], [tomatch_status], [pattern_history] and
//   [pattern_continuation] are enums with the OCaml constructor names.
// * Rel contexts handled as OCaml lists are [@list.List[@kernel.RelDecl]]
//   (innermost first, as in OCaml) and wrapped into [@kernel.RelContext]
//   when calling other modules.
// * [anomaly] and [assert false] are [abort]s. The internal exception
//   [NotAdjustable] of [adjust_local_defs] is an [Option] result.
// * [Not_found] of [try_find_ind] (from [find_rectype] or a private
//   inductive type) is an [Option] result.
// * [Coercion.inh_pattern_coerce_to] returns an [Option] ([Not_found]).
// * [Exninfo.iraise (List.last errors)] of [list_try_compile] re-raises
//   the first error caught (the list is accumulated in reverse order).
// * [Vars.substl]/[substnl] work on arrays; [subst_of_rel_context_instance]
//   returns an array.

///|
/// [pattern_matching_error]
pub(all) enum PatternMatchingErrorKind {
  BadPattern(@kernel.Constructor, @kernel.Constr)
  BadConstructor(@kernel.Constructor, @kernel.Inductive)
  WrongNumargConstructor(
    cstr~ : @kernel.Constructor,
    expanded~ : Bool,
    nargs~ : Int32,
    expected_nassums~ : Int32,
    expected_ndecls~ : Int32,
  )
  WrongNumargInductive(
    ind~ : @kernel.Inductive,
    expanded~ : Bool,
    nargs~ : Int32,
    expected_nassums~ : Int32,
    expected_ndecls~ : Int32,
  )
  UnusedClause(@list.List[CasesPattern])
  NonExhaustive(@list.List[CasesPattern])
  CannotInferPredicate(Array[(@kernel.Constr, @kernel.Constr)])
}

///|
/// [exception PatternMatchingError of env * evar_map * pattern_matching_error]
pub(all) suberror PatternMatchingError {
  PatternMatchingError(@kernel.Env, @engine.EvarMap, PatternMatchingErrorKind)
}

///|
/// [raise_pattern_matching_error ?loc (env, sigma, te)]
fn[A] raise_pattern_matching_error(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  te : PatternMatchingErrorKind,
) -> A raise {
  @lib.Loc::raise_with_loc(PatternMatchingError(env, sigma, te), loc?)
}

///|
/// [error_bad_pattern ?loc env sigma cstr ind]
fn[A] error_bad_pattern(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cstr : @kernel.Constructor,
  ind : @kernel.Constr,
) -> A raise {
  raise_pattern_matching_error(loc?, env, sigma, BadPattern(cstr, ind))
}

///|
/// [error_bad_constructor ?loc env cstr ind]
fn[A] error_bad_constructor(
  loc? : @lib.Loc,
  env : @kernel.Env,
  cstr : @kernel.Constructor,
  ind : @kernel.Inductive,
) -> A raise {
  raise_pattern_matching_error(
    loc?,
    env,
    @engine.EvarMap::empty(),
    BadConstructor(cstr, ind),
  )
}

///|
/// [error_wrong_numarg_constructor ?loc env ~cstr ~expanded ~nargs
/// ~expected_nassums ~expected_ndecls]
pub fn[A] error_wrong_numarg_constructor(
  loc? : @lib.Loc,
  env : @kernel.Env,
  cstr~ : @kernel.Constructor,
  expanded~ : Bool,
  nargs~ : Int32,
  expected_nassums~ : Int32,
  expected_ndecls~ : Int32,
) -> A raise {
  raise_pattern_matching_error(
    loc?,
    env,
    @engine.EvarMap::empty(),
    WrongNumargConstructor(
      cstr~,
      expanded~,
      nargs~,
      expected_nassums~,
      expected_ndecls~,
    ),
  )
}

///|
/// [error_wrong_numarg_inductive ?loc env ~ind ~expanded ~nargs
/// ~expected_nassums ~expected_ndecls]
pub fn[A] error_wrong_numarg_inductive(
  loc? : @lib.Loc,
  env : @kernel.Env,
  ind~ : @kernel.Inductive,
  expanded~ : Bool,
  nargs~ : Int32,
  expected_nassums~ : Int32,
  expected_ndecls~ : Int32,
) -> A raise {
  raise_pattern_matching_error(
    loc?,
    env,
    @engine.EvarMap::empty(),
    WrongNumargInductive(
      ind~,
      expanded~,
      nargs~,
      expected_nassums~,
      expected_ndecls~,
    ),
  )
}

///|
/// The exceptions caught by [list_try_compile]:
/// [UserError _ | TypeError _ | PretypeError _ | PatternMatchingError _]
/// (looking through located errors).
fn cases_try_compile_catchable(e : Error) -> Bool {
  match e {
    @lib.LocatedError(_, e) => cases_try_compile_catchable(e)
    @lib.UserError(_)
    | @kernel.TypeError(_)
    | PretypeError(_)
    | PatternMatchingError(_) => true
    _ => false
  }
}

///|
/// [list_try_compile f l]
fn[A, B] list_try_compile(f : (A) -> B raise, l : @list.List[A]) -> B raise {
  let mut first_error : Error? = None
  for h in l {
    try {
      return f(h)
    } catch {
      e if cases_try_compile_catchable(e) =>
        if first_error is None {
          first_error = Some(e)
        }
      e => raise e
    }
  }
  match first_error {
    None => abort("Anomaly: try_find_f.")
    Some(e) => raise e
  }
}

///|
/// [force_name]
fn force_name(na : @kernel.Name) -> @kernel.Name {
  match na {
    Anonymous => Name(@engine.default_dependent_ident)
    na => na
  }
}

///|
/// [msg_may_need_inversion ()]
fn msg_may_need_inversion() -> @lib.Pp {
  @lib.strbrk(
    "Found a matching with no clauses on a term unknown to have an empty inductive type.",
  )
}

// Small helpers -----------------------------------------------------------------

///|
fn cases_rc(l : @list.List[@kernel.RelDecl]) -> @kernel.RelContext {
  { decls: l, }
}

///|
/// [Context.Rel.Declaration.set_name]
fn cases_set_name(na : @kernel.Name, d : @kernel.RelDecl) -> @kernel.RelDecl {
  match d {
    LocalAssum(a, t) => LocalAssum({ ..a, name: na, }, t)
    LocalDef(a, b, t) => LocalDef({ ..a, name: na, }, b, t)
  }
}

///|
/// [Context.Rel.Declaration.map_type]
fn cases_map_type(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  d : @kernel.RelDecl,
) -> @kernel.RelDecl raise? {
  match d {
    LocalAssum(a, t) => LocalAssum(a, f(t))
    LocalDef(a, b, t) => LocalDef(a, b, f(t))
  }
}

///|
/// [Context.Rel.Declaration.map_constr]
fn cases_map_constr(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  d : @kernel.RelDecl,
) -> @kernel.RelDecl raise? {
  match d {
    LocalAssum(a, t) => LocalAssum(a, f(t))
    LocalDef(a, b, t) => LocalDef(a, f(b), f(t))
  }
}

///|
/// [make_annot na r]
fn cases_annot(na : @kernel.Name, r : @kernel.Relevance) -> @kernel.BinderAnnot {
  { name: na, relevance: r, }
}

///|
/// [List.map2]: raises [Invalid_argument "List.map2"] when the lengths
/// differ.
fn[A, B, C] cases_map2(
  f : (A, B) -> C raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] raise {
  let a1 = l1.to_array()
  let a2 = l2.to_array()
  if a1.length() != a2.length() {
    raise @clib.InvalidArgument("List.map2")
  }
  let out = []
  for i in 0..<a1.length() {
    out.push(f(a1[i], a2[i]))
  }
  @list.List(out)
}

///|
/// [Util.matrix_transpose]
fn[A] cases_matrix_transpose(
  mat : @list.List[@list.List[A]],
) -> @list.List[@list.List[A]] raise {
  match mat {
    Empty => @list.List([])
    More(hd, tail=_) => {
      let init : @list.List[@list.List[A]] = hd.map(_ => @list.List([]))
      let rows = mat.to_array()
      let mut acc = init
      for i = rows.length() - 1; i >= 0; i = i - 1 {
        acc = cases_map2(
          (p : A, c : @list.List[A]) => c.prepend(p),
          rows[i],
          acc,
        )
      }
      acc
    }
  }
}

///|
/// [Int.List.mem]
fn cases_int_mem(x : Int32, l : @list.List[Int32]) -> Bool {
  l.any(y => y == x)
}

///|
/// [List.add_set Int.equal x l]
fn cases_add_set(x : Int32, l : @list.List[Int32]) -> @list.List[Int32] {
  if cases_int_mem(x, l) {
    l
  } else {
    l.prepend(x)
  }
}

///|
/// [List.union Int.equal l1 l2]
fn cases_union(
  l1 : @list.List[Int32],
  l2 : @list.List[Int32],
) -> @list.List[Int32] {
  match l1 {
    Empty => l2
    More(a, tail=l) =>
      if cases_int_mem(a, l2) {
        cases_union(l, l2)
      } else {
        cases_union(l, l2).prepend(a)
      }
  }
}

///|
/// [Utils] [make_anonymous_patvars n]
fn make_anonymous_patvars(n : Int32) -> @list.List[CasesPattern] {
  @list.List::repeat(n, @lib.DAst::make(PatVar(Anonymous)))
}

///|
/// [relocate_rel n1 n2 k j]
fn relocate_rel(n1 : Int32, n2 : Int32, k : Int32, j : Int32) -> Int32 {
  if j == n1 + k {
    n2 + k
  } else {
    j
  }
}

///|
/// [relocate_index sigma n1 n2 k t]
fn relocate_index(
  sigma : @engine.EvarMap,
  n1 : Int32,
  n2 : Int32,
  k : Int32,
  t : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, t) {
    Rel(j) if j == n1 + k => @engine.mk_rel(n2 + k)
    Rel(j) if j < n1 + k => t
    Rel(j) if j > n1 + k => t
    _ =>
      @engine.map_with_binders_e(
        sigma,
        k => k + 1,
        (k, c) => relocate_index(sigma, n1, n2, k, c),
        k,
        t,
      )
  }
}

// Structures used in compiling pattern-matching -----------------------------------

///|
/// ['a rhs]
pub(all) struct Rhs[A] {
  rhs_env : GlobEnv
  rhs_vars : @sorted_set.SortedSet[String]
  avoid_ids : @sorted_set.SortedSet[String]
  it : A?
}

///|
/// ['a equation]
pub(all) struct Equation[A] {
  patterns : @list.List[CasesPattern]
  rhs : Rhs[A]
  alias_stack : @list.List[@kernel.Name]
  eqn_loc : @lib.Loc?
  orig : Int32?
  catch_all_vars : @list.List[@lib.CAst[String]]
}

///|
/// ['a matrix]
pub type Matrix[A] = @list.List[Equation[A]]

///|
/// [tomatch_type]: the first argument of [IsInd] is the original ind before
/// extracting the summary.
pub(all) enum TomatchType {
  IsInd(@kernel.Constr, InductiveType, @list.List[@kernel.Name])
  NotInd(@kernel.Constr?, @kernel.Constr)
}

///|
/// [tomatch_status]: the first argument of [Pushed] is [true] for initial
/// Pushed and [false] otherwise; the first argument of [Alias] is [true] if
/// the alias was introduced by an initial pushed.
pub(all) enum TomatchStatus {
  Pushed(Bool, ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name))
  Alias(Bool, (@kernel.Name, @kernel.Constr, (@kernel.Constr, @kernel.Constr)))
  NonDepAlias
  Abstract(Int32, @kernel.RelDecl)
}

///|
/// [tomatch_stack]
pub type TomatchStack = @list.List[TomatchStatus]

///|
/// [pattern_history]
pub(all) enum PatternHistory {
  Top
  MakeConstructor(@kernel.Constructor, PatternContinuation)
}

///|
/// [pattern_continuation]
pub(all) enum PatternContinuation {
  Continuation(Int32, @list.List[CasesPattern], PatternHistory)
  Result(@list.List[CasesPattern])
}

///|
/// [start_history n]
fn start_history(n : Int32) -> PatternContinuation {
  Continuation(n, @list.List([]), Top)
}

///|
/// [feed_history arg h]
fn feed_history(
  arg : CasesPattern,
  h : PatternContinuation,
) -> PatternContinuation {
  match h {
    Continuation(n, l, h) if n >= 1 => Continuation(n - 1, l.prepend(arg), h)
    Continuation(n, _, _) =>
      abort("Anomaly: Bad number of expected remaining patterns: \{n}.")
    Result(_) => abort("Anomaly: Exhausted pattern history.")
  }
}

///|
/// [glob_pattern_of_partial_history args2 h] (for non exhaustive error
/// messages)
fn glob_pattern_of_partial_history(
  args2 : @list.List[CasesPattern],
  h : PatternContinuation,
) -> @list.List[CasesPattern] {
  match h {
    Continuation(n, args1, h) => {
      let args3 = make_anonymous_patvars(n - args2.length())
      build_glob_pattern(args1.rev_concat(args2.concat(args3)), h)
    }
    Result(pl) => pl
  }
}

///|
/// [build_glob_pattern args h]
fn build_glob_pattern(
  args : @list.List[CasesPattern],
  h : PatternHistory,
) -> @list.List[CasesPattern] {
  match h {
    Top => args
    MakeConstructor(pci, rh) =>
      glob_pattern_of_partial_history(
        @list.List::singleton(@lib.DAst::make(PatCstr(pci, args, Anonymous))),
        rh,
      )
  }
}

///|
/// [complete_history]
fn complete_history(h : PatternContinuation) -> @list.List[CasesPattern] {
  glob_pattern_of_partial_history(@list.List([]), h)
}

///|
/// [pop_history_pattern]
fn pop_history_pattern(h : PatternContinuation) -> PatternContinuation {
  match h {
    Continuation(0, l, Top) => Result(l.rev())
    Continuation(0, l, MakeConstructor(pci, rh)) =>
      feed_history(@lib.DAst::make(PatCstr(pci, l.rev(), Anonymous)), rh)
    _ => abort("Anomaly: Constructor not yet filled with its arguments.")
  }
}

///|
/// [pop_history]
fn pop_history(h : PatternContinuation) -> PatternContinuation {
  feed_history(@lib.DAst::make(PatVar(Anonymous)), h)
}

///|
/// [push_history_pattern n pci cont]: a continuation expecting [n]
/// arguments and building [pci] applied to them.
fn push_history_pattern(
  n : Int32,
  pci : @kernel.Constructor,
  cont : PatternContinuation,
) -> PatternContinuation {
  Continuation(n, @list.List([]), MakeConstructor(pci, cont))
}

///|
/// ['a pattern_matching_problem]
pub(all) struct PatternMatchingProblem[A] {
  env : GlobEnv
  pred : @kernel.Constr
  tomatch : @list.List[TomatchStatus]
  history : PatternContinuation
  mat : @list.List[Equation[A]]
  caseloc : @lib.Loc?
  casestyle : @kernel.CaseStyle
  typing_function : (TypeConstraint, GlobEnv, @engine.EvarMap, A?) -> (
    @engine.EvarMap,
    @kernel.Judgment,
  ) raise
}

// Inferring the inductive type from the patterns ------------------------------

///|
/// [find_row_ind]
fn find_row_ind(
  l : @list.List[CasesPattern],
) -> (@lib.Loc?, @kernel.Constructor)? {
  for p in l {
    match p.get() {
      PatVar(_) => continue
      PatCstr(c, _, _) => return Some((p.loc, c))
    }
  }
  None
}

///|
/// [inductive_template env sigma tmloc ind]
fn inductive_template(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tmloc : @lib.Loc?,
  ind : @kernel.Inductive,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  // XXX if ind is template poly we should be using fresh universes instead
  // of the global default universes (and in the future fresh qualities?)
  let (sigma, indu) = sigma.fresh_inductive_instance(env, ind)
  let templ = match env.lookup_mind(indu.0.mind).mind_template {
    None => @list.List([])
    Some(t) => @list.List(t.template_param_arguments)
  }
  let arsign = inductive_alldecls(env, indu)
  let hole_source = (i : Int32) => {
    (tmloc, @engine.EvarKind::TomatchTypeParameter(ind, i))
  }
  let mut sigma = sigma
  let mut subst : @list.List[@kernel.Constr] = @list.List([])
  let mut evarl : @list.List[@kernel.Constr] = @list.List([])
  let mut n = 1
  let mut templ = templ
  for d in arsign.decls.rev() {
    match d {
      LocalDef(_, b, _) => {
        subst = subst.prepend(@kernel.substl(subst.to_array(), b))
        n = n + 1
      }
      LocalAssum(_, ty) => {
        let this_templ = match templ {
          More(b, tail=t) => {
            templ = t
            b
          }
          Empty => None
        }
        let ty = @kernel.substl(subst.to_array(), ty)
        let ty = match this_templ {
          None => ty
          Some(_) => {
            // XXX qvar?
            let (sigma2, u) = sigma.new_univ_level_variable(
              @engine.univ_flexible_alg,
            )
            sigma = sigma2
            let s = @kernel.Sort::Type(@kernel.Universe::make(u))
            let (ctx, _) = @engine.dest_arity_e(sigma, ty)
            @engine.mk_arity_e(ctx, s)
          }
        }
        let typeclass_candidate = is_maybe_class_type(env, sigma, ty)
        let (sigma2, e) = @engine.new_evar(
          typeclass_candidate~,
          env,
          src=hole_source(n),
          sigma,
          ty,
        )
        sigma = sigma2
        subst = subst.prepend(e)
        evarl = evarl.prepend(e)
        n = n + 1
      }
    }
  }
  (sigma, @engine.applist(@engine.mk_ind_u(indu.0, indu.1), evarl.rev()))
}

///|
/// [try_find_ind env sigma typ realnames]; [None] stands for [Not_found].
fn try_find_ind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  realnames : @list.List[@kernel.Name]?,
) -> TomatchType? raise {
  guard find_rectype(env, sigma, typ) is Some(IndType(indf, _) as ind) else {
    return None
  }
  let ((ind0, _), _) = dest_ind_family(indf)
  let specif = @kernel.lookup_mind_specif(env, ind0)
  if @kernel.is_private(specif) {
    return None
  }
  let names = match realnames {
    Some(names) => names
    None => @list.List::repeat(inductive_nrealdecls(env, ind0), Anonymous)
  }
  Some(IsInd(typ, ind, names))
}

///|
/// [inh_coerce_to_ind env sigma0 loc ty tyi]
fn inh_coerce_to_ind(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  loc : @lib.Loc?,
  ty : @kernel.Constr,
  tyi : @kernel.Inductive,
) -> @engine.EvarMap raise {
  let (sigma, expected_typ) = inductive_template(env, sigma0, loc, tyi)
  // Try to refine the type with inductive information coming from the
  // constructor and renounce if not able to give more information
  unify_leq_delay(env, sigma, expected_typ, ty) catch {
    UnableToUnify(_) => sigma0
    e => raise e
  }
}

///|
/// [binding_vars_of_inductive sigma t]
fn binding_vars_of_inductive(
  sigma : @engine.EvarMap,
  t : TomatchType,
) -> @list.List[@kernel.Constr] {
  match t {
    NotInd(_) => @list.List([])
    IsInd(_, IndType(_, realargs), _) =>
      realargs.filter(c => @engine.is_rel(sigma, c))
  }
}

///|
/// [set_tomatch_realnames names t]
fn set_tomatch_realnames(
  names : @list.List[@kernel.Name],
  t : TomatchType,
) -> TomatchType {
  match t {
    NotInd(_) => t
    IsInd(typ, ind, _) => IsInd(typ, ind, names)
  }
}

///|
/// [extract_inductive_data env sigma decl]
fn extract_inductive_data(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : @kernel.RelDecl,
) -> (TomatchType, @list.List[@kernel.Constr]) raise {
  match decl {
    LocalAssum(_, t) => {
      let tmtyp = match try_find_ind(env, sigma, t, None) {
        Some(x) => x
        None => NotInd(None, t)
      }
      let tmtypvars = binding_vars_of_inductive(sigma, tmtyp)
      (tmtyp, tmtypvars)
    }
    LocalDef(_, _, t) => (NotInd(None, t), @list.List([]))
  }
}

///|
/// [unify_tomatch_with_patterns env sigma loc typ pats realnames]
fn unify_tomatch_with_patterns(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  loc : @lib.Loc?,
  typ : @kernel.Constr,
  pats : @list.List[CasesPattern],
  realnames : @list.List[@kernel.Name]?,
) -> (@engine.EvarMap, TomatchType) raise {
  match find_row_ind(pats) {
    None => (sigma, NotInd(None, typ))
    Some((_, cstr)) => {
      let sigma = inh_coerce_to_ind(env, sigma, loc, typ, cstr.ind)
      match try_find_ind(env, sigma, typ, realnames) {
        Some(t) => (sigma, t)
        None => (sigma, NotInd(None, typ))
      }
    }
  }
}

///|
/// [find_tomatch_tycon env sigma loc indopt]
fn find_tomatch_tycon(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  loc : @lib.Loc?,
  indopt : @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])]?,
) -> (@engine.EvarMap, TypeConstraint, @list.List[@kernel.Name]?) raise {
  match indopt {
    // Try if some 'in I ...' is present and can be used as a constraint
    Some({ v: (ind, realnal), .. }) => {
      let (sigma, tycon) = inductive_template(env, sigma, loc, ind)
      (sigma, mk_tycon(tycon), Some(realnal.rev()))
    }
    None => (sigma, empty_tycon, None)
  }
}

///|
/// [make_return_predicate_ltac_lvar env sigma na tm c]
pub fn make_return_predicate_ltac_lvar(
  env : GlobEnv,
  sigma : @engine.EvarMap,
  na : @kernel.Name,
  tm : GlobConstr,
  c : @kernel.Constr,
) -> GlobEnv {
  // If we have an [x as x return ...] clause and [x] expands to [c], we
  // have to update the status of [x] in the substitution:
  // - if [c] is a variable [id'], then [x] should now become [id']
  // - otherwise, [x] should be hidden
  match (na, tm.get()) {
    (Name(id), GVar(id2) | GRef(VarRef(id2), _)) if id == id2 =>
      match @engine.kind(sigma, c) {
        // We are typically in a situation [match id return P with ... end]
        // which we interpret as [match id' as id' return P with ... end],
        // with [P] interpreted in an environment where [id] is bound to
        // [id']. The variable is already bound to [id'], so nothing to do.
        Var(_) => env
        _ => env.hide_variable(id)
      }
    _ => env
  }
}

///|
/// [is_patvar pat]
fn is_patvar(pat : CasesPattern) -> Bool {
  pat.get() is PatVar(_)
}

///|
/// [coerce_row ~program_mode typing_fun env sigma pats (tomatch, (na, indopt))]
fn coerce_row(
  program_mode~ : Bool,
  typing_fun : (TypeConstraint, GlobEnv, @engine.EvarMap, GlobConstr) -> (
    @engine.EvarMap,
    @kernel.Judgment,
  ) raise,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  pats : @list.List[CasesPattern],
  tm : TomatchTuple,
) -> ((GlobEnv, @engine.EvarMap), (@kernel.Constr, TomatchType)) raise {
  let (tomatch, (na, indopt)) = tm
  let loc = loc_of_glob_constr(tomatch)
  let (sigma, tycon, realnames) = find_tomatch_tycon(
    env.env(),
    sigma,
    loc,
    indopt,
  )
  let (sigma, j) = typing_fun(tycon, env, sigma, tomatch)
  let (sigma, j) = inh_coerce_to_base(
    loc?=loc_of_glob_constr(tomatch),
    program_mode~,
    env.env(),
    sigma,
    j,
  )
  let typ = @engine.nf_evar(sigma, j.uj_type)
  let env = make_return_predicate_ltac_lvar(env, sigma, na, tomatch, j.uj_val)
  let (sigma, t) = if realnames is None &&
    !pats.is_empty() &&
    pats.all(is_patvar) {
    (sigma, NotInd(None, typ))
  } else {
    match try_find_ind(env.env(), sigma, typ, realnames) {
      Some(t) => (sigma, t)
      None =>
        unify_tomatch_with_patterns(env.env(), sigma, loc, typ, pats, realnames)
    }
  }
  ((env, sigma), (j.uj_val, t))
}

///|
/// [coerce_to_indtype ~program_mode typing_fun env sigma matx tomatchl]
fn[A] coerce_to_indtype(
  program_mode~ : Bool,
  typing_fun : (TypeConstraint, GlobEnv, @engine.EvarMap, GlobConstr) -> (
    @engine.EvarMap,
    @kernel.Judgment,
  ) raise,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  matx : @list.List[Equation[A]],
  tomatchl : @list.List[TomatchTuple],
) -> (GlobEnv, @engine.EvarMap, @list.List[(@kernel.Constr, TomatchType)]) raise {
  let pats = matx.map(r => r.patterns)
  let matx2 = match cases_matrix_transpose(pats) {
    Empty => tomatchl.map(_ => @list.List([])) // no patterns at all
    m => m
  }
  let a1 = matx2.to_array()
  let a2 = tomatchl.to_array()
  if a1.length() != a2.length() {
    raise @clib.InvalidArgument("List.fold_left2_map")
  }
  let mut env = env
  let mut sigma = sigma
  let tms = []
  for i in 0..<a1.length() {
    let ((env2, sigma2), tm) = coerce_row(
      program_mode~,
      typing_fun,
      env,
      sigma,
      a1[i],
      a2[i],
    )
    env = env2
    sigma = sigma2
    tms.push(tm)
  }
  (env, sigma, @list.List(tms))
}

// Utils ---------------------------------------------------------------------------

///|
/// [mkExistential ?src env sigma]
fn cases_mk_existential(
  src~ : (@lib.Loc?, @engine.EvarKind) = (None, InternalHole),
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, (e, _)) = @engine.new_type_evar(
    env,
    sigma,
    src~,
    @engine.univ_flexible_alg,
  )
  (sigma, e)
}

///|
/// [adjust_tomatch_to_pattern ~program_mode sigma pb ((current, typ), deps,
/// dep)]
fn[A] adjust_tomatch_to_pattern(
  program_mode~ : Bool,
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  tomatch : ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
) -> (@engine.EvarMap, (@kernel.Constr, TomatchType)) raise {
  // Ideally, we could find a common inductive type to which both the term
  // to match and the patterns coerce. In practice, we coerce the term to
  // match if it is not already an inductive type and it is not dependent;
  // moreover, we use only the first pattern type and forget about the
  // others.
  let ((current, typ), deps, _) = tomatch
  let (typ, names) = match typ {
    IsInd(t, _, names) => (t, Some(names))
    NotInd(_, t) => (t, None)
  }
  let env = pb.env.env()
  let tmtyp = match try_find_ind(env, sigma, typ, names) {
    Some(t) => t
    None => NotInd(None, typ)
  }
  match tmtyp {
    NotInd(None, typ) => {
      let tm1 = pb.mat.map(eqn => {
        match eqn.patterns {
          More(p, tail=_) => p
          Empty => raise Failure("hd")
        }
      })
      match find_row_ind(tm1) {
        None => (sigma, (current, tmtyp))
        Some((loc, cstr)) => {
          let ind = cstr.ind
          check_privacy(env, ind)
          let (sigma, indt) = inductive_template(env, sigma, None, ind)
          let (sigma, current) = if deps.is_empty() &&
            @engine.is_evar(sigma, typ) {
            // Don't insert coercions if dependent; only solve evars
            let sigma = unify_leq_delay(env, sigma, indt, typ) catch {
              UnableToUnify(sigma, e) =>
                raise PretypeError(env, sigma, CannotUnify(indt, typ, Some(e)))
              e => raise e
            }
            (sigma, current)
          } else {
            let (sigma, j, _trace) = inh_conv_coerce_to(
              loc?,
              program_mode~,
              resolve_tc=true,
              env,
              sigma,
              @kernel.make_judge(current, typ),
              indt,
            )
            (sigma, j.uj_val)
          }
          match try_find_ind(env, sigma, indt, names) {
            Some(t) => (sigma, (current, t))
            None => raise @library.NotFound
          }
        }
      }
    }
    _ => (sigma, (current, tmtyp))
  }
}

///|
/// [type_of_tomatch]
fn type_of_tomatch(t : TomatchType) -> @kernel.Constr {
  match t {
    IsInd(t, _, _) => t
    NotInd(_, t) => t
  }
}

///|
/// [map_tomatch_type f]
fn map_tomatch_type(
  f : (@kernel.Constr) -> @kernel.Constr,
  t : TomatchType,
) -> TomatchType {
  match t {
    IsInd(t, ind, names) => IsInd(f(t), map_inductive_type(f, ind), names)
    NotInd(c, t) => NotInd(c.map(f), f(t))
  }
}

///|
/// [liftn_tomatch_type n depth]
fn liftn_tomatch_type(n : Int32, depth : Int32, t : TomatchType) -> TomatchType {
  map_tomatch_type(c => @kernel.liftn(n, depth, c), t)
}

///|
/// [lift_tomatch_type n]
fn lift_tomatch_type(n : Int32, t : TomatchType) -> TomatchType {
  liftn_tomatch_type(n, 1, t)
}

// Utilities on patterns -------------------------------------------------------------

///|
/// [current_pattern eqn]
fn[A] current_pattern(eqn : Equation[A]) -> CasesPattern {
  match eqn.patterns {
    More(pat, tail=_) => pat
    Empty => abort("Anomaly: Empty list of patterns.")
  }
}

///|
/// [remove_current_pattern eqn]
fn[A] remove_current_pattern(eqn : Equation[A]) -> Equation[A] {
  match eqn.patterns {
    More(pat, tail=pats) =>
      {
        ..eqn,
        patterns: pats,
        alias_stack: eqn.alias_stack.prepend(alias_of_pat(pat)),
      }
    Empty => abort("Anomaly: Empty list of patterns.")
  }
}

///|
/// [push_current_pattern ~program_mode sigma (cur, ty) eqn]
fn[A] push_current_pattern(
  sigma : @engine.EvarMap,
  cur_ty : (@kernel.Constr, @kernel.Constr),
  eqn : Equation[A],
) -> Equation[A] raise {
  let (cur, ty) = cur_ty
  match eqn.patterns {
    More(pat, tail=pats) => {
      let r : @kernel.Relevance = Relevant // TODO relevance
      let (_, rhs_env) = eqn.rhs.rhs_env.push_rel(
        sigma,
        LocalDef(cases_annot(alias_of_pat(pat), r), cur, ty),
      )
      { ..eqn, rhs: { ..eqn.rhs, rhs_env, }, patterns: pats, }
    }
    Empty => abort("Anomaly: Empty list of patterns.")
  }
}

///|
/// [push_noalias_current_pattern eqn]: like [push_current_pattern] but
/// does not introduce an alias in rhs_env.
fn[A] push_noalias_current_pattern(eqn : Equation[A]) -> Equation[A] {
  match eqn.patterns {
    More(_, tail=pats) => { ..eqn, patterns: pats, }
    Empty =>
      abort("Anomaly: push_noalias_current_pattern: Empty list of patterns.")
  }
}

///|
/// [prepend_pattern tms eqn]
fn[A] prepend_pattern(
  tms : @list.List[CasesPattern],
  eqn : Equation[A],
) -> Equation[A] {
  { ..eqn, patterns: tms.concat(eqn.patterns), }
}

// Well-formedness tests ------------------------------------------------------------

///|
/// [adjust_local_defs ?loc (pats, decls)]; [None] stands for the exception
/// [NotAdjustable].
fn adjust_local_defs(
  loc : @lib.Loc?,
  pats : @list.List[CasesPattern],
  decls : @list.List[@kernel.RelDecl],
) -> @list.List[CasesPattern]? {
  match (pats, decls) {
    (More(pat, tail=pats), More(LocalAssum(_), tail=decls)) =>
      adjust_local_defs(loc, pats, decls).map(l => l.prepend(pat))
    (pats, More(LocalDef(_), tail=decls)) =>
      adjust_local_defs(loc, pats, decls).map(l => {
        l.prepend(@lib.DAst::make(loc?, PatVar(Anonymous)))
      })
    (Empty, Empty) => Some(@list.List([]))
    _ => None
  }
}

///|
/// [check_and_adjust_constructor env ind cstrs pat]
fn check_and_adjust_constructor(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  cstrs : Array[ConstructorSummary],
  pat : CasesPattern,
) -> CasesPattern raise {
  match pat.get() {
    PatVar(_) => pat
    PatCstr(cstr, args, alias_) => {
      let loc = pat.loc
      // Check it is constructor of the right type
      let ind2 = cstr.ind
      if ind2 == ind {
        // Check the constructor has the right number of args
        let ci = cstrs[cstr.idx - 1]
        let nb_args_constr = ci.cs_nargs
        let nargs = args.length()
        if nargs == nb_args_constr {
          pat
        } else {
          match adjust_local_defs(loc, args, ci.cs_args.decls.rev()) {
            Some(args2) => @lib.DAst::make(loc?, PatCstr(cstr, args2, alias_))
            None => {
              let nlet = ci.cs_args.decls.fold(init=0, (n, d) => {
                if d is LocalDef(_) {
                  n + 1
                } else {
                  n
                }
              })
              // In practice, this is already checked at interning
              error_wrong_numarg_constructor(
                loc?,
                env,
                cstr~,
                // as if not expanded:
                expanded=false,
                nargs~,
                expected_nassums=nb_args_constr,
                expected_ndecls=nb_args_constr + nlet,
              )
            }
          }
        }
      } else {
        // Try to insert a coercion
        match inh_pattern_coerce_to(loc?, env, pat, ind2, ind) {
          Some(p) => p
          None => error_bad_constructor(loc?, env, cstr, ind)
        }
      }
    }
  }
}

///|
/// [check_all_variables env sigma typ mat]
fn[A] check_all_variables(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  mat : @list.List[Equation[A]],
) -> Unit raise {
  for eqn in mat {
    let pat = current_pattern(eqn)
    match pat.get() {
      PatVar(_) => ()
      PatCstr(cstr_sp, _, _) =>
        error_bad_pattern(loc?=pat.loc, env, sigma, cstr_sp, typ)
    }
  }
}

///|
/// [set_pattern_catch_all_var ?loc eqn na]
fn[A] set_pattern_catch_all_var(
  loc : @lib.Loc?,
  eqn : Equation[A],
  na : @kernel.Name,
) -> Equation[A] {
  match na {
    Name(id) if !eqn.rhs.rhs_vars.contains(id) =>
      {
        ..eqn,
        catch_all_vars: eqn.catch_all_vars.prepend(@lib.CAst::make(loc?, id)),
      }
    _ => eqn
  }
}

///|
/// [warn_named_multi_catch_all]
let warn_named_multi_catch_all : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="unused-pattern-matching-variable",
  id => {
    @lib.strbrk("Unused variable ") +
    @lib.str(id) +
    @lib.strbrk(" might be a misspelled constructor. Use _ or _") +
    @lib.str(id) +
    @lib.strbrk(" to silence this warning.")
  },
)

///|
/// [wildcard_id]
let wildcard_id : String = "wildcard'"

///|
/// [is_wildcard id]
fn is_wildcard(id : String) -> Bool {
  @engine.atompart_of_id(id) == wildcard_id
}

///|
/// [check_unused_pattern_eqn env vars eqn]
fn[A] check_unused_pattern_eqn(
  env : @kernel.Env,
  vars : @list.List[@list.List[@lib.CAst[String]]],
  eqn : Equation[A],
) -> Unit raise {
  match vars {
    Empty =>
      raise_pattern_matching_error(
        loc?=eqn.eqn_loc,
        env,
        @engine.EvarMap::empty(),
        UnusedClause(eqn.patterns),
      )
    _ => {
      // Convention: Names starting with `_` and derivatives of Program's
      // "wildcard'" internal name deactivate the warning
      let warn = (v : @lib.CAst[String]) => {
        let id = v.v
        if !id.has_prefix("_") && !is_wildcard(id) {
          warn_named_multi_catch_all.warn(loc?=v.loc, id)
        }
      }
      // [List.uniquize (List.flatten vars)]
      let seen : Array[@lib.CAst[String]] = []
      for l in vars {
        for v in l {
          if !seen.contains(v) {
            seen.push(v)
          }
        }
      }
      for v in seen {
        warn(v)
      }
    }
  }
}

///|
/// [check_unused_pattern env used matx]
fn[A] check_unused_pattern(
  env : @kernel.Env,
  used : @list.List[(Int32?, @list.List[@lib.CAst[String]])],
  matx : @list.List[Equation[A]],
) -> Unit raise {
  let result : Array[@list.List[@list.List[@lib.CAst[String]]]] = Array::make(
    matx.length(),
    @list.List([]),
  )
  for u in used {
    match u {
      (Some(n), vars) => result[n] = result[n].prepend(vars)
      _ => ()
    }
  }
  let m = matx.to_array()
  for i in 0..<m.length() {
    check_unused_pattern_eqn(env, result[i], m[i])
  }
}

///|
/// [extract_rhs pb]
fn[A] extract_rhs(
  pb : PatternMatchingProblem[A],
) -> (@list.List[(Int32?, @list.List[@lib.CAst[String]])], Rhs[A]) raise {
  match pb.mat {
    Empty => @lib.user_err(msg_may_need_inversion())
    More(eqn, tail=_) =>
      (@list.List::singleton((eqn.orig, eqn.catch_all_vars)), eqn.rhs)
  }
}

// Functions to deal with matrix factorization ----------------------------------------

///|
/// [occur_in_rhs na rhs]
fn[A] occur_in_rhs(na : @kernel.Name, rhs : Rhs[A]) -> Bool {
  match na {
    Anonymous => false
    Name(id) => rhs.rhs_vars.contains(id)
  }
}

///|
/// [is_dep_patt_in eqn pat]
fn[A] is_dep_patt_in(eqn : Equation[A], pat : CasesPattern) -> Bool {
  match pat.get() {
    PatVar(name) => occur_in_rhs(name, eqn.rhs)
    PatCstr(_) => true
  }
}

///|
/// [mk_dep_patt_row ~program_mode (pats, _, eqn)]
fn[A] mk_dep_patt_row(
  program_mode~ : Bool,
  row : (@list.List[CasesPattern], @kernel.Name, Equation[A]),
) -> @list.List[Bool] {
  let (pats, _, eqn) = row
  if program_mode {
    pats.map(_ => true)
  } else {
    pats.map(p => is_dep_patt_in(eqn, p))
  }
}

///|
/// [dependencies_in_pure_rhs ~program_mode nargs eqns]
fn[A] dependencies_in_pure_rhs(
  program_mode~ : Bool,
  nargs : Int32,
  eqns : @list.List[(@list.List[CasesPattern], @kernel.Name, Equation[A])],
) -> @list.List[Bool] raise {
  if eqns.is_empty() {
    @list.List::repeat(nargs, !program_mode) // Only "_" patts
  } else {
    let deps_rows = eqns.map(r => mk_dep_patt_row(program_mode~, r))
    let deps_columns = cases_matrix_transpose(deps_rows)
    deps_columns.map(col => col.any(x => x))
  }
}

///|
/// [dependent_decl sigma a decl]
fn dependent_decl(
  sigma : @engine.EvarMap,
  a : @kernel.Constr,
  decl : @kernel.RelDecl,
) -> Bool {
  match decl {
    LocalAssum(_, t) => @engine.dependent(sigma, a, t)
    LocalDef(_, c, t) =>
      @engine.dependent(sigma, a, t) || @engine.dependent(sigma, a, c)
  }
}

///|
/// [dep_in_tomatch sigma n tms]
fn dep_in_tomatch(
  sigma : @engine.EvarMap,
  n : Int32,
  tms : @list.List[TomatchStatus],
) -> Bool {
  match tms {
    More(Pushed(_) | Alias(_) | NonDepAlias, tail=l) =>
      dep_in_tomatch(sigma, n, l)
    More(Abstract(_, d), tail=l) => {
      let occurs = match d {
        LocalAssum(_, t) => !@engine.Vars::noccurn(sigma, n, t)
        LocalDef(_, b, t) =>
          !@engine.Vars::noccurn(sigma, n, b) ||
          !@engine.Vars::noccurn(sigma, n, t)
      }
      occurs || dep_in_tomatch(sigma, n + 1, l)
    }
    Empty => false
  }
}

///|
/// [dependencies_in_rhs ~program_mode sigma nargs current tms eqns]
fn[A] dependencies_in_rhs(
  program_mode~ : Bool,
  sigma : @engine.EvarMap,
  nargs : Int32,
  current : @kernel.Constr,
  tms : @list.List[TomatchStatus],
  eqns : @list.List[(@list.List[CasesPattern], @kernel.Name, Equation[A])],
) -> @list.List[Bool] raise {
  match @engine.kind(sigma, current) {
    Rel(n) if dep_in_tomatch(sigma, n, tms) => @list.List::repeat(nargs, true)
    _ => dependencies_in_pure_rhs(program_mode~, nargs, eqns)
  }
}

///|
/// The elements of the signatures handled by [find_dependencies]:
/// [(tm, (tmtyp, tmtypleaves), d)].
type CasesTypedTm = (
  @kernel.Constr,
  (TomatchType, @list.List[@kernel.Constr]),
  @kernel.RelDecl,
)

///|
/// [find_dependency_list sigma tmblock l]
fn find_dependency_list(
  sigma : @engine.EvarMap,
  tmblock : @list.List[@kernel.Constr],
  l : @list.List[(Bool, @list.List[Int32], @kernel.Constr, @kernel.RelDecl)],
) -> @list.List[Int32] {
  match l {
    Empty => @list.List([])
    More((used, tdeps, tm, d), tail=rest) => {
      let deps = find_dependency_list(sigma, tmblock, rest)
      if used && tmblock.any(x => dependent_decl(sigma, x, d)) {
        match @engine.kind(sigma, tm) {
          Rel(n) => cases_add_set(n, cases_union(deps, tdeps))
          _ => cases_union(deps, tdeps)
        }
      } else {
        deps
      }
    }
  }
}

///|
/// [find_dependencies sigma is_dep_or_cstr_in_rhs (tm, (_, tmtypleaves), d)
/// nextlist]
fn find_dependencies(
  sigma : @engine.EvarMap,
  is_dep_or_cstr_in_rhs : Bool,
  x : CasesTypedTm,
  nextlist : @list.List[
    (Bool, @list.List[Int32], @kernel.Constr, @kernel.RelDecl),
  ],
) -> @list.List[(Bool, @list.List[Int32], @kernel.Constr, @kernel.RelDecl)] {
  let (tm, (_, tmtypleaves), d) = x
  let deps = find_dependency_list(sigma, tmtypleaves.prepend(tm), nextlist)
  if is_dep_or_cstr_in_rhs || !deps.is_empty() {
    nextlist.prepend((true, deps, tm, d))
  } else {
    nextlist.prepend((false, @list.List([]), tm, d))
  }
}

///|
/// [find_dependencies_signature sigma deps_in_rhs typs]
fn find_dependencies_signature(
  sigma : @engine.EvarMap,
  deps_in_rhs : @list.List[Bool],
  typs : @list.List[CasesTypedTm],
) -> @list.List[@list.List[Int32]] raise {
  let a1 = deps_in_rhs.to_array()
  let a2 = typs.to_array()
  if a1.length() != a2.length() {
    raise @clib.InvalidArgument("List.fold_right2")
  }
  let mut l = @list.List([])
  for i = a1.length() - 1; i >= 0; i = i - 1 {
    l = find_dependencies(sigma, a1[i], a2[i], l)
  }
  l.map(x => x.1)
}

///|
/// [relocate_index_tomatch sigma n1 n2 tomatch]: update the terms to match
/// so that former references to [n1] become references to [n2].
fn relocate_index_tomatch(
  sigma : @engine.EvarMap,
  n1 : Int32,
  n2 : Int32,
  tms : @list.List[TomatchStatus],
) -> @list.List[TomatchStatus] {
  fn genrec(
    depth : Int32,
    l : @list.List[TomatchStatus],
  ) -> @list.List[TomatchStatus] {
    match l {
      Empty => @list.List([])
      More(Pushed(b, ((c, tm), l, na)), tail=rest) => {
        let c = relocate_index(sigma, n1, n2, depth, c)
        let tm = map_tomatch_type(
          x => relocate_index(sigma, n1, n2, depth, x),
          tm,
        )
        let l = l.map(x => relocate_rel(n1, n2, depth, x))
        genrec(depth, rest).prepend(Pushed(b, ((c, tm), l, na)))
      }
      More(Alias(initial, (na, c, (d1, d2))), tail=rest) =>
        // [c] is out of relocation scope
        genrec(depth, rest).prepend(
          Alias(
            initial,
            (
              na,
              c,
              (
                relocate_index(sigma, n1, n2, depth, d1),
                relocate_index(sigma, n1, n2, depth, d2),
              ),
            ),
          ),
        )
      More(NonDepAlias, tail=rest) => genrec(depth, rest).prepend(NonDepAlias)
      More(Abstract(i, d), tail=rest) => {
        let i = relocate_rel(n1, n2, depth, i)
        let d = cases_map_constr(
          c => relocate_index(sigma, n1, n2, depth, c),
          d,
        )
        genrec(depth + 1, rest).prepend(Abstract(i, d))
      }
    }
  }

  genrec(0, tms)
}

///|
/// [replace_term sigma n c k t]
fn replace_term(
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
  k : Int32,
  t : @kernel.Constr,
) -> @kernel.Constr {
  if @engine.is_rel(sigma, t) && @engine.kind(sigma, t) is Rel(m) && m == n + k {
    @kernel.lift(k, c)
  } else {
    @engine.map_with_binders_e(
      sigma,
      k => k + 1,
      (k, t) => replace_term(sigma, n, c, k, t),
      k,
      t,
    )
  }
}

///|
/// [length_of_tomatch_type_sign na t]
fn length_of_tomatch_type_sign(na : @kernel.Name, t : TomatchType) -> Int32 {
  let l = match na {
    Anonymous => 0
    Name(_) => 1
  }
  match t {
    NotInd(_) => l
    IsInd(_, _, names) => names.length() + l
  }
}

///|
/// [replace_tomatch sigma n c tms]: replace [Rel n] by [c] in [tms].
fn replace_tomatch(
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> @list.List[TomatchStatus] {
  fn replrec(
    depth : Int32,
    l : @list.List[TomatchStatus],
  ) -> @list.List[TomatchStatus] {
    match l {
      Empty => @list.List([])
      More(Pushed(initial, ((b, tm), l, na)), tail=rest) => {
        let b = replace_term(sigma, n, c, depth, b)
        let tm = map_tomatch_type(x => replace_term(sigma, n, c, depth, x), tm)
        for i in l {
          if i == n + depth {
            abort("Anomaly: replace_tomatch.")
          }
        }
        replrec(depth, rest).prepend(Pushed(initial, ((b, tm), l, na)))
      }
      More(Alias(initial, (na, b, (d1, d2))), tail=rest) =>
        // [b] is out of replacement scope
        replrec(depth, rest).prepend(
          Alias(
            initial,
            (
              na,
              b,
              (
                replace_term(sigma, n, c, depth, d1),
                replace_term(sigma, n, c, depth, d2),
              ),
            ),
          ),
        )
      More(NonDepAlias, tail=rest) => replrec(depth, rest).prepend(NonDepAlias)
      More(Abstract(i, d), tail=rest) =>
        replrec(depth + 1, rest).prepend(
          Abstract(
            i,
            cases_map_constr(t => replace_term(sigma, n, c, depth, t), d),
          ),
        )
    }
  }

  replrec(0, tms)
}

///|
/// [liftn_tomatch_stack n depth tms]
fn liftn_tomatch_stack(
  n : Int32,
  depth : Int32,
  tms : @list.List[TomatchStatus],
) -> @list.List[TomatchStatus] {
  match tms {
    Empty => @list.List([])
    More(Pushed(initial, ((c, tm), l, na)), tail=rest) => {
      let c = @kernel.liftn(n, depth, c)
      let tm = liftn_tomatch_type(n, depth, tm)
      let l = l.map(i => if i < depth { i } else { i + n })
      liftn_tomatch_stack(n, depth, rest).prepend(
        Pushed(initial, ((c, tm), l, na)),
      )
    }
    More(Alias(initial, (na, c, (d1, d2))), tail=rest) =>
      liftn_tomatch_stack(n, depth, rest).prepend(
        Alias(
          initial,
          (
            na,
            @kernel.liftn(n, depth, c),
            (@kernel.liftn(n, depth, d1), @kernel.liftn(n, depth, d2)),
          ),
        ),
      )
    More(NonDepAlias, tail=rest) =>
      liftn_tomatch_stack(n, depth, rest).prepend(NonDepAlias)
    More(Abstract(i, d), tail=rest) => {
      let i = if i < depth { i } else { i + n }
      liftn_tomatch_stack(n, depth + 1, rest).prepend(
        Abstract(i, cases_map_constr(c => @kernel.liftn(n, depth, c), d)),
      )
    }
  }
}

///|
/// [lift_tomatch_stack n]
fn lift_tomatch_stack(
  n : Int32,
  tms : @list.List[TomatchStatus],
) -> @list.List[TomatchStatus] {
  liftn_tomatch_stack(n, 1, tms)
}

// Heuristics to get names for variables pushed in the pb environment ---------------

///|
/// [merge_name get_name obj na]
fn[A] merge_name(
  get_name : (A) -> @kernel.Name raise?,
  obj : A,
  na : @kernel.Name,
) -> @kernel.Name raise? {
  match na {
    Anonymous => get_name(obj)
    na => na
  }
}

///|
/// [get_names avoid env sigma sign eqns]
fn[A] get_names(
  avoid : @sorted_set.SortedSet[String],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @list.List[@kernel.RelDecl],
  eqns : @list.List[(@list.List[CasesPattern], @kernel.Name, Equation[A])],
) -> (@list.List[@kernel.Name], @kernel.Name) raise {
  let names1 : @list.List[@kernel.Name] = @list.List::repeat(
    sign.length(),
    Anonymous,
  )
  // If any, we prefer names used in pats, from top to bottom
  let eqa = eqns.to_array()
  let mut names2 = names1
  let mut aliasname : @kernel.Name = Anonymous
  for i = eqa.length() - 1; i >= 0; i = i - 1 {
    let (pats, pat_alias, _) = eqa[i]
    names2 = cases_map2(
      (p, na) => merge_name(alias_of_pat, p, na),
      pats,
      names2,
    )
    aliasname = merge_name(x => x, pat_alias, aliasname)
  }
  // Otherwise, we take names from the parameters of the constructor but
  // avoiding conflicts with user ids
  let mut allvars = avoid
  for e in eqns {
    for id in e.2.rhs.avoid_ids {
      allvars = allvars.insert(id)
    }
  }
  let sa = sign.rev().to_array()
  let na2 = names2.to_array()
  if sa.length() != na2.length() {
    raise @clib.InvalidArgument("List.fold_left2")
  }
  let mut l : @list.List[@kernel.Name] = @list.List([])
  let mut av = allvars
  for i in 0..<sa.length() {
    let d = sa[i]
    let na = merge_name(
      (decl : @kernel.RelDecl) => {
        let na = decl.name()
        let t = decl.get_type()
        @kernel.Name::Name(
          @engine.next_name_away(@engine.named_hd(env, sigma, t, na), av),
        )
      },
      d,
      na2[i],
    )
    l = l.prepend(na)
    av = match na {
      Name(id) => av.insert(id)
      Anonymous => abort("Anomaly: Name.get_id")
    }
  }
  (l, aliasname)
}

// Recovering names for variables pushed to the rhs' environment --------------------

///|
/// [recover_initial_subpattern_names]
fn recover_initial_subpattern_names(
  names : @list.List[@kernel.Name],
  sign : @list.List[@kernel.RelDecl],
) -> @list.List[@kernel.RelDecl] raise {
  cases_map2(cases_set_name, names, sign)
}

///|
/// [recover_and_adjust_alias_names (_, avoid) names sign]
fn recover_and_adjust_alias_names(
  names : @list.List[CasesPattern],
  sign : @list.List[@kernel.RelDecl],
) -> (@list.List[CasesPattern], @list.List[@kernel.RelDecl]) {
  fn aux(
    names : @list.List[CasesPattern],
    sign : @list.List[@kernel.RelDecl],
  ) -> @list.List[(CasesPattern, @kernel.RelDecl)] {
    match (names, sign) {
      (Empty, Empty) => @list.List([])
      (More(x, tail=names), More(LocalAssum(x2, t), tail=sign)) =>
        aux(names, sign).prepend(
          (x, LocalAssum({ ..x2, name: alias_of_pat(x), }, t)),
        )
      (names, More(LocalDef(na, _, _) as decl, tail=sign)) =>
        aux(names, sign).prepend((@lib.DAst::make(PatVar(na.name)), decl))
      _ => abort("Assert_failure: Cases.recover_and_adjust_alias_names")
    }
  }

  aux(names, sign).unzip()
}

///|
/// [push_rels_eqn sigma sign eqn]
fn[A] push_rels_eqn(
  sigma : @engine.EvarMap,
  sign : @list.List[@kernel.RelDecl],
  eqn : Equation[A],
) -> Equation[A] raise {
  {
    ..eqn,
    rhs: {
      ..eqn.rhs,
      rhs_env: eqn.rhs.rhs_env.push_rel_context(sigma, cases_rc(sign)).1,
    },
  }
}

///|
/// [push_rels_eqn_with_names sigma sign eqn]
fn[A] push_rels_eqn_with_names(
  sigma : @engine.EvarMap,
  sign : @list.List[@kernel.RelDecl],
  eqn : Equation[A],
) -> Equation[A] raise {
  let subpats = eqn.patterns.take(sign.length()).rev()
  let subpatnames = subpats.map(alias_of_pat)
  let sign = recover_initial_subpattern_names(subpatnames, sign)
  push_rels_eqn(sigma, sign, eqn)
}

///|
/// [push_generalized_decl_eqn env sigma n decl eqn]
fn[A] push_generalized_decl_eqn(
  sigma : @engine.EvarMap,
  n : Int32,
  decl : @kernel.RelDecl,
  eqn : Equation[A],
) -> Equation[A] raise {
  match decl.name() {
    Anonymous => push_rels_eqn(sigma, @list.List::singleton(decl), eqn)
    Name(_) => {
      let rhs_env = eqn.rhs.rhs_env.env()
      let na : @kernel.Name = match rhs_env.lookup_rel(n).name() {
        Name(id) as na => {
          let (k, _, _) = @engine.lookup_rel_id(id, rhs_env.rel_context())
          if k == n {
            na
          } else {
            Anonymous
          }
        }
        Anonymous => Anonymous
      }
      push_rels_eqn(sigma, @list.List::singleton(cases_set_name(na, decl)), eqn)
    }
  }
}

///|
/// [drop_alias_eqn eqn]
fn[A] drop_alias_eqn(eqn : Equation[A]) -> Equation[A] raise {
  match eqn.alias_stack {
    More(_, tail=rest) => { ..eqn, alias_stack: rest, }
    Empty => raise Failure("tl")
  }
}

///|
/// [push_alias_eqn sigma alias eqn]
fn[A] push_alias_eqn(
  sigma : @engine.EvarMap,
  alias_ : @kernel.RelDecl,
  eqn : Equation[A],
) -> Equation[A] raise {
  let aliasname = match eqn.alias_stack {
    More(a, tail=_) => a
    Empty => raise Failure("hd")
  }
  let eqn = drop_alias_eqn(eqn)
  let alias_ = cases_set_name(aliasname, alias_)
  push_rels_eqn(sigma, @list.List::singleton(alias_), eqn)
}
