// Port of pretyping/tacred.ml (part 1): evaluable references, the
// elimination-constant machinery and the "simpl" reduction engine. Part 2
// (tacred_part2.mbt) has red_product, hnf, simpl, contextual reduction,
// unfold, fold, cbv wrappers, pattern and the reduce_to_* functions.
//
// Deviations / notes:
// * [type reduction_tactic_error] is [ReductionTacticErrorKind] (the name
//   [ReductionTacticError] is taken by the suberror, as for
//   [PretypeErrorKind]); [type 'a change] is [Change[A]];
//   [change_function] is [ChangeFunction] (a raising closure).
// * OCaml [reduction_function]s are uncurried functions
//   [(env, sigma, c) -> c raise]; functions returning a
//   [reduction_function] take its arguments directly (e.g.
//   [unfoldn(l, env, sigma, c)], [cbv_norm_flags(flags, strong~, env,
//   sigma, c)]). [contextually] / [e_contextually] return closures.
// * Most functions are [raise]: [EConstr.lookup_constant] and
//   [constant_value_in] raise, as do the stubs of other modules.
// * [Not_found] raised by [lookup_named] / [lookup_rel] (unbound variable
//   or de Bruijn index) is [@library.NotFound]; [compute_recursive_wrapper]
//   catches it as in OCaml, other callers let it propagate.
// * The private exceptions [Elimconst] / [NotEvaluable] / [NotStepReducible]
//   are the suberrors [Elimconst] (reductionops.mbt, same meaning),
//   [TacredNotEvaluable] and [TacredNotStepReducible].
// * [CacheTable] (keyed by constant and universe instance, compared
//   structurally) is a [Map]; [simpl_infos] shares its caches between
//   copies, as the OCaml record copy shares its hash tables.
// * [Environ.QConstant.equal] & co. are structural equalities (see
//   evaluable.mbt). [Cpred.diff] is [tacred_pred_diff].
// * [List.firstn] / [List.nth] on too short lists (which does not happen
//   on well-typed terms) raise [Failure] as in OCaml, except where a length
//   test just before makes them provably safe ([abort]); [destCase] /
//   [destFix] use the engine's [dest_*] and propagate [DestKO].
// * Private helpers whose OCaml names clash with public names of the
//   package are prefixed: [tacred_contract_fix], [tacred_contract_cofix],
//   [tacred_beta_applist], [tacred_whd_construct], ...
// * [NotEvaluableRef] printer: if printing the reference raises
//   (e.g. [NotFound]), the handler declines ([None]) instead of letting
//   the exception escape from the printer.

///|
/// [reduction_tactic_error]
pub(all) enum ReductionTacticErrorKind {
  InvalidAbstraction(
    @kernel.Env,
    @engine.EvarMap,
    @kernel.Constr,
    (@kernel.Env, @kernel.TypeErrorKind),
  )
}

///|
/// ['a change]
pub(all) enum Change[A] {
  NoChange
  Changed(A)
}

///|
/// [change_function]
pub type ChangeFunction = (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> Change[
  (@engine.EvarMap, @kernel.Constr),
] raise

///|
/// [exception ReductionTacticError]
pub(all) suberror ReductionTacticError {
  ReductionTacticError(ReductionTacticErrorKind)
}

///|
/// [exception NotEvaluableRef]
pub(all) suberror NotEvaluableRef {
  NotEvaluableRef(@kernel.GlobRef)
}

///|
/// [exception NotInductive]
pub(all) suberror NotInductive {
  NotInductive(@kernel.Env, @engine.EvarMap, @kernel.Constr)
}

///|
/// [exception NotEvaluable] (private)
priv suberror TacredNotEvaluable

///|
/// [exception NotStepReducible] (private)
priv suberror TacredNotStepReducible

///|
fn init_tacred() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      NotEvaluableRef(r) =>
        try
          @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), r)
        catch {
          _ => None
        } noraise {
          pr =>
            Some(
              @lib.str("Cannot coerce") +
              @lib.spc() +
              pr +
              @lib.spc() +
              @lib.str("to an evaluable reference."),
            )
        }
      _ => None
    }
  })
}

///|
/// [subst_evaluable_reference]: here the semantics is completely unclear.
/// What does "Hint Unfold t" means when "t" is a parameter? Does the user
/// mean "Unfold X.t" or does she mean "Unfold y" where X.t is later on
/// instantiated with y? I choose the first interpretation (i.e. an
/// evaluable reference is never expanded).
pub fn subst_evaluable_reference(
  subst : @kernel.Substitution,
  e : EvaluableRef,
) -> EvaluableRef {
  evaluable_map(
    id => id,
    c => @kernel.subst_constant(subst, c),
    p => @kernel.subst_proj_repr(subst, p),
    e,
  )
}

///|
/// [error_not_evaluable ?loc r]
pub fn[A] error_not_evaluable(loc? : @lib.Loc, r : @kernel.GlobRef) -> A raise {
  @lib.Loc::raise_with_loc(NotEvaluableRef(r), loc?)
}

///|
/// [evaluable_constant]
fn tacred_evaluable_constant(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  kn : @kernel.Constant,
) -> Bool raise {
  let cb = @engine.lookup_constant(env, sigma, kn)
  match cb.const_body {
    Def(_) => true
    OpaqueDef(_) => false
    Undef(_) | Primitive(_) | Symbol(_) => false
  }
}

///|
/// [is_evaluable_const]
fn tacred_is_evaluable_const(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst : @kernel.Constant,
) -> Bool raise {
  is_transparent(env, EvalConstRef(cst)) &&
  tacred_evaluable_constant(env, sigma, cst)
}

///|
/// [is_evaluable_var]
fn tacred_is_evaluable_var(env : @kernel.Env, id : String) -> Bool {
  is_transparent(env, EvalVarRef(id)) && env.evaluable_named(id)
}

///|
/// [is_evaluable_projection]
fn tacred_is_evaluable_projection(
  env : @kernel.Env,
  p : @kernel.ProjRepr,
) -> Bool {
  is_transparent(env, EvalProjectionRef(p))
}

///|
/// [is_evaluable env sigma r]
pub fn is_evaluable(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : EvaluableRef,
) -> Bool raise {
  match r {
    EvalConstRef(cst) => tacred_is_evaluable_const(env, sigma, cst)
    EvalVarRef(id) => tacred_is_evaluable_var(env, id)
    EvalProjectionRef(p) => tacred_is_evaluable_projection(env, p)
  }
}

///|
/// [evaluable_of_global_reference ?loc r]: succeeds for any constant or
/// variable even if marked opaque or otherwise not evaluable.
pub fn evaluable_of_global_reference(
  loc? : @lib.Loc,
  r : @kernel.GlobRef,
) -> EvaluableRef raise {
  match r {
    ConstRef(cst) =>
      match PrimitiveProjections::find_opt(cst) {
        None => EvalConstRef(cst)
        Some(p) => EvalProjectionRef(p)
      }
    VarRef(id) => EvalVarRef(id)
    r => error_not_evaluable(loc?, r)
  }
}

///|
/// [soft_evaluable_of_global_reference]
#deprecated("(9.3) Use evaluable_of_global_reference.")
pub fn soft_evaluable_of_global_reference(
  loc? : @lib.Loc,
  r : @kernel.GlobRef,
) -> EvaluableRef raise {
  evaluable_of_global_reference(loc?, r)
}

///|
/// [global_of_evaluable_reference]
pub fn global_of_evaluable_reference(
  env : @kernel.Env,
  e : EvaluableRef,
) -> @kernel.GlobRef {
  match e {
    EvalConstRef(cst) => ConstRef(cst)
    EvalVarRef(id) => VarRef(id)
    EvalProjectionRef(p) => ConstRef(env.projection_repr_constant(p))
  }
}

///|
/// [evaluable_reference]
priv enum TacredEvalRef {
  EvalConst(@kernel.Constant)
  EvalVar(String)
  EvalRel(Int32)
  EvalEvar((Int32, @clib.SList[@kernel.Constr]))
}

///|
/// [evaluable_reference_eq]
fn tacred_evaluable_reference_eq(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  r1 : TacredEvalRef,
  r2 : TacredEvalRef,
) -> Bool {
  match (r1, r2) {
    (EvalConst(c1), EvalConst(c2)) => c1 == c2
    (EvalVar(id1), EvalVar(id2)) => id1 == id2
    (EvalRel(i1), EvalRel(i2)) => i1 == i2
    (EvalEvar(e1), EvalEvar(e2)) =>
      @engine.eq_constr_e(sigma, @engine.mk_evar(e1), @engine.mk_evar(e2))
    _ => false
  }
}

///|
/// [mkEvalRef]
fn tacred_mk_eval_ref(
  r : TacredEvalRef,
  u : @kernel.Instance,
) -> @kernel.Constr {
  match r {
    EvalConst(cst) => @engine.mk_const_u(cst, u)
    EvalVar(id) => @engine.mk_var(id)
    EvalRel(n) => @engine.mk_rel(n)
    EvalEvar(ev) => @engine.mk_evar(ev)
  }
}

///|
/// [isEvalRef]
fn tacred_is_eval_ref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool raise {
  match @engine.kind(sigma, c) {
    Const(sp, _) => is_evaluable(env, sigma, EvalConstRef(sp))
    Var(id) => is_evaluable(env, sigma, EvalVarRef(id))
    Rel(_) | Evar(_, _) => true
    _ => false
  }
}

///|
/// [isTransparentEvalRef]
fn tacred_is_transparent_eval_ref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ts : @kernel.TransparentState,
  c : @kernel.Constr,
) -> Bool raise {
  match @engine.kind(sigma, c) {
    Const(cst, _) =>
      is_evaluable(env, sigma, EvalConstRef(cst)) &&
      PrimitiveProjections::is_transparent_constant(ts, cst)
    Var(id) =>
      is_evaluable(env, sigma, EvalVarRef(id)) && ts.is_transparent_variable(id)
    Rel(_) => true
    Evar(_, _) => false // undefined
    _ => false
  }
}

///|
/// [destEvalRefU]
fn tacred_dest_eval_ref_u(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (TacredEvalRef, @kernel.Instance) {
  match @engine.kind(sigma, c) {
    Const(cst, u) => (EvalConst(cst), u)
    Var(id) => (EvalVar(id), @engine.EInstance::empty())
    Rel(n) => (EvalRel(n), @engine.EInstance::empty())
    Evar(e, args) => (EvalEvar((e, args)), @engine.EInstance::empty())
    _ => abort("Anomaly: Not an unfoldable reference.")
  }
}

///|
/// [CacheTable]: keyed by constant and (normalised) universe instance, with
/// [Constant.UserOrd] (the key is the user name of the constant).
/// (WARNING if we used canonical names and had [M.x := N.x], unfolding
/// M.x first would put [M.x -> N.x] in the cache, then trying to unfold
/// N.x would return N.x, i.e. loop.)
type TacredCacheTable[V] = Map[(@kernel.KerName, @kernel.Instance), V]

///|
/// [constant_opt_value_in]
fn tacred_constant_opt_value_in(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cu : (@kernel.Constant, @kernel.Instance),
) -> @kernel.Constr? raise {
  try @engine.constant_value_in(env, sigma, cu) catch {
    @kernel.NotEvaluableConst(_) => None
    e => raise e
  } noraise {
    c => Some(c)
  }
}

///|
/// [env |> lookup_named id |> NamedDecl.get_value]
fn tacred_named_value(
  env : @kernel.Env,
  id : String,
) -> @kernel.Constr? raise @library.NotFound {
  match @engine.lookup_named(id, env) {
    Some(d) => d.get_value()
    None => raise @library.NotFound
  }
}

///|
/// [env |> lookup_rel n |> RelDecl.get_value |> Option.map (Vars.lift n)]
fn tacred_rel_value(
  env : @kernel.Env,
  n : Int32,
) -> @kernel.Constr? raise @library.NotFound {
  match @engine.lookup_rel(n, env) {
    Some(d) => d.get_value().map(c => @engine.Vars::lift(n, c))
    None => raise @library.NotFound
  }
}

///|
/// [reference_opt_value]
fn tacred_reference_opt_value(
  cache : TacredCacheTable[@kernel.Constr?],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eval : TacredEvalRef,
  u : @kernel.Instance,
) -> @kernel.Constr? raise {
  match eval {
    EvalConst(cst) => {
      let cu = (cst, @engine.EInstance::kind(sigma, u))
      match cache.get((cu.0.user, cu.1)) {
        Some(v) => v
        None => {
          let v = tacred_constant_opt_value_in(env, sigma, (cst, u))
          cache.set((cu.0.user, cu.1), v)
          v
        }
      }
    }
    EvalVar(id) => tacred_named_value(env, id)
    EvalRel(n) => tacred_rel_value(env, n)
    EvalEvar(ev) =>
      match @engine.kind(sigma, @engine.mk_evar(ev)) {
        Evar(_, _) => None
        c => Some(@engine.of_kind(c))
      }
  }
}

///|
/// [reference_value]
fn tacred_reference_value(
  cache : TacredCacheTable[@kernel.Constr?],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : TacredEvalRef,
  u : @kernel.Instance,
) -> @kernel.Constr raise {
  match tacred_reference_opt_value(cache, env, sigma, c, u) {
    None => raise TacredNotEvaluable
    Some(d) => d
  }
}

// Reduction of constants hiding a fixpoint (e.g. for "simpl" tactic).
// One reuses the name of the function after reduction of the fixpoint.

///|
/// [fix_refolding]
priv struct TacredFixRefolding {
  refolding_names : Array[(TacredEvalRef, @kernel.Instance)?]
  refolding_wrapper_data : @list.List[(Int32, @kernel.Constr)]
  expected_args : Int32
}

///|
/// [fix_evaluation_data]
priv struct TacredFixEvaluationData {
  trigger_min_args : Int32
  refolding_target : TacredEvalRef
  refolding_data : TacredFixRefolding
}

///|
/// [constant_elimination]
priv enum TacredConstantElimination {
  EliminationFix(TacredFixEvaluationData)
  EliminationCases(@kernel.Constr, Int32)
  EliminationProj(@kernel.Constr, Int32)
  NotAnElimination(@kernel.Constr)
  NotAnEliminationConstant
}

///|
/// [constant_coelimination]
priv enum TacredConstantCoelimination {
  CoEliminationCoFix(TacredFixEvaluationData)
  CoEliminationConstruct(@kernel.Constr)
  CoEliminationPrimitive(@kernel.Constr)
  NotACoElimination(@kernel.Constr)
  NotACoEliminationConstant
}

///|
/// [simpl_infos]
priv struct TacredSimplInfos {
  constant_body_cache : TacredCacheTable[@kernel.Constr?]
  elim_cache : TacredCacheTable[TacredConstantElimination]
  coelim_cache : TacredCacheTable[TacredConstantCoelimination]
  red_behavior : ReductionBehaviourDb
  main_reds : @kernel.Reds
  construct_reds : @kernel.Reds
}

///|
/// [make_simpl_infos]
fn tacred_make_simpl_infos(
  r : (ReductionBehaviourDb, @kernel.Reds, @kernel.Reds),
) -> TacredSimplInfos {
  let (red_behavior, main_reds, construct_reds) = r
  {
    constant_body_cache: Map([]),
    elim_cache: Map([]),
    coelim_cache: Map([]),
    red_behavior,
    main_reds,
    construct_reds,
  }
}

///|
/// [compute_constant_reversibility]: see the comment of
/// [compute_constant_elimination] in tacred.ml.
fn tacred_compute_constant_reversibility(
  sigma : @engine.EvarMap,
  labs : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  args : @list.List[@kernel.Constr],
  fix : @kernel.Constr,
) -> (@list.List[(Int32, @kernel.Constr)], Int32, Int32) raise Elimconst {
  let nlam = labs.length()
  let nargs = args.length()
  if nargs > nlam {
    // Necessary non-linear, thus not reversible
    raise Elimconst
  }
  // Check that arguments are bound by the lambdas, up to a substitution,
  // and that they do not occur elsewhere
  let typed_reversible_args = args.map(d => {
    match @engine.kind(sigma, d) {
      Rel(k) =>
        if @engine.Vars::noccurn(sigma, k, fix) && k <= nlam {
          // Bound in labs and occurring only in args
          match labs.nth(k - 1) {
            Some(p) => (k, p.1)
            None => abort("List.nth")
          }
        } else {
          raise Elimconst
        }
      _ => raise Elimconst
    }
  })
  let reversible_rels = typed_reversible_args.map(p => p.0)
  let seen : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::from_iter(
    reversible_rels.iter(),
  )
  if seen.length() != reversible_rels.length() {
    raise Elimconst
  }
  // Lambda's that are not used should not depend on those that are used
  // and that will thus be different in the recursive calls
  for i, p in labs {
    if !reversible_rels.contains(i + 1) {
      for fv in @engine.free_rels(sigma, p.1) {
        if reversible_rels.contains(fv + i + 1) {
          raise Elimconst
        }
      }
    }
  }
  (typed_reversible_args, nlam, nargs)
}

///|
/// [check_fix_reversibility]
fn tacred_check_fix_reversibility(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  _u : @kernel.Instance,
  labs : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  args : @list.List[@kernel.Constr],
  minarg : Int32,
  refs : Array[(TacredEvalRef, @kernel.Instance)?],
  fix : @kernel.Fixpoint,
) -> TacredFixEvaluationData raise Elimconst {
  let (li, nlam, nargs) = tacred_compute_constant_reversibility(
    sigma,
    labs,
    args,
    @engine.mk_fix(fix),
  )
  let k = fix.recindxs[fix.index]
  let refolding_data : TacredFixRefolding = {
    refolding_names: refs,
    refolding_wrapper_data: li,
    expected_args: nlam,
  }
  if k < nargs {
    // Such an optimisation would need eta-expansion
    {
      trigger_min_args: tacred_max(minarg, nlam),
      refolding_target: ref_,
      refolding_data,
    }
  } else {
    {
      trigger_min_args: tacred_max(minarg, nlam - nargs + k + 1),
      refolding_target: ref_,
      refolding_data,
    }
  }
}

///|
/// [check_cofix_reversibility]
fn tacred_check_cofix_reversibility(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  _u : @kernel.Instance,
  labs : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  args : @list.List[@kernel.Constr],
  minarg : Int32,
  refs : Array[(TacredEvalRef, @kernel.Instance)?],
  cofix : @kernel.CoFixpoint,
) -> TacredFixEvaluationData raise Elimconst {
  let (li, nlam, _nargs) = tacred_compute_constant_reversibility(
    sigma,
    labs,
    args,
    @engine.mk_cofix(cofix),
  )
  let refolding_data : TacredFixRefolding = {
    refolding_names: refs,
    refolding_wrapper_data: li,
    expected_args: nlam,
  }
  {
    // Does not matter; will be maximally applied anyway
    trigger_min_args: tacred_max(minarg, nlam),
    refolding_target: ref_,
    refolding_data,
  }
}

///|
/// [compute_recursive_wrapper]
fn tacred_compute_recursive_wrapper(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
) -> (
  @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  @list.List[@kernel.Constr],
)? raise {
  let v = tacred_reference_opt_value(
    infos.constant_body_cache,
    env,
    sigma,
    ref_,
    u,
  ) catch {
    @library.NotFound => return None // Undefined ref
    e => raise e
  }
  match v {
    None => None
    Some(c) => {
      let (labs, ccl) = whd_decompose_lambda(env, sigma, c)
      let (_, l) = whd_stack_gen(infos.main_reds, env, sigma, ccl)
      Some((labs, l))
    }
  }
}

///|
/// [invert_recursive_names]: heuristic to look if global names are
/// associated to other components of a mutual fixpoint.
fn tacred_invert_recursive_names(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
  names : Array[@kernel.BinderAnnot],
  i : Int32,
) -> (
  @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  @list.List[@kernel.Constr],
  Array[(TacredEvalRef, @kernel.Instance)?],
) raise {
  let (labs, l) = match
    tacred_compute_recursive_wrapper(infos, env, sigma, ref_, u) {
    None => abort("assert false")
    Some(x) => x
  }
  let make_name = (j : Int32) => {
    if i == j {
      return Some((ref_, u))
    }
    match names[j].name {
      Anonymous => None // should not happen
      Name(id) => {
        let refi = match ref_ {
          EvalRel(_) | EvalEvar(_) => None
          EvalVar(_) => Some(EvalVar(id))
          EvalConst(kn) => {
            let kn = kn.change_label(id)
            if env.mem_constant(kn) {
              Some(EvalConst(kn))
            } else {
              None
            }
          }
        }
        match refi {
          None => None
          Some(ref_) =>
            match tacred_compute_recursive_wrapper(infos, env, sigma, ref_, u) {
              None => None
              Some((labs2, l2)) => {
                let eq_constr = (c1, c2) => @engine.eq_constr_e(sigma, c1, c2)
                if tacred_list_equal(labs2, labs, (p1, p2) => {
                    eq_constr(p1.1, p2.1)
                  }) &&
                  tacred_list_equal(l, l2, eq_constr) {
                  Some((ref_, u))
                } else {
                  None
                }
              }
            }
        }
      }
    }
  }
  let a = []
  for j in 0..<names.length() {
    a.push(make_name(j))
  }
  (labs, l, a)
}

///|
/// [List.equal]
fn[A] tacred_list_equal(
  l1 : @list.List[A],
  l2 : @list.List[A],
  eq : (A, A) -> Bool,
) -> Bool {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(a, tail=r1), More(b, tail=r2)) =>
      eq(a, b) && tacred_list_equal(r1, r2, eq)
    _ => false
  }
}

///|
/// [deactivate_delta]: act both on Delta and transparent state as not all
/// reduction functions work the same.
fn tacred_deactivate_delta(allowed_reds : @kernel.Reds) -> @kernel.Reds {
  allowed_reds
  .sub(@kernel.fDELTA)
  .add_transparent(@kernel.transparent_state_empty)
}

///|
/// [compute_constant_elimination]: stepwise expands an arbitrary long
/// sequence of reversible constants, eventually refolding to the initial
/// constant for unary fixpoints and to the last constant encapsulating the
/// Fix for mutual fixpoints.
fn tacred_compute_constant_elimination(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
) -> TacredConstantElimination raise {
  match
    tacred_reference_opt_value(infos.constant_body_cache, env, sigma, ref_, u) {
    None => NotAnEliminationConstant
    Some(c) =>
      match
        tacred_elim_srec(
          infos,
          sigma,
          ref_,
          u,
          env,
          @list.List([]),
          ref_,
          u,
          false,
          c,
          stack_empty(),
        ) {
        NotAnEliminationConstant => NotAnElimination(c)
        e => e
      }
  }
}

///|
/// The [srec] loop of [compute_constant_elimination].
fn tacred_elim_srec(
  infos : TacredSimplInfos,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
  env : @kernel.Env,
  all_abs : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  lastref : TacredEvalRef,
  lastu : @kernel.Instance,
  onlyproj : Bool,
  c : @kernel.Constr,
  stk : Stack,
) -> TacredConstantElimination raise {
  let allowed_reds_no_delta = tacred_deactivate_delta(infos.main_reds)
  let (c2, args) = whd_stack_gen(allowed_reds_no_delta, env, sigma, c)
  // We now know that the initial [ref] evaluates to [fun all_abs => c' args]
  // and that the last visited name in the evaluation is [lastref]
  match @engine.kind(sigma, c2) {
    Lambda(id, t, g) => {
      guard args.is_empty() && stack_is_empty(stk) else {
        abort("assert failure")
      }
      tacred_elim_srec(
        infos,
        sigma,
        ref_,
        u,
        @engine.push_rel(LocalAssum(id, t), env),
        all_abs.prepend((id, t)),
        lastref,
        lastu,
        onlyproj,
        g,
        stack_empty(),
      )
    }
    Fix(fix) if !onlyproj => {
      let n_all_abs = all_abs.length()
      let nbfix = fix.recindxs.length()
      if nbfix == 1 {
        // Try to refold to [ref]
        let refs = [Some((ref_, u))]
        try
          tacred_check_fix_reversibility(
            env, sigma, ref_, u, all_abs, args, n_all_abs, refs, fix,
          )
        catch {
          Elimconst => NotAnEliminationConstant
        } noraise {
          d => EliminationFix(d)
        }
      } else {
        // Try to refold to [lastref]
        let (last_labs, last_args, names) = tacred_invert_recursive_names(
          infos,
          env,
          sigma,
          lastref,
          lastu,
          fix.decl.names,
          fix.index,
        )
        try
          tacred_check_fix_reversibility(
            env, sigma, lastref, lastu, last_labs, last_args, n_all_abs, names, fix,
          )
        catch {
          Elimconst => NotAnEliminationConstant
        } noraise {
          d => EliminationFix(d)
        }
      }
    }
    Case(_, _, _, _, _, d, _) if @engine.is_rel(sigma, d) && !onlyproj =>
      EliminationCases(
        @engine.it_mk_lambda(
          stack_zip(sigma, (c2, stack_append_app_list(args, stk))),
          all_abs,
        ),
        all_abs.length(),
      )
    Case(ci, u2, pms, p, iv, d, lf) =>
      tacred_elim_srec(
        infos,
        sigma,
        ref_,
        u,
        env,
        all_abs,
        lastref,
        lastu,
        true,
        d,
        stack_append_app_list(args, stk).prepend(
          SCase(mk_case_stk(ci, u2, pms, p, iv, lf)),
        ),
      )
    Proj(_, _, d) if @engine.is_rel(sigma, d) =>
      EliminationProj(
        @engine.it_mk_lambda(
          stack_zip(sigma, (c2, stack_append_app_list(args, stk))),
          all_abs,
        ),
        all_abs.length(),
      )
    _ =>
      if tacred_is_transparent_eval_ref(
          env,
          sigma,
          infos.main_reds.transparent(),
          c2,
        ) {
        // Continue stepwise unfolding from [c' args]
        let (ref2, u2) = tacred_dest_eval_ref_u(sigma, c2)
        match
          tacred_reference_opt_value(
            infos.constant_body_cache,
            env,
            sigma,
            ref2,
            u2,
          ) {
          None => NotAnEliminationConstant // e.g. if a rel
          Some(c) =>
            tacred_elim_srec(
              infos,
              sigma,
              ref_,
              u,
              env,
              all_abs,
              ref2,
              u2,
              onlyproj,
              @engine.applist(c, args),
              stk,
            )
        }
      } else {
        NotAnEliminationConstant
      }
  }
}

///|
/// [compute_constant_coelimination]: stepwise expands an arbitrary long
/// sequence of reversible constants, eventually refolding to the initial
/// constant for unary cofixpoints and to the last constant encapsulating
/// the CoFix for mutual cofixpoints.
fn tacred_compute_constant_coelimination(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
) -> TacredConstantCoelimination raise {
  match
    tacred_reference_opt_value(infos.constant_body_cache, env, sigma, ref_, u) {
    None => NotACoEliminationConstant
    Some(c) =>
      match
        tacred_coelim_srec(
          infos,
          sigma,
          ref_,
          u,
          env,
          @list.List([]),
          ref_,
          u,
          c,
        ) {
        NotACoEliminationConstant => NotACoElimination(c)
        e => e
      }
  }
}

///|
/// The [srec] loop of [compute_constant_coelimination].
fn tacred_coelim_srec(
  infos : TacredSimplInfos,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
  env : @kernel.Env,
  all_abs : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  lastref : TacredEvalRef,
  lastu : @kernel.Instance,
  c : @kernel.Constr,
) -> TacredConstantCoelimination raise {
  let allowed_reds_no_delta = tacred_deactivate_delta(infos.construct_reds)
  let (c2, args) = whd_stack_gen(allowed_reds_no_delta, env, sigma, c)
  match @engine.kind(sigma, c2) {
    Lambda(id, t, g) => {
      guard args.is_empty() else { abort("assert failure") }
      tacred_coelim_srec(
        infos,
        sigma,
        ref_,
        u,
        @engine.push_rel(LocalAssum(id, t), env),
        all_abs.prepend((id, t)),
        lastref,
        lastu,
        g,
      )
    }
    Construct(_, _) =>
      CoEliminationConstruct(
        @engine.it_mk_lambda(@engine.applist(c2, args), all_abs),
      )
    Int(_) | Float(_) | String(_) | Array(_, _, _, _) =>
      // reduced by primitives
      CoEliminationPrimitive(
        @engine.it_mk_lambda(@engine.applist(c2, args), all_abs),
      )
    CoFix(cofix) => {
      let n_all_abs = all_abs.length()
      let nbfix = cofix.decl.names.length()
      if nbfix == 1 {
        // Try to refold to [ref]
        let refs = [Some((ref_, u))]
        try
          tacred_check_cofix_reversibility(
            env, sigma, ref_, u, all_abs, args, n_all_abs, refs, cofix,
          )
        catch {
          Elimconst => NotACoEliminationConstant
        } noraise {
          d => CoEliminationCoFix(d)
        }
      } else {
        // Try to refold to [lastref]
        let (last_labs, last_args, names) = tacred_invert_recursive_names(
          infos,
          env,
          sigma,
          lastref,
          lastu,
          cofix.decl.names,
          cofix.index,
        )
        try
          tacred_check_cofix_reversibility(
            env, sigma, lastref, lastu, last_labs, last_args, n_all_abs, names, cofix,
          )
        catch {
          Elimconst => NotACoEliminationConstant
        } noraise {
          d => CoEliminationCoFix(d)
        }
      }
    }
    _ =>
      if tacred_is_transparent_eval_ref(
          env,
          sigma,
          infos.construct_reds.transparent(),
          c2,
        ) {
        // Continue stepwise unfolding from [c' args]
        let (ref2, u2) = tacred_dest_eval_ref_u(sigma, c2)
        match
          tacred_reference_opt_value(
            infos.constant_body_cache,
            env,
            sigma,
            ref2,
            u2,
          ) {
          None => NotACoEliminationConstant // e.g. if a rel
          Some(c) =>
            tacred_coelim_srec(
              infos,
              sigma,
              ref_,
              u,
              env,
              all_abs,
              ref2,
              u2,
              @engine.applist(c, args),
            )
        }
      } else {
        NotACoEliminationConstant
      }
  }
}

///|
/// [compute_reference_elimination]
fn tacred_compute_reference_elimination(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
) -> TacredConstantElimination raise {
  match ref_ {
    EvalConst(cst) => {
      let cu = (cst, @engine.EInstance::kind(sigma, u))
      match infos.elim_cache.get((cu.0.user, cu.1)) {
        Some(v) => v
        None => {
          let v = tacred_compute_constant_elimination(
            infos, env, sigma, ref_, u,
          )
          infos.elim_cache.set((cu.0.user, cu.1), v)
          v
        }
      }
    }
    _ => tacred_compute_constant_elimination(infos, env, sigma, ref_, u)
  }
}

///|
/// [compute_reference_coelimination]
fn tacred_compute_reference_coelimination(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
) -> TacredConstantCoelimination raise {
  match ref_ {
    EvalConst(cst) => {
      let cu = (cst, @engine.EInstance::kind(sigma, u))
      match infos.coelim_cache.get((cu.0.user, cu.1)) {
        Some(v) => v
        None => {
          let v = tacred_compute_constant_coelimination(
            infos, env, sigma, ref_, u,
          )
          infos.coelim_cache.set((cu.0.user, cu.1), v)
          v
        }
      }
    }
    _ => tacred_compute_constant_coelimination(infos, env, sigma, ref_, u)
  }
}

///|
/// [substl_with_function subst sigma constr]
fn tacred_substl_with_function(
  subst : @list.List[@kernel.Constr],
  sigma : @engine.EvarMap,
  constr : @kernel.Constr,
) -> @kernel.Constr {
  let v = subst.to_array()
  fn subst_total(k : Int32, c : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(sigma, c) {
      Rel(i) if k < i =>
        if i <= k + v.length() {
          // A recursive call
          @engine.Vars::lift(k, v[i - k - 1])
        } else {
          // A variable bound beyond the scope of the fix
          @engine.mk_rel(i - v.length())
        }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(tv, c => @engine.kind(sigma, c), _ => true, c => {
          subst_total(k, c)
        })
      _ => @engine.map_with_binders_e(sigma, k => k + 1, subst_total, k, c)
    }
  }

  subst_total(0, constr)
}

///|
/// ['a fix_reduction_result]
priv enum TacredFixResult[A] {
  NotReducible
  Reduced(A)
}

///|
/// [mkLambda_with_eta]
fn tacred_mk_lambda_with_eta(
  sigma : @engine.EvarMap,
  x : @kernel.BinderAnnot,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let (f, args) = @engine.decompose_app_list(sigma, c)
  if args.is_empty() {
    @engine.mk_lambda(x, t, c)
  } else {
    let args = args.to_array()
    let b = args[args.length() - 1]
    let args = @list.List(args[0:args.length() - 1])
    if @engine.is_rel_n(sigma, 1, b) {
      @engine.applist(f, args.map(a => @engine.Vars::lift(-1, a)))
    } else {
      @engine.mk_lambda(x, t, c)
    }
  }
}

///|
/// [List.firstn]
fn[A] tacred_firstn(n : Int32, l : @list.List[A]) -> @list.List[A] raise {
  guard n <= l.length() else { raise Failure("List.firstn") }
  l.take(n)
}

///|
/// [contract_rec]
fn tacred_contract_rec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : (TacredFixRefolding, @list.List[@kernel.Constr])?,
  nbodies : Int32,
  mk_rec : (Int32) -> @kernel.Constr,
  contract : () -> @kernel.Constr,
  body : @kernel.Constr,
) -> @kernel.Constr raise {
  match f {
    None => contract()
    Some((refold, largs)) => {
      let lv = refold.refolding_wrapper_data
      let n = refold.expected_args
      let lu = tacred_firstn(n, largs)
      let p = lv.length()
      let lyi = lv.map(x => x.0)
      let la = lu.mapi((q, aq) => {
        // k from the comment is q+1
        match lyi.find_index(x => x == n - q) {
          // List.index is 1-based
          Some(idx0) => @engine.mk_rel(p + 1 - (idx0 + 1))
          None => @engine.Vars::lift(p, aq)
        }
      })
      let make_fi = (i : Int32) => {
        match refold.refolding_names[i] {
          None => mk_rec(i)
          Some((ref_, u)) => {
            let body = @engine.applist(tacred_mk_eval_ref(ref_, u), la)
            // List.fold_left_i (fun q c (ij,tij) -> ...) 1 body (List.rev lv)
            let mut c = body
            let mut q = 1
            for x in lv.rev() {
              let (ij, tij) = x
              let subst = tacred_firstn(n - ij, la).map(a => {
                @engine.Vars::lift(-q, a)
              })
              let tij2 = @engine.Vars::substl(subst.rev().to_array(), tij)
              let xa : @kernel.BinderAnnot = {
                name: Name(@engine.default_dependent_ident),
                relevance: @engine.ERelevance::relevant(),
              } // TODO relevance
              c = tacred_mk_lambda_with_eta(sigma, xa, tij2, c)
              q = q + 1
            }
            c
          }
        }
      }
      let lbodies = @list.List(Array::makei(nbodies, make_fi))
      let c = tacred_substl_with_function(
        lbodies.rev(),
        sigma,
        nf_beta(env, sigma, body),
      )
      nf_beta(env, sigma, c)
    }
  }
}

///|
/// [contract_fix] of tacred.ml
fn tacred_contract_fix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : (TacredFixRefolding, @list.List[@kernel.Constr])?,
  fixp : @kernel.Fixpoint,
) -> @kernel.Constr raise {
  let bodies = fixp.decl.bodies
  tacred_contract_rec(
    env,
    sigma,
    f,
    bodies.length(),
    i => @engine.mk_fix({ ..fixp, index: i, }),
    () => contract_fix(sigma, fixp),
    bodies[fixp.index],
  )
}

///|
/// [contract_cofix] of tacred.ml
fn tacred_contract_cofix(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : (TacredFixRefolding, @list.List[@kernel.Constr])?,
  cofixp : @kernel.CoFixpoint,
) -> @kernel.Constr raise {
  let bodies = cofixp.decl.bodies
  tacred_contract_rec(
    env,
    sigma,
    f,
    bodies.length(),
    i => @engine.mk_cofix({ ..cofixp, index: i, }),
    () => contract_cofix(sigma, cofixp),
    bodies[cofixp.index],
  )
}

///|
/// [reducible_construct]
fn tacred_reducible_construct(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, c) {
    Construct(_, _) | CoFix(_) => true // reduced by case
    Int(_) | Float(_) | String(_) | Array(_, _, _, _) => true // reduced by primitives
    _ => false
  }
}

///|
/// [eval_kind]
priv enum TacredEvalKind {
  EvEval(TacredEvalRef, @kernel.Instance)
  EvPrim(@kernel.Constant)
  EvSymbol
  EvNone
}

///|
/// [match_eval_ref]
fn tacred_match_eval_ref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  constr : @kernel.Constr,
  stack : @list.List[@kernel.Constr],
) -> TacredEvalKind raise {
  match @engine.kind(sigma, constr) {
    Const(sp, u) => {
      reduction_effect_hook(env, sigma, sp, () => @engine.applist(constr, stack))
      let cb = @engine.lookup_constant(env, sigma, sp)
      match cb.const_body {
        Def(_) =>
          if is_transparent(env, EvalConstRef(sp)) {
            EvEval(EvalConst(sp), u)
          } else {
            EvNone
          }
        Undef(_) | OpaqueDef(_) => EvNone
        Primitive(_) => EvPrim(sp)
        Symbol(_) => EvSymbol
      }
    }
    Var(id) if tacred_is_evaluable_var(env, id) =>
      EvEval(EvalVar(id), @engine.EInstance::empty())
    Rel(i) => EvEval(EvalRel(i), @engine.EInstance::empty())
    Evar(e, args) => EvEval(EvalEvar((e, args)), @engine.EInstance::empty())
    _ => EvNone
  }
}

///|
/// [match_eval_ref_value]
fn tacred_match_eval_ref_value(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  constr : @kernel.Constr,
  stack : @list.List[@kernel.Constr],
) -> @kernel.Constr? raise {
  match @engine.kind(sigma, constr) {
    Const(sp, u) => {
      reduction_effect_hook(env, sigma, sp, () => @engine.applist(constr, stack))
      if is_evaluable(env, sigma, EvalConstRef(sp)) {
        Some(@engine.constant_value_in(env, sigma, (sp, u)))
      } else {
        None
      }
    }
    Proj(p, r, c) if !p.unfolded =>
      if is_evaluable(env, sigma, EvalProjectionRef(p.repr)) {
        Some(@engine.mk_proj(p.unfold(), r, c))
      } else {
        None
      }
    Var(id) =>
      if is_evaluable(env, sigma, EvalVarRef(id)) {
        tacred_named_value(env, id)
      } else {
        None
      }
    Rel(n) => tacred_rel_value(env, n)
    _ => None
  }
}

///|
/// [push_app]
fn tacred_push_app(
  sigma : @engine.EvarMap,
  p : (@kernel.Constr, @list.List[@kernel.Constr]),
) -> (@kernel.Constr, @list.List[@kernel.Constr]) {
  let (hd, stk) = p
  match @engine.kind(sigma, hd) {
    App(hd, args) => {
      let mut accu = stk
      for i = args.length() - 1; i >= 0; i = i - 1 {
        accu = accu.prepend(args[i])
      }
      (hd, accu)
    }
    _ => p
  }
}

///|
/// [recargs]
fn tacred_recargs(
  behavior : ReductionBehaviourDb,
  r : TacredEvalRef,
) -> ReductionBehaviour? {
  match r {
    EvalVar(_) | EvalRel(_) | EvalEvar(_) => None
    EvalConst(c) => ReductionBehaviour::get_from_db(behavior, c)
  }
}

///|
/// [fix_recarg]
fn tacred_fix_recarg(
  fix : @kernel.Fixpoint,
  stack : @list.List[@kernel.Constr],
) -> (Int32, @kernel.Constr)? {
  let bodynum = fix.index
  guard 0 <= bodynum && bodynum < fix.recindxs.length() else {
    abort("assert failure")
  }
  let recargnum = fix.recindxs[bodynum]
  match stack.nth(recargnum) {
    Some(a) => Some((recargnum, a))
    None => None
  }
}

///|
/// [contract_projection]
fn tacred_contract_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : (TacredFixRefolding, @list.List[@kernel.Constr])?,
  pr : (@kernel.Projection, @kernel.Relevance),
  npars~ : Int32,
  s : (@kernel.Constr, @list.List[@kernel.Constr]),
) -> TacredFixResult[@kernel.Constr] raise {
  let (p, r) = pr
  let (hd, args) = s
  match @engine.kind(sigma, hd) {
    Construct(_, _) => {
      let proj_narg = npars + p.arg()
      match args.nth(proj_narg) {
        Some(a) => Reduced(a)
        None => raise Failure("nth")
      }
    }
    CoFix(cofix) => {
      let cofix_def = tacred_contract_cofix(env, sigma, f, cofix)
      // If the cofix_def does not reduce to a constructor, do we really
      // want to say it is Reduced? (see tacred.ml)
      Reduced(@engine.mk_proj(p, r, @engine.applist(cofix_def, args)))
    }
    _ => NotReducible
  }
}

///|
/// [beta_applist] of tacred.ml
fn tacred_beta_applist(
  sigma : @engine.EvarMap,
  accu : @list.List[@kernel.Constr],
  c : @kernel.Constr,
  stk : @list.List[@kernel.Constr],
) -> (@kernel.Constr, @list.List[@kernel.Constr]) {
  match (@engine.kind(sigma, c), stk) {
    (Lambda(_, _, c), More(arg, tail=stk)) =>
      tacred_beta_applist(sigma, accu.prepend(arg), c, stk)
    _ => (@engine.Vars::substl(accu.to_array(), c), stk)
  }
}

///|
/// [whd_nothing_for_iota]
fn tacred_whd_nothing_for_iota(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : (@kernel.Constr, @list.List[@kernel.Constr]),
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  let mut s = s
  while true {
    let (x, stack) = s
    match @engine.kind(sigma, x) {
      Rel(n) =>
        match @engine.lookup_rel(n, env) {
          Some(LocalDef(_, body, _)) => s = (@engine.Vars::lift(n, body), stack)
          Some(_) => return s
          None => raise @library.NotFound
        }
      Var(id) =>
        match @engine.lookup_named(id, env) {
          Some(NLocalDef(_, _, body, _)) => s = (body, stack)
          Some(_) => return s
          None => raise @library.NotFound
        }
      Evar(_, _) | Meta(_) => return s
      Const(cst, u) =>
        match tacred_constant_opt_value_in(env, sigma, (cst, u)) {
          Some(body) => s = (body, stack)
          None => return s
        }
      LetIn(_, b, _, c) =>
        s = tacred_beta_applist(sigma, @list.List([b]), c, stack)
      Cast(c, _, _) => s = (c, stack)
      App(f, cl) => {
        let mut accu = stack
        for i = cl.length() - 1; i >= 0; i = i - 1 {
          accu = accu.prepend(cl[i])
        }
        s = (f, accu)
      }
      Lambda(_, _, c) =>
        match stack {
          More(a, tail=stack) =>
            s = tacred_beta_applist(sigma, @list.List([a]), c, stack)
          Empty => return s
        }
      _ => return s
    }
  }
  s
}

///|
/// [Cpred.diff]
fn tacred_pred_diff(
  s1 : @kernel.Pred[@kernel.KerName],
  s2 : @kernel.Pred[@kernel.KerName],
) -> @kernel.Pred[@kernel.KerName] {
  // diff s1 s2 = inter s1 (complement s2)
  match (s1, s2) {
    (Finite(p), Finite(q)) => Finite(p.difference(q))
    (Finite(p), Cofinite(q)) => Finite(p.intersection(q))
    (Cofinite(p), Finite(q)) => Cofinite(p.union(q))
    (Cofinite(p), Cofinite(q)) => Finite(q.difference(p))
  }
}

///|
/// [make_reds]: the reductions that should be performed as part of the
/// simpl and hnf tactic.
fn tacred_make_reds(
  env : @kernel.Env,
  behavior : ReductionBehaviourDb,
) -> (ReductionBehaviourDb, @kernel.Reds, @kernel.Reds) {
  let simpl_never = behavior.all_never_unfold()
  let transparent_state = env.oracle().get_transp_state()
  let transparent_state_never = {
    ..transparent_state,
    tr_cst: tacred_pred_diff(transparent_state.tr_cst, simpl_never),
  }
  let reds = @kernel.no_red
  let reds = reds.add(@kernel.fDELTA)
  let reds = reds.add(@kernel.fZETA)
  let reds = reds.add(@kernel.fBETA)
  let reds = reds.add_transparent(transparent_state)
  let reds_never = reds.add_transparent(transparent_state_never)
  (behavior, reds_never, reds)
}

///|
/// [descend]
fn tacred_descend(
  cache : TacredCacheTable[@kernel.Constr?],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  target : TacredEvalRef,
  ru : (TacredEvalRef, @kernel.Instance),
  args : @list.List[@kernel.Constr],
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  let (ref_, u) = ru
  let c = tacred_reference_value(cache, env, sigma, ref_, u)
  if tacred_evaluable_reference_eq(env, sigma, ref_, target) {
    (c, args)
  } else {
    let (c2, lrest) = whd_betalet_stack(env, sigma, @engine.applist(c, args))
    tacred_descend(
      cache,
      env,
      sigma,
      target,
      tacred_dest_eval_ref_u(sigma, c2),
      lrest,
    )
  }
}

///|
/// [make_simpl_reds]: the reductions that should be performed as part of
/// the simpl tactic, excluding symbols that have the NeverUnfold flag.
fn tacred_make_simpl_reds(
  env : @kernel.Env,
) -> (ReductionBehaviourDb, @kernel.Reds, @kernel.Reds) {
  tacred_make_reds(env, ReductionBehaviourDb::get())
}

///|
/// [make_hnf_reds]: the reductions that should be performed as part of the
/// hnf tactic.
fn tacred_make_hnf_reds(
  env : @kernel.Env,
) -> (ReductionBehaviourDb, @kernel.Reds, @kernel.Reds) {
  tacred_make_reds(env, ReductionBehaviourDb::empty())
}

///|
/// [List.assign l n e]
fn[A] tacred_list_assign(l : @list.List[A], n : Int32, e : A) -> @list.List[A] {
  l.mapi((i, x) => if i == n { e } else { x })
}

///|
/// [red_elim_const]: contracts iota/fix/cofix redexes hidden behind
/// constants by keeping the name of the constants in the recursive calls;
/// it fails if no redex is around.
fn tacred_red_elim_const(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : TacredEvalRef,
  u : @kernel.Instance,
  largs : @list.List[@kernel.Constr],
) -> TacredFixResult[((@kernel.Constr, @list.List[@kernel.Constr]), Bool)] raise {
  let nargs = largs.length()
  let pre : TacredFixResult[(@list.List[@kernel.Constr], Bool, Bool, Bool)] = match
    tacred_recargs(infos.red_behavior, ref_) {
    None => Reduced((largs, false, false, false))
    Some(NeverUnfold) => NotReducible
    Some(UnfoldWhen({ nargs: Some(n), .. }))
    | Some(UnfoldWhenNoMatch({ nargs: Some(n), .. })) if nargs < n =>
      NotReducible
    Some(UnfoldWhen({ recargs: More(x, tail=l), .. }))
    | Some(UnfoldWhenNoMatch({ recargs: More(x, tail=l), .. })) if nargs <=
      l.fold(init=x, (a, b) => tacred_max(a, b)) => NotReducible
    Some(UnfoldWhen({ recargs, nargs: None, })) =>
      match tacred_reduce_params(infos, env, sigma, largs, recargs) {
        NotReducible => NotReducible
        Reduced(params) => Reduced((params, false, false, false))
      }
    Some(UnfoldWhenNoMatch({ recargs, nargs: None, })) =>
      match tacred_reduce_params(infos, env, sigma, largs, recargs) {
        NotReducible => NotReducible
        Reduced(params) => Reduced((params, false, false, true))
      }
    Some(UnfoldWhen({ recargs, nargs: Some(n), })) => {
      let is_empty = recargs.is_empty()
      match tacred_reduce_params(infos, env, sigma, largs, recargs) {
        NotReducible => NotReducible
        Reduced(params) =>
          Reduced(
            (params, is_empty && nargs >= n, !is_empty && nargs >= n, false),
          )
      }
    }
    Some(UnfoldWhenNoMatch({ recargs, nargs: Some(n), })) => {
      let is_empty = recargs.is_empty()
      match tacred_reduce_params(infos, env, sigma, largs, recargs) {
        NotReducible => NotReducible
        Reduced(params) =>
          Reduced(
            (params, is_empty && nargs >= n, !is_empty && nargs >= n, true),
          )
      }
    }
  }
  guard pre is Reduced((largs, unfold_anyway, unfold_nonelim, nocase)) else {
    return NotReducible
  }
  let ans : TacredFixResult[
    ((@kernel.Constr, @list.List[@kernel.Constr]), Bool),
  ] = match tacred_compute_reference_elimination(infos, env, sigma, ref_, u) {
    EliminationCases(c, n) if nargs >= n => {
      let (c2, stack) = tacred_whd_nothing_for_iota(env, sigma, (c, largs))
      match @engine.dest_case(sigma, c2) {
        Case(ci, u2, pms, p, iv, d, lf) =>
          match
            tacred_reduce_case(infos, env, sigma, ci, u2, pms, p, iv, d, lf) {
            NotReducible => NotReducible
            Reduced(ans) => Reduced(((ans, stack), nocase))
          }
        _ => raise @kernel.DestKO
      }
    }
    EliminationProj(c, n) if nargs >= n => {
      let (c2, stack) = tacred_whd_nothing_for_iota(env, sigma, (c, largs))
      match tacred_reduce_nested_projection(infos, env, sigma, c2) {
        NotReducible => NotReducible
        Reduced(ans) => Reduced(((ans, stack), nocase))
      }
    }
    EliminationFix(d) if nargs >= d.trigger_min_args => {
      let s = tacred_descend(
        infos.constant_body_cache,
        env,
        sigma,
        d.refolding_target,
        (ref_, u),
        largs,
      )
      let midargs = s.1
      let (dd, stack) = tacred_whd_nothing_for_iota(env, sigma, s)
      let f = (d.refolding_data, midargs)
      match
        tacred_reduce_fix(
          infos,
          env,
          sigma,
          Some(f),
          @engine.dest_fix(sigma, dd),
          stack,
        ) {
        NotReducible => NotReducible
        Reduced(c) => Reduced((c, nocase))
      }
    }
    NotAnElimination(c) if unfold_nonelim =>
      Reduced(
        (
          (
            whd_betaiotazeta(env, sigma, @engine.applist(c, largs)),
            @list.List([]),
          ),
          nocase,
        ),
      )
    _ => NotReducible
  }
  match ans {
    NotReducible if unfold_anyway => {
      let c = tacred_reference_value(
        infos.constant_body_cache,
        env,
        sigma,
        ref_,
        u,
      )
      Reduced(
        (
          (
            whd_betaiotazeta(env, sigma, @engine.applist(c, largs)),
            @list.List([]),
          ),
          nocase,
        ),
      )
    }
    _ => ans
  }
}

///|
/// [reduce_params]
fn tacred_reduce_params(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  stack : @list.List[@kernel.Constr],
  l : @list.List[Int32],
) -> TacredFixResult[@list.List[@kernel.Constr]] raise {
  let len = stack.length()
  let mut stack = stack
  for i in l {
    if len <= i {
      return NotReducible
    }
    let arg = match stack.nth(i) {
      Some(a) => a
      None => abort("List.nth")
    }
    match tacred_whd_construct_stack(infos, env, sigma, arg) {
      NotReducible => return NotReducible
      Reduced(rarg) =>
        match @engine.kind(sigma, rarg.0) {
          Construct(_, _) | Int(_) | Float(_) | String(_) | Array(_, _, _, _) =>
            stack = tacred_list_assign(
              stack,
              i,
              @engine.applist(rarg.0, rarg.1),
            )
          _ => return NotReducible
        }
    }
  }
  Reduced(stack)
}

///|
/// [is_case] of [whd_simpl_stack]
fn tacred_is_case(sigma : @engine.EvarMap, x : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, x) {
    Lambda(_, _, x) | LetIn(_, _, _, x) | Cast(x, _, _) =>
      tacred_is_case(sigma, x)
    App(hd, _) => tacred_is_case(sigma, hd)
    Case(_, _, _, _, _, _, _) => true
    _ => false
  }
}

///|
/// [whd_simpl_stack]: reduce to whd normal form or to an applied constant
/// that does not hide a reducible iota/fix/cofix redex (the "simpl"
/// tactic).
fn tacred_whd_simpl_stack(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : (@kernel.Constr, @list.List[@kernel.Constr]),
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  let s2 = tacred_push_app(sigma, s)
  let (x, stack) = s2
  match @engine.kind(sigma, x) {
    Lambda(_, _, c) =>
      match stack {
        Empty => s2
        More(a, tail=rest) =>
          tacred_whd_simpl_stack(
            infos,
            env,
            sigma,
            tacred_beta_applist(sigma, @list.List([a]), c, rest),
          )
      }
    LetIn(_, b, _, c) =>
      tacred_whd_simpl_stack(
        infos,
        env,
        sigma,
        (@engine.Vars::substl([b], c), stack),
      )
    App(_, _) => abort("assert false") // see push_app above
    Cast(c, _, _) => tacred_whd_simpl_stack(infos, env, sigma, (c, stack))
    Case(ci, u, pms, p, iv, c, lf) =>
      match tacred_reduce_case(infos, env, sigma, ci, u, pms, p, iv, c, lf) {
        Reduced(c) => tacred_whd_simpl_stack(infos, env, sigma, (c, stack))
        NotReducible => s2
      }
    Fix(fix) =>
      match tacred_reduce_fix(infos, env, sigma, None, fix, stack) {
        Reduced(s3) => tacred_whd_simpl_stack(infos, env, sigma, s3)
        NotReducible => s2
      }
    Proj(p, r, c) => {
      let ans : TacredFixResult[(@kernel.Constr, @list.List[@kernel.Constr])] = {
        let unf = p.unfolded
        if unf || is_evaluable(env, sigma, EvalProjectionRef(p.repr)) {
          let npars = p.npars()
          match
            (
              unf,
              ReductionBehaviour::get_from_db(
                infos.red_behavior,
                env.projection_repr_constant(p.repr),
              ),
            ) {
            (false, Some(NeverUnfold)) => NotReducible
            (false, Some(UnfoldWhen(w)))
            | (false, Some(UnfoldWhenNoMatch(w))) if !w.recargs.is_empty() => {
              let l2 = w.recargs.filter_map(i => {
                let idx = i - (npars + 1)
                if idx < 0 {
                  None
                } else {
                  Some(idx)
                }
              })
              match tacred_reduce_params(infos, env, sigma, stack, l2) {
                NotReducible => NotReducible
                Reduced(stack) =>
                  match
                    tacred_reduce_projection(
                      infos,
                      env,
                      sigma,
                      (p, r),
                      npars~,
                      c,
                    ) {
                    NotReducible => NotReducible
                    Reduced(c) => Reduced((c, stack))
                  }
              }
            }
            _ =>
              match
                tacred_reduce_projection(infos, env, sigma, (p, r), npars~, c) {
                NotReducible => NotReducible
                Reduced(c) => Reduced((c, stack))
              }
          }
        } else {
          NotReducible
        }
      }
      match ans {
        Reduced(s3) => tacred_whd_simpl_stack(infos, env, sigma, s3)
        NotReducible => s2
      }
    }
    _ =>
      match tacred_match_eval_ref(env, sigma, x, stack) {
        EvEval(ref_, u) => {
          let ans = match
            tacred_red_elim_const(infos, env, sigma, ref_, u, stack) {
            NotReducible => NotReducible
            Reduced((sapp, nocase)) => {
              let s3 = tacred_whd_simpl_stack(infos, env, sigma, sapp)
              if nocase && tacred_is_case(sigma, s3.0) {
                NotReducible
              } else {
                Reduced(s3)
              }
            }
          }
          match ans {
            Reduced(s3) => s3
            NotReducible => s2
          }
        }
        EvSymbol =>
          (whd_all(env, sigma, @engine.applist(x, stack)), @list.List([]))
        EvPrim(cst) => {
          let prim = match env.get_primitive(cst) {
            Some(p) => p
            None => abort("Option.get")
          }
          let args = []
          for i, a in prim.kind() {
            if a is Kwhnf {
              args.push(i)
            }
          }
          match
            tacred_reduce_params(infos, env, sigma, stack, @list.List(args)) {
            Reduced(stack) =>
              (
                whd_const(cst, env, sigma, @engine.applist(x, stack)),
                @list.List([]),
              )
            NotReducible => s2
          }
        }
        EvNone => s2
      }
  }
}

///|
/// [reduce_fix]
fn tacred_reduce_fix(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : (TacredFixRefolding, @list.List[@kernel.Constr])?,
  fix : @kernel.Fixpoint,
  stack : @list.List[@kernel.Constr],
) -> TacredFixResult[(@kernel.Constr, @list.List[@kernel.Constr])] raise {
  match tacred_fix_recarg(fix, stack) {
    None => NotReducible
    Some((recargnum, recarg)) =>
      match tacred_whd_construct_stack(infos, env, sigma, recarg) {
        NotReducible => NotReducible
        Reduced(recarg2) =>
          match @engine.kind(sigma, recarg2.0) {
            Construct(_, _) => {
              let stack2 = tacred_list_assign(
                stack,
                recargnum,
                @engine.applist(recarg2.0, recarg2.1),
              )
              Reduced((tacred_contract_fix(env, sigma, f, fix), stack2))
            }
            _ => NotReducible
          }
      }
  }
}

///|
/// [reduce_nested_projection]
fn tacred_reduce_nested_projection(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> TacredFixResult[@kernel.Constr] raise {
  match @engine.kind(sigma, c) {
    Proj(p, r, c) => {
      let c2 = match tacred_reduce_nested_projection(infos, env, sigma, c) {
        NotReducible => c
        Reduced(c) => c
      }
      let npars = p.npars()
      tacred_reduce_projection(infos, env, sigma, (p, r), npars~, c2)
    }
    Case(n, u, pms, p, iv, c, brs) =>
      match tacred_reduce_nested_projection(infos, env, sigma, c) {
        NotReducible => NotReducible
        Reduced(c2) =>
          match
            tacred_reduce_case(infos, env, sigma, n, u, pms, p, iv, c2, brs) {
            Reduced(c) => Reduced(c)
            NotReducible => Reduced(Case(n, u, pms, p, iv, c2, brs)) // Why not NotReducible
          }
      }
    _ => NotReducible
  }
}

///|
/// [reduce_projection]
fn tacred_reduce_projection(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : (@kernel.Projection, @kernel.Relevance),
  npars~ : Int32,
  c : @kernel.Constr,
) -> TacredFixResult[@kernel.Constr] raise {
  match tacred_whd_construct(infos, env, sigma, (c, @list.List([]))) {
    NotReducible => NotReducible
    Reduced((f, s)) => tacred_contract_projection(env, sigma, f, p, npars~, s)
  }
}

///|
/// [reduce_case]
fn tacred_reduce_case(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ci : @kernel.CaseInfo,
  u : @kernel.Instance,
  pms : Array[@kernel.Constr],
  p : @kernel.CaseReturn,
  iv : @kernel.CaseInvert,
  c : @kernel.Constr,
  lf : Array[@kernel.CaseBranch],
) -> TacredFixResult[@kernel.Constr] raise {
  match tacred_whd_construct(infos, env, sigma, (c, @list.List([]))) {
    NotReducible => NotReducible
    Reduced((f, (hd, args))) =>
      match @engine.kind(sigma, hd) {
        Construct(cstr, u) => {
          let real_cargs = args.drop(ci.npar)
          let br = lf[cstr.idx - 1]
          let ctx = @engine.expand_branch_e(env, sigma, u, pms, cstr, br)
          let br = @engine.it_mk_lambda_or_letin_e(br.body, ctx)
          Reduced(@engine.applist(br, real_cargs))
        }
        CoFix(cofix) => {
          let cofix_def = tacred_contract_cofix(env, sigma, f, cofix)
          // If the cofix_def does not reduce to a constructor, do we really
          // want to say it is Reduced? (see tacred.ml)
          Reduced(Case(ci, u, pms, p, iv, @engine.applist(cofix_def, args), lf))
        }
        Int(_) | Float(_) | String(_) | Array(_, _, _, _) => NotReducible // TODO: assert false?
        _ => abort("assert false")
      }
  }
}

///|
/// [whd_construct_stack]
fn tacred_whd_construct_stack(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : @kernel.Constr,
) -> TacredFixResult[(@kernel.Constr, @list.List[@kernel.Constr])] raise {
  match tacred_whd_construct(infos, env, sigma, (s, @list.List([]))) {
    NotReducible => NotReducible
    Reduced((_, s)) => Reduced(s)
  }
}

///|
/// [whd_construct]: reduce until finding an applied constructor (or
/// primitive value) or fail.
fn tacred_whd_construct(
  infos : TacredSimplInfos,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : (@kernel.Constr, @list.List[@kernel.Constr]),
) -> TacredFixResult[
  (
    (TacredFixRefolding, @list.List[@kernel.Constr])?,
    (@kernel.Constr, @list.List[@kernel.Constr]),
  ),
] raise {
  let (constr, cargs) = {
    let construct_infos = {
      ..infos,
      red_behavior: ReductionBehaviourDb::empty(),
      main_reds: infos.construct_reds,
    }
    tacred_whd_simpl_stack(construct_infos, env, sigma, c)
  }
  match tacred_match_eval_ref(env, sigma, constr, cargs) {
    EvEval(ref_, u) =>
      match tacred_compute_reference_coelimination(infos, env, sigma, ref_, u) {
        CoEliminationConstruct(c) | CoEliminationPrimitive(c) =>
          Reduced(
            (
              None,
              whd_stack_gen(
                infos.main_reds,
                env,
                sigma,
                @engine.applist(c, cargs),
              ),
            ),
          )
        CoEliminationCoFix(d) => {
          let s = tacred_descend(
            infos.constant_body_cache,
            env,
            sigma,
            d.refolding_target,
            (ref_, u),
            cargs,
          )
          let midargs = s.1
          let s = tacred_whd_nothing_for_iota(env, sigma, s)
          let f = (d.refolding_data, midargs)
          Reduced((Some(f), s))
        }
        NotACoElimination(c) =>
          // Now try to get a construct/cofix/prim using the arguments of
          // the constant so that possible internal iota-redexes are
          // triggered
          tacred_whd_construct(infos, env, sigma, (c, cargs))
        NotACoEliminationConstant => NotReducible
      }
    EvSymbol | EvPrim(_) | EvNone =>
      if tacred_reducible_construct(sigma, constr) {
        Reduced((None, (constr, cargs)))
      } else {
        NotReducible
      }
  }
}

///|
fn tacred_max(a : Int32, b : Int32) -> Int32 {
  if a >= b {
    a
  } else {
    b
  }
}
