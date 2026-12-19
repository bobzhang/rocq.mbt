// Port of tactics/rewrite.ml, first part (lines 1-1293 of the OCaml file):
// typeclass-based generalized rewriting, the constants and the
// [GlobalBindings] functor ([PropGlobal] / [TypeGlobal]), the proof terms
// of rewriting and their evaluation, unification of rewriting rules
// ([unify_eqn], [unify_abs]), morphism resolution ([resolve_morphism]),
// [apply_rule], [apply_lemma], [fold_match] / [unfold_match]. This file
// holds the type definitions and the constants; rewrite_part2.mbt the
// rest. Lines 1294-2380 ([subterm], the strategies, the tactics) are in
// rewrite_part3.mbt / rewrite_part4.mbt.
//
// Names (shared with rewrite_part3/4):
// * exception [RewriteFailure] -> suberror [RewriteFailure];
//   [evars] -> [Evars] (a pair); [proof] -> [RewProof] (private upstream,
//   constructors [PrfLemma], [PrfRefl], ... with labelled arguments, as the
//   inline records); ['self app_proof] -> [RewAppProof[S]]; [hypinfo] ->
//   [HypInfo]; [rewrite_proof] -> [RewriteProof] ([RewPrf] / [RewCast]);
//   [rewrite_result_info] -> [RewriteResultInfo]; [rewrite_result]
//   (private upstream) -> [RewResult] with constructors [Fail] /
//   [Identity] / [Success] (the namespace name [RewriteResult] is taken by
//   [Rewrite.Result]); ['a strategy_input] -> [StrategyInput[A]];
//   ['a pure_strategy] -> [PureStrategy[A]]; [strategy] -> [Strategy];
//   [rewrite_flags] -> [RewriteFlags].
// * [Rewrite.Result] is the enum [RewriteResult] (= [Result.t], constructors
//   [Fail] / [Identity] / [Success], same names as [RewResult]'s: annotate
//   where inference needs it) with the static functions
//   [RewriteResult::fail()], [::identity()], [::success(info)],
//   [::subst(sigma, f, r)]; [Result.rewrite_result_info] is
//   [ResultRewriteResultInfo].
// * The [GlobalBindings] functor instances [PropGlobal] / [TypeGlobal] are
//   the namespaces [PropGlobal] / [TypeGlobal] (structs without fields)
//   with static functions; the functor body is written once with a [Bool]
//   [prop] argument ([rew_gb_*] functions), which selects the prefix
//   ("rewrite.prop" / "rewrite.type"), [app_poly] ([app_poly_nocheck] /
//   [app_poly_check]) and [arrow].
// * Private helpers carry the prefix [rew_].
//
// Deviations:
// * [RewriteFailure]'s printer is registered by plugins/ltac/comRewrite.ml
//   upstream ("setoid rewrite failed: " ++ Himsg.explain_pretype_error);
//   here it is registered in [fn init], and the pretype error is printed
//   with [CErrors::print] of the corresponding [PretypeError] (which is
//   what Himsg's handler does upstream for [PretypeError]).
// * [Not_found] raised by [find_class_proof] (so by the
//   [get_*_proof] functions) and by [fold_match] is [@library.NotFound]
//   (callers catch it); the internal [Not_found] of [lift_cstr] is an
//   [Option].
// * [Evar.Set.t] is [@sorted_set.SortedSet[Int]], [Id.Set.t] is
//   [@sorted_set.SortedSet[String]].
// * The inline-record field [rel'] of [PrfSub] is the label [rel_].
// * [apply_pointwise]'s [invalid_arg] raises [@clib.InvalidArgument].
//   [Option.get] on an unregistered [Proper] / [ProperProxy] class, the
//   [invalid_arg]s of [resolve_morphism] (which cannot happen, see the
//   sites) and [assert false] abort.
// * The [Lazy.t] / [unit ->] constants ([bind_global_ref], the [_ref]
//   functions) are functions recomputed at each call, as upstream.

///|
/// [exception RewriteFailure of Environ.env * Evd.evar_map * pretype_error]
pub(all) suberror RewriteFailure {
  RewriteFailure(@kernel.Env, @engine.EvarMap, @pretyping.PretypeErrorKind)
}

///|
/// [type evars = evar_map * Evar.Set.t] (goal evars, constraint evars)
pub type Evars = (@engine.EvarMap, @sorted_set.SortedSet[Int32])

///|
/// ['self app_proof]: arguments of a morphism application, relative to an
/// argument type A and an argument relation R of the morphism signature
/// (see [PrfApp]).
pub(all) enum RewAppProof[S] {
  /// Stands for the arguments [trm trm ?p] where
  /// [?p : ProperProxy car rel trm].
  AppPrfProper(
    car~ : @kernel.Constr,
    rel~ : @kernel.Constr,
    trm~ : @kernel.Constr,
  )
  /// Stands for the arguments [rfrom rto ⟦prf⟧].
  AppPrfNode(prf~ : S, rfrom~ : @kernel.Constr, rto~ : @kernel.Constr)
  /// Stands for the argument [arg] (dependent argument of the morphism).
  AppPrfArg(arg~ : @kernel.Constr)
}

///|
/// [proof]: proofs of rewriting steps, evaluated by [rew_eval_proof]. See
/// the typing invariants in rewrite.ml.
pub(all) enum RewProof {
  /// The instantiated rewriting lemma.
  PrfLemma(@kernel.Constr)
  /// Reflexivity of Leibniz equality, cast with kind [cast].
  PrfRefl(
    car~ : @kernel.Constr,
    rel~ : @kernel.Constr,
    cast~ : @kernel.CastKind,
    rfrom~ : @kernel.Constr,
    rto~ : @kernel.Constr,
  )
  /// Symmetry.
  PrfSym(
    car~ : @kernel.Constr,
    rel~ : @kernel.Constr,
    rfrom~ : @kernel.Constr,
    rto~ : @kernel.Constr,
    prf~ : RewProof,
    sym~ : @kernel.Constr,
  )
  /// Subrelation, with [?s : subrelation car rel rel'].
  PrfSub(
    car~ : @kernel.Constr,
    rel~ : @kernel.Constr,
    rel_~ : @kernel.Constr,
    rfrom~ : @kernel.Constr,
    rto~ : @kernel.Constr,
    prf~ : RewProof,
  )
  /// Reflexivity, with [?p : ProperProxy car rel trm].
  PrfProperProxy(
    car~ : @kernel.Constr,
    rel~ : @kernel.Constr,
    trm~ : @kernel.Constr,
  )
  /// Morphism application, with [cl_args = [| A; S; m |]].
  PrfApp(
    cl_args~ : Array[@kernel.Constr],
    app~ : @list.List[RewAppProof[RewProof]],
  )
  /// Congruence of Leibniz equality.
  PrfCongr(
    car~ : @kernel.Constr,
    rfrom~ : @kernel.Constr,
    rto~ : @kernel.Constr,
    prf~ : RewProof,
    body~ : @kernel.Constr,
    typ~ : @kernel.Constr,
  )
  /// Application of a pointwise proof.
  PrfFun(prf~ : RewProof, args~ : Array[@kernel.Constr])
  /// Abstraction.
  PrfLam(name~ : @kernel.BinderAnnot, dom~ : @kernel.Constr, prf~ : RewProof)
  /// Transitivity, with [?t : Transitive car rel].
  PrfTrans(
    car~ : @kernel.Constr,
    rel~ : @kernel.Constr,
    lft~ : @kernel.Constr,
    mid~ : @kernel.Constr,
    rgt~ : @kernel.Constr,
    fst~ : RewProof,
    snd~ : RewProof,
  )
  /// The rewriting lemma abstracted by [general_s_rewrite].
  PrfRel1
  /// A proof produced by a tactic.
  PrfExtern(@kernel.Constr)
}

///|
/// [hypinfo]
pub(all) struct HypInfo {
  prf : RewProof
  car : @kernel.Constr
  rel : @kernel.Constr
  sort : Bool // true = Prop; false = Type
  c1 : @kernel.Constr
  c2 : @kernel.Constr
  holes : @list.List[EClauseHole]
}

///|
/// [rewrite_proof]
pub(all) enum RewriteProof {
  /// A Relation (R : rew_car -> rew_car -> Prop) and a proof of
  /// R rew_from rew_to
  RewPrf(@kernel.Constr, RewProof)
  /// A proof of convertibility (with casts)
  RewCast(@kernel.CastKind)
}

///|
/// [rewrite_result_info]
pub(all) struct RewriteResultInfo {
  /// A type
  rew_car : @kernel.Constr
  /// A term of type rew_car
  rew_from : @kernel.Constr
  /// A term of type rew_car
  rew_to : @kernel.Constr
  /// A proof of rew_from == rew_to
  rew_prf : RewriteProof
  rew_evars : Evars
}

///|
/// [Result.rewrite_result_info]
pub(all) struct ResultRewriteResultInfo {
  rew_rel : @kernel.Constr
  rew_to : @kernel.Constr
  rew_prf : @kernel.Constr
}

///|
/// [Result.t]; also the namespace of the [Result] module.
pub(all) enum RewriteResult {
  Fail
  Identity
  Success(ResultRewriteResultInfo)
}

///|
/// [rewrite_result]
pub(all) enum RewResult {
  Fail
  Identity
  Success(RewriteResultInfo)
}

///|
/// ['a strategy_input]
pub(all) struct StrategyInput[A] {
  state : A // a parameter: for instance, a state
  env : @kernel.Env
  ext_ctx : @engine.ExtNamedContext
  unfresh : @sorted_set.SortedSet[String] // Unfresh names
  term1 : @kernel.Constr
  ty1 : @kernel.Constr // first term and its type (convertible to rew_from)
  cstr : (Bool, @kernel.Constr?) // (prop, relation)
  evars : Evars
}

///|
/// ['a pure_strategy]
pub(all) struct PureStrategy[A] {
  /// the updated state and the "result"
  strategy : (StrategyInput[A]) -> (A, RewResult) raise
}

///|
/// [strategy = unit pure_strategy]
pub type Strategy = PureStrategy[Unit]

///|
/// [rewrite_flags]
pub(all) struct RewriteFlags {
  under_lambdas : Bool
  on_morphisms : Bool
}

///|
/// [default_flags]
let rew_default_flags : RewriteFlags = {
  under_lambdas: true,
  on_morphisms: true,
}

///|
/// Option "Rewrite Output Constraints".
let rew_do_rewrite_output_constraints_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Rewrite", "Output", "Constraints"],
  value=false,
) catch {
  e =>
    abort(
      "Rewrite: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [do_rewrite_output_constraints ()]
fn rew_do_rewrite_output_constraints() -> Bool {
  (rew_do_rewrite_output_constraints_getter.get)()
}

// Typeclass-based generalized rewriting.

// Constants used by the tactic.

///|
/// A constant of the tactic: [env -> evars -> evars * constr].
type RewGlobalFn = (@kernel.Env, Evars) -> (Evars, @kernel.Constr) raise

///|
/// [bind_global_ref lib s ()]
fn rew_bind_global_ref(lib : String, s : String) -> @kernel.GlobRef raise {
  @library.lib_ref(lib + "." + s)
}

///|
/// [bind_global lib s env (evd, cstrs)]
fn rew_bind_global(
  lib : String,
  s : String,
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  let (evd, cstrs) = evars
  let gr = @library.lib_ref(lib + "." + s)
  let (evd, c) = evd.fresh_global(env, gr)
  ((evd, cstrs), c)
}

///|
/// [bind_global lib s] as a function value.
fn rew_global(lib : String, s : String) -> RewGlobalFn {
  (env, evars) => rew_bind_global(lib, s, env, evars)
}

// Global constants.

///|
/// [rocq_eq_ref ()]
fn rew_rocq_eq_ref() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.type")
}

///|
/// [rocq_eq]
fn rew_rocq_eq(
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_bind_global("core.eq", "type", env, evars)
}

///|
/// [rocq_f_equal]
fn rew_rocq_f_equal(
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_bind_global("core.eq", "congr", env, evars)
}

///|
/// [rocq_all]
fn rew_rocq_all(
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_bind_global("core", "all", env, evars)
}

///|
/// [impl]
fn rew_impl(env : @kernel.Env, evars : Evars) -> (Evars, @kernel.Constr) raise {
  rew_bind_global("core", "impl", env, evars)
}

///|
/// [default_relation]
fn rew_default_relation(
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_bind_global("rewrite", "DefaultRelation", env, evars)
}

// Bookkeeping which evars are constraints so that we can remove them at the
// end of the tactic.

///|
/// [goalevars evars]
fn rew_goalevars(evars : Evars) -> @engine.EvarMap {
  evars.0
}

///|
/// [cstrevars evars]
fn rew_cstrevars(evars : Evars) -> @sorted_set.SortedSet[Int32] {
  evars.1
}

///|
/// [new_cstr_evar (evd, cstrs) ext t]
fn rew_new_cstr_evar(
  evars : Evars,
  ext : @engine.ExtNamedContext,
  t : @kernel.Constr,
) -> (Evars, @kernel.Constr) {
  let (evd, cstrs) = evars
  // We handle the typeclass resolution of constraints ourselves
  let sign = @engine.ext_named_context_val(ext)
  let t = @engine.csubst_subst(evd, @engine.ext_csubst(ext), t)
  let (evd2, ev) = @engine.new_pure_evar(
    sign,
    evd,
    relevance=Relevant,
    typeclass_candidate=false,
    t,
  )
  let inst = @engine.default_ext_instance(ext)
  ((evd2, cstrs.insert(ev)), @engine.mk_evar((ev, inst)))
}

// Building or looking up instances.

///|
/// [extends_undefined evars evars']
fn rew_extends_undefined(
  evars : @engine.EvarMap,
  evars2 : @engine.EvarMap,
) -> Bool {
  let mut found = false
  for ev, _ in evars2.undefined_map() {
    found = found || !evars.mem(ev)
  }
  found
}

///|
/// [app_poly_check env evars f args]
fn rew_app_poly_check(
  env : @kernel.Env,
  evars : Evars,
  f : RewGlobalFn,
  args : Array[@kernel.Constr],
) -> (Evars, @kernel.Constr) raise {
  let ((evars, cstrs), fc) = f(env, evars)
  let (evars, t) = @pretyping.checked_appvect(env, evars, fc, args)
  ((evars, cstrs), t)
}

///|
/// [checked_app env (evars, cstrs) f args]
fn rew_checked_app(
  env : @kernel.Env,
  evars : Evars,
  f : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> (Evars, @kernel.Constr) raise {
  let (evars, cstrs) = evars
  let (evars, t) = @pretyping.checked_appvect(env, evars, f, args)
  ((evars, cstrs), t)
}

///|
/// [app_poly_nocheck env evars f args]
fn rew_app_poly_nocheck(
  env : @kernel.Env,
  evars : Evars,
  f : RewGlobalFn,
  args : Array[@kernel.Constr],
) -> (Evars, @kernel.Constr) raise {
  let (evars, fc) = f(env, evars)
  (evars, @kernel.mk_app(fc, args))
}

///|
/// [app_poly_sort b env evars f args]
fn rew_app_poly_sort(
  b : Bool,
  env : @kernel.Env,
  evars : Evars,
  f : RewGlobalFn,
  args : Array[@kernel.Constr],
) -> (Evars, @kernel.Constr) raise {
  if b {
    rew_app_poly_nocheck(env, evars, f, args)
  } else {
    rew_app_poly_check(env, evars, f, args)
  }
}

///|
/// [find_class_proof proof_type proof_method env evars carrier relation]:
/// raises [@library.NotFound] (OCaml [Not_found]) on any non-critical
/// failure.
fn rew_find_class_proof(
  proof_type : RewGlobalFn,
  proof_method : RewGlobalFn,
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  try {
    let (evars, goal) = rew_app_poly_check(env, evars, proof_type, [
      carrier, relation,
    ])
    let (evars2, c) = resolve_one_typeclass(env, rew_goalevars(evars), goal)
    if rew_extends_undefined(rew_goalevars(evars), evars2) {
      raise @library.NotFound
    } else {
      rew_app_poly_check(env, (evars2, rew_cstrevars(evars)), proof_method, [
        carrier, relation, c,
      ])
    }
  } catch {
    e =>
      if @lib.CErrors::noncritical(e) {
        raise @library.NotFound
      } else {
        raise e
      }
  }
}

///|
/// [eq_pb pb pb'] (physical equality of the problems implies the
/// structural test below)
fn rew_eq_pb(
  pb : (@kernel.ConvPb, @kernel.Env, @kernel.Constr, @kernel.Constr),
  pb2 : (@kernel.ConvPb, @kernel.Env, @kernel.Constr, @kernel.Constr),
) -> Bool {
  let (ty, _, x, y) = pb
  let (ty2, _, x2, y2) = pb2
  physical_equal(pb, pb2) ||
  (ty == ty2 && @kernel.eq_constr(x, x2) && @kernel.eq_constr(y, y2))
}

///|
/// [problem_inclusion x y]
fn rew_problem_inclusion(
  x : @list.List[(@kernel.ConvPb, @kernel.Env, @kernel.Constr, @kernel.Constr)],
  y : @list.List[(@kernel.ConvPb, @kernel.Env, @kernel.Constr, @kernel.Constr)],
) -> Bool {
  x.all(pb => y.any(pb2 => rew_eq_pb(pb, pb2)))
}

///|
/// [evd_convertible env evd x y]
fn rew_evd_convertible(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.EvarMap? raise {
  try {
    // Unfortunately, the_conv_x might say they are unifiable even if some
    // unsolvable constraints remain, so we check that this unification
    // does not introduce any new problem.
    let (_, pbs) = evd.extract_all_conv_pbs()
    let evd2 = @pretyping.unify_delay(env, evd, x, y)
    let (_, pbs2) = evd2.extract_all_conv_pbs()
    if physical_equal(evd2, evd) || rew_problem_inclusion(pbs2, pbs) {
      Some(evd2)
    } else {
      None
    }
  } catch {
    e => if @lib.CErrors::noncritical(e) { None } else { raise e }
  }
}

///|
/// [error_no_relation ()]
fn[A] rew_error_no_relation() -> A raise @lib.UserError {
  @lib.CErrors::user_err(@lib.str("Cannot find a relation to rewrite."))
}

///|
/// The first [decompose_app_rel] (before shadowing).
fn rew_decompose_app_rel0(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr, @kernel.Constr) raise {
  // Head normalize for compatibility with the old meta mechanism
  let t = @pretyping.whd_betaiota(env, evd, t)
  match @engine.kind(evd, t) {
    App(_, []) => abort("Assert_failure: Rewrite.decompose_app_rel")
    App(f, [arg]) => {
      // This treats the special case `g (R x y)`, turning it into
      // the relation `(fun x y => g (R x y))`. Useful when g is negation in
      // particular.
      let (f1, argl, argr) = rew_decompose_app_rel0(env, evd, arg)
      let ty = @pretyping.get_type_of(env, evd, argl)
      let ty1 = @pretyping.get_type_of(env, evd, argr)
      let r = @pretyping.relevance_of_type(env, evd, ty)
      let r1 = @pretyping.relevance_of_type(env, evd, ty1)
      let f2 = @engine.mk_lambda(
        @kernel.BinderAnnot::make(Name(@engine.default_dependent_ident), r),
        ty,
        @engine.mk_lambda(
          @kernel.BinderAnnot::make(Name("y"), r1),
          @engine.Vars::lift(1, ty1),
          @kernel.mk_app(@engine.Vars::lift(2, f), [
            @kernel.mk_app(@engine.Vars::lift(2, f1), [
              @engine.mk_rel(2),
              @engine.mk_rel(1),
            ]),
          ]),
        ),
      )
      (f2, argl, argr)
    }
    App(f, args) => {
      let len = args.length()
      let fargs = args[0:len - 2].to_owned()
      let rel = @kernel.mk_app(f, fargs)
      (rel, args[len - 2], args[len - 1])
    }
    _ => rew_error_no_relation()
  }
}

///|
/// [decompose_app_rel env evd t]: [Some (rel, ty1, ty2, concl, t1, t2)]
fn rew_decompose_app_rel(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> (
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Sort,
  @kernel.Constr,
  @kernel.Constr,
)? raise {
  let (rel, t1, t2) = rew_decompose_app_rel0(env, evd, t)
  let ty = @pretyping.get_type_of(lax=true, env, evd, rel) catch {
    @pretyping.RetypeError(_) => rew_error_no_relation()
    e => raise e
  }
  if !@pretyping.is_arity(env, evd, ty) {
    None
  } else {
    match @pretyping.splay_arity(env, evd, ty) {
      (More((_, ty2), tail=More((_, ty1), tail=Empty)), concl) =>
        if @engine.Vars::noccurn(evd, 1, ty2) {
          Some(
            (
              rel,
              ty1,
              @engine.Vars::subst1(@engine.mk_prop, ty2),
              concl,
              t1,
              t2,
            ),
          )
        } else {
          None
        }
      _ => abort("Assert_failure: Rewrite.decompose_app_rel")
    }
  }
}

///|
/// [decompose_app_rel_error env evd t]
fn rew_decompose_app_rel_error(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> (
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Sort,
  @kernel.Constr,
  @kernel.Constr,
) raise {
  match rew_decompose_app_rel(env, evd, t) {
    Some(e) => e
    None => rew_error_no_relation()
  }
}

///|
/// [find_rel] of [decompose_applied_relation]
fn rew_decompose_applied_relation_find_rel(
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  l : @proofs.Bindings[@kernel.Constr],
  ty : @kernel.Constr,
) -> (@engine.EvarMap, HypInfo)? raise {
  let (sigma, cl) = make_evar_clause(env, sigma, ext~, ty)
  let sigma = solve_evar_clause(env, sigma, true, cl, l)
  let { cl_holes: holes, cl_concl: t, } = cl
  match rew_decompose_app_rel(env, sigma, t) {
    None => None
    Some((equiv, ty1, ty2, concl, c1, c2)) =>
      match rew_evd_convertible(env, sigma, ty1, ty2) {
        None => None
        Some(sigma) => {
          let args = holes.map(h => h.hole_evar).to_array()
          let prf = PrfLemma(@kernel.mk_app(c, args))
          Some(
            (
              sigma,
              {
                prf,
                car: ty1,
                rel: equiv,
                sort: @engine.ESorts::is_prop(sigma, concl),
                c1,
                c2,
                holes,
              },
            ),
          )
        }
      }
  }
}

///|
/// [decompose_applied_relation env ext sigma (c, l)]
fn rew_decompose_applied_relation(
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  sigma : @engine.EvarMap,
  cl : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> (@engine.EvarMap, HypInfo) raise {
  let (c, l) = cl
  let ctype = @pretyping.get_type_of(env, sigma, c)
  match rew_decompose_applied_relation_find_rel(env, ext, sigma, c, l, ctype) {
    Some(c) => c
    None => {
      // Search for underlying eq
      let (ctx, t1) = @pretyping.whd_decompose_prod(env, sigma, ctype)
      let t1 = @engine.it_mk_prod_or_letin_e(t1, {
        decls: ctx.map(nt => @kernel.RelDecl::LocalAssum(nt.0, nt.1)),
      })
      match rew_decompose_applied_relation_find_rel(env, ext, sigma, c, l, t1) {
        Some(c) => c
        None =>
          @lib.CErrors::user_err(
            @lib.str("Cannot find a homogeneous relation to rewrite."),
          )
      }
    }
  }
}

// Utility functions

// [GlobalBindings (M)]: the functor body, parameterised by [prop] ([true]
// for [PropGlobal], [false] for [TypeGlobal]).

///|
/// [M.prefix]
fn rew_gb_prefix(prop : Bool) -> String {
  if prop {
    "rewrite.prop"
  } else {
    "rewrite.type"
  }
}

///|
/// [M.app_poly]
fn rew_gb_app_poly(
  prop : Bool,
  env : @kernel.Env,
  evars : Evars,
  f : RewGlobalFn,
  args : Array[@kernel.Constr],
) -> (Evars, @kernel.Constr) raise {
  if prop {
    rew_app_poly_nocheck(env, evars, f, args)
  } else {
    rew_app_poly_check(env, evars, f, args)
  }
}

///|
/// [M.arrow]
fn rew_gb_arrow(prop : Bool) -> RewGlobalFn {
  if prop {
    rew_global("core", "arrow")
  } else {
    rew_global("rewrite.type", "arrow")
  }
}

///|
/// [M.rocq_inverse]
fn rew_gb_rocq_inverse(prop : Bool) -> RewGlobalFn {
  if prop {
    rew_global("core", "flip")
  } else {
    rew_global("rewrite.type", "flip")
  }
}

///|
/// [bind_rewrite s]
fn rew_gb_bind_rewrite(prop : Bool, s : String) -> RewGlobalFn {
  rew_global(rew_gb_prefix(prop), s)
}

///|
/// [bind_rewrite_ref s ()]
fn rew_gb_bind_rewrite_ref(prop : Bool, s : String) -> @kernel.GlobRef raise {
  rew_bind_global_ref(rew_gb_prefix(prop), s)
}

///|
/// [relation]
fn rew_gb_relation(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "relation")
}

///|
/// [reflexive_type]
fn rew_gb_reflexive_type(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "Reflexive")
}

///|
/// [reflexive_proof]
fn rew_gb_reflexive_proof(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "reflexivity")
}

///|
/// [symmetric_type]
fn rew_gb_symmetric_type(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "Symmetric")
}

///|
/// [symmetric_proof]
fn rew_gb_symmetric_proof(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "symmetry")
}

///|
/// [transitive_type]
fn rew_gb_transitive_type(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "Transitive")
}

///|
/// [transitive_proof]
fn rew_gb_transitive_proof(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "transitivity")
}

///|
/// [forall_relation]
fn rew_gb_forall_relation(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "forall_relation")
}

///|
/// [pointwise_relation]
fn rew_gb_pointwise_relation(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "pointwise_relation")
}

///|
/// [forall_relation_ref ()]
fn rew_gb_forall_relation_ref(prop : Bool) -> @kernel.GlobRef raise {
  rew_bind_global_ref(rew_gb_prefix(prop), "forall_relation")
}

///|
/// [pointwise_relation_ref ()]
fn rew_gb_pointwise_relation_ref(prop : Bool) -> @kernel.GlobRef raise {
  rew_bind_global_ref(rew_gb_prefix(prop), "pointwise_relation")
}

///|
/// [respectful]
fn rew_gb_respectful(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "respectful")
}

///|
/// [rocq_forall]
fn rew_gb_rocq_forall(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "forall_def")
}

///|
/// [subrelation]
fn rew_gb_subrelation(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "subrelation")
}

///|
/// [do_subrelation]
fn rew_gb_do_subrelation(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "do_subrelation")
}

///|
/// [apply_subrelation]
fn rew_gb_apply_subrelation(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "apply_subrelation")
}

///|
/// [rewrite_relation_class]
fn rew_gb_rewrite_relation_class(prop : Bool) -> RewGlobalFn {
  rew_gb_bind_rewrite(prop, "RewriteRelation")
}

///|
/// [proper_class ()] ([Option.get] on an unregistered class aborts)
fn rew_gb_proper_class(prop : Bool) -> @pretyping.Typeclass raise {
  let r = rew_gb_bind_rewrite_ref(prop, "Proper")
  match @pretyping.class_info(@library.Global::env(), r) {
    Some(cl) => cl
    None => abort("Option.get: Rewrite.proper_class")
  }
}

///|
/// [proper_proxy_class ()] ([Option.get] on an unregistered class aborts)
fn rew_gb_proper_proxy_class(prop : Bool) -> @pretyping.Typeclass raise {
  let r = rew_gb_bind_rewrite_ref(prop, "ProperProxy")
  match @pretyping.class_info(@library.Global::env(), r) {
    Some(cl) => cl
    None => abort("Option.get: Rewrite.proper_proxy_class")
  }
}

///|
/// [proper_proj ()]
fn rew_gb_proper_proj(prop : Bool) -> @kernel.GlobRef raise {
  rew_gb_bind_rewrite_ref(prop, "proper_prf")
}

///|
/// [proper_type env (sigma, cstrs)]
fn rew_gb_proper_type(prop : Bool) -> RewGlobalFn {
  (env, evars) => {
    let (sigma, cstrs) = evars
    let l = rew_gb_proper_class(prop).cl_impl
    let (sigma, c) = sigma.fresh_global(env, l)
    ((sigma, cstrs), c)
  }
}

///|
/// [proper_proxy_type env (sigma, cstrs)]
fn rew_gb_proper_proxy_type(prop : Bool) -> RewGlobalFn {
  (env, evars) => {
    let (sigma, cstrs) = evars
    let l = rew_gb_proper_proxy_class(prop).cl_impl
    let (sigma, c) = sigma.fresh_global(env, l)
    ((sigma, cstrs), c)
  }
}

///|
/// [proper_proof env ext evars carrier relation x]
fn rew_gb_proper_proof(
  prop : Bool,
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
  x : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  let (evars, goal) = rew_gb_app_poly(
    prop,
    env,
    evars,
    rew_gb_proper_proxy_type(prop),
    [carrier, relation, x],
  )
  rew_new_cstr_evar(evars, ext, goal)
}

///|
/// [get_reflexive_proof env evars carrier relation]
fn rew_gb_get_reflexive_proof(
  prop : Bool,
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_find_class_proof(
    rew_gb_reflexive_type(prop),
    rew_gb_reflexive_proof(prop),
    env,
    evars,
    carrier,
    relation,
  )
}

///|
/// [get_symmetric_proof env evars carrier relation]
fn rew_gb_get_symmetric_proof(
  prop : Bool,
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_find_class_proof(
    rew_gb_symmetric_type(prop),
    rew_gb_symmetric_proof(prop),
    env,
    evars,
    carrier,
    relation,
  )
}

///|
/// [get_transitive_proof env evars carrier relation]
fn rew_gb_get_transitive_proof(
  prop : Bool,
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_find_class_proof(
    rew_gb_transitive_type(prop),
    rew_gb_transitive_proof(prop),
    env,
    evars,
    carrier,
    relation,
  )
}

///|
/// [mk_relation env evars ty]
fn rew_gb_mk_relation(
  prop : Bool,
  env : @kernel.Env,
  evars : Evars,
  ty : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  let (evars1, ty) = @pretyping.refresh_universes(
    onlyalg=true,
    status=UnivFlexible(false),
    Some(false),
    env,
    evars.0,
    ty,
  )
  rew_gb_app_poly(prop, env, (evars1, evars.1), rew_gb_relation(prop), [ty])
}

///|
/// [mk_relty] of [build_signature] ([env] is the environment given to
/// [build_signature]).
fn rew_gb_mk_relty(
  prop : Bool,
  env : @kernel.Env,
  evars : Evars,
  newenv : @kernel.Env,
  newext : @engine.ExtNamedContext,
  ty : @kernel.Constr,
  obj : (@kernel.Constr, @kernel.Constr?)?,
) -> (Evars, @kernel.Constr) raise {
  match obj {
    None | Some((_, None)) => {
      let (evars, relty) = rew_gb_mk_relation(prop, newenv, evars, ty)
      if @engine.Vars::closed0(rew_goalevars(evars), ty) {
        let env1 = env.reset_with_named_context(env.named_context_val())
        let closed_ext = @engine.ext_named_context_of_env(
          env1,
          rew_goalevars(evars),
        )
        rew_new_cstr_evar(evars, closed_ext, relty)
      } else {
        rew_new_cstr_evar(evars, newext, relty)
      }
    }
    Some((_, Some(rel))) => (evars, rel)
  }
}

///|
/// [aux] of [build_signature]
fn rew_gb_build_signature_aux(
  prop : Bool,
  env0 : @kernel.Env,
  finalcstr : (@kernel.Constr, @kernel.Constr?)?,
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  evars : Evars,
  ty : @kernel.Constr,
  l : @list.List[(@kernel.Constr, @kernel.Constr?)?],
) -> (
  Evars,
  @kernel.Constr,
  @kernel.Constr,
  @list.List[(@kernel.Constr, @kernel.Constr?)],
) raise {
  let t = @pretyping.whd_all(env, rew_goalevars(evars), ty)
  match (@engine.kind(rew_goalevars(evars), t), l) {
    (Prod(na, ty, b), More(obj, tail=cstrs)) => {
      let b = @pretyping.nf_betaiota(env, rew_goalevars(evars), b)
      if @engine.Vars::noccurn(rew_goalevars(evars), 1, b) {
        // non-dependent product
        let ty = @pretyping.nf_betaiota(env, rew_goalevars(evars), ty)
        let (evars, b1, arg, cstrs) = rew_gb_build_signature_aux(
          prop,
          env0,
          finalcstr,
          env,
          ext,
          evars,
          @engine.Vars::subst1(@engine.mk_prop, b),
          cstrs,
        )
        let (evars, relty) = rew_gb_mk_relty(
          prop, env0, evars, env, ext, ty, obj,
        )
        let (evars1, b1) = @pretyping.refresh_universes(
          onlyalg=true,
          status=UnivFlexible(false),
          Some(false),
          env,
          evars.0,
          b1,
        )
        let (evars, newarg) = rew_app_poly_check(
          env,
          (evars1, evars.1),
          rew_gb_respectful(prop),
          [ty, b1, relty, arg],
        )
        (
          evars,
          @engine.mk_prod(na, ty, b),
          newarg,
          cstrs.prepend((ty, Some(relty))),
        )
      } else if obj is Some(_) {
        @lib.CErrors::user_err(
          @lib.str("Cannot rewrite inside dependent arguments of a function."),
        )
      } else {
        let ext = @engine.push_rel_decl_to_named_context(
          env,
          rew_goalevars(evars),
          LocalAssum(na, ty),
          ext,
        )
        let (evars, b, arg, cstrs) = rew_gb_build_signature_aux(
          prop,
          env0,
          finalcstr,
          @engine.push_rel(LocalAssum(na, ty), env),
          ext,
          evars,
          b,
          cstrs,
        )
        let ty = @pretyping.nf_betaiota(env, rew_goalevars(evars), ty)
        let pred = @engine.mk_lambda(na, ty, b)
        let liftarg = @engine.mk_lambda(na, ty, arg)
        let (evars, arg1) = rew_app_poly_check(
          env,
          evars,
          rew_gb_forall_relation(prop),
          [ty, pred, liftarg],
        )
        (evars, @engine.mk_prod(na, ty, b), arg1, cstrs.prepend((ty, None)))
      }
    }
    (_, More(_, tail=_)) =>
      @lib.CErrors::anomaly(
        label="build_signature",
        @lib.str("not enough products."),
      )
    (_, Empty) =>
      match finalcstr {
        None | Some((_, None)) => {
          let t = @pretyping.nf_betaiota(env, evars.0, ty)
          let (evars, rel) = rew_gb_mk_relty(
            prop,
            env0,
            evars,
            env,
            ext,
            t,
            None,
          )
          (evars, t, rel, @list.singleton((t, Some(rel))))
        }
        Some((t, Some(rel))) => (evars, t, rel, @list.singleton((t, Some(rel))))
      }
  }
}

///|
/// [build_signature evars env ext m cstrs finalcstr]: build an inferred
/// signature from constraints on the arguments and expected output relation.
fn rew_gb_build_signature(
  prop : Bool,
  evars : Evars,
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  m : @kernel.Constr,
  cstrs : @list.List[(@kernel.Constr, @kernel.Constr?)?],
  finalcstr : (@kernel.Constr, @kernel.Constr?)?,
) -> (
  Evars,
  @kernel.Constr,
  @kernel.Constr,
  @list.List[(@kernel.Constr, @kernel.Constr?)],
) raise {
  rew_gb_build_signature_aux(prop, env, finalcstr, env, ext, evars, m, cstrs)
}

// Folding/unfolding of the tactic constants.

///|
/// [unfold_impl n sigma t]
fn rew_gb_unfold_impl(
  n : @kernel.Name,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, t) {
    App(_, [a, b]) =>
      // when eq_constr arrow (Lazy.force impl)
      @engine.mk_prod(
        @kernel.BinderAnnot::make(n, Relevant),
        a,
        @engine.Vars::lift(1, b),
      )
    _ => abort("Assert_failure: Rewrite.unfold_impl")
  }
}

///|
/// [unfold_all na sigma t]
fn rew_gb_unfold_all(
  na : @kernel.BinderAnnot,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, t) {
    App(_, [a, b]) =>
      // when eq_constr id (Lazy.force rocq_all)
      match @engine.kind(sigma, b) {
        Lambda(n, ty, b) => @engine.mk_prod(n, ty, b)
        _ =>
          @engine.mk_prod(
            na,
            a,
            @kernel.mk_app(@engine.Vars::lift(1, b), [@engine.mk_rel(1)]),
          )
      }
    _ => abort("Assert_failure: Rewrite.unfold_all")
  }
}

///|
/// [unfold_forall na sigma t]
fn rew_gb_unfold_forall(
  na : @kernel.BinderAnnot,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, t) {
    App(_, [a, b]) =>
      // when eq_constr id (Lazy.force rocq_all)
      match @engine.kind(sigma, b) {
        Lambda(n, ty, b) => @engine.mk_prod(n, ty, b)
        _ =>
          @engine.mk_prod(
            na,
            a,
            @kernel.mk_app(@engine.Vars::lift(1, b), [@engine.mk_rel(1)]),
          )
      }
    _ => abort("Assert_failure: Rewrite.unfold_forall")
  }
}

///|
/// [arrow_morphism env evd n ta tb a b]: the morphism and its unfolding
/// function [sigma -> t -> constr].
fn rew_gb_arrow_morphism(
  prop : Bool,
  env : @kernel.Env,
  evd : Evars,
  n : @kernel.Name,
  ta : @kernel.Constr,
  tb : @kernel.Constr,
  a : @kernel.Constr,
  b : @kernel.Constr,
) -> (
  (Evars, @kernel.Constr),
  (@engine.EvarMap, @kernel.Constr) -> @kernel.Constr,
) raise {
  let ap = @engine.is_Prop(rew_goalevars(evd), ta)
  let bp = @engine.is_Prop(rew_goalevars(evd), tb)
  if ap && bp {
    (
      rew_app_poly_check(env, evd, rew_impl, [a, b]),
      (sigma, t) => rew_gb_unfold_impl(n, sigma, t),
    )
  } else if ap {
    // Domain in Prop, CoDomain in Type
    (
      rew_app_poly_check(env, evd, rew_gb_arrow(prop), [a, b]),
      (sigma, t) => rew_gb_unfold_impl(n, sigma, t),
    )
    // (evd, mkProd (Anonymous, a, b)), (fun x -> x)
  } else if bp {
    // Dummy forall
    let na = @kernel.BinderAnnot::make(n, Relevant)
    (
      rew_app_poly_check(env, evd, rew_rocq_all, [
        a,
        @engine.mk_lambda(na, a, @engine.Vars::lift(1, b)),
      ]),
      (sigma, t) => rew_gb_unfold_forall(na, sigma, t),
    )
  } else {
    // None in Prop, use arrow
    (
      rew_app_poly_check(env, evd, rew_gb_arrow(prop), [a, b]),
      (sigma, t) => rew_gb_unfold_impl(n, sigma, t),
    )
  }
}

///|
/// [decomp_pointwise env sigma n c]
fn rew_gb_decomp_pointwise(
  prop : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> @kernel.Constr? raise {
  if n == 0 {
    Some(c)
  } else {
    match @engine.kind(sigma, c) {
      App(f, [_, _, relb]) if @engine.is_ref_x(
          env,
          sigma,
          rew_gb_pointwise_relation_ref(prop),
          f,
        ) => rew_gb_decomp_pointwise(prop, env, sigma, n - 1, relb)
      App(f, [_, _, arelb]) if @engine.is_ref_x(
          env,
          sigma,
          rew_gb_forall_relation_ref(prop),
          f,
        ) =>
        rew_gb_decomp_pointwise(
          prop,
          env,
          sigma,
          n - 1,
          @pretyping.beta_applist(
            sigma,
            (arelb, @list.singleton(@engine.mk_rel(1))),
          ),
        )
      _ =>
        // cf #11347: when rewriting a commutative cut, we
        // decomp_pointwise on "c := eq (Prop -> Prop)"
        // Maybe if funext is available it's possible to do something?
        None
    }
  }
}

///|
/// [apply_pointwise env sigma rel args]
fn rew_gb_apply_pointwise(
  prop : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rel : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  match args {
    More(arg, tail=args) =>
      match @engine.kind(sigma, rel) {
        App(f, [_, _, relb]) if @engine.is_ref_x(
            env,
            sigma,
            rew_gb_pointwise_relation_ref(prop),
            f,
          ) => rew_gb_apply_pointwise(prop, env, sigma, relb, args)
        App(f, [_, _, arelb]) if @engine.is_ref_x(
            env,
            sigma,
            rew_gb_forall_relation_ref(prop),
            f,
          ) =>
          rew_gb_apply_pointwise(
            prop,
            env,
            sigma,
            @pretyping.beta_applist(sigma, (arelb, @list.singleton(arg))),
            args,
          )
        _ => raise @clib.InvalidArgument("apply_pointwise")
      }
    Empty => rel
  }
}

///|
/// [refresh_univs env evars ty]
fn rew_gb_refresh_univs(
  env : @kernel.Env,
  evars : Evars,
  ty : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  let (evars1, ty) = @pretyping.refresh_universes(
    onlyalg=true,
    status=UnivFlexible(false),
    Some(false),
    env,
    evars.0,
    ty,
  )
  ((evars1, evars.1), ty)
}

///|
/// [pointwise_or_dep_relation env evars n t car rel]
fn rew_gb_pointwise_or_dep_relation(
  prop : Bool,
  env : @kernel.Env,
  evars : Evars,
  n : @kernel.Name,
  t : @kernel.Constr,
  car : @kernel.Constr,
  rel : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  let (evars, car) = rew_gb_refresh_univs(env, evars, car)
  if @engine.Vars::noccurn(rew_goalevars(evars), 1, car) &&
    @engine.Vars::noccurn(rew_goalevars(evars), 1, rel) {
    rew_gb_app_poly(prop, env, evars, rew_gb_pointwise_relation(prop), [
      t,
      @engine.Vars::lift(-1, car),
      @engine.Vars::lift(-1, rel),
    ])
  } else {
    rew_gb_app_poly(prop, env, evars, rew_gb_forall_relation(prop), [
      t,
      @engine.mk_lambda(@kernel.BinderAnnot::make(n, Relevant), t, car),
      @engine.mk_lambda(@kernel.BinderAnnot::make(n, Relevant), t, rel),
    ])
  }
}

///|
/// [aux] of [lift_cstr]: [None] is OCaml's [Not_found].
fn rew_gb_lift_cstr_aux(
  prop : Bool,
  cstr : (@kernel.Constr, @kernel.Constr?)?,
  evars : Evars,
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  prod : @kernel.Constr,
  n : Int32,
) -> (Evars, @kernel.Constr)? raise {
  if n == 0 {
    // start evars env ext prod
    match cstr {
      None | Some((_, None)) => {
        let (evars, rel) = rew_gb_mk_relation(prop, env, evars, prod)
        Some(rew_new_cstr_evar(evars, ext, rel))
      }
      Some((_, Some(rel))) => Some((evars, rel))
    }
  } else {
    let sigma = rew_goalevars(evars)
    match @engine.kind(sigma, @pretyping.whd_all(env, sigma, prod)) {
      Prod(na, ty, b) =>
        if @engine.Vars::noccurn(sigma, 1, b) {
          let b1 = @engine.Vars::lift(-1, b)
          match rew_gb_lift_cstr_aux(prop, cstr, evars, env, ext, b1, n - 1) {
            None => None
            Some((evars, rb)) =>
              Some(
                rew_gb_app_poly(
                  prop,
                  env,
                  evars,
                  rew_gb_pointwise_relation(prop),
                  [ty, b1, rb],
                ),
              )
          }
        } else {
          let ext = @engine.push_rel_decl_to_named_context(
            env,
            sigma,
            LocalAssum(na, ty),
            ext,
          )
          match
            rew_gb_lift_cstr_aux(
              prop,
              cstr,
              evars,
              @engine.push_rel(LocalAssum(na, ty), env),
              ext,
              b,
              n - 1,
            ) {
            None => None
            Some((evars, rb)) =>
              Some(
                rew_gb_app_poly(
                  prop,
                  env,
                  evars,
                  rew_gb_forall_relation(prop),
                  [
                    ty,
                    @engine.mk_lambda(na, ty, b),
                    @engine.mk_lambda(na, ty, rb),
                  ],
                ),
              )
          }
        }
      _ => None
    }
  }
}

///|
/// [lift_cstr env ext evars args c ty cstr]
fn rew_gb_lift_cstr(
  prop : Bool,
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  evars : Evars,
  args : @list.List[@kernel.Constr],
  c : @kernel.Constr,
  ty : @kernel.Constr,
  cstr : (@kernel.Constr, @kernel.Constr?)?,
) -> (
  Evars,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @list.List[@kernel.Constr],
)? raise {
  let mut c = c
  let mut ty = ty
  let mut args = args
  while true {
    match args {
      Empty => return None
      More(arg, tail=rest) =>
        match
          rew_gb_lift_cstr_aux(
            prop,
            cstr,
            evars,
            env,
            ext,
            ty,
            rest.length() + 1,
          ) {
          Some((evars, found)) => return Some((evars, found, c, ty, args))
          None => {
            let sigma = rew_goalevars(evars)
            let ty1 = @pretyping.whd_all(env, sigma, ty)
            c = @kernel.mk_app(c, [arg])
            ty = @engine.prod_applist(sigma, ty1, [arg])
            args = rest
          }
        }
    }
  }
  None
}

///|
/// [unlift_cstr env sigma cstr]
fn rew_gb_unlift_cstr(
  prop : Bool,
  env : @kernel.Env,
  sigma : Evars,
  cstr : @kernel.Constr?,
) -> @kernel.Constr? raise {
  match cstr {
    None => None
    Some(codom) =>
      rew_gb_decomp_pointwise(prop, env, rew_goalevars(sigma), 1, codom)
  }
}

///|
/// [is_applied_rewrite_relation env sigma rels t]: looking up declared
/// rewrite relations (instances of [RewriteRelation]).
fn rew_gb_is_applied_rewrite_relation(
  prop : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rels : @kernel.RelContext,
  t : @kernel.Constr,
) -> @kernel.Constr? raise {
  match @engine.kind(sigma, t) {
    App(c, args) if args.length() >= 2 => {
      let head = if @engine.is_app(sigma, c) {
        (try! @engine.dest_app(sigma, c)).0
      } else {
        c
      }
      if @engine.is_ref_x(env, sigma, rew_rocq_eq_ref(), head) {
        None
      } else {
        try {
          let env1 = @engine.push_rel_context(rels, env)
          match rew_decompose_app_rel(env1, sigma, t) {
            None => None
            Some((equiv, ty1, ty2, _concl, _c1, _c2)) => {
              let ((evars, _evset), inst) = rew_gb_app_poly(
                prop,
                env1,
                (sigma, @sorted_set.SortedSet::empty()),
                rew_gb_rewrite_relation_class(prop),
                [ty1, equiv],
              )
              let (sigma, _) = resolve_one_typeclass(env1, evars, inst)
              // We check that the relation is homogeneous *after* launching
              // resolution, as this convertibility test might be expensive
              // in general (e.g. this slows down mathcomp-odd-order).
              match rew_evd_convertible(env, sigma, ty1, ty2) {
                None => None
                Some(_) => Some(@engine.it_mk_prod_or_letin_e(t, rels))
              }
            }
          }
        } catch {
          e => if @lib.CErrors::noncritical(e) { None } else { raise e }
        }
      }
    }
    _ => None
  }
}

///|
/// [PropGlobal.inverse env evd car rel]
fn rew_prop_inverse(
  env : @kernel.Env,
  evd : Evars,
  car : @kernel.Constr,
  rel : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_app_poly_check(env, evd, rew_gb_rocq_inverse(true), [
    car, car, @engine.mk_prop, rel,
  ])
}

///|
/// [TypeGlobal.inverse env (evd, cstrs) car rel]
fn rew_type_inverse(
  env : @kernel.Env,
  evars : Evars,
  car : @kernel.Constr,
  rel : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  let (evd, cstrs) = evars
  let (evd, car) = @pretyping.refresh_universes(
    onlyalg=true,
    Some(false),
    env,
    evd,
    car,
  )
  let (evd, sort) = @engine.new_Type(rigid=UnivFlexible(false), evd)
  rew_app_poly_check(env, (evd, cstrs), rew_gb_rocq_inverse(false), [
    car, car, sort, rel,
  ])
}

// [PropGlobal] / [TypeGlobal]: the instances of [GlobalBindings], as
// namespaces whose static functions call the [rew_gb_*] functions above.
// Only the members used outside the functor are wrapped; the others are
// the [rew_gb_*] functions themselves.

///|
/// [PropGlobal]
#warnings("-struct_never_constructed")
priv struct PropGlobal {}

///|
/// [TypeGlobal]
#warnings("-struct_never_constructed")
priv struct TypeGlobal {}

///|
/// [PropGlobal.rocq_forall]
fn PropGlobal::rocq_forall(
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_rocq_forall(true)(env, evars)
}

///|
/// [PropGlobal.proper_type]
fn PropGlobal::proper_type(
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_proper_type(true)(env, evars)
}

///|
/// [PropGlobal.proper_proj]
fn PropGlobal::proper_proj() -> @kernel.GlobRef raise {
  rew_gb_proper_proj(true)
}

///|
/// [PropGlobal.get_reflexive_proof]
fn PropGlobal::get_reflexive_proof(
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_get_reflexive_proof(true, env, evars, carrier, relation)
}

///|
/// [PropGlobal.get_symmetric_proof]
fn PropGlobal::get_symmetric_proof(
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_get_symmetric_proof(true, env, evars, carrier, relation)
}

///|
/// [PropGlobal.get_transitive_proof]
fn PropGlobal::get_transitive_proof(
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_get_transitive_proof(true, env, evars, carrier, relation)
}

///|
/// [PropGlobal.mk_relation]
fn PropGlobal::mk_relation(
  env : @kernel.Env,
  evars : Evars,
  ty : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_mk_relation(true, env, evars, ty)
}

///|
/// [PropGlobal.build_signature]
fn PropGlobal::build_signature(
  evars : Evars,
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  m : @kernel.Constr,
  cstrs : @list.List[(@kernel.Constr, @kernel.Constr?)?],
  finalcstr : (@kernel.Constr, @kernel.Constr?)?,
) -> (
  Evars,
  @kernel.Constr,
  @kernel.Constr,
  @list.List[(@kernel.Constr, @kernel.Constr?)],
) raise {
  rew_gb_build_signature(true, evars, env, ext, m, cstrs, finalcstr)
}

///|
/// [PropGlobal.arrow_morphism]
fn PropGlobal::arrow_morphism(
  env : @kernel.Env,
  evd : Evars,
  n : @kernel.Name,
  ta : @kernel.Constr,
  tb : @kernel.Constr,
  a : @kernel.Constr,
  b : @kernel.Constr,
) -> (
  (Evars, @kernel.Constr),
  (@engine.EvarMap, @kernel.Constr) -> @kernel.Constr,
) raise {
  rew_gb_arrow_morphism(true, env, evd, n, ta, tb, a, b)
}

///|
/// [PropGlobal.apply_pointwise]
fn PropGlobal::apply_pointwise(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rel : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  rew_gb_apply_pointwise(true, env, sigma, rel, args)
}

///|
/// [PropGlobal.pointwise_or_dep_relation]
fn PropGlobal::pointwise_or_dep_relation(
  env : @kernel.Env,
  evars : Evars,
  n : @kernel.Name,
  t : @kernel.Constr,
  car : @kernel.Constr,
  rel : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_pointwise_or_dep_relation(true, env, evars, n, t, car, rel)
}

///|
/// [PropGlobal.lift_cstr]
fn PropGlobal::lift_cstr(
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  evars : Evars,
  args : @list.List[@kernel.Constr],
  c : @kernel.Constr,
  ty : @kernel.Constr,
  cstr : (@kernel.Constr, @kernel.Constr?)?,
) -> (
  Evars,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @list.List[@kernel.Constr],
)? raise {
  rew_gb_lift_cstr(true, env, ext, evars, args, c, ty, cstr)
}

///|
/// [PropGlobal.unlift_cstr]
fn PropGlobal::unlift_cstr(
  env : @kernel.Env,
  sigma : Evars,
  cstr : @kernel.Constr?,
) -> @kernel.Constr? raise {
  rew_gb_unlift_cstr(true, env, sigma, cstr)
}

///|
/// [TypeGlobal.rocq_forall]
fn TypeGlobal::rocq_forall(
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_rocq_forall(false)(env, evars)
}

///|
/// [TypeGlobal.arrow]
fn TypeGlobal::arrow(
  env : @kernel.Env,
  evars : Evars,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_arrow(false)(env, evars)
}

///|
/// [TypeGlobal.get_reflexive_proof]
fn TypeGlobal::get_reflexive_proof(
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_get_reflexive_proof(false, env, evars, carrier, relation)
}

///|
/// [TypeGlobal.get_symmetric_proof]
fn TypeGlobal::get_symmetric_proof(
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_get_symmetric_proof(false, env, evars, carrier, relation)
}

///|
/// [TypeGlobal.get_transitive_proof]
fn TypeGlobal::get_transitive_proof(
  env : @kernel.Env,
  evars : Evars,
  carrier : @kernel.Constr,
  relation : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_get_transitive_proof(false, env, evars, carrier, relation)
}

///|
/// [TypeGlobal.mk_relation]
fn TypeGlobal::mk_relation(
  env : @kernel.Env,
  evars : Evars,
  ty : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_mk_relation(false, env, evars, ty)
}

///|
/// [TypeGlobal.arrow_morphism]
fn TypeGlobal::arrow_morphism(
  env : @kernel.Env,
  evd : Evars,
  n : @kernel.Name,
  ta : @kernel.Constr,
  tb : @kernel.Constr,
  a : @kernel.Constr,
  b : @kernel.Constr,
) -> (
  (Evars, @kernel.Constr),
  (@engine.EvarMap, @kernel.Constr) -> @kernel.Constr,
) raise {
  rew_gb_arrow_morphism(false, env, evd, n, ta, tb, a, b)
}

///|
/// [TypeGlobal.apply_pointwise]
fn TypeGlobal::apply_pointwise(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rel : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  rew_gb_apply_pointwise(false, env, sigma, rel, args)
}

///|
/// [TypeGlobal.pointwise_or_dep_relation]
fn TypeGlobal::pointwise_or_dep_relation(
  env : @kernel.Env,
  evars : Evars,
  n : @kernel.Name,
  t : @kernel.Constr,
  car : @kernel.Constr,
  rel : @kernel.Constr,
) -> (Evars, @kernel.Constr) raise {
  rew_gb_pointwise_or_dep_relation(false, env, evars, n, t, car, rel)
}

///|
/// [TypeGlobal.lift_cstr]
fn TypeGlobal::lift_cstr(
  env : @kernel.Env,
  ext : @engine.ExtNamedContext,
  evars : Evars,
  args : @list.List[@kernel.Constr],
  c : @kernel.Constr,
  ty : @kernel.Constr,
  cstr : (@kernel.Constr, @kernel.Constr?)?,
) -> (
  Evars,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @list.List[@kernel.Constr],
)? raise {
  rew_gb_lift_cstr(false, env, ext, evars, args, c, ty, cstr)
}

///|
/// [TypeGlobal.unlift_cstr]
fn TypeGlobal::unlift_cstr(
  env : @kernel.Env,
  sigma : Evars,
  cstr : @kernel.Constr?,
) -> @kernel.Constr? raise {
  rew_gb_unlift_cstr(false, env, sigma, cstr)
}

///|
/// [TypeGlobal.unfold_all]
fn TypeGlobal::unfold_all(
  na : @kernel.BinderAnnot,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  rew_gb_unfold_all(na, sigma, t)
}

///|
/// [TypeGlobal.unfold_forall]
fn TypeGlobal::unfold_forall(
  na : @kernel.BinderAnnot,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  rew_gb_unfold_forall(na, sigma, t)
}
