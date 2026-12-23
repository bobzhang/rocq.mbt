// Port of interp/impargs.ml: computation and declaration of implicit arguments.
//
// Deviations:
// * EConstr is the kernel [Constr] (as everywhere in this port):
//   [EConstr.of_constr], [EConstr.Unsafe.to_constr] and
//   [EConstr.of_binder_annot] are the identity; [kind sigma c] is
//   [@engine.kind]; [EConstr.iter_with_full_binders] is
//   [@engine.fold_constr_with_full_binders] with a unit accumulator.
// * [whd_prod] uses the kernel CClosure machine as OCaml does;
//   [CClosure.usubs_lift] is private in src/kernel, so it is re-implemented
//   here as [imp_usubs_lift] (with the public [@kernel.subs_lift]).
// * The options "Implicit Arguments", "Strict Implicit", "Strongly Strict
//   Implicit", "Contextual Implicit", "Reversible Pattern Implicit" and
//   "Maximal Implicit Insertion" are NOT declared here: as in OCaml they are
//   declared in vernac/vernacentries.ml (which calls [make_*_implicit_args]
//   / [is_*_implicit_args]); declaring them here too would make the vernac
//   port declare them twice. The flags themselves ([implicit_args]) are a
//   plain ref, as in OCaml.
// * The summaries ("implicits", "section-implicits") and the library object
//   "IMPLICITS" are registered at initialisation ([fn init]).
// * [Environ.QGlobRef.Map] is a sorted map on [GlobRef] (kernel names are
//   structural, see src/pretyping/arguments_renaming.mbt).
// * Private types and constructors: [implicits_flags] is
//   [ImpImplicitsFlags]; [on_trailing_implicit] is [ImpOnTrailing] with
//   constructors [ImpError | ImpInfo | ImpSilent] ([Error] is a builtin
//   name); [implicit_interactive_request] is [ImpInteractiveRequest] and
//   [implicit_discharge_request] is [ImpDischargeRequest] (constructors
//   kept). The abstract [implicit_side_condition] is
//   [ImplicitSideCondition] (constructors [DefaultImpArgs | LessArgsThan]
//   are not exported, as in the .mli).
// * [Util.union] is [Result] ([Inl] = [Ok], [Inr] = [Err]); the
//   [int list Lazy.t] of [select_impargs_size_for_proj] is a thunk.
// * [Not_found]: [implicits_of_global] uses the options returned by the
//   table and by [@pretyping.arguments_names]; in [discharge_implicits] the
//   [Not_found] of [Global.section_instance] ([@library.NotFound]) is
//   caught as in OCaml ([Id.Map.get] in [impls_of_context] is an assert).
//   [Environ.lookup_named] failing in [compute_var_implicits] raises
//   [@library.NotFound] (never caught by callers); in
//   [is_flexible_reference] the variable comes from a well-typed term and
//   its absence aborts.
// * [List.chop]/[List.map2]/[List.firstn] failures that OCaml does not
//   catch raise [Failure]/[@clib.InvalidArgument]; [List.combine] of two
//   lists computed from the same term aborts.
// * Optional arguments are placed last: [compute_implicits_with_manual env
//   sigma typ enriching l ~silent], [declare_manual_implicits local ref l
//   ~enriching], [maybe_declare_manual_implicits local ref l ~enriching].
// * Reserved words: parameters [local] / [ref] are [local_] / [ref_].
// * [NewProfile.profile] wrappers are dropped (no profiler in this layer).

///|
fn imp_usubs_lift(e : @kernel.USubs) -> @kernel.USubs {
  { subs: @kernel.subs_lift(e.subs), univs: e.univs, }
}

///|
/// [whd_prod]: weak head normal form, then the product, if any.
fn imp_whd_prod(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr)? raise {
  let infos = @engine.create_clos_infos(env, sigma, @kernel.red_all)
  let tab = @kernel.create_tab()
  let typ = @kernel.inject(typ)
  let (typ, _stk) = @kernel.whd_stack(infos, tab, typ, @list.List([]))
  match typ.fterm_of() {
    FProd(na, c1, c2, e) => {
      let c1 = @kernel.term_of_fconstr(c1)
      let c2 = @kernel.term_of_fconstr(@kernel.mk_clos(imp_usubs_lift(e), c2))
      Some((na, c1, c2))
    }
    _ => None
  }
}

// Flags governing the computation of implicit arguments -------------------

///|
priv struct ImpImplicitsFlags {
  auto : Bool // automatic or manual only
  strict : Bool // true = strict
  strongly_strict : Bool // true = strongly strict
  reversible_pattern : Bool
  contextual : Bool // true = contextual
  maximal : Bool
}

///|
let imp_implicit_args : Ref[ImpImplicitsFlags] = Ref({
  auto: false,
  strict: true,
  strongly_strict: false,
  reversible_pattern: false,
  contextual: false,
  maximal: false,
})

///|
pub fn make_implicit_args(flag : Bool) -> Unit {
  imp_implicit_args.val = { ..imp_implicit_args.val, auto: flag, }
}

///|
pub fn make_strict_implicit_args(flag : Bool) -> Unit {
  imp_implicit_args.val = { ..imp_implicit_args.val, strict: flag, }
}

///|
pub fn make_strongly_strict_implicit_args(flag : Bool) -> Unit {
  imp_implicit_args.val = { ..imp_implicit_args.val, strongly_strict: flag, }
}

///|
pub fn make_reversible_pattern_implicit_args(flag : Bool) -> Unit {
  imp_implicit_args.val = { ..imp_implicit_args.val, reversible_pattern: flag, }
}

///|
pub fn make_contextual_implicit_args(flag : Bool) -> Unit {
  imp_implicit_args.val = { ..imp_implicit_args.val, contextual: flag, }
}

///|
pub fn make_maximal_implicit_args(flag : Bool) -> Unit {
  imp_implicit_args.val = { ..imp_implicit_args.val, maximal: flag, }
}

///|
pub fn is_implicit_args() -> Bool {
  imp_implicit_args.val.auto
}

///|
pub fn is_strict_implicit_args() -> Bool {
  imp_implicit_args.val.strict
}

///|
pub fn is_strongly_strict_implicit_args() -> Bool {
  imp_implicit_args.val.strongly_strict
}

///|
pub fn is_reversible_pattern_implicit_args() -> Bool {
  imp_implicit_args.val.reversible_pattern
}

///|
pub fn is_contextual_implicit_args() -> Bool {
  imp_implicit_args.val.contextual
}

///|
pub fn is_maximal_implicit_args() -> Bool {
  imp_implicit_args.val.maximal
}

///|
/// [with_implicit_protection f x]: run [f x], restoring the implicit
/// argument flags afterwards (also when [f] raises).
pub fn[A, B] with_implicit_protection(f : (A) -> B raise?, x : A) -> B raise? {
  @lib.Flags::with_modified_ref(imp_implicit_args, fl => fl, f, x)
}

///|
priv enum ImpOnTrailing {
  ImpError
  ImpInfo
  ImpSilent
}

///|
fn imp_msg_trailing_implicit(
  fail : ImpOnTrailing,
  na : @kernel.Name,
  i : Int32,
) -> Unit raise @lib.UserError {
  let pos = match na {
    Anonymous => "number " + i.to_string()
    Name(id) => id
  }
  let str1 = "Argument " + pos + " is a trailing implicit, "
  match fail {
    ImpError =>
      @lib.user_err(
        @lib.strbrk(
          str1 +
          "so it can't be declared non maximal. Please use { } instead of [ ].",
        ),
      )
    ImpInfo =>
      @lib.Flags::if_verbose(
        pp => @lib.Feedback::msg_info(pp),
        @lib.strbrk(str1 + "so it has been declared maximally inserted."),
      )
    ImpSilent => ()
  }
}

///|
fn imp_set_maximality(
  fail : ImpOnTrailing,
  na : @kernel.Name,
  i : Int32,
  imps : @list.List[ImplicitStatus],
  b : Bool,
) -> Bool raise @lib.UserError {
  // Force maximal insertion on ending implicits (compatibility)
  b ||
  ({
    let b2 = imps.all(x => x is Some(_))
    if b2 {
      imp_msg_trailing_implicit(fail, na, i)
    }
    b2
  })
}

// Computation of implicit arguments ----------------------------------------

///|
/// [argument_position]
#derive(Eq, Debug)
pub(all) enum ArgumentPosition {
  Conclusion
  Hyp(Int32)
}

///|
/// [implicit_explanation]: why an argument is inferable as implicit.
#derive(Eq, Debug)
pub(all) enum ImplicitExplanation {
  /// The implicit argument can be found by unification along a rigid path.
  DepRigid(ArgumentPosition)
  /// The implicit argument can be found by unification along a collapsible
  /// path only.
  DepFlex(ArgumentPosition)
  /// [DepFlexAndRigid(flex, rig)]
  DepFlexAndRigid(ArgumentPosition, ArgumentPosition)
  /// The argument has been explicitly set as implicit.
  Manual
}

///|
fn imp_argument_less(p : ArgumentPosition, q : ArgumentPosition) -> Bool {
  match (p, q) {
    (Hyp(n), Hyp(n2)) => n < n2
    (Hyp(_), Conclusion) => true
    (Conclusion, _) => false
  }
}

///|
fn imp_update(
  pos : ArgumentPosition,
  rig : Bool,
  st : ImplicitExplanation?,
) -> ImplicitExplanation? {
  let e = if rig {
    match st {
      None => DepRigid(pos)
      Some(DepRigid(n) as x) =>
        if imp_argument_less(pos, n) {
          DepRigid(pos)
        } else {
          x
        }
      Some(DepFlexAndRigid(fpos, rpos) as x) =>
        if imp_argument_less(pos, fpos) || pos == fpos {
          DepRigid(pos)
        } else if imp_argument_less(pos, rpos) {
          DepFlexAndRigid(fpos, pos)
        } else {
          x
        }
      Some(DepFlex(fpos)) =>
        if imp_argument_less(pos, fpos) || pos == fpos {
          DepRigid(pos)
        } else {
          DepFlexAndRigid(fpos, pos)
        }
      Some(Manual) => abort("Assert_failure: Impargs.update")
    }
  } else {
    match st {
      None => DepFlex(pos)
      Some(DepRigid(rpos) as x) =>
        if imp_argument_less(pos, rpos) {
          DepFlexAndRigid(pos, rpos)
        } else {
          x
        }
      Some(DepFlexAndRigid(fpos, rpos) as x) =>
        if imp_argument_less(pos, fpos) {
          DepFlexAndRigid(pos, rpos)
        } else {
          x
        }
      Some(DepFlex(fpos) as x) =>
        if imp_argument_less(pos, fpos) {
          DepFlex(pos)
        } else {
          x
        }
      Some(Manual) => abort("Assert_failure: Impargs.update")
    }
  }
  Some(e)
}

///|
/// Modified [is_rigid_reference] with a truncated env.
fn imp_is_flexible_reference(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  bound : Int32,
  depth : Int32,
  f : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, f) {
    Rel(n) if n >= bound + depth => false // inductive type
    Rel(n) if n >= depth => true // previous argument
    Rel(_) => false // since local definitions have been expanded
    Const(kn, _) => {
      let cb = env.lookup_constant(kn)
      match cb.const_body {
        Def(_) => true
        _ => false
      }
    }
    Var(id) =>
      match env.lookup_named(id) {
        Some(NLocalDef(_, _, _, _)) => true
        Some(NLocalAssum(_, _, _)) => false
        None => abort("Not_found: Environ.lookup_named " + id)
      }
    Ind(_, _) | Construct(_, _) => false
    _ => true
  }
}

///|
fn imp_is_reversible_pattern(
  sigma : @engine.EvarMap,
  bound : Int32,
  depth : Int32,
  f : @kernel.Constr,
  l : Array[@kernel.Constr],
) -> Bool {
  match @engine.kind(sigma, f) {
    Rel(n) => {
      if !(n < bound + depth && n >= depth) {
        return false
      }
      for c in l {
        match @engine.kind(sigma, c) {
          Rel(k) if k < depth => ()
          _ => return false
        }
      }
      // [Array.distinct l] compares the raw (unexpanded) terms structurally.
      for i in 0..<l.length() {
        for j in (i + 1)..<l.length() {
          if @kernel.eq_constr(l[i], l[j]) {
            return false
          }
        }
      }
      true
    }
    _ => false
  }
}

///|
/// Precondition: rels in env are for inductive types only.
fn imp_add_free_rels_until(
  strict : Bool,
  strongly_strict : Bool,
  revpat : Bool,
  bound : Int32,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  m : @kernel.Constr,
  pos : ArgumentPosition,
  acc : Array[ImplicitExplanation?],
) -> Array[ImplicitExplanation?] raise {
  fn frec(
    rig : Bool,
    ed : (@kernel.Env, Int32),
    c : @kernel.Constr,
  ) -> Unit raise {
    let (env, depth) = ed
    let hd = if strict {
      @pretyping.clos_whd_flags(@kernel.red_all, env, sigma, c)
    } else {
      c
    }
    let c = if strongly_strict { hd } else { c }
    let iter = (rig2 : Bool) => {
      @engine.fold_constr_with_full_binders(
        env,
        sigma,
        fn(d, ed : (@kernel.Env, Int32)) raise { (ed.0.push_rel(d), ed.1 + 1) },
        fn(ed, _, c) raise { frec(rig2, ed, c) },
        ed,
        (),
        c,
      )
    }
    match @engine.kind(sigma, hd) {
      Rel(n) if n < bound + depth && n >= depth => {
        let i = bound + depth - n - 1
        acc[i] = imp_update(pos, rig, acc[i])
      }
      App(f, l) if revpat &&
        imp_is_reversible_pattern(sigma, bound, depth, f, l) => {
        let n = match @engine.kind(sigma, f) {
          Rel(n) => n
          _ => abort("destRel")
        }
        let i = bound + depth - n - 1
        acc[i] = imp_update(pos, rig, acc[i])
      }
      App(f, _) if rig && imp_is_flexible_reference(env, sigma, bound, depth, f) =>
        if !strict {
          iter(false)
        }
      Proj(_, _, _) if rig => if !strict { iter(false) }
      Case(_, _, _, _, _, _, _) if rig => if !strict { iter(false) }
      Evar(_, _) => ()
      _ => iter(rig)
    }
  }

  if !@engine.Vars::noccur_between(sigma, 1, bound, m) {
    frec(true, (env, 1), m)
  }
  acc
}

///|
/// Compute the list of implicit arguments.
fn imp_is_rigid_head(sigma : @engine.EvarMap, t : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, t) {
    Rel(_) | Evar(_, _) => false
    Ind(_, _) | Const(_, _) | Var(_) | Sort(_) => true
    Case(_, _, _, _, _, f, _) => imp_is_rigid_head(sigma, f)
    Proj(_, _, _) => true
    App(f, args) =>
      match @engine.kind(sigma, f) {
        Fix(fx) => imp_is_rigid_head(sigma, args[fx.recindxs[fx.index]])
        _ => imp_is_rigid_head(sigma, f)
      }
    _ => abort("Assert_failure: Impargs.is_rigid_head")
  }
}

///|
fn imp_is_rigid(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  match imp_whd_prod(env, sigma, t) {
    Some((na, a, b)) => {
      let (_, t) = @pretyping.whd_decompose_prod(
        env.push_rel(LocalAssum(na, a)),
        sigma,
        b,
      )
      imp_is_rigid_head(sigma, t)
    }
    None => true
  }
}

///|
fn imp_set_names(
  allrels : @list.List[@sorted_set.SortedSet[Int32]],
  names : @list.List[(@kernel.Name, @sorted_set.SortedSet[Int32])],
) -> (Int32, Int32, @list.List[ImplicitPosition]) {
  match names {
    Empty => (1, 1, @list.List([]))
    More((na, rels2), tail=names) => {
      let (absolute_pos, nnondep, names) = imp_set_names(
        allrels.prepend(rels2),
        names,
      )
      let mut isdep = false
      for i, rels in allrels {
        if rels.contains(i + 1) {
          isdep = true
          break
        }
      }
      let (nnondep2, dep_pos) = if isdep {
        (nnondep, None)
      } else {
        (nnondep + 1, Some(nnondep))
      }
      (absolute_pos + 1, nnondep2, names.prepend((na, absolute_pos, dep_pos)))
    }
  }
}

///|
/// [compute_implicits_names env sigma t]
pub fn compute_implicits_names(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @list.List[ImplicitPosition] raise {
  fn aux(
    env : @kernel.Env,
    names : @list.List[(@kernel.Name, @sorted_set.SortedSet[Int32])],
    t : @kernel.Constr,
  ) -> @list.List[ImplicitPosition] raise {
    match imp_whd_prod(env, sigma, t) {
      Some((na, a, b)) => {
        let rels = @engine.free_rels(sigma, a)
        aux(env.push_rel(LocalAssum(na, a)), names.prepend((na.name, rels)), b)
      }
      None => {
        let rels = @engine.free_rels(sigma, t)
        let (_, _, names) = imp_set_names(@list.List::singleton(rels), names)
        names.rev()
      }
    }
  }

  aux(env, @list.List([]), t)
}

///|
fn imp_compute_implicits_explanation_gen(
  strict : Bool,
  strongly_strict : Bool,
  revpat : Bool,
  contextual : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @list.List[ImplicitExplanation?] raise {
  fn aux(
    env : @kernel.Env,
    n : Int32,
    t : @kernel.Constr,
  ) -> Array[ImplicitExplanation?] raise {
    match imp_whd_prod(env, sigma, t) {
      Some((na, a, b)) =>
        imp_add_free_rels_until(
          strict,
          strongly_strict,
          revpat,
          n,
          env,
          sigma,
          a,
          Hyp(n + 1),
          aux(env.push_rel(LocalAssum(na, a)), n + 1, b),
        )
      None => {
        let v : Array[ImplicitExplanation?] = Array::make(n, None)
        if contextual {
          imp_add_free_rels_until(
            strict,
            strongly_strict,
            revpat,
            n,
            env,
            sigma,
            t,
            Conclusion,
            v,
          )
        } else {
          v
        }
      }
    }
  }

  match imp_whd_prod(env, sigma, t) {
    Some((na, a, b)) => {
      let v = aux(env.push_rel(LocalAssum(na, a)), 1, b)
      @list.List(v)
    }
    None => @list.List([])
  }
}

///|
fn imp_compute_implicits_explanation_flags(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : ImpImplicitsFlags,
  t : @kernel.Constr,
) -> @list.List[ImplicitExplanation?] raise {
  imp_compute_implicits_explanation_gen(
    f.strict || f.strongly_strict,
    f.strongly_strict,
    f.reversible_pattern,
    f.contextual,
    env,
    sigma,
    t,
  )
}

///|
/// [List.combine]: lists of different lengths are an anomaly.
fn[A, B] imp_combine(
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[(A, B)] {
  if l1.length() != l2.length() {
    abort("Invalid_argument: List.combine")
  }
  l1.zip(l2)
}

///|
fn imp_compute_implicits_flags(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : ImpImplicitsFlags,
  t : @kernel.Constr,
) -> @list.List[(ImplicitPosition, ImplicitExplanation?)] raise {
  imp_combine(
    compute_implicits_names(env, sigma, t),
    imp_compute_implicits_explanation_flags(env, sigma, f, t),
  )
}

///|
fn imp_compute_auto_implicits(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : ImpImplicitsFlags,
  enriching : Bool,
  t : @kernel.Constr,
) -> @list.List[(ImplicitPosition, ImplicitExplanation?)] raise {
  imp_combine(
    compute_implicits_names(env, sigma, t),
    if enriching {
      imp_compute_implicits_explanation_flags(env, sigma, flags, t)
    } else {
      imp_compute_implicits_explanation_gen(
        false, false, false, true, env, sigma, t,
      )
    },
  )
}

// Extra information about implicit arguments --------------------------------

///|
/// [maximal_insertion]: true = maximal contextual insertion.
pub type MaximalInsertion = Bool

///|
/// [force_inference]: true = always infer, never turn into evar/subgoal.
pub type ForceInference = Bool

///|
/// [implicit_position]: name, absolute position, position among the
/// non-dependent arguments.
pub type ImplicitPosition = (@kernel.Name, Int32, Int32?)

///|
/// [implicit_status_info]
#derive(Eq, Debug)
pub(all) struct ImplicitStatusInfo {
  impl_pos : ImplicitPosition
  impl_expl : ImplicitExplanation
  impl_max : Bool
  impl_force : Bool
}

///|
/// [implicit_status]: [None] = not implicit.
pub type ImplicitStatus = ImplicitStatusInfo?

///|
/// [implicit_side_condition] (abstract).
#derive(Eq, Debug)
enum ImplicitSideCondition {
  DefaultImpArgs
  LessArgsThan(Int32)
}

///|
/// [implicits_list]
pub type ImplicitsList = (ImplicitSideCondition, @list.List[ImplicitStatus])

///|
pub fn is_status_implicit(st : ImplicitStatus) -> Bool {
  st is Some(_)
}

///|
fn imp_name_of_pos(k : Int32) -> String {
  "arg_" + k.to_string()
}

///|
pub fn binding_kind_of_status(st : ImplicitStatus) -> @pretyping.BindingKind {
  match st {
    Some({ impl_max: false, .. }) => NonMaxImplicit
    Some({ impl_max: true, .. }) => MaxImplicit
    None => Explicit
  }
}

///|
pub fn name_of_implicit(st : ImplicitStatus) -> String {
  match st {
    None => abort("Anomaly: Not an implicit argument.")
    Some({ impl_pos: (Name(id), _, _), .. }) => id
    Some({ impl_pos: (Anonymous, k, _), .. }) => imp_name_of_pos(k)
  }
}

///|
pub fn match_implicit(imp : ImplicitStatus, pos : Explicitation) -> Bool {
  match (imp, pos) {
    (None, _) => abort("Anomaly: Not an implicit argument.")
    (Some({ impl_pos: (Name(id), _, _), .. }), ExplByName(id2)) => id == id2
    (Some({ impl_pos: (_, _, Some(n)), .. }), ExplByPos(n2)) => n == n2
    (Some({ impl_pos: (_, n, _), .. }), ExplByName(id)) =>
      id == imp_name_of_pos(n)
    _ => false
  }
}

///|
pub fn maximal_insertion_of(st : ImplicitStatus) -> Bool {
  match st {
    Some(imp) => imp.impl_max
    None => abort("Anomaly: Not an implicit argument.")
  }
}

///|
pub fn force_inference_of(st : ImplicitStatus) -> Bool {
  match st {
    Some(imp) => imp.impl_force
    None => abort("Anomaly: Not an implicit argument.")
  }
}

///|
pub fn is_nondep_implicit(p : Int32, imps : @list.List[ImplicitStatus]) -> Bool {
  imps.any(st => {
    match st {
      Some({ impl_pos: (_, _, Some(p2)), .. }) => p == p2
      _ => false
    }
  })
}

///|
/// [is_inferable_implicit in_ctx n st]: [in_ctx] means we know the expected
/// type, [n] is the index of the argument.
pub fn is_inferable_implicit(
  in_ctx : Bool,
  n : Int32,
  st : ImplicitStatus,
) -> Bool {
  match st {
    None => false
    Some({ impl_expl: DepRigid(Hyp(p)), .. }) => in_ctx || n >= p
    Some({ impl_expl: DepFlex(Hyp(_)), .. }) => false
    Some({ impl_expl: DepFlexAndRigid(_, Hyp(q)), .. }) => in_ctx || n >= q
    Some({ impl_expl: DepRigid(Conclusion), .. }) => in_ctx
    Some({ impl_expl: DepFlex(Conclusion), .. }) => false
    Some({ impl_expl: DepFlexAndRigid(_, Conclusion), .. }) => in_ctx
    Some({ impl_expl: Manual, .. }) => true
  }
}

///|
pub fn explicitation(st : ImplicitStatus) -> Explicitation {
  match st {
    None => abort("Anomaly: not implicit")
    Some(imp) => {
      let (na, _, p) = imp.impl_pos
      match (na, p) {
        (Name(id), _) => ExplByName(id)
        (_, Some(p)) => ExplByPos(p)
        _ => abort("Anomaly: Implicit without a position")
      }
    }
  }
}

///|
pub fn positions_of_implicits(impls : ImplicitsList) -> @list.List[Int32] {
  let res : Array[Int32] = []
  let mut n = 1
  for st in impls.1 {
    if st is Some(_) {
      res.push(n)
    }
    n = n + 1
  }
  @list.List(res)
}

// Manage user-given implicit arguments --------------------------------------

///|
fn imp_prepare_implicits(
  i : Int32,
  f : ImpImplicitsFlags,
  imps : @list.List[(ImplicitPosition, ImplicitExplanation?)],
) -> @list.List[ImplicitStatus] raise @lib.UserError {
  match imps {
    Empty => @list.List([])
    More((pos, Some(imp)), tail=imps) => {
      let imps2 = imp_prepare_implicits(i + 1, f, imps)
      let data = {
        impl_pos: pos,
        impl_expl: imp,
        impl_max: imp_set_maximality(ImpSilent, pos.0, i, imps2, f.maximal),
        impl_force: true,
      }
      imps2.prepend(Some(data))
    }
    More(_, tail=imps) => imp_prepare_implicits(i + 1, f, imps).prepend(None)
  }
}

///|
fn imp_set_manual_implicits_merge(
  silent : Bool,
  flags : ImpImplicitsFlags,
  enriching : Bool,
  k : Int32,
  autoimps : @list.List[(ImplicitPosition, ImplicitExplanation?)],
  explimps : ManualImplicits,
) -> @list.List[ImplicitStatus] raise @lib.UserError {
  match (autoimps, explimps) {
    (More(autoimp, tail=autoimps), More(explimp, tail=explimps)) => {
      let imps2 = imp_set_manual_implicits_merge(
        silent,
        flags,
        enriching,
        k + 1,
        autoimps,
        explimps,
      )
      let st : ImplicitStatus = match (autoimp, explimp.v) {
        (((Name(_) as na, _, _) as pos, _), Some((_, max))) =>
          Some({
            impl_pos: pos,
            impl_expl: Manual,
            impl_max: imp_set_maximality(
              if silent {
                ImpSilent
              } else {
                ImpError
              },
              na,
              k,
              imps2,
              max,
            ),
            impl_force: true,
          })
        (((Anonymous, n1, n2), _), Some((na, max))) =>
          Some({
            impl_pos: (na, n1, n2),
            impl_expl: Manual,
            impl_max: max,
            impl_force: true,
          })
        ((pos, Some(exp)), None) if enriching =>
          Some({
            impl_pos: pos,
            impl_expl: exp,
            impl_max: imp_set_maximality(
              if silent {
                ImpSilent
              } else {
                ImpInfo
              },
              pos.0,
              k,
              imps2,
              flags.maximal,
            ),
            impl_force: true,
          })
        ((_, _), None) => None
      }
      imps2.prepend(st)
    }
    (Empty, Empty) => @list.List([])
    (Empty, _) => abort("Assert_failure: Impargs.set_manual_implicits")
    // possibly more automatic than manual implicit arguments when the
    // conclusion is an unfoldable constant
    (autoimps, Empty) =>
      imp_set_manual_implicits_merge(
        silent,
        flags,
        enriching,
        k,
        autoimps,
        @list.List::singleton(@lib.CAst::make(None)),
      )
  }
}

///|
fn imp_set_manual_implicits(
  silent : Bool,
  flags : ImpImplicitsFlags,
  enriching : Bool,
  autoimps : @list.List[(ImplicitPosition, ImplicitExplanation?)],
  l : ManualImplicits,
) -> @list.List[ImplicitStatus] raise @lib.UserError {
  // Compare with automatic implicits to recover printing data and names
  imp_set_manual_implicits_merge(silent, flags, enriching, 1, autoimps, l)
}

///|
fn imp_compute_semi_auto_implicits(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : ImpImplicitsFlags,
  t : @kernel.Constr,
) -> @list.List[ImplicitsList] raise {
  if !f.auto {
    @list.List::singleton((DefaultImpArgs, @list.List([])))
  } else {
    let l = imp_compute_implicits_flags(env, sigma, f, t)
    @list.List::singleton((DefaultImpArgs, imp_prepare_implicits(1, f, l)))
  }
}

// Constants ------------------------------------------------------------------

///|
fn imp_compute_constant_implicits(
  flags : ImpImplicitsFlags,
  cst : @kernel.Constant,
) -> @list.List[ImplicitsList] raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let cb = env.lookup_constant(cst)
  let ty = cb.const_type
  imp_compute_semi_auto_implicits(env, sigma, flags, ty)
}

// Inductives and constructors ------------------------------------------------
// Their implicit arguments are stored in an array, indexed by the inductive
// number, of pairs (i, v) where i are the implicit arguments of the
// inductive and v the array of implicit arguments of the constructors.

///|
fn imp_compute_mib_implicits(
  flags : ImpImplicitsFlags,
  kn : @kernel.MutInd,
) -> Array[
  (
    (@kernel.GlobRef, @list.List[ImplicitsList]),
    Array[(@kernel.GlobRef, @list.List[ImplicitsList])],
  ),
] raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let mib = env.lookup_mind(kn)
  // No need to lift, arities contain no de Bruijn
  let ar : Array[@kernel.RelDecl] = mib.mind_packets.mapi((i, mip) => {
    let ind : @kernel.Inductive = { mind: kn, idx: i, }
    // No need to care about constraints here ([NotFound] is only raised
    // for an unbound [VarRef])
    let (ty, _) = @kernel.type_of_global_in_context(env, IndRef(ind)) catch {
      _ => abort("unreachable")
    }
    let r = @kernel.lookup_mind_specif(env, ind).1.mind_relevance
    @kernel.RelDecl::LocalAssum(
      @kernel.BinderAnnot::make(Name(mip.mind_typename), r),
      ty,
    )
  })
  // [ar] is an OCaml rel_context (head = most recent declaration).
  let ar_ctx = @kernel.RelContext::of_oldest_first(ar.rev())
  let env_ar = env.push_rel_context(ar_ctx)
  let res = []
  for i, mip in mib.mind_packets {
    let ind : @kernel.Inductive = { mind: kn, idx: i, }
    let (ar, _) = @kernel.type_of_global_in_context(env, IndRef(ind)) catch {
      _ => abort("unreachable")
    }
    let ind_imps = (
      @kernel.GlobRef::IndRef(ind),
      imp_compute_semi_auto_implicits(env, sigma, flags, ar),
    )
    let cstrs = []
    for j, ctx_cty in mip.mind_nf_lc {
      let (ctx, cty) = ctx_cty
      let c = @kernel.it_mk_prod_or_letin(cty, ctx)
      cstrs.push(
        (
          @kernel.GlobRef::ConstructRef({ ind, idx: j + 1, }),
          imp_compute_semi_auto_implicits(env_ar, sigma, flags, c),
        ),
      )
    }
    res.push((ind_imps, cstrs))
  }
  res
}

///|
fn imp_compute_all_mib_implicits(
  flags : ImpImplicitsFlags,
  kn : @kernel.MutInd,
) -> @list.List[(@kernel.GlobRef, @list.List[ImplicitsList])] raise {
  let imps = imp_compute_mib_implicits(flags, kn)
  let res = []
  for p in imps {
    let (ind, cstrs) = p
    res.push(ind)
    for c in cstrs {
      res.push(c)
    }
  }
  @list.List(res)
}

// Variables ------------------------------------------------------------------

///|
fn imp_compute_var_implicits(
  flags : ImpImplicitsFlags,
  id : String,
) -> @list.List[ImplicitsList] raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let decl = match env.lookup_named(id) {
    Some(d) => d
    None => raise @library.NotFound
  }
  imp_compute_semi_auto_implicits(env, sigma, flags, decl.get_type())
}

///|
/// Implicits of a global reference.
fn imp_compute_global_implicits(
  flags : ImpImplicitsFlags,
  gr : @kernel.GlobRef,
) -> @list.List[ImplicitsList] raise {
  match gr {
    VarRef(id) => imp_compute_var_implicits(flags, id)
    ConstRef(kn) => imp_compute_constant_implicits(flags, kn)
    IndRef(ind) => imp_compute_mib_implicits(flags, ind.mind)[ind.idx].0.1
    ConstructRef(c) =>
      imp_compute_mib_implicits(flags, c.ind.mind)[c.ind.idx].1[c.idx - 1].1
  }
}

///|
/// [List.chop n l]: [Failure "List.chop"] if [l] is too short.
fn[A] imp_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  if n < 0 || l.length() < n {
    raise Failure("List.chop")
  }
  (l.take(n), l.drop(n))
}

///|
/// [List.map2]: [Invalid_argument "List.map2"] on lists of different
/// lengths.
fn[A, B, C] imp_map2(
  f : (A, B) -> C raise,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] raise {
  if l1.length() != l2.length() {
    raise @clib.InvalidArgument("List.map2")
  }
  l1.zip(l2).map(p => f(p.0, p.1))
}

///|
/// Merge a manual implicit position with an implicit_status list.
fn imp_merge_impls(
  old : ImplicitsList,
  new_ : ImplicitsList,
) -> ImplicitsList raise {
  let (cond, oldimpls) = old
  let (_, newimpls) = new_
  let (oldimpls, usersuffiximpls) = imp_chop(newimpls.length(), oldimpls)
  (
    cond,
    imp_map2(
      (orig : ImplicitStatus, ni : ImplicitStatus) => {
        match orig {
          Some({ impl_expl: Manual, .. }) => orig
          _ => ni
        }
      },
      oldimpls,
      newimpls,
    ).concat(usersuffiximpls),
  )
}

// Caching implicits ------------------------------------------------------------

///|
priv enum ImpInteractiveRequest {
  ImplAuto
  ImplManual(Int32)
}

///|
priv enum ImpDischargeRequest {
  ImplLocal
  ImplConstant(ImpImplicitsFlags)
  ImplMutualInductive(@kernel.MutInd, ImpImplicitsFlags)
  ImplInteractive(ImpImplicitsFlags, ImpInteractiveRequest)
}

///|
let imp_implicits_table : Ref[
  @sorted_map.SortedMap[@kernel.GlobRef, @list.List[ImplicitsList]],
] = @library.Summary::ref_(name="implicits", @sorted_map.SortedMap::empty())

///|
fn imp_rename(
  implicits : @list.List[ImplicitStatus],
  names : @list.List[@kernel.Name],
) -> @list.List[ImplicitStatus] {
  match (implicits, names) {
    (Empty, _) => @list.List([])
    (_, Empty) => implicits
    (More(Some(impl_), tail=implicits), More(Name(id), tail=names)) => {
      let (_, n1, n2) = impl_.impl_pos
      imp_rename(implicits, names).prepend(
        Some({ ..impl_, impl_pos: (Name(id), n1, n2), }),
      )
    }
    (More(imp, tail=implicits), More(_, tail=names)) =>
      imp_rename(implicits, names).prepend(imp)
  }
}

///|
/// [implicits_of_global ref]
pub fn implicits_of_global(ref_ : @kernel.GlobRef) -> @list.List[ImplicitsList] {
  let env = @library.Global::env()
  match imp_implicits_table.val.get(ref_.canonize()) {
    None => @list.List::singleton((DefaultImpArgs, @list.List([])))
    Some(l) =>
      match @pretyping.arguments_names(env, ref_) {
        None => l
        Some(rename_l) => l.map(p => (p.0, imp_rename(p.1, rename_l)))
      }
  }
}

///|
fn imp_cache_implicits_decl(
  d : (@kernel.GlobRef, @list.List[ImplicitsList]),
) -> Unit {
  let (ref_, imps) = d
  imp_implicits_table.val = imp_implicits_table.val.insert(
    ref_.canonize(),
    imps,
  )
}

///|
/// [implicits_obj]
type ImpImplicitsObj = (
  ImpDischargeRequest,
  @list.List[(@kernel.GlobRef, @list.List[ImplicitsList])],
)

///|
fn imp_load_implicits(_i : Int32, o : ImpImplicitsObj) -> Unit {
  o.1.each(imp_cache_implicits_decl)
}

///|
fn imp_cache_implicits(o : ImpImplicitsObj) -> Unit {
  imp_load_implicits(1, o)
}

///|
fn imp_subst_implicits_decl(
  subst : @kernel.Substitution,
  o : (@kernel.GlobRef, @list.List[ImplicitsList]),
) -> (@kernel.GlobRef, @list.List[ImplicitsList]) {
  let (r, imps) = o
  let r2 = @library.subst_global(subst, r).0
  if physical_equal(r, r2) {
    o
  } else {
    (r2, imps)
  }
}

///|
fn imp_subst_implicits(
  subst : @kernel.Substitution,
  o : ImpImplicitsObj,
) -> ImpImplicitsObj {
  let (_, l) = o
  // List.Smart.map
  let mut changed = false
  let l2 = l.map(d => {
    let d2 = imp_subst_implicits_decl(subst, d)
    if !physical_equal(d, d2) {
      changed = true
    }
    d2
  })
  (ImplLocal, if changed { l2 } else { l })
}

///|
/// This was moved out of lib.ml, however it is not stored with regular
/// implicit data.
let imp_sec_implicits : Ref[
  @sorted_map.SortedMap[String, @pretyping.BindingKind],
] = @library.Summary::ref_(
  name="section-implicits",
  @sorted_map.SortedMap::empty(),
)

///|
/// [impls_of_context vars]: [Id.Map.get] asserts that every variable has a
/// recorded status.
fn imp_impls_of_context(
  vars : @list.List[String],
) -> @list.List[ImplicitStatus] {
  let res = []
  let mut n = 1
  for id in vars {
    let impl_pos = (@kernel.Name::Name(id), n, None)
    let st : ImplicitStatus = match imp_sec_implicits.val.get(id) {
      // [Id.Map.get] is [assert false] on a missing key.
      None => abort("Assert_failure: Impargs.impls_of_context")
      Some(NonMaxImplicit) =>
        Some({ impl_pos, impl_expl: Manual, impl_max: false, impl_force: true, })
      Some(MaxImplicit) =>
        Some({ impl_pos, impl_expl: Manual, impl_max: true, impl_force: true, })
      Some(Explicit) => None
    }
    res.push(st)
    n = n + 1
  }
  @list.List(res)
}

///|
fn imp_adjust_side_condition(
  p : Int32,
  c : ImplicitSideCondition,
) -> ImplicitSideCondition {
  match c {
    LessArgsThan(n) => LessArgsThan(n + p)
    DefaultImpArgs => DefaultImpArgs
  }
}

///|
fn imp_lift_argument_position(
  p : Int32,
  a : ArgumentPosition,
) -> ArgumentPosition {
  match a {
    Conclusion => Conclusion
    Hyp(q) => Hyp(p + q)
  }
}

///|
fn imp_lift_explanation(
  p : Int32,
  e : ImplicitExplanation,
) -> ImplicitExplanation {
  match e {
    DepRigid(e) => DepRigid(imp_lift_argument_position(p, e))
    DepFlex(e) => DepFlex(imp_lift_argument_position(p, e))
    DepFlexAndRigid(e1, e2) =>
      DepFlexAndRigid(
        imp_lift_argument_position(p, e1),
        imp_lift_argument_position(p, e2),
      )
    Manual => Manual
  }
}

///|
fn imp_lift_implicits(
  p : Int32,
  imp : ImplicitStatusInfo,
) -> ImplicitStatusInfo {
  let (na, n1, o) = imp.impl_pos
  {
    ..imp,
    impl_pos: (na, n1 + p, o),
    impl_expl: imp_lift_explanation(p, imp.impl_expl),
  }
}

///|
fn imp_add_section_impls(
  vars : @list.List[String],
  extra_impls : @list.List[ImplicitStatus],
  il : ImplicitsList,
) -> ImplicitsList {
  let (cond, impls) = il
  let p = vars.length() - extra_impls.length()
  (
    imp_adjust_side_condition(p, cond),
    extra_impls.concat(impls.map(o => o.map(imp => imp_lift_implicits(p, imp)))),
  )
}

///|
fn imp_discharge_implicits(o : ImpImplicitsObj) -> ImpImplicitsObj? raise {
  let (req, l) = o
  match req {
    ImplLocal => None
    ImplMutualInductive(_, _) | ImplInteractive(_, _) | ImplConstant(_) => {
      // OCaml: [try ... with Not_found -> l]: [Global.section_instance]
      // of a reference not declared in the closing section.
      let l2 = l.map(p => {
        let (gr, l) = p
        let vars = @list.List(
          @library.Global::section_instance(gr).map(c => {
            match c {
              Var(id) => id
              _ => abort("Anomaly: destVar: not a variable")
            }
          }),
        )
        let extra_impls = imp_impls_of_context(vars)
        let newimpls = l.map(il => imp_add_section_impls(vars, extra_impls, il))
        (gr, newimpls)
      }) catch {
        @library.NotFound => l
        e => raise e
      }
      Some((req, l2))
    }
  }
}

///|
/// [List.firstn n l]: [Failure "firstn"] if [l] is too short.
fn[A] imp_firstn(n : Int32, l : @list.List[A]) -> @list.List[A] raise {
  if n < 0 || l.length() < n {
    raise Failure("firstn")
  }
  l.take(n)
}

///|
fn[A] imp_list_hd(l : @list.List[A]) -> A {
  match l {
    More(x, tail=_) => x
    Empty => abort("Failure: hd")
  }
}

///|
fn imp_rebuild_implicits(o : ImpImplicitsObj) -> ImpImplicitsObj raise {
  let (req, l) = o
  match req {
    ImplLocal => abort("Assert_failure: Impargs.rebuild_implicits")
    ImplConstant(flags) => {
      let (ref_, oldimpls) = imp_list_hd(l)
      let newimpls = imp_compute_global_implicits(flags, ref_)
      (
        req,
        @list.List::singleton(
          (ref_, imp_map2(imp_merge_impls, oldimpls, newimpls)),
        ),
      )
    }
    ImplMutualInductive(kn, flags) => {
      let newimpls = imp_compute_all_mib_implicits(flags, kn)
      fn aux(
        olds : @list.List[(@kernel.GlobRef, @list.List[ImplicitsList])],
        news : @list.List[(@kernel.GlobRef, @list.List[ImplicitsList])],
      ) -> @list.List[(@kernel.GlobRef, @list.List[ImplicitsList])] raise {
        match (olds, news) {
          (More((_, oldimpls), tail=old), More((gr, newimpls), tail=tl)) =>
            aux(old, tl).prepend(
              (gr, imp_map2(imp_merge_impls, oldimpls, newimpls)),
            )
          (Empty, Empty) => @list.List([])
          _ => abort("Assert_failure: Impargs.rebuild_implicits")
        }
      }

      (req, aux(l, newimpls))
    }
    ImplInteractive(flags, o) => {
      let (ref_, oldimpls) = imp_list_hd(l)
      let req2 = if @library.is_var_ref(ref_) &&
        @library.Global::is_in_section(ref_) {
        ImplLocal
      } else {
        req
      }
      let l2 = match o {
        ImplAuto => {
          let newimpls = imp_compute_global_implicits(flags, ref_)
          @list.List::singleton(
            (ref_, imp_map2(imp_merge_impls, oldimpls, newimpls)),
          )
        }
        ImplManual(userimplsize) =>
          if flags.auto {
            let newimpls = imp_list_hd(
              imp_compute_global_implicits(flags, ref_),
            )
            let p = newimpls.1.length() - userimplsize
            let newimpls = (newimpls.0, imp_firstn(p, newimpls.1))
            @list.List::singleton(
              (ref_, oldimpls.map(o => imp_merge_impls(o, newimpls))),
            )
          } else {
            @list.List::singleton((ref_, oldimpls))
          }
      }
      (req2, l2)
    }
  }
}

///|
fn imp_classify_implicits(o : ImpImplicitsObj) -> @library.Substitutivity {
  match o.0 {
    ImplLocal => Dispose
    _ => Substitute
  }
}

///|
let imp_in_implicits : (ImpImplicitsObj) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("IMPLICITS"),
    cache_function: o => imp_cache_implicits(o),
    load_function: (i, o) => imp_load_implicits(i, o),
    subst_function: imp_subst_implicits,
    classify_function: imp_classify_implicits,
    discharge_function: o => imp_discharge_implicits(o),
    rebuild_function: o => imp_rebuild_implicits(o),
  },
)

///|
fn imp_is_local(local_ : Bool, ref_ : @kernel.GlobRef) -> Bool {
  local_ || (@library.is_var_ref(ref_) && @library.Global::is_in_section(ref_))
}

///|
fn imp_declare_implicits_gen(
  req : ImpDischargeRequest,
  flags : ImpImplicitsFlags,
  ref_ : @kernel.GlobRef,
) -> Unit raise {
  let imps = imp_compute_global_implicits(flags, ref_)
  @library.Lib::add_leaf(
    imp_in_implicits((req, @list.List::singleton((ref_, imps)))),
  )
}

///|
/// [declare_implicits local ref]: declare the automatically computed
/// implicit arguments of [ref] (as with "Implicit Arguments" on).
pub fn declare_implicits(local_ : Bool, ref_ : @kernel.GlobRef) -> Unit raise {
  let flags = { ..imp_implicit_args.val, auto: true, }
  let req = if imp_is_local(local_, ref_) {
    ImplLocal
  } else {
    ImplInteractive(flags, ImplAuto)
  }
  imp_declare_implicits_gen(req, flags, ref_)
}

///|
/// [declare_var_implicits id ~impl]
pub fn declare_var_implicits(
  id : String,
  impl_~ : @pretyping.BindingKind,
) -> Unit raise {
  let flags = imp_implicit_args.val
  imp_sec_implicits.val = imp_sec_implicits.val.insert(id, impl_)
  imp_declare_implicits_gen(ImplLocal, flags, VarRef(id))
}

///|
/// [declare_constant_implicits con]
pub fn declare_constant_implicits(con : @kernel.Constant) -> Unit raise {
  let flags = imp_implicit_args.val
  imp_declare_implicits_gen(ImplConstant(flags), flags, ConstRef(con))
}

///|
/// [declare_mib_implicits kn]
pub fn declare_mib_implicits(kn : @kernel.MutInd) -> Unit raise {
  let flags = imp_implicit_args.val
  let imps = imp_compute_all_mib_implicits(flags, kn)
  @library.Lib::add_leaf(
    imp_in_implicits((ImplMutualInductive(kn, flags), imps)),
  )
}

// Declare manual implicits ----------------------------------------------------

///|
/// [manual_implicits]
pub type ManualImplicits = @list.List[@lib.CAst[(@kernel.Name, Bool)?]]

///|
/// [compute_implicits_with_manual env sigma ?silent typ enriching l]
pub fn compute_implicits_with_manual(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  enriching : Bool,
  l : ManualImplicits,
  silent~ : Bool = true,
) -> @list.List[ImplicitStatus] raise {
  let autoimpls = imp_compute_auto_implicits(
    env,
    sigma,
    imp_implicit_args.val,
    enriching,
    typ,
  )
  imp_set_manual_implicits(
    silent,
    imp_implicit_args.val,
    enriching,
    autoimpls,
    l,
  )
}

///|
fn imp_check_inclusion(
  l : @list.List[(@list.List[(@kernel.Name, @pretyping.BindingKind)], Int32)],
) -> Unit raise @lib.UserError {
  // Check strict inclusion
  fn aux(l : @list.List[Int32]) -> Unit raise @lib.UserError {
    match l {
      More(n1, tail=More(n2, tail=_) as nl) => {
        if n1 <= n2 {
          @lib.user_err(
            @lib.str(
              "Sequences of implicit arguments must be of different lengths.",
            ),
          )
        }
        aux(nl)
      }
      _ => ()
    }
  }

  aux(l.map(p => p.1))
}

///|
fn imp_check_rigidity(isrigid : Bool) -> Unit raise @lib.UserError {
  if !isrigid {
    @lib.user_err(
      @lib.strbrk(
        "Multiple sequences of implicit arguments available only for references that cannot be applied to an arbitrarily large number of arguments.",
      ),
    )
  }
}

///|
/// [projection_implicits env p impls]
pub fn projection_implicits(
  _env : @kernel.Env,
  p : @kernel.Projection,
  impls : @list.List[ImplicitStatus],
) -> @list.List[ImplicitStatus] {
  // CList.skipn_at_best
  impls.drop(p.npars())
}

///|
/// [declare_manual_implicits local ref ?enriching l]: manual declaration of
/// which arguments are expected implicit. If [enriching] is not set, we
/// decide if it should enrich by automatically inferred implicits depending
/// on the current state. Unsets implicits if [l] is empty.
pub fn declare_manual_implicits(
  local_ : Bool,
  ref_ : @kernel.GlobRef,
  l : ManualImplicits,
  enriching? : Bool,
) -> Unit raise {
  let flags = imp_implicit_args.val
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (t, _) = @kernel.type_of_global_in_context(env, ref_)
  let enriching = match enriching {
    Some(b) => b
    None => flags.auto
  }
  let autoimpls = imp_compute_auto_implicits(env, sigma, flags, enriching, t)
  let l = @list.List::singleton(
    (
      DefaultImpArgs,
      imp_set_manual_implicits(false, flags, enriching, autoimpls, l),
    ),
  )
  let req = if imp_is_local(local_, ref_) {
    ImplLocal
  } else {
    ImplInteractive(flags, ImplManual(autoimpls.length()))
  }
  @library.Lib::add_leaf(
    imp_in_implicits((req, @list.List::singleton((ref_, l)))),
  )
}

///|
/// [maybe_declare_manual_implicits local ref ?enriching l]: if the list is
/// empty, do nothing, otherwise declare the implicits.
pub fn maybe_declare_manual_implicits(
  local_ : Bool,
  ref_ : @kernel.GlobRef,
  l : ManualImplicits,
  enriching? : Bool,
) -> Unit raise {
  if l.any(x => x.v is Some(_)) {
    declare_manual_implicits(local_, ref_, l, enriching?)
  }
}

///|
fn imp_set_name(pos : ImplicitPosition, na : @kernel.Name) -> ImplicitPosition {
  let (_, x, y) = pos
  match na {
    Name(_) => (na, x, y)
    Anonymous => pos
  }
}

///|
fn imp_compute_implicit_statuses(
  autoimps : @list.List[ImplicitPosition],
  l : @list.List[(@kernel.Name, @pretyping.BindingKind)],
) -> @list.List[ImplicitStatus] raise @lib.UserError {
  fn aux(
    i : Int32,
    autoimps : @list.List[ImplicitPosition],
    l : @list.List[(@kernel.Name, @pretyping.BindingKind)],
  ) -> @list.List[ImplicitStatus] raise @lib.UserError {
    match (autoimps, l) {
      (More(_, tail=autoimps), More((_, Explicit), tail=manualimps)) =>
        aux(i + 1, autoimps, manualimps).prepend(None)
      (More(pos, tail=autoimps), More((na, MaxImplicit), tail=manualimps)) => {
        let imp = {
          impl_pos: imp_set_name(pos, na),
          impl_expl: Manual,
          impl_max: true,
          impl_force: true,
        }
        aux(i + 1, autoimps, manualimps).prepend(Some(imp))
      }
      (More(pos, tail=autoimps), More((na, NonMaxImplicit), tail=manualimps)) => {
        let imps2 = aux(i + 1, autoimps, manualimps)
        let max = imp_set_maximality(ImpError, na, i, imps2, false)
        let imp = {
          impl_pos: imp_set_name(pos, na),
          impl_expl: Manual,
          impl_max: max,
          impl_force: true,
        }
        imps2.prepend(Some(imp))
      }
      (autoimps, Empty) => autoimps.map(_ => None)
      (Empty, More(_, tail=_)) =>
        abort("Assert_failure: Impargs.compute_implicit_statuses")
    }
  }

  aux(1, autoimps, l)
}

///|
/// [set_implicits local ref l]: manual declaration of implicit arguments.
/// [l] is a list of possible sequences of implicit statuses.
pub fn set_implicits(
  local_ : Bool,
  ref_ : @kernel.GlobRef,
  l : @list.List[@list.List[(@kernel.Name, @pretyping.BindingKind)]],
) -> Unit raise {
  let flags = imp_implicit_args.val
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (t, _) = @kernel.type_of_global_in_context(env, ref_)
  let autoimpls = compute_implicits_names(env, sigma, t)
  let l2 : @list.List[ImplicitsList] = match l {
    Empty => abort("Assert_failure: Impargs.set_implicits")
    More(l, tail=Empty) =>
      @list.List::singleton(
        (DefaultImpArgs, imp_compute_implicit_statuses(autoimpls, l)),
      )
    _ => {
      imp_check_rigidity(imp_is_rigid(env, sigma, t))
      // Sort by number of implicits, decreasing
      let is_implicit = (p : (@kernel.Name, @pretyping.BindingKind)) => {
        match p.1 {
          Explicit => false
          _ => true
        }
      }
      let arr = l
        .map(imps => (imps, imps.filter(is_implicit).length()))
        .to_array()
      // stable insertion sort (OCaml's List.sort is a stable merge sort)
      for i in 1..<arr.length() {
        let x = arr[i]
        let mut j = i
        while j > 0 && arr[j - 1].1 - x.1 < 0 {
          arr[j] = arr[j - 1]
          j = j - 1
        }
        arr[j] = x
      }
      let l = @list.List(arr)
      imp_check_inclusion(l)
      let nargs = autoimpls.length()
      let res = []
      for p in arr {
        let (imps, n) = p
        res.push(
          (
            LessArgsThan(nargs - n),
            imp_compute_implicit_statuses(autoimpls, imps),
          ),
        )
      }
      @list.List(res)
    }
  }
  let req = if imp_is_local(local_, ref_) {
    ImplLocal
  } else {
    ImplInteractive(flags, ImplManual(autoimpls.length()))
  }
  @library.Lib::add_leaf(
    imp_in_implicits((req, @list.List::singleton((ref_, l2)))),
  )
}

///|
/// [extract_impargs_data impls]
pub fn extract_impargs_data(
  impls : @list.List[ImplicitsList],
) -> @list.List[((Int32, Int32)?, @list.List[ImplicitStatus])] {
  fn aux(
    p : Int32,
    l : @list.List[ImplicitsList],
  ) -> @list.List[((Int32, Int32)?, @list.List[ImplicitStatus])] {
    match l {
      More((DefaultImpArgs, imps), tail=_) =>
        @list.List::singleton((None, imps))
      More((LessArgsThan(n), imps), tail=l) =>
        aux(n + 1, l).prepend((Some((p, n)), imps))
      Empty => @list.List([])
    }
  }

  aux(0, impls)
}

///|
pub fn make_implicits_list(
  l : @list.List[ImplicitStatus],
) -> @list.List[ImplicitsList] {
  @list.List::singleton((DefaultImpArgs, l))
}

///|
pub fn drop_first_implicits(p : Int32, l : ImplicitsList) -> ImplicitsList {
  if p == 0 {
    l
  } else {
    match l {
      (_, Empty) => l
      (DefaultImpArgs, More(_, tail=impls)) =>
        drop_first_implicits(p - 1, (DefaultImpArgs, impls))
      (LessArgsThan(n), More(imp, tail=impls)) => {
        let n = if is_status_implicit(imp) { n } else { n - 1 }
        drop_first_implicits(p - 1, (LessArgsThan(n), impls))
      }
    }
  }
}

///|
fn imp_chop_and_adjust(
  n : Int32,
  l1 : @list.List[ImplicitStatus],
  l2 : @list.List[ImplicitStatus],
) -> (@list.List[ImplicitStatus], @list.List[ImplicitStatus]) {
  if n == 0 {
    (l1.rev(), l2)
  } else {
    match l2 {
      Empty => imp_chop_and_adjust(n - 1, l1.prepend(None), @list.List([]))
      More(a, tail=l2) => imp_chop_and_adjust(n - 1, l1.prepend(a), l2)
    }
  }
}

///|
pub fn select_impargs_size(
  n : Int32,
  l : @list.List[ImplicitsList],
) -> @list.List[ImplicitStatus] {
  match l {
    Empty => @list.List([]) // Tolerance for (DefaultImpArgs,[])
    More((_, impls), tail=Empty) | More((DefaultImpArgs, impls), tail=_) =>
      impls
    More((LessArgsThan(p), impls), tail=l) =>
      if n <= p {
        impls
      } else {
        select_impargs_size(n, l)
      }
  }
}

///|
pub fn select_stronger_impargs(
  l : @list.List[ImplicitsList],
) -> @list.List[ImplicitStatus] {
  match l {
    Empty => @list.List([]) // Tolerance for (DefaultImpArgs,[])
    More((_, impls), tail=_) => impls
  }
}

///|
/// [select_impargs_size_for_proj ~nexpectedparams ~ngivenparams ~nextraargs
/// impls]: [Ok] is OCaml's [Inl], [Err] (with a thunk for the lazy list)
/// is [Inr].
pub fn select_impargs_size_for_proj(
  nexpectedparams~ : Int32,
  ngivenparams~ : Int32,
  nextraargs~ : Int32,
  impls : @list.List[ImplicitsList],
) -> Result[
  (@list.List[ImplicitStatus], @list.List[ImplicitStatus]),
  () -> @list.List[Int32],
] {
  let split_implicit_params = (imps : @list.List[ImplicitStatus]) => {
    if imps.is_empty() {
      (nexpectedparams, @list.List([]), @list.List([]))
    } else {
      let (imps1, imps2) = imp_chop_and_adjust(
        nexpectedparams,
        @list.List([]),
        imps,
      )
      let imps2 = match imps2 {
        More(_, tail=imps2) => imps2
        _ => @list.List([])
      }
      let nimps1 = nexpectedparams - imps1.filter(is_status_implicit).length()
      // Force the main argument to be explicit
      (nimps1, imps1.concat(@list.List::singleton(None)), imps2)
    }
  }
  let nallgivenargs = ngivenparams + nextraargs + 1
  let little_enough_all_implicit = (il : ImplicitsList) => {
    match il {
      (DefaultImpArgs, impls) => Some(split_implicit_params(impls))
      (LessArgsThan(r), impls) if nallgivenargs <= r =>
        Some(split_implicit_params(impls))
      _ => None
    }
  }
  // Compute the implicit signatures with little enough implicit to match
  // the number of arguments
  let impls = impls.filter_map(little_enough_all_implicit)
  // Compute those which matches the number of parameters given
  let impls2 = impls.filter(p => p.0 == ngivenparams)
  match impls2 {
    More((_, imps1, imps2), tail=_) => Ok((imps1, imps2))
    Empty =>
      if ngivenparams == nexpectedparams {
        Ok((@list.List([]), @list.List([])))
      } else {
        Err(fn() {
          // List.sort_uniq Int.compare (List.rev_map pi1 impls)
          let arr = impls.map(p => p.0).to_array()
          arr.sort()
          let res : Array[Int32] = []
          for x in arr {
            if res.is_empty() || res[res.length() - 1] != x {
              res.push(x)
            }
          }
          @list.List(res)
        })
      }
  }
}

///|
/// [impargs_for_proj ~nexpectedparams ~nextraargs imps]
pub fn impargs_for_proj(
  nexpectedparams~ : Int32,
  nextraargs~ : Int32,
  imps : @list.List[ImplicitStatus],
) -> (@list.List[ImplicitStatus], @list.List[ImplicitStatus]) {
  // List.chop with [Failure _ -> imps, []]
  let (imps1, imps2) = if nexpectedparams < 0 || imps.length() < nexpectedparams {
    (imps, @list.List([]))
  } else {
    (imps.take(nexpectedparams), imps.drop(nexpectedparams))
  }
  let imps2 = match imps2 {
    More(_, tail=imps2) => imps2
    _ => @list.List([])
  }
  // List.firstn with [Failure _ -> []]
  let imps2 = if nextraargs < 0 || imps2.length() < nextraargs {
    @list.List([])
  } else {
    imps2.take(nextraargs)
  }
  (imps1.concat(@list.List::singleton(None)), imps2)
}
