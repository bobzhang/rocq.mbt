// Port of pretyping/heads.ml: characterization of the head of a term.
//
// We only compute an approximation to ensure the computation is not
// arbitrary long (e.g. the head constant of [h] defined to be
// [g (fun x -> phi(x))] where [g] is [fun f => g O] does not launch the
// evaluation of [phi(0)] and the head of [h] is declared unknown).
//
// Deviations:
// * [compute_head_var] returns [None] for OCaml's [Not_found] (unbound
//   variable); an unbound variable in [kind_of_head] raises
//   [@library.NotFound] (uncaught in OCaml).
// * A missing constant (an anomaly in OCaml) is an [abort] raised by the
//   kernel lookup.
// * [assert false] / [assert (not b)] are [abort]s; [List.nth] failing
//   ([Failure]) is handled with an explicit length test.

///|
/// [rigid_head_kind]
#derive(Eq, Debug)
pub(all) enum RigidHeadKind {
  // a Const without body. Module substitution may instantiate it with
  // something else.
  RigidParameter(@kernel.Constant)
  // a Var without body, inductive, product, sort, projection
  RigidOther
}

///|
/// [head_approximation]
#derive(Eq, Debug)
pub(all) enum HeadApproximation {
  RigidHead(RigidHeadKind)
  ConstructorHead
  // [true] if a surrounding case
  FlexibleHead(Int, Int, Int, Bool)
  NotImmediatelyComputableHead
}

///|
fn compute_head_const(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cst : @kernel.Constant,
) -> HeadApproximation raise {
  match env.constant_opt_value_in(cst, @kernel.empty_instance) {
    None => RigidHead(RigidParameter(cst))
    Some(c) => kind_of_head(env, sigma, c)
  }
}

///|
fn compute_head_var(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> HeadApproximation? raise {
  match env.lookup_named(id) {
    None => None
    Some(NLocalDef(_, _, c, _)) => Some(kind_of_head(env, sigma, c))
    Some(NLocalAssum(_)) => Some(RigidHead(RigidOther))
  }
}

///|
fn[A] list_nth_opt(l : @list.List[A], n : Int) -> A? {
  if n < 0 {
    None
  } else {
    l.nth(n)
  }
}

///|
fn kind_of_head_aux(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  k : Int,
  l : @list.List[@kernel.Constr],
  t : @kernel.Constr,
  b : Bool,
) -> HeadApproximation raise {
  let aux = (k, l, t, b) => kind_of_head_aux(env, sigma, k, l, t, b)
  let on_subterm = (k, l, b, h) => kind_of_head_on_subterm(
    env, sigma, k, l, b, h,
  )
  match
    @engine.kind(
      sigma,
      clos_whd_flags(@kernel.red_betaiotazeta, env, sigma, t),
    ) {
    Rel(n) if n > k => NotImmediatelyComputableHead
    Rel(n) => FlexibleHead(k, k + 1 - n, l.length(), b)
    Var(id) =>
      match compute_head_var(env, sigma, id) {
        Some(h) => on_subterm(k, l, b, h)
        None =>
          // a goal variable
          match env.lookup_named(id) {
            Some(NLocalDef(_, _, c, _)) => aux(k, l, c, b)
            Some(NLocalAssum(_)) => NotImmediatelyComputableHead
            None => raise @library.NotFound
          }
      }
    Const(cst, _) => on_subterm(k, l, b, compute_head_const(env, sigma, cst))
    Construct(_) | CoFix(_) =>
      if b {
        NotImmediatelyComputableHead
      } else {
        ConstructorHead
      }
    Sort(_) | Ind(_) | Prod(_) => RigidHead(RigidOther)
    Cast(c, _, _) => aux(k, l, c, b)
    Lambda(_, _, c) =>
      match l {
        Empty => {
          if b {
            abort("Assert_failure: Heads.kind_of_head")
          }
          aux(k + 1, @list.List([]), c, b)
        }
        More(h, tail=l) => aux(k, l, @kernel.subst1(h, c), b)
      }
    LetIn(_) => abort("Assert_failure: Heads.kind_of_head")
    Meta(_) | Evar(_) => NotImmediatelyComputableHead
    App(c, al) => aux(k, @list.List(al).concat(l), c, b)
    Proj(_) => RigidHead(RigidOther)
    Case(_, _, _, _, _, c, _) => aux(k, @list.List([]), c, true)
    Int(_) | Float(_) | String(_) | Array(_) => ConstructorHead
    Fix(f) => {
      let n = f.recindxs[f.index]
      match list_nth_opt(l, n) {
        Some(a) => aux(k, @list.List([]), a, true)
        None => FlexibleHead(k + n + 1, k + n + 1, 0, true)
      }
    }
  }
}

///|
fn kind_of_head_on_subterm(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  k : Int,
  l : @list.List[@kernel.Constr],
  with_case : Bool,
  h : HeadApproximation,
) -> HeadApproximation raise {
  match h {
    FlexibleHead(n, i, q, with_subcase) => {
      let m = l.length()
      let (k2, rest, a) = if n > m {
        // eta-expansion
        let a = if i <= m {
          // we pick the head in the existing arguments
          @kernel.lift(n - m, l.nth(i - 1).unwrap())
        } else {
          // we pick the head in the added arguments
          @engine.mk_rel(n - i + 1)
        }
        (k + n - m, @list.List([]), a)
      } else {
        // enough arguments to [cst]
        (k, l.drop(n), l.nth(i - 1).unwrap())
      }
      let l2 = @list.List(Array::make(q, @engine.mk_meta(0))).concat(rest)
      kind_of_head_aux(env, sigma, k2, l2, a, with_subcase || with_case)
    }
    ConstructorHead if with_case => NotImmediatelyComputableHead
    x => x
  }
}

///|
/// [kind_of_head env sigma t]
pub fn kind_of_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> HeadApproximation raise {
  kind_of_head_aux(env, sigma, 0, @list.List([]), t, false)
}

///|
/// [is_rigid env sigma t]
pub fn is_rigid(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  match kind_of_head(env, sigma, t) {
    RigidHead(_) | ConstructorHead => true
    _ => false
  }
}
