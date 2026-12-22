// Port of pretyping/constr_matching.ml: pattern-matching on terms.
//
// Given a term with second-order variables in it, represented by Meta's,
// and possibly applied using [SOAPP] to terms, this module performs
// second-order, binding-preserving matching, in the case where the pattern
// is a pattern in the sense of Dale Miller.
//
// ALGORITHM: given a pattern, we decompose it, flattening Cast's and
// apply's, recursing on all operators, and pushing the name of the binder
// each time we descend a binder. When we reach a first-order variable, we
// ask that the corresponding term's free-rels all be higher than the depth
// of the current stack. When we reach a second-order application, we ask
// that the intersection of the free-rels of the term and the current stack
// be contained in the arguments of the application, and in that case, we
// construct a LAMBDA with the names on the stack.
//
// Deviations:
// * [binding_bound_vars] is [@sorted_set.SortedSet[String]],
//   [bound_ident_map] is [@sorted_map.SortedMap[String, String]]
//   ([BindingBoundVars] / [BoundIdentMap]); [metavariable] is [Int].
// * [matches], [matches_head], [is_matching] and [is_matching_head] raise
//   [PatternMatchingFailure] when the term does not match, and propagate
//   the other errors of the matching (the user errors about ill-formed
//   second-order patterns, "Non linear second-order pattern", "Only bound
//   indices allowed ...", the [meta-collision] / [variable-collision]
//   warnings turned into errors, the [Failure] / [Invalid_argument] of
//   [List.chop] / [List.nth] / [List.fold_left2] / [Array.fold_left3]) as
//   OCaml does.
// * [match_subterm] returns a lazy [@clib.IStream], whose thunks cannot
//   raise: an error other than [PatternMatchingFailure] raised while
//   computing an element of the stream (same errors as above, or an
//   unexpected error of [Retyping.expand_projection]) is an [abort].
// * [context] is [MatchingContext] (a memoised lazy term), to avoid the
//   generic name [Context].
// * [subterm_cache] ([SubtermCache]) is the array itself (OCaml's [ref] is
//   never reassigned). [hash_top] uses the structural hashes of kernel names
//   ([KerName::hash], [Inductive::hash], [Projection::hash]) and [String]'s
//   hash for identifiers; any hash is correct since cache hits are checked
//   with physical equality.
// * [Environ.QConstant/QInd/QConstruct/QProjection.equal] are structural
//   equalities (kernel names have no canonical part).
// * [assert false] is an [abort]; so are the [List.chop] / [Array.map2] of
//   the [mk_ctx] functions of [sub_match], which rebuild lists of the
//   lengths they split (provably safe).

///|
/// [binding_bound_vars]
pub type BindingBoundVars = @sorted_set.SortedSet[String]

///|
/// [bound_ident_map]: the result of matching binding identifiers of the
/// pattern with the binding identifiers of the term matched.
pub type BoundIdentMap = @sorted_map.SortedMap[String, String]

///|
/// [PatternMatchingFailure]: raised when pattern matching fails.
pub(all) suberror PatternMatchingFailure

///|
/// [special_meta]: the default name of the meta holding the surrounding
/// context in subterm matching.
pub let special_meta : Int32 = -1

///|
let warn_meta_collision : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="meta-collision",
  category=@lib.CoreCategories::ltac(),
  name => {
    @lib.strbrk("Collision between bound variable ") +
    @lib.str(name) +
    @lib.strbrk(" and a metavariable of same name.")
  },
)

///|
/// The substitution being built: [((names, seen), terms)].
priv struct CmSubst {
  names : @sorted_map.SortedMap[String, String]
  seen : @sorted_set.SortedSet[String]
  terms : @sorted_map.SortedMap[String, (@list.List[String], @kernel.Constr)]
}

///|
/// An element of the binder stack: [(na1, id2, t)] where [id2] is an
/// [Id.t binder_annot].
priv struct CmBinder {
  na : @kernel.Name
  id : String
  rel : @kernel.Relevance
  ty : @kernel.Constr
}

///|
fn cm_constrain(
  sigma : @engine.EvarMap,
  n : String,
  idsm : (@list.List[String], @kernel.Constr),
  subst : CmSubst,
) -> CmSubst raise {
  let (ids, m) = idsm
  match subst.terms.get(n) {
    Some((ids2, m2)) =>
      if ids == ids2 && @engine.eq_constr_e(sigma, m, m2) {
        subst
      } else {
        raise PatternMatchingFailure
      }
    None => {
      if subst.names.contains(n) {
        warn_meta_collision.warn(n)
      }
      { ..subst, terms: subst.terms.insert(n, (ids, m)), }
    }
  }
}

///|
fn cm_add_binders(
  na1 : @kernel.Name,
  na2 : @kernel.BinderAnnot,
  binding_vars : BindingBoundVars,
  subst : CmSubst,
) -> CmSubst raise @lib.WarnError {
  match (na1, na2.name) {
    (Name(id1), Name(id2)) if binding_vars.contains(id1) =>
      if subst.names.contains(id1) {
        warn_variable_collision(id1)
        subst
      } else {
        let id2 = @engine.next_ident_away(id2, subst.seen)
        let names = subst.names.insert(id1, id2)
        let seen = subst.seen.insert(id2)
        if subst.terms.contains(id1) {
          warn_meta_collision.warn(id1)
        }
        { names, seen, terms: subst.terms, }
      }
    _ => subst
  }
}

///|
/// [is_nondep t clear]
fn cm_is_nondep(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  clear : @list.List[Bool],
) -> Bool {
  match clear {
    Empty => true
    _ => {
      let rels = @engine.free_rels(sigma, t)
      let mut i = 1
      for b in clear {
        if !(b || !rels.contains(i)) {
          return false
        }
        i += 1
      }
      true
    }
  }
}

///|
fn cm_build_lambda(
  sigma : @engine.EvarMap,
  vars : @list.List[Int32],
  ctx : Array[CmBinder],
  m : @kernel.Constr,
) -> @kernel.Constr raise {
  match vars {
    Empty =>
      if @engine.Vars::closed0(sigma, m) {
        m
      } else {
        raise PatternMatchingFailure
      }
    More(n, tail=vars) => {
      // change [ x1 ... xn y z1 ... zm |- t ] into
      // [ x1 ... xn z1 ... zm |- lam y. t ]
      if n - 1 < 0 || n - 1 > ctx.length() {
        raise Failure("List.chop")
      }
      let pre = ctx[0:n - 1].to_owned()
      let suf0 = ctx[n - 1:].to_owned()
      if suf0.is_empty() {
        abort("Constr_matching.build_lambda: assert false")
      }
      let y = suf0[0]
      let na : @kernel.BinderAnnot = { name: Name(y.id), relevance: y.rel, }
      let t = y.ty
      let suf = suf0[1:].to_owned()
      // Check that the abstraction is legal by generating a transitive
      // closure of its dependencies.
      // Produce a list of booleans: true iff we keep the hypothesis
      let mut clear : @list.List[Bool] = @list.List([false])
      for j = pre.length() - 1; j >= 0; j = j - 1 {
        clear = clear.prepend(cm_is_nondep(sigma, pre[j].ty, clear))
      }
      // List.drop_last
      let clear_arr = clear.to_array()
      ignore(clear_arr.pop())
      let clear = @list.List(clear_arr)
      // If the conclusion depends on a variable we cleared, failure
      if !cm_is_nondep(sigma, m, clear) {
        raise PatternMatchingFailure
      }
      // Create the abstracted term
      let mut keep = 0
      let shift : Array[Int32?] = []
      for b in clear_arr {
        if b {
          keep = keep + 1
          shift.push(Some(keep))
        } else {
          shift.push(None)
        }
      }
      // [x1 ... xn y z1 ... zm] -> [x1 ... xn f(z1) ... f(zm) y]
      let subst : Array[@kernel.Constr] = []
      for s in shift {
        subst.push(
          match s {
            None => @engine.mk_prop // dummy term
            Some(i) => @engine.mk_rel(i + 1)
          },
        )
      }
      subst.push(@engine.mk_rel(1))
      for i in 0..<suf.length() {
        subst.push(@engine.mk_rel(i + keep + 2))
      }
      let pre2 : Array[CmBinder] = []
      for i0, b in pre {
        let i = i0 + 1
        let sub = subst[i:].to_owned().map(c => @engine.Vars::lift(-i, c))
        if clear_arr[i0] {
          pre2.push({ ..b, ty: @engine.Vars::substl(sub, b.ty), })
        }
      }
      let m = @engine.Vars::substl(subst, m)
      let vars2 : Array[Int32] = []
      for i in vars {
        if i > n {
          vars2.push(i - n + keep)
        } else {
          if i - 1 < 0 || i - 1 >= shift.length() {
            raise Failure("nth")
          }
          match shift[i - 1] {
            // We cleared a variable that we wanted to abstract!
            None => raise PatternMatchingFailure
            Some(k) => vars2.push(k)
          }
        }
      }
      // Create the abstraction
      let m = @engine.mk_lambda(na, @engine.Vars::lift(keep, t), m)
      cm_build_lambda(sigma, @list.List(vars2), pre2 + suf, m)
    }
  }
}

///|
fn cm_extract_bound_vars(
  frels : @sorted_set.SortedSet[Int32],
  ctx : @list.List[CmBinder],
) -> @sorted_set.SortedSet[String] raise PatternMatchingFailure {
  let mut accu : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  let mut k = 1
  for b in ctx {
    if frels.contains(k) {
      match b.na {
        Name(id) => {
          if accu.contains(id) {
            raise PatternMatchingFailure
          }
          accu = accu.insert(id)
        }
        Anonymous => raise PatternMatchingFailure
      }
    }
    k += 1
  }
  accu
}

///|
fn cm_make_renaming(ids : Array[String], b : CmBinder) -> @kernel.Constr {
  match b.na {
    Name(id) =>
      match ids.search(id) {
        Some(i) => @engine.mk_rel(i + 1)
        None => @engine.mk_prop
      }
    _ => @engine.mk_prop
  }
}

///|
fn cm_push_binder(
  na1 : @kernel.Name,
  na2 : @kernel.BinderAnnot,
  t : @kernel.Constr,
  ctx : @list.List[CmBinder],
) -> @list.List[CmBinder] {
  let id2 = match na2.name {
    Name(id2) => id2
    Anonymous => {
      let avoid = @sorted_set.SortedSet::from_iter(ctx.iter().map(b => b.id))
      @engine.next_ident_away(@engine.default_non_dependent_ident, avoid)
    }
  }
  ctx.prepend({ na: na1, id: id2, rel: na2.relevance, ty: t, })
}

///|
fn cm_merge_binding(
  sigma : @engine.EvarMap,
  allow_bound_rels : Bool,
  ctx : @list.List[CmBinder],
  n : String,
  cT : @kernel.Constr,
  subst : CmSubst,
) -> CmSubst raise {
  let c = match ctx {
    Empty => (@list.List([]), cT) // Optimization
    _ => {
      let frels = @engine.free_rels(sigma, cT)
      if allow_bound_rels {
        let vars = cm_extract_bound_vars(frels, ctx)
        // [Id.Set.elements] (pretyping/constr_matching.ml:227)
        let ordered_vars = @kernel.id_set_elements(vars)
        let renaming = ctx
          .map(b => cm_make_renaming(ordered_vars, b))
          .to_array()
        (@list.List(ordered_vars), @engine.Vars::substl(renaming, cT))
      } else {
        let depth = ctx.length()
        let min_elt = match frels.min_option() {
          Some(m) => m
          None => depth + 1
        }
        if depth < min_elt {
          (@list.List([]), @engine.Vars::lift(-depth, cT))
        } else {
          raise PatternMatchingFailure
        }
      }
    }
  }
  cm_constrain(sigma, n, c, subst)
}

///|
/// The fixed parameters of [matches_core]'s [sorec].
priv struct CmState {
  sigma : @engine.EvarMap
  allow_bound_rels : Bool
  binding_vars : BindingBoundVars
}

///|
/// [match_under_common_fix_binders]: an optimization of the main
/// pattern-matching which shares the longest common prefix of the body and
/// type of a fixpoint.
fn cm_match_under_common_fix_binders(
  st : CmState,
  ctx : @list.List[CmBinder],
  ctx2 : @list.List[CmBinder],
  env : @kernel.Env,
  env2 : @kernel.Env,
  subst : CmSubst,
  t1 : ConstrPattern,
  t2 : @kernel.Constr,
  b1 : ConstrPattern,
  b2 : @kernel.Constr,
) -> CmSubst raise {
  let sigma = st.sigma
  match (t1, @engine.kind(sigma, t2), b1, @engine.kind(sigma, b2)) {
    (
      PProd(na1, c1, t1_),
      Prod(na2, c2, t2_),
      PLambda(_, c1_, b1_),
      Lambda(na2_, c2_, b2_),
    ) => {
      let ctx = cm_push_binder(na1, na2, c2, ctx)
      let ctx2 = cm_push_binder(na1, na2_, c2_, ctx2)
      let env = @engine.push_rel(LocalAssum(na2, c2), env)
      let subst = cm_sorec(st, ctx, env, subst, c1, c2)
      let subst = cm_sorec(st, ctx, env, subst, c1_, c2_)
      let subst = cm_add_binders(na1, na2, st.binding_vars, subst)
      cm_match_under_common_fix_binders(
        st, ctx, ctx2, env, env2, subst, t1_, t2_, b1_, b2_,
      )
    }
    (
      PLetIn(na1, c1, u1, t1_),
      LetIn(na2, c2, u2, t2_),
      PLetIn(_, c1_, u1_, b1_),
      LetIn(na2_, c2_, u2_, b2_),
    ) => {
      let ctx = cm_push_binder(na1, na2, u2, ctx)
      let ctx2 = cm_push_binder(na1, na2_, u2_, ctx2)
      let env = @engine.push_rel(LocalDef(na2, c2, t2_), env)
      let subst = cm_sorec(st, ctx, env, subst, c1, c2)
      let subst = cm_sorec(st, ctx, env, subst, c1_, c2_)
      let subst = match u1 {
        None => subst
        Some(u1) => cm_sorec(st, ctx, env, subst, u1, u2)
      }
      let subst = match u1_ {
        None => subst
        Some(u1_) => cm_sorec(st, ctx, env, subst, u1_, u2_)
      }
      let subst = cm_add_binders(na1, na2, st.binding_vars, subst)
      cm_match_under_common_fix_binders(
        st, ctx, ctx2, env, env2, subst, t1_, t2_, b1_, b2_,
      )
    }
    _ => cm_sorec(st, ctx2, env2, cm_sorec(st, ctx, env, subst, t1, t2), b1, b2)
  }
}

///|
fn cm_fold_left2(
  st : CmState,
  ctx : @list.List[CmBinder],
  env : @kernel.Env,
  subst : CmSubst,
  ps : ArrayView[ConstrPattern],
  ts : ArrayView[@kernel.Constr],
) -> CmSubst raise {
  if ps.length() != ts.length() {
    raise @clib.InvalidArgument("List.fold_left2")
  }
  let mut subst = subst
  for i in 0..<ps.length() {
    subst = cm_sorec(st, ctx, env, subst, ps[i], ts[i])
  }
  subst
}

///|
fn cm_expand_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pr : @kernel.Projection,
  c : @kernel.Constr,
  args : @list.List[@kernel.Constr],
) -> @kernel.Constr raise {
  expand_projection(env, sigma, pr, c, args) catch {
    RetypeError(_) => raise PatternMatchingFailure
    e => raise e
  }
}

///|
fn cm_sorec(
  st : CmState,
  ctx : @list.List[CmBinder],
  env : @kernel.Env,
  subst : CmSubst,
  p : ConstrPattern,
  t : @kernel.Constr,
) -> CmSubst raise {
  // Not as upstream, which recurses into every argument: in the generic
  // case of an application pattern against an application (that of
  // [cm_sorec_node], the cases before it excluded: a pattern with
  // arguments whose head is neither an application nor a metavariable, a
  // term whose head is not a projection), the last arguments are matched
  // by a loop, so that deep terms do not exhaust a small stack (a
  // browser's); the steps are the same, in the same order.
  let sigma = st.sigma
  for subst = subst, p = p, t = t {
    match (p, @engine.kind(sigma, t)) {
      (PApp(c1, arg1), App(c2, arg2)) if arg1.length() > 0 &&
        !(c1 is PApp(_) || c1 is PMeta(_)) &&
        !(@engine.kind(sigma, c2) is Proj(_)) => {
        let n = arg1.length()
        if n != arg2.length() {
          raise PatternMatchingFailure
        }
        let mut subst = cm_sorec(st, ctx, env, subst, c1, c2)
        for i in 0..<(n - 1) {
          subst = cm_sorec(st, ctx, env, subst, arg1[i], arg2[i])
        }
        continue subst, arg1[n - 1], arg2[n - 1]
      }
      _ => break cm_sorec_node(st, ctx, env, subst, p, t)
    }
  }
}

///|
/// The cases of [cm_sorec] (see there).
fn cm_sorec_node(
  st : CmState,
  ctx : @list.List[CmBinder],
  env : @kernel.Env,
  subst : CmSubst,
  p : ConstrPattern,
  t : @kernel.Constr,
) -> CmSubst raise {
  let sigma = st.sigma
  let binding_vars = st.binding_vars
  match (p, @engine.kind(sigma, t)) {
    (_, Cast(t, _, _)) => cm_sorec(st, ctx, env, subst, p, t)
    (PSoApp(n, args), _) => {
      let mut relargs : @list.List[Int32] = @list.List([])
      let mut relset : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
      for a in args {
        match a {
          PRel(n) => {
            if relset.contains(n) {
              @lib.user_err(@lib.str("Non linear second-order pattern"))
            }
            relargs = relargs.prepend(n)
            relset = relset.insert(n)
          }
          _ =>
            @lib.user_err(
              @lib.str(
                "Only bound indices allowed in second order pattern matching.",
              ),
            )
        }
      }
      let frels = @engine.free_rels(sigma, t)
      if frels.is_subset(relset) {
        cm_constrain(
          sigma,
          n,
          (@list.List([]), cm_build_lambda(sigma, relargs, ctx.to_array(), t)),
          subst,
        )
      } else {
        raise PatternMatchingFailure
      }
    }
    (PMeta(Some(n)), _) =>
      cm_merge_binding(sigma, st.allow_bound_rels, ctx, n, t, subst)
    (PMeta(None), _) => subst
    (PRef(VarRef(v1)), Var(v2)) =>
      if v1 == v2 {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PVar(v1), Var(v2)) =>
      if v1 == v2 {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PRef(ConstRef(cst1)), Const(cst2, _)) =>
      if cst1 == cst2 {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PRef(IndRef(ind1)), Ind(ind2, _)) =>
      if ind1 == ind2 {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PRef(ConstructRef(cst1)), Construct(cst2, _)) =>
      if cst1 == cst2 {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PRel(n1), Rel(n2)) =>
      if n1 == n2 {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PSort(ps), Sort(s)) =>
      if ps == @engine.ESorts::quality_or_set(sigma, s) {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PApp(p, []), _) => cm_sorec(st, ctx, env, subst, p, t)
    (PApp(PApp(h, a1), a2), _) =>
      cm_sorec(st, ctx, env, subst, PApp(h, a1 + a2), t)
    (PApp(PMeta(meta), args1), App(c2, args2)) => {
      let diff = args2.length() - args1.length()
      if diff >= 0 {
        let args21 = args2[0:diff].to_owned()
        let args22 = args2[diff:]
        let c = @engine.mk_app_e(c2, args21)
        let subst = match meta {
          None => subst
          Some(n) =>
            cm_merge_binding(sigma, st.allow_bound_rels, ctx, n, c, subst)
        }
        cm_fold_left2(st, ctx, env, subst, args1[:], args22)
      } else {
        match @engine.kind(sigma, c2) {
          // Might be a projection on the right
          Proj(pr, _, c) => {
            let term = cm_expand_projection(
              env,
              sigma,
              pr,
              c,
              @list.List(args2),
            )
            cm_sorec(st, ctx, env, subst, p, term)
          }
          _ => raise PatternMatchingFailure
        }
      }
    }
    (PApp(c1, arg1), App(c2, arg2)) =>
      match (c1, @engine.kind(sigma, c2)) {
        (PRef(ConstRef(r)), Proj(pr, _, _)) if r !=
          env.projection_repr_constant(pr.repr) => raise PatternMatchingFailure
        (PProj(pr1, c1), Proj(pr, _, c)) => {
          if !(arg1.length() == arg2.length() && pr1 == pr) {
            raise PatternMatchingFailure
          }
          cm_fold_left2(
            st,
            ctx,
            env,
            cm_sorec(st, ctx, env, subst, c1, c),
            arg1[:],
            arg2[:],
          )
        }
        (_, Proj(pr, _, c)) => {
          let term = cm_expand_projection(env, sigma, pr, c, @list.List(arg2))
          cm_sorec(st, ctx, env, subst, p, term)
        }
        _ => {
          if arg1.length() != arg2.length() {
            raise PatternMatchingFailure
          }
          cm_fold_left2(
            st,
            ctx,
            env,
            cm_sorec(st, ctx, env, subst, c1, c2),
            arg1[:],
            arg2[:],
          )
        }
      }
    (PApp(c, _), Proj(pr, _, c2)) =>
      match c {
        PRef(ConstRef(c1)) if c1 != env.projection_repr_constant(pr.repr) =>
          raise PatternMatchingFailure
        _ => {
          let term = cm_expand_projection(env, sigma, pr, c2, @list.List([]))
          cm_sorec(st, ctx, env, subst, p, term)
        }
      }
    (PProj(p1, c1), Proj(p2, _, c2)) =>
      if p1 == p2 {
        cm_sorec(st, ctx, env, subst, c1, c2)
      } else {
        raise PatternMatchingFailure
      }
    (PProd(na1, c1, d1), Prod(na2, c2, d2)) =>
      cm_sorec(
        st,
        cm_push_binder(na1, na2, c2, ctx),
        @engine.push_rel(LocalAssum(na2, c2), env),
        cm_add_binders(
          na1,
          na2,
          binding_vars,
          cm_sorec(st, ctx, env, subst, c1, c2),
        ),
        d1,
        d2,
      )
    (PLambda(na1, c1, d1), Lambda(na2, c2, d2)) =>
      cm_sorec(
        st,
        cm_push_binder(na1, na2, c2, ctx),
        @engine.push_rel(LocalAssum(na2, c2), env),
        cm_add_binders(
          na1,
          na2,
          binding_vars,
          cm_sorec(st, ctx, env, subst, c1, c2),
        ),
        d1,
        d2,
      )
    (PLetIn(na1, c1, Some(t1), d1), LetIn(na2, c2, t2, d2)) =>
      cm_sorec(
        st,
        cm_push_binder(na1, na2, t2, ctx),
        @engine.push_rel(LocalDef(na2, c2, t2), env),
        cm_add_binders(
          na1,
          na2,
          binding_vars,
          cm_sorec(st, ctx, env, cm_sorec(st, ctx, env, subst, c1, c2), t1, t2),
        ),
        d1,
        d2,
      )
    (PLetIn(na1, c1, None, d1), LetIn(na2, c2, t2, d2)) =>
      cm_sorec(
        st,
        cm_push_binder(na1, na2, t2, ctx),
        @engine.push_rel(LocalDef(na2, c2, t2), env),
        cm_add_binders(
          na1,
          na2,
          binding_vars,
          cm_sorec(st, ctx, env, subst, c1, c2),
        ),
        d1,
        d2,
      )
    (PIf(a1, b1, b1_), Case(_, _, _, _, _, a2, br2)) if br2.length() == 2 => {
      let (_, _, _, _, _, _, br2) = @engine.annotate_case(
        env,
        sigma,
        @engine.kind(sigma, t),
      )
      let (ctx_b2, b2) = br2[0]
      let (ctx_b2_, b2_) = br2[1]
      let n = ctx_b2.length()
      let n_ = ctx_b2_.length()
      if @engine.Vars::noccur_between(sigma, 1, n, b2) &&
        @engine.Vars::noccur_between(sigma, 1, n_, b2_) {
        let f = (l : @list.List[CmBinder], d : @kernel.RelDecl) => {
          cm_push_binder(Anonymous, d.annot(), d.get_type(), l)
        }
        let ctx_br = ctx_b2.decls.fold(init=ctx, f)
        let ctx_br_ = ctx_b2_.decls.fold(init=ctx, f)
        let b1 = lift_pattern(n, b1)
        let b1_ = lift_pattern(n_, b1_)
        cm_sorec(
          st,
          ctx_br_,
          @engine.push_rel_context(ctx_b2_, env),
          cm_sorec(
            st,
            ctx_br,
            @engine.push_rel_context(ctx_b2, env),
            cm_sorec(st, ctx, env, subst, a1, a2),
            b1,
            b2,
          ),
          b1_,
          b2_,
        )
      } else {
        raise PatternMatchingFailure
      }
    }
    (PCase(ci1, p1, a1, br1), Case(ci2, _, _, _, _, a2, _)) => {
      let (_, _, _, ((p2ctx, p2), _), _, _, br2) = @engine.annotate_case(
        env,
        sigma,
        @engine.kind(sigma, t),
      )
      let n2 = br2.length()
      match ci1.cip_ind {
        None => ()
        Some(ind1) =>
          // ppedrot: Something spooky going here. The comparison used to be
          // the generic one, so I may have broken something.
          if ind1 != ci2.ind {
            raise PatternMatchingFailure
          }
      }
      if !ci1.cip_extensible && br1.length() != n2 {
        raise PatternMatchingFailure
      }
      let sorec_under_ctx = (
        subst : CmSubst,
        n : Array[@kernel.Name],
        c1 : ConstrPattern,
        decls : @kernel.RelContext,
        c2 : @kernel.Constr,
      ) => {
        let env = @engine.push_rel_context(decls, env)
        let decls_arr = decls.decls.to_array().rev()
        if n.length() > decls_arr.length() {
          abort("Constr_matching: assert false")
        }
        // Historical corner case: less bound variables are allowed in
        // destructuring let-bindings. See #13735.
        let mut ctx = ctx
        let mut subst = subst
        for i, na1 in n {
          let d = decls_arr[i]
          let na2 = d.annot()
          let t = d.get_type()
          ctx = cm_push_binder(na1, na2, t, ctx)
          subst = cm_add_binders(na1, na2, binding_vars, subst)
        }
        cm_sorec(st, ctx, env, subst, c1, c2)
      }
      let subst = cm_sorec(st, ctx, env, subst, a1, a2)
      let subst = match p1 {
        None => subst
        Some((nas, p1)) => sorec_under_ctx(subst, nas, p1, p2ctx, p2)
      }
      let mut subst = subst
      for b in br1 {
        let (j, n, c) = b
        // (ind,j+1) is normally known to be a correct constructor and br2 a
        // correct match over the same inductive
        if !(j < n2) {
          abort("Constr_matching: assert (j < n2)")
        }
        let (decls, c2) = br2[j]
        subst = sorec_under_ctx(subst, n, c, decls, c2)
      }
      subst
    }
    (PFix((ln1, i1), (lna1, tl1, bl1)), Fix(fp)) => {
      let ln2 = fp.recindxs
      let i2 = fp.index
      let lna2 = fp.decl.names
      let tl2 = fp.decl.types
      let bl2 = fp.decl.bodies
      if !(ln1 == ln2 && i1 == i2) {
        raise PatternMatchingFailure
      }
      cm_match_rec(st, ctx, env, subst, lna1, tl1, bl1, lna2, tl2, bl2)
    }
    (PCoFix(i1, (lna1, tl1, bl1)), CoFix(fp)) => {
      if i1 != fp.index {
        raise PatternMatchingFailure
      }
      cm_match_rec(
        st,
        ctx,
        env,
        subst,
        lna1,
        tl1,
        bl1,
        fp.decl.names,
        fp.decl.types,
        fp.decl.bodies,
      )
    }
    (PEvar(c1, args1), Evar(c2, args2)) => {
      if c1 != c2 {
        raise PatternMatchingFailure
      }
      let args2 = @engine.expand_existential(sigma, (c2, args2))
      cm_fold_left2(st, ctx, env, subst, args1.to_array()[:], args2[:])
    }
    (PInt(i1), Int(i2)) =>
      if i1 == i2 {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PFloat(f1), Float(f2)) =>
      if @kernel.float64_equal(f1, f2) {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PString(s1), String(s2)) =>
      if s1 == s2 {
        subst
      } else {
        raise PatternMatchingFailure
      }
    (PArray(pt, pdef, pty), Array(_, t, def, ty)) => {
      if pt.length() != t.length() {
        raise PatternMatchingFailure
      }
      cm_sorec(
        st,
        ctx,
        env,
        cm_sorec(
          st,
          ctx,
          env,
          cm_fold_left2(st, ctx, env, subst, pt[:], t[:]),
          pdef,
          def,
        ),
        pty,
        ty,
      )
    }
    (PExtra(e), _) => e.abort()
    (
      PRef(_)
      | PVar(_)
      | PRel(_)
      | PApp(_)
      | PProj(_)
      | PLambda(_)
      | PProd(_)
      | PLetIn(_)
      | PSort(_)
      | PIf(_)
      | PCase(_)
      | PFix(_)
      | PCoFix(_)
      | PEvar(_)
      | PInt(_)
      | PFloat(_)
      | PString(_)
      | PArray(_),
      _,
    ) => raise PatternMatchingFailure
  }
}

///|
/// Shared part of the [PFix] / [PCoFix] cases.
fn cm_match_rec(
  st : CmState,
  ctx : @list.List[CmBinder],
  env : @kernel.Env,
  subst : CmSubst,
  lna1 : Array[@kernel.Name],
  tl1 : Array[ConstrPattern],
  bl1 : Array[ConstrPattern],
  lna2 : Array[@kernel.BinderAnnot],
  tl2 : Array[@kernel.Constr],
  bl2 : Array[@kernel.Constr],
) -> CmSubst raise {
  let n = lna1.length()
  if lna2.length() != n ||
    tl2.length() != n ||
    tl1.length() != n ||
    bl1.length() != n ||
    bl2.length() != n {
    raise @clib.InvalidArgument("Array.fold_left3")
  }
  let mut ctx2 = ctx
  for i in 0..<n {
    ctx2 = cm_push_binder(lna1[i], lna2[i], tl2[i], ctx2)
  }
  let mut env2 = env
  for i in 0..<n {
    env2 = @engine.push_rel(LocalAssum(lna2[i], tl2[i]), env2)
  }
  let mut subst = subst
  for i in 0..<n {
    subst = cm_match_under_common_fix_binders(
      st,
      ctx,
      ctx2,
      env,
      env2,
      subst,
      tl1[i],
      tl2[i],
      bl1[i],
      bl2[i],
    )
  }
  for i in 0..<n {
    subst = cm_add_binders(lna1[i], lna2[i], st.binding_vars, subst)
  }
  subst
}

///|
fn cm_matches_core(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  allow_bound_rels : Bool,
  pat : (BindingBoundVars, ConstrPattern),
  c : @kernel.Constr,
) -> CmSubst raise {
  let (binding_vars, pat) = pat
  let st : CmState = { sigma, allow_bound_rels, binding_vars, }
  cm_sorec(
    st,
    @list.List([]),
    env,
    {
      names: @sorted_map.SortedMap::empty(),
      seen: @sorted_set.SortedSet::empty(),
      terms: @sorted_map.SortedMap::empty(),
    },
    pat,
    c,
  )
}

///|
fn cm_matches_core_closed(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : (BindingBoundVars, ConstrPattern),
  c : @kernel.Constr,
) -> (BoundIdentMap, PatvarMap) raise {
  let subst = cm_matches_core(env, sigma, false, pat, c)
  (subst.names, subst.terms.map((_, v) => v.1))
}

///|
/// [extended_matches pat c] also returns the names of bound variables in
/// [c] that matches the bound variables in [pat]; if several bound
/// variables or metavariables have the same name, the metavariable, or else
/// the rightmost bound variable, takes precedence.
pub fn extended_matches(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : (BindingBoundVars, ConstrPattern),
  c : @kernel.Constr,
) -> (BoundIdentMap, ExtendedPatvarMap) raise {
  let subst = cm_matches_core(env, sigma, true, pat, c)
  (subst.names, subst.terms)
}

///|
/// [matches pat c] matches [c] against [pat] and returns the resulting
/// assignment of metavariables; it raises [PatternMatchingFailure] if not
/// matchable; bindings are given in increasing order based on the numbers
/// given in the pattern.
pub fn matches(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : ConstrPattern,
  c : @kernel.Constr,
) -> PatvarMap raise {
  cm_matches_core_closed(env, sigma, (@sorted_set.SortedSet::empty(), pat), c).1
}

///|
/// [context]: a (lazy) term with a hole denoted by [special_meta].
struct MatchingContext {
  mut value : @kernel.Constr?
  thunk : () -> @kernel.Constr
}

///|
fn cm_context_from_val(c : @kernel.Constr) -> MatchingContext {
  { value: Some(c), thunk: () => c, }
}

///|
fn cm_context_lazy(f : () -> @kernel.Constr) -> MatchingContext {
  { value: None, thunk: f, }
}

///|
/// [empty_context]
pub fn empty_context() -> MatchingContext {
  cm_context_from_val(@engine.mk_meta(special_meta))
}

///|
/// [repr_context]
pub fn repr_context(c : MatchingContext) -> @kernel.Constr {
  match c.value {
    Some(v) => v
    None => {
      let v = (c.thunk)()
      c.value = Some(v)
      v
    }
  }
}

///|
/// [instantiate_context ctxt c]: fills the hole of [ctxt] with [c].
pub fn instantiate_context(
  ctxt : MatchingContext,
  c : @kernel.Constr,
) -> @kernel.Constr {
  @engine.subst_meta([(special_meta, c)], repr_context(ctxt))
}

///|
/// [matching_result]: a substitution + a context (whose hole is denoted
/// with [special_meta]).
pub(all) struct MatchingResult {
  m_sub : (BoundIdentMap, PatvarMap)
  m_ctx : MatchingContext
}

///|
fn cm_is_pmeta(p : ConstrPattern) -> Bool {
  p is PMeta(_)
}

///|
/// [matches_head pat c] does the same as [matches pat c] but accepts [pat]
/// to match an applicative prefix of [c].
pub fn matches_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : ConstrPattern,
  c : @kernel.Constr,
) -> PatvarMap raise {
  let head = match (pat, @engine.kind(sigma, c)) {
    (PApp(c1, arg1), App(c2, arg2)) =>
      if cm_is_pmeta(c1) {
        c
      } else {
        let n1 = arg1.length()
        if n1 < arg2.length() {
          @engine.mk_app_e(c2, arg2[0:n1].to_owned())
        } else {
          c
        }
      }
    (c1, App(c2, _)) if !cm_is_pmeta(c1) => c2
    _ => c
  }
  matches(env, sigma, pat, head)
}

///|
/// [authorized_occ]: the substitution if it is an authorized occurrence and
/// the instance is closed (when [closed]).
fn cm_authorized_occ(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  closed : Bool,
  pat : (BindingBoundVars, ConstrPattern),
  c : @kernel.Constr,
) -> (BoundIdentMap, PatvarMap)? {
  let subst = cm_matches_core_closed(env, sigma, pat, c) catch {
    PatternMatchingFailure => return None
    e =>
      abort(
        "Constr_matching.sub_match: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
  if closed && subst.1.iter().any(kv => !@engine.Vars::closed0(sigma, kv.1)) {
    None
  } else {
    Some(subst)
  }
}

///|
fn cm_subargs(
  env : @kernel.Env,
  v : Array[@kernel.Constr],
) -> @list.List[(@kernel.Env, @kernel.Constr)] {
  @list.List(v.map(c => (env, c)))
}

///|
fn cm_sub_expand_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Projection,
  c : @kernel.Constr,
) -> @kernel.Constr? {
  try expand_projection(env, sigma, p, c, @list.List([])) catch {
    RetypeError(_) => None
    e =>
      abort(
        "Constr_matching.sub_match: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  } noraise {
    t => Some(t)
  }
}

///|
/// The fixed parameters of [sub_match]'s [aux].
priv struct CmSubMatch {
  sigma : @engine.EvarMap
  closed : Bool
  pat : (BindingBoundVars, ConstrPattern)
}

///|
/// The case subterms of [Case]: [(env, c1) :: pms @ (hd :: lc)].
fn cm_case_subterms(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @list.List[(@kernel.Env, @kernel.Constr)] {
  guard c is Case(ci, _, pms, _, _, c1, _) else { abort("cm_case_subterms") }
  let (_, mip) = @kernel.lookup_mind_specif(env, ci.ind)
  let ec = @engine.expand_case_e(env, sigma, c)
  let hd = {
    let (ctx, hd) = @engine.decompose_lambda_decls(sigma, ec.ret)
    (@engine.push_rel_context(ctx, env), hd)
  }
  let lc = ec.branches.mapi((i, br) => {
    let decls = mip.mind_consnrealdecls[i]
    let (ctx, c) = @engine.decompose_lambda_n_decls_e(sigma, decls, br)
    (@engine.push_rel_context(ctx, env), c)
  })
  let sub : Array[(@kernel.Env, @kernel.Constr)] = [(env, c1)]
  for p in pms {
    sub.push((env, p))
  }
  sub.push(hd)
  for x in lc {
    sub.push(x)
  }
  @list.List(sub)
}

///|
/// The rest of a search: the terms still to be tried, innermost first. In
/// upstream it is a continuation ([next]), whose calls are all tail calls.
/// These are not guaranteed to run in constant stack here (one frame or more
/// for each subterm that does not match), hence this explicit form and the
/// loop of [cm_sub_run].
priv struct CmSiblings {
  /// builds the whole term from all the siblings
  mk_ctx : (@list.List[@kernel.Constr]) -> @kernel.Constr
  /// the siblings already tried, in reverse order
  lacc : @list.List[@kernel.Constr]
  lc : @list.List[(@kernel.Env, @kernel.Constr)]
}

///|
/// [try_aux lc mk_ctx next]
fn cm_push_siblings(
  lc : @list.List[(@kernel.Env, @kernel.Constr)],
  mk_ctx : (@list.List[@kernel.Constr]) -> @kernel.Constr,
  next : @list.List[CmSiblings],
) -> @list.List[CmSiblings] {
  next.prepend({ mk_ctx, lacc: @list.List([]), lc, })
}

///|
/// The immediate subterms of [c], to be tried before [next].
fn cm_sub_children(
  sigma : @engine.EvarMap,
  env : @kernel.Env,
  c : @kernel.Constr,
  mk_ctx : (@kernel.Constr) -> @kernel.Constr,
  next : @list.List[CmSiblings],
) -> @list.List[CmSiblings] {
  match @engine.kind(sigma, c) {
    Cast(c1, k, c2) => {
      let next_mk_ctx = (l : @list.List[@kernel.Constr]) => {
        match l {
          More(c1, tail=Empty) => mk_ctx(@engine.mk_cast(c1, k, c2))
          _ => abort("Constr_matching: assert false")
        }
      }
      cm_push_siblings(@list.List([(env, c1)]), next_mk_ctx, next)
    }
    Lambda(x, c1, c2) => {
      let next_mk_ctx = (l : @list.List[@kernel.Constr]) => {
        match l {
          More(c1, tail=More(c2, tail=Empty)) =>
            mk_ctx(@engine.mk_lambda(x, c1, c2))
          _ => abort("Constr_matching: assert false")
        }
      }
      let env_ = @engine.push_rel(LocalAssum(x, c1), env)
      cm_push_siblings(@list.List([(env, c1), (env_, c2)]), next_mk_ctx, next)
    }
    Prod(x, c1, c2) => {
      let next_mk_ctx = (l : @list.List[@kernel.Constr]) => {
        match l {
          More(c1, tail=More(c2, tail=Empty)) =>
            mk_ctx(@engine.mk_prod(x, c1, c2))
          _ => abort("Constr_matching: assert false")
        }
      }
      let env_ = @engine.push_rel(LocalAssum(x, c1), env)
      cm_push_siblings(@list.List([(env, c1), (env_, c2)]), next_mk_ctx, next)
    }
    LetIn(x, c1, t, c2) => {
      let next_mk_ctx = (l : @list.List[@kernel.Constr]) => {
        match l {
          More(c1, tail=More(c2, tail=Empty)) =>
            mk_ctx(@engine.mk_letin(x, c1, t, c2))
          _ => abort("Constr_matching: assert false")
        }
      }
      let env_ = @engine.push_rel(LocalDef(x, c1, t), env)
      cm_push_siblings(@list.List([(env, c1), (env_, c2)]), next_mk_ctx, next)
    }
    App(c1, lc) => {
      let lc1 = lc[0:lc.length() - 1].to_owned()
      let app = @engine.mk_app_e(c1, lc1)
      let mk_ctx = (l : @list.List[@kernel.Constr]) => {
        match l {
          More(app_, tail=More(c, tail=Empty)) =>
            mk_ctx(@engine.mk_app_e(app_, [c]))
          _ => abort("Constr_matching: assert false")
        }
      }
      cm_push_siblings(
        @list.List([(env, app), (env, lc[lc.length() - 1])]),
        mk_ctx,
        next,
      )
    }
    Case(ci, u, pms, hd0, iv, _, lc0) as cc => {
      let ec = @engine.expand_case_e(env, sigma, cc)
      let hdr = ec.ret_relevance
      let next_mk_ctx = (l : @list.List[@kernel.Constr]) => {
        match l {
          More(c1, tail=rem) => {
            let rem = rem.to_array()
            let npms = pms.length()
            if rem.length() < npms + 1 {
              abort("Constr_matching: assert false")
            }
            let pms = rem[0:npms].to_owned()
            let hd = rem[npms]
            let lc = rem[npms + 1:].to_owned()
            let ret : @kernel.CaseReturn = {
              names: hd0.names,
              body: hd,
              relevance: hdr,
            }
            if lc.length() != lc0.length() {
              abort("Constr_matching: Array.map2: Invalid_argument")
            }
            let brs : Array[@kernel.CaseBranch] = lc0.mapi((i, b) => {
              names: b.names,
              body: lc[i],
            })
            mk_ctx(Case(ci, u, pms, ret, iv, c1, brs))
          }
          _ => abort("Constr_matching: assert false")
        }
      }
      cm_push_siblings(cm_case_subterms(env, sigma, cc), next_mk_ctx, next)
    }
    Fix(fp) => {
      let nb_fix = fp.decl.types.length()
      let next_mk_ctx = (le : @list.List[@kernel.Constr]) => {
        let le = le.to_array()
        if le.length() < nb_fix {
          abort("Constr_matching: List.chop")
        }
        mk_ctx(
          @engine.mk_fix({
            ..fp,
            decl: {
              names: fp.decl.names,
              types: le[0:nb_fix].to_owned(),
              bodies: le[nb_fix:].to_owned(),
            },
          }),
        )
      }
      let env_ = env.push_rec_types(fp.decl)
      let sub = cm_subargs(env, fp.decl.types).concat(
        cm_subargs(env_, fp.decl.bodies),
      )
      cm_push_siblings(sub, next_mk_ctx, next)
    }
    CoFix(fp) => {
      let nb_fix = fp.decl.types.length()
      let next_mk_ctx = (le : @list.List[@kernel.Constr]) => {
        let le = le.to_array()
        if le.length() < nb_fix {
          abort("Constr_matching: List.chop")
        }
        mk_ctx(
          @engine.mk_cofix({
            ..fp,
            decl: {
              names: fp.decl.names,
              types: le[0:nb_fix].to_owned(),
              bodies: le[nb_fix:].to_owned(),
            },
          }),
        )
      }
      let env_ = env.push_rec_types(fp.decl)
      let sub = cm_subargs(env, fp.decl.types).concat(
        cm_subargs(env_, fp.decl.bodies),
      )
      cm_push_siblings(sub, next_mk_ctx, next)
    }
    Proj(p, _, c_) =>
      match cm_sub_expand_projection(env, sigma, p, c_) {
        Some(term) =>
          cm_push_siblings(
            @list.List([(env, term)]),
            l => mk_ctx(l.unsafe_head()),
            next,
          )
        None => next
      }
    Array(u, t, def, ty) => {
      let next_mk_ctx = (l : @list.List[@kernel.Constr]) => {
        match l {
          More(def, tail=More(ty, tail=l)) =>
            mk_ctx(Array(u, l.to_array(), def, ty))
          _ => abort("Constr_matching: assert false")
        }
      }
      let sub = @list.List([(env, def), (env, ty)]).concat(cm_subargs(env, t))
      cm_push_siblings(sub, next_mk_ctx, next)
    }
    Construct(_)
    | Ind(_)
    | Evar(_)
    | Const(_)
    | Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Int(_)
    | Float(_)
    | String(_) => next
  }
}

///|
/// [aux] of upstream's [sub_match], on the terms of [work].
fn cm_sub_run(
  sm : CmSubMatch,
  work : @list.List[CmSiblings],
) -> @clib.IStream[MatchingResult] {
  let sigma = sm.sigma
  let mut work = work
  while work is More({ mk_ctx, lacc, lc, }, tail=next) {
    guard lc is More((env, c), tail=tl) else {
      work = next
      continue
    }
    let next = next.prepend({ mk_ctx, lacc: lacc.prepend(c), lc: tl, })
    let mk_ctx = (ce : @kernel.Constr) => {
      mk_ctx(lacc.rev_concat(tl.map(x => x.1).prepend(ce)))
    }
    match cm_authorized_occ(env, sigma, sm.closed, sm.pat, c) {
      None => work = cm_sub_children(sigma, env, c, mk_ctx, next)
      Some(subst) =>
        return @clib.IStream::cons(
          {
            m_sub: subst,
            m_ctx: cm_context_lazy(() => mk_ctx(@engine.mk_meta(special_meta))),
          },
          @clib.IStream::thunk(() => {
            cm_sub_run(sm, cm_sub_children(sigma, env, c, mk_ctx, next)).peek()
          }),
        )
    }
  }
  @clib.IStream::empty()
}

///|
/// [sub_match]: tries to match a subterm of [c] with [pat].
fn cm_sub_match(
  closed~ : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : (BindingBoundVars, ConstrPattern),
  c : @kernel.Constr,
) -> @clib.IStream[MatchingResult] {
  let sm : CmSubMatch = { sigma, closed, pat, }
  @clib.IStream::thunk(() => {
    cm_sub_run(
      sm,
      cm_push_siblings(
        @list.List([(env, c)]),
        l => l.unsafe_head(),
        @list.List([]),
      ),
    ).peek()
  })
}

///|
/// [match_subterm pat c] returns the substitution and the context
/// corresponding to each **closed** subterm of [c] matching [pat],
/// considering application contexts as well.
pub fn match_subterm(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : (BindingBoundVars, ConstrPattern),
  c : @kernel.Constr,
) -> @clib.IStream[MatchingResult] {
  cm_sub_match(env, sigma, pat, c)
}

///|
/// [is_matching pat c] just tells if [c] matches against [pat].
pub fn is_matching(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : ConstrPattern,
  c : @kernel.Constr,
) -> Bool raise {
  try matches(env, sigma, pat, c) catch {
    PatternMatchingFailure => false
    e => raise e
  } noraise {
    _ => true
  }
}

///|
/// [is_matching_head pat c] just tells if [c] or an applicative prefix of
/// it matches against [pat].
pub fn is_matching_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : ConstrPattern,
  c : @kernel.Constr,
) -> Bool raise {
  try matches_head(env, sigma, pat, c) catch {
    PatternMatchingFailure => false
    e => raise e
  } noraise {
    _ => true
  }
}

///|
/// [is_matching_appsubterm pat c] tells if a subterm of [c] matches against
/// [pat] taking partial subterms into consideration.
pub fn is_matching_appsubterm(
  closed~ : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : ConstrPattern,
  c : @kernel.Constr,
) -> Bool {
  let pat = (@sorted_set.SortedSet::empty(), pat)
  let results = cm_sub_match(closed~, env, sigma, pat, c)
  !results.is_empty()
}

///|
let cm_cache_size : Int32 = 1 << 18

///|
priv enum CmSubtermCacheEntry {
  Missing
  Found(term~ : @kernel.Constr, result~ : Bool)
}

///|
/// [subterm_cache]
struct SubtermCache {
  keys : Array[CmSubtermCacheEntry]
}

///|
/// [make_subterm_cache ()]
pub fn make_subterm_cache() -> SubtermCache {
  { keys: Array::make(cm_cache_size, Missing), }
}

///|
/// A bounded hash of the top of the term. Any function of a term agrees
/// with [==]; what this one has to be is O(1), where [Constr.hash] walks the
/// whole term.
fn cm_hash_top_n(
  n : Int32,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Int32 {
  let combine = @clib.Combine::combine
  let combine3 = @clib.Combine::combine3
  let combinesmall = @clib.Combine::combinesmall
  let sub = (c : @kernel.Constr) => {
    if n <= 1 {
      0
    } else {
      cm_hash_top_n(n - 1, sigma, c)
    }
  }
  match @engine.kind(sigma, c) {
    Const(kn, _) => combinesmall(1, kn.user_hash())
    Ind(ind, _) => combinesmall(2, combine(ind.mind.user_hash(), ind.idx))
    Construct(cstr, _) =>
      combinesmall(
        3,
        combine3(cstr.ind.mind.user_hash(), cstr.ind.idx, cstr.idx),
      )
    Var(id) => combinesmall(4, id.hash())
    Rel(i) => combinesmall(5, i)
    App(f, args) => {
      let k = args.length()
      combinesmall(
        6,
        combine3(sub(f), k, if k == 0 { 0 } else { sub(args[k - 1]) }),
      )
    }
    Lambda(_, t, b) => combinesmall(7, combine(sub(t), sub(b)))
    Prod(_, t, b) => combinesmall(8, combine(sub(t), sub(b)))
    LetIn(_, b, t, c) => combinesmall(9, combine3(sub(b), sub(t), sub(c)))
    Proj(p, _, c) => combinesmall(10, combine(p.hash(), sub(c)))
    Case(ci, _, _, _, _, c, br) =>
      combinesmall(11, combine3(ci.ind.hash(), br.length(), sub(c)))
    Cast(c, _, _) => combinesmall(12, sub(c))
    Fix(fp) => combinesmall(13, fp.decl.types.length())
    CoFix(fp) => combinesmall(14, fp.decl.types.length())
    Array(_, t, _, _) => combinesmall(15, t.length())
    Int(i) => combinesmall(16, @kernel.uint63_hash(i))
    Float(_) => 17
    String(_) => 18
    Sort(_) => 19
    Meta(i) => combinesmall(20, i)
    Evar(_) => 21
  }
}

///|
fn cm_hash_top(sigma : @engine.EvarMap, c : @kernel.Constr) -> Int32 {
  cm_hash_top_n(3, sigma, c)
}

///|
fn cm_sub_match_cached_aux(
  cache : SubtermCache,
  sigma : @engine.EvarMap,
  pat : (BindingBoundVars, ConstrPattern),
  env : @kernel.Env,
  c : @kernel.Constr,
) -> Bool raise {
  let hash = cm_hash_top(sigma, c) & (cm_cache_size - 1)
  let keys = cache.keys
  let (cache_hit, cached_result) = match keys[hash] {
    Found(term~, result~) => (physical_equal(term, c), result)
    Missing => (false, false)
  }
  if cache_hit {
    cached_result
  } else {
    let here = try cm_matches_core_closed(env, sigma, pat, c) catch {
      PatternMatchingFailure => false
      e => raise e
    } noraise {
      _ => true
    }
    let try_aux = (lc : @list.List[(@kernel.Env, @kernel.Constr)]) => {
      for x in lc {
        if cm_sub_match_cached_aux(cache, sigma, pat, x.0, x.1) {
          return true
        }
      }
      false
    }
    let next = () => {
      match @engine.kind(sigma, c) {
        Cast(c1, _, _) => try_aux(@list.List([(env, c1)]))
        Lambda(x, c1, c2) => {
          let env_ = @engine.push_rel(LocalAssum(x, c1), env)
          try_aux(@list.List([(env, c1), (env_, c2)]))
        }
        Prod(x, c1, c2) => {
          let env_ = @engine.push_rel(LocalAssum(x, c1), env)
          try_aux(@list.List([(env, c1), (env_, c2)]))
        }
        LetIn(x, c1, t, c2) => {
          let env_ = @engine.push_rel(LocalDef(x, c1, t), env)
          try_aux(@list.List([(env, c1), (env_, c2)]))
        }
        App(c1, lc) => {
          let lc1 = lc[0:lc.length() - 1].to_owned()
          let app = @engine.mk_app_e(c1, lc1)
          try_aux(@list.List([(env, app), (env, lc[lc.length() - 1])]))
        }
        Case(_) as cc => try_aux(cm_case_subterms(env, sigma, cc))
        Fix(fp) => {
          let env_ = env.push_rec_types(fp.decl)
          try_aux(
            cm_subargs(env, fp.decl.types).concat(
              cm_subargs(env_, fp.decl.bodies),
            ),
          )
        }
        CoFix(fp) => {
          let env_ = env.push_rec_types(fp.decl)
          try_aux(
            cm_subargs(env, fp.decl.types).concat(
              cm_subargs(env_, fp.decl.bodies),
            ),
          )
        }
        Proj(p, _, c_) => {
          let term = try
            expand_projection(env, sigma, p, c_, @list.List([]))
          catch {
            RetypeError(_) => None
            e => raise e
          } noraise {
            t => Some(t)
          }
          match term {
            Some(term) => cm_sub_match_cached_aux(cache, sigma, pat, env, term)
            None => false
          }
        }
        Array(_, t, def, ty) =>
          try_aux(
            @list.List([(env, def), (env, ty)]).concat(cm_subargs(env, t)),
          )
        Construct(_)
        | Ind(_)
        | Evar(_)
        | Const(_)
        | Rel(_)
        | Meta(_)
        | Var(_)
        | Sort(_)
        | Int(_)
        | Float(_)
        | String(_) => false
      }
    }
    let result = here || next()
    keys[hash] = Found(term=c, result~) // add result to the cache
    result
  }
}

///|
/// [is_matching_appsubterm_cached cache pat c] tells if a subterm of [c]
/// matches against [pat] taking partial subterms into consideration.
pub fn is_matching_appsubterm_cached(
  cache : SubtermCache,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : ConstrPattern,
  c : @kernel.Constr,
) -> Bool raise {
  let pat = (@sorted_set.SortedSet::empty(), pat)
  cm_sub_match_cached_aux(cache, sigma, pat, env, c)
}
