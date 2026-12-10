// Port of vernac/recLemmas.ml.
//
// Deviations:
// * The statements are given as MoonBit lists ([ctxs] of rel contexts,
//   [ccls] of types); lists of different lengths ([List.map2]'s
//   [Invalid_argument]) abort.
// * [Environ.QMutInd.equal env] is structural equality of kernel names
//   (names are canonical in this port).
// * [CList.cartesians_filter] (not in src/clib) is the private
//   [reclem_cartesians_filter].
// * EConstr terms are kernel [Constr]s (as everywhere in src/engine);
//   [Reductionops.whd_all_stack] is [@pretyping.whd_all_stack].

///|
/// [CList.cartesian_filter op l1 l2 = map_append (fun x -> map_filter (op x)
/// l2) l1]
fn[A, B, C] reclem_cartesian_filter(
  op : (A, B) -> C?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] {
  let res : Array[C] = []
  for x in l1 {
    for y in l2 {
      match op(x, y) {
        Some(z) => res.push(z)
        None => ()
      }
    }
  }
  @list.List(res)
}

///|
/// [CList.cartesians_filter op init ll =
///   List.fold_right (cartesian_filter op) ll [init]]
fn[A, B] reclem_cartesians_filter(
  op : (A, B) -> B?,
  init : B,
  ll : @list.List[@list.List[A]],
) -> @list.List[B] {
  let arr = ll.to_array()
  let mut acc : @list.List[B] = @list.List([init])
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    acc = reclem_cartesian_filter(op, arr[i], acc)
  }
  acc
}

///|
fn reclem_of_same_mutind(
  hyp : (@kernel.Inductive, Int32),
  other : (@kernel.Inductive, Int32),
) -> Bool {
  hyp.0.mind == other.0.mind
}

///|
fn reclem_same_filter(
  hyp : (@kernel.Inductive, Int32),
  oks : @list.List[(@kernel.Inductive, Int32)],
) -> @list.List[(@kernel.Inductive, Int32)]? {
  if oks.iter().all(ok => reclem_of_same_mutind(hyp, ok)) {
    Some(oks.prepend(hyp))
  } else {
    None
  }
}

///|
/// [RecLemmas.find_mutually_recursive_statements sigma ctxs ccls]: the
/// possible guards of a mutual (co)fixpoint whose statements are [ccls] in
/// the contexts [ctxs] (fixpoint indices are the inductive premises,
/// counted from 0 among the assumptions of each statement).
pub fn find_mutually_recursive_statements(
  sigma : @engine.EvarMap,
  ctxs : @list.List[@kernel.RelContext],
  ccls : @list.List[@kernel.Constr],
) -> @pretyping.PossibleGuard raise {
  if ctxs.length() != ccls.length() {
    abort("Invalid_argument: List.map2")
  }
  let inds : Array[
    (
      @list.List[(@kernel.Inductive, Int32)],
      @list.List[(@kernel.Inductive, Int32)],
    ),
  ] = []
  for pair in ctxs.zip(ccls) {
    let (ctx, ccl) = pair
    let (hyps, ccl) = @engine.decompose_prod_decls_e(sigma, ccl)
    let hyps : @kernel.RelContext = { decls: hyps.decls.concat(ctx.decls), }
    let whnf_hyp_hds = @engine.map_rel_context_in_env(
      (env, c) => @pretyping.whd_all_stack(env, sigma, c).0,
      @library.Global::env(),
      hyps,
    )
    let ind_hyps : Array[(@kernel.Inductive, Int32)] = []
    let assums = whnf_hyp_hds.decls.filter(d => d.is_local_assum()).rev()
    for i, decl in assums {
      let t = decl.get_type()
      match @engine.kind(sigma, t) {
        Ind(ind, _) if @library.Global::lookup_mind(ind.mind).mind_finite !=
          CoFinite => ind_hyps.push((ind, i))
        _ => ()
      }
    }
    let ind_ccl = {
      let cclenv = @engine.push_rel_context(hyps, @library.Global::env())
      let (whnf_ccl, _) = @pretyping.whd_all_stack(cclenv, sigma, ccl)
      match @engine.kind(sigma, whnf_ccl) {
        Ind(ind, _) if @library.Global::lookup_mind(ind.mind).mind_finite ==
          CoFinite => @list.List([(ind, 0)])
        _ => @list.List([])
      }
    }
    inds.push((@list.List(ind_hyps), ind_ccl))
  }
  let inds_hyps = @list.List(inds.map(p => p.0))
  let ind_ccls = @list.List(inds.map(p => p.1))
  // Check if all conclusions are coinductive in the same type
  // (degenerated cartesian product since there is at most one coind ccl)
  let same_indccl = reclem_cartesians_filter(
    reclem_same_filter,
    @list.List([]),
    ind_ccls,
  )
  let common_same_indhyp = reclem_cartesians_filter(
    reclem_same_filter,
    @list.List([]),
    inds_hyps,
  )
  let possibly_cofix = !same_indccl.is_empty() // all conclusions are coinductive
  let possible_fix_indices = if common_same_indhyp.is_empty() {
    @list.List([])
  } else {
    // assume the largest indices as possible
    inds_hyps.map(l => l.map(p => p.1))
  }
  if !possibly_cofix && possible_fix_indices.is_empty() {
    @lib.user_err(
      @lib.str(
        "Cannot find common (mutual) inductive premises or coinductive" +
        " conclusions in the statements.",
      ),
    )
  }
  { possibly_cofix, possible_fix_indices, }
}
