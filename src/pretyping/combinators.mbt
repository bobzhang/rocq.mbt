// Port of pretyping/combinators.ml.
//
// Deviations:
// * [assert false] / [assert] and [anomaly] are [abort]s.
// * OCaml's [telescope] record type is [Telescope]; the inner recursive
//   [telescope] is [telescope_aux].
// * [find_rectype] returns an option ([None] for OCaml's [Not_found]).
// * [Int.Set.t] is [@sorted_set.SortedSet[Int]].

///|
/// [get_sigmatypes sigma ~sort ~predsort]
fn get_sigmatypes(
  sigma : @engine.EvarMap,
  sort~ : @kernel.Quality,
  predsort~ : @kernel.Quality,
) -> (
  @engine.EvarMap,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Constr,
  @kernel.Quality,
) raise {
  let (which, sigsort) = match (predsort, sort) {
    (QConstant(QSProp), _) | (_, QConstant(QSProp)) =>
      @lib.user_err(
        @lib.str("SProp arguments not supported by Program Fixpoint yet."),
      )
    (QConstant(QProp), QConstant(QProp)) => ("ex", @kernel.qprop)
    (QConstant(QProp), QConstant(QType)) => ("sig", @kernel.qtype)
    (QConstant(QType), QConstant(QProp | QType)) => ("sigT", @kernel.qtype)
    _ => abort("Assert_failure: Combinators.get_sigmatypes")
  }
  let env = @library.Global::env()
  let make_ref = (sigma : @engine.EvarMap, ref_ : String) => {
    sigma.fresh_global(env, @library.lib_ref(ref_))
  }
  let (sigma, ty) = make_ref(sigma, "core." + which + ".type")
  let (_, uinstance) = @engine.dest_ref(sigma, ty)
  let intro = @kernel.mk_ref(
    @library.lib_ref("core." + which + ".intro"),
    uinstance,
  )
  // The inductive might be template or polymorphic while the projections
  // might be on a specific instance (e.g. ex@{Prop} for ex_proj1) or
  // polymorphic (e.g. template sig with polymorphic projections), so we
  // always get fresh instances, to be resolved by typechecking.
  let (sigma, p1) = make_ref(sigma, "core." + which + ".proj1")
  let (sigma, p2) = make_ref(sigma, "core." + which + ".proj2")
  (sigma, ty, intro, p1, p2, sigsort)
}

///|
fn telescope_aux(
  sigma : @engine.EvarMap,
  l : @list.List[(@kernel.RelDecl, @kernel.Quality)],
) -> (
  @engine.EvarMap,
  @kernel.Constr,
  @list.List[@kernel.RelDecl],
  @kernel.Constr,
) raise {
  match l {
    Empty => abort("Assert_failure: Combinators.telescope")
    More((LocalAssum(n, t), _), tail=Empty) =>
      (
        sigma,
        t,
        @list.List([LocalDef(n, @engine.mk_rel(1), t)]),
        @engine.mk_rel(1),
      )
    More((LocalAssum(n, t), tsort), tail=tl) => {
      let mut sigma = sigma
      let mut ty = t
      let mut tysort = tsort
      let mut tys = @list.List([])
      let mut k = 2
      let mut constr = @engine.mk_rel(1)
      for ds in tl {
        let (decl, sort) = ds
        let t = decl.get_type()
        let pred = @engine.mk_lambda(decl.annot(), t, ty)
        let (sigma2, ty2, intro, p1, p2, sigsort) = get_sigmatypes(
          sigma,
          predsort=tysort,
          sort~,
        )
        let sigty = @engine.mk_app_e(ty2, [t, pred])
        let intro = @engine.mk_app_e(intro, [
          @kernel.lift(k, t),
          @kernel.lift(k, pred),
          @engine.mk_rel(k),
          constr,
        ])
        sigma = sigma2
        ty = sigty
        tysort = sigsort
        tys = tys.prepend((pred, p1, p2))
        k = k + 1
        constr = intro
      }
      // [List.fold_right2 f (List.rev tys) tl (sigma, mkRel 1, [])]
      let tys_l = tys.rev().to_array()
      let tl_a = tl.to_array()
      if tys_l.length() != tl_a.length() {
        abort("Invalid_argument: List.fold_right2")
      }
      let mut prev = @engine.mk_rel(1)
      let mut subst = @list.List([])
      for i = tl_a.length() - 1; i >= 0; i = i - 1 {
        let (pred, p1, p2) = tys_l[i]
        let (decl, _) = tl_a[i]
        let t = decl.get_type()
        let proj1 = @engine.applist(p1, @list.List([t, pred, prev]))
        let proj2 = @engine.applist(p2, @list.List([t, pred, prev]))
        prev = @kernel.lift(1, proj2)
        subst = subst.prepend(@kernel.RelDecl::LocalDef(decl.annot(), proj1, t))
      }
      (sigma, ty, subst.prepend(LocalDef(n, prev, t)), constr)
    }
    More((LocalDef(n, b, t), _), tail=tl) => {
      let (sigma, ty, subst, term) = telescope_aux(sigma, tl)
      (sigma, ty, subst.prepend(LocalDef(n, b, t)), @kernel.lift(1, term))
    }
  }
}

///|
/// [telescope] record
#derive(Debug)
pub(all) struct Telescope {
  telescope_type : @kernel.Constr
  telescope_value : @kernel.Constr
}

///|
/// [telescope env sigma ctx]
pub fn telescope(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.RelDecl],
) -> (@engine.EvarMap, @list.List[@kernel.RelDecl], Telescope) raise {
  // [List.fold_right_map (fun d env -> ...) ctx env]
  let arr = ctx.to_array()
  if arr.is_empty() {
    abort("Assert_failure: Combinators.telescope")
  }
  let res = Array::make(arr.length(), (arr[0], @kernel.qtype))
  let mut env = env
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    let d = arr[i]
    let s = get_sort_quality_of(env, sigma, d.get_type())
    env = env.push_rel(d)
    res[i] = (d, s)
  }
  let (sigma, telescope_type, letcontext, telescope_value) = telescope_aux(
    sigma,
    @list.List(res),
  )
  (sigma, letcontext, { telescope_type, telescope_value, })
}

///|
/// [expand_let_rels env sigma c]
pub fn expand_let_rels(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let succ : (Int32) -> Int32 raise = k => k + 1
  fn aux(k : Int32, c : @kernel.Constr) -> @kernel.Constr raise {
    match @engine.kind(sigma, c) {
      Rel(n) if n > k =>
        match env.lookup_rel(n - k) {
          LocalDef(_, b, _) => aux(k, @kernel.lift(n, b))
          LocalAssum(_) => c
        }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(tv, c => @engine.kind(sigma, c), _ => true, c => {
          aux(k, c)
        })
      _ => @engine.map_with_binders_e(sigma, succ, aux, k, c)
    }
  }

  aux(0, c)
}

///|
/// [make_tuple env sigma (rterm, rty) lind]: assumes [lind] is the lesser
/// index bound in [rty]; builds [(existT A P (mkRel lind) rterm)] of type
/// [(sigT A P)] where [A] is the type of [mkRel lind] and [P] is
/// [fun na:A => rty{1/lind}].
fn make_tuple(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rt : (@kernel.Constr, @kernel.Constr),
  lind : Int32,
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr)) raise {
  let (rterm, rty) = rt
  if @engine.Vars::noccurn(sigma, lind, rty) {
    abort("Assert_failure: Combinators.make_tuple")
  }
  let sigdata = @library.build_sigma_type()
  let (sigma, a) = type_of(refresh=true, env, sigma, @engine.mk_rel(lind))
  let a = simpl(env, sigma, a)
  let na = env.lookup_rel(lind).annot()
  // We move [lind] to [1] and lift other rels > [lind] by 1
  let rty = @engine.Vars::lift(
    1 - lind,
    @engine.Vars::liftn(lind, lind + 1, rty),
  )
  // Now [lind] is [mkRel 1] and we abstract on (na:a)
  let p = @engine.mk_lambda(na, a, rty)
  let (sigma, exist_term) = sigma.fresh_global(env, sigdata.intro)
  let (sigma, sig_term) = sigma.fresh_global(env, sigdata.typ)
  (
    sigma,
    (
      @engine.applist(
        exist_term,
        @list.List([a, p, @engine.mk_rel(lind), rterm]),
      ),
      @engine.applist(sig_term, @list.List([a, p])),
    ),
  )
}

///|
/// [minimal_free_rels env sigma (c, cty)]: checks that the free references
/// of the type of [c] are contained in the free references of the
/// normal form of that type (local definitions unfolded, then "simpl").
fn minimal_free_rels(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ccty : (@kernel.Constr, @kernel.Constr),
) -> (@kernel.Constr, @sorted_set.SortedSet[Int32]) raise {
  let (_, cty) = ccty
  let cty = expand_let_rels(env, sigma, cty)
  let cty_rels = @engine.free_rels(sigma, cty)
  let cty1 = simpl(env, sigma, cty)
  let rels1 = @engine.free_rels(sigma, cty1)
  if cty_rels.is_subset(rels1) {
    (cty, cty_rels)
  } else {
    (cty1, rels1)
  }
}

///|
fn minimalrec_free_rels_rec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  prev_rels : @sorted_set.SortedSet[Int32],
  ccty : (@kernel.Constr, @kernel.Constr),
) -> (@kernel.Constr, @sorted_set.SortedSet[Int32]) raise {
  let (c, _) = ccty
  let (cty, direct_rels) = minimal_free_rels(env, sigma, ccty)
  let combined_rels = prev_rels.union(direct_rels)
  let mut rels = combined_rels
  for i in direct_rels.difference(prev_rels).to_array() {
    rels = minimalrec_free_rels_rec(
        env,
        sigma,
        rels,
        (c, get_type_of(env, sigma, @engine.mk_rel(i))),
      ).1
  }
  (cty, rels)
}

///|
/// [minimal_free_rels_rec env sigma (c, cty)]: like [minimal_free_rels],
/// but recurses over all the rels found until there are no more rels to be
/// found.
fn minimal_free_rels_rec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ccty : (@kernel.Constr, @kernel.Constr),
) -> (@kernel.Constr, @sorted_set.SortedSet[Int32]) raise {
  minimalrec_free_rels_rec(env, sigma, @sorted_set.SortedSet::empty(), ccty)
}

///|
fn sigrec_clausal_form(
  env : @kernel.Env,
  sigdata : @library.RocqSigmaData,
  dflt : @kernel.Constr,
  sigma : @engine.EvarMap,
  siglen : Int32,
  p_i : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  if siglen == 0 {
    // is the default value typable with the expected type
    let dflt_typ = get_type_of(env, sigma, dflt)
    try {
      let sigma = unify_leq_delay(env, sigma, dflt_typ, p_i)
      let sigma = solve_unif_constraints_with_heuristics(env, sigma)
      (sigma, dflt)
    } catch {
      UnableToUnify(_) =>
        @lib.user_err(@lib.str("Cannot solve a unification problem."))
      e => raise e
    }
  } else {
    let (a, p_i_minus_1) = match whd_beta_stack(env, sigma, p_i) {
      (_, More(a, tail=More(p, tail=Empty))) => (a, p)
      _ => abort("Anomaly: sig_clausal_form: should be a sigma type.")
    }
    let typeclass_candidate = is_maybe_class_type(env, sigma, a)
    let (sigma, ev) = @engine.new_evar(typeclass_candidate~, env, sigma, a)
    let rty = beta_applist(sigma, (p_i_minus_1, @list.List([ev])))
    let (sigma, tuple_tail) = sigrec_clausal_form(
      env,
      sigdata,
      dflt,
      sigma,
      siglen - 1,
      rty,
    )
    if @engine.is_evar(sigma, ev) {
      // This at least happens if what has been detected as a dependency is
      // not one; use an evasive error message.
      @lib.user_err(@lib.str("Cannot solve a unification problem."))
    } else {
      let (sigma, exist_term) = sigma.fresh_global(env, sigdata.intro)
      (
        sigma,
        @engine.applist(
          exist_term,
          @list.List([a, p_i_minus_1, ev, tuple_tail]),
        ),
      )
    }
  }
}

///|
/// [sig_clausal_form env sigma sort_of_ty siglen ty dflt]: explodes
/// [siglen] [sigT]s on [ty] and builds the default tuple (see the OCaml
/// documentation).
fn sig_clausal_form(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  _sort_of_ty : @kernel.Sort,
  siglen : Int32,
  ty : @kernel.Constr,
  dflt : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let sigdata = @library.build_sigma_type()
  let (sigma, scf) = sigrec_clausal_form(env, sigdata, dflt, sigma, siglen, ty)
  (sigma, @engine.nf_evar(sigma, scf))
}

///|
/// [make_iterated_tuple env sigma ~default c cty]: encapsulates [c] (of
/// inferred type [cty]) and its free variables into a right-associated
/// nested tuple in a [sigT]-type; returns the type, the tuple and the
/// default tuple.
pub fn make_iterated_tuple(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  default~ : @kernel.Constr,
  c : @kernel.Constr,
  cty : @kernel.Constr,
) -> (@engine.EvarMap, Telescope, @kernel.Constr) raise {
  let (cty, rels) = minimal_free_rels_rec(env, sigma, (c, cty))
  let sort_of_cty = get_sort_of(env, sigma, cty)
  let sorted_rels = rels.to_array()
  let mut sigma = sigma
  let mut t = (c, cty)
  for lind in sorted_rels {
    let (sigma1, t1) = make_tuple(env, sigma, t, lind)
    sigma = sigma1
    t = t1
  }
  let (telescope_value, telescope_type) = t
  if !@engine.Vars::closed0(sigma, telescope_type) {
    abort("Assert_failure: Combinators.make_iterated_tuple")
  }
  let n = sorted_rels.length()
  let (sigma, dfltval) = sig_clausal_form(
    env, sigma, sort_of_cty, n, telescope_type, default,
  )
  (sigma, { telescope_value, telescope_type, }, dfltval)
}

///|
/// [make_selector env sigma ~pos ~special ~default c ctype]: constructs a
/// case-split on [c] (of inductive type [ctype]), with the [pos]-th branch
/// returning [special], and all the other branches returning [default].
pub fn make_selector(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pos~ : Int32,
  special~ : @kernel.Constr,
  default~ : @kernel.Constr,
  c : @kernel.Constr,
  ctype : @kernel.Constr,
) -> @kernel.Constr raise {
  let indt = match find_rectype(env, sigma, ctype) {
    Some(indt) => indt
    None =>
      // one can find Rel(k) in case of dependent constructors like
      // T := c : (A:Set)A->T and a discrimination on
      // (c bool true) = (c bool false)
      @lib.user_err(
        @lib.str(
          "Cannot discriminate on inductive constructors with dependent types.",
        ),
      )
  }
  let IndType(indf, _) = indt
  let ((ind, _), _) = dest_ind_family(indf)
  check_privacy(env, ind)
  let typ = get_type_of(env, sigma, default)
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  let deparsign = make_arity_signature(env, sigma, true, indf)
  let p = @engine.it_mk_lambda_or_letin_e(typ, deparsign)
  let cstrs = get_constructors(env, indf)
  let brl = Array::makei(mip.mind_consnames.length(), i0 => {
    let i = i0 + 1
    let endpt = if i == pos { special } else { default }
    let args = cstrs[i - 1].cs_args
    @engine.it_mk_lambda_or_letin_e(endpt, args)
  })
  let rci = @kernel.Relevance::Relevant // TODO relevance
  let ci = make_case_info(env, ind, MatchStyle)
  make_case_or_project(env, sigma, indt, ci, (p, rci), c, brl)
}
