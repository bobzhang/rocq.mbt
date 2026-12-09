// Port of pretyping/combinators.ml: partial.
//
// Ported here: [get_sigmatypes], [telescope], [expand_let_rels].
//
// Deferred to stage 4 (they depend on Tacred.simpl, Typing.type_of,
// Evarconv, Typeclasses and Inductiveops functions that are not ported
// yet): [make_tuple], [minimal_free_rels], [minimal_free_rels_rec],
// [sig_clausal_form], [make_iterated_tuple], [make_selector].
//
// Deviations:
// * [assert false] is an [abort].
// * OCaml's [telescope] record type is [Telescope]; the inner recursive
//   [telescope] is [telescope_aux].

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
  let make_ref = (sigma : @engine.EvarMap, ref_ : String) => sigma.fresh_global(
    env,
    @library.lib_ref(ref_),
  )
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
) -> (@engine.EvarMap, @kernel.Constr, @list.List[@kernel.RelDecl], @kernel.Constr) raise {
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
  (sigma, letcontext, { telescope_type, telescope_value })
}

///|
/// [expand_let_rels env sigma c]
pub fn expand_let_rels(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  fn aux(k : Int, c : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(sigma, c) {
      Rel(n) if n > k =>
        match env.lookup_rel(n - k) {
          LocalDef(_, b, _) => aux(k, @kernel.lift(n, b))
          LocalAssum(_) => c
        }
      _ => @engine.map_with_binders_e(sigma, k => k + 1, aux, k, c)
    }
  }

  aux(0, c)
}
