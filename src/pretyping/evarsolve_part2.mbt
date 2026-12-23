// Port of pretyping/evarsolve.ml (part 2): projectable substitutions,
// materialisation of evars, inversion of instances, evar-evar problems,
// [solve_refl], candidates, [invert_definition], [evar_define],
// [reconsider_unif_constraints] and [solve_simple_eqn].
//
// See evarsolve.mbt for the deviations. In addition:
// * the mutually recursive local functions [imitate] / [imitate_rec] of
//   [invert_definition] are top-level functions sharing an [InvertCtx]
//   record;
// * [ty : types Lazy.t] of [do_projection_effects] is a memoised thunk
//   ([EvsLazy]).

///|
/// [make_constructor_subst sigma sign args]
fn make_constructor_subst(
  sigma : @engine.EvarMap,
  sign : @list.List[@kernel.NamedDecl],
  args : @clib.SList[@kernel.Constr],
) -> @sorted_map.SortedMap[
  @kernel.Constructor,
  @list.List[(Array[@kernel.Constr], String)],
] {
  fn fold(
    decls : @list.List[@kernel.NamedDecl],
    args : @clib.SList[@kernel.Constr],
    accu : @sorted_map.SortedMap[
      @kernel.Constructor,
      @list.List[(Array[@kernel.Constr], String)],
    ],
  ) -> @sorted_map.SortedMap[
    @kernel.Constructor,
    @list.List[(Array[@kernel.Constr], String)],
  ] {
    match (decls, args.view()) {
      (More(_), None) | (Empty, Some(_)) =>
        abort("Evarsolve.make_constructor_subst")
      (Empty, None) => accu
      (More(NLocalAssum(id, _, _), tail=decls), Some((Some(a), args))) => {
        let accu = fold(decls, args, accu)
        let (a2, args) = @engine.decompose_app_e(sigma, a)
        match @engine.kind(sigma, a2) {
          Construct(cstr, _) => {
            let l = accu.get(cstr).unwrap_or(@list.List([]))
            accu.insert(cstr, l.prepend((args, id)))
          }
          _ => accu
        }
      }
      (More(NLocalAssum(_), tail=decls), Some((None, args))) =>
        fold(decls, args, accu)
      (More(NLocalDef(_), tail=decls), Some((_, args))) =>
        fold(decls, args, accu)
    }
  }

  fold(sign, args, @sorted_map.SortedMap::empty())
}

///|
/// [evar_projection]
priv enum EvarProjection {
  ProjectVar
  ProjectEvar(
    (Int32, @clib.SList[@kernel.Constr]),
    @engine.EvarInfo,
    String,
    EvarProjection,
  )
}

///|
/// [esubst]
priv struct ESubst {
  ealias : @sorted_map.SortedMap[Int32, @list.List[(Alias, String)]]
  evalue : @sorted_map.SortedMap[
    Int32,
    ((Int32, @clib.SList[@kernel.Constr]), String),
  ]
  /// Reverse map of indices in [ealias] containing the corresponding alias
  eindex : @sorted_map.SortedMap[Alias, @sorted_set.SortedSet[Int32]]
}

///|
/// [make_projectable_subst aliases sigma sign args]
fn make_projectable_subst(
  aliases : Aliases,
  sigma : @engine.EvarMap,
  sign : @list.List[@kernel.NamedDecl],
  args : @clib.SList[@kernel.Constr],
) -> ESubst {
  ignore(aliases)
  let evar_aliases = compute_var_aliases(sign, sigma)
  // First compute aliasing equivalence classes
  fn fold(
    accu : (
      Int32,
      @sorted_map.SortedMap[Int32, @list.List[(Alias, String)]],
      @sorted_map.SortedMap[
        Int32,
        ((Int32, @clib.SList[@kernel.Constr]), String),
      ],
      @sorted_map.SortedMap[String, Int32],
    ),
    args : @clib.SList[@kernel.Constr],
    decls : @list.List[@kernel.NamedDecl],
  ) -> (
    Int32,
    @sorted_map.SortedMap[Int32, @list.List[(Alias, String)]],
    @sorted_map.SortedMap[Int32, ((Int32, @clib.SList[@kernel.Constr]), String)],
    @sorted_map.SortedMap[String, Int32],
  ) {
    match (args.view(), decls) {
      (None, More(_)) | (Some(_), Empty) =>
        abort("Evarsolve.make_projectable_subst")
      (None, Empty) => accu
      (Some((a, args)), More(decl, tail=decls)) => {
        let (i, all, vals, revmap) = fold(accu, args, decls)
        let id = decl.id()
        let a = match a {
          None => @engine.mk_var(id)
          Some(a) => a
        }
        let revmap = revmap.insert(id, i)
        let oldbindings = match decl {
          NLocalAssum(_) => None
          NLocalDef(_, _, c, _) =>
            match @engine.kind(sigma, c) {
              Var(id2) => {
                let idc = normalize_alias_var(evar_aliases, id2)
                let (ic, sub) = match revmap.get(idc) {
                  Some(ic) => {
                    let bnd = match all.get(ic) {
                      None => @list.List([])
                      Some(bnd) => bnd
                    }
                    (ic, bnd)
                  }
                  // [idc] is a filtered variable: treat [id] as an
                  // assumption
                  None => (i, @list.List([]))
                }
                Some((ic, sub))
              }
              _ => None
            }
        }
        let (all, vals) = match oldbindings {
          None =>
            match to_alias(sigma, a) {
              Some(v) => (all.insert(i, @list.List([(v, id)])), vals)
              None =>
                try @engine.dest_evar(sigma, a) catch {
                  _ => (all, vals)
                } noraise {
                  ev => (all, vals.insert(i, (ev, id)))
                }
            }
          // Necessarily a let-binding aliasing a variable
          Some((ic, sub)) =>
            match to_alias(sigma, a) {
              None => (all, vals)
              Some(v) =>
                if sub.any(p => p.0 == v) {
                  (all, vals)
                } else {
                  (all.insert(ic, sub.prepend((v, id))), vals)
                }
            }
        }
        (i + 1, all, vals, revmap)
      }
    }
  }

  let (_, ealias, evalue, _) = fold(
    (
      0,
      @sorted_map.SortedMap::empty(),
      @sorted_map.SortedMap::empty(),
      @sorted_map.SortedMap::empty(),
    ),
    args,
    sign,
  )
  // Then extract the backpointers.
  let eindex0 : @sorted_map.SortedMap[Alias, @sorted_set.SortedSet[Int32]] = @sorted_map.SortedMap::empty()
  let eindex = ealias.fold(init=eindex0, (eindex, i, bnd) => {
    bnd.fold(init=eindex, (accu, p) => {
      let (a, _) = p
      match accu.get(a) {
        Some(set) => accu.insert(a, set.insert(i))
        None => accu.insert(a, @sorted_set.SortedSet::singleton(i))
      }
    })
  })
  { eindex, ealias, evalue, }
}

// Operations on the evar constraints ---------------------------------------

///|
/// The function used to instantiate evars ([define_fun]).
type DefineFun = (
  @kernel.Env,
  @engine.EvarMap,
  Bool?,
  (Int32, @clib.SList[@kernel.Constr]),
  @kernel.Constr,
) -> @engine.EvarMap raise

///|
/// [define_evar_from_virtual_equation define_fun env evd src t_in_env
/// ty_t_in_sign sign filter inst_in_env]
fn define_evar_from_virtual_equation(
  define_fun : DefineFun,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  src : (@lib.Loc?, @engine.EvarKind),
  t_in_env : @kernel.Constr,
  ty_t_in_sign : @kernel.Constr,
  sign : @kernel.NamedContextVal,
  filter : @engine.Filter,
  inst_in_env : @clib.SList[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  guard @engine.is_sort_e(evd, ty_t_in_sign) else {
    abort("Evarsolve.define_evar_from_virtual_equation")
  }
  let (evd, evk) = @engine.new_pure_evar(
    sign,
    evd,
    relevance=@engine.ERelevance::relevant(),
    ty_t_in_sign,
    filter~,
    src~,
  )
  let t_in_env = @engine.whd_evar(evd, t_in_env)
  let evd = define_fun(env, evd, None, (evk, inst_in_env), t_in_env)
  let evi = evd.find(evk)
  let inst_in_sign = @engine.evar_identity_subst(evi)
  let evar_in_sign = @engine.mk_evar((evk, inst_in_sign))
  (evd, @engine.whd_evar(evd, evar_in_sign))
}

///|
/// [materialize_evar define_fun env evd k (evk1,args1) ty_in_env] (see the
/// OCaml comment: declares ?e1' in an extension of the context of ?e1 by
/// the [k] binders of [env] and returns both its instance in that context
/// and its instance in [env]).
fn materialize_evar(
  define_fun : DefineFun,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  k : Int32,
  ev1 : (Int32, @clib.SList[@kernel.Constr]),
  ty_in_env : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, (Int32, @clib.SList[@kernel.Constr])) raise {
  if evd.is_defined(ev1.0) {
    // Some circularity somewhere (see e.g. #3209)
    raise MorePreciseOccurCheckNeeeded
  }
  let (evk1, args1) = @engine.dest_evar(evd, @engine.mk_evar(ev1))
  let evi1 = evd.find_undefined(evk1)
  let (env1, rel_sign) = @engine.env_rel_context_chop(k, env)
  let sign1 = @engine.evar_hyps(evi1)
  let filter1 = @engine.evar_filter(evi1)
  let src = @engine.subterm_source(evk1, @engine.evar_source(evi1))
  let avoid = sign1.ids()
  let inst_in_sign = @engine.evar_identity_subst(evi1)
  let mut sign = sign1
  let mut filter = filter1
  let mut inst_in_env = args1
  let mut inst_in_sign = inst_in_sign
  let mut envr = env1
  let mut evd = evd
  let mut avoid = avoid
  for d in rel_sign.decls.rev() {
    let na = d.annot()
    let t_in_env = d.get_type()
    let id = @engine.next_name_away(na.name, avoid)
    let (evd1, t_in_sign) = {
      let s = get_sort_of(envr, evd, t_in_env)
      let (evd1, ty_t_in_sign) = refresh_universes(
        status=@engine.univ_flexible,
        Some(false),
        envr,
        evd,
        @engine.mk_sort(s),
      )
      define_evar_from_virtual_equation(
        define_fun, envr, evd1, src, t_in_env, ty_t_in_sign, sign, filter, inst_in_env,
      )
    }
    let (evd2, d2) : (@engine.EvarMap, @kernel.NamedDecl) = match d {
      LocalAssum(_) => (evd1, NLocalAssum(id, na.relevance, t_in_sign))
      LocalDef(_, b, _) => {
        let (evd2, b) = define_evar_from_virtual_equation(
          define_fun, envr, evd1, src, b, t_in_sign, sign, filter, inst_in_env,
        )
        (evd2, NLocalDef(id, na.relevance, b, t_in_sign))
      }
    }
    sign = sign.push(ProofVar, d2)
    filter = @engine.Filter::extend_left(1, filter)
    inst_in_env = @clib.SList::cons(
      @engine.mk_rel(1),
      inst_in_env.skip_map(c => @engine.Vars::lift(1, c)),
    )
    inst_in_sign = @clib.SList::cons(
      @engine.mk_rel(1),
      inst_in_sign.skip_map(c => @engine.Vars::lift(1, c)),
    )
    envr = envr.push_rel(d)
    evd = evd2
    avoid = avoid.insert(id)
  }
  let sign2 = sign
  let filter2 = filter
  let inst2_in_env = inst_in_env
  let inst2_in_sign = inst_in_sign
  let s = get_sort_of(env, evd, ty_in_env)
  let (evd, ev2ty_in_sign) = {
    let (evd, ty_t_in_sign) = refresh_universes(
      status=@engine.univ_flexible,
      Some(false),
      env,
      evd,
      @engine.mk_sort(s),
    )
    define_evar_from_virtual_equation(
      define_fun, env, evd, src, ty_in_env, ty_t_in_sign, sign2, filter2, inst2_in_env,
    )
  }
  let (evd, ev2_in_sign) = {
    let typeclass_candidate = is_maybe_class_type(env, evd, ev2ty_in_sign)
    // XXX is this relevance correct? I don't really understand this code
    @engine.new_pure_evar(
      sign2,
      typeclass_candidate~,
      evd,
      relevance=@engine.ESorts::relevance_of_sort(s),
      ev2ty_in_sign,
      filter=filter2,
      src~,
    )
  }
  let ev2_in_env = (ev2_in_sign, inst2_in_env)
  (evd, @engine.mk_evar((ev2_in_sign, inst2_in_sign)), ev2_in_env)
}

///|
/// [restrict_upon_filter evd evk p args]
fn[A] restrict_upon_filter(
  evd : @engine.EvarMap,
  evk : Int32,
  p : (A) -> Bool raise,
  args : Array[A],
) -> @engine.Filter? raise {
  let oldfullfilter = @engine.evar_filter(evd.find_undefined(evk))
  let len = args.length()
  oldfullfilter.restrict_upon(len, i => p(args[i]))
}

///|
/// [check_evar_instance_evi unify flags env evd evi body]
fn check_evar_instance_evi(
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evi : @engine.EvarInfo,
  body : @kernel.Constr,
) -> @engine.EvarMap raise {
  let evenv = @engine.evar_env(env, evi)
  // FIXME: The body might be ill-typed when this is called from w_merge
  // This happens in practice, cf MathClasses build failure on 2013-3-15
  let ty = get_type_of(lax=true, evenv, evd, body) catch {
    RetypeError(_) => {
      let (loc, _) = @engine.evar_source(evi)
      @lib.Loc::raise_with_loc(
        IllTypedInstance(evenv, evd, None, @engine.evar_concl(evi)),
        loc?,
      )
    }
    e => raise e
  }
  match
    unify(
      flags,
      TypeUnification,
      evenv,
      evd,
      CUMUL,
      ty,
      @engine.evar_concl(evi),
    ) {
    Success(evd) => evd
    UnifFailure(_) =>
      raise IllTypedInstance(evenv, evd, Some(ty), @engine.evar_concl(evi))
  }
}

///|
/// [check_evar_instance unify flags env evd evk body]: may raise
/// [IllTypedInstance] if types are not convertible.
pub fn check_evar_instance(
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evk : Int32,
  body : @kernel.Constr,
) -> @engine.EvarMap raise {
  let evi = match evd.find_undefined_opt(evk) {
    Some(evi) => evi
    None => abort("Evarsolve.check_evar_instance")
  }
  check_evar_instance_evi(unify, flags, env, evd, evi, body)
}

///|
/// [define_and_check_evar_instance define unify flags env evd evk body]
fn define_and_check_evar_instance(
  define_ : (@engine.EvarMap, Int32, @kernel.Constr) -> @engine.EvarMap,
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evk : Int32,
  body : @kernel.Constr,
) -> @engine.EvarMap raise {
  let evi = evd.find_undefined(evk)
  let evd2 = define_(evd, evk, body)
  check_evar_instance_evi(unify, flags, env, evd2, evi, body) catch {
    e =>
      match @lib.Loc::strip(e) {
        IllTypedInstance(evenv, _, ty, concl) =>
          @lib.Loc::raise_with_loc(
            IllTypedInstance(evenv, evd, ty, concl),
            loc?=@lib.Loc::get_loc(e),
          )
        _ => raise e
      }
  }
}

// Unification ---------------------------------------------------------------

///|
/// [find_projectable_constructor env evd cstr k args cstr_subst]: inverting
/// constructors in instances (common when inferring type of match).
fn find_projectable_constructor(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  cstr : @kernel.Constructor,
  k : Int32,
  args : Array[@kernel.Constr],
  cstr_subst : @sorted_map.SortedMap[
    @kernel.Constructor,
    @list.List[(Array[@kernel.Constr], String)],
  ],
) -> @list.List[String] raise {
  match cstr_subst.get(cstr) {
    None => @list.List([])
    Some(l) => {
      let args = args.map(c => @engine.Vars::lift(-k, c))
      let l = l.filter(p => {
        let (args2, _) = p
        // is_conv is maybe too strong (and source of useless computation)
        // (at least expansion of aliases is needed)
        args.length() == args2.length() &&
        args.iter().zip(args2.iter()).all(c => is_conv(env, evd, c.0, c.1))
      })
      l.map(p => p.1)
    }
  }
}

///|
/// [assoc_up_to_alias sigma aliases y l]
fn assoc_up_to_alias(y : Alias, l : @list.List[(Alias, String)]) -> String {
  for p in l {
    let (c, id) = p
    if c == y {
      return id
    }
  }
  abort("Evarsolve.assoc_up_to_alias")
}

///|
/// [find_projectable_vars aliases sigma y subst]: finds all vars of [subst]
/// that project on [y] (see the OCaml comment for the cases handled).
fn find_projectable_vars(
  aliases : Aliases,
  sigma : @engine.EvarMap,
  y : Alias,
  subst : ESubst,
) -> @list.List[(String, EvarProjection)] raise @library.NotFound {
  let indices = subst.eindex.get(y).unwrap_or(@sorted_set.SortedSet::empty())
  fn is_projectable_var(
    subst1 : @list.List[(String, EvarProjection)],
    i : Int32,
  ) -> @list.List[(String, EvarProjection)] {
    // First test if some [id] aliased to [idc] is bound to [y] in [subst]
    let idcl = match subst.ealias.get(i) {
      Some(l) => l
      None => abort("Evarsolve.find_projectable_vars")
    }
    let id = assoc_up_to_alias(y, idcl)
    subst1.prepend((id, ProjectVar))
  }

  fn is_projectable_evar(
    subst2 : @list.List[(String, EvarProjection)],
    i : Int32,
    cid : ((Int32, @clib.SList[@kernel.Constr]), String),
  ) -> @list.List[(String, EvarProjection)] raise @library.NotFound {
    let (c, id) = cid
    // Then test if [idc] is (indirectly) bound in [subst] to some evar
    // projectable on [y]
    if indices.contains(i) {
      subst2 // already found by is_projectable_var
    } else if sigma.is_defined(c.0) {
      subst2 // already solved
    } else {
      let (evk, argsv) = c
      let evi = sigma.find_undefined(evk)
      let subst = make_projectable_subst(
        aliases,
        sigma,
        @engine.evar_filtered_context(evi),
        argsv,
      )
      let l = find_projectable_vars(aliases, sigma, y, subst)
      match l {
        More((id2, p), tail=Empty) =>
          subst2.prepend((id, ProjectEvar(c, evi, id2, p)))
        _ => subst2
      }
    }
  }

  let subst1 = indices.fold(init=@list.List([]), is_projectable_var)
  let subst2 = subst.evalue.fold(init=@list.List([]), is_projectable_evar)
  // We return the substitution with ProjectVar first (from most recent to
  // oldest var), followed by ProjectEvar (from most recent to oldest var
  // too)
  subst1.concat(subst2)
}

///|
/// [filter_solution]: checks if one and only one possible projection
/// exists among a set of solutions to a projection problem.
fn filter_solution(l : @list.List[String]) -> @kernel.Constr raise EvarsolveExn {
  match l {
    Empty => raise EvsNotFound
    More(_, tail=More(_)) => raise NotUnique
    More(id, tail=Empty) => @engine.mk_var(id)
  }
}

///|
/// [project_with_effects aliases sigma t subst]
fn project_with_effects(
  t : Alias,
  subst : ESubst,
) -> @kernel.Constr raise EvarsolveExn {
  let indices = match subst.eindex.get(t) {
    Some(s) => s
    None => raise EvsNotFound
  }
  fn is_projectable(
    accu : @list.List[String],
    i : Int32,
  ) -> @list.List[String] {
    let idcl = match subst.ealias.get(i) {
      Some(l) => l
      None => abort("Evarsolve.project_with_effects")
    }
    accu.prepend(assoc_up_to_alias(t, idcl))
  }

  filter_solution(indices.fold(init=@list.List([]), is_projectable))
}

///|
/// A memoised [types Lazy.t].
priv struct EvsLazy {
  mut value : @kernel.Constr?
  thunk : () -> @kernel.Constr raise
}

///|
fn EvsLazy::force(self : EvsLazy) -> @kernel.Constr raise {
  match self.value {
    Some(v) => v
    None => {
      let v = (self.thunk)()
      self.value = Some(v)
      v
    }
  }
}

///|
/// [do_projection_effects unify flags define_fun env ty evd p]: in case the
/// solution to a projection problem requires the instantiation of
/// subsidiary evars, performs them; it also tries to instantiate the type
/// of those subsidiary evars if their type is an evar too.
fn do_projection_effects(
  unify : Unifier,
  flags : UnifyFlags,
  define_fun : DefineFun,
  env : @kernel.Env,
  ty : EvsLazy,
  evd : @engine.EvarMap,
  p : EvarProjection,
) -> @engine.EvarMap raise {
  match p {
    ProjectVar => evd
    ProjectEvar((evk, argsv), evi, id, p) => {
      let evd = check_evar_instance(
        unify,
        flags,
        env,
        evd,
        evk,
        @engine.mk_var(id),
      )
      let evd = evd.define_(evk, @engine.mk_var(id))
      // TODO: simplify constraints involving evk
      let evd = do_projection_effects(unify, flags, define_fun, env, ty, evd, p)
      let ty = whd_all(env, evd, ty.force())
      if !@engine.is_sort_e(evd, ty) {
        // Don't try to instantiate if a sort because if evar_concl is an
        // evar it may commit to a univ level which is not the right one
        // (however, regarding coercions, because t is obtained by unif, we
        // know that no coercion can be inserted)
        let ty2 = @engine.instantiate_evar_array(
          evd,
          evi,
          @engine.evar_concl(evi),
          argsv,
        )
        if @engine.is_evar(evd, ty2) {
          let ev = @engine.dest_evar(evd, ty2) catch {
            _ => abort("Evarsolve.do_projection_effects")
          }
          define_fun(env, evd, Some(false), ev, ty)
        } else {
          evd
        }
      } else {
        evd
      }
    }
  }
}

///|
/// [projectibility_kind]
priv enum ProjectibilityKind {
  NoUniqueProjection
  UniqueProjection(@kernel.Constr)
}

///|
/// [projectibility_status]
priv enum ProjectibilityStatus {
  CannotInvert
  Invertible(ProjectibilityKind)
}

///|
/// [invert_arg_from_subst evd aliases k0 subst c]: tries to return
/// φ(x1..xn) such that equation φ(u1..un) = c is valid (see the OCaml
/// comment).
fn invert_arg_from_subst(
  evd : @engine.EvarMap,
  aliases : Aliases,
  k0 : Int32,
  subst_in_env_extended_with_k_binders : ESubst,
  c_in_env_extended_with_k_binders : @kernel.Constr,
) -> ProjectibilityStatus {
  fn aux(k : Int32, t : @kernel.Constr) -> @kernel.Constr raise EvarsolveExn {
    // [aux' k a] is inlined in the [Rel] / [Var] cases
    let a = match @engine.kind(evd, t) {
      Rel(i) if i > k0 + k => RelAlias(i - k)
      Var(id) => VarAlias(id)
      _ => {
        let g : (Int32) -> Int32 raise EvarsolveExn = k => k + 1
        return @engine.map_with_binders_e(evd, g, aux, k, t)
      }
    }
    project_with_effects(a, subst_in_env_extended_with_k_binders) catch {
      EvsNotFound =>
        match expand_alias_once(aliases, a) {
          None => raise EvsNotFound
          Some(c) => aux(k, c.lift_by(k).eval())
        }
      e => raise e
    }
  }

  let c = aux(0, c_in_env_extended_with_k_binders) catch {
    EvsNotFound => return CannotInvert
    NotUnique => return Invertible(NoUniqueProjection)
    _ => abort("Evarsolve.invert_arg_from_subst: unexpected exception")
  }
  Invertible(UniqueProjection(c))
}

///|
/// [invert_arg fullenv evd aliases k evk subst c]
fn invert_arg(
  fullenv : @kernel.Env,
  evd : @engine.EvarMap,
  aliases : Aliases,
  k : Int32,
  evk : Int32,
  subst_in_env_extended_with_k_binders : ESubst,
  c_in_env_extended_with_k_binders : @kernel.Constr,
) -> ProjectibilityStatus raise {
  let res = invert_arg_from_subst(
    evd, aliases, k, subst_in_env_extended_with_k_binders, c_in_env_extended_with_k_binders,
  )
  match res {
    Invertible(UniqueProjection(c)) if !noccur_evar(fullenv, evd, evk, c) =>
      CannotInvert
    _ => res
  }
}

///|
/// [extract_unique_projection]
fn extract_unique_projection(
  p : ProjectibilityStatus,
) -> @kernel.Constr raise EvarsolveExn {
  match p {
    Invertible(UniqueProjection(c)) => c
    // For instance, there are evars with non-invertible arguments and we
    // cannot arbitrarily restrict these evars before knowing if there will
    // really be used; it can also be due to some argument (typically a rel)
    // that is not inversible and that cannot be inverted either because it
    // is needed for typing the conclusion of the evar to project
    _ => raise NotEnoughInformationToInvert
  }
}

///|
/// [extract_candidates sols]
fn extract_candidates(
  sols : @list.List[(String, EvarProjection)],
) -> Update[Array[@kernel.Constr]] {
  let out = []
  for p in sols {
    match p {
      (id, ProjectVar) => out.push(@engine.mk_var(id))
      _ => return NoUpdate
    }
  }
  UpdateWith(out)
}

///|
/// [invert_invertible_arg fullenv evd aliases k (evk,argsv) args']
fn invert_invertible_arg(
  fullenv : @kernel.Env,
  evd : @engine.EvarMap,
  aliases : Aliases,
  k : Int32,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  args2 : Array[@kernel.Constr],
) -> Array[@kernel.Constr] raise {
  let (evk, argsv) = ev
  let evi = evd.find_undefined(evk)
  let subst = make_projectable_subst(
    aliases,
    evd,
    @engine.evar_filtered_context(evi),
    argsv,
  )
  args2.map(arg => {
    let p = invert_arg(fullenv, evd, aliases, k, evk, subst, arg)
    extract_unique_projection(p)
  })
}

///|
/// [set_of_evctx l]
fn set_of_evctx(
  l : @list.List[@kernel.NamedDecl],
) -> @sorted_set.SortedSet[String] {
  l.fold(init=@sorted_set.SortedSet::empty(), (s, decl) => s.insert(decl.id()))
}

///|
/// [filter_effective_candidates evd evi filter candidates]
fn filter_effective_candidates(
  evd : @engine.EvarMap,
  evi : @engine.EvarInfo,
  filter : @engine.Filter?,
  candidates : Array[@kernel.Constr],
) -> Array[@kernel.Constr] {
  match filter {
    None => candidates
    Some(filter) => {
      let ids = set_of_evctx(filter.filter_list(@engine.evar_context(evi)))
      candidates.filter(a => @engine.collect_vars(evd, a).is_subset(ids))
    }
  }
}

///|
/// [filter_candidates evd evk filter candidates_update]
fn filter_candidates(
  evd : @engine.EvarMap,
  evk : Int32,
  filter : @engine.Filter?,
  candidates_update : Update[Array[@kernel.Constr]],
) -> Update[Array[@kernel.Constr]] raise {
  let evi = evd.find_undefined(evk)
  let candidates = match candidates_update {
    NoUpdate => @engine.evar_candidates(evi)
    UpdateWith(c) => Some(c)
  }
  match candidates {
    None => NoUpdate
    Some(l) => {
      let l2 = filter_effective_candidates(evd, evi, filter, l)
      if l.length() == l2.length() && candidates_update.is_no_update() {
        NoUpdate
      } else {
        UpdateWith(l2)
      }
    }
  }
}

///|
/// [closure_of_filter ~can_drop evd evk filter]: given a filter refinement
/// for the evar [evk], restrict it so that dependencies are preserved.
fn closure_of_filter(
  can_drop~ : Bool,
  evd : @engine.EvarMap,
  evk : Int32,
  filter : @engine.Filter?,
) -> @engine.Filter? raise {
  guard filter is Some(filter) else { None }
  let evi = evd.find_undefined(evk)
  let ctxt = @engine.evar_context(evi)
  fn vars_of_kept_def(
    decl : @kernel.NamedDecl,
  ) -> @sorted_set.SortedSet[String] {
    match decl {
      NLocalAssum(_) => @sorted_set.SortedSet::empty()
      NLocalDef(_, _, b, t) =>
        @engine.collect_vars(evd, t).union(@engine.collect_vars(evd, b))
    }
  }

  // Named contexts are ordered from innermost to outermost. When keeping a
  // local definition, also keep the outer declarations mentioned by its
  // body/type, so the filtered context remains well-formed.
  let filter_l : Array[Bool] = match filter.repr() {
    None => Array::make(ctxt.length(), true)
    Some(f) => f
  }
  let ctxt_a = ctxt.to_array()
  guard filter_l.length() == ctxt_a.length() else {
    abort("Evarsolve.closure_of_filter")
  }
  let mut needed = @engine.collect_vars(evd, @engine.evar_concl(evi))
  let newfilter = []
  for i, decl in ctxt_a {
    let b = filter_l[i]
    let keep = b ||
      needed.contains(decl.id()) ||
      (match decl {
        NLocalAssum(_) => false
        NLocalDef(_, _, c, _) =>
          !(can_drop || @engine.is_rel(evd, c) || @engine.is_var(evd, c))
      })
    if keep {
      needed = needed.union(vars_of_kept_def(decl))
    }
    newfilter.push(keep)
  }
  // Now ensure that restriction is at least what it was originally.
  let newfilter = match @engine.evar_filter(evi).repr() {
    None => newfilter
    Some(oldfilter) => newfilter.mapi((i, b) => b && oldfilter[i])
  }
  let newfilter = @engine.Filter::make(newfilter)
  if newfilter.equal(@engine.evar_filter(evi)) {
    None
  } else {
    Some(newfilter)
  }
}

///|
/// [restrict_hyps ~can_drop evd evk filter candidates]: the filter is
/// assumed to be at least stronger than the original one.
fn restrict_hyps(
  can_drop~ : Bool,
  evd : @engine.EvarMap,
  evk : Int32,
  filter : @engine.Filter,
  candidates : Update[Array[@kernel.Constr]],
) -> (@engine.Filter?, Update[Array[@kernel.Constr]]) raise {
  // What to do with dependencies? (see the OCaml comment)
  let candidates = filter_candidates(evd, evk, Some(filter), candidates)
  let typablefilter = closure_of_filter(can_drop~, evd, evk, Some(filter))
  (typablefilter, candidates)
}

///|
/// [do_restrict_hyps ~can_drop evd (evk,args) filter candidates]
fn do_restrict_hyps(
  can_drop~ : Bool,
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  filter : @engine.Filter?,
  candidates : Update[Array[@kernel.Constr]],
) -> (@engine.EvarMap, (Int32, @clib.SList[@kernel.Constr])) raise {
  let (evk, _) = ev
  let (filter, candidates) = match filter {
    None => (None, candidates)
    Some(filter) => restrict_hyps(can_drop~, evd, evk, filter, candidates)
  }
  match (candidates, filter) {
    (UpdateWith([]), _) => @lib.user_err(@lib.str("Not solvable."))
    (UpdateWith([nc]), _) => {
      let evd = evd.define_(evk, nc)
      raise EvarSolvedWhileRestricting(evd, @engine.mk_evar(ev))
    }
    (NoUpdate, None) => (evd, ev)
    _ => restrict_applied_evar(evd, ev, filter, candidates)
  }
}

///|
/// [postpone_non_unique_projection env evd pbty (evk,argsv) sols rhs]:
/// postpones equation of the form ?e[?] = c (?e is assumed to have no
/// candidates).
fn postpone_non_unique_projection(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : Bool?,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  sols : @list.List[(String, EvarProjection)],
  rhs : @kernel.Constr,
) -> @engine.EvarMap raise {
  let (evk, _) = ev
  let rhs = expand_vars_in_term(env, evd, rhs)
  fn filter(a : @kernel.Constr) -> Bool {
    match @engine.kind(evd, a) {
      Rel(n) => !@engine.Vars::noccurn(evd, n, rhs)
      Var(id) =>
        @engine.local_occur_var(evd, id, rhs) || sols.any(p => p.0 == id)
      _ => true
    }
  }

  let argsv = @engine.expand_existential(evd, ev)
  let filter = restrict_upon_filter(evd, evk, c => filter(c), argsv)
  // Keep only variables that occur in rhs (see the OCaml comment about
  // the safety of this restriction)
  let filter = closure_of_filter(can_drop=false, evd, evk, filter)
  let candidates = extract_candidates(sols)
  match candidates {
    NoUpdate => {
      // We made an approximation by not expanding a local definition
      let (evd, ev) = restrict_applied_evar(evd, ev, filter, NoUpdate)
      let pb = (pbty, env, @engine.mk_evar(ev), rhs)
      add_conv_oriented_pb(pb, evd)
    }
    UpdateWith(c) => evs_restrict_evar(evd, evk, filter, UpdateWith(c))
  }
}

///|
/// [filter_compatible_candidates unify flags env evd evi args rhs c]
fn filter_compatible_candidates(
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evi : @engine.EvarInfo,
  args : @clib.SList[@kernel.Constr],
  rhs : @kernel.Constr,
  c : @kernel.Constr,
) -> Result[(@kernel.Constr, @engine.EvarMap), @kernel.Constr] raise {
  let c2 = @engine.instantiate_evar_array(evd, evi, c, args)
  match unify(flags, TermUnification, env, evd, CONV, rhs, c2) {
    Success(evd) => Ok((c, evd))
    UnifFailure(_) => Err(c2)
  }
}

///|
/// [restrict_candidates ... filter ev1 ev2]: restricts the candidates of
/// ev1, removing those not compatible with the filter, as well as those not
/// convertible to some candidate of ev2.
fn restrict_candidates(
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  filter1 : @engine.Filter?,
  ev1 : (Int32, @clib.SList[@kernel.Constr]),
  ev2 : (Int32, @clib.SList[@kernel.Constr]),
) -> Update[Array[@kernel.Constr]] raise {
  let (evk1, argsv1) = ev1
  let (evk2, argsv2) = ev2
  let evi1 = evd.find_undefined(evk1)
  let evi2 = evd.find_undefined(evk2)
  match (@engine.evar_candidates(evi1), @engine.evar_candidates(evi2)) {
    (_, None) => filter_candidates(evd, evk1, filter1, NoUpdate)
    (None, Some(_)) => raise DoesNotPreserveCandidateRestriction
    (Some(l1), Some(l2)) => {
      let l1 = filter_effective_candidates(evd, evi1, filter1, l1)
      let l1_2 = []
      for c1 in l1 {
        let c1_2 = @engine.instantiate_evar_array(evd, evi1, c1, argsv1)
        let mut found = false
        for c2 in l2 {
          match
            filter_compatible_candidates(
              unify, flags, env, evd, evi2, argsv2, c1_2, c2,
            ) {
            Ok(_) => found = true
            Err(_) => ()
          }
        }
        if found {
          l1_2.push(c1)
        }
      }
      if l1.length() == l1_2.length() {
        NoUpdate
      } else {
        UpdateWith(l1_2)
      }
    }
  }
}

///|
/// [is_constrainable_in top env evd k (evk,(fv_rels,fv_ids)) t] (see the
/// OCaml comment).
fn is_constrainable_in(
  top : Bool,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  k : Int32,
  g : (Int32, (@sorted_set.SortedSet[Int32], @sorted_set.SortedSet[String])),
  t : @kernel.Constr,
) -> Bool {
  let (evk, (fv_rels, fv_ids)) = g
  let (f, args) = @engine.decompose_app_e(evd, t)
  match @engine.kind(evd, f) {
    Construct({ ind, .. }, _) => {
      let n = inductive_nparams(env, ind)
      if n > args.length() {
        true // We don't try to be more clever
      } else {
        let params = args[0:n]
        params.iter().all(p => is_constrainable_in(false, env, evd, k, g, p))
      }
    }
    Ind(_) =>
      args.iter().all(a => is_constrainable_in(false, env, evd, k, g, a))
    Prod(_, t1, t2) =>
      is_constrainable_in(false, env, evd, k, g, t1) &&
      is_constrainable_in(false, env, evd, k, g, t2)
    Evar(evk2, args2) =>
      // If ev' needed, one may also try to restrict it
      top ||
      !(evk2 == evk ||
      @engine.occur_evar(evd, evk, @engine.existential_type(evd, (evk2, args2))))
    Var(id) => fv_ids.contains(id)
    Rel(n) => n <= k || fv_rels.contains(n)
    Sort(_) => true
    _ => true // We don't try to be more clever
  }
}

///|
/// [has_constrainable_free_vars env evd aliases force k ev (fv_rels,fv_ids,
/// let_rels,let_ids) t]
fn has_constrainable_free_vars(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  aliases : Aliases,
  force : Bool,
  k : Int32,
  ev : Int32,
  fvs : (
    @sorted_set.SortedSet[Int32],
    @sorted_set.SortedSet[String],
    @sorted_set.SortedSet[Int32],
    @sorted_set.SortedSet[String],
  ),
  t : @kernel.Constr,
) -> Bool raise {
  let (fv_rels, fv_ids, let_rels, let_ids) = fvs
  match to_alias(evd, t) {
    Some(t) => {
      let (expanded, _, _) = expansion_of_var(evd, aliases, t)
      if expanded {
        // t is a local definition, we keep it only if appears in the list
        // of let-in variables effectively occurring on the right-hand side,
        // which is the only reason to keep it when inverting arguments
        match t {
          VarAlias(id) => let_ids.contains(id)
          RelAlias(n) => let_rels.contains(n)
        }
      } else {
        match t {
          VarAlias(id) => fv_ids.contains(id)
          RelAlias(n) => n <= k || fv_rels.contains(n)
        }
      }
    }
    // t is an instance for a proper variable; we filter it along the free
    // variables allowed to occur
    None =>
      (!force || noccur_evar(env, evd, ev, t)) &&
      is_constrainable_in(true, env, evd, k, (ev, (fv_rels, fv_ids)), t)
  }
}

///|
/// [project_evar_on_evar force unify flags env evd aliases k2 pbty ev1
/// ev2]: try to project evk1[argsv1] on evk2[argsv2], if [ev1] is a pattern
/// on the common domain of definition.
fn project_evar_on_evar(
  force : Bool,
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  aliases : Aliases,
  k2 : Int32,
  pbty : Bool?,
  ev1 : (Int32, @clib.SList[@kernel.Constr]),
  ev2 : (Int32, @clib.SList[@kernel.Constr]),
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (evk1, argsv1) = ev1
  let (evk2, argsv2) = ev2
  if pbty is None &&
    argsv2.is_default() &&
    // This ensures that the named context of [evk2] is a permutation of the
    // one from [env]. In particular its filter must be trivial.
    argsv2.length() == env.named_context_val().length() &&
    argsv1.skip_for_all(arg => {
      noccur_evar(env, evd, evk2, arg) && @engine.Vars::closed0(evd, arg)
    }) &&
    @engine.evar_candidates(evd.find_undefined(evk2)) is None {
    return (evd, @engine.mk_evar(ev1))
  }
  // Apply filtering on ev1 so that fvs(ev1) are in fvs(ev2).
  let fvs2 = free_vars_and_rels_up_alias_expansion(
    env,
    evd,
    aliases,
    @engine.mk_evar(ev2),
  )
  let argsv1 = @engine.expand_existential(evd, ev1)
  let filter1 = restrict_upon_filter(
    evd,
    evk1,
    a => {
      has_constrainable_free_vars(env, evd, aliases, force, k2, evk2, fvs2, a)
    },
    argsv1,
  )
  let candidates1 = restrict_candidates(
    unify, flags, env, evd, filter1, ev1, ev2,
  ) catch {
    DoesNotPreserveCandidateRestriction => {
      let (evd, ev1_2) = do_restrict_hyps(
        can_drop=force,
        evd,
        ev1,
        filter1,
        NoUpdate,
      )
      raise CannotProject(evd, ev1_2)
    }
    e => raise e
  }
  let (evd, ev1_2) = do_restrict_hyps(
    can_drop=force,
    evd,
    ev1,
    filter1,
    candidates1,
  ) catch {
    EvarSolvedWhileRestricting(evd, ev1) => raise EvarSolvedOnTheFly(evd, ev1)
    e => raise e
  }
  let (evk1_2, _) = ev1_2
  // Only try pruning on variable substitutions, postpone otherwise.
  // Rules out non-linear instances.
  if pbty is None &&
    is_unification_pattern_pure_evar(env, evd, ev2, @engine.mk_evar(ev1)) {
    let args1 = @engine.expand_existential(evd, ev1_2)
    let inv = invert_invertible_arg(env, evd, aliases, k2, ev2, args1) catch {
      NotEnoughInformationToInvert => raise CannotProject(evd, ev1_2)
      e => raise e
    }
    (evd, @engine.mk_levar(evd, evk1_2, inv))
  } else {
    raise CannotProject(evd, ev1_2)
  }
}

///|
/// [update_evar_info ev1 ev2 evd]: we update the source of obligation evars
/// during evar-evar unifications.
fn update_evar_info(
  ev1 : Int32,
  ev2 : Int32,
  evd : @engine.EvarMap,
) -> @engine.EvarMap raise {
  let evi1 = evd.find(ev1)
  let (loc, evs1) = @engine.evar_source(evi1)
  evd.update_source(ev2, (loc, evs1))
}

///|
/// [solve_evar_evar_l2r force f unify flags env evd aliases pbty ev1 ev2]
fn solve_evar_evar_l2r(
  force : Bool,
  f : DefineFun,
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  aliases : Aliases,
  pbty : Bool?,
  ev1 : (Int32, @clib.SList[@kernel.Constr]),
  ev2 : (Int32, @clib.SList[@kernel.Constr]),
) -> @engine.EvarMap raise {
  let (evk2, _) = ev2
  try {
    let (evd, body) = project_evar_on_evar(
      force, unify, flags, env, evd, aliases, 0, pbty, ev1, ev2,
    )
    let evd = if evd.is_obligation_evar(evk2) {
      let evk = @engine.dest_evar(evd, body)
      update_evar_info(evk2, evk.0, evd)
    } else {
      evd
    }
    define_and_check_evar_instance(
      // [c] is the evar built above: [DestKO] cannot be raised
      (evd, evk, c) => {
        evd.define_with_evar(evk, c) catch {
          _ => abort("unreachable")
        }
      },
      unify,
      flags,
      env,
      evd,
      evk2,
      body,
    )
  } catch {
    EvarSolvedOnTheFly(evd, c) => f(env, evd, pbty, ev2, c)
    e => raise e
  }
}

///|
/// [opp_problem]
fn opp_problem(p : Bool?) -> Bool? {
  match p {
    None => None
    Some(b) => Some(!b)
  }
}

///|
/// [preferred_orientation evd evk1 evk2]
fn preferred_orientation(
  evd : @engine.EvarMap,
  evk1 : Int32,
  evk2 : Int32,
) -> Bool {
  if evd.is_obligation_evar(evk1) {
    true
  } else if evd.is_obligation_evar(evk2) {
    false
  } else {
    true
  }
}

///|
/// [solve_evar_evar_aux force f unify flags env evd pbty ev1 ev2]
fn solve_evar_evar_aux(
  force : Bool,
  f : DefineFun,
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : Bool?,
  ev1 : (Int32, @clib.SList[@kernel.Constr]),
  ev2 : (Int32, @clib.SList[@kernel.Constr]),
) -> @engine.EvarMap raise {
  let (evk1, _) = ev1
  let (evk2, _) = ev2
  let aliases = make_alias_map(env, evd)
  let allowed_ev1 = is_evar_allowed(flags, evd, evk1)
  let allowed_ev2 = is_evar_allowed(flags, evd, evk2)
  if preferred_orientation(evd, evk1, evk2) {
    try {
      if allowed_ev1 {
        solve_evar_evar_l2r(
          force,
          f,
          unify,
          flags,
          env,
          evd,
          aliases,
          opp_problem(pbty),
          ev2,
          ev1,
        )
      } else {
        raise CannotProject(evd, ev2)
      }
    } catch {
      CannotProject(evd, ev2) =>
        try {
          if allowed_ev2 {
            solve_evar_evar_l2r(
              force, f, unify, flags, env, evd, aliases, pbty, ev1, ev2,
            )
          } else {
            raise CannotProject(evd, ev1)
          }
        } catch {
          CannotProject(evd, ev1) =>
            add_conv_oriented_pb(
              tail=true,
              (pbty, env, @engine.mk_evar(ev1), @engine.mk_evar(ev2)),
              evd,
            )
          e => raise e
        }
      e => raise e
    }
  } else {
    try {
      if allowed_ev2 {
        solve_evar_evar_l2r(
          force, f, unify, flags, env, evd, aliases, pbty, ev1, ev2,
        )
      } else {
        raise CannotProject(evd, ev1)
      }
    } catch {
      CannotProject(evd, ev1) =>
        try {
          if allowed_ev1 {
            solve_evar_evar_l2r(
              force,
              f,
              unify,
              flags,
              env,
              evd,
              aliases,
              opp_problem(pbty),
              ev2,
              ev1,
            )
          } else {
            raise CannotProject(evd, ev2)
          }
        } catch {
          CannotProject(evd, ev2) =>
            add_conv_oriented_pb(
              tail=true,
              (pbty, env, @engine.mk_evar(ev1), @engine.mk_evar(ev2)),
              evd,
            )
          e => raise e
        }
      e => raise e
    }
  }
}

///|
/// [solve_evar_evar ?force f unify flags env evd pbty ev1 ev2]: the two
/// evars are expected to be in inferably convertible types; if not, an
/// exception [IllTypedInstance] is raised. Precondition: evk1 is not
/// frozen.
pub fn solve_evar_evar(
  force~ : Bool = false,
  f : (
    @kernel.Env,
    @engine.EvarMap,
    Bool?,
    (Int32, @clib.SList[@kernel.Constr]),
    @kernel.Constr,
  ) -> @engine.EvarMap raise,
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : Bool?,
  ev1 : (Int32, @clib.SList[@kernel.Constr]),
  ev2 : (Int32, @clib.SList[@kernel.Constr]),
) -> @engine.EvarMap raise {
  let (evk1, _) = ev1
  let (evk2, _) = ev2
  let pbty = if force { None } else { pbty }
  let evi = evd.find_undefined(evk1)
  let evd = try {
    // ?X : Π Δ. Type i = ?Y : Π Δ'. Type j.
    // The body of ?X and ?Y just has to be of type Π Δ. Type k for some
    // k <= i, j.
    let evienv = @engine.evar_env(env, evi)
    let (ctx1, i) = dest_arity(evienv, evd, @engine.evar_concl(evi))
    let evi2 = evd.find_undefined(evk2)
    let evi2env = @engine.evar_env(env, evi2)
    let (ctx2, j) = dest_arity(evi2env, evd, @engine.evar_concl(evi2))
    if physical_equal(i, j) || evd.check_eq(i, j) {
      // Shortcut, i = j
      evd
    } else if evd.check_leq(i, j) {
      let t2 = @engine.it_mk_prod_or_letin_e(@engine.mk_sort(i), ctx2)
      evd.downcast_(evk2, t2)
    } else if evd.check_leq(j, i) {
      let t1 = @engine.it_mk_prod_or_letin_e(@engine.mk_sort(j), ctx1)
      evd.downcast_(evk1, t1)
    } else {
      let (evd, k) = evd.new_sort_variable(@engine.univ_flexible_alg)
      let t1 = @engine.it_mk_prod_or_letin_e(@engine.mk_sort(k), ctx1)
      let t2 = @engine.it_mk_prod_or_letin_e(@engine.mk_sort(k), ctx2)
      let evd = evd.set_leq_sort(k, i).set_leq_sort(k, j)
      evd.downcast_(evk1, t1).downcast_(evk2, t2)
    }
  } catch {
    @kernel.NotArity => evd
    e => raise e
  }
  solve_evar_evar_aux(force, f, unify, flags, env, evd, pbty, ev1, ev2)
}

///|
/// [solve_refl ?can_drop unify flags env evd pbty evk argsv1 argsv2]: solve
/// pbs ?e[t1..tn] = ?e[u1..un] which arise often in fixpoint definitions.
/// We try to unify the ti with the ui pairwise. The pairs that don't unify
/// are discarded (i.e. ?e is redefined so that it does not depend on these
/// args).
pub fn solve_refl(
  can_drop~ : Bool = false,
  unify : ConversionCheck,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : Bool?,
  evk : Int32,
  argsv1 : @clib.SList[@kernel.Constr],
  argsv2 : @clib.SList[@kernel.Constr],
) -> @engine.EvarMap raise {
  let evdref : Ref[@engine.EvarMap] = { val: evd, }
  fn eq_constr(c1 : @kernel.Constr, c2 : @kernel.Constr) -> Bool raise {
    match @engine.eq_constr_universes(env, evdref.val, c1, c2) {
      None => false
      Some(cstr) =>
        try {
          evdref.val = evdref.val.add_constraints(cstr)
          true
        } catch {
          @engine.UniversesDiffer => false
          e => raise e
        }
    }
  }

  let argsv1e = @engine.expand_existential(evdref.val, (evk, argsv1))
  let argsv2e = @engine.expand_existential(evdref.val, (evk, argsv2))
  let all_eq = argsv1e.length() == argsv2e.length() &&
    ({
      let mut ok = true
      for i in 0..<argsv1e.length() {
        if !eq_constr(argsv1e[i], argsv2e[i]) {
          ok = false
          break
        }
      }
      ok
    })
  if all_eq {
    return evdref.val
  }
  // Filter and restrict if needed
  let args = argsv1e.mapi((i, a1) => (a1, argsv2e[i]))
  let untypedfilter = restrict_upon_filter(
    evd,
    evk,
    (p : (@kernel.Constr, @kernel.Constr)) => {
      unify(flags, TermUnification, env, evd, CONV, p.0, p.1)
    },
    args,
  )
  let candidates = filter_candidates(evd, evk, untypedfilter, NoUpdate)
  let filter = closure_of_filter(can_drop=false, evd, evk, untypedfilter)
  let (evd2, ev1) = restrict_applied_evar(
    evd,
    (evk, argsv1),
    filter,
    candidates,
  )
  let allowed = is_evar_allowed(flags, evd, evk)
  if ev1.0 == evk && (!allowed || can_drop) {
    // No refinement needed
    evd2
    // either progress, or not allowed to drop, e.g. to preserve possibly
    // informative equations such as ?e[x:=?y]=?e[x:=?y'] where we don't
    // know if e can depend on x until ?y is not resolved, or, conversely,
    // we don't know if ?y has to be unified with ?y, until e is resolved
  } else if !allowed {
    // We cannot prune a frozen evar
    add_conv_oriented_pb(
      (
        pbty,
        env,
        @engine.mk_evar((evk, argsv1)),
        @engine.mk_evar((evk, argsv2)),
      ),
      evd,
    )
  } else {
    let argsv2 = restrict_instance(evd2, evk, filter, argsv2)
    let ev2 = (ev1.0, argsv2)
    // Leave a unification problem
    add_conv_oriented_pb(
      (pbty, env, @engine.mk_evar(ev1), @engine.mk_evar(ev2)),
      evd2,
    )
  }
}

///|
/// [solve_candidates unify flags env evd (evk,argsv) rhs]: if the evar can
/// be instantiated by a finite set of candidates known in advance, we
/// check which of them apply.
fn solve_candidates(
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  rhs : @kernel.Constr,
) -> @engine.EvarMap raise {
  let (evk, argsv) = ev
  let evi = evd.find_undefined(evk)
  match @engine.evar_candidates(evi) {
    None => raise NoCandidates
    Some(l) => {
      // [aux l] (right to left, as the OCaml recursion)
      let compatl : Array[(@kernel.Constr, @engine.EvarMap)] = []
      let disjointl : Array[@kernel.Constr] = []
      for i = l.length() - 1; i >= 0; i = i - 1 {
        let c = l[i]
        if @engine.occur_evar(evd, evk, c) {
          disjointl.push(@engine.instantiate_evar_array(evd, evi, c, argsv))
        } else {
          match
            filter_compatible_candidates(
              unify, flags, env, evd, evi, argsv, rhs, c,
            ) {
            Ok(c) => compatl.push(c)
            Err(c) => disjointl.push(c)
          }
        }
      }
      compatl.rev_in_place()
      disjointl.rev_in_place()
      match (compatl, disjointl) {
        ([], [c, ..]) => raise IncompatibleCandidates(c)
        ([(c, evd)], _) =>
          // solve_candidates might have been called recursively in the mean
          // time and the evar been solved by the filtering process
          if evd.is_undefined(evk) {
            let evd = check_evar_instance(unify, flags, env, evd, evk, c)
            evd.define_(evk, c)
          } else {
            evd
          }
        // At least one discarded candidate
        (l, [_, ..]) => {
          let candidates = l.map(p => p.0)
          evs_restrict_evar(evd, evk, None, UpdateWith(candidates))
        }
        (_, []) => evd
      }
    }
  }
}

///|
/// [occur_evar_upto_types sigma n c]
fn occur_evar_upto_types(
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> Bool {
  let seen : Ref[@sorted_set.SortedSet[Int32]] = {
    val: @sorted_set.SortedSet::empty(),
  }
  fn occur_rec(c : @kernel.Constr) -> Unit raise EvarsolveExn {
    match @engine.kind(sigma, c) {
      Evar(sp, _) if sp == n => raise EvsOccur
      Evar(sp, args) =>
        if seen.val.contains(sp) {
          args.skip_iter(occur_rec)
        } else {
          seen.val = seen.val.insert(sp)
          occur_rec(@engine.existential_type(sigma, (sp, args)))
        }
      // (not in upstream: deep applications by a loop)
      App(_) =>
        @kernel.fold_app_spine(
          c => @engine.kind(sigma, c),
          (_, c) => occur_rec(c),
          (),
          c,
        )
      _ => @engine.iter_e(sigma, occur_rec, c)
    }
  }

  occur_rec(c) catch {
    EvsOccur => return true
    _ => abort("Evarsolve.occur_evar_upto_types: unexpected exception")
  }
  false
}

///|
/// [instantiate_evar unify flags env evd evk body]: defines the evar [evk]
/// with [body], checking that the type of [body] is unifiable with [evk]'s
/// declared type first. Raises [IllTypedInstance] if the types are not
/// inferably convertible.
pub fn instantiate_evar(
  unify : Unifier,
  flags : UnifyFlags,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evk : Int32,
  body : @kernel.Constr,
) -> @engine.EvarMap raise {
  // Check instance freezing the evar to be defined, as checking could
  // involve the same evar definition problem again otherwise
  let allowed_evars = flags.allowed_evars.remove(evk)
  let flags = { ..flags, allowed_evars, }
  let evd2 = check_evar_instance(unify, flags, env, evd, evk, body)
  evd2.define_(evk, body)
}

///|
/// [project_variable unify flags define_fun ~progress ~choose env sigma
/// aliases subst ev t]: Evar/Var problem: unifiable iff variable
/// projectable from ev subst.
fn project_variable(
  unify : Unifier,
  flags : UnifyFlags,
  define_fun : DefineFun,
  progress~ : Bool,
  choose~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  aliases : Aliases,
  subst : ESubst,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  t : Alias,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (evk, _) = ev
  try {
    let sols = find_projectable_vars(aliases, sigma, t, subst)
    let (c, p) = match sols {
      Empty => raise EvsNotFound
      More((id, p), tail=Empty) => (@engine.mk_var(id), p)
      More((id, p), ..) =>
        if choose {
          (@engine.mk_var(id), p)
        } else {
          raise NotUniqueInType(sols)
        }
    }
    let ty : EvsLazy = {
      value: None,
      thunk: () => get_type_of(env, sigma, of_alias(t)),
    }
    let sigma = do_projection_effects(
      unify, flags, define_fun, env, ty, sigma, p,
    )
    (sigma, c)
  } catch {
    EvsNotFound => raise NotInvertibleUsingOurAlgorithm(of_alias(t))
    NotUniqueInType(sols) => {
      if !progress {
        raise NotEnoughInformationToProgress(sols)
      }
      // No unique projection but still restrict to where it is possible
      // materializing is necessary, but is restricting useful?
      let t2 = of_alias(t)
      let ty = get_type_of(env, sigma, t2)
      let (sigma, evar, ev2) = materialize_evar(
        define_fun, env, sigma, 0, ev, ty,
      )
      let (evk2, argsv2) = ev2
      let ts = expansions_of_var(aliases, t)
      let test_ = (c : @kernel.Constr) => {
        @engine.is_evar(sigma, c) || ts.any(a => is_alias(sigma, c, a))
      }
      let argsv2e = @engine.expand_existential(sigma, (evk, argsv2))
      let filter = restrict_upon_filter(sigma, evk, c => test_(c), argsv2e)
      let filter = closure_of_filter(can_drop=choose, sigma, evk2, filter)
      let candidates = extract_candidates(sols)
      let sigma = match candidates {
        NoUpdate => {
          let (sigma, ev3) = restrict_applied_evar(sigma, ev2, filter, NoUpdate)
          add_conv_oriented_pb(
            tail=false,
            (None, env, @engine.mk_evar(ev3), t2),
            sigma,
          )
        }
        UpdateWith(_) => evs_restrict_evar(sigma, evk2, filter, candidates)
      }
      (sigma, evar)
    }
    e => raise e
  }
}

///|
/// The context shared by [imitate] / [imitate_rec] of
/// [invert_definition].
priv struct InvertCtx {
  unify : Unifier
  flags : UnifyFlags
  choose : Bool
  imitate_defs : Bool
  env : @kernel.Env
  ev : (Int32, @clib.SList[@kernel.Constr])
  rhs : @kernel.Constr
  aliases : Aliases
  subst : ESubst
  cstr_subst : @sorted_map.SortedMap[
    @kernel.Constructor,
    @list.List[(Array[@kernel.Constr], String)],
  ]
  sigma0 : @engine.EvarMap
}

///|
fn InvertCtx::define_fun(self : InvertCtx) -> DefineFun {
  (env, sigma, pbty, ev, t) => {
    evar_define(
      self.unify,
      self.flags,
      choose=self.choose,
      env,
      sigma,
      pbty,
      ev,
      t,
    )
  }
}

///|
fn InvertCtx::project_variable(
  self : InvertCtx,
  progress~ : Bool,
  sigma : @engine.EvarMap,
  t : Alias,
) -> ((Bool, @engine.EvarMap), @kernel.Constr) raise {
  let (sigma, ans) = project_variable(
    self.unify,
    self.flags,
    self.define_fun(),
    progress~,
    choose=self.choose,
    self.env,
    sigma,
    self.aliases,
    self.subst,
    self.ev,
    t,
  )
  ((progress, sigma), ans)
}

///|
/// [imitate (env', k) (progress, sigma) t] of [invert_definition]
fn invert_imitate(
  ctx : InvertCtx,
  envk : (@kernel.Env, Int32),
  ps : (Bool, @engine.EvarMap),
  t : @kernel.Constr,
) -> ((Bool, @engine.EvarMap), @kernel.Constr) raise {
  let (env2, k) = envk
  let (progress, sigma) = ps
  let (evk, argsv) = ctx.ev
  match @engine.kind(sigma, t) {
    Rel(i) if i > k =>
      match env2.lookup_rel(i) {
        LocalAssum(_) => ctx.project_variable(progress~, sigma, RelAlias(i - k))
        LocalDef(_, b, _) =>
          ctx.project_variable(progress~, sigma, RelAlias(i - k)) catch {
            NotInvertibleUsingOurAlgorithm(_) if ctx.imitate_defs =>
              invert_imitate(
                ctx,
                envk,
                (progress, sigma),
                @engine.Vars::lift(i, b),
              )
            e => raise e
          }
      }
    Var(id) =>
      match env2.lookup_named(id) {
        None => raise @clib.NotFound
        Some(NLocalAssum(_)) =>
          ctx.project_variable(progress~, sigma, VarAlias(id))
        Some(NLocalDef(_, _, b, _)) =>
          ctx.project_variable(progress~, sigma, VarAlias(id)) catch {
            NotInvertibleUsingOurAlgorithm(_) if ctx.imitate_defs =>
              invert_imitate(ctx, envk, (progress, sigma), b)
            e => raise e
          }
      }
    LetIn(_, b, _, c) =>
      invert_imitate(ctx, envk, (progress, sigma), @engine.Vars::subst1(b, c))
    Evar(evk2, args2) => {
      let ev2 = (evk2, args2)
      if evk == evk2 {
        raise OccurCheckIn(ctx.sigma0, ctx.rhs)
      }
      // At this point, we imitated a context say, C[ ], and virtually
      // instantiated ?evk@{x₁..xn} with C[?evk''@{x₁..xn,y₁..yk}] for
      // y₁..yk the spine of variables of C[ ], now facing the equation
      // env, y₁...yk |- ?evk'@{args'} =?= ?evk''@{args,y1:=y1..yk:=yk}.
      // (see the OCaml comment for the strategy)
      let aliases = lift_aliases(k, ctx.aliases)
      let ev = normalize_evar(
        sigma,
        (evk, argsv.skip_map(c => @engine.Vars::lift(k, c))),
      )
      try {
        let (sigma, body) = project_evar_on_evar(
          false,
          ctx.unify,
          ctx.flags,
          env2,
          sigma,
          aliases,
          k,
          None,
          ev2,
          ev,
        )
        ((progress, sigma), body)
      } catch {
        EvarSolvedOnTheFly(sigma, t) =>
          invert_imitate(ctx, envk, (progress, sigma), t)
        CannotProject(sigma, ev2) => {
          if !progress {
            raise NotEnoughInformationEvarEvar(t)
          }
          // We could not invert args' in terms of args, so we now make
          // ?evk'' real
          let ty = get_type_of(env2, sigma, t)
          let (sigma, evar2, ev3) = materialize_evar(
            ctx.define_fun(),
            env2,
            sigma,
            k,
            // the unlifted ev of the context: OCaml's lifted [ev] is local to
            // the try block
            ctx.ev,
            ty,
          )
          // materialize_evar may instantiate ev' by another evar; adjust it
          let ev2 = normalize_evar(sigma, ev2)
          let (evk2, _) = ev2
          let sigma = try {
            // Try now to invert args in terms of args'
            if !is_evar_allowed(ctx.flags, sigma, evk2) {
              raise CannotProject(sigma, ev3)
            }
            let (sigma, body) = project_evar_on_evar(
              false,
              ctx.unify,
              ctx.flags,
              env2,
              sigma,
              aliases,
              0,
              None,
              ev3,
              ev2,
            )
            define_and_check_evar_instance(
              (evd, evk, c) => evd.define_(evk, c),
              ctx.unify,
              ctx.flags,
              env2,
              sigma,
              evk2,
              body,
            )
          } catch {
            EvarSolvedOnTheFly(_) => abort("Evarsolve.invert_definition") // ev has no candidates
            // ... or postpone the problem
            CannotProject(sigma, ev3) =>
              add_conv_oriented_pb(
                (None, env2, @engine.mk_evar(ev3), @engine.mk_evar(ev2)),
                sigma,
              )
            e => raise e
          }
          ((progress, sigma), evar2)
        }
        e => raise e
      }
    }
    App(f, _) if @engine.is_lambda(sigma, f) =>
      invert_imitate_rec(ctx, progress=true, envk, sigma, t) catch {
        e if @lib.CErrors::noncritical(e) =>
          invert_imitate(ctx, envk, (progress, sigma), whd_beta(env2, sigma, t))
        e => raise e
      }
    _ => {
      let found = {
        let (c, args) = @engine.decompose_app_e(sigma, t)
        match @engine.kind(sigma, c) {
          Construct(cstr, _) if @engine.Vars::noccur_between(sigma, 1, k, t) =>
            // This is common case when inferring the return clause of match
            // (currently rudimentary: we do not treat the case of multiple
            // possible inversions; we do not treat overlap with a possible
            // alternative inversion of the subterms of the constructor, etc)
            match
              find_projectable_constructor(
                ctx.env,
                ctx.sigma0, // XXX why sigma0 here?
                cstr,
                k,
                args,
                ctx.cstr_subst,
              ) {
              More(_) as l => Some(l.map(@engine.mk_var))
              _ => None
            }
          _ => None
        }
      }
      match found {
        Some(l) => {
          let ty = get_type_of(env2, sigma, t)
          let (sigma, candidates) = try {
            let ((progress, sigma), t) = invert_imitate_rec(
              ctx,
              progress=true,
              envk,
              sigma,
              t,
            )
            guard progress else { abort("Evarsolve.invert_definition") }
            // Less dependent solutions come last
            (sigma, l.concat(@list.List([t])))
          } catch {
            e if @lib.CErrors::noncritical(e) => (sigma, l)
            e => raise e
          }
          match candidates {
            More(x, tail=Empty) => ((true, sigma), x)
            _ => {
              let (sigma, evar2, ev2) = materialize_evar(
                ctx.define_fun(),
                env2,
                sigma,
                k,
                ctx.ev,
                ty,
              )
              let sigma = evs_restrict_evar(
                sigma,
                ev2.0,
                None,
                UpdateWith(candidates.to_array()),
              )
              ((true, sigma), evar2)
            }
          }
        }
        // Evar/Rigid problem (or assimilated if not normal): we "imitate"
        None => invert_imitate_rec(ctx, progress=true, envk, sigma, t)
      }
    }
  }
}

///|
/// [imitate_rec ~progress envk sigma c] of [invert_definition]
fn invert_imitate_rec(
  ctx : InvertCtx,
  progress~ : Bool,
  envk : (@kernel.Env, Int32),
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((Bool, @engine.EvarMap), @kernel.Constr) raise {
  let g : (@kernel.RelDecl, (@kernel.Env, Int32)) -> (@kernel.Env, Int32) raise = (
    d,
    envk,
  ) => (envk.0.push_rel(d), envk.1 + 1)
  @engine.fold_map_constr_with_full_binders(
    envk.0,
    sigma,
    g,
    (envk, ps, c) => invert_imitate(ctx, envk, ps, c),
    envk,
    (progress, sigma),
    c,
  )
}

///|
/// [invert_definition unify flags choose imitate_defs env evd pbty ev rhs]
/// (see the OCaml comment: instantiate the evar assuming the body won't
/// depend on arguments that are not Rels or Vars, or appearing several
/// times).
fn invert_definition(
  unify : Unifier,
  flags : UnifyFlags,
  choose : Bool,
  imitate_defs : Bool,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : Bool?,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  rhs : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  ignore(pbty)
  let (evk, argsv) = ev
  let evi = evd.find_undefined(evk)
  let sign = @engine.evar_filtered_context(evi)
  let rhs = whd_beta(env, evd, rhs) // heuristic
  let fast = {
    let mut names : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
    let mut ctxt = sign
    let mut s = argsv
    let mut is_id_subst = true
    while true {
      match (ctxt, s.view()) {
        (More(decl, tail=ctxt2), Some((c, s2))) => {
          let id = decl.id()
          names = names.insert(id)
          let ok = match c {
            None => true
            Some(c) => @engine.is_var_id_e(evd, id, c)
          }
          if !ok {
            is_id_subst = false
            break
          }
          ctxt = ctxt2
          s = s2
        }
        (Empty, None) => break
        _ => {
          is_id_subst = false
          break
        }
      }
    }
    is_id_subst &&
    @engine.Vars::closed0(evd, rhs) &&
    @engine.collect_vars(evd, rhs).is_subset(names)
  }
  if fast {
    return (evd, @engine.nf_evar(evd, rhs)) // FIXME?
  }
  let aliases = make_alias_map(env, evd)
  let subst = make_projectable_subst(aliases, evd, sign, argsv)
  let cstr_subst = make_constructor_subst(evd, sign, argsv)
  let ctx : InvertCtx = {
    unify,
    flags,
    choose,
    imitate_defs,
    env,
    ev,
    rhs,
    aliases,
    subst,
    cstr_subst,
    sigma0: evd,
  }
  let ((progress, sigma), t2) = invert_imitate(ctx, (env, 0), (false, evd), rhs)
  if progress {
    let sigma = recheck_type(env, sigma, evi, t2)
    (sigma, t2)
  } else {
    (sigma, t2)
  }
}

///|
/// [evar_define unify flags ?choose ?imitate_defs env evd pbty ev rhs]:
/// try to instantiate [ev] with [rhs] (typed in [env]), possibly solving
/// related unification problems, possibly leaving open some problems that
/// cannot be solved in a unique way (except if choose is true); fails if
/// the instance is not valid for the given [ev]. If [ev] and [rhs] have non
/// inferably convertible types, [IllTypedInstance] is raised. [ev] is
/// assumed not to be frozen.
pub fn evar_define(
  unify : Unifier,
  flags : UnifyFlags,
  choose~ : Bool = false,
  imitate_defs~ : Bool = true,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pbty : Bool?,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  rhs : @kernel.Constr,
) -> @engine.EvarMap raise {
  let (evk, argsv) = ev
  match @engine.kind(evd, rhs) {
    Evar(evk2, argsv2) if is_evar_allowed(flags, evd, evk2) =>
      if evk == evk2 {
        solve_refl(
          can_drop=choose,
          test_success(unify),
          flags,
          env,
          evd,
          pbty,
          evk,
          argsv,
          argsv2,
        )
      } else {
        solve_evar_evar(
          force=choose,
          (env, evd, pbty, ev, t) => {
            evar_define(unify, flags, env, evd, pbty, ev, t)
          },
          unify,
          flags,
          env,
          evd,
          pbty,
          ev,
          (evk2, argsv2),
        )
      }
    _ =>
      solve_candidates(unify, flags, env, evd, ev, rhs) catch {
        NoCandidates =>
          try {
            let (evd2, body) = invert_definition(
              unify, flags, choose, imitate_defs, env, evd, pbty, ev, rhs,
            )
            if @engine.occur_meta(evd2, body) {
              raise MetaOccurInBodyInternal
            }
            // invert_definition may have instantiate some evars of rhs with
            // evk so we recheck acyclicity
            if occur_evar_upto_types(evd2, evk, body) {
              raise OccurCheckIn(evd2, rhs)
            }
            if evd2.is_defined(evk) {
              add_conv_oriented_pb((pbty, env, @engine.mk_evar(ev), rhs), evd2)
            } else {
              // needed only if an inferred type
              let (evd2, body) = refresh_universes(pbty, env, evd2, body)
              instantiate_evar(unify, flags, env, evd2, evk, body)
            }
          } catch {
            NotEnoughInformationToProgress(sols) =>
              postpone_non_unique_projection(env, evd, pbty, ev, sols, rhs)
            NotEnoughInformationEvarEvar(t) =>
              add_conv_oriented_pb((pbty, env, @engine.mk_evar(ev), t), evd)
            MorePreciseOccurCheckNeeeded =>
              add_conv_oriented_pb((pbty, env, @engine.mk_evar(ev), rhs), evd)
            NotInvertibleUsingOurAlgorithm(_) | MetaOccurInBodyInternal as e =>
              raise e
            OccurCheckIn(evd, rhs) => {
              // last chance: rhs actually reduces to ev
              let c = whd_all(env, evd, rhs)
              match @engine.kind(evd, c) {
                Evar(evk2, argsv2) if evk == evk2 =>
                  solve_refl(
                    (_, _, env, sigma, pb, c, c2) => {
                      is_fconv(pb, env, sigma, c, c2)
                    },
                    flags,
                    env,
                    evd,
                    pbty,
                    evk,
                    argsv,
                    argsv2,
                  )
                _ => raise OccurCheckIn(evd, rhs)
              }
            }
            e => raise e
          }
        e => raise e
      }
  }
}

///|
/// [reconsider_unif_constraints unify flags evd]
pub fn reconsider_unif_constraints(
  unify : Unifier,
  flags : UnifyFlags,
  evd : @engine.EvarMap,
) -> UnificationResult raise {
  let (evd, pbs) = evd.extract_changed_conv_pbs()
  let mut p = Success(evd)
  for x in pbs {
    let (pbty, env, t1, t2) = x
    p = match p {
      Success(evd) =>
        match unify(flags, TermUnification, env, evd, pbty, t1, t2) {
          Success(_) as x => x
          UnifFailure(i, e) => UnifFailure(i, CannotSolveConstraint(x, e))
        }
      UnifFailure(_) as x => x
    }
  }
  p
}

///|
/// [solve_simple_eqn unify flags ?choose ?imitate_defs env evd
/// (pbty, ev, t)]: makes progresses on problems of the form
/// [?ev[inst] := t] (or [?ev[inst] :<= t], or [?ev[inst] :>= t]) using
/// imitation and a limited form of projection (see the .mli comment).
/// Precondition: [ev] is an uninstantiated evar. (Incomplete algorithm if
/// pbty = CONV_X_LEQ.)
pub fn solve_simple_eqn(
  unify : Unifier,
  flags : UnifyFlags,
  choose~ : Bool = false,
  imitate_defs~ : Bool = true,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  pb : (Bool?, (Int32, @clib.SList[@kernel.Constr]), @kernel.Constr),
) -> UnificationResult raise {
  let (pbty, ev1, t2) = pb
  let (evk1, _) = ev1
  try {
    let t2 = whd_betaiota(env, evd, t2) // includes whd_evar
    let evd = evar_define(
      unify,
      flags,
      choose~,
      imitate_defs~,
      env,
      evd,
      pbty,
      ev1,
      t2,
    )
    reconsider_unif_constraints(unify, flags, evd)
  } catch {
    NotInvertibleUsingOurAlgorithm(t) => UnifFailure(evd, NotClean(ev1, env, t))
    OccurCheckIn(evd, rhs) => UnifFailure(evd, OccurCheck(evk1, rhs))
    MetaOccurInBodyInternal => UnifFailure(evd, MetaOccurInBody(evk1))
    e =>
      match @lib.Loc::strip(e) {
        IllTypedInstance(env, evd, t, u) =>
          UnifFailure(evd, InstanceNotSameType(evk1, env, t, u))
        IllTypedInstanceFun(env, evd, f, u) =>
          UnifFailure(evd, InstanceNotFunctionalType(evk1, env, f, u))
        IncompatibleCandidates(t) =>
          UnifFailure(evd, IncompatibleInstances(env, ev1, t, t2))
        _ => raise e
      }
  }
}
