// Port of proofs/clenv.ml (part 1): clausal environments, a legacy way to
// handle open terms in the proof engine, and their bindings. The legacy
// refiner and the clenv tactics are in clenv_part2.mbt.
//
// Deviations:
// - [clausenv] is the struct [Clausenv] (fields private to the package).
// - [Unification.Meta.meta_opt_fvalue] returns [None] for an undeclared
//   meta (see unification.mbt) where OCaml raises [Not_found]. The handlers
//   of clenv.ml that catch that [Not_found] test the declaration instead:
//   [clenv_assign] raises "clenv_assign: undefined meta" when
//   [Meta::meta_ftype] is [None], [mentions] treats undeclared metas as
//   value-less as in OCaml. [meta_handler] therefore answers [None] for an
//   undeclared meta (OCaml: [Not_found] escaping from the reduction).
// - [Meta.meta_ftype] raising [Not_found] (uncaught in OCaml) in
//   [replace_clenv_metas] and [clenv_metas_in_type_of_meta] raises
//   [@clib.NotFound]; it is an anomaly in [clenv_meta_type] as in OCaml
//   ([abort]).
// - Handlers on [PretypeError (_, _, CannotUnify ...)] and
//   [ActualTypeNotCoercible] look through [@lib.LocatedError] (OCaml keeps
//   locations in the exception info).
// - [List.nth] failures in [meta_of_binder] ([Failure]/[Invalid_argument])
//   are bounds checks.
// - [clenv_unify] is not in the .mli; it is public here (used by tests).
// - [Exninfo] information is dropped.

///|
/// A meta argument of a clenv, with the submetas of the clenv it has been
/// possibly chained with. We never need to chain more than two clenvs, so
/// there is no need to make the type recursive.
priv struct MetaArg {
  marg_meta : Int32
  marg_chain : @list.List[Int32]?
  marg_dep : Bool
  marg_templ : (@kernel.RelContext, @kernel.Level)?
}

///|
/// Clenv.clausenv
struct Clausenv {
  env : @kernel.Env
  evd : @engine.EvarMap
  metam : @pretyping.Meta
  metas : @list.List[MetaArg]
  templval : @kernel.Constr
  metaset : @sorted_set.SortedSet[Int32]
  templtyp : (@kernel.Constr, @sorted_set.SortedSet[Int32])
}

///|
fn mk_clausenv(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  metam : @pretyping.Meta,
  metas : @list.List[MetaArg],
  templval : @kernel.Constr,
  metaset : @sorted_set.SortedSet[Int32],
  templtyp : (@kernel.Constr, @sorted_set.SortedSet[Int32]),
) -> Clausenv {
  { env, evd, metam, metas, templval, metaset, templtyp, }
}

///|
fn merge_fsorts(
  evd : @engine.EvarMap,
  clenv : Clausenv,
) -> @engine.EvarMap raise {
  let usubst = evd.universe_subst()
  // Hackish check: the level is considered to be already fresh when it is
  // not part of the evarmap substitution. Other heuristics are more broken
  // because some parts of the UState API are not very clear about their
  // invariants and this is relied upon by e.g. Program.
  let fsorts = clenv.metas.fold(init=@sorted_set.SortedSet::empty(), (
    accu,
    marg,
  ) => {
    match marg.marg_templ {
      None => accu
      Some((_, l)) => accu.insert(l)
    }
  })
  let fsorts = fsorts.filter(l => !usubst.mem(l))
  let uctx : @kernel.ContextSet = {
    levels: fsorts,
    constraints: @sorted_set.SortedSet::empty(),
  }
  evd.merge_universe_context_set(@engine.univ_flexible, uctx)
}

///|
/// Clenv.update_clenv_evd
pub fn update_clenv_evd(
  clenv : Clausenv,
  evd : @engine.EvarMap,
  metam : @pretyping.Meta,
) -> Clausenv raise {
  let evd = merge_fsorts(evd, clenv)
  mk_clausenv(
    clenv.env,
    evd,
    metam,
    clenv.metas,
    clenv.templval,
    clenv.metaset,
    clenv.templtyp,
  )
}

///|
fn strip_params(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, c) {
    App(f, args) =>
      match @engine.kind(sigma, f) {
        Const(cst, u) =>
          match
            @pretyping.PrimitiveProjections::find_opt_with_relevance((cst, u)) {
            Some((p, r)) => {
              let p : @kernel.Projection = { repr: p, unfolded: false, }
              let npars = p.npars()
              if args.length() > npars {
                @kernel.mk_app(
                  @engine.mk_proj(p, r, args[npars]),
                  args[npars + 1:].to_owned(),
                )
              } else {
                c
              }
            }
            None => c
          }
        _ => c
      }
    _ => c
  }
}

///|
fn meta_handler(sigma : @pretyping.Meta) -> @pretyping.MetaHandler {
  {
    meta_value: mv => {
      match sigma.meta_opt_fvalue(mv) {
        None => None
        Some(b) => Some(b.rebus)
      }
    },
  }
}

///|
/// Clenv.clenv_strip_proj_params
pub fn clenv_strip_proj_params(clenv : Clausenv) -> Clausenv {
  let templval = strip_params(clenv.env, clenv.evd, clenv.templval)
  mk_clausenv(
    clenv.env,
    clenv.evd,
    clenv.metam,
    clenv.metas,
    templval,
    clenv.metaset,
    clenv.templtyp,
  )
}

///|
fn get_template(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Inductive, @list.List[@kernel.Sort?])? {
  let (hd, args) = @engine.decompose_app_e(sigma, c)
  let r = @engine.dest_ref(sigma, hd) catch { DestKO => return None }
  match r {
    (ConstructRef(cstr), _) if env.template_polymorphic_ind(cstr.ind) => {
      let ind = cstr.ind
      let (mib, _) = @kernel.lookup_mind_specif(env, ind)
      let templ = match mib.mind_template {
        None => abort("Clenv.get_template: no template")
        Some(t) => t.template_param_arguments
      }
      // List.skipn_at_best
      let n = args.length()
      let rest : Array[@kernel.Sort?] = []
      for i = n; i < templ.length(); i = i + 1 {
        rest.push(templ[i])
      }
      Some((ind, @list.List(rest)))
    }
    _ => None
  }
}

///|
fn get_type_of_with_metas(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let metas = (n : Int32) => {
    match metas.meta_ftype(n) {
      Some(t) => Some(t.rebus)
      None => None
    }
  }
  @pretyping.get_type_of(metas~, env, sigma, c)
}

///|
fn refresh_template_constraints(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  c : @kernel.Constr,
) -> @engine.EvarMap raise {
  let mib = env.lookup_mind(ind.mind)
  let ctx = match mib.mind_template {
    Some(t) => t.template_context
    None => abort("Clenv.refresh_template_constraints: Option.get")
  }
  let cstrs0 = ctx.repr().constraints
  if cstrs0.is_empty() {
    sigma
  } else {
    let (_, allargs) = @engine.decompose_app_e(sigma, c)
    let allargs = allargs.map(c => {
      let j : @kernel.Judgment = {
        uj_val: c,
        uj_type: get_type_of_with_metas(metas~, env, sigma, c),
      }
      j
    })
    let (sigma, univs) = @pretyping.get_template_parameters(
      env, sigma, ind, allargs,
    )
    let (cstrs, _, _) = @kernel.instantiate_template_universes(mib, univs)
    sigma.add_univ_constraints(cstrs.univs)
  }
}

///|
/// Clenv.clenv_refresh
pub fn clenv_refresh(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ctx : @engine.SortContextSet?,
  clenv : Clausenv,
) -> Clausenv raise {
  match ctx {
    Some(ctx) => {
      let (sigma, subst) = sigma.fresh_sort_context_instance(ctx)
      let emap = (c : @kernel.Constr) => {
        @kernel.subst_univs_level_constr(subst, c)
      }
      // Only metas are mentioning the old universes.
      mk_clausenv(
        env,
        sigma,
        @pretyping.Meta::map_metas(emap, clenv.metam),
        clenv.metas,
        emap(clenv.templval),
        clenv.metaset,
        (emap(clenv.templtyp.0), clenv.templtyp.1),
      )
    }
    None => {
      // We also refresh template arguments. This assumes that callers of
      // [clenv_refresh] use a freshly minted clenv, but this is the case as
      // this function is only used by auto-like tactics for hint refresh.
      let mut metam = clenv.metam
      let mut evd = sigma
      let metas : Array[MetaArg] = []
      for marg in clenv.metas {
        match marg.marg_templ {
          None => metas.push(marg)
          Some((decls, _)) => {
            let (evd2, s) = evd.new_univ_level_variable(
              @engine.univ_flexible_alg,
            )
            evd = evd2
            let t = @engine.it_mk_prod_or_letin_e(
              @engine.mk_type(@kernel.Universe::make(s)),
              decls,
            )
            let name = metam.meta_name(marg.marg_meta)
            metam = @pretyping.Meta::meta_declare(
              marg.marg_meta,
              t,
              name~,
              metam,
            )
            metas.push({ ..marg, marg_templ: Some((decls, s)), })
          }
        }
      }
      let evd = match get_template(env, sigma, clenv.templval) {
        None => evd
        Some((ind, _)) =>
          refresh_template_constraints(
            metas=metam,
            env,
            evd,
            ind,
            clenv.templval,
          )
      }
      mk_clausenv(
        env,
        evd,
        metam,
        @list.List(metas),
        clenv.templval,
        clenv.metaset,
        clenv.templtyp,
      )
    }
  }
}

///|
/// Clenv.clenv_evd
pub fn clenv_evd(ce : Clausenv) -> @engine.EvarMap {
  ce.evd
}

///|
/// Clenv.clenv_arguments
pub fn clenv_arguments(c : Clausenv) -> @list.List[Int32] {
  c.metas.map(arg => arg.marg_meta)
}

///|
/// Clenv.clenv_meta_list
pub fn clenv_meta_list(c : Clausenv) -> @pretyping.Meta {
  c.metam
}

///|
fn clenv_meta_type(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mv : Int32,
) -> @kernel.Constr raise {
  let ty = match metas.meta_ftype(mv) {
    Some(ty) => ty
    None => abort("Anomaly: unknown meta ?" + @engine.string_of_meta(mv) + ".")
  }
  if ty.freemetas.is_empty() {
    ty.rebus
  } else {
    metas.meta_instance(env, sigma, ty.rebus)
  }
}

///|
/// Clenv.clenv_value: subject of clenv (instantiated)
pub fn clenv_value(clenv : Clausenv) -> @kernel.Constr raise {
  if clenv.metaset.is_empty() {
    clenv.templval
  } else {
    clenv.metam.meta_instance(clenv.env, clenv.evd, clenv.templval)
  }
}

///|
/// Clenv.clenv_type: type of clenv (instantiated)
pub fn clenv_type(clenv : Clausenv) -> @kernel.Constr raise {
  if clenv.templtyp.1.is_empty() {
    clenv.templtyp.0
  } else {
    clenv.metam.meta_instance(clenv.env, clenv.evd, clenv.templtyp.0)
  }
}

///|
/// Clenv.clenv_push_prod: if the clause is a product, add an extra meta for
/// this product.
pub fn clenv_push_prod(cl : Clausenv) -> (Int32, Bool, Clausenv)? raise {
  let metas = meta_handler(cl.metam)
  let typ = @pretyping.whd_all(cl.env, clenv_evd(cl), clenv_type(cl), metas~)
  fn clrec(typ : @kernel.Constr) -> (Int32, Bool, Clausenv)? {
    match @engine.kind(cl.evd, typ) {
      Cast(t, _, _) => clrec(t)
      Prod(na, t, u) => {
        let mv = @engine.new_meta()
        let dep = !@engine.Vars::noccurn(clenv_evd(cl), 1, u)
        let na2 : @kernel.Name = if dep { na.name } else { Anonymous }
        let e2 = @pretyping.Meta::meta_declare(mv, t, name=na2, cl.metam)
        let concl = if dep {
          @engine.Vars::subst1(@engine.mk_meta(mv), u)
        } else {
          u
        }
        let templval = @engine.applist(
          cl.templval,
          @list.List::singleton(@engine.mk_meta(mv)),
        )
        let metaset = cl.metaset.insert(mv)
        let marg = {
          marg_meta: mv,
          marg_chain: None,
          marg_dep: dep,
          marg_templ: None, // We could refresh here but probably not worth it
        }
        Some(
          (
            mv,
            dep,
            {
              templval,
              metaset,
              templtyp: (concl, @pretyping.metavars_of(concl)),
              evd: cl.evd,
              metam: e2,
              env: cl.env,
              metas: cl.metas.concat(@list.List::singleton(marg)),
            },
          ),
        )
      }
      _ => None
    }
  }

  clrec(typ)
}

///|
/// [clenv_environments sigma n t] returns [sigma',lmeta,ccl] where
/// [lmetas] is a list of metas to be applied to a proof of [t] so that it
/// produces the unification pattern [ccl]; [sigma'] is [sigma] extended
/// with [lmetas]; if [n] is defined, it limits the size of the list even if
/// [ccl] is still a product; otherwise, it stops when [ccl] is not a
/// product; example: if [t] is [forall x y, x=y -> y=x] and [n] is [None],
/// then [lmetas] is [Meta n1;Meta n2;Meta n3] and [ccl] is
/// [Meta n1=Meta n2]; if [n] is [Some 1], [lmetas] is [Meta n1] and [ccl]
/// is [forall y, Meta n1=y -> y=Meta n1]
fn clenv_environments(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  template : @list.List[@kernel.Sort?],
  bound : Int32?,
  t : @kernel.Constr,
) -> (
  @pretyping.Meta,
  @engine.EvarMap,
  @list.List[(Int32, Bool, (@kernel.RelContext, @kernel.Level)?)],
  @kernel.Constr,
) raise {
  let mut templ = template
  let mut sigma = sigma
  let mut metam = @pretyping.Meta::empty()
  let mut metas : @list.List[
    (Int32, Bool, (@kernel.RelContext, @kernel.Level)?),
  ] = @list.List([])
  let mut n = bound
  let mut t = t
  while true {
    match (n, @engine.kind(sigma, t)) {
      (Some(0), _) => break
      (_, Cast(t1, _, _)) => t = t1
      (_, Prod(na, t1, t2)) => {
        let mv = @engine.new_meta()
        let dep = !@engine.Vars::noccurn(sigma, 1, t2)
        let (t1, tmpl) = match templ {
          Empty => (t1, None)
          More(None, tail=rest) => {
            templ = rest
            (t1, None)
          }
          More(Some(_), tail=rest) => {
            templ = rest
            let (decls, _) = @pretyping.dest_arity(env, sigma, t1)
            let (sigma2, s) = sigma.new_univ_level_variable(
              @engine.univ_flexible_alg,
            )
            sigma = sigma2
            let t1 = @engine.it_mk_prod_or_letin_e(
              @engine.mk_type(@kernel.Universe::make(s)),
              decls,
            )
            (t1, Some((decls, s)))
          }
        }
        metam = @pretyping.Meta::meta_declare(mv, t1, name=na.name, metam)
        t = if dep { @engine.Vars::subst1(@engine.mk_meta(mv), t2) } else { t2 }
        metas = metas.prepend((mv, dep, tmpl))
        n = n.map(n => n - 1)
      }
      (_, LetIn(_, b, _, t1)) => t = @engine.Vars::subst1(b, t1)
      _ => break
    }
  }
  (metam, sigma, metas.rev(), t)
}

///|
fn mk_clenv_from_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32?,
  ccty : (@kernel.Constr, @kernel.Constr),
) -> Clausenv raise {
  let (c, cty) = ccty
  let evd = sigma
  let template = get_template(env, sigma, c)
  let template_args = match template {
    Some((_, args)) => args
    None => @list.List([])
  }
  let (metas, evd, args, concl) = clenv_environments(
    env, evd, template_args, n, cty,
  )
  let templval = @kernel.mk_app(
    c,
    args.map(a => @engine.mk_meta(a.0)).to_array(),
  )
  let evd = match template {
    None => evd
    Some((ind, _)) =>
      refresh_template_constraints(metas~, env, evd, ind, templval)
  }
  let metaset = args.fold(init=@sorted_set.SortedSet::empty(), (s, a) => {
    s.insert(a.0)
  })
  {
    templval,
    metaset,
    templtyp: (concl, @pretyping.metavars_of(concl)),
    metam: metas,
    evd,
    env,
    metas: args.map(a => {
      marg_meta: a.0,
      marg_chain: None,
      marg_dep: a.1,
      marg_templ: a.2,
    }),
  }
}

///|
/// Clenv.mk_clenv_from
pub fn mk_clenv_from(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : (@kernel.Constr, @kernel.Constr),
) -> Clausenv raise {
  mk_clenv_from_env(env, sigma, None, c)
}

///|
/// Clenv.mk_clenv_from_n
pub fn mk_clenv_from_n(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : (@kernel.Constr, @kernel.Constr),
) -> Clausenv raise {
  mk_clenv_from_env(env, sigma, Some(n), c)
}

///|
/// [mentions sigma mv0 mv1] is true if mv1 is defined and mentions mv0, or
/// if one of the free vars on mv1's freelist mentions mv0
fn mentions(sigma : @pretyping.Meta, mv0 : Int32, mv1 : Int32) -> Bool {
  if mv0 == mv1 {
    return true
  }
  let mlist = match sigma.meta_opt_fvalue(mv1) {
    Some(b) => b.freemetas
    None => @sorted_set.SortedSet::empty()
  }
  mlist.iter().any(mv => mentions(sigma, mv0, mv))
}

///|
fn[A] error_incompatible_inst(
  sigma : @pretyping.Meta,
  mv : Int32,
) -> A raise @lib.UserError {
  let na = sigma.meta_name(mv)
  match na {
    Name(id) =>
      @lib.user_err(
        @lib.str("An incompatible instantiation has already been found for ") +
        @lib.str(id),
      )
    _ =>
      abort("Anomaly (clenv_assign): non dependent metavar already assigned.")
  }
}

///|
fn clenv_assign(
  metas~ : @pretyping.Meta,
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  mv : Int32,
  rhs : @kernel.Constr,
) -> (@engine.EvarMap, @pretyping.Meta) raise {
  let rhs_metas = @pretyping.metavars_of(rhs)
  if rhs_metas.iter().any(m => mentions(metas, mv, m)) {
    @lib.user_err(@lib.str("clenv_assign: circularity in unification"))
  }
  // [Not_found] of [Meta.meta_opt_fvalue] / [Meta.meta_assign]
  if metas.meta_ftype(mv) is None {
    @lib.user_err(@lib.str("clenv_assign: undefined meta"))
  }
  match metas.meta_opt_fvalue(mv) {
    Some(body) =>
      if !@engine.eq_constr_e(sigma, body.rebus, rhs) {
        error_incompatible_inst(metas, mv)
      } else {
        (sigma, metas)
      }
    None =>
      @pretyping.Meta::meta_assign(mv, (rhs, TypeNotProcessed), metas, sigma)
  }
}

// [clenv_dependent hyps_only clenv] returns a list of the metavars which
// appear in the template of clenv, and which are dependent. This is
// computed by taking the metavars of the template in right-to-left order,
// and collecting the metavars which appear in their types, and adding in
// all the metavars appearing in the type of clenv. If [hyps_only] then
// metavariables occurring in the concl are _excluded_; if [iter] is also
// set then all metavariables *recursively* occurring in the concl are
// _excluded_ (see clenv.ml for the details of the strategies).

///|
fn clenv_metas_in_type_of_meta(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mv : Int32,
) -> @sorted_set.SortedSet[Int32] raise {
  let typ = match metas.meta_ftype(mv) {
    Some(t) => t
    None => raise @clib.NotFound
  }
  let typ = if typ.freemetas.is_empty() {
    typ.rebus
  } else {
    metas.meta_instance(env, sigma, typ.rebus)
  }
  @pretyping.metavars_of(typ)
}

///|
fn dependent_in_type_of_metas(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mvs : @list.List[Int32],
) -> @sorted_set.SortedSet[Int32] raise {
  mvs
  .rev()
  .fold(init=@sorted_set.SortedSet::empty(), (acc, mv) => {
    clenv_metas_in_type_of_meta(metas~, env, sigma, mv).union(acc)
  })
}

///|
fn dependent_closure(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mvs : @sorted_set.SortedSet[Int32],
) -> @sorted_set.SortedSet[Int32] raise {
  fn aux(
    mvs : @sorted_set.SortedSet[Int32],
    acc : @sorted_set.SortedSet[Int32],
  ) -> @sorted_set.SortedSet[Int32] raise {
    mvs.fold(init=acc, (deps, mv) => {
      let metas_of_meta_type = clenv_metas_in_type_of_meta(
        metas~,
        env,
        sigma,
        mv,
      )
      aux(metas_of_meta_type, deps.union(metas_of_meta_type))
    })
  }

  aux(mvs, mvs)
}

///|
fn undefined_metas(metas : @pretyping.Meta) -> @list.List[Int32] {
  let m = metas.fold(
    (n, accu : @list.List[Int32]) => {
      match metas.meta_opt_fvalue(n) {
        Some(_) => accu
        None => accu.prepend(n)
      }
    },
    @list.List([]),
  )
  let arr = m.to_array()
  arr.sort()
  @list.List(arr)
}

///|
fn clenv_dependent_gen(
  hyps_only : Bool,
  iter~ : Bool = true,
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> @list.List[Int32] raise {
  let all_undefined = undefined_metas(metas)
  let deps_in_concl = @pretyping.metavars_of(concl)
  let deps_in_hyps = dependent_in_type_of_metas(
    metas~,
    env,
    sigma,
    all_undefined,
  )
  let deps_in_concl = if hyps_only && iter {
    dependent_closure(metas~, env, sigma, deps_in_concl)
  } else {
    deps_in_concl
  }
  all_undefined.filter(mv => {
    if hyps_only {
      deps_in_hyps.contains(mv) && !deps_in_concl.contains(mv)
    } else {
      deps_in_hyps.contains(mv) || deps_in_concl.contains(mv)
    }
  })
}

///|
/// Clenv.clenv_missing
pub fn clenv_missing(ce : Clausenv) -> (@list.List[@kernel.Name], Int32) raise {
  let miss = clenv_dependent_gen(
    true,
    metas=ce.metam,
    ce.env,
    ce.evd,
    clenv_type(ce),
  )
  let miss = miss.map(mv => ce.metam.meta_name(mv))
  (miss, ce.metas.filter(arg => !arg.marg_dep).length())
}

///|
fn clenv_subst_meta(
  sigma : @engine.EvarMap,
  s : @sorted_map.SortedMap[Int32, @kernel.Constr],
  c : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, c) {
    Meta(i) =>
      match s.get(i) {
        Some(v) => v
        None => c
      }
    // (not in upstream: deep applications by a loop)
    App(_) as tv =>
      @kernel.map_app_spine_view(tv, c => @engine.kind(sigma, c), _ => true, c => {
        clenv_subst_meta(sigma, s, c)
      })
    _ => @engine.map_e(sigma, c => clenv_subst_meta(sigma, s, c), c)
  }
}

///|
/// Clenv.replace_clenv_metas
pub fn replace_clenv_metas(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  clnv : Clausenv,
) -> (@engine.EvarMap, (@kernel.Constr) -> @kernel.Constr) raise {
  let metam = clenv_meta_list(clnv)
  let mut sigma = sigma
  let mut metamap : @sorted_map.SortedMap[Int32, @kernel.Constr] = @sorted_map.SortedMap::empty()
  for mv in clenv_arguments(clnv) {
    let tymeta = match metam.meta_ftype(mv) {
      Some(t) => t
      None => raise @clib.NotFound
    }
    let ty = clenv_subst_meta(sigma, metamap, tymeta.rebus)
    let naming : @engine.IntroPatternNamingExpr = match metam.meta_name(mv) {
      Name(na) => IntroIdentifier(na)
      Anonymous => IntroAnonymous
    }
    let (sigma2, ev) = @engine.new_evar(naming~, env, sigma, ty)
    sigma = sigma2
    metamap = metamap.insert(mv, ev)
  }
  let sigma = sigma
  let metamap = metamap
  (sigma, c => clenv_subst_meta(sigma, metamap, c))
}

///|
/// Clenv.ClenvCannotUnify
pub(all) suberror ClenvCannotUnify {
  ClenvCannotUnify(
    @kernel.Env,
    @engine.EvarMap,
    Clausenv,
    @kernel.Constr,
    @kernel.Constr,
    @pretyping.UnificationError?,
  )
}

///|
/// [PretypeError (env, sigma, CannotUnify (t1, t2, reason))], looking
/// through located errors.
fn as_cannot_unify(
  e : Error,
) -> (
  @kernel.Env,
  @engine.EvarMap,
  @kernel.Constr,
  @kernel.Constr,
  @pretyping.UnificationError?,
)? {
  match e {
    @pretyping.PretypeError(env, sigma, CannotUnify(t1, t2, reason)) =>
      Some((env, sigma, t1, t2, reason))
    @lib.LocatedError(_, e) => as_cannot_unify(e)
    _ => None
  }
}

///|
/// Clenv.clenv_unify (not in the .mli)
pub fn clenv_unify(
  flags~ : @pretyping.UnificationFlags = @pretyping.default_unify_flags(),
  cv_pb : @kernel.ConvPb,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
  clenv : Clausenv,
) -> Clausenv raise {
  let metas = clenv.metam
  let (metas, sigma) = @pretyping.w_unify(
    metas~,
    clenv.env,
    clenv.evd,
    cv_pb,
    flags~,
    t1,
    t2,
  ) catch {
    e =>
      match as_cannot_unify(e) {
        Some((env, sigma, t1, t2, reason)) =>
          raise ClenvCannotUnify(env, sigma, clenv, t1, t2, reason)
        None => raise e
      }
  }
  update_clenv_evd(clenv, sigma, metas)
}

///|
fn clenv_unify_meta_types(
  flags~ : @pretyping.UnificationFlags = @pretyping.default_unify_flags(),
  clenv : Clausenv,
) -> Clausenv raise {
  let metas = clenv.metam
  let (metas, sigma) = @pretyping.w_unify_meta_types(
    metas~,
    clenv.env,
    flags~,
    clenv.evd,
  ) catch {
    e =>
      match as_cannot_unify(e) {
        Some((env, sigma, t1, t2, reason)) =>
          raise ClenvCannotUnify(env, sigma, clenv, t1, t2, reason)
        None => raise e
      }
  }
  update_clenv_evd(clenv, sigma, metas)
}

///|
fn clenv_unique_resolver(
  flags~ : @pretyping.UnificationFlags = @pretyping.default_unify_flags(),
  clenv : Clausenv,
  concl : @kernel.Constr,
) -> Clausenv raise {
  let metas = meta_handler(clenv.metam)
  let (hd, _) = @engine.decompose_app_e(
    clenv.evd,
    @pretyping.whd_nored(clenv.env, clenv.evd, clenv.templtyp.0, metas~),
  )
  let clenv = if @engine.is_meta(clenv.evd, hd) {
    clenv_unify_meta_types(flags~, clenv)
  } else {
    clenv
  }
  clenv_unify(flags~, CUMUL, clenv_type(clenv), concl, clenv)
}

///|
fn adjust_meta_source(
  metas~ : @pretyping.Meta,
  evd : @engine.EvarMap,
  mv : Int32,
  src : (@lib.Loc?, @engine.EvarKind),
) -> (@lib.Loc?, @engine.EvarKind) {
  match src {
    (loc, VarInstance(id)) => {
      fn match_name(
        c : @kernel.Constr,
        l : @list.List[@kernel.Constr],
      ) -> String? {
        match (@engine.kind(evd, c), l) {
          (Lambda({ name: Name(id), .. }, _, _), More(a, ..)) if @engine.eq_constr_e(
              evd,
              a,
              @engine.mk_meta(mv),
            ) => Some(id)
          (Lambda(_, _, c), More(_, tail=l)) => match_name(c, l)
          _ => None
        }
      }

      // This is very ad hoc code so that an evar inherits the name of the
      // binder in situations like "ex_intro (fun x => P) ?ev p"
      let f = (mv2 : Int32) => {
        let t = match metas.meta_ftype(mv2) {
          Some(t) => t
          None => abort("Clenv.adjust_meta_source: Not_found")
        }
        if t.freemetas.contains(mv) {
          let (f, l) = @engine.decompose_app_list(evd, t.rebus)
          match @engine.kind(evd, f) {
            Meta(mv3) =>
              match metas.meta_opt_fvalue(mv3) {
                Some(c) => match_name(c.rebus, l)
                None => None
              }
            _ => None
          }
        } else {
          None
        }
      }
      let all = metas
        .fold(
          (mv, accu : @list.List[Int32]) => accu.prepend(mv),
          @list.List([]),
        )
        .rev()
      let mut found : String? = None
      for m in all {
        match f(m) {
          Some(x) => {
            found = Some(x)
            break
          }
          None => ()
        }
      }
      let id = match found {
        Some(x) => x
        None => id
      }
      (loc, VarInstance(id))
    }
    src => src
  }
}

///|
/// [clenv_pose_metas_as_evars clenv dep_mvs]: for each dependent evar in
/// the clause-env which does not have a value, pose a value for it by
/// constructing a fresh evar. We do this in left-to-right order, so that
/// every evar's type is always closed w.r.t. metas. To ensure the
/// dependency order, we check that the type of each meta to pose is already
/// meta-free, otherwise we postpone the transformation, hoping that no
/// cycle may happen (see clenv.ml).
fn clenv_pose_metas_as_evars(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  dep_mvs : @list.List[Int32],
) -> (@pretyping.Meta, @engine.EvarMap) raise {
  let mut metas = metas
  let mut sigma = sigma
  let mut mvs = dep_mvs
  while true {
    match mvs {
      Empty => break
      More(mv, tail=rest) => {
        let ty = clenv_meta_type(metas~, env, sigma, mv)
        // Postpone the evar-ization if dependent on another meta
        // This assumes no cycle in the dependencies - is it correct ?
        if @engine.occur_meta(sigma, ty) {
          mvs = rest.concat(@list.List::singleton(mv))
        } else {
          let src = @pretyping.Meta::evar_source_of_meta(mv, metas)
          let src = adjust_meta_source(metas~, sigma, mv, src)
          // Add a name to the evar if the meta comes from a variable to
          // make the goal focusable.
          let naming : @engine.IntroPatternNamingExpr = match src {
            (_, VarInstance(id)) if @engine.generate_goal_names() =>
              IntroIdentifier(id)
            _ => IntroAnonymous
          }
          let typeclass_candidate = @pretyping.is_maybe_class_type(
            env, sigma, ty,
          )
          let (sigma2, evar) = @engine.new_evar(
            typeclass_candidate~,
            env,
            sigma,
            src~,
            naming~,
            ty,
          )
          let (sigma3, metas2) = clenv_assign(metas~, env, sigma2, mv, evar)
          sigma = sigma3
          metas = metas2
          mvs = rest
        }
      }
    }
  }
  (metas, sigma)
}

///|
fn fchain_flags() -> @pretyping.UnificationFlags {
  {
    ..@pretyping.default_unify_flags(),
    allow_K_in_toplevel_higher_order_unification: true,
  }
}

///|
/// Clenv.clenv_instantiate: [clenv_instantiate mv clenv (c, ty)] resolves
/// the value of [mv] (which must be undefined) in [clenv] to be [c] of type
/// [ty] (the [clenv_fchain] of older versions), unifying [ty] with the type
/// of [mv]. With [submetas = (metas, metam)], [c] is applied to the metas
/// [metas] declared in [metam], which are merged in the clenv.
pub fn clenv_instantiate(
  flags~ : @pretyping.UnificationFlags = fchain_flags(),
  submetas? : (@list.List[Int32], @pretyping.Meta),
  mv : Int32,
  clenv : Clausenv,
  cty : (@kernel.Constr, @kernel.Constr),
) -> Clausenv raise {
  let (c, ty) = cty
  let (clenv, c) = match submetas {
    None => (clenv, c)
    Some((metas, metam)) => {
      let metam = @pretyping.Meta::meta_merge(metam, clenv.metam)
      let clenv = update_clenv_evd(clenv, clenv.evd, metam)
      let c = @engine.applist(c, metas.map(@engine.mk_meta))
      let map = (arg : MetaArg) => {
        if mv == arg.marg_meta {
          // we never chain more than 2 clenvs
          if !(arg.marg_chain is None) {
            abort("Clenv.clenv_instantiate: chaining more than two clenvs")
          }
          { ..arg, marg_chain: Some(metas), }
        } else {
          arg
        }
      }
      let metas = clenv.metas.map(map)
      ({ ..clenv, metas, }, c)
    }
  }
  // unify the type of the template of [nextclenv] with the type of [mv]
  let clenv = clenv_unify(
    flags~,
    CUMUL,
    ty,
    clenv_meta_type(metas=clenv.metam, clenv.env, clenv.evd, mv),
    clenv,
  )
  let (evd, metam) = clenv_assign(
    metas=clenv.metam,
    clenv.env,
    clenv.evd,
    mv,
    c,
  )
  update_clenv_evd(clenv, evd, metam)
}

// Bindings

///|
/// Clenv.clenv_independent: the metavariables which appear in the term
/// cval, and which are not dependent. That is, they do not appear in the
/// types of other metavars which are in cval, nor in the type of cval,
/// ctyp.
pub fn clenv_independent(clenv : Clausenv) -> @list.List[Int32] raise {
  let mvs = @list.List(@engine.collect_metas(clenv.evd, clenv_value(clenv)))
  let ctyp_mvs = @pretyping.metavars_of(clenv_type(clenv))
  let deps = dependent_in_type_of_metas(
    metas=clenv.metam,
    clenv.env,
    clenv.evd,
    mvs,
  ).union(ctyp_mvs)
  mvs.filter(mv => !deps.contains(mv))
}

///|
fn qhyp_eq(h1 : QuantifiedHypothesis, h2 : QuantifiedHypothesis) -> Bool {
  match (h1, h2) {
    (NamedHyp(n1), NamedHyp(n2)) => n1.v == n2.v
    (AnonHyp(i1), AnonHyp(i2)) => i1 == i2
    _ => false
  }
}

///|
/// CList.duplicates qhyp_eq
fn qhyp_duplicates(
  l : @list.List[QuantifiedHypothesis],
) -> @list.List[QuantifiedHypothesis] {
  match l {
    Empty => @list.List([])
    More(x, tail=l) => {
      let l2 = qhyp_duplicates(l)
      if l.iter().any(y => qhyp_eq(x, y)) {
        if l2.iter().any(y => qhyp_eq(x, y)) {
          l2
        } else {
          l2.prepend(x)
        }
      } else {
        l2
      }
    }
  }
}

///|
fn[A] check_bindings(
  bl : @list.List[@lib.CAst[(QuantifiedHypothesis, A)]],
) -> Unit raise @lib.UserError {
  match qhyp_duplicates(bl.map(b => b.v.0)) {
    More(NamedHyp(s), ..) =>
      @lib.user_err(
        loc?=s.loc,
        @lib.str("The variable ") +
        @lib.str(s.v) +
        @lib.str(" occurs more than once in binding list."),
      )
    More(AnonHyp(n), ..) =>
      @lib.user_err(
        @lib.str("The position ") +
        @lib.int(n) +
        @lib.str(" occurs more than once in binding list."),
      )
    Empty => ()
  }
}

///|
fn[A] explain_no_such_bound_variable(
  mvl : @list.List[String],
  lid : @lib.CAst[String],
) -> A raise @lib.UserError {
  let expl = match mvl {
    Empty => @lib.str("(no bound variables at all in the expression).")
    More(id, tail=Empty) =>
      @lib.str("(possible name is: ") + @lib.str(id) + @lib.str(").")
    _ =>
      @lib.str("(possible names are: ") +
      @lib.pr_enum(@lib.str, mvl) +
      @lib.str(").")
  }
  @lib.user_err(
    loc?=lid.loc,
    @lib.str("No such bound variable ") + @lib.str(lid.v) + @lib.spc() + expl,
  )
}

///|
fn meta_with_name(
  metas : @pretyping.Meta,
  lid : @lib.CAst[String],
) -> Int32 raise @lib.UserError {
  let id = lid.v
  let (mvl, mvnodef) = metas.fold(
    (n, l : (@list.List[Int32], @list.List[Int32])) => {
      let (l1, l2) = l
      let na2 = metas.meta_name(n)
      let def = metas.meta_opt_fvalue(n) is Some(_)
      if na2 is Name(x) && x == id {
        if def {
          (l1.prepend(n), l2)
        } else {
          (l1.prepend(n), l2.prepend(n))
        }
      } else {
        l
      }
    },
    (@list.List([]), @list.List([])),
  )
  match (mvnodef.rev(), mvl.rev()) {
    (_, Empty) => {
      let mvl = metas
        .fold(
          (n, l : @list.List[String]) => {
            match metas.meta_name(n) {
              Name(x) => l.prepend(x)
              Anonymous => l
            }
          },
          @list.List([]),
        )
        .rev()
      explain_no_such_bound_variable(mvl, lid)
    }
    (More(n, ..), _) | (_, More(n, ..)) => n
  }
}

///|
fn meta_of_binder(
  clause : Clausenv,
  _loc : @lib.Loc?,
  mvs : @list.List[Int32],
  b : QuantifiedHypothesis,
) -> Int32 raise @lib.UserError {
  match b {
    NamedHyp(s) => meta_with_name(clause.metam, s)
    AnonHyp(n) =>
      match mvs.nth(n - 1) {
        Some(mv) if n >= 1 => mv
        _ => @lib.user_err(@lib.str("No such binder."))
      }
  }
}

///|
fn[A] error_already_defined(b : QuantifiedHypothesis) -> A raise @lib.UserError {
  match b {
    NamedHyp(id) =>
      @lib.user_err(
        loc?=id.loc,
        @lib.str("Binder name \"") +
        @lib.str(id.v) +
        @lib.str("\" already defined with incompatible value."),
      )
    AnonHyp(n) =>
      abort("Anomaly: Position " + n.to_string() + " already defined.")
  }
}

///|
fn is_not_coercible_clean(e : Error) -> Bool {
  match e {
    @pretyping.PretypeError(
      _,
      _,
      ActualTypeNotCoercible(_, _, NotClean(_) | ConversionFailed(_)),
    ) => true
    @lib.LocatedError(_, e) => is_not_coercible_clean(e)
    _ => false
  }
}

///|
fn clenv_unify_binding_type(
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
  u : @kernel.Constr,
) -> (
  @pretyping.InstanceTypingStatus,
  @pretyping.Meta,
  @engine.EvarMap,
  @kernel.Constr,
) raise {
  let (hd, _) = @engine.decompose_app_e(
    sigma,
    @pretyping.whd_nored(env, sigma, u, metas=meta_handler(metas)),
  )
  if @engine.is_meta(sigma, hd) {
    // Not enough information to know if some subtyping is needed
    (CoerceToType, metas, sigma, c)
  } else {
    // Enough information so as to try a coercion now
    let (sigma2, metas2, c2) = @pretyping.w_coerce_to_type(
      metas~,
      env,
      sigma,
      c,
      t,
      u,
    ) catch {
      e =>
        if is_not_coercible_clean(e) {
          raise e
        } else if @pretyping.precatchable_exception(e) {
          return (TypeNotProcessed, metas, sigma, c)
        } else {
          raise e
        }
    }
    (TypeProcessed, metas2, sigma2, c2)
  }
}

///|
fn clenv_assign_binding(
  clenv : Clausenv,
  k : Int32,
  c : @kernel.Constr,
) -> Clausenv raise {
  let k_typ = @pretyping.hnf_constr(
    clenv.env,
    clenv.evd,
    clenv_meta_type(metas=clenv.metam, clenv.env, clenv.evd, k),
  )
  let c_typ = @pretyping.nf_betaiota(
    clenv.env,
    clenv.evd,
    @pretyping.get_type_of(clenv.env, clenv.evd, c),
  )
  let (status, metas, sigma, c) = clenv_unify_binding_type(
    metas=clenv.metam,
    clenv.env,
    clenv.evd,
    c,
    c_typ,
    k_typ,
  )
  let (sigma, metas) = @pretyping.Meta::meta_assign(
    k,
    (c, status),
    metas,
    sigma,
  )
  update_clenv_evd(clenv, sigma, metas)
}

///|
fn clenv_match_args(
  bl : @list.List[@lib.CAst[(QuantifiedHypothesis, @kernel.Constr)]],
  clenv : Clausenv,
) -> Clausenv raise {
  if bl.is_empty() {
    clenv
  } else {
    let mvs = clenv_independent(clenv)
    check_bindings(bl)
    let mut clenv = clenv
    for bc in bl {
      let (b, c) = bc.v
      let k = meta_of_binder(clenv, bc.loc, mvs, b)
      match clenv.metam.meta_opt_fvalue(k) {
        Some(body) =>
          if @engine.eq_constr_e(clenv.evd, body.rebus, c) {
            ()
          } else {
            error_already_defined(b)
          }
        None => clenv = clenv_assign_binding(clenv, k, c)
      }
    }
    clenv
  }
}

///|
fn[A] error_not_right_number_missing_arguments(
  n : Int32,
) -> A raise @lib.UserError {
  @lib.user_err(
    @lib.strbrk("Not the right number of missing arguments (expected ") +
    @lib.int(n) +
    @lib.str(")."),
  )
}

///|
fn fold_assign_bindings(
  clenv : Clausenv,
  occlist : @list.List[Int32],
  bl : @list.List[@kernel.Constr],
) -> Clausenv raise {
  let mut clenv = clenv
  for kc in occlist.zip(bl) {
    clenv = clenv_assign_binding(clenv, kc.0, kc.1)
  }
  clenv
}

///|
fn clenv_constrain_dep_args(
  hyps_only : Bool,
  bl : @list.List[@kernel.Constr],
  clenv : Clausenv,
) -> Clausenv raise {
  if bl.is_empty() {
    clenv
  } else {
    let occlist = clenv_dependent_gen(
      hyps_only,
      metas=clenv.metam,
      clenv.env,
      clenv.evd,
      clenv_type(clenv),
    )
    if occlist.length() == bl.length() {
      fold_assign_bindings(clenv, occlist, bl)
    } else if hyps_only {
      // Tolerance for compatibility <= 8.3
      let occlist2 = clenv_dependent_gen(
        hyps_only,
        metas=clenv.metam,
        iter=false,
        clenv.env,
        clenv.evd,
        clenv_type(clenv),
      )
      if occlist2.length() == bl.length() {
        fold_assign_bindings(clenv, occlist2, bl)
      } else {
        error_not_right_number_missing_arguments(occlist.length())
      }
    } else {
      error_not_right_number_missing_arguments(occlist.length())
    }
  }
}

///|
fn pose_dependent_evars(
  with_evars~ : Bool = false,
  metas~ : @pretyping.Meta,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> (@pretyping.Meta, @engine.EvarMap) raise {
  let dep_mvs = clenv_dependent_gen(false, metas~, env, sigma, concl)
  if !dep_mvs.is_empty() && !with_evars {
    raise RefinerError(
      env,
      sigma,
      UnresolvedBindings(dep_mvs.map(mv => metas.meta_name(mv))),
    )
  }
  clenv_pose_metas_as_evars(metas~, env, sigma, dep_mvs)
}

///|
/// Clenv.clenv_pose_dependent_evars
pub fn clenv_pose_dependent_evars(
  with_evars~ : Bool = false,
  clenv : Clausenv,
) -> Clausenv raise {
  let (metas, sigma) = pose_dependent_evars(
    with_evars~,
    metas=clenv.metam,
    clenv.env,
    clenv.evd,
    clenv_type(clenv),
  )
  update_clenv_evd(clenv, sigma, metas)
}
