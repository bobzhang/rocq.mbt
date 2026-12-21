// Port of plugins/ssrmatching/ssrmatching.ml, part 2: universe and evar
// map extensions, tpatterns (keyed matching), occurrence selection and the
// matching failures. See ssrmatching.mbt for the deviations.

///|
/// [pattern_class]
priv enum PatternClass {
  KpatFixed
  KpatConst
  KpatEvar(Int32)
  KpatLet
  KpatLam
  KpatRigid
  KpatFlex
  KpatProj(@kernel.KerPair)
}

///|
/// [univ_extension]: an extension of a universe state: new sort variables,
/// universes (rigid, flexible or flexible algebraic) and constraints.
priv struct UnivExtension {
  ext_sorts : (@sorted_set.SortedSet[@kernel.QVar], @kernel.ElimConstraints)
  ext_rigid : @sorted_set.SortedSet[@kernel.Level]
  ext_flexible : @sorted_set.SortedSet[@kernel.Level]
  ext_algebraic : @sorted_set.SortedSet[@kernel.Level]
  ext_constraints : @kernel.UnivConstraints
}

///|
/// [evar_map_extension]: an extension of an evar map: new undefined evars
/// (normalized), the ones among them which are typeclass candidates, the
/// postponed unification problems on them (normalized) and a universe
/// extension.
struct EvarMapExtension {
  ext_evars : @list.List[(Int32, @engine.EvarInfo)]
  ext_typeclass_evars : @sorted_set.SortedSet[Int32]
  ext_conv_pbs : @list.List[@engine.EvarConstraint]
  ext_univs : UnivExtension
}

///|
/// [tpattern]
priv struct Tpattern {
  up_k : PatternClass
  up_FO : (@pretyping.Meta, @kernel.Constr)
  up_f : @kernel.Constr
  up_a : Array[@kernel.Constr]
  /// equation proof term or matched term
  up_t : @kernel.Constr
  /// direction of the rule
  up_dir : SsrDir
  /// progress test for rewrite
  up_ok : (@kernel.Constr, @engine.EvarMap) -> Bool raise
  /// evars and universes specific to this pattern
  up_ext : EvarMapExtension?
}

///|
/// [tpatterns]: patterns for a term with wildcards.
struct Tpatterns {
  tpat_sigma : @engine.EvarMap
  tpat_pats : @list.List[Tpattern]
}

///|
/// [empty_tpatterns sigma]
pub fn empty_tpatterns(sigma : @engine.EvarMap) -> Tpatterns {
  { tpat_sigma: sigma, tpat_pats: @list.List([]), }
}

///|
/// [nf_evars_univs sigma c] normalizes the evars and universes of [c] like
/// [Evarutil.nf_evar], but without going through the contexts of evars, so
/// that its cost does not depend on their size.
pub fn nf_evars_univs(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let uctx = sigma.ustate()
  let univ = sigma.universe_subst().normalize_univ_variable()
  let qual = (q : @kernel.QVar) => uctx.nf_qvar(q)
  let rel = (r : @kernel.Relevance) => uctx.nf_relevance(r)
  fn self_(_u : Unit, c : @kernel.Constr) -> @kernel.Constr {
    match c {
      Evar(evk, args) => {
        let args2 = args.smart_map(a => self_((), a))
        match sigma.existential_opt_value0((evk, args2)) {
          None =>
            if physical_equal(args, args2) {
              c
            } else {
              @kernel.Constr::Evar(evk, args2)
            }
          Some(v) => self_((), v)
        }
      }
      _ =>
        @engine.map_universes_opt_subst_with_binders(
          ignore,
          self_,
          rel,
          qual,
          univ,
          (),
          c,
        )
    }
  }

  self_((), c)
}

///|
/// [universes_of_nf acc c]: the universes of a normalized term, not
/// counting the ones of the types of its evars. Unlike
/// [EConstr.universes_of_constr], this does not expand the instances of
/// evars.
fn universes_of_nf(
  acc : (
    @sorted_set.SortedSet[@kernel.Quality],
    @sorted_set.SortedSet[@kernel.Level],
  ),
  c : @kernel.Constr,
) -> (
  @sorted_set.SortedSet[@kernel.Quality],
  @sorted_set.SortedSet[@kernel.Level],
) {
  let (qs, us) = @kernel.sort_and_universes_of_constr(c)
  (acc.0.union(qs), acc.1.union(us))
}

///|
/// The empty universe extension.
fn empty_univ_extension() -> UnivExtension {
  {
    ext_sorts: (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty()),
    ext_rigid: @sorted_set.SortedSet::empty(),
    ext_flexible: @sorted_set.SortedSet::empty(),
    ext_algebraic: @sorted_set.SortedSet::empty(),
    ext_constraints: @sorted_set.SortedSet::empty(),
  }
}

///|
/// [univ_extension ~base sigma]: [sigma] extends [base], so the only
/// constraints of [sigma] which matter for an extension of [base] are the
/// ones it adds: any constraint on a new universe is among them, and so is
/// any path between universes of the extension going through a new
/// universe which is not part of it. We hence only restrict this delta,
/// which is computed once for all the terms whose extension is computed (by
/// partially applying [univ_extension ~base sigma]), instead of the whole
/// local universe context of [sigma]. When [sigma] has the universe state
/// of [base], the extension is empty: we then avoid computing the context
/// sets, which is costly.
fn univ_extension(
  base~ : @engine.EvarMap,
  sigma : @engine.EvarMap,
) -> (
  (@sorted_set.SortedSet[@kernel.Quality], @sorted_set.SortedSet[@kernel.Level]),
) -> UnivExtension raise {
  if physical_equal(base.ustate(), sigma.ustate()) {
    return _ => empty_univ_extension()
  }
  let base_graph = base.universes()
  let base_cs = base.sort_context_set()
  let base_qvars = base_cs.qvars
  let base_levels = base_cs.levels
  let base_qcst = base_cs.csts.elims
  let base_ucst = base_cs.csts.univs
  let cs = sigma.sort_context_set()
  let levels = cs.levels
  let qcst = cs.csts.elims
  let ucst = cs.csts.univs
  let delta_levels = levels.difference(base_levels)
  let delta_ucst = ucst.difference(base_ucst)
  let delta_qcst = qcst.difference(base_qcst)
  let flex = sigma.universe_subst()
  qsus => {
    let (qs, us) = qsus
    let new_levels = match base_graph.check_declared_universes(us) {
      Ok(_) => @sorted_set.SortedSet::empty()
      Err(undeclared) => undeclared
    }
    let new_qvars = qs.fold(init=@sorted_set.SortedSet::empty(), (acc, q) => {
      match q {
        QVar(q) if !base_qvars.contains(q) => acc.insert(q)
        _ => acc
      }
    })
    // The new universes not in [new_levels] are removed, keeping the
    // transitive constraints between the remaining ones
    let ucst = @engine.restrict_universe_context(
        { levels: delta_levels, constraints: delta_ucst, },
        new_levels,
      ).constraints
    let is_new = (l : @kernel.Level) => new_levels.contains(l)
    let needed = (c : @kernel.UnivConstraint) => {
      is_new(c.left) || is_new(c.right) || !base_graph.check_constraint(c)
    }
    let is_new_q = (q : @kernel.Quality) => {
      match q {
        QVar(q) => new_qvars.contains(q)
        _ => false
      }
    }
    let qcst = delta_qcst.filter(c => is_new_q(c.left) || is_new_q(c.right))
    let flexible = new_levels.filter(l => flex.mem(l))
    let rigid = new_levels.filter(l => !flex.mem(l))
    let algebraic = flexible.filter(l => flex.is_algebraic(l))
    let flexible = flexible.filter(l => !flex.is_algebraic(l))
    {
      ext_sorts: (new_qvars, qcst),
      ext_rigid: rigid,
      ext_flexible: flexible,
      ext_algebraic: algebraic,
      ext_constraints: ucst.filter(needed),
    }
  }
}

///|
/// [extend_universes sigma ext]
fn extend_universes(
  sigma : @engine.EvarMap,
  ext : UnivExtension,
) -> @engine.EvarMap raise {
  let sigma = {
    let (qvars, qcst) = ext.ext_sorts
    if qvars.is_empty() && qcst.is_empty() {
      sigma
    } else {
      sigma.merge_sort_context_set(UnivRigid, {
        qvars,
        levels: @sorted_set.SortedSet::empty(),
        csts: { elims: qcst, univs: @sorted_set.SortedSet::empty(), },
      })
    }
  }
  let declare_ = (
    rigid : @engine.Rigid,
    levels : @sorted_set.SortedSet[@kernel.Level],
    sigma : @engine.EvarMap,
  ) => {
    if levels.is_empty() {
      sigma
    } else {
      sigma.merge_universe_context_set(rigid, {
        levels,
        constraints: @sorted_set.SortedSet::empty(),
      })
    }
  }
  let sigma = declare_(UnivRigid, ext.ext_rigid, sigma)
  let sigma = declare_(UnivFlexible(false), ext.ext_flexible, sigma)
  let sigma = declare_(UnivFlexible(true), ext.ext_algebraic, sigma)
  if ext.ext_constraints.is_empty() {
    sigma
  } else {
    sigma.merge_universe_context_set(UnivRigid, {
      levels: @sorted_set.SortedSet::empty(),
      constraints: ext.ext_constraints,
    })
  }
}

///|
/// [extension_counter]
let extension_counter : Ref[Int32] = Ref(0)

///|
/// [in_extension_namespace sigma] is [sigma] generating its fresh universes
/// in a namespace of its own: the terms whose extensions of [sigma] are
/// computed must be interpreted in it, so that adding their extensions to
/// an evar map which extends [sigma] cannot identify their new universes
/// with the ones it created since (see ssrmatching.mli).
pub fn in_extension_namespace(sigma : @engine.EvarMap) -> @engine.EvarMap {
  extension_counter.val = extension_counter.val + 1
  sigma.set_supply_namespace("ext" + extension_counter.val.to_string())
}

///|
/// [List.memq c l] on unification problems: the components are compared
/// physically.
fn conv_pb_memq(
  c : @engine.EvarConstraint,
  l : @list.List[@engine.EvarConstraint],
) -> Bool {
  let (pb, env, t1, t2) = c
  l.any(x => {
    let (pb2, env2, u1, u2) = x
    pb == pb2 &&
    physical_equal(env, env2) &&
    physical_equal(t1, u1) &&
    physical_equal(t2, u2)
  })
}

///|
/// [Evar.Set.equal s1 s2]
fn evar_set_equal(
  s1 : @sorted_set.SortedSet[Int32],
  s2 : @sorted_set.SortedSet[Int32],
) -> Bool {
  s1.is_subset(s2) && s2.is_subset(s1)
}

///|
/// [evar_map_extension ~env ~base sigma cs] is the extension of [base]
/// needed by the terms [cs] living in [env] and [sigma], an extension of
/// [base] (see ssrmatching.mli). As upstream, the partial application
/// [evar_map_extension(env~, base~, sigma)] computes what [sigma] adds to
/// [base] once and returns the function of [cs].
pub fn evar_map_extension(
  env~ : @kernel.Env,
  base~ : @engine.EvarMap,
  sigma : @engine.EvarMap,
) -> (@list.List[@kernel.Constr]) -> EvarMapExtension raise {
  let goal_hyps = env.named_context_val()
  let univ_extension = univ_extension(base~, sigma)
  // The unification problems postponed during the interpretation of the
  // terms, e.g. [?P 0 == true] for [bigD1 0 isT]: they constrain the
  // instances of the evars of the terms.
  let base_pbs = base.conv_pbs()
  let new_pbs = sigma
    .conv_pbs()
    .filter_map(c => {
      if conv_pb_memq(c, base_pbs) {
        None
      } else {
        let (pb, penv, t1, t2) = c
        let t1 = nf_evars_univs(sigma, t1)
        let t2 = nf_evars_univs(sigma, t2)
        let evs = @engine.undefined_evars_of_term(sigma, t1).union(
          @engine.undefined_evars_of_term(sigma, t2),
        )
        Some(((pb, penv, t1, t2), evs))
      }
    })
  cs => {
    fn reach(
      c : @kernel.Constr,
      acc : @sorted_set.SortedSet[Int32],
    ) -> @sorted_set.SortedSet[Int32] raise {
      @engine.undefined_evars_of_term(sigma, c).fold(init=acc, (acc, ev) => {
        if acc.contains(ev) || base.mem(ev) {
          acc
        } else {
          reach(@engine.evar_concl(sigma.find_undefined(ev)), acc.insert(ev))
        }
      })
    }

    let evs = cs.fold(init=@sorted_set.SortedSet::empty(), (acc, c) => {
      reach(c, acc)
    })
    // The problems on the evars of the terms, whose evars are then needed
    // too
    fn add_pbs(
      evs : @sorted_set.SortedSet[Int32],
      pbs : @list.List[@engine.EvarConstraint],
      l : @list.List[(@engine.EvarConstraint, @sorted_set.SortedSet[Int32])],
    ) -> (@sorted_set.SortedSet[Int32], @list.List[@engine.EvarConstraint]) raise {
      match l {
        Empty => (evs, pbs)
        More((pb, pb_evs), tail=rest) =>
          if pb_evs.any(ev => evs.contains(ev)) {
            let (_, _, t1, t2) = pb
            let evs2 = reach(t2, reach(t1, evs))
            // New evars may make previously skipped problems relevant
            if evar_set_equal(evs, evs2) {
              add_pbs(evs, pbs.prepend(pb), rest)
            } else {
              add_pbs(evs2, @list.List([]), new_pbs)
            }
          } else {
            add_pbs(evs, pbs, rest)
          }
      }
    }

    let (evs, pbs) = add_pbs(evs, @list.List([]), new_pbs)
    let pbs = pbs.rev()
    // The evars whose context is the one of the goal (the common case)
    // only need their type to be normalized, as their context lives in
    // [base]. Normalizing their whole information would cost the size of
    // the goal's context for each evar of each rule. Evars created under
    // binders have a larger context, which may mention evars of [sigma]
    // defined during the interpretation of the terms: these are normalized
    // entirely.
    let nf_concl = (evi : @engine.EvarInfo) => {
      if !physical_equal(@engine.evar_hyps(evi), goal_hyps) {
        @engine.nf_evar_info(sigma, evi)
      } else {
        let concl = @engine.evar_concl(evi)
        let concl2 = nf_evars_univs(sigma, concl)
        if physical_equal(concl2, concl) {
          evi
        } else {
          @engine.map_evar_info(
            c => if physical_equal(c, concl) { concl2 } else { c },
            evi,
          )
        }
      }
    }
    let evars = evs.fold(init=@list.List([]), (acc, ev) => {
      acc.prepend((ev, nf_concl(sigma.find_undefined(ev))))
    })
    let univs = cs.fold(
      init=(@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty()),
      universes_of_nf,
    )
    let univs = evars.fold(init=univs, (acc, evi) => {
      universes_of_nf(acc, @engine.evar_concl(evi.1))
    })
    let univs = pbs.fold(init=univs, (acc, pb) => {
      let (_, _, t1, t2) = pb
      universes_of_nf(universes_of_nf(acc, t1), t2)
    })
    {
      ext_evars: evars,
      ext_typeclass_evars: evs.intersection(sigma.get_typeclass_evars()),
      ext_conv_pbs: pbs,
      ext_univs: univ_extension(univs),
    }
  }
}

///|
/// [Evar.print ev]
fn evar_print(ev : Int32) -> @lib.Pp {
  @lib.str("?X") + @lib.int(ev)
}

///|
/// [extend_evar_map sigma ext] adds the evars, universes and constraints of
/// [ext] to [sigma], which must extend the [base] of [ext] and not contain
/// the evars of [ext].
pub fn extend_evar_map(
  sigma : @engine.EvarMap,
  ext : EvarMapExtension,
) -> @engine.EvarMap raise {
  let add = (sigma : @engine.EvarMap, evevi : (Int32, @engine.EvarInfo)) => {
    let (ev, evi) = evevi
    if sigma.mem(ev) {
      @lib.anomaly(
        @lib.str("extend_evar_map: evar ") +
        evar_print(ev) +
        @lib.str(" already present."),
      )
    }
    sigma.add(ev, evi)
  }
  let sigma = ext.ext_evars.fold(init=sigma, add)
  let sigma = if ext.ext_typeclass_evars.is_empty() {
    sigma
  } else {
    sigma.set_typeclass_evars(
      ext.ext_typeclass_evars.union(sigma.get_typeclass_evars()),
    )
  }
  let sigma = ext.ext_conv_pbs.fold(init=sigma, (sigma, pb) => {
    sigma.add_conv_pb(pb)
  })
  extend_universes(sigma, ext.ext_univs)
}

///|
/// [all_ok _ _] (raising, to be the default of [ok])
#warnings("-unused_error_type")
fn all_ok(_c : @kernel.Constr, _sigma : @engine.EvarMap) -> Bool raise {
  true
}

///|
/// [proj_nparams env c]
fn proj_nparams(env : @kernel.Env, c : @kernel.KerPair) -> Int32 {
  match @pretyping.Structure::projection_nparams(env, c) {
    Some(n) => 1 + n
    None => 0
  }
}

///|
/// [isRigid sigma c]
fn is_rigid(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, c) {
    Prod(_)
    | Sort(_)
    | Lambda(_)
    | Case(_)
    | Fix(_)
    | CoFix(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_) => true
    Rel(_)
    | Var(_)
    | Meta(_)
    | Evar(_)
    | Cast(_)
    | LetIn(_)
    | App(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Proj(_) => false
  }
}

///|
/// [hole_var]
let hole_var : @kernel.Constr = Var("_")

///|
/// [pr_constr_pat env sigma c]: [c] with its evars printed as [_].
pub fn pr_constr_pat(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c0 : @kernel.Constr,
) -> @lib.Pp raise {
  fn wipe_evar(c : @kernel.Constr) -> @kernel.Constr {
    if c is Evar(_) {
      hole_var
    } else {
      @kernel.map_constr(wipe_evar, c)
    }
  }

  @printing.pr_constr_env(env, sigma, wipe_evar(c0))
}

///|
/// [pr_econstr_pat env sigma c]: [c] with its evars printed as [_].
pub fn pr_econstr_pat(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c0 : @kernel.Constr,
) -> @lib.Pp raise {
  // [ehole_var]
  let ehole_var = @engine.mk_var("_")
  fn wipe_evar(c : @kernel.Constr) -> @kernel.Constr {
    if @engine.is_evar(sigma, c) {
      ehole_var
    } else {
      @engine.map_e(sigma, wipe_evar, c)
    }
  }

  let dummy_decl = {
    let dummy_prod = @kernel.Constr::Prod(
      @kernel.BinderAnnot::make(Anonymous, Relevant),
      @kernel.mk_prop,
      @kernel.mk_prop,
    )
    let na = @engine.dest_var(sigma, ehole_var)
    @kernel.NamedDecl::NLocalAssum(na, Relevant, dummy_prod)
  }
  let env = env.push_named(ProofVar, dummy_decl)
  @printing.pr_econstr_env(env, sigma, wipe_evar(c0))
}

///|
/// [List.firstn n l]
fn[A] list_firstn(n : Int32, ol : @list.List[A]) -> @list.List[A] raise {
  fn aux(
    acc : @list.List[A],
    n : Int32,
    l : @list.List[A],
  ) -> @list.List[A] raise {
    match (n, l) {
      (0, Empty) => ol
      (0, More(_)) => acc.rev()
      (n, More(h, tail=t)) => aux(acc.prepend(h), n - 1, t)
      _ => raise Failure("firstn")
    }
  }

  aux(@list.List([]), n, ol)
}

///|
/// [evars_for_FO ~hack ~rigid env ise0 c0]: turn (new) evars into metas.
fn evars_for_FO(
  hack~ : Bool,
  rigid~ : (Int32) -> Bool,
  env : @kernel.Env,
  ise0 : @engine.EvarMap,
  c0 : @kernel.Constr,
) -> (@pretyping.Meta, @kernel.Constr) raise {
  let metas = Ref(@pretyping.Meta::empty())
  let sigma = Ref(ise0)
  let nenv = env_size(env) + (if hack { 1 } else { 0 })
  fn put(c : @kernel.Constr) -> @kernel.Constr raise {
    match @engine.kind(sigma.val, c) {
      Evar(k, a) => {
        if rigid(k) {
          return @engine.map_e(sigma.val, put, c)
        }
        let evi = sigma.val.find_undefined(k)
        let max_ = if a.length() - nenv > 0 { a.length() - nenv } else { 0 }
        let dc = list_firstn(max_, @engine.evar_filtered_context(evi))
        // [mkNamedLetIn !sigma x (put b) (put t) c] and [mkNamedProd !sigma
        // x (put t) c]: right-to-left evaluation of the arguments ([put]
        // updates [sigma])
        let abs_dc = (
          dc : (@list.List[@kernel.Constr], @kernel.Constr),
          decl : @kernel.NamedDecl,
        ) => {
          let (d, c) = dc
          match decl {
            NLocalDef(x, r, b, t) => {
              let t = put(t)
              let b = put(b)
              (d, @engine.mk_named_letin(sigma.val, x, r, b, t, c))
            }
            NLocalAssum(x, r, t) => {
              let t = put(t)
              (
                d.prepend(@engine.mk_var(x)),
                @engine.mk_named_prod(sigma.val, x, r, t, c),
              )
            }
          }
        }
        // [Context.Named.fold_inside] is [List.fold_left]
        let (a, t) = dc.fold(
          init=(@list.List([]), put(@engine.evar_concl(evi))),
          abs_dc,
        )
        let m = @engine.new_meta()
        metas.val = @pretyping.Meta::meta_declare(m, t, metas.val)
        sigma.val = sigma.val.define_(k, @engine.applist(@engine.mk_meta(m), a))
        put(c)
      }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(
          tv,
          c => @engine.kind(sigma.val, c),
          _ => true,
          put,
        )
      _ => @engine.map_e(sigma.val, put, c)
    }
  }

  let c1 = put(c0)
  (metas.val, c1)
}

///|
/// [mk_tpattern ?p_origin ?(hack=false) ?(ok = all_ok) ?ext ~rigid env t
/// dir p tpatterns]: compile a match pattern from a term; [t] is the term
/// to fill. [p_origin] can be passed to obtain a better error message.
fn mk_tpattern_gen(
  p_origin? : (SsrDir, @kernel.Constr),
  hack~ : Bool = false,
  ok~ : (@kernel.Constr, @engine.EvarMap) -> Bool raise = all_ok,
  ext? : EvarMapExtension,
  rigid~ : (Int32) -> Bool,
  env : @kernel.Env,
  t : @kernel.Constr,
  dir : SsrDir,
  p : @kernel.Constr,
  tpats : Tpatterns,
) -> Tpatterns raise {
  let { tpat_sigma, tpat_pats: pats, } = tpats
  let ise = match ext {
    None => tpat_sigma
    Some(ext) => extend_evar_map(tpat_sigma, ext)
  }
  let (k, f, a) = {
    let (f, a) = @pretyping.whd_betaiota_stack(env, ise, p)
    match @engine.kind(ise, f) {
      Const(p, _) => {
        let np = proj_nparams(env, p)
        if np == 0 || np > a.length() {
          (KpatConst, f, a)
        } else {
          let (a1, a2) = list_chop(np, a)
          (KpatProj(p), @engine.applist(f, a1), a2)
        }
      }
      Proj(p, _, _) => (KpatProj(env.projection_repr_constant(p.repr)), f, a)
      Var(_) | Ind(_) | Construct(_) => (KpatFixed, f, a)
      Evar(k, _) =>
        if rigid(k) {
          (KpatEvar(k), f, a)
        } else if !a.is_empty() {
          (KpatFlex, f, a)
        } else {
          match p_origin {
            None => @lib.user_err(@lib.str("indeterminate pattern"))
            Some((dir, rule)) =>
              errorstrm(
                @lib.str("indeterminate ") +
                pr_dir_side(dir) +
                @lib.str(" in ") +
                pr_econstr_pat(env, ise, rule),
              )
          }
        }
      LetIn(_, v, _, b) =>
        if b != @engine.mk_rel(1) {
          (KpatLet, f, a)
        } else {
          (KpatFlex, v, a)
        }
      Lambda(_) => (KpatLam, f, a)
      _ => (KpatRigid, f, a)
    }
  }
  let aa = a.to_array()
  let p2 = evars_for_FO(hack~, rigid~, env, ise, @kernel.mk_app(f, aa))
  let pat = {
    up_k: k,
    up_FO: p2,
    up_f: f,
    up_a: aa,
    up_ok: ok,
    up_dir: dir,
    up_t: t,
    up_ext: ext,
  }
  { tpat_sigma, tpat_pats: pats.concat(@list.List([pat])), }
}

///|
/// [List.chop n l]
fn[A] list_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  let acc = []
  let mut l = l
  for _ in 0..<n {
    match l {
      More(x, tail=t) => {
        acc.push(x)
        l = t
      }
      Empty => raise Failure("List.chop")
    }
  }
  (@list.List(acc), l)
}

///|
/// [mk_tpattern ?p_origin ?ok ?ext ~rigid env t dir p tpatterns] (the clean
/// interface for external use): compiles the term [p] living in [env] and
/// the evar map of [tpatterns] (extended by [ext]) into a [tpattern]
/// holding the (proof) term [t] and the direction [dir], added at the end
/// of [tpatterns]; [ok] filters occurrences (see ssrmatching.mli).
pub fn mk_tpattern(
  p_origin? : (SsrDir, @kernel.Constr),
  ok? : (@kernel.Constr, @engine.EvarMap) -> Bool raise,
  ext? : EvarMapExtension,
  rigid~ : (Int32) -> Bool,
  env : @kernel.Env,
  t : @kernel.Constr,
  dir : SsrDir,
  p : @kernel.Constr,
  tpatterns : Tpatterns,
) -> Tpatterns raise {
  match ok {
    None => mk_tpattern_gen(p_origin?, ext?, rigid~, env, t, dir, p, tpatterns)
    Some(ok) =>
      mk_tpattern_gen(p_origin?, ok~, ext?, rigid~, env, t, dir, p, tpatterns)
  }
}

///|
/// [ungen_upat lhs (c, sigma, t) u]: specialize a pattern after a
/// successful match: assign a precise head kind and arity for Proj and Flex
/// patterns.
fn ungen_upat(
  lhs : @kernel.Constr,
  cst : (Bool, @engine.EvarMap, @kernel.Constr),
  u : Tpattern,
) -> (Bool, @engine.EvarMap, Tpattern) raise {
  let (c, sigma, t) = cst
  let (f, a) = safe_dest_app(sigma, lhs)
  let k = match f {
    Var(_) | Ind(_) | Construct(_) => KpatFixed
    Const(_) => KpatConst
    Evar(k, _) => if sigma.is_defined(k) { raise NoMatch } else { KpatEvar(k) }
    // FIXME: why do we observe defined evars here?
    LetIn(_) => KpatLet
    Lambda(_) => KpatLam
    _ => KpatRigid
  }
  (
    c,
    sigma,
    {
      ..u,
      up_k: k,
      up_FO: (@pretyping.Meta::empty(), lhs),
      up_f: f,
      up_a: a,
      up_t: t,
    },
  )
}

///|
/// [nb_cs_proj_args env ise pc f u]
fn nb_cs_proj_args(
  env : @kernel.Env,
  ise : @engine.EvarMap,
  pc : @kernel.KerPair,
  f : @kernel.Constr,
  _u : Tpattern,
) -> Int32 raise {
  let na = (k : @pretyping.ValuePattern) => {
    let sol = match
      @pretyping.CanonicalSolution::find(env, ise, (ConstRef(pc), k)) {
      Some((_, sol)) => sol
      None => raise @clib.NotFound
    }
    let n = sol.cvalue_arguments.length()
    @pretyping.debug_canonical_structures(() => {
      let field = (label : String, pp : @lib.Pp) => {
        @lib.hov(2, @lib.str(label) + @lib.str(":") + @lib.spc() + pp)
      }
      @lib.v(
        0,
        @lib.str("ssrmatching canonical projection arity") +
        @lib.fnl() +
        field(
          "projection",
          @library.Nametab::pr_global_env(
            @sorted_set.SortedSet::empty(),
            ConstRef(pc),
          ),
        ) +
        @lib.fnl() +
        field("key", k.print()) +
        @lib.fnl() +
        field(
          "instance",
          @lib.hov(
            1,
            @engine.Internal::print_constr_env(env, ise, sol.constant),
          ),
        ) +
        @lib.fnl() +
        field(
          "registered body",
          @lib.hov(1, @engine.Internal::print_constr_env(env, ise, sol.body)),
        ) +
        @lib.fnl() +
        field("stored key arg count", @lib.int(n)),
      )
    })
    n
  }
  (fn() raise {
    match @engine.kind(ise, f) {
      Prod(_) => na(Prod_cs)
      Sort(s) => na(Sort_cs(@engine.ESorts::quality_or_set(ise, s)))
      // The projection itself: its parameters and the record are arguments
      // of the constant but not of the primitive projection
      Const(c2, _) if c2 == pc => proj_nparams(env, pc)
      Proj(c2, _, _) if env.projection_repr_constant(c2.repr) == pc => 0
      // A value which is a primitive projection: the first argument of the
      // key is the record, which is not an argument of [f] ...
      Proj(c2, _, _) => na(Proj_cs(c2.repr)) - 1
      // ... unless [f] is the compatibility constant of the projection,
      // which is also applied to the parameters of the record
      Const(c2, _) if @pretyping.PrimitiveProjections::mem(c2) => {
        let p = match @pretyping.PrimitiveProjections::find_opt(c2) {
          Some(p) => p
          None => abort("Ssrmatching.nb_cs_proj_args: Option.get")
        }
        na(Proj_cs(p)) + p.npars
      }
      Var(_) | Ind(_) | Construct(_) | Const(_) =>
        na(Const_cs(@engine.dest_ref(ise, f).0))
      _ => -1
    }
  })() catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => -1
    e => raise e
  }
}

///|
/// [isEvar_k ise k f]
fn is_evar_k(ise : @engine.EvarMap, k : Int32, f : @kernel.Constr) -> Bool {
  match @engine.kind(ise, f) {
    Evar(k2, _) => k == k2
    _ => false
  }
}

///|
/// [nb_args sigma c]
fn nb_args(sigma : @engine.EvarMap, c : @kernel.Constr) -> Int32 {
  match @engine.kind(sigma, c) {
    App(_, a) => a.length()
    _ => 0
  }
}

///|
/// [mkSubArg i a]
fn mk_sub_arg(i : Int32, a : Array[@kernel.Constr]) -> Array[@kernel.Constr] {
  if i == a.length() {
    a
  } else {
    a[0:i].to_owned()
  }
}

///|
/// [mkSubApp f i a]
fn mk_sub_app(
  f : @kernel.Constr,
  i : Int32,
  a : Array[@kernel.Constr],
) -> @kernel.Constr {
  if i == 0 {
    f
  } else {
    @kernel.mk_app(f, mk_sub_arg(i, a))
  }
}

///|
/// [splay_app ise c]
fn splay_app(
  ise : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr]) {
  fn loop_(
    c : @kernel.Constr,
    a : Array[@kernel.Constr],
  ) -> (@kernel.Constr, Array[@kernel.Constr]) {
    match @engine.kind(ise, c) {
      App(f, a2) => loop_(f, a2 + a)
      Cast(c2, _, _) => loop_(c2, a)
      _ => (c, a)
    }
  }

  match @engine.kind(ise, c) {
    App(f, a) => loop_(f, a)
    Cast(_) | Evar(_) => loop_(c, [])
    _ => (c, [])
  }
}

///|
/// [filter_upat env sigma i0 f n u fpats]
fn filter_upat(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  i0 : Ref[Int32],
  f : @kernel.Constr,
  n : Int32,
  u : Tpattern,
  fpats : @list.List[(Tpattern, Int32)],
) -> @list.List[(Tpattern, Int32)] raise {
  let na = u.up_a.length()
  if n < na {
    return fpats
  }
  let np = match u.up_k {
    KpatConst if @engine.eq_constr_nounivs(sigma, u.up_f, f) => na
    KpatFixed if @engine.eq_constr_nounivs(sigma, u.up_f, f) => na
    KpatEvar(k) if is_evar_k(sigma, k, f) => na
    KpatLet if @engine.is_letin(sigma, f) => na
    KpatLam if @engine.is_lambda(sigma, f) => na
    KpatRigid if is_rigid(sigma, f) => na
    KpatFlex => na
    KpatProj(pc) => {
      let np = na + nb_cs_proj_args(env, sigma, pc, f, u)
      if n < np {
        -1
      } else {
        np
      }
    }
    _ => -1
  }
  if np < na {
    return fpats
  }
  if i0.val < np {
    i0.val = n
  }
  fpats.prepend((u, np))
}

///|
/// [eq_prim_proj env sigma c t]
fn eq_prim_proj(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.KerPair,
  t : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, t) {
    Proj(p, _, _) => env.projection_repr_constant(p.repr) == c
    _ => false
  }
}

///|
/// [proj_nargs env sigma pc f]: the parameters and the record of a
/// projection are arguments of its constant but not of the primitive
/// projection: the number of such arguments of the head [f] of an
/// application of [pc].
fn proj_nargs(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pc : @kernel.KerPair,
  f : @kernel.Constr,
) -> Int32 {
  match @engine.kind(sigma, f) {
    Proj(_) => 0
    _ => proj_nparams(env, pc)
  }
}

///|
/// [filter_upat_FO env sigma i0 f n u fpats]
fn filter_upat_FO(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  i0 : Ref[Int32],
  f : @kernel.Constr,
  n : Int32,
  u : Tpattern,
  fpats : @list.List[(Tpattern, Int32)],
) -> @list.List[(Tpattern, Int32)] {
  let np = nb_args(sigma, u.up_FO.1)
  let np = match u.up_k {
    KpatProj(pc) if @engine.is_ref_x(env, sigma, ConstRef(pc), f) ||
      eq_prim_proj(env, sigma, pc, f) => {
      // The pattern and [f] may be different forms of the projection
      let (fp, _) = @engine.decompose_app_e(sigma, u.up_f)
      np - proj_nargs(env, sigma, pc, fp) + proj_nargs(env, sigma, pc, f)
    }
    _ => np
  }
  if n < np {
    return fpats
  }
  let ok = match u.up_k {
    KpatConst => @engine.eq_constr_nounivs(sigma, u.up_f, f)
    KpatFixed => @engine.eq_constr_nounivs(sigma, u.up_f, f)
    KpatEvar(k) => is_evar_k(sigma, k, f)
    KpatLet => @engine.is_letin(sigma, f)
    KpatLam => @engine.is_lambda(sigma, f)
    KpatRigid => is_rigid(sigma, f)
    KpatProj(pc) =>
      @engine.is_ref_x(env, sigma, ConstRef(pc), f) ||
      eq_prim_proj(env, sigma, pc, f)
    KpatFlex => {
      i0.val = n
      true
    }
  }
  if ok {
    if i0.val < np {
      i0.val = np
    }
    fpats.prepend((u, np))
  } else {
    fpats
  }
}

///|
/// [exception FoundUnif of (bool * evar_map * tpattern)]: the evar map
/// carries the universe state obtained by the match.
priv suberror FoundUnif {
  FoundUnif((Bool, @engine.EvarMap, Tpattern))
}

///|
/// [dont_impact_evars_in sigma0 cl]
fn dont_impact_evars_in(
  sigma0 : @engine.EvarMap,
  cl : @kernel.Constr,
) -> (@engine.EvarMap) -> Bool {
  let evs_in_cl = @engine.evars_of_term(sigma0, cl)
  sigma => {
    evs_in_cl.all(k => {
      let _ = sigma.find_undefined(k) catch { _ => return false }
      true
    })
  }
}

///|
/// [upat_ise ise]: the evars and universes specific to a pattern are only
/// added to the evar map when this pattern is considered. [None] if its
/// universes are not compatible with the current universe state: the
/// pattern cannot match.
fn upat_ise(ise : @engine.EvarMap) -> (Tpattern) -> @engine.EvarMap? raise {
  let cache : Ref[@list.List[(Tpattern, @engine.EvarMap?)]] = Ref(
    @list.List([]),
  )
  u => {
    match u.up_ext {
      None => Some(ise)
      Some(ext) => {
        // [List.assq_opt u !cache]
        for entry in cache.val {
          if physical_equal(entry.0, u) {
            return entry.1
          }
        }
        let ise_u = Some(extend_evar_map(ise, ext)) catch {
          e if @lib.CErrors::noncritical(e) => None
          e => raise e
        }
        cache.val = cache.val.prepend((u, ise_u))
        ise_u
      }
    }
  }
}

///|
/// [filter_upats upat_ise filter upats] ([List.fold_right], so the
/// patterns are filtered from the last one)
fn filter_upats(
  upat_ise : (Tpattern) -> @engine.EvarMap? raise,
  filter : (@engine.EvarMap, Tpattern, @list.List[(Tpattern, Int32)]) -> @list.List[
    (Tpattern, Int32),
  ] raise,
  upats : @list.List[Tpattern],
) -> @list.List[(Tpattern, Int32)] raise {
  upats
  .rev()
  .fold(init=@list.List([]), (fpats, u) => {
    match upat_ise(u) {
      None => fpats
      Some(ise) => filter(ise, u, fpats)
    }
  })
}

///|
/// [do_once r f] calls [f] and updates the ref only once.
pub fn[A] do_once(r : Ref[A?], f : () -> A raise?) -> Unit raise? {
  match r.val {
    Some(_) => ()
    None => r.val = Some(f())
  }
}

///|
/// [assert_done r] returns the content of [r].
pub fn[A] assert_done(r : Ref[A?]) -> A raise {
  match r.val {
    Some(x) => x
    None => @lib.anomaly(@lib.str("do_once never called."))
  }
}

///|
/// [type 'a find_P = env -> UState.t -> EConstr.t -> int -> k:subst ->
/// 'a * UState.t]: [findP env us t i k] finds the next occurrence of a
/// tpattern and calls [k] to map the subterm matched (the labelled [~k] is
/// the last positional argument).
pub type FindP[A] = (@kernel.Env, @engine.UState, @kernel.Constr, Int32, Subst) -> (
  A,
  @engine.UState,
) raise

///|
/// [type conclude = unit -> EConstr.t * ssrdir * (bool * evar_map *
/// EConstr.t)]
pub type Conclude = () -> (
  @kernel.Constr,
  SsrDir,
  (Bool, @engine.EvarMap, @kernel.Constr),
) raise

// We are forced to duplicate code between the FO/HO matching because we
// have to work around several kludges in unify.ml:
//  - w_unify drops into second-order unification when the pattern is an
//    application whose head is a meta.
//  - w_unify tries to unify types without subsumption when the pattern
//    head is an evar or meta (e.g., it fails on ?1 = nat when ?1 : Type).
//  - w_unify expands let-in (zeta conversion) eagerly, whereas we want to
//    match a head let rigidly.

///|
/// [match_upats_FO upats env sigma0 ise orig_c]
fn match_upats_FO(
  upats : @list.List[Tpattern],
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  ise : @engine.EvarMap,
  orig_c : @kernel.Constr,
) -> Unit raise {
  let dont_impact_evars = dont_impact_evars_in(sigma0, orig_c)
  let upat_ise = upat_ise(ise)
  fn loop_(c : @kernel.Constr) -> Unit raise {
    let (f, a) = splay_app(ise, c)
    let i0 = Ref(-1)
    let fpats = filter_upats(
      upat_ise,
      (ise, u, fpats) => filter_upat_FO(env, ise, i0, f, a.length(), u, fpats),
      upats,
    )
    while i0.val >= 0 {
      let i = i0.val
      i0.val = -1
      let c2 = mk_sub_app(f, i, a)
      let one_match = (unp : (Tpattern, Int32)) => {
        let (u, np) = unp
        let skip = if i <= np {
          i < np
        } else if u.up_k is KpatFlex {
          i0.val = i - 1
          false
        } else {
          if i0.val < np {
            i0.val = np
          }
          true
        }
        if skip || !@engine.Vars::closed0(ise, c2) {
          ()
        } else {
          (fn() raise {
            let ise = match upat_ise(u) {
              Some(ise) => ise
              None => abort("Ssrmatching.match_upats_FO: Option.get")
            }
            match u.up_k {
              KpatFlex => {
                let kludge = v => {
                  @engine.mk_lambda(
                    @kernel.BinderAnnot::make(
                      Anonymous,
                      @engine.ERelevance::relevant(),
                    ),
                    @engine.mk_prop,
                    v,
                  )
                }
                let (metas, p_FO) = u.up_FO
                unif_FO(env, ise, metas, kludge(p_FO), kludge(c2))
              }
              KpatLet => {
                let kludge = (vla : @kernel.Constr) => {
                  let (vl, a) = safe_dest_app(ise, vla)
                  let (x, v, t, b) = @engine.dest_letin(ise, vl)
                  @kernel.mk_app(@engine.mk_lambda(x, t, b), [v] + a)
                }
                let (metas, p_FO) = u.up_FO
                unif_FO(env, ise, metas, kludge(p_FO), kludge(c2))
              }
              _ => {
                let (metas, p_FO) = u.up_FO
                unif_FO(env, ise, metas, p_FO, c2)
              }
            }
            // Unify again using HO to assign evars
            let ise2 = if u.up_k is KpatConst {
              (fn() raise {
                let ise = unif_HO(env, ise, u.up_f, f)
                unif_HO_args(env, ise, u.up_a, i - u.up_a.length(), a)
              })() catch {
                e if @lib.CErrors::noncritical(e) => raise NoMatch
                e => raise e
              }
            } else {
              let p = @kernel.mk_app(u.up_f, u.up_a)
              unif_HO(env, ise, p, c2) catch {
                e if @lib.CErrors::noncritical(e) => raise NoMatch
                e => raise e
              }
            }
            let lhs = mk_sub_app(f, i, a)
            let pt2 = unif_end(env, sigma0, ise2, u.up_t, s => (u.up_ok)(lhs, s))
            if option_legacy_fo_unif() ||
              evar_set_equal(
                @engine.evars_of_term(ise2, @kernel.mk_app(u.up_f, u.up_a)),
                @engine.evars_of_term(ise2, lhs),
              ) {
              raise FoundUnif(ungen_upat(lhs, pt2, u))
            } else {
              pp(() => {
                @lib.str("not ground") +
                pr_econstr_pat(env, ise2, @kernel.mk_app(u.up_f, u.up_a))
              })
              raise NoMatch
            }
          })() catch {
            FoundUnif((_, s, _)) as sig_u if dont_impact_evars(s) => raise sig_u
            e if @lib.Loc::strip(e) is @clib.NotFound =>
              @lib.anomaly(@lib.str("incomplete ise in match_upats_FO."))
            e if @lib.CErrors::noncritical(e) =>
              pp(() => @lib.str("FO fail: ") + @lib.CErrors::print_no_report(e))
            e => raise e
          }
        }
      }
      fpats.each(one_match)
    }
    iter_constr_LR(ise, loop_, f)
    a.each(loop_)
  }

  loop_(orig_c) catch {
    e if @lib.Loc::strip(e) is @clib.InvalidArgument(_) =>
      @lib.anomaly(@lib.str("IN FO."))
    e => raise e
  }
}

///|
/// [match_upats_HO ~on_instance upats env sigma0 ise c]: whether some match
/// failed because of type classes.
fn match_upats_HO(
  on_instance~ : ((Bool, @engine.EvarMap, Tpattern)) -> Unit raise,
  upats : @list.List[Tpattern],
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  ise : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool raise {
  let dont_impact_evars = dont_impact_evars_in(sigma0, c)
  let upat_ise = upat_ise(ise)
  let it_did_match = Ref(false)
  let failed_because_of_TC = Ref(false)
  fn aux(
    upats : @list.List[Tpattern],
    env : @kernel.Env,
    sigma0 : @engine.EvarMap,
    ise : @engine.EvarMap,
    c : @kernel.Constr,
  ) -> Unit raise {
    let (f, a) = splay_app(ise, c)
    let i0 = Ref(-1)
    let fpats = filter_upats(
      upat_ise,
      (ise, u, fpats) => filter_upat(env, ise, i0, f, a.length(), u, fpats),
      upats,
    )
    while i0.val >= 0 {
      let i = i0.val
      i0.val = -1
      let one_match = (unp : (Tpattern, Int32)) => {
        let (u, np) = unp
        let skip = if i <= np {
          i < np
        } else if u.up_k is KpatFlex {
          i0.val = i - 1
          false
        } else {
          if i0.val < np {
            i0.val = np
          }
          true
        }
        if skip {
          ()
        } else {
          (fn() raise {
            let ise = match upat_ise(u) {
              Some(ise) => ise
              None => abort("Ssrmatching.match_upats_HO: Option.get")
            }
            let ise2 = match u.up_k {
              KpatFixed | KpatConst =>
                // Ensure universe instances are unified
                unif_HO(env, ise, u.up_f, f)
              KpatEvar(_) => {
                let pka = @engine.expand_existential(
                  ise,
                  @engine.dest_evar(ise, u.up_f),
                )
                let ka = @engine.expand_existential(
                  ise,
                  @engine.dest_evar(ise, f),
                )
                // [List.fold_left2]: the common prefix is folded before
                // the length mismatch is detected
                let n = if pka.length() < ka.length() {
                  pka.length()
                } else {
                  ka.length()
                }
                let mut ise = ise
                for j in 0..<n {
                  ise = unif_HO(env, ise, pka[j], ka[j])
                }
                if pka.length() != ka.length() {
                  raise @clib.InvalidArgument("List.fold_left2")
                }
                ise
              }
              KpatLet => {
                let (x, v, t, b) = @engine.dest_letin(ise, f)
                let (_, pv, _, pb) = @engine.dest_letin(ise, u.up_f)
                let ise2 = unif_HO(env, ise, pv, v)
                unif_HO(@engine.push_rel(LocalAssum(x, t), env), ise2, pb, b)
              }
              KpatFlex | KpatProj(_) => {
                let fa = mk_sub_app(f, i - u.up_a.length(), a)
                pp(() => {
                  @lib.str("FLEX ") +
                  @printing.pr_econstr_env(env, ise, u.up_f) +
                  @lib.str(" = ") +
                  @printing.pr_econstr_env(env, ise, fa)
                })
                match (@engine.kind(ise, f), @engine.kind(ise, u.up_f)) {
                  (Proj(_), _) | (_, Proj(_)) => {
                    // with primitive projections we "lose" parameters so we
                    // unify the type of the arguments to retrieve that
                    // information. The terms are tried first: canonical
                    // structure inference may be what determines the
                    // parameters.
                    let unif_types = (ise : @engine.EvarMap) => {
                      let tuf = @pretyping.get_type_of(
                        lax=true,
                        env,
                        ise,
                        u.up_f,
                      )
                      let tfa = @pretyping.get_type_of(lax=true, env, ise, fa)
                      unif_HO(env, ise, tuf, tfa)
                    }
                    unif_types(unif_HO(env, ise, u.up_f, fa)) catch {
                      e if @lib.CErrors::noncritical(e) =>
                        unif_HO(env, unif_types(ise), u.up_f, fa)
                      e => raise e
                    }
                  }
                  _ => unif_HO(env, ise, u.up_f, fa)
                }
              }
              _ => unif_HO(env, ise, u.up_f, f)
            }
            let ise3 = unif_HO_args(env, ise2, u.up_a, i - u.up_a.length(), a)
            let lhs = mk_sub_app(f, i, a)
            let pt2 = unif_end(env, sigma0, ise3, u.up_t, s => (u.up_ok)(lhs, s))
            on_instance(ungen_upat(lhs, pt2, u))
          })() catch {
            FoundUnif((_, s, _)) as sig_u if dont_impact_evars(s) => raise sig_u
            e if @lib.Loc::strip(e) is NoProgress => it_did_match.val = true
            e if @lib.Loc::strip(e)
              is @pretyping.PretypeError(_, _, UnsatisfiableConstraints(_)) =>
              failed_because_of_TC.val = true
            e if @lib.CErrors::noncritical(e) => ()
            e => raise e
          }
        }
      }
      fpats.each(one_match)
    }
    iter_constr_LR(ise, x => aux(upats, env, sigma0, ise, x), f)
    a.each(x => aux(upats, env, sigma0, ise, x))
  }

  aux(upats, env, sigma0, ise, c)
  if it_did_match.val {
    raise NoProgress
  }
  failed_because_of_TC.val
}

///|
/// [fixed_upat evd u]
fn fixed_upat(evd : @engine.EvarMap, u : Tpattern) -> Bool {
  match u.up_k {
    KpatFlex | KpatEvar(_) | KpatProj(_) => false
    _ => !@engine.occur_existential(evd, u.up_t)
  }
}

///|
/// [uniquize l]
fn uniquize(
  l : @list.List[(Bool, @engine.EvarMap, Tpattern)],
) -> @list.List[(Bool, @engine.EvarMap, Tpattern)] {
  match l {
    Empty => @list.List([])
    More(x, tail=xs) => {
      let (_, sigma, { up_f: f, up_a: a, up_t: t, .. }) = x
      let nf_evar = (sigma : @engine.EvarMap, c : @kernel.Constr) => {
        @engine.nf_evar(sigma, c)
      }
      let equal = (
        sigma1 : @engine.EvarMap,
        sigma2 : @engine.EvarMap,
        c1 : @kernel.Constr,
        c2 : @kernel.Constr,
      ) => @kernel.eq_constr(nf_evar(sigma1, c1), nf_evar(sigma2, c2))
      let neq = (y : (Bool, @engine.EvarMap, Tpattern)) => {
        let (_, sigma1, { up_f: f1, up_a: a1, up_t: t1, .. }) = y
        !(equal(sigma, sigma1, t, t1) &&
        equal(sigma, sigma1, f, f1) &&
        array_for_all2((c1, c2) => equal(sigma, sigma1, c1, c2), a, a1))
      }
      uniquize(xs.filter(neq)).prepend(x)
    }
  }
}

///|
/// [CArray.for_all2 f v1 v2] (from the last index down)
fn[A, B] array_for_all2(
  f : (A, B) -> Bool,
  v1 : Array[A],
  v2 : Array[B],
) -> Bool {
  if v1.length() != v2.length() {
    return false
  }
  for i = v1.length() - 1; i >= 0; i = i - 1 {
    if !f(v1[i], v2[i]) {
      return false
    }
  }
  true
}

///|
/// [occ_state]
priv struct OccState {
  max_occ : Int32
  nocc : Int32
  /// immutable after creation
  occ_set : Array[Bool]
  use_occ : Bool
  skip_occ : Bool
}

///|
/// [create_occ_state occ]
fn create_occ_state(occ : Occ) -> OccState raise {
  let (use_occ, occ_list) = match occ {
    Some((true, ol)) => (ol.is_empty(), ol)
    Some((false, ol)) => (!ol.is_empty(), ol)
    None => (false, @list.List([]))
  }
  let max_occ = occ_list
    .rev()
    .fold(init=0, (acc, i) => if i > acc { i } else { acc })
  let occ_set = Array::make(max_occ, !use_occ)
  occ_list.each(i => {
    if i < 1 {
      raise @clib.InvalidArgument("index out of bounds")
    }
    occ_set[i - 1] = use_occ
  })
  let skip_occ = if max_occ == 0 { use_occ } else { false }
  { max_occ, nocc: 0, occ_set, skip_occ, use_occ, }
}

///|
/// [subst_occ occ_ref]: counts one more occurrence; whether it is selected.
fn subst_occ(occ_ref : Ref[OccState]) -> Bool {
  let occ = occ_ref.val
  let { nocc, max_occ, occ_set, use_occ, .. } = occ
  let nocc = nocc + 1
  occ_ref.val = { ..occ_ref.val, nocc, }
  if nocc == max_occ {
    occ_ref.val = { ..occ_ref.val, skip_occ: use_occ, }
  }
  if nocc <= max_occ {
    occ_set[nocc - 1]
  } else {
    !use_occ
  }
}

///|
/// [match_constr_universes env sigma x y]
fn match_constr_universes(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.EvarMap? raise {
  match @engine.eq_constr_universes(env, sigma, x, y) {
    None => None
    Some(pbs) =>
      Some(sigma.add_constraints(pbs)) catch {
        e =>
          match @lib.Loc::strip(e) {
            @kernel.UniverseInconsistency(_)
            | @engine.UniversesDiffer
            | @kernel.EliminationErrorExn(_) => None
            _ => raise e
          }
      }
  }
}

///|
/// [match_EQ env sigma (ise, u)]
fn match_EQ(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  iseu : (@engine.EvarMap, Tpattern),
) -> ((@kernel.Constr) -> @engine.EvarMap? raise) raise {
  let (ise, u) = iseu
  match u.up_k {
    KpatLet => {
      let (x, pv, t, pb) = @engine.dest_letin(sigma, u.up_f)
      let env2 = @engine.push_rel(LocalAssum(x, t), env)
      let match_let = (f : @kernel.Constr) => {
        match @engine.kind(ise, f) {
          LetIn(_, v, _, b) =>
            match unif_EQ(env, sigma, pv, v) {
              Some(sigma2) => unif_EQ(env2, sigma2, pb, b)
              None => None
            }
          _ => None
        }
      }
      match_let
    }
    KpatFixed => c => match_constr_universes(env, sigma, u.up_f, c)
    KpatConst => c => match_constr_universes(env, sigma, u.up_f, c)
    KpatLam =>
      c => {
        match @engine.kind(sigma, c) {
          Lambda(_) => unif_EQ(env, sigma, u.up_f, c)
          _ => None
        }
      }
    _ => c => unif_EQ(env, sigma, u.up_f, c)
  }
}

///|
/// [p2t p]
fn p2t(p : Tpattern) -> @kernel.Constr {
  @kernel.mk_app(p.up_f, p.up_a)
}

///|
/// [source env ise upats_origin upats]
fn source(
  env : @kernel.Env,
  ise : @engine.EvarMap,
  upats_origin : (SsrDir, @kernel.Constr)?,
  upats : @list.List[Tpattern],
) -> @lib.Pp raise {
  match (upats_origin, upats) {
    (None, More(p, tail=Empty)) =>
      (if fixed_upat(ise, p) {
        @lib.str("term ")
      } else {
        @lib.str("partial term ")
      }) +
      pr_econstr_pat(env, ise, p2t(p)) +
      @lib.spc()
    (Some((dir, rule)), More(p, tail=Empty)) =>
      @lib.str("The ") +
      pr_dir_side(dir) +
      @lib.str(" of ") +
      pr_econstr_pat(env, ise, rule) +
      @lib.fnl() +
      @lib.ws(4) +
      pr_econstr_pat(env, ise, p2t(p)) +
      @lib.fnl()
    (Some((dir, rule)), _) =>
      @lib.str("The ") +
      pr_dir_side(dir) +
      @lib.str(" of ") +
      pr_econstr_pat(env, ise, rule) +
      @lib.spc()
    (_, Empty) | (None, More(_, tail=More(_))) =>
      @lib.anomaly(@lib.str("mk_tpattern_matcher with no upats_origin."))
  }
}

///|
/// [ssrmatching_failure]
priv enum SsrmatchingFailure {
  SsrTCFail
  SsrMatchFail
  SsrProgressFail
  SsrOccMissing(Int32, Int32, @kernel.Constr)
}

///|
/// [inv_dir dir]
fn inv_dir(dir : SsrDir) -> SsrDir {
  match dir {
    L2R => R2L
    R2L => L2R
  }
}

///|
/// [pr_ssrmatching_failure env sigma upats_origin upats e]
fn pr_ssrmatching_failure(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  upats_origin : (SsrDir, @kernel.Constr)?,
  upats : @list.List[Tpattern],
  e : SsrmatchingFailure,
) -> @lib.Pp raise {
  match e {
    SsrTCFail =>
      source(env, sigma, upats_origin, upats) +
      @lib.strbrk("matches but type classes inference fails")
    SsrMatchFail =>
      source(env, sigma, upats_origin, upats) +
      @lib.str("does not match any subterm of the goal")
    SsrProgressFail => {
      let dir = match upats_origin {
        Some((d, _)) => d
        _ => @lib.anomaly(@lib.str("mk_tpattern_matcher with no upats_origin."))
      }
      @lib.str("all matches of ") +
      source(env, sigma, upats_origin, upats) +
      @lib.str("are equal to the ") +
      pr_dir_side(inv_dir(dir))
    }
    SsrOccMissing(nocc, max_occ, p2) =>
      @lib.str("Only ") +
      @lib.int(nocc) +
      @lib.str(" < ") +
      @lib.int(max_occ) +
      @lib.str(@clib.CString::plural(nocc, " occurrence")) +
      (match upats_origin {
        None => @lib.str(" of") + @lib.spc() + pr_econstr_pat(env, sigma, p2)
        Some((dir, rule)) =>
          @lib.str(" of the ") +
          pr_dir_side(dir) +
          @lib.fnl() +
          @lib.ws(4) +
          pr_econstr_pat(env, sigma, p2) +
          @lib.fnl() +
          @lib.str("of ") +
          pr_econstr_pat(env, sigma, rule)
      })
  }
}

///|
/// [exception SsrMatchingFailure of env * evar_map * (ssrdir * EConstr.t)
/// option * tpattern list * ssrmatching_failure]
priv suberror SsrMatchingFailure {
  SsrMatchingFailure(
    @kernel.Env,
    @engine.EvarMap,
    (SsrDir, @kernel.Constr)?,
    @list.List[Tpattern],
    SsrmatchingFailure,
  )
}

///|
/// [let _ = CErrors.register_handler (function SsrMatchingFailure ... )]
/// (called from init_order.mbt). The printer cannot raise through the
/// handler: an error raised while printing is printed as
/// "<in exception printer>:" followed by the error.
fn init_ssrmatching_1() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      SsrMatchingFailure(env, sigma, upats_origin, upats, e) =>
        Some(
          pr_ssrmatching_failure(env, sigma, upats_origin, upats, e) catch {
            e2 =>
              @lib.str("<in exception printer>:") +
              @lib.spc() +
              @lib.CErrors::print(e2)
          },
        )
      _ => None
    }
  })
}

///|
/// [ssrfail env sigma upats_origin upats e]
fn[T] ssrfail(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  upats_origin : (SsrDir, @kernel.Constr)?,
  upats : @list.List[Tpattern],
  e : SsrmatchingFailure,
) -> T raise {
  raise SsrMatchingFailure(env, sigma, upats_origin, upats, e)
}

///|
/// [exception NoMatchTC]
priv suberror NoMatchTC

///|
/// [subst_tpattern env sigma ise u occ_state c h k]: [sigma] carries the
/// current universe state, which is threaded through the matches and calls
/// to [k].
fn subst_tpattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ise : @engine.EvarMap,
  u : Tpattern,
  occ_state : Ref[OccState],
  c : @kernel.Constr,
  h : Int32,
  k : Subst,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let pa = u.up_a
  let evd = Ref(sigma)
  let match_EQ_ = (f : @kernel.Constr) => match_EQ(env, evd.val, (ise, u))(f)
  let pn = pa.length()
  fn subst_loop(
    acc : (@kernel.Env, Int32),
    c2 : @kernel.Constr,
  ) -> @kernel.Constr raise {
    if occ_state.val.skip_occ {
      return c2
    }
    let (env, h) = acc
    let (f, a) = splay_app(sigma, c2)
    let test_ = () => {
      match match_EQ_(f) {
        Some(sigma) =>
          match unif_EQ_args(env, sigma, pa, a) {
            Some(sigma) => {
              evd.val = sigma
              true
            }
            None => false
          }
        None => false
      }
    }
    if a.length() >= pn && test_() {
      let a1 = a[0:pn].to_owned()
      let a2 = a[pn:].to_owned()
      let fa1 = @kernel.mk_app(f, a1)
      let f2 = if subst_occ(occ_state) {
        let (f2, us) = k(env, evd.val.ustate(), u.up_t, fa1, h)
        evd.val = evd.val.set_ustate(us)
        f2
      } else {
        fa1
      }
      @kernel.mk_app(f2, a2.map(x => subst_loop(acc, x)))
    } else {
      // TASSI: clear letin values to avoid unfolding
      let inc_h : (@kernel.RelDecl, (@kernel.Env, Int32)) -> (
        @kernel.Env,
        Int32,
      ) raise = (rd, eh) => {
        let (env, h2) = eh
        let ctx_item = match rd {
          LocalAssum(_) => rd
          LocalDef(x, _, y) => LocalAssum(x, y)
        }
        (@engine.push_rel(ctx_item, env), h2 + 1)
      }
      let f2 = @engine.map_constr_with_binders_left_to_right(
        env,
        sigma,
        inc_h,
        (acc, c) => subst_loop(acc, c),
        acc,
        f,
      )
      @kernel.mk_app(f2, a.map(x => subst_loop(acc, x)))
    }
  }

  let c = subst_loop((env, h), c)
  (evd.val, c)
}

///|
/// [find_all_instances sigma0 tpatterns]: a [find_P] calling [k] on all the
/// instances of the patterns (independently: the universe state is not
/// threaded).
pub fn find_all_instances(
  sigma0 : @engine.EvarMap,
  tpats : Tpatterns,
) -> FindP[Unit] {
  let { tpat_sigma: ise, tpat_pats: upats, } = tpats
  // [create_occ_state None] cannot raise
  let occ_state = Ref(
    create_occ_state(None) catch {
      _ => abort("Ssrmatching.find_all_instances")
    },
  )
  (env, us, c, h, k) => {
    let ise = ise.set_ustate(us)
    let instances = Ref(@list.List([]))
    let on_instance : ((Bool, @engine.EvarMap, Tpattern)) -> Unit raise = x => {
      instances.val = instances.val.concat(@list.List([x]))
    }
    let _ = match_upats_HO(on_instance~, upats, env, sigma0, ise, c) catch {
      e =>
        match @lib.Loc::strip(e) {
          NoMatch | NoProgress => false
          _ => raise e
        }
    }
    let ans = uniquize(instances.val)
    // Instances are independent, the universe state is not threaded
    let iter = (x : (Bool, @engine.EvarMap, Tpattern)) => {
      let (_expl, sigma, u) = x
      let _ = subst_tpattern(env, sigma, ise, u, occ_state, c, h, k)
    }
    ans.each(iter)
    ((), us)
  }
}

///|
/// [find_tpattern ~disable_FO ~raise_NoMatch ~upat_that_matched
/// ~upats_origin ~upats sigma0 ise occ_state]
fn find_tpattern(
  disable_FO~ : Bool,
  raise_NoMatch~ : Bool,
  upat_that_matched~ : Ref[(@kernel.Env, (Bool, @engine.EvarMap, Tpattern))?],
  upats_origin~ : (SsrDir, @kernel.Constr)?,
  upats~ : @list.List[Tpattern],
  sigma0 : @engine.EvarMap,
  ise : @engine.EvarMap,
  occ_state : Ref[OccState],
) -> FindP[@kernel.Constr] {
  (env, us, c, h, k) => {
    let upat_that_matched_ref = upat_that_matched
    let upat_that_matched = match upat_that_matched_ref.val {
      None => {
        let ise = ise.set_ustate(us)
        let on_instance : ((Bool, @engine.EvarMap, Tpattern)) -> Unit raise = x => {
          raise FoundUnif(x)
        }
        let ans = (fn() -> (Bool, @engine.EvarMap, Tpattern) raise {
          if !disable_FO {
            match_upats_FO(upats, env, sigma0, ise, c)
          }
          if match_upats_HO(on_instance~, upats, env, sigma0, ise, c) {
            raise NoMatchTC
          } else {
            raise NoMatch
          }
        })() catch {
          e =>
            match @lib.Loc::strip(e) {
              FoundUnif(sigma_u) => sigma_u
              NoMatch =>
                if raise_NoMatch {
                  raise NoMatch
                } else {
                  ssrfail(env, ise, upats_origin, upats, SsrMatchFail)
                }
              NoMatchTC =>
                if raise_NoMatch {
                  raise NoMatch
                } else {
                  ssrfail(env, ise, upats_origin, upats, SsrTCFail)
                }
              NoProgress =>
                if raise_NoMatch {
                  raise NoMatch
                } else {
                  ssrfail(env, ise, upats_origin, upats, SsrProgressFail)
                }
              _ => raise e
            }
        }
        (env, ans)
      }
      Some((env, (expl, sigma, u))) =>
        // The current universe state [us] extends the one of the previous
        // match
        (env, (expl, sigma.set_ustate(us), u))
    }
    let (expl, sigma, u) = upat_that_matched.1
    if occ_state.val.skip_occ {
      (c, sigma.ustate())
    } else {
      let (sigma, c) = subst_tpattern(env, sigma, ise, u, occ_state, c, h, k)
      // Record universe unifications for followup EQ matches in later
      // occurrences of a pattern
      let (env2, _) = upat_that_matched
      upat_that_matched_ref.val = Some((env2, (expl, sigma, u)))
      (c, sigma.ustate())
    }
  }
}

///|
/// [conclude_tpattern ~raise_NoMatch ~upat_that_matched ~upats_origin
/// ~upats occ]
fn conclude_tpattern(
  raise_NoMatch~ : Bool,
  upat_that_matched~ : Ref[(@kernel.Env, (Bool, @engine.EvarMap, Tpattern))?],
  upats_origin~ : (SsrDir, @kernel.Constr)?,
  upats~ : @list.List[Tpattern],
  occ : Ref[OccState],
) -> Conclude {
  () => {
    let { max_occ, nocc, .. } = occ.val
    let (env, (c, sigma, u)) = match upat_that_matched.val {
      Some((env, x)) => (env, x)
      None if raise_NoMatch => raise NoMatch
      None => @lib.anomaly(@lib.str("companion function never called."))
    }
    let p2 = @kernel.mk_app(u.up_f, u.up_a)
    if max_occ <= nocc {
      (p2, u.up_dir, (c, sigma, u.up_t))
    } else {
      ssrfail(env, sigma, upats_origin, upats, SsrOccMissing(nocc, max_occ, p2))
    }
  }
}

///|
/// [mk_tpattern_matcher ?raise_NoMatch ?upats_origin sigma0 occ tpatterns]
/// creates a pair of a function [find_P] and [conclude] (see
/// ssrmatching.mli). [upats_origin] makes a better error message only.
pub fn mk_tpattern_matcher(
  raise_NoMatch~ : Bool = false,
  upats_origin? : (SsrDir, @kernel.Constr),
  sigma0 : @engine.EvarMap,
  occ : Occ,
  tpats : Tpatterns,
) -> (FindP[@kernel.Constr], Conclude) raise {
  let { tpat_sigma: ise, tpat_pats: upats, } = tpats
  let occ_state = Ref(create_occ_state(occ))
  let upat_that_matched = Ref(None)
  let disable_FO = occ == Some((true, @list.List([1])))
  (
    find_tpattern(
      disable_FO~,
      raise_NoMatch~,
      upat_that_matched~,
      upats_origin~,
      upats~,
      sigma0,
      ise,
      occ_state,
    ),
    conclude_tpattern(
      raise_NoMatch~,
      upat_that_matched~,
      upats_origin~,
      upats~,
      occ_state,
    ),
  )
}

///|
/// [pr_dir_side dir]
pub fn pr_dir_side(dir : SsrDir) -> @lib.Pp {
  match dir {
    L2R => @lib.str("LHS")
    R2L => @lib.str("RHS")
  }
}
