// Port of tactics/generalize.ml: [revert], [generalize] (and its variants
// with occurrences, names and let-ins), [generalize dependent] and
// [abstract_generalize] (used by [dependent induction]).
//
// Deviations:
// * The exception [AlreadyUsed] of this module is the suberror
//   [GeneralizeAlreadyUsed] (the name [AlreadyUsed] is TacticErrors' in
//   this package); its printer ("x is already used.") is registered in
//   [fn init]. [error ?loc e] (always called without location) raises.
// * Private helpers carry the prefix [gen_]; [exception Seen] of [linear]
//   is a loop exit.
// * [Context.Named.instance mkVar ctx] is [gen_named_instance(ctx)];
//   [Environ.lookup_named] raising an uncaught [Not_found]
//   ([is_defined_variable]) raises [@library.NotFound].
// * [CList.fold_right_i] (in [generalize_gen_let] /
//   [new_generalize_gen_let]) is a loop from the last element (index 0)
//   to the first one, as OCaml evaluates it.
// * [Array.chop] / [List.hd] failing (impossible here) abort.

///|
/// [exception AlreadyUsed of Id.t] (of Generalize).
pub(all) suberror GeneralizeAlreadyUsed {
  GeneralizeAlreadyUsed(String)
}

///|
fn gen_tactic_interp_error_handler(e : Error) -> @lib.Pp? {
  match e {
    GeneralizeAlreadyUsed(id) =>
      Some(@lib.str(id) + @lib.str(" is already used."))
    _ => None
  }
}

///|
fn init_generalize() -> Unit {
  @lib.CErrors::register_handler(gen_tactic_interp_error_handler)
}

///|
fn gen_fresh_id_in_env(
  avoid : @sorted_set.SortedSet[String],
  id : String,
  env : @kernel.Env,
) -> String {
  let avoid2 = env.named_context_val().ids()
  let avoid = if avoid.is_empty() { avoid2 } else { avoid2.union(avoid) }
  @engine.next_ident_away_in_goal(@library.Global::env(), id, avoid)
}

///|
/// [Context.Named.instance mkVar l]: the variables of the local assumptions
/// of [l], oldest first.
fn gen_named_instance(
  l : @list.List[@kernel.NamedDecl],
) -> Array[@kernel.Constr] {
  let res = []
  for d in l {
    match d {
      NLocalAssum(id, _, _) => res.push(@engine.mk_var(id))
      NLocalDef(_) => ()
    }
  }
  res.rev()
}

// Basic generalization tactics

// Given a type [T] convertible to [forall x1..xn:A1..An(x1..xn-1), G(x1..xn)]
// and [a1..an:A1..An(a1..an-1)] such that the goal is [G(a1..an)], this
// generalizes [hyps |- goal] into [hyps |- T]

///|
/// Given a context [hyps] with domain [x1..xn], possibly with let-ins, and
/// well-typed in the current goal, [bring_hyps hyps] generalizes
/// [ctxt |- G(x1..xn] into [ctxt |- forall hyps, G(x1..xn)]
pub fn bring_hyps(hyps : @list.List[@kernel.NamedDecl]) -> @engine.Tactic[Unit] {
  if hyps.is_empty() {
    tcl_idtac()
  } else {
    let hyps = hyps.rev()
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let concl = gl.concl()
      let newcl = @engine.it_mk_named_prod_or_letin(sigma, concl, hyps)
      let args = gen_named_instance(hyps)
      @proofs.refine_with_principal(typecheck=false, sigma => {
        let (sigma, ev) = @engine.new_evar(env, sigma, newcl)
        let (evk, _) = @engine.dest_evar(sigma, ev) catch {
          _ => abort("bring_hyps: destEvar")
        }
        (sigma, @kernel.mk_app(ev, args), Some(evk))
      })
    })
  }
}

///|
/// [revert hyps]: generalizes the hypotheses [hyps] and clears them.
pub fn revert(hyps : @list.List[String]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let ctx = hyps.map(id => @proofs.pf_get_hyp(id, gl))
    @engine.tcl_then(bring_hyps(ctx), clear(hyps))
  })
}

// Generalization tactics

///|
/// Compute a name for a generalization
fn gen_generalized_name(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
  ids : @sorted_set.SortedSet[String],
  cl : @kernel.Constr,
  na : @kernel.Name,
) -> @kernel.Name raise {
  match na {
    Name(id) => {
      if ids.contains(id) {
        raise GeneralizeAlreadyUsed(id)
      }
      na
    }
    Anonymous =>
      match @engine.kind(sigma, c) {
        // Keep the name even if not occurring: may be used by intros later
        Var(id) => Name(id)
        _ =>
          if @engine.Vars::noccurn(sigma, 1, cl) {
            Anonymous
          } else {
            // On ne s'etait pas casse la tete : on avait pris pour nom de
            // variable la premiere lettre du type, meme si "c" avait ete
            // une constante dont on aurait pu prendre directement le nom
            @engine.named_hd(env, sigma, t, Anonymous)
          }
      }
  }
}

///|
/// Abstract over [c] in [forall x1:A1(c)..xi:Ai(c).T(c)] producing
/// [forall x, x1:A1(x1), .., xi:Ai(x). T(x)] with all [c] abtracted in [Ai]
/// but only those at [occs] in [T]
fn gen_generalize_goal_gen(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ids : @sorted_set.SortedSet[String],
  i : Int32,
  o : (
    (@pretyping.OccurrencesGen[Int32], @kernel.Constr, @kernel.Constr?),
    @kernel.Name,
  ),
  t : @kernel.Constr,
  cl : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let ((occs, c, b), na) = o
  let (decls, cl) = @engine.decompose_prod_n_decls_e(sigma, i, cl)
  let dummy_prod = @engine.it_mk_prod_or_letin_e(@engine.mk_prop, decls)
  let (newdecls, _) = {
    let arity = @engine.decompose_app_e(sigma, c).1.length()
    let cache : Map[Int32, @kernel.Constr] = Map([])
    let eq = (sigma : @engine.EvarMap, k : Int32, t : @kernel.Constr) => {
      let c = match cache.get(k) {
        Some(c) => c
        None => {
          let c = @engine.Vars::lift(k, c)
          cache[k] = c
          c
        }
      }
      // We use a nounivs equality because generalize morally takes a
      // pattern as argument, so we have to ignore freshly generated sorts.
      @engine.eq_constr_nounivs(sigma, c, t)
    }
    @engine.decompose_prod_n_decls_e(
      sigma,
      i,
      @engine.replace_term_gen(sigma, eq, arity, @engine.mk_rel(1), dummy_prod),
    )
  }
  let (cl2, sigma2) = @pretyping.subst_closed_term_occ(
    env,
    sigma,
    AtOccs(occs),
    c,
    @engine.it_mk_prod_or_letin_e(cl, newdecls),
  )
  let na = gen_generalized_name(env, sigma, c, t, ids, cl2, na)
  let r = @pretyping.relevance_of_type(env, sigma, t)
  let decl : @kernel.RelDecl = match b {
    None => LocalAssum({ name: na, relevance: r, }, t)
    Some(b) => LocalDef({ name: na, relevance: r, }, b, t)
  }
  (sigma2, @engine.mk_prod_or_letin(decl, cl2))
}

///|
fn gen_generalize_goal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  i : Int32,
  o : (
    (@pretyping.OccurrencesGen[Int32], @kernel.Constr, @kernel.Constr?),
    @kernel.Name,
  ),
  cl : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let ((_, c, _), _) = o
  let ids = env.named_context_val().ids()
  let (sigma, t) = @pretyping.type_of(env, sigma, c)
  gen_generalize_goal_gen(env, sigma, ids, i, o, t, cl)
}

///|
/// [generalize_dep ?with_let c]: generalizes [c] and every hypothesis
/// depending on it (keeping the let-in bodies if [with_let]).
pub fn generalize_dep(
  with_let~ : Bool = false,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let sign = env.named_context_val()
    // XXX avoid section variables still in env instead of all section
    // variables?
    let init_ids = @library.Global::named_context_val().ids()
    let seek = (d : @kernel.NamedDecl, toquant : @list.List[@kernel.NamedDecl]) => {
      if toquant.any(d2 => @engine.occur_var_in_decl(env, sigma, d2.id(), d)) ||
        @engine.dependent_in_decl(sigma, c, d) {
        toquant.prepend(d)
      } else {
        toquant
      }
    }
    // [Context.Named.fold_outside]: outermost declarations first
    let to_quantify = sign.env_named_ctx
      .rev()
      .fold(init=@list.List([]), (acc, d) => seek(d, acc))
    let qhyps = to_quantify.map(d => d.id())
    let tothin = qhyps.filter(id => !init_ids.contains(id))
    let tothin2 = match @engine.kind(sigma, c) {
      Var(id) if @engine.mem_named_context_val(id, sign) &&
        !init_ids.contains(id) => tothin.concat(@list.List::singleton(id))
      _ => tothin
    }
    let cl2 = @engine.it_mk_named_prod_or_letin(sigma, concl, to_quantify)
    let (is_var, body) = match @engine.kind(sigma, c) {
      Var(id) => {
        let body = @proofs.pf_get_hyp(id, gl).get_value()
        let is_var = body is None && !init_ids.contains(id)
        if with_let {
          (is_var, body)
        } else {
          (is_var, None)
        }
      }
      _ => (false, None)
    }
    let (evd, cl3) = gen_generalize_goal(
      env,
      sigma,
      0,
      ((AllOccurrences, c, body), Anonymous),
      cl2,
    )
    // Check that the generalization is indeed well-typed
    let evd = if is_var {
      // No need to retype for variables, term is statically well-typed
      evd
    } else {
      @pretyping.type_of(env, evd, cl3).0
    }
    let args = @list.List(gen_named_instance(to_quantify))
    tcl_thenlist(
      @list.List([
        @engine.PvUnsafe::tcl_evars(evd),
        apply_type(
          typecheck=false,
          cl3,
          if body is None {
            args.prepend(c)
          } else {
            args
          },
        ),
        clear(tothin2),
      ]),
    )
  })
}

///|
fn gen_generalize_gen_let(
  lconstr : @list.List[
    (
      (@pretyping.OccurrencesGen[Int32], @kernel.Constr, @kernel.Constr?),
      @kernel.Name,
    ),
  ],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    // [List.fold_right_i fold 0 lconstr (sigma, concl)]
    let arr = lconstr.to_array()
    let n = arr.length()
    let mut acc = (sigma, concl)
    for j = n - 1; j >= 0; j = j - 1 {
      let (sigma, c) = acc
      acc = gen_generalize_goal(env, sigma, n - 1 - j, arr[j], c)
    }
    let (evd, newcl) = acc
    let (evd, _) = @pretyping.type_of(env, evd, newcl)
    let map = (
      x : (
        (@pretyping.OccurrencesGen[Int32], @kernel.Constr, @kernel.Constr?),
        @kernel.Name,
      ),
    ) => {
      let ((_, c, b), _) = x
      if b is None {
        Some(c)
      } else {
        None
      }
    }
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(evd),
      apply_type(typecheck=false, newcl, lconstr.filter_map(map)),
    )
  })
}

///|
fn gen_new_generalize_gen_let(
  lconstr : @list.List[
    (
      (@pretyping.OccurrencesGen[Int32], @kernel.Constr, @kernel.Constr?),
      @kernel.Name,
    ),
  ],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    let env = gl.env()
    let ids = env.named_context_val().ids()
    // [List.fold_right_i (fun i o (cl, sigma, args) -> ...) 0 lconstr
    //    (concl, sigma, [])]
    let arr = lconstr.to_array()
    let n = arr.length()
    let mut cl = concl
    let mut sigma = sigma
    let mut args : @list.List[@kernel.Constr] = @list.List([])
    for j = n - 1; j >= 0; j = j - 1 {
      let o = arr[j]
      let ((_, c, b), _) = o
      let (sigma1, t) = @pretyping.type_of(env, sigma, c)
      if b is None {
        args = args.prepend(c)
      }
      let (sigma2, cl2) = gen_generalize_goal_gen(
        env,
        sigma1,
        ids,
        n - 1 - j,
        o,
        t,
        cl,
      )
      sigma = sigma2
      cl = cl2
    }
    let newcl = cl
    let args = args
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @proofs.refine_with_principal(typecheck=false, sigma => {
        let (sigma, ev) = @engine.new_evar(env, sigma, newcl)
        let (evk, _) = @engine.dest_evar(sigma, ev) catch {
          _ => abort("new_generalize_gen_let: destEvar")
        }
        (sigma, @engine.applist(ev, args), Some(evk))
      }),
    )
  })
}

///|
/// [generalize_gen [((occs, c), na); ...]]: generalizes each [c] at the
/// occurrences [occs], naming it [na].
pub fn generalize_gen(
  lconstr : @list.List[
    (@pretyping.WithOccurrences[@kernel.Constr], @kernel.Name),
  ],
) -> @engine.Tactic[Unit] {
  gen_generalize_gen_let(
    lconstr.map(x => {
      let ((occs, c), na) = x
      ((occs, c, None), na)
    }),
  )
}

///|
/// [new_generalize_gen [((occs, c), na); ...]]: as [generalize_gen], by a
/// single refinement.
pub fn new_generalize_gen(
  lconstr : @list.List[
    ((@pretyping.OccurrencesGen[Int32], @kernel.Constr), @kernel.Name),
  ],
) -> @engine.Tactic[Unit] {
  gen_new_generalize_gen_let(
    lconstr.map(x => {
      let ((occs, c), na) = x
      ((occs, c, None), na)
    }),
  )
}

///|
/// [generalize l]: generalizes the terms of [l].
pub fn generalize(l : @list.List[@kernel.Constr]) -> @engine.Tactic[Unit] {
  gen_new_generalize_gen_let(
    l.map(c => {
      (
        (@pretyping.OccurrencesGen::AllOccurrences, c, None),
        @kernel.Name::Anonymous,
      )
    }),
  )
}

// Faudra-t-il une version avec plusieurs args de generalize_dep ?
// Cela peut-être troublant de faire "Generalize Dependent H n" dans
// "n:nat; H:n=n |- P(n)" et d'échouer parce que H a disparu après la
// généralisation dépendante par n.

///|
fn gen_rocq_eq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(env, @library.lib_ref("core.eq.type"))
}

///|
fn gen_rocq_eq_refl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(env, @library.lib_ref("core.eq.refl"))
}

///|
fn gen_rocq_heq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(env, @library.lib_ref("core.JMeq.type"))
}

///|
fn gen_rocq_heq_refl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(env, @library.lib_ref("core.JMeq.refl"))
}

///|
fn gen_mk_eq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, eq) = gen_rocq_eq(env, sigma)
  (sigma, @kernel.mk_app(eq, [t, x, y]))
}

///|
fn gen_mk_refl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  x : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, refl) = gen_rocq_eq_refl(env, sigma)
  (sigma, @kernel.mk_app(refl, [t, x]))
}

///|
fn gen_mk_heq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  x : @kernel.Constr,
  u : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, c) = gen_rocq_heq(env, sigma)
  (sigma, @kernel.mk_app(c, [t, x, u, y]))
}

///|
fn gen_mk_hrefl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  x : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, c) = gen_rocq_heq_refl(env, sigma)
  (sigma, @kernel.mk_app(c, [t, x]))
}

///|
/// [lift_togethern n l]: the last element of [l] lifted by [n], the one
/// before by [n + 1], ...
fn gen_lift_togethern(
  n : Int32,
  l : @list.List[@kernel.Constr],
) -> @list.List[@kernel.Constr] {
  let arr = l.to_array()
  let res = []
  let mut k = n
  for j = arr.length() - 1; j >= 0; j = j - 1 {
    res.push(@engine.Vars::lift(k, arr[j]))
    k = k + 1
  }
  @list.List(res.rev())
}

///|
fn gen_lift_list(l : @list.List[@kernel.Constr]) -> @list.List[@kernel.Constr] {
  l.map(c => @engine.Vars::lift(1, c))
}

///|
fn gen_ids_of_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  all~ : Bool = false,
  vars : @sorted_set.SortedSet[String],
  c : @kernel.Constr,
) -> @sorted_set.SortedSet[String] {
  fn aux(
    vars : @sorted_set.SortedSet[String],
    c : @kernel.Constr,
  ) -> @sorted_set.SortedSet[String] {
    match @engine.kind(sigma, c) {
      Var(id) => vars.insert(id)
      App(f, args) =>
        match @engine.kind(sigma, f) {
          Construct({ ind, .. }, _) | Ind(ind, _) => {
            let (mib, _) = @kernel.lookup_mind_specif(env, ind)
            @clib.CArray::fold_left_from(
              if all {
                0
              } else {
                mib.mind_nparams
              },
              aux,
              vars,
              args,
            )
          }
          _ => @engine.fold_e(sigma, aux, vars, c)
        }
      _ => @engine.fold_e(sigma, aux, vars, c)
    }
  }

  aux(vars, c)
}

///|
fn gen_decompose_indapp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> (@kernel.Constr, Array[@kernel.Constr]) raise {
  match @engine.kind(sigma, f) {
    Construct({ ind, .. }, _) | Ind(ind, _) => {
      let (mib, _) = @kernel.lookup_mind_specif(env, ind)
      let first = mib.mind_nparams_rec
      let (pars, args) = @clib.CArray::chop(first, args)
      (@kernel.mk_app(f, pars), args)
    }
    _ => (f, args)
  }
}

///|
fn gen_mk_term_eq(
  homogeneous : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : @kernel.Constr,
  t : @kernel.Constr,
  ty2 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr)) raise {
  if homogeneous {
    let (sigma, eq) = gen_mk_eq(env, sigma, ty, t, t2)
    let (sigma, refl) = gen_mk_refl(env, sigma, ty2, t2)
    (sigma, (eq, refl))
  } else {
    let (sigma, heq) = gen_mk_heq(env, sigma, ty, t, ty2, t2)
    let (sigma, hrefl) = gen_mk_hrefl(env, sigma, ty2, t2)
    (sigma, (heq, hrefl))
  }
}

///|
fn gen_make_abstract_generalize(
  env : @kernel.Env,
  id : String,
  typ : @kernel.Constr,
  concl : @kernel.Constr,
  dep : Bool,
  ctx : @kernel.RelContext,
  body : @kernel.Constr?,
  c : @kernel.Constr,
  eqs : @list.List[@kernel.Constr],
  args : @list.List[@kernel.Constr],
  refls : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @proofs.refine_with_principal(typecheck=true, sigma => {
    let eqslen = eqs.length()
    // Abstract by the "generalized" hypothesis equality proof if necessary.
    let (sigma, abshypeq, abshypt) = if dep {
      let ty = @engine.Vars::lift(1, c)
      let homogeneous = @pretyping.is_conv(env, sigma, ty, typ)
      let (sigma, (eq, refl)) = gen_mk_term_eq(
        homogeneous,
        @engine.push_rel_context(ctx, env),
        sigma,
        ty,
        @engine.mk_rel(1),
        typ,
        @engine.mk_var(id),
      )
      (
        sigma,
        @engine.mk_prod(
          { name: Anonymous, relevance: @engine.ERelevance::relevant(), },
          eq,
          @engine.Vars::lift(1, concl),
        ),
        [refl],
      )
    } else {
      (sigma, concl, [])
    }
    // Abstract by equalities
    let eqs = gen_lift_togethern(1, eqs) // lift together and past genarg
    let abseqs = @engine.it_mk_prod_or_letin_e(
      @engine.Vars::lift(eqslen, abshypeq),
      {
        decls: eqs.map(x => {
          @kernel.RelDecl::LocalAssum(
            { name: Anonymous, relevance: @engine.ERelevance::relevant(), },
            x,
          )
        }),
      },
    )
    let r = @engine.ERelevance::relevant() // TODO relevance
    let decl : @kernel.RelDecl = match body {
      None => LocalAssum({ name: Name(id), relevance: r, }, c)
      Some(body) => LocalDef({ name: Name(id), relevance: r, }, body, c)
    }
    // Abstract by the "generalized" hypothesis.
    let genarg = @engine.mk_prod_or_letin(decl, abseqs)
    // Abstract by the extension of the context
    let genctyp = @engine.it_mk_prod_or_letin_e(genarg, ctx)
    // The goal will become this product.
    let (sigma, genc) = @engine.new_evar(env, sigma, genctyp)
    // Apply the old arguments giving the proper instantiation of the hyp
    let instc = @kernel.mk_app(genc, args.to_array())
    // Then apply to the original instantiated hyp.
    let instc = match body {
      Some(_) => instc
      None => @kernel.mk_app(instc, [@engine.mk_var(id)])
    }
    // Apply the reflexivity proofs on the indices.
    let appeqs = @kernel.mk_app(instc, refls.to_array())
    // Finally, apply the reflexivity proof for the original hyp, to get a
    // term of type gl again.
    let (evk, _) = @engine.dest_evar(sigma, genc) catch {
      _ => abort("make_abstract_generalize: destEvar")
    }
    (sigma, @kernel.mk_app(appeqs, abshypt), Some(evk))
  })
}

///|
fn gen_hyps_of_vars(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @list.List[@kernel.NamedDecl],
  nogen : @sorted_set.SortedSet[String],
  hyps : @sorted_set.SortedSet[String],
) -> @list.List[String] {
  if hyps.is_empty() {
    @list.List([])
  } else {
    // [Context.Named.fold_inside]: innermost declarations first
    let (_, lh) = sign.fold(init=(hyps, @list.List([])), (acc, d) => {
      // hs: vars to generalize (set)
      // hl: vars to generalize that we have seen (list)
      //
      // we should generalize d if it is not nogen and either is in hs, or
      // depends on some var in hs
      let (hs, hl) = acc
      let x = d.id()
      if nogen.contains(x) {
        (hs, hl)
      } else if hs.contains(x) {
        (hs, hl.prepend(x))
      } else {
        let xvars = @engine.global_vars_set_of_decl(env, sigma, d)
        if !xvars.intersection(hs).is_empty() {
          (hs.insert(x), hl.prepend(x))
        } else {
          (hs, hl)
        }
      }
    })
    lh
  }
}

///|
fn gen_linear(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  vars : @sorted_set.SortedSet[String],
  args : Array[@kernel.Constr],
) -> Bool {
  let mut seen = vars
  for i in args {
    let rels = gen_ids_of_constr(
      env,
      sigma,
      all=true,
      @sorted_set.SortedSet::empty(),
      i,
    )
    let mut acc = seen
    for id in rels {
      if acc.contains(id) {
        return false // [raise Seen]
      }
      acc = acc.insert(id)
    }
    seen = acc
  }
  true
}

///|
fn gen_is_defined_variable(env : @kernel.Env, id : String) -> Bool raise {
  match env.lookup_named(id) {
    Some(d) => d is NLocalDef(_)
    None => raise @library.NotFound
  }
}

///|
priv struct GenAbstractAcc {
  sigma : @engine.EvarMap
  prod : @kernel.Constr
  ctx : @kernel.RelContext
  ctxenv : @kernel.Env
  c : @kernel.Constr
  args : @list.List[@kernel.Constr]
  eqs : @list.List[@kernel.Constr]
  refls : @list.List[@kernel.Constr]
  nongenvars : @sorted_set.SortedSet[String]
  vars : @sorted_set.SortedSet[String]
}

///|
fn gen_abstract_args(
  gl : @engine.Goal,
  generalize_vars : Bool,
  dep : Bool,
  id : String,
  defined : Bool,
  f : @kernel.Constr,
  args : Array[@kernel.Constr],
) -> (@engine.Tactic[Unit], Bool, Int32, @list.List[String])? raise {
  let sigma = gl.sigma()
  let env = gl.env()
  let concl = gl.concl()
  let hyps = gl.hyps()
  let dep = dep || @engine.local_occur_var(sigma, id, concl)
  let avoid : Ref[@sorted_set.SortedSet[String]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  let get_id = (name : @kernel.Name) => {
    let id = gen_fresh_id_in_env(
      avoid.val,
      match name {
        Name(n) => n
        Anonymous => "gen_x"
      },
      env,
    )
    avoid.val = avoid.val.insert(id)
    id
  }
  // Build application generalized w.r.t. the argument plus the necessary
  // eqs. From env |- c : forall G, T and args : G we build
  // (T[G'], G' : ctx, env ; G' |- args' : G, eqs := G'_i = G_i,
  //  refls : G' = G, vars to generalize)
  //
  // eqs are not lifted w.r.t. each other yet. (* will be needed when going
  // to dependent indexes *)
  let aux = (acc : GenAbstractAcc, arg : @kernel.Constr) => {
    let { sigma, prod, ctx, ctxenv, c, args, eqs, refls, nongenvars, vars, } = acc
    let (name, ty_relevance, ty, arity) = {
      let (rel, c) = @pretyping.whd_decompose_prod_n(env, sigma, 1, prod)
      let (annot, t) = match rel {
        More(x, ..) => x
        Empty => abort("Failure: List.hd")
      }
      (annot.name, annot.relevance, t, c)
    }
    let argty = @pretyping.get_type_of(env, sigma, arg)
    let (sigma, ty) = @pretyping.refresh_universes(Some(true), env, sigma, ty)
    let lenctx = ctx.length()
    let liftargty = @engine.Vars::lift(lenctx, argty)
    let leq = @engine.constr_cmp(ctxenv, sigma, CUMUL, liftargty, ty)
    match @engine.kind(sigma, arg) {
      Var(id) if !gen_is_defined_variable(env, id) &&
        leq &&
        !nongenvars.contains(id) =>
        {
          sigma,
          prod: @engine.Vars::subst1(arg, arity),
          ctx,
          ctxenv,
          c: @kernel.mk_app(c, [arg]),
          args,
          eqs,
          refls,
          nongenvars: nongenvars.insert(id),
          vars: vars.remove(id),
        }
      _ => {
        let name = get_id(name)
        let decl : @kernel.RelDecl = LocalAssum(
          { name: Name(name), relevance: ty_relevance, },
          ty,
        )
        let ctx = ctx.push(decl)
        let c2 = @kernel.mk_app(@engine.Vars::lift(1, c), [@engine.mk_rel(1)])
        let args = args.prepend(arg)
        let liftarg = @engine.Vars::lift(ctx.length(), arg)
        let (sigma, eq, refl) = if leq {
          let (sigma, eq) = gen_mk_eq(
            env,
            sigma,
            @engine.Vars::lift(1, ty),
            @engine.mk_rel(1),
            liftarg,
          )
          let (sigma, refl) = gen_mk_refl(
            env,
            sigma,
            @engine.Vars::lift(-lenctx, ty),
            arg,
          )
          (sigma, eq, refl)
        } else {
          let (sigma, eq) = gen_mk_heq(
            env,
            sigma,
            @engine.Vars::lift(1, ty),
            @engine.mk_rel(1),
            liftargty,
            liftarg,
          )
          let (sigma, refl) = gen_mk_hrefl(env, sigma, argty, arg)
          (sigma, eq, refl)
        }
        let eqs = gen_lift_list(eqs).prepend(eq)
        let refls = refls.prepend(refl)
        let argvars = gen_ids_of_constr(env, sigma, vars, arg)
        {
          sigma,
          prod: arity,
          ctx,
          ctxenv: @engine.push_rel(decl, ctxenv),
          c: c2,
          args,
          eqs,
          refls,
          nongenvars,
          vars: argvars.union(vars),
        }
      }
    }
  }
  let (f2, args2) = gen_decompose_indapp(env, sigma, f, args)
  let (dogen, f2, args2) = {
    let parvars = gen_ids_of_constr(
      env,
      sigma,
      all=true,
      @sorted_set.SortedSet::empty(),
      f2,
    )
    if !gen_linear(env, sigma, parvars, args2) {
      (true, f, args)
    } else {
      match
        @clib.CArray::findi(
          (_, x) => {
            !@engine.is_var(sigma, x) ||
            gen_is_defined_variable(
              env,
              @engine.dest_var(sigma, x) catch {
                _ => abort("abstract_args: destVar")
              },
            )
          },
          args2,
        ) {
        None => (false, f2, args2)
        Some(nonvar) => {
          let (before, after) = @clib.CArray::chop(nonvar, args2)
          (true, @kernel.mk_app(f2, before), after)
        }
      }
    }
  }
  if dogen {
    let tyf2 = @pretyping.get_type_of(env, sigma, f2)
    let mut acc : GenAbstractAcc = {
      sigma,
      prod: tyf2,
      ctx: { decls: @list.List([]), },
      ctxenv: env,
      c: f2,
      args: @list.List([]),
      eqs: @list.List([]),
      refls: @list.List([]),
      nongenvars: @sorted_set.SortedSet::empty(),
      vars: @sorted_set.SortedSet::empty(),
    }
    for arg in args2 {
      acc = aux(acc, arg)
    }
    let {
      sigma,
      ctx,
      ctxenv,
      c: c2,
      args,
      eqs,
      refls,
      nongenvars: nogen,
      vars,
      ..
    } = acc
    let (args, refls) = (args.rev(), refls.rev())
    let vars = if generalize_vars {
      let nogen = nogen.insert(id)
      gen_hyps_of_vars(env, sigma, hyps, nogen, vars)
    } else {
      @list.List([])
    }
    let (body, c2) = if defined {
      (Some(c2), @pretyping.get_type_of(ctxenv, sigma, c2))
    } else {
      (None, c2)
    }
    let typ = @proofs.pf_get_hyp_typ(id, gl)
    let tac = gen_make_abstract_generalize(
      env, id, typ, concl, dep, ctx, body, c2, eqs, args, refls,
    )
    let tac = @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), tac)
    Some((tac, dep, ctx.length() + 1, vars))
  } else {
    None
  }
}

///|
/// [abstract_generalize ?generalize_vars ?force_dep id]: generalizes the
/// non-variable (or non-linear) arguments of the type of [id] by
/// equalities, as used by [dependent induction].
pub fn abstract_generalize(
  generalize_vars~ : Bool = true,
  force_dep~ : Bool = false,
  id : String,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let (f, args, def, id, oldid) = {
      let oldid = @proofs.pf_get_new_id(id, gl)
      match @proofs.pf_get_hyp(id, gl) {
        NLocalAssum(_, _, t) => {
          let (f, args) = @engine.decompose_app_e(sigma, t)
          (f, args, false, id, oldid)
        }
        NLocalDef(_, _, t, _) => {
          let (f, args) = @engine.decompose_app_e(sigma, t)
          (f, args, true, id, oldid)
        }
      }
    }
    if args.is_empty() {
      @engine.tcl_unit(())
    } else {
      let newc = gen_abstract_args(
        gl, generalize_vars, force_dep, id, def, f, args,
      )
      match newc {
        None => @engine.tcl_unit(())
        Some((tac, dep, n, vars)) => {
          let tac = if dep {
            tcl_thenlist(
              @list.List([
                tac,
                rename_hyp(@list.List::singleton((id, oldid))),
                tcl_do(n, intro()),
                generalize_dep(with_let=true, @engine.mk_var(oldid)),
              ]),
            )
          } else {
            tcl_thenlist(
              @list.List([
                tac,
                clear(@list.List::singleton(id)),
                tcl_do(n, intro()),
              ]),
            )
          }
          if vars.is_empty() {
            tac
          } else {
            tcl_then(
              tac,
              tcl_first(
                @list.List([
                  revert(vars),
                  tcl_map(
                    id => {
                      tcl_try(generalize_dep(with_let=true, @engine.mk_var(id)))
                    },
                    vars,
                  ),
                ]),
              ),
            )
          }
        }
      }
    }
  })
}
