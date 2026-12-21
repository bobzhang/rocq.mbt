// Port of pretyping/pretyping.ml, part 3: the remaining [Default] cases
// (destructuring let, cases, if, casts, type, primitive values, arrays),
// [default_pretyper], the inference flags and the entry points
// ([understand] & co., [path_convertible]). See pretyping_main.mbt and
// pretyping_main_part2.mbt for the deviations; in addition:
// * [Coercionops.install_path_comparator path_convertible] runs in [fn init].
// * [NewProfile.profile] is not modelled.
// * [class_nparams] returns an [Option]; [None] (an uncaught [Not_found] in
//   OCaml) raises [@library.NotFound].

///|
fn default_pretype_lettuple(
  self : Pretyper,
  x : (
    @list.List[@kernel.Name],
    (@kernel.Name, GlobConstr?),
    GlobConstr,
    GlobConstr,
  ),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (nal, (na, po), c, d) = x
  let genv = env.env()
  let pretype = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_pretyper(self, flags~, tycon, env, sigma, c)
  let pretype_type = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_type_pretyper(self, flags~, tycon, env, sigma, c)
  let (sigma, cj) = pretype(empty_tycon, env, sigma, c)
  let indty = match find_rectype(genv, sigma, cj.uj_type) {
    Some(x) => x
    None => {
      let cloc = loc_of_glob_constr(c)
      error_case_not_inductive(loc?=cloc, genv, sigma, cj)
    }
  }
  let IndType(indf, realargs) = indty
  let ind = dest_ind_family(indf).0.0
  let cstrs = get_constructors(genv, indf)
  if cstrs.length() != 1 {
    @lib.user_err(
      loc?,
      @lib.str("Destructing let is only for inductive types") +
      @lib.str(" with one constructor."),
    )
  }
  let cs = cstrs[0]
  if nal.length() != cs.cs_nargs {
    @lib.user_err(
      loc?,
      @lib.str("Destructing let on this type expects ") +
      @lib.int(cs.cs_nargs) +
      @lib.str(" variables."),
    )
  }
  let (fsign, record) = match genv.get_projections(ind) {
    None => (cases_map2(cases_set_name, nal.rev(), cs.cs_args.decls), false)
    Some(ps) => {
      fn aux(
        n : Int32,
        k : Int32,
        names : @list.List[@kernel.Name],
        l : @list.List[@kernel.RelDecl],
      ) -> @list.List[@kernel.RelDecl] {
        match (names, l) {
          (More(na, tail=names), More(LocalAssum(na2, t), tail=l)) => {
            let proj : @kernel.Projection = {
              repr: ps[cs.cs_nargs - k].0,
              unfolded: true,
            }
            aux(n + 1, k + 1, names, l).prepend(
              LocalDef(
                { ..na2, name: na, },
                @kernel.lift(
                  cs.cs_nargs - n,
                  @engine.mk_proj(proj, na2.relevance, cj.uj_val),
                ),
                t,
              ),
            )
          }
          (More(na, tail=names), More(decl, tail=l)) =>
            aux(n + 1, k, names, l).prepend(cases_set_name(na, decl))
          (Empty, Empty) => @list.List([])
          _ => abort("Assert_failure: Pretyping.pretype_lettuple")
        }
      }

      (aux(1, 1, nal.rev(), cs.cs_args.decls), true)
    }
  }
  let fsign = fsign.map(d => {
    cases_map_constr(c => whd_betaiota(genv, sigma, c), d)
  })
  let (fsign, env_f) = env.push_rel_context(sigma, cases_rc(fsign))
  let obj = (
    sigma : @engine.EvarMap,
    indt : InductiveType,
    rci : @kernel.Relevance,
    p : @kernel.Constr,
    f : @kernel.Constr,
  ) => {
    if !record {
      let f = @engine.it_mk_lambda_or_letin_e(f, fsign)
      let ci = make_case_info(genv, ind_of_ind_type(indt), LetStyle)
      @engine.contract_case_e(genv, sigma, {
        ci,
        ret: p,
        ret_relevance: rci,
        invert: make_case_invert(genv, sigma, indt, case_relevance=rci, ci),
        scrutinee: cj.uj_val,
        branches: [f],
      })
    } else {
      @engine.it_mk_lambda_or_letin_e(f, fsign)
    }
  }
  // Make dependencies from arity signature impossible
  let (arsgn, indr) = {
    let arsgn = get_arity(genv, indf)
    (
      arsgn.decls.map(d => cases_set_name(Anonymous, d)),
      relevance_of_inductive_family(genv, indf),
    )
  }
  let indt = build_dependent_inductive(genv, indf)
  // For locating names in [po]
  let psign = arsgn.prepend(LocalAssum({ name: na, relevance: indr, }, indt))
  let predenv = make_return_predicate_ltac_lvar(env, sigma, na, c, cj.uj_val)
  let nar = arsgn.length()
  let (psign2, env_p) = predenv.push_rel_context(
    force_names=true,
    sigma,
    cases_rc(psign),
  )
  match po {
    Some(p) => {
      let (sigma, pj) = pretype_type(empty_valcon, env_p, sigma, p)
      let ccl = @engine.nf_evar(sigma, pj.utj_val)
      let p = @engine.it_mk_lambda_or_letin_e(ccl, psign2)
      let inst = @list.List(cs.cs_concl_realargs).concat(
        @list.List::singleton(build_dependent_constructor(cs)),
      )
      let lp = @kernel.lift(cs.cs_nargs, p)
      let fty = hnf_lam_applist(genv, sigma, lp, inst)
      let (sigma, fj) = pretype(mk_tycon(fty), env_f, sigma, d)
      let (sigma, v) = {
        let (ind, _) = dest_ind_family(indf)
        let (sigma, rci) = check_allowed_sort(genv, sigma, ind, cj.uj_val, p)
        (sigma, obj(sigma, indty, rci, p, fj.uj_val))
      }
      (
        sigma,
        {
          uj_val: v,
          uj_type: @kernel.substl(
            realargs.concat(@list.List::singleton(cj.uj_val)).to_array(),
            ccl,
          ),
        },
      )
    }
    None => {
      let tycon = lift_tycon(cs.cs_nargs, tycon)
      let (sigma, fj) = pretype(tycon, env_f, sigma, d)
      let ccl = @engine.nf_evar(sigma, fj.uj_type)
      let ccl = if @engine.Vars::noccur_between(sigma, 1, cs.cs_nargs, ccl) {
        @kernel.lift(-cs.cs_nargs, ccl)
      } else {
        error_cant_find_case_type(loc?, genv, sigma, cj.uj_val)
      }
      let p = @engine.it_mk_lambda_or_letin_e(
        @kernel.lift(nar + 1, ccl),
        psign2,
      )
      let (sigma, v) = {
        let (ind, _) = dest_ind_family(indf)
        let (sigma, rci) = check_allowed_sort(genv, sigma, ind, cj.uj_val, p)
        (sigma, obj(sigma, indty, rci, p, fj.uj_val))
      }
      (sigma, { uj_val: v, uj_type: ccl, })
    }
  }
}

///|
fn default_pretype_cases(
  self : Pretyper,
  x : (
    @kernel.CaseStyle,
    GlobConstr?,
    @list.List[TomatchTuple],
    @list.List[CasesClause],
  ),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (sty, po, tml, eqns) = x
  let pretype = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_pretyper(self, flags~, tycon, env, sigma, c)
  compile_cases(
    loc?,
    program_mode=flags.program_mode,
    sty,
    pretype,
    sigma,
    tycon,
    env,
    (po, tml, eqns),
  )
}

///|
/// The printed name of a constructor in [warn_nonbool_if].
fn pretyping_pr_constructor(ctor : @kernel.Constructor) -> @lib.Pp {
  @library.Nametab::pr_global_env(
    @sorted_set.SortedSet::empty(),
    ConstructRef(ctor),
  ) catch {
    _ => @kernel.GlobRef::ConstructRef(ctor).print()
  }
}

///|
/// [warn_nonbool_if]
let warn_nonbool_if : @lib.WarnMsg[(@lib.Loc?, @kernel.Constructor)] = @lib.CWarnings::create(
  name="non-boolean-if",
  category=@lib.Deprecation::get_generic_cat("9.3"),
  quickfix=(_, x) => {
    let (cloc, ctor) = x
    match cloc {
      None => []
      Some(cloc) => {
        let loc = cloc.after(0, 0)
        let pp = @lib.str(" is ") + pretyping_pr_constructor(ctor)
        [@lib.Quickfix::make(loc~, pp)]
      }
    }
  },
  x => {
    let (_, ctor) = x
    @lib.str(
      "The \"if <c> then _\" syntax for non boolean guard is deprecated.",
    ) +
    @lib.spc() +
    @lib.str("Use \"if <c> is ") +
    pretyping_pr_constructor(ctor) +
    @lib.str(" then _\" instead.")
  },
)

///|
fn default_pretype_if(
  self : Pretyper,
  x : (GlobConstr, (@kernel.Name, GlobConstr?), GlobConstr, GlobConstr),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (c, (na, po), b1, b2) = x
  let genv = env.env()
  let pretype = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_pretyper(self, flags~, tycon, env, sigma, c)
  let (sigma, cj) = pretype(empty_tycon, env, sigma, c)
  let indty = match find_rectype(genv, sigma, cj.uj_type) {
    Some(x) => x
    None => {
      let cloc = loc_of_glob_constr(c)
      error_case_not_inductive(loc?=cloc, genv, sigma, cj)
    }
  }
  let IndType(indf, _) = indty
  let cstrs = get_constructors(genv, indf)
  if cstrs.length() != 2 {
    @lib.user_err(
      loc?,
      @lib.str("If is only for inductive types with two constructors."),
    )
  }
  {
    let ((ind, _), _) = dest_ind_family(indf)
    let indf_is = (r : String) => {
      match @library.lib_ref_opt("core." + r + ".type") {
        None => false
        Some(b) => @kernel.GlobRef::IndRef(ind) == b
      }
    }
    if !(indf_is("bool") || indf_is("sumbool") || indf_is("sumor")) {
      let cloc = loc_of_glob_constr(c)
      warn_nonbool_if.warn(loc?, (cloc, cstrs[0].cs_cstr.0))
    }
  }
  let (arsgn, indr) = {
    let arsgn = get_arity(genv, indf)
    // Make dependencies from arity signature impossible
    (
      arsgn.decls.map(d => cases_set_name(Anonymous, d)),
      relevance_of_inductive_family(genv, indf),
    )
  }
  let nar = arsgn.length()
  let indt = build_dependent_inductive(genv, indf)
  // For locating names in [po]
  let psign = arsgn.prepend(LocalAssum({ name: na, relevance: indr, }, indt))
  let predenv = make_return_predicate_ltac_lvar(env, sigma, na, c, cj.uj_val)
  let (psign, env_p) = predenv.push_rel_context(sigma, cases_rc(psign))
  let (sigma, pred, p) = match po {
    Some(p) => {
      let (sigma, pj) = eval_type_pretyper(
        self,
        flags~,
        empty_valcon,
        env_p,
        sigma,
        p,
      )
      let ccl = @engine.nf_evar(sigma, pj.utj_val)
      let pred = @engine.it_mk_lambda_or_letin_e(ccl, psign)
      let typ = @kernel.lift(
        -nar,
        beta_applist(sigma, (pred, @list.List::singleton(cj.uj_val))),
      )
      (sigma, pred, typ)
    }
    None => {
      let (sigma, p) = match tycon {
        Some(ty) => (sigma, ty)
        None => env.new_type_evar(sigma, src=(loc, CasesType(false)))
      }
      (
        sigma,
        @engine.it_mk_lambda_or_letin_e(@kernel.lift(nar + 1, p), psign),
        p,
      )
    }
  }
  let pred = @engine.nf_evar(sigma, pred)
  let p = @engine.nf_evar(sigma, p)
  let f = (sigma : @engine.EvarMap, cs : ConstructorSummary, b : GlobConstr) => {
    let n = cs.cs_args.length()
    let pi = @kernel.lift(n, pred) // liftn n 2 pred ?
    let pi = beta_applist(
      sigma,
      (pi, @list.List::singleton(build_dependent_constructor(cs))),
    )
    let cs_args = cs.cs_args.decls.map(d => {
      cases_map_constr(c => whd_betaiota(genv, sigma, c), d)
    })
    let csgn = cs_args.map(d => cases_set_name(Anonymous, d))
    let (_, env_c) = env.push_rel_context(sigma, cases_rc(csgn))
    let (sigma, bj) = pretype(mk_tycon(pi), env_c, sigma, b)
    (sigma, @engine.it_mk_lambda_or_letin_e(bj.uj_val, cases_rc(cs_args)))
  }
  let (sigma, b1) = f(sigma, cstrs[0], b1)
  let (sigma, b2) = f(sigma, cstrs[1], b2)
  let (sigma, v) = {
    let (ind, _) = dest_ind_family(indf)
    let pred = @engine.nf_evar(sigma, pred)
    let (sigma, rci) = check_allowed_sort(genv, sigma, ind, cj.uj_val, pred)
    let ci = make_case_info(genv, ind.0, IfStyle)
    (
      sigma,
      @engine.contract_case_e(genv, sigma, {
        ci,
        ret: pred,
        ret_relevance: rci,
        invert: make_case_invert(genv, sigma, indty, case_relevance=rci, ci),
        scrutinee: cj.uj_val,
        branches: [b1, b2],
      }),
    )
  }
  let cj : @kernel.Judgment = { uj_val: v, uj_type: p, }
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, cj, tycon),
  )
}

///|
fn default_pretype_cast(
  self : Pretyper,
  x : (GlobConstr, @kernel.CastKind?, GlobConstr),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (c, k, t) = x
  let genv = env.env()
  let pretype = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    c : GlobConstr,
  ) => eval_pretyper(self, flags~, tycon, env, sigma, c)
  let (sigma, cj) = {
    let (sigma, tj) = eval_type_pretyper(
      self,
      flags~,
      empty_valcon,
      env,
      sigma,
      t,
    )
    let tval = @engine.nf_evar(sigma, tj.utj_val)
    let ((sigma, cj), tval) = match k {
      Some(VMcast) => {
        let (sigma, cj) = pretype(empty_tycon, env, sigma, c)
        let cty = @engine.nf_evar(sigma, cj.uj_type)
        let tval = @engine.nf_evar(sigma, tval)
        match vm_infer_conv(genv, sigma, cty, tval) {
          Some(sigma) => ((sigma, cj), tval)
          None =>
            error_actual_type(
              loc?,
              genv,
              sigma,
              cj,
              tval,
              ConversionFailed(genv, cty, tval),
            )
        }
      }
      Some(NATIVEcast) => {
        let (sigma, cj) = pretype(empty_tycon, env, sigma, c)
        let cty = @engine.nf_evar(sigma, cj.uj_type)
        let tval = @engine.nf_evar(sigma, tval)
        match native_infer_conv(genv, sigma, cty, tval) {
          Some(sigma) => ((sigma, cj), tval)
          None =>
            error_actual_type(
              loc?,
              genv,
              sigma,
              cj,
              tval,
              ConversionFailed(genv, cty, tval),
            )
        }
      }
      None | Some(DEFAULTcast) => (pretype(mk_tycon(tval), env, sigma, c), tval)
    }
    let v = match k {
      None => cj.uj_val
      Some(k) => @engine.mk_cast(cj.uj_val, k, tval)
    }
    (sigma, @kernel.make_judge(v, tval))
  }
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, cj, tycon),
  )
}

///|
/// [pretype_type valcon env sigma c]: coerces [c] into a type.
fn default_pretype_type(
  self : Pretyper,
  c : GlobConstr,
  _loc : @lib.Loc?,
  flags : PretypeFlags,
  valcon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.TypeJudgment) raise {
  let genv = env.env()
  match c.get() {
    GHole(knd) => {
      let loc = loc_of_glob_constr(c)
      let naming = naming_of_glob_kind(knd)
      let knd = kind_of_glob_kind(knd)
      match valcon {
        Some(v) => {
          let (sigma, s) = {
            let t = get_type_of(genv, sigma, v)
            match @engine.kind(sigma, whd_all(genv, sigma, t)) {
              Sort(s) => (sigma, s)
              Evar(evk, args) if @engine.is_Type(
                  sigma,
                  @engine.existential_type(sigma, (evk, args)),
                ) => define_evar_as_sort(genv, sigma, (evk, args))
              _ =>
                abort("Anomaly: Found a type constraint which is not a type.")
            }
          }
          // Correction of bug #5315 : we need to define an evar for *all*
          // holes
          let (sigma, evkt) = env.new_evar(
            sigma,
            src=(loc, knd),
            naming~,
            @engine.mk_sort(s),
          )
          let ev = @engine.dest_evar(sigma, evkt).0
          let sigma = sigma.define_(ev, @engine.nf_evar(sigma, v))
          // End of correction of bug #5315
          (sigma, { utj_val: v, utj_type: s, })
        }
        None => {
          let (sigma, s) = sigma.new_sort_variable(@engine.univ_flexible_alg)
          let (sigma, utj_val) = env.new_evar(
            sigma,
            src=(loc, knd),
            naming~,
            @engine.mk_sort(s),
          )
          let sigma = if flags.program_mode {
            mark_obligation_evar(sigma, knd, utj_val)
          } else {
            sigma
          }
          (sigma, { utj_val, utj_type: s, })
        }
      }
    }
    _ => {
      let (sigma, j) = eval_pretyper(self, flags~, empty_tycon, env, sigma, c)
      let loc = loc_of_glob_constr(c)
      let (sigma, tj) = inh_coerce_to_sort(
        loc?,
        use_coercions=flags.use_coercions,
        genv,
        sigma,
        j,
      )
      match valcon {
        None => (sigma, tj)
        Some(v) =>
          try {
            let sigma = unify_leq_delay(genv, sigma, v, tj.utj_val)
            (sigma, tj)
          } catch {
            UnableToUnify(sigma, e) =>
              error_unexpected_type(
                loc?=loc_of_glob_constr(c),
                genv,
                sigma,
                tj.utj_val,
                v,
                e,
              )
            e => raise e
          }
      }
    }
  }
}

///|
fn default_pretype_int(
  _self : Pretyper,
  i : Int64,
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let resj = judge_of_int(env.env(), i)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, resj, tycon),
  )
}

///|
fn default_pretype_float(
  _self : Pretyper,
  f : Double,
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let resj = judge_of_float(env.env(), f)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, resj, tycon),
  )
}

///|
fn default_pretype_string(
  _self : Pretyper,
  s : Bytes,
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let resj = judge_of_string(env.env(), s)
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, resj, tycon),
  )
}

///|
fn default_pretype_array(
  self : Pretyper,
  x : (GlobInstance?, Array[GlobConstr], GlobConstr, GlobConstr),
  loc : @lib.Loc?,
  flags : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (u, t, def, ty) = x
  let genv = env.env()
  let array_kn = match genv.retroknowledge.retro_array {
    Some(c) => c
    None =>
      @lib.user_err(
        @lib.str(
          "The type array must be registered before this construction can be typechecked.",
        ),
      )
  }
  if @kernel.parray_max_length < t.length().to_int64() {
    raise_type_error(loc?, genv, sigma, TooLargeArrayLiteral(t.length()))
  }
  let (sigma, u) = match u {
    None => (sigma, None)
    Some(
      { qualities: Empty, univlevels: Empty, extensible_univlevels: true, .. },
    ) => {
      let u : GlobLevel = UAnonymous(rigid=UnivFlexible(false))
      let (sigma, u) = glob_level(loc?, sigma, u)
      (sigma, Some(u))
    }
    Some({ qualities: Empty, univlevels: More(u, tail=Empty), .. }) => {
      let (sigma, u) = glob_level(loc?, sigma, u)
      (sigma, Some(u))
    }
    Some({ qualities: qs, univlevels: us, .. }) =>
      @lib.Loc::raise_with_loc(
        @engine.UniverseLengthMismatch(loc, {
          gref: ConstRef(array_kn),
          actual: (qs.length(), us.length()),
          expect: (0, 1),
        }),
        loc?,
      )
  }
  let (sigma, tycon2) = split_as_array(genv, sigma, tycon)
  let (sigma, jty) = eval_type_pretyper(self, flags~, tycon2, env, sigma, ty)
  let (sigma, jdef) = eval_pretyper(
    self,
    flags~,
    mk_tycon(jty.utj_val),
    env,
    sigma,
    def,
  )
  let mut sigma = sigma
  let jt = []
  for e in t {
    let (sigma2, j) = eval_pretyper(
      self,
      flags~,
      mk_tycon(jty.utj_val),
      env,
      sigma,
      e,
    )
    sigma = sigma2
    jt.push(j)
  }
  let (sigma, u) = match u {
    Some(u) => (sigma, u)
    None => sigma.new_univ_level_variable(@engine.univ_flexible)
  }
  let sigma = sigma.set_leq_sort(
    // we retype because it may be an evar which has been defined, resulting
    // in a lower sort cf #18480
    get_sort_of(genv, sigma, jty.utj_val),
    @engine.ESorts::make(@kernel.Sort::of_univ(@kernel.Universe::make(u))),
  )
  let u : @kernel.Instance = { quals: [], univs: [u], }
  let ta = @engine.mk_const_u(array_kn, u)
  let j : @kernel.Judgment = {
    uj_val: Array(u, jt.map(j => j.uj_val), jdef.uj_val, jty.utj_val),
    uj_type: @engine.mk_app_e(ta, [jdef.uj_type]),
  }
  pretyping_discard_trace(
    inh_conv_coerce_to_tycon(loc?, flags~, env, sigma, j, tycon),
  )
}

///|
/// [default_pretyper]
pub let default_pretyper : Pretyper = {
  pretype_ref: default_pretype_ref,
  pretype_var: default_pretype_var,
  pretype_evar: default_pretype_evar,
  pretype_patvar: default_pretype_patvar,
  pretype_app: default_pretype_app,
  pretype_proj: default_pretype_proj,
  pretype_lambda: default_pretype_lambda,
  pretype_prod: default_pretype_prod,
  pretype_letin: default_pretype_letin,
  pretype_cases: default_pretype_cases,
  pretype_lettuple: default_pretype_lettuple,
  pretype_if: default_pretype_if,
  pretype_rec: default_pretype_rec,
  pretype_sort: default_pretype_sort,
  pretype_hole: default_pretype_hole,
  pretype_genarg: default_pretype_genarg,
  pretype_cast: default_pretype_cast,
  pretype_int: default_pretype_int,
  pretype_float: default_pretype_float,
  pretype_string: default_pretype_string,
  pretype_array: default_pretype_array,
  pretype_type: default_pretype_type,
}

///|
/// [pretype ~flags tycon env sigma c]: attempts to type [c] in environment
/// [env], with existential variables [sigma] and the type constraint
/// [tycon].
pub fn pretype(
  flags~ : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  c : GlobConstr,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  eval_pretyper(default_pretyper, flags~, tycon, env, sigma, c)
}

///|
/// [pretype_type ~flags tycon env sigma c]
pub fn pretype_type(
  flags~ : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  c : GlobConstr,
) -> (@engine.EvarMap, @kernel.TypeJudgment) raise {
  eval_type_pretyper(default_pretyper, flags~, tycon, env, sigma, c)
}

///|
/// [ise_pretype_gen flags env sigma lvar kind c]
pub fn ise_pretype_gen(
  flags : InferenceFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lvar : LtacVarMap,
  kind : TypingConstraint,
  c : GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  let pretype_flags : PretypeFlags = {
    program_mode: flags.program_mode,
    use_coercions: flags.use_coercions,
    poly: flags.poly,
    undeclared_evars_rr: flags.undeclared_evars_rr,
    unconstrained_sorts: flags.unconstrained_sorts,
    resolve_tc: match flags.use_typeclasses {
      NoUseTC => false
      UseTC | UseTCForConv => true
    },
  }
  let genv = GlobEnv::make(env, sigma, lvar)
  let (sigma2, c2, c2_ty) = match kind {
    WithoutTypeConstraint => {
      let (sigma, j) = pretype(flags=pretype_flags, empty_tycon, genv, sigma, c)
      (sigma, j.uj_val, j.uj_type)
    }
    OfType(exptyp) => {
      let (sigma, j) = pretype(
        flags=pretype_flags,
        mk_tycon(exptyp),
        genv,
        sigma,
        c,
      )
      (sigma, j.uj_val, j.uj_type)
    }
    IsType => {
      let (sigma, tj) = pretype_type(
        flags=pretype_flags,
        empty_valcon,
        genv,
        sigma,
        c,
      )
      (sigma, tj.utj_val, @engine.mk_sort(tj.utj_type))
    }
  }
  process_inference_flags(flags, genv.env(), sigma, (sigma2, c2, c2_ty))
}

///|
/// [default_inference_flags fail]
pub fn default_inference_flags(fail : Bool) -> InferenceFlags {
  {
    use_coercions: true,
    use_typeclasses: UseTC,
    solve_unification_constraints: true,
    fail_evar: fail,
    expand_evars: true,
    program_mode: false,
    poly: @engine.poly_flags_default,
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
}

///|
/// [no_classes_no_fail_inference_flags]
pub let no_classes_no_fail_inference_flags : InferenceFlags = {
  use_coercions: true,
  use_typeclasses: NoUseTC,
  solve_unification_constraints: true,
  fail_evar: false,
  expand_evars: true,
  program_mode: false,
  poly: @engine.poly_flags_default,
  undeclared_evars_rr: false,
  unconstrained_sorts: false,
}

///|
/// [all_and_fail_flags]
pub let all_and_fail_flags : InferenceFlags = default_inference_flags(true)

///|
/// [all_no_fail_flags]
pub let all_no_fail_flags : InferenceFlags = default_inference_flags(false)

///|
/// [ise_pretype_gen_ctx flags env sigma lvar kind c]
fn ise_pretype_gen_ctx(
  flags : InferenceFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lvar : LtacVarMap,
  kind : TypingConstraint,
  c : GlobConstr,
) -> (@kernel.Constr, @engine.UState) raise {
  let (sigma, c, _) = ise_pretype_gen(flags, env, sigma, lvar, kind, c)
  (c, sigma.ustate())
}

///|
/// [understand ?flags ?expected_type env sigma c]: standard call to get a
/// constr from a glob_constr, resolving implicit arguments and coercions,
/// and compiling pattern-matching; by default all conversion problems must
/// be solved and no unresolved evar may remain.
pub fn understand(
  flags~ : InferenceFlags = all_and_fail_flags,
  expected_type~ : TypingConstraint = WithoutTypeConstraint,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : GlobConstr,
) -> (@kernel.Constr, @engine.UState) raise {
  ise_pretype_gen_ctx(flags, env, sigma, empty_lvar, expected_type, c)
}

///|
/// [understand_tcc_ty ?flags env sigma ?expected_type c]: as
/// [understand_tcc] but also returns the type of the elaborated term. The
/// [expand_evars] flag is not applied to the type (only to the term).
pub fn understand_tcc_ty(
  flags~ : InferenceFlags = all_no_fail_flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  expected_type~ : TypingConstraint = WithoutTypeConstraint,
  c : GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  ise_pretype_gen(flags, env, sigma, empty_lvar, expected_type, c)
}

///|
/// [understand_tcc ?flags env sigma ?expected_type c]
pub fn understand_tcc(
  flags? : InferenceFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  expected_type? : TypingConstraint,
  c : GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, c, _) = understand_tcc_ty(flags?, env, sigma, expected_type?, c)
  (sigma, c)
}

///|
/// [understand_ltac flags env sigma lvar kind c]
pub fn understand_ltac(
  flags : InferenceFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lvar : LtacVarMap,
  kind : TypingConstraint,
  c : GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, c, _) = ise_pretype_gen(flags, env, sigma, lvar, kind, c)
  (sigma, c)
}

///|
/// [understand_ltac_ty flags env sigma lvar kind c]
pub fn understand_ltac_ty(
  flags : InferenceFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lvar : LtacVarMap,
  kind : TypingConstraint,
  c : GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  ise_pretype_gen(flags, env, sigma, lvar, kind, c)
}

///|
/// [understand_uconstr ?flags ?expected_type env sigma c]: fully evaluate
/// an untyped constr.
pub fn understand_uconstr(
  flags~ : InferenceFlags = all_and_fail_flags,
  expected_type~ : TypingConstraint = WithoutTypeConstraint,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : ClosedGlobConstr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let { closure, term, } = c
  let vars : LtacVarMap = {
    ltac_constrs: closure.typed,
    ltac_uconstrs: closure.untyped,
    ltac_idents: closure.idents,
    ltac_genargs: closure.genargs,
  }
  understand_ltac(flags, env, sigma, vars, expected_type, term)
}

///|
/// [path_convertible env sigma cl p q]
pub fn path_convertible(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : ClTyp,
  p : @list.List[CoeInfoTyp],
  q : @list.List[CoeInfoTyp],
) -> Bool raise {
  let mk_gref = (r : @kernel.GlobRef) => @lib.DAst::make(GRef(r, None))
  let mk_gvar = (id : String) => @lib.DAst::make(GVar(id))
  let mk_gapp = (rt : GlobConstr, rtl : @list.List[GlobConstr]) => {
    @lib.DAst::make(GApp(rt, rtl))
  }
  let mk_glambda = (n : @kernel.Name, t : GlobConstr, b : GlobConstr) => {
    @lib.DAst::make(GLambda(n, None, Explicit, t, b))
  }
  let mk_gsort = (u : GlobSort) => @lib.DAst::make(GSort(u))
  let mk_ghole = () => @lib.DAst::make(GHole(GBinderType(Anonymous)))
  let lambdas = (names : Array[String], t : GlobConstr) => {
    let mut t = t
    for i = names.length() - 1; i >= 0; i = i - 1 {
      t = mk_glambda(Name(names[i]), mk_ghole(), t)
    }
    t
  }
  let path_to_gterm = (p : @list.List[CoeInfoTyp]) => {
    match p {
      More(ic, tail=p2) => {
        let names = Array::makei(ic.coe_param + 1, n => "x" + n.to_string())
        let mut t = mk_gapp(
          mk_gref(ic.coe_value),
          @list.List(names.map(mk_gvar)),
        )
        for ic in p2 {
          t = mk_gapp(
            mk_gref(ic.coe_value),
            @list.List::repeat(ic.coe_param, mk_ghole()).concat(
              @list.List::singleton(t),
            ),
          )
        }
        lambdas(names, t)
      }
      Empty => {
        // identity function for the class [i].
        let params = match class_nparams(cl) {
          Some(n) => n
          None => raise @library.NotFound
        }
        let clty = match cl {
          CL_SORT => mk_gsort((None, UAnonymous(rigid=UnivFlexible(false))))
          CL_FUN => abort("Anomaly: A source class must not be Funclass.")
          CL_SECVAR(v) => mk_gref(VarRef(v))
          CL_CONST(c) => mk_gref(ConstRef(c))
          CL_IND(i) => mk_gref(IndRef(i))
          CL_PROJ(p) => mk_gref(ConstRef(env.projection_repr_constant(p)))
        }
        let names = Array::makei(params, n => "x" + n.to_string())
        lambdas(
          names,
          mk_glambda(
            Name("x"),
            mk_gapp(clty, @list.List(names.map(mk_gvar))),
            mk_gvar("x"),
          ),
        )
      }
    }
  }
  try {
    let (sigma, tp) = understand_tcc(env, sigma, path_to_gterm(p))
    let (sigma, tq) = understand_tcc(env, sigma, path_to_gterm(q))
    if sigma.has_undefined() {
      false
    } else {
      let _ = unify_delay(env, sigma, tp, tq)
      true
    }
  } catch {
    e =>
      match pretyping_unlocated(e) {
        UnableToUnify(_) | PretypeError(_) => false
        _ => raise e
      }
  }
}

///|
fn init_pretyping_main_part3() -> Unit {
  install_path_comparator(path_convertible)
}
