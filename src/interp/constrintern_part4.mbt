// Port of interp/constrintern.ml (part 4): utilities for application and
// the main loop (the [Interner] record of internalization functions, one
// per constructor of [constr_expr], and its default instance).
//
// Deviations: see constrintern.mbt.

// ---------------------------------------------------------------------------
// Utilities for application

///|
/// [get_implicit_name n imps]
fn cint_get_implicit_name(
  n : Int32,
  imps : @list.List[ImplicitStatus],
) -> String {
  match imps.nth(n - 1) {
    Some(imp) => name_of_implicit(imp)
    None => abort("Constrintern.get_implicit_name: List.nth")
  }
}

///|
/// [set_hole_implicit i na imp r]
fn cint_set_hole_implicit(
  i : Int32,
  na : String,
  imp : ImplicitStatus,
  r : @lib.CAst[@kernel.GlobRef]?,
) -> @pretyping.GlobConstr {
  let (loc, r) = match r {
    Some({ loc, v, }) => (loc, v)
    None => abort("Only refs have implicits.")
  }
  @lib.DAst::make(
    GHole(GImplicitArg(r, (i, na), force_inference_of(imp))),
    loc?,
  )
}

///|
/// [exists_implicit_name id imps]
fn cint_exists_implicit_name(
  id : String,
  imps : @list.List[ImplicitStatus],
) -> Bool {
  imps.any(imp => is_status_implicit(imp) && id == name_of_implicit(imp))
}

///|
fn cint_print_allowed_named_implicit(
  imps : @list.List[ImplicitStatus],
) -> @lib.Pp {
  let l = imps.filter_map(imp => {
    match imp {
      Some({ impl_pos: (Name(id), _, _), .. }) => Some(id)
      _ => None
    }
  })
  match l {
    Empty => @lib.mt()
    l => {
      let n = l.length()
      @lib.str(" (possible ") +
      @lib.str(@clib.CString::plural(n, "name")) +
      @lib.str(":") +
      @lib.spc() +
      @lib.pr_sequence(@lib.str, l) +
      @lib.str(")")
    }
  }
}

///|
fn cint_print_allowed_nondep_implicit(
  imps : @list.List[ImplicitStatus],
) -> @lib.Pp {
  let l = imps.filter_map(imp => {
    match imp {
      Some({ impl_pos: (_, _, Some(n)), .. }) => Some(n)
      _ => None
    }
  })
  match l {
    Empty => @lib.mt()
    l => {
      let n = l.length()
      @lib.str(" (possible ") +
      @lib.str(@clib.CString::plural(n, "position")) +
      @lib.str(":") +
      @lib.spc() +
      @lib.pr_sequence(@lib.int, l) +
      @lib.str(")")
    }
  }
}

///|
/// An application argument with its optional explicitation.
type CintAppArg = (ConstrExpr, @lib.CAst[Explicitation]?)

///|
/// Arguments given by name or position: [(pos, (loc, a))].
type CintExplArgs = @list.List[(Explicitation, (@lib.Loc?, ConstrExpr))]

///|
/// [extract_explicit_arg imps args]
fn cint_extract_explicit_arg(
  imps : @list.List[ImplicitStatus],
  args : @list.List[CintAppArg],
) -> (CintExplArgs, @list.List[ConstrExpr]) raise {
  match args {
    Empty => (@list.List([]), @list.List([]))
    More((a, e), tail=l) => {
      let (eargs, rargs) = cint_extract_explicit_arg(imps, l)
      match e {
        None => (eargs, rargs.prepend(a))
        Some({ loc, v: pos, }) => {
          let mem_assoc = eargs.any(p => p.0 == pos)
          match pos {
            ExplByName(id) => {
              if !cint_exists_implicit_name(id, imps) {
                @lib.user_err(
                  loc?,
                  @lib.str("Wrong argument name ") +
                  @lib.str(id) +
                  cint_print_allowed_named_implicit(imps) +
                  @lib.str("."),
                )
              }
              if mem_assoc {
                @lib.user_err(
                  loc?,
                  @lib.str("Argument name ") +
                  @lib.str(id) +
                  @lib.str(" occurs more than once."),
                )
              }
            }
            ExplByPos(p) => {
              if !is_nondep_implicit(p, imps) {
                @lib.user_err(
                  loc?,
                  @lib.str("Wrong argument position ") +
                  @lib.int(p) +
                  cint_print_allowed_nondep_implicit(imps) +
                  @lib.str("."),
                )
              }
              if mem_assoc {
                @lib.user_err(
                  loc?,
                  @lib.str("Argument at position ") +
                  @lib.int(p) +
                  @lib.str(" is mentioned more than once."),
                )
              }
            }
          }
          (eargs.prepend((pos, (loc, a))), rargs)
        }
      }
    }
  }
}

///|
/// [extract_regular_arguments args]
fn cint_extract_regular_arguments(
  args : @list.List[CintAppArg],
) -> @list.List[ConstrExpr] raise {
  let res = []
  for p in args {
    match p {
      (_, Some(pos)) =>
        @lib.user_err(loc?=pos.loc, @lib.str("Unexpected explicit argument."))
      (a, None) => res.push(a)
    }
  }
  @list.List(res)
}

// ---------------------------------------------------------------------------
// Main loop

///|
/// The variables of Ltac and of notations being interpreted
/// ([ltac_sign * Genintern.ntnvar_status Id.Map.t]).
type CintLvar = (LtacSign, CintNtnVars)

///|
/// [Interner.fn]: an internalization function for a constructor of
/// [constr_expr] with argument [A] (OCaml's [?loc] is the [@lib.Loc?]
/// argument).
pub type InternerFn[A] = (
  Interner,
  @kernel.Env,
  InternEnv,
  (LtacSign, @sorted_map.SortedMap[String, NtnvarStatus]),
  @lib.Loc?,
  A,
) -> @pretyping.GlobConstr raise

///|
/// [Interner.t]: the internalization functions, one per constructor of
/// [constr_expr]; each one receives the whole record for recursive calls.
pub(all) struct Interner {
  ref_ : InternerFn[(@library.Qualid, InstanceExpr?)]
  fix : InternerFn[(@lib.CAst[String], @list.List[FixExpr])]
  cofix : InternerFn[(@lib.CAst[String], @list.List[CofixExpr])]
  prodn : InternerFn[(@list.List[LocalBinderExpr], ConstrExpr)]
  lambdan : InternerFn[(@list.List[LocalBinderExpr], ConstrExpr)]
  letin : InternerFn[
    (@lib.CAst[@kernel.Name], ConstrExpr, ConstrExpr?, ConstrExpr),
  ]
  appexpl : InternerFn[
    ((@library.Qualid, InstanceExpr?), @list.List[ConstrExpr]),
  ]
  app : InternerFn[
    (ConstrExpr, @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)]),
  ]
  proj : InternerFn[
    (
      Bool,
      (@library.Qualid, InstanceExpr?),
      @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
      ConstrExpr,
    ),
  ]
  record : InternerFn[(ConstrExpr?, @list.List[(@library.Qualid, ConstrExpr)])]
  cases : InternerFn[
    (
      @kernel.CaseStyle,
      ConstrExpr?,
      @list.List[CaseExpr],
      @list.List[BranchExpr],
    ),
  ]
  lettuple : InternerFn[
    (
      @list.List[@lib.CAst[@kernel.Name]],
      (@lib.CAst[@kernel.Name]?, ConstrExpr?),
      ConstrExpr,
      ConstrExpr,
    ),
  ]
  if_ : InternerFn[
    (
      ConstrExpr,
      (@lib.CAst[@kernel.Name]?, ConstrExpr?),
      ConstrExpr,
      ConstrExpr,
    ),
  ]
  hole : InternerFn[@engine.GlobEvarKind?]
  genarg : InternerFn[@pretyping.GenConstrRaw]
  genargglob : InternerFn[@pretyping.GenConstrGlb]
  patvar : InternerFn[String]
  evar : InternerFn[
    (@lib.CAst[String], @list.List[(@lib.CAst[String], ConstrExpr)]),
  ]
  sort : InternerFn[SortExpr]
  cast : InternerFn[(ConstrExpr, @kernel.CastKind?, ConstrExpr)]
  notation : InternerFn[
    (NotationWithOptionalScope?, Notation, NotationSubstitution),
  ]
  generalization : InternerFn[(@pretyping.BindingKind, ConstrExpr)]
  prim : InternerFn[PrimToken]
  delimiters : InternerFn[(DelimiterDepth, String, ConstrExpr)]
  array : InternerFn[(InstanceExpr?, Array[ConstrExpr], ConstrExpr, ConstrExpr)]
}

///|
/// [Interner.eval self genv env lvar ?loc c]
pub fn Interner::eval(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : (LtacSign, @sorted_map.SortedMap[String, NtnvarStatus]),
  loc : @lib.Loc?,
  c : ConstrExprR,
) -> @pretyping.GlobConstr raise {
  match c {
    CRef(ref_, us) => (self.ref_)(self, genv, env, lvar, loc, (ref_, us))
    CFix(lid, dl) => (self.fix)(self, genv, env, lvar, loc, (lid, dl))
    CCoFix(lid, dl) => (self.cofix)(self, genv, env, lvar, loc, (lid, dl))
    CProdN(bl, c2) => (self.prodn)(self, genv, env, lvar, loc, (bl, c2))
    CLambdaN(bl, c2) => (self.lambdan)(self, genv, env, lvar, loc, (bl, c2))
    CLetIn(na, c1, t, c2) =>
      (self.letin)(self, genv, env, lvar, loc, (na, c1, t, c2))
    CAppExpl((ref_, us), args) =>
      (self.appexpl)(self, genv, env, lvar, loc, ((ref_, us), args))
    CApp(f, args) => (self.app)(self, genv, env, lvar, loc, (f, args))
    CProj(expl, f, args, c) =>
      (self.proj)(self, genv, env, lvar, loc, (expl, f, args, c))
    CRecord(def, fs) => (self.record)(self, genv, env, lvar, loc, (def, fs))
    CCases(sty, rtnpo, tms, eqns) =>
      (self.cases)(self, genv, env, lvar, loc, (sty, rtnpo, tms, eqns))
    CLetTuple(nal, (na, po), b, c) =>
      (self.lettuple)(self, genv, env, lvar, loc, (nal, (na, po), b, c))
    CIf(c, (na, po), b1, b2) =>
      (self.if_)(self, genv, env, lvar, loc, (c, (na, po), b1, b2))
    CHole(k) => (self.hole)(self, genv, env, lvar, loc, k)
    CGenarg(gen) => (self.genarg)(self, genv, env, lvar, loc, gen)
    CGenargGlob(gen) => (self.genargglob)(self, genv, env, lvar, loc, gen)
    CPatVar(n) => (self.patvar)(self, genv, env, lvar, loc, n)
    CEvar(n, l) => (self.evar)(self, genv, env, lvar, loc, (n, l))
    CSort(s) => (self.sort)(self, genv, env, lvar, loc, s)
    CCast(c1, k, c2) => (self.cast)(self, genv, env, lvar, loc, (c1, k, c2))
    CNotation(key, ntn, args) =>
      (self.notation)(self, genv, env, lvar, loc, (key, ntn, args))
    CGeneralization(b, c) =>
      (self.generalization)(self, genv, env, lvar, loc, (b, c))
    CPrim(p) => (self.prim)(self, genv, env, lvar, loc, p)
    CDelimiters(depth, key, e) =>
      (self.delimiters)(self, genv, env, lvar, loc, (depth, key, e))
    CArray(u, t, def, ty) =>
      (self.array)(self, genv, env, lvar, loc, (u, t, def, ty))
  }
}

///|
/// [smart_gapp f loc l]
fn cint_smart_gapp(
  f : @pretyping.GlobConstr,
  loc : @lib.Loc?,
  l : @list.List[@pretyping.GlobConstr],
) -> @pretyping.GlobConstr raise {
  match l {
    Empty => f
    l => {
      let loc2 = f.loc
      match f.get() {
        GApp(g, args) =>
          @lib.DAst::make(
            GApp(g, args.concat(l)),
            loc?=@lib.Loc::merge_opt(loc2, loc),
          )
        _ =>
          @lib.DAst::make(
            GApp(f, l),
            loc?=@lib.Loc::merge_opt(@pretyping.loc_of_glob_constr(f), loc),
          )
      }
    }
  }
}

///|
/// [intern self genv env lvar c]
fn cint_intern(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  self.eval(genv, env, lvar, c.loc, c.v)
}

///|
/// The [intern] closure [intern self genv env lvar] as passed to the
/// binder functions.
fn cint_intern_fun(
  self : Interner,
  genv : @kernel.Env,
  lvar : CintLvar,
) -> CintIntern {
  (env, c) => cint_intern(self, genv, env, lvar, c)
}

///|
/// [intern_type self genv env]
fn cint_intern_type(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  cint_intern(self, genv, cint_set_type_scope(env), lvar, c)
}

///|
/// [intern_type_no_implicit self genv env]
fn cint_intern_type_no_implicit(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  cint_intern(
    self,
    genv,
    cint_restart_no_binders(cint_set_type_scope(env)),
    lvar,
    c,
  )
}

///|
/// [intern_no_implicit self genv env]
fn cint_intern_no_implicit(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  cint_intern(self, genv, cint_restart_no_binders(env), lvar, c)
}

///|
/// [intern_restart_binders self genv env]
fn cint_intern_restart_binders(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  cint_intern(self, genv, cint_restart_lambda_binders(env), lvar, c)
}

///|
/// [intern_type_restart_binders self genv env]
fn cint_intern_type_restart_binders(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  cint_intern(
    self,
    genv,
    cint_restart_prod_binders(cint_set_type_scope(env)),
    lvar,
    c,
  )
}

///|
/// [intern_args self genv env lvar subscopes args]
fn cint_intern_args(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  subscopes : @list.List[Subscopes],
  args : @list.List[ConstrExpr],
) -> @list.List[@pretyping.GlobConstr] raise {
  let res = []
  let mut subscopes = subscopes
  for a in args {
    let (enva, subscopes2) = cint_apply_scope_env(env, subscopes)
    res.push(cint_intern_no_implicit(self, genv, enva, lvar, a))
    subscopes = subscopes2
  }
  @list.List(res)
}

///|
/// [apply_args self genv env lvar loc hd args]
fn cint_apply_args(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  hd : @pretyping.GlobConstr,
  args : @list.List[ConstrExpr],
) -> @pretyping.GlobConstr raise {
  let (_, _, subscopes) = cint_find_appl_head_data(genv, env, lvar, hd)
  cint_smart_gapp(
    hd,
    loc,
    cint_intern_args(self, genv, env, lvar, subscopes, args),
  )
}

///|
/// The fixed parameters of the [aux] function of [intern_impargs].
priv struct CintImpargsCtx {
  self : Interner
  genv : @kernel.Env
  env : InternEnv
  lvar : CintLvar
  head : @lib.CAst[@kernel.GlobRef]?
  allimps : @list.List[ImplicitStatus]
}

///|
/// [aux n imps subscopes eargs rargs] of [intern_impargs]. As in OCaml,
/// the argument is internalized after the rest of the list (OCaml
/// evaluates the arguments of [::] right to left).
fn cint_impargs_aux(
  ctx : CintImpargsCtx,
  n : Int32,
  imps : @list.List[ImplicitStatus],
  subscopes : @list.List[Subscopes],
  eargs : CintExplArgs,
  rargs : @list.List[ConstrExpr],
) -> @list.List[@pretyping.GlobConstr] raise {
  let (enva, subscopes2) = cint_apply_scope_env(ctx.env, subscopes)
  match (imps, rargs) {
    (More(imp, tail=imps2), rargs) if is_status_implicit(imp) => {
      let found = try {
        let (eargs2, (_, (_, a))) = cint_extract_first(
          (p : (Explicitation, (@lib.Loc?, ConstrExpr))) => {
            match_implicit(imp, p.0)
          },
          eargs,
        )
        let rest = cint_impargs_aux(
          ctx,
          n + 1,
          imps2,
          subscopes2,
          eargs2,
          rargs,
        )
        Some(
          rest.prepend(
            cint_intern_no_implicit(ctx.self, ctx.genv, enva, ctx.lvar, a),
          ),
        )
      } catch {
        @library.NotFound => None
        e => raise e
      }
      match found {
        Some(l) => l
        None =>
          if rargs.is_empty() && eargs.is_empty() && !maximal_insertion_of(imp) {
            // Less regular arguments than expected: complete with implicit
            // arguments if maximal insertion is set
            @list.List([])
          } else {
            let rest = cint_impargs_aux(
              ctx,
              n + 1,
              imps2,
              subscopes2,
              eargs,
              rargs,
            )
            rest.prepend(
              cint_set_hole_implicit(
                n,
                cint_get_implicit_name(n, ctx.allimps),
                imp,
                ctx.head,
              ),
            )
          }
      }
    }
    (More(_, tail=impl2), More(a, tail=rargs2)) => {
      let rest = cint_impargs_aux(ctx, n + 1, impl2, subscopes2, eargs, rargs2)
      rest.prepend(
        cint_intern_no_implicit(ctx.self, ctx.genv, enva, ctx.lvar, a),
      )
    }
    (More(_, tail=_), Empty) => {
      if !eargs.is_empty() {
        let pr_position = (e : Explicitation) => {
          match e {
            ExplByName(id) => @lib.str(id)
            ExplByPos(n) => @lib.str("position ") + @lib.int(n)
          }
        }
        let (pos, (loc, _)) = cint_hd(eargs)
        @lib.user_err(
          loc?,
          @lib.str(
            "Not enough non implicit arguments to accept the argument bound to ",
          ) +
          pr_position(pos) +
          @lib.str("."),
        )
      }
      @list.List([])
    }
    (Empty, rargs) => {
      guard eargs.is_empty() else {
        abort("Constrintern.intern_impargs: assert")
      }
      cint_intern_args(ctx.self, ctx.genv, ctx.env, ctx.lvar, subscopes, rargs)
    }
  }
}

///|
/// [intern_impargs self genv env lvar head allimps subscopes args]
fn cint_intern_impargs(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  head : @lib.CAst[@kernel.GlobRef]?,
  allimps : @list.List[ImplicitStatus],
  subscopes : @list.List[Subscopes],
  args : @list.List[CintAppArg],
) -> @list.List[@pretyping.GlobConstr] raise {
  let (eargs, rargs) = cint_extract_explicit_arg(allimps, args)
  if parsing_explicit.val {
    if eargs.is_empty() {
      cint_intern_args(self, genv, env, lvar, subscopes, rargs)
    } else {
      @lib.user_err(
        @lib.str(
          "Arguments given by name or position not supported in explicit mode.",
        ),
      )
    }
  } else {
    let ctx = { self, genv, env, lvar, head, allimps, }
    cint_impargs_aux(ctx, 1, allimps, subscopes, eargs, rargs)
  }
}

///|
/// [apply_impargs self genv env lvar loc c args]
fn cint_apply_impargs(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  c : @pretyping.GlobConstr,
  args : @list.List[CintAppArg],
) -> @pretyping.GlobConstr raise {
  let (head, impls, subscopes) = cint_find_appl_head_data(genv, env, lvar, c)
  let imps = select_impargs_size(args.filter(p => p.1 is None).length(), impls)
  let args = cint_intern_impargs(
    self, genv, env, lvar, head, imps, subscopes, args,
  )
  cint_smart_gapp(c, loc, args)
}

///|
/// [intern_local_binder self genv env lvar bind] (with [env] the pair of
/// the environment and the binders already internalized, in reverse
/// order).
fn cint_intern_local_binder(
  self : Interner,
  genv : @kernel.Env,
  acc : (InternEnv, @list.List[@pretyping.ExtendedGlobLocalBinder]),
  lvar : CintLvar,
  bind : LocalBinderExpr,
) -> (InternEnv, @list.List[@pretyping.ExtendedGlobLocalBinder]) raise {
  cint_intern_local_binder_aux(
    dump=true,
    cint_intern_fun(self, genv, lvar),
    lvar.1,
    acc,
    bind,
  )
}

///|
/// [intern_multiple_pattern genv env ntnvars n pl]: expands a multiple
/// pattern into a disjunction of multiple patterns.
fn cint_intern_multiple_pattern(
  genv : @kernel.Env,
  env : InternEnv,
  ntnvars : CintNtnVars,
  n : Int32,
  pl : @list.List[CasesPatternExpr],
) -> (
  @list.List[@lib.CAst[String]],
  @list.List[(CintAliasSubst, @list.List[@pretyping.CasesPattern])],
) raise {
  let env : CintPatternInternEnv = {
    pat_ids: None,
    pat_scopes: cint_reset_tmp_scope(env).scopes,
  }
  let idsl_pll = pl.map(p => {
    cint_intern_cases_pattern(
      (loc, g) => cint_test_kind_tolerant(loc, g),
      genv,
      ntnvars,
      env,
      cint_empty_alias(),
      p,
    )
  })
  let loc = cint_loc_of_multiple_pattern(pl)
  cint_check_number_of_pattern(loc, n, pl)
  cint_product_of_cases_patterns(cint_empty_alias(), idsl_pll)
}

///|
/// [intern_disjunctive_multiple_pattern genv env ntnvars loc n mpl]:
/// expands a disjunction of multiple pattern.
fn cint_intern_disjunctive_multiple_pattern(
  genv : @kernel.Env,
  env : InternEnv,
  ntnvars : CintNtnVars,
  loc : @lib.Loc?,
  n : Int32,
  mpl : @list.List[@list.List[CasesPatternExpr]],
) -> (
  @list.List[@lib.CAst[String]],
  @list.List[(CintAliasSubst, @list.List[@pretyping.CasesPattern])],
) raise {
  guard !mpl.is_empty() else {
    abort("Constrintern.intern_disjunctive_multiple_pattern: assert")
  }
  let mpl2 = mpl.map(pl => {
    cint_intern_multiple_pattern(genv, env, ntnvars, n, pl)
  })
  let (idsl, mpl2) = mpl2.unzip()
  let ids = cint_hd(idsl)
  for p in mpl.map(cint_loc_of_multiple_pattern).zip(idsl) {
    cint_check_linearity(p.0, p.1)
  }
  cint_check_or_pat_variables(loc, ids, cint_tl(idsl))
  (ids, mpl2.flatten())
}

///|
/// [intern_eqn self genv env lvars n {loc; v = (lhs, rhs)}]: expands a
/// pattern-matching clause [lhs => rhs].
fn cint_intern_eqn(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvars : CintLvar,
  n : Int32,
  eqn : BranchExpr,
) -> @list.List[
  @lib.CAst[
    (
      @list.List[String],
      @list.List[@pretyping.CasesPattern],
      @pretyping.GlobConstr,
    ),
  ],
] raise {
  let loc = eqn.loc
  let (lhs, rhs) = eqn.v
  let (eqn_ids, pll) = cint_intern_disjunctive_multiple_pattern(
    genv,
    env,
    lvars.1,
    loc,
    n,
    lhs,
  )
  // Linearity implies the order in ids is irrelevant
  let eqn_ids = eqn_ids.map(x => x.v)
  let env_ids = eqn_ids.fold(init=env.ids, (s, id) => s.insert(id))
  pll.map(ap => {
    let (asubst, pl) = ap
    let rhs = replace_vars_constr_expr(asubst, rhs)
    let rhs2 = cint_intern_no_implicit(
      self,
      genv,
      { ..env, ids: env_ids, },
      lvars,
      rhs,
    )
    @lib.CAst::make((eqn_ids, pl, rhs2), loc?)
  })
}

///|
/// The result of [intern_case_item] for the "in" clause:
/// [(ind_ids, alias_subst, match_to_do)].
type CintMatchTd = (
  @sorted_set.SortedSet[String],
  CintAliasSubst,
  @list.List[(String, @pretyping.CasesPattern)],
)

///|
/// [intern_case_item self genv env lvar forbidden_names_for_gen (tm, na,
/// t)]
fn cint_intern_case_item(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  forbidden_names_for_gen : @sorted_set.SortedSet[String],
  item : CaseExpr,
) -> (
  (
    @pretyping.GlobConstr,
    (@kernel.Name, @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])]?),
  ),
  String?,
  CintMatchTd,
) raise {
  let (tm, na, t) = item
  // the "match" part
  let tm2 = cint_intern_no_implicit(self, genv, env, lvar, tm)
  // the "as" part
  let (extra_id, na) : (String?, @lib.CAst[@kernel.Name]) = {
    let loc = tm2.loc
    match (tm2.get(), na) {
      (GVar(id), None) if !lvar.1.contains(id) =>
        (Some(id), @lib.CAst::make(@kernel.Name::Name(id), loc?))
      (GRef(VarRef(id), _), None) =>
        (Some(id), @lib.CAst::make(@kernel.Name::Name(id), loc?))
      (_, None) => (None, @lib.CAst::make(@kernel.Name::Anonymous))
      (_, Some(lna)) => (None, lna)
    }
  }
  // the "in" part
  let (match_td, typ) : (
    CintMatchTd,
    @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])]?,
  ) = match t {
    Some(t) => {
      let (ind, ind_ids, alias_subst, l) = cint_intern_ind_pattern(
        genv,
        lvar.1,
        cint_env_for_pattern(cint_set_type_scope(env)),
        t,
      )
      let (mib, mip) = @kernel.lookup_mind_specif(genv, ind)
      let nparams = mib.mind_params_ctxt.decls.length()
      // for "in Vect n", we answer (["n","n"],[(loc,"n")])
      //
      // for "in Vect (S n)", we answer ((match over "m", relevant branch is
      // "S n"), abstract over "m") = ([("m","S n")],[(loc,"m")]) where "m"
      // is generated from the canonical name of the inductive and outside
      // of {forbidden_names_for_gen}
      let (match_to_do, nal) = {
        let add_name = (
          l : @list.List[(String, @pretyping.CasesPattern)],
          lna : @lib.CAst[@kernel.Name],
        ) => {
          match lna.v {
            Anonymous => l
            Name(y) as x =>
              l.prepend(
                (
                  y,
                  @lib.DAst::make(
                    @pretyping.CasesPatternR::PatVar(x),
                    loc?=lna.loc,
                  ),
                ),
              )
          }
        }
        let args_rel = match
          cint_chop(nparams, mip.mind_arity_ctxt.decls.rev()) {
          Some((_, args_rel)) => args_rel
          None => abort("Constrintern.intern_case_item: List.chop")
        }
        let mut case_rel_ctxt = args_rel
        let mut arg_pats = l
        let mut forbidden_names = forbidden_names_for_gen
        let mut match_acc : @list.List[(String, @pretyping.CasesPattern)] = @list.List([],
        )
        let mut var_acc : @list.List[@lib.CAst[@kernel.Name]] = @list.List([])
        while true {
          match (case_rel_ctxt, arg_pats) {
            (Empty, Empty) => {
              match_acc = add_name(match_acc, na)
              break
            }
            (
              More(
                LocalAssum(cano_name, ty)
                | LocalDef(cano_name, _, ty),
                tail=t,
              ),
              More(c, tail=tt),
            ) => {
              match c.get() {
                PatVar(x) => {
                  let loc = c.loc
                  match_acc = add_name(match_acc, @lib.CAst::make(x, loc?))
                  var_acc = var_acc.prepend(@lib.CAst::make(x, loc?))
                }
                _ => {
                  let fresh = @engine.next_name_away_with_default_using_types(
                    genv,
                    @engine.EvarMap::from_env(genv),
                    "iV",
                    cano_name.name,
                    forbidden_names,
                    ty,
                  )
                  forbidden_names = forbidden_names.insert(fresh)
                  match_acc = match_acc.prepend((fresh, c))
                  var_acc = var_acc.prepend(
                    @lib.CAst::make(
                      @kernel.Name::Name(fresh),
                      loc?=@pretyping.cases_pattern_loc(c),
                    ),
                  )
                }
              }
              case_rel_ctxt = t
              arg_pats = tt
            }
            _ => abort("Constrintern.intern_case_item: canonize_args")
          }
        }
        (match_acc, var_acc)
      }
      (
        (
          @sorted_set.SortedSet::from_iter(ind_ids.map(id => id.v).iter()),
          alias_subst,
          match_to_do,
        ),
        Some(
          @lib.CAst::make(
            (ind, nal.rev().map(x => x.v)),
            loc?=cases_pattern_expr_loc(t),
          ),
        ),
      )
    }
    None =>
      (
        (
          @sorted_set.SortedSet::empty(),
          @sorted_map.SortedMap::empty(),
          @list.List([]),
        ),
        None,
      )
  }
  ((tm2, (na.v, typ)), extra_id, match_td)
}

///|
/// [intern_proj self genv env lvar ?loc expl (qid, us) args1 c args2]
fn cint_intern_proj(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  expl : Bool,
  f : (@library.Qualid, InstanceExpr?),
  args1 : @list.List[CintAppArg],
  c : ConstrExpr,
  args2 : @list.List[CintAppArg],
) -> @pretyping.GlobConstr raise {
  let (qid, us) = f
  let intern = cint_intern_fun(self, genv, lvar)
  let (f, args1) = cint_intern_applied_reference(
    isproj=true,
    intern,
    env,
    genv.named_context_val(),
    lvar,
    us,
    args1,
    qid,
  )
  match cint_find_projection_data(f) {
    Some((p, us, args0, nexpectedparams)) => {
      // A reference registered as projection
      cint_check_not_notation_variable(f, lvar.1)
      let (head, impls, subscopes) = cint_find_appl_head_data(
        genv, env, lvar, f,
      )
      let (imps1, imps2) = if expl {
        (@list.List([]), @list.List([]))
      } else {
        let ngivenparams = args0.length() +
          cint_count((p : CintAppArg) => p.1 is None, args1)
        let nextraargs = args2.length()
        match
          select_impargs_size_for_proj(
            nexpectedparams~,
            ngivenparams~,
            nextraargs~,
            impls,
          ) {
          Ok((imps1, imps2)) => (imps1, imps2)
          Err(l) => {
            let l = l()
            // singular only when l = [1]
            let n = match l {
              More(n, tail=Empty) => n
              _ => 2
            }
            @lib.user_err(
              loc?=qid.loc,
              @lib.str("Projection ") +
              @library.pr_qualid(qid) +
              @lib.str(" expected ") +
              @lib.pr_choice(@lib.int, l) +
              @lib.str(@clib.CString::plural(n, " explicit parameter")) +
              @lib.str("."),
            )
          }
        }
      }
      let (subscopes1, subscopes2) = match
        cint_chop(nexpectedparams + 1, subscopes) {
        Some(p) => p
        None => (subscopes, @list.List([]))
      }
      let (c, args1) = cint_sep_last(
        cint_intern_impargs(
          self,
          genv,
          env,
          lvar,
          head,
          imps1,
          subscopes1,
          args1.concat(@list.List([(c, None)])),
        ),
      )
      let p = @lib.DAst::make(
        @pretyping.GlobConstrR::GProj((p, us), args0.concat(args1), c),
        loc?,
      )
      let args2 = cint_intern_impargs(
        self, genv, env, lvar, head, imps2, subscopes2, args2,
      )
      cint_smart_gapp(p, loc, args2)
    }
    None =>
      // Tolerate a use of t.(f) notation for an ordinary application until
      // a decision is taken about it
      if expl {
        intern(
          env,
          @lib.CAst::make(
            CAppExpl(
              (qid, us),
              args1.map(p => p.0).concat(args2.map(p => p.0).prepend(c)),
            ),
            loc?,
          ),
        )
      } else {
        intern(
          env,
          @lib.CAst::make(
            CApp(
              @lib.CAst::make(CRef(qid, us), loc?=qid.loc),
              args1.concat(args2.prepend((c, None))),
            ),
            loc?,
          ),
        )
      }
  }
}

///|
/// [ref self genv env lvar ?loc (ref, us)]
fn cint_h_ref(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (@library.Qualid, InstanceExpr?),
) -> @pretyping.GlobConstr raise {
  let (ref_, us) = x
  let (c, _) = cint_intern_applied_reference(
    isproj=false,
    cint_intern_fun(self, genv, lvar),
    env,
    genv.named_context_val(),
    lvar,
    us,
    @list.List([]),
    ref_,
  )
  cint_apply_impargs(self, genv, env, lvar, loc, c, @list.List([]))
}

///|
/// [List.index0 Id.equal iddef lf], raising [UnboundFixName] located at
/// [locid].
fn cint_fix_index(
  is_cofix : Bool,
  locid : @lib.Loc?,
  iddef : String,
  lf : @list.List[String],
) -> Int32 raise {
  let mut i = 0
  for id in lf {
    if id == iddef {
      return i
    }
    i += 1
  }
  @lib.Loc::raise_with_loc(
    InternalizationError(UnboundFixName(is_cofix, iddef)),
    loc?=locid,
  )
}

///|
/// [fix self genv env lvar ?loc ({loc = locid; v = iddef}, dl)]
fn cint_h_fix(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (@lib.CAst[String], @list.List[FixExpr]),
) -> @pretyping.GlobConstr raise {
  let ({ loc: locid, v: iddef, }, dl) = x
  let ntnvars = lvar.1
  let lf = dl.map(d => d.0.v)
  let dl = dl.to_array()
  let n = cint_fix_index(false, locid, iddef, lf)
  let env = cint_restart_lambda_binders(env)
  let idl_temp = dl.map(d => {
    let (_, _, recarg, bl, ty, _) = d
    let recarg = match recarg {
      None => None
      Some({ v, loc, }) =>
        match v {
          CStructRec(i) => Some(i)
          _ =>
            @lib.user_err(
              loc?,
              @lib.str(
                "Well-founded induction requires Program Fixpoint or Function.",
              ),
            )
        }
    }
    let (env2, bl) = bl.fold(init=(env, @list.List([])), (acc, b) => {
      cint_intern_local_binder(self, genv, acc, lvar, b)
    })
    // [List.rev_map]: converts from the head (the last binder) first.
    let bl = bl.map(cint_glob_local_binder_of_extended).rev()
    let n : Int32? = match recarg {
      None => None
      Some(recarg) => {
        let mut n = 0
        let mut found : Int32? = None
        for b in bl {
          let (id, _, _, body, _) = b
          let eq = id == @kernel.Name::Name(recarg.v)
          match (body, eq) {
            (None, true) => {
              found = Some(n)
              break
            }
            (Some(_), true) =>
              @lib.user_err(
                loc?,
                @lib.str(id.to_string()) +
                @lib.str(
                  " must be a proper parameter and not a local definition.",
                ),
              )
            (None, false) => n = n + 1
            (Some(_), false) => () // let-ins don't count
          }
        }
        match found {
          Some(k) => Some(k)
          None =>
            @lib.user_err(
              loc?=recarg.loc,
              @lib.str("No parameter named ") +
              @lib.str(recarg.v) +
              @lib.str("."),
            )
        }
      }
    }
    let bl_impls = cint_remember_binders_impargs(env2, bl)
    (n, bl, cint_intern_type(self, genv, env2, lvar, ty), bl_impls)
  })
  // We add the recursive functions to the environment
  let mut env_rec = env
  let mut i = 0
  for name in lf {
    let (_, bli, tyi, _) = idl_temp[i]
    let (binder_index, fix_args) = cint_impls_binder_list(1, bli)
    let impls = cint_impls_type_list(args=fix_args, binder_index, tyi)
    env_rec = cint_push_name_env(
      dump=true,
      ntnvars,
      impls,
      env_rec,
      @lib.CAst::make(@kernel.Name::Name(name)),
    )
    i += 1
  }
  let idl = dl.mapi((i, d) => {
    let (_, _, _, _, _, bd) = d
    let (n, bl, ty, before_impls) = idl_temp[i]
    // We add the binders common to body and type to the environment
    let env_body = cint_restore_binders_impargs(env_rec, before_impls)
    (
      n,
      bl,
      ty,
      cint_intern(self, genv, cint_reset_tmp_scope(env_body), lvar, bd),
    )
  })
  @lib.DAst::make(
    GRec(
      GFix(idl.map(x => x.0), n),
      lf.to_array(),
      idl.map(x => x.1),
      idl.map(x => x.2),
      idl.map(x => x.3),
    ),
    loc?,
  )
}

///|
/// [cofix self genv env lvar ?loc ({loc = locid; v = iddef}, dl)]
fn cint_h_cofix(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (@lib.CAst[String], @list.List[CofixExpr]),
) -> @pretyping.GlobConstr raise {
  let ({ loc: locid, v: iddef, }, dl) = x
  let ntnvars = lvar.1
  let lf = dl.map(d => d.0.v)
  let dl = dl.to_array()
  let n = cint_fix_index(true, locid, iddef, lf)
  let env = cint_restart_lambda_binders(env)
  let idl_tmp = dl.map(d => {
    let (_, _, bl, ty, _) = d
    let (env2, rbl) = bl.fold(init=(env, @list.List([])), (acc, b) => {
      cint_intern_local_binder(self, genv, acc, lvar, b)
    })
    let bl = rbl.map(cint_glob_local_binder_of_extended).rev()
    let bl_impls = cint_remember_binders_impargs(env2, bl)
    (bl, cint_intern_type(self, genv, env2, lvar, ty), bl_impls)
  })
  let mut env_rec = env
  let mut i = 0
  for name in lf {
    let (bli, tyi, _) = idl_tmp[i]
    let (binder_index, cofix_args) = cint_impls_binder_list(1, bli)
    env_rec = cint_push_name_env(
      dump=true,
      ntnvars,
      cint_impls_type_list(args=cofix_args, binder_index, tyi),
      env_rec,
      @lib.CAst::make(@kernel.Name::Name(name)),
    )
    i += 1
  }
  let idl = dl.mapi((i, d) => {
    let (_, _, _, _, bd) = d
    let (b, c, bl_impls) = idl_tmp[i]
    // We add the binders common to body and type to the environment
    let env_body = cint_restore_binders_impargs(env_rec, bl_impls)
    (b, c, cint_intern(self, genv, cint_reset_tmp_scope(env_body), lvar, bd))
  })
  @lib.DAst::make(
    GRec(
      GCoFix(n),
      lf.to_array(),
      idl.map(x => x.0),
      idl.map(x => x.1),
      idl.map(x => x.2),
    ),
    loc?,
  )
}

///|
/// [prodn self genv env lvar ?loc (bl, c2)]
fn cint_h_prodn(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (@list.List[LocalBinderExpr], ConstrExpr),
) -> @pretyping.GlobConstr raise {
  let (bl, c2) = x
  match bl {
    Empty => abort("The AST is malformed, found prod without binders.")
    bl => {
      let (env2, bl) = bl.fold(
        init=(cint_switch_prod_binders(env), @list.List([])),
        (acc, b) => cint_intern_local_binder(self, genv, acc, lvar, b),
      )
      cint_expand_binders(
        loc,
        cint_mk_gprod,
        bl,
        cint_intern_type(self, genv, env2, lvar, c2),
      )
    }
  }
}

///|
/// [lambdan self genv env lvar ?loc (bl, c2)]
fn cint_h_lambdan(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (@list.List[LocalBinderExpr], ConstrExpr),
) -> @pretyping.GlobConstr raise {
  let (bl, c2) = x
  match bl {
    Empty => abort("The AST is malformed, found lambda without binders.")
    bl => {
      let (env2, bl) = bl.fold(
        init=(
          cint_reset_tmp_scope(cint_switch_lambda_binders(env)),
          @list.List([]),
        ),
        (acc, b) => cint_intern_local_binder(self, genv, acc, lvar, b),
      )
      cint_expand_binders(
        loc,
        cint_mk_glambda,
        bl,
        cint_intern(self, genv, env2, lvar, c2),
      )
    }
  }
}

///|
/// [letin self genv env lvar ?loc (na, c1, t, c2)]
fn cint_h_letin(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (@lib.CAst[@kernel.Name], ConstrExpr, ConstrExpr?, ConstrExpr),
) -> @pretyping.GlobConstr raise {
  let (na, c1, t, c2) = x
  let inc1 = cint_intern_restart_binders(
    self,
    genv,
    cint_reset_tmp_scope(env),
    lvar,
    c1,
  )
  let int = match t {
    Some(t) => Some(cint_intern_type_restart_binders(self, genv, env, lvar, t))
    None => None
  }
  let body = cint_intern_restart_binders(
    self,
    genv,
    cint_push_name_env(
      dump=true,
      lvar.1,
      cint_impls_term_list(1, inc1),
      env,
      na,
    ),
    lvar,
    c2,
  )
  @lib.DAst::make(GLetIn(na.v, None, inc1, int, body), loc?)
}

///|
/// [appexpl self genv env lvar ?loc ((ref, us), args)]
fn cint_h_appexpl(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : ((@library.Qualid, InstanceExpr?), @list.List[ConstrExpr]),
) -> @pretyping.GlobConstr raise {
  let ((ref_, us), args) = x
  let (f, args) = cint_intern_applied_reference(
    isproj=false,
    cint_intern_fun(self, genv, lvar),
    env,
    genv.named_context_val(),
    lvar,
    us,
    args.map(a => (a, None)),
    ref_,
  )
  cint_check_not_notation_variable(f, lvar.1)
  // Rem: GApp(_,f,[]) stands for @f
  if args.is_empty() {
    @lib.DAst::make(GApp(f, @list.List([])), loc?)
  } else {
    cint_apply_args(self, genv, env, lvar, loc, f, args.map(p => p.0))
  }
}

///|
/// [genarg_gen self genv env lvar ?loc gen]
fn cint_genarg_gen(
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  gen : @pretyping.GenConstrRaw,
) -> (@pretyping.GlobConstr, ConstrInternInfo) raise {
  let (ltacvars, ntnvars) = lvar
  // Preventively declare notation variables in ltac as non-bindings
  ntnvars.each((_, status) => status.ntnvar_used_as_binder = false)
  let extra = ltacvars.ltac_extra
  // We inform ltac that the interning vars and the notation vars are bound
  // but we could instead rely on the "intern_sign"
  let lvars = ltacvars.ltac_bound.union(ltacvars.ltac_vars)
  let lvars = ntnvars.keys().fold(init=lvars, (s, x) => s.insert(x))
  let ltacvars = lvars.union(env.ids)
  // Propagating enough information for mutual interning with tac-in-term
  let intern_sign : InternVariableStatus = {
    intern_ids: env.ids,
    intern_univs: env.local_univs.bound,
    notation_variable_status: ntnvars,
  }
  let ist : GlobSign = {
    genv,
    ltacvars,
    extra,
    intern_sign,
    strict_check: match env.strict_check {
      None => false
      Some(b) => b
    },
  }
  if env.pattern_mode {
    generic_intern_pat(ist, gen, loc?)
  } else {
    generic_intern_constr(ist, gen, loc?)
  }
}

///|
/// [app self genv env lvar ?loc (f, args)]
fn cint_h_app(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (ConstrExpr, @list.List[CintAppArg]),
) -> @pretyping.GlobConstr raise {
  let (f, args) = x
  let intern = cint_intern_fun(self, genv, lvar)
  match f.v {
    // t.(f args') args
    CProj(expl, (ref_, us), args2, c) =>
      cint_intern_proj(
        self,
        genv,
        env,
        lvar,
        f.loc,
        expl,
        (ref_, us),
        args2,
        c,
        args,
      )
    CRef(ref_, us) => {
      let (f, args) = cint_intern_applied_reference(
        isproj=false,
        intern,
        env,
        genv.named_context_val(),
        lvar,
        us,
        args,
        ref_,
      )
      cint_apply_impargs(self, genv, env, lvar, loc, f, args)
    }
    CNotation(_, ntn, ntnargs) => {
      let c = cint_intern_notation(intern, env, lvar.1, loc, ntn, ntnargs)
      cint_apply_impargs(self, genv, env, lvar, loc, c, args)
    }
    CGenarg(gen) => {
      let (f, info) = cint_genarg_gen(genv, env, lvar, f.loc, gen)
      if info.passthrough_impls {
        cint_apply_impargs(self, genv, env, lvar, loc, f, args)
      } else {
        let args = cint_extract_regular_arguments(args)
        cint_apply_args(self, genv, env, lvar, loc, f, args)
      }
    }
    _ => {
      let f = cint_intern_no_implicit(self, genv, env, lvar, f)
      let args = cint_extract_regular_arguments(args)
      cint_apply_args(self, genv, env, lvar, loc, f, args)
    }
  }
}

///|
/// [proj self genv env lvar ?loc (expl, f, args, c)]
fn cint_h_proj(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (
    Bool,
    (@library.Qualid, InstanceExpr?),
    @list.List[CintAppArg],
    ConstrExpr,
  ),
) -> @pretyping.GlobConstr raise {
  let (expl, f, args, c) = x
  cint_intern_proj(self, genv, env, lvar, loc, expl, f, args, c, @list.List([]))
}

///|
/// [record self genv env lvar ?loc (def, fs)]
fn cint_h_record(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (ConstrExpr?, @list.List[(@library.Qualid, ConstrExpr)]),
) -> @pretyping.GlobConstr raise {
  let (def, fs) = x
  let st = @engine.ObligationDefinitionStatus::Define(
    !@pretyping.get_proofs_transparency(),
  )
  let used_default = Ref(false)
  let completer = (
    idx : Int32,
    fieldname : @kernel.Constant?,
    constructorname : @kernel.Constructor,
  ) => {
    match def {
      None => {
        let fieldinfo : @engine.RecordField = {
          field_idx: idx,
          recordname: constructorname.ind,
        }
        @lib.CAst::make(
          CHole(
            Some(
              GQuestionMark({
                ..@engine.default_question_mark,
                qm_obligation: st,
                qm_record_field: Some(fieldinfo),
              }),
            ),
          ),
          loc?,
        )
      }
      Some(def) => {
        // duplicating internalization of the default value is not ideal
        used_default.val = true
        let fieldname = match fieldname {
          Some(v) => v
          None =>
            @lib.user_err(
              loc?,
              @lib.str(
                "Cannot use \"with\": this record contains anonymous fields.",
              ),
            )
        }
        let fieldname = @library.qualid_of_path(
          @library.Nametab::path_of_global(ConstRef(fieldname)),
        )
        let mib = genv.lookup_mind(constructorname.ind.mind)
        let hole = @lib.CAst::make(CHole(None), loc?)
        let params = @list.List::repeat(mib.mind_nparams, (hole, None))
        @lib.CAst::make(CProj(true, (fieldname, None), params, def), loc?)
      }
    }
  }
  let fields = cint_sort_fields(genv, complete=true, loc, fs, completer)
  match def {
    None => ()
    Some(def) =>
      // could do a warning, but then any nonsense in [def] would be ignored
      // which seems not nice
      if !used_default.val {
        @lib.user_err(
          loc?=def.loc,
          @lib.str("All the fields are explicitly listed in this record:") +
          @lib.spc() +
          @lib.str("the 'with' clause is useless."),
        )
      }
  }
  match fields {
    None => @lib.user_err(loc?, @lib.str("No constructor inference."))
    Some((n, constrname, args)) => {
      let hd = @lib.DAst::make(@pretyping.GlobConstrR::GRef(constrname, None))
      let pars = @list.List::repeat(n, @lib.CAst::make(CHole(None), loc?))
      cint_apply_args(self, genv, env, lvar, loc, hd, pars.concat(args))
    }
  }
}

///|
/// [cases self genv env lvar ?loc (sty, rtnpo, tms, eqns)]
fn cint_h_cases(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (
    @kernel.CaseStyle,
    ConstrExpr?,
    @list.List[CaseExpr],
    @list.List[BranchExpr],
  ),
) -> @pretyping.GlobConstr raise {
  let (sty, rtnpo, tms, eqns) = x
  let as_in_vars = tms.fold(init=@sorted_set.SortedSet::empty(), (acc, item) => {
    let (_, na, _) = item
    match na {
      Some({ v: Name(y), .. }) => acc.insert(y)
      _ => acc
    }
  })
  // as, in & return vars
  let forbidden_vars = match rtnpo {
    Some(c) => free_vars_of_constr_expr(c)
    None => as_in_vars
  }
  let mut inds = @list.List([])
  let mut ex_ids : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  let mut aliases : CintAliasSubst = @sorted_map.SortedMap::empty()
  let mut match_from_in : @list.List[(String, @pretyping.CasesPattern)] = @list.List([],
  )
  for citm in tms.rev() {
    let ((tm, ind), extra_id, (ind_ids, alias_subst, match_td)) = cint_intern_case_item(
      self, genv, env, lvar, forbidden_vars, citm,
    )
    inds = inds.prepend((tm, ind))
    ex_ids = ind_ids.union(
      match extra_id {
        Some(id) => ex_ids.insert(id)
        None => ex_ids
      },
    )
    aliases = cint_merge_subst(alias_subst, aliases)
    match_from_in = match_td.rev().concat(match_from_in)
  }
  let tms = inds
  // [Id.Set.fold] visits the identifiers in [Id.compare] order, which
  // numbers the binders dumped to the .glob file.
  let env2 = @kernel.id_set_elements(ex_ids.union(as_in_vars)).fold(
    init=cint_restart_lambda_binders(env),
    (bli, v) => {
      cint_push_name_env(
        dump=true,
        lvar.1,
        @list.List([]),
        bli,
        @lib.CAst::make(@kernel.Name::Name(v)),
      )
    },
  )
  // PatVars before a real pattern do not need to be matched
  let stripped_match_from_in = {
    let mut l = match_from_in
    while true {
      match l {
        More((_, c), tail=q) if cint_is_patvar(c) => l = q
        _ => break
      }
    }
    l
  }
  let rtnpo = match rtnpo {
    Some(c) => Some(replace_vars_constr_expr(aliases, c))
    None => None
  }
  let rtnpo = match stripped_match_from_in {
    Empty =>
      // Only PatVar in "in" clauses
      match rtnpo {
        Some(c) =>
          Some(cint_intern_type(self, genv, cint_slide_binders(env2), lvar, c))
        None => None
      }
    l => {
      // Build a return predicate by expansion of the patterns of the "in"
      // clause
      let (thevars, thepats) = l.unzip()
      let sub_rtn = None // Some (GSort (Loc.ghost,GType None))
      let sub_tms = thevars.map(id => {
        (
          @lib.DAst::make(@pretyping.GlobConstrR::GVar(id)),
          (@kernel.Name::Name(id), None),
        )
      }) // "match v1,..,vn"
      let main_sub_eqn = @lib.CAst::make(
        (
          @list.List([]),
          thepats, // "|p1,..,pn"
          match rtnpo {
            Some(c) => cint_intern_type_no_implicit(self, genv, env2, lvar, c)
            None => @lib.DAst::make(GHole(GCasesType), loc?)
          },
        ),
      ) // "=> P" if there were a return predicate P, and "=> _" otherwise
      let catch_all_sub_eqn = if thepats.all(p => {
          @pretyping.irrefutable(genv, p)
        }) {
        @list.List([])
      } else {
        @list.List([
          @lib.CAst::make(
            (
              @list.List([]),
              @list.List::repeat(
                thepats.length(),
                @lib.DAst::make(@pretyping.CasesPatternR::PatVar(Anonymous)),
              ), // "|_,..,_"
              @lib.DAst::make(@pretyping.GlobConstrR::GHole(GImpossibleCase)),
            ),
          ),
        ]) // "=> _"
      }
      Some(
        @lib.DAst::make(
          @pretyping.GlobConstrR::GCases(
            MatchStyle,
            sub_rtn,
            sub_tms,
            catch_all_sub_eqn.prepend(main_sub_eqn),
          ),
        ),
      )
    }
  }
  let eqns2 = eqns.map(e => {
    cint_intern_eqn(self, genv, env, lvar, tms.length(), e)
  })
  @lib.DAst::make(GCases(sty, rtnpo, tms, eqns2.flatten()), loc?)
}

///|
/// [lettuple self genv env lvar ?loc (nal, (na, po), b, c)]
fn cint_h_lettuple(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (
    @list.List[@lib.CAst[@kernel.Name]],
    (@lib.CAst[@kernel.Name]?, ConstrExpr?),
    ConstrExpr,
    ConstrExpr,
  ),
) -> @pretyping.GlobConstr raise {
  let (nal, (na, po), b, c) = x
  let env2 = cint_reset_tmp_scope(env)
  // "in" is None so no match to add
  let ((b2, (na2, _)), _, _) = cint_intern_case_item(
    self,
    genv,
    env2,
    lvar,
    @sorted_set.SortedSet::empty(),
    (b, na, None),
  )
  let p2 = match po {
    Some(u) => {
      let env3 = cint_push_name_env(
        dump=true,
        lvar.1,
        @list.List([]),
        env2,
        @lib.CAst::make(na2),
      )
      Some(cint_intern_type(self, genv, cint_slide_binders(env3), lvar, u))
    }
    None => None
  }
  let env_c = nal.fold(init=env, (env, na) => {
    cint_push_name_env(dump=true, lvar.1, @list.List([]), env, na)
  })
  let c = cint_intern(self, genv, env_c, lvar, c)
  @lib.DAst::make(GLetTuple(nal.map(na => na.v), (na2, p2), b2, c), loc?)
}

///|
/// [if_ self genv env lvar ?loc (c, (na, po), b1, b2)]
fn cint_h_if(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (
    ConstrExpr,
    (@lib.CAst[@kernel.Name]?, ConstrExpr?),
    ConstrExpr,
    ConstrExpr,
  ),
) -> @pretyping.GlobConstr raise {
  let (c, (na, po), b1, b2) = x
  let env2 = cint_reset_tmp_scope(env)
  // no "in" no match to ad too
  let ((c2, (na2, _)), _, _) = cint_intern_case_item(
    self,
    genv,
    env2,
    lvar,
    @sorted_set.SortedSet::empty(),
    (c, na, None),
  )
  let p2 = match po {
    Some(p) => {
      let env3 = cint_push_name_env(
        dump=true,
        lvar.1,
        @list.List([]),
        env,
        @lib.CAst::make(na2),
      )
      Some(cint_intern_type(self, genv, cint_slide_binders(env3), lvar, p))
    }
    None => None
  }
  // OCaml evaluates the arguments of [GIf] right to left
  let b2 = cint_intern(self, genv, env, lvar, b2)
  let b1 = cint_intern(self, genv, env, lvar, b1)
  @lib.DAst::make(GIf(c2, (na2, p2), b1, b2), loc?)
}

///|
/// [hole self genv env lvar ?loc k]
fn cint_h_hole(
  _self : Interner,
  _genv : @kernel.Env,
  _env : InternEnv,
  _lvar : CintLvar,
  loc : @lib.Loc?,
  k : @engine.GlobEvarKind?,
) -> @pretyping.GlobConstr {
  let k : @engine.GlobEvarKind = match k {
    None => {
      let st = @engine.ObligationDefinitionStatus::Define(
        !@pretyping.get_proofs_transparency(),
      )
      GQuestionMark({ ..@engine.default_question_mark, qm_obligation: st, })
    }
    Some(k) => k
  }
  @lib.DAst::make(GHole(k), loc?)
}

///|
/// [genarg self genv env lvar ?loc gen]
fn cint_h_genarg(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  gen : @pretyping.GenConstrRaw,
) -> @pretyping.GlobConstr raise {
  let (c, info) = cint_genarg_gen(genv, env, lvar, loc, gen)
  if info.passthrough_impls {
    cint_apply_impargs(self, genv, env, lvar, loc, c, @list.List([]))
  } else {
    c
  }
}

///|
/// [genargglob self genv env lvar ?loc gen]
fn cint_h_genargglob(
  _self : Interner,
  _genv : @kernel.Env,
  _env : InternEnv,
  _lvar : CintLvar,
  loc : @lib.Loc?,
  gen : @pretyping.GenConstrGlb,
) -> @pretyping.GlobConstr {
  @lib.DAst::make(GGenarg(gen), loc?)
}

///|
/// [patvar self genv env lvar ?loc n]: parsing pattern variables.
fn cint_h_patvar(
  _self : Interner,
  _genv : @kernel.Env,
  env : InternEnv,
  _lvar : CintLvar,
  loc : @lib.Loc?,
  n : String,
) -> @pretyping.GlobConstr raise {
  if env.pattern_mode {
    @lib.DAst::make(GPatVar(SecondOrderPatVar(n)), loc?)
  } else {
    @lib.Loc::raise_with_loc(InternalizationError(IllegalMetavariable), loc?)
  }
}

///|
/// [evar self genv env lvar ?loc (n, l)]
fn cint_h_evar(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (@lib.CAst[String], @list.List[(@lib.CAst[String], ConstrExpr)]),
) -> @pretyping.GlobConstr raise {
  let (n, l) = x
  match l {
    Empty if env.pattern_mode =>
      @lib.DAst::make(GPatVar(FirstOrderPatVar(n.v)), loc?)
    l =>
      @lib.DAst::make(
        GEvar(
          n,
          l.map(p => (p.0, cint_intern_no_implicit(self, genv, env, lvar, p.1))),
        ),
        loc?,
      )
  }
}

///|
/// [sort self genv env lvar ?loc s]
fn cint_h_sort(
  _self : Interner,
  _genv : @kernel.Env,
  env : InternEnv,
  _lvar : CintLvar,
  loc : @lib.Loc?,
  s : SortExpr,
) -> @pretyping.GlobConstr raise {
  @lib.DAst::make(GSort(cint_intern_sort(env.local_univs, s)), loc?)
}

///|
/// [cast self genv env lvar ?loc (c1, k, c2)]
fn cint_h_cast(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (ConstrExpr, @kernel.CastKind?, ConstrExpr),
) -> @pretyping.GlobConstr raise {
  let (c1, k, c2) = x
  let c2 = cint_intern_type(self, genv, cint_slide_binders(env), lvar, c2)
  let sc = subscopes_mk_tmp(compute_glob_type_scope(c2))
  let env2 = { ..env, scopes: sc.concat(env.scopes), }
  let c1 = cint_intern(self, genv, env2, lvar, c1)
  @lib.DAst::make(GCast(c1, k, c2), loc?)
}

///|
/// [notation self genv env lvar ?loc (_, ntn, args)]
fn cint_h_notation(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (NotationWithOptionalScope?, Notation, NotationSubstitution),
) -> @pretyping.GlobConstr raise {
  let (_, ntn, args) = x
  match (ntn, args) {
    (
      { ntn_entry: InConstrEntry, ntn_key: "- _", },
      More(NtnTypeArg(NtnTypeArgConstr(a)), tail=Empty),
    ) if cint_is_non_zero(a) => {
      let p = match a.v {
        CPrim(Number((_, p))) => p
        _ => abort("Constrintern.notation")
      }
      cint_intern(
        self,
        genv,
        env,
        lvar,
        @lib.CAst::make(CPrim(Number((SMinus, p))), loc?),
      )
    }
    (
      { ntn_entry: InConstrEntry, ntn_key: "( _ )", },
      More(NtnTypeArg(NtnTypeArgConstr(a)), tail=Empty),
    ) => cint_intern(self, genv, env, lvar, a)
    (ntn, args) => {
      let c = cint_intern_notation(
        cint_intern_fun(self, genv, lvar),
        env,
        lvar.1,
        loc,
        ntn,
        args,
      )
      cint_apply_impargs(self, genv, env, lvar, loc, c, @list.List([]))
    }
  }
}

///|
/// [generalization self genv env lvar ?loc (b, c)]
fn cint_h_generalization(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (@pretyping.BindingKind, ConstrExpr),
) -> @pretyping.GlobConstr raise {
  let (b, c) = x
  cint_intern_generalization(
    cint_intern_fun(self, genv, lvar),
    env,
    lvar.1,
    loc,
    b,
    c,
  )
}

///|
/// [prim self genv env lvar ?loc p]
fn cint_h_prim(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  p : PrimToken,
) -> @pretyping.GlobConstr raise {
  let c = interp_prim_token(loc?, p, env.scopes)
  cint_apply_impargs(self, genv, env, lvar, loc, c, @list.List([]))
}

///|
/// [delimiters self genv env lvar ?loc (depth, key, e)]
fn cint_h_delimiters(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (DelimiterDepth, String, ConstrExpr),
) -> @pretyping.GlobConstr raise {
  let (depth, key, e) = x
  let sc = find_delimiters_scope(loc?, key)
  let env = cint_set_env_scopes(env, @list.List([(depth, sc)]))
  cint_intern(self, genv, env, lvar, e)
}

///|
/// [array self genv env lvar ?loc (u, t, def, ty)]
fn cint_h_array(
  self : Interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  loc : @lib.Loc?,
  x : (InstanceExpr?, Array[ConstrExpr], ConstrExpr, ConstrExpr),
) -> @pretyping.GlobConstr raise {
  let (u, t, def, ty) = x
  // OCaml evaluates the arguments of [GArray] right to left
  let ty = cint_intern(self, genv, env, lvar, ty)
  let def = cint_intern(self, genv, env, lvar, def)
  let t = t.map(c => cint_intern(self, genv, env, lvar, c))
  let u = cint_intern_instance(env.local_univs, u)
  @lib.DAst::make(GArray(u, t, def, ty), loc?)
}

///|
/// [default]: the default internalization functions.
pub let default_interner : Interner = {
  ref_: cint_h_ref,
  fix: cint_h_fix,
  cofix: cint_h_cofix,
  prodn: cint_h_prodn,
  lambdan: cint_h_lambdan,
  letin: cint_h_letin,
  appexpl: cint_h_appexpl,
  app: cint_h_app,
  proj: cint_h_proj,
  record: cint_h_record,
  cases: cint_h_cases,
  lettuple: cint_h_lettuple,
  if_: cint_h_if,
  hole: (self, genv, env, lvar, loc, k) => {
    cint_h_hole(self, genv, env, lvar, loc, k)
  },
  genarg: cint_h_genarg,
  genargglob: (self, genv, env, lvar, loc, g) => {
    cint_h_genargglob(self, genv, env, lvar, loc, g)
  },
  patvar: cint_h_patvar,
  evar: cint_h_evar,
  sort: cint_h_sort,
  cast: cint_h_cast,
  notation: cint_h_notation,
  generalization: cint_h_generalization,
  prim: cint_h_prim,
  delimiters: cint_h_delimiters,
  array: cint_h_array,
}

///|
/// [internalize ?self genv env lvar c]
fn cint_internalize(
  self~ : Interner = default_interner,
  genv : @kernel.Env,
  env : InternEnv,
  lvar : CintLvar,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  cint_intern(self, genv, env, lvar, c)
}
