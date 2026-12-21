// Port of pretyping/cases.ml, part 3: Program cases and the main entry
// [compile_cases]. See cases.mbt for the general deviations; in addition:
// * The [(typing_fun, sigma)] pair argument of [compile_cases] /
//   [compile_program_cases] is passed as two arguments.
// * The [avoid] references of [make_prime] / the imperative [eq_id] are
//   [Ref]s; the functional [eq_id] used by [constr_of_pat] is
//   [cases_eq_id_pure].
// * [find_rectype] failing in [constr_of_pat] after typing the constructor
//   application (an uncaught [Not_found] in OCaml) raises
//   [@library.NotFound].
// * [List.fold_left2]/[List.fold_right2]/[List.map2]/[List.for_all2]
//   length mismatches raise [@clib.InvalidArgument] and [List.hd]/[List.tl]
//   of an empty list [Failure], as in OCaml; the [fold_right2] of
//   [constr_of_pat] and the [List.map3] of [cases_initial_pushed] are
//   provably safe ([abort]), as are [assert] failures.

///|
/// [string_of_name name]
fn string_of_name(name : @kernel.Name) -> String {
  match name {
    Anonymous => "anonymous"
    Name(n) => n
  }
}

///|
/// [make_prime_id name]
fn make_prime_id(name : @kernel.Name) -> (String, String) {
  let str = string_of_name(name)
  (str, str + "'")
}

///|
/// [prime avoid name]
fn prime(
  avoid : @sorted_set.SortedSet[String],
  name : @kernel.Name,
) -> (String, String) {
  let (previd, id) = make_prime_id(name)
  (previd, @engine.next_ident_away(id, avoid))
}

///|
/// [make_prime avoid prevname]
fn make_prime(
  avoid : Ref[@sorted_set.SortedSet[String]],
  prevname : @kernel.Name,
) -> (String, String) {
  let (previd, id) = prime(avoid.val, prevname)
  avoid.val = avoid.val.insert(id)
  (previd, id)
}

///|
/// The functional [eq_id avoid id] (shadowed later in cases.ml).
fn cases_eq_id_pure(
  avoid : @sorted_set.SortedSet[String],
  id : String,
) -> String {
  let hid = "Heq_" + id
  @engine.next_ident_away(hid, avoid)
}

///|
/// The imperative [eq_id avoid id].
fn eq_id(avoid : Ref[@sorted_set.SortedSet[String]], id : String) -> String {
  let hid = "Heq_" + id
  let hid2 = @engine.next_ident_away(hid, avoid.val)
  avoid.val = avoid.val.insert(hid2)
  hid2
}

///|
/// [mk_eq env sigma typ x y]
fn mk_eq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  papp(env, sigma, () => coq_eq_ind(), [typ, x, y])
}

///|
/// [mk_eq_refl env sigma typ x]
fn mk_eq_refl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  x : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  papp(env, sigma, () => coq_eq_refl(), [typ, x])
}

///|
/// [mk_JMeq env sigma typ x typ' y]
fn mk_JMeq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  x : @kernel.Constr,
  typ2 : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  papp(env, sigma, () => coq_JMeq_ind(), [typ, x, typ2, y])
}

///|
/// [mk_JMeq_refl env sigma typ x]
fn mk_JMeq_refl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  x : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  papp(env, sigma, () => coq_JMeq_refl(), [typ, x])
}

///|
/// [hole na]
fn hole(na : @kernel.Name) -> GlobConstr {
  @lib.DAst::make(
    GHole(
      GQuestionMark({
        qm_obligation: Define(false),
        qm_name: na,
        qm_record_field: None,
      }),
    ),
  )
}

///|
/// A typed pattern of Program cases: [(sign, pat_c, (ty, args), pat)].
type ProgramPat = (
  @list.List[@kernel.RelDecl],
  @kernel.Constr,
  (@kernel.Constr, @list.List[@kernel.Constr]),
  CasesPattern,
)

///|
/// [constr_of_pat env sigma arsign pat avoid]
pub fn constr_of_pat(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  arsign : @list.List[@kernel.RelDecl],
  pat : CasesPattern,
  avoid : @sorted_set.SortedSet[String],
) -> (
  @engine.EvarMap,
  CasesPattern,
  (
    @list.List[@kernel.RelDecl],
    @kernel.Constr,
    (@kernel.Constr, @list.List[@kernel.Constr]),
    CasesPattern,
  ),
  @sorted_set.SortedSet[String],
) raise {
  fn typ(
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    decl : @kernel.RelDecl,
    realdecls : @list.List[@kernel.RelDecl],
    pat : CasesPattern,
    avoid : @sorted_set.SortedSet[String],
  ) -> (
    @engine.EvarMap,
    CasesPattern,
    @list.List[@kernel.RelDecl],
    @kernel.Constr,
    @kernel.Constr,
    @list.List[@kernel.Constr],
    Int32,
    @sorted_set.SortedSet[String],
  ) raise {
    let loc = pat.loc
    let ty = decl.get_type()
    match pat.get() {
      PatVar(name) => {
        let (name, avoid) : (@kernel.Name, _) = match name {
          Name(_) => (name, avoid)
          Anonymous => {
            let id = @engine.next_ident_away(wildcard_id, avoid)
            (Name(id), avoid.insert(id))
          }
        }
        // Hack to force their instantiation as evars
        let realargs = realdecls.map(d => cases_set_name(Anonymous, d))
        (
          sigma,
          @lib.DAst::make(loc?, PatVar(name)),
          realargs.prepend(cases_set_name(name, decl)),
          @engine.mk_rel(1),
          @kernel.lift(1, ty),
          @engine.rel_list(1, realargs.length()).rev(),
          1,
          avoid,
        )
      }
      PatCstr(cstr, patargs, alias_) => {
        let i = cstr.idx
        let cind = cstr.ind
        let IndType(indf, _) = match
          find_rectype(env, sigma, @kernel.lift(-realdecls.length(), ty)) {
          Some(x) => x
          None =>
            error_case_not_inductive(env, sigma, {
              uj_val: ty,
              uj_type: get_type_of(env, sigma, ty),
            })
        }
        let ((ind, _), params) = dest_ind_family(indf)
        if ind != cind {
          error_bad_constructor(loc?, env, cstr, ind)
        }
        let cstrs = get_constructors(env, indf)
        let ci = cstrs[i - 1]
        let nb_args_constr = ci.cs_nargs
        if nb_args_constr != patargs.length() {
          abort("Assert_failure: Cases.constr_of_pat")
        }
        // [List.fold_right2 f ci.cs_args (List.rev patargs) init]
        let decls = ci.cs_args.decls.to_array()
        let rpats = patargs.rev().to_array()
        if decls.length() != rpats.length() {
          abort("Invalid_argument: List.fold_right2")
        }
        let mut sigma = sigma
        let mut patargs2 : @list.List[CasesPattern] = @list.List([])
        let mut args : @list.List[@kernel.Constr] = @list.List([])
        let mut pats_c : @list.List[@kernel.Constr] = @list.List([])
        let mut sign : @list.List[@kernel.RelDecl] = @list.List([])
        let mut env = env
        let mut n = 0
        let mut m = 0
        let mut avoid = avoid
        for k = decls.length() - 1; k >= 0; k = k - 1 {
          let decl = decls[k]
          let pat = rpats[k]
          let decl = {
            let len_sign = sign.length()
            let subst = pats_c.to_array()
            cases_map_constr(
              c => {
                @kernel.substl(
                  subst,
                  @kernel.liftn(len_sign, subst.length() + 1, c),
                )
              },
              decl,
            )
          }
          let (sigma2, patarg2, sign2, pat_c2, _typ2, _argtypargs, n2, avoid2) = typ(
            env,
            sigma,
            decl,
            @list.List([]),
            pat,
            avoid,
          )
          args = match decl {
            LocalAssum(_) => args.map(a => @kernel.lift(n2, a)).prepend(pat_c2)
            LocalDef(_) => args.map(a => @kernel.lift(n2, a))
          }
          pats_c = pats_c.map(a => @kernel.lift(n2, a)).prepend(pat_c2)
          env = env.push_rel_context(cases_rc(sign2))
          sigma = sigma2
          patargs2 = patargs2.prepend(patarg2)
          sign = sign2.concat(sign)
          n = n2 + n
          m = m + 1
          avoid = avoid2
        }
        let args = args.rev()
        let patargs = patargs2.rev()
        let pat2 = @lib.DAst::make(loc?, PatCstr(cstr, patargs, alias_))
        let cstrc = @engine.mk_construct_u(ci.cs_cstr.0, ci.cs_cstr.1)
        let app = @engine.applist(
          cstrc,
          params.map(c => @kernel.lift(sign.length(), c)),
        )
        let app = @engine.applist(app, args)
        let apptype = get_type_of(env, sigma, app)
        let ind = match find_rectype(env, sigma, apptype) {
          Some(x) => x
          None => raise @library.NotFound
        }
        let IndType(indf, realargs) = ind
        let subst = @list.List(
          @engine.Vars::subst_of_rel_context_instance(
            cases_rc(realdecls),
            realargs.to_array(),
          ),
        )
        let apptype = mk_applied_ind(ind) // this absorbs trailing let-ins
        match alias_ {
          Anonymous => (sigma, pat2, sign, app, apptype, subst, n, avoid)
          Name(id) => {
            let r = relevance_of_inductive_family(env, indf)
            let sign = sign.prepend(
              LocalAssum(cases_annot(alias_, r), @kernel.lift(m, ty)),
            )
            let avoid = avoid.insert(id)
            let (sigma, sign, i, avoid) = try {
              let env = env.push_rel_context(cases_rc(sign))
              let sigma = unify_leq_delay(
                env.push_rel_context(cases_rc(sign)),
                sigma,
                @kernel.lift(m + 1, ty),
                @kernel.lift(1, apptype),
              )
              let (sigma, eq_t) = mk_eq(
                env,
                sigma,
                @kernel.lift(m + 1, ty),
                @engine.mk_rel(1), // alias
                @kernel.lift(1, app), // aliased term
              )
              let neq = cases_eq_id_pure(avoid, id)
              // if we ever allow using a SProp-typed coq_eq_ind this
              // relevance will be wrong
              (
                sigma,
                sign.prepend(
                  LocalDef(
                    cases_annot(Name(neq), Relevant),
                    @engine.mk_rel(0),
                    eq_t,
                  ),
                ),
                2,
                avoid.insert(neq),
              )
            } catch {
              UnableToUnify(_) => (sigma, sign, 1, avoid)
              e => raise e
            }
            // Mark the equality as a hole
            (
              sigma,
              pat2,
              sign,
              @kernel.lift(i, app),
              @kernel.lift(i, apptype),
              subst,
              n + i,
              avoid,
            )
          }
        }
      }
    }
  }

  let (hd, tl) = match arsign {
    More(hd, tail=tl) => (hd, tl)
    Empty => raise Failure("tl")
  }
  let (sigma, pat2, sign, patc, patty, args, _z, avoid) = typ(
    env, sigma, hd, tl, pat, avoid,
  )
  (sigma, pat2, (sign, patc, (patty, args), pat2), avoid)
}

///|
/// [is_topvar sigma t]
fn is_topvar(sigma : @engine.EvarMap, t : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, t) {
    Rel(0) => true
    _ => false
  }
}

///|
/// [rels_of_patsign sigma]
fn rels_of_patsign(
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.RelDecl],
) -> @list.List[@kernel.RelDecl] {
  l.map(decl => {
    match decl {
      LocalDef(na, t2, t) if is_topvar(sigma, t2) => LocalAssum(na, t)
      _ => decl
    }
  })
}

///|
/// [vars_of_ctx sigma ctx]
fn vars_of_ctx(
  sigma : @engine.EvarMap,
  ctx : @list.List[@kernel.RelDecl],
) -> @list.List[GlobConstr] raise {
  let a = ctx.to_array()
  let mut prev = "vars_of_ctx_error"
  let mut vars : @list.List[GlobConstr] = @list.List([])
  for i = a.length() - 1; i >= 0; i = i - 1 {
    let decl = a[i]
    match decl {
      LocalDef(na, t2, _) if is_topvar(sigma, t2) =>
        vars = vars.prepend(
          @lib.DAst::make(
            GApp(
              @lib.DAst::make(GRef(coq_eq_refl_ref(), None)),
              @list.List([hole(na.name), @lib.DAst::make(GVar(prev))]),
            ),
          ),
        )
      LocalDef(_) => ()
      LocalAssum(_) =>
        match decl.name() {
          // Hack, see constr_of_pat
          Anonymous =>
            vars = vars.prepend(@lib.DAst::make(GHole(GInternalHole)))
          Name(n) => {
            prev = n
            vars = vars.prepend(@lib.DAst::make(GVar(n)))
          }
        }
    }
  }
  vars.rev()
}

///|
/// [is_included x y]
fn is_included(x : CasesPattern, y : CasesPattern) -> Bool raise {
  match (x.get(), y.get()) {
    (PatVar(_), _) => true
    (_, PatVar(_)) => true
    (PatCstr(c, args, _), PatCstr(c2, args2, _)) =>
      if c.idx == c2.idx {
        if args.length() != args2.length() {
          raise @clib.InvalidArgument("List.for_all2")
        }
        let a1 = args.to_array()
        let a2 = args2.to_array()
        let mut ok = true
        for k in 0..<a1.length() {
          if !is_included(a1[k], a2[k]) {
            ok = false
            break
          }
        }
        ok
      } else {
        false
      }
  }
}

///|
/// [build_ineqs env sigma prevpatterns curpats curpat_sign_len]:
/// [curpat_sign_len] is the current pattern's complete signature length.
fn build_ineqs(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  prevpatterns : @list.List[@list.List[ProgramPat]],
  curpats : @list.List[ProgramPat],
  curpat_sign_len : Int32,
) -> (@engine.EvarMap, @kernel.Constr?) raise {
  let mut sigma = sigma
  let mut ineqs : @list.List[@kernel.Constr] = @list.List([])
  let cur = curpats.to_array()
  for ppats in prevpatterns {
    let pp = ppats.to_array()
    if pp.length() != cur.length() {
      raise @clib.InvalidArgument("List.fold_left2")
    }
    let mut acc : (
      @list.List[@kernel.RelDecl],
      Int32,
      @list.List[@kernel.Constr],
    )? = Some((@list.List([]), 0, @list.List([])))
    for k in 0..<pp.length() {
      let (ppat_sign, ppat_c, (ppat_ty, _), ppat) = pp[k]
      let (_, curpat_c, (curpat_ty, _), curpat) = cur[k]
      match acc {
        None => ()
        Some((old_ppat_sign, old_ppats_len, old_eqs)) =>
          // FixMe: do not work with ppat_args
          if is_included(curpat, ppat) {
            // Length of previous pattern's signature
            let ppat_len = ppat_sign.length()
            // Accumulated length of previous pattern's signatures
            let new_ppats_len = ppat_len + old_ppats_len
            // We have [env, curpat_sign |- curpat_c : curpat_ty] and want
            // [env, curpat_sign, old_sign, ppat_sign |- curpat_c : curpat_ty]
            let ppat_ty = @kernel.liftn(
              old_ppats_len + curpat_sign_len,
              ppat_len + 1,
              ppat_ty,
            )
            let ppat_c = @kernel.liftn(
              old_ppats_len + curpat_sign_len,
              ppat_len + 1,
              ppat_c,
            )
            let cur_ty = @kernel.lift(new_ppats_len, curpat_ty)
            let cur_c = @kernel.lift(new_ppats_len, curpat_c)
            let this_eq : (@engine.EvarMap, @kernel.Constr)? = if is_conv(
                env, sigma, cur_ty, ppat_ty,
              ) {
              Some(mk_eq(env, sigma, cur_ty, ppat_c, cur_c))
            } else {
              let can_we_make_sense_of_JMeq = false
              if can_we_make_sense_of_JMeq {
                Some(mk_JMeq(env, sigma, ppat_ty, ppat_c, cur_ty, cur_c))
              } else {
                // [raise Exit]
                None
              }
            }
            match this_eq {
              None => acc = None
              Some((sigma2, this_eq)) => {
                sigma = sigma2
                acc = Some(
                  (
                    // Jump over previous prevpat signs
                    @kernel.lift_rel_context(old_ppats_len, cases_rc(ppat_sign)).decls.concat(
                      old_ppat_sign,
                    ),
                    new_ppats_len,
                    // Jump over this prevpat signature
                    old_eqs.map(c => @kernel.lift(ppat_len, c)).prepend(this_eq),
                  ),
                )
              }
            }
          } else {
            acc = None
          }
      }
    }
    match acc {
      None => ()
      Some((sign, _, eqs)) => {
        let (sigma2, conj) = mk_coq_and(env, sigma, eqs)
        let (sigma2, neg) = mk_coq_not(env, sigma2, conj)
        let ineq = @engine.it_mk_prod_or_letin_e(
          neg,
          @kernel.lift_rel_context(curpat_sign_len, cases_rc(sign)),
        )
        sigma = sigma2
        ineqs = ineqs.prepend(ineq)
      }
    }
  }
  match ineqs {
    Empty => (sigma, None)
    _ => {
      let (sigma, conj) = mk_coq_and(env, sigma, ineqs)
      (sigma, Some(conj))
    }
  }
}

///|
/// [constrs_of_pats typing_fun env sigma eqns tomatchs sign neqs arity]
fn constrs_of_pats(
  typing_fun : (TypeConstraint, GlobEnv, @engine.EvarMap, GlobConstr?) -> (
    @engine.EvarMap,
    @kernel.Judgment,
  ) raise,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  eqns : @list.List[Equation[GlobConstr]],
  sign : @list.List[@list.List[@kernel.RelDecl]],
  neqs : Int32,
  arity : @kernel.Constr,
) -> (
  @engine.EvarMap,
  @list.List[@kernel.RelDecl],
  @list.List[Equation[GlobConstr]],
) raise {
  let mut i = 0
  let mut sigma = sigma
  let mut branches : @list.List[@kernel.RelDecl] = @list.List([])
  let mut out_eqns : @list.List[Equation[GlobConstr]] = @list.List([])
  let mut prevpatterns : @list.List[@list.List[ProgramPat]] = @list.List([])
  let rsign = sign.rev().to_array()
  for eqn in eqns {
    let epats = eqn.patterns.to_array()
    if epats.length() != rsign.length() {
      raise @clib.InvalidArgument("List.fold_left2")
    }
    let mut idents = @sorted_set.SortedSet::empty()
    let mut newpatterns : @list.List[CasesPattern] = @list.List([])
    let mut pats : @list.List[ProgramPat] = @list.List([])
    for k in 0..<epats.length() {
      let (sigma2, pat2, cpat, idents2) = constr_of_pat(
        env.env(),
        sigma,
        rsign[k],
        epats[k],
        idents,
      )
      sigma = sigma2
      idents = idents2
      newpatterns = newpatterns.prepend(pat2)
      pats = pats.prepend(cpat)
    }
    // Below, [opats] is a list of [(sign, pat_c, (ty, args), pat)]; each of
    // [sign], [pat_c], [ty] and [args] is typed in [env]
    let newpatterns = newpatterns.rev()
    let opats = pats.rev()
    // Below, [pats] is a list of [(sign, pat_c, (ty, args), pat)]; each of
    // [sign], [pat_c] and [args] is typed in [env] extended with the
    // previous [pats]; [ty] is typed in [env] extended with the type of
    // realargs
    let mut rhs_rels : @list.List[@kernel.RelDecl] = @list.List([])
    let mut pats1 : @list.List[ProgramPat] = @list.List([])
    let mut signlen = 0
    for op in opats {
      let (sign, pat_c, (ty, subst), pat) = op
      // Recombine signatures and terms of all of the row's patterns
      let n = signlen
      let sign2 = @kernel.lift_rel_context(n, cases_rc(sign)).decls
      let len = sign2.length()
      rhs_rels = sign2.concat(rhs_rels)
      // lift to get outside of previous pattern's signatures.
      pats1 = pats1.prepend(
        (
          sign2,
          @kernel.liftn(n, len + 1, pat_c),
          (
            @kernel.liftn(n, len + 1, ty),
            subst.map(c => @kernel.liftn(n, len + 1, c)),
          ),
          pat,
        ),
      )
      signlen = len + n
    }
    // Below, [pats] is a list of [(sign, pat_c, (ty, args), pat)]; each of
    // [sign] is typed in [env] extended with the previous [sign] but [ty],
    // [args] and [pat_c] are typed in the common context made of [env]
    // extended with all [sign]
    let mut pats2 : @list.List[ProgramPat] = @list.List([])
    let mut n = 0
    for p in pats1 {
      // lift to get outside of past patterns to get terms in the combined
      // environment.
      let (sign, pat_c, (ty, subst), pat) = p
      let len = sign.length()
      pats2 = pats2.prepend(
        (
          rels_of_patsign(sigma, sign),
          @kernel.lift(n, pat_c),
          (@kernel.lift(n, ty), subst.map(c => @kernel.lift(n, c))),
          pat,
        ),
      )
      n = len + n
    }
    let pats = pats2
    let (sigma2, ineqs) = build_ineqs(
      env.env(),
      sigma,
      prevpatterns,
      pats,
      signlen,
    )
    sigma = sigma2
    let rhs_rels2 = rels_of_patsign(sigma, rhs_rels)
    let arity = {
      // [List.fold_right (fun (_, pat_c, (_, subst), _) (allsubst, n) ->
      //   (allsubst @ pat_c :: subst, List.length subst + succ n)) pats
      //   ([], 0)]
      let pa = pats.to_array()
      let mut allsubst : @list.List[@kernel.Constr] = @list.List([])
      let mut nsubst = 0
      for k = pa.length() - 1; k >= 0; k = k - 1 {
        let (_, pat_c, (_, subst), _) = pa[k]
        allsubst = allsubst.concat(subst.prepend(pat_c))
        nsubst = subst.length() + nsubst + 1
      }
      @kernel.substl(
        allsubst.to_array(),
        @kernel.liftn(signlen, nsubst + 1, arity),
      )
    }
    let r : @kernel.Relevance = Relevant // TODO relevance
    let (rhs_rels3, tycon) = {
      let (neqs_rels, arity) : (@list.List[@kernel.RelDecl], _) = match ineqs {
        None => (@list.List([]), arity)
        Some(ineqs) =>
          (
            @list.List::singleton(LocalAssum(cases_annot(Anonymous, r), ineqs)),
            @kernel.lift(1, arity),
          )
      }
      let (eqs_rels, arity) = @engine.decompose_prod_n_decls_e(
        sigma, neqs, arity,
      )
      (eqs_rels.decls.concat(neqs_rels.concat(rhs_rels2)), arity)
    }
    let (_, rhs_env) = env.push_rel_context(sigma, cases_rc(rhs_rels3))
    let (sigma2, j) = typing_fun(mk_tycon(tycon), rhs_env, sigma, eqn.rhs.it)
    sigma = sigma2
    let bbody = @engine.it_mk_lambda_or_letin_e(j.uj_val, cases_rc(rhs_rels3))
    let btype = @engine.it_mk_prod_or_letin_e(j.uj_type, cases_rc(rhs_rels3))
    let (sigma2, _btype) = type_of(env.env(), sigma, bbody)
    sigma = sigma2
    let branch_name = "program_branch_" + i.to_string()
    let branch_decl : @kernel.RelDecl = LocalDef(
      cases_annot(Name(branch_name), r),
      @kernel.lift(i, bbody),
      @kernel.lift(i, btype),
    )
    let branch = {
      let bref = @lib.DAst::make(GVar(branch_name))
      match vars_of_ctx(sigma, rhs_rels) {
        Empty => bref
        l => @lib.DAst::make(GApp(bref, l))
      }
    }
    let branch = match ineqs {
      Some(_) =>
        @lib.DAst::make(GApp(branch, @list.List::singleton(hole(Anonymous))))
      None => branch
    }
    i = i + 1
    let rhs = { ..eqn.rhs, it: Some(branch), }
    branches = branches.prepend(branch_decl)
    out_eqns = out_eqns.prepend({ ..eqn, patterns: newpatterns, rhs, })
    prevpatterns = prevpatterns.prepend(opats)
  }
  (sigma, branches, out_eqns)
}

///|
/// [lift_ctx n ctx]
fn lift_ctx(
  n : Int32,
  ctx : @list.List[(@kernel.Constr, TomatchType)],
) -> @list.List[(@kernel.Constr, TomatchType)] {
  let a = ctx.to_array()
  let mut out : @list.List[(@kernel.Constr, TomatchType)] = @list.List([])
  let mut n2 = 0
  for k = a.length() - 1; k >= 0; k = k - 1 {
    let (c, t) = a[k]
    out = out.prepend((@kernel.liftn(n, n2, c), liftn_tomatch_type(n, n2, t)))
    n2 = n2 + 1
  }
  out
}

///|
/// [abstract_tomatch env sigma tomatchs tycon]: turn matched terms into
/// variables.
fn abstract_tomatch(
  sigma : @engine.EvarMap,
  tomatchs : @list.List[(@kernel.Constr, TomatchType)],
  tycon : @kernel.Constr?,
) -> (
  @list.List[(@kernel.Constr, TomatchType)],
  @list.List[@kernel.RelDecl],
  @kernel.Constr?,
) {
  let mut prev : @list.List[(@kernel.Constr, TomatchType)] = @list.List([])
  let mut ctx : @list.List[@kernel.RelDecl] = @list.List([])
  let mut names : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  let mut tycon = tycon
  for x in tomatchs {
    let (c, t) = x
    let lenctx = ctx.length()
    match @engine.kind(sigma, c) {
      Rel(_) =>
        prev = prev.prepend(
          (@kernel.lift(lenctx, c), lift_tomatch_type(lenctx, t)),
        )
      _ => {
        tycon = tycon.map(t => {
          @engine.subst_term(sigma, @kernel.lift(1, c), @kernel.lift(1, t))
        })
        let name = @engine.next_ident_away("filtered_var", names)
        let r : @kernel.Relevance = Relevant // TODO relevance
        prev = lift_ctx(1, prev).prepend(
          (@engine.mk_rel(1), lift_tomatch_type(lenctx + 1, t)),
        )
        ctx = ctx.prepend(
          LocalDef(
            cases_annot(Name(name), r),
            @kernel.lift(lenctx, c),
            @kernel.lift(lenctx, type_of_tomatch(t)),
          ),
        )
        names = names.insert(name)
      }
    }
  }
  (prev.rev(), ctx, tycon)
}

///|
/// [build_dependent_signature env sigma avoid tomatchs arsign]: returns
/// [(sigma, sign, signlen, eqs, refls)] where [eqs] is the list of contexts
/// of equalities between [(realvars, arg)] and their instance in
/// [tomatchs], [sign] is [arsign] with variables renamed using a prime and
/// [signlen] is the common length of [sign] and [eqs].
fn build_dependent_signature(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  avoid : @sorted_set.SortedSet[String],
  tomatchs : @list.List[(@kernel.Constr, TomatchType)],
  arsign : @list.List[@list.List[@kernel.RelDecl]],
) -> (
  @engine.EvarMap,
  @list.List[@list.List[@kernel.RelDecl]],
  Int32,
  @list.List[@list.List[@kernel.RelDecl]],
  @list.List[@kernel.Constr],
) raise {
  let avoid = Ref(avoid)
  let arsign = arsign.rev()
  let nar = arsign.fold(init=0, (n, names) => names.length() + n)
  let tma = tomatchs.to_array()
  let asa = arsign.to_array()
  if tma.length() != asa.length() {
    raise @clib.InvalidArgument("List.fold_left2")
  }
  let mut sigma = sigma
  let mut eqs : @list.List[@list.List[@kernel.RelDecl]] = @list.List([])
  let mut neqs = 0
  let mut refls : @list.List[@kernel.Constr] = @list.List([])
  let mut slift = nar
  let mut arsigns : @list.List[@list.List[@kernel.RelDecl]] = @list.List([])
  for k in 0..<tma.length() {
    let (tm, ty) = tma[k]
    let arsign = asa[k]
    match ty {
      IsInd(ty, IndType(_, realargs), _) if !realargs.is_empty() => {
        // Build the arity signature following the names in matched terms
        // as much as possible
        let (app_decl, argsign) = match arsign {
          More(d, tail=rest) => (d, rest) // the matched argument / arguments in inverse application order
          Empty => raise Failure("tl")
        }
        let subst = @engine.Vars::subst_of_rel_context_instance(
          cases_rc(argsign),
          realargs.to_array(),
        )
        let argsa = argsign.to_array()
        if subst.length() != argsa.length() {
          raise @clib.InvalidArgument("List.fold_right2")
        }
        let mut nargeqs = 0
        let mut argeqs : @list.List[@kernel.RelDecl] = @list.List([])
        let mut refl_args : @list.List[@kernel.Constr] = @list.List([])
        let mut argsign2 : @list.List[@kernel.RelDecl] = @list.List([])
        for j = argsa.length() - 1; j >= 0; j = j - 1 {
          let arg = subst[j]
          let decl = argsa[j]
          let name = decl.name()
          let t = @kernel.liftn(neqs, nargeqs + 1, decl.get_type())
          let argt = get_type_of(env, sigma, arg)
          if neqs + nargeqs + slift != nar {
            abort("Assert_failure: Cases.build_dependent_signature")
          }
          let (sigma2, eq, refl_arg) = {
            let t2 = @kernel.lift(nargeqs + slift, t)
            let argt2 = @kernel.lift(nargeqs + nar, argt)
            if is_conv(env, sigma, argt2, t2) {
              let (sigma, eq) = mk_eq(
                env,
                sigma,
                argt2,
                @engine.mk_rel(nargeqs + slift),
                @kernel.lift(nargeqs + nar, arg),
              )
              let (sigma, refl) = mk_eq_refl(env, sigma, argt, arg)
              (sigma, eq, refl)
            } else {
              let (sigma, eq) = mk_JMeq(
                env,
                sigma,
                t2,
                @engine.mk_rel(nargeqs + slift),
                argt2,
                @kernel.lift(nargeqs + nar, arg),
              )
              let (sigma, refl) = mk_JMeq_refl(env, sigma, argt, arg)
              (sigma, eq, refl)
            }
          }
          sigma = sigma2
          let (previd, id) = {
            let name = match @engine.kind(sigma, arg) {
              Rel(n) => env.lookup_rel(n).name()
              _ => name
            }
            make_prime(avoid, name)
          }
          let hid = eq_id(avoid, previd)
          nargeqs = nargeqs + 1
          argeqs = argeqs.prepend(
            LocalAssum(cases_annot(Name(hid), Relevant), eq),
          )
          refl_args = refl_args.prepend(refl_arg)
          slift = slift - 1
          argsign2 = argsign2.prepend(cases_set_name(Name(id), decl))
        }
        if neqs + nargeqs + slift != nar {
          abort("Assert_failure: Cases.build_dependent_signature")
        }
        let appn = app_decl.name()
        let appt = @kernel.liftn(neqs, nargeqs + 1, app_decl.get_type())
        let (sigma2, eq) = mk_JMeq(
          env,
          sigma,
          @kernel.lift(nargeqs + slift, appt),
          @engine.mk_rel(nargeqs + slift),
          @kernel.lift(nargeqs + nar, ty),
          @kernel.lift(nargeqs + nar, tm),
        )
        let (sigma2, refl_eq) = mk_JMeq_refl(env, sigma2, ty, tm)
        sigma = sigma2
        let (previd, id) = make_prime(avoid, appn)
        let hid = eq_id(avoid, previd)
        eqs = eqs.prepend(
          argeqs.prepend(LocalAssum(cases_annot(Name(hid), Relevant), eq)),
        )
        neqs = nargeqs + neqs + 1
        refls = refl_args.concat(refls).prepend(refl_eq)
        slift = slift - 1
        arsigns = arsigns.prepend(
          argsign2.prepend(cases_set_name(Name(id), app_decl)),
        )
      }
      _ => {
        // Non dependent inductive or not inductive, just use a regular
        // equality
        let (decl, argsign) = match arsign {
          More(d, tail=rest) => (d, rest) // the matched argument / rest of signature (necessarily only letins)
          Empty => raise Failure("hd")
        }
        let name = decl.name()
        let (previd, id) = make_prime(avoid, name)
        let arsign2 = argsign.prepend(cases_set_name(Name(id), decl))
        let tomatch_ty = type_of_tomatch(ty)
        if neqs + slift != nar {
          abort("Assert_failure: Cases.build_dependent_signature")
        }
        slift = slift - argsign.length()
        let (sigma2, eq) = mk_eq(
          env,
          sigma,
          @kernel.lift(nar, tomatch_ty),
          @engine.mk_rel(slift),
          @kernel.lift(nar, tm),
        )
        let (sigma2, refl) = mk_eq_refl(env, sigma2, tomatch_ty, tm)
        sigma = sigma2
        let na = cases_annot(Name(eq_id(avoid, previd)), Relevant)
        let nar2 = arsign2.length()
        eqs = eqs.prepend(@list.List::singleton(LocalAssum(na, eq)))
        neqs = neqs + nar2
        refls = refls.prepend(refl)
        slift = slift - 1
        arsigns = arsigns.prepend(arsign2)
      }
    }
  }
  // we must have folded over all elements of the arity signature
  if slift != 0 || neqs != nar {
    abort("Assert_failure: Cases.build_dependent_signature")
  }
  (sigma, arsigns, nar, eqs, refls)
}

///|
/// [context_of_arsign l]: from a family of [env, arsign |- ctx_i] to
/// [env, arsign |- ctx_1, ..., ctx_n].
fn context_of_arsign(
  l : @list.List[@list.List[@kernel.RelDecl]],
) -> @list.List[@kernel.RelDecl] {
  let a = l.to_array()
  let mut prev_ctx : @list.List[@kernel.RelDecl] = @list.List([])
  let mut n = 0
  for k = a.length() - 1; k >= 0; k = k - 1 {
    let ctx = a[k]
    // From [env, arsign |- ctx_i] to [env, arsign, ctx1, ..., ctx_{i-1} |-
    // ctx_i]
    prev_ctx = @kernel.lift_rel_context(n, cases_rc(ctx)).decls.concat(prev_ctx)
    n = ctx.length() + n
  }
  prev_ctx
}

///|
/// [out_tmt na tmt] (TODO relevance)
fn cases_out_tmt(na : @kernel.Name, tmt : TomatchType) -> @kernel.RelDecl {
  let annot = cases_annot(na, Relevant)
  match tmt {
    NotInd(None, t) => LocalAssum(annot, t)
    NotInd(Some(b), t) => LocalDef(annot, b, t)
    IsInd(typ, _, _) => LocalAssum(annot, typ)
  }
}

///|
/// The initial pushed terms to match of [compile_cases] and
/// [compile_program_cases]: we push the initial terms to match and push
/// their alias to rhs' envs; names of aliases will be recovered from
/// patterns (hence [Anonymous] here).
fn cases_initial_pushed(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  nal : @list.List[(@kernel.Name, @list.List[@kernel.Name])],
  tomatchs : @list.List[(@kernel.Constr, TomatchType)],
) -> @list.List[TomatchStatus] raise {
  let typs = cases_map2(
    (
      x : (@kernel.Name, @list.List[@kernel.Name]),
      y : (@kernel.Constr, TomatchType),
    ) => (y.0, cases_out_tmt(x.0, y.1)),
    nal,
    tomatchs,
  )
  let typs = typs.map(cd => {
    (cd.0, extract_inductive_data(env, sigma, cd.1), cd.1)
  })
  let dep_sign = find_dependencies_signature(
    sigma,
    @list.List::repeat(typs.length(), true),
    typs,
  )
  let a1 = tomatchs.to_array()
  let a2 = dep_sign.to_array()
  let a3 = nal.to_array()
  if a1.length() != a2.length() || a1.length() != a3.length() {
    abort("Invalid_argument: List.map3")
  }
  let out = []
  for k in 0..<a1.length() {
    let (tm, tmt) = a1[k]
    let deps = if !@engine.is_rel(sigma, tm) { @list.List([]) } else { a2[k] }
    let (na, realnames) = a3[k]
    let tmt = set_tomatch_realnames(realnames, tmt)
    out.push(Pushed(true, ((tm, tmt), deps, na)))
  }
  @list.List(out)
}

///|
/// [compile_program_cases ?loc style (typing_function, sigma) tycon env
/// (predopt, tomatchl, eqns)]
fn compile_program_cases(
  loc : @lib.Loc?,
  style : @kernel.CaseStyle,
  typing_function : (TypeConstraint, GlobEnv, @engine.EvarMap, GlobConstr) -> (
    @engine.EvarMap,
    @kernel.Judgment,
  ) raise,
  sigma : @engine.EvarMap,
  tycon : TypeConstraint,
  env : GlobEnv,
  tomatchl : @list.List[TomatchTuple],
  eqns : @list.List[CasesClause],
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let typing_fun = (
    tycon : TypeConstraint,
    env : GlobEnv,
    sigma : @engine.EvarMap,
    t : GlobConstr?,
  ) => {
    match t {
      Some(t) => typing_function(tycon, env, sigma, t)
      None => absurd_judge(env.env(), sigma, tycon)
    }
  }
  // We build the matrix of patterns and right-hand side
  let matx = matx_of_eqns(env, eqns)
  // We build the vector of terms to match consistently with the
  // constructors found in patterns
  let (env, sigma, tomatchs) = coerce_to_indtype(
    program_mode=true,
    typing_function,
    env,
    sigma,
    matx,
    tomatchl,
  )
  let tycon = valcon_of_tycon(tycon)
  let (tomatchs, tomatchs_lets, tycon2) = abstract_tomatch(
    sigma, tomatchs, tycon,
  )
  let (_, env) = env.push_rel_context(sigma, cases_rc(tomatchs_lets))
  let len = eqns.length()
  let (sigma, sign, signlen, eqs, args) = {
    // The arity signature
    let arsign = extract_arity_signature(
      dolift=false,
      env.env(),
      tomatchs,
      tomatchl,
    )
    // Build the dependent arity signature, the equalities which makes the
    // first part of the predicate and their instantiations.
    let avoid = @sorted_set.SortedSet::empty()
    build_dependent_signature(env.env(), sigma, avoid, tomatchs, arsign)
  }
  let (sigma, tycon, arity) = {
    let nar = sign.fold(init=0, (n, sign) => sign.length() + n)
    match tycon2 {
      None => {
        let (sigma, ev) = cases_mk_existential(env.env(), sigma)
        (sigma, ev, @kernel.lift(nar, ev))
      }
      Some(t) => {
        let (sigma, pred) = match
          prepare_predicate_from_arsign_tycon(env, sigma, tomatchs, sign, t) {
          Some((evd, pred, _)) => (evd, pred)
          None => (sigma, @kernel.lift(nar, t))
        }
        let tycon = match tycon {
          Some(t) => t
          None => abort("Invalid_argument: Option.get")
        }
        (sigma, @kernel.lift(tomatchs_lets.length(), tycon), pred)
      }
    }
  }
  let (neqs, arity) = {
    let ctx = context_of_arsign(eqs)
    let neqs = ctx.length()
    (
      neqs,
      @engine.it_mk_prod_or_letin_e(@kernel.lift(neqs, arity), cases_rc(ctx)),
    )
  }
  // Type the rhs under the assumption of equations
  let (sigma, lets, matx) = constrs_of_pats(
    typing_fun, env, sigma, matx, sign, neqs, arity,
  )
  let matx = matx.rev()
  if len != lets.length() {
    abort("Assert_failure: Cases.compile_program_cases")
  }
  let (_, env) = env.push_rel_context(sigma, cases_rc(lets))
  let matx = matx.map(eqn => { ..eqn, rhs: { ..eqn.rhs, rhs_env: env, }, })
  let tomatchs = tomatchs.map(x => {
    (@kernel.lift(len, x.0), lift_tomatch_type(len, x.1))
  })
  let args = args.map(c => @kernel.lift(len, c)).rev()
  let pred = @kernel.liftn(len, signlen + 1, arity)
  let (nal, pred) = build_initial_predicate(sign, pred)
  let initial_pushed = cases_initial_pushed(env.env(), sigma, nal, tomatchs)
  let pb : PatternMatchingProblem[GlobConstr] = {
    env,
    pred,
    tomatch: initial_pushed,
    history: start_history(initial_pushed.length()),
    mat: matx,
    caseloc: loc,
    casestyle: style,
    typing_function: typing_fun,
  }
  let (used, sigma, j) = compile(program_mode=true, sigma, pb)
  // We check for unused patterns
  check_unused_pattern(env.env(), used, matx)
  let body = @engine.it_mk_lambda_or_letin_e(
    @engine.applist(j.uj_val, args),
    cases_rc(lets),
  )
  let tycon = @engine.it_mk_prod_wo_letin(tycon, cases_rc(tomatchs_lets))
  let j : @kernel.Judgment = {
    uj_val: @engine.it_mk_lambda_or_letin_e(body, cases_rc(tomatchs_lets)),
    // XXX: is this normalization needed?
    uj_type: @engine.nf_evar(sigma, tycon),
  }
  (sigma, j)
}

///|
/// [compile_cases ?loc ~program_mode style (typing_fun, sigma) tycon env
/// (predopt, tomatchl, eqns)]: main entry of the matching compilation.
pub fn compile_cases(
  loc? : @lib.Loc,
  program_mode~ : Bool,
  style : @kernel.CaseStyle,
  typing_fun : (TypeConstraint, GlobEnv, @engine.EvarMap, GlobConstr) -> (
    @engine.EvarMap,
    @kernel.Judgment,
  ) raise,
  sigma : @engine.EvarMap,
  tycon : TypeConstraint,
  env : GlobEnv,
  problem : (GlobConstr?, @list.List[TomatchTuple], @list.List[CasesClause]),
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (predopt, tomatchl, eqns) = problem
  if predopt is None && program_mode && is_program_cases() {
    return compile_program_cases(
      loc, style, typing_fun, sigma, tycon, env, tomatchl, eqns,
    )
  }
  // We build the matrix of patterns and right-hand side
  let matx = matx_of_eqns(env, eqns)
  // We build the vector of terms to match consistently with the
  // constructors found in patterns
  let (predenv, sigma, tomatchs) = coerce_to_indtype(
    program_mode~,
    typing_fun,
    env,
    sigma,
    matx,
    tomatchl,
  )
  // If an elimination predicate is provided, we check it is compatible
  // with the type of arguments to match; if none is provided, we build
  // alternative possible predicates
  let arsign = extract_arity_signature(env.env(), tomatchs, tomatchl)
  let preds = prepare_predicate(
    loc?,
    program_mode~,
    typing_fun,
    predenv,
    sigma,
    tomatchs,
    arsign.map(cases_rc),
    tycon,
    predopt,
  )
  let compile_for_one_predicate = (
    x : (
      @engine.EvarMap,
      @list.List[(@kernel.Name, @list.List[@kernel.Name])],
      @kernel.Constr,
    ),
  ) => {
    let (sigma, nal, pred) = x
    let initial_pushed = cases_initial_pushed(env.env(), sigma, nal, tomatchs)
    // A typing function that provides with a canonical term for absurd
    // cases
    let typing_fun2 = (
      tycon : TypeConstraint,
      env : GlobEnv,
      sigma : @engine.EvarMap,
      t : GlobConstr?,
    ) => {
      match t {
        Some(t) => typing_fun(tycon, env, sigma, t)
        None => absurd_judge(env.env(), sigma, tycon)
      }
    }
    let pb : PatternMatchingProblem[GlobConstr] = {
      env,
      pred,
      tomatch: initial_pushed,
      history: start_history(initial_pushed.length()),
      mat: matx,
      caseloc: loc,
      casestyle: style,
      typing_function: typing_fun2,
    }
    let (used, sigma, j) = compile(program_mode~, sigma, pb)
    // We coerce to the tycon (if an elim predicate was provided)
    let (sigma, j) = cases_inh_conv_coerce_to_tycon(
      loc,
      program_mode~,
      env.env(),
      sigma,
      j,
      tycon,
    )
    (used, sigma, j)
  }
  // Return the term compiled with the first possible elimination predicate
  // for which the compilation succeeds
  let (used, sigma, j) = list_try_compile(compile_for_one_predicate, preds)
  // We check for unused patterns
  check_unused_pattern(env.env(), used, matx)
  (sigma, j)
}
