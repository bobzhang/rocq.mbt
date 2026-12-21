// Port of pretyping/cases.ml, part 2: elimination predicates, the
// compilation descent ([compile]), inversion predicates and
// [prepare_predicate]. See cases.mbt for the deviations; in addition:
// * The mutually recursive local functions of [compile] are top-level
//   functions [cases_compile_*] taking [program_mode].
// * [expand_vars_in_term] cannot fail here, so the [Failure _] handler of
//   [adjust_to_extended_env_and_remove_deps] never applies (every binding
//   is kept).
// * [list_assoc_in_triple] and [Int.List.assoc] return [Option]s
//   ([Not_found]).
// * The [evdref] reference of [abstract_tycon] is a [Ref].

// Propagation of user-provided predicate through compilation steps ------------

///|
/// [map_predicate f k ccl tms]
fn[B] map_predicate(
  f : (Int32, @kernel.Constr) -> B,
  k : Int32,
  ccl : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> B {
  match tms {
    Empty => f(k, ccl)
    More(Pushed(_, ((_, tm), _, na)), tail=rest) => {
      let k2 = length_of_tomatch_type_sign(na, tm)
      map_predicate(f, k + k2, ccl, rest)
    }
    More(Alias(_) | NonDepAlias, tail=rest) => map_predicate(f, k, ccl, rest)
    More(Abstract(_), tail=rest) => map_predicate(f, k + 1, ccl, rest)
  }
}

///|
/// [noccur_predicate_between sigma n]
fn noccur_predicate_between(
  sigma : @engine.EvarMap,
  n : Int32,
  k : Int32,
  ccl : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> Bool {
  map_predicate(
    (k, c) => @engine.Vars::noccur_between(sigma, n, k, c),
    k,
    ccl,
    tms,
  )
}

///|
/// [liftn_predicate n]
fn liftn_predicate(
  n : Int32,
  k : Int32,
  ccl : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> @kernel.Constr {
  map_predicate((k, c) => @kernel.liftn(n, k, c), k, ccl, tms)
}

///|
/// [lift_predicate n]
fn lift_predicate(
  n : Int32,
  ccl : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> @kernel.Constr {
  liftn_predicate(n, 1, ccl, tms)
}

///|
/// [regeneralize_index_predicate sigma n]
fn regeneralize_index_predicate(
  sigma : @engine.EvarMap,
  n : Int32,
  ccl : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> @kernel.Constr {
  map_predicate((k, c) => relocate_index(sigma, n, 1, k, c), 0, ccl, tms)
}

///|
/// [substnl_predicate sigma] (here [sigma] is a substitution)
fn substnl_predicate(
  subst : Array[@kernel.Constr],
  k : Int32,
  ccl : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> @kernel.Constr {
  map_predicate((k, c) => @kernel.substnl(subst, k, c), k, ccl, tms)
}

///|
/// [subst_predicate (subst, copt) ccl tms]: parallel bindings.
fn subst_predicate(
  subst : Array[@kernel.Constr],
  copt : @kernel.Constr?,
  ccl : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> @kernel.Constr {
  let s = match copt {
    None => subst
    Some(c) => [c, ..subst]
  }
  substnl_predicate(s, 0, ccl, tms)
}

///|
/// [specialize_predicate_var (cur, typ, dep) env tms ccl]
fn specialize_predicate_var(
  cur : @kernel.Constr,
  typ : TomatchType,
  dep : @kernel.Name,
  env : @kernel.Env,
  tms : @list.List[TomatchStatus],
  ccl : @kernel.Constr,
) -> @kernel.Constr {
  let c = match dep {
    Anonymous => None
    Name(_) => Some(cur)
  }
  let l = match typ {
    IsInd(_, IndType(_, _), Empty) => []
    IsInd(_, IndType(indf, realargs), _) => {
      let arsign = get_arity(env, indf)
      @kernel.subst_of_rel_context_instance(arsign, realargs.to_array())
    }
    NotInd(_) => []
  }
  subst_predicate(l, c, ccl, tms)
}

///|
/// [generalize_predicate sigma (names, na) ny d tms ccl]
fn generalize_predicate(
  sigma : @engine.EvarMap,
  names_na : (@list.List[@kernel.Name], @kernel.Name),
  ny : Int32,
  tms : @list.List[TomatchStatus],
  ccl : @kernel.Constr,
) -> @kernel.Constr {
  let (names, na) = names_na
  if na is Anonymous {
    abort("Anomaly: Undetected dependency.")
  }
  let p = names.length() + 1
  let ccl = lift_predicate(1, ccl, tms)
  regeneralize_index_predicate(sigma, ny + p + 1, ccl, tms)
}

///|
/// [extract_predicate ccl tms]
fn extract_predicate(
  ccl : @kernel.Constr,
  tms : @list.List[TomatchStatus],
) -> @kernel.Constr {
  match tms {
    // substitution already done in build_branch
    More(Alias(_) | NonDepAlias, tail=tms) => extract_predicate(ccl, tms)
    More(Abstract(_, d), tail=tms) =>
      @engine.mk_prod_wo_letin(d, extract_predicate(ccl, tms))
    More(Pushed(_, ((cur, NotInd(_)), _, na)), tail=tms) =>
      match na {
        Anonymous => extract_predicate(ccl, tms)
        Name(_) => {
          let tms = lift_tomatch_stack(1, tms)
          let pred = extract_predicate(ccl, tms)
          @kernel.subst1(cur, pred)
        }
      }
    More(Pushed(_, ((cur, IsInd(_, IndType(_, realargs), _)), _, na)), tail=tms) => {
      let realargs = realargs.rev()
      let (k, nrealargs) = match na {
        Anonymous => (0, realargs)
        Name(_) => (1, realargs.prepend(cur))
      }
      let tms = lift_tomatch_stack(realargs.length() + k, tms)
      let pred = extract_predicate(ccl, tms)
      @kernel.substl(nrealargs.to_array(), pred)
    }
    Empty => ccl
  }
}

///|
/// [abstract_predicate env sigma indf cur realargs (names, na) tms ccl]
fn abstract_predicate(
  env : GlobEnv,
  sigma : @engine.EvarMap,
  indf : InductiveFamily,
  cur : @kernel.Constr,
  realargs : @list.List[@kernel.Constr],
  names_na : (@list.List[@kernel.Name], @kernel.Name),
  tms : @list.List[TomatchStatus],
  ccl : @kernel.Constr,
) -> @kernel.Constr raise {
  let (names, na) = names_na
  let sign = make_arity_signature(env.env(), sigma, true, indf)
  // n is the number of real args + 1 (+ possible let-ins in sign)
  let n = sign.length()
  // Before abstracting we generalize over cur and on those realargs that
  // are rels, consistently with the specialization made in build_branch
  let pars = realargs.concat(@list.List::singleton(cur)).to_array()
  let args = sign.instance(0)
  if pars.length() != args.length() {
    raise @clib.InvalidArgument("List.fold_right2")
  }
  let mut tms = lift_tomatch_stack(n, tms)
  for i = pars.length() - 1; i >= 0; i = i - 1 {
    match @engine.kind(sigma, pars[i]) {
      Rel(j) =>
        tms = relocate_index_tomatch(
          sigma,
          j + n,
          @engine.dest_rel(sigma, args[i]),
          tms,
        )
      _ => ()
    }
  }
  // Pred is already dependent in the current term to match (if
  // (na<>Anonymous) and its realargs; we just need to adjust it to full
  // sign if dep in cur is not taken into account
  let ccl = match na {
    Anonymous => lift_predicate(1, ccl, tms)
    Name(_) => ccl
  }
  let pred = extract_predicate(ccl, tms)
  // Build the predicate properly speaking
  let sign = cases_map2(cases_set_name, names.prepend(na), sign.decls)
  @engine.it_mk_lambda_or_letin_name(env.env(), sigma, pred, cases_rc(sign))
}

///|
/// [expand_arg tms (p, ccl) ((_, t), _, na)]
fn expand_arg(
  tms : @list.List[TomatchStatus],
  acc : (Int32, @kernel.Constr),
  x : ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
) -> (Int32, @kernel.Constr) {
  let (p, ccl) = acc
  let ((_, t), _, na) = x
  let k = length_of_tomatch_type_sign(na, t)
  (p + k, liftn_predicate(k - 1, p + 1, ccl, tms))
}

///|
/// [add_assert_false_case pb tomatch]
fn[A] add_assert_false_case(
  pb : PatternMatchingProblem[A],
  tomatch : @list.List[TomatchStatus],
) -> @list.List[Equation[A]] {
  let pats = tomatch.map(_ => @lib.DAst::make(PatVar(Anonymous)))
  let aliasnames : @list.List[@kernel.Name] = tomatch.filter_map(t => {
    match t {
      Alias(_) | NonDepAlias => Some(Anonymous)
      _ => None
    }
  })
  @list.List::singleton({
    patterns: pats,
    rhs: {
      rhs_env: pb.env,
      rhs_vars: @sorted_set.SortedSet::empty(),
      avoid_ids: @sorted_set.SortedSet::empty(),
      it: None,
    },
    alias_stack: aliasnames.prepend(Anonymous),
    eqn_loc: None,
    orig: None,
    catch_all_vars: @list.List([]),
  })
}

///|
/// [absurd_judge env sigma tycon]
fn absurd_judge(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tycon : TypeConstraint,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let sort = match tycon {
    None => None
    Some(t) =>
      Some(get_sort_of(lax=true, env, sigma, t)) catch {
        RetypeError(_) => None
        e => raise e
      }
  }
  coq_unit_judge(sort?, env, sigma)
}

///|
/// [adjust_impossible_cases sigma pb pred tomatch submat]
fn[A] adjust_impossible_cases(
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  pred : @kernel.Constr,
  tomatch : @list.List[TomatchStatus],
  submat : @list.List[Equation[A]],
) -> (@engine.EvarMap, @list.List[Equation[A]]) raise {
  match submat {
    Empty =>
      match @engine.kind(sigma, pred) {
        Evar(evk, _) => {
          let evi = sigma.find_undefined(evk)
          if @engine.evar_source(evi).1 is ImpossibleCase {
            let sort = match @engine.kind(sigma, @engine.evar_concl(evi)) {
              Sort(s) => Some(s)
              _ => None
            }
            let (sigma, default) = coq_unit_judge(sort?, pb.env.env(), sigma)
            let sigma = sigma.define_(evk, default.uj_type)
            (sigma, add_assert_false_case(pb, tomatch))
          } else {
            (sigma, submat)
          }
        }
        _ => {
          let (sigma2, default) = absurd_judge(pb.env.env(), sigma, Some(pred))
          if @engine.eq_constr_nounivs(sigma2, pred, default.uj_type) {
            (sigma, add_assert_false_case(pb, tomatch))
          } else {
            (sigma, submat)
          }
        }
      }
    _ => (sigma, submat)
  }
}

///|
/// [specialize_predicate env sigma newtomatchs (names, depna) arsign cs tms
/// ccl]
fn specialize_predicate(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  newtomatchs : @list.List[
    ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
  ],
  names_depna : (@list.List[@kernel.Name], @kernel.Name),
  arsign : @kernel.RelContext,
  cs : ConstructorSummary,
  tms : @list.List[TomatchStatus],
  ccl : @kernel.Constr,
) -> @kernel.Constr raise {
  // Assume some gamma st: gamma |- PI [X,x:I(X)]. PI tms. ccl
  let (names, depna) = names_depna
  let nrealargs = names.length()
  let l = match depna {
    Anonymous => 0
    Name(_) => 1
  }
  let k = nrealargs + l
  // We adjust pred st: gamma, x1..xn |- PI [X,x:I(X)]. PI tms. ccl' so that
  // x can later be instantiated by Ci(x1..xn) and X by the realargs for Ci
  let n = cs.cs_nargs
  let ccl1 = liftn_predicate(n, k + 1, ccl, tms)
  // We prepare the substitution of X and x:I(X)
  let realargsi = if nrealargs != 0 {
    @engine.Vars::subst_of_rel_context_instance(arsign, cs.cs_concl_realargs)
  } else {
    []
  }
  let copti = match depna {
    Anonymous => None
    Name(_) => Some(build_dependent_constructor(cs))
  }
  // The substituends realargsi, copti are all defined in gamma, x1...xn.
  // We need _parallel_ bindings to get gamma, x1...xn |- PI tms. ccl''
  // Note: applying the substitution in tms is not important (is it sure?)
  let ccl2 = whd_betaiota(
    env,
    sigma,
    subst_predicate(realargsi, copti, ccl1, tms),
  )
  // We adjust ccl st: gamma, x'1..x'n, x1..xn, tms |- ccl''
  let ccl3 = liftn_predicate(n, n + 1, ccl2, tms)
  // We finally get gamma,x'1..x'n,x |- [X1;x1:I(X1)]..[Xn;xn:I(Xn)]pred'''
  newtomatchs.fold(init=(1, ccl3), (acc, x) => expand_arg(tms, acc, x)).1
}

///|
/// [find_predicate loc env sigma p current (IndType (indf, realargs)) dep tms]
fn find_predicate(
  env : GlobEnv,
  sigma : @engine.EvarMap,
  p : @kernel.Constr,
  current : @kernel.Constr,
  indt : InductiveType,
  dep : (@list.List[@kernel.Name], @kernel.Name),
  tms : @list.List[TomatchStatus],
) -> (@kernel.Constr, @kernel.Constr) raise {
  let IndType(indf, realargs) = indt
  let pred = abstract_predicate(
    env, sigma, indf, current, realargs, dep, tms, p,
  )
  (
    pred,
    whd_betaiota(
      env.env(),
      sigma,
      @engine.applist(pred, realargs.concat(@list.List::singleton(current))),
    ),
  )
}

///|
/// [adjust_predicate_from_tomatch tomatch (current, typ as ct) pb]: take into
/// account that a type has been discovered to be inductive, leading to more
/// dependencies in the predicate if the type has indices.
fn[A] adjust_predicate_from_tomatch(
  tomatch : ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
  ct : (@kernel.Constr, TomatchType),
  pb : PatternMatchingProblem[A],
) -> (
  PatternMatchingProblem[A],
  ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
) {
  let ((_, oldtyp), deps, na) = tomatch
  match (ct.1, oldtyp) {
    (IsInd(_, _, names), NotInd(_)) => {
      let k = match na {
        Anonymous => 1
        Name(_) => 2
      }
      let n = names.length()
      (
        { ..pb, pred: liftn_predicate(n, k, pb.pred, pb.tomatch), },
        (ct, deps.map(i => if i >= k { i + n } else { i }), na),
      )
    }
    _ => (pb, (ct, deps, na))
  }
}

// Remove commutative cuts that turn out to be non-dependent after some evars
// have been instantiated ------------------------------------------------------

///|
/// [ungeneralize sigma n ng body]
fn ungeneralize(
  sigma : @engine.EvarMap,
  n : Int32,
  ng : Int32,
  body : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, body) {
    Lambda(_, _, c) if ng == 0 => @kernel.subst1(@engine.mk_rel(n), c)
    Lambda(na, t, c) =>
      // We traverse an inner generalization
      @engine.mk_lambda(na, t, ungeneralize(sigma, n + 1, ng - 1, c))
    LetIn(na, b, t, c) =>
      // We traverse an alias
      @engine.mk_letin(na, b, t, ungeneralize(sigma, n + 1, ng, c))
    Case(ci, u, pms, p, iv, c, brs) => {
      // We traverse a split
      let p = {
        let nas = p.names
        let (sign2, p2) = @engine.decompose_prod_n_decls_e(sigma, ng, p.body)
        let p2 = @engine.prod_applist(sigma, p2, [
          @engine.mk_rel(n + nas.length() + ng),
        ])
        { ..p, body: @engine.it_mk_prod_or_letin_e(p2, sign2), }
      }
      let brs = brs.map(br => {
        ..br,
        body: ungeneralize(sigma, n + br.names.length(), ng, br.body),
      })
      Case(ci, u, pms, p, iv, c, brs)
    }
    App(f, args) => {
      // We traverse an inner generalization
      if !@engine.is_case(sigma, f) {
        abort("Assert_failure: Cases.ungeneralize")
      }
      @engine.mk_app_e(ungeneralize(sigma, n, ng + args.length(), f), args)
    }
    _ => abort("Assert_failure: Cases.ungeneralize")
  }
}

///|
/// [ungeneralize_branch sigma n k (sign, body) cs]
fn ungeneralize_branch(
  sigma : @engine.EvarMap,
  n : Int32,
  k : Int32,
  br : (@kernel.RelContext, @kernel.Constr),
  cs : ConstructorSummary,
) -> (@kernel.RelContext, @kernel.Constr) {
  let (sign, body) = br
  (sign, ungeneralize(sigma, n + cs.cs_nargs, k, body))
}

///|
/// [is_dependent_generalization sigma ng body]
fn is_dependent_generalization(
  sigma : @engine.EvarMap,
  ng : Int32,
  body : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, body) {
    Lambda(_, _, c) if ng == 0 => !@engine.Vars::noccurn(sigma, 1, c)
    Lambda(_, _, c) =>
      // We traverse an inner generalization
      is_dependent_generalization(sigma, ng - 1, c)
    LetIn(_, _, _, c) =>
      // We traverse an alias
      is_dependent_generalization(sigma, ng, c)
    Case(_, _, _, _, _, _, brs) =>
      // We traverse a split
      brs.iter().any(b => is_dependent_generalization(sigma, ng, b.body))
    App(g, args) => {
      // We traverse an inner generalization
      if !@engine.is_case(sigma, g) {
        abort("Assert_failure: Cases.is_dependent_generalization")
      }
      is_dependent_generalization(sigma, ng + args.length(), g)
    }
    _ => abort("Assert_failure: Cases.is_dependent_generalization")
  }
}

///|
/// [is_dependent_branch sigma k (_, br)]
fn is_dependent_branch(
  sigma : @engine.EvarMap,
  k : Int32,
  br : (@kernel.RelContext, @kernel.Constr),
) -> Bool {
  is_dependent_generalization(sigma, k, br.1)
}

///|
/// [postprocess_dependencies evd tocheck brs tomatch pred deps cs]
fn postprocess_dependencies(
  evd : @engine.EvarMap,
  tocheck : @list.List[@kernel.Constr],
  brs : Array[(@kernel.RelContext, @kernel.Constr)],
  tomatch : @list.List[TomatchStatus],
  pred : @kernel.Constr,
  deps : @list.List[Int32],
  cs : Array[ConstructorSummary],
) -> (
  Array[(@kernel.RelContext, @kernel.Constr)],
  @list.List[TomatchStatus],
  @kernel.Constr,
  @list.List[@kernel.Constr],
) raise {
  fn aux(
    k : Int32,
    brs : Array[(@kernel.RelContext, @kernel.Constr)],
    tomatch : @list.List[TomatchStatus],
    pred : @kernel.Constr,
    tocheck : @list.List[@kernel.Constr],
    deps : @list.List[Int32],
  ) -> (
    Array[(@kernel.RelContext, @kernel.Constr)],
    @list.List[TomatchStatus],
    @kernel.Constr,
    @list.List[@kernel.Constr],
  ) raise {
    match (deps, tomatch) {
      (Empty, _) => (brs, tomatch, pred, @list.List([]))
      (More(n, tail=deps), More(Abstract(i, d), tail=tomatch)) => {
        let d = cases_map_constr(c => @engine.nf_evar(evd, c), d)
        let is_d = d is LocalDef(_)
        if is_d ||
          (
            tocheck.any(c => dependent_decl(evd, @kernel.lift(k, c), d)) &&
            brs.iter().any(b => is_dependent_branch(evd, k, b))
          ) {
          // Dependency in the current term to match and its dependencies
          // is real
          let (brs, tomatch, pred, inst) = aux(
            k + 1,
            brs,
            tomatch,
            pred,
            tocheck.prepend(@engine.mk_rel(n)),
            deps,
          )
          let inst = match d {
            LocalAssum(_) => inst.prepend(@engine.mk_rel(n))
            _ => inst
          }
          (brs, tomatch.prepend(Abstract(i, d)), pred, inst)
        } else {
          // Finally, no dependency remains, so, we can replace the
          // generalized terms by its actual value in both the remaining
          // terms to match and the bodies of the Case
          let pred = lift_predicate(-1, pred, tomatch)
          let tomatch = relocate_index_tomatch(evd, 1, n + 1, tomatch)
          let tomatch = lift_tomatch_stack(-1, tomatch)
          if brs.length() != cs.length() {
            raise @clib.InvalidArgument("Array.map2")
          }
          let brs = brs.mapi((j, b) => ungeneralize_branch(evd, n, k, b, cs[j]))
          aux(k, brs, tomatch, pred, tocheck, deps)
        }
      }
      _ => abort("Assert_failure: Cases.postprocess_dependencies")
    }
  }

  aux(0, brs, tomatch, pred, tocheck, deps)
}

// Sorting equations by constructor ------------------------------------------------

///|
/// [irrefutable env pat]
pub fn irrefutable(env : @kernel.Env, pat : CasesPattern) -> Bool {
  match pat.get() {
    PatVar(_) => true
    PatCstr(cstr, args, _) => {
      let ind = cstr.ind
      let (_, mip) = @kernel.lookup_mind_specif(env, ind)
      let one_constr = mip.mind_user_lc.length() == 1
      one_constr && args.all(p => irrefutable(env, p))
    }
  }
}

///|
/// [first_clause_irrefutable env mat]
fn[A] first_clause_irrefutable(
  env : @kernel.Env,
  mat : @list.List[Equation[A]],
) -> Bool {
  match mat {
    More({ patterns: More(pat, tail=patl), .. }, tail=_) =>
      match pat.get() {
        PatVar(_) => patl.all(p => irrefutable(env, p))
        _ => false
      }
    _ => false
  }
}

///|
/// [group_equations pb ind current cstrs mat]
fn[A] group_equations(
  pb : PatternMatchingProblem[A],
  ind : @kernel.Inductive,
  cstrs : Array[ConstructorSummary],
  mat : @list.List[Equation[A]],
) -> (
  Array[@list.List[(@list.List[CasesPattern], @kernel.Name, Equation[A])]],
  Bool,
) raise {
  let env = pb.env.env()
  let mat = if first_clause_irrefutable(env, mat) {
    match mat {
      More(e, tail=_) => @list.List::singleton(e)
      Empty => abort("Failure: hd")
    }
  } else {
    mat
  }
  let brs : Array[
    @list.List[(@list.List[CasesPattern], @kernel.Name, Equation[A])],
  ] = Array::make(cstrs.length(), @list.List([]))
  let mut only_default : Bool? = None
  // To be sure it's from bottom to top
  let ma = mat.to_array()
  for j = ma.length() - 1; j >= 0; j = j - 1 {
    let eqn = ma[j]
    let rest = remove_current_pattern(eqn)
    let pat = current_pattern(eqn)
    match check_and_adjust_constructor(env, ind, cstrs, pat).get() {
      PatVar(name) => {
        // This is a default clause that we expand
        let rest = set_pattern_catch_all_var(pat.loc, rest, name)
        for i in 1..<=cstrs.length() {
          let args = make_anonymous_patvars(cstrs[i - 1].cs_nargs)
          brs[i - 1] = brs[i - 1].prepend((args, name, rest))
        }
        if only_default is None {
          only_default = Some(true)
        }
      }
      PatCstr(cstr, args, name) => {
        // This is a regular clause
        only_default = Some(false)
        brs[cstr.idx - 1] = brs[cstr.idx - 1].prepend((args, name, rest))
      }
    }
  }
  (brs, only_default.unwrap_or(false))
}

// Here starts the pattern-matching compilation algorithm --------------------------

///|
/// [generalize_problem names sigma pb deps]: abstracting over dependent
/// subterms to match.
fn[A] generalize_problem(
  names : (@list.List[@kernel.Name], @kernel.Name),
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  deps : @list.List[Int32],
) -> (PatternMatchingProblem[A], @list.List[Int32]) raise {
  match deps {
    Empty => (pb, @list.List([]))
    More(i, tail=l) => {
      let (pb2, deps) = generalize_problem(names, sigma, pb, l)
      let d = cases_map_constr(
        c => @kernel.lift(i, c),
        pb.env.env().lookup_rel(i),
      )
      match d {
        LocalDef({ name: Anonymous, .. }, _, _) => (pb2, deps)
        _ => {
          // for better rendering
          let d = cases_map_type(c => whd_betaiota(pb.env.env(), sigma, c), d)
          let tomatch = lift_tomatch_stack(1, pb2.tomatch)
          let tomatch = relocate_index_tomatch(sigma, i + 1, 1, tomatch)
          (
            {
              ..pb2,
              tomatch: tomatch.prepend(Abstract(i, d)),
              pred: generalize_predicate(sigma, names, i, pb2.tomatch, pb2.pred),
            },
            deps.prepend(i),
          )
        }
      }
    }
  }
}

///|
/// [build_leaf sigma pb]: no more patterns, typing the right-hand side of
/// equations.
fn[A] build_leaf(
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
) -> (
  @list.List[(Int32?, @list.List[@lib.CAst[String]])],
  @engine.EvarMap,
  @kernel.Judgment,
) raise {
  let (used, rhs) = extract_rhs(pb)
  let (sigma, j) = (pb.typing_function)(
    mk_tycon(pb.pred),
    rhs.rhs_env,
    sigma,
    rhs.it,
  )
  (used, sigma, @engine.j_nf_evar(sigma, j))
}

///|
/// [build_branch ~program_mode initial current realargs deps (realnames,
/// curname) sigma pb arsign eqns const_info]: build the sub-pattern-matching
/// problem for a given branch "C x1..xn as x". [initial] tells whether the
/// branch is a toplevel branch.
fn[A] build_branch(
  program_mode~ : Bool,
  initial : Bool,
  current : @kernel.Constr,
  realargs : @list.List[@kernel.Constr],
  _deps : @list.List[Int32],
  names : (@list.List[@kernel.Name], @kernel.Name),
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  arsign : @kernel.RelContext,
  eqns : @list.List[(@list.List[CasesPattern], @kernel.Name, Equation[A])],
  const_info : ConstructorSummary,
) -> (@engine.EvarMap, @kernel.RelContext, PatternMatchingProblem[A]) raise {
  let (realnames, curname) = names
  let env = pb.env.env()
  // We remember that we descend through constructor C
  let history = push_history_pattern(
    const_info.cs_nargs,
    const_info.cs_cstr.0,
    pb.history,
  )
  // We prepare the matching on x1:T1 .. xn:Tn using some heuristic to build
  // the name x1..xn from the names present in the equations that had
  // matched constructor C
  let cs_args = const_info.cs_args.decls
  let (names, aliasname) = get_names(
    pb.env.vars_of_env(),
    env,
    sigma,
    cs_args,
    eqns,
  )
  let typs = cases_map2(cases_set_name, names, cs_args)
  // Beta-iota-normalize types to better compatibility of refine with 8.4
  // behavior
  let typs = typs.map(d => cases_map_type(c => nf_betaiota(env, sigma, c), d))
  // We build the matrix obtained by expanding the matching on "C x1..xn as
  // x" followed by a residual matching on eqn into a matching on "x1 .. xn
  // eqn"
  let submat = eqns.map(e => prepend_pattern(e.0, e.2))
  // We adjust the terms to match in the context they will be once the
  // context [x1:T1,..,xn:Tn] will have been pushed on the current env
  let typs1 = typs.mapi((i, d) => {
    (@engine.mk_rel(i + 1), cases_map_constr(c => @kernel.lift(i + 1, c), d))
  })
  let (typs_rc, extenv) = pb.env.push_rel_context(sigma, cases_rc(typs))
  let typs2 = typs1.map(cd => {
    let (c, d) = cd
    (c, extract_inductive_data(extenv.env(), sigma, d), d)
  })
  // We compute over which of x(i+1)..xn and x matching on xi will need a
  // generalization. The dependent term to subst in the types of the
  // remaining UnPushed terms is relative to the current context enriched by
  // topushs
  let ci = build_dependent_constructor(const_info)
  let nargs = const_info.cs_nargs
  let pred_substs : @list.List[@kernel.Constr] = {
    let realargsi : @list.List[@kernel.Constr] = if realnames.is_empty() {
      @list.List([])
    } else {
      @list.List(
        @engine.Vars::subst_of_rel_context_instance(
          arsign,
          const_info.cs_concl_realargs,
        ),
      )
    }
    match curname {
      Anonymous => realargsi
      Name(_) => realargsi.prepend(ci)
    }
  }
  let pred_substs = pred_substs.to_array()
  let kept = []
  for i, c in pred_substs {
    if !map_predicate(
        (k, c) => @engine.Vars::noccurn(sigma, k + i + 1, c),
        0,
        pb.pred,
        pb.tomatch,
      ) {
      kept.push(c)
    }
  }
  let pred_substs = kept
  let deps_in_rhs = dependencies_in_rhs(
    program_mode~,
    sigma,
    nargs,
    current,
    pb.tomatch,
    eqns,
  )
  let deps_in_rhs = deps_in_rhs.mapi((j, b) => {
    b ||
    pred_substs.iter().any(c => !@engine.Vars::noccurn(sigma, nargs - j, c))
  })
  let dep_sign = find_dependencies_signature(sigma, deps_in_rhs, typs2.rev())
  // Current context Gamma has the form Gamma1;cur:I(realargs);Gamma2. We go
  // from Gamma |- PI tms. pred to Gamma;x1..xn;curalias:I(x1..xn) |- PI
  // tms'. pred' where, in tms and pred, those realargs that are vars are
  // replaced by the corresponding xi and cur replaced by curalias
  let cirealargs = @list.List(const_info.cs_concl_realargs)
  // Do the specialization for terms to match
  let pars = realargs.prepend(current).to_array()
  let args = cirealargs.prepend(ci).to_array()
  if pars.length() != args.length() {
    raise @clib.InvalidArgument("List.fold_right2")
  }
  let mut tomatch = lift_tomatch_stack(const_info.cs_nargs, pb.tomatch)
  for i = pars.length() - 1; i >= 0; i = i - 1 {
    match @engine.kind(sigma, pars[i]) {
      Rel(j) =>
        tomatch = replace_tomatch(
          sigma,
          j + const_info.cs_nargs,
          args[i],
          tomatch,
        )
      _ => ()
    }
  }
  let pred_is_not_dep = noccur_predicate_between(
    sigma,
    1,
    realnames.length() + 1,
    pb.pred,
    tomatch,
  )
  let typs3 = cases_map2(
    (x : CasesTypedTm, deps : @list.List[Int32]) => {
      let (tm, (tmtyp, _), decl) = x
      let na = decl.name()
      let na : @kernel.Name = match (curname, na) {
        (Name(_), Anonymous) => curname
        (Name(_), Name(_)) => na
        (Anonymous, _) =>
          if deps.is_empty() && pred_is_not_dep {
            Anonymous
          } else {
            force_name(na)
          }
      }
      ((tm, tmtyp), deps, na)
    },
    typs2,
    dep_sign.rev(),
  )
  // Do the specialization for the predicate
  let pred = specialize_predicate(
    env,
    sigma,
    typs3,
    (realnames, curname),
    arsign,
    const_info,
    tomatch,
    pb.pred,
  )
  let currents = typs3.map(x => Pushed(false, x))
  let alias_ = match aliasname {
    Anonymous => NonDepAlias
    Name(_) => {
      let cur_alias = @kernel.lift(const_info.cs_nargs, current)
      let ind = @engine.mk_app_e(
        @engine.applist(
          @engine.mk_ind_u(const_info.cs_cstr.0.ind, const_info.cs_cstr.1),
          const_info.cs_params.map(c => @kernel.lift(const_info.cs_nargs, c)),
        ),
        const_info.cs_concl_realargs,
      )
      Alias(initial, (aliasname, cur_alias, (ci, ind)))
    }
  }
  let tomatch = currents.prepend(alias_).rev_concat(tomatch)
  let (sigma, submat) = adjust_impossible_cases(
    sigma, pb, pred, tomatch, submat,
  )
  if submat.is_empty() {
    raise_pattern_matching_error(
      env,
      @engine.EvarMap::empty(),
      NonExhaustive(complete_history(history)),
    )
  }
  let mat = submat.map(e => push_rels_eqn_with_names(sigma, typs_rc.decls, e))
  (sigma, typs_rc, { ..pb, env: extenv, tomatch, pred, history, mat, })
}

// Main compiling descent --------------------------------------------------------
//
// INVARIANT:
//   pb = { env, pred, tomatch, mat, ...}
//   tomatch = list of Pushed (c:T), Abstract (na:T), Alias (c:T) or
//   NonDepAlias
//   all terms and types in Pushed, Abstract and Alias are relative to env
//   enriched by the Abstract coming before

///|
/// The result of a compilation step: the used clauses (with their unused
/// catch-all variables), the evar map and the judgment.
type CasesCompileResult = (
  @list.List[(Int32?, @list.List[@lib.CAst[String]])],
  @engine.EvarMap,
  @kernel.Judgment,
)

///|
/// [compile ~program_mode sigma pb]
pub fn[A] compile(
  program_mode~ : Bool,
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
) -> (
  @list.List[(Int32?, @list.List[@lib.CAst[String]])],
  @engine.EvarMap,
  @kernel.Judgment,
) raise {
  cases_compile(program_mode, sigma, pb)
}

///|
fn[A] cases_compile(
  program_mode : Bool,
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
) -> CasesCompileResult raise {
  match pb.tomatch {
    More(Pushed(initial, cur), tail=rest) =>
      cases_match_current(
        program_mode,
        sigma,
        { ..pb, tomatch: rest, },
        initial,
        cur,
      )
    More(Alias(initial, x), tail=rest) =>
      cases_compile_alias(program_mode, initial, sigma, pb, x, rest)
    More(NonDepAlias, tail=rest) =>
      cases_compile_non_dep_alias(program_mode, sigma, pb, rest)
    More(Abstract(i, d), tail=rest) =>
      cases_compile_generalization(program_mode, sigma, pb, i, d, rest)
    Empty => build_leaf(sigma, pb)
  }
}

///|
/// Case splitting ([match_current]).
fn[A] cases_match_current(
  program_mode : Bool,
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  initial : Bool,
  tomatch : ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
) -> CasesCompileResult raise {
  let (sigma, tm) = adjust_tomatch_to_pattern(program_mode~, sigma, pb, tomatch)
  let (pb, tomatch) = adjust_predicate_from_tomatch(tomatch, tm, pb)
  let ((current, typ), deps, dep) = tomatch
  match typ {
    NotInd(_, typ) => {
      check_all_variables(pb.env.env(), sigma, typ, pb.mat)
      cases_compile_all_variables(program_mode, initial, tomatch, sigma, pb)
    }
    IsInd(_, IndType(indf, realargs) as indt, names) => {
      let env = pb.env.env()
      let (mind, _) = dest_ind_family(indf)
      let cstrs = get_constructors(env, indf)
      let arsign = get_arity(env, indf)
      let (eqns, onlydflt) = group_equations(pb, mind.0, cstrs, pb.mat)
      let no_cstr = cstrs.length() == 0
      if (!no_cstr || !pb.mat.is_empty()) && onlydflt {
        cases_compile_all_variables(program_mode, initial, tomatch, sigma, pb)
      } else {
        // We generalize over terms depending on current term to match
        let (pb, deps) = generalize_problem((names, dep), sigma, pb, deps)
        // We compile branches
        if eqns.length() != cstrs.length() {
          abort("Invalid_argument: Array.fold_left2_map")
        }
        let mut sigma = sigma
        let used = []
        let brvals = []
        for i in 0..<cstrs.length() {
          let (u, sigma2, j) = cases_compile_branch(
            program_mode,
            initial,
            current,
            realargs,
            (names, dep),
            deps,
            sigma,
            pb,
            arsign,
            eqns[i],
            cstrs[i],
          )
          sigma = sigma2
          used.push(u)
          brvals.push(j)
        }
        // We build the (elementary) case analysis
        let depstocheck = binding_vars_of_inductive(sigma, typ).prepend(current)
        let (brvals, tomatch, pred, inst) = postprocess_dependencies(
          sigma,
          depstocheck,
          brvals,
          pb.tomatch,
          pb.pred,
          deps,
          cstrs,
        )
        let brvals = brvals.map(b => @engine.it_mk_lambda_or_letin_e(b.1, b.0))
        let (pred, typ) = find_predicate(
          pb.env,
          sigma,
          pred,
          current,
          indt,
          (names, dep),
          tomatch,
        )
        let (sigma, rci) = check_allowed_sort(
          pb.env.env(),
          sigma,
          mind,
          current,
          pred,
        )
        let ci = make_case_info(pb.env.env(), mind.0, pb.casestyle)
        let pred = nf_betaiota(pb.env.env(), sigma, pred)
        let case = make_case_or_project(
          pb.env.env(),
          sigma,
          indt,
          ci,
          (pred, rci),
          current,
          brvals,
        )
        let (sigma, _) = type_of(pb.env.env(), sigma, pred)
        let used = @list.List(used).flatten()
        (
          used,
          sigma,
          {
            uj_val: @engine.applist(case, inst),
            uj_type: @engine.prod_applist(sigma, typ, inst.to_array()),
          },
        )
      }
    }
  }
}

///|
/// [shift_problem ((current, t), _, na) sigma pb]: the sub-problem when all
/// patterns are variables, [current] being an initially pushed term.
fn[A] cases_shift_problem(
  program_mode : Bool,
  tm : ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
) -> CasesCompileResult raise {
  let ((current, t), _, na) = tm
  let ty = type_of_tomatch(t)
  let tomatch = lift_tomatch_stack(1, pb.tomatch)
  let pred = specialize_predicate_var(
    current,
    t,
    na,
    pb.env.env(),
    pb.tomatch,
    pb.pred,
  )
  let env = match na {
    Anonymous => pb.env
    Name(id) => pb.env.hide_variable(id)
  }
  let pb = {
    ..pb,
    env: env.push_rel(sigma, LocalDef(cases_annot(na, Relevant), current, ty)).1,
    tomatch,
    pred: lift_predicate(1, pred, tomatch),
    history: pop_history(pb.history),
    mat: pb.mat.map(e => push_current_pattern(sigma, (current, ty), e)),
  }
  let (used, sigma, j) = cases_compile(program_mode, sigma, pb)
  (
    used,
    sigma,
    {
      uj_val: @kernel.subst1(current, j.uj_val),
      uj_type: @kernel.subst1(current, j.uj_type),
    },
  )
}

///|
/// [pop_problem ((current, t), _, na) sigma pb]: the sub-problem when all
/// patterns are variables, non-initial case.
fn[A] cases_pop_problem(
  program_mode : Bool,
  tm : ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
) -> CasesCompileResult raise {
  let ((current, t), _, na) = tm
  let pred = specialize_predicate_var(
    current,
    t,
    na,
    pb.env.env(),
    pb.tomatch,
    pb.pred,
  )
  let pb = {
    ..pb,
    pred,
    history: pop_history(pb.history),
    mat: pb.mat.map(push_noalias_current_pattern),
  }
  cases_compile(program_mode, sigma, pb)
}

///|
/// [compile_all_variables initial cur sigma pb]
fn[A] cases_compile_all_variables(
  program_mode : Bool,
  initial : Bool,
  cur : ((@kernel.Constr, TomatchType), @list.List[Int32], @kernel.Name),
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
) -> CasesCompileResult raise {
  if initial {
    cases_shift_problem(program_mode, cur, sigma, pb)
  } else {
    cases_pop_problem(program_mode, cur, sigma, pb)
  }
}

///|
/// [compile_branch initial current realargs names deps sigma pb arsign eqns
/// cstr]
fn[A] cases_compile_branch(
  program_mode : Bool,
  initial : Bool,
  current : @kernel.Constr,
  realargs : @list.List[@kernel.Constr],
  names : (@list.List[@kernel.Name], @kernel.Name),
  deps : @list.List[Int32],
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  arsign : @kernel.RelContext,
  eqns : @list.List[(@list.List[CasesPattern], @kernel.Name, Equation[A])],
  cstr : ConstructorSummary,
) -> (
  @list.List[(Int32?, @list.List[@lib.CAst[String]])],
  @engine.EvarMap,
  (@kernel.RelContext, @kernel.Constr),
) raise {
  let (sigma, sign, pb) = build_branch(
    program_mode~,
    initial,
    current,
    realargs,
    deps,
    names,
    sigma,
    pb,
    arsign,
    eqns,
    cstr,
  )
  let (used, sigma, j) = cases_compile(program_mode, sigma, pb)
  (used, sigma, (sign, j.uj_val))
}

///|
/// [compile_generalization sigma pb i d rest]: abstract over a declaration
/// before continuing splitting.
fn[A] cases_compile_generalization(
  program_mode : Bool,
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  i : Int32,
  d : @kernel.RelDecl,
  rest : @list.List[TomatchStatus],
) -> CasesCompileResult raise {
  let pb = {
    ..pb,
    env: pb.env.push_rel(sigma, d).1,
    tomatch: rest,
    mat: pb.mat.map(e => push_generalized_decl_eqn(sigma, i, d, e)),
  }
  let (used, sigma, j) = cases_compile(program_mode, sigma, pb)
  (
    used,
    sigma,
    {
      uj_val: @engine.mk_lambda_or_letin(d, j.uj_val),
      uj_type: @engine.mk_prod_wo_letin(d, j.uj_type),
    },
  )
}

///|
/// [compile_alias initial sigma pb (na, orig, (expanded, expanded_typ))
/// rest]: [initial] tells whether the alias has been introduced by a
/// toplevel branch.
fn[A] cases_compile_alias(
  program_mode : Bool,
  initial : Bool,
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  x : (@kernel.Name, @kernel.Constr, (@kernel.Constr, @kernel.Constr)),
  rest : @list.List[TomatchStatus],
) -> CasesCompileResult raise {
  let (na, orig, (expanded, expanded_typ)) = x
  let f = (c : @kernel.Constr, t : @kernel.Constr) => {
    let r = relevance_of_type(pb.env.env(), sigma, t)
    let alias_ : @kernel.RelDecl = LocalDef(cases_annot(na, r), c, t)
    let pb = {
      ..pb,
      env: pb.env.push_rel(sigma, alias_).1,
      tomatch: lift_tomatch_stack(1, rest),
      pred: lift_predicate(1, pb.pred, pb.tomatch),
      history: pop_history_pattern(pb.history),
      mat: pb.mat.map(e => push_alias_eqn(sigma, alias_, e)),
    }
    let (used, sigma, j) = cases_compile(program_mode, sigma, pb)
    let uj_val = if @engine.is_rel(sigma, c) ||
      @engine.is_var(sigma, c) ||
      @engine.count_occurrences(sigma, @engine.mk_rel(1), j.uj_val) <= 1 {
      @kernel.subst1(c, j.uj_val)
    } else {
      @engine.mk_letin(cases_annot(na, r), c, t, j.uj_val)
    }
    (used, sigma, @kernel.make_judge(uj_val, @kernel.subst1(c, j.uj_type)))
  }
  // spiwack: when an alias appears on a deep branch, its non-expanded form
  // is automatically a variable of the same name. We avoid introducing
  // such superfluous aliases so that refines are elegant.
  let just_pop = (sigma : @engine.EvarMap) => {
    let pb = {
      ..pb,
      tomatch: rest,
      history: pop_history_pattern(pb.history),
      mat: pb.mat.map(drop_alias_eqn),
    }
    cases_compile(program_mode, sigma, pb)
  }
  // If the "match" was originally over a variable, as in "match x with O =>
  // true | n => n end", we give preference to non-expansion in the default
  // clause (i.e. "match x with O => true | n => n end" rather than "match x
  // with O => true | S p => S p end"); computationally, this avoids
  // reallocating constructors in cbv evaluation; the drawback is that it
  // might duplicate the instances of the term to match when the
  // corresponding variable is substituted by a non-evaluated expression
  if !program_mode &&
    (@engine.is_rel(sigma, orig) || @engine.is_var(sigma, orig)) {
    // Try to compile first using non expanded alias
    try {
      if initial {
        f(orig, get_type_of(pb.env.env(), sigma, orig))
      } else {
        just_pop(sigma)
      }
    } catch {
      e if precatchable_exception(e) =>
        // Try then to compile using expanded alias. Could be needed in case
        // of dependent return clause
        f(expanded, expanded_typ)
      e => raise e
    }
  } else {
    // Try to compile first using expanded alias
    f(expanded, expanded_typ) catch {
      e if precatchable_exception(e) =>
        // Try then to compile using non expanded alias. Could be needed in
        // case of a recursive call which requires to be on a variable for
        // size reasons
        if initial {
          f(orig, get_type_of(pb.env.env(), sigma, orig))
        } else {
          just_pop(sigma)
        }
      e => raise e
    }
  }
}

///|
/// [compile_non_dep_alias sigma pb rest]: remember that a non-trivial
/// pattern has been consumed.
fn[A] cases_compile_non_dep_alias(
  program_mode : Bool,
  sigma : @engine.EvarMap,
  pb : PatternMatchingProblem[A],
  rest : @list.List[TomatchStatus],
) -> CasesCompileResult raise {
  let pb = {
    ..pb,
    tomatch: rest,
    history: pop_history_pattern(pb.history),
    mat: pb.mat.map(drop_alias_eqn),
  }
  cases_compile(program_mode, sigma, pb)
}

// Preparation of the pattern-matching problem ---------------------------------------

///|
/// [matx_of_eqns env eqns]: the matrix of equations.
fn matx_of_eqns(
  env : GlobEnv,
  eqns : @list.List[CasesClause],
) -> @list.List[Equation[GlobConstr]] {
  eqns.mapi((i, clause) => {
    let (ids, initial_lpat, initial_rhs) = clause.v
    let mut avoid = env.env().named_context_val().ids()
    for id in ids {
      avoid = avoid.insert(id)
    }
    let rhs : Rhs[GlobConstr] = {
      rhs_env: env,
      rhs_vars: free_glob_vars(initial_rhs),
      avoid_ids: avoid,
      it: Some(initial_rhs),
    }
    {
      patterns: initial_lpat,
      alias_stack: @list.List([]),
      eqn_loc: clause.loc,
      orig: Some(i),
      catch_all_vars: @list.List([]),
      rhs,
    }
  })
}

// Building an inversion predicate ------------------------------------------------
// (see the comment "Building an inversion predicate" in cases.ml)

///|
/// [adjust_to_extended_env_and_remove_deps env extenv sigma subst t]
fn adjust_to_extended_env_and_remove_deps(
  env : GlobEnv,
  extenv : GlobEnv,
  sigma : @engine.EvarMap,
  subst : @list.List[(String, @kernel.Constr)],
  t : @kernel.Constr,
) -> (@list.List[(Int32, @kernel.Constr, @kernel.Constr)], @kernel.Constr) raise {
  let n = env.env().rel_context().length()
  let n2 = extenv.env().rel_context().length()
  // We first remove the bindings that are dependently typed (they are
  // difficult to manage and it is not sure these are so useful in
  // practice)
  let map = (xu : (String, @kernel.Constr)) => {
    let (x, u) = xu
    // d1 ... dn dn+1 ... dn'-p+1 ... dn'
    // \--env-/          (= x:ty)
    // \--------------extenv------------/
    let (p, _, _) = @engine.lookup_rel_id(x, extenv.env().rel_context())
    fn traverse_local_defs(p : Int32) -> Int32 raise {
      match extenv.env().lookup_rel(p) {
        LocalDef(_, c, _) => {
          if !@engine.is_rel(sigma, c) {
            abort(
              "Assert_failure: Cases.adjust_to_extended_env_and_remove_deps",
            )
          }
          traverse_local_defs(p + @engine.dest_rel(sigma, c))
        }
        LocalAssum(_) => p
      }
    }

    let p = traverse_local_defs(p)
    let u = @kernel.lift(n2 - n, u)
    // pedrot: does this really happen to raise [Failure _]?
    Some((p, u, expand_vars_in_term(extenv.env(), sigma, u)))
  }
  let subst0 = subst.filter_map(map)
  let t0 = @kernel.lift(n2 - n, t)
  (subst0, t0)
}

///|
/// [push_binder sigma d (k, env, subst)]
fn push_binder(
  sigma : @engine.EvarMap,
  d : @kernel.RelDecl,
  x : (Int32, GlobEnv, @list.List[(Int32, @kernel.Constr, @kernel.Constr)]),
) -> (Int32, GlobEnv, @list.List[(Int32, @kernel.Constr, @kernel.Constr)]) raise {
  let (k, env, subst) = x
  (
    k + 1,
    env.push_rel(sigma, d).1,
    subst.map(t => (t.0, @kernel.lift(1, t.1), t.2)),
  )
}

///|
/// [list_assoc_in_triple x l]; [None] stands for [Not_found].
fn list_assoc_in_triple(
  x : Int32,
  l : @list.List[(Int32, @kernel.Constr, @kernel.Constr)],
) -> @kernel.Constr? {
  for t in l {
    if t.0 == x {
      return Some(t.1)
    }
  }
  None
}

///|
/// [abstract_tycon ?loc env sigma subst tycon extenv t]
fn abstract_tycon(
  loc : @lib.Loc?,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  subst : @list.List[(String, @kernel.Constr)],
  extenv : GlobEnv,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let t = nf_betaiota(env.env(), sigma, t) // it helps in some cases to remove K-redex
  let src : (@lib.Loc?, @engine.EvarKind) = match @engine.kind(sigma, t) {
    Evar(evk, _) => (loc, SubEvar(None, evk))
    _ => (loc, CasesType(true))
  }
  let (subst0, t0) = adjust_to_extended_env_and_remove_deps(
    env, extenv, sigma, subst, t,
  )
  // We traverse the type T of the original problem Xi looking for subterms
  // that match the non-constructor part of the constraints (this part is in
  // subst); these subterms are the "good" subterms and we replace them by
  // an evar that may depend (and only depend) on the corresponding
  // convertible subterms of the substitution
  let evdref : Ref[@engine.EvarMap] = Ref(sigma)
  fn aux(
    x : (Int32, GlobEnv, @list.List[(Int32, @kernel.Constr, @kernel.Constr)]),
    t : @kernel.Constr,
  ) -> @kernel.Constr raise {
    // Use a reference because the [map_constr_with_full_binders] does not
    // allow threading a state.
    let sigma = evdref.val
    let (k, env, subst) = x
    let genv = env.env()
    match @engine.kind(sigma, t) {
      Rel(n) if genv.lookup_rel(n) is LocalDef(_) => return t
      Evar(evk, evargs) => {
        let ty = get_type_of(genv, sigma, t)
        let (sigma, ty) = refresh_universes(Some(false), genv, sigma, ty)
        let inst = []
        let nrel = genv.rel_context().length()
        for i in 1..<=nrel {
          inst.push(
            match list_assoc_in_triple(i, subst0) {
              Some(c) => c
              None => @engine.mk_rel(i)
            },
          )
        }
        let (sigma, ev2) = @engine.new_evar(
          src~,
          typeclass_candidate=false,
          genv,
          sigma,
          ty,
        )
        let flags = default_flags_of(@kernel.transparent_state_full)
        match
          solve_simple_eqn(
            evar_unify,
            flags,
            genv,
            sigma,
            (None, (evk, evargs), @kernel.substl(inst, ev2)),
          ) {
          Success(evd) => evdref.val = evd
          UnifFailure(_) =>
            evdref.val = sigma.add_conv_pb(
              (CONV, genv, @kernel.substl(inst, ev2), t),
            )
        }
        return ev2
      }
      _ => ()
    }
    let good = subst.filter(s => is_conv_leq(genv, sigma, t, s.1))
    match good {
      Empty =>
        @engine.map_constr_with_full_binders(
          genv,
          sigma,
          (d, x) => push_binder(sigma, d, x),
          aux,
          x,
          t,
        )
      More((_, _, u), tail=_) => {
        // u is in extenv
        let vl = good.map(s => s.0)
        let ty = {
          let ty = get_type_of(genv, sigma, t)
          let (sigma, res) = refresh_universes(
            Some(false),
            genv,
            evdref.val,
            ty,
          )
          evdref.val = sigma
          res
        }
        let dummy_subst = Array::make(k, @engine.mk_sort(Prop))
        let ty = @kernel.substl(dummy_subst, aux(x, ty))
        let sigma = evdref.val
        let depvl = @engine.free_rels(sigma, ty)
        let ext = extenv.env()
        let inst = []
        for i in 1..<=ext.rel_context().length() {
          inst.push(if cases_int_mem(i, vl) { u } else { @engine.mk_rel(i) })
        }
        let rel_filter = inst.map(a => {
          match @engine.kind(sigma, a) {
            Rel(n) => !@engine.Vars::noccurn(sigma, n, u) || depvl.contains(n)
            _ => true
          }
        })
        let named_filter = ext
          .named_context()
          .map(d => @engine.local_occur_var(sigma, d.id(), u))
          .to_array()
        let filter = @engine.Filter::make([..rel_filter, ..named_filter])
        let candidates = vl
          .map(i => @engine.mk_rel(i))
          .prepend(u)
          .rev()
          .to_array()
        let (sigma, ev) = @engine.new_evar(
          ext,
          src~,
          filter~,
          candidates~,
          typeclass_candidate=false,
          sigma,
          ty,
        )
        evdref.val = sigma
        @kernel.lift(k, ev)
      }
    }
  }

  let ans = aux((0, extenv, subst0), t0)
  (evdref.val, ans)
}

///|
/// [build_tycon ?loc env tycon_env s subst tycon extenv sigma t]
fn build_tycon(
  loc : @lib.Loc?,
  env : GlobEnv,
  tycon_env : GlobEnv,
  s : @kernel.Sort,
  subst : @list.List[(String, @kernel.Constr)],
  extenv : GlobEnv,
  sigma : @engine.EvarMap,
  t : @kernel.Constr?,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let s = @engine.mk_sort(s)
  match t {
    None => {
      // This is the situation we are building a return predicate and we
      // are in an impossible branch
      let n = env.env().rel_context().length()
      let n2 = tycon_env.env().rel_context().length()
      let src = (loc, @engine.EvarKind::ImpossibleCase)
      let (sigma, impossible_case_type) = @engine.new_evar(
        env.env().reset_context(),
        sigma,
        src~,
        typeclass_candidate=false,
        s,
      )
      (
        sigma,
        { uj_val: @kernel.lift(n2 - n, impossible_case_type), uj_type: s, },
      )
    }
    Some(t) => {
      let (sigma, t) = abstract_tycon(loc, tycon_env, sigma, subst, extenv, t)
      let (sigma, tt) = type_of(extenv.env(), sigma, t)
      let sigma = unify_leq_delay(env.env(), sigma, tt, s) catch {
        UnableToUnify(_) => abort("Anomaly: Build_tycon: should be a type.")
        e => raise e
      }
      (sigma, { uj_val: t, uj_type: tt, })
    }
  }
}

///|
/// [build_inversion_problem ~program_mode loc env sigma tms t]: builds a
/// return predicate for a multiple pattern-matching problem on [tms] with
/// return type [t], itself made by an auxiliary pattern-matching problem.
fn build_inversion_problem(
  program_mode~ : Bool,
  loc : @lib.Loc?,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  tms : @list.List[(@kernel.Constr, TomatchType)],
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let genv = env.env()
  let make_patvar = (
    t : @kernel.Constr,
    acc : (@list.List[(String, @kernel.Constr)], @sorted_set.SortedSet[String]),
  ) => {
    let (subst, avoid) = acc
    let id = @engine.next_name_away(
      @engine.named_hd(genv, sigma, t, Anonymous),
      avoid,
    )
    (
      @lib.DAst::make(PatVar(Name(id))),
      (subst.prepend((id, t)), avoid.insert(id)),
    )
  }
  fn reveal_pattern(
    t : @kernel.Constr,
    acc : (@list.List[(String, @kernel.Constr)], @sorted_set.SortedSet[String]),
  ) -> (
    CasesPattern,
    (@list.List[(String, @kernel.Constr)], @sorted_set.SortedSet[String]),
  ) raise {
    match @engine.kind(sigma, whd_all(genv, sigma, t)) {
      Construct(cstr, _) =>
        (@lib.DAst::make(PatCstr(cstr, @list.List([]), Anonymous)), acc)
      App(f, v) if @engine.is_construct(sigma, f) => {
        guard @engine.kind(sigma, f) is Construct(cstr, _) else {
          abort("Assert_failure: destConstruct")
        }
        let n = constructor_nrealargs(genv, cstr)
        let l = v[v.length() - n:].to_owned()
        // [List.fold_right_map reveal_pattern l acc]
        let mut acc = acc
        let out = Array::make(l.length(), @lib.DAst::make(PatVar(Anonymous)))
        for i = l.length() - 1; i >= 0; i = i - 1 {
          let (p, acc2) = reveal_pattern(l[i], acc)
          out[i] = p
          acc = acc2
        }
        (@lib.DAst::make(PatCstr(cstr, @list.List(out), Anonymous)), acc)
      }
      _ => make_patvar(t, acc)
    }
  }

  fn aux(
    n : Int32,
    env : GlobEnv,
    acc_sign : @list.List[@kernel.RelDecl],
    tms : @list.List[(@kernel.Constr, TomatchType)],
    acc : (@list.List[(String, @kernel.Constr)], @sorted_set.SortedSet[String]),
  ) -> (
    @list.List[CasesPattern],
    @list.List[@kernel.RelDecl],
    (@list.List[(String, @kernel.Constr)], @sorted_set.SortedSet[String]),
  ) raise {
    match tms {
      Empty => (@list.List([]), acc_sign, acc)
      More((t, IsInd(_, IndType(indf, realargs), _)), tail=tms) => {
        // [List.fold_right_map reveal_pattern realargs acc]
        let ra = realargs.to_array()
        let pats = Array::make(ra.length(), @lib.DAst::make(PatVar(Anonymous)))
        let mut acc = acc
        for i = ra.length() - 1; i >= 0; i = i - 1 {
          let (p, acc2) = reveal_pattern(ra[i], acc)
          pats[i] = p
          acc = acc2
        }
        let (pat, acc) = make_patvar(t, acc)
        let indf2 = lift_inductive_family(n, indf)
        let sign = make_arity_signature(env.env(), sigma, true, indf2)
        let patl = @list.List(pats).rev().prepend(pat)
        let (patl, sign) = recover_and_adjust_alias_names(patl, sign.decls)
        let p = patl.length()
        let (_, env2) = env.push_rel_context(sigma, cases_rc(sign))
        let (patl2, acc_sign, acc) = aux(
          n + p,
          env2,
          sign.concat(acc_sign),
          tms,
          acc,
        )
        (patl.rev_concat(patl2), acc_sign, acc)
      }
      More((t, NotInd(_, typ)), tail=tms) => {
        let (pat, acc) = make_patvar(t, acc)
        let typ = @kernel.lift(n, typ)
        let d : @kernel.RelDecl = LocalAssum(
          cases_annot(alias_of_pat(pat), Relevant),
          typ,
        )
        let (patl, acc_sign, acc) = aux(
          n + 1,
          env.push_rel(sigma, d).1,
          acc_sign.prepend(d),
          tms,
          acc,
        )
        (patl.prepend(pat), acc_sign, acc)
      }
    }
  }

  let avoid0 = env.vars_of_env()
  // [patl] is a list of patterns revealing the substructure of constructors
  // present in the constraints on the type of the multiple terms t1..tn
  // that are matched in the original problem; [subst] is the substitution
  // of the free pattern variables in [patl] that returns the
  // non-constructor parts of the constraints.
  let (patl, sign, (subst, avoid)) = aux(
    0,
    env,
    @list.List([]),
    tms,
    (@list.List([]), avoid0),
  )
  let n = sign.length()
  let decls = sign.mapi((i, d) => {
    (@engine.mk_rel(i + 1), cases_map_constr(c => @kernel.lift(i + 1, c), d))
  })
  let (_, pb_env) = env.push_rel_context(sigma, cases_rc(sign))
  let decls = decls.map(cd => {
    (cd.0, extract_inductive_data(pb_env.env(), sigma, cd.1), cd.1)
  })
  let decls = decls.rev()
  let dep_sign = find_dependencies_signature(
    sigma,
    @list.List::repeat(n, true),
    decls,
  )
  let sub_tms = cases_map2(
    (deps : @list.List[Int32], x : CasesTypedTm) => {
      let (tm, (tmtyp, _), decl) = x
      let na = if deps.is_empty() {
        @kernel.Name::Anonymous
      } else {
        force_name(decl.name())
      }
      Pushed(true, ((tm, tmtyp), deps, na))
    },
    dep_sign,
    decls,
  )
  let subst = subst.map(x => (x.0, @kernel.lift(n, x.1)))
  // [main_eqn] is the main clause of the auxiliary pattern-matching that
  // serves as skeleton for the return type
  let main_eqn : Equation[@kernel.Constr] = {
    patterns: patl,
    alias_stack: @list.List([]),
    eqn_loc: None,
    orig: None,
    catch_all_vars: @list.List([]),
    rhs: {
      rhs_env: pb_env,
      // we assume all vars are used; in practice we discard dependent vars
      // so that the field rhs_vars is normally not used
      rhs_vars: subst.fold(init=@sorted_set.SortedSet::empty(), (acc, x) => {
        acc.insert(x.0)
      }),
      avoid_ids: avoid,
      it: Some(@kernel.lift(n, t)),
    },
  }
  // [catch_all] is a catch-all default clause of the auxiliary
  // pattern-matching, if needed
  let catch_all_eqn : @list.List[Equation[@kernel.Constr]] = if patl.all(p => {
      irrefutable(genv, p)
    }) {
    // No need for a catch all clause
    @list.List([])
  } else {
    @list.List::singleton({
      patterns: patl.map(_ => @lib.DAst::make(PatVar(Anonymous))),
      alias_stack: @list.List([]),
      eqn_loc: None,
      orig: None,
      catch_all_vars: @list.List([]),
      rhs: {
        rhs_env: pb_env,
        rhs_vars: @sorted_set.SortedSet::empty(),
        avoid_ids: avoid0,
        it: None,
      },
    })
  }
  // [pb] is the auxiliary pattern-matching serving as skeleton for the
  // return type of the original problem Xi
  let s = get_sort_of(genv, sigma, t)
  let (sigma, s) = match s {
    // To anticipate a possible restriction on an elimination from SProp,
    // Prop or (impredicative) Set we preserve the sort of the main branch,
    // knowing that the default impossible case shall always be coercible
    // to one of those
    SProp | Prop | Set => (sigma, s)
    // If the sort has algebraic universes, we cannot use this sort a type
    // constraint for the impossible case
    Type(_) | GSort(_) | VSort(_) => {
      let (sigma, s2) = sigma.new_sort_variable(@engine.univ_flexible)
      let sigma = sigma.set_leq_sort(s, s2)
      (sigma, s2)
    }
  }
  let pb : PatternMatchingProblem[@kernel.Constr] = {
    env: pb_env,
    pred: @engine.mk_sort(s),
    tomatch: sub_tms,
    history: start_history(n),
    mat: catch_all_eqn.prepend(main_eqn),
    caseloc: loc,
    casestyle: MatchStyle,
    typing_function: (_tycon, extenv, sigma, t) => {
      build_tycon(loc, env, pb_env, s, subst, extenv, sigma, t)
    },
  }
  let (_, sigma, j) = cases_compile(program_mode, sigma, pb)
  (sigma, j.uj_val)
}

///|
/// [build_initial_predicate arsign pred]: [pred] is assumed to be in the
/// context built from all realargs and terms to match.
fn build_initial_predicate(
  arsign : @list.List[@list.List[@kernel.RelDecl]],
  pred : @kernel.Constr,
) -> (@list.List[(@kernel.Name, @list.List[@kernel.Name])], @kernel.Constr) {
  let mut tmnames = @list.List([])
  for sign in arsign.rev() {
    match sign {
      More(decl, tail=realdecls) => {
        let na = decl.name()
        let realnames = realdecls.map(d => d.name())
        tmnames = tmnames.prepend((force_name(na), realnames))
      }
      Empty => abort("Assert_failure: Cases.build_initial_predicate")
    }
  }
  (tmnames.rev(), pred)
}

///|
/// [extract_arity_signature ?dolift env0 tomatchl tmsign]
fn extract_arity_signature(
  dolift~ : Bool = true,
  env0 : @kernel.Env,
  tomatchl : @list.List[(@kernel.Constr, TomatchType)],
  tmsign : @list.List[TomatchTuple],
) -> @list.List[@list.List[@kernel.RelDecl]] raise {
  let lift = (n : Int32, t : @kernel.Constr) => {
    if dolift {
      @kernel.lift(n, t)
    } else {
      t
    }
  }
  let get_one_sign = (n : Int32, tm : TomatchType, x : PredicatePattern) => {
    let (na, t) = x
    match tm {
      NotInd(bo, typ) =>
        match t {
          None => {
            let r : @kernel.Relevance = Relevant // TODO relevance
            let sign : @kernel.RelDecl = match bo {
              None => LocalAssum(cases_annot(na, r), lift(n, typ))
              Some(b) => LocalDef(cases_annot(na, r), lift(n, b), lift(n, typ))
            }
            @list.List::singleton(sign)
          }
          Some({ loc, .. }) =>
            @lib.user_err(
              loc?,
              @lib.str(
                "Unexpected type annotation for a term of non inductive type.",
              ),
            )
        }
      IsInd(_, IndType(indf, _), _) => {
        let indf2 = if dolift { lift_inductive_family(n, indf) } else { indf }
        let ((ind, _) as indu, _) = dest_ind_family(indf2)
        let nrealargs_ctxt = inductive_nrealdecls(env0, ind)
        let arsign = get_arity(env0, indf2)
        let realnal = match t {
          Some({ loc, v: (ind2, realnal), }) => {
            if ind != ind2 {
              @lib.user_err(loc?, @lib.str("Wrong inductive type."))
            }
            if nrealargs_ctxt != realnal.length() {
              abort("Anomaly: Ill-formed 'in' clause in cases.")
            }
            realnal.rev()
          }
          None => @list.List::repeat(nrealargs_ctxt, Anonymous)
        }
        let r = relevance_of_inductive(env0, indu)
        let t = build_dependent_inductive(env0, indf2)
        cases_map2(cases_set_name, realnal, arsign.decls).prepend(
          LocalAssum(cases_annot(na, r), t),
        )
      }
    }
  }
  let a1 = tomatchl.to_array()
  let a2 = tmsign.to_array()
  if a1.length() != a2.length() {
    abort("Assert_failure: Cases.extract_arity_signature")
  }
  let out = []
  let mut n = 0
  for i in 0..<a1.length() {
    let l = get_one_sign(n, a1[i].1, a2[i].1)
    out.push(l)
    n = n + l.length()
  }
  @list.List(out).rev()
}

///|
/// [inh_conv_coerce_to_tycon ?loc ~program_mode env sigma j tycon] (the
/// [Cases] version)
fn cases_inh_conv_coerce_to_tycon(
  loc : @lib.Loc?,
  program_mode~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
  tycon : TypeConstraint,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  match tycon {
    Some(p) => {
      let (evd, v, _trace) = inh_conv_coerce_to(
        loc?,
        program_mode~,
        resolve_tc=true,
        env,
        sigma,
        flags=default_flags_of(@kernel.transparent_state_full),
        j,
        p,
      )
      (evd, v)
    }
    None => (sigma, j)
  }
}

///|
/// [add_subst sigma c len (rel_subst, var_subst)]
fn add_subst(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  len : Int32,
  subst : (@list.List[(Int32, Int32)], @list.List[(String, Int32)]),
) -> (@list.List[(Int32, Int32)], @list.List[(String, Int32)]) {
  let (rel_subst, var_subst) = subst
  match @engine.kind(sigma, c) {
    Rel(n) => (rel_subst.prepend((n, len)), var_subst)
    Var(id) => (rel_subst, var_subst.prepend((id, len)))
    _ => abort("Assert_failure: Cases.add_subst")
  }
}

///|
/// [dependent_rel_or_var sigma tm c]
fn dependent_rel_or_var(
  sigma : @engine.EvarMap,
  tm : @kernel.Constr,
  c : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, tm) {
    Rel(n) => !@engine.Vars::noccurn(sigma, n, c)
    Var(id) => @engine.local_occur_var(sigma, id, c)
    _ => abort("Assert_failure: Cases.dependent_rel_or_var")
  }
}

///|
/// [prepare_predicate_from_arsign_tycon ~program_mode env sigma loc tomatchs
/// arsign c]: put the tycon inside the arity signature, possibly
/// discovering dependencies.
fn prepare_predicate_from_arsign_tycon(
  env : GlobEnv,
  sigma : @engine.EvarMap,
  tomatchs : @list.List[(@kernel.Constr, TomatchType)],
  arsign : @list.List[@list.List[@kernel.RelDecl]],
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, @list.List[@kernel.RelContext])? raise {
  let nar = arsign.fold(init=0, (n, sign) => cases_rc(sign).nhyps() + n)
  let tma = tomatchs.rev().to_array()
  let asa = arsign.to_array()
  if tma.length() != asa.length() {
    raise @clib.InvalidArgument("List.fold_right2")
  }
  let mut subst : (@list.List[(Int32, Int32)], @list.List[(String, Int32)]) = (
    @list.List([]),
    @list.List([]),
  )
  let mut len = nar
  for i = tma.length() - 1; i >= 0; i = i - 1 {
    let (tm, tmtype) = tma[i]
    let signlen = cases_rc(asa[i]).nhyps()
    match @engine.kind(sigma, tm) {
      Rel(_) | Var(_) if signlen == 1 && dependent_rel_or_var(sigma, tm, c) => {
        // The term to match is not of a dependent type itself
        subst = add_subst(sigma, tm, len, subst)
        len = len - signlen
      }
      Rel(_) | Var(_) if signlen > 1 =>
        // The term is of a dependent type, maybe some variable in its type
        // appears in the tycon.
        match tmtype {
          NotInd(_) => len = len - signlen
          IsInd(_, IndType(_, realargs), _) => {
            for arg in realargs {
              match @engine.kind(sigma, arg) {
                Rel(_) | Var(_) if dependent_rel_or_var(sigma, arg, c) => {
                  subst = add_subst(sigma, arg, len, subst)
                  len = len - 1
                }
                _ => len = len - 1
              }
            }
            if dependent_rel_or_var(sigma, tm, c) &&
              realargs.all(c => {
                @engine.is_rel(sigma, c) || @engine.is_var(sigma, c)
              }) {
              subst = add_subst(sigma, tm, len, subst)
            }
            len = len - 1
          }
        }
      _ => len = len - signlen
    }
  }
  let (rel_subst, var_subst) = subst
  fn predicate(lift : Int32, c : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(sigma, c) {
      Rel(n) if n > lift =>
        match rel_subst.lookup(n - lift) {
          // Make the predicate dependent on the matched variable
          Some(idx) => @engine.mk_rel(idx + lift)
          // A variable that is not matched, lift over the arsign
          None => @engine.mk_rel(n + nar)
        }
      Var(id) =>
        match var_subst.lookup(id) {
          // Make the predicate dependent on the matched variable
          Some(idx) => @engine.mk_rel(idx + lift)
          // A variable that is not matched
          None => c
        }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(tv, c => @engine.kind(sigma, c), _ => true, c => {
          predicate(lift, c)
        })
      _ => @engine.map_with_binders_e(sigma, k => k + 1, predicate, lift, c)
    }
  }

  if len != 0 {
    abort("Assert_failure: Cases.prepare_predicate_from_arsign_tycon")
  }
  let p = predicate(0, c)
  // [List.fold_right_map (push_rel_context sigma) arsign env]
  let out = Array::make(asa.length(), cases_rc(@list.List([])))
  let mut env2 = env
  for i = asa.length() - 1; i >= 0; i = i - 1 {
    let (ctx, e) = env2.push_rel_context(sigma, cases_rc(asa[i]))
    out[i] = ctx
    env2 = e
  }
  try {
    let sigma2 = type_of(env2.env(), sigma, p).0
    Some((sigma2, p, @list.List(out)))
  } catch {
    e if precatchable_exception(e) => None
    e => raise e
  }
}

///|
/// [expected_elimination_sorts env sigma tomatchl]
fn expected_elimination_sorts(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tomatchl : @list.List[(@kernel.Constr, TomatchType)],
) -> @list.List[@kernel.Squash] {
  tomatchl.filter_map(x => {
    match x.1 {
      NotInd(_) => None
      IsInd(_, IndType(indf, _), _) => {
        let ((ind, u), _) = dest_ind_family(indf)
        is_squashed(sigma, @kernel.lookup_mind_specif(env, ind), u)
      }
    }
  })
}

///|
/// [prepare_predicate ?loc ~program_mode typing_fun env sigma tomatchs arsign
/// tycon pred]: builds the predicate. If the predicate is dependent, its
/// context is made of 1+nrealargs assumptions for each matched term in an
/// inductive type and 1 assumption for each term not _syntactically_ in an
/// inductive type. Each matched term is independently considered dependent
/// or not.
pub fn prepare_predicate(
  loc? : @lib.Loc,
  program_mode~ : Bool,
  typing_fun : (TypeConstraint, GlobEnv, @engine.EvarMap, GlobConstr) -> (
    @engine.EvarMap,
    @kernel.Judgment,
  ) raise,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  tomatchs : @list.List[(@kernel.Constr, TomatchType)],
  arsign : @list.List[@kernel.RelContext],
  tycon : @kernel.Constr?,
  pred : GlobConstr?,
) -> @list.List[
  (
    @engine.EvarMap,
    @list.List[(@kernel.Name, @list.List[@kernel.Name])],
    @kernel.Constr,
  ),
] raise {
  let arsign = arsign.map(c => c.decls)
  let refresh_tycon = (sigma : @engine.EvarMap, t : @kernel.Constr) => {
    // If we put the typing constraint in the term, it has to be refreshed
    // to preserve the invariant that no algebraic universe can appear in
    // the term.
    refresh_universes(
      status=@engine.univ_flexible,
      onlyalg=true,
      Some(true),
      env.env(),
      sigma,
      t,
    )
  }
  let preds : @list.List[
    (@engine.EvarMap, @kernel.Constr, @list.List[@kernel.RelContext]),
  ] = match pred {
    // No return clause
    None => {
      let (sigma, t) = match tycon {
        Some(t) => refresh_tycon(sigma, t)
        None => {
          // No type constraint: we first create a generic evar type
          // constraint
          let src = (loc, @engine.EvarKind::CasesType(false))
          let (sigma, (t, _)) = @engine.new_type_evar(
            env.env(),
            sigma,
            @engine.univ_flexible,
            src~,
          )
          (sigma, t)
        }
      }
      // First strategy: we build an "inversion" predicate, also replacing
      // the dependencies with existential variables
      let (sigma1, pred1) = build_inversion_problem(
        program_mode~,
        loc,
        env,
        sigma,
        tomatchs,
        t,
      )
      // Optional second strategy: we abstract the tycon wrt to the
      // dependencies
      let p2 = prepare_predicate_from_arsign_tycon(
        env, sigma, tomatchs, arsign, t,
      )
      // Third strategy: we take the type constraint as it is; of course we
      // could need something in between, abstracting some but not all of
      // the dependencies; the "inversion" strategy deals with that but
      // unification may not be powerful enough so strategy 2 and 3 helps;
      // moreover, inverting does not work (yet) when a constructor has a
      // type not precise enough for the inversion
      let pred3 = @kernel.lift(arsign.flatten().length(), t)
      let arsign_rc = arsign.map(cases_rc)
      match p2 {
        Some((sigma2, pred2, arsign)) if !@engine.eq_constr(
            env.env(),
            sigma,
            pred2,
            pred3,
          ) =>
          @list.List([
            (sigma1, pred1, arsign),
            (sigma2, pred2, arsign),
            (sigma, pred3, arsign),
          ])
        _ => @list.List([(sigma1, pred1, arsign_rc), (sigma, pred3, arsign_rc)])
      }
    }
    // Some type annotation
    Some(rtntyp) => {
      // We extract the signature of the arity
      let asa = arsign.to_array()
      let building = Array::make(asa.length(), cases_rc(@list.List([])))
      let mut envar = env
      for i = asa.length() - 1; i >= 0; i = i - 1 {
        let (ctx, e) = envar.push_rel_context(sigma, cases_rc(asa[i]))
        building[i] = ctx
        envar = e
      }
      let (sigma, rtnsort) = sigma.new_sort_variable(@engine.univ_flexible)
      let (sigma, predcclj) = typing_fun(
        Some(@engine.mk_sort(rtnsort)),
        envar,
        sigma,
        rtntyp,
      )
      let check_elim_sort = (sigma : @engine.EvarMap, squash : @kernel.Squash) => {
        squash_elim_sort(sigma, squash, rtnsort) catch {
          // Incompatible constraints are ignored and handled later when
          // typing the pattern-matching.
          @kernel.EliminationErrorExn(_) | @kernel.UniverseInconsistency(_) =>
            sigma
          e => raise e
        }
      }
      let mut sigma = sigma
      for sq in expected_elimination_sorts(env.env(), sigma, tomatchs) {
        sigma = check_elim_sort(sigma, sq)
      }
      let predccl = @engine.nf_evar(sigma, predcclj.uj_val)
      @list.List::singleton((sigma, predccl, @list.List(building)))
    }
  }
  preds.map(x => {
    let (sigma, pred, arsign) = x
    let (nal, pred) = build_initial_predicate(arsign.map(c => c.decls), pred)
    (sigma, nal, pred)
  })
}
