// Port of kernel/indtypes.ml: positivity checking of mutual inductive
// declarations, computation of the recursive arguments trees, primitive
// record projections and construction of the mutual inductive body.
//
// Terminology:
//   paramdecls (ou paramsctxt?)
//   args = params + realargs (called vargs when an array, largs when a list)
//   params = recparams + nonrecparams
//   nonrecargs = nonrecparams + realargs
//   env_ar = initial env + declaration of inductive types
//   env_ar_par = env_ar + declaration of parameters
//   nmr = ongoing computation of recursive parameters
//
// Differences with the OCaml version: no VM tags ([mind_reloc_tbl], computed
// by the VM itself, Genlambda.mind_reloc_tbl); the
// number of constant / non-constant constructors is still computed. Terms
// are not hash-consed.

///|
/// [weaker_noccur_between(env, n, nvars, t)] checks that no de Bruijn
/// indices between [n] and [n+nvars] occur in [t]. If some such occurrences
/// are found, then reduction is performed in order to determine whether
/// these occurrences are occurrences in the normal form. If the occurrences
/// are eliminated a witness reduct [Some(t')] of [t] is returned otherwise
/// [None] is returned.
fn weaker_noccur_between(
  env : Env,
  x : Int32,
  nvars : Int32,
  t : Constr,
) -> Constr? raise {
  if noccur_between(x, nvars, t) {
    Some(t)
  } else {
    let t1 = env.whd_all(t)
    if noccur_between(x, nvars, t1) {
      Some(t1)
    } else {
      None
    }
  }
}

// ---------------------------------------------------------------------------
// Positivity

///|
priv enum IllFormedIndKind {
  LocalNonPos(Int32)
  LocalNotEnoughArgs(Int32)
  LocalNotConstructor(RelContext, Int32)
  LocalNonPar(Int32, Int32, Int32)
}

///|
priv suberror IllFormedInd {
  IllFormedInd(IllFormedIndKind)
}

///|
priv enum Rdecl {
  /// The inductive being checked
  Toplevel(WfPaths)
  /// A nested inductive node
  Nesting(WfPaths)
  /// Nesting over a non-recursive type
  FlatNesting
  /// No recursion
  Other
}
// In the above type, all wf_paths are guaranteed to be free variables

///|
fn lift_rdecl(r : Rdecl) -> Rdecl {
  match r {
    Toplevel(path) => Toplevel(path.lift(1))
    Nesting(path) => Nesting(path.lift(1))
    FlatNesting => FlatNesting
    Other => Other
  }
}

///|
/// [mind_extract_params] extracts the params from a constructor type.
fn mind_extract_params(n : Int32, c : Constr) -> (RelContext, Constr) {
  decompose_prod_n_decls(n, c)
}

///|
fn explain_ind_err(
  id : String,
  ntyp : Int32,
  env : Env,
  nparamsctxt : Int32,
  c : Constr,
  err : IllFormedIndKind,
) -> (Int32, Array[WfPaths]) raise InductiveError {
  let (_lparams, c1) = mind_extract_params(nparamsctxt, c)
  match err {
    LocalNonPos(kt) =>
      raise InductiveError(env, NonPos(c1, Rel(kt + nparamsctxt)))
    LocalNotEnoughArgs(kt) =>
      raise InductiveError(env, NotEnoughArgs(c1, Rel(kt + nparamsctxt)))
    LocalNotConstructor(paramsctxt, nargs) => {
      let nparams = paramsctxt.nhyps()
      raise InductiveError(
        env,
        NotConstructor(id, c1, Rel(ntyp + nparamsctxt), nparams, nargs),
      )
    }
    LocalNonPar(n, i, l) =>
      raise InductiveError(env, NonPar(c1, n, Rel(i), Rel(l + nparamsctxt)))
  }
}

///|
fn failwith_non_pos(
  n : Int32,
  ntypes : Int32,
  c : Constr,
) -> Unit raise IllFormedInd {
  for k in n..<(n + ntypes) {
    if !noccurn(k, c) {
      raise IllFormedInd(LocalNonPos(k - n + 1))
    }
  }
}

///|
fn[T] failwith_non_pos_list(
  n : Int32,
  ntypes : Int32,
  l : Array[Constr],
) -> T raise IllFormedInd {
  for c in l {
    failwith_non_pos(n, ntypes, c)
  }
  abort("failwith_non_pos_list: some k in [n;n+ntypes-1] should occur.")
}

///|
fn[T] failwith_non_pos_vect(
  n : Int32,
  ntypes : Int32,
  v : Array[Constr],
) -> T raise IllFormedInd {
  for c in v {
    failwith_non_pos(n, ntypes, c)
  }
  abort("failwith_non_pos_vect: some k in [n;n+ntypes-1] should occur.")
}

///|
/// The positivity environment [(env, n, ntypes, lra)]:
/// [env] is the typing environment, [n] is the dB of the last inductive
/// type, [ntypes] is the number of inductive types in the definition (i.e.
/// range of inductives is [n; n+ntypes-1]), [ra_env] is the list of
/// recursive trees of each variable.
priv struct PosEnv {
  env : Env
  n : Int32
  ntypes : Int32
  ra_env : @list.List[Rdecl]
}

///|
/// Check the inductive type is called with the expected parameters.
/// [n] is the index of the last inductive type in [env].
fn check_correct_par(
  chkpos~ : Bool,
  ienv : PosEnv,
  paramdecls : RelContext,
  ind_index : Int32,
  args : Array[Constr],
) -> Unit raise {
  let { env, n, ntypes, .. } = ienv
  let nparams = paramdecls.nhyps()
  if args.length() < nparams {
    raise IllFormedInd(LocalNotEnoughArgs(ind_index))
  }
  let params = args[0:nparams].to_owned()
  let realargs = args[nparams:].to_owned()
  let nparamdecls = paramdecls.length()
  let mut param_index = nparams - 1
  let mut paramdecl_index = n - nparamdecls
  for decl in paramdecls.to_array() {
    match decl {
      LocalDef(_, _, _) => paramdecl_index += 1
      LocalAssum(_, _) =>
        match env.whd_all(params[param_index]) {
          Rel(w) if w == paramdecl_index => {
            param_index -= 1
            paramdecl_index += 1
          }
          _ => {
            let paramdecl_index_in_env = paramdecl_index - n + nparamdecls + 1
            raise IllFormedInd(
              LocalNonPar(param_index + 1, paramdecl_index_in_env, ind_index),
            )
          }
        }
    }
  }
  if chkpos && !realargs.iter().all(a => noccur_between(n, ntypes, a)) {
    failwith_non_pos_vect(n, ntypes, realargs)
  }
}

///|
/// Computes the maximum number of recursive parameters: the first
/// parameters which are constant in recursive arguments. [n] is the current
/// depth, [nmr] is the maximum number of possible recursive parameters.
fn compute_rec_par(
  ienv : PosEnv,
  paramsctxt : RelContext,
  nmr : Int32,
  largs : Array[Constr],
) -> Int32 raise {
  if nmr == 0 {
    return 0
  }
  // start from 0, params will be in reverse order
  if largs.length() < nmr {
    abort("List.chop")
  }
  let lpar = largs[0:nmr].to_owned()
  let ctx = paramsctxt.oldest_first()
  let mut k = 0
  let mut index = ienv.n - 1
  let mut ip = 0 // position in lpar
  let mut ic = 0 // position in ctx
  while true {
    if ip >= lpar.length() {
      return nmr
    }
    if ic >= ctx.length() {
      abort("compute_rec_par: |paramsctxt| >= nmr")
    }
    match ctx[ic] {
      LocalDef(_, _, _) => {
        index -= 1
        ic += 1
      }
      LocalAssum(_, _) =>
        match ienv.env.whd_all(lpar[ip]) {
          Rel(w) if w == index => {
            k += 1
            index -= 1
            ip += 1
            ic += 1
          }
          _ => return k
        }
    }
  }
  k
}

///|
fn indtypes_ienv_push_var(ienv : PosEnv, x : BinderAnnot, a : Constr) -> PosEnv {
  {
    env: ienv.env.push_rel(LocalAssum(x, a)),
    n: ienv.n + 1,
    ntypes: ienv.ntypes,
    ra_env: ienv.ra_env.prepend(Other),
  }
}

///|
fn is_recursive(finite : RecursivityKind) -> Bool {
  match finite {
    BiFinite => false
    Finite | CoFinite => true
  }
}

///|
fn indtypes_ienv_push_inductive(
  ienv : PosEnv,
  ind : Inductive,
  u : Instance,
  lrecparams : Array[Constr],
  finite : RecursivityKind,
) -> PosEnv raise {
  let isrec = is_recursive(finite)
  // Only non-mutual inductive types are allowed for nesting
  guard ind.idx == 0 else { abort("ienv_push_inductive: mutual nesting") }
  let auxntyp = 1
  let specif = lookup_mind_specif(ienv.env, ind)
  let ty = type_of_inductive(specif, u)
  let env1 = {
    let decl = LocalAssum(
      { name: Anonymous, relevance: Relevant, },
      ienv.env.hnf_prod_applist(ty, lrecparams),
    )
    ienv.env.push_rel(decl)
  }
  let ra_env1 = if isrec {
    let calls : Array[WfPaths] = Rtree::mk_rec_calls(1)
    ienv.ra_env.map(lift_rdecl).prepend(Nesting(calls[0]))
  } else {
    ienv.ra_env.prepend(FlatNesting)
  }
  // New index of the inductive types
  let newidx = ienv.n + auxntyp
  { env: env1, n: newidx, ntypes: ienv.ntypes, ra_env: ra_env1, }
}

///|
fn indtypes_ienv_decompose_prod(
  ienv : PosEnv,
  n : Int32,
  c : Constr,
) -> (PosEnv, Constr) raise {
  let mut ienv = ienv
  let mut n = n
  let mut c = c
  while n != 0 {
    match ienv.env.whd_all(c) {
      Prod(na, a, b) => {
        ienv = indtypes_ienv_push_var(ienv, na, a)
        n -= 1
        c = b
      }
      _ => abort("ienv_decompose_prod: not a product")
    }
  }
  (ienv, c)
}

///|
fn[A] array_min(nmr : Int32, a : Array[(Int32, A)]) -> Int32 {
  if nmr == 0 {
    0
  } else {
    a.fold(init=nmr, (k, p) => if p.0 < k { p.0 } else { k })
  }
}

///|
/// Parameters of [check_positivity_one] shared by its local functions.
priv struct PosCtx {
  chkpos : Bool
  recursive : Bool
  paramsctxt : RelContext
  /// index of the inductive being checked in the block
  i : Int32
  nnonrecargs : Int32
}

///|
fn all_noccur_between(n : Int32, ntypes : Int32, l : Array[Constr]) -> Bool {
  l.iter().all(c => noccur_between(n, ntypes, c))
}

///|
/// Positivity of one argument [c] of a constructor (i.e. the constructor
/// [cn] has a type of the shape [… -> c … -> P], where, more generally, the
/// arrows may be dependent).
fn check_strict_positivity(
  ctx : PosCtx,
  ienv : PosEnv,
  nmr : Int32,
  c : Constr,
) -> (Int32, WfPaths) raise {
  let { env, n, ntypes, ra_env, } = ienv
  let (x, largs) = decompose_app(env.whd_all(c))
  match x {
    Prod(na, b, d) => {
      guard largs.length() == 0 else {
        abort("check_strict_positivity: applied product")
      }
      // If one of the inductives of the mutually inductive block occurs in
      // the left-hand side of a product, then such an occurrence is a
      // non-strictly-positive recursive call. Occurrences in the right-hand
      // side of the product must be strictly positive.
      match weaker_noccur_between(env, n, ntypes, b) {
        None if ctx.chkpos => failwith_non_pos_list(n, ntypes, [b])
        None =>
          check_strict_positivity(
            ctx,
            indtypes_ienv_push_var(ienv, na, b),
            nmr,
            d,
          )
        Some(b) =>
          check_strict_positivity(
            ctx,
            indtypes_ienv_push_var(ienv, na, b),
            nmr,
            d,
          )
      }
    }
    Rel(k) =>
      match ra_env.nth(k - 1) {
        Some(rdecl) => {
          let largs = largs.map(a => env.whd_all(a))
          // The case where one of the inductives of the mutually inductive
          // block occurs as an argument of another is not known to be safe.
          // So Rocq rejects it.
          if ctx.chkpos && !all_noccur_between(n, ntypes, largs) {
            failwith_non_pos_list(n, ntypes, largs)
          } else {
            // Are we referring to the original block of mutual inductive
            // types?
            match rdecl {
              Toplevel(rarg) => {
                let nmr1 = compute_rec_par(ienv, ctx.paramsctxt, nmr, largs)
                (nmr1, rarg)
              }
              Nesting(rarg) => (nmr, rarg)
              FlatNesting =>
                // Nesting on an inductive that is not recursive, the
                // corresponding variable cannot appear in the body of that
                // type
                abort("check_strict_positivity: FlatNesting")
              Other => (nmr, mk_norec())
            }
          }
        }
        None => abort("check_strict_positivity: unbound rel")
      }
    Ind(ind_kn, u) =>
      // If one of the inductives of the mutually inductive block being
      // defined appears in a parameter, then we have a nested inductive
      // type. The positivity is then discharged to the
      // [check_positivity_nested] function.
      if all_noccur_between(n, ntypes, largs) {
        (nmr, mk_norec())
      } else {
        check_positivity_nested(ctx, ienv, nmr, ind_kn, u, largs)
      }
    Const(c, _) if is_primitive_positive_container(env, c) =>
      if all_noccur_between(n, ntypes, largs) {
        (nmr, mk_norec())
      } else {
        check_positivity_nested_primitive(ctx, ienv, nmr, c, largs)
      }
    _ =>
      // If an inductive of the mutually inductive block appears in any
      // other way, then the positivy check gives up.
      if !ctx.chkpos ||
        (noccur_between(n, ntypes, x) && all_noccur_between(n, ntypes, largs)) {
        (nmr, mk_norec())
      } else {
        failwith_non_pos_list(n, ntypes, [x] + largs)
      }
  }
}

///|
/// [check_positivity_nested] handles the case of nested inductive calls,
/// that is, when an inductive types from the mutually inductive block is
/// called as an argument of an inductive types (for the moment, this
/// inductive type must be a previously defined types, not one of the types
/// of the mutually inductive block being defined).
fn check_positivity_nested(
  ctx : PosCtx,
  ienv : PosEnv,
  nmr : Int32,
  ind : Inductive,
  u : Instance,
  largs : Array[Constr],
) -> (Int32, WfPaths) raise {
  let { env, n, ntypes, .. } = ienv
  let (mib, mip) = lookup_mind_specif(env, ind)
  let auxnrecpar = mib.mind_nparams_rec
  let auxnnonrecpar = mib.mind_nparams - auxnrecpar
  let (auxrecparams, auxnonrecargs) = if largs.length() < auxnrecpar {
    failwith_non_pos_list(n, ntypes, largs)
  } else {
    (largs[0:auxnrecpar].to_owned(), largs[auxnrecpar:].to_owned())
  }
  // Inductives of the inductive block being defined are only allowed to
  // appear nested in the parameters of another inductive type. Not in the
  // proper indices.
  if ctx.chkpos && !all_noccur_between(n, ntypes, auxnonrecargs) {
    failwith_non_pos_list(n, ntypes, auxnonrecargs)
  }
  // Nested mutual inductive types are not supported
  let auxntyp = mind_ntypes(mib)
  if auxntyp != 1 {
    failwith_non_pos_list(n, ntypes, largs)
  }
  // The nested inductive type with parameters removed
  let auxlcvect = abstract_mind_lc(
    env,
    auxntyp,
    auxnrecpar,
    ind.mind,
    mip.mind_nf_lc,
  )
  // Extends the environment with a variable corresponding to the inductive
  // def
  let ienv1 = indtypes_ienv_push_inductive(
    ienv,
    ind,
    u,
    auxrecparams,
    mib.mind_finite,
  )
  let env1 = ienv1.env
  // Parameters expressed in env'
  let auxrecparams1 = auxrecparams.map(c => lift(auxntyp, c))
  // Checks that the "nesting" inductive type is covariant in the relevant
  // parameters. In other words, that the (nested) parameters which are
  // instantiated with inductives of the mutually inductive block occur
  // positively in the types of the nested constructors.
  let irecargs_nmr = auxlcvect.map(c => {
    let c1 = env1.hnf_prod_applist(c, auxrecparams1)
    // skip non-recursive parameters
    let (ienv2, c2) = indtypes_ienv_decompose_prod(ienv1, auxnnonrecpar, c1)
    check_constructors_positivity(ctx, ienv2, false, nmr, c2)
  })
  let irecargs = irecargs_nmr.map(p => p.1)
  let nmr1 = array_min(nmr, irecargs_nmr)
  let rtree = if is_recursive(mib.mind_finite) {
    Rtree::mk_rec([mk_paths(Mrec(RecArgInd(ind)), irecargs)])[0]
  } else {
    mk_paths(Mrec(RecArgInd(ind)), irecargs)
  }
  (nmr1, rtree)
}

///|
/// We model the primitive type c X1 ... Xn as if it had one constructor
/// C : X1 -> ... -> Xn -> c X1 ... Xn. The subterm relation is defined for
/// each primitive in [inductive.mbt].
fn check_positivity_nested_primitive(
  ctx : PosCtx,
  ienv : PosEnv,
  nmr : Int32,
  c : Constant,
  largs : Array[Constr],
) -> (Int32, WfPaths) raise {
  let mut nmr = nmr
  let recargs = []
  for a in largs {
    let (nmr1, ra) = check_strict_positivity(ctx, ienv, nmr, a)
    nmr = nmr1
    recargs.push(ra)
  }
  // Arrays are not recursive types, [mk_node] suffices
  (nmr, mk_paths(Mrec(RecArgPrim(c)), [recargs]))
}

///|
/// [check_constructors_positivity(ctx, ienv, check_head, nmr, c)] checks
/// the positivity condition in the type [c] of a constructor (i.e. that
/// recursive calls to the inductives of the mutually inductive definition
/// appear strictly positively in each of the arguments of the constructor,
/// see also [check_strict_positivity]). If [check_head] is [true], then
/// the type of the fully applied constructor (the "head" of the type [c])
/// is checked to be the right (properly applied) inductive type.
/// (OCaml: the local [check_constructors] of [check_positivity_one].)
fn check_constructors_positivity(
  ctx : PosCtx,
  ienv : PosEnv,
  check_head : Bool,
  nmr : Int32,
  c : Constr,
) -> (Int32, Array[WfPaths]) raise {
  let mut ienv = ienv
  let mut nmr = nmr
  let lrec : Array[WfPaths] = []
  let mut c = c
  while true {
    let { env, n, ntypes, .. } = ienv
    let (x, largs) = decompose_app(env.whd_all(c))
    match x {
      Prod(na, b, d) => {
        guard largs.length() == 0 else {
          abort("check_constructors: applied product")
        }
        if !ctx.recursive && !noccur_between(n, ntypes, b) {
          raise InductiveError(env, BadEntry)
        }
        let (nmr1, recarg) = check_strict_positivity(ctx, ienv, nmr, b)
        ienv = indtypes_ienv_push_var(ienv, na, b)
        nmr = nmr1
        lrec.push(recarg)
        c = d
      }
      hd => {
        if check_head {
          match hd {
            Rel(j) if j == n + ntypes - ctx.i - 1 =>
              check_correct_par(
                chkpos=ctx.chkpos,
                ienv,
                ctx.paramsctxt,
                ntypes - ctx.i,
                largs,
              )
            _ =>
              raise IllFormedInd(
                LocalNotConstructor(ctx.paramsctxt, ctx.nnonrecargs),
              )
          }
        } else if ctx.chkpos && !all_noccur_between(n, ntypes, largs) {
          failwith_non_pos_list(n, ntypes, largs)
        }
        break
      }
    }
  }
  (nmr, lrec)
}

///|
/// [check_positivity_one(chkpos~, recursive, ienv, paramsctxt, ind,
/// nnonrecargs, lcnames, indlc)] checks the positivity of the [i]-th member
/// of the mutually inductive definition [mind]. It returns an [Rtree.t]
/// which represents the position of the recursive calls of inductive in [i]
/// for use by the guard condition (terms at these positions are considered
/// sub-terms) as well as the number of of non-uniform arguments (used to
/// generate induction schemes, so a priori less relevant to the kernel).
///
/// If [chkpos] is [false] then positivity is assumed, and
/// [check_positivity_one] computes the subterms occurrences in a
/// best-effort fashion.
fn check_positivity_one(
  chkpos~ : Bool,
  recursive : Bool,
  ienv : PosEnv,
  paramsctxt : RelContext,
  ind : Inductive,
  nnonrecargs : Int32,
  lcnames : Array[String],
  indlc : Array[Constr],
) -> (Int32, WfPaths) raise {
  let env = ienv.env
  let ntypes = ienv.ntypes
  let i = ind.idx
  let nparamsctxt = paramsctxt.length()
  let nmr = paramsctxt.nhyps()
  let ctx = { chkpos, recursive, paramsctxt, i, nnonrecargs, }
  if lcnames.length() != indlc.length() {
    abort("Array.map2: invalid argument")
  }
  let irecargs_nmr = []
  for k, c in indlc {
    let id = lcnames[k]
    let (_, rawc) = mind_extract_params(nparamsctxt, c)
    let r = check_constructors_positivity(ctx, ienv, true, nmr, rawc) catch {
      IllFormedInd(err) =>
        explain_ind_err(id, ntypes - i, env, nparamsctxt, c, err)
      e => raise e
    }
    irecargs_nmr.push(r)
  }
  let irecargs = irecargs_nmr.map(p => p.1)
  let nmr1 = array_min(nmr, irecargs_nmr)
  (nmr1, mk_paths(Mrec(RecArgInd(ind)), irecargs))
}

///|
/// [check_positivity(chkpos~, kn, names, env_ar_par, paramsctxt, finite,
/// inds)] checks that the mutually inductive block [inds] is strictly
/// positive. Each element of [inds] is the number of real arguments
/// (indices) and the constructor types (with parameters).
///
/// If [chkpos] is [false] then positivity is assumed, and
/// [check_positivity_one] computes the subterms occurrences in a
/// best-effort fashion.
pub fn check_positivity(
  chkpos~ : Bool,
  kn : MutInd,
  names : Array[(String, Array[String])],
  env_ar_par : Env,
  paramsctxt : RelContext,
  finite : RecursivityKind,
  inds : Array[(Int32, Array[Constr])],
) -> (Int32, Array[WfPaths]) raise {
  let ntypes = inds.length()
  let recursive = is_recursive(finite)
  if !recursive && ntypes != 1 {
    raise InductiveError(env_ar_par, BadEntry)
  }
  let calls : Array[WfPaths] = Rtree::mk_rec_calls(ntypes)
  // Array.rev_to_list rc
  let mut ra_env_ar : @list.List[Rdecl] = @list.List([])
  for t in calls {
    ra_env_ar = ra_env_ar.prepend(Toplevel(t))
  }
  let nparamsctxt = paramsctxt.length()
  let nmr = paramsctxt.nhyps()
  let irecargs_nmr = []
  for i, ind in inds {
    let (nindices, lc) = ind
    let (_, lcnames) = names[i]
    let mut ra_env_ar_par = ra_env_ar
    for _ in 0..<nparamsctxt {
      ra_env_ar_par = ra_env_ar_par.prepend(Other)
    }
    let ienv = {
      env: env_ar_par,
      n: 1 + nparamsctxt,
      ntypes,
      ra_env: ra_env_ar_par,
    }
    irecargs_nmr.push(
      check_positivity_one(
        chkpos~,
        recursive,
        ienv,
        paramsctxt,
        { mind: kn, idx: i, },
        nindices,
        lcnames,
        lc,
      ),
    )
  }
  let irecargs = irecargs_nmr.map(p => p.1)
  let nmr1 = array_min(nmr, irecargs_nmr)
  (nmr1, Rtree::mk_rec(irecargs))
}

// ---------------------------------------------------------------------------
// Build the inductive packet

///|
fn indtypes_used_section_variables(
  env : Env,
  inds : Array[IndTypingBlock],
) -> NamedContext {
  let mut ids : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  // fold_inductive_blocks
  for blk in inds {
    for c in blk.lc {
      ids = env.global_vars_set(c).union(ids)
    }
    ids = env.global_vars_set(blk.arity.user_arity).union(ids)
  }
  env.keep_hyps(ids)
}

///|
fn rel_vect(n : Int32, m : Int32) -> Array[Constr] {
  Array::makei(m, i => Rel(n + m - i))
}

///|
/// From a rel context describing the constructor arguments, build an
/// expansion function. The term built is expecting to be substituted first
/// by a substitution of the form [params, x : ind params].
pub fn compute_projections(
  ind : Inductive,
  nparamargs~ : Int32,
  nf_lc~ : Array[(RelContext, Constr)],
  consnrealdecls~ : Array[Int32],
) -> (Array[String], Array[Relevance], Array[Constr]) {
  let (ctx, _) = nf_lc[0]
  let fields = ctx.decls.take(consnrealdecls[0])
  let paramslet : RelContext = { decls: ctx.decls.drop(consnrealdecls[0]), }
  // We build a substitution smashing the lets in the record parameters so
  // that typechecking projections requires just a substitution and not
  // matching with a parameter context.
  let paramsletsubst = {
    // [Ind inst] is typed in context [params-wo-let]
    let inst1 = rel_vect(0, nparamargs)
    // {params-wo-let |- subst:params]
    let subst = subst_of_rel_context_instance(paramslet, inst1)
    // {params-wo-let, x:Ind inst' |- subst':(params,x:Ind inst)]
    // For the record parameter:
    [Rel(1)] + subst.map(c => lift(1, c))
  }
  let mut i = 0
  let mut j = 1
  let labs : Array[String] = []
  let rs : Array[Relevance] = []
  let pbs : Array[Constr] = []
  let mut letsubst = paramsletsubst
  // List.fold_right: from the oldest field
  for decl in fields.to_array().rev() {
    match decl {
      LocalDef(_, c, _) => {
        // From [params, field1,..,fieldj |- c(params,field1,..,fieldj)]
        // to [params, x:I, field1,..,fieldj |- c(params,field1,..,fieldj)]
        let c = liftn(1, j, c)
        // From [params, x:I, field1,..,fieldj |- c(params,field1,..,fieldj)]
        // to [params-wo-let, x:I |- c(params,proj1 x,..,projj x)]
        let c2 = substl(letsubst, c)
        // From [params-wo-let, x:I |- subst:(params, x:I, field1,..,fieldj)]
        // to [params-wo-let, x:I |- subst:(params, x:I, field1,..,fieldj+1)]
        letsubst = [c2] + letsubst
        j += 1
      }
      LocalAssum(na, t) =>
        match na.name {
          Name(id) => {
            let r = na.relevance
            let kn : ProjRepr = { ind, npars: nparamargs, arg: i, }
            // from [params, field1,..,fieldj |- t(params,field1,..,fieldj)]
            // to [params, x:I, field1,..,fieldj |- t(params,field1,..,fieldj]
            let t = liftn(1, j, t)
            // from [params, x:I, field1,..,fieldj |- t(params,field1,..,fieldj)]
            // to [params-wo-let, x:I |- t(params,proj1 x,..,projj x)]
            let projty = substl(letsubst, t)
            // from [params, x:I, field1,..,fieldj |- t(field1,..,fieldj)]
            // to [params, x:I |- t(proj1 x,..,projj x)]
            let fterm = Proj({ repr: kn, unfolded: false, }, r, Rel(1))
            i += 1
            j += 1
            labs.push(id)
            rs.push(r)
            pbs.push(projty)
            letsubst = [fterm] + letsubst
          }
          // checked by indTyping
          Anonymous => abort("compute_projections: anonymous field")
        }
    }
  }
  (labs, rs, pbs)
}

///|
/// Indtypes.build_inductive
fn build_inductive(
  env : Env,
  sec_univs~ : Instance?,
  names : Array[(String, Array[String])],
  prv : Bool?,
  univs : Universes,
  template : TemplateUniverses?,
  variance : Array[Variance]?,
  paramsctxt : RelContext,
  kn : MutInd,
  isrecord : Array[String]??,
  isfinite : RecursivityKind,
  inds : Array[IndTypingBlock],
  nmr : Int32,
  recargs : Array[WfPaths],
  not_prim_or_has_eta : Result[HasEta, NotPrimRecordReason]?,
) -> MutualInductiveBody {
  let ntypes = inds.length()
  // Compute the set of used section variables
  let hyps = indtypes_used_section_variables(env, inds)
  let nparamargs = paramsctxt.nhyps()
  let u = make_abstract_instance(universes_context(univs))
  let subst = Array::makei(ntypes, i => {
    Ind({ mind: kn, idx: ntypes - i - 1, }, u)
  })
  // Check one inductive
  fn build_one_packet(
    i : Int32,
    name : (String, Array[String]),
    blk : IndTypingBlock,
    recarg : WfPaths,
  ) -> OneInductiveBody {
    let (id, cnames) = name
    let lc = blk.lc.map(c => substl(subst, c))
    // Type of constructors in normal form
    let nf_lc = blk.splayed_lc.map(p => {
      let (d, b) = p
      decompose_prod_decls(
        substl(subst, it_mk_prod_or_letin(b, paramsctxt.append(d))),
      )
    })
    let consnrealdecls = blk.splayed_lc.map(p => p.0.length())
    let consnrealargs = blk.splayed_lc.map(p => p.0.nhyps())
    let mind_relevance = match template {
      None => blk.arity.sort.relevance()
      Some(templ) =>
        match templ.template_concl {
          Prop | Set | Type(_) => Relevant
          SProp => Irrelevant
          // Template inductive types are currently either constant or
          // always relevant, otherwise we'd need the template parameters to
          // compute the relevance
          VSort(_, _) => Relevant
          GSort(_, _) => abort("build_inductive: GSort template conclusion")
        }
    }
    let mind_record = match isrecord {
      Some(Some(rid)) => {
        // The elimination criterion ensures that all projections can be
        // defined.
        let (projections, relevances, tys) = compute_projections(
          { mind: kn, idx: i, },
          nparamargs~,
          nf_lc~,
          consnrealdecls~,
        )
        match not_prim_or_has_eta {
          // It must have eta information
          None | Some(Err(_)) => abort("build_inductive: no eta information")
          Some(Ok(has_eta)) =>
            PrimRecord(id=rid[i], projections~, relevances~, tys~, has_eta~)
        }
      }
      Some(None) => FakeRecord
      None => NotRecord
    }
    // Counting constant / non-constant constructors (the VM tags themselves
    // are not computed)
    let mut nconst = 0
    let mut nblock = 0
    for a in consnrealargs {
      if a == 0 {
        nconst += 1
      } else {
        nblock += 1
      }
    }
    let automaton = Automaton::make(recarg).compact(compare_recarg)
    // Build the inductive packet
    {
      mind_typename: id,
      mind_record,
      mind_user_arity: blk.arity.user_arity,
      mind_sort: blk.arity.sort,
      mind_arity_ctxt: paramsctxt.append(blk.indices),
      mind_nrealargs: blk.indices.nhyps(),
      mind_nrealdecls: blk.indices.length(),
      mind_squashed: blk.squashed,
      mind_consnames: cnames,
      mind_consnrealdecls: consnrealdecls,
      mind_consnrealargs: consnrealargs,
      mind_user_lc: lc,
      mind_nf_lc: nf_lc,
      mind_recargs: recarg,
      mind_automaton: automaton,
      mind_relevance,
      mind_relies_on_indices_not_mattering: blk.relies_on_indices_not_mattering,
      mind_nb_constant: nconst,
      mind_nb_args: nblock,
    }
  }

  let packets = Array::makei(ntypes, i => {
    build_one_packet(i, names[i], inds[i], recargs[i])
  })
  let (variance, sec_variance) = match variance {
    None => (None, None)
    Some(variance) =>
      match sec_univs {
        None => (Some(variance), None)
        Some(sec_univs) => {
          // no variance for qualities
          let nsecu = sec_univs.univs.length()
          (
            Some(variance[nsecu:].to_owned()),
            Some(variance[0:nsecu].to_owned()),
          )
        }
      }
  }
  let univ_hyps = match sec_univs {
    None => empty_instance
    Some(univs) => univs
  }
  // Build the mutual inductive
  {
    mind_finite: isfinite,
    mind_aliasing: None,
    mind_hyps: hyps,
    mind_univ_hyps: univ_hyps,
    mind_nparams: nparamargs,
    mind_nparams_rec: nmr,
    mind_params_ctxt: paramsctxt,
    mind_packets: packets,
    mind_universes: univs,
    mind_template: template,
    mind_variance: variance,
    mind_sec_variance: sec_variance,
    mind_private: prv,
    mind_typing_flags: env.typing_flags(),
  }
}

// ---------------------------------------------------------------------------

///|
/// Indtypes.check_inductive: type checks a mutual inductive entry, checks
/// the positivity conditions and builds the mutual inductive body. Also
/// returns the reason why a requested primitive record could not be
/// declared as such, if any.
pub fn check_inductive(
  env : Env,
  sec_univs~ : Instance?,
  kn : MutInd,
  mie : MutualInductiveEntry,
) -> (MutualInductiveBody, NotPrimRecordReason?) raise {
  // First type-check the inductive definition
  let ti = typecheck_inductive(env, sec_univs~, mie)
  // Then check positivity conditions
  let chkpos = env.typing_flags().check_positive
  let names = mie.mind_entry_inds.map(entry => {
    (entry.mind_entry_typename, entry.mind_entry_consnames)
  })
  let (nmr, recargs) = check_positivity(
    chkpos~,
    kn,
    names,
    ti.env_ar_par,
    ti.params,
    mie.mind_entry_finite,
    ti.data.map(blk => (blk.indices.nhyps(), blk.lc)),
  )
  // Build the inductive packets
  let mib = build_inductive(
    env,
    sec_univs~,
    names,
    mie.mind_entry_private,
    ti.univs,
    ti.template,
    ti.variance,
    ti.params,
    kn,
    ti.record,
    mie.mind_entry_finite,
    ti.data,
    nmr,
    recargs,
    ti.not_prim_or_has_eta,
  )
  // From this point onward, we only care if there is a reason why the
  // primitive projection was not possible
  let why_not_prim_record = match ti.not_prim_or_has_eta {
    None | Some(Ok(_)) => None
    Some(Err(reason)) => Some(reason)
  }
  (mib, why_not_prim_record)
}
