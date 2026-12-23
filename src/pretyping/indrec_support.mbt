// Support for indrec.mbt: ports of the parts of tactics/declareScheme.ml
// and tactics/allScheme.ml that tactics/indrec.ml depends on.
//
// Upstream, [Indrec], [DeclareScheme] and [AllScheme] live in tactics/;
// they are ported into the pretyping package because the eliminator
// builders are needed by layers that come before tactics in this port.
// The rest of allScheme.ml (the generation of the [all] predicate and of
// its theorem: [generate_all_predicate], [generate_all_theorem],
// [compute_positive_uparams_and_suffix]) belongs with the "Scheme All"
// command and is ported with tactics.
//
// Ported from declareScheme.ml: [declare_scheme], [lookup_scheme],
// [lookup_scheme_opt], [all_schemes].
// Ported from allScheme.ml: [compute_params_rec_strpos] (with its cache),
// [Warning_scheme_all], [lookup_all], [lookup_all_theorem],
// [make_all_predicate], [make_all_theorem], [head_argument],
// [view_argument].
//
// Deviations:
// * [DeclareScheme.lookup_scheme] raises [@library.NotFound] (OCaml:
//   [Not_found]).
// * Module [Warning_scheme_all] is the namespace [WarningSchemeAll]; its
//   type [cache] is [WarningSchemeAllCache] (a mutable set instead of a
//   [ref]) and its type [t] is [SchemeAllWarning].
// * The warning printer uses [Nametab.XRefs.pr]; when a reference is not in
//   the name table (OCaml: [Not_found] escapes from the printer), the
//   reference is printed with its debug form, since warning printers
//   cannot raise.
// * [AllScheme.dbg_strpos] is the public [allscheme_dbg_strpos] (also used
//   by src/tactics/all_scheme.mbt); the flag "scheme-all" is created in
//   src/tactics/all_scheme.mbt.
// * [List.map2]/[List.nth]/[Array.chop]/[List.chop] failures and [assert]s
//   are [abort]s. Strict-positivity lists are [@list.List[Bool]].

// DeclareScheme ---------------------------------------------------------------

///|
let declare_scheme_map : Ref[
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    @sorted_map.SortedMap[String, @kernel.GlobRef],
  ],
] = @library.Summary::ref_(name="Schemes", @sorted_map.SortedMap::empty())

///|
fn cache_one_scheme(
  kind : String,
  grc : (@kernel.GlobRef, @kernel.GlobRef),
) -> Unit {
  let (gr, const_) = grc
  let map = match declare_scheme_map.val.get(gr) {
    None => @sorted_map.SortedMap::singleton(kind, const_)
    Some(map) => map.insert(kind, const_)
  }
  declare_scheme_map.val = declare_scheme_map.val.insert(gr, map)
}

///|
fn subst_scheme(
  subst : @kernel.Substitution,
  o : (String, (@kernel.GlobRef, @kernel.GlobRef)),
) -> (String, (@kernel.GlobRef, @kernel.GlobRef)) {
  let (kind, (gr, const_)) = o
  (
    kind,
    (
      @library.subst_global_reference(subst, gr),
      @library.subst_global_reference(subst, const_),
    ),
  )
}

///|
let in_scheme : (
  (@library.Locality, (String, (@kernel.GlobRef, @kernel.GlobRef))),
) -> @clib.Dyn = @library.declare_object(
  @library.object_with_locality(
    "SCHEME",
    cache=o => cache_one_scheme(o.0, o.1),
    subst=Some(subst_scheme),
    discharge=x => x,
  ),
)

///|
/// [DeclareScheme.declare_scheme local kind (gr, const)]
pub fn declare_scheme(
  local_ : @library.Locality,
  kind : String,
  grcl : (@kernel.GlobRef, @kernel.GlobRef),
) -> Unit raise {
  match (local_, grcl.0) {
    (Export | SuperGlobal, VarRef(id)) =>
      if @library.Global::is_in_section(grcl.0) {
        @lib.user_err(
          @lib.str("Cannot register a non-local scheme for section variable ") +
          @lib.str(id) +
          @lib.str("; use the #[local] attribute."),
        )
      }
    _ => ()
  }
  @library.Lib::add_leaf(in_scheme((local_, (kind, grcl))))
}

///|
/// [DeclareScheme.lookup_scheme kind gr]; raises [NotFound].
pub fn lookup_scheme(
  kind : String,
  gr : @kernel.GlobRef,
) -> @kernel.GlobRef raise @library.NotFound {
  match declare_scheme_map.val.get(gr) {
    None => raise @library.NotFound
    Some(map) =>
      match map.get(kind) {
        None => raise @library.NotFound
        Some(c) => c
      }
  }
}

///|
/// [DeclareScheme.lookup_scheme_opt kind gr]
pub fn lookup_scheme_opt(
  kind : String,
  gr : @kernel.GlobRef,
) -> @kernel.GlobRef? {
  try lookup_scheme(kind, gr) catch {
    @library.NotFound => None
  } noraise {
    c => Some(c)
  }
}

///|
/// [DeclareScheme.all_schemes ()]
pub fn all_schemes() -> @sorted_map.SortedMap[
  @kernel.GlobRef,
  @sorted_map.SortedMap[String, @kernel.GlobRef],
] {
  declare_scheme_map.val
}

// AllScheme: strictly positive uniform parameters ------------------------------

///|
/// [AllScheme.dbg_strpos]
pub let allscheme_dbg_strpos : @lib.CDebugT = @lib.CDebug::create(name="strpos") catch {
  _ => abort("CDebug.create strpos")
}

///|
/// [Context.Rel.chop_nhyps n ctx] on a list of declarations: the prefix
/// holding [n] assumptions, and the rest.
fn rel_chop_nhyps(
  n : Int32,
  ctx : @list.List[@kernel.RelDecl],
) -> (@list.List[@kernel.RelDecl], @list.List[@kernel.RelDecl]) {
  let acc = []
  let mut n = n
  let mut l = ctx
  while n != 0 {
    match l {
      Empty => abort("Anomaly: chop_nhyps: not enough hypotheses.")
      More(LocalDef(_) as h, tail~) => {
        acc.push(h)
        l = tail
      }
      More(LocalAssum(_) as h, tail~) => {
        acc.push(h)
        l = tail
        n = n - 1
      }
    }
  }
  (@list.List(acc), l)
}

///|
/// [List.chop n l]
fn[A] allscheme_list_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) {
  if n < 0 || n > l.length() {
    abort("Failure: List.chop")
  }
  (l.take(n), l.drop(n))
}

///|
/// [Array.chop n a]
fn[A] allscheme_array_chop(n : Int32, a : Array[A]) -> (Array[A], Array[A]) {
  if n < 0 || n > a.length() {
    abort("Failure: Array.chop")
  }
  (a[:n].to_owned(), a[n:].to_owned())
}

///|
/// [List.nth l n]
fn[A] allscheme_list_nth(l : @list.List[A], n : Int32) -> A {
  match l.nth(n) {
    Some(x) => x
    None => abort("Failure: List.nth")
  }
}

///|
/// [List.map2 (&&) l1 l2]
fn and_list(l1 : @list.List[Bool], l2 : @list.List[Bool]) -> @list.List[Bool] {
  if l1.length() != l2.length() {
    abort("Invalid_argument: List.map2")
  }
  l1.zip(l2).map(p => p.0 && p.1)
}

///|
/// [split_uparams_nuparams mib params]: the uniform and non-uniform
/// parameters (both most recent first).
fn split_uparams_nuparams(
  mib : @kernel.MutualInductiveBody,
  params : @kernel.RelContext,
) -> (@kernel.RelContext, @kernel.RelContext) {
  let (uparams, nuparams) = rel_chop_nhyps(
    mib.mind_nparams_rec,
    params.decls.rev(),
  )
  ({ decls: uparams.rev(), }, { decls: nuparams.rev(), })
}

///|
fn pp_strpos(l : @list.List[Bool]) -> @lib.Pp {
  @lib.str("[") +
  @lib.prlist_with_sep(() => @lib.str(";") + @lib.spc(), b => @lib.bool(b), l) +
  @lib.str("]")
}

///|
/// [andl_array f default ar]: iterates [&&] on [f x] for [x] in [ar].
fn andl_array(
  f : (@kernel.Constr) -> @list.List[Bool] raise?,
  default : @list.List[Bool],
  ar : Array[@kernel.Constr],
) -> @list.List[Bool] raise? {
  let mut acc = default
  for i = ar.length() - 1; i >= 0; i = i - 1 {
    acc = and_list(acc, f(ar[i]))
  }
  acc
}

///|
/// [init_value env uparams]: which uniform parameters are arities,
/// unfolding let-ins; returns the updated environment.
fn allscheme_init_value(
  env : @kernel.Env,
  uparams : @kernel.RelContext,
) -> (@kernel.Env, @list.List[Bool]) raise {
  fn aux(
    env : @kernel.Env,
    tel : @list.List[@kernel.RelDecl],
  ) -> (@kernel.Env, @list.List[Bool]) raise {
    match tel {
      Empty => (env, @list.List([]))
      More(decl, tail=tel) =>
        match decl.get_value() {
          Some(_) => aux(env.push_rel(decl), tel)
          None => {
            let (env1, init_value) = aux(env.push_rel(decl), tel)
            (env1, init_value.prepend(env.is_arity(decl.get_type())))
          }
        }
    }
  }

  aux(env, uparams.decls.rev())
}

///|
/// [check_strpos env uparams t]: whether the uniform parameters do not
/// appear in [t].
fn check_strpos(
  env : @kernel.Env,
  uparams : @kernel.RelContext,
  t : @kernel.Constr,
) -> @list.List[Bool] {
  let nenv = env.rel_context().decls.length()
  let res = []
  for i, decl in uparams.decls.rev() {
    match decl.get_value() {
      Some(_) => ()
      None => res.push(@kernel.noccur_between(nenv - i, 1, t))
    }
  }
  @list.List(res)
}

///|
/// [check_strpos_context env uparams default cxt]
fn check_strpos_context(
  env : @kernel.Env,
  uparams : @kernel.RelContext,
  default : @list.List[Bool],
  cxt : @kernel.RelContext,
) -> (@kernel.Env, @list.List[Bool]) raise {
  let mut env = env
  let mut strpos = default
  for decl in cxt.decls.rev() {
    if decl.get_value() is Some(_) {
      env = env.push_rel(decl)
    } else {
      let ty = env.whd_all(decl.get_type())
      let strpos_decl = check_strpos(env, uparams, ty)
      env = env.push_rel(decl)
      strpos = and_list(strpos_decl, strpos)
    }
  }
  (env, strpos)
}

///|
/// [Cache.t]
priv struct AllSchemeCache {
  mut uniform : @sorted_map.SortedMap[@kernel.MutInd, @list.List[Bool]]
}

///|
/// [compute_params_rec_strpos_arg]: which uniform parameters are strictly
/// positive in an argument.
fn compute_params_rec_strpos_arg(
  cache : AllSchemeCache,
  env : @kernel.Env,
  kn : @kernel.MutInd,
  uparams : @kernel.RelContext,
  nparams_rec : Int32,
  nparams : Int32,
  init_value : @list.List[Bool],
  arg : @kernel.Constr,
) -> @list.List[Bool] raise {
  // strictly positive uniform parameters do not appear on the left of an
  // arrow
  let (local_vars, hd) = env.whd_decompose_prod_decls(arg)
  let (env, strpos_local) = check_strpos_context(
    env, uparams, init_value, local_vars,
  )
  // check the head
  let (hd, inst_args) = @kernel.decompose_app(hd)
  let strpos_hd = match hd {
    Rel(k) =>
      // Check if it is the inductive
      if env.rel_context().decls.length() < k {
        let (_, iargs) = allscheme_array_chop(nparams_rec, inst_args)
        andl_array(x => check_strpos(env, uparams, x), init_value, iargs)
      } else {
        andl_array(x => check_strpos(env, uparams, x), init_value, inst_args)
      }
    Ind(ind, _) => {
      let kn_nested = ind.mind
      if kn == kn_nested {
        let (_, iargs) = allscheme_array_chop(nparams_rec, inst_args)
        andl_array(x => check_strpos(env, uparams, x), init_value, iargs)
      } else {
        let mib_nested = env.lookup_mind(kn_nested)
        let mib_nested_strpos = compute_params_rec_strpos_cached(
          cache, env, kn_nested, mib_nested,
        )
        let (inst_uparams, inst_nuparams_indices) = allscheme_array_chop(
          mib_nested.mind_nparams_rec,
          inst_args,
        )
        let uparams_nested = split_uparams_nuparams(
            mib_nested,
            mib_nested.mind_params_ctxt,
          ).0
        let inst_uparams = @engine.eta_expand_instantiation(
          env, inst_uparams, uparams_nested,
        )
        // - appear strictly positively in the instantiation of the uniform
        //   parameters that are strictly positive themselves
        // - not appear in uniform parameters that are not strictly positive
        let mut strpos_inst_uparams = init_value
        for i = inst_uparams.length() - 1; i >= 0; i = i - 1 {
          let x = inst_uparams[i]
          strpos_inst_uparams = if allscheme_list_nth(mib_nested_strpos, i) {
            and_list(
              strpos_inst_uparams,
              compute_params_rec_strpos_arg(
                cache, env, kn, uparams, nparams_rec, nparams, init_value, x,
              ),
            )
          } else {
            and_list(strpos_inst_uparams, check_strpos(env, uparams, x))
          }
        }
        // - not appear in the instantiation of the non-uniform parameters
        //   and indices
        let strpos_inst_nuparams_indices = andl_array(
          x => check_strpos(env, uparams, x),
          init_value,
          inst_nuparams_indices,
        )
        and_list(strpos_inst_uparams, strpos_inst_nuparams_indices)
      }
    }
    Const(c, _) =>
      if env.is_array_type(c) {
        andl_array(
          x => {
            compute_params_rec_strpos_arg(
              cache, env, kn, uparams, nparams_rec, nparams, init_value, x,
            )
          },
          init_value,
          inst_args,
        )
      } else {
        check_strpos(env, uparams, hd)
      }
    _ => check_strpos(env, uparams, hd)
  }
  and_list(strpos_local, strpos_hd)
}

///|
/// [compute_params_rec_strpos_ctor]
fn compute_params_rec_strpos_ctor(
  cache : AllSchemeCache,
  env : @kernel.Env,
  kn : @kernel.MutInd,
  uparams : @kernel.RelContext,
  nparams_rec : Int32,
  nparams : Int32,
  init_value : @list.List[Bool],
  ctor : (@list.List[@kernel.RelDecl], @kernel.Constr),
) -> @list.List[Bool] raise {
  let (args, hd) = ctor
  // They must not appear on the left of an arrow in each argument
  let mut env = env
  let mut strpos_args = init_value
  for arg in args.rev() {
    if arg.get_value() is Some(_) {
      env = env.push_rel(arg)
    } else {
      let strpos_arg = compute_params_rec_strpos_arg(
        cache,
        env,
        kn,
        uparams,
        nparams_rec,
        nparams,
        init_value,
        arg.get_type(),
      )
      env = env.push_rel(arg)
      strpos_args = and_list(strpos_args, strpos_arg)
    }
  }
  // They must not appear in the instantiation of the indices
  let (_, xs) = @kernel.decompose_app(hd)
  if nparams < 0 || nparams > xs.length() {
    abort("Invalid_argument: Array.sub")
  }
  let inst_indices = xs[nparams:].to_owned()
  let str_inst_indices = andl_array(
    x => check_strpos(env, uparams, x),
    strpos_args,
    inst_indices,
  )
  and_list(strpos_args, str_inst_indices)
}

///|
/// [compute_params_rec_strpos_ind]
fn compute_params_rec_strpos_ind(
  cache : AllSchemeCache,
  env : @kernel.Env,
  kn : @kernel.MutInd,
  uparams : @kernel.RelContext,
  nparams_rec : Int32,
  nparams : Int32,
  init_value : @list.List[Bool],
  ind : (
    @kernel.RelContext,
    Array[(@list.List[@kernel.RelDecl], @kernel.Constr)],
  ),
) -> @list.List[Bool] raise {
  let (indices, ctors) = ind
  // They must not appear in indices
  let (_, strpos_indices) = check_strpos_context(
    env, uparams, init_value, indices,
  )
  // They must be strictly positive in each constructor
  let mut strpos_ctors = init_value
  for i = ctors.length() - 1; i >= 0; i = i - 1 {
    strpos_ctors = and_list(
      strpos_ctors,
      compute_params_rec_strpos_ctor(
        cache,
        env,
        kn,
        uparams,
        nparams_rec,
        nparams,
        init_value,
        ctors[i],
      ),
    )
  }
  and_list(strpos_indices, strpos_ctors)
}

///|
/// [compute_params_rec_strpos_aux]
fn compute_params_rec_strpos_aux(
  cache : AllSchemeCache,
  env : @kernel.Env,
  kn : @kernel.MutInd,
  uparams : @kernel.RelContext,
  nuparams : @kernel.RelContext,
  nparams_rec : Int32,
  nparams : Int32,
  inds : Array[
    (@kernel.RelContext, Array[(@list.List[@kernel.RelDecl], @kernel.Constr)]),
  ],
) -> @list.List[Bool] raise {
  if nparams_rec == 0 {
    return @list.List([])
  }
  // They must be arities [forall ..., sort X]
  let (env, init_value) = allscheme_init_value(env, uparams)
  // They must not appear in non-uniform parameters
  let (env, strpos_nuparams) = check_strpos_context(
    env, uparams, init_value, nuparams,
  )
  // They must be strictly positive in each inductive block
  let mut strpos_inds = init_value
  for i = inds.length() - 1; i >= 0; i = i - 1 {
    strpos_inds = and_list(
      strpos_inds,
      compute_params_rec_strpos_ind(
        cache,
        env,
        kn,
        uparams,
        nparams_rec,
        nparams,
        init_value,
        inds[i],
      ),
    )
  }
  let res = and_list(strpos_nuparams, strpos_inds)
  // the message cannot raise ([CDebug.t] is typed [raise])
  allscheme_dbg_strpos(() => {
    kn.print() + @lib.str(": Final Result = ") + pp_strpos(res)
  }) catch {
    _ => ()
  }
  res
}

///|
fn compute_params_rec_strpos_cached(
  cache : AllSchemeCache,
  env : @kernel.Env,
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
) -> @list.List[Bool] raise {
  match cache.uniform.get(kn) {
    Some(unf) => unf
    None => {
      // reset the context
      let env = env.set_rel_context({ decls: @list.List([]), })
      // compute the data expected
      let inds = mib.mind_packets.map(ind => {
        let (indices, _) = allscheme_list_chop(
          ind.mind_arity_ctxt.decls.length() - mib.mind_nparams,
          ind.mind_arity_ctxt.decls,
        )
        let ctors = ind.mind_nf_lc.map(c => {
          let (args, hd) = c
          let (args, _) = allscheme_list_chop(
            args.decls.length() - mib.mind_nparams,
            args.decls,
          )
          (args, hd)
        })
        (({ decls: indices, } : @kernel.RelContext), ctors)
      })
      let (uparams, nuparams) = split_uparams_nuparams(
        mib,
        mib.mind_params_ctxt,
      )
      let ans = compute_params_rec_strpos_aux(
        cache,
        env,
        kn,
        uparams,
        nuparams,
        mib.mind_nparams_rec,
        mib.mind_nparams,
        inds,
      )
      cache.uniform = cache.uniform.insert(kn, ans)
      ans
    }
  }
}

///|
/// [compute_params_rec_strpos env kn mib]: which uniform parameters are
/// strictly positive in a mutual inductive body.
pub fn compute_params_rec_strpos(
  env : @kernel.Env,
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
) -> @list.List[Bool] raise {
  let cache : AllSchemeCache = { uniform: @sorted_map.SortedMap::empty(), }
  compute_params_rec_strpos_cached(cache, env, kn, mib)
}

// AllScheme: lookup of the all predicate and its theorem -----------------------

///|
/// [default_suffix]: suffix and register keys of the [all] predicate and its
/// theorem.
let allscheme_default_suffix : ((String, String), (String, String)) = (
  ("_all", "_all_forall"),
  ("All", "AllForall"),
)

///|
fn bool_list_to_string(lb : @list.List[Bool]) -> String {
  let buf = StringBuilder()
  for b in lb {
    buf.write_string(if b { "1" } else { "0" })
  }
  buf.to_string()
}

///|
/// [partial_suffix strpos]
fn allscheme_partial_suffix(
  strpos : @list.List[Bool],
) -> ((String, String), (String, String)) {
  let ((a, b), (c, d)) = allscheme_default_suffix
  let s = "_" + bool_list_to_string(strpos)
  ((a + s, b + s), (c + s, d + s))
}

///|
/// [Warning_scheme_all.t]: register key, inductive, nested container.
pub type SchemeAllWarning = (String, @kernel.Inductive, @kernel.GlobRef)

///|
/// [Warning_scheme_all.cache]
pub struct WarningSchemeAllCache {
  mut set : @sorted_set.SortedSet[@kernel.GlobRef]
}

///|
/// Namespace of [Warning_scheme_all].
pub enum WarningSchemeAll {}

///|
/// [Warning_scheme_all.empty_cache ()]
pub fn WarningSchemeAll::empty_cache() -> WarningSchemeAllCache {
  { set: @sorted_set.SortedSet::empty(), }
}

///|
fn allscheme_pr_xref(gr : @kernel.GlobRef) -> @lib.Pp {
  @library.xrefs.pr(TrueGlobal(gr)) catch {
    @library.NotFound => @lib.str(gr.to_string())
  }
}

///|
/// [warn_lookup_not_found]
let warn_lookup_not_found : @lib.WarnMsg[SchemeAllWarning] = @lib.CWarnings::create(
  name="register-all",
  category=@lib.CoreCategories::automation(),
  w => {
    let (key, ind, nested_container) = w
    let generic_message = allscheme_pr_xref(IndRef(ind)) +
      @lib.strbrk(" is nested using ") +
      allscheme_pr_xref(nested_container) +
      @lib.strbrk(". ") +
      @lib.strbrk("No scheme for ") +
      allscheme_pr_xref(nested_container) +
      @lib.strbrk(" is registered as ") +
      @lib.strbrk(key) +
      @lib.strbrk(". ")
    let inductive_message = @lib.strbrk(
        "It can be generated using command \"Scheme All\" e.g. \"Scheme All for ",
      ) +
      allscheme_pr_xref(nested_container) +
      @lib.str(".\".")
    match nested_container {
      IndRef(_) => generic_message + inductive_message
      _ => generic_message
    }
  },
)

///|
/// [Warning_scheme_all.warn w cache]: warns unless the container is already
/// in the cache.
pub fn WarningSchemeAll::warn(
  w : SchemeAllWarning,
  cache : WarningSchemeAllCache,
) -> Unit raise {
  let (_, _, container) = w
  if !cache.set.contains(container) {
    warn_lookup_not_found.warn(w)
    cache.set = cache.set.insert(container)
  }
}

///|
/// [lookup_all ind nested_container args_are_nested]: the partial [all]
/// predicate, or else the general one.
pub fn lookup_all(
  ind : @kernel.Inductive,
  nested_container : @kernel.GlobRef,
  args_are_nested : @list.List[Bool],
) -> Result[(Bool, @kernel.GlobRef), SchemeAllWarning] {
  let (_, (pred, _)) = allscheme_partial_suffix(args_are_nested)
  match lookup_scheme_opt(pred, nested_container) {
    Some(ref_pred) => Ok((true, ref_pred))
    None => {
      let (_, (pred, _)) = allscheme_default_suffix
      match lookup_scheme_opt(pred, nested_container) {
        Some(ref_pred) => Ok((false, ref_pred))
        None => Err((pred, ind, nested_container))
      }
    }
  }
}

///|
fn lookup_all_theorem_aux(
  ind : @kernel.Inductive,
  nested_container : @kernel.GlobRef,
) -> Result[(Bool, @kernel.GlobRef, @kernel.GlobRef), SchemeAllWarning] {
  let (_, (pred, thm)) = allscheme_default_suffix
  match lookup_scheme_opt(pred, nested_container) {
    None => Err((pred, ind, nested_container))
    Some(ref_pred) =>
      match lookup_scheme_opt(thm, nested_container) {
        None => Err((thm, ind, nested_container))
        Some(ref_thm) => Ok((false, ref_pred, ref_thm))
      }
  }
}

///|
/// [lookup_all_theorem ind nested_container args_are_nested]: the partial
/// [all] predicate and its theorem, or else the general ones.
pub fn lookup_all_theorem(
  ind : @kernel.Inductive,
  nested_container : @kernel.GlobRef,
  args_are_nested : @list.List[Bool],
) -> Result[(Bool, @kernel.GlobRef, @kernel.GlobRef), SchemeAllWarning] {
  let (_, (pred, thm)) = allscheme_partial_suffix(args_are_nested)
  match lookup_scheme_opt(pred, nested_container) {
    None => lookup_all_theorem_aux(ind, nested_container)
    Some(ref_pred) =>
      match lookup_scheme_opt(thm, nested_container) {
        Some(ref_thm) => Ok((true, ref_pred, ref_thm))
        None => lookup_all_theorem_aux(ind, nested_container)
      }
  }
}

// AllScheme: instantiate the all predicate and its theorem ---------------------

///|
/// [mkFunUnit x]
fn mk_fun_unit(x : @kernel.Constr) -> LibBindingT[@kernel.Constr] {
  LibBinding::rebind(
    LibBinding::fid,
    BinderLambda,
    Fresh,
    LibBinding::naming_id,
    x,
    _ => {
      (_, sigma) => {
        (
          sigma,
          @engine.mk_ref_e(
            @library.lib_ref("core.unit.type"),
            @kernel.empty_instance,
          ),
        )
      }
    },
  )
}

///|
/// [mkFuntt x]
fn mk_funtt(x : @kernel.Constr) -> LibBindingT[@kernel.Constr] {
  LibBinding::rebind(
    LibBinding::fid,
    BinderLambda,
    Fresh,
    LibBinding::naming_id,
    x,
    _ => {
      (_, sigma) => {
        (
          sigma,
          @engine.mk_ref_e(
            @library.lib_ref("core.unit.tt"),
            @kernel.empty_instance,
          ),
        )
      }
    },
  )
}

///|
fn[A, B, C] allscheme_combine3(
  l1 : @list.List[A],
  l2 : @list.List[B],
  l3 : @list.List[C],
) -> Array[(A, B, C)] {
  if l1.length() != l2.length() || l1.length() != l3.length() {
    abort("Invalid_argument: List.combine3")
  }
  let a1 = l1.to_array()
  let a2 = l2.to_array()
  let a3 = l3.to_array()
  Array::makei(a1.length(), i => (a1[i], a2[i], a3[i]))
}

///|
fn instantiate_all_uparams(
  partial_nesting~ : Bool,
  strpos : @list.List[Bool],
  inst_uparams : Array[@kernel.Constr],
  inst_preds : Array[@kernel.Constr?],
) -> LibBindingT[Array[@kernel.Constr]] {
  (s, sigma) => {
    let triples = allscheme_combine3(
      strpos,
      @list.List(inst_uparams),
      @list.List(inst_preds),
    )
    // [List.fold_right]: the elements are processed from the last one
    let acc = []
    for i = triples.length() - 1; i >= 0; i = i - 1 {
      let (positive, inst_uparam, pred) = triples[i]
      let part : Array[@kernel.Constr] = if !positive {
        [inst_uparam]
      } else {
        match pred {
          Some(pred) => [inst_uparam, pred]
          None =>
            if partial_nesting {
              [inst_uparam]
            } else {
              [
                inst_uparam,
                LibBindingState::run_state(s, sigma, mk_fun_unit(inst_uparam)).1,
              ]
            }
        }
      }
      acc.push(part)
    }
    let res = []
    for i = acc.length() - 1; i >= 0; i = i - 1 {
      res.push_iter(acc[i].iter())
    }
    (sigma, res)
  }
}

///|
/// [make_all_predicate ~partial_nesting ref_all strpos inst_uparams
/// inst_preds inst_nuparams_indices arg]
pub fn make_all_predicate(
  partial_nesting~ : Bool,
  ref_all : @kernel.GlobRef,
  strpos : @list.List[Bool],
  inst_uparams : Array[@kernel.Constr],
  inst_preds : Array[@kernel.Constr?],
  inst_nuparams_indices : Array[@kernel.Constr],
  arg : @kernel.Constr,
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let (sigma, ref_ind) = LibBinding::fresh_global(ref_all)(s, sigma)
    let (sigma, inst_uparams) = instantiate_all_uparams(
      partial_nesting~,
      strpos,
      inst_uparams,
      inst_preds,
    )(s, sigma)
    LibBinding::typing_checked_appvect(
      ref_ind,
      inst_uparams + inst_nuparams_indices + [arg],
    )(s, sigma)
  }
}

///|
fn instantiate_all_theorem_uparams(
  partial_nesting~ : Bool,
  strpos : @list.List[Bool],
  inst_uparams : Array[@kernel.Constr],
  preds : Array[@kernel.Constr?],
  preds_hold : Array[@kernel.Constr?],
) -> LibBindingT[Array[@kernel.Constr]] {
  (s, sigma) => {
    if preds.length() != preds_hold.length() {
      abort("Invalid_argument: List.combine")
    }
    let pp = Array::makei(preds.length(), i => (preds[i], preds_hold[i]))
    let triples = allscheme_combine3(
      strpos,
      @list.List(inst_uparams),
      @list.List(pp),
    )
    let acc = []
    for i = triples.length() - 1; i >= 0; i = i - 1 {
      let (positive, inst_uparam, (pred, pred_hold)) = triples[i]
      let part : Array[@kernel.Constr] = if !positive {
        [inst_uparam]
      } else {
        match (pred, pred_hold) {
          (Some(pred), Some(pred_hold)) => [inst_uparam, pred, pred_hold]
          (None, None) =>
            if partial_nesting {
              [inst_uparam]
            } else {
              [
                inst_uparam,
                LibBindingState::run_state(s, sigma, mk_fun_unit(inst_uparam)).1,
                LibBindingState::run_state(s, sigma, mk_funtt(inst_uparam)).1,
              ]
            }
          _ =>
            abort("Assert_failure: AllScheme.instantiate_all_theorem_uparams")
        }
      }
      acc.push(part)
    }
    let res = []
    for i = acc.length() - 1; i >= 0; i = i - 1 {
      res.push_iter(acc[i].iter())
    }
    (sigma, res)
  }
}

///|
/// [make_all_theorem ~partial_nesting ref_all_thm strpos inst_uparams
/// inst_preds inst_preds_hold inst_nuparams_indices arg]
pub fn make_all_theorem(
  partial_nesting~ : Bool,
  ref_all_thm : @kernel.GlobRef,
  strpos : @list.List[Bool],
  inst_uparams : Array[@kernel.Constr],
  inst_preds : Array[@kernel.Constr?],
  inst_preds_hold : Array[@kernel.Constr?],
  inst_nuparams_indices : Array[@kernel.Constr],
  arg : @kernel.Constr,
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let (sigma, ref_ind) = LibBinding::fresh_global(ref_all_thm)(s, sigma)
    let (sigma, inst_uparams) = instantiate_all_theorem_uparams(
      partial_nesting~,
      strpos,
      inst_uparams,
      inst_preds,
      inst_preds_hold,
    )(s, sigma)
    LibBinding::typing_checked_appvect(
      ref_ind,
      inst_uparams + inst_nuparams_indices + [arg],
    )(s, sigma)
  }
}

// AllScheme: view for arguments --------------------------------------------------

///|
/// [head_argument]
pub(all) enum HeadArgument {
  /// position of the uniform parameter, args
  ArgIsSPUparam(Int32, Array[@kernel.Constr])
  /// position of the one_inductive body, inst_nuparams, inst_indices
  ArgIsInd(Int32, Array[@kernel.Constr], Array[@kernel.Constr])
  /// nested_container, strict positivity of its uniform parameters, uniform
  /// parameters, their instantiation, and that of both non-uniform
  /// parameters and indices
  ArgIsNested(
    @kernel.GlobRef,
    @list.List[Bool],
    @kernel.RelContext,
    Array[@kernel.Constr],
    Array[@kernel.Constr],
  )
  ArgIsCst
}

///|
/// [argument]
pub type Argument = (@kernel.RelContext, HeadArgument)

///|
/// [view_argument kn mib key_uparams strpos t]: decomposes the argument as
/// [it_Prod_or_LetIn local, X] where [X] is a uniform parameter, the
/// inductive, a nested argument or a constant.
pub fn view_argument(
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
  key_uparams : @list.List[AccessKey],
  strpos : @list.List[Bool],
  t : @kernel.Constr,
) -> LibBindingT[Argument] {
  (s, sigma) => {
    let (sigma, (cxt, hd)) = LibBinding::whd_decompose_prod_decls(t)(s, sigma)
    LibBinding::add_context(Old, LibBinding::naming_id, cxt, _ => {
      (s, sigma) => {
        let (sigma, (hd, iargs)) = LibBinding::decompose_app(hd)(s, sigma)
        match @engine.kind(sigma, hd) {
          Rel(k) => {
            // Check if the de Bruijn variable corresponds to a strictly
            // positive uniform parameter
            let (sigma, pos_up) = LibBindingState::check_key_in(k, key_uparams)(
              s, sigma,
            )
            match pos_up {
              None => (sigma, (cxt, ArgIsCst))
              Some(i) =>
                if allscheme_list_nth(strpos, i) {
                  (sigma, (cxt, ArgIsSPUparam(i, iargs)))
                } else {
                  (sigma, (cxt, ArgIsCst))
                }
            }
          }
          Ind(ind, _) =>
            // If it is the inductive
            if kn == ind.mind {
              let (_, local_nuparams_indices) = allscheme_array_chop(
                mib.mind_nparams_rec,
                iargs,
              )
              let nb_nuparams = mib.mind_nparams - mib.mind_nparams_rec
              let (local_nuparams, local_indices) = allscheme_array_chop(
                nb_nuparams, local_nuparams_indices,
              )
              (sigma, (cxt, ArgIsInd(ind.idx, local_nuparams, local_indices)))
            } else if iargs.length() == 0 {
              // if there is no argument, it cannot be nested
              (sigma, (cxt, ArgIsCst))
            } else {
              // If it may be nested
              let env = s.env
              let (mib_nested, _) = @kernel.lookup_mind_specif(env, ind)
              let mib_nested_strpos = compute_params_rec_strpos(
                env,
                ind.mind,
                mib_nested,
              )
              // Check if at least one parameter can be nested upon
              if mib_nested_strpos.any(a => a) {
                let uparams_nested = @engine.of_rel_context(
                  split_uparams_nuparams(
                    mib_nested,
                    mib_nested.mind_params_ctxt,
                  ).0,
                )
                let (inst_uparams, inst_nuparams_indices) = allscheme_array_chop(
                  mib_nested.mind_nparams_rec,
                  iargs,
                )
                (
                  sigma,
                  (
                    cxt,
                    ArgIsNested(
                      IndRef(ind),
                      mib_nested_strpos,
                      uparams_nested,
                      inst_uparams,
                      inst_nuparams_indices,
                    ),
                  ),
                )
              } else {
                (sigma, (cxt, ArgIsCst))
              }
            }
          Const(c, _) => {
            let env = s.env
            if env.is_array_type(c) {
              let uparam_annot = @kernel.BinderAnnot::make(Name("A"), Relevant)
              let uparam_type = @engine.mk_type(
                @kernel.Universe::make(@kernel.Level::make_var(0)),
              )
              if iargs.length() != 1 {
                abort("Assert_failure: AllScheme.view_argument")
              }
              (
                sigma,
                (
                  cxt,
                  ArgIsNested(
                    ConstRef(c),
                    @list.List([true]),
                    {
                      decls: @list.List([LocalAssum(uparam_annot, uparam_type)]),
                    },
                    iargs,
                    [],
                  ),
                ),
              )
            } else {
              (sigma, (cxt, ArgIsCst))
            }
          }
          _ => (sigma, (cxt, ArgIsCst))
        }
      }
    })(s, sigma)
  }
}
