// Port of engine/evarutil.ml: operations on existential variables.
//
// Notes on the port:
// - OCaml [Util.union] results ([Inl sigma] / [Inr p]) are
//   [Result[EvarMap, @kernel.UniverseInconsistency]] ([Ok] / [Err]).
// - [Evarutil.compare_cumulative_instances] is named
//   [evarutil_compare_cumulative_instances] because the package already has
//   [UnivProblem.compare_cumulative_instances].
// - [Evarutil.next_ident_away] (a private helper) is
//   [evarutil_next_ident_away].
// - The OCaml type [clear_dependency_error] is [ClearDependencyErrorKind];
//   the exception [ClearDependencyError] keeps its name. The clearing
//   functions ([check_and_clear_in_constr], [clear_hyps_in_evi], ...) are
//   declared with a plain [raise]: besides [ClearDependencyError], the
//   errors of [vars_of_global] (exporting the private constants of the
//   side effects) propagate, as in OCaml.
// - [Evarutil.whd_evar] / [nf_evar] are the [EConstr] ones already defined
//   by the package.

///|
/// Evarutil.create_clos_infos
pub fn create_clos_infos(
  env : @kernel.Env,
  sigma : EvarMap,
  flags : @kernel.Reds,
) -> @kernel.ClosInfos {
  @kernel.create_clos_infos(
    univs=sigma.universes(),
    evars=sigma.evar_handler(),
    flags,
    env,
  )
}

// Expanding/testing/exposing existential variables ---------------------------------

///|
/// Evarutil.finalize: minimizes the universes of [sigma], calls [f] with a
/// normalisation function with respect to the updated [sigma], and restricts
/// the local universes of [sigma] to those encountered while running [f].
pub fn[A] finalize(
  abort_on_undefined_evars? : Bool,
  poly? : PolyFlags,
  sigma : EvarMap,
  f : ((@kernel.Constr) -> @kernel.Constr) -> A,
) -> (EvarMap, A) raise {
  let sigma = sigma.minimize_universes(poly?)
  let mut uvars : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet::empty()
  let nf_constr = (c : @kernel.Constr) => {
    let (_, varsc) = universes_of_constr_e(sigma, c)
    let c = to_constr(abort_on_undefined_evars?, sigma, c)
    uvars = uvars.union(varsc)
    c
  }
  let v = f(nf_constr)
  let sigma = sigma.restrict_ustate(uvars)
  (sigma, v)
}

///|
/// Evarutil.kind_of_term_upto: term exploration up to instantiation.
pub fn kind_of_term_upto(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  kind_upto(sigma, c)
}

///|
/// Evarutil.nf_evars_universes
pub fn nf_evars_universes(
  sigma : EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  to_constr(abort_on_undefined_evars=false, sigma, t)
}

///|
/// Evarutil.j_nf_evar
pub fn j_nf_evar(sigma : EvarMap, j : @kernel.Judgment) -> @kernel.Judgment {
  { uj_val: nf_evar(sigma, j.uj_val), uj_type: nf_evar(sigma, j.uj_type), }
}

///|
/// Evarutil.jl_nf_evar
pub fn jl_nf_evar(
  sigma : EvarMap,
  jl : @list.List[@kernel.Judgment],
) -> @list.List[@kernel.Judgment] {
  jl.map(j => j_nf_evar(sigma, j))
}

///|
/// Evarutil.jv_nf_evar
pub fn jv_nf_evar(
  sigma : EvarMap,
  jl : Array[@kernel.Judgment],
) -> Array[@kernel.Judgment] {
  jl.map(j => j_nf_evar(sigma, j))
}

///|
/// Evarutil.tj_nf_evar
pub fn tj_nf_evar(
  sigma : EvarMap,
  tj : @kernel.TypeJudgment,
) -> @kernel.TypeJudgment {
  { utj_val: nf_evar(sigma, tj.utj_val), utj_type: tj.utj_type, }
}

///|
/// Evarutil.nf_relevance
pub fn nf_relevance(
  sigma : EvarMap,
  r : @kernel.Relevance,
) -> @kernel.Relevance {
  sigma.ustate().nf_relevance(r)
}

///|
fn nf_named_decl_evar(
  sigma : EvarMap,
  status : @kernel.VarStatus,
  d : @kernel.NamedDecl,
) -> (@kernel.VarStatus, @kernel.NamedDecl) {
  let f = (c : @kernel.Constr) => nf_evars_universes(sigma, c)
  let d2 : @kernel.NamedDecl = match d {
    NLocalAssum(id, r, t) => NLocalAssum(id, nf_relevance(sigma, r), f(t))
    NLocalDef(id, r, b, t) => NLocalDef(id, nf_relevance(sigma, r), f(b), f(t))
  }
  (status, d2)
}

///|
/// Evarutil.nf_rel_context_evar
pub fn nf_rel_context_evar(
  sigma : EvarMap,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  let nf_r = (r : @kernel.Relevance) => {
    ERelevance::make(ERelevance::kind(sigma, r))
  }
  let f = (c : @kernel.Constr) => nf_evar(sigma, c)
  {
    decls: ctx.decls.map(d => {
      match d {
        LocalAssum(na, t) =>
          LocalAssum({ name: na.name, relevance: nf_r(na.relevance), }, f(t))
        LocalDef(na, b, t) =>
          LocalDef(
            { name: na.name, relevance: nf_r(na.relevance), },
            f(b),
            f(t),
          )
      }
    }),
  }
}

///|
/// Evarutil.nf_env_evar
pub fn nf_env_evar(sigma : EvarMap, env : @kernel.Env) -> @kernel.Env {
  let nc2 = env
    .named_context_val()
    .map((status, d) => nf_named_decl_evar(sigma, status, d))
  let rel2 = nf_rel_context_evar(sigma, rel_context(env))
  push_rel_context(rel2, env.reset_with_named_context(nc2))
}

///|
/// Evarutil.nf_evar_info
pub fn nf_evar_info(evc : EvarMap, info : EvarInfo) -> EvarInfo {
  map_evar_info(c => nf_evar(evc, c), info)
}

///|
/// Evarutil.nf_evar_map
pub fn nf_evar_map(evm : EvarMap) -> EvarMap {
  evm.raw_map((_, evi) => nf_evar_info(evm, evi))
}

///|
/// Evarutil.nf_evar_map_undefined
pub fn nf_evar_map_undefined(evm : EvarMap) -> EvarMap {
  evm.raw_map_undefined((_, evi) => nf_evar_info(evm, evi))
}

// Auxiliary functions for the conversion algorithms modulo evars -----------------

///|
/// Evarutil.has_undefined_evars
pub fn has_undefined_evars(evd : EvarMap, t : @kernel.Constr) -> Bool {
  // (not as upstream: the last argument of an application is followed by a
  // loop, so that deep terms do not exhaust a small stack)
  fn f(h : ExpandHandle, t : @kernel.Constr) -> Unit raise NotInstantiatedEvar {
    for h = h, t = t {
      let (h, knd) = expand_kind(evd, h, t)
      match knd {
        Evar(_) => raise NotInstantiatedEvar
        App(hd, args) if args.length() > 0 => {
          f(h, hd)
          for a in args[:args.length() - 1] {
            f(h, a)
          }
          continue h, args[args.length() - 1]
        }
        _ => {
          let g : (Unit) -> Unit raise NotInstantiatedEvar = _ => ()
          expand_iter_with_binders(evd, g, (_, h, c) => f(h, c), (), h, knd)
          break
        }
      }
    }
  }

  try {
    f(expand_empty_handle, t)
    false
  } catch {
    NotInstantiatedEvar => true
  }
}

///|
/// Evarutil.has_undefined_evars_or_metas
pub fn has_undefined_evars_or_metas(evd : EvarMap, t : @kernel.Constr) -> Bool {
  fn has_ev(t : @kernel.Constr) -> Unit raise NotInstantiatedEvar {
    match kind(evd, t) {
      Evar(_) | Meta(_) => raise NotInstantiatedEvar
      _ => iter_e(evd, has_ev, t)
    }
  }

  try {
    has_ev(t)
    false
  } catch {
    NotInstantiatedEvar => true
  }
}

///|
/// Evarutil.is_ground_term
pub fn is_ground_term(evd : EvarMap, t : @kernel.Constr) -> Bool {
  !has_undefined_evars(evd, t)
}

///|
/// Evarutil.is_ground_env
pub fn is_ground_env(evd : EvarMap, env : @kernel.Env) -> Bool {
  env.rel_context().decls.all(d => {
    match d {
      LocalDef(_, b, _) => is_ground_term(evd, b)
      _ => true
    }
  }) &&
  env
  .named_context()
  .all(d => {
    match d {
      // skip if SecVar?
      NLocalDef(_, _, b, _) => is_ground_term(evd, b)
      _ => true
    }
  })
}

///|
/// Evarutil.whd_head_evar: expands the head evar if any (currently
/// considering only applications).
pub fn whd_head_evar(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  // whd_head_evar_stack: [l] gathers the argument arrays, innermost first
  let mut c = c
  let mut l : @list.List[Array[@kernel.Constr]] = @list.List([])
  while true {
    match kind(sigma, c) {
      Cast(c2, _, _) => c = c2
      App(f, args) => {
        l = l.prepend(args)
        c = f
      }
      k => {
        c = k
        break
      }
    }
  }
  match l.to_array() {
    [arg] => mk_app_e(c, arg)
    args => mk_app_e(c, Array::concat_all(args))
  }
}

///|
fn[A] Array::concat_all(args : Array[Array[A]]) -> Array[A] {
  let r = []
  for a in args {
    r.append(a)
  }
  r
}

// Creating new metas ------------------------------------------------------------------

///|
let meta_counter : (Ref[Int32], @clib.DynTag[Int32]) = @library.Summary::ref_tag(
  name="meta counter",
  0,
)

///|
/// Evarutil.meta_counter_summary_tag
pub let meta_counter_summary_tag : @clib.DynTag[Int32] = meta_counter.1

///|
/// Evarutil.new_meta: generator of metavariables.
pub fn new_meta() -> Int32 {
  let r = meta_counter.0
  r.val = r.val + 1
  r.val
}

// Functional operations on evar sets ----------------------------------------------
//
// [push_rel_context_to_named_context] builds the defining context and the
// initial instance of an evar. If the evar is to be used in context
//
//   Gamma =  a1 ... an xp ... x1
//            \- named -/ \- de Bruijn -/
//
// then the x1...xp are turned into variables so that the evar is declared in
// context a1 ... an xp ... x1 (all named), but used applied to the initial
// instance "a1 ... an Rel(p) ... Rel(1)". Local definitions are kept in the
// instance (see the OCaml sources for the rationale).

///|
fn evarutil_next_ident_away(
  id : String,
  avoid : @sorted_set.SortedSet[String],
) -> String {
  next_ident_away_from(id, id => avoid.contains(id))
}

///|
priv enum SubstVal {
  SRel(Int32)
  SVar(String)
}

///|
/// Evarutil.csubst: a name substitution for the named and De Bruijn parts
/// of an environment, together with its reverse substitution. All
/// identifiers in the codomains of [csubst_var] and [csubst_rel] are
/// pairwise distinct.
struct CSubst {
  csubst_len : Int32
  /// A mapping of variables to variables (all values are [Var _]).
  csubst_var : @sorted_map.SortedMap[String, @kernel.Constr]
  /// A contiguous mapping of integers to variables.
  csubst_rel : @sorted_map.SortedMap[Int32, @kernel.Constr]
  /// Reverse mapping of the substitution
  csubst_rev : @sorted_map.SortedMap[String, SubstVal]
}

///|
/// Evarutil.empty_csubst
pub let empty_csubst : CSubst = {
  csubst_len: 0,
  csubst_rel: @sorted_map.SortedMap::empty(),
  csubst_var: @sorted_map.SortedMap::empty(),
  csubst_rev: @sorted_map.SortedMap::empty(),
}

///|
fn csubst_subst_rec(
  sigma : EvarMap,
  cs : CSubst,
  n : Int32,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let k = cs.csubst_len
  match c {
    Rel(m) =>
      if m <= n {
        c
      } else if m - n <= k {
        match cs.csubst_rel.get(k - m + n) {
          Some(x) => x
          None => abort("csubst_subst: Not_found")
        }
      } else {
        @kernel.Constr::Rel(m - k)
      }
    Var(id) =>
      match cs.csubst_var.get(id) {
        Some(x) => x
        None => c
      }
    Evar(evk, args) => {
      let evi = sigma.find(evk) catch {
        _ => abort("unknown evar in a term (ill-scoped term)")
      }
      let args2 = csubst_subst_instance(
        sigma,
        cs,
        n,
        evar_filtered_context(evi).to_array(),
        0,
        args,
      )
      if physical_equal(args2, args) {
        c
      } else {
        Evar(evk, args2) // FIXME: preserve sharing
      }
    }
    _ =>
      @kernel.map_with_binders(
        n => n + 1,
        (n, c) => csubst_subst_rec(sigma, cs, n, c),
        n,
        c,
      )
  }
}

///|
fn csubst_subst_instance(
  sigma : EvarMap,
  cs : CSubst,
  n : Int32,
  ctx : Array[@kernel.NamedDecl],
  i : Int32,
  args : @clib.SList[@kernel.Constr],
) -> @clib.SList[@kernel.Constr] {
  match (i < ctx.length(), args.view()) {
    (false, None) => @clib.SList::empty()
    (true, Some((c, args))) => {
      let decl = ctx[i]
      let c2 = match c {
        None =>
          match cs.csubst_var.get(decl.id()) {
            Some(x) => Some(x)
            None => c
          }
        Some(c) => {
          let c2 = csubst_subst_rec(sigma, cs, n, c)
          if c2 is Var(id) && id == decl.id() {
            None
          } else {
            Some(c2)
          }
        }
      }
      @clib.SList::cons_opt(
        c2,
        csubst_subst_instance(sigma, cs, n, ctx, i + 1, args),
      )
    }
    _ => abort("csubst_subst: ill-formed instance")
  }
}

///|
/// Evarutil.csubst_subst
pub fn csubst_subst(
  sigma : EvarMap,
  cs : CSubst,
  c : @kernel.Constr,
) -> @kernel.Constr {
  if cs.csubst_len == 0 && cs.csubst_var.is_empty() {
    c
  } else {
    csubst_subst_rec(sigma, cs, 0, c)
  }
}

///|
/// Evarutil.ext_named_context
struct ExtNamedContext {
  ext_subst : CSubst
  ext_avoid : @sorted_set.SortedSet[String]
  ext_ctx : @kernel.NamedContextVal
}

///|
/// Evarutil.ext_named_context_val
pub fn ext_named_context_val(ext : ExtNamedContext) -> @kernel.NamedContextVal {
  ext.ext_ctx
}

///|
/// Evarutil.ext_csubst
pub fn ext_csubst(ext : ExtNamedContext) -> CSubst {
  ext.ext_subst
}

///|
fn push_var(id : String, cs : CSubst) -> CSubst {
  let n = cs.csubst_len
  {
    csubst_len: n + 1,
    csubst_var: cs.csubst_var,
    csubst_rel: cs.csubst_rel.insert(n, Var(id)),
    csubst_rev: cs.csubst_rev.insert(id, SRel(n)),
  }
}

///|
/// Post-compose the substitution with the generator [src -> tgt].
fn update_var(src : String, tgt : String, subst : CSubst) -> CSubst {
  match subst.csubst_rev.get(src) {
    None => {
      // Missing keys stand for identity substitution [src -> src]
      let csubst_var = subst.csubst_var.insert(src, Var(tgt))
      let csubst_rev = subst.csubst_rev.insert(tgt, SVar(src))
      { ..subst, csubst_var, csubst_rev, }
    }
    Some(bnd) => {
      let csubst_rev = subst.csubst_rev.remove(src).insert(tgt, bnd)
      match bnd {
        SRel(m) => {
          let csubst_rel = subst.csubst_rel.insert(m, Var(tgt))
          { ..subst, csubst_rel, csubst_rev, }
        }
        SVar(id) => {
          let csubst_var = subst.csubst_var.insert(id, Var(tgt))
          { ..subst, csubst_var, csubst_rev, }
        }
      }
    }
  }
}

///|
fn named_decl_set_id(id : String, d : @kernel.NamedDecl) -> @kernel.NamedDecl {
  match d {
    NLocalAssum(_, r, t) => NLocalAssum(id, r, t)
    NLocalDef(_, r, b, t) => NLocalDef(id, r, b, t)
  }
}

///|
fn named_decl_of_rel_decl(
  id : String,
  d : @kernel.RelDecl,
) -> @kernel.NamedDecl {
  match d {
    LocalAssum(na, t) => NLocalAssum(id, na.relevance, t)
    LocalDef(na, b, t) => NLocalDef(id, na.relevance, b, t)
  }
}

///|
/// Evarutil.push_rel_decl_to_named_context
pub fn push_rel_decl_to_named_context(
  env : @kernel.Env,
  sigma : EvarMap,
  decl : @kernel.RelDecl,
  ext : ExtNamedContext,
) -> ExtNamedContext raise @library.NotFound {
  fn replace_var_named_declaration(
    id0 : String,
    id : String,
    nc : @kernel.NamedContextVal,
  ) -> @kernel.NamedContextVal {
    match match_named_context_val(nc) {
      None => @kernel.empty_named_context_val
      Some((status, decl, nc)) =>
        if id0 == decl.id() {
          // Stop here, the variable cannot occur before its definition
          // NB: we lose section variable status
          nc.push(ProofVar, named_decl_set_id(id, decl))
        } else {
          let nc = replace_var_named_declaration(id0, id, nc)
          let vsubst = @list.List([(id0, mk_var(id))])
          nc.push(status, decl.map(c => Vars::replace_vars(sigma, vsubst, c)))
        }
    }
  }

  let na = decl.name()
  // id_of_name_using_hdchar only depends on the rel context which is empty
  // here
  let id = evarutil_next_ident_away(
    id_of_name_using_hdchar(env.reset_context(), sigma, decl.get_type(), na),
    ext.ext_avoid,
  )
  let extract_if_neq : String? = match na {
    Anonymous => None
    Name(id2) if id == id2 => None
    Name(id2) => Some(id2)
  }
  match extract_if_neq {
    Some(id0) =>
      if mem_named_context_val(id0, ext.ext_ctx) &&
        is_section_variable_sign(ext.ext_ctx, id0) {
        // spiwack: if [id0] is a section variable renaming it is incorrect.
        // We revert to a less robust behaviour where the new binder has
        // name [id].
        let d = named_decl_of_rel_decl(id, decl).map(c => {
          csubst_subst(sigma, ext.ext_subst, c)
        })
        {
          ext_subst: push_var(id, ext.ext_subst),
          ext_avoid: ext.ext_avoid.insert(id),
          ext_ctx: ext.ext_ctx.push(ProofVar, d),
        }
      } else {
        // spiwack: if [id<>id0], rather than introducing a new binding named
        // [id], we will keep [id0] (the name given by the user) and rename
        // [id0] into [id] in the named context.
        let subst = update_var(id0, id, ext.ext_subst)
        let d = named_decl_of_rel_decl(id0, decl).map(c => {
          csubst_subst(sigma, subst, c)
        })
        let nc = replace_var_named_declaration(id0, id, ext.ext_ctx)
        let avoid = ext.ext_avoid.insert(id0).insert(id)
        {
          ext_subst: push_var(id0, subst),
          ext_avoid: avoid,
          ext_ctx: nc.push(ProofVar, d),
        }
      }
    None => {
      let d = named_decl_of_rel_decl(id, decl).map(c => {
        csubst_subst(sigma, ext.ext_subst, c)
      })
      {
        ext_subst: push_var(id, ext.ext_subst),
        ext_avoid: ext.ext_avoid.insert(id),
        ext_ctx: ext.ext_ctx.push(ProofVar, d),
      }
    }
  }
}

///|
fn csubst_instance(
  subst : CSubst,
  ctx : @list.List[@kernel.NamedDecl],
) -> @clib.SList[@kernel.Constr] {
  let arr = ctx.to_array()
  let mut accu : @clib.SList[@kernel.Constr] = @clib.SList::empty()
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    accu = match subst.csubst_rev.get(arr[i].id()) {
      Some(SRel(n)) => @clib.SList::cons(mk_rel(subst.csubst_len - n), accu)
      Some(SVar(id)) => @clib.SList::cons(mk_var(id), accu)
      None => @clib.SList::default(accu)
    }
  }
  accu
}

///|
/// Evarutil.ext_rev_subst
pub fn ext_rev_subst(
  ext : ExtNamedContext,
  id0 : String,
) -> @kernel.Constr raise @library.NotFound {
  let subst = ext.ext_subst
  match subst.csubst_rev.get(id0) {
    Some(SRel(n)) => mk_rel(subst.csubst_len - n)
    Some(SVar(id)) => mk_var(id)
    None => raise @library.NotFound
  }
}

///|
/// Evarutil.default_ext_instance
pub fn default_ext_instance(
  ext : ExtNamedContext,
) -> @clib.SList[@kernel.Constr] {
  csubst_instance(ext.ext_subst, ext.ext_ctx.env_named_ctx)
}

///|
/// Evarutil.push_rel_context_to_named_context: computes the instances
/// relative to the named context and rel context.
pub fn push_rel_context_to_named_context(
  env : @kernel.Env,
  sigma : EvarMap,
  typ : @kernel.Constr,
) -> (
  @kernel.NamedContextVal,
  @kernel.Constr,
  @clib.SList[@kernel.Constr],
  CSubst,
) raise @library.NotFound {
  let ctx = env.named_context_val()
  if env.rel_context().decls.is_empty() {
    let inst = @clib.SList::defaultn(ctx.length(), @clib.SList::empty())
    (ctx, typ, inst, empty_csubst)
  } else {
    let avoid = ctx.ids()
    // move the rel context to a named context and extend the named instance
    // with vars of the rel context; we do keep the instances corresponding
    // to local definitions
    let init = { ext_subst: empty_csubst, ext_avoid: avoid, ext_ctx: ctx, }
    let ext = rel_fold_outside(
      (d, acc) => push_rel_decl_to_named_context(env, sigma, d, acc),
      env.rel_context(),
      init~,
    )
    let inst = default_ext_instance(ext)
    (ext.ext_ctx, csubst_subst(sigma, ext.ext_subst, typ), inst, ext.ext_subst)
  }
}

///|
/// Evarutil.ext_named_context_of_env
pub fn ext_named_context_of_env(
  env : @kernel.Env,
  sigma : EvarMap,
) -> ExtNamedContext raise @library.NotFound {
  let avoid = env.named_context_val().ids()
  let init = {
    ext_subst: empty_csubst,
    ext_avoid: avoid,
    ext_ctx: env.named_context_val(),
  }
  rel_fold_outside(
    (d, acc) => push_rel_decl_to_named_context(env, sigma, d, acc),
    rel_context(env),
    init~,
  )
}

// Entry points to define new evars -----------------------------------------------

///|
/// Evarutil.new_pure_evar (= Evd.new_pure_evar)
pub fn new_pure_evar(
  src? : (@lib.Loc?, EvarKind),
  filter? : Filter,
  relevance~ : @kernel.Relevance,
  abstract_arguments? : @list.List[Abstraction],
  candidates? : Array[@kernel.Constr],
  name? : (String, Bool),
  parent? : Int32,
  typeclass_candidate? : Bool,
  rrpat? : Bool,
  sign : @kernel.NamedContextVal,
  evd : EvarMap,
  typ : @kernel.Constr,
) -> (EvarMap, Int32) {
  evd.new_pure_evar(
    src?,
    filter?,
    relevance~,
    abstract_arguments?,
    candidates?,
    name?,
    parent?,
    typeclass_candidate?,
    rrpat?,
    sign,
    typ,
  )
}

///|
/// Evarutil.next_evar_name
pub fn next_evar_name(naming : IntroPatternNamingExpr) -> (String, Bool)? {
  match naming {
    IntroAnonymous => None
    IntroFresh(id) => Some((id, true))
    IntroIdentifier(id) => Some((id, false))
  }
}

///|
/// Evarutil.new_evar: declares a new existential in [env] with type [typ],
/// the environment being converted into the signature of the evar.
pub fn new_evar(
  src? : (@lib.Loc?, EvarKind),
  filter? : Filter,
  relevance? : @kernel.Relevance,
  abstract_arguments? : @list.List[Abstraction],
  candidates? : Array[@kernel.Constr],
  naming~ : IntroPatternNamingExpr = IntroAnonymous,
  parent? : Int32,
  typeclass_candidate? : Bool,
  rrpat? : Bool,
  env : @kernel.Env,
  evd : EvarMap,
  typ : @kernel.Constr,
) -> (EvarMap, @kernel.Constr) raise @library.NotFound {
  let name = next_evar_name(naming)
  let (sign, typ2, instance, subst) = push_rel_context_to_named_context(
    env, evd, typ,
  )
  let candidates = match candidates {
    None => None
    Some(l) => Some(l.map(c => csubst_subst(evd, subst, c)))
  }
  let instance = match filter {
    None => instance
    Some(filter) => filter.filter_slist(instance)
  }
  let relevance = match relevance {
    Some(r) => r
    None => ERelevance::relevant() // FIXME: relevant_of_type not defined yet
  }
  let (evd, evk) = evd.new_pure_evar(
    src?,
    filter?,
    relevance~,
    abstract_arguments?,
    candidates?,
    name?,
    parent?,
    typeclass_candidate?,
    rrpat?,
    sign,
    typ2,
  )
  (evd, mk_evar((evk, instance)))
}

///|
/// Evarutil.new_type_evar
pub fn new_type_evar(
  src? : (@lib.Loc?, EvarKind),
  filter? : Filter,
  naming? : IntroPatternNamingExpr,
  env : @kernel.Env,
  evd : EvarMap,
  rigid : Rigid,
) -> (EvarMap, (@kernel.Constr, @kernel.Sort)) raise {
  let (evd2, s) = evd.new_sort_variable(rigid)
  let relevance = ESorts::relevance_of_sort(s)
  let (evd2, e) = new_evar(
    src?,
    filter?,
    relevance~,
    naming?,
    typeclass_candidate=false,
    env,
    evd2,
    mk_sort(s),
  )
  (evd2, (e, s))
}

///|
/// Evarutil.new_Type
pub fn new_Type(
  rigid~ : Rigid = univ_flexible,
  evd : EvarMap,
) -> (EvarMap, @kernel.Constr) raise {
  let (evd, s) = evd.new_sort_variable(rigid)
  (evd, mk_sort(s))
}

// Safe interface to unification problems ---------------------------------------------

///|
/// Evarutil.unification_pb
pub type UnificationPb = (
  @kernel.ConvPb,
  @kernel.Env,
  @kernel.Constr,
  @kernel.Constr,
)

///|
fn eq_unification_pb(
  evd : EvarMap,
  p1 : UnificationPb,
  p2 : UnificationPb,
) -> Bool {
  let (pbty, env, t1, t2) = p1
  let (pbty2, env2, t12, t22) = p2
  pbty == pbty2 &&
  physical_equal(env, env2) &&
  eq_constr_e(evd, t1, t12) &&
  eq_constr_e(evd, t2, t22)
}

///|
/// Evarutil.add_unification_pb: adds a unification problem to [evd] if not
/// already present (at the end of the list if [tail]).
pub fn add_unification_pb(
  tail~ : Bool = false,
  pb : UnificationPb,
  evd : EvarMap,
) -> EvarMap {
  let conv_pbs = evd.conv_pbs()
  if !conv_pbs.any(p => eq_unification_pb(evd, pb, p)) {
    evd.add_conv_pb(tail~, pb)
  } else {
    evd
  }
}

///|
/// Evarutil.generalize_evar_over_rels: assumes an evar with identity
/// instance and generalizes it over only the de Bruijn part of the context.
pub fn generalize_evar_over_rels(
  sigma : EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise @library.NotFound {
  let evi = sigma.find_undefined(ev.0)
  let args = expand_existential(sigma, ev)
  let sign = evar_hyps(evi).env_named_ctx.to_array()
  guard args.length() == sign.length() else {
    abort("generalize_evar_over_rels: Invalid_argument")
  }
  let mut c = evar_concl(evi)
  let mut inst : @list.List[@kernel.Constr] = @list.List([])
  for i, a in args {
    if is_rel(sigma, a) {
      c = mk_named_prod_or_letin(sigma, sign[i], c)
      inst = inst.prepend(a)
    }
  }
  (c, inst)
}

// Removing a dependency in an evar --------------------------------------------------

///|
/// Evarutil.clear_dependency_error
pub(all) enum ClearDependencyErrorKind {
  OccurHypInSimpleClause(String?)
  EvarTypingBreak((Int32, @clib.SList[@kernel.Constr]))
  NoCandidatesLeft(Int32)
}

///|
/// Evarutil.ClearDependencyError
pub(all) suberror ClearDependencyError {
  ClearDependencyError(String, ClearDependencyErrorKind, @kernel.GlobRef?)
}

///|
priv suberror Depends {
  Depends(String)
}

///|
fn set_of_evctx(
  l : @list.List[@kernel.NamedDecl],
) -> @sorted_set.SortedSet[String] {
  l.fold(init=@sorted_set.SortedSet::empty(), (s, decl) => s.insert(decl.id()))
}

///|
fn filter_effective_candidates(
  evd : EvarMap,
  evi : EvarInfo,
  filter : Filter,
  candidates : Array[@kernel.Constr],
) -> Array[@kernel.Constr] {
  let ids = set_of_evctx(filter.filter_list(evar_context(evi)))
  candidates.filter(a => collect_vars(evd, a).is_subset(ids))
}

///|
/// Evarutil.restrict_evar: restricts an undefined evar according to a
/// (sub)filter and candidates. Raises [ClearDependencyError] with
/// [NoCandidatesLeft] if the filter turns the candidates into an empty list.
pub fn restrict_evar(
  evd : EvarMap,
  evk : Int32,
  filter : Filter,
  candidates : Array[@kernel.Constr]?,
) -> (EvarMap, Int32) raise {
  let evar_info = evd.find_undefined(evk)
  let candidates = match candidates {
    None => None
    Some(l) => Some(filter_effective_candidates(evd, evar_info, filter, l))
  }
  match candidates {
    Some([]) => raise ClearDependencyError("blah", NoCandidatesLeft(evk), None) // FIXME
    _ => evd.restrict(evk, filter, candidates?)
  }
}

///|
/// Evarutil.vars_of_global
pub fn vars_of_global(
  env : @kernel.Env,
  sigma : EvarMap,
  gr : @kernel.GlobRef,
) -> @sorted_set.SortedSet[String] raise {
  match gr {
    ConstRef(_) => {
      let eff = sigma.eval_side_effects()
      if @kernel.is_empty_private_constants(seff_private(eff)) {
        env.vars_of_global(gr)
      } else {
        let senv = get_senv_side_effects(eff)
        @kernel.env_of_safe_env(senv).vars_of_global(gr)
      }
    }
    VarRef(_) | IndRef(_) | ConstructRef(_) => env.vars_of_global(gr)
  }
}

///|
/// Evarutil.clear_cache
struct ClearCache {
  mut cache : @sorted_map.SortedMap[
    String,
    (@kernel.NamedDecl, @sorted_set.SortedSet[String]),
  ]
}

///|
/// Evarutil.make_clear_cache
pub fn make_clear_cache() -> ClearCache {
  { cache: @sorted_map.SortedMap::empty(), }
}

///|
fn decl_vars(
  cache : ClearCache,
  env : @kernel.Env,
  sigma : EvarMap,
  decl : @kernel.NamedDecl,
) -> @sorted_set.SortedSet[String] raise {
  let id = decl.id()
  match cache.cache.get(id) {
    Some((decl2, vars)) if physical_equal(decl2, decl) => vars
    _ => {
      let mut has_evar = false
      fn vars(
        acc : @sorted_set.SortedSet[String],
        c : @kernel.Constr,
      ) -> @sorted_set.SortedSet[String] raise {
        match dest_ref_opt(sigma, c) {
          Some((gr, _)) => vars_of_global(env, sigma, gr).union(acc)
          None => {
            if is_evar(sigma, c) {
              has_evar = true
            }
            fold_e(sigma, vars, acc, c)
          }
        }
      }

      let ans = match decl {
        NLocalAssum(_, _, t) => vars(@sorted_set.SortedSet::empty(), t)
        NLocalDef(_, _, b, t) =>
          vars(vars(@sorted_set.SortedSet::empty(), b), t)
      }
      if !has_evar {
        cache.cache = cache.cache.insert(id, (decl, ans))
      }
      ans
    }
  }
}

///|
fn check_decl_vars(
  cache : ClearCache,
  env : @kernel.Env,
  sigma : EvarMap,
  ids : @sorted_map.SortedMap[String, String],
  decl : @kernel.NamedDecl,
) -> Unit raise {
  let vars = decl_vars(cache, env, sigma, decl)
  // [Id.Map.iter]: in [Id.compare] order
  for b in @kernel.id_map_bindings(ids) {
    let id = b.0
    if vars.contains(id) {
      raise Depends(id)
    }
  }
}

///|
/// Returns a new constr where all the evars have been "cleaned" (i.e. the
/// hypotheses [ids] have been removed from the contexts of evars). [global]
/// should be true iff some variable of [ids] is a section variable.
fn check_and_clear_in_constr_main(
  cache : ClearCache,
  env : @kernel.Env,
  evdref : Ref[EvarMap],
  err : ClearDependencyErrorKind,
  ids : @sorted_set.SortedSet[String],
  global : Bool,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  match kind(evdref.val, c) {
    Var(id2) =>
      if ids.contains(id2) {
        raise ClearDependencyError(id2, err, None)
      } else {
        c
      }
    Const(_) | Ind(_) | Construct(_) as rf => {
      if global {
        let r : @kernel.GlobRef = match rf {
          Const(c, _) => ConstRef(c)
          Ind(ind, _) => IndRef(ind)
          Construct(c, _) => ConstructRef(c)
          _ => abort("check_and_clear_in_constr")
        }
        // [Id.Set.iter]: in [Id.compare] order
        for id2 in @kernel.id_set_elements(vars_of_global(env, evdref.val, r)) {
          if ids.contains(id2) {
            raise ClearDependencyError(id2, err, Some(r))
          }
        }
      }
      c
    }
    Evar(evk, l) => {
      // We check for dependencies to elements of ids in the evar_info
      // corresponding to e and in the instance of arguments. Concurrently,
      // we build a new evar corresponding to e where hypotheses of ids have
      // been removed
      let ev = (evk, l)
      let evi = evdref.val.find_undefined(evk)
      let ctxt = evar_filtered_context(evi).to_array()
      let args = l.to_array()
      guard ctxt.length() == args.length() else {
        abort("check_and_clear_in_constr: ill-formed instance")
      }
      let mut ri : @sorted_map.SortedMap[String, String] = @sorted_map.SortedMap::empty()
      let filter = Array::make(ctxt.length(), true)
      // The OCaml fold handles the outermost hypotheses first.
      for i = ctxt.length() - 1; i >= 0; i = i - 1 {
        let h = ctxt[i]
        try {
          // Check if some id to clear occurs in the instance a of rid in ev
          // and remember the dependency
          let a = match args[i] {
            None => @sorted_set.SortedSet::singleton(h.id())
            Some(a) => collect_vars(evdref.val, a)
          }
          // [Id.Set.iter]: in [Id.compare] order
          for id in @kernel.id_set_elements(a) {
            if ids.contains(id) {
              raise Depends(id)
            }
          }
          // Check if some rid to clear in the context of ev has dependencies
          // in another hyp of the context of ev and transitively remember
          // the dependency
          if !ri.is_empty() {
            check_decl_vars(cache, env, evdref.val, ri, h)
          }
          // No dependency at all, we can keep this ev's context hyp
        } catch {
          Depends(id) => {
            ri = ri.insert(h.id(), id)
            filter[i] = false
          }
          e => raise e
        }
      }
      if ri.is_empty() {
        c
      } else {
        // Check if some rid to clear in the context of ev has dependencies in
        // the type of ev and adjust the source of the dependency
        let nids = ri
          .keys()
          .fold(init=@sorted_set.SortedSet::empty(), (s, k) => s.insert(k))
        let env2 = evar_filtered_env(env, evi)
        let global2 = nids.iter().any(id => is_section_variable_env(env2, id))
        let concl = evar_concl(evi)
        let _nconcl = check_and_clear_in_constr_main(
          cache,
          env2,
          evdref,
          EvarTypingBreak(ev),
          nids,
          global2,
          concl,
        ) catch {
          ClearDependencyError(rid, err, where_) =>
            raise ClearDependencyError(
              match ri.get(rid) {
                Some(x) => x
                None => abort("check_and_clear_in_constr: Not_found")
              },
              err,
              where_,
            )
          e => raise e
        }
        let origfilter = evar_filter(evi)
        let filter = origfilter.apply_subfilter(filter)
        let evd = evdref.val
        let candidates = evar_candidates(evi)
        let (evd, _) = restrict_evar(evd, evk, filter, candidates)
        evdref.val = evd
        evdref.val.existential_value(ev) catch {
          _ => abort("check_and_clear_in_constr: NotInstantiatedEvar")
        }
      }
    }
    // (not in upstream: deep applications by a loop)
    App(_) as tv =>
      @kernel.map_app_spine_view(tv, c => kind(evdref.val, c), _ => true, c => {
        check_and_clear_in_constr_main(cache, env, evdref, err, ids, global, c)
      })
    _ =>
      map_e(
        evdref.val,
        c => {
          check_and_clear_in_constr_main(
            cache, env, evdref, err, ids, global, c,
          )
        },
        c,
      )
  }
}

///|
/// clear_hyps_in_evi erases hypotheses ids in hyps, checking if some
/// hypothesis does not depend on a element of ids, and erases ids in the
/// contexts of the evars occurring in evi.
fn clear_hyps_in_evi_main(
  env : @kernel.Env,
  sigma : EvarMap,
  hyps : @kernel.NamedContextVal,
  terms : Array[@kernel.Constr],
  ids : @sorted_set.SortedSet[String],
) -> (EvarMap, @kernel.NamedContextVal, Array[@kernel.Constr]) raise {
  let evdref = Ref(sigma)
  let cache = make_clear_cache()
  let global = ids.iter().any(id => is_section_variable_env(env, id))
  let terms2 = []
  for t in terms {
    terms2.push(
      check_and_clear_in_constr_main(
        cache,
        env,
        evdref,
        OccurHypInSimpleClause(None),
        ids,
        global,
        t,
      ),
    )
  }
  let check_context = (status : @kernel.VarStatus, decl : @kernel.NamedDecl) => {
    let err = OccurHypInSimpleClause(Some(decl.id()))
    let f = (c : @kernel.Constr) => {
      check_and_clear_in_constr_main(cache, env, evdref, err, ids, global, c)
    }
    (status, decl.map(f))
  }
  let nhyps = @kernel.remove_hyps(ids, check_context, hyps)
  (evdref.val, nhyps, terms2)
}

///|
/// Evarutil.check_and_clear_in_constr
pub fn check_and_clear_in_constr(
  cache? : ClearCache,
  env : @kernel.Env,
  evd : EvarMap,
  err : ClearDependencyErrorKind,
  ids : @sorted_set.SortedSet[String],
  c : @kernel.Constr,
) -> EvarMap raise {
  let cache = match cache {
    None => make_clear_cache()
    Some(cache) => cache
  }
  let evdref = Ref(evd)
  let global = ids.iter().any(id => is_section_variable_env(env, id))
  check_and_clear_in_constr_main(cache, env, evdref, err, ids, global, c)
  |> ignore
  evdref.val
}

///|
/// Evarutil.clear_hyps_in_evi
pub fn clear_hyps_in_evi(
  env : @kernel.Env,
  sigma : EvarMap,
  hyps : @kernel.NamedContextVal,
  concl : @kernel.Constr,
  ids : @sorted_set.SortedSet[String],
) -> (EvarMap, @kernel.NamedContextVal, @kernel.Constr) raise {
  let (sigma, nhyps, terms) = clear_hyps_in_evi_main(
    env,
    sigma,
    hyps,
    [concl],
    ids,
  )
  (sigma, nhyps, terms[0])
}

///|
/// Evarutil.clear_hyps2_in_evi
pub fn clear_hyps2_in_evi(
  env : @kernel.Env,
  sigma : EvarMap,
  hyps : @kernel.NamedContextVal,
  t : @kernel.Constr,
  concl : @kernel.Constr,
  ids : @sorted_set.SortedSet[String],
) -> (EvarMap, @kernel.NamedContextVal, @kernel.Constr, @kernel.Constr) raise {
  let (sigma, nhyps, terms) = clear_hyps_in_evi_main(
    env,
    sigma,
    hyps,
    [t, concl],
    ids,
  )
  (sigma, nhyps, terms[0], terms[1])
}

///|
/// Evarutil.advance: [Some(g')] if [g'] is undefined and is the current
/// avatar of [g] (for instance [g] was changed by [clear] into [g']);
/// [None] if [g] has been (partially) solved.
pub fn advance(sigma : EvarMap, evk : Int32) -> Int32? {
  if sigma.is_undefined(evk) {
    Some(evk)
  } else {
    match sigma.is_aliased_evar(evk) {
      Some(evk) => advance(sigma, evk)
      None => None
    }
  }
}

///|
/// Evarutil.reachable_from_evars: the evars reachable from [evars] by
/// restriction or evar-evar unifications in [sigma].
pub fn reachable_from_evars(
  sigma : EvarMap,
  evars : @sorted_set.SortedSet[Int32],
) -> @sorted_set.SortedSet[Int32] {
  let aliased = sigma.get_aliased_evars()
  fn search(
    evk : Int32,
    visited : @sorted_set.SortedSet[Int32],
  ) -> @sorted_set.SortedSet[Int32] {
    if visited.contains(evk) {
      visited
    } else {
      let visited = visited.insert(evk)
      match aliased.get(evk) {
        Some(evk2) => search(evk2, visited)
        None => visited
      }
    }
  }

  evars
  .iter()
  .fold(init=@sorted_set.SortedSet::empty(), (visited, evk) => {
    search(evk, visited)
  })
}

///|
/// Evarutil.undefined_evars_of_term: the undefined evars of [t], the
/// defined evars being traversed.
pub fn undefined_evars_of_term(
  evd : EvarMap,
  t : @kernel.Constr,
) -> @sorted_set.SortedSet[Int32] {
  fn evrec(
    acc : @sorted_set.SortedSet[Int32],
    c : @kernel.Constr,
  ) -> @sorted_set.SortedSet[Int32] {
    match kind(evd, c) {
      Evar(n, l) => {
        let acc = acc.insert(n)
        l.skip_fold(init=acc, evrec)
      }
      // (not in upstream: deep applications by a loop)
      App(_) => @kernel.fold_app_spine(c => kind(evd, c), evrec, acc, c)
      _ => fold_e(evd, evrec, acc, c)
    }
  }

  evrec(@sorted_set.SortedSet::empty(), t)
}

///|
fn named_decl_fold_constr_acc(
  f : (@kernel.Constr, @sorted_set.SortedSet[Int32]) -> @sorted_set.SortedSet[
    Int32,
  ],
  decl : @kernel.NamedDecl,
  acc : @sorted_set.SortedSet[Int32],
) -> @sorted_set.SortedSet[Int32] {
  // NamedDecl.fold_constr: the body (if any), then the type
  match decl {
    NLocalAssum(_, _, t) => f(t, acc)
    NLocalDef(_, _, b, t) => f(t, f(b, acc))
  }
}

///|
/// Evarutil.undefined_evars_of_named_context
pub fn undefined_evars_of_named_context(
  evd : EvarMap,
  nc : @list.List[@kernel.NamedDecl],
) -> @sorted_set.SortedSet[Int32] {
  let arr = nc.to_array()
  let mut acc : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    acc = named_decl_fold_constr_acc(
      (c, s) => s.union(undefined_evars_of_term(evd, c)),
      arr[i],
      acc,
    )
  }
  acc
}

///|
/// Evarutil.undefined_evars_cache
struct UndefinedEvarsCache {
  mut cache : @sorted_map.SortedMap[
    String,
    Ref[(@kernel.NamedDecl, @sorted_set.SortedSet[Int32])],
  ]
}

///|
/// Evarutil.create_undefined_evars_cache
pub fn create_undefined_evars_cache() -> UndefinedEvarsCache {
  { cache: @sorted_map.SortedMap::empty(), }
}

///|
fn named_decl_phys_equal(
  d1 : @kernel.NamedDecl,
  d2 : @kernel.NamedDecl,
) -> Bool {
  match (d1, d2) {
    (NLocalAssum(id1, r1, t1), NLocalAssum(id2, r2, t2)) =>
      id1 == id2 && r1 == r2 && physical_equal(t1, t2)
    (NLocalDef(id1, r1, b1, t1), NLocalDef(id2, r2, b2, t2)) =>
      id1 == id2 && r1 == r2 && physical_equal(b1, b2) && physical_equal(t1, t2)
    _ => false
  }
}

///|
fn cached_evar_of_hyp(
  cache : UndefinedEvarsCache?,
  sigma : EvarMap,
  decl : @kernel.NamedDecl,
  accu : @sorted_set.SortedSet[Int32],
) -> @sorted_set.SortedSet[Int32] {
  let fold = (c : @kernel.Constr, acc : @sorted_set.SortedSet[Int32]) => {
    undefined_evars_of_term(sigma, c).union(acc)
  }
  match cache {
    None => named_decl_fold_constr_acc(fold, decl, accu)
    Some(cache) => {
      let id = decl.id()
      let r = cache.cache.get(id)
      let evs = match r {
        Some(rf) if named_decl_phys_equal(decl, rf.val.0) => rf.val.1
        _ => {
          let evs = named_decl_fold_constr_acc(
            fold,
            decl,
            @sorted_set.SortedSet::empty(),
          )
          match r {
            None => cache.cache = cache.cache.insert(id, Ref((decl, evs)))
            Some(rf) => rf.val = (decl, evs)
          }
          evs
        }
      }
      evs.union(accu)
    }
  }
}

///|
/// Evarutil.filtered_undefined_evars_of_evar_info
pub fn filtered_undefined_evars_of_evar_info(
  cache? : UndefinedEvarsCache,
  sigma : EvarMap,
  evi : EvarInfo,
) -> @sorted_set.SortedSet[Int32] {
  let accu = match evar_body(evi) {
    EvarEmpty => undefined_evars_of_term(sigma, evar_concl(evi))
    EvarDefined(b) => evars_of_term(sigma, b)
  }
  let ctxt = evar_filtered_context(evi).to_array()
  let mut accu = accu
  for i = ctxt.length() - 1; i >= 0; i = i - 1 {
    accu = cached_evar_of_hyp(cache, sigma, ctxt[i], accu)
  }
  accu
}

///|
/// Evarutil.occur_evar_upto: a more complete version of
/// [Termops.occur_evar], looking recursively into the evar map.
pub fn occur_evar_upto(sigma : EvarMap, n : Int32, c : @kernel.Constr) -> Bool {
  fn occur_rec(c : @kernel.Constr) -> Unit raise TermopsOccur {
    match kind(sigma, c) {
      Evar(evk, _) => if evk == n { raise TermopsOccur }
      // (not in upstream: deep applications by a loop)
      App(_) =>
        @kernel.fold_app_spine(
          c => kind(sigma, c),
          (_, c) => occur_rec(c),
          (),
          c,
        )
      _ => iter_e(sigma, occur_rec, c)
    }
  }

  try {
    occur_rec(c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// Evarutil.judge_of_new_Type
pub fn judge_of_new_Type(evd : EvarMap) -> (EvarMap, @kernel.Judgment) raise {
  let (evd2, s) = evd.new_sort_variable(univ_rigid)
  (evd2, { uj_val: mk_sort(s), uj_type: mk_sort(ESorts::super_(evd2, s)), })
}

///|
/// Evarutil.subterm_source
pub fn subterm_source(
  evk : Int32,
  where_? : SubevarKind,
  src : (@lib.Loc?, EvarKind),
) -> (@lib.Loc?, EvarKind) {
  let (loc, k) = src
  let evk = match k {
    SubEvar(None, evk2) if where_ is None => evk2
    _ => evk
  }
  (loc, SubEvar(where_, evk))
}

///|
fn evarutil_add_constraints(
  sigma : EvarMap,
  c : UnivProblemSet,
) -> Result[EvarMap, @kernel.UniverseInconsistency] raise {
  Ok(sigma.add_constraints(c)) catch {
    @kernel.UniverseInconsistency(_) as p => Err(p)
    e => raise e
  }
}

///|
/// Evarutil.compare_cumulative_instances: [Ok(sigma')] where [sigma'] is
/// [sigma] augmented with universe constraints such that [u1 cv_pb? u2]
/// according to [variances] (flexible universes in irrelevant positions
/// being unified if possible), [Err(p)] when this is impossible.
pub fn evarutil_compare_cumulative_instances(
  cv_pb : @kernel.ConvPb,
  variances : Array[@kernel.Variance],
  u : @kernel.Instance,
  u2 : @kernel.Instance,
  sigma : EvarMap,
) -> Result[EvarMap, @kernel.UniverseInconsistency] raise {
  let qcstrs = enforce_eq_qualities(u.quals, u2.quals, UnivProblemSet::empty())
  let sigma = match evarutil_add_constraints(sigma, qcstrs) {
    Err(p) => return Err(p)
    Ok(sigma) => sigma
  }
  let mut cstrs : @kernel.UnivConstraints = @sorted_set.SortedSet::empty()
  let mut soft = UnivProblemSet::empty()
  guard variances.length() == u.univs.length() &&
    u.univs.length() == u2.univs.length() else {
    abort("compare_cumulative_instances: Array.fold_left3")
  }
  for i, v in variances {
    let l = u.univs[i]
    let l2 = u2.univs[i]
    match v {
      VIrrelevant => soft = soft.add(UWeak(l, l2))
      VCovariant if cv_pb is CUMUL =>
        cstrs = cstrs.insert({ left: l, kind: Le, right: l2, })
      VCovariant | VInvariant =>
        cstrs = cstrs.insert({ left: l, kind: Eq, right: l2, })
    }
  }
  let sigma = sigma.add_univ_constraints(cstrs) catch {
    @kernel.UniverseInconsistency(_) as p => return Err(p)
    e => raise e
  }
  Ok(sigma.add_constraints(soft))
}

///|
/// Evarutil.compare_constructor_instances: the constructor instances are
/// unified only weakly (an opportunity to unify universes).
pub fn compare_constructor_instances(
  evd : EvarMap,
  u : @kernel.Instance,
  u2 : @kernel.Instance,
) -> Result[EvarMap, @kernel.UniverseInconsistency] raise {
  let qcstrs = enforce_eq_qualities(u.quals, u2.quals, UnivProblemSet::empty())
  let evd = match evarutil_add_constraints(evd, qcstrs) {
    Err(p) => return Err(p)
    Ok(evd) => evd
  }
  let mut soft = UnivProblemSet::empty()
  guard u.univs.length() == u2.univs.length() else {
    abort("compare_constructor_instances: Array.fold_left2")
  }
  for i, l in u.univs {
    soft = soft.add(UWeak(l, u2.univs[i]))
  }
  Ok(evd.add_constraints(soft))
}

///|
fn kind_nocast_upto(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  // Constr.kind_nocast_gen: also flattens applications through casts
  match kind_upto(sigma, c) {
    Cast(c, _, _) => kind_nocast_upto(sigma, c)
    App(h, outer) as k =>
      match kind_nocast_upto(sigma, h) {
        App(h2, inner) => App(h2, inner + outer)
        _ => k
      }
    k => k
  }
}

///|
/// Evarutil.eq_constr_univs_test: equality of [t] and [u] up to existential
/// variable instantiation and equalisable universes; [t] is interpreted in
/// [evd] while [u] is interpreted in [extended_evd].
pub fn eq_constr_univs_test(
  evd~ : EvarMap,
  extended_evd~ : EvarMap,
  t : @kernel.Constr,
  u : @kernel.Constr,
) -> Bool {
  let eq_universes = (
    _ : (@kernel.GlobRef, Int32)?,
    u1 : @kernel.Instance,
    u2 : @kernel.Instance,
  ) => EInstance::equal(extended_evd, u1, u2)
  let eq_sorts = (s1 : @kernel.Sort, s2 : @kernel.Sort) => {
    ESorts::equal(extended_evd, s1, s2)
  }
  fn eq_constr2(nargs : Int32, m : @kernel.Constr, n : @kernel.Constr) -> Bool {
    // (not in upstream: deep applications by a loop)
    @kernel.eq_app_spine(
      c => kind_nocast_upto(evd, c),
      c => kind_nocast_upto(extended_evd, c),
      false,
      eq_constr2,
      (nargs, m, n) => {
        @kernel.compare_head_gen_leq_with(
          eq_universes,
          eq_sorts,
          (e1, e2) => {
            eq_existential_e(evd, (c1, c2) => eq_constr2(0, c1, c2), e1, e2)
          },
          eq_constr2,
          eq_constr2,
          nargs,
          kind_nocast_upto(evd, m),
          kind_nocast_upto(extended_evd, n),
        )
      },
      nargs,
      m,
      n,
    )
  }

  eq_constr2(0, t, u)
}
