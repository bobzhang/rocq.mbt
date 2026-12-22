// Port of pretyping/detyping.ml (part 1): turning terms back into
// glob_constr.
//
// Deviations:
// * The phantom parameter of [glob_constr_g] is dropped (see
//   glob_term.mbt), so ['a delay] is the plain enum [Delay] ([Now] /
//   [Later]); [Later] builds [DAst.delay] nodes as in OCaml.
// * [Namegen.Generator.input] ([('g Generator.t * 'g)]) is the tuple
//   [(@engine.Generator[G], G)]; the existential [Avoid.Nice] constructor is
//   encoded by a record of closures over the generator and its state
//   ([DetypingNice]).
// * [detyping_flags] is the private struct [DetypingFlg]; the
//   [names_context * env] pairs are [(@list.List[@kernel.Name],
//   @kernel.Env)] tuples.
// * [PrintingLet] ([Goptions.MakeRefTable(PrintingCasesLet)]) is the table
//   [printing_let], declared at initialisation.
// * Error handling: [RobustExpand] checks explicitly the conditions under which the
//   OCaml code raises (missing inductive, length mismatches) and falls back
//   to the dummy context. In [detype_eqns], the exceptions caught by
//   [with e when CErrors.noncritical e] that [build_tree] can raise are
//   [Exit] (option [Printing Matching] off) and [Not_found] (from
//   [List.index], an unknown evar in [Avoid.compute_name]); all are the
//   private suberror [DetypingFallback]. The
//   [assert false]s (critical in OCaml) are [abort]s. An error other than
//   [RetypeError] raised by [Retyping.expand_projection] /
//   [Retyping.get_sort_quality_of] propagates (uncaught in OCaml): [detype]
//   and its helpers raise. With [Later], the delayed node is a [DAst.delay]
//   thunk, which cannot raise: the error of a node forced in
//   [with_detype_errors] (all of [Constrextern]) is raised at the end of it
//   (elsewhere: an [abort]).
// * [Global.lookup_inductive] / [Environ.projection_repr_*] do not raise:
//   the [with e when !Flags.in_debugger] fallback of the unfolded [Proj]
//   case is taken when [Flags.in_debugger] is set and the inductive is not
//   in the global environment; the [Constant.change_label] fallback of
//   [noparams] (debugger only) is not ported.
// * [Feedback.msg_debug] is [@lib.Feedback::msg_debug].

///|
/// [_ delay]
#derive(Eq, Debug)
pub(all) enum Delay {
  Now
  Later
}

///|
/// [detyping_flags]
priv struct DetypingFlg {
  flg : DetypeFlags
  flg_isgoal : Bool
}

///|
fn dt_nongoal(f : DetypingFlg) -> DetypingFlg {
  { ..f, flg_isgoal: false, }
}

///|
/// [Not_found] / [Exit] caught by [detype_eqns].
priv suberror DetypingFallback

///|
/// [names_context * env]
type DtEnv = (@list.List[@kernel.Name], @kernel.Env)

// ---------------------------------------------------------------------------
// RobustExpand: reimplementation of kernel case expansion functions in a
// more lenient way.

///|
fn dt_instantiate_context(
  u : @kernel.Instance,
  subst : Array[@kernel.Constr],
  nas : Array[@kernel.BinderAnnot],
  ctx : @list.List[@kernel.RelDecl],
) -> @kernel.RelContext? {
  let decls = ctx.to_array()
  if nas.length() != decls.length() {
    return None
  }
  let n = decls.length()
  let out : Array[@kernel.RelDecl] = []
  for k, d in decls {
    let i = n - 1 - k
    match d {
      LocalAssum(_, ty) => {
        let ty = @kernel.substnl(subst, i, @kernel.subst_instance_constr(u, ty))
        out.push(LocalAssum(nas[i], ty))
      }
      LocalDef(_, ty, bdy) => {
        let ty = @kernel.substnl(subst, i, @kernel.subst_instance_constr(u, ty))
        let bdy = @kernel.substnl(
          subst,
          i,
          @kernel.subst_instance_constr(u, bdy),
        )
        out.push(LocalDef(nas[i], ty, bdy))
      }
    }
  }
  Some({ decls: @list.List(out), })
}

///|
fn dt_dummy_context(nas : Array[@kernel.BinderAnnot]) -> @kernel.RelContext {
  // List.rev (Array.map_to_list dummy nas)
  {
    decls: @list.List(
      nas.map(na => @kernel.RelDecl::LocalAssum(na, @engine.mk_prop)),
    ).rev(),
  }
}

///|
fn dt_param_subst(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  u : @kernel.Instance,
  params : Array[@kernel.Constr],
) -> (@kernel.OneInductiveBody, Array[@kernel.Constr])? {
  if !env.mem_mind(ind.mind) {
    return None
  }
  let mib = env.lookup_mind(ind.mind)
  if ind.idx < 0 || ind.idx >= mib.mind_packets.length() {
    return None
  }
  let mip = mib.mind_packets[ind.idx]
  let paramdecl = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
  if params.length() != paramdecl.nhyps() {
    return None
  }
  Some((mip, @kernel.subst_of_rel_context_instance(paramdecl, params)))
}

///|
/// [RobustExpand.return_clause]
fn dt_robust_return_clause(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  u : @kernel.Instance,
  params : Array[@kernel.Constr],
  p : @kernel.CaseReturn,
) -> (@kernel.RelContext, @kernel.Constr) {
  let nas = p.names
  let res = match dt_param_subst(env, ind, u, params) {
    None => None
    Some((mip, paramsubst)) => {
      let arity = mip.mind_arity_ctxt.decls
      if mip.mind_nrealdecls > arity.length() {
        None
      } else {
        let realdecls = arity.take(mip.mind_nrealdecls)
        let self_ = {
          let args = mip.mind_arity_ctxt.instance(0)
          let (lq, lu) = u.length()
          let inst = @kernel.Instance::abstract_instance(lq, lu)
          @kernel.mk_app(Ind(ind, inst), args)
        }
        let na : @kernel.BinderAnnot = {
          name: Anonymous,
          relevance: mip.mind_relevance,
        }
        let realdecls = realdecls.prepend(LocalAssum(na, self_))
        dt_instantiate_context(u, paramsubst, nas, realdecls)
      }
    }
  }
  match res {
    Some(ctx) => (ctx, p.body)
    None => (dt_dummy_context(nas), p.body)
  }
}

///|
/// [RobustExpand.branch]
fn dt_robust_branch(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  cstr : @kernel.Constructor,
  u : @kernel.Instance,
  params : Array[@kernel.Constr],
  br : @kernel.CaseBranch,
) -> (@kernel.RelContext, @kernel.Constr) {
  let nas = br.names
  let i = cstr.idx
  let res = match dt_param_subst(env, cstr.ind, u, params) {
    None => None
    Some((mip, paramsubst)) =>
      if i - 1 < 0 ||
        i - 1 >= mip.mind_nf_lc.length() ||
        i - 1 >= mip.mind_consnrealdecls.length() {
        None
      } else {
        let (ctx, _) = mip.mind_nf_lc[i - 1]
        let n = mip.mind_consnrealdecls[i - 1]
        if n > ctx.length() {
          None
        } else {
          dt_instantiate_context(u, paramsubst, nas, ctx.decls.take(n))
        }
      }
  }
  match res {
    Some(ctx) => (ctx, br.body)
    None => (dt_dummy_context(nas), br.body)
  }
}

// ---------------------------------------------------------------------------
// Avoid

///|
/// [Avoid.Nice (gen, avoid)]: the generator and its state, hidden behind
/// closures.
priv struct DetypingNice {
  compute : (
    @engine.EvarMap,
    Bool,
    @engine.RenamingFlags,
    @kernel.Name,
    @kernel.Constr,
  ) -> (@kernel.Name, DetypingNice) raise @library.NotFound
  next_name_away : (@kernel.Name) -> (String, DetypingNice)
}

///|
fn[A] dt_nice(gen : @engine.Generator[A], avoid : A) -> DetypingNice {
  {
    compute: (sigma, let_in, rflags, na, c) => {
      let (na, avoid) = if let_in {
        @engine.compute_displayed_let_name_in(
          gen,
          @library.Global::env(),
          sigma,
          rflags,
          avoid,
          na,
        )
      } else {
        @engine.compute_displayed_name_in(
          gen,
          @library.Global::env(),
          sigma,
          rflags,
          avoid,
          na,
          c,
        )
      }
      (na, dt_nice(gen, avoid))
    },
    next_name_away: na => {
      let (id, avoid) = gen.next_name_away(na, avoid)
      (id, dt_nice(gen, avoid))
    },
  }
}

///|
/// [Avoid.t]
priv enum DetypingAvoid {
  Nice(DetypingNice)
  /// Overapproximation of the set of names to avoid. If [(id ↦ s) ∈ m] then
  /// for all subscript [s'] smaller than [s], [add_subscript id s'] needs to
  /// be avoided.
  Fast(@sorted_map.SortedMap[String, @engine.Subscript])
}

///|
fn[A] dt_avoid_make0(
  fast : Bool,
  gen : @engine.Generator[A],
  ids : A,
) -> DetypingAvoid {
  if fast {
    Fast(gen.max_map(ids))
  } else {
    Nice(dt_nice(gen, ids))
  }
}

///|
/// [Avoid.make]
fn[G] dt_avoid_make(
  fast : Bool,
  avoid : (@engine.Generator[G], G)?,
) -> DetypingAvoid {
  match avoid {
    None =>
      dt_avoid_make0(fast, @engine.Generator::fresh(), @engine.Fresh::empty())
    Some((gen, avoid)) => dt_avoid_make0(fast, gen, avoid)
  }
}

///|
fn dt_fresh_id_in(
  id : String,
  avoid : @sorted_map.SortedMap[String, @engine.Subscript],
) -> (String, @sorted_map.SortedMap[String, @engine.Subscript]) {
  let (id, _) = @engine.get_subscript(id)
  // Find the first free subscript for that identifier
  let ss = match avoid.get(id) {
    Some(s) => s.succ()
    None => @engine.subscript_zero
  }
  let avoid = avoid.insert(id, ss)
  (@engine.add_subscript(id, ss), avoid)
}

///|
/// [Avoid.compute_name]
fn dt_compute_name(
  sigma : @engine.EvarMap,
  let_in~ : Bool,
  pattern~ : Bool,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  na : @kernel.Name,
  c : @kernel.Constr,
) -> (@kernel.Name, DetypingAvoid) raise @library.NotFound {
  match avoid {
    Nice(nice) => {
      let rflags : @engine.RenamingFlags = if flags.flg_isgoal {
        RenamingForGoal
      } else if pattern {
        RenamingForCasesPattern(env.0, c)
      } else {
        RenamingElsewhereFor(env.0, c)
      }
      let (na, nice) = (nice.compute)(sigma, let_in, rflags, na, c)
      (na, Nice(nice))
    }
    Fast(avoid) => {
      // In fast mode, we use a dumber algorithm but algorithmically more
      // efficient algorithm that doesn't iterate through the term to find
      // the used constants and variables.
      let id = match na {
        Name(id) => id
        Anonymous =>
          if flags.flg_isgoal {
            @engine.default_non_dependent_ident
          } else if pattern {
            @engine.default_dependent_ident
          } else {
            @engine.default_non_dependent_ident
          }
      }
      let (id, avoid) = dt_fresh_id_in(id, avoid)
      (Name(id), Fast(avoid))
    }
  }
}

///|
/// [Avoid.next_name_away]
fn dt_next_name_away(
  _flags : DetypingFlg,
  na : @kernel.Name,
  avoid : DetypingAvoid,
) -> (String, DetypingAvoid) {
  match avoid {
    Nice(nice) => {
      let (id, nice) = (nice.next_name_away)(na)
      (id, Nice(nice))
    }
    Fast(avoid) => {
      let id = match na {
        Anonymous => @engine.default_non_dependent_ident
        Name(id) => id
      }
      let (id, avoid) = dt_fresh_id_in(id, avoid)
      (id, Fast(avoid))
    }
  }
}

///|
fn dt_set_name(na : @kernel.Name, decl : @kernel.RelDecl) -> @kernel.RelDecl {
  match decl {
    LocalAssum(a, t) => LocalAssum({ ..a, name: na, }, t)
    LocalDef(a, b, t) => LocalDef({ ..a, name: na, }, b, t)
  }
}

///|
/// [add_name decl (nenv, env)]
fn dt_add_name(decl : @kernel.RelDecl, e : DtEnv) -> DtEnv {
  (@engine.add_name(decl.name(), e.0), @engine.push_rel(decl, e.1))
}

///|
/// [List.index Name.equal na l] (1-based), raising [Not_found].
fn dt_index_name(
  na : @kernel.Name,
  l : @list.List[@kernel.Name],
) -> Int32 raise DetypingFallback {
  let mut i = 1
  for x in l {
    if x == na {
      return i
    }
    i += 1
  }
  raise DetypingFallback
}

///|
fn dt_name_fold_add(
  na : @kernel.Name,
  ids : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  match na {
    Name(id) => ids.insert(id)
    Anonymous => ids
  }
}

// ---------------------------------------------------------------------------
// Tools for printing of Cases

///|
fn dt_encode_inductive(
  env : @kernel.Env,
  r : @lib.CAst[@library.FullPath],
) -> (@kernel.Inductive, Array[Int32]) raise {
  let indsp = @library.Nametab::global_inductive(r)
  let constr_lengths = constructors_nrealargs(env, indsp)
  (indsp, constr_lengths)
}

///|
fn dt_isomorphic_to_tuple(lc : Array[Int32]) -> Bool {
  lc.length() == 1
}

///|
fn dt_encode_tuple(
  env : @kernel.Env,
  r : @lib.CAst[@library.FullPath],
) -> @kernel.Inductive raise {
  let (x, lc) = dt_encode_inductive(env, r)
  if !dt_isomorphic_to_tuple(lc) {
    @lib.user_err(
      loc?=r.loc,
      @lib.str("This type cannot be seen as a tuple type."),
    )
  }
  x
}

///|
/// [PrintingLet = Goptions.MakeRefTable(PrintingCasesLet)]: table for Cases
/// printing under a "let" form.
pub let printing_let : @library.Table[@kernel.Inductive] = @library.make_ref_table({
    encode: dt_encode_tuple,
    subst: @kernel.subst_ind,
    check_local: (_, _) => (),
    discharge: i => i,
    printer: printing_inductive_printer,
    key: ["Printing", "Let"],
    title: "Types leading to a pretty-printing of Cases using a `let' form:",
    member_message: (x, b) => {
      @lib.str("Cases on elements of ") +
      printing_inductive_printer(x) +
      @lib.str(
        if b {
          " are printed using a `let' form"
        } else {
          " are not printed using a `let' form"
        },
      )
    },
  },
)

// ---------------------------------------------------------------------------
// univ and sort detyping

///|
fn dt_detype_level_name(
  sigma : @engine.EvarMap,
  l : @kernel.Level,
) -> GlobSortName {
  if l.is_set() {
    GSet
  } else {
    match sigma.ustate().id_of_level(l) {
      Some(id) => GLocalUniv(@lib.CAst::make(id))
      None => GUniv(l)
    }
  }
}

///|
fn dt_detype_level(sigma : @engine.EvarMap, l : @kernel.Level) -> GlobLevel {
  UNamed(dt_detype_level_name(sigma, l))
}

///|
fn dt_detype_qvar(sigma : @engine.EvarMap, q : @kernel.QVar) -> GlobQuality {
  match sigma.ustate().id_of_qvar(q) {
    Some(id) => GLocalQVar(@lib.CAst::make(Name(id)))
    None => GQuality(QVar(q))
  }
}

///|
fn dt_detype_quality(
  sigma : @engine.EvarMap,
  q : @kernel.Quality,
) -> GlobQuality {
  match q {
    QConstant(_) | QGlobal(_) => GQuality(q)
    QVar(q) => dt_detype_qvar(sigma, q)
  }
}

///|
fn dt_detype_universe(
  sigma : @engine.EvarMap,
  u : @kernel.Universe,
) -> GlobSortGen[@list.List[(GlobSortName, Int32)]] {
  UNamed(@list.List(u.repr().map(p => (dt_detype_level_name(sigma, p.0), p.1))))
}

///|
/// [detype_sort ~universes ~qualities sigma s]
pub fn detype_sort(
  universes~ : Bool,
  qualities~ : Bool,
  sigma : @engine.EvarMap,
  s : @kernel.Sort,
) -> GlobSort {
  match s {
    SProp => glob_sprop_sort
    Prop => glob_prop_sort
    Set => glob_set_sort
    Type(u) =>
      if universes {
        (None, dt_detype_universe(sigma, u))
      } else {
        glob_type_sort
      }
    GSort(q, u) => {
      let q = Some(GQuality(QGlobal(q)))
      if universes {
        (q, dt_detype_universe(sigma, u))
      } else {
        (q, UAnonymous(rigid=@engine.univ_flexible))
      }
    }
    VSort(q, u) =>
      if universes {
        let q = if qualities || sigma.is_rigid_qvar(q) {
          Some(dt_detype_qvar(sigma, q))
        } else {
          Some(GLocalQVar(@lib.CAst::make(Anonymous)))
        }
        (q, dt_detype_universe(sigma, u))
      } else if sigma.is_rigid_qvar(q) {
        (
          Some(dt_detype_qvar(sigma, q)),
          UAnonymous(rigid=@engine.univ_flexible),
        )
      } else {
        glob_univ_sort
      }
  }
}

///|
fn dt_detype_sort_f(
  flags : DetypingFlg,
  sigma : @engine.EvarMap,
  s : @kernel.Sort,
) -> GlobSort {
  detype_sort(
    universes=flags.flg.universes,
    qualities=flags.flg.qualities,
    sigma,
    s,
  )
}

///|
fn dt_detype_relevance_info(
  flags : DetypeFlags,
  sigma : @engine.EvarMap,
  na : @kernel.BinderAnnot,
) -> GlobRelevance? {
  if !flags.relevances {
    None
  } else {
    match @engine.ERelevance::kind(sigma, na.relevance) {
      Relevant => Some(GRelevant)
      Irrelevant => Some(GIrrelevant)
      RelevanceVar(q) => Some(GRelevanceVar(dt_detype_qvar(sigma, q)))
    }
  }
}

///|
/// [computable]: tries to tell if the predicate typing the result is
/// inferable. We first remove as many lambda as the arity, then we look if
/// it remains a lambda for a dependent elimination.
fn dt_computable(sigma : @engine.EvarMap, p : @kernel.CaseReturn) -> Bool {
  @engine.Vars::noccur_between(sigma, 1, p.names.length(), p.body)
}

// ---------------------------------------------------------------------------
// Factorization of match patterns

///|
fn dt_eq_set(a : @list.List[String], b : @list.List[String]) -> Bool {
  a.iter().all(x => b.contains(x)) && b.iter().all(x => a.contains(x))
}

///|
fn dt_join_eqns(
  flags : FactorizeEqnsFlags,
  x : (@list.List[String], GlobConstr),
  patll : @list.List[@list.List[CasesPattern]],
  eqns : @list.List[CasesClause],
) -> (@list.List[@list.List[CasesPattern]], @list.List[CasesClause]) {
  match eqns {
    More(eqn_, tail=rest) => {
      let (ids_, patl_, rhs_) = eqn_.v
      let (ids, rhs) = x
      if flags.factorize_match_patterns &&
        dt_eq_set(ids, ids_) &&
        glob_constr_eq(rhs, rhs_) {
        dt_join_eqns(flags, x, patll.prepend(patl_), rest)
      } else {
        let (eqn, rest) = dt_join_eqns(flags, x, patll, rest)
        (eqn, rest.prepend(eqn_))
      }
    }
    Empty => (patll, @list.List([]))
  }
}

///|
fn dt_number_of_patterns(eqn : DisjunctiveCasesClause) -> Int32 {
  eqn.v.1.length()
}

///|
fn dt_is_default_candidate(eqn : DisjunctiveCasesClause) -> Bool {
  eqn.v.0.is_empty()
}

///|
fn dt_move_more_factorized_default_candidate_to_end(
  eqn : DisjunctiveCasesClause,
  n : Int32,
  eqns : @list.List[DisjunctiveCasesClause],
) -> (Bool, DisjunctiveCasesClause?, @list.List[DisjunctiveCasesClause]) {
  match eqns {
    More(eqn_, tail=eqns) =>
      if dt_is_default_candidate(eqn_) && dt_number_of_patterns(eqn_) >= n {
        let m = dt_number_of_patterns(eqn_)
        let (isbest, dft, eqns) = dt_move_more_factorized_default_candidate_to_end(
          eqn_, m, eqns,
        )
        if isbest {
          (false, dft, eqns)
        } else {
          (false, dft, eqns.prepend(eqn_))
        }
      } else {
        let (isbest, dft, eqns) = dt_move_more_factorized_default_candidate_to_end(
          eqn, n, eqns,
        )
        (isbest, dft, eqns.prepend(eqn_))
      }
    Empty => (true, Some(eqn), @list.List([]))
  }
}

///|
fn dt_select_default_clause(
  eqns : @list.List[DisjunctiveCasesClause],
) -> (DisjunctiveCasesClause?, @list.List[DisjunctiveCasesClause]) {
  match eqns {
    More(eqn, tail=eqns) =>
      if dt_is_default_candidate(eqn) && dt_number_of_patterns(eqn) > 1 {
        let m = dt_number_of_patterns(eqn)
        let (isbest, dft, eqns) = dt_move_more_factorized_default_candidate_to_end(
          eqn, m, eqns,
        )
        if isbest {
          (dft, eqns)
        } else {
          (dft, eqns.prepend(eqn))
        }
      } else {
        let (dft, eqns) = dt_select_default_clause(eqns)
        (dft, eqns.prepend(eqn))
      }
    Empty => (None, @list.List([]))
  }
}

///|
/// [factorize_eqns ~flags eqns]
pub fn factorize_eqns(
  flags~ : FactorizeEqnsFlags,
  eqns : CasesClauses,
) -> DisjunctiveCasesClauses {
  let mut found : DisjunctiveCasesClauses = @list.List([])
  let mut rest = eqns.rev()
  while rest is More(eqn, tail=rest_) {
    let (ids, patl, rhs) = eqn.v
    let (patll, rest2) = dt_join_eqns(
      flags,
      (ids, rhs),
      @list.List([patl]),
      rest_,
    )
    found = found.prepend(@lib.CAst::make((ids, patll, rhs), loc?=eqn.loc))
    rest = rest2
  }
  let eqns = found
  let mk_anon = (patl : @list.List[CasesPattern]) => {
    patl.map(_ => @lib.DAst::make(PatVar(Anonymous)))
  }
  if flags.allow_match_default_clause && !eqns.is_empty() {
    match dt_select_default_clause(eqns) {
      // At least two clauses and the last one is disjunctive with no
      // variables
      (
        Some({ loc: gloc, v: (Empty, More(patl, tail=More(_)), rhs), }),
        More(_) as eqns,
      ) =>
        eqns.concat(
          @list.List([
            @lib.CAst::make(
              (@list.List([]), @list.List([mk_anon(patl)]), rhs),
              loc?=gloc,
            ),
          ]),
        )
      // Only one clause which is disjunctive with no variables: we keep at
      // least one constructor so that it is not interpreted as a dummy
      // "match"
      (
        Some({ loc: gloc, v: (Empty, More(patl, tail=More(patl_, ..)), rhs), }),
        Empty,
      ) =>
        @list.List([
          @lib.CAst::make(
            (@list.List([]), @list.List([patl, mk_anon(patl_)]), rhs),
            loc?=gloc,
          ),
        ])
      (Some(_), _) => abort("Detyping.factorize_eqns: assert false")
      (None, eqns) => eqns
    }
  } else {
    eqns
  }
}

// ---------------------------------------------------------------------------
// Fragile algorithm to reverse pattern-matching compilation

///|
/// [((avoid, env), c)]
type DtRhs = ((DetypingAvoid, DtEnv), @kernel.Constr)

///|
fn dt_update_name(
  flags : DetypingFlg,
  sigma : @engine.EvarMap,
  na : @kernel.Name,
  rhs : DtRhs,
) -> @kernel.Name raise DetypingFallback {
  let ((_, (e, _)), c) = rhs
  match na {
    Name(_) if flags.flg.wildcard &&
      @engine.Vars::noccurn(sigma, dt_index_name(na, e), c) => Anonymous
    _ => na
  }
}

///|
fn dt_decomp_branch(
  flags : DetypingFlg,
  e : (DetypingAvoid, DtEnv),
  sigma : @engine.EvarMap,
  br : (@kernel.RelContext, @kernel.Constr),
) -> (@list.List[@kernel.Name], DtRhs) raise DetypingFallback {
  let (ctx, c) = br
  let n = ctx.length()
  let mut nal : @list.List[@kernel.Name] = @list.List([])
  let mut e = e
  let mut c = @kernel.it_mk_lambda_or_letin(c, ctx)
  for i = n; i != 0; i = i - 1 {
    let (avoid, env) = e
    let (decl, c_, let_in) = match @engine.kind(sigma, c) {
      Lambda(na, t, c) => (@kernel.RelDecl::LocalAssum(na, t), c, true)
      LetIn(na, b, t, c) => (LocalDef(na, b, t), c, false)
      _ => abort("Detyping.decomp_branch: assert false")
    }
    let (na_, avoid_) = dt_compute_name(
      sigma,
      let_in~,
      pattern=true,
      flags,
      avoid,
      env,
      decl.name(),
      c_,
    ) catch {
      @library.NotFound => raise DetypingFallback
    }
    nal = nal.prepend(na_)
    e = (avoid_, dt_add_name(dt_set_name(na_, decl), env))
    c = c_
  }
  (nal.rev(), (e, c))
}

///|
/// [(ids, pat, rhs)]
type DtClause = (@sorted_set.SortedSet[String], CasesPattern, DtRhs)

///|
/// [(ids, pats, rhs)]
type DtLine = (@sorted_set.SortedSet[String], @list.List[CasesPattern], DtRhs)

///|
fn dt_build_tree(
  flags : DetypingFlg,
  na : @kernel.Name,
  e : (DetypingAvoid, DtEnv),
  sigma : @engine.EvarMap,
  case_ : (
    @kernel.CaseInfo,
    @kernel.Instance,
    Array[@kernel.Constr],
    Array[@kernel.CaseBranch],
  ),
) -> @list.List[DtClause] raise DetypingFallback {
  let (ci, u, pms, cl) = case_
  let cl = cl.mapi((i, br) => {
    dt_robust_branch(e.1.1, sigma, { ind: ci.ind, idx: i + 1, }, u, pms, br)
  })
  let out : Array[DtClause] = []
  for i in 0..<cl.length() {
    let mkpat = (rhs : DtRhs, pl : @list.List[CasesPattern]) => {
      let na = dt_update_name(flags, sigma, na, rhs)
      (na, @lib.DAst::make(PatCstr({ ind: ci.ind, idx: i + 1, }, pl, na)))
    }
    for x in dt_contract_branch(flags, e, sigma, mkpat, cl[i]) {
      out.push(x)
    }
  }
  @list.List(out)
}

///|
fn dt_align_tree(
  flags : DetypingFlg,
  nal : @list.List[@kernel.Name],
  rhs : DtRhs,
  sigma : @engine.EvarMap,
) -> @list.List[DtLine] raise DetypingFallback {
  match nal {
    Empty => @list.List([(@sorted_set.SortedSet::empty(), @list.List([]), rhs)])
    More(na, tail=nal) => {
      let (e, c) = rhs
      let case_ = match @engine.kind(sigma, c) {
        Case(ci, u, pms, p, _, c, cl) =>
          if @engine.eq_constr(
              e.1.1,
              sigma,
              c,
              @engine.mk_rel(dt_index_name(na, e.1.0)),
            ) &&
            cl.length() != 0 &&
            // don't contract if p dependent
            dt_computable(sigma, p) { // FIXME: can do better
            Some((ci, u, pms, cl))
          } else {
            None
          }
        _ => None
      }
      match case_ {
        Some(case_) => {
          let clauses = dt_build_tree(flags, na, e, sigma, case_)
          let out : Array[DtLine] = []
          for clause in clauses {
            let (ids, pat, rhs) = clause
            let lines = dt_align_tree(flags, nal, rhs, sigma)
            for line in lines {
              let (ids_, hd, rest) = line
              out.push((ids_.union(ids), hd.prepend(pat), rest))
            }
          }
          @list.List(out)
        }
        None => {
          let na = dt_update_name(flags, sigma, na, rhs)
          let pat = @lib.DAst::make(PatVar(na))
          let mat = dt_align_tree(flags, nal, rhs, sigma)
          mat.map(line => {
            let (ids, hd, rest) = line
            (dt_name_fold_add(na, ids), hd.prepend(pat), rest)
          })
        }
      }
    }
  }
}

///|
fn dt_contract_branch(
  flags : DetypingFlg,
  e : (DetypingAvoid, DtEnv),
  sigma : @engine.EvarMap,
  mkpat : (DtRhs, @list.List[CasesPattern]) -> (@kernel.Name, CasesPattern) raise DetypingFallback,
  rhs : (@kernel.RelContext, @kernel.Constr),
) -> @list.List[DtClause] raise DetypingFallback {
  let (nal, rhs) = dt_decomp_branch(flags, e, sigma, rhs)
  let mat = dt_align_tree(flags, nal, rhs, sigma)
  let out : Array[DtClause] = []
  for line in mat {
    let (ids, hd, rhs) = line
    let (na, pat) = mkpat(rhs, hd)
    out.push((dt_name_fold_add(na, ids), pat, rhs))
  }
  @list.List(out)
}

// ---------------------------------------------------------------------------
// Transform internal representation of pattern-matching into list of
// clauses

///|
fn dt_is_nondep_branch(
  sigma : @engine.EvarMap,
  br : @kernel.CaseBranch,
) -> Bool {
  @engine.Vars::noccur_between(sigma, 1, br.names.length(), br.body)
}

///|
fn dt_extract_nondep_branches(
  b : GlobConstr,
  l : @list.List[Bool],
) -> GlobConstr {
  let mut r = b
  let mut l = l
  while true {
    match (r.get(), l) {
      (_, Empty) => break
      (GLambda(_, _, _, _, t), More(false, tail=l_)) => {
        r = t
        l = l_
      }
      (GLetIn(_, _, _, _, t), More(true, tail=l_)) => {
        r = t
        l = l_
      }
      // FIXME: do we need adjustment?
      _ => abort("Detyping.extract_nondep_branches: assert false")
    }
  }
  r
}

///|
fn dt_it_destRLambda_or_LetIn_names(
  l : @list.List[Bool],
  c : GlobConstr,
) -> (@list.List[@kernel.Name], GlobConstr) {
  let mut l = l
  let mut nal : @list.List[@kernel.Name] = @list.List([])
  let mut c = c
  while l is More(b, tail=l_) {
    match (c.get(), b) {
      (GLambda(na, _, _, _, c_), false) => {
        nal = nal.prepend(na)
        c = c_
      }
      (GLetIn(na, _, _, _, c_), true) => {
        nal = nal.prepend(na)
        c = c_
      }
      (_, true) =>
        // let-expansion
        nal = nal.prepend(Anonymous)
      (_, false) => {
        // eta-expansion
        // Not efficient but unusual and no function to get free glob_vars
        let x = @engine.next_ident_away(
          @engine.default_dependent_ident,
          free_glob_vars(c),
        )
        let a = @lib.DAst::make(GVar(x))
        nal = nal.prepend(Name(x))
        c = match c.get() {
          GApp(p, l) =>
            @lib.DAst::make(GApp(p, l.concat(@list.List([a]))), loc?=c.loc)
          _ => @lib.DAst::make(GApp(c, @list.List([a])))
        }
      }
    }
    l = l_
  }
  (nal.rev(), c)
}

///|
/// [Context.Rel.to_tags (List.firstn n ctx)]
fn dt_to_tags(n : Int32, ctx : @kernel.RelContext) -> @list.List[Bool] {
  let decls = ctx.decls.take(n).to_array()
  decls.rev_in_place()
  @list.List(decls.map(d => d is LocalDef(_)))
}

///|
fn dt_get_ind_tag(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  p : @kernel.CaseReturn,
) -> @list.List[Bool] {
  if env.mem_mind(ind.mind) {
    let (_, mip) = @kernel.lookup_mind_specif(env, ind)
    dt_to_tags(mip.mind_nrealdecls, mip.mind_arity_ctxt)
  } else {
    @list.List(p.names.map(_ => false))
  }
}

///|
fn dt_get_cstr_tags(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  bl : Array[@kernel.CaseBranch],
) -> Array[@list.List[Bool]] {
  if env.mem_mind(ind.mind) {
    let (_, mip) = @kernel.lookup_mind_specif(env, ind)
    mip.mind_nf_lc.mapi((i, dc) => dt_to_tags(mip.mind_consnrealdecls[i], dc.0))
  } else {
    bl.map(b => @list.List(b.names.map(_ => false)))
  }
}

///|
fn dt_detype_case(
  flags : DetypingFlg,
  computable : Bool,
  detype : (@kernel.Constr) -> GlobConstr raise,
  detype_eqns : (
    Array[@kernel.Constructor],
    (
      @kernel.CaseInfo,
      @kernel.Instance,
      Array[@kernel.Constr],
      Array[@kernel.CaseBranch],
    ),
  ) -> @list.List[CasesClause] raise,
  env : DtEnv,
  sigma : @engine.EvarMap,
  case_ : (
    @kernel.CaseInfo,
    @kernel.Instance,
    Array[@kernel.Constr],
    @kernel.CaseReturn,
    @kernel.CaseInvert,
    @kernel.Constr,
    Array[@kernel.CaseBranch],
  ),
) -> GlobConstrR raise {
  let (ci, univs, params, p, iv, c, bl) = case_
  let synth_type = flags.flg.synth_match_return
  let tomatch = detype(c)
  let tomatch = if !flags.flg.match_paramunivs {
    tomatch
  } else {
    match iv {
      NoInvert =>
        if params.is_empty() && @engine.EInstance::is_empty(univs) {
          tomatch
        } else if @lib.in_debugger.val {
          let t = @engine.mk_app_e(@engine.mk_ind_u(ci.ind, univs), params)
          @lib.DAst::make(GCast(tomatch, None, detype(t)))
        } else {
          let (_, mip) = @library.Global::lookup_inductive(ci.ind)
          let hole = @lib.DAst::make(GHole(GInternalHole))
          let indices = @list.List(Array::make(mip.mind_nrealargs, hole))
          let t = @engine.mk_app_e(@engine.mk_ind_u(ci.ind, univs), params)
          @lib.DAst::make(GCast(tomatch, None, mk_gapp(detype(t), indices)))
        }
      CaseInvert(indices) => {
        let t = @engine.mk_app_e(
          @engine.mk_ind_u(ci.ind, univs),
          params + indices,
        )
        @lib.DAst::make(GCast(tomatch, None, detype(t)))
      }
    }
  }
  let (alias_, aliastyp, pred) = if synth_type && computable && bl.length() != 0 {
    (@kernel.Name::Anonymous, None, None)
  } else {
    let ind_tags = dt_get_ind_tag(env.1, ci.ind, p)
    let (ctx, p) = dt_robust_return_clause(
      env.1,
      sigma,
      ci.ind,
      univs,
      params,
      p,
    )
    let p = @kernel.it_mk_lambda_or_letin(p, ctx)
    let p = detype(p)
    let (nl, typ) = dt_it_destRLambda_or_LetIn_names(ind_tags, p)
    let (n, typ) = match typ.get() {
      GLambda(x, _, _, _, c) => (x, c)
      _ => (Anonymous, typ)
    }
    let aliastyp = if nl.iter().all(na => na == Anonymous) {
      None
    } else {
      Some(@lib.CAst::make((ci.ind, nl)))
    }
    (n, aliastyp, Some(typ))
  }
  let constructs : Array[@kernel.Constructor] = Array::makei(bl.length(), i => {
    ind: ci.ind,
    idx: i + 1,
  })
  let ci_bool = match @library.lib_ref_opt("core.bool.type") {
    None => false
    Some(bool) => @kernel.GlobRef::IndRef(ci.ind) == bool
  }
  let tag : @kernel.CaseStyle = {
    let tag = ci.style
    if flags.flg.always_regular_match_style {
      MatchStyle
    } else if tag == LetPatternStyle {
      tag
    } else if printing_let.active(ci.ind) {
      LetStyle
    } else if ci_bool {
      IfStyle
    } else {
      tag
    }
  }
  let branch_term = (i : Int32, br : @kernel.CaseBranch) => {
    let (ctx, body) = dt_robust_branch(
      env.1,
      sigma,
      { ind: ci.ind, idx: i + 1, },
      univs,
      params,
      br,
    )
    @kernel.it_mk_lambda_or_letin(body, ctx)
  }
  let tomatch_tuple : TomatchTuple = (tomatch, (alias_, aliastyp))
  match (tag, aliastyp) {
    (LetStyle, None) => {
      let constagsl = dt_get_cstr_tags(env.1, ci.ind, bl)
      let bl = bl.mapi(branch_term)
      let bl_ = bl.map(detype)
      let (nal, d) = dt_it_destRLambda_or_LetIn_names(constagsl[0], bl_[0])
      GLetTuple(nal, (alias_, pred), tomatch, d)
    }
    (IfStyle, None) =>
      if ci_bool && bl.iter().all(br => dt_is_nondep_branch(sigma, br)) {
        let constagsl = dt_get_cstr_tags(env.1, ci.ind, bl)
        let bl = bl.mapi(branch_term)
        let bl_ = bl.map(detype)
        if bl_.length() != constagsl.length() {
          abort("Detyping.detype_case: Array.map2: Invalid_argument")
        }
        let nondepbrs = bl_.mapi((i, b) => {
          dt_extract_nondep_branches(b, constagsl[i])
        })
        GIf(tomatch, (alias_, pred), nondepbrs[0], nondepbrs[1])
      } else {
        let eqnl = detype_eqns(constructs, (ci, univs, params, bl))
        if bl.length() == 2 &&
          dt_is_nondep_branch(sigma, bl[0]) &&
          !dt_is_nondep_branch(sigma, bl[1]) {
          // print `match k with 0 => 0 | S n => n end` as `if k is S n then
          // n else 0`, not `if k is 0 then 0 else n`
          GCases(tag, pred, @list.List([tomatch_tuple]), eqnl.rev())
        } else {
          GCases(tag, pred, @list.List([tomatch_tuple]), eqnl)
        }
      }
    _ => {
      let eqnl = detype_eqns(constructs, (ci, univs, params, bl))
      GCases(tag, pred, @list.List([tomatch_tuple]), eqnl)
    }
  }
}

///|
/// [Nameops.Name.pick_annot]
fn dt_pick_annot(
  na1 : @kernel.BinderAnnot,
  na2 : @kernel.BinderAnnot,
) -> @kernel.BinderAnnot {
  match na1.name {
    Anonymous => na2
    Name(_) => na1
  }
}

///|
/// The partially applied [detype d] passed to [share_names], [detype_fix]
/// and [detype_cofix].
type DtDetype = (
  DetypingFlg,
  DetypingAvoid,
  DtEnv,
  @engine.EvarMap,
  @kernel.Constr,
) -> GlobConstr raise

///|
fn dt_share_names(
  detype : DtDetype,
  flags : DetypingFlg,
  n : Int32,
  l : @list.List[GlobDecl],
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> (@list.List[GlobDecl], GlobConstr, GlobConstr) raise {
  match (@engine.kind(sigma, c), @engine.kind(sigma, t)) {
    // factorize even when not necessary to have better presentation
    (Lambda(na, t, c), Prod(na_, _, c_)) => {
      let decl = @kernel.RelDecl::LocalAssum(na, t)
      let na = dt_pick_annot(na, na_)
      let t_ = detype(flags, avoid, env, sigma, t)
      let (id, avoid) = dt_next_name_away(flags, na.name, avoid)
      let env = dt_add_name(dt_set_name(Name(id), decl), env)
      dt_share_names(
        detype,
        flags,
        n - 1,
        l.prepend(
          (
            Name(id),
            dt_detype_relevance_info(flags.flg, sigma, na),
            Explicit,
            None,
            t_,
          ),
        ),
        avoid,
        env,
        sigma,
        c,
        c_,
      )
    }
    // May occur for fix built interactively
    (LetIn(na, b, t_, c), _) if n > 0 => {
      let decl = @kernel.RelDecl::LocalDef(na, b, t_)
      let t__ = detype(flags, avoid, env, sigma, t_)
      let b_ = detype(flags, avoid, env, sigma, b)
      let (id, avoid) = dt_next_name_away(flags, na.name, avoid)
      let env = dt_add_name(dt_set_name(Name(id), decl), env)
      dt_share_names(
        detype,
        flags,
        n,
        l.prepend(
          (
            Name(id),
            dt_detype_relevance_info(flags.flg, sigma, na),
            Explicit,
            Some(b_),
            t__,
          ),
        ),
        avoid,
        env,
        sigma,
        c,
        @engine.Vars::lift(1, t),
      )
    }
    // Only if built with the f/n notation or w/o let-expansion in types
    (_, LetIn(_, b, _, t)) if n > 0 =>
      dt_share_names(
        detype,
        flags,
        n,
        l,
        avoid,
        env,
        sigma,
        c,
        @engine.Vars::subst1(b, t),
      )
    // If it is an open proof: we cheat and eta-expand
    (_, Prod(na_, t_, c_)) if n > 0 => {
      let decl = @kernel.RelDecl::LocalAssum(na_, t_)
      let t__ = detype(flags, avoid, env, sigma, t_)
      let (id, avoid) = dt_next_name_away(flags, na_.name, avoid)
      let env = dt_add_name(dt_set_name(Name(id), decl), env)
      let appc = @engine.mk_app_e(@engine.Vars::lift(1, c), [@engine.mk_rel(1)])
      dt_share_names(
        detype,
        flags,
        n - 1,
        l.prepend(
          (
            Name(id),
            dt_detype_relevance_info(flags.flg, sigma, na_),
            Explicit,
            None,
            t__,
          ),
        ),
        avoid,
        env,
        sigma,
        appc,
        c_,
      )
    }
    // Unfold type abbreviations when necessary to expose the recursive
    // argument.
    _ if n > 0 => {
      let t_ = whd_all(env.1, sigma, t)
      match @engine.kind(sigma, t_) {
        Prod(_) => dt_share_names(detype, flags, n, l, avoid, env, sigma, c, t_)
        _ => {
          @lib.Feedback::msg_debug(
            @lib.strbrk("Detyping.detype: cannot factorize fix enough"),
          )
          let c = detype(flags, avoid, env, sigma, c)
          let t = detype(flags, avoid, env, sigma, t)
          (l.rev(), c, t)
        }
      }
    }
    // If built with the f/n notation: we renounce to share names
    _ => {
      let c = detype(flags, avoid, env, sigma, c)
      let t = detype(flags, avoid, env, sigma, t)
      (l.rev(), c, t)
    }
  }
}

///|
/// [share_pattern_names detype n l avoid env sigma c t]
pub fn[G, C, D, A, E, B] share_pattern_names(
  detype : (
    (@engine.Generator[G], G),
    @list.List[@kernel.Name],
    C,
    ConstrPatternR[D],
  ) -> A raise?,
  n : Int32,
  l : @list.List[(@kernel.Name, E?, BindingKind, B?, A)],
  avoid : (@engine.Generator[G], G),
  env : @list.List[@kernel.Name],
  sigma : C,
  c : ConstrPatternR[D],
  t : ConstrPatternR[D],
) -> (@list.List[(@kernel.Name, E?, BindingKind, B?, A)], A, A) raise? {
  if n == 0 {
    let c = detype(avoid, env, sigma, c)
    let t = detype(avoid, env, sigma, t)
    (l.rev(), c, t)
  } else {
    match (c, t) {
      (PLambda(na, t, c), PProd(na_, _, c_)) => {
        let na = match (na, na_) {
          (Name(_), _) => na
          (_, Name(_)) => na_
          _ => na
        }
        let t_ = detype(avoid, env, sigma, t)
        let (gen, av) = avoid
        let (id, av) = gen.next_name_away(na, av)
        let env = env.prepend(Name(id))
        share_pattern_names(
          detype,
          n - 1,
          l.prepend((Name(id), None, Explicit, None, t_)),
          (gen, av),
          env,
          sigma,
          c,
          c_,
        )
      }
      _ => {
        if n > 0 {
          @lib.Feedback::msg_debug(
            @lib.strbrk("Detyping.detype: cannot factorize fix enough"),
          )
        }
        let c = detype(avoid, env, sigma, c)
        let t = detype(avoid, env, sigma, t)
        (l.rev(), c, t)
      }
    }
  }
}

///|
fn dt_fix_names(
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  rd : @kernel.RecDecl,
) -> (DetypingAvoid, DtEnv, @list.List[String]) {
  if rd.names.length() != rd.types.length() {
    abort("Detyping: Array.fold_left2: Invalid_argument")
  }
  let mut avoid = avoid
  let mut env = env
  let mut lfi : @list.List[String] = @list.List([])
  for i, na in rd.names {
    let (id, avoid_) = dt_next_name_away(flags, na.name, avoid)
    avoid = avoid_
    env = dt_add_name(dt_set_name(Name(id), LocalAssum(na, rd.types[i])), env)
    lfi = lfi.prepend(id)
  }
  (avoid, env, lfi)
}

///|
fn dt_detype_fix(
  detype : DtDetype,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  nvn : (Array[Int32], Int32),
  rd : @kernel.RecDecl,
) -> GlobConstrR raise {
  let (vn, _) = nvn
  let (def_avoid, def_env, lfi) = dt_fix_names(flags, avoid, env, rd)
  let n = rd.types.length()
  if rd.bodies.length() != n || vn.length() != n {
    abort("Detyping.detype_fix: Array.map3: Invalid_argument")
  }
  let v = rd.bodies.mapi((k, c) => {
    dt_share_names(
      detype,
      flags,
      vn[k] + 1,
      @list.List([]),
      def_avoid,
      def_env,
      sigma,
      c,
      @engine.Vars::lift(n, rd.types[k]),
    )
  })
  GRec(
    GFix(vn.map(i => Some(i)), nvn.1),
    lfi.rev().to_array(),
    v.map(x => x.0),
    v.map(x => x.2),
    v.map(x => x.1),
  )
}

///|
fn dt_detype_cofix(
  detype : DtDetype,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  n : Int32,
  rd : @kernel.RecDecl,
) -> GlobConstrR raise {
  let (def_avoid, def_env, lfi) = dt_fix_names(flags, avoid, env, rd)
  let ntys = rd.types.length()
  if rd.bodies.length() != ntys {
    abort("Detyping.detype_cofix: Array.map2: Invalid_argument")
  }
  let v = rd.bodies.mapi((k, c) => {
    dt_share_names(
      detype,
      flags,
      0,
      @list.List([]),
      def_avoid,
      def_env,
      sigma,
      c,
      @engine.Vars::lift(ntys, rd.types[k]),
    )
  })
  GRec(
    GCoFix(n),
    lfi.rev().to_array(),
    v.map(x => x.0),
    v.map(x => x.2),
    v.map(x => x.1),
  )
}

///|
priv enum DtBinderKind {
  BProd
  BLambda
  BLetIn
}

// ---------------------------------------------------------------------------
// Main detyping function

///|
fn dt_detype_instance(
  flags : DetypingFlg,
  sigma : @engine.EvarMap,
  l : @kernel.Instance,
) -> GlobInstance? {
  if !flags.flg.universes {
    None
  } else {
    let l = @engine.EInstance::kind(sigma, l)
    if l.is_empty() {
      None
    } else {
      let qs = @list.List(l.quals.map(q => dt_detype_quality(sigma, q)))
      let us = @list.List(l.univs.map(u => dt_detype_level(sigma, u)))
      Some({
        qualities: qs,
        extensible_qualities: false,
        univlevels: us,
        extensible_univlevels: false,
      })
    }
  }
}

///|
/// The first error raised while forcing a delayed node, when [active].
let detype_later : DetypeLater = { active: false, error: None, }

///|
priv struct DetypeLater {
  mut active : Bool
  mut error : Error?
}

///|
/// [f ()], which forces nodes delayed by [detype Later]. These cannot raise:
/// an error becomes a placeholder, and is raised here once [f] is done, as if
/// it had been raised by the node (whatever [f] did after it).
pub fn[A] with_detype_errors(f : () -> A raise) -> A raise {
  let { active, error, } = detype_later
  detype_later.active = true
  detype_later.error = None
  let res = try f() catch {
    e => Err(e)
  } noraise {
    x => Ok(x)
  }
  let err = detype_later.error
  detype_later.active = active
  detype_later.error = error
  match (err, res) {
    (Some(e), _) | (None, Err(e)) => raise e
    (None, Ok(x)) => x
  }
}

///|
fn dt_detype(
  d : Delay,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> GlobConstr raise {
  match d {
    Now => @lib.DAst::make(dt_detype_r(d, flags, avoid, env, sigma, t))
    Later =>
      // non-raising closure type ([DAst.delay] thunks cannot raise)
      @lib.DAst::delay(() => {
        dt_detype_r(d, flags, avoid, env, sigma, t) catch {
          e => {
            guard detype_later.active else {
              abort(
                "Detyping.detype: " +
                @lib.string_of_ppcmds(@lib.CErrors::print(e)),
              )
            }
            if detype_later.error is None {
              detype_later.error = Some(e)
            }
            GVar("_ERROR_")
          }
        }
      })
  }
}

///|
fn dt_detype_d(d : Delay) -> DtDetype {
  (flags, avoid, env, sigma, t) => dt_detype(d, flags, avoid, env, sigma, t)
}

///|
fn dt_detype_r(
  d : Delay,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> GlobConstrR raise {
  match @engine.kind(sigma, t) {
    Rel(n) =>
      try @engine.lookup_name_of_rel(n, env.0) catch {
        @library.NotFound => GVar("_UNBOUND_REL_" + n.to_string())
      } noraise {
        Name(id) => GVar(id)
        Anonymous => GVar("_ANONYMOUS_REL_" + n.to_string())
      }
    Meta(n) =>
      // Meta in constr are not user-parsable and are mapped to Evar
      if n == special_meta {
        // Using a dash to be unparsable
        GEvar(@lib.CAst::make("CONTEXT-HOLE"), @list.List([]))
      } else {
        GEvar(@lib.CAst::make("M" + n.to_string()), @list.List([]))
      }
    Var(id) =>
      // Discriminate between section variable and non-section variable
      try @library.Global::lookup_named(id) catch {
        @library.NotFound => GVar(id)
      } noraise {
        _ => GRef(VarRef(id), None)
      }
    Sort(s) =>
      GSort(dt_detype_sort_f(flags, sigma, @engine.ESorts::kind(sigma, s)))
    Cast(c1, k, c2) => {
      let d1 = dt_detype(d, flags, avoid, env, sigma, c1)
      let d2 = dt_detype(d, flags, avoid, env, sigma, c2)
      GCast(d1, Some(k), d2)
    }
    Prod(na, ty, c) =>
      dt_detype_binder(
        d,
        flags,
        BProd,
        avoid,
        env,
        sigma,
        LocalAssum(na, ty),
        c,
      )
    Lambda(na, ty, c) =>
      dt_detype_binder(
        d,
        flags,
        BLambda,
        avoid,
        env,
        sigma,
        LocalAssum(na, ty),
        c,
      )
    LetIn(na, b, ty, c) =>
      dt_detype_binder(
        d,
        flags,
        BLetIn,
        avoid,
        env,
        sigma,
        LocalDef(na, b, ty),
        c,
      )
    App(f, args) => {
      let f_ = dt_detype(d, flags, avoid, env, sigma, f)
      let args_ = @list.List(
        args.map(a => dt_detype(d, flags, avoid, env, sigma, a)),
      )
      match f_.get() {
        GApp(f_, args__) => GApp(f_, args__.concat(args_))
        _ => GApp(f_, args_)
      }
    }
    Const(sp, u) => GRef(ConstRef(sp), dt_detype_instance(flags, sigma, u))
    Proj(p, _, c) => dt_detype_proj(d, flags, avoid, env, sigma, p, c)
    Evar(evk, cl) => dt_detype_evar(d, flags, avoid, env, sigma, evk, cl)
    Ind(ind_sp, u) => GRef(IndRef(ind_sp), dt_detype_instance(flags, sigma, u))
    Construct(cstr_sp, u) =>
      GRef(ConstructRef(cstr_sp), dt_detype_instance(flags, sigma, u))
    Case(ci, u, pms, p, iv, c, bl) => {
      let comp = dt_computable(sigma, p)
      dt_detype_case(
        flags,
        comp,
        c => dt_detype(d, flags, avoid, env, sigma, c),
        (constructs, bl) => {
          dt_detype_eqns(d, flags, avoid, env, sigma, comp, constructs, bl)
        },
        env,
        sigma,
        (ci, u, pms, p, iv, c, bl),
      )
    }
    Fix(fp) =>
      dt_detype_fix(
        dt_detype_d(d),
        flags,
        avoid,
        env,
        sigma,
        (fp.recindxs, fp.index),
        fp.decl,
      )
    CoFix(fp) =>
      dt_detype_cofix(
        dt_detype_d(d),
        flags,
        avoid,
        env,
        sigma,
        fp.index,
        fp.decl,
      )
    Int(i) => GInt(i)
    Float(f) => GFloat(f)
    String(s) => GString(s)
    Array(u, t, def, ty) => {
      let t = t.map(c => dt_detype(d, flags, avoid, env, sigma, c))
      let def = dt_detype(d, flags, avoid, env, sigma, def)
      let ty = dt_detype(d, flags, avoid, env, sigma, ty)
      let u = dt_detype_instance(flags, sigma, u)
      GArray(u, t, def, ty)
    }
  }
}

///|
fn dt_detype_proj(
  d : Delay,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  p : @kernel.Projection,
  c : @kernel.Constr,
) -> GlobConstrR raise {
  let known = @library.Global::env().mem_mind(p.inductive().mind)
  if p.unfolded && flags.flg.unfolded_primproj_as_match {
    let c = dt_detype(d, flags, avoid, env, sigma, c)
    let (id, nargs, parg) = if !known && @lib.in_debugger.val {
      // kinda weird printing but the name should be enough to indicate
      // which projection it is
      (
        p.repr.ind.mind.to_string() +
        "." +
        p.repr.ind.idx.to_string() +
        ".(" +
        p.repr.arg.to_string() +
        ")",
        1,
        0,
      )
    } else {
      let (_, mip) = @library.Global::lookup_inductive(p.inductive())
      let id = env.1.projection_repr_label(p.repr)
      (id, mip.mind_consnrealargs[0], p.arg())
    }
    let pathole = @lib.DAst::make(PatVar(Anonymous))
    let patargs = @list.List(
      Array::makei(nargs, i => {
        if i == parg {
          @lib.DAst::make(PatVar(Name(id)))
        } else {
          pathole
        }
      }),
    )
    let pat = @lib.DAst::make(
      PatCstr({ ind: p.inductive(), idx: 1, }, patargs, Anonymous),
    )
    let br = (@list.List([id]), @list.List([pat]), @lib.DAst::make(GVar(id)))
    // MatchStyle looks relatively heavy
    GCases(
      LetPatternStyle,
      None,
      @list.List([(c, (Anonymous, None))]),
      @list.List([@lib.CAst::make(br)]),
    )
  } else {
    let noparams = () => {
      let pars = p.npars()
      let hole = @lib.DAst::make(GHole(GInternalHole))
      let args = @list.List(Array::make(pars, hole))
      let proj = env.1.projection_repr_constant(p.repr)
      GApp(
        @lib.DAst::make(GRef(ConstRef(proj), None)),
        args.concat(@list.List([dt_detype(d, flags, avoid, env, sigma, c)])),
      )
    }
    if @lib.in_debugger.val ||
      @lib.in_ml_toplevel.val ||
      !flags.flg.primproj_params {
      noparams()
    } else {
      let c_ = try expand_projection(env.1, sigma, p, c, @list.List([])) catch {
        RetypeError(_) => None
        e => raise e
      } noraise {
        c => Some(c)
      }
      match c_ {
        Some(c) => dt_detype(d, flags, avoid, env, sigma, c).get()
        None => noparams()
      }
    }
  }
}

///|
fn dt_detype_evar(
  d : Delay,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  evk : Int32,
  cl : @clib.SList[@kernel.Constr],
) -> GlobConstrR raise {
  let bound_to_itself_or_letin = (decl : @kernel.NamedDecl, c : @kernel.Constr) => {
    match decl {
      NLocalDef(_) => true
      NLocalAssum(id, _, _) =>
        try dt_index_name(Name(id), env.0) catch {
          DetypingFallback => @engine.is_var_id_e(sigma, id, c)
        } noraise {
          n => @engine.is_rel_n(sigma, n, c)
        }
    }
  }
  let fallback = () => {
    let cl = @list.List(
      cl
      .to_array()
      .map(c => {
        match c {
          None => @engine.mk_meta(0) // FIXME?
          Some(c) => c
        }
      }),
    )
    ("X" + evk.to_string(), cl.map(c => (@lib.CAst::make("__"), c)))
  }
  // OCaml: [try ... with Not_found -> <fallback>] around the whole branch
  let (id, l) = match sigma.find_undefined_opt(evk) {
    Some(info) => {
      let id = match sigma.evar_ident(evk) {
        None =>
          @engine.evar_suggested_name(env.1, sigma, evk) catch {
            @library.NotFound =>
              return dt_detype_evar_finish(
                d,
                flags,
                avoid,
                env,
                sigma,
                fallback(),
              )
          }
        Some(id) => @library.basename(id) // XXX: is this reasonable?
      }
      let cl = @engine.expand_existential(sigma, (evk, cl))
      let ctx = @engine.evar_filtered_context(info).to_array()
      if ctx.length() != cl.length() {
        abort("Detyping: List.fold_right2: Invalid_argument")
      }
      let get_instance = (f : (@kernel.NamedDecl, @kernel.Constr) -> Bool) => {
        let out : Array[(String, @kernel.Constr)] = []
        for i, d in ctx {
          if !f(d, cl[i]) {
            out.push((d.id(), cl[i]))
          }
        }
        @list.List(out)
      }
      let l = get_instance(bound_to_itself_or_letin)
      // If the instance is {x:=y; y:=y; z:=z} we print {x:=y; y:=y} ie the
      // non-identity part + the variables which also instantiate other
      // variables. NB if the instance is {x:=f y; y:=y} we only print
      // {x:=f y}
      let mut fvs : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
      let mut rels : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
      for x in l {
        match @engine.kind(sigma, x.1) {
          Rel(n) => rels = rels.insert(n)
          Var(id) => fvs = fvs.insert(id)
          _ => ()
        }
      }
      let l = get_instance((d, c) => {
        !flags.flg.evar_instances &&
        bound_to_itself_or_letin(d, c) &&
        !(match @engine.kind(sigma, c) {
          Rel(n) => rels.contains(n)
          Var(id) => fvs.contains(id)
          _ => false
        })
      })
      (id, l.map(x => (@lib.CAst::make(x.0), x.1)))
    }
    None => fallback()
  }
  dt_detype_evar_finish(d, flags, avoid, env, sigma, (id, l))
}

///|
fn dt_detype_evar_finish(
  d : Delay,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  idl : (String, @list.List[(@lib.CAst[String], @kernel.Constr)]),
) -> GlobConstrR raise {
  let (id, l) = idl
  GEvar(
    @lib.CAst::make(id),
    l.map(x => (x.0, dt_detype(d, flags, avoid, env, sigma, x.1))),
  )
}

///|
fn dt_detype_eqns(
  d : Delay,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  _computable : Bool,
  constructs : Array[@kernel.Constructor],
  bl : (
    @kernel.CaseInfo,
    @kernel.Instance,
    Array[@kernel.Constr],
    Array[@kernel.CaseBranch],
  ),
) -> @list.List[CasesClause] raise {
  let mat = try {
    if !flags.flg.matching {
      raise DetypingFallback
    }
    dt_build_tree(flags, Anonymous, (avoid, env), sigma, bl)
  } catch {
    DetypingFallback => None
  } noraise {
    mat => Some(mat)
  }
  match mat {
    Some(mat) =>
      mat.map(x => {
        let (ids, pat, ((avoid, env), c)) = x
        @lib.CAst::make(
          (
            @list.List(@kernel.id_set_elements(ids)),
            @list.List([pat]),
            dt_detype(d, flags, avoid, env, sigma, c),
          ),
        )
      })
    None => {
      let (_, u, pms, bl) = bl
      if constructs.length() != bl.length() {
        abort("Detyping.detype_eqns: Array.map2: Invalid_argument")
      }
      @list.List(
        constructs.mapi((i, constr) => {
          dt_detype_eqn(d, flags, avoid, env, sigma, u, pms, constr, bl[i])
        }),
      )
    }
  }
}

///|
fn dt_detype_eqn(
  d : Delay,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  u : @kernel.Instance,
  pms : Array[@kernel.Constr],
  constr : @kernel.Constructor,
  br : @kernel.CaseBranch,
) -> CasesClause raise {
  let (ctx, body) = dt_robust_branch(env.1, sigma, constr, u, pms, br)
  let branch = @kernel.it_mk_lambda_or_letin(body, ctx)
  let make_pat = (
    decl : @kernel.RelDecl,
    avoid : DetypingAvoid,
    env : DtEnv,
    b : @kernel.Constr,
    ids : @sorted_set.SortedSet[String],
  ) => {
    if flags.flg.wildcard &&
      !@lib.in_debugger.val &&
      @engine.Vars::noccurn(sigma, 1, b) {
      (
        @lib.DAst::make(PatVar(Anonymous)),
        avoid,
        dt_add_name(dt_set_name(Anonymous, decl), env),
        ids,
      )
    } else {
      let (na, avoid_) = dt_compute_name(
        sigma,
        let_in=false,
        pattern=true,
        flags,
        avoid,
        env,
        decl.name(),
        b,
      )
      (
        @lib.DAst::make(PatVar(na)),
        avoid_,
        dt_add_name(dt_set_name(na, decl), env),
        @engine.add_vname(ids, na),
      )
    }
  }
  let mut ids : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  let mut patlist : @list.List[CasesPattern] = @list.List([])
  let mut avoid = avoid
  let mut env = env
  let mut b = branch
  for n = ctx.length(); n != 0; n = n - 1 {
    let (decl, b_) = match @engine.kind(sigma, b) {
      Lambda(x, t, b) => (@kernel.RelDecl::LocalAssum(x, t), b)
      LetIn(x, b, t, b_) => (LocalDef(x, b, t), b_)
      _ => abort("Detyping.detype_eqn: assert false")
    }
    let (pat, new_avoid, new_env, new_ids) = make_pat(decl, avoid, env, b_, ids)
    ids = new_ids
    patlist = patlist.prepend(pat)
    avoid = new_avoid
    env = new_env
    b = b_
  }
  @lib.CAst::make(
    (
      @list.List(@kernel.id_set_elements(ids)),
      @list.List([@lib.DAst::make(PatCstr(constr, patlist.rev(), Anonymous))]),
      dt_detype(d, flags, avoid, env, sigma, b),
    ),
  )
}

///|
fn dt_detype_binder(
  d : Delay,
  flags : DetypingFlg,
  bk : DtBinderKind,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  decl : @kernel.RelDecl,
  c : @kernel.Constr,
) -> GlobConstrR raise {
  let na = decl.name()
  let body = decl.get_value()
  let ty = decl.get_type()
  let rinfo = dt_detype_relevance_info(flags.flg, sigma, decl.annot())
  let (na_, avoid_) = match bk {
    BLetIn =>
      dt_compute_name(
        sigma,
        let_in=true,
        pattern=false,
        flags,
        avoid,
        env,
        na,
        c,
      )
    _ =>
      dt_compute_name(
        sigma,
        let_in=false,
        pattern=false,
        flags,
        avoid,
        env,
        na,
        c,
      )
  }
  let r = dt_detype(
    d,
    flags,
    avoid_,
    dt_add_name(dt_set_name(na_, decl), env),
    sigma,
    c,
  )
  match bk {
    BProd =>
      GProd(
        na_,
        rinfo,
        Explicit,
        dt_detype(d, dt_nongoal(flags), avoid, env, sigma, ty),
        r,
      )
    BLambda =>
      GLambda(
        na_,
        rinfo,
        Explicit,
        dt_detype(d, dt_nongoal(flags), avoid, env, sigma, ty),
        r,
      )
    BLetIn => {
      let body = match body {
        Some(b) => b
        None => abort("Detyping.detype_binder: Option.get")
      }
      let c = dt_detype(d, dt_nongoal(flags), avoid, env, sigma, body)
      // Heuristic: we display the type if in Prop
      let s = if @lib.in_debugger.val {
        @kernel.qtype
      } else {
        // It can fail if ty is an evar, or if run inside ocamldebug or the
        // OCaml toplevel since their printers don't have access to the
        // proper sigma/env
        get_sort_quality_of(env.1, sigma, ty) catch {
          RetypeError(_) => @kernel.qtype
          e => raise e
        }
      } // XXX also sprop?
      let t = if flags.flg.nonpropositional_letin_types || s == @kernel.qprop {
        Some(dt_detype(d, dt_nongoal(flags), avoid, env, sigma, ty))
      } else {
        None
      }
      GLetIn(na_, rinfo, c, t, r)
    }
  }
}
