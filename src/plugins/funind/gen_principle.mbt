// Port of plugins/funind/gen_principle.ml (+ gen_principle.mli): the
// [Function] command (definition of the function, of its graph, of its
// induction principles and of the correctness/completeness lemmas), the
// [Functional Scheme] and [Functional Case] commands and [Generate graph].
// Split into gen_principle.mbt (up to [prove_fun_correct]),
// gen_principle_part2.mbt (up to [derive_inversion]) and
// gen_principle_part3.mbt (the rest).
//
// Deviations:
// - Names. The private helpers that could clash with other modules of the
//   package carry the [gp_] prefix ([gp_observe_tac] is the module's
//   [observe_tac], [gp_tauto] is [tauto], [gp_thin] is [thin]); the
//   upstream names are kept otherwise. [exception No_graph_found] is the
//   payload-less [pub suberror NoGraphFound]; the local exceptions
//   [Not_Rec] ([get_funs_constant]), [Found_type] ([make_scheme]) and
//   [Stop] ([chop_n_arrow]) are the private suberrors [GpNotRec],
//   [GpFoundType] and [GpStop].
// - [tauto] (a module-level tactic value upstream) is the function
//   [gp_tauto()]; it builds the same delayed tactic.
// - The [Term]/[Constr] functions that src/kernel does not export
//   ([Term.decompose_prod], [Term.decompose_lambda_decls],
//   [Constr.decompose_app_list], [Term.strip_lam], [Term.strip_prod_decls])
//   are private [gp_] helpers with upstream's definitions; [Term.compose_prod]
//   is Indfun_common's [compose_prod] (same definition). The [CList] /
//   [List] / [CArray] helpers upstream uses ([List.chop], [List.index],
//   [List.assoc_f], [List.fold_left_map], [List.map2], [List.iter2],
//   [List.fold_left2], [List.hd], [List.nth], [Array.map2_i], [List.equal])
//   are private [gp_] helpers raising upstream's exceptions ([Failure],
//   [Invalid_argument], [Not_found]).
// - [Option.get None] raises [@clib.InvalidArgument("option is None")]
//   (OCaml's [Invalid_argument]) instead of aborting: [derive_inversion]
//   catches it (with [CErrors.noncritical]) when the graph [R_f] of a
//   function could not be defined, and warns
//   "Cannot build inversion information" as upstream. [assert] failures,
//   [assert false] and impossible match cases abort.
// - Array accesses that may be out of bounds upstream (raising
//   [Invalid_argument "index out of bounds"], which handlers or the tactic
//   monad catch) go through [gp_array_get]: the third argument of the
//   conclusion in [reflexivity_with_destruct_cases] (caught there),
//   [funs.(i)] in [generate_functional_principle] (wrapped in
//   [Defining_principle] there) and the packets of the graph in the branch
//   provers. Other accesses (always in bounds) are plain indexing.
// - The callbacks ([continue_proof], [proof_tac], [hook], [on_error],
//   [pre_hook]) are raising closures; the partial applications of
//   [Functional_principles_proofs.prove_princ_for_struct] and
//   [generate_correction_proof_wf] are closures over the arguments
//   upstream passes (computed where upstream evaluates them: the evar map
//   reference of [build_case_scheme] and the function index of
//   [make_scheme] are bound before the call).
// - Evaluation order. OCaml's right-to-left evaluation is kept where it is
//   observable: [add_args] rebuilds the subterms right to left (which error
//   is raised first), [make_graph] externalises the type before the body,
//   [derive_inversion] and the [constructor_args] of [prove_fun_correct]
//   fold from the right ([List.fold_right]), and the printers of
//   [make_scheme]'s debug message are evaluated right first.
// - Errors matched by the handlers ([Building_graph], [Defining_principle],
//   [ToShow], [Not_found], [Constr.DestKO]) are matched through
//   [@lib.Loc::strip] (OCaml's handlers see through the [Exninfo] location).
// - The warnings [funind-cannot-build-inversion], [funind-cannot-define-graph]
//   and [funind-cannot-define-principle] are top-level [let]s (kept alive in
//   init_order.mbt); the last two are [pub] [WarnMsg] values (OCaml exports
//   the warning functions).
// - Identifier sets ([Id.Set]) are only used for membership and
//   [next_ident_away], so their (length-first) order is not observable.

///|
/// [observe_tac s]
fn gp_observe_tac(
  s : String,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  observe_tac(header=@lib.str("observation"), (_, _) => @lib.str(s), tac)
}

// Generic helpers (CList / Stdlib.List / CArray / Option)

///|
/// [Option.get]
fn[A] gp_option_get(x : A?) -> A raise {
  match x {
    Some(x) => x
    None => raise @clib.InvalidArgument("option is None")
  }
}

///|
/// [List.hd]
fn[A] gp_list_hd(l : @list.List[A]) -> A raise {
  match l {
    More(x, tail=_) => x
    Empty => raise Failure("hd")
  }
}

///|
/// [List.nth]
fn[A] gp_list_nth(l : @list.List[A], n : Int32) -> A raise {
  if n < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  match l.nth(n) {
    Some(x) => x
    None => raise Failure("nth")
  }
}

///|
/// [CList.chop n l]
fn[A] gp_list_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  if n < 0 {
    raise Failure("List.chop")
  }
  for acc = @list.List([]), i = n, l = l {
    if i == 0 {
      break (acc.rev(), l)
    }
    match l {
      More(x, tail=l) => continue acc.prepend(x), i - 1, l
      Empty => raise Failure("List.chop")
    }
  }
}

///|
/// [CList.index Name.equal x l]: 1-based, [Not_found] if absent.
fn gp_list_index(x : @kernel.Name, l : @list.List[@kernel.Name]) -> Int32 raise {
  for l = l, n = 1 {
    match l {
      Empty => raise @clib.NotFound
      More(y, tail=l) => if x == y { break n } else { continue l, n + 1 }
    }
  }
}

///|
/// [CList.assoc_f eq x l]
fn[A, B] gp_assoc_f(
  eq : (A, A) -> Bool,
  x : A,
  l : @list.List[(A, B)],
) -> B raise {
  for l = l {
    match l {
      Empty => raise @clib.NotFound
      More((a, b), tail=l) => if eq(x, a) { break b } else { continue l }
    }
  }
}

///|
/// [List.fold_left_map f a l]
fn[A, B, C] gp_list_fold_left_map(
  f : (A, B) -> (A, C) raise?,
  a : A,
  l : @list.List[B],
) -> (A, @list.List[C]) raise? {
  let mut a = a
  let res = []
  for x in l {
    let (a1, c) = f(a, x)
    a = a1
    res.push(c)
  }
  (a, @list.List(res))
}

///|
/// [List.map2 f l1 l2]
fn[A, B, C] gp_list_map2(
  l1 : @list.List[A],
  l2 : @list.List[B],
  f : (A, B) -> C raise?,
) -> @list.List[C] raise {
  let res = []
  for l1 = l1, l2 = l2 {
    match (l1, l2) {
      (Empty, Empty) => break
      (More(a, tail=l1), More(b, tail=l2)) => {
        res.push(f(a, b))
        continue l1, l2
      }
      _ => raise @clib.InvalidArgument("List.map2")
    }
  }
  @list.List(res)
}

///|
/// [List.iter2 f l1 l2]
fn[A, B] gp_list_iter2(
  l1 : @list.List[A],
  l2 : @list.List[B],
  f : (A, B) -> Unit raise?,
) -> Unit raise {
  for l1 = l1, l2 = l2 {
    match (l1, l2) {
      (Empty, Empty) => break
      (More(a, tail=l1), More(b, tail=l2)) => {
        f(a, b)
        continue l1, l2
      }
      _ => raise @clib.InvalidArgument("List.iter2")
    }
  }
}

///|
/// [List.fold_left2 f acc l1 l2]
fn[A, B, C] gp_list_fold_left2(
  f : (A, B, C) -> A raise?,
  acc : A,
  l1 : @list.List[B],
  l2 : @list.List[C],
) -> A raise {
  for acc = acc, l1 = l1, l2 = l2 {
    match (l1, l2) {
      (Empty, Empty) => break acc
      (More(a, tail=l1), More(b, tail=l2)) => continue f(acc, a, b), l1, l2
      _ => raise @clib.InvalidArgument("List.fold_left2")
    }
  }
}

///|
/// [List.equal eq l1 l2]
fn[A] gp_list_equal(
  eq : (A, A) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool {
  for l1 = l1, l2 = l2 {
    match (l1, l2) {
      (Empty, Empty) => break true
      (More(a, tail=l1), More(b, tail=l2)) =>
        if eq(a, b) {
          continue l1, l2
        } else {
          break false
        }
      _ => break false
    }
  }
}

///|
/// [Array.equal eq a1 a2]
fn[A] gp_array_equal(eq : (A, A) -> Bool, a1 : Array[A], a2 : Array[A]) -> Bool {
  if a1.length() != a2.length() {
    return false
  }
  for i in 0..<a1.length() {
    if !eq(a1[i], a2[i]) {
      return false
    }
  }
  true
}

///|
/// [CArray.map2_i f v1 v2]
fn[A, B, C] gp_array_map2_i(
  f : (Int32, A, B) -> C raise?,
  v1 : Array[A],
  v2 : Array[B],
) -> Array[C] raise {
  if v1.length() != v2.length() {
    raise @clib.InvalidArgument("Array.map2")
  }
  let res = []
  for i in 0..<v1.length() {
    res.push(f(i, v1[i], v2[i]))
  }
  res
}

///|
/// [a.(i)]: OCaml's bound-checked access.
fn[A] gp_array_get(a : Array[A], i : Int32) -> A raise {
  if i < 0 || i >= a.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  a[i]
}

///|
/// [Id.Set.of_list]
fn gp_set_of_list(l : @list.List[String]) -> @sorted_set.SortedSet[String] {
  @sorted_set.SortedSet::from_iter(l.iter())
}

///|
/// A rel context from its list of declarations (innermost first).
fn gp_rel(l : @list.List[@kernel.RelDecl]) -> @kernel.RelContext {
  @kernel.RelContext::{ decls: l, }
}

///|
/// [Term.decompose_prod]: the binders of the head products, innermost first.
fn gp_decompose_prod(
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  for l = @list.List([]), c = c {
    match c {
      Prod(x, t, c) => continue l.prepend((x, t)), c
      Cast(c, _, _) => continue l, c
      _ => break (l, c)
    }
  }
}

///|
/// [Term.decompose_lambda_decls]
fn gp_decompose_lambda_decls(
  c : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr) {
  for l = @list.List([]), c = c {
    match c {
      Lambda(x, t, c) =>
        continue l.prepend(@kernel.RelDecl::LocalAssum(x, t)), c
      LetIn(x, b, t, c) =>
        continue l.prepend(@kernel.RelDecl::LocalDef(x, b, t)), c
      Cast(c, _, _) => continue l, c
      _ => break (gp_rel(l), c)
    }
  }
}

///|
/// [Term.strip_lam]
fn gp_strip_lam(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.decompose_lambda(c).1
}

///|
/// [Term.strip_prod_decls]
fn gp_strip_prod_decls(c : @kernel.Constr) -> @kernel.Constr {
  @kernel.decompose_prod_decls(c).1
}

///|
/// [Constr.decompose_app_list]
fn gp_decompose_app_list(
  c : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) {
  match c {
    App(f, cl) => (f, @list.List(cl))
    _ => (c, @list.List([]))
  }
}

///|
/// [Simple.intro] as a function value.
fn gp_intro(id : String) -> @engine.Tactic[Unit] {
  @tactics.Simple::intro(id)
}

///|
/// The reduction [Cbv {all_flags with rDelta = false; rConst = consts}] on
/// the conclusion.
fn gp_cbv_no_delta(
  consts? : @list.List[@pretyping.EvaluableRef],
) -> @engine.Tactic[Unit] {
  let flags : @tactics.GlobRedFlag[@pretyping.EvaluableRef] = @tactics.all_flags()
  let flags = match consts {
    Some(c) => { ..flags, r_delta: false, r_const: c, }
    None => { ..flags, r_delta: false, }
  }
  @tactics.reduce(Cbv(flags), @pretyping.on_concl())
}

// Construct a fixpoint as a Glob_term and not as a constr

///|
/// [abstract_glob_constr c bl]
fn abstract_glob_constr(
  c : @interp.ConstrExpr,
  bl : @list.List[@interp.LocalBinderExpr],
) -> @interp.ConstrExpr {
  match bl {
    Empty => c
    More(CLocalDef(x, _, b, t), tail=bl) =>
      @interp.mk_let_in_c(x, b, t, abstract_glob_constr(c, bl))
    More(CLocalAssum(idl, _, k, t), tail=bl) => {
      let init = abstract_glob_constr(c, bl)
      idl
      .rev()
      .fold(init~, (b, x) => @interp.mk_lambda_c(@list.List([x]), k, t, b))
    }
    More(CLocalPattern(_), tail=_) =>
      abort("Gen_principle.abstract_glob_constr: assert false")
  }
}

///|
/// [interp_casted_constr_with_implicits env sigma impls c]
fn interp_casted_constr_with_implicits(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impls : @interp.InternalizationEnv,
  c : @interp.ConstrExpr,
) -> @pretyping.GlobConstr raise {
  @interp.intern_gen(WithoutTypeConstraint, env, sigma, c, impls~)
}

///|
/// [build_newrecursive lnameargsardef]
fn build_newrecursive(
  lnameargsardef : @list.List[@vernac.RecursiveExprGen],
) -> (@list.List[@pretyping.GlobConstr], @interp.InternalizationEnv) raise {
  let env0 = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env0)
  let (rec_sign, rec_impls) = lnameargsardef.fold(
    init=(env0, @sorted_map.SortedMap::empty()),
    (acc, fe) => {
      let (env, impls) : (@kernel.Env, @interp.InternalizationEnv) = acc
      let recname = fe.fname.v
      let arityc = @interp.mk_cprod_n(fe.binders, fe.rtype)
      let (arity, _ctx) = @interp.interp_type(env0, sigma, arityc)
      let evd = @engine.EvarMap::from_env(env0)
      let (evd, (_, (_, impls1, _locs))) = @interp.interp_context_evars(
        env,
        evd,
        fe.binders,
        program_mode=false,
      )
      let impl_ = @interp.compute_internalization_data(
        env0,
        evd,
        recname,
        RefRecursive,
        arity,
        impls1,
      )
      let r = @kernel.Relevance::Relevant
      // TODO relevance
      (
        @engine.push_named(ProofVar, NLocalAssum(recname, r, arity), env),
        impls.insert(recname, impl_),
      )
    },
  )
  let recdef = {
    // Declare local notations
    let f = (fe : @vernac.RecursiveExprGen) => {
      match fe.body_def {
        Some(body_def) => {
          let def = abstract_glob_constr(body_def, fe.binders)
          interp_casted_constr_with_implicits(rec_sign, sigma, rec_impls, def)
        }
        None => @lib.user_err(@lib.str("Body of Function must be given."))
      }
    }
    @vernac.VernacstateSystem::protect(
      (l : @list.List[@vernac.RecursiveExprGen]) => l.map(f),
      lnameargsardef,
    )
  }
  (recdef, rec_impls)
}

///|
/// [Nameops.Name.fold_right Id.Set.remove na names]
fn is_rec_name_remove(
  na : @kernel.Name,
  names : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  match na {
    Name(id) => names.remove(id)
    Anonymous => names
  }
}

///|
/// [lookup names gt] (local to [is_rec])
fn is_rec_lookup(
  names : @sorted_set.SortedSet[String],
  gt : @pretyping.GlobConstr,
) -> Bool raise {
  match gt.get() {
    GVar(id) => names.contains(id)
    GRef(_)
    | GEvar(_)
    | GPatVar(_)
    | GSort(_)
    | GHole(_)
    | GGenarg(_)
    | GInt(_)
    | GFloat(_)
    | GString(_) => false
    GCast(b, _, _) => is_rec_lookup(names, b)
    GRec(_) => @lib.user_err(@lib.str("GRec not handled"))
    GIf(b, _, lhs, rhs) =>
      is_rec_lookup(names, b) ||
      is_rec_lookup(names, lhs) ||
      is_rec_lookup(names, rhs)
    GProd(na, _, _, t, b) | GLambda(na, _, _, t, b) =>
      is_rec_lookup(names, t) || is_rec_lookup(is_rec_name_remove(na, names), b)
    GLetIn(na, _, b, t, c) =>
      is_rec_lookup(names, b) ||
      (match t {
        Some(t) => is_rec_lookup(names, t)
        None => true
      }) ||
      is_rec_lookup(is_rec_name_remove(na, names), c)
    GLetTuple(nal, _, t, b) =>
      is_rec_lookup(names, t) ||
      is_rec_lookup(
        nal.fold(init=names, (acc, na) => is_rec_name_remove(na, acc)),
        b,
      )
    GApp(c, args) | GProj(_, args, c) =>
      is_rec_lookup(names, c) || args.any(a => is_rec_lookup(names, a))
    GArray(_u, t, def, ty) =>
      t.iter().any(a => is_rec_lookup(names, a)) ||
      is_rec_lookup(names, def) ||
      is_rec_lookup(names, ty)
    GCases(_, _, el, brl) =>
      el.any(e => is_rec_lookup(names, e.0)) ||
      brl.any(br => is_rec_lookup_br(names, br))
  }
}

///|
/// [lookup_br names br] (local to [is_rec])
fn is_rec_lookup_br(
  names : @sorted_set.SortedSet[String],
  br : @pretyping.CasesClause,
) -> Bool raise {
  let (idl, _, rt) = br.v
  let new_names = idl.fold(init=names, (acc, id) => acc.remove(id))
  is_rec_lookup(new_names, rt)
}

///|
/// [is_rec names]: checks whether or not the mutual bloc is recursive.
fn is_rec(names : @list.List[String], gt : @pretyping.GlobConstr) -> Bool raise {
  let names = gp_set_of_list(names)
  is_rec_lookup(names, gt)
}

///|
/// [rebuild_bl aux bl typ]
fn rebuild_bl(
  aux : @list.List[@interp.LocalBinderExpr],
  bl : @list.List[@interp.LocalBinderExpr],
  typ : @interp.ConstrExpr,
) -> (@list.List[@interp.LocalBinderExpr], @interp.ConstrExpr) {
  match bl {
    Empty => (aux.rev(), typ)
    More(CLocalAssum(nal, _, bk, _), tail=bl1) =>
      rebuild_nal(aux, bk, bl1, nal, typ)
    More(CLocalDef(na, _, _, _), tail=bl1) =>
      match typ.v {
        CLetIn(_, nat, ty, typ1) =>
          rebuild_bl(aux.prepend(CLocalDef(na, None, nat, ty)), bl1, typ1)
        _ => abort("Gen_principle.rebuild_bl: assert false")
      }
    _ => abort("Gen_principle.rebuild_bl: assert false")
  }
}

///|
/// [rebuild_nal aux bk bl' nal typ]
fn rebuild_nal(
  aux : @list.List[@interp.LocalBinderExpr],
  bk : @interp.BinderKind,
  bl1 : @list.List[@interp.LocalBinderExpr],
  nal : @list.List[@lib.CAst[@kernel.Name]],
  typ : @interp.ConstrExpr,
) -> (@list.List[@interp.LocalBinderExpr], @interp.ConstrExpr) {
  match typ.v {
    CProdN(Empty, typ) => return rebuild_nal(aux, bk, bl1, nal, typ)
    _ => ()
  }
  match nal {
    Empty => rebuild_bl(aux, bl1, typ)
    More(na, tail=nal0) =>
      match typ.v {
        CProdN(
          More(CLocalAssum(More(na1, tail=nal1), _, bk1, nal_t), tail=rest),
          typ1,
        ) =>
          if na.v == na1.v || na1.v is Anonymous {
            let assum = @interp.LocalBinderExpr::CLocalAssum(
              @list.List([na]),
              None,
              bk,
              nal_t,
            )
            let new_rest = if nal1.is_empty() {
              rest
            } else {
              rest.prepend(CLocalAssum(nal1, None, bk1, nal_t))
            }
            rebuild_nal(
              aux.prepend(assum),
              bk,
              bl1,
              nal0,
              @lib.CAst::make(CProdN(new_rest, typ1)),
            )
          } else {
            let assum = @interp.LocalBinderExpr::CLocalAssum(
              @list.List([na1]),
              None,
              bk,
              nal_t,
            )
            let new_rest = if nal1.is_empty() {
              rest
            } else {
              rest.prepend(CLocalAssum(nal1, None, bk1, nal_t))
            }
            rebuild_nal(
              aux.prepend(assum),
              bk,
              bl1,
              nal,
              @lib.CAst::make(CProdN(new_rest, typ1)),
            )
          }
        _ => abort("Gen_principle.rebuild_nal: assert false")
      }
  }
}

///|
/// [recompute_binder_list (rec_order, fixpoint_exprl)]
fn recompute_binder_list(
  fix : @vernac.FixpointsExpr,
) -> @list.List[@vernac.RecursiveExprGen] raise {
  let (rec_order, fixpoint_exprl) = fix
  let (typel, sigma) = @vernac.interp_fixpoint_short(rec_order, fixpoint_exprl)
  // The types are printed and reinterpreted in other evar maps, where the
  // unification levels of [sigma] are meaningless: name them globally
  let typel = {
    let levels = typel.fold(init=@sorted_set.SortedSet::empty(), (acc, c) => {
      acc.union(@kernel.sort_and_universes_of_constr(c).1)
    })
    let (_, subst) = @engine.globalize_context_set(@kernel.ContextSet::{
      levels,
      constraints: @sorted_set.SortedSet::empty(),
    })
    typel.map(c => {
      @kernel.subst_univs_level_constr(
        @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
        c,
      )
    })
  }
  let constr_expr_typel = {
    let flags = full_printing_flags()
    typel.map(c => {
      @interp.extern_constr(
        flags~,
        @library.Global::env(),
        sigma,
        @engine.of_constr(c),
      )
    })
  }
  let fixpoint_exprl_with_new_bl = gp_list_map2(
    fixpoint_exprl,
    constr_expr_typel,
    (fp, fix_typ) => {
      let (binders, rtype) = rebuild_bl(@list.List([]), fp.binders, fix_typ)
      { ..fp, binders, rtype, }
    },
  )
  fixpoint_exprl_with_new_bl
}

///|
/// [name_anonymous_binders extra fp]
fn name_anonymous_binders(
  extra : @list.List[@interp.ConstrExpr],
  fp : @vernac.RecursiveExprGen,
) -> @vernac.RecursiveExprGen {
  let exprs = (match fp.body_def {
    Some(b) => extra.prepend(b)
    None => extra
  }).prepend(@interp.mk_cprod_n(fp.binders, fp.rtype))
  let avoid = exprs.fold(init=@sorted_set.SortedSet::empty(), (acc, c) => {
    acc.union(@interp.names_of_constr_expr(c))
  })
  let name_binder = (
    avoid : @sorted_set.SortedSet[String],
    na : @lib.CAst[@kernel.Name],
  ) => {
    match na.v {
      Anonymous => {
        let id = @engine.next_ident_away("H", avoid)
        (avoid.insert(id), @lib.CAst::make(@kernel.Name::Name(id), loc?=na.loc))
      }
      Name(_) => (avoid, na)
    }
  }
  let (_, binders) = gp_list_fold_left_map(
    (avoid, b : @interp.LocalBinderExpr) => {
      match b {
        CLocalAssum(nal, r, bk, t) => {
          let (avoid, nal) = gp_list_fold_left_map(name_binder, avoid, nal)
          (avoid, @interp.LocalBinderExpr::CLocalAssum(nal, r, bk, t))
        }
        b => (avoid, b)
      }
    },
    avoid,
    fp.binders,
  )
  { ..fp, binders, }
}

///|
/// [local_binders_length bl] (assumes that no [`{ ... }] contexts occur)
fn local_binders_length(bl : @list.List[@interp.LocalBinderExpr]) -> Int32 {
  match bl {
    Empty => 0
    More(CLocalDef(_), tail=bl) => 1 + local_binders_length(bl)
    More(CLocalAssum(idl, _, _, _), tail=bl) =>
      idl.length() + local_binders_length(bl)
    More(CLocalPattern(_), tail=_) =>
      abort("Gen_principle.local_binders_length: assert false")
  }
}

///|
/// [prepare_body fp rt]
fn prepare_body(
  fp : @vernac.RecursiveExprGen,
  rt : @pretyping.GlobConstr,
) -> (
  @list.List[(@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?)],
  @pretyping.GlobConstr,
) raise {
  let n = local_binders_length(fp.binders)
  let (fun_args, rt1) = chop_rlambda_n(n, rt)
  (fun_args, rt1)
}

///|
/// [build_functional_principle env sigma old_princ_type sorts funs _i
/// proof_tac hook]
fn build_functional_principle(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  old_princ_type : @kernel.Constr,
  sorts : Array[@kernel.Sort],
  funs : Array[(@kernel.KerPair, @kernel.Instance)],
  _i : Int32,
  proof_tac : (Array[@kernel.Constr], Int32) -> @engine.Tactic[Unit] raise,
  hook : (@kernel.Constr, @vernac.DeclareHookS) -> Unit raise,
) -> (
  @kernel.Constr,
  @kernel.Constr,
  (@engine.UniversesEntry, @engine.UniverseBinders),
  @vernac.DeclareHook,
  @engine.EvarMap,
) raise {
  // First we get the type of the old graph principle
  let mutr_nparams = @tactics.compute_elim_sig(
      sigma,
      @engine.of_constr(old_princ_type),
    ).nparams
  let funs = funs.map(f => @engine.mk_const_u(f.0, f.1))
  let new_principle_type = compute_new_princ_type_from_rel(
    @library.Global::env(),
    funs.map(f => @engine.to_constr(sigma, f)),
    sorts.map(s => @engine.ESorts::kind(sigma, s)),
    old_princ_type,
  )
  let (sigma, _) = @pretyping.type_of(
    refresh=true,
    env,
    sigma,
    @engine.of_constr(new_principle_type),
  )
  let ftac = proof_tac(funs, mutr_nparams)
  let uctx = sigma.ustate()
  let typ = @engine.of_constr(new_principle_type)
  let (body, typ, univs, _uctx) = @proofs.build_by_tactic(
    env,
    uctx~,
    poly=@engine.poly_flags_default,
    typ~,
    ftac,
  )
  // uctx was ignored before
  let hook = @vernac.DeclareHook::make(s => hook(new_principle_type, s))
  (body, typ, univs, hook, sigma)
}

///|
/// [change_property_sort evd toSort princ princName]
fn change_property_sort(
  evd : @engine.EvarMap,
  to_sort : @kernel.Sort,
  princ : @kernel.Constr,
  princ_name : String,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let to_sort = @engine.ESorts::kind(evd, to_sort)
  let princ = @engine.of_constr(princ)
  let princ_info = @tactics.compute_elim_sig(evd, princ)
  let change_sort_in_predicate = (evd : @engine.EvarMap, decl : @kernel.RelDecl) => {
    let (args, ty) = gp_decompose_prod(
      @engine.Unsafe::to_constr(decl.get_type()),
    )
    let s = match ty {
      Sort(s) => s
      _ => raise @kernel.DestKO
    }
    let evd = evd.set_leq_sort(
      @engine.ESorts::make(to_sort),
      @engine.ESorts::make(s),
    )
    let ty = compose_prod(args, @engine.mk_sort(to_sort))
    (evd, @kernel.RelDecl::LocalAssum(decl.annot(), ty))
  }
  let (evd, princ_name_as_constr) = evd.fresh_global(
    @library.Global::env(),
    gp_option_get(
      @interp.locate_reference(@library.qualid_of_ident(princ_name)),
    ),
  )
  let init = {
    let nargs = princ_info.nparams + princ_info.predicates.length()
    @kernel.mk_app(
      @engine.Unsafe::to_constr(princ_name_as_constr),
      Array::makei(nargs, i => @engine.mk_rel(nargs - i)),
    )
  }
  let (evd, predicates) = gp_list_fold_left_map(
    change_sort_in_predicate,
    evd,
    princ_info.predicates.decls,
  )
  (
    evd,
    @kernel.it_mk_lambda_or_letin(
      @kernel.it_mk_lambda_or_letin(init, gp_rel(predicates)),
      @engine.Unsafe::to_rel_context(princ_info.params),
    ),
  )
}

///|
/// [generate_functional_principle evd old_princ_type sorts new_princ_name
/// funs i proof_tac]
fn generate_functional_principle(
  evd : Ref[@engine.EvarMap],
  old_princ_type : @kernel.Constr,
  sorts : Array[@kernel.Sort]?,
  new_princ_name : @lib.CAst[String]?,
  funs : Array[(@kernel.KerPair, @kernel.Instance)],
  i : Int32,
  proof_tac : (Array[@kernel.Constr], Int32) -> @engine.Tactic[Unit] raise,
) -> Unit raise {
  try {
    let f = gp_array_get(funs, i)
    let (sigma, type_sort) = evd.val.fresh_sort_in_quality(
      @engine.quality_or_set_qtype,
    )
    evd.val = sigma
    let new_sorts = match sorts {
      None => Array::make(funs.length(), type_sort)
      Some(a) => a
    }
    let (base_new_princ_name, new_princ_name, loc) = match new_princ_name {
      Some({ v: id, loc, }) => (id, id, loc)
      None => {
        let id_of_f = f.0.get_label()
        (
          id_of_f,
          @tactics.make_elimination_ident(
            id_of_f,
            @engine.ESorts::quality_or_set(evd.val, type_sort),
          ),
          None,
        )
      }
    }
    let names = Ref(@list.List([new_princ_name]))
    let hook = (_ : @kernel.Constr, s : @vernac.DeclareHookS) => {
      // the declared type mentions the global universes of the principle
      let (new_principle_type, _) = @kernel.type_of_global_in_context(
        @library.Global::env(),
        s.dref,
      )
      if sorts is None {
        let register_with_sort = (sort : @engine.QualityOrSet) => {
          let evd1 = @engine.EvarMap::from_env(@library.Global::env())
          let (evd1, s) = evd1.fresh_sort_in_quality(sort)
          let name = @tactics.make_elimination_ident(base_new_princ_name, sort)
          let (evd1, value) = change_property_sort(
            evd1, s, new_principle_type, new_princ_name,
          )
          let evd1 = @pretyping.type_of(
              refresh=true,
              @library.Global::env(),
              evd1,
              @engine.of_constr(value),
            ).0
          let univs = evd1.univ_entry(poly=@engine.poly_flags_default)
          let ce = @vernac.definition_entry(univs~, value)
          ignore(
            @vernac.declare_constant(
              loc?,
              name~,
              kind=IsDefinition(Scheme),
              DefinitionEntry(ce),
            ),
          )
          @vernac.definition_message(name)
          names.val = names.val.prepend(name)
        }
        register_with_sort(@engine.quality_or_set_prop)
        register_with_sort(QSet)
      }
    }
    let (body, types, univs, hook, sigma0) = build_functional_principle(
      @library.Global::env(),
      evd.val,
      old_princ_type,
      new_sorts,
      funs,
      i,
      proof_tac,
      hook,
    )
    evd.val = sigma0
    // Pr  1278 :
    //  Don't forget to close the goal if an error is raised !!!!
    let uctx = sigma.ustate()
    let entry = @vernac.definition_entry(univs~, types~, body)
    let _ : @kernel.GlobRef = @vernac.declare_entry(
      name=new_princ_name,
      hook~,
      kind=IsProof(Theorem),
      impargs=@list.List([]),
      uctx~,
      entry,
    )
  } catch {
    e if @lib.CErrors::noncritical(e) => raise DefiningPrinciple(e)
    e => raise e
  }
}

///|
/// [generate_principle evd pconstants on_error is_general do_built
/// fix_rec_l recdefs continue_proof]
fn generate_principle(
  evd : Ref[@engine.EvarMap],
  pconstants : @list.List[(@kernel.KerPair, @kernel.Instance)],
  on_error : (@list.List[String], Error) -> Unit raise,
  is_general : Bool,
  do_built : Bool,
  fix_rec_l : @list.List[@vernac.RecursiveExprGen],
  recdefs : @list.List[@pretyping.GlobConstr],
  continue_proof : (Int32, Array[@kernel.KerPair], Array[@kernel.Constr], Int32) -> @engine.Tactic[
    Unit,
  ] raise,
) -> Unit raise {
  let names = fix_rec_l.map(fe => fe.fname.v)
  let fun_bodies = gp_list_map2(fix_rec_l, recdefs, prepare_body)
  let funs_args = fun_bodies.map(p => p.0)
  let funs_types = fix_rec_l.map(fe => fe.rtype)
  try {
    // We then register the Inductive graphs of the functions
    build_inductive(evd.val, pconstants, funs_args, funs_types, recdefs)
    if do_built {
      // The next call to mk_rel_id is valid since we have just construct
      // the graph. Ensures by : do_built
      let f_R_mut = @library.qualid_of_ident(mk_rel_id(gp_list_nth(names, 0)))
      let ind_kn = locate_with_msg(
          @library.pr_qualid(f_R_mut) + @lib.str(": Not an inductive type!"),
          locate_ind,
          f_R_mut,
        ).mind
      let fname_kn = (fe : @vernac.RecursiveExprGen) => {
        let fname = fe.fname
        let f_ref = @library.qualid_of_ident(loc?=fname.loc, fname.v)
        locate_with_msg(
          @library.pr_qualid(f_ref) + @lib.str(": Not an inductive type!"),
          locate_constant,
          f_ref,
        )
      }
      let funs_kn = fix_rec_l.map(fname_kn).to_array()
      let pconstants_arr = pconstants.to_array()
      fix_rec_l.eachi((i, _x) => {
        let env = @library.Global::env()
        let princ = @tactics.lookup_eliminator(
          env,
          @kernel.Inductive::{ mind: ind_kn, idx: i, },
          @engine.quality_or_set_prop,
        )
        let evd = Ref(@engine.EvarMap::from_env(env))
        let (evd1, uprinc) = evd.val.fresh_global(env, princ)
        evd.val = evd1
        let (sigma, princ_type) = @pretyping.type_of(
          refresh=true,
          env,
          evd.val,
          uprinc,
        )
        evd.val = sigma
        let princ_type = @engine.Unsafe::to_constr(princ_type)
        let fun_kn = funs_kn[i]
        generate_functional_principle(
          evd,
          princ_type,
          None,
          None,
          pconstants_arr.map(cu => (cu.0, @engine.EInstance::make(cu.1))), // funs_kn
          i,
          (funs, nparams) => continue_proof(0, [fun_kn], funs, nparams),
        )
      })
      funs_kn.each(f => add_function(is_general, f))
    }
  } catch {
    e if @lib.CErrors::noncritical(e) => on_error(names, e)
    e => raise e
  }
}

///|
/// The constants of the functions [fixpoint_exprl] just declared, with
/// fresh universe instances (the fold shared by both cases of
/// [register_struct]).
fn gp_register_struct_pconstants(
  fixpoint_exprl : @list.List[@vernac.RecursiveExprGen],
) -> (@engine.EvarMap, @list.List[(@kernel.KerPair, @kernel.Instance)]) raise {
  let (evd, rev_pconstants) = fixpoint_exprl.fold(
    init=(@engine.EvarMap::from_env(@library.Global::env()), @list.List([])),
    (acc, fe) => {
      let (evd, l) : (
        @engine.EvarMap,
        @list.List[(@kernel.KerPair, @kernel.Instance)],
      ) = acc
      let (evd, c) = evd.fresh_global(
        @library.Global::env(),
        gp_option_get(
          @interp.locate_reference(@library.qualid_of_ident(fe.fname.v)),
        ),
      )
      let (cst, u) = @engine.dest_const(evd, c)
      let u = @engine.EInstance::kind(evd, u)
      (evd, l.prepend((cst, u)))
    },
  )
  (evd, rev_pconstants.rev())
}

///|
/// [register_struct is_rec (rec_order, fixpoint_exprl)]
fn register_struct(
  is_rec : Bool,
  fix : @vernac.FixpointsExpr,
) -> (
  @vernac.DeclareProof?,
  @engine.EvarMap,
  @list.List[(@kernel.KerPair, @kernel.Instance)],
) raise {
  let (rec_order, fixpoint_exprl) = fix
  match fixpoint_exprl {
    More(fe, tail=Empty) if !is_rec => {
      let body = match fe.body_def {
        Some(body) => body
        None => @lib.user_err(@lib.str("Body of Function must be given."))
      }
      @vernac.do_definition(
        loc?=fe.fname.loc,
        sealed_=false,
        name=fe.fname.v,
        poly=@engine.poly_flags_default,
        kind=@interp.DefinitionObjectKind::Definition,
        fe.univs,
        fe.binders,
        None,
        body,
        Some(fe.rtype),
      )
      let (evd, pconstants) = gp_register_struct_pconstants(fixpoint_exprl)
      (None, evd, pconstants)
    }
    _ => {
      let (pm, p) = @vernac.do_mutually_recursive(
        sealed_=false,
        refine=false,
        program_mode=false,
        poly=@engine.poly_flags_default,
        kind=IsDefinition(Fixpoint),
        (CFixRecOrder(rec_order), fixpoint_exprl),
      )
      guard pm is None && p is None else {
        abort("Gen_principle.register_struct: assertion failed")
      }
      let (evd, pconstants) = gp_register_struct_pconstants(fixpoint_exprl)
      (None, evd, pconstants)
    }
  }
}

///|
/// [generate_correction_proof_wf f_ref tcc_lemma_ref is_mes functional_ref
/// eq_ref rec_arg_num rec_arg_type relation _ _ _ _]
fn generate_correction_proof_wf(
  f_ref : @kernel.KerPair,
  tcc_lemma_ref : Ref[TccLemmaValue],
  is_mes : Bool,
  functional_ref : @kernel.KerPair,
  eq_ref : @kernel.KerPair,
  rec_arg_num : Int32,
  rec_arg_type : @kernel.Constr,
  relation : @kernel.Constr,
  _ : Int32,
  _ : Array[@kernel.KerPair],
  _ : Array[@kernel.Constr],
  _ : Int32,
) -> @engine.Tactic[Unit] {
  prove_principle_for_gen(
    (f_ref, functional_ref, eq_ref),
    tcc_lemma_ref,
    is_mes,
    rec_arg_num,
    rec_arg_type,
    relation,
  )
}

///|
/// [generate_type env evd g_to_f f graph]: builds the completeness (resp.
/// correctness) lemma type if [g_to_f = true] (resp. [g_to_f = false])
/// where [graph] is the graph of [f], decomposed as the context and the
/// conclusion:
/// [forall (x_1:t_1)...(x_n:t_n), let fv := f x_1...x_n in, forall res,
/// graph x_1...x_n res -> res = fv] (resp. [res = fv -> graph x_1...x_n
/// res]).
fn generate_type(
  env : @kernel.Env,
  evd : Ref[@engine.EvarMap],
  g_to_f : Bool,
  f : @kernel.Constr,
  graph : @kernel.Constr,
) -> (@list.List[@kernel.RelDecl], @kernel.Constr, @kernel.Constr) raise {
  // we deduce the number of arguments of the function and its returned type
  // from the graph
  let (evd1, graph) = evd.val.fresh_global(
    env,
    IndRef(@engine.dest_ind(evd.val, graph).0),
  )
  evd.val = evd1
  let (sigma, graph_arity) = @pretyping.type_of(env, evd.val, graph)
  evd.val = sigma
  let (ctxt, _) = @engine.decompose_prod_decls_e(evd.val, graph_arity)
  let (fun_ctxt, res_type) = match ctxt.decls {
    Empty | More(_, tail=Empty) =>
      @lib.anomaly(@lib.str("Not a valid context."))
    More(decl, tail=fun_ctxt) => (fun_ctxt, decl.get_type())
  }
  fn args_from_decl(
    i : Int32,
    accu : @list.List[@kernel.Constr],
    l : @list.List[@kernel.RelDecl],
  ) -> @list.List[@kernel.Constr] {
    match l {
      Empty => accu
      More(LocalDef(_), tail=l) => args_from_decl(i + 1, accu, l)
      More(_, tail=l) => {
        let t = @engine.mk_rel(i)
        args_from_decl(i + 1, accu.prepend(t), l)
      }
    }
  }

  // We need to name the vars [res] and [fv]
  let filter = (decl : @kernel.RelDecl) => {
    match decl.name() {
      Name(id) => Some(id)
      Anonymous => None
    }
  }
  let named_ctxt = gp_set_of_list(fun_ctxt.filter_map(filter))
  let res_id = @engine.next_ident_away_in_goal(env, "_res", named_ctxt)
  let fv_id = @engine.next_ident_away_in_goal(
    env,
    "fv",
    named_ctxt.insert(res_id),
  )
  // we can then type the argument to be applied to the function [f]
  let args_as_rels = args_from_decl(1, @list.List([]), fun_ctxt).to_array()
  // the hypothesis [res = fv] can then be computed. We will need to lift it
  // by one in order to use it as a conclusion
  let make_eq = make_eq()
  let res_eq_f_of_args = @kernel.mk_app(make_eq, [
    @engine.Vars::lift(2, res_type),
    @engine.mk_rel(1),
    @engine.mk_rel(2),
  ])
  // The hypothesis [graph x_1...x_n res] can then be computed. We will
  // need to lift it by one in order to use it as a conclusion
  let args_and_res_as_rels = args_from_decl(3, @list.List([]), fun_ctxt).to_array()
  args_and_res_as_rels.push(@engine.mk_rel(1))
  let graph_applied = @kernel.mk_app(graph, args_and_res_as_rels)
  // The [pre_context] is the defined to be the context corresponding to
  // [forall (x_1:t_1)...(x_n:t_n), let fv := f x_1...x_n in, forall res,]
  let pre_ctxt = fun_ctxt
    .prepend(
      LocalDef(
        @kernel.BinderAnnot::make(Name(fv_id), Relevant),
        @kernel.mk_app(f, args_as_rels),
        res_type,
      ),
    )
    .prepend(
      LocalAssum(
        @kernel.BinderAnnot::make(Name(res_id), Relevant),
        @engine.Vars::lift(1, res_type),
      ),
    )
  // and we can return the solution depending on which lemma type we are
  // defining
  if g_to_f {
    (
      pre_ctxt.prepend(
        LocalAssum(
          @kernel.BinderAnnot::make(Anonymous, Relevant),
          graph_applied,
        ),
      ),
      @engine.Vars::lift(1, res_eq_f_of_args),
      graph,
    )
  } else {
    (
      pre_ctxt.prepend(
        LocalAssum(
          @kernel.BinderAnnot::make(Anonymous, Relevant),
          res_eq_f_of_args,
        ),
      ),
      @engine.Vars::lift(1, graph_applied),
      graph,
    )
  }
}

///|
/// [find_induction_principle env evd f]: searches and returns the [body]
/// and the [type] of [f_rect]. WARNING: while convertible, [type_of body]
/// and [type] can be non equal.
fn find_induction_principle(
  env : @kernel.Env,
  evd : Ref[@engine.EvarMap],
  f : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let (f_as_constant, _u) = match @engine.kind(evd.val, f) {
    Const(c, u) => (c, u)
    _ => @lib.user_err(@lib.str("Must be used with a function"))
  }
  match find_function_infos(f_as_constant) {
    None => raise @clib.NotFound
    Some(infos) =>
      match infos.rect_lemma {
        None => raise @clib.NotFound
        Some(rect_lemma) => {
          let (evd1, rect_lemma) = evd.val.fresh_global(
            env,
            ConstRef(rect_lemma),
          )
          let (evd1, typ) = @pretyping.type_of(
            refresh=true,
            env,
            evd1,
            rect_lemma,
          )
          evd.val = evd1
          (rect_lemma, typ)
        }
      }
  }
}

///|
/// [generate_fresh_id x avoid i]
fn generate_fresh_id(
  x : String,
  avoid : @list.List[String],
  i : Int32,
) -> @list.List[String] {
  if i == 0 {
    @list.List([])
  } else {
    let id = @engine.next_ident_away_in_goal(
      @library.Global::env(),
      x,
      gp_set_of_list(avoid),
    )
    generate_fresh_id(x, avoid.prepend(id), i - 1).prepend(id)
  }
}

///|
/// The intro patterns of the branches of [prove_fun_correct].
type GpIntroPats = @list.List[
  @lib.CAst[
    @proofs.IntroPatternExpr[
      (@kernel.Env, @engine.EvarMap) -> (@engine.EvarMap, @kernel.Constr) raise,
    ],
  ],
]

///|
/// [prove_fun_correct evd graphs_constr schemes lemmas_types_infos i]: the
/// tactic used to prove the correctness lemma of the [i]th function. The
/// lemma (generated by [generate_type], in zeta normal form) is
/// [forall (x_1:t_1)...(x_n:t_n), forall res, res = f x_1...x_n ->
/// graph x_1...x_n res]; the proof introduces [x_1...x_n], does a
/// functional induction on [f x_1...x_n] using [schemes.(i)], and in each
/// branch introduces [res] and [hres : res = f x_1...x_n], rewrites [hres]
/// and applies the corresponding constructor of the graph.
fn prove_fun_correct(
  evd : @engine.EvarMap,
  graphs_constr : Array[@kernel.Constr],
  schemes : Array[(@kernel.Constr, @kernel.Constr)],
  lemmas_types_infos : Array[
    (@kernel.Constr, (@list.List[@kernel.RelDecl], @kernel.Constr)),
  ],
  i : Int32,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    // first of all we recreate the lemmas types to be used as predicates of
    // the induction principle that is
    // [fun (x_1:t_1)...(x_n:t_n)=> fun fv => fun res => res = fv ->
    // graph x_1...x_n res]
    // we the get the definition of the graphs block
    let (graph_ind, u) = @engine.dest_ind(evd, graphs_constr[i])
    let kn = graph_ind.mind
    let (mib, _) = @library.Global::lookup_inductive(graph_ind)
    // and the principle to use in this lemma in zeta normal form
    let (f_principle, princ_type) = schemes[i]
    let princ_type = @pretyping.nf_zeta(@library.Global::env(), evd, princ_type)
    let princ_infos = @tactics.compute_elim_sig(evd, princ_type)
    // The number of args of the function is then easily computable
    let nb_fun_args = @engine.nb_prod(g.sigma(), g.concl()) - 2
    let args_names = generate_fresh_id("x", @list.List([]), nb_fun_args)
    let ids = args_names.concat(@proofs.pf_ids_of_hyps(g))
    // Since we cannot ensure that the functional principle is defined in the
    // environment and due to the bug #1174, we will need to pose the
    // principle using a name
    let principle_id = @engine.next_ident_away_in_goal(
      @library.Global::env(),
      "princ",
      gp_set_of_list(ids),
    )
    let ids = ids.prepend(principle_id)
    // We get the branches of the principle
    let branches = princ_infos.branches.decls.rev()
    // and built the intro pattern for each of them
    let intro_pats : @list.List[GpIntroPats] = branches.map(decl => {
      generate_fresh_id(
        "y",
        ids,
        @engine.decompose_prod_decls_e(evd, decl.get_type()).0.length(),
      ).map(id => {
        @lib.CAst::make(
          @proofs.IntroPatternExpr::IntroNaming(IntroIdentifier(id)),
        )
      })
    })
    // before building the full intro pattern for the principle
    let eq_ind = make_eq()
    let eq_construct = {
      let (ind, u) = @engine.dest_ind(evd, eq_ind)
      @engine.mk_construct_ui(ind, u, 1)
    }
    // The next to referencies will be used to find out which constructor to
    // apply in each branch
    let ind_number = Ref(0)
    let min_constr_number = Ref(0)
    // The tactic to prove the ith branch of the principle
    let prove_branch = (i : Int32, pat : GpIntroPats) => {
      // We get the identifiers of this branch
      let pre_args = pat
        .rev()
        .fold(init=@list.List([]), (acc, p) => {
          match p.v {
            IntroNaming(IntroIdentifier(id)) => acc.prepend(id)
            _ => @lib.anomaly(@lib.str("Not an identifier."))
          }
        })
      // We can then recompute the arguments of the constructor. For each
      // [hid] introduced by this branch, if [hid] has type
      // [forall res, res=fv -> graph.(j) x_1 x_n res] the corresponding
      // arguments of the constructor are [fv (hid fv (refl_equal fv))].
      // If [hid] has another type the corresponding argument of the
      // constructor is [hid]
      let constructor_args0 = (g : @engine.Goal) => {
        pre_args
        .rev()
        .fold(init=@list.List([]), (acc, hid) => {
          let type_of_hid = @proofs.pf_get_hyp_typ(hid, g)
          let sigma = g.sigma()
          match @engine.kind(sigma, type_of_hid) {
            Prod(_, _, t1) =>
              match @engine.kind(sigma, t1) {
                Prod(_, t2, t3) =>
                  match (@engine.kind(sigma, t2), @engine.kind(sigma, t3)) {
                    (App(eq, args), App(graph1, _)) if @engine.eq_constr_e(
                        sigma, eq, eq_ind,
                      ) &&
                      graphs_constr
                      .iter()
                      .any(c => @engine.eq_constr_nounivs(sigma, graph1, c)) =>
                      acc
                      .prepend(
                        @kernel.mk_app(@engine.mk_var(hid), [
                          args[2],
                          @kernel.mk_app(eq_construct, [args[0], args[2]]),
                        ]),
                      )
                      .prepend(args[2])
                    _ => acc.prepend(@engine.mk_var(hid))
                  }
                _ => acc.prepend(@engine.mk_var(hid))
              }
            _ => acc.prepend(@engine.mk_var(hid))
          }
        })
      }
      // in fact we must also add the parameters to the constructor args
      let constructor_args = (g : @engine.Goal) => {
        let params_id = gp_list_chop(princ_infos.nparams, args_names).0
        let rest = constructor_args0(g)
        params_id.map(@engine.mk_var).concat(rest)
      }
      // We then get the constructor corresponding to this branch and
      // modifies the references has needed i.e. if the constructor is the
      // last one of the current inductive then add one the number of the
      // inductive to take and add the number of constructor of the previous
      // graph to the minimal constructor number
      let constructor_ = {
        let constructor_num = i - min_constr_number.val
        let length = gp_array_get(mib.mind_packets, ind_number.val).mind_consnames.length()
        if constructor_num <= length {
          @kernel.Constructor::{
            ind: { mind: kn, idx: ind_number.val, },
            idx: constructor_num,
          }
        } else {
          ind_number.val += 1
          min_constr_number.val = min_constr_number.val + length
          @kernel.Constructor::{
            ind: { mind: kn, idx: ind_number.val, },
            idx: 1,
          }
        }
      }
      // we can then build the final proof term
      let app_constructor = (g : @engine.Goal) => {
        @engine.applist(
          @engine.mk_construct_u(constructor_, u),
          constructor_args(g),
        )
      }
      // an apply the tactic
      let (res, hres) = match generate_fresh_id("z", ids, 2) {
        More(res, tail=More(hres, tail=Empty)) => (res, hres)
        _ => abort("Gen_principle.prove_fun_correct: assert false")
      }
      @tactics.tcl_thenlist(
        @list.List([
          gp_observe_tac(
            "h_intro_patterns ",
            match pat {
              Empty => @tactics.tcl_idtac()
              _ => @tactics.intro_patterns(false, pat)
            },
          ),
          // unfolding of all the defined variables introduced by this branch
          // zeta normalizing of the conclusion
          gp_cbv_no_delta(consts=@list.List([])),
          gp_observe_tac("toto ", @engine.tcl_unit(())),
          // introducing the result of the graph and the equality hypothesis
          gp_observe_tac(
            "introducing",
            @tactics.tcl_map(gp_intro, @list.List([res, hres])),
          ),
          // replacing [res] with its value
          gp_observe_tac(
            "rewriting res value",
            @tactics.rewrite_lr(@engine.mk_var(hres)),
          ),
          // Conclusion
          gp_observe_tac(
            "exact",
            @engine.Goal::enter(g => @tactics.exact_check(app_constructor(g))),
          ),
        ]),
      )
    }
    // end of branche proof
    let lemmas = lemmas_types_infos.map(info => {
      let (_, (ctxt, concl)) = info
      match ctxt {
        More(hres, tail=More(res, tail=More(decl, tail=ctxt))) =>
          @engine.it_mk_lambda_or_letin_e(
            @engine.it_mk_prod_or_letin_e(
              concl,
              gp_rel(@list.List([hres, res])),
            ),
            gp_rel(ctxt.prepend(LocalAssum(decl.annot(), decl.get_type()))),
          )
        _ => @lib.anomaly(@lib.str("bad context."))
      }
    })
    let param_names = gp_list_chop(princ_infos.nparams, args_names).0
    let params = param_names.map(@engine.mk_var)
    let lemmas = @list.List(lemmas.map(c => @engine.applist(c, params)))
    // The bindings of the principle that is the params of the principle and
    // the different lemma types
    let bindings = {
      let (params_bindings, avoid) = gp_list_fold_left2(
        (acc, decl : @kernel.RelDecl, p : @kernel.Constr) => {
          let (bindings, avoid) : (
            @list.List[@kernel.Constr],
            @list.List[String],
          ) = acc
          let id = @engine.next_ident_away(
            @engine.name_get_id(decl.name()),
            gp_set_of_list(avoid),
          )
          (bindings.prepend(p), avoid.prepend(id))
        },
        (@list.List([]), @proofs.pf_ids_of_hyps(g)),
        princ_infos.params.decls,
        params.rev(),
      )
      let lemmas_bindings = gp_list_fold_left2(
        (acc, decl : @kernel.RelDecl, p : @kernel.Constr) => {
          let (bindings, avoid) : (
            @list.List[@kernel.Constr],
            @list.List[String],
          ) = acc
          let id = @engine.next_ident_away(
            @engine.name_get_id(decl.name()),
            gp_set_of_list(avoid),
          )
          (
            bindings.prepend(@pretyping.nf_zeta(g.env(), g.sigma(), p)),
            avoid.prepend(id),
          )
        },
        (@list.List([]), avoid),
        princ_infos.predicates.decls,
        lemmas,
      ).0.rev()
      params_bindings.concat(lemmas_bindings)
    }
    let branch_tacs = intro_pats.mapi((i0, pat) => {
      let i = i0 + 1
      gp_observe_tac("proving branch " + i.to_string(), prove_branch(i, pat))
    })
    @tactics.tcl_thenlist(
      @list.List([
        gp_observe_tac(
          "principle",
          @tactics.assert_by(
            Name(principle_id),
            princ_type,
            @tactics.exact_check(f_principle),
          ),
        ),
        gp_observe_tac(
          "intro args_names",
          @tactics.tcl_map(gp_intro, args_names),
        ),
        gp_observe_tac("idtac", @tactics.tcl_idtac()),
        @tactics.tcl_thens(
          gp_observe_tac(
            "functional_induction",
            @engine.Goal::enter(_gl => {
              let term = @kernel.mk_app(
                @engine.mk_var(principle_id),
                bindings.to_array(),
              )
              @tactics.tcl_typeofthen(refresh=true, term, (_, _) => {
                @tactics.apply(term)
              })
            }),
          ),
          branch_tacs,
        ),
      ]),
    )
  })
}
