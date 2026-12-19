// Port of plugins/funind/glob_term_to_relation.ml (+ .mli): building the
// graph (inductive relation) of functions defined by [Function] from their
// glob_constr bodies. This file holds the first phase (the pseudo
// constructors computed by [build_entry_lc]); glob_term_to_relation_part2.mbt
// holds the second phase ([rebuild_cons]), the parameter detection and
// [build_inductive].
//
// Deviations:
// - Names: the private helpers carry the prefix [gtr_]; the constructors of
//   [binder_type] ([Lambda], [Prod], [LetIn]) are [BtLambda], [BtProd],
//   [BtLetIn] (to avoid ambiguities with the kernel's constructors); the
//   records [build_entry_pre_return] / [build_entry_return] are the structs
//   [GtrPreReturn] / [GtrReturn]; the private exception [Continue] is the
//   suberror [GtrContinue]; [rocq_True_ref] / [rocq_False_ref] are
//   [gtr_rocq_true_ref] / [gtr_rocq_false_ref].
// - [observe] takes an already computed [Pp.t], as upstream (its argument
//   is evaluated even when debugging is off, so a printer raising there is
//   observable, as in OCaml).
// - Evaluation order: where several printers that may raise occur in one
//   [++] chain of an [observe] or error message, or in components of a
//   tuple/constructor that may raise ([Constrextern] calls of
//   [CLetIn]/[CLocalDef]), they are computed right to left, as OCaml
//   evaluates them; likewise the [@] of [those_pattern_preconds] (its right
//   operand first) and the arguments of [List.fold_right] (the initial
//   accumulator first).
// - Errors: [List.map2], [List.fold_left2], [List.fold_right2],
//   [List.map3] on lists of different lengths raise
//   [@clib.InvalidArgument("List.map2")] etc. (before traversing the lists,
//   while OCaml raises when it reaches the end of the shorter one: this
//   only differs on ill-formed input); [List.find] raises
//   [@clib.NotFound]; [List.hd] raises [Failure("hd")]; [CList.chop] raises
//   [Failure("List.chop")]; [Array.get] out of bounds raises
//   [@clib.InvalidArgument("index out of bounds")]. [Inductiveops.
//   find_rectype] / [find_inductive]'s [Not_found] is their [None] result.
//   [assert false] / [assert c] are [abort]s. A [UserError] handler looks
//   through [@lib.LocatedError].
// - [Environ.QConstruct.equal] / [QGlobRef.equal] are [==].
// - [Detyping.detype Detyping.Now ~flags:(PrintingFlags.Detype.current ())]
//   is [gtops_detype_now] (glob_termops.mbt).

///|
/// [observe strm]
fn gtr_observe(strm : @lib.Pp) -> Unit {
  if do_observe() {
    @lib.Feedback::msg_debug(strm)
  }
}

///|
/// [binder_type]
priv enum GtrBinderType {
  BtLambda(@kernel.Name)
  BtProd(@kernel.Name)
  BtLetIn(@kernel.Name)
}

///|
/// [glob_context]
type GtrGlobContext = @list.List[(GtrBinderType, @pretyping.GlobConstr)]

///|
/// ['a build_entry_pre_return]
priv struct GtrPreReturn[A] {
  /// the binding context of the result
  context : GtrGlobContext
  /// The value
  value : A
}

///|
/// ['a build_entry_return]
priv struct GtrReturn[A] {
  result : @list.List[GtrPreReturn[A]]
  to_avoid : @list.List[String]
}

///|
/// [List.map2 f l1 l2]
fn[A, B, C] gtr_list_map2(
  f : (A, B) -> C raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] raise {
  if l1.length() != l2.length() {
    raise @clib.InvalidArgument("List.map2")
  }
  let res = []
  for p in l1.zip(l2) {
    res.push(f(p.0, p.1))
  }
  @list.List(res)
}

///|
/// [List.fold_right2 f l1 l2 init]
fn[A, B, C] gtr_list_fold_right2(
  f : (A, B, C) -> C raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
  init : C,
) -> C raise {
  if l1.length() != l2.length() {
    raise @clib.InvalidArgument("List.fold_right2")
  }
  let mut acc = init
  for p in l1.zip(l2).rev() {
    acc = f(p.0, p.1, acc)
  }
  acc
}

///|
/// [List.fold_left2 f init l1 l2]
fn[A, B, C] gtr_list_fold_left2(
  f : (C, A, B) -> C raise?,
  init : C,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> C raise {
  if l1.length() != l2.length() {
    raise @clib.InvalidArgument("List.fold_left2")
  }
  let mut acc = init
  for p in l1.zip(l2) {
    acc = f(acc, p.0, p.1)
  }
  acc
}

///|
/// [CList.chop n l]
fn[A] gtr_list_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  let acc = []
  let mut l = l
  let mut i = n
  while i != 0 {
    match l {
      More(h, tail=t) => {
        acc.push(h)
        l = t
        i = i - 1
      }
      Empty => raise Failure("List.chop")
    }
  }
  (@list.List(acc), l)
}

///|
/// [a.(i)]
fn[A] gtr_array_get(a : Array[A], i : Int32) -> A raise {
  if i < 0 || i >= a.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  a[i]
}

///|
/// [Id.Set.filter not_free_in_t s] with [not_free_in_t id = not (is_free_in
/// id t)].
fn gtr_filter_not_free_in(
  t : @pretyping.GlobConstr,
  s : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] raise {
  s.filter(id => !is_free_in(id, t))
}

///|
/// [solve_trivial_holes pat_as_term e]
fn gtr_solve_trivial_holes(
  pat_as_term : @pretyping.GlobConstr,
  e : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  match (pat_as_term.get(), e.get()) {
    (GHole(_), _) => e
    (GApp(fp, argsp), GApp(fe, argse)) if @pretyping.glob_constr_eq(fp, fe) => {
      let args = gtr_list_map2(gtr_solve_trivial_holes, argsp, argse)
      gtops_mk(GApp(gtr_solve_trivial_holes(fp, fe), args))
    }
    (_, _) => pat_as_term
  }
}

///|
/// [compose_glob_context [(bt_1,n_1,t_1);......] rt]: returns
/// [b_1(n_1,t_1,.....,bn(n_k,t_k,rt))] where the [b_i]'s are the binders
/// corresponding to the [bt_i]'s.
fn gtr_compose_glob_context(
  ctxt : GtrGlobContext,
  rt : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  ctxt
  .to_array()
  .rev_fold(init=rt, (acc, x) => {
    let (bt, t) = x
    match bt {
      BtLambda(n) => mk_glambda(n, t, acc)
      BtProd(n) => mk_gprod(n, t, acc)
      BtLetIn(n) => mk_gletin(n, t, None, acc)
    }
  })
}

///|
/// [combine_results combine_fun res1 res2]: combine two results [res1] and
/// [res2] w.r.t. [combine_fun].
fn[A, B, C] gtr_combine_results(
  combine_fun : (GtrPreReturn[A], GtrPreReturn[B]) -> GtrPreReturn[C] raise?,
  res1 : GtrReturn[A],
  res2 : GtrReturn[B],
) -> GtrReturn[C] raise? {
  let pre_result = res1.result.map(res1 => {
    // for each result in arg_res, we add it in each args_res
    res2.result.map(res2 => combine_fun(res1, res2))
  })
  // and then we flatten the map
  {
    result: pre_result.flatten(),
    to_avoid: list_union_eq((a, b) => a == b, res1.to_avoid, res2.to_avoid),
  }
}

///|
/// [combine_args arg args]: the combination function for an argument with
/// a list of arguments.
fn[A] gtr_combine_args(
  arg : GtrPreReturn[A],
  args : GtrPreReturn[@list.List[A]],
) -> GtrPreReturn[@list.List[A]] {
  {
    // Note that the binding context of [arg] MUST be placed before the one
    // of [args] in order to preserve possible type dependencies
    context: arg.context.concat(args.context),
    value: args.value.prepend(arg.value),
  }
}

///|
/// [ids_of_binder bt]
fn gtr_ids_of_binder(bt : GtrBinderType) -> @sorted_set.SortedSet[String] {
  match bt {
    BtLetIn(Anonymous) | BtProd(Anonymous) | BtLambda(Anonymous) =>
      @sorted_set.SortedSet::empty()
    BtLetIn(Name(id)) | BtProd(Name(id)) | BtLambda(Name(id)) =>
      @sorted_set.SortedSet::singleton(id)
  }
}

///|
/// [change_vars_in_binder mapping ctxt]
fn gtr_change_vars_in_binder(
  mapping : @sorted_map.SortedMap[String, String],
  ctxt : GtrGlobContext,
) -> GtrGlobContext raise {
  match ctxt {
    Empty => @list.List([])
    More((bt, t), tail=l) => {
      let new_mapping = gtr_ids_of_binder(bt).fold(init=mapping, (m, id) => {
        m.remove(id)
      })
      let rest = if new_mapping.is_empty() {
        l
      } else {
        gtr_change_vars_in_binder(new_mapping, l)
      }
      // OCaml evaluates the tail of [::] first
      rest.prepend((bt, change_vars(mapping, t)))
    }
  }
}

///|
/// [replace_var_by_term_in_binder x_id term ctxt]
fn gtr_replace_var_by_term_in_binder(
  x_id : String,
  term : @pretyping.GlobConstr,
  ctxt : GtrGlobContext,
) -> GtrGlobContext raise {
  match ctxt {
    Empty => @list.List([])
    More((bt, t), tail=l) => {
      let rest = if gtr_ids_of_binder(bt).contains(x_id) {
        l
      } else {
        gtr_replace_var_by_term_in_binder(x_id, term, l)
      }
      // OCaml evaluates the tail of [::] first
      rest.prepend((bt, replace_var_by_term(x_id, term, t)))
    }
  }
}

///|
/// [add_bt_names bt s]
fn gtr_add_bt_names(
  bt : GtrBinderType,
  s : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  gtr_ids_of_binder(bt).union(s)
}

///|
/// [apply_args ctxt body args]
fn gtr_apply_args(
  ctxt : GtrGlobContext,
  body : @pretyping.GlobConstr,
  args : @list.List[@pretyping.GlobConstr],
) -> (GtrGlobContext, @pretyping.GlobConstr) raise {
  let need_convert_id = (avoid : @sorted_set.SortedSet[String], id : String) => {
    args.any(a => is_free_in(id, a)) || avoid.contains(id)
  }
  let need_convert = (avoid : @sorted_set.SortedSet[String], bt : GtrBinderType) => {
    gtr_ids_of_binder(bt).any(id => need_convert_id(avoid, id))
  }
  let next_name_away = (
    na : @kernel.Name,
    mapping : @sorted_map.SortedMap[String, String],
    avoid : @sorted_set.SortedSet[String],
  ) => {
    match na {
      Name(id) if avoid.contains(id) => {
        let new_id = @engine.next_ident_away(id, avoid)
        (
          @kernel.Name::Name(new_id),
          mapping.insert(id, new_id),
          avoid.insert(new_id),
        )
      }
      _ => (na, mapping, avoid)
    }
  }
  let next_bt_away = (bt : GtrBinderType, avoid : @sorted_set.SortedSet[String]) => {
    match bt {
      BtLetIn(na) => {
        let (new_na, mapping, new_avoid) = next_name_away(
          na,
          @sorted_map.SortedMap::empty(),
          avoid,
        )
        (BtLetIn(new_na), mapping, new_avoid)
      }
      BtProd(na) => {
        let (new_na, mapping, new_avoid) = next_name_away(
          na,
          @sorted_map.SortedMap::empty(),
          avoid,
        )
        (BtProd(new_na), mapping, new_avoid)
      }
      BtLambda(na) => {
        let (new_na, mapping, new_avoid) = next_name_away(
          na,
          @sorted_map.SortedMap::empty(),
          avoid,
        )
        (BtLambda(new_na), mapping, new_avoid)
      }
    }
  }
  fn do_apply(
    avoid : @sorted_set.SortedSet[String],
    ctxt : GtrGlobContext,
    body : @pretyping.GlobConstr,
    args : @list.List[@pretyping.GlobConstr],
  ) -> (GtrGlobContext, @pretyping.GlobConstr) raise {
    match (ctxt, args) {
      // No more args
      (_, Empty) => (ctxt, body)
      // no more fun
      (Empty, _) => {
        let (f, args1) = glob_decompose_app(body)
        (ctxt, mk_gapp(f, args1.concat(args)))
      }
      (More((BtLambda(Anonymous), _), tail=ctxt1), More(_, tail=args1)) =>
        do_apply(avoid, ctxt1, body, args1)
      (More((BtLambda(Name(id)), _), tail=ctxt1), More(arg, tail=args1)) => {
        let (_new_avoid, new_ctxt1, new_body, new_id) = if need_convert_id(
            avoid, id,
          ) {
          let new_avoid = avoid.insert(id)
          let new_id = @engine.next_ident_away(id, new_avoid)
          let new_avoid1 = new_avoid.insert(new_id)
          let mapping = @sorted_map.SortedMap::singleton(id, new_id)
          let new_ctxt1 = gtr_change_vars_in_binder(mapping, ctxt1)
          let new_body = change_vars(mapping, body)
          (new_avoid1, new_ctxt1, new_body, new_id)
        } else {
          (avoid.insert(id), ctxt1, body, id)
        }
        let new_body = replace_var_by_term(new_id, arg, new_body)
        let new_ctxt1 = gtr_replace_var_by_term_in_binder(
          new_id, arg, new_ctxt1,
        )
        do_apply(avoid, new_ctxt1, new_body, args1)
      }
      (More((bt, t), tail=ctxt1), _) => {
        let (new_avoid, new_ctxt1, new_body, new_bt) = {
          let new_avoid = gtr_add_bt_names(bt, avoid)
          if need_convert(avoid, bt) {
            let (new_bt, mapping, new_avoid) = next_bt_away(bt, new_avoid)
            let new_body = change_vars(mapping, body)
            let new_ctxt1 = gtr_change_vars_in_binder(mapping, ctxt1)
            (new_avoid, new_ctxt1, new_body, new_bt)
          } else {
            (new_avoid, ctxt1, body, bt)
          }
        }
        let (new_ctxt1, new_body) = do_apply(
          new_avoid, new_ctxt1, new_body, args,
        )
        (new_ctxt1.prepend((new_bt, t)), new_body)
      }
    }
  }

  do_apply(@sorted_set.SortedSet::empty(), ctxt, body, args)
}

///|
/// [combine_app f args]
fn gtr_combine_app(
  f : GtrPreReturn[@pretyping.GlobConstr],
  args : GtrPreReturn[@list.List[@pretyping.GlobConstr]],
) -> GtrPreReturn[@pretyping.GlobConstr] raise {
  let (new_ctxt, new_value) = gtr_apply_args(f.context, f.value, args.value)
  {
    // Note that the binding context of [args] MUST be placed before the one
    // of the applied value in order to preserve possible type dependencies
    context: args.context.concat(new_ctxt),
    value: new_value,
  }
}

///|
/// [combine_lam n t b]
fn gtr_combine_lam(
  n : @kernel.Name,
  t : GtrPreReturn[@pretyping.GlobConstr],
  b : GtrPreReturn[@pretyping.GlobConstr],
) -> GtrPreReturn[@pretyping.GlobConstr] {
  {
    context: @list.List([]),
    value: mk_glambda(
      n,
      gtr_compose_glob_context(t.context, t.value),
      gtr_compose_glob_context(b.context, b.value),
    ),
  }
}

///|
/// [combine_prod2 n t b]
fn gtr_combine_prod2(
  n : @kernel.Name,
  t : GtrPreReturn[@pretyping.GlobConstr],
  b : GtrPreReturn[@pretyping.GlobConstr],
) -> GtrPreReturn[@pretyping.GlobConstr] {
  {
    context: @list.List([]),
    value: mk_gprod(
      n,
      gtr_compose_glob_context(t.context, t.value),
      gtr_compose_glob_context(b.context, b.value),
    ),
  }
}

///|
/// [combine_prod n t b]
fn gtr_combine_prod(
  n : @kernel.Name,
  t : GtrPreReturn[@pretyping.GlobConstr],
  b : GtrPreReturn[@pretyping.GlobConstr],
) -> GtrPreReturn[@pretyping.GlobConstr] {
  {
    context: t.context.concat(b.context.prepend((BtProd(n), t.value))),
    value: b.value,
  }
}

///|
/// [combine_letin n t b]
fn gtr_combine_letin(
  n : @kernel.Name,
  t : GtrPreReturn[@pretyping.GlobConstr],
  b : GtrPreReturn[@pretyping.GlobConstr],
) -> GtrPreReturn[@pretyping.GlobConstr] {
  {
    context: t.context.concat(b.context.prepend((BtLetIn(n), t.value))),
    value: b.value,
  }
}

///|
/// [mk_result ctxt value avoid]
fn[A] gtr_mk_result(
  ctxt : GtrGlobContext,
  value : A,
  avoid : @list.List[String],
) -> GtrReturn[A] {
  { result: @list.List([{ context: ctxt, value, }]), to_avoid: avoid, }
}

// Some functions to deal with overlapping patterns

///|
/// [rocq_True_ref ()]
fn gtr_rocq_true_ref() -> @kernel.GlobRef raise {
  @library.lib_ref("core.True.type")
}

///|
/// [rocq_False_ref ()]
fn gtr_rocq_false_ref() -> @kernel.GlobRef raise {
  @library.lib_ref("core.False.type")
}

///|
/// [make_discr_match_el [e1,...en]]: the list of expressions on which we
/// will do the matching.
fn gtr_make_discr_match_el(
  el : @list.List[@pretyping.GlobConstr],
) -> @pretyping.TomatchTuples {
  el.map(e => (e, (@kernel.Name::Anonymous, None)))
}

///|
/// [make_discr_match_brl i [pat_1,...,pat_n]]: a discrimination pattern
/// matching on the ith expression ([True] for [pat_i], [False] for the
/// others).
fn gtr_make_discr_match_brl(
  i : Int32,
  brl : @pretyping.CasesClauses,
) -> @pretyping.CasesClauses raise {
  brl.mapi((j, br) => {
    let (idl, patl, _) = br.v
    @lib.CAst::make(
      if j == i {
        (idl, patl, mk_gref(gtr_rocq_true_ref()))
      } else {
        (idl, patl, mk_gref(gtr_rocq_false_ref()))
      },
    )
  })
}

///|
/// [make_discr_match brl el i]: an hypothesis which reduces to true iff
/// [brl_{i}] is the first branch matched by [el].
fn gtr_make_discr_match(
  brl : @pretyping.CasesClauses,
  el : @list.List[@pretyping.GlobConstr],
  i : Int32,
) -> @pretyping.GlobConstr raise {
  // OCaml evaluates the tuple right to left
  let brl1 = gtr_make_discr_match_brl(i, brl)
  mk_gcases(None, gtr_make_discr_match_el(el), brl1)
}

// functions used to build case expression from lettuple and if ones

///|
/// [build_constructors_of_type env ind' argl]: the array of patterns of its
/// inductive argument.
fn gtr_build_constructors_of_type(
  env : @kernel.Env,
  ind1 : @kernel.Inductive,
  argl : @list.List[@pretyping.GlobConstr],
) -> Array[@pretyping.CasesPattern] raise {
  let (mib, ind) = @kernel.lookup_mind_specif(env, ind1)
  let npar = mib.mind_nparams
  let res = []
  for i, _ in ind.mind_consnames {
    let construct : @kernel.Constructor = { ind: ind1, idx: i + 1, }
    let constructref : @kernel.GlobRef = ConstructRef(construct)
    let _implicit_positions_of_cst = @interp.implicits_of_global(constructref)
    let cst_narg = @pretyping.constructor_nallargs(env, construct)
    let argl = if argl.is_empty() {
      @list.List::repeat(cst_narg, mk_ghole())
    } else {
      @list.List::repeat(npar, mk_ghole()).concat(argl)
    }
    let pat_as_term = mk_gapp(
      mk_gref(ConstructRef({ ind: ind1, idx: i + 1, })),
      argl,
    )
    res.push(
      @pretyping.cases_pattern_of_glob_constr(env, Anonymous, pat_as_term),
    )
  }
  res
}

// Main functions

///|
/// [raw_push_named (na, raw_value, raw_typ) env]
fn gtr_raw_push_named(
  na : @kernel.Name,
  raw_value : @kernel.Constr?,
  raw_typ : @pretyping.GlobConstr,
  env : @kernel.Env,
) -> @kernel.Env raise {
  match na {
    Anonymous => env
    Name(id) => {
      let (typ, _) = @pretyping.understand(
        expected_type=IsType,
        env,
        @engine.EvarMap::from_env(env),
        raw_typ,
      )
      // TODO relevance
      let r = @engine.ERelevance::relevant()
      match raw_value {
        None => @engine.push_named(ProofVar, NLocalAssum(id, r, typ), env)
        Some(value) =>
          @engine.push_named(ProofVar, NLocalDef(id, r, value, typ), env)
      }
    }
  }
}

///|
/// [Inductiveops.find_rectype env (Evd.from_env env) typ] where [Not_found]
/// is [assert false].
fn gtr_find_rectype_or_abort(
  env : @kernel.Env,
  typ : @kernel.Constr,
) -> @pretyping.InductiveType raise {
  let r = @pretyping.find_rectype(env, @engine.EvarMap::from_env(env), typ) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound =>
      abort("Glob_term_to_relation: find_rectype: assert false")
    e => raise e
  }
  match r {
    Some(it) => it
    None => abort("Glob_term_to_relation: find_rectype: assert false")
  }
}

///|
/// [add_pat_variables sigma pat typ env]
fn gtr_add_pat_variables(
  sigma : @engine.EvarMap,
  pat : @pretyping.CasesPattern,
  typ : @kernel.Constr,
  env : @kernel.Env,
) -> @kernel.Env raise {
  fn add_pat_variables(
    env : @kernel.Env,
    pat : @pretyping.CasesPattern,
    typ : @kernel.Constr,
  ) -> @kernel.Env raise {
    gtr_observe(
      @lib.str("new rel env := ") +
      @printing.pr_rel_context_of(env, @engine.EvarMap::from_env(env)),
    )
    match pat.get() {
      PatVar(na) =>
        @engine.push_rel(
          LocalAssum(
            @kernel.BinderAnnot::make(na, @engine.ERelevance::relevant()),
            typ,
          ),
          env,
        )
      PatCstr(c, patl, _) => {
        let IndType(indf, _) = gtr_find_rectype_or_abort(env, typ)
        let constructors = @pretyping.get_constructors(env, indf)
        let cstr_summary = match
          constructors.iter().find_first(cs => c == cs.cs_cstr.0) {
          Some(cs) => cs
          None => raise @clib.NotFound
        }
        let cs_args_types : @list.List[@kernel.Constr] = cstr_summary.cs_args.decls.map(d => {
            d.get_type()
          },
        )
        gtr_list_fold_left2(add_pat_variables, env, patl, cs_args_types.rev())
      }
    }
  }

  let new_env = add_pat_variables(env, pat, typ)
  // [Context.Rel.fold_outside]: from the outermost declaration
  let mut acc_env = env
  let mut ctxt : @list.List[@kernel.Constr] = @list.List([])
  for decl in @engine.rel_context(new_env).decls.to_array().rev() {
    let env = acc_env
    match decl {
      LocalAssum({ name: Anonymous, .. }, _)
      | LocalDef({ name: Anonymous, .. }, _, _) =>
        abort("Glob_term_to_relation.add_pat_variables: assert false")
      LocalAssum({ name: Name(id), relevance, }, t) => {
        let new_t = @kernel.substl(ctxt.to_array(), t)
        let p_new_t = @printing.pr_lconstr_env(env, sigma, new_t)
        let p_t = @printing.pr_lconstr_env(env, sigma, t)
        gtr_observe(
          @lib.str("for variable ") +
          @printing.pr_id(id) +
          @lib.fnl() +
          @lib.str("old type := ") +
          p_t +
          @lib.fnl() +
          @lib.str("new type := ") +
          p_new_t +
          @lib.fnl(),
        )
        acc_env = env.push_named(ProofVar, NLocalAssum(id, relevance, new_t))
        ctxt = ctxt.prepend(@kernel.Constr::Var(id))
      }
      LocalDef({ name: Name(id), relevance, }, v, t) => {
        let new_t = @kernel.substl(ctxt.to_array(), t)
        let new_v = @kernel.substl(ctxt.to_array(), v)
        let p_new_v = @printing.pr_lconstr_env(env, sigma, new_v)
        let p_v = @printing.pr_lconstr_env(env, sigma, v)
        let p_new_t = @printing.pr_lconstr_env(env, sigma, new_t)
        let p_t = @printing.pr_lconstr_env(env, sigma, t)
        gtr_observe(
          @lib.str("for variable ") +
          @printing.pr_id(id) +
          @lib.fnl() +
          @lib.str("old type := ") +
          p_t +
          @lib.fnl() +
          @lib.str("new type := ") +
          p_new_t +
          @lib.fnl() +
          @lib.str("old value := ") +
          p_v +
          @lib.fnl() +
          @lib.str("new value := ") +
          p_new_v +
          @lib.fnl(),
        )
        acc_env = env.push_named(
          ProofVar,
          NLocalDef(id, relevance, new_v, new_t),
        )
        ctxt = ctxt.prepend(@kernel.Constr::Var(id))
      }
    }
  }
  let res = acc_env
  gtr_observe(
    @lib.str("new var env := ") +
    @printing.pr_named_context_of(res, @engine.EvarMap::from_env(env)),
  )
  res
}

///|
/// [pattern_to_term_and_type env typ pat]
fn gtr_pattern_to_term_and_type(
  env : @kernel.Env,
  typ : @kernel.Constr,
  pat : @pretyping.CasesPattern,
) -> @pretyping.GlobConstr raise {
  match pat.get() {
    PatVar(Anonymous) =>
      abort("Glob_term_to_relation.pattern_to_term_and_type: assert false")
    PatVar(Name(id)) => mk_gvar(id)
    PatCstr(constr, patternl, _) => {
      let cst_narg = @pretyping.constructor_nallargs(env, constr)
      let IndType(indf, _) = gtr_find_rectype_or_abort(env, typ)
      let constructors = @pretyping.get_constructors(env, indf)
      let cstr_summary = match
        constructors.iter().find_first(cs => cs.cs_cstr.0 == constr) {
        Some(cs) => cs
        None => raise @clib.NotFound
      }
      let cs_args_types : @list.List[@kernel.Constr] = cstr_summary.cs_args.decls.map(d => {
          d.get_type()
        },
      )
      let (_, cstl) = @pretyping.dest_ind_family(indf)
      let csta = cstl.to_array()
      let n = cst_narg - patternl.length()
      if n < 0 {
        raise @clib.InvalidArgument("Array.init")
      }
      let implicit_args = []
      for i in 0..<n {
        // XXX should we use full printing flags?
        implicit_args.push(
          gtops_detype_now(
            env,
            @engine.EvarMap::from_env(env),
            gtr_array_get(csta, i),
          ),
        )
      }
      let patl_as_term = gtr_list_map2(
        (t, p) => gtr_pattern_to_term_and_type(env, t, p),
        cs_args_types.rev(),
        patternl,
      )
      mk_gapp(
        mk_gref(ConstructRef(constr)),
        @list.List(implicit_args).concat(patl_as_term),
      )
    }
  }
}

///|
/// [pr_glob_constr_env env x]
fn gtr_pr_glob_constr_env(
  env : @kernel.Env,
  x : @pretyping.GlobConstr,
) -> @lib.Pp raise {
  @printing.pr_glob_constr_env(env, @engine.EvarMap::from_env(env), x)
}

///|
/// [Pretyping.understand env (Evd.from_env env) c]
fn gtr_understand(
  env : @kernel.Env,
  c : @pretyping.GlobConstr,
) -> (@kernel.Constr, @engine.UState) raise {
  @pretyping.understand(env, @engine.EvarMap::from_env(env), c)
}

///|
/// [Retyping.get_type_of env (Evd.from_env env) c]
fn gtr_get_type_of(
  env : @kernel.Env,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.get_type_of(env, @engine.EvarMap::from_env(env), c)
}

///|
/// The arguments lists of constructors of [args], combined
/// ([List.fold_right] over [args] from [mk_result [] [] avoid]).
fn gtr_build_args_res(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  funnames : @sorted_set.SortedSet[String],
  avoid : @list.List[String],
  args : @list.List[@pretyping.GlobConstr],
) -> GtrReturn[@list.List[@pretyping.GlobConstr]] raise {
  args
  .rev()
  .fold(init=gtr_mk_result(@list.List([]), @list.List([]), avoid), (
    ctxt_argsl,
    arg,
  ) => {
    let arg_res = gtr_build_entry_lc(
      env,
      sigma,
      funnames,
      ctxt_argsl.to_avoid,
      arg,
    )
    gtr_combine_results(gtr_combine_args, arg_res, ctxt_argsl)
  })
}

///|
/// [Inductiveops.find_inductive env (Evd.from_env env) b_typ] with the
/// error message of [build_entry_lc] for [Not_found].
fn gtr_find_inductive_or_err(
  env : @kernel.Env,
  b : @pretyping.GlobConstr,
  rt : @pretyping.GlobConstr,
  b_typ : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr]) raise {
  let r = @pretyping.find_inductive(env, @engine.EvarMap::from_env(env), b_typ) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => None
    e => raise e
  }
  match r {
    Some(x) => x
    None => {
      let p_rt = gtr_pr_glob_constr_env(env, rt)
      let p_b = gtr_pr_glob_constr_env(env, b)
      @lib.user_err(
        @lib.str("Cannot find the inductive associated to ") +
        p_b +
        @lib.str(" in ") +
        p_rt +
        @lib.str(". try again with a cast"),
      )
    }
  }
}

///|
/// [build_entry_lc env sigma funnames avoid rt]: the list (in fact a
/// [build_entry_return]) of constructors corresponding to [rt] when
/// replacing calls to [funnames] by calls to the corresponding graphs.
///
/// WARNING: The terms constructed here are only USING the glob_constr
/// syntax but are highly bad formed. Each term [f t1 ... tn] (where [f]
/// appears in [funnames]) is replaced by a pseudo term
/// [forall res, res t1 ... tn, res]. A reconstruction phase is done later.
fn gtr_build_entry_lc(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  funnames : @sorted_set.SortedSet[String],
  avoid : @list.List[String],
  rt : @pretyping.GlobConstr,
) -> GtrReturn[@pretyping.GlobConstr] raise {
  gtr_observe(@lib.str(" Entering : ") + gtr_pr_glob_constr_env(env, rt))
  match rt.get() {
    GRef(_)
    | GVar(_)
    | GEvar(_)
    | GPatVar(_)
    | GSort(_)
    | GHole(_)
    | GGenarg(_)
    | GInt(_)
    | GFloat(_)
    | GString(_) =>
      // do nothing (except changing type of course)
      gtr_mk_result(@list.List([]), rt, avoid)
    GApp(_, _) => {
      let (f, args) = glob_decompose_app(rt)
      // create the arguments lists of constructors and combine them
      let args_res = gtr_build_args_res(env, sigma, funnames, avoid, args)
      match f.get() {
        GLambda(_) => {
          fn aux(
            t : @pretyping.GlobConstr,
            l : @list.List[@pretyping.GlobConstr],
          ) -> @pretyping.GlobConstr {
            match l {
              Empty => t
              More(u, tail=l) =>
                gtops_mk(
                  match t.get() {
                    GLambda(na, _, _, _, b) =>
                      GLetIn(na, None, u, None, aux(b, l))
                    _ => GApp(t, l)
                  },
                )
            }
          }

          gtr_build_entry_lc(env, sigma, funnames, avoid, aux(f, args))
        }
        GVar(id) if funnames.contains(id) => {
          // if we have [f t1 ... tn] with [f]$\in$[fnames] then we create a
          // fresh variable [res], add [res] and its "value" (i.e.
          // [res v1 ... vn]) to each pseudo constructor build for the
          // arguments (i.e. a pseudo context [ctxt] and a pseudo value
          // "v1 ... vn". The "value" of this branch is then simply [res]
          // XXX here and other [understand] calls drop the ctx
          let (rt_as_constr, _) = gtr_understand(env, rt)
          let rt_typ = gtr_get_type_of(env, rt_as_constr)
          // XXX should we use full printing flags?
          let res_raw_type = gtops_detype_now(
            env,
            @engine.EvarMap::from_env(env),
            rt_typ,
          )
          let res = fresh_id(args_res.to_avoid, "_res")
          let new_avoid = args_res.to_avoid.prepend(res)
          let res_rt = mk_gvar(res)
          let new_result = args_res.result.map(arg_res => {
            let new_hyps : GtrGlobContext = @list.List([
              (BtProd(Name(res)), res_raw_type),
              (
                BtProd(Anonymous),
                mk_gapp(res_rt, arg_res.value.prepend(mk_gvar(id))),
              ),
            ])
            { context: arg_res.context.concat(new_hyps), value: res_rt, }
          })
          { result: new_result, to_avoid: new_avoid, }
        }
        GVar(_)
        | GEvar(_)
        | GPatVar(_)
        | GHole(_)
        | GGenarg(_)
        | GSort(_)
        | GRef(_) =>
          // if have [g t1 ... tn] with [g] not appearing in [funnames] then
          // foreach [ctxt,v1 ... vn] in [args_res] we return
          // [ctxt, g v1 .... vn]
          {
            result: args_res.result.map(args_res => {
              context: args_res.context,
              value: mk_gapp(f, args_res.value),
            }),
            to_avoid: args_res.to_avoid,
          }
        GApp(_) =>
          // we have collected all the app in [glob_decompose_app]
          abort("Glob_term_to_relation.build_entry_lc: assert false")
        GLetIn(n, _, v, t, b) => {
          // if we have [(let x := v in b) t1 ... tn] , we discard our work
          // and compute the list of constructor for
          // [let x = v in (b t1 ... tn)] up to alpha conversion
          let (new_n, new_b, _new_avoid) = match n {
            Name(id) if args.any(a => is_free_in(id, a)) => {
              // need to alpha-convert the name
              let new_id = @engine.next_ident_away(
                id,
                gtops_id_set_of_list(avoid),
              )
              let new_avoid = avoid.prepend(id)
              let new_b = replace_var_by_term(id, gtops_mk(GVar(id)), b)
              (@kernel.Name::Name(new_id), new_b, new_avoid)
            }
            _ => (n, b, avoid)
          }
          gtr_build_entry_lc(
            env,
            sigma,
            funnames,
            avoid,
            mk_gletin(new_n, v, t, mk_gapp(new_b, args)),
          )
        }
        GCases(_) | GIf(_) | GLetTuple(_) | GProj(_) => {
          // we have [(match e1, ...., en with ..... end) t1 tn] we first
          // compute the result from the case and then combine each of them
          // with each of args one
          let f_res = gtr_build_entry_lc(
            env,
            sigma,
            funnames,
            args_res.to_avoid,
            f,
          )
          gtr_combine_results(gtr_combine_app, f_res, args_res)
        }
        GCast(b, _, _) =>
          // for an applied cast we just trash the cast part and restart the
          // work. WARNING: We need to restart since [b] itself should be an
          // application term
          gtr_build_entry_lc(env, sigma, funnames, avoid, mk_gapp(b, args))
        GRec(_) => @lib.user_err(@lib.str("Not handled GRec"))
        GProd(_) => @lib.user_err(@lib.str("Cannot apply a type"))
        GInt(_) => @lib.user_err(@lib.str("Cannot apply an integer"))
        GFloat(_) => @lib.user_err(@lib.str("Cannot apply a float"))
        GString(_) => @lib.user_err(@lib.str("Cannot apply a string"))
        GArray(_) => @lib.user_err(@lib.str("Cannot apply an array"))
      }
    }
    GProj(f, params, c) => {
      // create the arguments lists of constructors and combine them
      let args_res = gtr_build_args_res(
        env,
        sigma,
        funnames,
        avoid,
        params.concat(@list.List([c])),
      )
      {
        to_avoid: args_res.to_avoid,
        result: args_res.result.map(args_res => {
          // [List.sep_last]
          let (c, params) = match args_res.value.rev() {
            Empty => raise Failure("sep_last")
            More(hd, tail=tl) => (hd, tl.rev())
          }
          { context: args_res.context, value: gtops_mk(GProj(f, params, c)), }
        }),
      }
    }
    GLambda(n, _, _, t, b) => {
      // we first compute the list of constructor corresponding to the body
      // of the function, then the one corresponding to the type and combine
      // the two result
      let t_res = gtr_build_entry_lc(env, sigma, funnames, avoid, t)
      let new_n : @kernel.Name = match n {
        Name(_) => n
        Anonymous => Name(fresh_id(@list.List([]), "_x"))
      }
      let new_env = gtr_raw_push_named(new_n, None, t, env)
      let b_res = gtr_build_entry_lc(new_env, sigma, funnames, avoid, b)
      gtr_combine_results((t, b) => gtr_combine_lam(new_n, t, b), t_res, b_res)
    }
    GProd(n, _, _, t, b) => {
      // we first compute the list of constructor corresponding to the body
      // of the function, then the one corresponding to the type and combine
      // the two result
      let t_res = gtr_build_entry_lc(env, sigma, funnames, avoid, t)
      let new_env = gtr_raw_push_named(n, None, t, env)
      let b_res = gtr_build_entry_lc(new_env, sigma, funnames, avoid, b)
      if t_res.result.length() == 1 && b_res.result.length() == 1 {
        gtr_combine_results((t, b) => gtr_combine_prod2(n, t, b), t_res, b_res)
      } else {
        gtr_combine_results((t, b) => gtr_combine_prod(n, t, b), t_res, b_res)
      }
    }
    GLetIn(n, _, v, typ, b) => {
      // we first compute the list of constructor corresponding to the body
      // of the function, then the one corresponding to the value [t] and
      // combine the two result
      let v = match typ {
        None => v
        Some(t) => gtops_mk(GCast(v, Some(DEFAULTcast), t), loc?=rt.loc)
      }
      let v_res = gtr_build_entry_lc(env, sigma, funnames, avoid, v)
      let (v_as_constr, _) = gtr_understand(env, v)
      let v_type = gtr_get_type_of(env, v_as_constr)
      // TODO relevance
      let v_r = @engine.ERelevance::relevant()
      let new_env = match n {
        Anonymous => env
        Name(id) =>
          @engine.push_named(
            ProofVar,
            NLocalDef(id, v_r, v_as_constr, v_type),
            env,
          )
      }
      let b_res = gtr_build_entry_lc(new_env, sigma, funnames, avoid, b)
      gtr_combine_results((t, b) => gtr_combine_letin(n, t, b), v_res, b_res)
    }
    GCases(_, _, el, brl) => {
      // we create the discrimination function and treat the case itself
      let make_discr = (el, i) => gtr_make_discr_match(brl, el, i)
      gtr_build_entry_lc_from_case(
        env, sigma, funnames, make_discr, el, brl, avoid,
      )
    }
    GIf(b, (_, _), lhs, rhs) => {
      let (b_as_constr, _) = gtr_understand(env, b)
      let b_typ = gtr_get_type_of(env, b_as_constr)
      let (ind, _) = gtr_find_inductive_or_err(env, b, rt, b_typ)
      let case_pats = gtr_build_constructors_of_type(env, ind.0, @list.List([]))
      if case_pats.length() != 2 {
        abort("Glob_term_to_relation.build_entry_lc: assertion failed")
      }
      let brl = @list.List([lhs, rhs]).mapi((i, x) => {
        @lib.CAst::make((@list.List([]), @list.List([case_pats[i]]), x))
      })
      let match_expr = mk_gcases(
        None,
        @list.List([(b, (@kernel.Name::Anonymous, None))]),
        brl,
      )
      gtr_build_entry_lc(env, sigma, funnames, avoid, match_expr)
    }
    GLetTuple(nal, _, b, e) => {
      let nal_as_glob_constr = nal.map(na => {
        match na {
          Name(id) => mk_gvar(id)
          Anonymous => mk_ghole()
        }
      })
      let (b_as_constr, _) = gtr_understand(env, b)
      let b_typ = gtr_get_type_of(env, b_as_constr)
      let (ind, _) = gtr_find_inductive_or_err(env, b, rt, b_typ)
      let case_pats = gtr_build_constructors_of_type(
        env,
        ind.0,
        nal_as_glob_constr,
      )
      if case_pats.length() != 1 {
        abort("Glob_term_to_relation.build_entry_lc: assertion failed")
      }
      let br = @lib.CAst::make((@list.List([]), @list.List([case_pats[0]]), e))
      let match_expr = mk_gcases(
        None,
        @list.List([(b, (@kernel.Name::Anonymous, None))]),
        @list.List([br]),
      )
      gtr_build_entry_lc(env, sigma, funnames, avoid, match_expr)
    }
    GRec(_) => @lib.user_err(@lib.str("Not handled GRec"))
    GCast(b, _, _) => gtr_build_entry_lc(env, sigma, funnames, avoid, b)
    GArray(_) => @lib.user_err(@lib.str("Not handled GArray"))
  }
}

///|
/// [build_entry_lc_from_case env sigma funname make_discr el brl avoid]
fn gtr_build_entry_lc_from_case(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  funname : @sorted_set.SortedSet[String],
  make_discr : (@list.List[@pretyping.GlobConstr], Int32) -> @pretyping.GlobConstr raise,
  el : @pretyping.TomatchTuples,
  brl : @pretyping.CasesClauses,
  avoid : @list.List[String],
) -> GtrReturn[@pretyping.GlobConstr] raise {
  match el {
    // this case correspond to match <nothing> with .... !
    Empty =>
      abort("Glob_term_to_relation.build_entry_lc_from_case: assert false")
    el => {
      // this case correspond to [match el with brl end]: we first compute
      // the list of lists corresponding to [el] and combine them. Then for
      // each element of the combinations, we compute the result we compute
      // one list per branch in [brl] and finally we just concatenate those
      // list
      let case_resl = gtr_build_args_res(
        env,
        sigma,
        funname,
        avoid,
        el.map(x => x.0),
      )
      let types = el.map(x => {
        let (case_arg, _) = x
        let (case_arg_as_constr, _) = gtr_understand(env, case_arg)
        gtr_get_type_of(env, case_arg_as_constr)
      })
      // The next works only if the match is not dependent
      let results = case_resl.result.map(ca => {
        let res = gtr_build_entry_lc_from_case_term(
          env,
          sigma,
          types,
          funname,
          make_discr,
          @list.List([]),
          brl,
          case_resl.to_avoid,
          ca,
        )
        res
      })
      {
        result: results.map(r => r.result).flatten(),
        to_avoid: results.fold(init=@list.List([]), (acc, r) => {
          list_union_eq((a, b) => a == b, acc, r.to_avoid)
        }),
      }
    }
  }
}

///|
/// [build_entry_lc_from_case_term env sigma types funname make_discr
/// patterns_to_prevent brl avoid matched_expr]
fn gtr_build_entry_lc_from_case_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  types : @list.List[@kernel.Constr],
  funname : @sorted_set.SortedSet[String],
  make_discr : (@list.List[@pretyping.GlobConstr], Int32) -> @pretyping.GlobConstr raise,
  patterns_to_prevent : @list.List[
    (
      @list.List[(@pretyping.CasesPattern) -> (Bool, Bool) raise],
      @list.List[
        (@list.List[String], @pretyping.GlobConstr) -> @pretyping.GlobConstr raise,
      ],
    ),
  ],
  brl : @pretyping.CasesClauses,
  avoid : @list.List[String],
  matched_expr : GtrPreReturn[@list.List[@pretyping.GlobConstr]],
) -> GtrReturn[@pretyping.GlobConstr] raise {
  match brl {
    // computed_branches
    Empty => { result: @list.List([]), to_avoid: avoid, }
    More(br, tail=brl1) => {
      // alpha conversion to prevent name clashes
      let (idl, patl, return_) = alpha_br(avoid, br).v
      // for now we can no more use idl as an identifier
      let new_avoid = idl.concat(avoid)
      // building a list of precondition stating that we are not in this
      // branch (will be used in the following recursive calls)
      let new_env = gtr_list_fold_right2(
        (pat, typ, env) => gtr_add_pat_variables(sigma, pat, typ, env),
        patl,
        types,
        env,
      )
      let not_those_patterns : @list.List[
        (@list.List[String], @pretyping.GlobConstr) -> @pretyping.GlobConstr raise,
      ] = gtr_list_map2(
        (pat, typ) => {
          (avoid : @list.List[String], pat1_as_term : @pretyping.GlobConstr) => {
            let (renamed_pat, _, _) = alpha_pat(avoid, pat)
            let pat_ids = get_pattern_id(renamed_pat)
            let env_with_pat_ids = gtr_add_pat_variables(
              sigma, pat, typ, new_env,
            )
            let init = glob_make_neq(pat1_as_term, pattern_to_term(renamed_pat))
            pat_ids
            .rev()
            .fold(init~, (acc, id) => {
              let typ_of_id = @pretyping.type_of_variable(env_with_pat_ids, id)
              // XXX should we use full printing flags?
              let raw_typ_of_id = gtops_detype_now(
                env_with_pat_ids,
                @engine.EvarMap::from_env(env),
                typ_of_id,
              )
              mk_gprod(Name(id), raw_typ_of_id, acc)
            })
          }
        },
        patl,
        types,
      )
      // Checking if we can be in this branch (will be used in the following
      // recursive calls)
      let unify_with_those_patterns : @list.List[
        (@pretyping.CasesPattern) -> (Bool, Bool) raise,
      ] = patl.map(pat => {
        pat1 => {
          // OCaml evaluates the pair right to left
          let eq = eq_cases_pattern(env, pat, pat1)
          (are_unifiable(env, pat, pat1), eq)
        }
      })
      // we first compute the other branch result (in ordrer to keep the
      // order of the matching as much as possible)
      let brl1_res = gtr_build_entry_lc_from_case_term(
        env,
        sigma,
        types,
        funname,
        make_discr,
        patterns_to_prevent.prepend(
          (unify_with_those_patterns, not_those_patterns),
        ),
        brl1,
        avoid,
        matched_expr,
      )
      // We now create the precondition of this branch i.e.
      // 1- the list of variable appearing in the different patterns of this
      //    branch and the list of equation stating than el = patl
      //    (List.flatten ...)
      // 2- If there exists a previous branch which pattern unify with the
      //    one of this branch then a discrimination precond stating that we
      //    are not in a previous branch (if List.exists ...)
      // OCaml evaluates the right operand of [@] first
      let discr_preconds : GtrGlobContext = if patterns_to_prevent.any(x => {
          let (unifl, _) = x
          let (unif, _) = gtr_list_map2(
            (x : (@pretyping.CasesPattern) -> (Bool, Bool) raise, y) => x(y),
            unifl,
            patl,
          ).unzip()
          unif.all(x => x)
        }) {
        let i = patterns_to_prevent.length()
        let pats_as_constr = gtr_list_map2(
          (t, p) => gtr_pattern_to_term_and_type(new_env, t, p),
          types,
          patl,
        )
        @list.List([(BtProd(Anonymous), make_discr(pats_as_constr, i))])
      } else {
        @list.List([])
      }
      if patl.length() != matched_expr.value.length() ||
        patl.length() != types.length() {
        raise @clib.InvalidArgument("List.map3")
      }
      let pattern_preconds = []
      for x in patl.zip(matched_expr.value).zip(types) {
        let ((pat, e), typ_as_constr) = x
        let this_pat_ids = ids_of_pat(pat)
        // XXX should we use full printing flags?
        let typ = gtops_detype_now(
          new_env,
          @engine.EvarMap::from_env(env),
          typ_as_constr,
        )
        let pat_as_term = pattern_to_term(pat)
        // removing trivial holes
        let pat_as_term = gtr_solve_trivial_holes(pat_as_term, e)
        let init : GtrGlobContext = @list.List([
          (BtProd(Anonymous), glob_make_eq(typ~, pat_as_term, e)),
        ])
        pattern_preconds.push(
          idl
          .rev()
          .fold(init~, (acc, id) => {
            if this_pat_ids.contains(id) {
              let typ_of_id = @pretyping.type_of_variable(new_env, id)
              // XXX should we use full printing flags?
              let raw_typ_of_id = gtops_detype_now(
                new_env,
                @engine.EvarMap::from_env(env),
                typ_of_id,
              )
              acc.prepend((BtProd(Name(id)), raw_typ_of_id))
            } else {
              acc
            }
          }),
        )
      }
      let those_pattern_preconds : GtrGlobContext = @list.List(pattern_preconds)
        .flatten()
        .concat(discr_preconds)
      // We compute the result of the value returned by the branch
      let return_res = gtr_build_entry_lc(
        new_env, sigma, funname, new_avoid, return_,
      )
      // and combine it with the preconds computed for this branch
      let this_branch_res = return_res.result.map(res => {
        context: matched_expr.context
        .concat(those_pattern_preconds)
        .concat(res.context),
        value: res.value,
      })
      { ..brl1_res, result: this_branch_res.concat(brl1_res.result), }
    }
  }
}
