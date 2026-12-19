// Port of plugins/funind/functional_principles_types.ml (+ .mli): turns the
// induction principle of a graph inductive into a functional one.
//
// Deviations:
// - The private exceptions [Toberemoved_with_rel] and [Toberemoved] are the
//   private suberrors [FptToberemovedWithRel(n, c)] and [FptToberemoved].
// - The local [observe] is [fpt_observe]; as upstream, its message is
//   computed (and the terms printed) before the debug flag is tested.
// - [Hashtbl tbl] is a builtin [Map] (ids are added once; [Hashtbl.find]
//   raising [Not_found] is [@clib.NotFound]).
// - [Environ.lookup_rel] raising [Not_found] (an [assert false] upstream)
//   aborts. [destRel] on a non-[Rel] raises [@kernel.DestKO].
//   [List.tl []] raises [Failure("tl")]; an array index out of bounds raises
//   [@clib.InvalidArgument("index out of bounds")] ([fpt_aget]).
// - [Environ.QMutInd.equal env] is [==] on [KerPair] (the canonical
//   equality). [Vars.replace_vars] on kernel terms is
//   [@engine.Vars::replace_vars] with the empty evar map.
// - The mutually recursive local functions [compute_new_princ_type*] are the
//   top-level [fpt_compute_new_princ_type*], taking the local definitions
//   they use ([is_dom], [is_pte], [get_fun_num], [mk_replacement],
//   [dummy_var]) in a private struct [FptCtx].

///|
/// [exception Toberemoved_with_rel of int * constr]
priv suberror FptToberemovedWithRel {
  FptToberemovedWithRel(Int32, @kernel.Constr)
}

///|
/// [exception Toberemoved]
priv suberror FptToberemoved

///|
/// [observe s]
fn fpt_observe(s : @lib.Pp) -> Unit {
  if do_observe() {
    @lib.Feedback::msg_debug(s)
  }
}

///|
/// [pop t]
fn fpt_pop(t : @kernel.Constr) -> @kernel.Constr {
  @kernel.lift(-1, t)
}

///|
/// [List.tl l]
fn[A] fpt_list_tl(l : @list.List[A]) -> @list.List[A] raise {
  match l {
    Empty => raise Failure("tl")
    More(_, tail~) => tail
  }
}

///|
/// [a.(i)]: raises [Invalid_argument "index out of bounds"] as OCaml does.
fn[A] fpt_aget(a : Array[A], i : Int32) -> A raise {
  if i < 0 || i >= a.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  a[i]
}

///|
/// [compute_new_princ_type_from_rel env rel_to_fun sorts princ_type]:
/// transforms an inductive induction principle into a functional one.
pub fn compute_new_princ_type_from_rel(
  env : @kernel.Env,
  rel_to_fun : Array[@kernel.Constr],
  sorts : Array[@kernel.Sort],
  princ_type : @kernel.Constr,
) -> @kernel.Constr raise {
  let princ_type = @engine.of_constr(princ_type)
  let princ_type_info = @tactics.compute_elim_sig(
    @engine.EvarMap::empty(),
    princ_type,
  ) // FIXME
  let env_with_params = @engine.push_rel_context(princ_type_info.params, env)
  let tbl : Map[String, String] = Map([])
  fn change_predicates_names(
    avoid : @list.List[String],
    predicates : @list.List[@kernel.RelDecl],
  ) -> @list.List[@kernel.RelDecl] raise {
    match predicates {
      Empty => @list.List([])
      More(decl, tail=predicates) =>
        match decl.name() {
          Name(x) => {
            let id = @engine.next_ident_away(
              x,
              @sorted_set.SortedSet::from_iter(avoid.iter()),
            )
            tbl.set(id, x)
            let decl = fpt_rel_decl_set_name(Name(id), decl)
            @list.cons(
              decl,
              change_predicates_names(@list.cons(id, avoid), predicates),
            )
          }
          Anonymous => @lib.anomaly(@lib.str("Anonymous property binder."))
        }
    }
  }

  let avoid = @engine.ids_of_context(env_with_params)
  let princ_type_info = {
    ..princ_type_info,
    predicates: {
      decls: change_predicates_names(avoid, princ_type_info.predicates.decls),
    },
  }
  //   observe (str "starting princ_type := " ++ pr_lconstr_env env princ_type);
  //   observe (str "princ_infos : " ++ pr_elim_scheme princ_type_info);
  let change_predicate_sort = (i : Int32, decl : @kernel.RelDecl) => {
    let new_sort = fpt_aget(sorts, i)
    let (args, _) = @kernel.decompose_prod_decls(decl.get_type())
    let real_args = if princ_type_info.indarg_in_concl {
      @kernel.RelContext::{ decls: fpt_list_tl(args.decls), }
    } else {
      args
    }
    let annot = decl.annot()
    let na = @engine.name_get_id(annot.name)
    @kernel.NamedDecl::NLocalAssum(
      na,
      annot.relevance,
      @kernel.it_mk_prod_or_letin(@engine.mk_sort(new_sort), real_args),
    )
  }
  let new_predicates = {
    let acc = []
    let mut i = 0
    for decl in princ_type_info.predicates.decls {
      acc.push(change_predicate_sort(i, decl))
      i = i + 1
    }
    @list.List(acc)
  }
  let env_with_params_and_predicates = new_predicates
    .to_array()
    .rev_fold(init=env_with_params, (env, decl) => {
      env.push_named(ProofVar, decl)
    })
  let rel_as_kn = match princ_type_info.indref {
    Some(IndRef(ind)) => ind.mind
    _ => @lib.user_err(@lib.str("Not a valid predicate"))
  }
  let ptes_vars = new_predicates.map(d => d.id())
  let is_pte = {
    let set = ptes_vars
      .to_array()
      .rev_fold(init=@sorted_set.SortedSet::empty(), (s, id) => s.insert(id))
    (t : @kernel.Constr) => {
      match t {
        Var(id) => set.contains(id)
        _ => false
      }
    }
  }
  let pre_princ = {
    let indarg_concl = match princ_type_info.indarg {
      None => princ_type_info.concl
      Some(d) => @engine.mk_prod_or_letin(d, princ_type_info.concl)
    }
    @engine.it_mk_prod_or_letin_e(
      @engine.it_mk_prod_or_letin_e(indarg_concl, princ_type_info.args),
      princ_type_info.branches,
    )
  }
  let pre_princ = @kernel.substl(
    ptes_vars.map(@engine.mk_var).to_array(),
    pre_princ,
  )
  let is_dom = (c : @kernel.Constr) => {
    match c {
      Ind(ind, _) => ind.mind == rel_as_kn
      Construct(cstr, _) => cstr.ind.mind == rel_as_kn
      _ => false
    }
  }
  let get_fun_num = (c : @kernel.Constr) => {
    match c {
      Ind(ind, _) => ind.idx
      Construct(cstr, _) => cstr.ind.idx
      _ => abort("Functional_principles_types.get_fun_num: assert false")
    }
  }
  let dummy_var = @engine.mk_var("________")
  let mk_replacement = (
    c : @kernel.Constr,
    i : Int32,
    args : Array[@kernel.Constr],
  ) => {
    // OCaml evaluates the arguments of [mkApp] right to left
    let args = array_get_start(args).map(fpt_pop)
    let res = @kernel.mk_app(fpt_aget(rel_to_fun, i), args)
    let empty = @engine.EvarMap::empty()
    let pres = @printing.pr_lconstr_env(env, empty, res)
    let pc = @printing.pr_lconstr_env(env, empty, c)
    fpt_observe(@lib.str("replacing ") + pc + @lib.str(" by ") + pres)
    res
  }
  let ctx : FptCtx = { is_dom, is_pte, get_fun_num, mk_replacement, dummy_var, }
  //   observe (str "Computing new principe from " ++ pr_lconstr_env  env_with_params_and_predicates pre_princ);
  let (pre_res, _) = fpt_compute_new_princ_type(
    ctx,
    princ_type_info.indarg_in_concl,
    env_with_params_and_predicates,
    pre_princ,
  )
  let pre_res = {
    let subst = []
    let mut i = 1
    for id in ptes_vars {
      subst.push((id, @engine.mk_rel(i)))
      i = i + 1
    }
    @engine.Vars::replace_vars(
      @engine.EvarMap::empty(),
      @list.List(subst),
      @kernel.lift(ptes_vars.length(), pre_res),
    )
  }
  let find_tbl = (id : String) => {
    match tbl.get(id) {
      Some(x) => x
      None => raise @clib.NotFound
    }
  }
  let predicates_ctx = new_predicates.map(d => {
    match d {
      NLocalAssum(id, r, b) =>
        @kernel.RelDecl::LocalAssum(
          { name: Name(find_tbl(id)), relevance: r, },
          b,
        )
      NLocalDef(id, r, t, b) =>
        @kernel.RelDecl::LocalDef(
          { name: Name(find_tbl(id)), relevance: r, },
          t,
          b,
        )
    }
  })
  @kernel.it_mk_prod_or_letin(
    @kernel.it_mk_prod_or_letin(pre_res, { decls: predicates_ctx, }),
    princ_type_info.params,
  )
}

///|
/// [RelDecl.set_name na decl]
fn fpt_rel_decl_set_name(
  na : @kernel.Name,
  decl : @kernel.RelDecl,
) -> @kernel.RelDecl {
  match decl {
    LocalAssum(x, t) => LocalAssum({ ..x, name: na, }, t)
    LocalDef(x, v, t) => LocalDef({ ..x, name: na, }, v, t)
  }
}

///|
/// The local definitions of [compute_new_princ_type_from_rel] used by the
/// mutually recursive [compute_new_princ_type*].
priv struct FptCtx {
  is_dom : (@kernel.Constr) -> Bool
  is_pte : (@kernel.Constr) -> Bool
  get_fun_num : (@kernel.Constr) -> Int32
  mk_replacement : (@kernel.Constr, Int32, Array[@kernel.Constr]) -> @kernel.Constr raise
  dummy_var : @kernel.Constr
}

///|
/// [compute_new_princ_type remove env pre_princ]
fn fpt_compute_new_princ_type(
  ctx : FptCtx,
  remove : Bool,
  env : @kernel.Env,
  pre_princ : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  let res = match pre_princ {
    Rel(n) =>
      match env.lookup_rel_opt(n) {
        Some(LocalAssum(_, t) | LocalDef(_, _, t)) if (ctx.is_dom)(t) =>
          raise FptToberemoved
        Some(_) => (pre_princ, @list.List([]))
        None =>
          abort(
            "Functional_principles_types.compute_new_princ_type: assert false",
          )
      }
    Prod(x, t, b) =>
      fpt_compute_new_princ_type_for_binder(
        ctx,
        remove,
        (x, t, b) => @engine.mk_prod(x, t, b),
        env,
        x,
        t,
        b,
      )
    Lambda(x, t, b) =>
      fpt_compute_new_princ_type_for_binder(
        ctx,
        remove,
        (x, t, b) => @engine.mk_lambda(x, t, b),
        env,
        x,
        t,
        b,
      )
    Ind(_) | Construct(_) if (ctx.is_dom)(pre_princ) => raise FptToberemoved
    App(f, args) if (ctx.is_dom)(f) => {
      let var_to_be_removed = match fpt_aget(args, args.length() - 1) {
        Rel(n) => n
        _ => raise @kernel.DestKO
      }
      let num = (ctx.get_fun_num)(f)
      raise FptToberemovedWithRel(
        var_to_be_removed,
        (ctx.mk_replacement)(pre_princ, num, args),
      )
    }
    App(f, args) => {
      let args = if (ctx.is_pte)(f) && remove {
        array_get_start(args)
      } else {
        args
      }
      let mut acc = (@list.List([]), @list.List([]))
      for i = args.length() - 1; i >= 0; i = i - 1 {
        acc = fpt_compute_new_princ_type_with_acc(
          ctx,
          remove,
          env,
          args[i],
          acc,
        )
      }
      let (new_args, binders_to_remove) = acc
      let (new_f, binders_to_remove_from_f) = fpt_compute_new_princ_type(
        ctx, remove, env, f,
      )
      (
        @kernel.mk_app(new_f, new_args.to_array()),
        list_union_eq(
          @kernel.eq_constr, binders_to_remove_from_f, binders_to_remove,
        ),
      )
    }
    LetIn(x, v, t, b) =>
      fpt_compute_new_princ_type_for_letin(ctx, remove, env, x, v, t, b)
    _ => (pre_princ, @list.List([]))
  }
  res
}

///|
fn fpt_compute_new_princ_type_for_binder(
  ctx : FptCtx,
  remove : Bool,
  bind_fun : (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr) -> @kernel.Constr,
  env : @kernel.Env,
  x : @kernel.BinderAnnot,
  t : @kernel.Constr,
  b : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  try {
    let (new_t, binders_to_remove_from_t) = fpt_compute_new_princ_type(
      ctx, remove, env, t,
    )
    let new_x = { ..x, name: get_name(@engine.ids_of_context(env), x.name), }
    let new_env = env.push_rel(LocalAssum(x, t))
    let (new_b, binders_to_remove_from_b) = fpt_compute_new_princ_type(
      ctx, remove, new_env, b,
    )
    if binders_to_remove_from_b
      .iter()
      .any(c => @kernel.eq_constr(@engine.mk_rel(1), c)) {
      (
        fpt_pop(new_b),
        filter_map(
          c => @kernel.eq_constr(@engine.mk_rel(1), c),
          fpt_pop,
          binders_to_remove_from_b,
        ),
      )
    } else {
      (
        bind_fun(new_x, new_t, new_b),
        list_union_eq(
          @kernel.eq_constr,
          binders_to_remove_from_t,
          binders_to_remove_from_b.map(fpt_pop),
        ),
      )
    }
  } catch {
    FptToberemoved => {
      //          observe (str "Decl of "++Ppconstr.Name.print x ++ str " is removed ");
      let (new_b, binders_to_remove_from_b) = fpt_compute_new_princ_type(
        ctx,
        remove,
        env,
        @kernel.substnl([ctx.dummy_var], 1, b),
      )
      (new_b, binders_to_remove_from_b.map(fpt_pop))
    }
    FptToberemovedWithRel(n, c) => {
      //          observe (str "Decl of "++Ppconstr.Name.print x ++ str " is removed ");
      let (new_b, binders_to_remove_from_b) = fpt_compute_new_princ_type(
        ctx,
        remove,
        env,
        @kernel.substnl([c], n, b),
      )
      (
        new_b,
        list_add_set_eq(
          @kernel.eq_constr,
          @engine.mk_rel(n),
          binders_to_remove_from_b.map(fpt_pop),
        ),
      )
    }
    e => raise e
  }
}

///|
fn fpt_compute_new_princ_type_for_letin(
  ctx : FptCtx,
  remove : Bool,
  env : @kernel.Env,
  x : @kernel.BinderAnnot,
  v : @kernel.Constr,
  t : @kernel.Constr,
  b : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  try {
    let (new_t, binders_to_remove_from_t) = fpt_compute_new_princ_type(
      ctx, remove, env, t,
    )
    let (new_v, binders_to_remove_from_v) = fpt_compute_new_princ_type(
      ctx, remove, env, v,
    )
    let new_x = { ..x, name: get_name(@engine.ids_of_context(env), x.name), }
    let new_env = env.push_rel(LocalDef(x, v, t))
    let (new_b, binders_to_remove_from_b) = fpt_compute_new_princ_type(
      ctx, remove, new_env, b,
    )
    if binders_to_remove_from_b
      .iter()
      .any(c => @kernel.eq_constr(@engine.mk_rel(1), c)) {
      (
        fpt_pop(new_b),
        filter_map(
          c => @kernel.eq_constr(@engine.mk_rel(1), c),
          fpt_pop,
          binders_to_remove_from_b,
        ),
      )
    } else {
      (
        @engine.mk_letin(new_x, new_v, new_t, new_b),
        list_union_eq(
          @kernel.eq_constr,
          list_union_eq(
            @kernel.eq_constr, binders_to_remove_from_t, binders_to_remove_from_v,
          ),
          binders_to_remove_from_b.map(fpt_pop),
        ),
      )
    }
  } catch {
    FptToberemoved => {
      //          observe (str "Decl of "++Ppconstr.Name.print x ++ str " is removed ");
      let (new_b, binders_to_remove_from_b) = fpt_compute_new_princ_type(
        ctx,
        remove,
        env,
        @kernel.substnl([ctx.dummy_var], 1, b),
      )
      (new_b, binders_to_remove_from_b.map(fpt_pop))
    }
    FptToberemovedWithRel(n, c) => {
      //          observe (str "Decl of "++Ppconstr.Name.print x ++ str " is removed ");
      let (new_b, binders_to_remove_from_b) = fpt_compute_new_princ_type(
        ctx,
        remove,
        env,
        @kernel.substnl([c], n, b),
      )
      (
        new_b,
        list_add_set_eq(
          @kernel.eq_constr,
          @engine.mk_rel(n),
          binders_to_remove_from_b.map(fpt_pop),
        ),
      )
    }
    e => raise e
  }
}

///|
fn fpt_compute_new_princ_type_with_acc(
  ctx : FptCtx,
  remove : Bool,
  env : @kernel.Env,
  e : @kernel.Constr,
  acc : (@list.List[@kernel.Constr], @list.List[@kernel.Constr]),
) -> (@list.List[@kernel.Constr], @list.List[@kernel.Constr]) raise {
  let (c_acc, to_remove_acc) = acc
  let (new_e, to_remove_from_e) = fpt_compute_new_princ_type(
    ctx, remove, env, e,
  )
  (
    @list.cons(new_e, c_acc),
    list_union_eq(@kernel.eq_constr, to_remove_from_e, to_remove_acc),
  )
}
