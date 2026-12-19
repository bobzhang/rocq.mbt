// Port of plugins/funind/functional_principles_proofs.ml (+ .mli): the
// proofs of the functional induction principles (structural and general
// recursion). The rest of the module is in functional_principles_proofs_part2.mbt.
//
// Deviations:
// - Names. Private helpers carry the prefix [fpp_] ([observe_tac] is
//   [fpp_observe_tac], [pop] is [fpp_pop], [thin] is [fpp_thin], ...); the
//   records [pte_info], ['a dynamic_info] and [static_fix_info] are the
//   private structs [FppPteInfo], [FppDynamicInfo[A]] and
//   [FppStaticFixInfo]; [{ d with info = x }] changing the type parameter is
//   [fpp_with_info(d, x)]. [ptes_info] is a [SortedMap[String, FppPteInfo]].
// - Exceptions. [TOREMOVE], [NoChange] and [NoLemma] are the private
//   suberrors [FppToremove], [FppNoChange] and [FppNoLemma]; the
//   [Not_found] of [find_rectype] / [Id.Map.find] is [@clib.NotFound]
//   (handlers look through locations); where [Not_found] cannot escape,
//   the lookups use options ([Int.Map.find], [Id.Map.find],
//   [find_Function_infos]). [Evarconv.UnableToUnify] is
//   [@pretyping.UnableToUnify]. [assert false], [assert (closed0 ...)] and
//   [Option.get None] abort.
// - [List.chop] raising [Failure "List.chop"] is [fpp_chop];
//   [list_chop ?msg] is [fpp_list_chop(msg?)]. An array index out of bounds
//   ([a.(i)], [Array.last [||]]) raises
//   [@clib.InvalidArgument("index out of bounds")] ([fpp_aget]); the
//   [Invalid_argument] of [List.exists2] / [List.fold_left2] on lists of
//   different lengths is raised by [fpp_exists2] / [fpp_fold_left2];
//   [List.hd []] raises [Failure("hd")].
// - [build_proof]'s mutually recursive local functions [build_proof_aux],
//   [build_proof] and [build_proof_args] are the top-level
//   [fpp_build_proof_aux], [fpp_build_proof_rec] and [fpp_build_proof_args],
//   taking [fnames] and [ptes_infos] as extra arguments.
// - The [Lazy.t] [acc_inv] of [prove_principle_for_gen] is a thunk
//   (recomputed by each force; it only reads the global environment).
// - Evaluation order. The records [{ princ_info with params = ...;
//   predicates = ...; branches = ...; args = ... }] of
//   [prove_princ_for_struct] and [prove_principle_for_gen] are built by
//   OCaml right to left, so the fresh names are generated for [args], then
//   [branches], [predicates], [params] (each list in order), as here. In
//   [new_prove_with_tcc] and [prove_principle_for_gen], the constants of
//   the list elements / arguments evaluated last by OCaml ([ltof_ref] before
//   [acc_inv], [wf_tac is_mes] before [well_founded], [acc_rel] before the
//   names of the first [h_intros]) are computed first.
// - [Tacticals.tclTHEN] is [@tactics.tcl_then]; Proofview's [<*>] is
//   [@engine.tcl_then]. [Recdef.tclUSER_if_not_mes] is
//   [tcl_user_if_not_mes] (recdef.mbt). [Hints.Hint_db.empty
//   TransparentState.empty false] is
//   [@tactics.HintDb::empty(@kernel.transparent_state_empty, false)].

///|
/// [list_chop ?(msg = "") n l]
fn[A] fpp_list_chop(
  msg~ : String = "",
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  fpp_chop(n, l) catch {
    Failure(msg_) => raise Failure(msg + msg_)
    e => raise e
  }
}

///|
/// [List.chop n l]
fn[A] fpp_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  if n < 0 {
    raise Failure("List.chop")
  }
  let acc = []
  let mut l = l
  for _ in 0..<n {
    match l {
      Empty => raise Failure("List.chop")
      More(x, tail~) => {
        acc.push(x)
        l = tail
      }
    }
  }
  (@list.List(acc), l)
}

///|
/// [a.(i)]: raises [Invalid_argument "index out of bounds"] as OCaml does.
fn[A] fpp_aget(a : Array[A], i : Int32) -> A raise {
  if i < 0 || i >= a.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  a[i]
}

///|
/// [Array.last a]
fn[A] fpp_array_last(a : Array[A]) -> A raise {
  fpp_aget(a, a.length() - 1)
}

///|
/// [List.hd l]
fn[A] fpp_list_hd(l : @list.List[A]) -> A raise {
  match l {
    Empty => raise Failure("hd")
    More(x, ..) => x
  }
}

///|
/// [List.exists2 p l1 l2]
fn[A, B] fpp_exists2(
  p : (A, B) -> Bool raise,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Bool raise {
  match (l1, l2) {
    (Empty, Empty) => false
    (More(a1, tail=l1), More(a2, tail=l2)) =>
      p(a1, a2) || fpp_exists2(p, l1, l2)
    _ => raise @clib.InvalidArgument("List.exists2")
  }
}

///|
/// [List.fold_left2 f accu l1 l2]
fn[A, B, C] fpp_fold_left2(
  f : (A, B, C) -> A raise,
  accu : A,
  l1 : @list.List[B],
  l2 : @list.List[C],
) -> A raise {
  match (l1, l2) {
    (Empty, Empty) => accu
    (More(a1, tail=l1), More(a2, tail=l2)) =>
      fpp_fold_left2(f, f(accu, a1, a2), l1, l2)
    _ => raise @clib.InvalidArgument("List.fold_left2")
  }
}

///|
/// [pop t]
fn fpp_pop(t : @kernel.Constr) -> @kernel.Constr {
  @engine.Vars::lift(-1, t)
}

///|
/// [make_refl_eq cstr type_of_t t]
fn fpp_make_refl_eq(
  cstr : @kernel.Constr,
  type_of_t : @kernel.Constr,
  t : @kernel.Constr,
) -> @kernel.Constr {
  //   let refl_equal_term = refl_equal() in
  @engine.mk_app_e(cstr, [type_of_t, t])
}

///|
/// [type pte_info = {proving_tac : Id.t list -> unit Proofview.tactic;
///  is_valid : constr -> bool}]
priv struct FppPteInfo {
  proving_tac : (@list.List[String]) -> @engine.Tactic[Unit] raise
  is_valid : (@kernel.Constr) -> Bool raise
}

///|
/// [type 'a dynamic_info = {nb_rec_hyps : int; rec_hyps : Id.t list;
///  eq_hyps : Id.t list; info : 'a}] ([body_info] is
/// [FppDynamicInfo[@kernel.Constr]])
priv struct FppDynamicInfo[A] {
  nb_rec_hyps : Int32
  rec_hyps : @list.List[String]
  eq_hyps : @list.List[String]
  info : A
}

///|
/// [{ d with info = x }]
fn[A, B] fpp_with_info(d : FppDynamicInfo[A], info : B) -> FppDynamicInfo[B] {
  {
    nb_rec_hyps: d.nb_rec_hyps,
    rec_hyps: d.rec_hyps,
    eq_hyps: d.eq_hyps,
    info,
  }
}

///|
/// [observe_tac s]
fn fpp_observe_tac(
  s : String,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  observe_tac(header=@lib.str("observation"), (_, _) => @lib.str(s), tac)
}

///|
/// [finish_proof dynamic_infos]
fn fpp_finish_proof(
  _dynamic_infos : FppDynamicInfo[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  fpp_observe_tac("finish", @tactics.assumption())
}

///|
/// [thin = clear]
fn fpp_thin(l : @list.List[String]) -> @engine.Tactic[Unit] {
  @tactics.clear(l)
}

///|
/// [eq_constr sigma u v]
fn fpp_eq_constr(
  sigma : @engine.EvarMap,
  u : @kernel.Constr,
  v : @kernel.Constr,
) -> Bool {
  @engine.eq_constr_nounivs(sigma, u, v)
}

///|
/// [is_trivial_eq sigma t]
fn fpp_is_trivial_eq(sigma : @engine.EvarMap, t : @kernel.Constr) -> Bool raise {
  let res = try {
    match @engine.kind(sigma, t) {
      App(f, [_, t1, t2]) if fpp_eq_constr(sigma, f, eq()) =>
        fpp_eq_constr(sigma, t1, t2)
      App(f, [t1, a1, t2, a2]) if fpp_eq_constr(sigma, f, jmeq()) =>
        fpp_eq_constr(sigma, t1, t2) && fpp_eq_constr(sigma, a1, a2)
      _ => false
    }
  } catch {
    e if @lib.CErrors::noncritical(e) => false
    e => raise e
  }
  //   observe (str "is_trivial_eq " ++ Printer.pr_lconstr t ++ (if res then str " true" else str " false"));
  res
}

///|
/// [incompatible_constructor_terms sigma t1 t2]
fn fpp_incompatible_constructor_terms(
  sigma : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool raise {
  let (c1, arg1) = @engine.decompose_app_list(sigma, t1)
  let (c2, arg2) = @engine.decompose_app_list(sigma, t2)
  !fpp_eq_constr(sigma, t1, t2) &&
  @engine.is_construct(sigma, c1) &&
  @engine.is_construct(sigma, c2) &&
  (
    !fpp_eq_constr(sigma, c1, c2) ||
    fpp_exists2(
      (a, b) => fpp_incompatible_constructor_terms(sigma, a, b),
      arg1,
      arg2,
    )
  )
}

///|
/// [is_incompatible_eq env sigma t]
fn fpp_is_incompatible_eq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  let res = try {
    match @engine.kind(sigma, t) {
      App(f, [_, t1, t2]) if fpp_eq_constr(sigma, f, eq()) =>
        fpp_incompatible_constructor_terms(sigma, t1, t2)
      App(f, [u1, t1, u2, t2]) if fpp_eq_constr(sigma, f, jmeq()) =>
        fpp_eq_constr(sigma, u1, u2) &&
        fpp_incompatible_constructor_terms(sigma, t1, t2)
      _ => false
    }
  } catch {
    e if @lib.CErrors::noncritical(e) => false
    e => raise e
  }
  if res {
    observe(() => {
      @lib.str("is_incompatible_eq ") + @printing.pr_leconstr_env(env, sigma, t)
    })
  }
  res
}

///|
/// [pf_get_new_id id env]
fn fpp_pf_get_new_id(id : String, hyps : @kernel.NamedContext) -> String {
  @engine.next_ident_away(
    id,
    @sorted_set.SortedSet::from_iter(@engine.ids_of_named_context(hyps).iter()),
  )
}

///|
/// [change_hyp_with_using msg hyp_id t tac]
fn fpp_change_hyp_with_using(
  _msg : String,
  hyp_id : String,
  t : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let prov_id = fpp_pf_get_new_id(hyp_id, gl.hyps())
    @tactics.tcl_thens(
      // observe_tac msg
      @tactics.assert_by(Name(prov_id), t, @tactics.tcl_complete(tac)),
      @list.List([
        @tactics.tcl_thenlist(
          @list.List([
            // observe_tac "change_hyp_with_using thin"
            @tactics.clear(@list.List([hyp_id])),
            // observe_tac "change_hyp_with_using rename "
            @tactics.rename_hyp(@list.List([(prov_id, hyp_id)])),
          ]),
        ),
      ]),
    )
  })
}

///|
/// [exception TOREMOVE]
priv suberror FppToremove

///|
/// [prove_trivial_eq h_id context (cstr, type_of_term, term)]
fn fpp_prove_trivial_eq(
  h_id : String,
  context : @kernel.RelContext,
  ctt : (@kernel.Constr, @kernel.Constr, @kernel.Constr),
) -> @engine.Tactic[Unit] {
  let (cstr, type_of_term, term) = ctt
  let nb_intros = context.length()
  @tactics.tcl_thenlist(
    @list.List([
      @tactics.tcl_do(nb_intros, @tactics.intro()),
      // introducing context
      @engine.Goal::enter(g => {
        let hyps = g.hyps()
        let context_hyps = fpp_list_chop(
            msg="prove_trivial_eq : ",
            nb_intros,
            @engine.ids_of_named_context(hyps),
          ).0
        let context_hyps_ = @list.cons(
          @engine.mk_app_e(cstr, [type_of_term, term]),
          context_hyps.map(@engine.mk_var),
        )
        let to_refine = @engine.applist(
          @engine.mk_var(h_id),
          context_hyps_.rev(),
        )
        @tactics.exact_check(to_refine)
      }),
    ]),
  )
}

///|
/// [find_rectype env sigma c]
fn fpp_find_rectype(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr]) raise {
  let (t, l) = @engine.decompose_app_list(
    sigma,
    @pretyping.whd_betaiotazeta(env, sigma, c),
  )
  match @engine.kind(sigma, t) {
    Ind(_) => (t, l)
    Construct(_) => (t, l)
    _ => raise @clib.NotFound
  }
}

///|
/// [isAppConstruct env sigma t]
fn fpp_is_app_construct(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  try {
    let (t_, l) = fpp_find_rectype(env, sigma, t)
    observe(() => {
      let p2 = @printing.pr_leconstr_env(env, sigma, @engine.applist(t_, l))
      let p1 = @printing.pr_leconstr_env(env, sigma, t)
      @lib.str("isAppConstruct : ") + p1 + @lib.str(" -> ") + p2
    })
    true
  } catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => false
    e => raise e
  }
}

///|
/// [exception NoChange]
priv suberror FppNoChange

///|
/// [nochange ?t' msg] (local to [change_eq])
fn[T] fpp_nochange(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  t_? : @kernel.Constr,
  msg : String,
) -> T raise {
  observe(() => {
    let p2 = match t_ {
      None => @lib.str("")
      Some(t) => @printing.pr_leconstr_env(env, sigma, t)
    }
    let p1 = @printing.pr_leconstr_env(env, sigma, t)
    @lib.str("Not treating ( " + msg + " )") + p1 + @lib.str("    ") + p2
  })
  raise FppNoChange
}

///|
/// [change_eq env sigma hyp_id context x t end_of_type]
fn fpp_change_eq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hyp_id : String,
  context : @kernel.RelContext,
  _x : @kernel.BinderAnnot,
  t : @kernel.Constr,
  end_of_type : @kernel.Constr,
) -> (@kernel.RelContext, @kernel.Constr, @engine.Tactic[Unit]) raise {
  let eq_constr = (c1 : @kernel.Constr, c2 : @kernel.Constr) => {
    try {
      ignore(@pretyping.unify_delay(env, sigma, c1, c2))
      true
    } catch {
      e if @lib.Loc::strip(e) is @pretyping.UnableToUnify(_) => false
      e => raise e
    }
  }
  if !@engine.Vars::noccurn(sigma, 1, end_of_type) {
    fpp_nochange(env, sigma, t, "dependent")
  }
  // if end_of_type depends on this term we don't touch it
  if !@engine.is_app(sigma, t) {
    fpp_nochange(env, sigma, t, "not an equality")
  }
  let (f_eq, args) = @engine.dest_app(sigma, t)
  let (cstr, t1, t2, t1_typ) = try {
    if eq_constr(f_eq, eq()) {
      let t1 = (fpp_aget(args, 1), fpp_aget(args, 0))
      let t2 = (fpp_aget(args, 2), fpp_aget(args, 0))
      let t1_typ = fpp_aget(args, 0)
      (refl_equal(), t1, t2, t1_typ)
    } else if eq_constr(f_eq, jmeq()) {
      // OCaml evaluates the tuple right to left
      let t1_typ = fpp_aget(args, 0)
      let t2 = (fpp_aget(args, 3), fpp_aget(args, 2))
      let t1 = (fpp_aget(args, 1), fpp_aget(args, 0))
      (jmeq_refl(), t1, t2, t1_typ)
    } else {
      fpp_nochange(env, sigma, t, "not an equality")
    }
  } catch {
    e if @lib.CErrors::noncritical(e) =>
      fpp_nochange(env, sigma, t, "not an equality")
    e => raise e
  }
  if !(@engine.Vars::closed0(sigma, t1.0) && @engine.Vars::closed0(sigma, t1.1)) {
    fpp_nochange(env, sigma, t, "not a closed lhs")
  }
  fn compute_substitution(
    sub : @sorted_map.SortedMap[Int32, @kernel.Constr],
    t1 : @kernel.Constr,
    t2 : @kernel.Constr,
  ) -> @sorted_map.SortedMap[Int32, @kernel.Constr] raise {
    //       observe (str "compute_substitution : " ++ pr_lconstr t1 ++ str " === " ++ pr_lconstr t2);
    if @engine.is_rel(sigma, t2) {
      let t2 = @engine.dest_rel(sigma, t2)
      match sub.get(t2) {
        Some(t1_) => {
          if !eq_constr(t1, t1_) {
            fpp_nochange(env, sigma, t, "twice bound variable")
          }
          sub
        }
        None => {
          if !@engine.Vars::closed0(sigma, t1) {
            abort("Functional_principles_proofs.change_eq: assert false")
          }
          sub.insert(t2, t1)
        }
      }
    } else if fpp_is_app_construct(env, sigma, t1) &&
      fpp_is_app_construct(env, sigma, t2) {
      let (c1, args1) = fpp_find_rectype(env, sigma, t1)
      let (c2, args2) = fpp_find_rectype(env, sigma, t2)
      if !eq_constr(c1, c2) {
        fpp_nochange(env, sigma, t, "cannot solve (diff)")
      }
      fpp_fold_left2(compute_substitution, sub, args1, args2)
    } else if eq_constr(t1, t2) {
      sub
    } else {
      fpp_nochange(
        env,
        sigma,
        t,
        t_=fpp_make_refl_eq(cstr, @pretyping.whd_all(env, sigma, t1), t2),
        "cannot solve (diff)",
      )
    }
  }

  let sub = compute_substitution(@sorted_map.SortedMap::empty(), t1.1, t2.1)
  let sub = compute_substitution(sub, t1.0, t2.0)
  let end_of_type_with_pop = fpp_pop(end_of_type)
  //the equation will be removed
  let new_end_of_type = {
    // Ugly hack to prevent Map.fold order change between ocaml-3.08.3 and ocaml-3.08.4
    // Can be safely replaced by the next comment for Ocaml >= 3.08.4
    let mut end_of_type = end_of_type_with_pop
    for i, t in sub {
      end_of_type = @engine.Vars::liftn(
        1,
        i,
        @engine.Vars::substnl([t], i - 1, end_of_type),
      )
    }
    end_of_type
  }
  let old_context_length = context.length() + 1
  let witness_fun = @engine.mk_letin(
    @kernel.BinderAnnot::make(Anonymous, Relevant),
    fpp_make_refl_eq(cstr, t1_typ, t1.0),
    t,
    @engine.mk_app_e(
      @engine.mk_var(hyp_id),
      Array::makei(old_context_length, i => {
        @engine.mk_rel(old_context_length - i)
      }),
    ),
  )
  let (new_type_of_hyp, ctxt_size, witness_fun) = {
    let mut acc = (new_end_of_type, 0, witness_fun)
    let mut i = 1
    for decl in context.decls {
      let (end_of_type, ctxt_size, witness_fun) = acc
      acc = match sub.get(i) {
        Some(witness) => {
          if !decl.is_local_assum() {
            @lib.anomaly(@lib.str("can not redefine a rel!"))
          }
          (
            fpp_pop(end_of_type),
            ctxt_size,
            @engine.mk_letin(
              decl.annot(),
              witness,
              decl.get_type(),
              witness_fun,
            ),
          )
        }
        None =>
          (
            @engine.mk_prod_or_letin(decl, end_of_type),
            ctxt_size + 1,
            @engine.mk_lambda_or_letin(decl, witness_fun),
          )
      }
      i = i + 1
    }
    acc
  }
  let new_type_of_hyp = @pretyping.nf_betaiota(env, sigma, new_type_of_hyp)
  let (new_ctxt, new_end_of_type) = @engine.decompose_prod_n_decls_e(
    sigma, ctxt_size, new_type_of_hyp,
  )
  let prove_new_hyp = @tactics.tcl_then(
    @tactics.tcl_do(ctxt_size, @tactics.intro()),
    @engine.Goal::enter(g => {
      let all_ids = @proofs.pf_ids_of_hyps(g)
      let (new_ids, _) = fpp_list_chop(ctxt_size, all_ids)
      let to_refine = @engine.applist(
        witness_fun,
        new_ids.rev_map(@engine.mk_var),
      )
      let (evm, _) = @pretyping.type_of(g.env(), g.sigma(), to_refine)
      @tactics.tcl_then(
        @engine.PvUnsafe::tcl_evars(evm),
        @tactics.exact_check(to_refine),
      )
    }),
  )
  let simpl_eq_tac = fpp_change_hyp_with_using(
    "prove_pattern_simplification", hyp_id, new_type_of_hyp, prove_new_hyp,
  )
  (new_ctxt, new_end_of_type, simpl_eq_tac)
}

///|
/// [is_property sigma ptes_info t_x full_type_of_hyp]
fn fpp_is_property(
  sigma : @engine.EvarMap,
  ptes_info : @sorted_map.SortedMap[String, FppPteInfo],
  t_x : @kernel.Constr,
  full_type_of_hyp : @kernel.Constr,
) -> Bool raise {
  if @engine.is_app(sigma, t_x) {
    let (pte, args) = @engine.dest_app(sigma, t_x)
    if @engine.is_var(sigma, pte) &&
      args.iter().all(a => @engine.Vars::closed0(sigma, a)) {
      try {
        match ptes_info.get(@engine.dest_var(sigma, pte)) {
          None => false
          Some(info) => (info.is_valid)(full_type_of_hyp)
        }
      } catch {
        e if @lib.Loc::strip(e) is @clib.NotFound => false
        e => raise e
      }
    } else {
      false
    }
  } else {
    false
  }
}

///|
/// [isLetIn sigma t]
fn fpp_is_letin(sigma : @engine.EvarMap, t : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, t) {
    LetIn(_) => true
    _ => false
  }
}

///|
/// [h_reduce_with_zeta cl]
fn fpp_h_reduce_with_zeta(
  cl : @pretyping.ClauseExpr[String],
) -> @engine.Tactic[Unit] {
  @tactics.reduce(Cbv({ ..@tactics.all_flags(), r_delta: false, }), cl)
}

///|
/// [rewrite_until_var arg_num eq_ids]
fn fpp_rewrite_until_var(
  arg_num : Int32,
  eq_ids : @list.List[String],
) -> @engine.Tactic[Unit] {
  // tests if the declares recursive argument is neither a Constructor nor
  // an applied Constructor since such a form for the recursive argument
  // will break the Guard when trying to save the Lemma.
  let test_var = (g : @engine.Goal) => {
    let sigma = g.sigma()
    let env = g.env()
    let (_, args) = @engine.dest_app(sigma, g.concl())
    !(@engine.is_construct(sigma, fpp_aget(args, arg_num)) ||
    fpp_is_app_construct(env, sigma, fpp_aget(args, arg_num)))
  }
  fn do_rewrite(eq_ids : @list.List[String]) -> @engine.Tactic[Unit] {
    @engine.Goal::enter(g => {
      if test_var(g) {
        @engine.tcl_unit(())
      } else {
        match eq_ids {
          Empty =>
            @lib.anomaly(
              @lib.str("Cannot find a way to prove recursive property."),
            )
          More(eq_id, tail=eq_ids) =>
            @tactics.tcl_then(
              @tactics.tcl_try(@tactics.rewrite_rl(@engine.mk_var(eq_id))),
              do_rewrite(eq_ids),
            )
        }
      }
    })
  }

  do_rewrite(eq_ids)
}

///|
/// [rec_pte_id]
let fpp_rec_pte_id : String = "Hrec"

///|
/// [clean_hyp_with_heq ptes_infos eq_hyps hyp_id env sigma]
fn fpp_clean_hyp_with_heq(
  ptes_infos : @sorted_map.SortedMap[String, FppPteInfo],
  eq_hyps : @list.List[String],
  hyp_id : String,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.Tactic[Unit], @list.List[String]) raise {
  let rocq_False = @engine.of_constr(
    @engine.constr_of_monomorphic_global(
      env,
      @library.lib_ref("core.False.type"),
    ),
  )
  let rocq_True = @engine.of_constr(
    @engine.constr_of_monomorphic_global(
      env,
      @library.lib_ref("core.True.type"),
    ),
  )
  let rocq_I = @engine.of_constr(
    @engine.constr_of_monomorphic_global(env, @library.lib_ref("core.True.I")),
  )
  fn scan_type(
    context : @kernel.RelContext,
    type_of_hyp : @kernel.Constr,
  ) -> @engine.Tactic[Unit] raise {
    if fpp_is_letin(sigma, type_of_hyp) {
      let real_type_of_hyp = @engine.it_mk_prod_or_letin_e(type_of_hyp, context)
      let reduced_type_of_hyp = @pretyping.nf_betaiotazeta(
        env, sigma, real_type_of_hyp,
      )
      // length of context didn't change ?
      let (new_context, new_typ_of_hyp) = @engine.decompose_prod_n_decls_e(
        sigma,
        context.length(),
        reduced_type_of_hyp,
      )
      let rest = scan_type(new_context, new_typ_of_hyp)
      @tactics.tcl_thenlist(
        @list.List([fpp_h_reduce_with_zeta(@pretyping.on_hyp(hyp_id)), rest]),
      )
    } else if @engine.is_prod(sigma, type_of_hyp) {
      let (x, t_x, t_) = @engine.dest_prod(sigma, type_of_hyp)
      let actual_real_type_of_hyp = @engine.it_mk_prod_or_letin_e(t_, context)
      if fpp_is_property(sigma, ptes_infos, t_x, actual_real_type_of_hyp) {
        let (pte, _pte_args) = @engine.dest_app(sigma, t_x)
        let prove_rec_hyp = match ptes_infos.get(@engine.dest_var(sigma, pte)) {
          Some(info) => info.proving_tac // fix_info
          None => raise @clib.NotFound
        }
        let popped_t_ = fpp_pop(t_)
        let real_type_of_hyp = @engine.it_mk_prod_or_letin_e(popped_t_, context)
        let prove_new_type_of_hyp = {
          let context_length = context.length()
          @tactics.tcl_thenlist(
            @list.List([
              @tactics.tcl_do(context_length, @tactics.intro()),
              @engine.Goal::enter(g => {
                let hyps = g.hyps()
                let context_hyps_ids = fpp_list_chop(
                    msg="rec hyp : context_hyps",
                    context_length,
                    @engine.ids_of_named_context(hyps),
                  ).0
                let rec_pte_id = fpp_pf_get_new_id(fpp_rec_pte_id, hyps)
                let to_refine = @engine.applist(
                  @engine.mk_var(hyp_id),
                  @list.cons(rec_pte_id, context_hyps_ids).rev_map(
                    @engine.mk_var,
                  ),
                )
                //                   observe_tac "rec hyp "
                let exact = @tactics.exact_check(to_refine)
                let prove = prove_rec_hyp(eq_hyps)
                @tactics.tcl_thens(
                  @tactics.assert_before(Name(rec_pte_id), t_x),
                  @list.List([
                    // observe_tac "prove rec hyp"
                    prove,
                    //                      observe_tac "prove rec hyp"
                     exact,
                  ]),
                )
              }),
            ]),
          )
        }
        let rest = scan_type(context, popped_t_)
        @tactics.tcl_thenlist(
          @list.List([
            //              observe_tac "hyp rec"
            fpp_change_hyp_with_using(
              "rec_hyp_tac", hyp_id, real_type_of_hyp, prove_new_type_of_hyp,
            ),
            rest,
          ]),
        )
      } else if fpp_eq_constr(sigma, t_x, rocq_False) {
        //          observe (str "Removing : "++ Ppconstr.pr_id hyp_id++
        //                     str " since it has False in its preconds "
        //                  );
        raise FppToremove // False -> .. useless
      } else if fpp_is_incompatible_eq(env, sigma, t_x) {
        raise FppToremove // t_x := C1 ... =  C2 ...
      } else if fpp_eq_constr(sigma, t_x, rocq_True) {
        // Trivial => we remove this precons
        //          observe (str "In "++Ppconstr.pr_id hyp_id++
        //                     str " removing useless precond True"
        //                  );
        let popped_t_ = fpp_pop(t_)
        let real_type_of_hyp = @engine.it_mk_prod_or_letin_e(popped_t_, context)
        let prove_trivial = {
          let nb_intro = context.length()
          @tactics.tcl_thenlist(
            @list.List([
              @tactics.tcl_do(nb_intro, @tactics.intro()),
              @engine.Goal::enter(g => {
                let hyps = g.hyps()
                let context_hyps = fpp_list_chop(
                    msg="removing True : context_hyps ",
                    nb_intro,
                    @engine.ids_of_named_context(hyps),
                  ).0
                let to_refine = @engine.applist(
                  @engine.mk_var(hyp_id),
                  @list.cons(rocq_I, context_hyps.map(@engine.mk_var)).rev(),
                )
                @tactics.exact_check(to_refine)
              }),
            ]),
          )
        }
        let rest = scan_type(context, popped_t_)
        @tactics.tcl_thenlist(
          @list.List([
            fpp_change_hyp_with_using(
              "prove_trivial", hyp_id, real_type_of_hyp,
              // observe_tac "prove_trivial"
               prove_trivial,
            ),
            rest,
          ]),
        )
      } else if fpp_is_trivial_eq(sigma, t_x) {
        //  t_x :=  t = t   => we remove this precond
        let popped_t_ = fpp_pop(t_)
        let real_type_of_hyp = @engine.it_mk_prod_or_letin_e(popped_t_, context)
        let (hd, args) = @engine.dest_app(sigma, t_x)
        let get_args = (hd : @kernel.Constr, args : Array[@kernel.Constr]) => {
          if fpp_eq_constr(sigma, hd, eq()) {
            let a1 = fpp_aget(args, 1)
            let a0 = fpp_aget(args, 0)
            (refl_equal(), a0, a1)
          } else {
            let a1 = fpp_aget(args, 1)
            let a0 = fpp_aget(args, 0)
            (jmeq_refl(), a0, a1)
          }
        }
        let rest = scan_type(context, popped_t_)
        @tactics.tcl_thenlist(
          @list.List([
            fpp_change_hyp_with_using(
              "prove_trivial_eq",
              hyp_id,
              real_type_of_hyp,
              // observe_tac "prove_trivial_eq"
              fpp_prove_trivial_eq(hyp_id, context, get_args(hd, args)),
            ),
            rest,
          ]),
        )
      } else {
        try {
          let (new_context, new_t_, tac) = fpp_change_eq(
            env, sigma, hyp_id, context, x, t_x, t_,
          )
          @tactics.tcl_then(tac, scan_type(new_context, new_t_))
        } catch {
          FppNoChange =>
            // Last thing todo : push the rel in the context and continue
            scan_type(
              { decls: @list.cons(LocalAssum(x, t_x), context.decls), },
              t_,
            )
          e => raise e
        }
      }
    } else {
      @tactics.tcl_idtac()
    }
  }

  (
    scan_type(
      { decls: @list.List([]), },
      @pretyping.type_of_variable(env, hyp_id),
    ),
    @list.List([hyp_id]),
  ) catch {
    FppToremove => (fpp_thin(@list.List([hyp_id])), @list.List([]))
    e => raise e
  }
}

///|
/// [clean_goal_with_heq ptes_infos continue_tac dyn_infos]
fn fpp_clean_goal_with_heq(
  ptes_infos : @sorted_map.SortedMap[String, FppPteInfo],
  continue_tac : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
  dyn_infos : FppDynamicInfo[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let env = g.env()
    let sigma = g.sigma()
    let mut acc = (@tactics.tcl_idtac(), @list.List([]))
    for hyp_id in dyn_infos.rec_hyps {
      let (hyps_tac, new_hyps) = acc
      let (hyp_tac, new_hyp) = fpp_clean_hyp_with_heq(
        ptes_infos,
        dyn_infos.eq_hyps,
        hyp_id,
        env,
        sigma,
      )
      acc = (@tactics.tcl_then(hyp_tac, hyps_tac), new_hyp.concat(new_hyps))
    }
    let (tac, new_hyps) = acc
    let new_infos = {
      ..dyn_infos,
      rec_hyps: new_hyps,
      nb_rec_hyps: new_hyps.length(),
    }
    @tactics.tcl_thenlist(
      @list.List([
        tac,
        // observe_tac "clean_hyp_with_heq continue"
        continue_tac(new_infos),
      ]),
    )
  })
}

///|
/// [heq_id]
let fpp_heq_id : String = "Heq"

///|
/// [treat_new_case ptes_infos nb_prod continue_tac term dyn_infos]
fn fpp_treat_new_case(
  ptes_infos : @sorted_map.SortedMap[String, FppPteInfo],
  nb_prod : Int32,
  continue_tac : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
  term : @kernel.Constr,
  dyn_infos : FppDynamicInfo[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_ => {
    let nb_first_intro = nb_prod - 1 - dyn_infos.nb_rec_hyps
    @tactics.tcl_thenlist(
      @list.List([
        // We first introduce the variables
        @tactics.tcl_do(
          nb_first_intro,
          @tactics.intro_avoiding(
            @sorted_set.SortedSet::from_iter(dyn_infos.rec_hyps.iter()),
          ),
        ),
        // Then the equation itself
        @tactics.intro_using_then(
          fpp_heq_id,
          // we get the fresh name with onLastHypId
          _ => @engine.tcl_unit(()),
        ),
        @tactics.on_last_hyp_id(heq_id => {
          @tactics.tcl_thenlist(
            @list.List([
              // Then the new hypothesis
              @tactics.tcl_map(@tactics.introduction, dyn_infos.rec_hyps),
              fpp_observe_tac(
                "after_introduction",
                @engine.Goal::enter(g_ => {
                  let env = g_.env()
                  let sigma = g_.sigma()
                  let concl = g_.concl()
                  // We get infos on the equations introduced
                  let new_term_value_eq = @proofs.pf_get_hyp_typ(heq_id, g_)
                  // compute the new value of the body
                  let new_term_value = match
                    @engine.kind(sigma, new_term_value_eq) {
                    App(_, [_, _, args2]) => args2
                    _ => {
                      observe(() => {
                        let p2 = @printing.pr_leconstr_env(
                          env, sigma, new_term_value_eq,
                        )
                        let p1 = @engine.Internal::print_constr_env(
                          env, sigma, concl,
                        )
                        @lib.str("cannot compute new term value : ") +
                        p1 +
                        @lib.fnl() +
                        @lib.str("last hyp is") +
                        p2
                      })
                      @lib.anomaly(@lib.str("cannot compute new term value."))
                    }
                  }
                  @tactics.tcl_typeofthen(term, (sigma, termtyp) => {
                    let fun_body = @engine.mk_lambda(
                      @kernel.BinderAnnot::make(Anonymous, Relevant),
                      termtyp,
                      @engine.replace_term(
                        sigma,
                        term,
                        @engine.mk_rel(1),
                        dyn_infos.info,
                      ),
                    )
                    let new_body = @pretyping.nf_betaiota(
                      env,
                      sigma,
                      @engine.mk_app_e(fun_body, [new_term_value]),
                    )
                    let new_infos = {
                      ..dyn_infos,
                      info: new_body,
                      eq_hyps: @list.cons(heq_id, dyn_infos.eq_hyps),
                    }
                    fpp_clean_goal_with_heq(ptes_infos, continue_tac, new_infos)
                  })
                }),
              ),
            ]),
          )
        }),
      ]),
    )
  })
}

///|
/// [instantiate_hyps_with_args do_prove hyps args_id]
fn fpp_instantiate_hyps_with_args(
  do_prove : (@list.List[String]) -> @engine.Tactic[Unit] raise,
  hyps : @list.List[String],
  args_id : @list.List[String],
) -> @engine.Tactic[Unit] raise {
  let args = args_id.map(@engine.mk_var).to_array()
  let instantiate_one_hyp = (hid : String) => {
    @tactics.tcl_orelse0(
      // we instantiate the hyp if possible
      @engine.Goal::enter(g => {
        let prov_hid = @proofs.pf_get_new_id(hid, g)
        let c = @engine.mk_app_e(@engine.mk_var(hid), args)
        // Check typing
        @tactics.tcl_typeofthen(c, (_, _) => {
          @tactics.tcl_thenlist(
            @list.List([
              @tactics.pose_proof(Name(prov_hid), c),
              fpp_thin(@list.List([hid])),
              @tactics.rename_hyp(@list.List([(prov_hid, hid)])),
            ]),
          )
        })
      }),
      //
      //    if not then we are in a mutual function block
      //    and this hyp is a recursive hyp on an other function.
      //
      //    We are not supposed to use it while proving this
      //    principle so that we can trash it
      //
      //         observe (str "Instantiation: removing hyp " ++ Ppconstr.pr_id hid);
      fpp_thin(@list.List([hid])),
    )
  }
  if args_id.is_empty() {
    let prove = do_prove(hyps)
    @tactics.tcl_thenlist(
      @list.List([
        @tactics.tcl_map(
          hyp_id => fpp_h_reduce_with_zeta(@pretyping.on_hyp(hyp_id)),
          hyps,
        ),
        prove,
      ]),
    )
  } else {
    @tactics.tcl_thenlist(
      @list.List([
        @tactics.tcl_map(
          hyp_id => fpp_h_reduce_with_zeta(@pretyping.on_hyp(hyp_id)),
          hyps,
        ),
        @tactics.tcl_map(instantiate_one_hyp, hyps),
        @engine.Goal::enter(g => {
          let all_g_hyps_id = @proofs.pf_ids_of_hyps(g)
            .to_array()
            .rev_fold(init=@sorted_set.SortedSet::empty(), (s, id) => {
              s.insert(id)
            })
          let remaining_hyps = hyps.filter(id => all_g_hyps_id.contains(id))
          do_prove(remaining_hyps)
        }),
      ]),
    )
  }
}

///|
/// [build_proof interactive_proof fnames ptes_infos dyn_infos]
fn fpp_build_proof(
  _interactive_proof : Bool,
  fnames : @list.List[@kernel.KerPair],
  ptes_infos : @sorted_map.SortedMap[String, FppPteInfo],
  dyn_infos : FppDynamicInfo[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let do_finish_proof : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[Unit] raise = dyn_infos => {
    // tclTRYD
    fpp_clean_goal_with_heq(ptes_infos, d => fpp_finish_proof(d), dyn_infos)
  }
  // observe_tac "build_proof"
  fpp_build_proof_rec(
    fnames,
    ptes_infos,
    d => fpp_clean_goal_with_heq(ptes_infos, do_finish_proof, d),
    dyn_infos,
  )
}

///|
/// [build_proof_aux do_finalize dyn_infos] (local to [build_proof])
fn fpp_build_proof_aux(
  fnames : @list.List[@kernel.KerPair],
  ptes_infos : @sorted_map.SortedMap[String, FppPteInfo],
  do_finalize : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
  dyn_infos : FppDynamicInfo[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let build_proof = (
    do_finalize : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
    dyn_infos : FppDynamicInfo[@kernel.Constr],
  ) => fpp_build_proof_rec(fnames, ptes_infos, do_finalize, dyn_infos)
  let reduce_and_continue = (env : @kernel.Env, sigma : @engine.EvarMap) => {
    let new_infos = {
      ..dyn_infos,
      info: @pretyping.nf_betaiotazeta(env, sigma, dyn_infos.info),
    }
    @tactics.tcl_thenlist(
      @list.List([
        @tactics.tcl_map(
          hyp_id => fpp_h_reduce_with_zeta(@pretyping.on_hyp(hyp_id)),
          dyn_infos.rec_hyps,
        ),
        fpp_h_reduce_with_zeta(@pretyping.on_concl()),
        build_proof(do_finalize, new_infos),
      ]),
    )
  }
  @engine.Goal::enter(g => {
    let env = g.env()
    let sigma = g.sigma()
    //      observe (str "proving on " ++ Printer.pr_lconstr_env (pf_env g) term);
    match @engine.kind(sigma, dyn_infos.info) {
      Case(ci, u, pms, ct, iv, t, cb) => {
        let do_finalize_t : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[
          Unit,
        ] raise = dyn_info_ => {
          @engine.Goal::enter(g => {
            let t = dyn_info_.info
            let dyn_infos = {
              ..dyn_info_,
              info: @kernel.Constr::Case(ci, u, pms, ct, iv, t, cb),
            }
            let g_nb_prod = @engine.nb_prod(g.sigma(), g.concl())
            @tactics.tcl_typeofthen(t, (_, type_of_term) => {
              let term_eq = fpp_make_refl_eq(refl_equal(), type_of_term, t)
              @tactics.tcl_thenlist(
                @list.List([
                  @tactics.generalize(
                    @list.cons(term_eq, dyn_infos.rec_hyps.map(@engine.mk_var)),
                  ),
                  fpp_thin(dyn_infos.rec_hyps),
                  @tactics.pattern_option(
                    @list.List([(AllOccurrencesBut(@list.List([1])), t)]),
                    None,
                  ),
                  fpp_observe_tac(
                    "toto",
                    @tactics.tcl_thenlist(
                      @list.List([
                        @tactics.Simple::case(t),
                        @engine.Goal::enter(g_ => {
                          let g__nb_prod = @engine.nb_prod(
                            g_.sigma(),
                            g_.concl(),
                          )
                          let nb_instantiate_partial = g__nb_prod - g_nb_prod
                          fpp_observe_tac(
                            "treat_new_case",
                            fpp_treat_new_case(
                              ptes_infos,
                              nb_instantiate_partial,
                              d => build_proof(do_finalize, d),
                              t,
                              dyn_infos,
                            ),
                          )
                        }),
                      ]),
                    ),
                  ),
                ]),
              )
            })
          })
        }
        build_proof(do_finalize_t, { ..dyn_infos, info: t, })
      }
      Lambda(_, _, _) =>
        match @engine.kind(sigma, g.concl()) {
          Prod(_) =>
            @tactics.tcl_then(
              @tactics.intro(),
              @engine.Goal::enter(g_ => {
                let env = g_.env()
                let sigma = g_.sigma()
                let id = fpp_list_hd(env.named_context()).id()
                let new_term = @pretyping.nf_betaiota(
                  env,
                  sigma,
                  @engine.mk_app_e(dyn_infos.info, [@engine.mk_var(id)]),
                )
                let new_infos = { ..dyn_infos, info: new_term, }
                let do_prove : (@list.List[String]) -> @engine.Tactic[Unit] raise = new_hyps => {
                  build_proof(do_finalize, {
                    ..new_infos,
                    rec_hyps: new_hyps,
                    nb_rec_hyps: new_hyps.length(),
                  })
                }
                //                         observe_tac "Lambda"
                fpp_instantiate_hyps_with_args(
                  do_prove,
                  new_infos.rec_hyps,
                  @list.List([id]),
                )
                //                            build_proof do_finalize new_infos g'
              }),
            )
          _ => do_finalize(dyn_infos)
        }
      Cast(t, _, _) => build_proof(do_finalize, { ..dyn_infos, info: t, })
      Const(_)
      | Var(_)
      | Meta(_)
      | Evar(_)
      | Sort(_)
      | Construct(_)
      | Ind(_)
      | Int(_)
      | Float(_)
      | String(_) => do_finalize(dyn_infos)
      App(_, _) => {
        let (f, args) = @engine.decompose_app_list(sigma, dyn_infos.info)
        match @engine.kind(sigma, f) {
          Int(_) => @lib.user_err(@lib.str("integer cannot be applied"))
          Float(_) => @lib.user_err(@lib.str("float cannot be applied"))
          String(_) => @lib.user_err(@lib.str("string cannot be applied"))
          Array(_) => @lib.user_err(@lib.str("array cannot be applied"))
          App(_) =>
            // we have collected all the app in decompose_app
            abort("Functional_principles_proofs.build_proof_aux: assert false")
          Proj(_) =>
            //FIXME
            abort("Functional_principles_proofs.build_proof_aux: assert false")
          Var(_)
          | Construct(_)
          | Rel(_)
          | Evar(_)
          | Meta(_)
          | Ind(_)
          | Sort(_)
          | Prod(_) => {
            let new_infos = fpp_with_info(dyn_infos, (f, args))
            fpp_build_proof_args(
              fnames, ptes_infos, env, sigma, do_finalize, new_infos,
            )
          }
          Const(c, _) if !fnames.any(kn => c == kn) => {
            let new_infos = fpp_with_info(dyn_infos, (f, args))
            //                    Pp.msgnl (str "proving in " ++ pr_lconstr_env (pf_env g) dyn_infos.info);
            fpp_build_proof_args(
              fnames, ptes_infos, env, sigma, do_finalize, new_infos,
            )
          }
          Const(_) => do_finalize(dyn_infos)
          Lambda(_) => {
            let new_term = @pretyping.nf_beta(env, sigma, dyn_infos.info)
            build_proof(do_finalize, { ..dyn_infos, info: new_term, })
          }
          LetIn(_) => reduce_and_continue(env, sigma)
          Cast(b, _, _) => build_proof(do_finalize, { ..dyn_infos, info: b, })
          Case(_) | Fix(_) | CoFix(_) => {
            let new_finalize : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[
              Unit,
            ] raise = dyn_infos => {
              let new_infos = fpp_with_info(dyn_infos, (dyn_infos.info, args))
              fpp_build_proof_args(
                fnames, ptes_infos, env, sigma, do_finalize, new_infos,
              )
            }
            build_proof(new_finalize, { ..dyn_infos, info: f, })
          }
        }
      }
      Fix(_) | CoFix(_) =>
        @lib.user_err(
          @lib.str("Anonymous local (co)fixpoints are not handled yet"),
        )
      Proj(_) => @lib.user_err(@lib.str("Prod"))
      Prod(_) => do_finalize(dyn_infos)
      LetIn(_) => reduce_and_continue(env, sigma)
      Rel(_) => @lib.anomaly(@lib.str("Free var in goal conclusion!"))
      Array(_) => @lib.user_err(@lib.str("Arrays not handled yet"))
    }
  })
}

///|
/// [build_proof do_finalize dyn_infos] (local to [build_proof])
fn fpp_build_proof_rec(
  fnames : @list.List[@kernel.KerPair],
  ptes_infos : @sorted_map.SortedMap[String, FppPteInfo],
  do_finalize : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
  dyn_infos : FppDynamicInfo[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  //     observe (str "proving with "++Printer.pr_lconstr dyn_infos.info++ str " on goal " ++ pr_gls g);
  observe_tac(
    header=@lib.str("observation"),
    (env, sigma) => {
      @lib.str("build_proof with ") +
      @printing.pr_leconstr_env(env, sigma, dyn_infos.info)
    },
    fpp_build_proof_aux(fnames, ptes_infos, do_finalize, dyn_infos),
  )
}

///|
/// [build_proof_args env sigma do_finalize dyn_infos] (local to
/// [build_proof])
fn fpp_build_proof_args(
  fnames : @list.List[@kernel.KerPair],
  ptes_infos : @sorted_map.SortedMap[String, FppPteInfo],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  do_finalize : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
  dyn_infos : FppDynamicInfo[(@kernel.Constr, @list.List[@kernel.Constr])],
) -> @engine.Tactic[Unit] {
  // f_args'  args
  @engine.Goal::enter(_ => {
    let (f_args_, args) = dyn_infos.info
    let tac = match args {
      Empty => do_finalize(fpp_with_info(dyn_infos, f_args_))
      More(arg, tail=args) => {
        //                observe (str "build_proof_args with arg := "++ pr_lconstr_env (pf_env g) arg++
        //                        fnl () ++
        //                        pr_goal (Tacmach.sig_it g)
        //                        );
        let do_finalize : (FppDynamicInfo[@kernel.Constr]) -> @engine.Tactic[
          Unit,
        ] raise = dyn_infos => {
          let new_arg = dyn_infos.info
          //              tclTRYD
          fpp_build_proof_args(
            fnames,
            ptes_infos,
            env,
            sigma,
            do_finalize,
            fpp_with_info(
              dyn_infos,
              (@engine.mk_app_e(f_args_, [new_arg]), args),
            ),
          )
        }
        fpp_build_proof_rec(
          fnames,
          ptes_infos,
          do_finalize,
          fpp_with_info(dyn_infos, arg),
        )
      }
    }
    // observe_tac "build_proof_args"
    tac
  })
}
