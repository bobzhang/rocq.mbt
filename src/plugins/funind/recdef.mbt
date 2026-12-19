// Port of plugins/funind/recdef.ml (+ recdef.mli): well-founded [Function]
// definitions ([{wf ...}] / [{measure ...}]): the functional, the proof of
// termination (interactive or automatic) and the equation lemma. Split into
// recdef.mbt (helpers, the term traversal, the termination proof) and
// recdef_part2.mbt (the equation proof, the declarations, the entry point).
//
// Deviations:
// - Names. Every private top-level item takes the prefix [recdef_] (the
//   package also holds the other funind modules); [h'_id] is
//   [recdef_h_prime_id]; Recdef's own [eq] is [recdef_eq]. The public
//   [tclUSER_if_not_mes] is [tcl_user_if_not_mes]; it raises (it looks up
//   [well_founded_ltof] / [ltof] while building the tactic, as upstream),
//   so its signature carries [raise].
// - [Util.delayed] values and [lazy] constants ([lt], [iter_ref], [max_constr],
//   [rocq_O], ...) are functions of no argument, re-evaluated at each use (the
//   lookups have no side effect). The [acc_inv : constr lazy_t] field of
//   [infos] is a memoising closure ([recdef_lazy]); [lazy (assert false)]
//   aborts when forced. [default_full_auto] is a function.
// - Errors. [Not_found] is [@clib.NotFound] (handlers look through
//   locations); [List.hd]/[List.tl]/[List.nth] failures are
//   [Failure("hd")]/[Failure("tl")]/[Failure("nth")]
//   ([@clib.InvalidArgument("List.nth")] for a negative index);
//   [Constr.DestKO] is [@kernel.DestKO]; [Nameops.Name.get_id] raises
//   [@engine.IsAnonymous]; the private [EmptySubgoals] is the suberror
//   [RecdefEmptySubgoals]; [assert false] and impossible match cases abort;
//   [Term.decompose_prod_n] / [decompose_prod_n_decls] anomalies abort (the
//   engine/kernel versions abort). [UserError p] handlers match
//   [@lib.UserError(_, p)] on the error stripped of its location. The
//   [try ... with _ -> anomaly] around [add_suffix] in [open_new_goal] is
//   dropped ([add_suffix] cannot raise here).
// - The journey record. ['a infos] is the generic struct [RecdefInfos[A]];
//   OCaml's [{infos with info = x}] changing the type parameter is
//   [recdef_with_info]. The fields of [journey_info] take the arguments up to
//   the caller's continuation and return the continuation waiting for the
//   last [infos] argument (OCaml's partial application), so that
//   [equation_info]'s [letiN = fun _ -> assert false] still aborts when
//   applied to its first argument. The [case] argument is the
//   [@kernel.ExpandedCase] of [EConstr.expand_case].
// - Evaluation order. OCaml evaluates list elements and function arguments
//   right to left; where two elements may raise different errors
//   ([destruct_bounds_aux]'s branches ([lt_n_O] vs [simpl_iter]),
//   [make_rewrite]'s branches ([le_lt_SS] vs [simpl_iter]),
//   [termination_proof_header]'s assertions, [prove_le]'s alternatives,
//   [compute_terminate_type]'s constants) the right one is computed first.
// - [build_and_l]'s stable [List.sort compare] (whose [compare] has two
//   classes) is a stable partition: the goals that are not [well_founded]
//   first, then the others, each in their original order.

///|
/// [rocq_constant s]
fn recdef_rocq_constant(s : String) -> @kernel.Constr raise {
  @engine.of_constr(
    @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      @library.lib_ref(s),
    ),
  )
}

///|
/// [rocq_init_constant s]
fn recdef_rocq_init_constant(s : String) -> @kernel.Constr raise {
  @engine.of_constr(
    @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      @library.lib_ref(s),
    ),
  )
}

///|
/// [find_reference sl s] ([sl] outermost first)
fn recdef_find_reference(
  sl : Array[String],
  s : String,
) -> @kernel.GlobRef raise {
  let dp = @kernel.DirPath::make(sl)
  @library.Nametab::locate(@library.make_qualid(dp, s))
}

///|
/// [declare_fun name kind ?univs value]
fn recdef_declare_fun(
  name : String,
  kind : @interp.LogicalKind,
  univs? : (@engine.UniversesEntry, @engine.UniverseBinders),
  value : @kernel.Constr,
) -> @kernel.GlobRef raise {
  let ce = @vernac.definition_entry(univs?, value)
  ConstRef(@vernac.declare_constant(name~, kind~, DefinitionEntry(ce)))
}

///|
/// [defined lemma]
fn recdef_defined(lemma : @vernac.DeclareProof) -> Unit raise {
  let _ : @list.List[@kernel.GlobRef] = @vernac.DeclareProof::save_regular(
    proof=lemma,
    opaque_=Transparent,
    idopt=None,
  )
}

///|
/// [def_of_const t]
fn recdef_def_of_const(t : @kernel.Constr) -> @kernel.Constr raise {
  match t {
    Const(sp, u) =>
      match @library.Global::env().constant_opt_value_in(sp, u) {
        Some(c) => c
        _ =>
          @lib.anomaly(
            @lib.str("Cannot find definition of constant ") +
            @lib.str(sp.get_label()) +
            @lib.str("."),
          )
      }
    _ => abort("Recdef.def_of_const: assert false")
  }
}

///|
/// [type_of_const env sigma t]
fn recdef_type_of_const(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, t) {
    Const(sp, u) => {
      let u = @engine.EInstance::kind(sigma, u)
      // FIXME discarding universe constraints
      @kernel.type_of_constant_in(env, sp, u)
    }
    _ => abort("Recdef.type_of_const: assert false")
  }
}

///|
/// [constant sl s]
fn recdef_constant(sl : Array[String], s : String) -> @kernel.Constr raise {
  @engine.constr_of_monomorphic_global(
    @library.Global::env(),
    recdef_find_reference(sl, s),
  )
}

///|
/// [const_of_ref]
fn recdef_const_of_ref(r : @kernel.GlobRef) -> @kernel.KerPair raise {
  match r {
    ConstRef(kn) => kn
    _ => @lib.anomaly(@lib.str("ConstRef expected."))
  }
}

///|
/// [pf_get_new_ids idl g]
fn recdef_pf_get_new_ids(
  idl : @list.List[String],
  g : @engine.Goal,
) -> @list.List[String] {
  let ids = @proofs.pf_ids_of_hyps(g)
  let ids : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::from_iter(
    ids.iter(),
  )
  idl
  .to_array()
  .rev_fold(init=@list.List([]), (acc, id) => {
    let avoid = @sorted_set.SortedSet::from_iter(acc.iter()).union(ids)
    @list.cons(
      @engine.next_global_ident_away(@library.Global::safe_env(), id, avoid),
      acc,
    )
  })
}

///|
/// [next_ident_away_in_goal ids avoid] (Recdef's local version)
fn recdef_next_ident_away_in_goal(
  id : String,
  avoid : @list.List[String],
) -> String {
  @engine.next_ident_away_in_goal(
    @library.Global::env(),
    id,
    @sorted_set.SortedSet::from_iter(avoid.iter()),
  )
}

///|
/// [h'_id]
let recdef_h_prime_id : String = "h'"

///|
/// [teq_id]
let recdef_teq_id : String = "teq"

///|
/// [ano_id]
let recdef_ano_id : String = "anonymous"

///|
/// [x_id]
let recdef_x_id : String = "x"

///|
/// [k_id]
let recdef_k_id : String = "k"

///|
/// [v_id]
let recdef_v_id : String = "v"

///|
/// [def_id]
let recdef_def_id : String = "def"

///|
/// [p_id]
let recdef_p_id : String = "p"

///|
/// [rec_res_id]
let recdef_rec_res_id : String = "rec_res"

///|
/// [lt ()]
fn recdef_lt() -> @kernel.Constr raise {
  recdef_rocq_init_constant("num.nat.lt")
}

///|
/// [le ()]
fn recdef_le() -> @kernel.GlobRef raise {
  @library.lib_ref("num.nat.le")
}

///|
/// [ex ()]
fn recdef_ex() -> @kernel.Constr raise {
  recdef_rocq_init_constant("core.ex.type")
}

///|
/// [nat ()]
fn recdef_nat() -> @kernel.Constr raise {
  recdef_rocq_init_constant("num.nat.type")
}

///|
/// [iter_ref ()]
fn recdef_iter_ref() -> @kernel.GlobRef raise {
  recdef_find_reference(["Recdef"], "iter") catch {
    e if @lib.Loc::strip(e) is @clib.NotFound =>
      @lib.user_err(@lib.str("Module Recdef not loaded."))
    e => raise e
  }
}

///|
/// [iter_rd ()]
fn recdef_iter_rd() -> @kernel.Constr raise {
  @engine.constr_of_monomorphic_global(
    @library.Global::env(),
    recdef_iter_ref(),
  )
}

///|
/// [eq ()] (Recdef's own)
fn recdef_eq() -> @kernel.Constr raise {
  recdef_rocq_init_constant("core.eq.type")
}

///|
/// [le_lt_SS ()]
fn recdef_le_lt_ss() -> @kernel.Constr raise {
  recdef_constant(["Recdef"], "le_lt_SS")
}

///|
/// [le_lt_n_Sm ()]
fn recdef_le_lt_n_sm() -> @kernel.Constr raise {
  recdef_rocq_constant("num.nat.le_lt_n_Sm")
}

///|
/// [le_trans ()]
fn recdef_le_trans() -> @kernel.Constr raise {
  recdef_rocq_constant("num.nat.le_trans")
}

///|
/// [le_lt_trans ()]
fn recdef_le_lt_trans() -> @kernel.Constr raise {
  recdef_rocq_constant("num.nat.le_lt_trans")
}

///|
/// [lt_S_n ()]
fn recdef_lt_s_n() -> @kernel.Constr raise {
  recdef_rocq_constant("num.nat.lt_S_n")
}

///|
/// [le_n ()]
fn recdef_le_n() -> @kernel.Constr raise {
  recdef_rocq_init_constant("num.nat.le_n")
}

///|
/// [rocq_sig_ref ()]
fn recdef_rocq_sig_ref() -> @kernel.GlobRef raise {
  recdef_find_reference(["Corelib", "Init", "Specif"], "sig")
}

///|
/// [rocq_proj1_sig ()]
fn recdef_rocq_proj1_sig() -> @kernel.GlobRef raise {
  @library.build_sigma().proj1
}

///|
/// [rocq_O ()]
fn recdef_rocq_o() -> @kernel.Constr raise {
  recdef_rocq_init_constant("num.nat.O")
}

///|
/// [rocq_S ()]
fn recdef_rocq_s() -> @kernel.Constr raise {
  recdef_rocq_init_constant("num.nat.S")
}

///|
/// [lt_n_O ()]
fn recdef_lt_n_o() -> @kernel.Constr raise {
  recdef_rocq_constant("num.nat.nlt_0_r")
}

///|
/// [max_ref ()]
fn recdef_max_ref() -> @kernel.GlobRef raise {
  recdef_find_reference(["Recdef"], "max")
}

///|
/// [max_constr ()]
fn recdef_max_constr() -> @kernel.Constr raise {
  @engine.of_constr(
    @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      recdef_max_ref(),
    ),
  )
}

///|
/// [f_S t]
fn recdef_f_s(t : @kernel.Constr) -> @kernel.Constr raise {
  @engine.mk_app_e(recdef_rocq_s(), [t])
}

///|
/// [n_x_id ids n]
fn recdef_n_x_id(ids : @list.List[String], n : Int32) -> @list.List[String] {
  if n == 0 {
    @list.List([])
  } else {
    let x = recdef_next_ident_away_in_goal(recdef_x_id, ids)
    @list.cons(x, recdef_n_x_id(@list.cons(x, ids), n - 1))
  }
}

///|
/// [simpl_iter clause]
fn recdef_simpl_iter(
  clause : @pretyping.ClauseExpr[String],
) -> @engine.Tactic[Unit] raise {
  let c = recdef_const_of_ref(recdef_iter_ref())
  @tactics.reduce(
    Lazy({
      r_beta: true,
      r_match: true,
      r_fix: true,
      r_cofix: true,
      r_zeta: true,
      r_delta: false,
      r_const: @list.List([EvalConstRef(c)]),
      r_strength: Norm,
    }),
    clause,
  )
}

///|
/// [value_f ctx ref]: builds [fun ctx => proj1_sig (ref ctx)] where
/// [proj1_sig] is expanded.
fn recdef_value_f(
  context : @kernel.RelContext,
  fterm : @kernel.GlobRef,
) -> @kernel.Constr raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let env = env.push_rel_context(context)
  let proj = @library.dest_const_ref(recdef_rocq_proj1_sig())
  // Why not to keep it named?
  let proj_body = env.constant_value_in(proj, @kernel.empty_instance)
  let arg = @engine.mk_app_e(
    @engine.mk_ref_e(fterm, @engine.EInstance::empty()),
    context.instance(0),
  )
  let (t, p) = @tactics.match_sigma(
    env,
    sigma,
    @pretyping.get_type_of(env, sigma, arg),
  )
  let body = @kernel.beta_appvect(proj_body, [
    @engine.to_constr(sigma, t),
    @engine.to_constr(sigma, p),
    @engine.to_constr(sigma, arg),
  ])
  @kernel.it_mk_lambda_or_letin(body, context)
}

///|
/// [declare_f f_id kind input_type fterm_ref]
fn recdef_declare_f(
  f_id : String,
  kind : @interp.LogicalKind,
  input_type : @kernel.RelContext,
  fterm_ref : @kernel.GlobRef,
) -> @kernel.GlobRef raise {
  recdef_declare_fun(f_id, kind, recdef_value_f(input_type, fterm_ref))
}

///|
/// [observe_tac] (with an empty header)
fn recdef_observe_tac(
  s : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  observe_tac(header=@lib.mt(), s, tac)
}

///|
/// [observe_tclTHENLIST s tacl]
fn recdef_observe_tcl_thenlist(
  s : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
  tacl : @list.List[@engine.Tactic[Unit]],
) -> @engine.Tactic[Unit] {
  if do_observe() {
    fn aux(
      n : Int32,
      l : @list.List[@engine.Tactic[Unit]],
    ) -> @engine.Tactic[Unit] {
      match l {
        Empty => @tactics.tcl_idtac()
        More(tac, tail=Empty) =>
          recdef_observe_tac(
            (env, sigma) => s(env, sigma) + @lib.spc() + @lib.int(n),
            tac,
          )
        More(tac, tail=tacl) =>
          recdef_observe_tac(
            (env, sigma) => s(env, sigma) + @lib.spc() + @lib.int(n),
            @tactics.tcl_then(tac, aux(n + 1, tacl)),
          )
      }
    }

    aux(0, tacl)
  } else {
    @tactics.tcl_thenlist(tacl)
  }
}

///|
/// [List.hd]
fn[A] recdef_list_hd(l : @list.List[A]) -> A raise {
  match l {
    More(x, ..) => x
    Empty => raise Failure("hd")
  }
}

///|
/// [List.tl]
fn[A] recdef_list_tl(l : @list.List[A]) -> @list.List[A] raise {
  match l {
    More(_, tail~) => tail
    Empty => raise Failure("tl")
  }
}

///|
/// [List.nth]
fn[A] recdef_list_nth(l : @list.List[A], n : Int32) -> A raise {
  if n < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  fn nth_aux(l : @list.List[A], n : Int32) -> A raise {
    match l {
      Empty => raise Failure("nth")
      More(x, tail~) => if n == 0 { x } else { nth_aux(tail, n - 1) }
    }
  }

  nth_aux(l, n)
}

///|
/// [Id.List.mem]
fn recdef_id_mem(x : String, l : @list.List[String]) -> Bool {
  for y in l {
    if x == y {
      return true
    }
  }
  false
}

///|
/// [List.map mkVar l]
fn recdef_map_mk_var(l : @list.List[String]) -> @list.List[@kernel.Constr] {
  l.map(id => @engine.mk_var(id))
}

///|
/// [List.assoc_f (List.equal (EConstr.eq_constr sigma)) args l]
fn recdef_assoc_args(
  sigma : @engine.EvarMap,
  args : @list.List[@kernel.Constr],
  l : @list.List[(@list.List[@kernel.Constr], @kernel.Constr)],
) -> @kernel.Constr raise {
  fn list_equal(
    l1 : @list.List[@kernel.Constr],
    l2 : @list.List[@kernel.Constr],
  ) -> Bool {
    match (l1, l2) {
      (Empty, Empty) => true
      (More(a, tail=l1), More(b, tail=l2)) =>
        @engine.eq_constr_e(sigma, a, b) && list_equal(l1, l2)
      _ => false
    }
  }

  for kv in l {
    if list_equal(args, kv.0) {
      return kv.1
    }
  }
  raise @clib.NotFound
}

///|
/// [lazy] for the [acc_inv] field: a memoising closure.
fn recdef_lazy(f : () -> @kernel.Constr raise) -> () -> @kernel.Constr raise {
  let cell : Ref[@kernel.Constr?] = { val: None, }
  () => {
    match cell.val {
      Some(c) => c
      None => {
        let c = f()
        cell.val = Some(c)
        c
      }
    }
  }
}

// Conclusion tactics

///|
/// [tclUSER tac is_mes l]: the boolean value [is_mes] expresses that the
/// termination is expressed using a measure function instead of a
/// well-founded relation.
fn recdef_tcl_user(
  tac : @engine.Tactic[Unit],
  is_mes : Bool,
  l : @list.List[String]?,
) -> @engine.Tactic[Unit] raise {
  let clear_tac = match l {
    None => @tactics.tcl_idtac()
    Some(l) =>
      @tactics.tcl_map(
        id => @tactics.tcl_try(@tactics.clear(@list.List([id]))),
        l.rev(),
      )
  }
  let second = if is_mes {
    let ltof = evaluable_of_global_reference(ltof_ref())
    recdef_observe_tcl_thenlist(
      (_, _) => @lib.str("tclUSER2"),
      @list.List([
        @tactics.unfold_in_concl(@list.List([(AllOccurrences, ltof)])),
        tac,
      ]),
    )
  } else {
    tac
  }
  recdef_observe_tcl_thenlist(
    (_, _) => @lib.str("tclUSER1"),
    @list.List([clear_tac, second]),
  )
}

///|
/// [tclUSER_if_not_mes concl_tac is_mes names_to_suppress]
pub fn tcl_user_if_not_mes(
  concl_tac : @engine.Tactic[Unit],
  is_mes : Bool,
  names_to_suppress : @list.List[String]?,
) -> @engine.Tactic[Unit] raise {
  if is_mes {
    @tactics.tcl_complete(@tactics.Simple::apply(well_founded_ltof()))
  } else {
    // tclTHEN (Simple.apply (delayed_force acc_intro_generator_function) )
    recdef_tcl_user(concl_tac, is_mes, names_to_suppress)
  }
}

// Traveling term.
// Both definitions of [f_terminate] and [f_equation] use the same generic
// traveling mechanism.

///|
/// [check_not_nested env sigma forbidden e]: checks that [e] does not
/// contain any variable of [forbidden].
fn recdef_check_not_nested(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  forbidden : @list.List[String],
  e : @kernel.Constr,
) -> Unit raise {
  fn check_not_nested(e : @kernel.Constr) -> Unit raise {
    match @engine.kind(sigma, e) {
      Rel(_) => ()
      Int(_) | Float(_) | String(_) => ()
      Var(x) =>
        if recdef_id_mem(x, forbidden) {
          @lib.user_err(
            @lib.str("check_not_nested: failure ") + @lib.str(x) + @lib.str("."),
          )
        }
      Meta(_) | Evar(_, _) | Sort(_) => ()
      Cast(e, _, t) => {
        check_not_nested(e)
        check_not_nested(t)
      }
      Prod(_, t, b) => {
        check_not_nested(t)
        check_not_nested(b)
      }
      Lambda(_, t, b) => {
        check_not_nested(t)
        check_not_nested(b)
      }
      LetIn(_, v, t, b) => {
        check_not_nested(t)
        check_not_nested(b)
        check_not_nested(v)
      }
      App(f, _) => check_not_nested(f)
      Array(_, t, def, ty) => {
        for c in t {
          check_not_nested(c)
        }
        check_not_nested(def)
        check_not_nested(ty)
      }
      Proj(_, _, c) => check_not_nested(c)
      Const(_, _) => ()
      Ind(_, _) => ()
      Construct(_, _) => ()
      Case(_, _, pms, ret, _, e, a) => {
        for c in pms {
          check_not_nested(c)
        }
        check_not_nested(ret.body)
        check_not_nested(e)
        for br in a {
          check_not_nested(br.body)
        }
      }
      Fix(_) => @lib.user_err(@lib.str("check_not_nested : Fix"))
      CoFix(_) => @lib.user_err(@lib.str("check_not_nested : Fix"))
    }
  }

  check_not_nested(e) catch {
    err =>
      match @lib.Loc::strip(err) {
        @lib.UserError(_, p) =>
          @lib.user_err(
            @lib.str("on expr : ") +
            @printing.pr_leconstr_env(env, sigma, e) +
            @lib.str(" ") +
            p +
            @lib.str("."),
          )
        _ => raise err
      }
  }
}

///|
/// ['a infos]: the local information for traveling.
priv struct RecdefInfos[A] {
  /// final tactic to finish proofs
  concl_tac : @engine.Tactic[Unit]
  /// name of the declared recursive argument
  rec_arg_id : String
  /// induction hypothesis name
  ih : String
  /// function name
  f_id : String
  /// function term
  f_constr : @kernel.Constr
  /// termination proof term
  f_terminate : @kernel.Constr
  /// functional reference
  func : @kernel.GlobRef
  info : A
  /// on the main branch or on a matched expression
  is_main_branch : Bool
  /// final first order term or not
  is_final : Bool
  values_and_bounds : @list.List[(String, String)]
  eqs : @list.List[String]
  forbidden_ids : @list.List[String]
  acc_inv : () -> @kernel.Constr raise
  acc_id : String
  args_assoc : @list.List[(@list.List[@kernel.Constr], @kernel.Constr)]
}

///|
/// [{infos with info = x}] where the type of [info] changes.
fn[A, B] recdef_with_info(i : RecdefInfos[A], info : B) -> RecdefInfos[B] {
  {
    concl_tac: i.concl_tac,
    rec_arg_id: i.rec_arg_id,
    ih: i.ih,
    f_id: i.f_id,
    f_constr: i.f_constr,
    f_terminate: i.f_terminate,
    func: i.func,
    info,
    is_main_branch: i.is_main_branch,
    is_final: i.is_final,
    values_and_bounds: i.values_and_bounds,
    eqs: i.eqs,
    forbidden_ids: i.forbidden_ids,
    acc_inv: i.acc_inv,
    acc_id: i.acc_id,
    args_assoc: i.args_assoc,
  }
}

///|
/// The continuation tactic of a caller ([constr infos -> unit tactic]).
type RecdefCont = (RecdefInfos[@kernel.Constr]) -> @engine.Tactic[Unit] raise

///|
/// [journey_info]: the actions to do on the different term constructors
/// during the traveling of the term. Each field takes the arguments of the
/// constructor, the infos of the caller and its continuation, and returns
/// the tactic waiting for its [infos] argument ([('a, 'b) journey_info_tac]).
priv struct RecdefJourneyInfo {
  letin : (
    (@kernel.Name, @kernel.Constr, @kernel.Constr, @kernel.Constr),
    RecdefInfos[@kernel.Constr],
    RecdefCont,
  ) -> RecdefCont
  case_ : (
    (RecdefCont, RecdefInfos[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
    @kernel.ExpandedCase,
    RecdefInfos[@kernel.Constr],
    RecdefCont,
  ) -> RecdefCont
  others : (Unit, RecdefInfos[@kernel.Constr], RecdefCont) -> RecdefCont
  app : (
    (@kernel.Constr, @list.List[@kernel.Constr]),
    RecdefInfos[@kernel.Constr],
    RecdefCont,
  ) -> RecdefCont
  app_rec : (
    (@kernel.Constr, @list.List[@kernel.Constr]),
    RecdefInfos[@kernel.Constr],
    RecdefCont,
  ) -> RecdefCont
  message : String
}

///|
/// [add_vars sigma forbidden e]
fn recdef_add_vars(
  sigma : @engine.EvarMap,
  forbidden : @list.List[String],
  e : @kernel.Constr,
) -> @list.List[String] {
  fn aux(
    forbidden : @list.List[String],
    e : @kernel.Constr,
  ) -> @list.List[String] {
    match @engine.kind(sigma, e) {
      Var(x) => @list.cons(x, forbidden)
      _ => @engine.fold_e(sigma, aux, forbidden, e)
    }
  }

  aux(forbidden, e)
}

///|
/// [treat_case forbid_new_ids to_intros finalize_tac nb_lam e infos]
fn recdef_treat_case(
  forbid_new_ids : Bool,
  to_intros : @list.List[String],
  finalize_tac : RecdefCont,
  nb_lam : Int32,
  e : @kernel.Constr,
  infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let (rev_context, b) = decompose_lambda_n(g.sigma(), nb_lam, e)
    let ids = rev_context.fold(init=@list.List([]), (acc, nt) => {
      let pre_id = match nt.0.name {
        Name(x) => x
        Anonymous => recdef_ano_id
      }
      @list.cons(pre_id, acc)
    })
    let rev_ids = recdef_pf_get_new_ids(ids.rev(), g)
    let new_b = @engine.Vars::substl(recdef_map_mk_var(rev_ids).to_array(), b)
    recdef_observe_tcl_thenlist(
      (_, _) => @lib.str("treat_case1"),
      @list.List([
        h_intros(rev_ids.rev()),
        @tactics.intro_using_then(recdef_teq_id, _ => @engine.tcl_unit(())),
        @tactics.on_last_hyp_id(heq => {
          recdef_observe_tcl_thenlist(
            (_, _) => @lib.str("treat_case2"),
            @list.List([
              @tactics.clear(to_intros),
              h_intros(to_intros),
              @engine.Goal::enter(g2 => {
                let sigma = g2.sigma()
                let ty_teq = @proofs.pf_get_hyp_typ(heq, g2)
                let (teq_lhs, teq_rhs) = {
                  let (_, args) = @engine.dest_app(sigma, ty_teq) catch {
                    _ => abort("Recdef.treat_case: assert false")
                  }
                  (args[1], args[2])
                }
                let new_b2 = @engine.replace_term(
                  sigma, teq_lhs, teq_rhs, new_b,
                )
                let new_infos = {
                  ..infos,
                  info: new_b2,
                  eqs: @list.cons(heq, infos.eqs),
                  forbidden_ids: if forbid_new_ids {
                    recdef_add_vars(sigma, infos.forbidden_ids, new_b2)
                  } else {
                    infos.forbidden_ids
                  },
                }
                finalize_tac(new_infos)
              }),
            ]),
          )
        }),
      ]),
    )
  })
}

///|
/// [travel_aux jinfo continuation_tac expr_info]
fn recdef_travel_aux(
  jinfo : RecdefJourneyInfo,
  continuation_tac : RecdefCont,
  expr_info : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let env = g.env()
    match @engine.kind(sigma, expr_info.info) {
      CoFix(_) | Fix(_) =>
        @lib.user_err(
          @lib.str("Function cannot treat local fixpoint or cofixpoint"),
        )
      Array(_, _, _, _) =>
        @lib.user_err(@lib.str("Function cannot treat arrays"))
      Proj(_, _, _) =>
        @lib.user_err(@lib.str("Function cannot treat projections"))
      LetIn(na, b, t, e) => {
        let new_continuation_tac = (jinfo.letin)(
          (na.name, b, t, e),
          expr_info,
          continuation_tac,
        )
        recdef_travel(jinfo, new_continuation_tac, {
          ..expr_info,
          info: b,
          is_final: false,
        })
      }
      Rel(_) => @lib.anomaly(@lib.str("Free var in goal conclusion!"))
      Prod(_, _, _) =>
        try {
          recdef_check_not_nested(
            env,
            sigma,
            @list.cons(expr_info.f_id, expr_info.forbidden_ids),
            expr_info.info,
          )
          (jinfo.others)((), expr_info, continuation_tac)(expr_info)
        } catch {
          e if @lib.CErrors::noncritical(e) =>
            @lib.user_err(
              @lib.str("the term ") +
              @printing.pr_leconstr_env(env, sigma, expr_info.info) +
              @lib.str(" can not contain a recursive call to ") +
              @lib.str(expr_info.f_id),
            )
          e => raise e
        }
      Lambda(_, _, _) =>
        try {
          recdef_check_not_nested(
            env,
            sigma,
            @list.cons(expr_info.f_id, expr_info.forbidden_ids),
            expr_info.info,
          )
          (jinfo.others)((), expr_info, continuation_tac)(expr_info)
        } catch {
          e if @lib.CErrors::noncritical(e) =>
            @lib.user_err(
              @lib.str("the term ") +
              @printing.pr_leconstr_env(env, sigma, expr_info.info) +
              @lib.str(" can not contain a recursive call to ") +
              @lib.str(expr_info.f_id) +
              @lib.str("."),
            )
          e => raise e
        }
      Case(_, _, _, _, _, _, _) => {
        let case_ = @engine.expand_case_e(env, sigma, expr_info.info)
        let continuation_tac_a = (jinfo.case_)(
          (k, i) => recdef_travel(jinfo, k, i),
          case_,
          expr_info,
          continuation_tac,
        )
        recdef_travel(jinfo, continuation_tac_a, {
          ..expr_info,
          info: case_.scrutinee,
          is_main_branch: false,
          is_final: false,
        })
      }
      App(_, _) => {
        let (f, args) = @engine.decompose_app_list(sigma, expr_info.info)
        if @engine.eq_constr_e(sigma, f, expr_info.f_constr) {
          (jinfo.app_rec)((f, args), expr_info, continuation_tac)(expr_info)
        } else {
          match @engine.kind(sigma, f) {
            App(_, _) => abort("Recdef.travel_aux: assert false") // f is coming from a decompose_app
            Const(_, _)
            | Construct(_, _)
            | Rel(_)
            | Evar(_, _)
            | Meta(_)
            | Ind(_, _)
            | Sort(_)
            | Prod(_, _, _)
            | Var(_) => {
              let new_infos = recdef_with_info(expr_info, (f, args))
              let new_continuation_tac = (jinfo.app)(
                (f, args),
                expr_info,
                continuation_tac,
              )
              recdef_travel_args(
                jinfo,
                expr_info.is_main_branch,
                new_continuation_tac,
                new_infos,
              )
            }
            Case(_, _, _, _, _, _, _) =>
              @lib.user_err(
                @lib.str("the term ") +
                @printing.pr_leconstr_env(env, sigma, expr_info.info) +
                @lib.str(
                  " can not contain an applied match (See Limitation in Section 2.3 of refman).",
                ),
              )
            Fix(_) =>
              @lib.user_err(
                @lib.str("Function cannot treat local fixpoint or cofixpoint"),
              )
            Proj(_, _, _) =>
              @lib.user_err(@lib.str("Function cannot treat projections"))
            Lambda(_, _, _)
            | Cast(_, _, _)
            | LetIn(_, _, _, _)
            | CoFix(_)
            | Array(_, _, _, _)
            | Int(_)
            | Float(_)
            | String(_) =>
              @lib.anomaly(
                @lib.str("travel_aux : unexpected ") +
                @printing.pr_leconstr_env(env, sigma, expr_info.info) +
                @lib.str("."),
              )
          }
        }
      }
      Cast(t, _, _) =>
        recdef_travel(jinfo, continuation_tac, { ..expr_info, info: t, })
      Const(_, _)
      | Var(_)
      | Meta(_)
      | Evar(_, _)
      | Sort(_)
      | Construct(_, _)
      | Ind(_, _)
      | Int(_)
      | Float(_)
      | String(_) => {
        let new_continuation_tac = (jinfo.others)(
          (),
          expr_info,
          continuation_tac,
        )
        new_continuation_tac(expr_info)
      }
    }
  })
}

///|
/// [travel_args jinfo is_final continuation_tac infos]
fn recdef_travel_args(
  jinfo : RecdefJourneyInfo,
  is_final : Bool,
  continuation_tac : RecdefCont,
  infos : RecdefInfos[(@kernel.Constr, @list.List[@kernel.Constr])],
) -> @engine.Tactic[Unit] raise {
  let (f_args2, args) = infos.info
  match args {
    Empty => continuation_tac({ ..recdef_with_info(infos, f_args2), is_final, })
    More(arg, tail=args2) => {
      let new_continuation_tac : RecdefCont = new_infos => {
        let new_arg = new_infos.info
        recdef_travel_args(
          jinfo,
          is_final,
          continuation_tac,
          recdef_with_info(
            new_infos,
            (@engine.mk_app_e(f_args2, [new_arg]), args2),
          ),
        )
      }
      recdef_travel(jinfo, new_continuation_tac, {
        ..recdef_with_info(infos, arg),
        is_final: false,
      })
    }
  }
}

///|
/// [travel jinfo continuation_tac expr_info]
fn recdef_travel(
  jinfo : RecdefJourneyInfo,
  continuation_tac : RecdefCont,
  expr_info : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  recdef_observe_tac(
    (env, sigma) => {
      @lib.str(jinfo.message) +
      @printing.pr_leconstr_env(env, sigma, expr_info.info)
    },
    recdef_travel_aux(jinfo, continuation_tac, expr_info),
  )
}

// Termination proof

///|
/// [prove_lt hyple]
fn recdef_prove_lt(hyple : @list.List[String]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    try {
      let (varx, varz) = match @engine.decompose_app_list(sigma, g.concl()) {
        (_, More(x, tail=More(z, ..))) if @engine.is_var(sigma, x) &&
          @engine.is_var(sigma, z) => (x, z)
        _ => abort("Recdef.prove_lt: assert false")
      }
      let h = {
        let mut found : String? = None
        for id in hyple {
          let ok = match
            @engine.decompose_app_list(sigma, @proofs.pf_get_hyp_typ(id, g)) {
            (_, More(t, ..)) => @engine.eq_constr_e(sigma, t, varx)
            _ => false
          }
          if ok {
            found = Some(id)
            break
          }
        }
        match found {
          Some(id) => id
          None => raise @clib.NotFound
        }
      }
      let y = recdef_list_hd(
        recdef_list_tl(
          @engine.decompose_app_list(sigma, @proofs.pf_get_hyp_typ(h, g)).1,
        ),
      )
      recdef_observe_tcl_thenlist(
        (_, _) => @lib.str("prove_lt1"),
        @list.List([
          @tactics.apply(
            @engine.mk_app_e(recdef_le_lt_trans(), [
              varx,
              y,
              varz,
              @engine.mk_var(h),
            ]),
          ),
          recdef_observe_tac(
            (_, _) => @lib.str("prove_lt"),
            recdef_prove_lt(hyple),
          ),
        ]),
      )
    } catch {
      e if @lib.Loc::strip(e) is @clib.NotFound =>
        recdef_observe_tcl_thenlist(
          (_, _) => @lib.str("prove_lt2"),
          @list.List([
            @tactics.apply(recdef_lt_s_n()),
            recdef_observe_tac(
              (_, _) => @lib.str("assumption: ") + @printing.debug_pr_goal(g),
              @tactics.assumption(),
            ),
          ]),
        )
      e => raise e
    }
  })
}

///|
/// [default_full_auto]
fn recdef_default_full_auto() -> @engine.Tactic[Unit] {
  @tactics.gen_auto(Some(@tactics.default_search_depth), @list.List([]), None)
}

///|
/// [destruct_bounds_aux infos (bound, hyple, rechyps) lbounds]
fn recdef_destruct_bounds_aux(
  infos : RecdefInfos[@kernel.Constr],
  bhr : (@kernel.Constr, @list.List[String], @list.List[@kernel.Constr]),
  lbounds : @list.List[(String, String)],
) -> @engine.Tactic[Unit] {
  let (bound, hyple, rechyps) = bhr
  @engine.Goal::enter(g => {
    match lbounds {
      Empty => {
        let ids = @proofs.pf_ids_of_hyps(g)
        let s_max = @engine.mk_app_e(recdef_rocq_s(), [bound])
        let k = recdef_next_ident_away_in_goal(recdef_k_id, ids)
        let ids = @list.cons(k, ids)
        let h2 = recdef_next_ident_away_in_goal(recdef_h_prime_id, ids)
        let ids = @list.cons(h2, ids)
        let def = recdef_next_ident_away_in_goal(recdef_def_id, ids)
        recdef_observe_tcl_thenlist(
          (_, _) => @lib.str("destruct_bounds_aux1"),
          @list.List([
            @tactics.split(ImplicitBindings(@list.List([s_max]))),
            @tactics.intro_then(id => {
              // OCaml evaluates the list of [tclTHENS] right to left
              let second = recdef_observe_tcl_thenlist(
                (_, _) => @lib.str("destruct_bounds_aux2"),
                @list.List([
                  recdef_observe_tac(
                    (_, _) => @lib.str("clearing k "),
                    @tactics.clear(@list.List([id])),
                  ),
                  h_intros(@list.List([k, h2, def])),
                  recdef_observe_tac(
                    (_, _) => @lib.str("simple_iter"),
                    recdef_simpl_iter(@pretyping.on_concl()),
                  ),
                  recdef_observe_tac(
                    (_, _) => @lib.str("unfold functional"),
                    @tactics.unfold_in_concl(
                      @list.List([
                        (
                          OnlyOccurrences(@list.List([1])),
                          evaluable_of_global_reference(infos.func),
                        ),
                      ]),
                    ),
                  ),
                  recdef_observe_tcl_thenlist(
                    (_, _) => @lib.str("test"),
                    @list.List([
                      list_rewrite(
                        true,
                        infos.eqs
                        .to_array()
                        .rev_fold(init=rechyps.map(e => (e, true)), (acc, e) => {
                          @list.cons((@engine.mk_var(e), true), acc)
                        }),
                      ),
                      // list_rewrite true
                      //   (List.map (fun e -> (mkVar e,true)) infos.eqs)
                      //   ;
                      recdef_observe_tac(
                        (_, _) => @lib.str("finishing"),
                        @tactics.tcl_orelse(
                          @tactics.intros_reflexivity(),
                          recdef_observe_tac(
                            (_, _) => @lib.str("calling prove_lt"),
                            recdef_prove_lt(hyple),
                          ),
                        ),
                      ),
                    ]),
                  ),
                ]),
              )
              let first = recdef_observe_tcl_thenlist(
                (_, _) => @lib.str(""),
                @list.List([
                  @tactics.intro_using_then(
                    h_id,
                    // We don't care about the refreshed name,
                    // accessed only through auto?
                    _ => @engine.tcl_unit(()),
                  ),
                  @tactics.simplest_elim(
                    @engine.mk_app_e(recdef_lt_n_o(), [s_max]),
                  ),
                  recdef_default_full_auto(),
                ]),
              )
              recdef_observe_tac(
                (_, _) => @lib.str("destruct_bounds_aux"),
                @tactics.tcl_thens(
                  @tactics.simplest_case(@engine.mk_var(id)),
                  @list.List([first, second]),
                ),
              )
            }),
          ]),
        )
      }
      More((_, v_bound), tail=l) =>
        recdef_observe_tcl_thenlist(
          (_, _) => @lib.str("destruct_bounds_aux3"),
          @list.List([
            @tactics.simplest_elim(@engine.mk_var(v_bound)),
            @tactics.clear(@list.List([v_bound])),
            @tactics.tcl_do(2, @tactics.intro()),
            @tactics.on_nth_hyp_id(1, p_hyp => {
              @tactics.on_nth_hyp_id(2, p => {
                recdef_observe_tcl_thenlist(
                  (_, _) => @lib.str("destruct_bounds_aux4"),
                  @list.List([
                    @tactics.simplest_elim(
                      @engine.mk_app_e(recdef_max_constr(), [
                        bound,
                        @engine.mk_var(p),
                      ]),
                    ),
                    @tactics.tcl_do(3, @tactics.intro()),
                    @tactics.on_n_last_hyps_id(3, lids => {
                      match lids {
                        More(hle2, tail=More(hle1, tail=More(pmax, tail=Empty))) =>
                          recdef_destruct_bounds_aux(
                            infos,
                            (
                              @engine.mk_var(pmax),
                              @list.cons(hle1, @list.cons(hle2, hyple)),
                              @list.cons(@engine.mk_var(p_hyp), rechyps),
                            ),
                            l,
                          )
                        _ => abort("Recdef.destruct_bounds_aux: assert false")
                      }
                    }),
                  ]),
                )
              })
            }),
          ]),
        )
    }
  })
}

///|
/// [destruct_bounds infos]
fn recdef_destruct_bounds(
  infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] raise {
  recdef_destruct_bounds_aux(
    infos,
    (recdef_rocq_o(), @list.List([]), @list.List([])),
    infos.values_and_bounds,
  )
}

///|
/// [terminate_app f_and_args expr_info continuation_tac infos]
fn recdef_terminate_app(
  _f_and_args : (@kernel.Constr, @list.List[@kernel.Constr]),
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] raise {
  if expr_info.is_final && expr_info.is_main_branch {
    let db = recdef_destruct_bounds(infos)
    recdef_observe_tcl_thenlist(
      (_, _) => @lib.str("terminate_app1"),
      @list.List([
        continuation_tac(infos),
        recdef_observe_tac(
          (_, _) => @lib.str("first split"),
          @tactics.split(ImplicitBindings(@list.List([infos.info]))),
        ),
        recdef_observe_tac((_, _) => @lib.str("destruct_bounds (1)"), db),
      ]),
    )
  } else {
    continuation_tac(infos)
  }
}

///|
/// [terminate_others _ expr_info continuation_tac infos]
fn recdef_terminate_others(
  _u : Unit,
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] raise {
  if expr_info.is_final && expr_info.is_main_branch {
    let db = recdef_destruct_bounds(infos)
    recdef_observe_tcl_thenlist(
      (_, _) => @lib.str("terminate_others"),
      @list.List([
        continuation_tac(infos),
        recdef_observe_tac(
          (_, _) => @lib.str("first split"),
          @tactics.split(ImplicitBindings(@list.List([infos.info]))),
        ),
        recdef_observe_tac((_, _) => @lib.str("destruct_bounds"), db),
      ]),
    )
  } else {
    continuation_tac(infos)
  }
}

///|
/// [terminate_letin (na, b, t, e) expr_info continuation_tac info]
fn recdef_terminate_letin(
  nbte : (@kernel.Name, @kernel.Constr, @kernel.Constr, @kernel.Constr),
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  info : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let (na, b, _, e) = nbte
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let env = g.env()
    let new_e = @engine.Vars::subst1(info.info, e)
    let new_forbidden = {
      let forbid = try {
        recdef_check_not_nested(
          env,
          sigma,
          @list.cons(expr_info.f_id, expr_info.forbidden_ids),
          b,
        )
        true
      } catch {
        err if @lib.CErrors::noncritical(err) => false
        err => raise err
      }
      if forbid {
        match na {
          Anonymous => info.forbidden_ids
          Name(id) => @list.cons(id, info.forbidden_ids)
        }
      } else {
        info.forbidden_ids
      }
    }
    continuation_tac({ ..info, info: new_e, forbidden_ids: new_forbidden, })
  })
}

///|
/// [pf_type c tac]
fn recdef_pf_type(
  c : @kernel.Constr,
  tac : (@kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let (evars, ty) = @pretyping.type_of(env, sigma, c)
    @tactics.tcl_then(@engine.PvUnsafe::tcl_evars(evars), tac(ty))
  })
}

///|
/// [pf_typel l tac]
fn recdef_pf_typel(
  l : @list.List[@kernel.Constr],
  tac : (@list.List[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  fn aux(
    tys : @list.List[@kernel.Constr],
    l : @list.List[@kernel.Constr],
  ) -> @engine.Tactic[Unit] raise {
    match l {
      Empty => tac(tys.rev())
      More(hd, tail=tl) =>
        recdef_pf_type(hd, ty => aux(@list.cons(ty, tys), tl))
    }
  }

  aux(@list.List([]), l)
}

///|
/// [mkDestructEq not_on_hyp env sigma expr]: like the previous one except
/// that it also rewrites on all hypotheses except the ones given in the
/// first argument. All the modified hypotheses are generalized in the
/// process and should be introduced back later; the result is the pair of
/// the tactic and the list of hypotheses that have been generalized and
/// cleared.
fn recdef_mk_destruct_eq(
  not_on_hyp : @list.List[String],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  expr : @kernel.Constr,
) -> (@engine.EvarMap, @engine.Tactic[Unit], @list.List[String]) raise {
  let hyps = @engine.named_context(env)
  let to_revert = {
    let acc = []
    for decl in hyps {
      let id = decl.id()
      if recdef_id_mem(id, not_on_hyp) ||
        !@engine.dependent(sigma, expr, decl.get_type()) {
        ()
      } else {
        acc.push(id)
      }
    }
    @list.List(acc)
  }
  let to_revert_constr = recdef_map_mk_var(to_revert).rev()
  let (sigma, type_of_expr) = @pretyping.type_of(env, sigma, expr)
  let new_hyps = @list.cons(
    @engine.mk_app_e(refl_equal(), [type_of_expr, expr]),
    to_revert_constr,
  )
  let tac = recdef_pf_typel(new_hyps, _ => {
    recdef_observe_tcl_thenlist(
      (_, _) => @lib.str("mkDestructEq"),
      @list.List([
        @tactics.generalize(new_hyps),
        @engine.Goal::enter(g2 => {
          let changefun = (_patvars, _env, sigma) => {
            @pretyping.pattern_occs(
              @list.List([(AllOccurrencesBut(@list.List([1])), expr)]),
            )(g2.env(), sigma, g2.concl())
          }
          @tactics.change_in_concl(check=true, None, changefun)
        }),
        @tactics.simplest_case(expr),
      ]),
    )
  })
  (sigma, tac, to_revert)
}

///|
/// [terminate_case next_step (ci, a, iv, t, l) expr_info continuation_tac
/// infos]: [case_] is the expanded case ([a] its return clause).
fn recdef_terminate_case(
  next_step : (RecdefCont, RecdefInfos[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
  case_ : @kernel.ExpandedCase,
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let env = g.env()
    let f_is_present = try {
      recdef_check_not_nested(
        env,
        sigma,
        @list.cons(expr_info.f_id, expr_info.forbidden_ids),
        case_.ret,
      )
      false
    } catch {
      e if @lib.CErrors::noncritical(e) => true
      e => raise e
    }
    let a2 = infos.info
    let new_info = {
      ..infos,
      info: @engine.contract_case_e(env, sigma, { ..case_, scrutinee: a2, }),
      is_main_branch: expr_info.is_main_branch,
      is_final: expr_info.is_final,
    }
    if @engine.is_construct(sigma, @engine.decompose_app_e(sigma, a2).0) {
      let new_b = @pretyping.whd_betaiota(env, sigma, new_info.info)
      let new_infos = {
        ..new_info,
        info: new_b,
        forbidden_ids: if f_is_present {
          recdef_add_vars(sigma, infos.forbidden_ids, new_b)
        } else {
          infos.forbidden_ids
        },
      }
      next_step(continuation_tac, new_infos)
    } else {
      let (sigma, destruct_tac, rev_to_thin_intro) = recdef_mk_destruct_eq(
        @list.List([expr_info.rec_arg_id]),
        env,
        sigma,
        a2,
      )
      let to_thin_intro = rev_to_thin_intro.rev()
      let branches = []
      for i, e in case_.branches {
        branches.push(
          recdef_observe_tac(
            (_, _) => @lib.str("do treat case"),
            recdef_treat_case(
              f_is_present,
              to_thin_intro,
              infos => next_step(continuation_tac, infos),
              case_.ci.cstr_ndecls[i],
              e,
              new_info,
            ),
          ),
        )
      }
      recdef_observe_tac(
        (_, _) => {
          @lib.str("treating cases (") +
          @lib.int(case_.branches.length()) +
          @lib.str(")") +
          @lib.spc() +
          @printing.pr_leconstr_env(env, sigma, a2)
        },
        // We used to try-catch the error from tclTHENS before the port to
        // the new engine, not sure if it's worth putting it back
        @tactics.tcl_thens(destruct_tac, @list.List(branches)),
      )
    }
  })
}

///|
/// [terminate_app_rec (f, args) expr_info continuation_tac _]
fn recdef_terminate_app_rec(
  fargs : (@kernel.Constr, @list.List[@kernel.Constr]),
  expr_info : RecdefInfos[@kernel.Constr],
  continuation_tac : RecdefCont,
  _infos : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let (_, args) = fargs
  @engine.Goal::enter(g => {
    let sigma = g.sigma()
    let env = g.env()
    for arg in args {
      recdef_check_not_nested(
        env,
        sigma,
        @list.cons(expr_info.f_id, expr_info.forbidden_ids),
        arg,
      )
    }
    try {
      let v = recdef_assoc_args(sigma, args, expr_info.args_assoc)
      let new_infos = { ..expr_info, info: v, }
      let second = if expr_info.is_final && expr_info.is_main_branch {
        let db = recdef_destruct_bounds(new_infos)
        recdef_observe_tcl_thenlist(
          (_, _) => @lib.str("terminate_app_rec1"),
          @list.List([
            recdef_observe_tac(
              (_, _) => @lib.str("first split"),
              @tactics.split(ImplicitBindings(@list.List([new_infos.info]))),
            ),
            recdef_observe_tac((_, _) => @lib.str("destruct_bounds (3)"), db),
          ]),
        )
      } else {
        @engine.tcl_unit(())
      }
      recdef_observe_tcl_thenlist(
        (_, _) => @lib.str("terminate_app_rec"),
        @list.List([continuation_tac(new_infos), second]),
      )
    } catch {
      e if @lib.Loc::strip(e) is @clib.NotFound => {
        // OCaml evaluates the list of [tclTHENS] right to left
        let user = recdef_tcl_user(
          expr_info.concl_tac,
          true,
          Some(
            @list.cons(
              expr_info.ih,
              @list.cons(
                expr_info.acc_id,
                expr_info.values_and_bounds.map(xy => xy.1),
              ),
            ),
          ),
        )
        let decreasing = recdef_observe_tac(
          (_, _) => @lib.str("proving decreasing"),
          @tactics.tcl_thens(
            // proof of args < formal args
            @tactics.apply((expr_info.acc_inv)()),
            @list.List([
              recdef_observe_tac(
                (_, _) => @lib.str("assumption"),
                @tactics.assumption(),
              ),
              recdef_observe_tcl_thenlist(
                (_, _) => @lib.str("terminate_app_rec5"),
                @list.List([
                  @tactics.tcl_try(
                    list_rewrite(
                      true,
                      expr_info.eqs.map(e => (@engine.mk_var(e), true)),
                    ),
                  ),
                  user,
                ]),
              ),
            ]),
          ),
        )
        let found = recdef_observe_tcl_thenlist(
          (_, _) => @lib.str("terminate_app_rec2"),
          @list.List([
            @tactics.intro_using_then(
              recdef_rec_res_id,
              // refreshed name gotten from onNthHypId
              _ => @engine.tcl_unit(()),
            ),
            @tactics.intro(),
            @tactics.on_nth_hyp_id(1, v_bound => {
              @tactics.on_nth_hyp_id(2, v => {
                let new_infos = {
                  ..expr_info,
                  info: @engine.mk_var(v),
                  values_and_bounds: @list.cons(
                    (v, v_bound),
                    expr_info.values_and_bounds,
                  ),
                  args_assoc: @list.cons(
                    (args, @engine.mk_var(v)),
                    expr_info.args_assoc,
                  ),
                }
                let second = if expr_info.is_final && expr_info.is_main_branch {
                  let db = recdef_destruct_bounds(new_infos)
                  recdef_observe_tcl_thenlist(
                    (_, _) => @lib.str("terminate_app_rec4"),
                    @list.List([
                      recdef_observe_tac(
                        (_, _) => @lib.str("first split"),
                        @tactics.split(
                          ImplicitBindings(@list.List([new_infos.info])),
                        ),
                      ),
                      recdef_observe_tac(
                        (_, _) => @lib.str("destruct_bounds (2)"),
                        db,
                      ),
                    ]),
                  )
                } else {
                  @engine.tcl_unit(())
                }
                recdef_observe_tcl_thenlist(
                  (_, _) => @lib.str("terminate_app_rec3"),
                  @list.List([continuation_tac(new_infos), second]),
                )
              })
            }),
          ]),
        )
        recdef_observe_tac(
          (_, _) => @lib.str("terminate_app_rec not found"),
          @tactics.tcl_thens(
            @tactics.simplest_elim(
              @engine.mk_app_e(@engine.mk_var(expr_info.ih), args.to_array()),
            ),
            @list.List([found, decreasing]),
          ),
        )
      }
      e => raise e
    }
  })
}

///|
/// [terminate_info]
fn recdef_terminate_info() -> RecdefJourneyInfo {
  {
    message: "prove_terminate with term ",
    letin: (a, ei, k) => infos => recdef_terminate_letin(a, ei, k, infos),
    case_: (ns, c, ei, k) => infos => recdef_terminate_case(ns, c, ei, k, infos),
    others: (u, ei, k) => infos => recdef_terminate_others(u, ei, k, infos),
    app: (fa, ei, k) => infos => recdef_terminate_app(fa, ei, k, infos),
    app_rec: (fa, ei, k) => infos => recdef_terminate_app_rec(fa, ei, k, infos),
  }
}

///|
/// [prove_terminate]
fn recdef_prove_terminate(
  continuation_tac : RecdefCont,
  expr_info : RecdefInfos[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  recdef_travel(recdef_terminate_info(), continuation_tac, expr_info)
}
