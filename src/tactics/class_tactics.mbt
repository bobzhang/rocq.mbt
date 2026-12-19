// Port of tactics/class_tactics.ml (part 1: options, debug output, hint
// application for typeclass resolution). See class_tactics_part2.mbt (the
// [Search] engine, namespace [TcSearch]) and class_tactics_part3.mbt
// (splitting of the resolution problems, solvers, the hooks installed in
// Typeclasses, the tactics [head_of_constr], [not_evar], [is_ground],
// [autoapply], [resolve_tc]).
//
// Deviations:
// * Names. Functions that are not exported by class_tactics.mli carry the
//   prefix [ctac_] (and private types the prefix [Ctac]):
//   [resolve_all_evars], [resolve_typeclass_evars], [solve_inst],
//   [unify_resolve], [auto_unif_flags], ... are [ctac_resolve_all_evars],
//   ... The module [Search] is the namespace [TcSearch] (its only exported
//   function is [TcSearch::eauto_tac]); its private exceptions [ReachedLimit],
//   [NoApplicableHint], [StuckGoal], [NonStuckFailure] are the suberrors
//   [CtacReachedLimit], ...; [Unresolved] is [CtacUnresolved].
// * The [solver] record (whose field has an optional [?db] argument) is
//   [Solver] with a closure taking its arguments positionally:
//   [(db : HintDb?, env, evd, depth, unique, best_effort, goals)].
//   [condition] / [tc_solver] are the aliases [Condition] / [TcSolver]; a
//   condition may raise ([@library.NotFound] skips the solver, as OCaml's
//   [Not_found]).
// * [Exninfo.info] is dropped ([tclZERO ~info], [tclFAIL ~info],
//   [Exninfo.reify]). [NewProfile.profile] is not modelled.
// * [Lazy.t] values ([hint_pp], [allowed_evars]'s [undefined]) are memoised
//   thunks; the evar sources given to the evar filters are thunks.
// * Where OCaml evaluates the operands of [<*>] (right to left) with
//   observable debug output, the right operand is built first
//   ([search_fixpoint]).
// * [Not_found] raised by [Evd.find_undefined] and caught is
//   [find_undefined_opt]; the [Not_found] raised by [run_on_goals] /
//   [resolve_one_typeclass] and by the hint lookup is [@library.NotFound].
// * [register_solver ?override] is [override_?] (reserved word).
// * [Evd.find_undefined] raising an uncaught [Not_found] (in [pr_ev], used
//   by the debug printers) raises [@library.NotFound]; where the evar is
//   known to be undefined it aborts.
// * The options "Typeclasses Unique Solutions" (pretyping/typeclasses.ml)
//   and "Typeclasses Strict Resolution" (vernac/record.ml) are declared
//   upstream outside class_tactics.ml, and not here; this version has no
//   "Typeclasses Filtered Unification" option.
// * Physical equalities of the autogoal cache ([==] on the quality graph,
//   the modes, the evar bodies) are [physical_equal].
// * [List.stable_sort] is a private merge sort ([ctac_stable_sort]).

///|
/// [typeclasses_db]: hint database named "typeclass_instances", created in
/// prelude.
pub let typeclasses_db : String = "typeclass_instances"

///|
/// [check_typeclasses_db ?loc ()] (the location is unused, as upstream)
pub fn check_typeclasses_db(loc? : @lib.Loc) -> Unit raise {
  ignore(loc)
  ignore(searchtable_map(typeclasses_db)) catch {
    @library.NotFound =>
      @lib.CErrors::user_err(
        @lib.strbrk("The built-in typeclass hint database ") +
        @lib.quote(@lib.str(typeclasses_db)) +
        @lib.strbrk(" has not been registered."),
      )
  }
}

// Options handling ------------------------------------------------------------

///|
let ctac_typeclasses_depth_opt_name : Array[String] = ["Typeclasses", "Depth"]

///|
let ctac_typeclasses_depth_getter : @library.Getter[Int32?] = @library.declare_intopt_option_and_ref(
  key=ctac_typeclasses_depth_opt_name,
  value=None,
) catch {
  e => abort("Class_tactics: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
fn ctac_get_typeclasses_depth() -> Int32? {
  (ctac_typeclasses_depth_getter.get)()
}

///|
/// [set_typeclasses_depth]
pub fn set_typeclasses_depth(d : Int32?) -> Unit raise {
  @library.set_int_option_value(ctac_typeclasses_depth_opt_name, d)
}

///|
/// When this flag is enabled, the resolution of type classes tries to avoid
/// useless introductions. This is no longer useful since we have eta, but
/// is here for compatibility purposes. Another compatibility issues is that
/// the cost (in terms of search depth) can differ.
let ctac_typeclasses_limit_intros_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Typeclasses", "Limit", "Intros"],
  value=true,
) catch {
  e => abort("Class_tactics: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
fn ctac_get_typeclasses_limit_intros() -> Bool {
  (ctac_typeclasses_limit_intros_getter.get)()
}

///|
let ctac_typeclasses_dependency_order_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Typeclasses", "Dependency", "Order"],
  value=false,
) catch {
  e => abort("Class_tactics: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
fn ctac_get_typeclasses_dependency_order() -> Bool {
  (ctac_typeclasses_dependency_order_getter.get)()
}

///|
let ctac_iterative_deepening_opt_name : Array[String] = [
  "Typeclasses", "Iterative", "Deepening",
]

///|
let ctac_typeclasses_iterative_deepening_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=ctac_iterative_deepening_opt_name,
  value=false,
) catch {
  e => abort("Class_tactics: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
fn ctac_get_typeclasses_iterative_deepening() -> Bool {
  (ctac_typeclasses_iterative_deepening_getter.get)()
}

// Module Debug ------------------------------------------------------------------

///|
let ctac_typeclasses_debug : Ref[Int32] = Ref(0)

///|
/// [set_typeclasses_debug]
pub fn set_typeclasses_debug(d : Bool) -> Unit {
  ctac_typeclasses_debug.val = if d { 1 } else { 0 }
}

///|
fn ctac_get_typeclasses_debug() -> Bool {
  if ctac_typeclasses_debug.val > 0 {
    true
  } else {
    false
  }
}

///|
fn ctac_set_typeclasses_verbose(n : Int32?) -> Unit {
  match n {
    None => ctac_typeclasses_debug.val = 0
    Some(n) => ctac_typeclasses_debug.val = n
  }
}

///|
fn ctac_get_typeclasses_verbose() -> Int32? {
  if ctac_typeclasses_debug.val == 0 {
    None
  } else {
    Some(ctac_typeclasses_debug.val)
  }
}

///|
fn init_class_tactics() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Typeclasses", "Debug"],
    optread: ctac_get_typeclasses_debug,
    optwrite: d => set_typeclasses_debug(d),
  }) catch {
    e =>
      abort("Class_tactics: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  @library.declare_int_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Typeclasses", "Debug", "Verbosity"],
    optread: ctac_get_typeclasses_verbose,
    optwrite: n => ctac_set_typeclasses_verbose(n),
  }) catch {
    e =>
      abort("Class_tactics: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
}

///|
/// [ppdebug lvl pp]
fn ctac_ppdebug(lvl : Int32, pp : () -> @lib.Pp raise) -> Unit raise {
  if ctac_typeclasses_debug.val > lvl {
    @lib.Feedback::msg_debug(@lib.hov(2, pp()))
  }
}

///|
/// [get_debug ()]
fn ctac_get_debug() -> Int32 {
  ctac_typeclasses_debug.val
}

///|
/// [search_strategy]
#derive(Eq, Debug)
pub(all) enum SearchStrategy {
  Dfs
  Bfs
}

///|
/// [set_typeclasses_strategy]
pub fn set_typeclasses_strategy(s : SearchStrategy) -> Unit raise {
  match s {
    Dfs =>
      @library.set_bool_option_value(ctac_iterative_deepening_opt_name, false)
    Bfs =>
      @library.set_bool_option_value(ctac_iterative_deepening_opt_name, true)
  }
}

///|
/// [Evar.print]
fn ctac_evar_print(ev : Int32) -> @lib.Pp {
  @lib.str("?X") + @lib.int(ev)
}

///|
/// [prlist_with_sep] on a raising printer.
fn[A] ctac_prlist_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise,
  l : @list.List[A],
) -> @lib.Pp raise {
  let docs = []
  for x in l {
    docs.push(pr(x))
  }
  @lib.prlist_with_sep(sep, x => x, @list.List(docs))
}

///|
/// [pr_ev evs ev]
fn ctac_pr_ev(evs : @engine.EvarMap, ev : Int32) -> @lib.Pp raise {
  let evi = match evs.find_undefined_opt(ev) {
    Some(evi) => evi
    None => raise @library.NotFound
  }
  let env = @engine.evar_filtered_env(@library.Global::env(), evi)
  @printing.pr_econstr_env(env, evs, @engine.evar_concl(evi))
}

///|
/// [pr_ev_with_id evs ev]
fn ctac_pr_ev_with_id(evs : @engine.EvarMap, ev : Int32) -> @lib.Pp raise {
  ctac_evar_print(ev) + @lib.str(" : ") + ctac_pr_ev(evs, ev)
}

// Typeclasses instance search tactic / eauto ------------------------------------

///|
/// [auto_core_unif_flags st allowed_evars]
fn ctac_auto_core_unif_flags(
  st : @kernel.TransparentState,
  allowed_evars : @pretyping.AllowedEvars,
) -> @pretyping.CoreUnifyFlags {
  {
    modulo_conv_on_closed_terms: Some(st),
    use_metas_eagerly_in_conv_on_closed_terms: true,
    use_evars_eagerly_in_conv_on_closed_terms: false,
    modulo_delta: st,
    modulo_delta_types: st,
    check_applied_meta_types: false,
    use_pattern_unification: true,
    use_meta_bound_pattern_unification: true,
    allowed_evars,
    restrict_conv_on_strict_subterms: false, // ?
    modulo_betaiota: true,
    modulo_eta: false,
  }
}

///|
/// [auto_unif_flags ?allowed_evars st]
fn ctac_auto_unif_flags(
  allowed_evars~ : @pretyping.AllowedEvars = @pretyping.AllowedEvars::all(),
  st : @kernel.TransparentState,
) -> @pretyping.UnificationFlags {
  let fl = ctac_auto_core_unif_flags(st, allowed_evars)
  {
    core_unify_flags: fl,
    merge_unify_flags: fl,
    subterm_unify_flags: fl,
    allow_K_in_toplevel_higher_order_unification: false,
    resolve_evars: false,
  }
}

///|
/// [e_give_exact flags h]
fn ctac_e_give_exact(
  flags : @pretyping.UnificationFlags,
  h : Hint,
) -> @engine.Tactic[Unit] {
  hint_res_pf(with_evars=false, with_classes=false, flags~, h)
}

///|
/// [unify_resolve ~with_evars flags h diff]
fn ctac_unify_resolve(
  with_evars~ : Bool,
  flags : @pretyping.UnificationFlags,
  h : Hint,
  diff : (Int32, @kernel.Constr)?,
) -> @engine.Tactic[Unit] {
  match diff {
    None => hint_res_pf(with_evars~, with_classes=false, flags~, h)
    Some((diff, ty)) => {
      guard hint_as_term(h).0 is None else {
        abort("Assert_failure: Class_tactics.unify_resolve")
      }
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (sigma, c) = fresh_hint(env, sigma, h)
        let clenv = @proofs.mk_clenv_from_n(env, sigma, diff, (c, ty))
        @proofs.res_pf(with_evars~, with_classes=false, flags~, clenv)
      })
    }
  }
}

///|
/// [with_prods nprods h f]: dealing with goals of the form A -> B and hints
/// of the form C -> A -> B.
fn ctac_with_prods(
  nprods : Int32,
  h : Hint,
  f : ((Int32, @kernel.Constr)?) -> @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  if ctac_get_typeclasses_limit_intros() {
    @engine.Goal::enter(gl => {
      if hint_as_term(h).0 is Some(_) || nprods == 0 {
        f(None)
      } else {
        let sigma = gl.sigma()
        let ty = @pretyping.get_type_of(gl.env(), sigma, hint_as_term(h).1)
        let diff = @engine.nb_prod(sigma, ty) - nprods
        if diff >= 0 {
          f(Some((diff, ty)))
        } else {
          tcl_zeromsg(@lib.str("Not enough premisses"))
        }
      }
    })
  } else {
    @engine.Goal::enter(_ => {
      if nprods == 0 {
        f(None)
      } else {
        tcl_zeromsg(@lib.str("Not enough premisses"))
      }
    })
  }
}

// Semantics of type class resolution lemma application:
//
// - Use unification to find a well-typed substitution. There might be evars
//   in the goal and the lemma. Evars in the goal can get refined.
// - Independent evars are turned into goals, whatever their kind is.
// - Dependent evars of the lemma corresponding to arguments which appear in
//   independent goals or the conclusion are turned into subgoals iff they
//   are of typeclass kind.
// - The remaining dependent evars not of typeclass type are shelved, and
//   resolution must fill them for it to succeed, otherwise we backtrack.

///|
/// [pr_gls sigma gls]
fn ctac_pr_gls(
  sigma : @engine.EvarMap,
  gls : @list.List[Int32],
) -> @lib.Pp raise {
  ctac_prlist_with_sep(
    @lib.spc,
    ev => @lib.int(ev) + @lib.spc() + ctac_pr_ev(sigma, ev),
    gls,
  )
}

///|
/// [shelve_dependencies gls]: ensure the dependent subgoals are shelved
/// after an apply/eapply.
fn ctac_shelve_dependencies(gls : @list.List[Int32]) -> @engine.Tactic[Unit] {
  if gls.is_empty() {
    @engine.tcl_unit(())
  } else {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      ctac_ppdebug(1, () => {
        @lib.str(" shelving dependent subgoals: ") + ctac_pr_gls(sigma, gls)
      })
      @engine.shelve_goals(gls)
    })
  }
}

///|
/// [hintmap_of env sigma hdc secvars concl db]
fn ctac_hintmap_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hdc : (@kernel.GlobRef, Array[@kernel.Constr])?,
  secvars : @kernel.Pred[String],
  concl : @kernel.Constr,
  db : HintDb,
) -> (@clib.NeList[ModeRestriction]?, @list.List[FullHint])? raise {
  match hdc {
    None => Some((None, db.map_none(secvars~)))
    Some(hdc) =>
      db.map_eauto_modes(approximate=true, env, sigma, secvars~, hdc, concl)
  }
}

///|
/// [hint_v]
priv struct CtacHintV {
  hint_tac : @engine.Tactic[Unit]
  hint_prio : Int32
  hint_extern : Bool
  hint_name : @kernel.GlobRef?
  hint_pp : () -> @lib.Pp raise
}

///|
/// A memoised thunk ([lazy e]).
fn[A] ctac_lazy(f : () -> A raise) -> () -> A raise {
  let cell : Ref[A?] = Ref(None)
  () => {
    match cell.val {
      Some(v) => v
      None => {
        let v = f()
        cell.val = Some(v)
        v
      }
    }
  }
}

///|
/// [Context.Named.equal (ERelevance.equal sigma) eq]
fn ctac_named_context_equal(
  sigma_r : @engine.EvarMap,
  eq : (@kernel.Constr, @kernel.Constr) -> Bool,
  l1 : @list.List[@kernel.NamedDecl],
  l2 : @list.List[@kernel.NamedDecl],
) -> Bool {
  fn decl_equal(d1 : @kernel.NamedDecl, d2 : @kernel.NamedDecl) -> Bool {
    match (d1, d2) {
      (NLocalAssum(id1, r1, t1), NLocalAssum(id2, r2, t2)) =>
        id1 == id2 && @engine.ERelevance::equal(sigma_r, r1, r2) && eq(t1, t2)
      (NLocalDef(id1, r1, b1, t1), NLocalDef(id2, r2, b2, t2)) =>
        id1 == id2 &&
        @engine.ERelevance::equal(sigma_r, r1, r2) &&
        eq(b1, b2) &&
        eq(t1, t2)
      _ => false
    }
  }

  let mut l1 = l1
  let mut l2 = l2
  while true {
    match (l1, l2) {
      (Empty, Empty) => return true
      (More(d1, tail=r1), More(d2, tail=r2)) => {
        if !decl_equal(d1, d2) {
          return false
        }
        l1 = r1
        l2 = r2
      }
      _ => return false
    }
  }
  false
}

///|
/// [List.stable_sort cmp l]
fn[A] ctac_stable_sort(
  cmp : (A, A) -> Int32,
  l : @list.List[A],
) -> @list.List[A] {
  let a = l.to_array()
  let n = a.length()
  if n < 2 {
    return l
  }
  let tmp = a.copy()
  let mut width = 1
  while width < n {
    let mut lo = 0
    while lo < n {
      let mid = if lo + width < n { lo + width } else { n }
      let hi = if lo + 2 * width < n { lo + 2 * width } else { n }
      let mut i = lo
      let mut j = mid
      let mut k = lo
      while i < mid || j < hi {
        if j >= hi || (i < mid && cmp(a[i], a[j]) <= 0) {
          tmp[k] = a[i]
          i += 1
        } else {
          tmp[k] = a[j]
          j += 1
        }
        k += 1
      }
      lo = hi
    }
    for x in 0..<n {
      a[x] = tmp[x]
    }
    width = width * 2
  }
  @list.List(a)
}

///|
/// [e_trivial_fail_db db_list local_db secvars]: hack to properly solve
/// dependent evars that are typeclasses.
fn ctac_e_trivial_fail_db(
  db_list : @list.List[HintDb],
  local_db : HintDb,
  secvars : @kernel.Pred[String],
) -> @engine.Tactic[Unit] {
  let trivial_fail = @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let d = match @engine.named_context(env) {
      Empty => abort("Assert_failure: Class_tactics.e_trivial_fail_db")
      More(d, ..) => d.id()
    }
    let hints = push_resolve_hyp(env, sigma, d, local_db)
    ctac_e_trivial_fail_db(db_list, hints, secvars)
  })
  let trivial_resolve = @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let tacs = ctac_e_trivial_resolve(
      db_list, local_db, secvars, env, sigma, concl,
    )
    tcl_first(tacs.map(h => h.hint_tac))
  })
  let tacl = @list.List([
    e_assumption(),
    tcl_then(intro(), trivial_fail),
    trivial_resolve,
  ])
  tcl_solve(tacl)
}

///|
/// [e_my_find_search db_list local_db secvars hdc complete env sigma concl0]
fn ctac_e_my_find_search(
  db_list : @list.List[HintDb],
  local_db : HintDb,
  secvars : @kernel.Pred[String],
  hdc : (@kernel.GlobRef, Array[@kernel.Constr])?,
  complete : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl0 : @kernel.Constr,
) -> (Bool, @list.List[CtacHintV])? raise {
  let (prods, concl) = @engine.decompose_prod_decls_e(sigma, concl0)
  let nprods = prods.length()
  let allowed_evars : @pretyping.AllowedEvars? = match hdc {
    Some((hd, _)) =>
      match @pretyping.class_info(env, hd) {
        Some(cl) if cl.cl_strict => {
          let undefined : Ref[@sorted_set.SortedSet[Int32]?] = Ref(None)
          let allowed = (evk : Int32) => {
            let u = match undefined.val {
              Some(u) => u
              None => {
                let u = @engine.undefined_evars_of_term(sigma, concl)
                undefined.val = Some(u)
                u
              }
            }
            !u.contains(evk)
          }
          Some(@pretyping.AllowedEvars::from_pred(allowed))
        }
        _ => None
      }
    _ => None
  }
  fn protect_frozen_evars(
    frozen_evars : @sorted_set.SortedSet[Int32],
    tac : @engine.Tactic[Unit],
  ) -> @engine.Tactic[Unit] {
    if frozen_evars.is_empty() {
      tac
    } else {
      @engine.tcl_bind(tac, _ => {
        @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
          if frozen_evars.all(ev => sigma.is_undefined(ev)) {
            @engine.tcl_unit(())
          } else {
            tcl_zeromsg(
              @lib.str("Hint Extern instantiated an evar frozen by Hint Mode ="),
            )
          }
        })
      })
    }
  }

  fn tac_of_hint(
    flags : @pretyping.UnificationFlags,
    frozen_evars : @sorted_set.SortedSet[Int32],
    h : FullHint,
  ) -> CtacHintV {
    let name = h.name()
    let tac = (ast : HintAst) => {
      match ast {
        Res_pf(h) => {
          let tac = ctac_with_prods(nprods, h, d => {
            ctac_unify_resolve(with_evars=false, flags, h, d)
          })
          @engine.tcl_bind(@engine.with_shelf(tac), r => {
            ctac_shelve_dependencies(r.0)
          })
        }
        ERes_pf(h) => {
          let tac = ctac_with_prods(nprods, h, d => {
            ctac_unify_resolve(with_evars=true, flags, h, d)
          })
          @engine.tcl_bind(@engine.with_shelf(tac), r => {
            ctac_shelve_dependencies(r.0)
          })
        }
        Give_exact(h) => ctac_e_give_exact(flags, h)
        Res_pf_THEN_trivial_fail(h) => {
          let fst = ctac_with_prods(nprods, h, d => {
            ctac_unify_resolve(with_evars=true, flags, h, d)
          })
          let snd = if complete {
            tcl_idtac()
          } else {
            ctac_e_trivial_fail_db(db_list, local_db, secvars)
          }
          tcl_then(fst, snd)
        }
        Unfold_nth(c) =>
          @engine.tcl_progress(
            unfold_in_concl(@list.List::singleton((AllOccurrences, c))),
          )
        Extern(p, tacast) =>
          protect_frozen_evars(frozen_evars, concl_pattern(concl0, p, tacast))
      }
    }
    let tac = h.run(tac)
    let tac = if complete { tcl_complete(tac) } else { tac }
    let extern_ = match h.repr() {
      Extern(_, _) => true
      _ => false
    }
    {
      hint_tac: tac,
      hint_prio: h.priority(),
      hint_extern: extern_,
      hint_name: name,
      hint_pp: ctac_lazy(() => h.print(env, sigma)),
    }
  }

  let hintl = []
  for db in db_list.prepend(local_db) {
    match ctac_hintmap_of(env, sigma, hdc, secvars, concl, db) {
      Some((modes, hints)) => hintl.push((db, modes, hints))
      None => ()
    }
  }
  // In case there is a mode mismatch in all the databases we get stuck.
  // Otherwise we consider the hints that match. Recall the local database
  // uses the union of all the modes in the other databases.
  if hintl.is_empty() {
    return None
  }
  let all = @pretyping.AllowedEvars::all()
  let modes_l : Array[@clib.NeList[ModeRestriction]?] = []
  let hintl_l : Array[@list.List[CtacHintV]] = []
  for entry in hintl {
    let (db, modes, tacs) = entry
    let allowed_evars : @clib.NeList[@pretyping.AllowedEvars] = match
      (allowed_evars, modes) {
      (_, None) =>
        @clib.NeList::singleton(
          match allowed_evars {
            Some(a) => a
            None => all
          },
        )
      // [allowed_evars] from [Strict Resolution] take precedence over the
      // (necessarily less restrictive) sets of allowed evars from
      // [Hint Mode =]
      (Some(allowed_evars), _) => @clib.NeList::singleton(allowed_evars)
      (None, Some(modes)) => modes.map(m => m.mode_match)
    }
    fn make_tac(
      allowed_evars : @pretyping.AllowedEvars,
      frozen_evars : @sorted_set.SortedSet[Int32],
      hint : FullHint,
    ) -> CtacHintV {
      let flags = ctac_auto_unif_flags(allowed_evars~, db.transparent_state())
      tac_of_hint(flags, frozen_evars, hint)
    }

    fn map_hint(hint : FullHint) -> @clib.NeList[CtacHintV] {
      match hint.repr() {
        // Extern tactics do not use the unification flags, but each
        // matching mode imposes its own frozen-evar postcondition.
        Extern(_, _) => {
          let frozen : @clib.NeList[@sorted_set.SortedSet[Int32]] = match
            modes {
            None => @clib.NeList::singleton(@sorted_set.SortedSet::empty())
            Some(modes) => modes.map(m => m.mode_frozen_evars)
          }
          frozen.map(f => make_tac(all, f, hint))
        }
        // Unfold hints do not instantiate evars, so mode alternatives would
        // produce identical tactics.
        Unfold_nth(_) =>
          @clib.NeList::singleton(
            make_tac(allowed_evars.head(), @sorted_set.SortedSet::empty(), hint),
          )
        _ =>
          allowed_evars.map(allowed_evars => {
            make_tac(allowed_evars, @sorted_set.SortedSet::empty(), hint)
          })
      }
    }

    modes_l.push(modes)
    hintl_l.push(tacs.flat_map(tac => map_hint(tac).to_list()))
  }
  let all_mode_match = modes_l.iter().all(m => m is Some(_))
  let hintl = if hintl_l.length() == 1 {
    // Optim: only sort if multiple hint sources were involved
    hintl_l[0]
  } else {
    let mut flat : @list.List[CtacHintV] = @list.List([])
    for i = hintl_l.length() - 1; i >= 0; i = i - 1 {
      flat = hintl_l[i].concat(flat)
    }
    ctac_stable_sort((h1, h2) => h1.hint_prio.compare(h2.hint_prio), flat)
  }
  Some((all_mode_match, hintl))
}

///|
/// [e_trivial_resolve db_list local_db secvars env sigma concl]
fn ctac_e_trivial_resolve(
  db_list : @list.List[HintDb],
  local_db : HintDb,
  secvars : @kernel.Pred[String],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> @list.List[CtacHintV] raise {
  let hd = Some(decompose_app_bound(env, sigma, concl)) catch { Bound => None }
  try {
    match
      ctac_e_my_find_search(
        db_list, local_db, secvars, hd, true, env, sigma, concl,
      ) {
      Some((_, l)) => l
      None => @list.List([])
    }
  } catch {
    @library.NotFound => @list.List([])
    e => raise e
  }
}

///|
/// [e_possible_resolve db_list local_db secvars env sigma concl]
fn ctac_e_possible_resolve(
  db_list : @list.List[HintDb],
  local_db : HintDb,
  secvars : @kernel.Pred[String],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> (Bool, @list.List[CtacHintV])? raise {
  let hd = Some(decompose_app_bound(env, sigma, concl)) catch { Bound => None }
  ctac_e_my_find_search(
    db_list, local_db, secvars, hd, false, env, sigma, concl,
  ) catch {
    @library.NotFound => Some((true, @list.List([])))
    e => raise e
  }
}

///|
/// [cut_of_hints h]
fn ctac_cut_of_hints(h : @list.List[HintDb]) -> HintsPath {
  h.fold(init=PathEmpty, (cut, db) => PathOr(db.cut(), cut))
}

///|
/// [pr_depth l]
fn ctac_pr_depth(l : @list.List[Int32]) -> @lib.Pp {
  fn fmt(elts : @list.List[Int32]) -> @list.List[String] {
    match elts {
      Empty => @list.List([])
      More(n, tail=Empty) => @list.List::singleton(n.to_string())
      More(n1, tail=More(n2, tail=rest)) =>
        fmt(rest).prepend(n1.to_string() + "." + n2.to_string())
    }
  }

  @lib.prlist_with_sep(() => @lib.str("-"), @lib.str, fmt(l.rev()))
}

///|
/// [is_Prop env sigma concl]
fn ctac_is_prop(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> Bool raise {
  let ty = @pretyping.get_type_of(env, sigma, concl)
  match @engine.kind(sigma, ty) {
    Sort(s) =>
      match @engine.ESorts::kind(sigma, s) {
        Prop => true
        _ => false
      }
    _ => false
  }
}

///|
/// [is_unique env sigma concl]
fn ctac_is_unique(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> Bool raise {
  let ((cl, _), _) = @pretyping.dest_class_app(env, sigma, concl) catch {
    e => if @lib.CErrors::noncritical(e) { return false } else { raise e }
  }
  cl.cl_unique
}

///|
/// [top_sort evm undefs]: sort the undefined variables from the
/// least-dependent to most dependent.
fn ctac_top_sort(
  evm : @engine.EvarMap,
  undefs : @sorted_set.SortedSet[Int32],
) -> @list.List[Int32] raise @library.NotFound {
  let l : Ref[@list.List[Int32]] = Ref(@list.List([]))
  let tosee = Ref(undefs)
  let cache = @engine.create_undefined_evars_cache()
  fn visit(ev : Int32, evi : @engine.EvarInfo) -> Unit raise @library.NotFound {
    let evs = @engine.filtered_undefined_evars_of_evar_info(cache~, evm, evi)
    tosee.val = tosee.val.remove(ev)
    for ev in evs {
      if tosee.val.contains(ev) {
        visit(ev, evm.find_undefined(ev))
      }
    }
    l.val = l.val.prepend(ev)
  }

  while !tosee.val.is_empty() {
    let ev = tosee.val.min()
    visit(ev, evm.find_undefined(ev))
  }
  l.val.rev()
}

///|
/// [evars_to_goals p evm]: we transform the evars that are concerned by
/// this resolution (according to predicate p) into goals. Invariant:
/// function p only manipulates and returns undefined evars.
fn ctac_evars_to_goals(
  p : (@engine.EvarMap, Int32) -> Bool raise,
  evm : @engine.EvarMap,
) -> (@sorted_set.SortedSet[Int32], @sorted_set.SortedSet[Int32])? raise {
  let mut goals = @sorted_set.SortedSet::empty()
  let mut nongoals = @sorted_set.SortedSet::empty()
  for ev in evm.get_typeclass_evars() {
    if p(evm, ev) {
      goals = goals.insert(ev)
    } else {
      nongoals = nongoals.insert(ev)
    }
  }
  if goals.is_empty() {
    None
  } else {
    Some((goals, nongoals))
  }
}

// Making local hints ------------------------------------------------------------

///|
/// [make_resolve_hyp env sigma st only_classes decl db]
fn ctac_make_resolve_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  _st : @kernel.TransparentState,
  only_classes : Bool,
  decl : @kernel.NamedDecl,
  db : HintDb,
) -> HintDb raise {
  let id = decl.id()
  let cty = decl.get_type()
  let is_class = {
    let (_, ar) = @engine.decompose_prod_decls_e(sigma, cty)
    match @engine.kind(sigma, @engine.decompose_app_e(sigma, ar).0) {
      Const(c, _) => @pretyping.is_class(env, ConstRef(c))
      Ind(i, _) => @pretyping.is_class(env, IndRef(i))
      _ => false
    }
  }
  let keep = !only_classes || is_class
  if keep {
    push_resolves(env, sigma, VarRef(id), db)
  } else {
    db
  }
}

///|
/// Section variable, reindex only if the type changed ([true] if it is not
/// a global section variable).
fn ctac_section_var_changed(
  sigma : @engine.EvarMap,
  hyp : @kernel.NamedDecl,
) -> Bool {
  let t = @library.Global::lookup_named(hyp.id()).get_type() catch {
    @library.NotFound => return true
  }
  !@engine.eq_constr_e(sigma, t, hyp.get_type())
}

///|
/// [make_hints env sigma (modes, st) only_classes]
fn ctac_make_hints(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mst : (HintModes, @kernel.TransparentState),
  only_classes : Bool,
) -> HintDb raise {
  let (modes, st) = mst
  let db = HintDb::empty(st, true).add_modes(modes)
  env.fold_named_context(
    (_, status, hyp, hints) => {
      let consider = !only_classes ||
        !(status is SecVar) ||
        ctac_section_var_changed(sigma, hyp)
      if consider {
        ctac_make_resolve_hyp(env, sigma, st, only_classes, hyp, hints)
      } else {
        hints
      }
    },
    init=db,
  )
}
