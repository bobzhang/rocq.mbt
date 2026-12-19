// Port of tactics/eauto.ml: the tactics [eassumption], [eexact], [eauto]
// (a search similar to [auto] but using [eapply], assumption and
// [e_give_exact], ordering the hints by cost) and [autounfold].
//
// Deviations:
// * Names. The tactic value [e_assumption] is the function
//   [e_assumption()]. The functions and types not exported by eauto.mli
//   carry the prefix [eauto_] / [Eauto]; the module [Search] is the set of
//   functions [eauto_search_*] and its [exception SearchFailure] is the
//   private suberror [EautoSearchFailure]; [exception UnknownDatabase] is
//   the [Err] result of [eauto_collect_unfolds]. The record types [cost],
//   [search_state] and [prev_search_state] are [EautoCost],
//   [EautoSearchState] and [EautoPrevSearchState]; the 4-tuples
//   [(isrec, mkdb, tac, pp)] of [Search.branching] are [EautoBranch]; the
//   local recursive [explore] / [explore_many] of [Search.search] are the
//   top-level [eauto_search_explore] / [eauto_search_explore_many].
// * [Pp.t Lazy.t] (the printed name of the tactic of a search step) is the
//   private [EautoLazyPp], a memoised thunk (a failure is not memoised, so
//   it is raised again at the next force, as OCaml's [Lazy.force]).
// * [List.sort] (stable merge sort) is [eauto_stable_sort].
// * Physical equality of named contexts ([hyps' == hyps]) is
//   [physical_equal].
// * [Exninfo.info] arguments are dropped.
// * [Not_found] caught around the hint lookup is [@library.NotFound];
//   [Not_found] of [Environ.named_body] (uncaught in OCaml) is raised as
//   [@library.NotFound].
// * [gen_eauto] and [autounfold] are [raise]: [Proofview.wrap_exceptions]
//   re-raises non-catchable errors, and [autounfold] raises the user error
//   about "at" clauses before building the tactic, as in OCaml.
// * [current_db_names ()] is sorted with OCaml's [String.compare]
//   ([@clib.CString::compare]) in [autounfold_tac].
// * The options [Debug Eauto] and [Info Eauto] are declared in [fn init].

///|
/// [eauto_unif_flags]
let eauto_unif_flags : @pretyping.UnificationFlags = auto_flags_of_state(
  @kernel.transparent_state_full,
)

///|
/// [e_give_exact ?flags c]
pub fn e_give_exact(
  flags~ : @pretyping.UnificationFlags = eauto_unif_flags,
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let (sigma, t1) = @pretyping.type_of(env, sigma, c)
    if @engine.occur_existential(sigma, t1) ||
      @engine.occur_existential(sigma, concl) {
      tcl_thenlist(
        @list.List([
          @engine.PvUnsafe::tcl_evars(sigma),
          @proofs.unify(flags~, cv_pb=CUMUL, t1),
          exact_no_check(c),
        ]),
      )
    } else {
      exact_check(c)
    }
  })
}

///|
/// [e_assumption]
pub fn e_assumption() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = gl.hyps()
    let sigma = gl.sigma()
    let concl = gl.concl()
    if hyps.is_empty() {
      tcl_zeromsg(@lib.str("No applicable tactic."))
    } else {
      let not_ground = @engine.occur_existential(sigma, concl)
      let map = (decl : @kernel.NamedDecl) => {
        let id = decl.id()
        let t = decl.get_type()
        if not_ground || @engine.occur_existential(sigma, t) {
          @engine.tcl_then(
            @proofs.unify(cv_pb=CUMUL, flags=eauto_unif_flags, t),
            exact_no_check(@engine.mk_var(id)),
          )
        } else {
          exact_check(@engine.mk_var(id))
        }
      }
      tcl_first(hyps.map(map))
    }
  })
}

// ---------------------------------------------------------------------------
// A tactic similar to Auto, but using EApply, Assumption and e_give_exact

///|
/// [unify_e_resolve flags h]
fn eauto_unify_e_resolve(
  flags : @pretyping.UnificationFlags,
  h : Hint,
) -> @engine.Tactic[Unit] {
  hint_res_pf(with_evars=true, with_classes=true, flags~, h)
}

///|
/// [cost]
priv struct EautoCost {
  cost_priority : Int32
  cost_subgoals : Int32
}

///|
/// [Pp.t Lazy.t]
priv struct EautoLazyPp {
  mut value : @lib.Pp?
  thunk : () -> @lib.Pp raise
}

///|
fn eauto_lazy(thunk : () -> @lib.Pp raise) -> EautoLazyPp {
  { value: None, thunk, }
}

///|
fn eauto_lazy_val(pp : @lib.Pp) -> EautoLazyPp {
  { value: Some(pp), thunk: () => pp, }
}

///|
fn eauto_force(l : EautoLazyPp) -> @lib.Pp raise {
  match l.value {
    Some(pp) => pp
    None => {
      let pp = (l.thunk)()
      l.value = Some(pp)
      pp
    }
  }
}

///|
/// [hintmap_of env sigma secvars concl]
fn eauto_hintmap_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  secvars : @kernel.Pred[String],
  concl : @kernel.Constr,
) -> (HintDb) -> @list.List[FullHint] raise {
  // Warning: for computation sharing, we need to return a closure
  let hdc = Some(decompose_app_bound(env, sigma, concl)) catch { Bound => None }
  match hdc {
    None => db => db.map_none(secvars~)
    Some(hdc) =>
      if @engine.occur_existential(sigma, concl) {
        db => {
          match db.map_eauto(env, sigma, secvars~, hdc, concl) {
            ModeMatch(_, l) => l
            ModeMismatch => @list.List([])
          }
        }
      } else {
        db => db.map_auto(env, sigma, secvars~, hdc, concl)
      }
    // FIXME: should be (Hint_db.map_eauto hdc concl db)
  }
}

///|
/// [e_exact flags h]
fn eauto_e_exact(
  _flags : @pretyping.UnificationFlags,
  h : Hint,
) -> @engine.Tactic[Unit] {
  // XXX: we never use the argument flags
  let flags = eauto_unif_flags
  hint_res_pf(with_evars=false, with_classes=false, flags~, h)
}

///|
/// [e_trivial_fail_db db_list local_db]
fn eauto_e_trivial_fail_db(
  db_list : @list.List[HintDb],
  local_db : HintDb,
) -> @engine.Tactic[Unit] {
  let next = @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let d = match @engine.named_context(env) {
      Empty => abort("Assert_failure: Eauto.e_trivial_fail_db")
      More(d, tail=_) => d.id()
    }
    let local_db = push_resolve_hyp(env, sigma, d, local_db)
    eauto_e_trivial_fail_db(db_list, local_db)
  })
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let secvars = compute_secvars(gl)
    let tacl = eauto_e_trivial_resolve(
        env, sigma, db_list, local_db, secvars, concl,
      )
      .prepend(tcl_then(intro(), next))
      .prepend(e_assumption())
    tcl_solve(tacl)
  })
}

///|
/// [e_my_find_search env sigma db_list local_db secvars concl]
fn eauto_e_my_find_search(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  db_list : @list.List[HintDb],
  local_db : HintDb,
  secvars : @kernel.Pred[String],
  concl : @kernel.Constr,
) -> @list.List[(@engine.Tactic[Unit], EautoCost, EautoLazyPp)] raise {
  let hint_of_db = eauto_hintmap_of(env, sigma, secvars, concl)
  let hintl = []
  for db in db_list.prepend(local_db) {
    let flags = auto_flags_of_state(db.transparent_state())
    for x in hint_of_db(db) {
      hintl.push((flags, x))
    }
  }
  let tac_of_hint = (sth : (@pretyping.UnificationFlags, FullHint)) => {
    let (st, h) = sth
    let priority = match h.repr() {
      Unfold_nth(_) => 1
      _ => h.priority()
    }
    let tac = (a : HintAst) => {
      match a {
        Res_pf(h) => unify_resolve(st, h)
        ERes_pf(h) => eauto_unify_e_resolve(st, h)
        Give_exact(h) => eauto_e_exact(st, h)
        Res_pf_THEN_trivial_fail(h) =>
          tcl_then(
            eauto_unify_e_resolve(st, h),
            eauto_e_trivial_fail_db(db_list, local_db),
          )
        Unfold_nth(c) =>
          reduce(
            Unfold(@list.List([(AllOccurrences, c)])),
            @pretyping.on_concl(),
          )
        Extern(pat, tacast) => concl_pattern(concl, pat, tacast)
      }
    }
    // We cannot determine statically the cost of subgoals of an Extern
    // hint, so approximate it by the hint's priority.
    let subgoals = match h.subgoals() {
      Some(subgoals) => subgoals
      None => priority
    }
    let b = { cost_priority: priority, cost_subgoals: subgoals, }
    let tac = h.run(tac)
    (tac, b, eauto_lazy(() => h.print(env, sigma)))
  }
  @list.List(hintl).map(tac_of_hint)
}

///|
/// [e_trivial_resolve env sigma db_list local_db secvars gl]
fn eauto_e_trivial_resolve(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  db_list : @list.List[HintDb],
  local_db : HintDb,
  secvars : @kernel.Pred[String],
  gl : @kernel.Constr,
) -> @list.List[@engine.Tactic[Unit]] raise {
  let filter = (x : (@engine.Tactic[Unit], EautoCost, EautoLazyPp)) => {
    let (tac, pr, _) = x
    if pr.cost_priority == 0 {
      Some(tac)
    } else {
      None
    }
  }
  eauto_e_my_find_search(env, sigma, db_list, local_db, secvars, gl).filter_map(
    filter,
  ) catch {
    @library.NotFound => @list.List([])
    e => raise e
  }
}

///|
/// [e_possible_resolve env sigma db_list local_db secvars gl]
fn eauto_e_possible_resolve(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  db_list : @list.List[HintDb],
  local_db : HintDb,
  secvars : @kernel.Pred[String],
  gl : @kernel.Constr,
) -> @list.List[(@engine.Tactic[Unit], EautoCost, EautoLazyPp)] raise {
  eauto_e_my_find_search(env, sigma, db_list, local_db, secvars, gl) catch {
    @library.NotFound => @list.List([])
    e => raise e
  }
}

///|
/// [search_state]
priv struct EautoSearchState {
  /// depth of search before failing
  depth : Int32
  tacres : @list.List[
    (@engine.GoalWithState, (@kernel.Env, @engine.EvarMap) -> HintDb raise),
  ]
  last_tactic : EautoLazyPp
  prev : EautoPrevSearchState
}

///|
/// [prev_search_state] (for info eauto)
priv enum EautoPrevSearchState {
  Unknown
  Init
  State(EautoSearchState)
}

// Tactics handling a list of goals.

///|
/// [Search.is_solved p]
fn eauto_search_is_solved(p : EautoCost) -> Bool {
  p.cost_subgoals == 0
}

///|
/// [Search.solve_order p1 p2]
fn eauto_search_solve_order(p1 : EautoCost, p2 : EautoCost) -> Int32 {
  match (eauto_search_is_solved(p1), eauto_search_is_solved(p2)) {
    (true, true) | (false, false) => 0
    (false, true) => 1
    (true, false) => -1 // solved comes first
  }
}

///|
/// [Search.compare]: ordering of states is lexicographic:
/// 1. tactics known to solve the goal
/// 2. priority
/// 3. number of generated goals.
fn eauto_search_compare(
  x1 : (@engine.Tactic[Unit], EautoCost, EautoLazyPp),
  x2 : (@engine.Tactic[Unit], EautoCost, EautoLazyPp),
) -> Int32 {
  let p1 = x1.1
  let p2 = x2.1
  let d = eauto_search_solve_order(p1, p2)
  let d1 = p1.cost_priority.compare(p2.cost_priority)
  if d != 0 {
    d
  } else if d1 != 0 {
    d1
  } else {
    p1.cost_subgoals.compare(p2.cost_subgoals)
  }
}

///|
/// [List.sort cmp l] (a stable merge sort in OCaml).
fn[A] eauto_stable_sort(
  cmp : (A, A) -> Int32,
  l : @list.List[A],
) -> @list.List[A] {
  fn merge_sort(a : Array[A]) -> Array[A] {
    let n = a.length()
    if n <= 1 {
      return a
    }
    let mid = n / 2
    let left = merge_sort(a[0:mid].to_owned())
    let right = merge_sort(a[mid:n].to_owned())
    let res = []
    let mut i = 0
    let mut j = 0
    while i < left.length() && j < right.length() {
      if cmp(left[i], right[j]) <= 0 {
        res.push(left[i])
        i += 1
      } else {
        res.push(right[j])
        j += 1
      }
    }
    while i < left.length() {
      res.push(left[i])
      i += 1
    }
    while j < right.length() {
      res.push(right[j])
      j += 1
    }
    res
  }

  @list.List(merge_sort(l.to_array()))
}

///|
/// A step of the search: [(isrec, mkdb, tac, pp)].
priv struct EautoBranch {
  isrec : Bool
  mkdb : (@kernel.Env, @engine.EvarMap) -> HintDb raise
  tac : @engine.Tactic[Unit]
  pp : EautoLazyPp
}

///|
/// [Search.branching db dblist local_lemmas]
fn eauto_search_branching(
  db : (@kernel.Env, @engine.EvarMap) -> HintDb raise,
  dblist : @list.List[HintDb],
  local_lemmas : @list.List[@kernel.GlobRef],
) -> @engine.Tactic[@list.List[EautoBranch]] {
  @engine.Goal::enter_one(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let hyps = @engine.named_context(env)
    let db = db(env, sigma)
    let secvars = secvars_of_hyps(env.env_named_context)
    let assumption_tacs = {
      // no goal can be generated
      let mkdb : (@kernel.Env, @engine.EvarMap) -> HintDb raise = (_, _) => {
        abort("Assert_failure: Eauto.Search.branching")
      }
      let map_assum = (id : String) => {
        isrec: false,
        mkdb,
        tac: e_give_exact(@engine.mk_var(id)),
        pp: eauto_lazy(() => @lib.str("exact") + @lib.spc() + @lib.str(id)),
      }
      @engine.ids_of_named_context(hyps).map(map_assum)
    }
    let intro_tac = {
      let mkdb = (env : @kernel.Env, sigma : @engine.EvarMap) => {
        let id = match @engine.named_context(env) {
          More(d, tail=_) => d.id()
          Empty => abort("Failure: hd")
        }
        push_resolve_hyp(env, sigma, id, db)
      }
      {
        isrec: false,
        mkdb,
        tac: intro(),
        pp: eauto_lazy_val(@lib.str("intro")),
      }
    }
    let rec_tacs = {
      let mkdb = (env : @kernel.Env, sigma : @engine.EvarMap) => {
        let hyps1 = @engine.named_context(env)
        if physical_equal(hyps1, hyps) {
          db
        } else {
          make_local_hint_db(
            env,
            sigma,
            ts=@kernel.transparent_state_full,
            true,
            local_lemmas,
          )
        }
      }
      let tacs = eauto_e_possible_resolve(
        env, sigma, dblist, db, secvars, concl,
      )
      let tacs = eauto_stable_sort(eauto_search_compare, tacs)
      let tacs = tacs.map(x => { isrec: true, mkdb, tac: x.0, pp: x.2, })
      @engine.tcl_unit(tacs)
    }
    @engine.tcl_bind(rec_tacs, rec_tacs => {
      @engine.tcl_unit(assumption_tacs.concat(rec_tacs.prepend(intro_tac)))
    })
  })
}

///|
/// [Search.msg_with_position p s]
fn eauto_search_msg_with_position(
  p : @list.List[Int32],
  s : EautoSearchState,
) -> Unit raise {
  match p {
    Empty => ()
    More(_, tail=_) => {
      let pp = @lib.hov(
        0,
        @lib.str(" depth=") +
        @lib.int(s.depth) +
        @lib.spc() +
        eauto_force(s.last_tactic),
      )
      fn pp_rec(l : @list.List[Int32]) -> @lib.Pp {
        match l {
          Empty => @lib.mt()
          More(i, tail=Empty) => @lib.int(i)
          More(i, tail=l) => pp_rec(l) + @lib.str(".") + @lib.int(i)
        }
      }

      @lib.Feedback::msg_debug(@lib.h(pp_rec(p)) + pp)
    }
  }
}

///|
/// [Search.push i p]
fn eauto_search_push(i : Int32, p : @list.List[Int32]) -> @list.List[Int32] {
  match p {
    Empty => @list.List([])
    More(_, tail=_) => p.prepend(i)
  }
}

///|
/// [exception SearchFailure]
priv suberror EautoSearchFailure

///|
/// [Search.is_failure]
fn eauto_search_is_failure(e : Error) -> Bool {
  e is EautoSearchFailure
}

///|
/// [explore p s] of [Search.search]
fn eauto_search_explore(
  dblist : @list.List[HintDb],
  local_lemmas : @list.List[@kernel.GlobRef],
  p : @list.List[Int32],
  s : EautoSearchState,
) -> @engine.Tactic[EautoSearchState] raise {
  eauto_search_msg_with_position(p, s)
  if s.depth == 0 {
    @engine.tcl_zero(EautoSearchFailure)
  } else {
    match s.tacres {
      Empty => @engine.tcl_unit(s)
      More((gl, db), tail=rest) =>
        @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
          match @engine.PvUnsafe::undefined(sigma, @list.List([gl])) {
            Empty =>
              eauto_search_explore(dblist, local_lemmas, p, {
                ..s,
                tacres: rest,
              })
            More(gl, tail=_) =>
              @engine.tcl_then(
                @engine.PvUnsafe::tcl_setgoals(@list.List([gl])),
                {
                  let ps : EautoPrevSearchState = match s.prev {
                    Unknown => Unknown
                    _ => State(s)
                  }
                  @engine.tcl_bind(
                    eauto_search_branching(db, dblist, local_lemmas),
                    tacs => {
                      let map = (b : EautoBranch) => {
                        @engine.tcl_bind(@engine.tcl_once(b.tac), _ => {
                          @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), lgls => {
                            @engine.tcl_bind(@engine.tcl_evarmap(), _sigma => {
                              let map = (gl : @engine.GoalWithState) => {
                                (gl, b.mkdb)
                              }
                              let depth = if b.isrec {
                                if lgls.is_empty() {
                                  s.depth
                                } else {
                                  s.depth - 1
                                }
                              } else {
                                s.depth
                              }
                              let lgls = lgls.map(map)
                              @engine.tcl_unit({
                                depth,
                                tacres: lgls.concat(rest),
                                last_tactic: b.pp,
                                prev: ps,
                              })
                            })
                          })
                        })
                      }
                      let tacs = tacs.map(map)
                      eauto_search_explore_many(
                        dblist, local_lemmas, 1, p, tacs,
                      )
                    },
                  )
                },
              )
          }
        })
    }
  }
}

///|
/// [explore_many i p l] of [Search.search]
fn eauto_search_explore_many(
  dblist : @list.List[HintDb],
  local_lemmas : @list.List[@kernel.GlobRef],
  i : Int32,
  p : @list.List[Int32],
  l : @list.List[@engine.Tactic[EautoSearchState]],
) -> @engine.Tactic[EautoSearchState] {
  match l {
    Empty => @engine.tcl_zero(EautoSearchFailure)
    More(tac, tail=l) =>
      @engine.tcl_orelse(
        @engine.tcl_bind(tac, s => {
          eauto_search_explore(dblist, local_lemmas, eauto_search_push(i, p), s)
        }),
        // discriminate between search failures and [tac] raising an error
        e => {
          eauto_search_explore_many(
            dblist,
            local_lemmas,
            if eauto_search_is_failure(e) {
              i + 1
            } else {
              i
            },
            p,
            l,
          )
        },
      )
  }
}

///|
/// [Search.search ?debug dblist local_lemmas s]
fn eauto_search_search(
  debug~ : Bool = false,
  dblist : @list.List[HintDb],
  local_lemmas : @list.List[@kernel.GlobRef],
  s : EautoSearchState,
) -> @engine.Tactic[EautoSearchState] raise {
  let pos = if debug { @list.List([1]) } else { @list.List([]) }
  eauto_search_explore(dblist, local_lemmas, pos, s)
}

// Utilities for debug eauto / info eauto

///|
let eauto_global_debug_eauto : Ref[Bool] = Ref(false)

///|
let eauto_global_info_eauto : Ref[Bool] = Ref(false)

///|
fn init_eauto() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Debug", "Eauto"],
    optread: () => eauto_global_debug_eauto.val,
    optwrite: b => eauto_global_debug_eauto.val = b,
  }) catch {
    e =>
      abort(
        "Eauto: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Info", "Eauto"],
    optread: () => eauto_global_info_eauto.val,
    optwrite: b => eauto_global_info_eauto.val = b,
  }) catch {
    e =>
      abort(
        "Eauto: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [mk_eauto_dbg d]
fn eauto_mk_eauto_dbg(d : HintsDebug) -> HintsDebug {
  if d == Debug || eauto_global_debug_eauto.val {
    Debug
  } else if d == Info || eauto_global_info_eauto.val {
    Info
  } else {
    Off
  }
}

///|
/// [pr_info_nop]
fn eauto_pr_info_nop(d : HintsDebug) -> Unit {
  match d {
    Info => @lib.Feedback::msg_notice(@lib.str("idtac."))
    _ => ()
  }
}

///|
/// [pr_dbg_header]
fn eauto_pr_dbg_header(d : HintsDebug) -> Unit {
  match d {
    Off => ()
    Debug => @lib.Feedback::msg_notice(@lib.str("(* debug eauto: *)"))
    Info => @lib.Feedback::msg_notice(@lib.str("(* info eauto: *)"))
  }
}

///|
/// [pr_info dbg s]
fn eauto_pr_info(dbg : HintsDebug, s : EautoSearchState) -> Unit raise {
  if dbg != Info {
    ()
  } else {
    fn loop_(s : EautoSearchState) -> Int32 raise {
      match s.prev {
        Unknown | Init => s.depth
        State(sp) => {
          let mindepth = loop_(sp)
          let indent = String::make(mindepth - sp.depth, ' ')
          @lib.Feedback::msg_notice(
            @lib.str(indent) + eauto_force(s.last_tactic) + @lib.str("."),
          )
          mindepth
        }
      }
    }

    ignore(loop_(s))
  }
}

// Eauto main code

///|
/// [make_initial_state evk dbg n localdb]
fn eauto_make_initial_state(
  evk : @engine.GoalWithState,
  dbg : HintsDebug,
  n : Int32,
  localdb : (@kernel.Env, @engine.EvarMap) -> HintDb raise,
) -> EautoSearchState {
  {
    depth: n,
    tacres: @list.List([(evk, localdb)]),
    last_tactic: eauto_lazy_val(@lib.mt()),
    prev: if dbg == Info {
      Init
    } else {
      Unknown
    },
  }
}

///|
/// [e_search_auto ?debug ?depth lems db_list]
fn eauto_e_search_auto(
  debug~ : HintsDebug = Off,
  depth? : Int32,
  lems : @list.List[@proofs.DelayedOpenConstr],
  db_list : @list.List[HintDb],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let p = match depth {
      None => default_search_depth
      Some(p) => p
    }
    let lems = get_reference_hints(env, sigma, lems)
    let local_db = (env : @kernel.Env, sigma : @engine.EvarMap) => {
      make_local_hint_db(
        env,
        sigma,
        ts=@kernel.transparent_state_full,
        true,
        lems,
      )
    }
    let d = eauto_mk_eauto_dbg(debug)
    let debug = match d {
      Debug => true
      Info | Off => false
    }
    let tac = (s : EautoSearchState) => {
      eauto_search_search(debug~, db_list, lems, s)
    }
    eauto_pr_dbg_header(d)
    @engine.tcl_orelse(
      {
        let evk = @engine.goal_with_state(gl.goal(), gl.state())
        @engine.tcl_bind(tac(eauto_make_initial_state(evk, d, p, local_db)), s => {
          eauto_pr_info(d, s)
          if !s.tacres.is_empty() {
            abort("Assert_failure: Eauto.e_search_auto")
          }
          @engine.PvUnsafe::tcl_setgoals(@list.List([]))
        })
      },
      e => {
        match e {
          EautoSearchFailure => {
            eauto_pr_info_nop(d)
            @engine.tcl_unit(())
          }
          e => @engine.tcl_zero(e)
        }
      },
    )
  })
}

///|
/// [eauto_with_bases ?debug ?depth lems db_list]
pub fn eauto_with_bases(
  debug? : HintsDebug,
  depth? : Int32,
  lems : @list.List[@proofs.DelayedOpenConstr],
  db_list : @list.List[HintDb],
) -> @engine.Tactic[Unit] {
  eauto_e_search_auto(debug?, depth?, lems, db_list)
}

///|
/// [gen_eauto ?debug ?depth lems dbs]
pub fn gen_eauto(
  debug? : HintsDebug,
  depth? : Int32,
  lems : @list.List[@proofs.DelayedOpenConstr],
  dbs : @list.List[String]?,
) -> @engine.Tactic[Unit] raise {
  @engine.wrap_exceptions(() => {
    let dbs = match dbs {
      None => current_pure_db()
      Some(dbs) => make_db_list(dbs)
    }
    eauto_with_bases(debug?, depth?, lems, dbs)
  })
}

///|
/// [autounfolds ids csts prjs gl cls]
fn eauto_autounfolds(
  ids : @list.List[String],
  csts : @list.List[@kernel.Constant],
  prjs : @list.List[@kernel.ProjRepr],
  gl : @engine.Goal,
  cls : @pretyping.GoalLocation,
) -> @engine.Tactic[Unit] raise {
  let hyps = @proofs.pf_ids_of_hyps(gl)
  let env = gl.env()
  let sigma = gl.sigma()
  let ids = {
    let res = []
    for id in ids {
      if hyps.contains(id) &&
        @pretyping.is_evaluable(env, sigma, EvalVarRef(id)) {
        res.push(id)
      }
    }
    @list.List(res)
  }
  let csts = {
    let res = []
    for cst in csts {
      if @pretyping.is_evaluable(env, sigma, EvalConstRef(cst)) {
        res.push(cst)
      }
    }
    @list.List(res)
  }
  let prjs = {
    let res = []
    for p in prjs {
      if @pretyping.is_evaluable(env, sigma, EvalProjectionRef(p)) {
        res.push(p)
      }
    }
    @list.List(res)
  }
  let flags = {
    let flags = @kernel.red_all.add_transparent(@kernel.transparent_state_empty)
    let flags = ids.fold(init=flags, (flags, id) => flags.add(VAR(id)))
    let flags = csts.fold(init=flags, (flags, cst) => flags.add(CONST(cst)))
    prjs.fold(init=flags, (flags, p) => flags.add(PROJ(p)))
  }
  reduct_option(
    check=false,
    (
      (env, sigma, c) => @pretyping.clos_norm_flags(flags, env, sigma, c),
      DEFAULTcast,
    ),
    cls,
  )
}

///|
/// The fold of [autounfold] over the databases; [Err(dbname)] is
/// [exception UnknownDatabase dbname].
fn eauto_collect_unfolds(
  db : @list.List[String],
) -> Result[
  (
    @list.List[String],
    @list.List[@kernel.Constant],
    @list.List[@kernel.ProjRepr],
  ),
  String,
] {
  let mut ids : @list.List[String] = @list.List([])
  let mut csts : @list.List[@kernel.Constant] = @list.List([])
  let mut prjs : @list.List[@kernel.ProjRepr] = @list.List([])
  for dbname in db {
    let hdb = searchtable_map(dbname) catch {
      @library.NotFound => return Err(dbname)
    }
    let (db_ids, db_csts, db_prjs) = hdb.unfolds()
    ids = db_ids.fold(init=ids, (acc, x) => acc.prepend(x))
    csts = db_csts.fold(init=csts, (acc, x) => acc.prepend(x))
    prjs = db_prjs.fold(init=prjs, (acc, x) => acc.prepend(x))
  }
  Ok((ids, csts, prjs))
}

///|
/// [autounfold db cls]
pub fn autounfold(
  db : @list.List[String],
  cls : @pretyping.Clause,
) -> @engine.Tactic[Unit] raise {
  if !@pretyping.clause_with_generic_occurrences(cls) {
    @lib.user_err(@lib.str("\"at\" clause not supported."))
  }
  let res = eauto_collect_unfolds(db)
  match res {
    Ok((ids, csts, prjs)) =>
      @engine.Goal::enter(gl => {
        let cls = @pretyping.concrete_clause_of(
          () => @proofs.pf_ids_of_hyps(gl),
          cls,
        )
        let tac = (cl : @pretyping.GoalLocation) => {
          eauto_autounfolds(ids, csts, prjs, gl, cl)
        }
        tcl_map(
          (a : @pretyping.ClauseAtom) => {
            match a {
              OnHyp(id, _, where_) => tac(Some((id, where_)))
              OnConcl(_) => tac(None)
            }
          },
          cls,
        )
      })
    Err(dbname) => tcl_zeromsg(@lib.str("Unknown database ") + @lib.str(dbname))
  }
}

///|
/// [autounfold_tac db cls]
pub fn autounfold_tac(
  db : @list.List[String]?,
  cls : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_unit(()), _ => {
    let dbs = match db {
      None => {
        let a = current_db_names().to_array()
        a.sort_by((x, y) => @clib.CString::compare(x, y))
        @list.List(a)
      }
      Some(Empty) => @list.List(["core"])
      Some(l) => l
    }
    autounfold(dbs, cls)
  })
}

///|
/// [transparent_constant env csts prjs c]
fn eauto_transparent_constant(
  _env : @kernel.Env,
  csts : @sorted_set.SortedSet[@kernel.Constant],
  prjs : @sorted_set.SortedSet[@kernel.ProjRepr],
  c : @kernel.Constant,
) -> Bool {
  match @pretyping.PrimitiveProjections::find_opt(c) {
    None => csts.contains(c.canonize())
    Some(p) => prjs.contains(p.canonize())
  }
}

///|
/// [unfold_head env sigma (ids, csts, prjs) c]
fn eauto_unfold_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  st : (
    @sorted_set.SortedSet[String],
    @sorted_set.SortedSet[@kernel.Constant],
    @sorted_set.SortedSet[@kernel.ProjRepr],
  ),
  c : @kernel.Constr,
) -> (Bool, @kernel.Constr) raise {
  // TODO use prjs
  let (ids, csts, prjs) = st
  fn aux(c : @kernel.Constr) -> (Bool, @kernel.Constr) raise {
    match @engine.kind(sigma, c) {
      Var(id) if ids.contains(id) =>
        match env.lookup_named(id) {
          None => raise @library.NotFound
          Some(d) =>
            match d.get_value() {
              Some(b) => (true, @engine.of_constr(b))
              None => (false, c)
            }
        }
      Const(cst, u) if eauto_transparent_constant(env, csts, prjs, cst) => {
        let u = @engine.EInstance::kind(sigma, u)
        (true, @engine.of_constr(env.constant_value_in(cst, u)))
      }
      App(f, args) =>
        match aux(f) {
          (true, f1) =>
            (
              true,
              @pretyping.whd_betaiota(env, sigma, @engine.mk_app_e(f1, args)),
            )
          (false, _) => {
            let mut done_ = false
            let acc = []
            for arg in args {
              if done_ {
                acc.push(arg)
              } else {
                match aux(arg) {
                  (true, arg1) => {
                    done_ = true
                    acc.push(arg1)
                  }
                  (false, _) => acc.push(arg)
                }
              }
            }
            if done_ {
              (true, @engine.mk_app_e(f, acc))
            } else {
              (false, c)
            }
          }
        }
      _ => {
        let done_ = Ref(false)
        let c1 = @engine.map_e(
          sigma,
          c => {
            if done_.val {
              c
            } else {
              let (x, c1) = aux(c)
              done_.val = x
              c1
            }
          },
          c,
        )
        (done_.val, c1)
      }
    }
  }

  aux(c)
}

///|
/// [autounfold_one db cl]
pub fn autounfold_one(
  db : @list.List[String],
  cl : @pretyping.HypLocation?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let mut i : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
    let mut c : @sorted_set.SortedSet[@kernel.Constant] = @sorted_set.SortedSet::empty()
    let mut p : @sorted_set.SortedSet[@kernel.ProjRepr] = @sorted_set.SortedSet::empty()
    for dbname in db {
      let hdb = searchtable_map(dbname) catch {
        @library.NotFound =>
          @lib.user_err(
            @lib.str("Unknown database ") + @lib.str(dbname) + @lib.str("."),
          )
      }
      let (ids, csts, prjs) = hdb.unfolds()
      i = ids.union(i)
      c = csts.union(c)
      p = prjs.union(p)
    }
    let st = (i, c, p)
    let (did, c1) = eauto_unfold_head(
      env,
      sigma,
      st,
      match cl {
        Some((id, _)) => @proofs.pf_get_hyp_typ(id, gl)
        None => concl
      },
    )
    if did {
      match cl {
        Some(hyp) => change_in_hyp(check=true, None, make_change_arg(c1), hyp)
        None => convert_concl(cast=false, check=false, c1, DEFAULTcast)
      }
    } else {
      tcl_fail(@lib.str("Nothing to unfold"))
    }
  })
}
