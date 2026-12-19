// Port of engine/proofview.ml: the basic mechanism of proofs. The
// [Proofview] type is the state which tactics manipulate (a global state
// for existential variables, together with the list of goals), and
// [Tactic[A]] is the type of tactics modifying the proof state and
// returning a value of type [A].
//
// Notes on the port (see also logic_monad.mbt for the monad encoding):
// - OCaml [tclFOO] combinators are named [tcl_foo] ([tclUNIT] is
//   [tcl_unit], [tclDISPATCHL] is [tcl_dispatchl], [tclProofInfo] is
//   [tcl_proof_info], ...). Tactic values ([shelve], [give_up], ...) are
//   functions of no argument.
// - [Proofview.init] / [Proofview.return] are [proofview_init] /
//   [proofview_return] ([init] and [return] are reserved in MoonBit).
// - [Proofview.Unsafe], [Proofview.UnsafeRepr], [Proofview.Trace] are the
//   namespaces [PvUnsafe], [PvUnsafeRepr], [PvTrace] ([Unsafe] and [Trace]
//   are taken by EConstr.Unsafe and Proofview_monad.Trace).
// - [Proofview.Monad] / [Proof.List] are the functions [tac_list_*].
// - [Notations]: [>>=] and [<*>] are [tcl_bind] and [tcl_then]; [<+>] is
//   [tcl_plus].
// - [Exninfo.info] arguments are dropped ([tcl_zero] takes the error only).
// - [tcl_zero] on a critical error aborts (OCaml raises an anomaly).
// - [tclTIMEOUT] / [tclTIMEOUTF] interrupt the tactic only at the
//   interruption points of [Control.check_for_interrupt] (see
//   src/lib/control.mbt); [tclALLOCLIMIT] cannot interrupt it (see
//   [NonLogical::alloc_limit]).
// - [tclTIME] measures wall-clock time with [@env.now()] (milliseconds).
// - Lists of goals / tactics are [@list.List]s.

///|
/// Proofview.tactic
pub type Tactic[A] = Proof[A]

///|
/// Proofview.entry: evar environment, proofs (under construction) and
/// statements being proved.
pub type Entry = @list.List[
  (@kernel.NamedContextVal, @kernel.Constr, @kernel.Constr),
]

///|
/// Proofview.proofview: the list of focused goals together with the
/// [evar_map] context.
pub fn proofview(p : Proofview) -> (@list.List[Int32], EvarMap) {
  (p.comb.map(drop_state), p.solution)
}

///|
/// Proofview.compact
pub fn compact(el : Entry, pv : Proofview) -> (Entry, Proofview) {
  let solution = pv.solution
  let nf = (c : @kernel.Constr) => nf_evar(solution, c)
  let nf0 = (c : @kernel.Constr) => {
    to_constr(abort_on_undefined_evars=false, solution, c)
  }
  let nf_hyps = (hyps : @kernel.NamedContextVal) => {
    hyps.map((status, d) => (status, d.map(nf0)))
  }
  let size = solution.fold((_, _, i) => i + 1, 0)
  let new_el = el.map(e => (nf_hyps(e.0), nf(e.1), nf(e.2)))
  let pruned_solution = solution.drop_all_defined()
  let new_solution = pruned_solution.raw_map_undefined((_, ei) => {
    map_evar_info(nf, ei)
  })
  let new_size = new_solution.fold((_, _, i) => i + 1, 0)
  @lib.Feedback::msg_info(@lib.str("Evars: \{size} -> \{new_size}\n"))
  (new_el, { ..pv, solution: new_solution, })
}

// Starting and querying a proof view -------------------------------------------------

///|
/// Proofview.telescope
pub(all) enum Telescope {
  TNil(EvarMap)
  TCons(
    @kernel.Env,
    EvarMap,
    @kernel.Constr,
    (EvarMap, @kernel.Constr) -> Telescope,
  )
}

///|
fn map_telescope_evd(f : (EvarMap) -> EvarMap, t : Telescope) -> Telescope {
  match t {
    TNil(sigma) => TNil(f(sigma))
    TCons(env, sigma, ty, g) => TCons(env, f(sigma), ty, g)
  }
}

///|
/// Proofview.dependent_init
pub fn dependent_init(
  t : Telescope,
) -> (Entry, Proofview) raise @library.NotFound {
  // Goals don't have a source location.
  let src : (@lib.Loc?, EvarKind) = (None, GoalEvar)
  fn aux(t : Telescope) -> (Entry, Proofview) raise @library.NotFound {
    match t {
      TNil(sigma) =>
        (@list.List([]), { solution: sigma, comb: @list.List([]), })
      TCons(env, sigma, typ, t) => {
        let (sigma, econstr) = new_evar(
          env,
          sigma,
          src~,
          typeclass_candidate=false,
          typ,
        )
        let gl = match kind(sigma, econstr) {
          Evar(gl, _) => gl
          _ => abort("dependent_init: not an evar")
        }
        let (ret, pv) = aux(t(sigma, econstr))
        let entry = ret.prepend((env.named_context_val(), econstr, typ))
        (
          entry,
          {
            solution: pv.solution,
            comb: pv.comb.prepend(with_empty_state(gl)),
          },
        )
      }
    }
  }

  let t = map_telescope_evd(s => s.push_future_goals(), t)
  let (entry, v) = aux(t)
  // The created goals are not to be shelved.
  let (_goals, solution) = v.solution.pop_future_goals()
  (entry, { ..v, solution, })
}

///|
/// Proofview.init: a proofview whose goals are the given types in their
/// environments.
pub fn proofview_init(
  sigma : EvarMap,
  l : @list.List[(@kernel.Env, @kernel.Constr)],
) -> (Entry, Proofview) raise @library.NotFound {
  fn aux(
    sigma : EvarMap,
    l : @list.List[(@kernel.Env, @kernel.Constr)],
  ) -> Telescope {
    match l {
      Empty => TNil(sigma)
      More((env, g), tail=l) =>
        TCons(env, sigma, g, (sigma, _) => aux(sigma, l))
    }
  }

  dependent_init(aux(sigma, l))
}

///|
/// Proofview.initial_goals
pub fn initial_goals(initial : Entry) -> Entry {
  initial
}

///|
/// Proofview.finished
pub fn finished(pv : Proofview) -> Bool {
  pv.comb.is_empty()
}

///|
/// Proofview.return
pub fn proofview_return(pv : Proofview) -> EvarMap {
  pv.solution
}

///|
fn return_constr(pv : Proofview, c : @kernel.Constr) -> @kernel.Constr {
  nf_evar(pv.solution, c)
}

///|
/// Proofview.partial_proof
pub fn partial_proof(
  entry : Entry,
  pv : Proofview,
) -> @list.List[@kernel.Constr] {
  entry.map(e => return_constr(pv, e.1))
}

// Normalizing evars ------------------------------------------------------------------

///|
fn cleared_alias(evd : EvarMap, g : GoalWithState) -> GoalWithState? {
  let evk = drop_state(g)
  let state = get_state(g)
  match advance(evd, evk) {
    Some(g) => Some(goal_with_state(g, state))
    None => None
  }
}

///|
/// [undefined_evars defs l] is the list of goals in [l] which are still
/// unsolved (after advancing cleared goals). Note that order matters.
fn undefined_evars(defs : EvarMap, l : @list.List[Int32]) -> @list.List[Int32] {
  let arr = l.to_array()
  let mut seen : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  let mut ans : @list.List[Int32] = @list.List([])
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    match advance(defs, arr[i]) {
      None => ()
      Some(evk) =>
        if !seen.contains(evk) {
          seen = seen.insert(evk)
          ans = ans.prepend(evk)
        }
    }
  }
  ans
}

///|
fn undefined(
  defs : EvarMap,
  l : @list.List[GoalWithState],
) -> @list.List[GoalWithState] {
  let arr = l.to_array()
  let mut seen : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  let mut ans : @list.List[GoalWithState] = @list.List([])
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    match cleared_alias(defs, arr[i]) {
      None => ()
      Some(gl) => {
        let evk = drop_state(gl)
        if !seen.contains(evk) {
          seen = seen.insert(evk)
          ans = ans.prepend(gl)
        }
      }
    }
  }
  ans
}

// Focusing commands ------------------------------------------------------------------

///|
/// CList.IndexOutOfRange
pub(all) suberror IndexOutOfRange

///|
/// Proofview.focus_context: the part of the proof view removed by a
/// focusing action (goals before, in reverse order, and goals after).
pub type FocusContext = (@list.List[GoalWithState], @list.List[GoalWithState])

///|
/// Proofview.focus_context: a stylised view of a focus context.
pub fn focus_context(
  sigma : EvarMap,
  fc : FocusContext,
) -> (@list.List[Int32], @list.List[Int32]) {
  (
    undefined_evars(sigma, fc.0.map(drop_state)),
    undefined_evars(sigma, fc.1.map(drop_state)),
  )
}

///|
/// CList.goto: [(rev prefix, rest)] where [prefix] has length [n].
fn[A] list_goto(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise IndexOutOfRange {
  if n < 0 {
    raise IndexOutOfRange
  }
  let mut left : @list.List[A] = @list.List([])
  let mut right = l
  for _ in 0..<n {
    match right {
      Empty => raise IndexOutOfRange
      More(x, tail=r) => {
        left = left.prepend(x)
        right = r
      }
    }
  }
  (left, right)
}

///|
fn[A] list_chop(
  n : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise IndexOutOfRange {
  let (rev_left, right) = list_goto(n, l)
  (rev_left.rev(), right)
}

///|
fn focus_sublist(
  i : Int32,
  j : Int32,
  l : @list.List[GoalWithState],
) -> (@list.List[GoalWithState], FocusContext) raise IndexOutOfRange {
  let (left, sub_right) = list_goto(i - 1, l)
  let (sub, right) = list_chop(j - i + 1, sub_right)
  (sub, (left, right))
}

///|
fn unfocus_sublist(
  fc : FocusContext,
  s : @list.List[GoalWithState],
) -> @list.List[GoalWithState] {
  fc.0.rev_concat(s.concat(fc.1))
}

///|
/// Proofview.focus: focuses on the goals from index [i] to index [j]
/// (inclusive, goals are indexed from 1).
pub fn focus(
  i : Int32,
  j : Int32,
  sp : Proofview,
) -> (Proofview, FocusContext) raise IndexOutOfRange {
  let (new_comb, ctx) = focus_sublist(i, j, sp.comb)
  ({ ..sp, comb: new_comb, }, ctx)
}

///|
/// [(ev, Some(n))] if [n] is the index of the evar [ev] named [id] in the
/// focused goals, [(ev, None)] if [ev] is shelved.
fn find_evar_in_pv(
  id : @library.Qualid,
  pv : Proofview,
) -> (Int32, Int32?) raise {
  let ev = match pv.solution.evar_key(id) {
    Some(ev) => ev
    None => raise @library.NotFound
  }
  let mut i = 1
  for g in pv.comb {
    if drop_state(g) == ev {
      return (ev, Some(i))
    }
    i = i + 1
  }
  (ev, None)
}

///|
/// Proofview.unfocus
pub fn unfocus(fc : FocusContext, sp : Proofview) -> Proofview {
  { ..sp, comb: undefined(sp.solution, unfocus_sublist(fc, sp.comb)), }
}

// The tactic monad --------------------------------------------------------------------

///|
/// Proofview.apply: applies a tactic to the current proofview.
pub fn[A] apply(
  name~ : String,
  poly~ : PolyFlags,
  env : @kernel.Env,
  t : Tactic[A],
  sp : Proofview,
) -> (A, Proofview, @kernel.Env, Bool, InfoTree) raise {
  let r = logical_run(p_param, t, { trace: false, name, poly, }, (sp, env)) catch {
    Exception(e) => raise e
    e => raise e
  }
  match r {
    // [Exninfo.iraise (TacticFailure e, info)]: the info of the failure is
    // the info of [e], hence its location
    Nil(e) =>
      match @lib.Loc::get_loc(e) {
        Some(loc) => raise @lib.LocatedError(loc, TacticFailure(e))
        None => raise TacticFailure(e)
      }
    Cons((r, (state, env), status, info), _) =>
      (r, state, env, status, Trace::to_tree(info))
  }
}

// Monadic primitives ----------------------------------------------------------------

///|
/// Proofview.tclUNIT
pub fn[A] tcl_unit(x : A) -> Tactic[A] {
  BackState::return_(x)
}

///|
/// Proofview.tclBIND
pub fn[A, B] tcl_bind(t : Tactic[A], f : (A) -> Tactic[B] raise) -> Tactic[B] {
  BackState::bind(t, f)
}

///|
/// Proofview.tclTHEN: the ";" of Ltac.
pub fn[A] tcl_then(t1 : Tactic[Unit], t2 : Tactic[A]) -> Tactic[A] {
  BackState::seq(t1, t2)
}

///|
/// Proofview.tclIGNORE
pub fn[A] tcl_ignore(t : Tactic[A]) -> Tactic[Unit] {
  BackState::ignore(t)
}

///|
/// Proofview.Monad.map
pub fn[A, B] tcl_map(f : (A) -> B raise, t : Tactic[A]) -> Tactic[B] {
  BackState::map(f, t)
}

///|
/// Proofview.Monad.List.fold_left
pub fn[A, B] tac_list_fold_left(
  f : (B, A) -> Tactic[B],
  x : B,
  l : @list.List[A],
) -> Tactic[B] {
  match l {
    Empty => tcl_unit(x)
    More(a, tail=l) => tcl_bind(f(x, a), x2 => tac_list_fold_left(f, x2, l))
  }
}

///|
/// Proofview.Monad.List.fold_left2: [err] if the lists have different
/// lengths.
pub fn[A, B, C] tac_list_fold_left2(
  err : Tactic[C],
  f : (C, A, B) -> Tactic[C],
  x : C,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Tactic[C] {
  match (l1, l2) {
    // unrolled by two, as Monad.List.fold_left2: a size mismatch is
    // detected before running any tactic when min length is odd
    (Empty, Empty) => tcl_unit(x)
    (More(a, tail=Empty), More(b, tail=Empty)) => f(x, a, b)
    (More(a1, tail=More(a2, tail=l1)), More(b1, tail=More(b2, tail=l2))) =>
      tcl_bind(f(x, a1, b1), x2 => {
        tcl_bind(f(x2, a2, b2), x3 => tac_list_fold_left2(err, f, x3, l1, l2))
      })
    _ => err
  }
}

///|
/// Proofview.Monad.List.map
pub fn[A, B] tac_list_map(
  f : (A) -> Tactic[B],
  l : @list.List[A],
) -> Tactic[@list.List[B]] {
  match l {
    Empty => tcl_unit(@list.List([]))
    More(a, tail=l) =>
      tcl_bind(f(a), x => {
        tcl_map((r : @list.List[B]) => r.prepend(x), tac_list_map(f, l))
      })
  }
}

///|
/// Proofview.Monad.List.iter
pub fn[A] tac_list_iter(
  f : (A) -> Tactic[Unit],
  l : @list.List[A],
) -> Tactic[Unit] {
  match l {
    Empty => tcl_unit(())
    More(a, tail=l) => tcl_then(f(a), tac_list_iter(f, l))
  }
}

// Failure and backtracking -----------------------------------------------------------

///|
/// Proofview.tclZERO: fails with [e] (no success).
pub fn[A] tcl_zero(e : Error) -> Tactic[A] {
  if !@lib.CErrors::noncritical(e) {
    abort(
      "Anomaly: tclZERO receiving critical error: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
  }
  BackState::zero(e)
}

///|
/// Proofview.tclOR: inserts a backtracking point.
pub fn[A] tcl_or(t1 : Tactic[A], t2 : (Error) -> Tactic[A] raise) -> Tactic[A] {
  BackState::plus(t1, t2)
}

///|
/// Proofview.tclORELSE: [t1] if it has at least one success, [t2(e)] if it
/// fails with [e] (not a backtracking point).
pub fn[A] tcl_orelse(
  t1 : Tactic[A],
  t2 : (Error) -> Tactic[A] raise,
) -> Tactic[A] {
  tcl_bind(BackState::split(t1), r => {
    match r {
      Err(e) => t2(e)
      Ok((a, t1b)) => BackState::plus(tcl_unit(a), t1b)
    }
  })
}

///|
/// Proofview.tclIFCATCH
pub fn[A, B] tcl_ifcatch(
  a : Tactic[A],
  s : (A) -> Tactic[B] raise,
  f : (Error) -> Tactic[B] raise,
) -> Tactic[B] {
  tcl_bind(BackState::split(a), r => {
    match r {
      Err(e) => f(e)
      Ok((x, a2)) => BackState::plus(s(x), e => tcl_bind(a2(e), s))
    }
  })
}

///|
/// Proofview.tclONCE
pub fn[A] tcl_once(t : Tactic[A]) -> Tactic[A] {
  BackState::once(t)
}

///|
/// Proofview.MoreThanOneSuccess
pub(all) suberror MoreThanOneSuccess

///|
/// Proofview.tclEXACTLY_ONCE: succeeds as [t] if [t] has exactly one
/// success (asking for a second one with the error [e]).
pub fn[A] tcl_exactly_once(e : Error, t : Tactic[A]) -> Tactic[A] {
  tcl_bind(BackState::split(t), r => {
    match r {
      Err(e) => tcl_zero(e)
      Ok((x, k)) =>
        tcl_bind(BackState::split(k(e)), r2 => {
          match r2 {
            Err(_) => tcl_unit(x)
            _ => tcl_zero(MoreThanOneSuccess)
          }
        })
    }
  })
}

///|
/// Proofview.case
pub type Case[A] = Result[(A, (Error) -> Tactic[A] raise), Error]

///|
/// Proofview.tclCASE
pub fn[A] tcl_case(t : Tactic[A]) -> Tactic[Case[A]] {
  BackState::split(t)
}

///|
/// Proofview.tclBREAK
pub fn[A] tcl_break(f : (Error) -> Error? raise, t : Tactic[A]) -> Tactic[A] {
  BackState::break_(f, t)
}

// Focusing tactics ---------------------------------------------------------------------

///|
/// Proofview.goal_range_selector
pub(all) enum GoalRangeSelector {
  NthSelector(Int32)
  RangeSelector((Int32, Int32))
  IdSelector(@library.Qualid)
}

///|
/// Proofview.NoSuchGoals
pub(all) suberror NoSuchGoals {
  NoSuchGoals(Int32)
}

///|
/// Proofview.CannotSelectShelvedAndFocused
pub(all) suberror CannotSelectShelvedAndFocused

///|
/// Proofview.SizeMismatch
pub(all) suberror SizeMismatch {
  SizeMismatch(Int32, Int32)
}

///|
/// Proofview.TacAllocLimit
pub(all) suberror TacAllocLimit

///|
fn pv_plural(n : Int32, s : String) -> String {
  if n == 1 {
    s
  } else {
    s + "s"
  }
}

///|
fn init_proofview() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      MoreThanOneSuccess =>
        Some(@lib.str("This tactic has more than one success."))
      NoSuchGoals(n) => Some(@lib.str("No such " + pv_plural(n, "goal") + "."))
      CannotSelectShelvedAndFocused =>
        Some(
          @lib.str("Cannot simultaneously select shelved and unshelved goals."),
        )
      SizeMismatch(i, j) =>
        Some(
          @lib.str("Incorrect number of goals") +
          @lib.spc() +
          @lib.str("(expected ") +
          @lib.int(i) +
          @lib.str(pv_plural(i, " tactic")) +
          @lib.str(", was given ") +
          @lib.int(j) +
          @lib.str(")."),
        )
      TacTimeout => Some(@lib.str("Tactic timeout!"))
      TacAllocLimit => Some(@lib.str("Alloc limit"))
      _ => None
    }
  })
}

///|
/// Proofview.tclFOCUS: applies [t] in a context where only the goals
/// numbered [i] to [j] are focused (the rest is restored at the end). If
/// the range is not valid, behaves as [nosuchgoal].
pub fn[A] tcl_focus(
  nosuchgoal? : Tactic[A],
  i : Int32,
  j : Int32,
  t : Tactic[A],
) -> Tactic[A] {
  let nosuchgoal = match nosuchgoal {
    Some(n) => n
    None => tcl_zero(NoSuchGoals(j + 1 - i))
  }
  tcl_bind(Pv::get(), initial => {
    let (focused, context) = focus(i, j, initial) catch {
      IndexOutOfRange => return nosuchgoal
    }
    tcl_then(
      Pv::set(focused),
      tcl_bind(t, result => {
        tcl_then(Pv::modify(next => unfocus(context, next)), tcl_unit(result))
      }),
    )
  })
}

///|
/// Proofview.tclTRYFOCUS
pub fn tcl_tryfocus(i : Int32, j : Int32, t : Tactic[Unit]) -> Tactic[Unit] {
  tcl_focus(nosuchgoal=tcl_unit(()), i, j, t)
}

///|
/// Like [tcl_focus] but selects goals on the shelf, applies [t], and
/// shelves generated subgoals. [evs] must be existing evars.
fn[A] tcl_focusshelf(
  nosuchgoal? : Tactic[A],
  evs : @list.List[Int32],
  t : Tactic[A],
) -> Tactic[A] {
  let nosuchgoal = match nosuchgoal {
    Some(n) => n
    None => tcl_zero(NoSuchGoals(1))
  }
  if evs.is_empty() {
    nosuchgoal
  } else {
    tcl_bind(Comb::get(), initial_comb => {
      tcl_then(
        Comb::set(evs.map(with_empty_state)),
        tcl_bind(t, result => {
          tcl_bind(Comb::get(), subgoals => {
            tcl_then(
              Comb::set(initial_comb),
              {
                let subgoals = subgoals.filter_map(ev => {
                  let ev = drop_state(ev)
                  // If ev is still undefined, leave it on its original shelf
                  if evs.contains(ev) {
                    None
                  } else {
                    Some(ev)
                  }
                })
                tcl_then(
                  Pv::modify(pv => {
                    ..pv,
                    solution: pv.solution.shelve(
                      undefined_evars(pv.solution, subgoals).to_array(),
                    ),
                  }),
                  tcl_unit(result),
                )
              },
            )
          })
        }),
      )
    })
  }
}

///|
/// Proofview.tclFOCUSLIST: focuses on the goals of the given (1-based,
/// inclusive) ranges.
pub fn[A] tcl_focuslist(
  nosuchgoal? : Tactic[A],
  l : @list.List[(Int32, Int32)],
  t : Tactic[A],
) -> Tactic[A] {
  let nosuchgoal = match nosuchgoal {
    Some(n) => n
    None => tcl_zero(NoSuchGoals(0))
  }
  tcl_bind(Comb::get(), comb => {
    let n = comb.length()
    let ok = (p : (Int32, Int32)) => 1 <= p.0 && p.0 <= p.1 && p.1 <= n
    if !l.all(ok) {
      return nosuchgoal
    }
    match l {
      Empty => nosuchgoal
      More((mi, _), tail=_) => {
        // Get the left-most goal to focus. This goal won't move, and we
        // will then place all the other goals to focus to the right.
        let mi = l.fold(init=mi, (m, p) => if p.0 < m { p.0 } else { m })
        let (left, sub_right) = list_goto(mi - 1, comb) catch {
          _ => abort("tclFOCUSLIST")
        }
        let p = (x : Int32) => l.any(r => r.0 <= x + mi && x + mi <= r.1)
        let sub = []
        let right = []
        for x, g in sub_right.to_array() {
          if p(x) {
            sub.push(g)
          } else {
            right.push(g)
          }
        }
        let mj = mi - 1 + sub.length()
        tcl_then(
          Comb::set(left.rev_concat(@list.List(sub).concat(@list.List(right)))),
          tcl_focus(mi, mj, t),
        )
      }
    }
  })
}

///|
/// Proofview.tclFOCUSSELECTORLIST
pub fn[A] tcl_focusselectorlist(
  nosuchgoal? : Tactic[A],
  l : @list.List[GoalRangeSelector],
  t : Tactic[A],
) -> Tactic[A] {
  let nosuchgoal = match nosuchgoal {
    Some(n) => n
    None => tcl_zero(NoSuchGoals(0))
  }
  tcl_bind(Pv::get(), initial => {
    let ranges = []
    let shelved_evars = []
    for s in l {
      match s {
        NthSelector(n) => ranges.push((n, n))
        RangeSelector(r) => ranges.push(r)
        IdSelector(id) => {
          let found = find_evar_in_pv(id, initial) catch {
            @library.NotFound => return nosuchgoal
            e => raise e
          }
          match found {
            (_, Some(n)) => ranges.push((n, n)) // goal is focused with index n
            (ev, None) => shelved_evars.push(ev) // goal is shelved
          }
        }
      }
    }
    match (ranges.is_empty(), shelved_evars.is_empty()) {
      (true, true) => nosuchgoal
      (true, false) => tcl_focusshelf(nosuchgoal~, @list.List(shelved_evars), t)
      (false, true) => tcl_focuslist(nosuchgoal~, @list.List(ranges), t)
      (false, false) => tcl_zero(CannotSelectShelvedAndFocused)
    }
  })
}

///|
/// Proofview.tclFOCUSID: like [tcl_focus] but selects a single goal by
/// name.
pub fn[A] tcl_focusid(
  nosuchgoal? : Tactic[A],
  id : @library.Qualid,
  t : Tactic[A],
) -> Tactic[A] {
  let nosuchgoal = match nosuchgoal {
    Some(n) => n
    None => tcl_zero(NoSuchGoals(1))
  }
  tcl_bind(Pv::get(), initial => {
    let found = find_evar_in_pv(id, initial) catch {
      @library.NotFound => return nosuchgoal
      e => raise e
    }
    match found {
      (_, Some(n)) => {
        // Goal is under focus with index n
        let (focused, context) = focus(n, n, initial)
        tcl_then(
          Pv::set(focused),
          tcl_bind(t, result => {
            tcl_then(
              Pv::modify(next => unfocus(context, next)),
              tcl_unit(result),
            )
          }),
        )
      }
      // Goal is shelved.
      (ev, None) => tcl_focusshelf(nosuchgoal~, @list.List([ev]), t)
    }
  })
}

// Dispatching on goals -----------------------------------------------------------------

///|
fn[A] list_flatten_rev(subgoals : @list.List[@list.List[A]]) -> @list.List[A] {
  subgoals.rev().flat_map(x => x)
}

///|
/// Iterates [i] over the focused goals, each run in a focus comprising only
/// the current goal; goals solved by side effect are skipped and the
/// generated subgoals are concatenated in order.
fn iter_goal(i : (GoalWithState) -> Tactic[Unit]) -> Tactic[Unit] {
  tcl_bind(Comb::get(), initial => {
    tcl_bind(
      tac_list_fold_left(
        (subgoals : @list.List[@list.List[GoalWithState]], goal : GoalWithState) => {
          tcl_bind(Solution::get(), step => {
            match cleared_alias(step, goal) {
              None => tcl_unit(subgoals)
              Some(goal) =>
                tcl_then(
                  Comb::set(@list.List([goal])),
                  tcl_then(
                    i(goal),
                    tcl_map(comb => subgoals.prepend(comb), Comb::get()),
                  ),
                )
            }
          })
        },
        @list.List([]),
        initial,
      ),
      subgoals => {
        tcl_bind(Solution::get(), evd => {
          Comb::set(undefined(evd, list_flatten_rev(subgoals)))
        })
      },
    )
  })
}

///|
/// [iter_goal] allocating the list of results.
fn[A] map_goal(i : (GoalWithState) -> Tactic[A]) -> Tactic[@list.List[A]] {
  tcl_bind(Comb::get(), initial => {
    tcl_bind(
      tac_list_fold_left(
        (
          cur : (@list.List[A], @list.List[@list.List[GoalWithState]]),
          goal : GoalWithState,
        ) => {
          tcl_bind(Solution::get(), step => {
            match cleared_alias(step, goal) {
              None => tcl_unit(cur)
              Some(goal) =>
                tcl_then(
                  Comb::set(@list.List([goal])),
                  tcl_bind(i(goal), res => {
                    tcl_bind(
                      tcl_map(comb => cur.1.prepend(comb), Comb::get()),
                      x => tcl_unit((cur.0.prepend(res), x)),
                    )
                  }),
                )
            }
          })
        },
        (@list.List([]), @list.List([])),
        initial,
      ),
      p => {
        tcl_bind(Solution::get(), evd => {
          tcl_then(
            Comb::set(undefined(evd, list_flatten_rev(p.1))),
            tcl_unit(p.0.rev()),
          )
        })
      },
    )
  })
}

///|
/// A variant of [fold_left2] where the first list is the list of focused
/// goals.
fn[A, B] fold_left2_goal(
  i : (GoalWithState, A, B) -> Tactic[B],
  s : B,
  l : @list.List[A],
) -> Tactic[B] {
  tcl_bind(Pv::get(), initial => {
    let err = tcl_bind(tcl_unit(()), _ => {
      tcl_zero(
        // Delay the computation of list lengths.
        SizeMismatch(initial.comb.length(), l.length()),
      )
    })
    tcl_bind(
      tac_list_fold_left2(
        err,
        (
          cur : (B, @list.List[@list.List[GoalWithState]]),
          goal : GoalWithState,
          a : A,
        ) => {
          tcl_bind(Solution::get(), step => {
            match cleared_alias(step, goal) {
              None => tcl_unit(cur)
              Some(goal) =>
                tcl_then(
                  Comb::set(@list.List([goal])),
                  tcl_bind(i(goal, a, cur.0), r => {
                    tcl_map(comb => (r, cur.1.prepend(comb)), Comb::get())
                  }),
                )
            }
          })
        },
        (s, @list.List([])),
        initial.comb,
        l,
      ),
      p => {
        tcl_bind(Solution::get(), evd => {
          tcl_then(
            Comb::set(undefined(evd, list_flatten_rev(p.1))),
            tcl_unit(p.0),
          )
        })
      },
    )
  })
}

///|
fn[A, B] tcl_dispatchgen0(
  join : (@list.List[A]) -> B,
  tacs : @list.List[Tactic[A]],
) -> Tactic[B] {
  match tacs {
    Empty =>
      tcl_bind(Comb::get(), comb => {
        match comb {
          Empty => tcl_unit(join(@list.List([])))
          comb => tcl_zero(SizeMismatch(comb.length(), 0))
        }
      })
    More(tac, tail=Empty) =>
      tcl_bind(Pv::get(), pv => {
        match pv.comb {
          More(goal, tail=Empty) =>
            match cleared_alias(pv.solution, goal) {
              None => tcl_unit(join(@list.List([])))
              Some(_) => tcl_map(res => join(@list.List([res])), tac)
            }
          comb => tcl_zero(SizeMismatch(comb.length(), 1))
        }
      })
    _ => {
      let iter = (_ : GoalWithState, t : Tactic[A], cur : @list.List[A]) => {
        tcl_map(y => cur.prepend(y), t)
      }
      let ans = fold_left2_goal(iter, @list.List([]), tacs)
      tcl_map(l => join(l), ans)
    }
  }
}

///|
/// [tclDISPATCHGEN join tacs]: the successive results of [tacs] are stored
/// in reverse order in a list, and [join] converts it.
fn[A, B] tcl_dispatchgen(
  join : (@list.List[A]) -> B,
  tacs : @list.List[Tactic[A]],
) -> Tactic[B] {
  let tacs = tacs.map(t => InfoL::tag(DBranch, t))
  InfoL::tag(Dispatch, tcl_dispatchgen0(join, tacs))
}

///|
/// Proofview.tclDISPATCH: applies the [i]-th tactic to the [i]-th goal
/// under focus.
pub fn tcl_dispatch(tacs : @list.List[Tactic[Unit]]) -> Tactic[Unit] {
  tcl_dispatchgen(_ => (), tacs)
}

///|
/// Proofview.tclDISPATCHL
pub fn[A] tcl_dispatchl(tacs : @list.List[Tactic[A]]) -> Tactic[@list.List[A]] {
  tcl_dispatchgen(l => l.rev(), tacs)
}

///|
/// [extend_to_list startxs rx endxs l] builds a list
/// [startxs @ [rx,...,rx] @ endxs] of the same length as [l].
fn[A, B] extend_to_list(
  startxs : @list.List[A],
  rx : A,
  endxs : @list.List[A],
  l : @list.List[B],
) -> @list.List[A] raise SizeMismatch {
  let n = l.length()
  let ns = startxs.length()
  let ne = endxs.length()
  if ns > n || ns + ne > n {
    raise SizeMismatch(0, 0) // placeholder
  }
  let mid = Array::make(n - ns - ne, rx)
  startxs.concat(@list.List(mid)).concat(endxs)
}

///|
/// Proofview.tclEXTEND: [tcl_dispatch] where [rtac] is repeated so that
/// every goal has a tactic.
pub fn tcl_extend(
  tacs1 : @list.List[Tactic[Unit]],
  rtac : Tactic[Unit],
  tacs2 : @list.List[Tactic[Unit]],
) -> Tactic[Unit] {
  tcl_bind(Comb::get(), comb => {
    let tacs = extend_to_list(tacs1, rtac, tacs2, comb) catch {
      SizeMismatch(_) =>
        return tcl_zero(
          SizeMismatch(comb.length(), tacs1.length() + tacs2.length()),
        )
    }
    tcl_dispatch(tacs)
  })
}

///|
/// Proofview.tclINDEPENDENT: [tcl_extend([], tac, [])].
pub fn tcl_independent(tac : Tactic[Unit]) -> Tactic[Unit] {
  tcl_bind(Pv::get(), initial => {
    match initial.comb {
      Empty => tcl_unit(())
      More(_, tail=Empty) => tac
      _ => {
        let tac = InfoL::tag(DBranch, tac)
        InfoL::tag(Dispatch, iter_goal(_ => tac))
      }
    }
  })
}

///|
/// Proofview.tclINDEPENDENTL
pub fn[A] tcl_independentl(tac : Tactic[A]) -> Tactic[@list.List[A]] {
  tcl_bind(Pv::get(), initial => {
    match initial.comb {
      Empty => tcl_unit(@list.List([]))
      More(_, tail=Empty) => tcl_map(x => @list.List([x]), tac)
      _ => {
        let tac = InfoL::tag(DBranch, tac)
        InfoL::tag(Dispatch, map_goal(_ => tac))
      }
    }
  })
}

// Goal manipulation -------------------------------------------------------------------

///|
/// Proofview.shelve: shelves all the goals under focus.
pub fn shelve() -> Tactic[Unit] {
  tcl_bind(Comb::get(), initial => {
    tcl_then(
      Comb::set(@list.List([])),
      tcl_then(
        InfoL::leaf(Tactic(() => @lib.str("shelve"))),
        {
          let initial = initial.map(drop_state).to_array()
          Pv::modify(pv => { ..pv, solution: pv.solution.shelve(initial), })
        },
      ),
    )
  })
}

///|
/// Proofview.shelve_goals
pub fn shelve_goals(l : @list.List[Int32]) -> Tactic[Unit] {
  tcl_bind(Comb::get(), initial => {
    let comb = initial.filter(g => !l.contains(drop_state(g)))
    tcl_then(
      Comb::set(comb),
      tcl_then(
        InfoL::leaf(Tactic(() => @lib.str("shelve_goals"))),
        Pv::modify(pv => { ..pv, solution: pv.solution.shelve(l.to_array()), }),
      ),
    )
  })
}

///|
/// Proofview.depends_on: whether the goal [src] appears as an existential
/// variable in the definition of the goal [tgt] in [sigma].
pub fn depends_on(
  sigma : EvarMap,
  src : Int32,
  tgt : Int32,
) -> Bool raise @library.NotFound {
  let evi = sigma.find_undefined(tgt)
  evars_of_filtered_evar_info(sigma, nf_evar_info(sigma, evi)).contains(src)
}

///|
/// A lazily computed set of evars (OCaml [Evar.Set.t Lazy.t]).
priv struct LazyEvars {
  mut value : @sorted_set.SortedSet[Int32]?
  compute : () -> @sorted_set.SortedSet[Int32]
}

///|
fn LazyEvars::force(self : LazyEvars) -> @sorted_set.SortedSet[Int32] {
  match self.value {
    Some(v) => v
    None => {
      let v = (self.compute)()
      self.value = Some(v)
      v
    }
  }
}

///|
fn unifiable_delayed(g : Int32, l : @list.List[(Int32, LazyEvars)]) -> Bool {
  l.any(p => p.0 != g && p.1.force().contains(g))
}

///|
fn free_evars(
  sigma : EvarMap,
  l : @list.List[Int32],
) -> @list.List[(Int32, LazyEvars)] raise @library.NotFound {
  let cache = create_undefined_evars_cache()
  l.map(ev => {
    // the set of evars appearing in the hypotheses, the conclusion or the
    // body of the evar_info
    let evi = sigma.find(ev)
    let fevs : LazyEvars = {
      value: None,
      compute: () => filtered_undefined_evars_of_evar_info(cache~, sigma, evi),
    }
    (ev, fevs)
  })
}

///|
/// Proofview.unifiable: whether [g] appears in another subgoal of [l].
pub fn unifiable(
  sigma : EvarMap,
  g : Int32,
  l : @list.List[Int32],
) -> Bool raise @library.NotFound {
  unifiable_delayed(g, free_evars(sigma, l))
}

///|
/// [(u, n)]: the unifiable goals of [l] (on whose definition other goals
/// of [l] depend) and the non-unifiable ones.
fn partition_unifiable(
  sigma : EvarMap,
  l : @list.List[GoalWithState],
) -> (@list.List[GoalWithState], @list.List[GoalWithState]) raise @library.NotFound {
  let fevs = free_evars(sigma, l.map(drop_state))
  let u = []
  let n = []
  for g in l {
    if unifiable_delayed(drop_state(g), fevs) {
      u.push(g)
    } else {
      n.push(g)
    }
  }
  (@list.List(u), @list.List(n))
}

///|
fn shelve_unifiable_informative() -> Tactic[@list.List[Int32]] {
  tcl_bind(Pv::get(), initial => {
    let (u, n) = partition_unifiable(initial.solution, initial.comb)
    tcl_then(
      Comb::set(n),
      tcl_then(
        InfoL::leaf(Tactic(() => @lib.str("shelve_unifiable"))),
        {
          let u = u.map(drop_state)
          tcl_then(
            Pv::modify(pv => {
              ..pv,
              solution: pv.solution.shelve(u.to_array()),
            }),
            tcl_unit(u),
          )
        },
      ),
    )
  })
}

///|
/// Proofview.shelve_unifiable: shelves the unifiable goals under focus.
pub fn shelve_unifiable() -> Tactic[Unit] {
  tcl_bind(shelve_unifiable_informative(), _ => tcl_unit(()))
}

///|
/// Proofview.guard_no_unifiable: the names of the unifiable goals if some
/// goals are unifiable in the current focus.
pub fn guard_no_unifiable() -> Tactic[@list.List[@kernel.Name]?] {
  tcl_bind(Pv::get(), initial => {
    let (u, _) = partition_unifiable(initial.solution, initial.comb)
    match u {
      Empty => tcl_unit(None)
      gls => {
        let l = gls.map(g => {
          @kernel.Name::Name(
            initial.solution.dependent_evar_ident(drop_state(g)),
          )
        })
        tcl_unit(Some(l))
      }
    }
  })
}

///|
/// Proofview.unshelve: moves the goals [l] from the shelf to the end of the
/// focused goals, if they are still undefined after [advance].
pub fn unshelve(l : @list.List[Int32], p : Proofview) -> Proofview {
  let solution = p.solution.unshelve(l.to_array())
  let l = l.map(with_empty_state)
  // advance the goals in case of clear
  let l = undefined(p.solution, l)
  { comb: p.comb.concat(l), solution, }
}

///|
/// Proofview.filter_shelf
pub fn filter_shelf(f : (Int32) -> Bool, pv : Proofview) -> Proofview {
  { ..pv, solution: pv.solution.filter_shelf(f), }
}

///|
fn mark_in_evm(
  goal~ : Bool,
  evd : EvarMap,
  evars : @list.List[Int32],
) -> EvarMap raise @library.NotFound {
  let evd = if goal {
    evars.fold(init=evd, (evd, content) => {
      let info = evd.find(content)
      let source : (@lib.Loc?, EvarKind) = match evar_source(info) {
        // Two kinds for goal evars:
        // - GoalEvar (morally not dependent)
        // - VarInstance (morally dependent of some name).
        // This is a heuristic for naming these evars.
        (loc, QuestionMark({ qm_name: Name(id), .. }))
        | (loc, ImplicitArg(_, (_, id), _)) => (loc, VarInstance(id))
        (_, VarInstance(_) | GoalEvar) as x => x
        (loc, _) => (loc, GoalEvar)
      }
      evd.update_source(content, source)
    })
  } else {
    evd
  }
  let tcs = evd.get_typeclass_evars()
  let evset = evars.fold(init=@sorted_set.SortedSet::empty(), (s, e) => {
    s.insert(e)
  })
  evd.set_typeclass_evars(tcs.difference(evset))
}

///|
/// Proofview.with_shelf: runs [tac], returning the goals it shelved (or
/// created as future goals) that are still unsolved.
pub fn[A] with_shelf(tac : Tactic[A]) -> Tactic[(@list.List[Int32], A)] {
  tcl_bind(Pv::get(), pv => {
    tcl_then(
      Pv::set({ ..pv, solution: pv.solution.push_future_goals().push_shelf(), }),
      tcl_bind(tac, ans => {
        tcl_bind(Pv::get(), npv => {
          let sigma = npv.solution
          let (gls, sigma) = sigma.pop_shelf()
          // The pending future goals are necessarily coming from legacy tactics
          // and thus considered as to shelve, as in Proof.run_tactic
          let (fgl, sigma) = sigma.pop_future_goals()
          // Ensure we mark and return only unsolved goals
          let gls2 = @list.List(fgl.comb()).rev_concat(gls)
          let gls2 = undefined_evars(sigma, gls2)
          let sigma = mark_in_evm(goal=false, sigma, gls2)
          let npv = { ..npv, solution: sigma, }
          tcl_then(Pv::set(npv), tcl_unit((gls2, ans)))
        })
      }),
    )
  })
}

///|
/// [goodmod p m]: the representative of [p] modulo [m] in [0, m-1].
fn goodmod(p : Int32, m : Int32) -> Int32 {
  if m == 0 {
    0
  } else {
    let p2 = p % m
    if p2 < 0 {
      p2 + m
    } else {
      p2
    }
  }
}

///|
/// Proofview.cycle: rotates the focused goals by [n].
pub fn cycle(n : Int32) -> Tactic[Unit] {
  tcl_then(
    InfoL::leaf(Tactic(() => @lib.str("cycle ") + @lib.int(n))),
    Comb::modify(initial => {
      let l = initial.length()
      let n2 = goodmod(n, l)
      let (front, rear) = list_chop(n2, initial) catch { _ => abort("cycle") }
      rear.concat(front)
    }),
  )
}

///|
/// Proofview.swap: swaps the goals [i] and [j] (1-based; negative indices
/// count from the end).
pub fn swap(i : Int32, j : Int32) -> Tactic[Unit] {
  tcl_then(
    InfoL::leaf(
      Tactic(() => {
        @lib.hov(
          2,
          @lib.str("swap") + @lib.spc() + @lib.int(i) + @lib.spc() + @lib.int(j),
        )
      }),
    ),
    Comb::modify(initial => {
      let l = initial.length()
      let i = if i > 0 { i - 1 } else { i }
      let j = if j > 0 { j - 1 } else { j }
      let i = goodmod(i, l)
      let j = goodmod(j, l)
      let arr = initial.to_array()
      @list.List(
        arr.mapi((k, x) => {
          if k == i {
            arr[j]
          } else if k == j {
            arr[i]
          } else {
            x
          }
        }),
      )
    }),
  )
}

///|
/// Proofview.revgoals
pub fn revgoals() -> Tactic[Unit] {
  tcl_then(
    InfoL::leaf(Tactic(() => @lib.str("revgoals"))),
    Comb::modify(l => l.rev()),
  )
}

///|
/// Proofview.numgoals
pub fn numgoals() -> Tactic[Int32] {
  tcl_bind(Comb::get(), comb => tcl_unit(comb.length()))
}

// Access primitives ------------------------------------------------------------------

///|
/// Proofview.tclEVARMAP
pub fn tcl_evarmap() -> Tactic[EvarMap] {
  Solution::get()
}

///|
/// Proofview.tclENV
pub fn tcl_env() -> Tactic[@kernel.Env] {
  EnvL::get()
}

///|
/// Proofview.mark_as_unsafe
pub fn mark_as_unsafe() -> Tactic[Unit] {
  Status::put(false)
}

///|
fn give_up_goals(evs : @list.List[GoalWithState], pv : Proofview) -> Proofview {
  let solution = evs.fold(init=pv.solution, (sigma, ev) => {
    sigma.give_up(drop_state(ev))
  })
  { ..pv, solution, }
}

///|
/// Proofview.give_up: gives up on the goals under focus (unsafe status).
pub fn give_up() -> Tactic[Unit] {
  tcl_bind(Comb::get(), initial => {
    tcl_then(
      Comb::set(@list.List([])),
      tcl_then(
        mark_as_unsafe(),
        tcl_then(
          InfoL::leaf(Tactic(() => @lib.str("give_up"))),
          Pv::modify(pv => give_up_goals(initial, pv)),
        ),
      ),
    )
  })
}

// Control primitives -----------------------------------------------------------------

///|
/// Namespace for [Proofview.Progress].
pub(all) struct Progress {}

///|
fn progress_eq_constr(
  evd : EvarMap,
  extended_evd : EvarMap,
  t : @kernel.Constr,
  u : @kernel.Constr,
) -> Bool {
  eq_constr_univs_test(evd~, extended_evd~, t, u)
}

///|
fn[A, B] list_for_all2eq(
  f : (A, B) -> Bool raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Bool raise? {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(a, tail=l1), More(b, tail=l2)) =>
      f(a, b) && list_for_all2eq(f, l1, l2)
    _ => false
  }
}

///|
/// Equality on hypothesis contexts (relevances are ignored).
fn progress_eq_named_context_val(
  sigma1 : EvarMap,
  sigma2 : EvarMap,
  ctx1 : @kernel.NamedContextVal,
  ctx2 : @kernel.NamedContextVal,
) -> Bool {
  let eq_named_declaration = (d1 : @kernel.NamedDecl, d2 : @kernel.NamedDecl) => {
    match (d1, d2) {
      (NLocalAssum(i1, _, t1), NLocalAssum(i2, _, t2)) =>
        i1 == i2 && progress_eq_constr(sigma1, sigma2, t1, t2)
      (NLocalDef(i1, _, c1, t1), NLocalDef(i2, _, c2, t2)) =>
        i1 == i2 &&
        progress_eq_constr(sigma1, sigma2, c1, c2) &&
        progress_eq_constr(sigma1, sigma2, t1, t2)
      _ => false
    }
  }
  // NB: can't use List.equal because it shortcuts on physical equality
  list_for_all2eq(eq_named_declaration, ctx1.env_named_ctx, ctx2.env_named_ctx)
}

///|
fn progress_eq_evar_body(
  sigma1 : EvarMap,
  sigma2 : EvarMap,
  b1 : EvarBody,
  b2 : EvarBody,
) -> Bool {
  match (b1, b2) {
    (EvarEmpty, EvarEmpty) => true
    (EvarDefined(t1), EvarDefined(t2)) =>
      progress_eq_constr(sigma1, sigma2, t1, t2)
    _ => false
  }
}

///|
fn progress_eq_evar_concl(
  sigma1 : EvarMap,
  sigma2 : EvarMap,
  e1 : EvarInfo,
  e2 : EvarInfo,
) -> Bool {
  match (evar_body(e1), evar_body(e2)) {
    (EvarEmpty, EvarEmpty) =>
      progress_eq_constr(sigma1, sigma2, evar_concl(e1), evar_concl(e2))
    (EvarDefined(_), EvarDefined(_)) => true
    _ => false
  }
}

///|
fn progress_eq_evar_info(
  sigma1 : EvarMap,
  sigma2 : EvarMap,
  ei1 : EvarInfo,
  ei2 : EvarInfo,
) -> Bool {
  progress_eq_evar_concl(sigma1, sigma2, ei1, ei2) &&
  progress_eq_named_context_val(sigma1, sigma2, evar_hyps(ei1), evar_hyps(ei2)) &&
  progress_eq_evar_body(sigma1, sigma2, evar_body(ei1), evar_body(ei2))
}

///|
fn progress_fast_eq_evar_info(ei1 : EvarInfo, ei2 : EvarInfo) -> Bool {
  let fast_body = match (evar_body(ei1), evar_body(ei2)) {
    (EvarEmpty, EvarEmpty) => true
    (EvarDefined(_), EvarDefined(_)) => true
    _ => false
  }
  fast_body &&
  list_for_all2eq(
    (d1 : @kernel.NamedDecl, d2 : @kernel.NamedDecl) => {
      match (d1, d2) {
        (NLocalAssum(i1, _, _), NLocalAssum(i2, _, _)) => i1 == i2
        (NLocalDef(i1, _, _, _), NLocalDef(i2, _, _, _)) => i1 == i2
        _ => false
      }
    },
    evar_hyps(ei1).env_named_ctx,
    evar_hyps(ei2).env_named_ctx,
  )
}

///|
/// Progress.goal_equal: equality on goals, [evar] interpreted in [evd] and
/// [extended_evar] in [extended_evd].
pub fn Progress::goal_equal(
  evd~ : EvarMap,
  extended_evd~ : EvarMap,
  evar : Int32,
  extended_evar : Int32,
) -> Bool raise @library.NotFound {
  let evi = evd.find(evar)
  let extended_evi = extended_evd.find(extended_evar)
  if progress_fast_eq_evar_info(evi, extended_evi) {
    progress_eq_evar_info(evd, extended_evd, evi, extended_evi)
  } else {
    false
  }
}

///|
/// Proofview.tclPROGRESS: fails with "Failed to progress." if [t] does not
/// change the proofview.
pub fn[A] tcl_progress(t : Tactic[A]) -> Tactic[A] {
  tcl_bind(Pv::get(), initial => {
    tcl_bind(t, res => {
      tcl_bind(Pv::get(), final_ => {
        // [quick_test] is approximate whereas the complete test is exhaustive.
        let quick_test = physical_equal(
            initial.solution.defined_map(),
            final_.solution.defined_map(),
          ) &&
          physical_equal(initial.comb, final_.comb)
        let test_ = quick_test ||
          (
            initial.comb.length() == final_.comb.length() &&
            list_for_all2eq(
              (i : GoalWithState, f : GoalWithState) => {
                Progress::goal_equal(
                  evd=initial.solution,
                  extended_evd=final_.solution,
                  drop_state(i),
                  drop_state(f),
                )
              },
              initial.comb,
              final_.comb,
            )
          )
        if !test_ {
          tcl_unit(res)
        } else {
          tcl_zero(@lib.UserError(None, @lib.str("Failed to progress.")))
        }
      })
    })
  })
}

///|
fn[A] reinstall_run_result(
  r : Result[(A, PState, Bool, InfoState), Error],
) -> Tactic[A] {
  match r {
    Ok((res, s, m, i)) =>
      tcl_then(
        logical_set(s),
        tcl_then(
          logical_put(p_param, m),
          tcl_then(logical_update(_ => i), tcl_unit(res)),
        ),
      )
    Err(e) => tcl_zero(e)
  }
}

///|
/// Proofview.tclTIMEOUTF: no timer is available, the tactic always runs to
/// completion (see the notes at the top of the file).
pub fn[A] tcl_timeoutf(n : Double, t : Tactic[A]) -> Tactic[A] {
  // Force the computation to be threaded inside the IO monad.
  let t = tcl_then(tcl_lift(NonLogical::return_(())), t)
  tcl_bind(logical_get(), initial => {
    tcl_bind(logical_current(), envvar => {
      tcl_bind(
        tcl_lift(
          NonLogical::bind(
            NonLogical::timeout(
              n,
              NonLogical::make(() => logical_run(p_param, t, envvar, initial)),
            ),
            r => {
              NonLogical::return_(
                (
                  match r {
                    Err(_) => Err(TacTimeout)
                    Ok(Nil(e)) => Err(e)
                    Ok(Cons(r, _)) => Ok(r)
                  } : Result[(A, PState, Bool, InfoState), Error]),
              )
            },
          ),
        ),
        r => reinstall_run_result(r),
      )
    })
  })
}

///|
/// Proofview.tclTIMEOUT
pub fn[A] tcl_timeout(n : Int32, t : Tactic[A]) -> Tactic[A] {
  tcl_timeoutf(n.to_double(), t)
}

///|
/// Proofview.tclALLOCLIMIT: no allocation accounting is available; the
/// tactic runs to completion.
pub fn[A] tcl_alloclimit(n : Int64, t : Tactic[A]) -> Tactic[A] {
  let t = tcl_then(tcl_lift(NonLogical::return_(())), t)
  tcl_bind(logical_get(), initial => {
    tcl_bind(logical_current(), envvar => {
      let r = (NonLogical::alloc_limit(n, {
        thunk: () => logical_run(p_param, t, envvar, initial),
      }).thunk)()
      match r {
        Err(_) => ()
        Ok((_, n)) =>
          @lib.Feedback::msg_info(
            @lib.str("Allocated ") +
            @lib.str((n / 1000L).to_string()) +
            @lib.str("Mw."),
          )
      }
      let r : Result[(A, PState, Bool, InfoState), Error] = match r {
        Err(_) => Err(TacAllocLimit)
        Ok((Nil(e), _)) => Err(e)
        Ok((Cons(r, _), _)) => Ok(r)
      }
      reinstall_run_result(r)
    })
  })
}

///|
fn fmt_time_difference(t1 : UInt64, t2 : UInt64) -> @lib.Pp {
  let ms = (t2 - t1).to_double()
  @lib.str((ms / 1000.0).to_string() + " secs")
}

///|
/// Proofview.tclTIME: reports the (wall-clock) time of each success and
/// failure of [t].
pub fn[A] tcl_time(s : String?, t : Tactic[A]) -> Tactic[A] {
  let pr_time = (t1 : UInt64, t2 : UInt64, n : Int32, msg : String) => {
    let msg = if n == 0 {
      @lib.str(msg)
    } else {
      @lib.str(msg + " after ") +
      @lib.int(n) +
      @lib.str(pv_plural(n, " backtracking"))
    }
    @lib.Feedback::msg_info(
      @lib.str("Tactic call") +
      @lib.pr_opt(@lib.str, s) +
      @lib.str(" ran for ") +
      fmt_time_difference(t1, t2) +
      @lib.str(" ") +
      @lib.surround(msg),
    )
  }
  fn aux(n : Int32, t : Tactic[A]) -> Tactic[A] {
    tcl_bind(tcl_unit(()), _ => {
      let tstart = @env.now()
      tcl_bind(BackState::split(t), r => {
        match r {
          Err(e) => {
            let tend = @env.now()
            pr_time(tstart, tend, n, "failure")
            tcl_zero(e)
          }
          Ok((x, k)) => {
            let tend = @env.now()
            pr_time(tstart, tend, n, "success")
            tcl_or(tcl_unit(x), e => aux(n + 1, k(e)))
          }
        }
      })
    })
  }

  aux(0, t)
}

///|
/// Proofview.tclProofInfo: the name and polymorphism flags of the proof.
pub fn tcl_proof_info() -> Tactic[(String, PolyFlags)] {
  tcl_bind(logical_current(), e => tcl_unit((e.name, e.poly)))
}

// Unsafe primitives -----------------------------------------------------------------

///|
/// Namespace for [Proofview.Unsafe].
pub(all) struct PvUnsafe {}

///|
/// Unsafe.tclEVARS: replaces the evar map (without advancing the goals).
pub fn PvUnsafe::tcl_evars(evd : EvarMap) -> Tactic[Unit] {
  Pv::modify(ps => { ..ps, solution: evd, })
}

///|
/// Unsafe.tclNEWGOALS: adds goals to the focused goals (at the end, or at
/// the beginning if [before]).
pub fn PvUnsafe::tcl_newgoals(
  before~ : Bool = false,
  gls : @list.List[GoalWithState],
) -> Tactic[Unit] {
  Pv::modify(step => {
    let gls = undefined(step.solution, gls)
    let comb = if before {
      gls.concat(step.comb)
    } else {
      step.comb.concat(gls)
    }
    { ..step, comb, }
  })
}

///|
/// Unsafe.tclNEWSHELVED
pub fn PvUnsafe::tcl_newshelved(gls : @list.List[Int32]) -> Tactic[Unit] {
  Pv::modify(step => {
    let gls = undefined_evars(step.solution, gls)
    { ..step, solution: step.solution.shelve(gls.to_array()), }
  })
}

///|
/// Unsafe.tclGETSHELF
pub fn PvUnsafe::tcl_getshelf() -> Tactic[@list.List[Int32]] {
  tcl_bind(tcl_evarmap(), sigma => tcl_unit(@list.List(sigma.shelf())))
}

///|
/// Unsafe.tclSETENV
pub fn PvUnsafe::tcl_setenv(env : @kernel.Env) -> Tactic[Unit] {
  EnvL::set(env)
}

///|
/// Unsafe.tclGETGOALS
pub fn PvUnsafe::tcl_getgoals() -> Tactic[@list.List[GoalWithState]] {
  Comb::get()
}

///|
/// Unsafe.tclSETGOALS
pub fn PvUnsafe::tcl_setgoals(gls : @list.List[GoalWithState]) -> Tactic[Unit] {
  Comb::set(gls)
}

///|
/// Unsafe.tclEVARSADVANCE: replaces the evar map and advances the goals.
pub fn PvUnsafe::tcl_evarsadvance(evd : EvarMap) -> Tactic[Unit] {
  Pv::modify(ps => { solution: evd, comb: undefined(evd, ps.comb), })
}

///|
/// Unsafe.tclEVARUNIVCONTEXT
pub fn PvUnsafe::tcl_evarunivcontext(ctx : UState) -> Tactic[Unit] {
  Pv::modify(ps => { ..ps, solution: ps.solution.set_ustate(ctx), })
}

///|
/// Unsafe.push_future_goals
pub fn PvUnsafe::push_future_goals(p : Proofview) -> Proofview {
  { ..p, solution: p.solution.push_future_goals(), }
}

///|
/// Unsafe.mark_as_goals
pub fn PvUnsafe::mark_as_goals(
  evd : EvarMap,
  content : @list.List[Int32],
) -> EvarMap raise @library.NotFound {
  mark_in_evm(goal=true, evd, content)
}

///|
/// Unsafe.advance
pub fn PvUnsafe::advance(sigma : EvarMap, evk : Int32) -> Int32? {
  advance(sigma, evk)
}

///|
/// Unsafe.undefined
pub fn PvUnsafe::undefined(
  sigma : EvarMap,
  l : @list.List[GoalWithState],
) -> @list.List[GoalWithState] {
  undefined(sigma, l)
}

///|
/// Unsafe.mark_unresolvables
pub fn PvUnsafe::mark_unresolvables(
  evm : EvarMap,
  evs : @list.List[Int32],
) -> EvarMap raise @library.NotFound {
  mark_in_evm(goal=false, evm, evs)
}

///|
/// Unsafe.mark_as_unresolvables
pub fn PvUnsafe::mark_as_unresolvables(
  p : Proofview,
  evs : @list.List[Int32],
) -> Proofview raise @library.NotFound {
  { ..p, solution: mark_in_evm(goal=false, p.solution, evs), }
}

///|
/// Unsafe.update_sigma_univs
pub fn PvUnsafe::update_sigma_univs(
  ugraph : @kernel.UGraph,
  pv : Proofview,
) -> Proofview raise {
  { ..pv, solution: pv.solution.update_sigma_univs(ugraph), }
}

///|
/// Unsafe.purge_side_effects
pub fn PvUnsafe::purge_side_effects(pv : Proofview) -> (Proofview, SideEffects) {
  let effs = pv.solution.eval_side_effects()
  ({ ..pv, solution: pv.solution.set_side_effects(empty_side_effects), }, effs)
}

///|
/// Namespace for [Proofview.UnsafeRepr].
pub(all) struct PvUnsafeRepr {}

///|
/// UnsafeRepr.repr
pub fn[A] PvUnsafeRepr::repr(
  t : Tactic[A],
) -> BackState[
  A,
  LogicalState[PEnv, Bool, PState, InfoState],
  LogicalState[PEnv, Bool, PState, InfoState],
  Error,
] {
  logical_unsafe_repr(t)
}

///|
/// UnsafeRepr.make
pub fn[A] PvUnsafeRepr::make(
  t : BackState[
    A,
    LogicalState[PEnv, Bool, PState, InfoState],
    LogicalState[PEnv, Bool, PState, InfoState],
    Error,
  ],
) -> Tactic[A] {
  logical_unsafe_make(t)
}

// Goal-dependent tactics -----------------------------------------------------------

///|
fn catchable_exception(e : Error) -> Bool {
  // looks through [LocatedError], as [CErrors::noncritical] does
  match @lib.Loc::strip(e) {
    Exception(_) => false
    e => @lib.CErrors::noncritical(e)
  }
}

///|
/// Proofview.Goal.t: a goal together with its environment and evar map.
struct Goal {
  env : @kernel.Env
  sigma : EvarMap
  concl : @kernel.Constr
  state : Store
  self_ : Int32 // for compatibility with old-style definitions
}

///|
/// Goal.state
pub fn Goal::state(gl : Goal) -> Store {
  gl.state
}

///|
/// Goal.env
pub fn Goal::env(gl : Goal) -> @kernel.Env {
  gl.env
}

///|
/// Goal.sigma
pub fn Goal::sigma(gl : Goal) -> EvarMap {
  gl.sigma
}

///|
/// Goal.hyps
pub fn Goal::hyps(gl : Goal) -> @list.List[@kernel.NamedDecl] {
  named_context(gl.env)
}

///|
/// Goal.concl
pub fn Goal::concl(gl : Goal) -> @kernel.Constr {
  gl.concl
}

///|
/// Goal.relevance
pub fn Goal::relevance(gl : Goal) -> @kernel.Relevance raise @library.NotFound {
  evar_relevance(gl.sigma.find_undefined(gl.self_))
}

///|
/// Goal.goal (compatibility)
pub fn Goal::goal(gl : Goal) -> Int32 {
  gl.self_
}

///|
fn goal_gmake_with(
  info : EvarInfo,
  env : @kernel.Env,
  sigma : EvarMap,
  goal : Int32,
  state : Store,
) -> Goal {
  {
    env: env.reset_with_named_context(evar_filtered_hyps(info)),
    sigma,
    concl: evar_concl(info),
    state,
    self_: goal,
  }
}

///|
fn goal_gmake(
  env : @kernel.Env,
  sigma : EvarMap,
  goal : GoalWithState,
) -> Goal raise @library.NotFound {
  let state = get_state(goal)
  let goal = drop_state(goal)
  let info = sigma.find_undefined(goal)
  goal_gmake_with(info, env, sigma, goal, state)
}

///|
/// Goal.enter: runs [f] on each focused goal; catchable errors raised by
/// [f] become failures of the tactic.
pub fn Goal::enter(f : (Goal) -> Tactic[Unit] raise) -> Tactic[Unit] {
  let f = (gl : Goal) => InfoL::tag(DBranch, f(gl))
  InfoL::tag(
    Dispatch,
    iter_goal(goal => {
      tcl_bind(EnvL::get(), env => {
        tcl_bind(tcl_evarmap(), sigma => {
          f(goal_gmake(env, sigma, goal)) catch {
            e => if catchable_exception(e) { tcl_zero(e) } else { raise e }
          }
        })
      })
    }),
  )
}

///|
/// Goal.enter_one: [f] on the single focused goal (anomaly otherwise).
pub fn[A] Goal::enter_one(
  loc~ : String = "Goal.enter_one",
  f : (Goal) -> Tactic[A] raise,
) -> Tactic[A] {
  tcl_bind(Comb::get(), comb => {
    match comb {
      More(goal, tail=Empty) =>
        tcl_bind(EnvL::get(), env => {
          tcl_bind(tcl_evarmap(), sigma => {
            f(goal_gmake(env, sigma, goal)) catch {
              e => if catchable_exception(e) { tcl_zero(e) } else { raise e }
            }
          })
        })
      _ => abort("Anomaly: " + loc + " enter_one")
    }
  })
}

///|
/// Goal.goals: the focused goals, as tactics computing them.
pub fn Goal::goals() -> Tactic[@list.List[Tactic[Goal]]] {
  tcl_bind(Pv::get(), step => {
    let sigma = step.solution
    let map = (goal : GoalWithState) => {
      match cleared_alias(sigma, goal) {
        None => None // ppedrot: Is this check really necessary?
        Some(goal) => {
          let oinfo = sigma.find_undefined(drop_state(goal))
          let gl = tcl_bind(EnvL::get(), env => {
            tcl_bind(tcl_evarmap(), sigma => {
              let state = get_state(goal)
              let goal = drop_state(goal)
              let info = sigma.find(goal)
              tcl_unit({
                env: env.reset_with_named_context(evar_filtered_hyps(info)),
                sigma,
                concl: evar_concl(oinfo),
                state,
                self_: goal,
              })
            })
          })
          Some(gl)
        }
      }
    }
    tcl_unit(step.comb.filter_map(map))
  })
}

///|
/// Goal.unsolved
pub fn Goal::unsolved(gl : Goal) -> Tactic[Bool] {
  tcl_bind(tcl_evarmap(), sigma => tcl_unit(advance(sigma, gl.self_) is Some(_)))
}

// Trace ------------------------------------------------------------------------------------

///|
/// Namespace for [Proofview.Trace].
pub(all) struct PvTrace {}

///|
/// Trace.record_info_trace
pub fn[A] PvTrace::record_info_trace(t : Tactic[A]) -> Tactic[A] {
  InfoL::record_trace(t)
}

///|
/// Trace.log
pub fn PvTrace::log(m : LazyMsg) -> Tactic[Unit] {
  InfoL::leaf(Msg(m))
}

///|
/// Trace.name_tactic
pub fn[A] PvTrace::name_tactic(m : LazyMsg, t : Tactic[A]) -> Tactic[A] {
  InfoL::tag(Tactic(m), t)
}

///|
/// Trace.pr_info
pub fn PvTrace::pr_info(
  env : @kernel.Env,
  sigma : EvarMap,
  lvl~ : Int32 = 0,
  info : InfoTree,
) -> @lib.Pp {
  guard lvl >= 0 else { abort("Trace.pr_info: negative level") }
  Info::print(env, sigma, Info::collapse(lvl, info))
}

// Non-logical state ------------------------------------------------------------------

///|
/// Proofview.tclLIFT
pub fn[A] tcl_lift(m : NonLogical[A]) -> Tactic[A] {
  BackState::lift(m)
}

///|
/// Proofview.tclCHECKINTERRUPT
pub fn tcl_checkinterrupt() -> Tactic[Unit] {
  tcl_lift(NonLogical::make(() => @lib.Control::check_for_interrupt()))
}

///|
/// Proofview.wrap_exceptions: catchable errors raised by [f] become
/// failures.
pub fn[A] wrap_exceptions(f : () -> Tactic[A] raise) -> Tactic[A] raise {
  f() catch {
    e => if catchable_exception(e) { tcl_zero(e) } else { raise e }
  }
}

///|
/// Proofview.Notations.(<+>)
pub fn[A] tcl_plus(t1 : Tactic[A], t2 : Tactic[A]) -> Tactic[A] {
  tcl_or(t1, _ => t2)
}
