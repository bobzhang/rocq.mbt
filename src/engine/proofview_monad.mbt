// Port of engine/proofview_monad.ml: the datatypes used as internal states
// by the tactic monad, and the specialisation of [Logic_monad] to them.
//
// Notes on the port:
// - Module [Trace] is the namespace [Trace] (trees / forests of messages
//   built incrementally); [Info] is the namespace [Info] with the tag type
//   [InfoTag].
// - [StateStore] is the package [Store] ([store_empty] is
//   [StateStore.empty]).
// - [P] is: [PEnv] (read-only part [e]), [Bool] (writer [w], the
//   safe/unsafe status), [PState] = [(Proofview, Env)] (state [s]) and
//   [InfoState] (update part [u]); the monoid structure is [p_param].
// - The lenses [Pv], [Solution], [Comb], [Env], [Status], [InfoL] are
//   namespaces of functions; [Env] is named [EnvL] (to avoid confusion
//   with [@kernel.Env]).

// Trees/forest for traces ---------------------------------------------------------

///|
/// Proofview_monad.Trace.tree: a message standing for a list of more
/// precise messages.
pub(all) enum TraceTree[A] {
  Seq(A, @list.List[TraceTree[A]])
}

///|
/// Proofview_monad.Trace.forest
pub type TraceForest[A] = @list.List[TraceTree[A]]

///|
/// Proofview_monad.Trace.incr: an intermediary structure to build a trace
/// incrementally (nodes are built from right to left).
pub struct TraceIncr[A] {
  head : TraceForest[A]
  opened : @list.List[TraceTree[A]]
}

///|
/// Namespace for [Proofview_monad.Trace].
pub(all) struct Trace {}

///|
/// Trace.empty_incr
pub fn[A] Trace::empty_incr() -> TraceIncr[A] {
  { head: @list.List([]), opened: @list.List([]), }
}

///|
/// Trace.opn
pub fn[A] Trace::opn(a : A, s : TraceIncr[A]) -> TraceIncr[A] {
  { head: s.head, opened: s.opened.prepend(Seq(a, @list.List([]))), }
}

///|
/// Trace.close: it is the responsibility of the library builder not to use
/// [close] when no tag is open.
pub fn[A] Trace::close(s : TraceIncr[A]) -> TraceIncr[A] {
  match s.opened {
    More(a, tail=Empty) => { head: s.head.prepend(a), opened: @list.List([]), }
    More(a, tail=More(Seq(b, f), tail=opened)) =>
      { head: s.head, opened: opened.prepend(Seq(b, f.prepend(a))), }
    Empty => abort("Trace.close: no opened tag")
  }
}

///|
/// Trace.leaf
pub fn[A] Trace::leaf(a : A, s : TraceIncr[A]) -> TraceIncr[A] {
  Trace::close(Trace::opn(a, s))
}

///|
fn[A] trace_mirror(f : TraceForest[A]) -> TraceForest[A] {
  f.rev_map(trace_mirror_tree)
}

///|
fn[A] trace_mirror_tree(t : TraceTree[A]) -> TraceTree[A] {
  match t {
    Seq(a, f) => Seq(a, trace_mirror(f))
  }
}

///|
/// Trace.to_tree: it is the responsibility of the library builder to close
/// all the tags.
pub fn[A] Trace::to_tree(s : TraceIncr[A]) -> TraceForest[A] {
  match s.opened {
    Empty => trace_mirror(s.head)
    _ => abort("Trace.to_tree: unclosed tag")
  }
}

// State types --------------------------------------------------------------------------

///|
/// Proofview_monad.lazy_msg
pub type LazyMsg = () -> @lib.Pp

///|
/// Proofview_monad.Info.tag: the tags of the info trace.
pub(all) enum InfoTag {
  /// A simple message
  Msg(LazyMsg)
  /// A tactic call
  Tactic(LazyMsg)
  /// A call to [tclDISPATCH]/[tclEXTEND]
  Dispatch
  /// A special marker to delimit individual branch of a dispatch.
  DBranch
}

///|
/// Proofview_monad.Info.state
pub type InfoState = TraceIncr[InfoTag]

///|
/// Proofview_monad.Info.tree
pub type InfoTree = TraceForest[InfoTag]

///|
/// Namespace for [Proofview_monad.Info].
pub(all) struct Info {}

///|
fn pr_in_comments(m : LazyMsg) -> @lib.Pp {
  @lib.str("(* ") + m() + @lib.str(" *)")
}

///|
fn info_unbranch(t : TraceTree[InfoTag]) -> TraceForest[InfoTag] {
  match t {
    Seq(DBranch, brs) => brs
    _ => abort("Info.unbranch")
  }
}

///|
fn info_is_empty_branch(t : TraceTree[InfoTag]) -> Bool {
  match t {
    Seq(DBranch, Empty) => true
    _ => false
  }
}

///|
/// Dispatch with empty branches are (supposed to be) equivalent to [idtac]
/// which need not appear, so they are removed from the trace.
fn info_dispatch(brs : TraceForest[InfoTag]) -> TraceTree[InfoTag]? {
  if brs.all(info_is_empty_branch) {
    None
  } else {
    Some(Seq(Dispatch, brs))
  }
}

///|
fn info_constr(t : InfoTag, br : TraceForest[InfoTag]) -> TraceTree[InfoTag]? {
  match t {
    Dispatch => info_dispatch(br)
    t => Some(Seq(t, br))
  }
}

///|
fn info_compress_tree(t : TraceTree[InfoTag]) -> TraceTree[InfoTag]? {
  match t {
    Seq(t, f) => info_constr(t, info_compress(f))
  }
}

///|
fn info_compress(f : TraceForest[InfoTag]) -> TraceForest[InfoTag] {
  f.filter_map(info_compress_tree)
}

///|
/// [with_sep] is [true] when [Tactic m] must be printed with a trailing
/// semi-colon.
fn info_pr_tree(with_sep : Bool, t : TraceTree[InfoTag]) -> @lib.Pp {
  let tail = () => if with_sep { @lib.str(";") } else { @lib.mt() }
  match t {
    Seq(Msg(m), Empty) => pr_in_comments(m)
    Seq(Tactic(m), _) => m() + tail()
    Seq(Dispatch, brs) => info_pr_dispatch(brs) + tail()
    Seq(Msg(_), More(_)) | Seq(DBranch, _) => abort("Info.pr_tree")
  }
}

///|
fn info_pr_dispatch(brs : TraceForest[InfoTag]) -> @lib.Pp {
  let brs = brs.map(info_unbranch)
  match brs {
    More(br, tail=Empty) => info_pr_forest(br)
    _ => {
      let sep = () => @lib.spc() + @lib.str("|") + @lib.spc()
      let branches = @lib.prlist_with_sep(sep, info_pr_forest, brs)
      @lib.str("[>") + @lib.spc() + branches + @lib.spc() + @lib.str("]")
    }
  }
}

///|
fn info_pr_forest(f : TraceForest[InfoTag]) -> @lib.Pp {
  match f {
    Empty => @lib.mt()
    More(tr, tail=Empty) => info_pr_tree(false, tr)
    More(tr, tail=l) => info_pr_tree(true, tr) + info_pr_forest(l)
  }
}

///|
/// Info.print
pub fn Info::print(
  _env : @kernel.Env,
  _sigma : EvarMap,
  f : InfoTree,
) -> @lib.Pp {
  info_pr_forest(info_compress(f))
}

///|
fn info_collapse_tree(n : Int32, t : TraceTree[InfoTag]) -> InfoTree {
  match (n, t) {
    (0, t) => @list.List([t])
    (_, Seq(Tactic(_), Empty) as t) => @list.List([t])
    (n, Seq(Tactic(_), f)) => Info::collapse(n - 1, f)
    (n, Seq(Dispatch, brs)) =>
      @list.List([Seq(Dispatch, Info::collapse(n, brs))])
    (n, Seq(DBranch, br)) => @list.List([Seq(DBranch, Info::collapse(n, br))])
    (_, Seq(Msg(_), _) as t) => @list.List([t])
  }
}

///|
/// Info.collapse
pub fn Info::collapse(n : Int32, f : InfoTree) -> InfoTree {
  f.flat_map(t => info_collapse_tree(n, t))
}

// Goals with state --------------------------------------------------------------------

///|
/// Proofview_monad.goal_with_state
pub type GoalWithState = (Int32, Store)

///|
/// Proofview_monad.drop_state
pub fn drop_state(g : GoalWithState) -> Int32 {
  g.0
}

///|
/// Proofview_monad.get_state
pub fn get_state(g : GoalWithState) -> Store {
  g.1
}

///|
/// Proofview_monad.goal_with_state
pub fn goal_with_state(g : Int32, s : Store) -> GoalWithState {
  (g, s)
}

///|
/// Proofview_monad.with_empty_state
pub fn with_empty_state(g : Int32) -> GoalWithState {
  (g, store_empty)
}

///|
/// Proofview_monad.map_goal_with_state
pub fn map_goal_with_state(
  f : (Int32) -> Int32,
  g : GoalWithState,
) -> GoalWithState {
  (f(g.0), g.1)
}

///|
/// Proofview_monad.proofview: current [evar_map] together with the list
/// of focused goals.
pub(all) struct Proofview {
  solution : EvarMap
  comb : @list.List[GoalWithState]
}

// Instantiation of the logic monad --------------------------------------------------

///|
/// Proofview_monad.P.e: recording info trace or not, and proof data.
pub(all) struct PEnv {
  trace : Bool
  name : String
  poly : PolyFlags
}

///|
/// Proofview_monad.P.s
pub type PState = (Proofview, @kernel.Env)

///|
/// The monoid / pointed structure of [Proofview_monad.P]: the writer is the
/// safe/unsafe status (conjunction), the update part the info trace.
pub let p_param : LogicalParam[Bool, InfoState] = {
  wunit: true,
  wprod: (b1, b2) => b1 && b2,
  uunit: Trace::empty_incr(),
}

///|
/// Proofview_monad.Logical.t
pub type Proof[A] = Logical[A, PEnv, Bool, PState, InfoState]

// Lenses ----------------------------------------------------------------------------------

///|
/// Lens on the proofview.
pub(all) struct Pv {}

///|
/// Pv.get
pub fn Pv::get() -> Proof[Proofview] {
  BackState::map((p : PState) => p.0, logical_get())
}

///|
/// Pv.set
pub fn Pv::set(p : Proofview) -> Proof[Unit] {
  logical_modify(pe => (p, pe.1))
}

///|
/// Pv.modify
pub fn Pv::modify(f : (Proofview) -> Proofview raise) -> Proof[Unit] {
  logical_modify(pe => (f(pe.0), pe.1))
}

///|
/// Lens on the evar map of the proofview.
pub(all) struct Solution {}

///|
/// Solution.get
pub fn Solution::get() -> Proof[EvarMap] {
  BackState::map((pv : Proofview) => pv.solution, Pv::get())
}

///|
/// Solution.set
pub fn Solution::set(s : EvarMap) -> Proof[Unit] {
  Pv::modify(pv => { ..pv, solution: s, })
}

///|
/// Solution.modify
pub fn Solution::modify(f : (EvarMap) -> EvarMap raise) -> Proof[Unit] {
  Pv::modify(pv => { ..pv, solution: f(pv.solution), })
}

///|
/// Lens on the focused goals.
pub(all) struct Comb {}

///|
/// Comb.get
pub fn Comb::get() -> Proof[@list.List[GoalWithState]] {
  BackState::map((pv : Proofview) => pv.comb, Pv::get())
}

///|
/// Comb.set
pub fn Comb::set(c : @list.List[GoalWithState]) -> Proof[Unit] {
  Pv::modify(pv => { ..pv, comb: c, })
}

///|
/// Comb.modify
pub fn Comb::modify(
  f : (@list.List[GoalWithState]) -> @list.List[GoalWithState] raise,
) -> Proof[Unit] {
  Pv::modify(pv => { ..pv, comb: f(pv.comb), })
}

///|
/// Lens on the environment ([Proofview_monad.Env]).
pub(all) struct EnvL {}

///|
/// Env.get
pub fn EnvL::get() -> Proof[@kernel.Env] {
  BackState::map((p : PState) => p.1, logical_get())
}

///|
/// Env.set
pub fn EnvL::set(e : @kernel.Env) -> Proof[Unit] {
  logical_modify(pe => (pe.0, e))
}

///|
/// Env.modify
pub fn EnvL::modify(f : (@kernel.Env) -> @kernel.Env raise) -> Proof[Unit] {
  logical_modify(pe => (pe.0, f(pe.1)))
}

///|
/// Writer of the safe/unsafe status.
pub(all) struct Status {}

///|
/// Status.put
pub fn Status::put(s : Bool) -> Proof[Unit] {
  logical_put(p_param, s)
}

///|
/// Lens and utilities pertaining to the info trace.
pub(all) struct InfoL {}

///|
/// InfoL.recording
pub fn InfoL::recording() -> Proof[Bool] {
  BackState::map((e : PEnv) => e.trace, logical_current())
}

///|
/// InfoL.if_recording
pub fn InfoL::if_recording(t : Proof[Unit]) -> Proof[Unit] {
  BackState::bind(InfoL::recording(), r => {
    if r {
      t
    } else {
      BackState::return_(())
    }
  })
}

///|
/// InfoL.record_trace
pub fn[A] InfoL::record_trace(t : Proof[A]) -> Proof[A] {
  BackState::bind(logical_current(), s => {
    logical_local({ ..s, trace: true, }, t)
  })
}

///|
/// InfoL.raw_update
pub fn InfoL::raw_update(f : (InfoState) -> InfoState raise) -> Proof[Unit] {
  logical_update(f)
}

///|
/// InfoL.update
pub fn InfoL::update(f : (InfoState) -> InfoState raise) -> Proof[Unit] {
  InfoL::if_recording(InfoL::raw_update(f))
}

///|
/// InfoL.opn
pub fn InfoL::opn(a : InfoTag) -> Proof[Unit] {
  InfoL::update(s => Trace::opn(a, s))
}

///|
/// InfoL.close
pub fn InfoL::close() -> Proof[Unit] {
  InfoL::update(s => Trace::close(s))
}

///|
/// InfoL.leaf
pub fn InfoL::leaf(a : InfoTag) -> Proof[Unit] {
  InfoL::update(s => Trace::leaf(a, s))
}

///|
/// InfoL.tag
pub fn[A] InfoL::tag(a : InfoTag, t : Proof[A]) -> Proof[A] {
  BackState::bind(InfoL::recording(), r => {
    if r {
      BackState::seq(
        InfoL::raw_update(s => Trace::opn(a, s)),
        BackState::bind(t, x => {
          BackState::seq(
            InfoL::raw_update(s => Trace::close(s)),
            BackState::return_(x),
          )
        }),
      )
    } else {
      t
    }
  })
}
