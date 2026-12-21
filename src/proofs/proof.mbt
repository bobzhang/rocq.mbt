// Port of proofs/proof.ml: the last essential tiles of interactive proofs.
// A proof deals with the focusing commands (including the braces and
// bullets), the shelf and the given up goals. A proof is made of:
// - a proofview: the current (focused) view;
// - a focus stack: the top of the stack contains the context in which to
//   unfocus the current view to a view focused with the rest of the stack,
//   together with a "focus kind" and a "focus condition" (to unfocus, one
//   needs to know the focus kind, and the condition must be met);
// - the given up goals (as long as there is one, the proof is not
//   completed).
//
// Deviations:
// - [Proof.t] is the struct [Proof]; its functions are [Proof::foo] (with
//   the OCaml argument order). [data] is [ProofData].
// - ['a focus_kind] is [FocusKind[A]], a [@clib.DynTag[A]] of a private
//   registry ([FocusKind = Dyn.Make ()]); creating two kinds with the same
//   name is an anomaly ([abort]) as in [Dyn.create]. The existential
//   [focus_element] stores the condition with its kind erased to the tag
//   id, and the information as a [@clib.Dyn].
// - [unfocus kind pr ()] has no trailing [unit] argument.
// - [Proof.abstract_hook] (a [Hook.t]) is set with [set_abstract_hook];
//   getting it unset is [assert false] in [Hook.get] ([abort]).
// - [abstract_args.using] is [using_] ([using] is reserved).
// - [List.hd] on an empty focus stack ([is_last_focus]) and the
//   [assert false] of [map_minus_one] / the [focus_id] index lookup abort.
//   [List.nth] with a negative index in [get_goal_context_gen] raises
//   [@clib.InvalidArgument("List.nth")] (not caught in OCaml); an index
//   past the end raises [NoSuchGoal(None)] as in OCaml.
// - [Exninfo] information is dropped.
// - The "Solve Unification Constraints" option and the error printers are
//   registered at initialisation.

///|
/// Proof.focus_kind
pub type FocusKind[A] = @clib.DynTag[A]

///|
let focus_kind_registry : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// Proof.new_focus_kind
pub fn[A] new_focus_kind(name : String) -> FocusKind[A] {
  focus_kind_registry.create(name) catch {
    _ => abort("Anomaly: Dyn.create: already declared dynamic " + name)
  }
}

///|
priv enum Reason {
  NotThisWay
  AlreadyNoFocus
}

///|
priv enum Unfocusable {
  Cannot(Reason)
  Loose
  Strict
}

///|
/// Proof.focus_condition: to be authorized to unfocus one must meet the
/// condition prescribed by the action which focused. Conditions always
/// carry a focus kind, and inherit their type parameter from it.
pub enum FocusCondition[A] {
  CondNo(Bool, FocusKind[A])
  CondDone(Bool, FocusKind[A])
  CondEndStack(FocusKind[A]) // loose_end is false here
}

///|
/// A focus condition whose kind is erased to its tag id.
priv enum AnyFocusCond {
  ACondNo(Bool, Int32)
  ACondDone(Bool, Int32)
  ACondEndStack(Int32)
}

///|
fn[A] erase_cond(c : FocusCondition[A]) -> AnyFocusCond {
  match c {
    CondNo(b, k) => ACondNo(b, k.id())
    CondDone(b, k) => ACondDone(b, k.id())
    CondEndStack(k) => ACondEndStack(k.id())
  }
}

///|
fn kind_of_cond(c : AnyFocusCond) -> Int32 {
  match c {
    ACondNo(_, k) | ACondDone(_, k) | ACondEndStack(k) => k
  }
}

///|
/// Proof.CannotUnfocusThisWay
pub(all) suberror CannotUnfocusThisWay

///|
/// Proof.NoSuchGoals: cannot focus on non-existing subgoals.
pub(all) suberror NoSuchGoals {
  NoSuchGoals(Int32, Int32)
}

///|
/// Proof.NoSuchGoal
pub(all) suberror NoSuchGoal {
  NoSuchGoal(@library.Qualid?)
}

///|
/// Proof.FullyUnfocused
pub(all) suberror FullyUnfocused

///|
fn test_cond(
  c : AnyFocusCond,
  k1 : Int32,
  pw : @engine.Proofview,
) -> Unfocusable {
  match c {
    ACondNo(_, k) if k == k1 => Strict
    ACondNo(true, _) => Loose
    ACondNo(false, _) => Cannot(NotThisWay)
    ACondDone(_, k) if k == k1 && @engine.finished(pw) => Strict
    ACondDone(true, _) => Loose
    ACondDone(false, _) => Cannot(NotThisWay)
    ACondEndStack(k) if k == k1 => Strict
    ACondEndStack(_) => Cannot(AlreadyNoFocus)
  }
}

///|
/// Proof.no_cond: only checks that the unfocusing command uses the right
/// [focus_kind]. If [loose_end] (default [false]) is [true], then if the
/// [focus_kind] doesn't match, then unfocusing can occur, provided it
/// unfocuses an earlier focus.
pub fn[A] no_cond(
  loose_end~ : Bool = false,
  k : FocusKind[A],
) -> FocusCondition[A] {
  CondNo(loose_end, k)
}

///|
/// Proof.done_cond: checks that the unfocusing command uses the right
/// [focus_kind] and that the focused proofview is complete.
pub fn[A] done_cond(
  loose_end~ : Bool = false,
  k : FocusKind[A],
) -> FocusCondition[A] {
  CondDone(loose_end, k)
}

///|
priv struct FocusElt {
  cond : AnyFocusCond
  inf : @clib.Dyn
  ctx : @engine.FocusContext
}

///|
/// Proof.t
struct Proof {
  /// Current focused proofview
  proofview : @engine.Proofview
  /// Entry for the proofview
  entry : @engine.Entry
  /// History of the focusings, provides information on how to unfocus the
  /// proof and the extra information stored while focusing. The list is
  /// empty when the proof is fully unfocused.
  focus_stack : @list.List[FocusElt]
  /// the name of the theorem whose proof is being constructed
  name : String
  /// Universe polymorphism
  poly : @engine.PolyFlags
  typing_flags : @kernel.TypingFlags?
}

///|
/// spiwack: beware, the bottom of the stack is used by [Proof] internally,
/// and should not be exposed.
fn map_minus_one(
  sigma : @engine.EvarMap,
  l : @list.List[FocusElt],
) -> @list.List[(@list.List[Int32], @list.List[Int32])] {
  match l {
    Empty => abort("Proof.map_minus_one: empty focus stack")
    More(_, tail=Empty) => @list.List([])
    More(a, tail=l) =>
      map_minus_one(sigma, l).prepend(@engine.focus_context(sigma, a.ctx))
  }
}

///|
fn unroll_focus(
  pv : @engine.Proofview,
  stk : @list.List[FocusElt],
) -> @engine.Proofview {
  stk.fold(init=pv, (pv, f) => @engine.unfocus(f.ctx, pv))
}

///|
/// Proof.is_done: a proof is considered completed even if its still
/// focused, if the focus doesn't hide any goal (this does not require that
/// all evars have been solved).
pub fn Proof::is_done(self : Proof) -> Bool {
  @engine.finished(self.proofview) &&
  @engine.finished(unroll_focus(self.proofview, self.focus_stack))
}

///|
/// Proof.partial_proof: the list of partial proofs to initial goals.
pub fn Proof::partial_proof(self : Proof) -> @list.List[@kernel.Constr] {
  @engine.partial_proof(self.entry, self.proofview)
}

// The following functions implement the basic internal mechanisms of
// proofs, they are not meant to be exported.

///|
fn[A] push_focus(
  cond : FocusCondition[A],
  inf : A,
  context : @engine.FocusContext,
  pr : Proof,
) -> Proof {
  let k = match cond {
    CondNo(_, k) | CondDone(_, k) | CondEndStack(k) => k
  }
  {
    ..pr,
    focus_stack: pr.focus_stack.prepend({
      cond: erase_cond(cond),
      inf: @clib.Dyn::inj(inf, k),
      ctx: context,
    }),
  }
}

///|
/// The kind of the next focusing step.
fn cond_of_focus(pr : Proof) -> AnyFocusCond raise FullyUnfocused {
  match pr.focus_stack {
    More(f, ..) => f.cond
    Empty => raise FullyUnfocused
  }
}

///|
/// Pop and read the last [focus_context] on the focus stack.
fn pop_focus(pr : Proof) -> (Proof, FocusElt) raise FullyUnfocused {
  match pr.focus_stack {
    More(focus, tail=other_focuses) =>
      ({ ..pr, focus_stack: other_focuses, }, focus)
    Empty => raise FullyUnfocused
  }
}

///|
/// Focuses the proof [pr] between indices [i] and [j].
fn[A] focus_ij(
  cond : FocusCondition[A],
  inf : A,
  i : Int32,
  j : Int32,
  pr : Proof,
) -> Proof raise @engine.IndexOutOfRange {
  let (focused, context) = @engine.focus(i, j, pr.proofview)
  let pr = push_focus(cond, inf, context, pr)
  { ..pr, proofview: focused, }
}

///|
/// Unfocuses the proof [pr], raises [FullyUnfocused] if the proof is
/// already fully unfocused. Does not care about the condition of the
/// current focus.
fn unfocus_top(pr : Proof) -> Proof raise FullyUnfocused {
  let (pr, fe) = pop_focus(pr)
  { ..pr, proofview: @engine.unfocus(fe.ctx, pr.proofview), }
}

///|
/// Proof.focus: focuses on the [i]th subgoal.
pub fn[A] Proof::focus(
  cond : FocusCondition[A],
  inf : A,
  i : Int32,
  pr : Proof,
) -> Proof raise NoSuchGoals {
  focus_ij(cond, inf, i, i, pr) catch {
    IndexOutOfRange => raise NoSuchGoals(i, i)
  }
}

///|
/// Proof.focus_id: focus on the goal named [id].
pub fn[A] Proof::focus_id(
  cond : FocusCondition[A],
  inf : A,
  id : @library.Qualid,
  pr : Proof,
) -> Proof raise {
  let (focused_goals, evar_map) = @engine.proofview(pr.proofview)
  match evar_map.evar_key(id) {
    Some(ev) =>
      match index_of(ev, focused_goals) {
        // goal is already under focus
        Some(i) => focus_ij(cond, inf, i, i, pr)
        None =>
          if evar_map.mem_shelf(ev) {
            // goal is on the shelf, put it in focus
            let proofview = @engine.unshelve(
              @list.List::singleton(ev),
              pr.proofview,
            )
            let pr = { ..pr, proofview, }
            let (focused_goals, _) = @engine.proofview(pr.proofview)
            let i = match index_of(ev, focused_goals) {
              // Now we know that this will succeed
              Some(i) => i
              None => abort("Proof.focus_id: unshelved goal not focused")
            }
            focus_ij(cond, inf, i, i, pr)
          } else {
            raise CannotUnfocusThisWay
          }
      }
    None => raise NoSuchGoal(Some(id))
  }
}

///|
/// CList.index_opt Evar.equal (1-based)
fn index_of(ev : Int32, l : @list.List[Int32]) -> Int32? {
  let mut i = 1
  for x in l {
    if x == ev {
      return Some(i)
    }
    i = i + 1
  }
  None
}

///|
/// Proof.unfocus: raises [FullyUnfocused] if the proof is not focused,
/// [CannotUnfocusThisWay] if the unfocusing condition is not met.
pub fn[A] Proof::unfocus(kind : FocusKind[A], pr : Proof) -> Proof raise {
  let cond = cond_of_focus(pr)
  match test_cond(cond, kind.id(), pr.proofview) {
    Cannot(NotThisWay) => raise CannotUnfocusThisWay
    Cannot(AlreadyNoFocus) => raise FullyUnfocused
    Strict => unfocus_top(pr)
    Loose =>
      try {
        let pr = unfocus_top(pr)
        Proof::unfocus(kind, pr)
      } catch {
        FullyUnfocused => raise CannotUnfocusThisWay
        e => raise e
      }
  }
}

///|
/// Proof.NoSuchFocus (no handler: should not be allowed to reach toplevel)
pub(all) suberror NoSuchFocus

///|
fn[A] get_in_focus_stack(
  kind : FocusKind[A],
  stack : @list.List[FocusElt],
) -> A raise NoSuchFocus {
  for f in stack {
    if kind_of_cond(f.cond) == kind.id() {
      match f.inf.prj(kind) {
        Some(inf) => return inf
        None => abort("Proof.get_in_focus_stack: ill-typed focus information")
      }
    }
  }
  raise NoSuchFocus
}

///|
/// Proof.get_at_focus: the information stored at the closest focus point of
/// kind [kind]. Raises [NoSuchFocus] if there is no focus point of this
/// kind.
pub fn[A] Proof::get_at_focus(
  kind : FocusKind[A],
  pr : Proof,
) -> A raise NoSuchFocus {
  get_in_focus_stack(kind, pr.focus_stack)
}

///|
/// Proof.is_last_focus: check if the most recent focus is of kind [kind].
pub fn[A] Proof::is_last_focus(kind : FocusKind[A], pr : Proof) -> Bool {
  match pr.focus_stack {
    More(f, ..) => kind_of_cond(f.cond) == kind.id()
    Empty => abort("Proof.is_last_focus: List.hd on an empty focus stack")
  }
}

///|
/// Proof.no_focused_goal: [true] if there is no goal under focus.
pub fn Proof::no_focused_goal(self : Proof) -> Bool {
  @engine.finished(self.proofview)
}

///|
/// Proof.maximal_unfocus
pub fn[A] Proof::maximal_unfocus(k : FocusKind[A], p : Proof) -> Proof raise {
  if p.no_focused_goal() {
    Proof::maximal_unfocus(k, Proof::unfocus(k, p)) catch {
      FullyUnfocused | CannotUnfocusThisWay => p
      e => raise e
    }
  } else {
    p
  }
}

// Brackets "{" and "}"

///|
/// Proof.abstract_args
pub(all) struct AbstractArgs {
  transparent : Bool
  using_ : String?
}

///|
/// "{" focuses on the first goal, "n: {" focuses on the n-th goal; "}"
/// unfocuses, provided that the proof of the goal has been completed.
let subproof_kind : FocusKind[(AbstractArgs, Int32, Int32)?] = new_focus_kind(
  "subproof",
)

///|
let subproof_cond : FocusCondition[(AbstractArgs, Int32, Int32)?] = done_cond(
  subproof_kind,
)

///|
/// Proof.subproof_select
pub(all) enum SubproofSelect {
  SubproofNth(Int32)
  SubproofId(@library.Qualid)
  SubproofAbstract(AbstractArgs)
}

///|
/// Proof.start_subproof
pub fn Proof::start_subproof(gln : SubproofSelect, p : Proof) -> Proof raise {
  match gln {
    SubproofNth(n) => Proof::focus(subproof_cond, None, n, p)
    SubproofId(id) => Proof::focus_id(subproof_cond, None, id, p)
    SubproofAbstract(args) => {
      let (focused_goals, _) = @engine.proofview(p.proofview)
      match focused_goals {
        Empty => raise NoSuchGoals(1, 1)
        More(g, ..) => {
          let tac = @engine.tcl_focus(
            1,
            1,
            // some way to say "don't worry about this evar" would be nice,
            // currently when it's the last goal in the proof it says "some
            // existentials remain" between the solving tactic and the "}"
            @engine.tcl_bind(@engine.PvUnsafe::tcl_setgoals(@list.List([])), _ => {
              @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
                let evi = sigma.find_undefined(g)
                let (sigma, g2) = sigma.new_pure_evar(
                  relevance=@engine.evar_relevance(evi),
                  @engine.evar_filtered_hyps(evi),
                  @engine.evar_concl(evi),
                )
                @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
                  @engine.tcl_bind(
                    @engine.PvUnsafe::tcl_setgoals(
                      @list.List::singleton(@engine.with_empty_state(g2)),
                    ),
                    _ => @engine.tcl_unit(g2),
                  )
                })
              })
            }),
          )
          let (g2, pr, _, _, _) = @engine.apply(
            name=p.name,
            poly=p.poly,
            @library.Global::env(),
            tac,
            p.proofview,
          )
          let p = { ..p, proofview: pr, }
          Proof::focus(subproof_cond, Some((args, g, g2)), 1, p)
        }
      }
    }
  }
}

///|
let abstract_hook_ref : Ref[
  ((AbstractArgs, @engine.Tactic[Unit]) -> @engine.Tactic[Unit])?,
] = Ref(None)

///|
/// [Hook.set Proof.abstract_hook]: the implementation of [abstract] used by
/// [end_subproof] (installed by the tactics layer).
pub fn set_abstract_hook(
  f : (AbstractArgs, @engine.Tactic[Unit]) -> @engine.Tactic[Unit],
) -> Unit {
  abstract_hook_ref.val = Some(f)
}

///|
fn abstract_v() -> (AbstractArgs, @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  match abstract_hook_ref.val {
    Some(f) => f
    None => abort("Proof.abstract_hook: Hook.get on an unset hook")
  }
}

///|
/// Proof.end_subproof
pub fn Proof::end_subproof(p0 : Proof) -> Proof raise {
  let p = Proof::unfocus(subproof_kind, p0)
  let data = Proof::get_at_focus(subproof_kind, p0) catch {
    // unfocus should have failed
    NoSuchFocus => abort("Proof.end_subproof: no subproof focus")
  }
  match data {
    None => p
    Some((args, g, g2)) => {
      let tac = @engine.tcl_then(
        @engine.PvUnsafe::tcl_newgoals(
          before=true,
          @list.List::singleton(@engine.with_empty_state(g)),
        ),
        @engine.tcl_focus(
          1,
          1,
          abstract_v()(
            args,
            // [gl] is a clone of [g] generated by abstract internals
            @engine.Goal::enter_one(loc="Proof.end_subproof", gl => {
              let sigma = @engine.Goal::sigma(gl)
              let evi = match sigma.find_defined(g2) {
                Some(evi) => evi
                None =>
                  @lib.user_err(
                    @lib.str(
                      "Cannot unfocus abstract block: proof not complete.",
                    ),
                  )
              }
              let c = @engine.mk_evar((g2, @engine.evar_identity_subst(evi)))
              let sigma = sigma.define_(@engine.Goal::goal(gl), c)
              @engine.tcl_then(
                @engine.PvUnsafe::tcl_evars(sigma),
                @engine.PvUnsafe::tcl_setgoals(@list.List([])),
              )
            }),
          ),
        ),
      )
      let (_, pr, _, _, _) = @engine.apply(
        name=p.name,
        poly=p.poly,
        @library.Global::env(),
        tac,
        p.proofview,
      )
      { ..p, proofview: pr, }
    }
  }
}

// Proof Creation/Termination

///|
/// [end_of_stack] is unfocused by return to close every loose focus.
let end_of_stack_kind : FocusKind[Unit] = new_focus_kind("end_of_stack")

///|
let end_of_stack : FocusCondition[Unit] = CondEndStack(end_of_stack_kind)

///|
/// Proof.unfocused: [true] when the proof is fully unfocused.
pub fn Proof::unfocused(self : Proof) -> Bool {
  Proof::is_last_focus(end_of_stack_kind, self)
}

///|
/// Proof.unfocus_all: unfocus everything (fail if not allowed).
pub fn Proof::unfocus_all(self : Proof) -> Proof raise {
  Proof::unfocus(end_of_stack_kind, self)
}

///|
/// Proof.start
pub fn Proof::start(
  name~ : String,
  poly~ : @engine.PolyFlags,
  typing_flags? : @kernel.TypingFlags,
  sigma : @engine.EvarMap,
  goals : @list.List[(@kernel.Env, @kernel.Constr)],
) -> Proof raise {
  let (entry, proofview) = @engine.proofview_init(sigma, goals)
  let pr : Proof = {
    proofview,
    entry,
    focus_stack: @list.List([]),
    name,
    poly,
    typing_flags,
  }
  focus_ij(end_of_stack, (), 1, goals.length(), pr)
}

///|
/// Proof.dependent_start
pub fn Proof::dependent_start(
  name~ : String,
  poly~ : @engine.PolyFlags,
  typing_flags? : @kernel.TypingFlags,
  goals : @engine.Telescope,
) -> Proof raise {
  let (entry, proofview) = @engine.dependent_init(goals)
  let pr : Proof = {
    proofview,
    entry,
    focus_stack: @list.List([]),
    name,
    poly,
    typing_flags,
  }
  let number_of_goals = @engine.initial_goals(pr.entry).length()
  focus_ij(end_of_stack, (), 1, number_of_goals, pr)
}

///|
/// Proof.compact
pub fn Proof::compact(self : Proof) -> Proof {
  let (entry, proofview) = @engine.compact(self.entry, self.proofview)
  { ..self, proofview, entry, }
}

///|
/// Proof.update_sigma_univs: lifts [UState.update_sigma_univs] to the
/// proof.
pub fn Proof::update_sigma_univs(
  ugraph : @kernel.UGraph,
  p : Proof,
) -> Proof raise {
  let proofview = @engine.PvUnsafe::update_sigma_univs(ugraph, p.proofview)
  { ..p, proofview, }
}

///|
/// Proof.run_tactic: the returned boolean signals whether an unsafe tactic
/// has been used (in which case it is [false]).
pub fn[A] Proof::run_tactic(
  env : @kernel.Env,
  tac : @engine.Tactic[A],
  pr : Proof,
) -> (Proof, (@kernel.Env, Bool, @engine.InfoTree), A) raise {
  let tac = @engine.tcl_bind(
    // include the future goals in the shelf
    @engine.with_shelf(tac),
    sv => {
      @engine.tcl_then(
        @engine.PvUnsafe::tcl_newshelved(sv.0),
        @engine.tcl_unit(sv.1),
      )
    },
  )
  let (result, proofview, env, status, info_trace) = @engine.apply(
    name=pr.name,
    poly=pr.poly,
    env,
    tac,
    pr.proofview,
  )
  let sigma = @engine.proofview_return(proofview)
  // cleanup any shelved goals that got defined (this is only useful for
  // goals that were already in the shelf, tclNEWSHELVED filters out defined
  // goals instead of adding them)
  let proofview = @engine.filter_shelf(ev => sigma.is_undefined(ev), proofview)
  ({ ..pr, proofview, }, (env, status, info_trace), result)
}

// Commands

///|
/// Proof.unshelve: remove all the goals from the shelf and adds them at the
/// end of the focused goals.
pub fn Proof::unshelve(self : Proof) -> Proof {
  let sigma = @engine.proofview_return(self.proofview)
  let shelf = @list.List(sigma.shelf())
  let proofview = @engine.unshelve(shelf, self.proofview)
  { ..self, proofview, }
}

///|
/// Proof.background_subgoals: all the subgoals of the proof, including
/// those which are not focused.
pub fn Proof::background_subgoals(self : Proof) -> @list.List[Int32] {
  let (it, _) = @engine.proofview(
    unroll_focus(self.proofview, self.focus_stack),
  )
  it
}

///|
/// Proof.all_goals: the set of all goals in the proof.
pub fn Proof::all_goals(self : Proof) -> @sorted_set.SortedSet[Int32] {
  let add = (gs : @list.List[Int32], set : @sorted_set.SortedSet[Int32]) => {
    gs.fold(init=set, (s, g) => s.insert(g))
  }
  let { goals, stack, sigma, .. } = self.data()
  let set = add(goals, @sorted_set.SortedSet::empty())
  let set = stack.fold(init=set, (s, gs) => add(gs.0, add(gs.1, s)))
  let set = add(@list.List(sigma.shelf()), set)
  let set = sigma.given_up().union(set)
  let bgoals = self.background_subgoals()
  add(bgoals, set)
}

///|
/// Proof.data
pub struct ProofData {
  /// A representation of the evar_map
  sigma : @engine.EvarMap
  /// Focused goals
  goals : @list.List[Int32]
  /// Entry for the proofview
  entry : @engine.Entry
  /// A representation of the focus stack
  stack : @list.List[(@list.List[Int32], @list.List[Int32])]
  /// The name of the theorem whose proof is being constructed
  name : String
  /// Universe polymorphism
  poly : @engine.PolyFlags
}

///|
/// Proof.data
pub fn Proof::data(self : Proof) -> ProofData {
  let (goals, sigma) = @engine.proofview(self.proofview)
  let stack = map_minus_one(sigma, self.focus_stack)
  { sigma, goals, entry: self.entry, stack, name: self.name, poly: self.poly, }
}

///|
fn pr_goal(e : Int32) -> @lib.Pp {
  @lib.str("GOAL:") + @lib.int(e)
}

///|
/// Proof.goal_uid: a unique identifier for each goal, containing no space.
pub fn goal_uid(e : Int32) -> String {
  e.to_string()
}

///|
/// Proof.pr_proof
pub fn Proof::pr_proof(self : Proof) -> @lib.Pp {
  let { goals: fg_goals, stack: bg_goals, sigma, .. } = self.data()
  let entry = @engine.partial_proof(self.entry, self.proofview)
  let pr_goal_list = (l : @list.List[Int32]) => {
    @lib.prlist_with_sep(@lib.spc, pr_goal, l)
  }
  let aux = bg_goals.fold(init=pr_goal_list(fg_goals), (acc, ba) => {
    let (before, after) = ba
    pr_goal_list(before) +
    @lib.spc() +
    @lib.str("{") +
    acc +
    @lib.str("}") +
    @lib.spc() +
    pr_goal_list(after)
  })
  let env = @library.Global::env()
  @lib.str("[") +
  @lib.str("focus structure: ") +
  aux +
  @lib.str(";") +
  @lib.spc() +
  @lib.str("shelved: ") +
  pr_goal_list(@list.List(sigma.shelf())) +
  @lib.str(";") +
  @lib.spc() +
  @lib.str("given up: ") +
  pr_goal_list(@list.from_iter(sigma.given_up().iter())) +
  @lib.spc() +
  @lib.str("partial proof: ") +
  @lib.prlist_with_sep(
    @lib.spc,
    c => @engine.Internal::print_constr_env(env, sigma, c),
    entry,
  ) +
  @lib.str("]")
}

///|
let use_unification_heuristics_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Solve", "Unification", "Constraints"],
  value=true,
) catch {
  e =>
    abort(
      "Proof: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// Proof.use_unification_heuristics: option telling if unification
/// heuristics should be used.
pub fn use_unification_heuristics() -> Bool {
  (use_unification_heuristics_getter.get)()
}

///|
/// Proof.SuggestNoSuchGoals
pub(all) suberror SuggestNoSuchGoals {
  SuggestNoSuchGoals(Int32, Proof)
}

///|
/// Proof.FailedConstraints
pub(all) suberror FailedConstraints {
  FailedConstraints(Error)
}

///|
fn proof_solve_constraints() -> @engine.Tactic[Unit] {
  @engine.tcl_or(solve_constraints(), e => {
    @engine.tcl_zero(FailedConstraints(e))
  })
}

///|
/// Proof.solve: [solve (select_nth n) tac] applies tactic [tac] to the
/// [n]th subgoal of the current focused proof. [solve SelectAll tac]
/// applies [tac] to all subgoals.
pub fn Proof::solve(
  with_end_tac? : @engine.Tactic[Unit],
  env : @kernel.Env,
  gi : GoalSelect,
  info_lvl : Int32?,
  tac : @engine.Tactic[Unit],
  pr : Proof,
) -> (Proof, Bool) raise {
  let tac = match with_end_tac {
    None => tac
    Some(etac) => @engine.tcl_then(tac, etac)
  }
  let tac = match info_lvl {
    None => tac
    Some(_) => @engine.PvTrace::record_info_trace(tac)
  }
  let nosuchgoal : @engine.Tactic[Unit] = @engine.tcl_zero(
    SuggestNoSuchGoals(1, pr),
  )
  let tac = tcl_select(nosuchgoal~, gi, tac)
  let tac = if use_unification_heuristics() {
    @engine.tcl_then(tac, proof_solve_constraints())
  } else {
    tac
  }
  let env = env.update_typing_flags(typing_flags?=pr.typing_flags)
  let (p, (env, status, info), _) = Proof::run_tactic(env, tac, pr)
  let sigma = p.data().sigma
  match info_lvl {
    None => ()
    Some(i) =>
      @lib.Feedback::msg_info(
        @lib.hov(0, @engine.PvTrace::pr_info(env, sigma, lvl=i, info)),
      )
  }
  (p, status)
}

///|
/// Proof.get_goal_context_gen
pub fn Proof::get_goal_context_gen(
  self : Proof,
  i : Int32,
) -> (@engine.EvarMap, @kernel.Env) raise {
  let { sigma, goals, .. } = self.data()
  if i - 1 < 0 {
    raise @clib.InvalidArgument("List.nth")
  }
  let goal = match goals.nth(i - 1) {
    Some(g) => g
    None => raise NoSuchGoal(None)
  }
  let env = @engine.evar_filtered_env(
    @library.Global::env(),
    sigma.find_undefined(goal),
  )
  (sigma, env)
}

///|
/// Proof.get_proof_context: the goal context for the first subgoal of the
/// proof.
pub fn Proof::get_proof_context(
  self : Proof,
) -> (@engine.EvarMap, @kernel.Env) raise {
  self.get_goal_context_gen(1) catch {
    NoSuchGoal(_) => {
      // No more focused goals
      let { sigma, .. } = self.data()
      (sigma, @library.Global::env())
    }
    e => raise e
  }
}

///|
/// Proof.purge_side_effects
pub fn Proof::purge_side_effects(self : Proof) -> (Proof, @engine.SideEffects) {
  let (proofview, eff) = @engine.PvUnsafe::purge_side_effects(self.proofview)
  ({ ..self, proofview, }, eff)
}

///|
/// Proof.ProofUsingClearDependency (exposed for printing)
pub(all) suberror ProofUsingClearDependency {
  ProofUsingClearDependency(
    @kernel.Env,
    @engine.EvarMap,
    String,
    @engine.ClearDependencyErrorKind,
    @kernel.GlobRef?,
  )
}

///|
/// Proof.set_used_variables: clears variables not in [kept] from the proof
/// terms, with an error if this is impossible (eg "#[refine]" with the
/// refine term using a forbidden variable).
pub fn Proof::set_used_variables(
  env : @kernel.Env,
  kept~ : @sorted_set.SortedSet[String],
  p : Proof,
) -> Proof raise {
  let to_clear = env.named_context_val().ids().difference(kept)
  if to_clear.is_empty() {
    p
  } else {
    let entry = @engine.initial_goals(p.entry)
    let err : @engine.ClearDependencyErrorKind = OccurHypInSimpleClause(None)
    let tac = @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let mut sigma = sigma
      for e in entry {
        let (_, body, _) = e
        sigma = @engine.check_and_clear_in_constr(
          env, sigma, err, to_clear, body,
        ) catch {
          @engine.ClearDependencyError(id, err, gr) =>
            raise ProofUsingClearDependency(env, sigma, id, err, gr)
          e => raise e
        }
      }
      @engine.PvUnsafe::tcl_evarsadvance(sigma)
    })
    let (p, _, _) = Proof::run_tactic(env, tac, p)
    p
  }
}

///|
fn init_proof() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      CannotUnfocusThisWay =>
        Some(
          @lib.str("This proof is focused, but cannot be unfocused this way"),
        )
      NoSuchGoals(i, j) if i == j =>
        Some(@lib.str("[Focus] No such goal (") + @lib.int(i) + @lib.str(")."))
      NoSuchGoals(i, j) =>
        Some(
          @lib.str("[Focus] Not every goal in range [") +
          @lib.int(i) +
          @lib.str(",") +
          @lib.int(j) +
          @lib.str("] exist."),
        )
      NoSuchGoal(Some(id)) =>
        Some(
          @lib.str("[Focus] No such goal: ") +
          @library.pr_qualid(id) +
          @lib.str("."),
        )
      NoSuchGoal(None) => Some(@lib.str("[Focus] No such goal."))
      FullyUnfocused => Some(@lib.str("The proof is not focused"))
      _ => None
    }
  })
  @lib.CErrors::register_handler(e => {
    match e {
      FailedConstraints(e) =>
        Some(
          @lib.CErrors::print(e) +
          @lib.spc() +
          @lib.hov(
            1,
            @lib.str("(while solving unification constraints,") +
            @lib.spc() +
            @lib.str("see flag \"Solve Unification Constraints\")"),
          ),
        )
      _ => None
    }
  })
}
