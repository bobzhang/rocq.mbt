// Port of plugins/rtauto/proof_search.ml (+ proof_search.mli): the proof
// search of rtauto, a depth-first search in a contraction-free sequent
// calculus for intuitionistic propositional logic (with pruning of the
// steps whose subproofs do not use what they introduced), and its
// statistics.
//
// Deviations:
// - [Int.Map] / [Int.Set] are [@sorted_map.SortedMap[Int, _]] /
//   [@sorted_set.SortedSet[Int]]; [Fmap] (= [Map.Make (FOrd)]) is
//   [@sorted_map.SortedMap[Form, _]], whose [Compare] instance on [Form]
//   is [FOrd.compare] (Bot < Atom < Arrow < Conjunct < Disjunct), so the
//   maps iterate in OCaml's order. OCaml lists are [@list.List].
// - [choose] (which iterates over an [Int.Map] and escapes with the
//   exception [Here_is] on its first binding) returns the first binding as
//   an option; [Not_found] from [choose] / [Fmap.find] is [None].
// - The ['a with_deps] record is [WithDeps[A]]; the mutable statistics
//   record [s_info] is a private struct with mutable fields.
// - The option "Rtauto Pruning" ([declare_bool_option_and_ref] on a
//   constant key, which cannot fail) is the top-level [let rtauto_pruning]
//   (kept alive in init_order.mbt); [pruning ()] is [rtauto_pruning.get()].
// - [CErrors.anomaly] aborts ("Anomaly: ..."). [branching] raises
//   [@lib.Break] through [Control.check_for_interrupt].
// - OCaml evaluates list elements and tuple components right to left; the
//   only effects of the expressions concerned ([add_hyp], [append]) are
//   increments of the statistics counters, whose final values do not depend
//   on the order, so the elements are built left to right.

///|
/// [s_info]: statistics of the last proof search.
priv struct SInfo {
  mut created_steps : Int32 // node count
  mut pruned_steps : Int32
  mut created_branches : Int32 // path count
  mut pruned_branches : Int32
  mut created_hyps : Int32 // hyps count
  mut pruned_hyps : Int32
  mut branch_failures : Int32
  mut branch_successes : Int32
  mut nd_branching : Int32
}

///|
let s_info : SInfo = {
  created_steps: 0,
  pruned_steps: 0,
  created_branches: 0,
  pruned_branches: 0,
  created_hyps: 0,
  pruned_hyps: 0,
  branch_failures: 0,
  branch_successes: 0,
  nd_branching: 0,
}

///|
/// [reset_info ()]: resets the statistics.
pub fn reset_info() -> Unit {
  s_info.created_steps = 0
  s_info.pruned_steps = 0
  s_info.created_branches = 0
  s_info.pruned_branches = 0
  s_info.created_hyps = 0
  s_info.pruned_hyps = 0
  s_info.branch_failures = 0
  s_info.branch_successes = 0
  s_info.nd_branching = 0
}

///|
/// [let { Goptions.get = pruning } = declare_bool_option_and_ref
/// ~key:["Rtauto";"Pruning"] ~value:true ()]
let rtauto_pruning : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Rtauto", "Pruning"],
  value=true,
) catch {
  e => abort("Proof_search: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [pruning ()]
fn pruning() -> Bool {
  (rtauto_pruning.get)()
}

///|
/// [form]: the propositional formulas.
#derive(Eq, Debug)
pub(all) enum Form {
  Atom(Int32)
  Arrow(Form, Form)
  Bot
  Conjunct(Form, Form)
  Disjunct(Form, Form)
}

///|
/// [FOrd.compare] (the [Compare] instance of [Form])
fn ford_compare(x : Form, y : Form) -> Int32 {
  match (x, y) {
    (Bot, Bot) => 0
    (Bot, _) => -1
    (Atom(_), Bot) => 1
    (Atom(a1), Atom(a2)) => a1.compare(a2)
    (Atom(_), _) => -1
    (Arrow(_, _), Bot | Atom(_)) => 1
    (Arrow(f1, g1), Arrow(f2, g2)) => {
      let cmp = ford_compare(f1, f2)
      if cmp == 0 {
        ford_compare(g1, g2)
      } else {
        cmp
      }
    }
    (Arrow(_, _), _) => -1
    (Conjunct(_, _), Bot | Atom(_) | Arrow(_, _)) => 1
    (Conjunct(f1, g1), Conjunct(f2, g2)) => {
      let cmp = ford_compare(f1, f2)
      if cmp == 0 {
        ford_compare(g1, g2)
      } else {
        cmp
      }
    }
    (Conjunct(_, _), _) => -1
    (Disjunct(_, _), Bot | Atom(_) | Arrow(_, _) | Conjunct(_, _)) => 1
    (Disjunct(f1, g1), Disjunct(f2, g2)) => {
      let cmp = ford_compare(f1, f2)
      if cmp == 0 {
        ford_compare(g1, g2)
      } else {
        cmp
      }
    }
  }
}

///|
/// [Fmap] is ordered by [FOrd.compare].
pub impl Compare for Form with fn compare(x, y) {
  ford_compare(x, y)
}

///|
/// [sequent]
priv struct Sequent {
  rev_hyps : @sorted_map.SortedMap[Int32, Form]
  norev_hyps : @sorted_map.SortedMap[Int32, Form]
  size : Int32
  left : @sorted_map.SortedMap[Form, Int32]
  right : @sorted_map.SortedMap[Form, @list.List[(Int32, Form)]]
  cnx : @list.List[(Int32, Int32, Form, Form)]
  abs : Int32?
  gl : Form
}

///|
/// [add_one_arrow i f1 f2 m]
fn add_one_arrow(
  i : Int32,
  f1 : Form,
  f2 : Form,
  m : @sorted_map.SortedMap[Form, @list.List[(Int32, Form)]],
) -> @sorted_map.SortedMap[Form, @list.List[(Int32, Form)]] {
  match m.get(f1) {
    Some(l) => m.insert(f1, l.prepend((i, f2)))
    None => m.insert(f1, @list.singleton((i, f2)))
  }
}

///|
/// [proof]: the proof trees of the sequent calculus.
#derive(Eq, Debug)
pub(all) enum Proof {
  Ax(Int32)
  I_Arrow(Proof)
  E_Arrow(Int32, Int32, Proof)
  D_Arrow(Int32, Proof, Proof)
  E_False(Int32)
  I_And(Proof, Proof)
  E_And(Int32, Proof)
  D_And(Int32, Proof)
  I_Or_l(Proof)
  I_Or_r(Proof)
  E_Or(Int32, Proof, Proof)
  D_Or(Int32, Proof)
  Pop(Int32, Proof)
}

///|
/// [rule]
priv enum Rule {
  SAx(Int32)
  SI_Arrow
  SE_Arrow(Int32, Int32)
  SD_Arrow(Int32)
  SE_False(Int32)
  SI_And
  SE_And(Int32)
  SD_And(Int32)
  SI_Or_l
  SI_Or_r
  SE_Or(Int32)
  SD_Or(Int32)
}

///|
/// [add_step s sub]
fn add_step(s : Rule, sub : @list.List[Proof]) -> Proof {
  match (s, sub) {
    (SAx(i), Empty) => Ax(i)
    (SI_Arrow, More(p, tail=Empty)) => I_Arrow(p)
    (SE_Arrow(i, j), More(p, tail=Empty)) => E_Arrow(i, j, p)
    (SD_Arrow(i), More(p1, tail=More(p2, tail=Empty))) => D_Arrow(i, p1, p2)
    (SE_False(i), Empty) => E_False(i)
    (SI_And, More(p1, tail=More(p2, tail=Empty))) => I_And(p1, p2)
    (SE_And(i), More(p, tail=Empty)) => E_And(i, p)
    (SD_And(i), More(p, tail=Empty)) => D_And(i, p)
    (SI_Or_l, More(p, tail=Empty)) => I_Or_l(p)
    (SI_Or_r, More(p, tail=Empty)) => I_Or_r(p)
    (SE_Or(i), More(p1, tail=More(p2, tail=Empty))) => E_Or(i, p1, p2)
    (SD_Or(i), More(p, tail=Empty)) => D_Or(i, p)
    (_, _) => abort("Anomaly: add_step: wrong arity.")
  }
}

///|
/// ['a with_deps]
priv struct WithDeps[A] {
  dep_it : A
  dep_goal : Bool
  dep_hyps : @sorted_set.SortedSet[Int32]
}

///|
/// [slice]
priv struct Slice {
  proofs_done : @list.List[Proof]
  proofs_todo : @list.List[WithDeps[Sequent]]
  step : Rule
  needs_goal : Bool
  needs_hyps : @sorted_set.SortedSet[Int32]
  changes_goal : Bool
  creates_hyps : @sorted_set.SortedSet[Int32]
}

///|
/// [state]: a state of the search, either a proof or the sequent to prove
/// next with the stack of pending steps.
enum State {
  Complete(Proof)
  Incomplete(Sequent, @list.List[Slice])
}

///|
/// [project s]: the proof of a successful state.
pub fn project(s : State) -> Proof {
  match s {
    Complete(prf) => prf
    Incomplete(_, _) => abort("Anomaly: not a successful state.")
  }
}

///|
/// [pop n prf]
fn pop(n : Int32, prf : WithDeps[Proof]) -> WithDeps[Proof] {
  let nprf = match prf.dep_it {
    Pop(i, p) => Pop(i + n, p)
    p => Pop(n, p)
  }
  { ..prf, dep_it: nprf, }
}

///|
/// [fill stack proof]
fn fill(stack : @list.List[Slice], proof : WithDeps[Proof]) -> State {
  match stack {
    Empty => Complete(proof.dep_it)
    More(slice, tail=super_) =>
      if pruning() &&
        slice.proofs_done.is_empty() &&
        !(slice.changes_goal && proof.dep_goal) &&
        !slice.creates_hyps.any(i => proof.dep_hyps.contains(i)) {
        s_info.pruned_steps = s_info.pruned_steps + 1
        s_info.pruned_branches = s_info.pruned_branches +
          slice.proofs_todo.length()
        let created_here = slice.creates_hyps.length()
        s_info.pruned_hyps = s_info.pruned_hyps +
          slice.proofs_todo.fold(init=created_here, (sum, dseq) => {
            sum + dseq.dep_hyps.length()
          })
        fill(super_, pop(slice.creates_hyps.length(), proof))
      } else {
        let dep_hyps = slice.needs_hyps.union(
          proof.dep_hyps.difference(slice.creates_hyps),
        )
        let dep_goal = slice.needs_goal ||
          (!slice.changes_goal && proof.dep_goal)
        let proofs_done = slice.proofs_done.prepend(proof.dep_it)
        match slice.proofs_todo {
          Empty =>
            fill(super_, {
              dep_it: add_step(slice.step, proofs_done.rev()),
              dep_goal,
              dep_hyps,
            })
          More(current, tail=next) => {
            let nslice : Slice = {
              proofs_done,
              proofs_todo: next,
              step: slice.step,
              needs_goal: dep_goal,
              needs_hyps: dep_hyps,
              changes_goal: current.dep_goal,
              creates_hyps: current.dep_hyps,
            }
            Incomplete(current.dep_it, super_.prepend(nslice))
          }
        }
      }
  }
}

///|
/// [append stack (step, subgoals)]
fn append(
  stack : @list.List[Slice],
  step_subgoals : (WithDeps[Rule], @list.List[WithDeps[Sequent]]),
) -> State {
  let (step, subgoals) = step_subgoals
  s_info.created_steps = s_info.created_steps + 1
  match subgoals {
    Empty => {
      s_info.branch_successes = s_info.branch_successes + 1
      fill(stack, {
        dep_it: add_step(step.dep_it, @list.List([])),
        dep_goal: step.dep_goal,
        dep_hyps: step.dep_hyps,
      })
    }
    More(hd, tail=next) => {
      s_info.created_branches = s_info.created_branches + next.length()
      let slice : Slice = {
        proofs_done: @list.List([]),
        proofs_todo: next,
        step: step.dep_it,
        needs_goal: step.dep_goal,
        needs_hyps: step.dep_hyps,
        changes_goal: hd.dep_goal,
        creates_hyps: hd.dep_hyps,
      }
      Incomplete(hd.dep_it, stack.prepend(slice))
    }
  }
}

///|
/// [embed seq]
fn embed(seq : Sequent) -> WithDeps[Sequent] {
  { dep_it: seq, dep_goal: false, dep_hyps: @sorted_set.SortedSet::empty(), }
}

///|
/// [change_goal seq gl]
fn change_goal(seq : WithDeps[Sequent], gl : Form) -> WithDeps[Sequent] {
  { ..seq, dep_it: { ..seq.dep_it, gl, }, dep_goal: true, }
}

///|
/// [add_hyp seqwd f]
fn add_hyp(seqwd : WithDeps[Sequent], f : Form) -> WithDeps[Sequent] {
  s_info.created_hyps = s_info.created_hyps + 1
  let seq = seqwd.dep_it
  let num = seq.size + 1
  let left = seq.left.insert(f, num)
  let (cnx, right) = match seq.right.get(f) {
    Some(l) =>
      (
        l
        .rev()
        .fold(init=seq.cnx, (l0, if0) => l0.prepend((num, if0.0, f, if0.1))),
        seq.right.remove(f),
      )
    None => (seq.cnx, seq.right)
  }
  let nseq = match f {
    Bot => { ..seq, left, right, size: num, abs: Some(num), cnx, }
    Atom(_) => { ..seq, size: num, left, right, cnx, }
    Conjunct(_, _) | Disjunct(_, _) =>
      {
        ..seq,
        rev_hyps: seq.rev_hyps.insert(num, f),
        size: num,
        left,
        right,
        cnx,
      }
    Arrow(f1, f2) => {
      let (ncnx, nright) = match seq.left.get(f1) {
        Some(i) => (cnx.prepend((i, num, f1, f2)), right)
        None => (cnx, add_one_arrow(num, f1, f2, right))
      }
      match f1 {
        Conjunct(_, _) | Disjunct(_, _) =>
          {
            ..seq,
            rev_hyps: seq.rev_hyps.insert(num, f),
            size: num,
            left,
            right: nright,
            cnx: ncnx,
          }
        Arrow(_, _) =>
          {
            ..seq,
            norev_hyps: seq.norev_hyps.insert(num, f),
            size: num,
            left,
            right: nright,
            cnx: ncnx,
          }
        _ => { ..seq, size: num, left, right: nright, cnx: ncnx, }
      }
    }
  }
  { ..seqwd, dep_it: nseq, dep_hyps: seqwd.dep_hyps.insert(num), }
}

///|
/// [choose m]: the first binding of [m] ([None] for OCaml's [Not_found]).
fn choose(m : @sorted_map.SortedMap[Int32, Form]) -> (Int32, Form)? {
  for kv in m.iter() {
    return Some(kv)
  }
  None
}

///|
/// [search_or seq]
fn search_or(
  seq : Sequent,
) -> @list.List[(WithDeps[Rule], @list.List[WithDeps[Sequent]])] {
  match seq.gl {
    Disjunct(f1, f2) =>
      @list.List([
        (
          {
            dep_it: SI_Or_l,
            dep_goal: true,
            dep_hyps: @sorted_set.SortedSet::empty(),
          },
          @list.singleton(change_goal(embed(seq), f1)),
        ),
        (
          {
            dep_it: SI_Or_r,
            dep_goal: true,
            dep_hyps: @sorted_set.SortedSet::empty(),
          },
          @list.singleton(change_goal(embed(seq), f2)),
        ),
      ])
    _ => @list.List([])
  }
}

///|
/// [search_norev seq]
fn search_norev(
  seq : Sequent,
) -> @list.List[(WithDeps[Rule], @list.List[WithDeps[Sequent]])] {
  let goals = Ref(search_or(seq))
  let add_one = (i : Int32, f : Form) => {
    match f {
      Arrow(Arrow(f1, f2), f3) => {
        let nseq = { ..seq, norev_hyps: seq.norev_hyps.remove(i), }
        goals.val = goals.val.prepend(
          (
            {
              dep_it: SD_Arrow(i),
              dep_goal: false,
              dep_hyps: @sorted_set.SortedSet::singleton(i),
            },
            @list.List([
              add_hyp(add_hyp(change_goal(embed(nseq), f2), Arrow(f2, f3)), f1),
              add_hyp(embed(nseq), f3),
            ]),
          ),
        )
      }
      _ => abort("Anomaly: search_no_rev: can't happen.")
    }
  }
  seq.norev_hyps.each(add_one)
  goals.val.rev()
}

///|
/// [search_in_rev_hyps seq]
fn search_in_rev_hyps(
  seq : Sequent,
) -> @list.List[(WithDeps[Rule], @list.List[WithDeps[Sequent]])] {
  match choose(seq.rev_hyps) {
    None => search_norev(seq)
    Some((i, f)) => {
      let make_step = (step : Rule) => {
        dep_it: step,
        dep_goal: false,
        dep_hyps: @sorted_set.SortedSet::singleton(i),
      }
      let nseq = { ..seq, rev_hyps: seq.rev_hyps.remove(i), }
      match f {
        Conjunct(f1, f2) =>
          @list.singleton(
            (
              make_step(SE_And(i)),
              @list.singleton(add_hyp(add_hyp(embed(nseq), f1), f2)),
            ),
          )
        Disjunct(f1, f2) =>
          @list.singleton(
            (
              make_step(SE_Or(i)),
              @list.List([add_hyp(embed(nseq), f1), add_hyp(embed(nseq), f2)]),
            ),
          )
        Arrow(Conjunct(f1, f2), f0) =>
          @list.singleton(
            (
              make_step(SD_And(i)),
              @list.singleton(add_hyp(embed(nseq), Arrow(f1, Arrow(f2, f0)))),
            ),
          )
        Arrow(Disjunct(f1, f2), f0) =>
          @list.singleton(
            (
              make_step(SD_Or(i)),
              @list.singleton(
                add_hyp(add_hyp(embed(nseq), Arrow(f1, f0)), Arrow(f2, f0)),
              ),
            ),
          )
        _ => abort("Anomaly: search_in_rev_hyps: can't happen.")
      }
    }
  }
}

///|
/// [search_rev seq]
fn search_rev(
  seq : Sequent,
) -> @list.List[(WithDeps[Rule], @list.List[WithDeps[Sequent]])] {
  match seq.cnx {
    More((i, j, f1, f2), tail=next) => {
      let nseq = match f1 {
        Conjunct(_, _) | Disjunct(_, _) =>
          { ..seq, cnx: next, rev_hyps: seq.rev_hyps.remove(j), }
        Arrow(_, _) =>
          { ..seq, cnx: next, norev_hyps: seq.norev_hyps.remove(j), }
        _ => { ..seq, cnx: next, }
      }
      @list.singleton(
        (
          {
            dep_it: SE_Arrow(i, j),
            dep_goal: false,
            dep_hyps: @sorted_set.SortedSet::singleton(j).insert(i),
          },
          @list.singleton(add_hyp(embed(nseq), f2)),
        ),
      )
    }
    Empty =>
      match seq.gl {
        Arrow(f1, f2) =>
          @list.singleton(
            (
              {
                dep_it: SI_Arrow,
                dep_goal: true,
                dep_hyps: @sorted_set.SortedSet::empty(),
              },
              @list.singleton(add_hyp(change_goal(embed(seq), f2), f1)),
            ),
          )
        Conjunct(f1, f2) =>
          @list.singleton(
            (
              {
                dep_it: SI_And,
                dep_goal: true,
                dep_hyps: @sorted_set.SortedSet::empty(),
              },
              @list.List([
                change_goal(embed(seq), f1),
                change_goal(embed(seq), f2),
              ]),
            ),
          )
        _ => search_in_rev_hyps(seq)
      }
  }
}

///|
/// [search_all seq]
fn search_all(
  seq : Sequent,
) -> @list.List[(WithDeps[Rule], @list.List[WithDeps[Sequent]])] {
  match seq.abs {
    Some(i) =>
      @list.singleton(
        (
          {
            dep_it: SE_False(i),
            dep_goal: false,
            dep_hyps: @sorted_set.SortedSet::singleton(i),
          },
          @list.List([]),
        ),
      )
    None =>
      match seq.left.get(seq.gl) {
        Some(ax) =>
          @list.singleton(
            (
              {
                dep_it: SAx(ax),
                dep_goal: true,
                dep_hyps: @sorted_set.SortedSet::singleton(ax),
              },
              @list.List([]),
            ),
          )
        None => search_rev(seq)
      }
  }
}

///|
/// [bare_sequent]
fn bare_sequent() -> WithDeps[Sequent] {
  embed({
    rev_hyps: @sorted_map.SortedMap::empty(),
    norev_hyps: @sorted_map.SortedMap::empty(),
    size: 0,
    left: @sorted_map.SortedMap::empty(),
    right: @sorted_map.SortedMap::empty(),
    cnx: @list.List([]),
    abs: None,
    gl: Bot,
  })
}

///|
/// [init_state hyps gl]: the initial state of the search of a proof of
/// [gl] under the hypotheses [hyps] (the last one is numbered 1).
pub fn[A, B] init_state(hyps : @list.List[(A, Form, B)], gl : Form) -> State {
  let init = change_goal(bare_sequent(), gl)
  let goal = hyps.rev().fold(init~, (seq, h) => add_hyp(seq, h.1))
  Incomplete(goal.dep_it, @list.List([]))
}

///|
/// [success s]
pub fn success(s : State) -> Bool {
  match s {
    Complete(_) => true
    Incomplete(_, _) => false
  }
}

///|
/// [branching s]: the successors of an incomplete state.
pub fn branching(s : State) -> @list.List[State] raise @lib.Break {
  match s {
    Incomplete(seq, stack) => {
      @lib.Control::check_for_interrupt()
      let successors = search_all(seq)
      match successors {
        Empty => s_info.branch_failures = s_info.branch_failures + 1
        More(_, tail=next) =>
          s_info.nd_branching = s_info.nd_branching + next.length()
      }
      successors.map(ss => append(stack, ss))
    }
    Complete(_) => abort("Anomaly: already succeeded.")
  }
}

///|
/// [pp_form]
fn pp_form(f : Form) -> @lib.Pp {
  match f {
    Arrow(f1, f2) => pp_or(f1) + @lib.str(" -> ") + pp_form(f2)
    f => pp_or(f)
  }
}

///|
/// [pp_or]
fn pp_or(f : Form) -> @lib.Pp {
  match f {
    Disjunct(f1, f2) => pp_or(f1) + @lib.str(" \\/ ") + pp_and(f2)
    f => pp_and(f)
  }
}

///|
/// [pp_and]
fn pp_and(f : Form) -> @lib.Pp {
  match f {
    Conjunct(f1, f2) => pp_and(f1) + @lib.str(" /\\ ") + pp_atom(f2)
    f => pp_atom(f)
  }
}

///|
/// [pp_atom]
fn pp_atom(f : Form) -> @lib.Pp {
  match f {
    Bot => @lib.str("#")
    Atom(n) => @lib.int(n)
    f => @lib.str("(") + @lib.hv(2, pp_form(f)) + @lib.str(")")
  }
}

///|
/// [pr_form f]
pub fn pr_form(f : Form) -> @lib.Pp {
  pp_form(f)
}

///|
/// [pp_intmap map]
fn pp_intmap(map : @sorted_map.SortedMap[Int32, Form]) -> @lib.Pp {
  let pp = Ref(@lib.str(""))
  map.each((_, obj) => pp.val = pp.val + pp_form(obj) + @lib.cut())
  @lib.str("{ ") + @lib.v(0, pp.val) + @lib.str(" }")
}

///|
/// [pp_list pp_obj l]
fn[A] pp_list(pp_obj : (A) -> @lib.Pp, l : @list.List[A]) -> @lib.Pp {
  let pp = Ref(@lib.str(""))
  l.each(o => pp.val = pp.val + pp_obj(o) + @lib.str(", "))
  @lib.str("[ ") + pp.val + @lib.str("]")
}

///|
/// [pp_mapint map]
fn pp_mapint(
  map : @sorted_map.SortedMap[Form, @list.List[(Int32, Form)]],
) -> @lib.Pp {
  let pp = Ref(@lib.str(""))
  map.each((obj, l) => {
    pp.val = pp.val +
      pp_form(obj) +
      @lib.str(" => ") +
      pp_list((if0 : (Int32, Form)) => pp_form(if0.1), l) +
      @lib.cut()
  })
  @lib.str("{ ") + @lib.hv(0, pp.val + @lib.str(" }"))
}

///|
/// [pp_connect (i, j, f1, f2)]
fn pp_connect(c : (Int32, Int32, Form, Form)) -> @lib.Pp {
  pp_form(c.2) + @lib.str(" => ") + pp_form(c.3)
}

///|
/// [pp_gl gl]
fn pp_gl(gl : Sequent) -> @lib.Pp {
  @lib.cut() +
  @lib.str("{ ") +
  @lib.hv(
    0,
    (match gl.abs {
      None => @lib.str("")
      Some(_) => @lib.str("ABSURD") + @lib.cut()
    }) +
    @lib.str("rev   =") +
    pp_intmap(gl.rev_hyps) +
    @lib.cut() +
    @lib.str("norev =") +
    pp_intmap(gl.norev_hyps) +
    @lib.cut() +
    @lib.str("arrows=") +
    pp_mapint(gl.right) +
    @lib.cut() +
    @lib.str("cnx   =") +
    pp_list(pp_connect, gl.cnx) +
    @lib.cut() +
    @lib.str("goal  =") +
    pp_form(gl.gl) +
    @lib.str(" }"),
  )
}

///|
/// [pp s]
pub fn pp(s : State) -> @lib.Pp {
  match s {
    Incomplete(gl, _) => pp_gl(gl) + @lib.fnl()
    _ => @lib.str("<complete>")
  }
}

///|
/// [pp_info ()]: prints the statistics of the last proof search.
pub fn pp_info() -> Unit {
  let count_info = if pruning() {
    @lib.str("Proof steps : ") +
    @lib.int(s_info.created_steps) +
    @lib.str(" created / ") +
    @lib.int(s_info.pruned_steps) +
    @lib.str(" pruned") +
    @lib.fnl() +
    @lib.str("Proof branches : ") +
    @lib.int(s_info.created_branches) +
    @lib.str(" created / ") +
    @lib.int(s_info.pruned_branches) +
    @lib.str(" pruned") +
    @lib.fnl() +
    @lib.str("Hypotheses : ") +
    @lib.int(s_info.created_hyps) +
    @lib.str(" created / ") +
    @lib.int(s_info.pruned_hyps) +
    @lib.str(" pruned") +
    @lib.fnl()
  } else {
    @lib.str("Pruning is off") +
    @lib.fnl() +
    @lib.str("Proof steps : ") +
    @lib.int(s_info.created_steps) +
    @lib.str(" created") +
    @lib.fnl() +
    @lib.str("Proof branches : ") +
    @lib.int(s_info.created_branches) +
    @lib.str(" created") +
    @lib.fnl() +
    @lib.str("Hypotheses : ") +
    @lib.int(s_info.created_hyps) +
    @lib.str(" created") +
    @lib.fnl()
  }
  @lib.Feedback::msg_info(
    @lib.str("Proof-search statistics :") +
    @lib.fnl() +
    count_info +
    @lib.str("Branch ends: ") +
    @lib.int(s_info.branch_successes) +
    @lib.str(" successes / ") +
    @lib.int(s_info.branch_failures) +
    @lib.str(" failures") +
    @lib.fnl() +
    @lib.str("Non-deterministic choices : ") +
    @lib.int(s_info.nd_branching) +
    @lib.str(" branches"),
  )
}
