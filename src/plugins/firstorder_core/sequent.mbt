// Port of plugins/firstorder/sequent.ml (+ sequent.mli): the sequents of
// the first-order solver (a priority queue of formulas, the atoms, the goal,
// the instantiation history).
//
// Deviations:
// - [Sequent.t] is [Sequent] (a persistent struct, updated by copy as the
//   OCaml record).
// - The heap [HP = Heap.Functional(OrderedFormula)] is
//   [@clib.FunctionalHeap[OrderedFormula]], [OrderedFormula] wrapping a
//   [Formula] with the [Compare] instance of [OrderedFormula.compare]
//   (difference of the priorities). [Heap.EmptyHeap] is [@clib.EmptyHeap],
//   raised by [take_formula].
// - [History = Set.Make(Hitem)] is a [@sorted_set] of [HItem], whose
//   [Compare] instance is [Hitem.compare] ([GlobRef.UserOrd.compare] is
//   [GlobRef::raw_compare], see PORTING.md, Orders). [h_canonize] is the
//   identity ([Environ.QGlobRef.canonize], see formula.mbt);
//   [Environ.QGlobRef.equal] is the structural equality of references.
// - [Id.Set] is [@sorted_set.SortedSet[String]] (membership only).
// - Evaluation order: [List.fold_right] (in [re_add_formula_list] and
//   [extend_with_ref_list]) processes the list from its last element, as
//   upstream.

///|
fn sequent_newcnt() -> Counter {
  let cnt = Ref(-1)
  b => {
    if b {
      cnt.val = cnt.val + 1
    }
    cnt.val
  }
}

///|
/// [priority pat]: pure heuristics, <=0 for non reversible.
fn sequent_priority(pat : Pattern) -> Int32 {
  match pat {
    RightPattern(rf) =>
      match rf {
        Rarrow => 100
        Rand => 40
        Ror => -15
        Rfalse => -50
        Rforall => 100
        Rexists(_, _, _) => -29
      }
    LeftPattern(lf) =>
      match lf {
        Lfalse => 999
        Land(_) => 90
        Lor(_) => 40
        Lforall(_, _, _) => -30
        Lexists(_) => 60
        LA(lap) =>
          match lap {
            LLatom => 0
            LLfalse(_, _) => 100
            LLand(_, _) => 80
            LLor(_, _) => 70
            LLforall(_) => -20
            LLexists(_, _) => 50
            LLarrow(_, _, _) => -10
          }
      }
  }
}

///|
/// [OrderedFormula]: formulas ordered by priority.
priv struct OrderedFormula(Formula)

///|
impl Compare for OrderedFormula with fn compare(e1, e2) {
  sequent_priority(e1.0.pat) - sequent_priority(e2.0.pat)
}

///|
impl Eq for OrderedFormula with fn equal(e1, e2) {
  sequent_priority(e1.0.pat) == sequent_priority(e2.0.pat)
}

///|
/// [h_item = GlobRef.t * Unify.Item.t option]
pub type HItem = (@kernel.GlobRef, Item?)

///|
fn sequent_h_canonize(_env : @kernel.Env, item : HItem) -> HItem {
  item
}

///|
/// [Hitem.compare]
priv struct OrderedHItem(HItem)

///|
fn sequent_option_compare(co1 : Item?, co2 : Item?) -> Int32 {
  match (co1, co2) {
    (None, None) => 0
    (None, Some(_)) => -1
    (Some(_), None) => 1
    (Some(i1), Some(i2)) => Compare::compare(i1, i2)
  }
}

///|
impl Compare for OrderedHItem with fn compare(h1, h2) {
  let (id1, co1) = h1.0
  let (id2, co2) = h2.0
  let c = id1.raw_compare(id2)
  if c == 0 {
    sequent_option_compare(co1, co2)
  } else {
    c
  }
}

///|
impl Eq for OrderedHItem with fn equal(h1, h2) {
  Compare::compare(h1, h2) == 0
}

///|
priv enum SeqGoal {
  GoalTerm(Uid)
  GoalAtom(Atom)
  GoalDummy
}

///|
/// [Sequent.t]
pub struct Sequent {
  priv redexes : @clib.FunctionalHeap[OrderedFormula]
  priv state : FormulaEnv
  priv latoms : @list.List[Atom]
  priv gl : SeqGoal
  priv cnt : Counter
  priv history : @sorted_set.SortedSet[OrderedHItem]
  priv hyps : @sorted_set.SortedSet[String]
  priv depth : Int32
}

///|
/// [has_fuel seq]
pub fn Sequent::has_fuel(seq : Sequent) -> Bool {
  seq.depth > 0
}

///|
/// [iter_redexes f seq]
pub fn Sequent::iter_redexes(
  seq : Sequent,
  f : (Atoms) -> Unit raise?,
) -> Unit raise? {
  seq.redexes.iter(p => f(p.0.atoms))
}

///|
/// [deepen seq]
pub fn Sequent::deepen(seq : Sequent) -> Sequent {
  { ..seq, depth: seq.depth - 1, }
}

///|
/// [record env item seq]
pub fn Sequent::record(
  seq : Sequent,
  env : @kernel.Env,
  item : HItem,
) -> Sequent {
  {
    ..seq,
    history: seq.history.insert(OrderedHItem(sequent_h_canonize(env, item))),
  }
}

///|
/// [lookup env sigma item seq]
pub fn Sequent::lookup(
  seq : Sequent,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  item : HItem,
) -> Bool raise {
  seq.history.contains(OrderedHItem(sequent_h_canonize(env, item))) ||
  (match item {
    (_, None) => false
    (id, Some(i1)) => {
      let p = (h : OrderedHItem) => {
        let (id2, o) = h.0
        match o {
          None => false
          Some(i2) => id == id2 && more_general(env, sigma, i2, i1)
        }
      }
      seq.history.any(p)
    }
  })
}

///|
/// [add_concl ~flags env sigma t seq]
pub fn Sequent::add_concl(
  seq : Sequent,
  flags~ : Flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Sequent raise {
  match
    build_formula(flags~, seq.state, env, sigma, Concl, goal_id(), t, seq.cnt) {
    (state, Left(f)) =>
      {
        ..seq,
        redexes: seq.redexes.add(OrderedFormula(f)),
        gl: GoalTerm(f.uid),
        state,
      }
    (state, Right(t)) => { ..seq, gl: GoalAtom(t), state, }
  }
}

///|
/// [add_formula ~flags ~hint env sigma id t seq]
pub fn Sequent::add_formula(
  seq : Sequent,
  flags~ : Flags,
  hint~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : @kernel.GlobRef,
  t : @kernel.Constr,
) -> Sequent raise {
  let side = Hyp(hint)
  let hyps = match id {
    VarRef(id) => seq.hyps.insert(id)
    _ => seq.hyps
  }
  match
    build_formula(
      flags~,
      seq.state,
      env,
      sigma,
      side,
      formula_id(env, id),
      t,
      seq.cnt,
    ) {
    (state, Left(f)) =>
      { ..seq, redexes: seq.redexes.add(OrderedFormula(f)), hyps, state, }
    (state, Right(t)) => { ..seq, latoms: seq.latoms.prepend(t), hyps, state, }
  }
}

///|
/// [re_add_formula_list sigma lf seq]
pub fn Sequent::re_add_formula_list(
  seq : Sequent,
  _sigma : @engine.EvarMap,
  lf : @list.List[Formula],
) -> Sequent {
  let do_id = (f : Formula, hyps : @sorted_set.SortedSet[String]) => {
    match f.id {
      GoalId => hyps
      FormulaId(VarRef(id)) => hyps.insert(id)
      FormulaId(_) => hyps
    }
  }
  let arr = lf.to_array()
  let mut redexes = seq.redexes
  let mut hyps = seq.hyps
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    redexes = redexes.add(OrderedFormula(arr[i]))
  }
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    hyps = do_id(arr[i], hyps)
  }
  { ..seq, redexes, hyps, }
}

///|
/// [mem_hyp id seq]
pub fn Sequent::mem_hyp(seq : Sequent, id : String) -> Bool {
  seq.hyps.contains(id)
}

///|
/// [take_formula env sigma seq]: raises [@clib.EmptyHeap] (OCaml's
/// [Heap.EmptyHeap]) when no formula is left.
pub fn Sequent::take_formula(
  seq : Sequent,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (Formula, Sequent) raise @clib.EmptyHeap {
  let hd = seq.redexes.maximum().0
  let hp = seq.redexes.remove()
  match hd.id {
    GoalId => {
      let nseq = { ..seq, redexes: hp, }
      match seq.gl {
        GoalTerm(t) if eq_uid(t, hd.uid) => (hd, nseq)
        GoalAtom(_) | GoalTerm(_) | GoalDummy => nseq.take_formula(env, sigma) // discarding deprecated goal
      }
    }
    FormulaId(id) => {
      let hyps = match id {
        VarRef(id) => seq.hyps.remove(id)
        _ => seq.hyps
      }
      (hd, { ..seq, redexes: hp, hyps, })
    }
  }
}

///|
/// [empty_seq depth]
pub fn Sequent::empty_seq(depth : Int32) -> Sequent {
  {
    redexes: @clib.FunctionalHeap::empty(),
    latoms: @list.List([]),
    gl: GoalDummy,
    cnt: sequent_newcnt(),
    history: @sorted_set.SortedSet::empty(),
    depth,
    hyps: @sorted_set.SortedSet::empty(),
    state: FormulaEnv::empty(),
  }
}

///|
/// [make_simple_atoms seq]
pub fn Sequent::make_simple_atoms(seq : Sequent) -> Atoms {
  let ratoms = match seq.gl {
    GoalAtom(t) => @list.List([t])
    GoalTerm(_) | GoalDummy => @list.List([])
  }
  { negative: seq.latoms, positive: ratoms, }
}

///|
fn sequent_expand_constructor_hints(
  l : @list.List[@kernel.GlobRef],
) -> @list.List[@kernel.GlobRef] {
  let out = []
  for gr in l {
    match gr {
      IndRef(ind) => {
        let n = @pretyping.nconstructors(@library.Global::env(), ind)
        for i in 0..<n {
          out.push(@kernel.GlobRef::ConstructRef({ ind, idx: i + 1, }))
        }
      }
      gr => out.push(gr)
    }
  }
  @list.List(out)
}

///|
/// [extend_with_ref_list ~flags env sigma l seq]
pub fn Sequent::extend_with_ref_list(
  seq : Sequent,
  flags~ : Flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.GlobRef],
) -> (Sequent, @engine.EvarMap) raise {
  let l = sequent_expand_constructor_hints(l).to_array()
  let mut acc = (seq, sigma)
  // [List.fold_right f l (seq, sigma)]
  for i = l.length() - 1; i >= 0; i = i - 1 {
    let gr = l[i]
    let (seq, sigma) = acc
    let (sigma, c) = sigma.fresh_global(env, gr)
    let (sigma, typ) = @pretyping.type_of(env, sigma, c)
    acc = (seq.add_formula(flags~, hint=false, env, sigma, gr, typ), sigma)
  }
  acc
}

///|
/// [extend_with_auto_hints ~flags env sigma l seq]
pub fn Sequent::extend_with_auto_hints(
  seq : Sequent,
  flags~ : Flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[String],
) -> (Sequent, @engine.EvarMap) raise {
  let f = (acc : (Sequent, @engine.EvarMap), p_a_t : @tactics.FullHint) => {
    let (seq, sigma) = acc
    match p_a_t.repr() {
      Res_pf(c) | Give_exact(c) | Res_pf_THEN_trivial_fail(c) => {
        let c = @tactics.hint_as_term(c).1
        let r = Some(@engine.dest_ref(sigma, c)) catch { _ => None }
        match r {
          None => (seq, sigma)
          Some((gr, _)) => {
            let (sigma, typ) = @pretyping.type_of(env, sigma, c)
            (seq.add_formula(flags~, hint=true, env, sigma, gr, typ), sigma)
          }
        }
      }
      _ => (seq, sigma)
    }
  }
  let h = (acc : (Sequent, @engine.EvarMap), dbname : String) => {
    let hdb = @tactics.searchtable_map(dbname) catch {
      @clib.NotFound =>
        @lib.user_err(
          @lib.str("Firstorder: " + dbname + " : No such Hint database"),
        )
    }
    hdb.fold(
      (_, _, l, acc) => {
        let mut acc = acc
        for x in l {
          acc = f(acc, x)
        }
        acc
      },
      acc,
    )
  }
  let mut acc = (seq, sigma)
  for dbname in l {
    acc = h(acc, dbname)
  }
  acc
}

///|
/// [state seq]
pub fn Sequent::state(seq : Sequent) -> FormulaEnv {
  seq.state
}
