// Port of kernel/rtree.ml: regular (possibly infinite) trees, used for
// recursive argument trees of inductive types.

///|
/// Rtree.t: [RVar(i, j)] is a tree variable (depth i, index j, both from 0);
/// [RNode(lab, sons)] a node; [RRec(j, defs)] introduces an infinite tree.
#derive(Eq, Debug)
pub(all) enum Rtree[A] {
  RVar(Int32, Int32)
  RNode(A, Array[Array[Rtree[A]]])
  RRec(Int32, Array[Rtree[A]])
}

///|
pub fn[A] Rtree::mk_rec_calls(i : Int32) -> Array[Rtree[A]] {
  Array::makei(i, j => RVar(0, j))
}

///|
pub fn[A] Rtree::mk_node(lab : A, sons : Array[Array[Rtree[A]]]) -> Rtree[A] {
  RNode(lab, sons)
}

///|
fn[A] lift_rtree_rec(depth : Int32, n : Int32, t : Rtree[A]) -> Rtree[A] {
  match t {
    RVar(i, j) => if i < depth { t } else { RVar(i + n, j) }
    RNode(l, sons) =>
      RNode(l, sons.map(a => a.map(x => lift_rtree_rec(depth, n, x))))
    RRec(j, defs) => RRec(j, defs.map(x => lift_rtree_rec(depth + 1, n, x)))
  }
}

///|
pub fn[A] Rtree::lift(self : Rtree[A], n : Int32) -> Rtree[A] {
  if n == 0 {
    self
  } else {
    lift_rtree_rec(0, n, self)
  }
}

///|
priv struct Clos[A] {
  defs : Array[Rtree[A]]
  sub : Subs[Clos[A]]
}

///|
fn[A] rtree_subst(
  mk : (Int32, Int32, Clos[A]) -> Rtree[A],
  sub : Subs[Clos[A]],
  t : Rtree[A],
) -> Rtree[A] {
  match t {
    RVar(i, j) =>
      match expand_rel(i + 1, sub) {
        Ok((k, v)) => mk(k, j, v)
        Err((m, _)) => RVar(m - 1, j)
      }
    RNode(l, sons) =>
      RNode(l, sons.map(a => a.map(x => rtree_subst(mk, sub, x))))
    RRec(j, defs) => RRec(j, defs.map(x => rtree_subst(mk, subs_lift(sub), x)))
  }
}

///|
priv enum Expansion[A] {
  ExpVar(Int32, Int32)
  ExpNode(A, Subs[Clos[A]], Array[Array[Rtree[A]]])
}

///|
fn[A] expand0(sub : Subs[Clos[A]], t : Rtree[A]) -> Expansion[A] {
  match t {
    RVar(i, j) =>
      match expand_rel(i + 1, sub) {
        Ok((k, v)) => expand0(subs_shft(k, v.sub), RRec(j, v.defs))
        Err((m, _)) => ExpVar(m - 1, j)
      }
    RRec(j, defs) => {
      let sub = subs_cons({ defs, sub, }, sub)
      expand0(sub, defs[j])
    }
    RNode(l, sons) => ExpNode(l, sub, sons)
  }
}

///|
fn[A] rtree_mk_clos(k : Int32, j : Int32, c : Clos[A]) -> Rtree[A] {
  rtree_subst(rtree_mk_clos, subs_shft(k, c.sub), RRec(j, c.defs))
}

///|
/// Rtree.expand: unfolds the head of a tree.
pub fn[A] Rtree::expand(self : Rtree[A]) -> Rtree[A] {
  match expand0(subs_id(0), self) {
    ExpVar(i, j) => RVar(i, j)
    ExpNode(l, sub, sons) =>
      RNode(l, sons.map(v => v.map(t => rtree_subst(rtree_mk_clos, sub, t))))
  }
}

///|
pub suberror RtreeError {
  RtreeError(String)
}

///|
/// Rtree.mk_rec: builds mutually recursive trees, checking that the bodies
/// are not directly parameters.
pub fn[A] Rtree::mk_rec(
  defs : Array[Rtree[A]],
) -> Array[Rtree[A]] raise RtreeError {
  fn check(histo : Array[Int32], d : Rtree[A]) -> Unit raise RtreeError {
    match d.expand() {
      RVar(0, j) =>
        if histo.contains(j) {
          raise RtreeError("invalid rec call")
        } else {
          check(histo + [j], defs[j])
        }
      _ => ()
    }
  }

  let out = []
  for i, d in defs {
    check([i], d)
    out.push(RRec(i, defs))
  }
  out
}

///|
pub fn[A] Rtree::dest_var(self : Rtree[A]) -> (Int32, Int32) raise RtreeError {
  match expand0(subs_id(0), self) {
    ExpVar(i, j) => (i, j)
    _ => raise RtreeError("Rtree.dest_var")
  }
}

///|
pub fn[A] Rtree::dest_node(
  self : Rtree[A],
) -> (A, Array[Array[Rtree[A]]]) raise RtreeError {
  match self.expand() {
    RNode(l, sons) => (l, sons)
    _ => raise RtreeError("Rtree.dest_node")
  }
}

///|
pub fn[A] Rtree::dest_head(self : Rtree[A]) -> A raise RtreeError {
  match expand0(subs_id(0), self) {
    ExpVar(_, _) => raise RtreeError("Rtree.dest_head")
    ExpNode(l, _, _) => l
  }
}

///|
pub fn[A] Rtree::is_node(self : Rtree[A]) -> Bool {
  self.expand() is RNode(_, _)
}

///|
pub fn[A, B] Rtree::map(
  self : Rtree[A],
  f : (A) -> B raise?,
) -> Rtree[B] raise? {
  match self {
    RVar(i, j) => RVar(i, j)
    RNode(a, sons) => RNode(f(a), sons.map(v => v.map(t => t.map(f))))
    RRec(j, defs) => RRec(j, defs.map(t => t.map(f)))
  }
}

///|
fn[A] raw_eq(cmp : (A, A) -> Bool, t : Rtree[A], t2 : Rtree[A]) -> Bool {
  match (t, t2) {
    (RVar(i, j), RVar(i2, j2)) => i == i2 && j == j2
    (RNode(x, a), RNode(x2, a2)) =>
      cmp(x, x2) &&
      a.length() == a2.length() &&
      a
      .iter()
      .zip(a2.iter())
      .all(p => {
        p.0.length() == p.1.length() &&
        p.0.iter().zip(p.1.iter()).all(q => raw_eq(cmp, q.0, q.1))
      })
    (RRec(i, a), RRec(i2, a2)) =>
      i == i2 &&
      a.length() == a2.length() &&
      a.iter().zip(a2.iter()).all(q => raw_eq(cmp, q.0, q.1))
    _ => false
  }
}

///|
/// Rtree.equiv
fn[A] equiv(
  cmp : (A, A) -> Bool,
  cmp2 : (A, A) -> Bool,
  histo : @list.List[(Rtree[A], Rtree[A])],
  t : Rtree[A],
  t2 : Rtree[A],
) -> Bool {
  if histo.any(p => raw_eq(cmp, p.0, t) && raw_eq(cmp, p.1, t2)) {
    return true
  }
  match (t.expand(), t2.expand()) {
    (RNode(x, v), RNode(x2, v2)) => {
      if !cmp2(x, x2) || v.length() != v2.length() {
        return false
      }
      let histo = histo.prepend((t, t2))
      for i in 0..<v.length() {
        if v[i].length() != v2[i].length() {
          return false
        }
        for j in 0..<v[i].length() {
          if !equiv(cmp, cmp2, histo, v[i][j], v2[i][j]) {
            return false
          }
        }
      }
      true
    }
    _ => false
  }
}

///|
/// Rtree.equal
pub fn[A] Rtree::equal(
  cmp : (A, A) -> Bool,
  t : Rtree[A],
  t2 : Rtree[A],
) -> Bool {
  physical_equal(t, t2) ||
  raw_eq(cmp, t, t2) ||
  equiv(cmp, cmp, @list.List([]), t, t2)
}

///|
fn[A] inter_rec(
  cmp : (A, A) -> Bool,
  interlbl : (A, A) -> A?,
  def : A,
  n : Int32,
  histo : @list.List[((Rtree[A], Rtree[A]), (Int32, Int32))],
  t : Rtree[A],
  t2 : Rtree[A],
) -> Rtree[A] {
  let found = histo.find(p => raw_eq(cmp, p.0.0, t) && raw_eq(cmp, p.0.1, t2))
  if found is Some((_, (i, j))) {
    return RVar(n - i - 1, j)
  }
  match (t, t2) {
    (RVar(_, _), RVar(_, _)) => t
    (RNode(x, a), RNode(x2, a2)) =>
      match interlbl(x, x2) {
        None => RNode(def, [])
        Some(x3) =>
          RNode(
            x3,
            Array::makei(a.length(), i => {
              Array::makei(a[i].length(), j => {
                inter_rec(cmp, interlbl, def, n, histo, a[i][j], a2[i][j])
              })
            }),
          )
      }
    (RRec(i, v), RRec(i2, v2)) =>
      if i == i2 && v.length() == v2.length() {
        let histo = histo.prepend(((t, t2), (n, i)))
        RRec(
          i,
          Array::makei(v.length(), k => {
            inter_rec(cmp, interlbl, def, n + 1, histo, v[k], v2[k])
          }),
        )
      } else {
        let histo = histo.prepend(((t, t2), (n, 0)))
        RRec(0, [
          inter_rec(cmp, interlbl, def, n + 1, histo, t.expand(), t2.expand()),
        ])
      }
    (RRec(_, _), _) => inter_rec(cmp, interlbl, def, n, histo, t.expand(), t2)
    (_, RRec(_, _)) => inter_rec(cmp, interlbl, def, n, histo, t, t2.expand())
    _ => abort("Rtree.inter")
  }
}

///|
/// Rtree.inter
pub fn[A] Rtree::inter(
  cmp : (A, A) -> Bool,
  interlbl : (A, A) -> A?,
  def : A,
  t : Rtree[A],
  t2 : Rtree[A],
) -> Rtree[A] {
  inter_rec(cmp, interlbl, def, 0, @list.List([]), t, t2)
}

///|
/// Rtree.incl
pub fn[A] Rtree::incl(
  cmp : (A, A) -> Bool,
  interlbl : (A, A) -> A?,
  def : A,
  t : Rtree[A],
  t2 : Rtree[A],
) -> Bool {
  Rtree::equal(cmp, t, Rtree::inter(cmp, interlbl, def, t, t2))
}

///|
/// Rtree.is_infinite
pub fn[A] Rtree::is_infinite(cmp : (A, A) -> Bool, t : Rtree[A]) -> Bool {
  fn is_inf(histo : @list.List[Rtree[A]], t : Rtree[A]) -> Bool {
    if histo.any(x => raw_eq(cmp, x, t)) {
      return true
    }
    match t.expand() {
      RNode(_, v) => {
        let histo = histo.prepend(t)
        v.iter().any(a => a.iter().any(x => is_inf(histo, x)))
      }
      _ => false
    }
  }

  is_inf(@list.List([]), t)
}

///|
/// Rtree.Automaton.t: a finite automaton representation of a regular tree.
/// Each state carries data and, for each constructor, the target states of
/// its arguments.
#derive(Eq, Debug)
pub(all) struct Automaton[A] {
  init : Int32
  states : Array[(A, Array[Array[Int32]])]
}

///|
pub fn[A] Automaton::initial(self : Automaton[A]) -> Int32 {
  self.init
}

///|
pub fn[A] Automaton::data(self : Automaton[A], i : Int32) -> A {
  self.states[i].0
}

///|
pub fn[A] Automaton::transitions(
  self : Automaton[A],
  i : Int32,
) -> Array[Array[Int32]] {
  self.states[i].1
}

///|
pub fn[A] Automaton::move_to(self : Automaton[A], i : Int32) -> Automaton[A] {
  { init: i, states: self.states, }
}

///|
/// Rtree.Automaton.make
pub fn[A] Automaton::make(r : Rtree[A]) -> Automaton[A] {
  let elt : Map[Int32, A] = Map([])
  let trs : Map[Int32, Array[Array[Int32]]] = Map([])
  let mut uid = 0
  fn aux(env : @list.List[Array[Int32]], r : Rtree[A]) -> Int32 {
    match r {
      RVar(i, j) =>
        match env.nth(i) {
          Some(vec) => vec[j]
          None => abort("Automaton.make: unbound variable")
        }
      RNode(lbl, args) => {
        let node = uid
        elt[node] = lbl
        uid += 1
        let tr = args.map(v => v.map(x => aux(env, x)))
        trs[node] = tr
        node
      }
      RRec(j, v) => {
        let base = uid
        let v2 = v.map(t => {
          match t {
            RNode(lbl, args) => (lbl, args)
            _ => abort("Automaton.make: unexpected rtree")
          }
        })
        let self_ = Array::makei(v2.length(), i => base + i)
        for i, p in v2 {
          elt[base + i] = p.0
        }
        uid += v2.length()
        let env = env.prepend(self_)
        for pos, p in v2 {
          let tr = p.1.map(vv => vv.map(x => aux(env, x)))
          trs[base + pos] = tr
        }
        self_[j]
      }
    }
  }

  let init = aux(@list.List([]), r)
  let states = Array::makei(uid, i => (elt[i], trs[i]))
  { init, states, }
}

///|
/// Rtree.Automaton.inter
pub fn[A] Automaton::inter(
  f : (A, A) -> A,
  a1 : Automaton[A],
  a2 : Automaton[A],
) -> Automaton[A] {
  if a1.init == a2.init && physical_equal(a1.states, a2.states) {
    return a1
  }
  let st1 = a1.states
  let st2 = a2.states
  let seen : Map[(Int32, Int32), (A, Array[Array[(Int32, Int32)]])] = Map([])
  let order : Array[(Int32, Int32)] = []
  fn merge_array(
    v1 : Array[Int32],
    v2 : Array[Int32],
  ) -> Array[(Int32, Int32)] {
    let len = if v1.length() < v2.length() { v1.length() } else { v2.length() }
    Array::makei(len, i => (v1[i], v2[i]))
  }

  fn search(i1 : Int32, i2 : Int32) -> Unit {
    if seen.contains((i1, i2)) {
      return
    }
    let (v1, tr1) = st1[i1]
    let (v2, tr2) = st2[i2]
    let v = f(v1, v2)
    let len = if tr1.length() < tr2.length() {
      tr1.length()
    } else {
      tr2.length()
    }
    let tr = Array::makei(len, i => merge_array(tr1[i], tr2[i]))
    seen[(i1, i2)] = (v, tr)
    order.push((i1, i2))
    for v in tr {
      for p in v {
        search(p.0, p.1)
      }
    }
  }

  search(a1.init, a2.init)
  // number states in key order, as OCaml's IntPairMap.fold does
  let keys = order.copy()
  keys.sort()
  let dir : Map[(Int32, Int32), Int32] = Map([])
  for i, k in keys {
    dir[k] = i
  }
  let states = keys.map(p => {
    let (v, tr) = seen[p]
    (v, tr.map(vv => vv.map(q => dir[q])))
  })
  { init: dir[(a1.init, a2.init)], states, }
}

///|
/// Rtree.Automaton.equal
pub fn[A] Automaton::equal(
  eqf : (A, A) -> Bool,
  a1 : Automaton[A],
  a2 : Automaton[A],
) -> Bool {
  if a1.init == a2.init && physical_equal(a1.states, a2.states) {
    return true
  }
  let st1 = a1.states
  let st2 = a2.states
  let seen1 : Map[Int32, Unit] = Map([])
  let seen2 : Map[Int32, Unit] = Map([])
  let equiv : Map[(Int32, Int32), Unit] = Map([])
  fn search(i1 : Int32, i2 : Int32) -> Bool {
    if equiv.contains((i1, i2)) {
      return true
    }
    if seen1.contains(i1) || seen2.contains(i2) {
      return false
    }
    let (v1, tr1) = st1[i1]
    let (v2, tr2) = st2[i2]
    if !eqf(v1, v2) {
      return false
    }
    seen1[i1] = ()
    seen2[i2] = ()
    equiv[(i1, i2)] = ()
    if tr1.length() != tr2.length() {
      return false
    }
    for i in 0..<tr1.length() {
      if tr1[i].length() != tr2[i].length() {
        return false
      }
      for j in 0..<tr1[i].length() {
        if !search(tr1[i][j], tr2[i][j]) {
          return false
        }
      }
    }
    true
  }

  search(a1.init, a2.init)
}

///|
pub fn[A, B] Automaton::map(self : Automaton[A], f : (A) -> B) -> Automaton[B] {
  { init: self.init, states: self.states.map(p => (f(p.0), p.1)), }
}

// ===========================================================================

///|
/// Rtree.Automaton.compact: minimises an automaton with Hopcroft's algorithm,
/// states being initially partitioned by their data (compared with [cmp]).
pub fn[A] Automaton::compact(
  self : Automaton[A],
  cmp : (A, A) -> Int32,
) -> Automaton[A] {
  let states = self.states
  // Partition states by label, as an ordered map from labels to the list of
  // states (built by prepending, hence in decreasing order).
  let labels : Array[A] = []
  let members : Array[Array[Int32]] = []
  for i, st in states {
    let lbl = st.0
    let mut found = -1
    for k, l in labels {
      if cmp(l, lbl) == 0 {
        found = k
        break
      }
    }
    if found < 0 {
      labels.push(lbl)
      members.push([i])
    } else {
      members[found].insert(0, i)
    }
  }
  let order = Array::makei(labels.length(), k => k)
  order.sort_by((a, b) => cmp(labels[a], labels[b]))
  let partitions = order.map(k => members[k])
  // Transitions, in the order OCaml builds its list (by prepending).
  let transitions : Array[@lib.Transition[(Int32, Int32)]] = []
  for src, st in states {
    for i, v in st.1 {
      for j, dst in v {
        transitions.push({ src, lbl: (i, j), dst, })
      }
    }
  }
  transitions.rev_in_place()
  let classes = if transitions.length() == 0 {
    partitions
  } else {
    @lib.hopcroft_reduce(states=states.length(), partitions~, transitions~)
  }
  // Canonicalise transitions
  let map : Array[Int32] = Array::make(states.length(), -1)
  for i, l in classes {
    for orig in l {
      map[orig] = i
    }
  }
  let nstates = classes.map(st => {
    guard st.length() > 0 else { abort("Automaton.compact: empty class") }
    let can = st[0]
    let (v, tr) = states[can]
    let ntr = tr.map(v => {
      v.map(dst => {
        let d = map[dst]
        if d < 0 {
          abort("Automaton.compact: unmapped state")
        }
        d
      })
    })
    (v, ntr)
  })
  let ninit = map[self.init]
  if ninit < 0 {
    abort("Automaton.compact: unmapped initial state")
  }
  { init: ninit, states: nstates, }
}
