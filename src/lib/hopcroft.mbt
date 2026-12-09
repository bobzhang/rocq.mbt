// Port of lib/hopcroft.ml: Hopcroft's DFA minimisation algorithm
// (partition refinement), generic over the transition label type.

///|
/// Partition refinement structure over the integers [0, n).
///
/// A "set" (partition) is represented by its integer index. An invalid set
/// (result of a failed split) is a negative integer.
pub struct Partition {
  /// number of partitions minus one
  priv mut partitions : Int32
  /// index of the first element of a partition
  priv mut first : Array[Int32]
  /// successor index of the last element of a partition
  priv mut last : Array[Int32]
  /// index of the last marked element of a partition
  priv mut marked : Array[Int32]
  /// associate a partition to an element
  priv index : Array[Int32]
  /// contain elements in a contiguous way w.r.t. partitions
  priv elements : Array[Int32]
  /// keep the location of an element in [elements]
  priv location : Array[Int32]
}

///|
fn partition_initial_size(n : Int32) -> Int32 {
  if n / 100 > 7 {
    n / 100
  } else {
    7
  }
}

///|
/// Create a partition structure of the given size, with a single partition
/// containing every element.
pub fn Partition::new(n : Int32) -> Partition {
  let sz = partition_initial_size(n)
  {
    partitions: 0,
    first: Array::make(sz, 0),
    last: Array::make(sz, n),
    marked: Array::make(sz, 0),
    index: Array::make(n, 0),
    elements: Array::makei(n, i => i),
    location: Array::makei(n, i => i),
  }
}

///|
/// Number of partitions.
pub fn Partition::length(self : Partition) -> Int32 {
  self.partitions + 1
}

///|
/// Number of elements of partition [s].
pub fn Partition::size(self : Partition, s : Int32) -> Int32 {
  self.last[s] - self.first[s]
}

///|
/// [t.partition(i)] returns the index of the partition which contains [i].
pub fn Partition::partition(self : Partition, i : Int32) -> Int32 {
  self.index[i]
}

///|
/// Iterate on the elements of a partition. Don't [mark] and [split] in the loop!
pub fn Partition::iter(
  self : Partition,
  s : Int32,
  f : (Int32) -> Unit raise?,
) -> Unit raise? {
  for i in self.first[s]..<self.last[s] {
    f(self.elements[i])
  }
}

///|
/// Fold left to right on the elements of a partition.
pub fn[A] Partition::fold(
  self : Partition,
  s : Int32,
  f : (Int32, A) -> A raise?,
  init : A,
) -> A raise? {
  let mut acc = init
  for i in self.first[s]..<self.last[s] {
    acc = f(self.elements[i], acc)
  }
  acc
}

///|
/// Iterate on all partitions (indices 0 to length - 1).
pub fn Partition::iter_all(self : Partition, f : (Int32) -> Unit raise?) -> Unit raise? {
  for i in 0..<=self.partitions {
    f(i)
  }
}

///|
/// Fold left to right on partitions. NB: as in the OCaml original, this
/// visits indices [0, partitions) (i.e. all but the last created partition).
pub fn[A] Partition::fold_all(
  self : Partition,
  f : (Int32, A) -> A raise?,
  init : A,
) -> A raise? {
  let mut acc = init
  for i in 0..<self.partitions {
    acc = f(i, acc)
  }
  acc
}

///|
fn Partition::resize(self : Partition) -> Unit {
  let len = self.first.length()
  if len <= self.partitions {
    let nlen = 2 * len + 1
    let nfirst = Array::make(nlen, 0)
    let nlast = Array::make(nlen, 0)
    let nmarked = Array::make(nlen, 0)
    for i in 0..<len {
      nfirst[i] = self.first[i]
      nlast[i] = self.last[i]
      nmarked[i] = self.marked[i]
    }
    self.first = nfirst
    self.last = nlast
    self.marked = nmarked
  }
}

///|
/// Perform splitting of [s] and return the (new) set of marked elements, or
/// an invalid set if there was nothing to split.
pub fn Partition::split(self : Partition, s : Int32) -> Int32 {
  if self.marked[s] == self.last[s] {
    self.marked[s] = self.first[s]
  }
  if self.marked[s] == self.first[s] {
    -1
  } else {
    let len = self.partitions + 1
    self.partitions = len
    self.resize()
    self.first[len] = self.first[s]
    self.marked[len] = self.first[s]
    self.last[len] = self.marked[s]
    self.first[s] = self.marked[s]
    for i in self.first[len]..<self.last[len] {
      self.index[self.elements[i]] = len
    }
    len
  }
}

///|
/// Mark an element for splitting.
pub fn Partition::mark(self : Partition, i : Int32) -> Unit {
  let set = self.index[i]
  let loc = self.location[i]
  let mark = self.marked[set]
  if mark <= loc {
    self.elements[loc] = self.elements[mark]
    self.location[self.elements[loc]] = loc
    self.elements[mark] = i
    self.location[i] = mark
    self.marked[set] = mark + 1
  }
}

///|
/// Returns [true] if some element of the set is marked.
pub fn Partition::is_marked(self : Partition, s : Int32) -> Bool {
  self.marked[s] != self.first[s]
}

///|
/// Test whether a splitting succeeded.
pub fn Partition::is_valid(s : Int32) -> Bool {
  0 <= s
}

///|
/// Associate a unique number to each partition, between 0 and length - 1
/// for valid partitions.
pub fn Partition::represent(s : Int32) -> Int32 {
  s
}

///|
/// A labelled transition of an automaton whose states are integers.
#derive(Eq, Debug)
pub(all) struct Transition[L] {
  src : Int32
  lbl : L
  dst : Int32
}

///|
/// An automaton for Hopcroft minimisation.
#derive(Debug)
pub(all) struct Automaton[L] {
  /// The number of states of the automaton.
  states : Int32
  /// A set of state partitions initially known to be observationally
  /// distinct. For instance, if the automaton has [l] as accepting states,
  /// one can set [partitions = [l]].
  partitions : Array[Array[Int32]]
  /// The transitions of the automaton, without duplicates.
  transitions : Array[Transition[L]]
}

///|
priv struct HopcroftEnv {
  state_partition : Partition
  splitter_partition : Partition
  transition_source : Array[Int32]
}

///|
/// For each state, the list of indices of transitions ending in it (most
/// recent index first, as in the OCaml original).
fn[L] hopcroft_reverse(a : Automaton[L]) -> Array[@list.List[Int32]] {
  let ans : Array[@list.List[Int32]] = Array::make(a.states, @list.List([]))
  for i, trans in a.transitions {
    ans[trans.dst] = ans[trans.dst].prepend(i)
  }
  ans
}

///|
fn[L : Compare] hopcroft_init(
  a : Automaton[L],
) -> (HopcroftEnv, @list.List[Int32]) {
  let transitions = a.transitions
  let len = transitions.length()
  let env = {
    state_partition: Partition::new(a.states),
    splitter_partition: Partition::new(len),
    transition_source: Array::make(len, -1),
  }
  for i, trans in transitions {
    env.transition_source[i] = trans.src
  }
  // Split splitters according to their label
  let mut lblmap : @sorted_map.SortedMap[L, @list.List[Int32]] = @sorted_map.SortedMap::empty()
  for i, trans in transitions {
    let l = match lblmap.get(trans.lbl) {
      None => @list.List::singleton(i)
      Some(l) => l.prepend(i)
    }
    lblmap = lblmap.insert(trans.lbl, l)
  }
  let p = env.splitter_partition
  let pt = p.partition(0)
  lblmap.each((_, trs) => {
    trs.each(idx => p.mark(idx))
    ignore(p.split(pt))
  })
  // Push every splitter in the todo stack
  let splitter_todo = p.fold_all(
    (pt, todo : @list.List[Int32]) => todo.prepend(pt),
    (@list.List([]) : @list.List[Int32]),
  )
  (env, splitter_todo)
}

///|
fn hopcroft_split_partition(
  s : Int32,
  inv : Array[@list.List[Int32]],
  env : HopcroftEnv,
  todo : @list.List[Int32],
) -> @list.List[Int32] {
  let p = env.state_partition
  let r = p.split(s)
  if Partition::is_valid(r) {
    let r = if p.size(r) < p.size(s) { r } else { s }
    let sp = env.splitter_partition
    let splitter_touched = p.fold(
      r,
      (state, accu : @list.List[Int32]) => {
        inv[state].fold(init=accu, (accu : @list.List[Int32], trans) => {
          let pt = sp.partition(trans)
          let accu = if sp.is_marked(pt) { accu } else { accu.prepend(pt) }
          sp.mark(trans)
          accu
        })
      },
      (@list.List([]) : @list.List[Int32]),
    )
    splitter_touched.fold(init=todo, (todo, pt) => {
      let npt = sp.split(pt)
      if Partition::is_valid(npt) {
        todo.prepend(npt)
      } else {
        todo
      }
    })
  } else {
    todo
  }
}

///|
fn[L : Compare] hopcroft_reduce_aux(a : Automaton[L]) -> HopcroftEnv {
  let (env, splitter_todo) = hopcroft_init(a)
  let inv = hopcroft_reverse(a)
  let sp = env.state_partition
  // Mark every state in each initial partition and split
  let ps = sp.partition(0)
  let mut todo = splitter_todo
  for pt in a.partitions {
    // List.fold_right: right to left
    for k = pt.length() - 1; k >= 0; k = k - 1 {
      sp.mark(pt[k])
    }
    todo = hopcroft_split_partition(ps, inv, env, todo)
  }
  // Main loop
  while todo is More(pt, tail=rest) {
    let state_touched = env.splitter_partition.fold(
      pt,
      (t, state_touched : @list.List[Int32]) => {
        let previous = env.transition_source[t]
        let equiv = sp.partition(previous)
        let state_touched = if sp.is_marked(equiv) {
          state_touched
        } else {
          state_touched.prepend(equiv)
        }
        sp.mark(previous)
        state_touched
      },
      (@list.List([]) : @list.List[Int32]),
    )
    todo = state_touched.fold(init=rest, (todo, equiv) => {
      hopcroft_split_partition(equiv, inv, env, todo)
    })
  }
  env
}

///|
/// Compute the array of equivalence classes of the states of an automaton.
/// Each class is listed in the same order as the OCaml [state list].
pub fn[L : Compare] Automaton::reduce(
  self : Automaton[L],
) -> Array[Array[Int32]] {
  let env = hopcroft_reduce_aux(self)
  let sp = env.state_partition
  let mapping : Array[Array[Int32]] = Array::makei(sp.length(), _ => [])
  sp.iter_all(set => {
    let pi = Partition::represent(set)
    sp.iter(set, i => mapping[pi].push(i))
    // OCaml builds the list by prepending
    mapping[pi].rev_in_place()
  })
  mapping
}

///|
/// Convenience wrapper around [Automaton::reduce].
pub fn[L : Compare] hopcroft_reduce(
  states~ : Int32,
  partitions~ : Array[Array[Int32]],
  transitions~ : Array[Transition[L]],
) -> Array[Array[Int32]] {
  { states, partitions, transitions, }.reduce()
}
