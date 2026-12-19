// Port of engine/nameops.ml: identifiers and names utilities.
//
// Identifiers are plain [String]s (as [Names.Id.t] in the kernel port).

///|
/// Nameops.Subscript.t: the subscript of an identifier.
#derive(Eq, Debug)
pub(all) struct Subscript {
  /// Number of leading zeros of the subscript
  ss_zero : Int32
  /// Digital value of the subscript, zero meaning empty
  ss_subs : Int32
}

///|
fn subscript_overflow(n : Int32) -> Bool {
  n % 10 == 9 && (n / 10 == 0 || subscript_overflow(n / 10))
}

///|
/// Subscript.zero
pub let subscript_zero : Subscript = { ss_subs: 0, ss_zero: 0, }

///|
/// Subscript.succ
pub fn Subscript::succ(self : Subscript) -> Subscript {
  let s = self
  if s.ss_subs == 0 {
    if s.ss_zero == 0 {
      // [] -> [0]
      { ss_zero: 1, ss_subs: 0, }
    } else {
      // [0...00] -> [0..01]
      { ss_zero: s.ss_zero - 1, ss_subs: 1, }
    }
  } else if subscript_overflow(s.ss_subs) {
    if s.ss_zero == 0 {
      // [9...9] -> [10...0]
      { ss_zero: 0, ss_subs: 1 + s.ss_subs, }
    } else {
      // [0...009...9] -> [0...010...0]
      { ss_zero: s.ss_zero - 1, ss_subs: 1 + s.ss_subs, }
    }
  } else {
    // [0...0n] -> [0...0{n+1}]
    { ss_zero: s.ss_zero, ss_subs: s.ss_subs + 1, }
  }
}

///|
/// Subscript.compare: lexicographic order is reversed in order to ensure
/// that [succ] is strictly increasing.
pub impl Compare for Subscript with fn compare(s1, s2) {
  let c = s1.ss_subs.compare(s2.ss_subs)
  if c == 0 {
    s1.ss_zero.compare(s2.ss_zero)
  } else {
    c
  }
}

///|
fn is_digit(c : Char) -> Bool {
  c >= '0' && c <= '9'
}

///|
fn cut_ident(skip_quote : Bool, s : String) -> Int32 {
  let slen = s.length()
  // [n'] is the position of the first non nullary digit
  fn numpart(n : Int32, n2 : Int32) -> Int32 {
    if n == 0 {
      // ident made of _ and digits only [and ' if skip_quote]: don't cut it
      slen
    } else {
      let c = s.code_unit_at(n - 1).to_int()
      if c == '0'.to_int() && n != slen {
        numpart(n - 1, n2)
      } else if '0'.to_int() <= c && c <= '9'.to_int() {
        numpart(n - 1, n - 1)
      } else if skip_quote && (c == '\''.to_int() || c == '_'.to_int()) {
        numpart(n - 1, n - 1)
      } else {
        n2
      }
    }
  }

  numpart(slen, slen)
}

///|
fn string_sub(s : String, start : Int32, len : Int32) -> String {
  s.unsafe_substring(start~, end=start + len)
}

///|
/// Nameops.repr_ident
pub fn repr_ident(s : String) -> (String, Int32?) {
  let numstart = cut_ident(false, s)
  let slen = s.length()
  if numstart == slen {
    (s, None)
  } else {
    let digits = string_sub(s, numstart, slen - numstart)
    (string_sub(s, 0, numstart), Some(digits_to_int(digits)))
  }
}

///|
/// Nameops.make_ident
pub fn make_ident(sa : String, n : Int32?) -> String {
  match n {
    Some(n) => {
      let c = sa.code_unit_at(sa.length() - 1).to_int()
      if c < '0'.to_int() || c > '9'.to_int() {
        sa + n.to_string()
      } else {
        sa + "_" + n.to_string()
      }
    }
    None => sa
  }
}

///|
/// Nameops.root_of_id: remove trailing digits, ' and _
pub fn root_of_id(id : String) -> String {
  let suffixstart = cut_ident(true, id)
  string_sub(id, 0, suffixstart)
}

///|
/// Nameops.increment_subscript: return the same identifier as the original
/// one but whose subscript is incremented. If the original identifier does
/// not have a suffix, [0] is appended to it.
///
/// [bar] -> [bar0], [bar0] -> [bar1], [bar00] -> [bar01], [bar1] -> [bar2],
/// [bar01] -> [bar02], [bar9] -> [bar10], [bar09] -> [bar10],
/// [bar99] -> [bar100]
pub fn increment_subscript(id : String) -> String {
  let len = id.length()
  let chars : Array[Char] = id.to_array()
  fn add(carrypos : Int32) -> String {
    let c = chars[carrypos]
    if is_digit(c) {
      if c == '9' {
        if carrypos <= 0 {
          abort("increment_subscript")
        }
        add(carrypos - 1)
      } else {
        let newid = chars.copy()
        for i in (carrypos + 1)..<len {
          newid[i] = '0'
        }
        newid[carrypos] = Int32::unsafe_to_char(c.to_int() + 1)
        String::from_array(newid)
      }
    } else {
      let newid = chars.copy()
      newid.push('0')
      if carrypos < len - 1 {
        for i in (carrypos + 1)..<len {
          newid[i] = '0'
        }
        newid[carrypos + 1] = '1'
      }
      String::from_array(newid)
    }
  }

  add(len - 1)
}

///|
/// Nameops.has_subscript
pub fn has_subscript(id : String) -> Bool {
  is_digit(Int32::unsafe_to_char(id.code_unit_at(id.length() - 1).to_int()))
}

///|
/// Nameops.get_subscript
pub fn get_subscript(id : String) -> (String, Subscript) {
  let len = id.length()
  let mut pos = len - 1
  let suf : Array[Int32] = []
  while pos >= 0 {
    let c = id.code_unit_at(pos).to_int()
    if c >= '0'.to_int() && c <= '9'.to_int() {
      suf.push(c - '0'.to_int())
      pos -= 1
    } else {
      break
    }
  }
  suf.rev_in_place()
  if pos == len - 1 {
    (id, subscript_zero)
  } else {
    let base = string_sub(id, 0, pos + 1)
    let mut i = 0
    while i < suf.length() && suf[i] == 0 {
      i += 1
    }
    let ss_zero = i
    let mut ss_subs = 0
    while i < suf.length() {
      ss_subs = 10 * ss_subs + suf[i]
      i += 1
    }
    (base, { ss_subs, ss_zero, })
  }
}

///|
fn make_zeros(n : Int32) -> String {
  let buf = StringBuilder()
  for _ in 0..<n {
    buf.write_char('0')
  }
  buf.to_string()
}

///|
/// Nameops.add_subscript: append the subscript to the identifier.
pub fn add_subscript(id : String, ss : Subscript) -> String {
  if ss == subscript_zero {
    id
  } else if ss.ss_subs == 0 {
    id + make_zeros(ss.ss_zero)
  } else {
    id + make_zeros(ss.ss_zero) + ss.ss_subs.to_string()
  }
}

///|
/// Nameops.forget_subscript
pub fn forget_subscript(id : String) -> String {
  let numstart = cut_ident(false, id)
  string_sub(id, 0, numstart) + "0"
}

///|
/// Nameops.add_suffix
pub fn add_suffix(id : String, s : String) -> String {
  id + s
}

///|
/// Nameops.add_prefix
pub fn add_prefix(s : String, id : String) -> String {
  s + id
}

///|
/// Nameops.atompart_of_id: remove trailing digits
pub fn atompart_of_id(id : String) -> String {
  repr_ident(id).0
}

// SegTree: efficient lookup of the next free integer ------------------------

///|
/// Segment trees: sets of integers represented as disjoint, non-adjacent
/// segments [p, q[. Invariant: for any two segments [p1, q1[, [p2, q2[ either
/// they are equal, or p1 < q1 < p2 < q2, or p2 < q2 < p1 < q1.
///
/// The segments are indexed by their (exclusive) upper bound [q], both in
/// increasing ([byq]) and decreasing ([negq], keyed by [-q]) order, so that
/// the OCaml [find_first_opt (fun (_, q) -> n < q)] and
/// [find_last_opt (fun (_, q) -> q <= n)] are logarithmic.
priv struct SegTree {
  byq : @sorted_map.SortedMap[Int32, Int32]
  negq : @sorted_map.SortedMap[Int32, Int32]
}

///|
let segtree_empty : SegTree = {
  byq: @sorted_map.SortedMap::empty(),
  negq: @sorted_map.SortedMap::empty(),
}

///|
fn SegTree::add_seg_raw(self : SegTree, p : Int32, q : Int32) -> SegTree {
  { byq: self.byq.insert(q, p), negq: self.negq.insert(-q, p), }
}

///|
fn SegTree::remove_seg_raw(self : SegTree, p : Int32, q : Int32) -> SegTree {
  ignore(p)
  { byq: self.byq.remove(q), negq: self.negq.remove(-q), }
}

///|
/// The first segment (in increasing order) with [n < q].
fn SegTree::find_first_above(self : SegTree, n : Int32) -> (Int32, Int32)? {
  if n == 2147483647 {
    return None
  }
  for q, p in self.byq.range(low=n + 1, high=2147483647) {
    return Some((p, q))
  }
  None
}

///|
/// The last segment (in increasing order) with [q <= n].
fn SegTree::find_last_below(self : SegTree, n : Int32) -> (Int32, Int32)? {
  for nq, p in self.negq.range(low=-n, high=2147483647) {
    return Some((p, -nq))
  }
  None
}

///|
fn SegTree::max_seg(self : SegTree) -> (Int32, Int32)? {
  for nq, p in self.negq {
    return Some((p, -nq))
  }
  None
}

///|
fn SegTree::mem(self : SegTree, n : Int32) -> Bool {
  match self.find_first_above(n) {
    None => false
    Some((p, _)) => p <= n
  }
}

///|
fn SegTree::add(self : SegTree, n : Int32) -> SegTree {
  let s = self
  match s.find_first_above(n) {
    None =>
      // n larger than all elements
      match s.max_seg() {
        None => s.add_seg_raw(n, n + 1)
        Some((pl, ql)) =>
          if n == ql {
            s.remove_seg_raw(pl, ql).add_seg_raw(pl, n + 1)
          } else {
            s.add_seg_raw(n, n + 1)
          }
      }
    Some((pr, qr)) =>
      if pr <= n {
        s // already present
      } else {
        match s.find_last_below(n) {
          None =>
            // n smaller than all elements
            if pr == n + 1 {
              s.remove_seg_raw(pr, qr).add_seg_raw(n, qr)
            } else {
              s.add_seg_raw(n, n + 1)
            }
          Some((pl, ql)) =>
            // pl < ql <= n < pr < qr
            if ql == n && pr == n + 1 {
              s
              .remove_seg_raw(pr, qr)
              .remove_seg_raw(pl, ql)
              .add_seg_raw(pl, qr)
            } else if ql == n {
              s.remove_seg_raw(pl, ql).add_seg_raw(pl, n + 1)
            } else if pr == n + 1 {
              s.remove_seg_raw(pr, qr).add_seg_raw(n, qr)
            } else {
              s.add_seg_raw(n, n + 1)
            }
        }
      }
  }
}

///|
fn SegTree::count(self : SegTree) -> Int32 {
  let mut acc = 0
  for q, p in self.byq {
    acc += q - p
  }
  acc
}

///|
fn SegTree::union(s1 : SegTree, s2 : SegTree) -> SegTree {
  let (smaller, bigger) = if s1.count() <= s2.count() {
    (s1, s2)
  } else {
    (s2, s1)
  }
  let mut acc = bigger
  for q, p in smaller.byq {
    for x in p..<q {
      acc = acc.add(x)
    }
  }
  acc
}

///|
fn SegTree::remove(self : SegTree, n : Int32) -> SegTree {
  let s = self
  match s.find_first_above(n) {
    None => s
    Some((pr, qr)) =>
      if pr <= n {
        let s = s.remove_seg_raw(pr, qr)
        if pr + 1 == qr {
          s
        } else if pr == n {
          s.add_seg_raw(n + 1, qr)
        } else if n + 1 == qr {
          s.add_seg_raw(pr, n)
        } else {
          s.add_seg_raw(n + 1, qr).add_seg_raw(pr, n)
        }
      } else {
        s
      }
  }
}

///|
/// [next n s] returns the smallest integer [k] not in [s] s.t. [n <= k]
fn SegTree::next(self : SegTree, n : Int32) -> Int32 {
  match self.find_first_above(n) {
    None => n
    Some((p, q)) => if p <= n { q } else { n }
  }
}

///|
/// Efficient composition of [next] and [add]
fn SegTree::fresh(self : SegTree, n : Int32) -> (Int32, SegTree) {
  let s = self
  match s.find_first_above(n) {
    None => {
      let s = match s.max_seg() {
        None => s.add_seg_raw(n, n + 1)
        Some((pl, ql)) =>
          if n == ql {
            s.remove_seg_raw(pl, ql).add_seg_raw(pl, n + 1)
          } else {
            s.add_seg_raw(n, n + 1)
          }
      }
      (n, s)
    }
    Some((pr, qr)) =>
      if pr <= n {
        // equivalent to adding qr
        let next = s.find_first_above(qr)
        let s = match next {
          None => s.remove_seg_raw(pr, qr).add_seg_raw(pr, qr + 1)
          Some((pk, qk)) =>
            if qr + 1 == pk {
              s
              .remove_seg_raw(pr, qr)
              .remove_seg_raw(pk, qk)
              .add_seg_raw(pr, qk)
            } else {
              s.remove_seg_raw(pr, qr).add_seg_raw(pr, qr + 1)
            }
        }
        (qr, s)
      } else {
        (n, s.add(n))
      }
  }
}

///|
fn SegTree::max_elt_opt(self : SegTree) -> Int32? {
  self.max_seg().map(pq => pq.1 - 1)
}

// SubSet --------------------------------------------------------------------

///|
/// Sets of subscripts, represented by case-splitting on [ss_zero]. If it is
/// zero, we store the number in the [num] set. Otherwise, we know the set of
/// possible values is finite. At position k, [pre] contains a set of maximum
/// size 10^k representing k-digit numbers with at least one leading zero.
priv struct SubSet {
  num : SegTree
  pre : @list.List[SegTree]
}

///|
let subset_empty : SubSet = { num: segtree_empty, pre: @list.List([]), }

///|
fn pow10(k : Int32, accu : Int32) -> Int32 {
  if k <= 0 {
    accu
  } else {
    pow10(k - 1, 10 * accu)
  }
}

///|
fn log10(n : Int32, accu : Int32) -> Int32 {
  if n <= 0 {
    accu
  } else {
    log10(n / 10, accu + 1)
  }
}

///|
fn max_subscript(ss : Subscript) -> Int32 {
  let exp = log10(ss.ss_subs, 0) + ss.ss_zero - 1
  pow10(exp, 1)
}

///|
fn list_assign(
  l : @list.List[SegTree],
  i : Int32,
  v : SegTree,
) -> @list.List[SegTree] {
  let a = l.to_array()
  a[i] = v
  list_of_array(a)
}

///|
fn[A] list_of_array(a : Array[A]) -> @list.List[A] {
  let mut res = @list.List([])
  for i = a.length() - 1; i >= 0; i = i - 1 {
    res = res.prepend(a[i])
  }
  res
}

///|
fn SubSet::add(self : SubSet, ss : Subscript) -> SubSet {
  let s = self
  if ss.ss_zero == 0 {
    { ..s, num: s.num.add(ss.ss_subs), }
  } else {
    let pre = s.pre.to_array()
    while pre.length() < ss.ss_zero {
      pre.push(segtree_empty)
    }
    pre[ss.ss_zero - 1] = pre[ss.ss_zero - 1].add(ss.ss_subs)
    { ..s, pre: list_of_array(pre), }
  }
}

///|
fn SubSet::union(s1 : SubSet, s2 : SubSet) -> SubSet {
  let p1 = s1.pre.to_array()
  let p2 = s2.pre.to_array()
  let pre : Array[SegTree] = []
  let n = if p1.length() > p2.length() { p1.length() } else { p2.length() }
  for i in 0..<n {
    if i < p1.length() && i < p2.length() {
      pre.push(SegTree::union(p1[i], p2[i]))
    } else if i < p1.length() {
      pre.push(p1[i])
    } else {
      pre.push(p2[i])
    }
  }
  { num: SegTree::union(s1.num, s2.num), pre: list_of_array(pre), }
}

///|
fn SubSet::remove(self : SubSet, ss : Subscript) -> SubSet {
  let s = self
  if ss.ss_zero == 0 {
    { ..s, num: s.num.remove(ss.ss_subs), }
  } else {
    match s.pre.nth(ss.ss_zero - 1) {
      None => s
      Some(m) =>
        { ..s, pre: list_assign(s.pre, ss.ss_zero - 1, m.remove(ss.ss_subs)), }
    }
  }
}

///|
fn SubSet::mem(self : SubSet, ss : Subscript) -> Bool {
  if ss.ss_zero == 0 {
    self.num.mem(ss.ss_subs)
  } else {
    match self.pre.nth(ss.ss_zero - 1) {
      None => false
      Some(m) => m.mem(ss.ss_subs)
    }
  }
}

///|
/// [0]
let ss_O : Subscript = { ss_zero: 1, ss_subs: 0, }

///|
fn SubSet::next(self : SubSet, ss : Subscript) -> Subscript {
  let s = self
  if ss.ss_zero > 0 {
    match s.pre.nth(ss.ss_zero - 1) {
      None => ss
      Some(m) => {
        let next = m.next(ss.ss_subs)
        let max = max_subscript(ss)
        if max <= next {
          // overflow
          { ss_zero: 0, ss_subs: s.num.next(max), }
        } else {
          { ss_zero: ss.ss_zero, ss_subs: next, }
        }
      }
    }
  } else if ss.ss_subs == 0 {
    // Handle specially []
    if !s.num.mem(0) {
      subscript_zero
    } else {
      match s.pre {
        Empty => ss_O
        More(m, ..) =>
          if m.mem(0) {
            { ss_zero: 0, ss_subs: s.num.next(1), }
          } else {
            ss_O
          }
      }
    }
  } else {
    { ss_zero: 0, ss_subs: s.num.next(ss.ss_subs), }
  }
}

///|
fn SubSet::fresh(self : SubSet, ss : Subscript) -> (Subscript, SubSet) {
  let s = self
  if ss.ss_zero > 0 {
    match s.pre.nth(ss.ss_zero - 1) {
      None => (ss, s.add(ss))
      Some(m) => {
        let (subs, m) = m.fresh(ss.ss_subs)
        let max = max_subscript(ss)
        if max <= subs {
          let (subs, num) = s.num.fresh(max)
          ({ ss_zero: 0, ss_subs: subs, }, { ..s, num, })
        } else {
          let s = { ..s, pre: list_assign(s.pre, ss.ss_zero - 1, m), }
          ({ ss_zero: ss.ss_zero, ss_subs: subs, }, s)
        }
      }
    }
  } else if ss.ss_subs == 0 {
    if !s.num.mem(0) {
      (subscript_zero, { num: s.num.add(0), pre: s.pre, })
    } else {
      match s.pre {
        Empty =>
          (ss_O, { num: s.num, pre: @list.List([segtree_empty.add(0)]), })
        More(m, tail=rem) =>
          if m.mem(0) {
            let (subs, num) = s.num.fresh(1)
            ({ ss_zero: 0, ss_subs: subs, }, { num, pre: s.pre, })
          } else {
            (ss_O, { num: s.num, pre: rem.prepend(segtree_empty.add(0)), })
          }
      }
    }
  } else {
    let (subs, num) = s.num.fresh(ss.ss_subs)
    ({ ss_zero: 0, ss_subs: subs, }, { ..s, num, })
  }
}

///|
fn SubSet::max_elt_opt(self : SubSet) -> Subscript? {
  let mut accu : Subscript? = None
  let all = [self.num] + self.pre.to_array()
  for i, m in all {
    match m.max_elt_opt() {
      None => ()
      Some(k) => {
        let ss : Subscript = { ss_zero: i, ss_subs: k, }
        match accu {
          None => accu = Some(ss)
          Some(ss2) => if Compare::compare(ss, ss2) > 0 { accu = Some(ss) }
        }
      }
    }
  }
  accu
}

// Fresh ---------------------------------------------------------------------

///|
/// Nameops.Fresh.t: sets of identifiers that allow to efficiently compute
/// fresh identifiers.
struct Fresh {
  map : @sorted_map.SortedMap[String, SubSet]
}

///|
/// Fresh.empty
pub let fresh_empty : Fresh = { map: @sorted_map.SortedMap::empty(), }

///|
/// Fresh.empty
pub fn Fresh::empty() -> Fresh {
  fresh_empty
}

///|
/// Fresh.add
pub fn Fresh::add(self : Fresh, id : String) -> Fresh {
  let (id, s) = get_subscript(id)
  let old = self.map.get(id).unwrap_or(subset_empty)
  { map: self.map.insert(id, old.add(s)), }
}

///|
/// Fresh.union
pub fn Fresh::union(self : Fresh, other : Fresh) -> Fresh {
  let mut m = self.map
  for k, s2 in other.map {
    match m.get(k) {
      None => m = m.insert(k, s2)
      Some(s1) => m = m.insert(k, SubSet::union(s1, s2))
    }
  }
  { map: m, }
}

///|
/// Fresh.remove
pub fn Fresh::remove(self : Fresh, id : String) -> Fresh {
  let (id, s) = get_subscript(id)
  match self.map.get(id) {
    Some(old) => { map: self.map.insert(id, old.remove(s)), }
    None => self
  }
}

///|
/// Fresh.mem
pub fn Fresh::mem(self : Fresh, id : String) -> Bool {
  let (id, s) = get_subscript(id)
  match self.map.get(id) {
    Some(m) => m.mem(s)
    None => false
  }
}

///|
/// Fresh.next: the smallest identifier with the same root and a greater or
/// equal subscript which is not in the set.
pub fn Fresh::next(self : Fresh, id0 : String) -> String {
  let (id, s) = get_subscript(id0)
  match self.map.get(id) {
    None => id0
    Some(old) => add_subscript(id, old.next(s))
  }
}

///|
/// Fresh.fresh: efficient composition of [next] and [add].
pub fn Fresh::fresh(self : Fresh, id0 : String) -> (String, Fresh) {
  let (id, s) = get_subscript(id0)
  match self.map.get(id) {
    None => (id0, { map: self.map.insert(id, subset_empty.add(s)), })
    Some(old) => {
      let (ss, n) = old.fresh(s)
      (add_subscript(id, ss), { map: self.map.insert(id, n), })
    }
  }
}

///|
/// Fresh.of_list
pub fn Fresh::of_list(l : Array[String]) -> Fresh {
  let mut acc = fresh_empty
  for id in l {
    acc = acc.add(id)
  }
  acc
}

///|
/// Fresh.of_set
pub fn Fresh::of_set(s : @sorted_set.SortedSet[String]) -> Fresh {
  let mut acc = fresh_empty
  for id in s {
    acc = acc.add(id)
  }
  acc
}

///|
/// Fresh.of_named_context_val
pub fn Fresh::of_named_context_val(s : @kernel.NamedContextVal) -> Fresh {
  Fresh::of_set(s.ids())
}

///|
/// Fresh.max_map
pub fn Fresh::max_map(self : Fresh) -> @sorted_map.SortedMap[String, Subscript] {
  let mut acc = @sorted_map.SortedMap::empty()
  for id, m in self.map {
    match m.max_elt_opt() {
      Some(ss) => acc = acc.insert(id, ss)
      None => ()
    }
  }
  acc
}

// Names ---------------------------------------------------------------------

///|
/// Nameops.Name.IsAnonymous
pub(all) suberror IsAnonymous

///|
/// Nameops.Name.fold_left
pub fn[A] name_fold_left(
  f : (A, String) -> A raise?,
  a : A,
  na : @kernel.Name,
) -> A raise? {
  match na {
    Name(id) => f(a, id)
    Anonymous => a
  }
}

///|
/// Nameops.Name.fold_right
pub fn[A] name_fold_right(
  f : (String, A) -> A raise?,
  na : @kernel.Name,
  a : A,
) -> A raise? {
  match na {
    Name(id) => f(id, a)
    Anonymous => a
  }
}

///|
/// Nameops.Name.iter
pub fn name_iter(f : (String) -> Unit raise?, na : @kernel.Name) -> Unit raise? {
  match na {
    Name(id) => f(id)
    Anonymous => ()
  }
}

///|
/// Nameops.Name.map
pub fn name_map(
  f : (String) -> String raise?,
  na : @kernel.Name,
) -> @kernel.Name raise? {
  match na {
    Name(id) => Name(f(id))
    Anonymous => Anonymous
  }
}

///|
/// Nameops.Name.fold_left_map
pub fn[A] name_fold_left_map(
  f : (A, String) -> (A, String) raise?,
  a : A,
  na : @kernel.Name,
) -> (A, @kernel.Name) raise? {
  match na {
    Name(id) => {
      let (a, id) = f(a, id)
      (a, Name(id))
    }
    Anonymous => (a, Anonymous)
  }
}

///|
/// Nameops.Name.fold_right_map
pub fn[A] name_fold_right_map(
  f : (String, A) -> (String, A) raise?,
  na : @kernel.Name,
  a : A,
) -> (@kernel.Name, A) raise? {
  match na {
    Name(id) => {
      let (id, a) = f(id, a)
      (Name(id), a)
    }
    Anonymous => (Anonymous, a)
  }
}

///|
/// Nameops.Name.get_id
pub fn name_get_id(na : @kernel.Name) -> String raise IsAnonymous {
  match na {
    Name(id) => id
    Anonymous => raise IsAnonymous
  }
}

///|
/// Nameops.Name.pick
pub fn name_pick(na1 : @kernel.Name, na2 : @kernel.Name) -> @kernel.Name {
  match na1 {
    Name(_) => na1
    Anonymous => na2
  }
}

///|
/// Nameops.Name.pick_annot
pub fn name_pick_annot(
  na1 : @kernel.BinderAnnot,
  na2 : @kernel.BinderAnnot,
) -> @kernel.BinderAnnot {
  match na1.name {
    Name(_) => na1
    Anonymous => na2
  }
}

///|
/// Nameops.Name.cons
pub fn name_cons(
  na : @kernel.Name,
  l : @list.List[String],
) -> @list.List[String] {
  match na {
    Anonymous => l
    Name(id) => l.prepend(id)
  }
}

///|
/// Nameops.Name.to_option
pub fn name_to_option(na : @kernel.Name) -> String? {
  match na {
    Anonymous => None
    Name(id) => Some(id)
  }
}

///|
/// Nameops.pr_meta
pub fn pr_meta(m : Int32) -> @lib.Pp {
  @lib.int(m)
}

///|
/// Nameops.string_of_meta
pub fn string_of_meta(m : Int32) -> String {
  m.to_string()
}

///|
/// [int_of_string] on a string of decimal digits.
fn digits_to_int(s : String) -> Int32 {
  let mut n = 0
  for i in 0..<s.length() {
    n = n * 10 + (s.code_unit_at(i).to_int() - '0'.to_int())
  }
  n
}
