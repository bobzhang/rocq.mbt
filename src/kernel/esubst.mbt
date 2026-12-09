// Port of kernel/esubst.ml: explicit lifts and substitutions.

///|
/// Esubst.lift
#derive(Eq, Debug)
pub(all) enum Lift {
  ELID
  ELSHFT(Lift, Int32)
  ELLFT(Int32, Lift)
}

///|
pub let el_id : Lift = ELID

///|
fn el_shft_rec(n : Int32, el : Lift) -> Lift {
  match el {
    ELSHFT(el, k) => ELSHFT(el, k + n)
    el => ELSHFT(el, n)
  }
}

///|
pub fn el_shft(n : Int32, el : Lift) -> Lift {
  if n == 0 {
    el
  } else {
    el_shft_rec(n, el)
  }
}

///|
fn el_liftn_rec(n : Int32, el : Lift) -> Lift {
  match el {
    ELID => ELID
    ELLFT(k, el) => ELLFT(n + k, el)
    el => ELLFT(n, el)
  }
}

///|
pub fn el_liftn(n : Int32, el : Lift) -> Lift {
  if n == 0 {
    el
  } else {
    el_liftn_rec(n, el)
  }
}

///|
pub fn el_lift(el : Lift) -> Lift {
  el_liftn_rec(1, el)
}

///|
pub fn reloc_rel(n : Int32, el : Lift) -> Int32 {
  match el {
    ELID => n
    ELLFT(k, el) => if n <= k { n } else { reloc_rel(n - k, el) + k }
    ELSHFT(el, k) => reloc_rel(n + k, el)
  }
}

///|
pub fn is_lift_id(el : Lift) -> Bool {
  match el {
    ELID => true
    ELSHFT(e, n) => n == 0 && is_lift_id(e)
    ELLFT(_, e) => is_lift_id(e)
  }
}

///|
#derive(Debug)
pub(all) enum OrVar[A] {
  Arg(A)
  Var(Int32)
}

///|
#derive(Debug)
enum Tree[A] {
  Leaf(Int32, OrVar[A])
  Node(Int32, OrVar[A], Tree[A], Tree[A], Int32)
}

///|
/// Esubst.subs: skewed lists of values interspersed with shifts.
#derive(Debug)
pub enum Subs[A] {
  Nil(Int32, Int32)
  Cons(Int32, Tree[A], Subs[A])
}

///|
fn[A] tree_eval(t : Tree[A]) -> Int32 {
  match t {
    Leaf(w, _) => w
    Node(w1, _, _, _, w2) => w1 + w2
  }
}

///|
fn[A] leaf(x : OrVar[A]) -> Tree[A] {
  Leaf(0, x)
}

///|
fn[A] node(x : OrVar[A], t1 : Tree[A], t2 : Tree[A]) -> Tree[A] {
  Node(0, x, t1, t2, tree_eval(t1) + tree_eval(t2))
}

///|
/// Result of a lookup: either a value found at shift [w], or a relative index.
priv enum Got[A] {
  Found(Int32, OrVar[A])
  Beyond(Int32, Int32)
}

///|
fn[A] tree_get(
  h : Int32,
  w : Int32,
  t : Tree[A],
  i : Int32,
) -> (Int32, OrVar[A]) {
  match t {
    Leaf(w2, x) => {
      let w = w + w2
      if i == 0 {
        (w, x)
      } else {
        abort("tree_get")
      }
    }
    Node(w2, x, t1, t2, _) => {
      let w = w + w2
      if i == 0 {
        (w, x)
      } else {
        let h = h / 2
        if i <= h {
          tree_get(h, w, t1, i - 1)
        } else {
          tree_get(h, w + tree_eval(t1), t2, i - h - 1)
        }
      }
    }
  }
}

///|
fn[A] subs_get(w : Int32, l : Subs[A], i : Int32) -> Got[A] {
  match l {
    Nil(w2, n) => {
      let w = w + w2
      if i < n {
        Found(w, Var(i + 1))
      } else {
        Beyond(n + w, i - n)
      }
    }
    Cons(h, t, rem) =>
      if i < h {
        let (w, x) = tree_get(h, w, t, i)
        Found(w, x)
      } else {
        subs_get(tree_eval(t) + w, rem, i - h)
      }
  }
}

///|
fn[A] tree_write(w : Int32, t : Tree[A]) -> Tree[A] {
  match t {
    Leaf(w2, x) => Leaf(w + w2, x)
    Node(w2, x, t1, t2, wt) => Node(w + w2, x, t1, t2, wt)
  }
}

///|
fn[A] write(w : Int32, l : Subs[A]) -> Subs[A] {
  match l {
    Nil(w2, n) => Nil(w + w2, n)
    Cons(h, t, rem) => Cons(h, tree_write(w, t), rem)
  }
}

///|
fn[A] cons(x : OrVar[A], l : Subs[A]) -> Subs[A] {
  match l {
    Cons(h1, t1, Cons(h2, t2, rem)) =>
      if h1 == h2 {
        Cons(1 + h1 + h2, node(x, t1, t2), rem)
      } else {
        Cons(1, leaf(x), l)
      }
    _ => Cons(1, leaf(x), l)
  }
}

///|
/// Esubst.expand_rel: [Ok((k, v))] means the value [v] lifted by [k];
/// [Err((n, None))] a relative index [n] in a context with no value;
/// [Err((n, Some(p)))] an index past the domain of the substitution.
pub fn[A] expand_rel(
  n : Int32,
  s : Subs[A],
) -> Result[(Int32, A), (Int32, Int32?)] {
  match subs_get(0, s, n - 1) {
    Found(k, Arg(v)) => Ok((k, v))
    Found(k, Var(i)) => Err((k + i, None))
    Beyond(k, i) => Err((k + i + 1, Some(i + 1)))
  }
}

///|
pub fn[A] is_subs_id(s : Subs[A]) -> Bool {
  match s {
    Nil(w, _) => w == 0
    Cons(_, _, _) => false
  }
}

///|
pub fn[A] subs_cons(v : A, s : Subs[A]) -> Subs[A] {
  cons(Arg(v), s)
}

///|
fn[A] push_vars_until(i : Int32, k : Int32, s : Subs[A]) -> Subs[A] {
  let mut k = k
  let mut s = s
  while k != i {
    s = cons(Var(k), s)
    k -= 1
  }
  s
}

///|
pub fn[A] subs_liftn(n : Int32, s : Subs[A]) -> Subs[A] {
  if n == 0 {
    s
  } else {
    match s {
      Nil(0, m) => Nil(0, m + n)
      _ => push_vars_until(0, n, write(n, s))
    }
  }
}

///|
pub fn[A] subs_lift(s : Subs[A]) -> Subs[A] {
  match s {
    Nil(0, m) => Nil(0, m + 1)
    _ => cons(Var(1), write(1, s))
  }
}

///|
pub fn[A] subs_id(n : Int32) -> Subs[A] {
  Nil(0, n)
}

///|
pub fn[A] subs_shft(n : Int32, s : Subs[A]) -> Subs[A] {
  write(n, s)
}

///|
fn[A] tree_pop(
  h : Int32,
  n : Int32,
  i : Int32,
  rem : Subs[A],
  s : Tree[A],
) -> (Int32, Subs[A]) {
  if n == 0 {
    return (i, Cons(h, s, rem))
  }
  match s {
    Leaf(_, _) => if n == 1 { (i, rem) } else { abort("tree_pop") }
    Node(w, _, t1, t2, _) => {
      let h = h >> 1
      let n = n - 1
      let i = w + i
      if n - 1 >= h {
        tree_pop(h, n - h, tree_eval(t1) + i, rem, t2)
      } else {
        tree_pop(h, n, i, Cons(h, t2, rem), t1)
      }
    }
  }
}

///|
fn[A] subs_pop_rec(n : Int32, i : Int32, s : Subs[A]) -> (Int32, Subs[A]) {
  if n == 0 {
    return (i, s)
  }
  match s {
    Nil(w, m) => (i + n, Nil(w, m - n))
    Cons(h, t, rem) =>
      if n >= h {
        subs_pop_rec(n - h, tree_eval(t) + i, rem)
      } else {
        tree_pop(h, n, i, rem, t)
      }
  }
}

///|
pub fn[A] subs_popn(n : Int32, e : Subs[A]) -> Subs[A] {
  let (k, e) = subs_pop_rec(n, 0, e)
  write(k, e)
}

///|
pub fn[A] subs_pop(e : Subs[A]) -> Subs[A] {
  subs_popn(1, e)
}

///|
fn pop_lift(n : Int32, i : Int32, e : Lift) -> (Int32, Lift) {
  if n == 0 {
    return (i, e)
  }
  match e {
    ELID => (i, e)
    ELLFT(k, e) =>
      if k <= n {
        pop_lift(n - k, i, e)
      } else {
        (i, ELLFT(k - n, e))
      }
    ELSHFT(e, k) => pop_lift(n + k, i + k, e)
  }
}

///|
fn[A, B] apply_lift(mk : (Lift, A) -> B, e : Lift, x : OrVar[A]) -> OrVar[B] {
  match x {
    Var(i) => Var(reloc_rel(i, e))
    Arg(v) => Arg(mk(e, v))
  }
}

///|
fn[A, B] lift_tree(
  mk : (Lift, A) -> B,
  e : Lift,
  t : Tree[A],
) -> (Tree[B], Lift) {
  match t {
    Leaf(w, x) => {
      let (n, e) = pop_lift(w, 0, e)
      (Leaf(w + n, apply_lift(mk, e, x)), e)
    }
    Node(w, x, t1, t2, _) => {
      let (n, e) = pop_lift(w, 0, e)
      let x = apply_lift(mk, e, x)
      let (t1, e) = lift_tree(mk, e, t1)
      let (t2, e) = lift_tree(mk, e, t2)
      (Node(w + n, x, t1, t2, tree_eval(t1) + tree_eval(t2)), e)
    }
  }
}

///|
fn[A] lift_id(e : Lift, i : Int32, n : Int32) -> Subs[A] {
  match e {
    ELID => Nil(i, n - i)
    ELSHFT(e, k) => lift_id(e, i + k, n + k)
    ELLFT(k, e) =>
      if k <= i {
        write(k, lift_id(e, i - k, n - k))
      } else if k <= n {
        let s = lift_id(e, 0, n - k)
        let s = write(k, s)
        push_vars_until(i, k, s)
      } else {
        abort("lift_id")
      }
  }
}

///|
/// Esubst.lift_subst
pub fn[A, B] lift_subst(mk : (Lift, A) -> B, e : Lift, s : Subs[A]) -> Subs[B] {
  match s {
    Nil(w, m) => {
      let (n, e) = pop_lift(w, 0, e)
      write(w + n, lift_id(e, 0, m))
    }
    Cons(h, t, rem) => {
      let (t, e) = lift_tree(mk, e, t)
      let rem = lift_subst(mk, e, rem)
      Cons(h, t, rem)
    }
  }
}

///|
fn[A] resize(m : Int32, s : Subs[A]) -> Subs[A] {
  match s {
    Nil(w, _) => if m < 0 { abort("resize") } else { Nil(w, m) }
    Cons(h, t, rem) => Cons(h, t, resize(m - h, rem))
  }
}

///|
fn[A, B] apply_subs(
  mk : (Subs[A], B) -> A,
  lft : (Int32, A) -> A,
  s1 : Subs[A],
  x : OrVar[B],
) -> OrVar[A] {
  match x {
    Arg(v) => Arg(mk(s1, v))
    Var(i) =>
      match expand_rel(i, s1) {
        Ok((k, x)) => Arg(lft(k, x))
        Err((i, _)) => Var(i)
      }
  }
}

///|
fn[A, B] tree_comp(
  mk : (Subs[A], B) -> A,
  lft : (Int32, A) -> A,
  s1 : Subs[A],
  t : Tree[B],
) -> (Tree[A], Subs[A]) {
  match t {
    Leaf(w, x) => {
      let (n, s1) = subs_pop_rec(w, 0, s1)
      let x = apply_subs(mk, lft, s1, x)
      (Leaf(n, x), s1)
    }
    Node(w, x, t1, t2, _) => {
      let (n, s1) = subs_pop_rec(w, 0, s1)
      let x = apply_subs(mk, lft, s1, x)
      let (t1, s1) = tree_comp(mk, lft, s1, t1)
      let (t2, s1) = tree_comp(mk, lft, s1, t2)
      (Node(n, x, t1, t2, tree_eval(t1) + tree_eval(t2)), s1)
    }
  }
}

///|
/// Esubst.comp: [comp(mk, lft, s1, s2)] is the substitution equivalent to
/// applying [s2] then [s1].
pub fn[A, B] comp(
  mk : (Subs[A], B) -> A,
  lft : (Int32, A) -> A,
  s1 : Subs[A],
  s2 : Subs[B],
) -> Subs[A] {
  match s2 {
    Nil(w, m) => {
      let (n, s1) = subs_pop_rec(w, 0, s1)
      write(n, resize(m, s1))
    }
    Cons(h, t, rem) => {
      let (t, s1) = tree_comp(mk, lft, s1, t)
      let rem = comp(mk, lft, s1, rem)
      Cons(h, t, rem)
    }
  }
}

///|
/// Esubst.Internal.or_rel
pub(all) enum OrRel[A] {
  REL(Int32)
  VAL(Int32, A)
}

///|
fn[A] to_rel(shift : Int32, x : OrVar[A]) -> OrRel[A] {
  match x {
    Var(i) => REL(i + shift)
    Arg(v) => VAL(shift, v)
  }
}

///|
fn[A] get_tree_subst(
  shift : Int32,
  accu : @list.List[OrRel[A]],
  t : Tree[A],
) -> @list.List[OrRel[A]] {
  match t {
    Leaf(w, x) => accu.prepend(to_rel(shift + w, x))
    Node(w, x, l, r, _) => {
      let accu = get_tree_subst(shift + w + tree_eval(l), accu, r)
      let accu = get_tree_subst(shift + w, accu, l)
      accu.prepend(to_rel(shift + w, x))
    }
  }
}

///|
fn[A] get_subst(
  shift : Int32,
  accu : @list.List[OrRel[A]],
  s : Subs[A],
) -> @list.List[OrRel[A]] {
  match s {
    Nil(w, n) => {
      let arr : Array[OrRel[A]] = Array::makei(n, i => REL(w + i + shift + 1))
      @list.List(arr).concat(accu)
    }
    Cons(_, t, s) => {
      let accu = get_subst(shift + tree_eval(t), accu, s)
      get_tree_subst(shift, accu, t)
    }
  }
}

///|
fn[A] get_shift(accu : Int32, s : Subs[A]) -> Int32 {
  match s {
    Nil(w, n) => accu + w + n
    Cons(_, t, s) => get_shift(tree_eval(t) + accu, s)
  }
}

///|
/// Esubst.Internal.repr: the list of values/indices and the final shift.
pub fn[A] subs_repr(s : Subs[A]) -> (Array[OrRel[A]], Int32) {
  let shift = get_shift(0, s)
  let subs = get_subst(0, @list.List([]), s)
  (subs.to_array(), shift)
}

///|
/// Esubst.eq_lift: structural equality of lifts.
pub fn eq_lift(a : Lift, b : Lift) -> Bool {
  match (a, b) {
    (ELID, ELID) => true
    (ELSHFT(a, i), ELSHFT(b, j)) => i == j && eq_lift(a, b)
    (ELLFT(i, a), ELLFT(j, b)) => i == j && eq_lift(a, b)
    _ => false
  }
}
