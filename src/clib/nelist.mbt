// Port of clib/neList.ml: non-empty lists.
//
// ['a NeList.t] is the struct [NeList[A]] (a head and a tail list).
// [NeList.of_list] on an empty list (OCaml: [Invalid_argument]) aborts.

///|
/// ['a NeList.t]
#derive(Eq, Debug)
pub struct NeList[A] {
  hd : A
  tl : @list.List[A]
}

///|
/// [NeList.head]
pub fn[A] NeList::head(self : NeList[A]) -> A {
  self.hd
}

///|
/// [NeList.tail]
pub fn[A] NeList::tail(self : NeList[A]) -> NeList[A]? {
  match self.tl {
    Empty => None
    More(y, tail=tl) => Some({ hd: y, tl, })
  }
}

///|
/// [NeList.singleton]
pub fn[A] NeList::singleton(x : A) -> NeList[A] {
  { hd: x, tl: @list.List([]), }
}

///|
/// [NeList.iter]
pub fn[A] NeList::iter(self : NeList[A], f : (A) -> Unit raise?) -> Unit raise? {
  f(self.hd)
  self.tl.each(f)
}

///|
/// [NeList.map]
pub fn[A, B] NeList::map(
  self : NeList[A],
  f : (A) -> B raise?,
) -> NeList[B] raise? {
  let x = f(self.hd)
  let tl = self.tl.map(f)
  { hd: x, tl, }
}

///|
/// [NeList.map2]; lists of different lengths raise [InvalidArgument]
/// (OCaml's [Invalid_argument] from [List.map2]).
pub fn[A, B, C] NeList::map2(
  f : (A, B) -> C raise,
  l1 : NeList[A],
  l2 : NeList[B],
) -> NeList[C] raise {
  let x = f(l1.hd, l2.hd)
  if l1.tl.length() != l2.tl.length() {
    raise InvalidArgument("List.map2")
  }
  let a1 = l1.tl.to_array()
  let a2 = l2.tl.to_array()
  let res = []
  for i in 0..<a1.length() {
    res.push(f(a1[i], a2[i]))
  }
  { hd: x, tl: @list.List(res), }
}

///|
/// [NeList.map_head]
pub fn[A] NeList::map_head(
  self : NeList[A],
  f : (A) -> A raise?,
) -> NeList[A] raise? {
  { hd: f(self.hd), tl: self.tl, }
}

///|
/// [NeList.push]
pub fn[A] NeList::push(x : A, l : NeList[A]?) -> NeList[A] {
  match l {
    None => { hd: x, tl: @list.List([]), }
    Some({ hd: y, tl, }) => { hd: x, tl: tl.prepend(y), }
  }
}

///|
/// [NeList.to_list]
pub fn[A] NeList::to_list(self : NeList[A]) -> @list.List[A] {
  self.tl.prepend(self.hd)
}

///|
/// [NeList.of_list]
/// OCaml raises [Invalid_argument] on the empty list; every caller
/// (vernactypes [Prog.Pop], which asserts the list nonempty first) passes a
/// nonempty list, so the error cannot be raised and this aborts.
pub fn[A] NeList::of_list(l : @list.List[A]) -> NeList[A] {
  match l {
    Empty => abort("Invalid_argument: NeList.of_list")
    More(x, tail=tl) => { hd: x, tl, }
  }
}

///|
/// [NeList.repr]
pub fn[A] NeList::repr(self : NeList[A]) -> (A, @list.List[A]) {
  (self.hd, self.tl)
}

///|
/// [NeList.of_repr]
pub fn[A] NeList::of_repr(x : (A, @list.List[A])) -> NeList[A] {
  { hd: x.0, tl: x.1, }
}
