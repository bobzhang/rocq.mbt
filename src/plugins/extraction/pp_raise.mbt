// Not in upstream: error-polymorphic versions of the list and array
// combinators of [Pp] ([prlist], [prlist_strict], [prlist_with_sep],
// [prvecti_with_sep], [prvecti], [prvect_with_sep], [prvect]) used by the
// backends (scheme.mbt, ocaml.mbt, json.mbt, haskell.mbt). Their printers
// raise (the errors of [Common.pp_global] and of the tables), as the OCaml
// functions propagate exceptions, while the combinators of src/lib take
// non-raising functions. These helpers compute exactly the same documents
// and apply the element printer in the same (left-to-right) order as
// OCaml's [Pp] ([List.map] in [prlist_sep_lastsep], [CArray.mapi] in
// [prvecti_with_sep]); the separators are pure. Private helpers of the
// backends carry the prefix [bk_].

///|
/// [Pp.prlist pr l]
fn[A] bk_prlist(pr : (A) -> @lib.Pp raise?, l : @list.List[A]) -> @lib.Pp raise? {
  let l = l.map(pr)
  @lib.prlist(x => x, l)
}

///|
/// [Pp.prlist_sep_lastsep no_empty sep_thunk lastsep_thunk elem l] with
/// [sep_thunk = lastsep_thunk].
fn[A] bk_prlist_sep(
  no_empty : Bool,
  sep : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let sep_ = sep()
  let elems = l.map(elem)
  @lib.prlist_sep_lastsep(no_empty, () => sep_, () => sep_, x => x, elems)
}

///|
/// [Pp.prlist_strict pr l]
fn[A] bk_prlist_strict(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  bk_prlist_sep(true, @lib.mt, pr, l)
}

///|
/// [Pp.prlist_with_sep sep pr l]
fn[A] bk_prlist_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  bk_prlist_sep(false, sep, pr, l)
}

///|
/// [Pp.prvecti_with_sep sep elem v]
fn[A] bk_prvecti_with_sep(
  sep : () -> @lib.Pp,
  elem : (Int, A) -> @lib.Pp raise?,
  v : Array[A],
) -> @lib.Pp raise? {
  let res = []
  for i, x in v {
    let pp = if i == 0 { @lib.mt() } else { sep() }
    res.push(pp + elem(i, x))
  }
  @lib.seq(res)
}

///|
/// [Pp.prvecti elem v]
fn[A] bk_prvecti(elem : (Int, A) -> @lib.Pp raise?, v : Array[A]) -> @lib.Pp raise? {
  bk_prvecti_with_sep(@lib.mt, elem, v)
}

///|
/// [Pp.prvect_with_sep sep elem v]
fn[A] bk_prvect_with_sep(
  sep : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  v : Array[A],
) -> @lib.Pp raise? {
  bk_prvecti_with_sep(sep, (_, x) => elem(x), v)
}

///|
/// [Pp.prvect elem v]
fn[A] bk_prvect(elem : (A) -> @lib.Pp raise?, v : Array[A]) -> @lib.Pp raise? {
  bk_prvect_with_sep(@lib.mt, elem, v)
}
