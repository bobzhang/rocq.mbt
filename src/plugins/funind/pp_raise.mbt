// Error-polymorphic versions of the list combinators of src/lib/pp.mbt
// ([Pp.prlist], [prlist_with_sep], [pr_enum], [prvect_with_sep], ...), as
// in src/printing/pp_raise.mbt (private there): the printers of this
// package raise, while the combinators of src/lib take non-raising
// functions. These helpers compute exactly the same documents, applying the
// element printer in the same (left-to-right) order as OCaml's [List.map].

///|
fn[A] pp_map_list(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> Array[@lib.Pp] raise? {
  let res = []
  for x in l {
    res.push(pr(x))
  }
  res
}

///|
fn pp_insert_seps(
  es : ArrayView[@lib.Pp],
  sep : @lib.Pp,
  lastsep : @lib.Pp,
) -> @lib.Pp {
  match es {
    [] => @lib.mt()
    [e] => e
    [h, e] => h + lastsep + e
    [h, .. t] => h + sep + pp_insert_seps(t, sep, lastsep)
  }
}

///|
/// [Pp.prlist_sep_lastsep]
fn[A] prlist_sep_lastsep_r(
  no_empty : Bool,
  sep_thunk : () -> @lib.Pp,
  lastsep_thunk : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let sep = sep_thunk()
  let lastsep = lastsep_thunk()
  let elems = pp_map_list(elem, l)
  let filtered = if no_empty {
    elems.filter(e => !@lib.ismt(e))
  } else {
    elems
  }
  pp_insert_seps(filtered[:], sep, lastsep)
}

///|
/// [Pp.prlist]
fn[A] prlist_r(pr : (A) -> @lib.Pp raise?, l : @list.List[A]) -> @lib.Pp raise? {
  let elems = pp_map_list(pr, l)
  @lib.seq(elems[:])
}

///|
/// [Pp.prlist_with_sep]
fn[A] prlist_with_sep_r(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  prlist_sep_lastsep_r(false, sep, sep, pr, l)
}

///|
/// [Pp.pr_sequence]
fn[A] pr_sequence_r(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  prlist_sep_lastsep_r(true, @lib.spc, @lib.spc, pr, l)
}

///|
/// [Pp.prvect_with_sep]
fn[A] prvect_with_sep_r(
  sep : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  v : ArrayView[A],
) -> @lib.Pp raise? {
  let res = []
  for i, x in v {
    let pp = if i == 0 { @lib.mt() } else { sep() }
    res.push(pp + elem(x))
  }
  @lib.seq(res[:])
}

///|
/// [Pp.pr_opt_no_spc]
fn[A] pr_opt_no_spc_r(
  pr : (A) -> @lib.Pp raise?,
  x : A?,
) -> @lib.Pp raise? {
  match x {
    None => @lib.mt()
    Some(x) => pr(x)
  }
}

///|
/// [Pp.pr_enum]
fn[A] pr_enum_r(pr : (A) -> @lib.Pp raise?, l : @list.List[A]) -> @lib.Pp raise? {
  prlist_sep_lastsep_r(
    true,
    @lib.pr_comma,
    () => @lib.str(" and") + @lib.spc(),
    pr,
    l,
  )
}
