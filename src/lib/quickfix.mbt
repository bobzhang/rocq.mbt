// Port of lib/quickfix.ml: quick fixes (in the VSCode sense).

///|
/// A quick fix: replace the text at a location with a document.
#derive(Eq, Debug)
pub(all) struct Quickfix {
  loc : Loc
  pp : Pp
}

///|
pub fn Quickfix::make(loc~ : Loc, txt : Pp) -> Quickfix {
  { loc, pp: txt, }
}

///|
pub fn Quickfix::pp_wloc(self : Quickfix) -> Pp {
  h(str("Replace ") + self.loc.pr() + str(" with ") + self.pp)
}

///|
let quickfix_handle_stack : Array[(Error) -> Array[Quickfix]] = []

///|
/// Register a quickfix generator, returning [[]] for errors it does not deal
/// with.
pub fn Quickfix::register(h : (Error) -> Array[Quickfix]) -> Unit {
  quickfix_handle_stack.push(h)
}

///|
/// All quickfixes for an error (most recently registered generator last,
/// as in the OCaml original). Generators see the error without its
/// [LocatedError] wrapper (OCaml keeps the location in the exception info).
pub fn Quickfix::from_exception(e : Error) -> Array[Quickfix] {
  let e = Loc::strip(e)
  let res = []
  for h in quickfix_handle_stack {
    for q in h(e) {
      res.push(q)
    }
  }
  res
}

///|
pub fn Quickfix::print(l : Array[Quickfix]) -> Pp {
  if l.is_empty() {
    mt()
  } else {
    let qf = prvect_with_sep(cut, (q : Quickfix) => q.pp_wloc(), l)
    v(0, str("Quickfix:") + cut() + qf)
  }
}
