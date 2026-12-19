// Port of lib/loc.ml: source locations.

///|
/// The source of a location.
#derive(Eq, Compare, Hash, Debug)
pub(all) enum LocSource {
  InFile(dirpath~ : String?, file~ : String)
  ToplevelInput
}

///|
/// A location in a source.
#derive(Eq, Compare, Hash, Debug)
pub(all) struct Loc {
  /// filename or toplevel input
  fname : LocSource
  /// start line number
  line_nb : Int32
  /// position of the beginning of start line
  bol_pos : Int32
  /// end line number
  line_nb_last : Int32
  /// position of the beginning of end line
  bol_pos_last : Int32
  /// start position
  bp : Int32
  /// end position
  ep : Int32
}

///|
pub fn Loc::create(
  fname : LocSource,
  line_nb : Int32,
  bol_pos : Int32,
  bp : Int32,
  ep : Int32,
) -> Loc {
  {
    fname,
    line_nb,
    bol_pos,
    line_nb_last: line_nb,
    bol_pos_last: bol_pos,
    bp,
    ep,
  }
}

///|
/// Initial location of a source.
pub fn Loc::initial(source : LocSource) -> Loc {
  Loc::create(source, 1, 0, 0, 0)
}

///|
/// Make a toplevel location from a pair of character positions.
pub fn Loc::make_loc(bp : Int32, ep : Int32) -> Loc {
  {
    fname: ToplevelInput,
    line_nb: -1,
    bol_pos: 0,
    line_nb_last: -1,
    bol_pos_last: 0,
    bp,
    ep,
  }
}

///|
pub fn Loc::mergeable(loc1 : Loc, loc2 : Loc) -> Bool {
  loc1.fname == loc2.fname
}

///|
/// Smallest location containing both. Raises [Failure] (OCaml's
/// [failwith]) if the locations are from different sources.
pub fn Loc::merge(loc1 : Loc, loc2 : Loc) -> Loc raise Failure {
  if !Loc::mergeable(loc1, loc2) {
    raise Failure("Trying to merge unmergeable locations.")
  }
  if loc1.bp < loc2.bp {
    if loc1.ep < loc2.ep {
      {
        fname: loc1.fname,
        line_nb: loc1.line_nb,
        bol_pos: loc1.bol_pos,
        line_nb_last: loc2.line_nb_last,
        bol_pos_last: loc2.bol_pos_last,
        bp: loc1.bp,
        ep: loc2.ep,
      }
    } else {
      loc1
    }
  } else if loc2.ep < loc1.ep {
    {
      fname: loc2.fname,
      line_nb: loc2.line_nb,
      bol_pos: loc2.bol_pos,
      line_nb_last: loc1.line_nb_last,
      bol_pos_last: loc1.bol_pos_last,
      bp: loc2.bp,
      ep: loc1.ep,
    }
  } else {
    loc2
  }
}

///|
pub fn Loc::merge_opt(l1 : Loc?, l2 : Loc?) -> Loc? raise Failure {
  match (l1, l2) {
    (None, None) => None
    (Some(l), None) | (None, Some(l)) => Some(l)
    (Some(l1), Some(l2)) => Some(Loc::merge(l1, l2))
  }
}

///|
/// [loc.sub(sh, len)] is the location [loc.bp + sh, loc.bp + sh + len].
pub fn Loc::sub(self : Loc, sh : Int32, len : Int32) -> Loc {
  { ..self, bp: self.bp + sh, ep: self.bp + sh + len, }
}

///|
/// [loc.after(sh, len)] is the location [loc.ep + sh, loc.ep + sh + len].
pub fn Loc::after(self : Loc, sh : Int32, len : Int32) -> Loc {
  { ..self, bp: self.ep + sh, ep: self.ep + sh + len, }
}

///|
/// Whether [l1] is a strictly more precise location than [l2].
pub fn Loc::finer(l1 : Loc?, l2 : Loc?) -> Bool {
  match (l1, l2) {
    (None, _) => false
    (Some(_), None) => true
    (Some(l1), Some(l2)) =>
      l1.fname == l2.fname &&
      // mergeable: the file names are equal
      (Loc::merge(l1, l2) catch { _ => abort("unreachable") }) == l2
  }
}

///|
pub fn Loc::unloc(self : Loc) -> (Int32, Int32) {
  (self.bp, self.ep)
}

///|
pub fn Loc::shift_loc(self : Loc, kb : Int32, kp : Int32) -> Loc {
  { ..self, bp: self.bp + kb, ep: self.ep + kp, }
}

///|
/// Attach an optional location to a value ([Loc.tag]).
pub fn[A] Loc::tag(x : A, loc? : Loc) -> (Loc?, A) {
  (loc, x)
}

///|
/// Map over a located value ([Loc.map]).
pub fn[A, B] Loc::map_located(
  f : (A) -> B raise?,
  l : (Loc?, A),
) -> (Loc?, B) raise? {
  (l.0, f(l.1))
}

///|
/// Print a location.
pub fn Loc::pr(self : Loc) -> Pp {
  match self.fname {
    ToplevelInput =>
      str("Toplevel input, characters ") +
      int(self.bp) +
      str("-") +
      int(self.ep)
    InFile(file~, ..) =>
      str("File ") +
      str("\"") +
      str(file) +
      str("\"") +
      str(", line ") +
      int(self.line_nb) +
      str(", characters ") +
      int(self.bp - self.bol_pos) +
      str("-") +
      int(self.ep - self.bol_pos)
  }
}

///|
/// Print a location using the logical directory path when available.
pub fn Loc::pr_use_dp(self : Loc) -> Pp {
  match self.fname {
    ToplevelInput =>
      str("toplevel input, characters ") +
      int(self.bp) +
      str("-") +
      int(self.ep)
    InFile(dirpath=None, ..) => self.pr()
    InFile(dirpath=Some(dp), ..) =>
      str("library ") +
      str(dp) +
      str(", line ") +
      int(self.line_nb) +
      str(", characters ") +
      int(self.bp - self.bol_pos) +
      str("-") +
      int(self.ep - self.bol_pos)
  }
}

///|
let current_command_loc : Ref[Loc?] = Ref(None)

///|
pub fn Loc::get_current_command_loc() -> Loc? {
  current_command_loc.val
}

///|
pub fn Loc::set_current_command_loc(v : Loc?) -> Unit {
  current_command_loc.val = v
}

///|
/// An error decorated with a location (OCaml attaches locations to any
/// exception through [Exninfo]; Rocq errors carry their location directly,
/// other errors are wrapped).
pub(all) suberror LocatedError {
  LocatedError(Loc, Error)
}

///|
/// Attach a location to an error.
pub fn Loc::add_loc(e : Error, loc : Loc) -> Error {
  match e {
    UserError(_, pp) => UserError(Some(loc), pp)
    Anomaly(_, label, pp) => Anomaly(Some(loc), label, pp)
    WarnError(_, pp, qf) => WarnError(Some(loc), pp, qf)
    LocatedError(_, e) => LocatedError(loc, e)
    e => LocatedError(loc, e)
  }
}

///|
/// Location attached to an error, if any.
pub fn Loc::get_loc(e : Error) -> Loc? {
  match e {
    UserError(loc, _) => loc
    Anomaly(loc, _, _) => loc
    // [CWarnings.warn] raises [Loc.raise ?loc (WarnError w)]
    WarnError(loc, _, _) => loc
    LocatedError(loc, _) => Some(loc)
    _ => None
  }
}

///|
/// Remove the [LocatedError] wrapper of an error, if any.
pub fn Loc::strip(e : Error) -> Error {
  match e {
    LocatedError(_, e) => e
    e => e
  }
}

///|
/// Raise an error with an optional location.
pub fn[T] Loc::raise_with_loc(e : Error, loc? : Loc) -> T raise {
  match loc {
    None => raise e
    Some(loc) => raise Loc::add_loc(e, loc)
  }
}

///|
pub impl Show for LocatedError with fn output(self, logger) {
  match self {
    LocatedError(loc, e) => logger.write_string("\{loc}: \{e}")
  }
}

///|
pub impl Show for Loc with fn output(self, logger) {
  match self.fname {
    ToplevelInput =>
      logger.write_string("Toplevel input, characters \{self.bp}-\{self.ep}")
    InFile(file~, ..) =>
      logger.write_string(
        "File \"\{file}\", line \{self.line_nb}, characters \{self.bp - self.bol_pos}-\{self.ep - self.bol_pos}",
      )
  }
}
