// Minimal private version of Rocq's `lib/loc.ml`, needed by gramlib
// (LStream locations, `interval_loc`, located parse errors).
//
// NOTE: this is a stand-in until `src/lib` provides the real `Loc` module;
// it mirrors the OCaml record and the handful of functions gramlib uses
// (`initial`, `create`, `merge`, `after`, `raise`).

///|
/// Source of a location (`Loc.source`).
#derive(Eq, Debug)
pub(all) enum LocSource {
  InFile(dirpath~ : String?, file~ : String)
  ToplevelInput
}

///|
/// A source location (`Loc.t`).
#derive(Eq, Debug)
pub(all) struct Loc {
  fname : LocSource
  line_nb : Int32
  bol_pos : Int32
  line_nb_last : Int32
  bol_pos_last : Int32
  bp : Int32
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
pub fn Loc::initial(source : LocSource) -> Loc {
  Loc::create(source, 1, 0, 0, 0)
}

///|
/// `Loc.make_loc (bp, ep)`.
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
/// `Loc.merge`: smallest location containing both arguments.
/// (The OCaml version fails on unmergeable locations; we simply keep the
/// file name of the first one.)
pub fn Loc::merge(loc1 : Loc, loc2 : Loc) -> Loc {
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
/// `Loc.after loc sh len`.
pub fn Loc::after(loc : Loc, sh : Int32, len : Int32) -> Loc {
  { ..loc, bp: loc.ep + sh, ep: loc.ep + sh + len, }
}

///|
/// `Loc.unloc`.
pub fn Loc::unloc(loc : Loc) -> (Int32, Int32) {
  (loc.bp, loc.ep)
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

///|
/// An error decorated with a location: the MoonBit counterpart of
/// `Loc.raise ~loc exn` / `Loc.add_loc info loc` (OCaml attaches the
/// location to the exception info; here we wrap the error).
pub suberror Located {
  Located(Loc, Error)
}

///|
pub impl Show for Located with fn output(self, logger) {
  match self {
    Located(loc, e) => logger.write_string("\{loc}: \{e}")
  }
}

///|
/// `Loc.raise ?loc e`.
pub fn loc_raise(loc? : Loc, e : Error) -> Unit raise {
  match loc {
    None => raise e
    Some(loc) => raise Located(loc, e)
  }
}
