// Port of tools/coqdoc/glob_file.ml (+ glob_file.mli): reading the
// globalization (.glob) files.
//
// Deviations:
// - [Scanf.sscanf] with the formats ["R%d:%d %s %s %s %s"] and
//   ["%s %d:%d %s %s"] is a hand-written scanner with Scanf's semantics: a
//   space of the format matches any amount (possibly none) of whitespace
//   (space, tab, newline, return), [%d] an optionally signed decimal
//   integer (no leading whitespace; [_] accepted after the first digit),
//   [%s] the (possibly empty) longest run of non-whitespace characters;
//   the input need not be consumed entirely. A conversion error is
//   [Scan_failure], an end of input while a conversion needs a character
//   is [End_of_file], which ends the reading of the file as upstream (the
//   [End_of_file] handler of the reading loop catches it). Integers must
//   fit MoonBit's 32-bit [Int].
// - [type_of_string]'s [Invalid_argument] escapes from the second format
//   (only [Scan_failure] is caught there), as upstream.

///|
fn type_of_string(s : String) -> EntryType raise {
  match s {
    "def"
    | "coe"
    | "subclass"
    | "canonstruc"
    | "fix"
    | "cofix"
    | "ex"
    | "scheme" => Definition
    "prf" | "thm" => Lemma
    "ind" | "variant" | "coind" => Inductive
    "constr" => Constructor
    "indrec" | "rec" | "corec" => Record
    "proj" => Projection
    "class" => Class
    "meth" => Method
    "inst" => Instance
    "var" => Variable
    "defax" | "prfax" | "ax" => Axiom
    "abbrev" | "syndef" => Abbreviation
    "not" => Notation
    "lib" => Library
    "mod" | "modtype" => Module
    "tac" => TacticDefinition
    "sec" => Section
    "binder" => Binder
    s => raise @clib.InvalidArgument("type_of_string:" + s)
  }
}

///|
fn ill_formed_glob_file(f : String) -> Unit {
  eprint("Warning: ill-formed file " + f + " (links will not be available)\n")
}

///|
fn outdated_glob_file(f : String) -> Unit {
  eprint(
    "Warning: " +
    f +
    " not consistent with corresponding .v file (links will not be available)\n",
  )
}

///|
fn correct_file(vfile : String?, f : String, c : InChannel) -> Bool raise {
  let s = c.input_line()
  if s.length() < 7 || bsub(s, 0, 7) != "DIGEST " {
    ill_formed_glob_file(f)
    false
  } else {
    let s = bsub(s, 7, s.length() - 7)
    match (vfile, s) {
      (None, "NO") => true
      (Some(_), "NO") => {
        ill_formed_glob_file(f)
        false
      }
      (None, _) => {
        ill_formed_glob_file(f)
        false
      }
      (Some(vfile), s) =>
        s == digest_hex(read_file(vfile)) ||
        ({
          outdated_glob_file(f)
          false
        })
    }
  }
}

// ---------------------------------------------------------------------------
// Scanf (see the header)

///|
/// [Scanf.Scan_failure]
priv suberror ScanFailure {
  ScanFailure(String)
}

///|
priv struct Scanner {
  s : String
  mut pos : Int32
}

///|
fn scan_is_space(c : Char) -> Bool {
  c == ' ' || c == '\t' || c == '\n' || c == '\r'
}

///|
fn Scanner::skip_spaces(self : Scanner) -> Unit {
  while self.pos < self.s.length() && scan_is_space(bch(self.s, self.pos)) {
    self.pos += 1
  }
}

///|
fn Scanner::char(self : Scanner, c : Char) -> Unit raise {
  if self.pos >= self.s.length() {
    raise EndOfFile
  }
  if bch(self.s, self.pos) != c {
    raise ScanFailure("looking for " + c.to_string())
  }
  self.pos += 1
}

///|
fn Scanner::int(self : Scanner) -> Int32 raise {
  let n = self.s.length()
  let mut neg = false
  if self.pos >= n {
    raise EndOfFile
  }
  let c = bch(self.s, self.pos)
  if c == '-' || c == '+' {
    neg = c == '-'
    self.pos += 1
  }
  if self.pos >= n {
    raise EndOfFile
  }
  let c = bch(self.s, self.pos)
  if !(c >= '0' && c <= '9') {
    raise ScanFailure("character is not a decimal digit")
  }
  let mut acc = 0L
  while self.pos < n {
    let c = bch(self.s, self.pos)
    if c >= '0' && c <= '9' {
      acc = acc * 10L + (c.to_int() - '0'.to_int()).to_int64()
      if acc > 0x80000000L {
        raise ScanFailure("int_of_string")
      }
    } else if c != '_' {
      break
    }
    self.pos += 1
  }
  let v = if neg { -acc } else { acc }
  if v > 0x7FFFFFFFL {
    raise ScanFailure("int_of_string")
  }
  v.to_int()
}

///|
fn Scanner::string(self : Scanner) -> String {
  let start = self.pos
  while self.pos < self.s.length() && !scan_is_space(bch(self.s, self.pos)) {
    self.pos += 1
  }
  bsub(self.s, start, self.pos - start)
}

///|
/// [Scanf.sscanf s "R%d:%d %s %s %s %s" f]
fn scan_ref(s : String) -> (Int32, Int32, String, String, String, String) raise {
  let sc = { s, pos: 0, }
  sc.char('R')
  let loc1 = sc.int()
  sc.char(':')
  let loc2 = sc.int()
  sc.skip_spaces()
  let lib_dp = sc.string()
  sc.skip_spaces()
  let sp = sc.string()
  sc.skip_spaces()
  let id = sc.string()
  sc.skip_spaces()
  let ty = sc.string()
  (loc1, loc2, lib_dp, sp, id, ty)
}

///|
/// [Scanf.sscanf s "%s %d:%d %s %s" f]
fn scan_def(s : String) -> (String, Int32, Int32, String, String) raise {
  let sc = { s, pos: 0, }
  let ty = sc.string()
  sc.skip_spaces()
  let loc1 = sc.int()
  sc.char(':')
  let loc2 = sc.int()
  sc.skip_spaces()
  let sp = sc.string()
  sc.skip_spaces()
  let id = sc.string()
  (ty, loc1, loc2, sp, id)
}

///|
/// [Str.split (Str.regexp_string ".") s]
fn split_dots(s : String) -> Array[String] {
  let res = []
  let len = s.length()
  // a delimiter at the beginning is skipped, one at the end ignored,
  // consecutive ones give empty strings (Str.bounded_split)
  let mut start = if len > 0 && bch(s, 0) == '.' { 1 } else { 0 }
  while start < len {
    match bindex_from(s, start, '.') {
      None => {
        res.push(bsub(s, start, len - start))
        start = len
      }
      Some(pos) => {
        res.push(bsub(s, start, pos - start))
        start = pos + 1
      }
    }
  }
  res
}

///|
/// [read_glob vfile f]
fn read_glob(vfile : String?, f : String) -> Unit raise {
  let c = open_in(f)
  if correct_file(vfile, f, c) {
    let mut cur_mod = ""
    while true {
      let s = c.input_line() catch { EndOfFile => break }
      let n = s.length()
      if n > 0 {
        match bch(s, 0) {
          'F' => {
            cur_mod = bsub(s, 1, n - 1)
            current_library.val = cur_mod
          }
          'R' =>
            try {
              let (loc1, loc2, lib_dp, sp, id, ty) = scan_ref(s) catch {
                EndOfFile => raise ScanFailure("end of input")
                e => raise e
              }
              for loc in loc1..<=loc2 {
                add_ref(cur_mod, loc, lib_dp, sp, id, type_of_string(ty))
                // Also add an entry for each module mentioned in [lib_dp],
                // to use in interpolation.
                let pieces = split_dots(lib_dp)
                let mut prior = ""
                for k = pieces.length() - 1; k >= 0; k = k - 1 {
                  let this_piece = pieces[k]
                  let new_pieces = if prior == "" {
                    this_piece
                  } else {
                    this_piece + "." + prior
                  }
                  add_ref(cur_mod, loc, "", "", new_pieces, Library)
                  prior = new_pieces
                }
              }
            } catch {
              _ => ()
            }
          _ => {
            let r = Ok(scan_def(s)) catch { e => Err(e) }
            match r {
              Ok((ty, loc1, loc2, sp, id)) =>
                add_def(loc1, loc2, type_of_string(ty), sp, id)
              Err(ScanFailure(_)) => ()
              Err(EndOfFile) => break
              Err(e) => raise e
            }
          }
        }
      }
    }
  }
}
