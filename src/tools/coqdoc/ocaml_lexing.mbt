// OCaml's [Lexing] and an ocamllex-like matcher (not an upstream module of
// coqdoc), for the hand-written port of cpretty.mll.
//
// - [Lexbuf] has the fields of [Lexing.lexbuf] that cpretty reads or
//   writes ([lex_start_pos], [lex_curr_pos], [lex_start_p], [lex_curr_p])
//   over the whole input (a byte string: [Lexing.from_channel] reads the
//   file incrementally, but positions are absolute in both cases).
//   [Lexbuf::lex] behaves as the ocamllex engine: the token starts at
//   [lex_curr_pos]; after a match, [lex_start_p] is the previous
//   [lex_curr_p] and [lex_curr_p] gets the new character offset (so a
//   [lex_curr_pos] moved by an action without updating [lex_curr_p], as
//   [backtrack_past_newline] does, is visible in the next [lex_start_p]).
// - The regular expressions of a lexer entry are [Re] values; [lex]
//   computes, for each rule, the set of positions where a match can end
//   (sets of positions, so that the cost stays polynomial), and selects
//   the longest match, the earliest rule on ties, as ocamllex. [eof]
//   matches (with length 0) only at the end of the input; [_] and the
//   character classes match one byte. No rule matching is OCaml's
//   [Failure "lexing: empty token"]. The [as] bindings of cpretty are
//   recovered from the lexeme by the actions.

///|
/// [Lexing.position]
priv struct Position {
  pos_fname : String
  pos_lnum : Int32
  pos_bol : Int32
  pos_cnum : Int32
}

///|
let zero_pos : Position = {
  pos_fname: "",
  pos_lnum: 1,
  pos_bol: 0,
  pos_cnum: 0,
}

///|
/// [Lexing.lexbuf] (see the header).
priv struct Lexbuf {
  buf : String
  mut start_pos : Int32
  mut curr_pos : Int32
  mut start_p : Position
  mut curr_p : Position
}

///|
/// [Lexing.from_string s] (also [Lexing.from_channel] on a file whose
/// contents are [s]).
fn Lexbuf::from_string(s : String) -> Lexbuf {
  { buf: s, start_pos: 0, curr_pos: 0, start_p: zero_pos, curr_p: zero_pos, }
}

///|
/// [Lexing.lexeme]
fn Lexbuf::lexeme(self : Lexbuf) -> String {
  bsub(self.buf, self.start_pos, self.curr_pos - self.start_pos)
}

///|
/// [Lexing.lexeme_char]
fn Lexbuf::lexeme_char(self : Lexbuf, i : Int32) -> Char {
  bch(self.buf, self.start_pos + i)
}

///|
/// [Lexing.lexeme_start]
fn Lexbuf::lexeme_start(self : Lexbuf) -> Int32 {
  self.start_p.pos_cnum
}

///|
/// [Lexing.new_line]
fn Lexbuf::new_line(self : Lexbuf) -> Unit {
  let lcp = self.curr_p
  self.curr_p = { ..lcp, pos_lnum: lcp.pos_lnum + 1, pos_bol: lcp.pos_cnum, }
}

// ---------------------------------------------------------------------------
// Regular expressions

///|
priv enum Re {
  Cset(FixedArray[Bool])
  Lit(String)
  Seq(Array[Re])
  Alt(Array[Re])
  Star(Re)
  Opt(Re)
  Eof
}

///|
/// Character set from inclusive ranges.
fn cset(ranges : Array[(Char, Char)]) -> FixedArray[Bool] {
  let s = FixedArray::make(256, false)
  for r in ranges {
    for c in r.0.to_int()..<=r.1.to_int() {
      s[c] = true
    }
  }
  s
}

///|
fn r_set(ranges : Array[(Char, Char)]) -> Re {
  Cset(cset(ranges))
}

///|
/// [[^ ...]]
fn r_nset(ranges : Array[(Char, Char)]) -> Re {
  let s = cset(ranges)
  let t = FixedArray::make(256, false)
  for i in 0..<256 {
    t[i] = !s[i]
  }
  Cset(t)
}

///|
/// One character.
fn r_ch(c : Char) -> Re {
  r_set([(c, c)])
}

///|
/// One byte given by its code.
fn r_byte(n : Int32) -> Re {
  let c = n.unsafe_to_char()
  r_set([(c, c)])
}

///|
/// A byte range given by codes.
fn r_brange(a : Int32, b : Int32) -> Re {
  r_set([(a.unsafe_to_char(), b.unsafe_to_char())])
}

///|
fn r_lit(s : String) -> Re {
  Lit(s)
}

///|
fn r_lits(l : Array[String]) -> Re {
  Alt(l.map(s => Lit(s)))
}

///|
fn r_seq(l : Array[Re]) -> Re {
  Seq(l)
}

///|
fn r_alt(l : Array[Re]) -> Re {
  Alt(l)
}

///|
fn r_star(r : Re) -> Re {
  Star(r)
}

///|
fn r_plus(r : Re) -> Re {
  Seq([r, Star(r)])
}

///|
fn r_opt(r : Re) -> Re {
  Opt(r)
}

///|
/// [_]
let r_any : Re = r_brange(0, 255)

///|
/// [""]
let r_eps : Re = Seq([])

///|
/// Union of two sorted arrays of distinct positions.
fn pos_union(a : Array[Int32], b : Array[Int32]) -> Array[Int32] {
  if a.is_empty() {
    return b
  }
  if b.is_empty() {
    return a
  }
  let res = []
  let mut i = 0
  let mut j = 0
  while i < a.length() || j < b.length() {
    if j >= b.length() || (i < a.length() && a[i] < b[j]) {
      res.push(a[i])
      i += 1
    } else if i >= a.length() || b[j] < a[i] {
      res.push(b[j])
      j += 1
    } else {
      res.push(a[i])
      i += 1
      j += 1
    }
  }
  res
}

///|
/// The positions where a match of [re] starting at one of [starts]
/// (sorted, distinct) can end.
fn re_ends(re : Re, buf : String, starts : Array[Int32]) -> Array[Int32] {
  if starts.is_empty() {
    return starts
  }
  let len = buf.length()
  match re {
    Cset(s) => {
      let res = []
      for p in starts {
        if p < len && s[bch(buf, p).to_int()] {
          res.push(p + 1)
        }
      }
      res
    }
    Lit(l) => {
      let n = l.length()
      let res = []
      for p in starts {
        if p + n <= len {
          let mut ok = true
          for k in 0..<n {
            if bch(buf, p + k) != bch(l, k) {
              ok = false
              break
            }
          }
          if ok {
            res.push(p + n)
          }
        }
      }
      res
    }
    Seq(l) => {
      let mut cur = starts
      for r in l {
        cur = re_ends(r, buf, cur)
        if cur.is_empty() {
          break
        }
      }
      cur
    }
    Alt(l) => {
      let mut res = []
      for r in l {
        res = pos_union(res, re_ends(r, buf, starts))
      }
      res
    }
    Opt(r) => pos_union(starts, re_ends(r, buf, starts))
    Star(r) => {
      let mut res = starts
      let mut frontier = starts
      while !frontier.is_empty() {
        let next = re_ends(r, buf, frontier)
        let fresh = []
        // [next] and [res] are sorted
        let mut j = 0
        for p in next {
          while j < res.length() && res[j] < p {
            j += 1
          }
          if !(j < res.length() && res[j] == p) {
            fresh.push(p)
          }
        }
        res = pos_union(res, fresh)
        frontier = fresh
      }
      res
    }
    Eof => {
      let res = []
      for p in starts {
        if p == len {
          res.push(p)
        }
      }
      res
    }
  }
}

///|
/// The ocamllex engine (see the header): returns the index of the rule.
fn Lexbuf::lex(self : Lexbuf, rules : Array[Re]) -> Int32 raise {
  let start = self.curr_pos
  self.start_pos = start
  let mut best = -1
  let mut best_end = -1
  for i, r in rules {
    let ends = re_ends(r, self.buf, [start])
    if !ends.is_empty() {
      let e = ends[ends.length() - 1]
      if e > best_end {
        best = i
        best_end = e
      }
    }
  }
  if best < 0 {
    raise Failure("lexing: empty token")
  }
  self.curr_pos = best_end
  self.start_p = self.curr_p
  self.curr_p = { ..self.curr_p, pos_cnum: best_end, }
  best
}
