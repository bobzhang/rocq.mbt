// Port of lib/pp_diff.ml: computes the differences between two Pp's and
// adds tags to a Pp to highlight them. Strings are split into tokens (by
// default one token per character; Proof_diffs uses the Rocq lexer), then
// the lists of tokens are diffed with the Myers algorithm (@clib.Diff2); a
// fixup routine, [shorten_diff_span], shortens the span of the result.
//
// Highlights use the tags "diff.added" / "diff.removed" (for added or
// removed text) and "diff.added.bg" / "diff.removed.bg" (for the unmodified
// parts of a modified item). Diffs that span several strings of the Pp are
// tagged "start.diff.*" and "end.diff.*" on their first and last strings.
//
// Deviations:
// * [Diff_Failure] is the suberror [DiffFailure(String)].
// * [StringDiff] is a private [@clib.Diff2[Array[String], String]];
//   [StringDiff.t] is [Array[String]] and [StringDiff.elem Diff2.edit] is
//   [@clib.Diff2Edit[String]]; [diff_list] is [DiffList].
// * [diff_type] is [DiffType] ([Removed | Added | Common]).
// * Strings are sequences of Unicode characters, not bytes: the default
//   tokenizer [def_tokenize_string] makes each character (code point) a
//   token, and [add_diff_tags] matches the characters of the Pp strings
//   against the characters of the tokens. On ASCII input this is the same
//   as upstream; on non-ASCII input upstream compares bytes (and "doesn't
//   handle UTF-8 differences well").
// * The [?tokenize_string] callbacks may raise (Proof_diffs' tokenizer
//   raises [DiffFailure]), so [diff_str], [diff_pp] and [diff_pp_combined]
//   raise whatever the tokenizer raises.
// * The debug output [cprintf] (to [log_out_ch], [stdout] upstream) goes to
//   a private line-buffered writer printing each completed line with
//   [println] (MoonBit has no unbuffered stdout).
// * In [add_diff_tags], the mismatch message reads [diff_str.[diff_ind]]
//   after the current token is exhausted; upstream this raises
//   [Invalid_argument "index out of bounds"] (uncaught): it aborts here.
// * The [(old, new)] pair of [diff_pp] is computed right to left, as the
//   OCaml tuple (the [`Added] side first).

// DEBUG/UNIT TEST

///|
let pp_diff_stdout_line : StringBuilder = StringBuilder()

///|
/// [stdout]: completed lines are printed with [println].
fn pp_diff_stdout(s : String) -> Unit {
  for c in s {
    if c == '\n' {
      println(pp_diff_stdout_line.to_string())
      pp_diff_stdout_line.reset()
    } else {
      pp_diff_stdout_line.write_char(c)
    }
  }
}

///|
/// [log_out_ch] (private upstream too).
let pp_diff_log_out_ch : Ref[(String) -> Unit] = Ref(pp_diff_stdout)

///|
fn pp_diff_cprintf(s : String) -> Unit {
  (pp_diff_log_out_ch.val)(s)
}

///|
/// [StringDiff = Diff2.Make (struct type elem = String.t type t = elem array ... end)]
let pp_diff_string_diff : @clib.Diff2[Array[String], String] = @clib.Diff2::make({
    get: (t, i) => t[i],
    length: t => t.length(),
  },
)

///|
/// [Pp_diff.diff_type]
#derive(Eq, Debug)
pub(all) enum DiffType {
  Removed
  Added
  Common
}

///|
/// [Pp_diff.diff_list]
pub type DiffList = @list.List[@clib.Diff2Edit[String]]

///|
/// [Pp_diff.Diff_Failure]: raised if the diff fails.
pub(all) suberror DiffFailure {
  DiffFailure(String)
}

///|
/// debug print diff data structure
fn pp_diff_db_print_diffs(buf : StringBuilder, diffs : DiffList) -> Unit {
  for d in diffs {
    match d {
      Common(opos, npos, s) =>
        buf.write_string("Common '\{s}' opos = \{opos} npos = \{npos}\n")
      Removed(pos, s) => buf.write_string("Removed '\{s}' opos = \{pos}\n")
      Added(pos, s) => buf.write_string("Added '\{s}' npos = \{pos}\n")
    }
  }
}

///|
/// [Pp_diff.string_of_diffs]: displays the diffs in a printable format for
/// debugging.
pub fn string_of_diffs(diffs : DiffList) -> String {
  let buf = StringBuilder()
  pp_diff_db_print_diffs(buf, diffs)
  buf.to_string()
}

///|
fn pp_diff_vinfo(
  d : @clib.Diff2Edit[String],
) -> (DiffType, Int32, Int32, String) {
  match d {
    Common(opos, npos, s) => (Common, opos, npos, s)
    Removed(pos, s) => (Removed, pos, 0, s)
    Added(pos, s) => (Added, 0, pos, s)
  }
}

///|
/// Adjust the diffs returned by the Myers algorithm to reduce the span of
/// the changes. This gives more natural-looking diffs.
///
/// While the Myers algorithm minimizes the number of changes between two
/// sequences, it doesn't minimize the span of the changes. For example,
/// representing elements in common in lower case and inserted elements in
/// upper case (but ignoring case in the algorithm), ABabC and abABC both
/// have 3 changes (A, B and C). However the span of the first sequence is 5
/// elements (ABabC) while the span of the second is 3 elements (ABC).
///
/// The algorithm modifies the changes iteratively, for example
/// ABabC -> aBAbC -> abABC
///
/// dtype: identifies which of Added OR Removed to use; the other one is
/// ignored. diff_list: output from the Myers algorithm
fn pp_diff_shorten_diff_span(
  dtype : DiffType,
  diff_list : DiffList,
) -> DiffList {
  let mut changed = false
  let diffs = diff_list.to_array()
  let len = diffs.length()
  let get_variant = (index : Int32) => pp_diff_vinfo(diffs[index]).0
  let get_str = (index : Int32) => pp_diff_vinfo(diffs[index]).3
  let iter = (
    start : Int32,
    len : Int32,
    lt : (Int32, Int32) -> Bool,
    incr : Int32,
  ) => {
    let mut src = start
    let mut dst = start
    while lt(src, len) {
      if get_variant(src) == dtype {
        if lt(dst, src) {
          dst = src
        }
        while lt(dst, len) && get_variant(dst) == dtype {
          dst = dst + incr
        }
        if lt(dst, len) && get_str(src) == get_str(dst) {
          // swap diff
          let (_, c_opos, c_npos, str) = pp_diff_vinfo(diffs[dst])
          let (_, v_opos, v_npos, _) = pp_diff_vinfo(diffs[src])
          changed = true
          if dtype == Added {
            diffs[src] = Common(c_opos, v_npos, str)
            diffs[dst] = Added(c_npos, str)
          } else {
            diffs[src] = Common(v_opos, c_npos, str)
            diffs[dst] = Removed(c_opos, str)
          }
        }
      }
      src = src + incr
    }
  }
  iter(0, len, (a, b) => a < b, 1) // left to right
  iter(len - 1, -1, (a, b) => a > b, -1) // right to left
  if changed {
    @list.List(diffs)
  } else {
    diff_list
  }
}

///|
/// [Pp_diff.has_changes]: a pair [(added, removed)] where a true value
/// indicates that something was added/removed in the diffs.
pub fn has_changes(diffs : DiffList) -> (Bool, Bool) {
  let mut added = false
  let mut removed = false
  for d in diffs {
    match d {
      Added(_) => added = true
      Removed(_) => removed = true
      _ => ()
    }
  }
  (added, removed)
}

///|
/// [Pp_diff.diff_strs]: the differences between two lists of strings,
/// treating the strings in the lists as indivisible units.
pub fn diff_strs(
  old_strs : Array[String],
  new_strs : Array[String],
) -> DiffList {
  let diffs = pp_diff_string_diff.diff(old_strs, new_strs).rev()
  pp_diff_shorten_diff_span(Removed, pp_diff_shorten_diff_span(Added, diffs))
}

///|
/// Default string tokenizer. Makes each character a separate string.
/// Whitespace is not ignored.
fn pp_diff_def_tokenize_string(s : String) -> @list.List[String] {
  let strs = []
  for c in s {
    strs.push(c.to_string())
  }
  @list.List(strs)
}

///|
/// [Pp_diff.diff_str]: the difference between two strings in terms of
/// tokens ([tokenize_string] defaults to one token per character).
pub fn diff_str(
  tokenize_string? : (String) -> @list.List[String] raise,
  old_str : String,
  new_str : String,
) -> DiffList raise {
  let tokenize_string = match tokenize_string {
    Some(f) => f
    None => s => pp_diff_def_tokenize_string(s)
  }
  let old_toks = tokenize_string(old_str).to_array()
  let new_toks = tokenize_string(new_str).to_array()
  diff_strs(old_toks, new_toks)
}

///|
/// [Pp_diff.get_dinfo]
pub fn get_dinfo(d : @clib.Diff2Edit[String]) -> (DiffType, String) {
  match d {
    Common(_, _, s) => (Common, s)
    Removed(_, s) => (Removed, s)
    Added(_, s) => (Added, s)
  }
}

///|
/// [Pp_diff.wrap_in_bg]: [pp] with the background highlighted with
/// "start.<diff_tag>.bg" and "end.<diff_tag>.bg" tags at the beginning and
/// end.
pub fn wrap_in_bg(diff_tag : String, pp : Pp) -> Pp {
  tag(start_pfx + diff_tag + ".bg", str("")) +
  pp +
  tag(end_pfx + diff_tag + ".bg", str(""))
}

///|
/// [Pp_diff.add_diff_tags which pp diffs]: a new Pp that adds tags marking
/// the diffs of kind [which] ([Added] or [Removed]) to [pp] (for [Added],
/// the new pp passed to [diff_pp]; for [Removed], the old one).
///
/// Diffs of single strings in the Pp are tagged with "diff.added" or
/// "diff.removed". Diffs that span multiple strings in the Pp are tagged
/// with "start.diff.*" or "end.diff.*", but only on the first and last
/// strings of the span. Ppcmd_strings are split if a diff starts or ends in
/// the middle of the string; whitespace just before or after a diff is not
/// part of the highlight. Preexisting tags may contain only a single
/// Ppcmd_string; they are placed inside the diff tags. Under some
/// "impossible" conditions, this raises [DiffFailure].
pub fn add_diff_tags(
  which : DiffType,
  pp : Pp,
  diffs : DiffList,
) -> Pp raise DiffFailure {
  let diff_tag = if which == Added { "diff.added" } else { "diff.removed" }
  let diffs : Ref[DiffList] = Ref(diffs)
  let in_diff = Ref(false) // true = buf chars need a tag
  let in_span = Ref(false) // true = last pp had a start tag
  let trans = Ref(false) // true = this diff starts/ends highlight
  let buf : Array[Char] = []
  let acc_pp : Ref[@list.List[Pp]] = Ref(@list.List([]))
  let diff_str : Ref[Array[Char]] = Ref([])
  let diff_ind = Ref(0)
  let diff_len = Ref(0)
  let prev_dtype : Ref[DiffType] = Ref(Common)
  let dtype : Ref[DiffType] = Ref(Common)
  let next_dtype : Ref[DiffType] = Ref(Common)
  let is_white = (c : Char) => c is (' ' | '\t' | '\n' | '\r')
  let skip = () => {
    while true {
      match diffs.val {
        More(d, tail~) => {
          let (t, _) = get_dinfo(d)
          if t != Common && t != which {
            diffs.val = tail
          } else {
            break
          }
        }
        Empty => break
      }
    }
  }
  let put_tagged = (case : String) => {
    if buf.length() > 0 {
      let pp = str(String::from_array(buf))
      buf.clear()
      let tagged = match case {
        "" => pp
        "tag" => tag(diff_tag, pp)
        "start" => {
          in_span.val = true
          tag(start_pfx + diff_tag, pp)
        }
        "end" => {
          in_span.val = false
          tag(end_pfx + diff_tag, pp)
        }
        _ =>
          raise DiffFailure(
            "invalid tag id in put_tagged, should be impossible",
          )
      }
      acc_pp.val = acc_pp.val.prepend(tagged)
    }
  }
  let output_pps = () => {
    let next_diff_char_hl = if diff_ind.val < diff_len.val {
      dtype.val == which
    } else {
      next_dtype.val == which
    }
    let tag = if !in_diff.val {
      ""
    } else if in_span.val {
      if next_diff_char_hl {
        ""
      } else {
        "end"
      }
    } else if next_diff_char_hl {
      "start"
    } else {
      "tag"
    }
    put_tagged(tag) // flush any remainder
    let l = acc_pp.val
    acc_pp.val = @list.List([])
    match l.length() {
      0 => str("")
      1 => l.unsafe_head()
      _ => Ppcmd_glue(l.rev())
    }
  }
  let maybe_next_diff = () => {
    if diff_ind.val == diff_len.val &&
      ({
        skip()
        !diffs.val.is_empty()
      }) {
      let (t, s) = get_dinfo(diffs.val.unsafe_head())
      diff_str.val = s.to_array()
      diff_ind.val = 0
      diff_len.val = diff_str.val.length()
      diffs.val = diffs.val.unsafe_tail()
      skip()
      prev_dtype.val = dtype.val
      dtype.val = t
      next_dtype.val = match diffs.val {
        More(diff2, ..) => get_dinfo(diff2).0
        Empty => Common
      }
      trans.val = dtype.val != prev_dtype.val
    }
  }
  let s_char = (c : Char) => {
    maybe_next_diff()
    // matching first should handle tokens with spaces, e.g. in comments/strings
    if diff_ind.val < diff_len.val && c == diff_str.val[diff_ind.val] {
      if dtype.val == which && trans.val && diff_ind.val == 0 {
        put_tagged("")
        in_diff.val = true
      }
      buf.push(c)
      diff_ind.val = diff_ind.val + 1
      if dtype.val == which &&
        dtype.val != next_dtype.val &&
        diff_ind.val == diff_len.val {
        put_tagged(if in_span.val { "end" } else { "tag" })
        in_diff.val = false
      }
    } else if is_white(c) {
      buf.push(c)
    } else {
      if diff_ind.val >= diff_len.val {
        // [!diff_str.[!diff_ind]] raises Invalid_argument upstream
        abort("index out of bounds")
      }
      pp_diff_cprintf(
        "mismatch: expected '\{diff_str.val[diff_ind.val]}' but got '\{c}'\n",
      )
      raise DiffFailure("string mismatch, should be impossible")
    }
  }
  // rearrange so existing tags are inside diff tags, provided that those
  // tags only contain Ppcmd_string's. Other cases (e.g. tag of a box) are
  // not supported.
  let reorder_tags = (child : Pp, pp_tag : String) => {
    match child.repr() {
      Ppcmd_tag(t1, pp) => tag(t1, tag(pp_tag, pp))
      Ppcmd_glue(l) =>
        if l.iter().any(x => x.repr() is Ppcmd_tag(_, _)) {
          Ppcmd_glue(
            l.map(x => {
              match x.repr() {
                Ppcmd_tag(t2, pp2) => tag(t2, tag(pp_tag, pp2))
                pp2 => tag(pp_tag, pp2.unrepr())
              }
            }),
          )
        } else {
          child
        }
      _ => tag(pp_tag, child)
    }
  }
  fn add_tags_r(pp : Pp) -> Pp raise DiffFailure {
    match pp.repr() {
      Ppcmd_string(s) => {
        for c in s {
          s_char(c)
        }
        output_pps()
      }
      Ppcmd_glue(l) => Ppcmd_glue(l.map(add_tags_r))
      Ppcmd_box(block_type, pp) =>
        Ppcmd_box(block_type, add_tags_r(pp)).unrepr()
      Ppcmd_tag(pp_tag, pp) => reorder_tags(add_tags_r(pp), pp_tag)
      _ => pp
    }
  }

  let (has_added, has_removed) = has_changes(diffs.val)
  let rv = add_tags_r(pp)
  skip()
  if !diffs.val.is_empty() {
    raise DiffFailure(
      "left-over diff info at end of Pp.t, should be impossible",
    )
  }
  if has_added || has_removed {
    wrap_in_bg(diff_tag, rv)
  } else {
    rv
  }
}

///|
/// [Pp_diff.diff_pp]: the diff between two Pp's, returned as
/// [(old, new)] with the diffs highlighted.
pub fn diff_pp(
  tokenize_string? : (String) -> @list.List[String] raise,
  o_pp : Pp,
  n_pp : Pp,
) -> (Pp, Pp) raise {
  let o_str = string_of_ppcmds(o_pp)
  let n_str = string_of_ppcmds(n_pp)
  let diffs = diff_str(tokenize_string?, o_str, n_str)
  // OCaml evaluates the pair right to left
  let n = add_diff_tags(Added, n_pp, diffs)
  let o = add_diff_tags(Removed, o_pp, diffs)
  (o, n)
}

///|
/// [Pp_diff.diff_pp_combined]: the diff between two Pp's as one highlighted
/// Pp. If [show_removed] is true, show separate lines for removals and
/// additions, otherwise only show additions.
pub fn diff_pp_combined(
  tokenize_string? : (String) -> @list.List[String] raise,
  show_removed~ : Bool = false,
  o_pp : Pp,
  n_pp : Pp,
) -> Pp raise {
  let o_str = string_of_ppcmds(o_pp)
  let n_str = string_of_ppcmds(n_pp)
  let diffs = diff_str(tokenize_string?, o_str, n_str)
  let (_, has_removed) = has_changes(diffs)
  let added = add_diff_tags(Added, n_pp, diffs)
  if show_removed && has_removed {
    let removed = add_diff_tags(Removed, o_pp, diffs)
    v(0, removed + cut() + added)
  } else {
    added
  }
}
