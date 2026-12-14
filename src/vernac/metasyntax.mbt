// Port of vernac/metasyntax.ml (+ metasyntax.mli): the Notation, Infix,
// Reserved Notation, abbreviation, scope, delimiter and custom-entry
// commands (computation of the parsing and printing rules of notations, and
// the library objects that declare them).
//
// The port is split into metasyntax.mbt (custom entry names, printing of
// grammars, formats, analysis of notations, default printing rules),
// metasyntax_part2.mbt (parsing rules, registration of syntax extensions,
// modifiers and precedences) and metasyntax_part3.mbt (interpretations,
// scopes, main entry points, abbreviations, toggles, custom entries).
//
// Deviations:
// * Exceptions. [UnknownCustomEntry of qualid] is the suberror
//   [UnknownCustomEntry]; its printer is registered in [fn init]. The private
//   [NoSyntaxRule] is the private suberror [MsynNoSyntaxRule]. The private
//   [Exit]s of [split_format_at_ldots] and
//   [include_possible_similar_trailing_pattern] are [None] results.
//   [Not_found] raised by [Notation.level_of_notation],
//   [Notgram_ops.grammar_of_notation] and
//   [Notgram_ops.non_terminals_of_notation] is [@library.NotFound], caught
//   exactly where OCaml catches it; [Not_found] of [List.assoc] / [Id.Map.find]
//   on a missing key that no caller catches, [assert false], [List.hd] /
//   [List.combine] / [List.for_all2] / [List.nth] failures, [failwith] and
//   [String.make] with a negative length abort.
// * Names. [Id.of_string] checks the identifier as OCaml does
//   ([msyn_id_of_string], using [Unicode.ident_refutation]). The submodules
//   [NotationMods] and [SynData] are the private structs
//   [MsynNotationModifier] and [MsynSynData]; [notation_main_data],
//   [syntax_rules] and [notation_interpretation_decl] are the abstract types
//   [NotationMainData], [SyntaxRules] and [NotationInterpretationDecl] (a
//   struct instead of a 5-tuple).
// * Printing of custom entries. [Nametab.CustomEntries.pr] raises
//   [Not_found] on an entry unknown to the name table (impossible for a
//   declared entry); the printers of this module (including the warning
//   printers, which cannot raise) render such an entry with its kernel name
//   ([msyn_pr_custom]); [pr_notation] likewise ([msyn_pr_notation]).
//   [Ppvernac.pr_set_entry_type] / [pr_syntax_modifier] are the top-level
//   functions of ppvernac.mbt.
// * Printing of grammars. [Procq.Entry.print] on an erased entry
//   ([Procq.Entry.Any e]) is [@parsing.Procq::any_entry_print] (added to
//   src/parsing/procq.mbt). [String.Map] bindings are listed in OCaml's
//   [String.compare] order.
// * Formats. MoonBit strings are UTF-16; [parse_format] scans code units
//   (it only looks for ASCII characters, so tokens are the same as OCaml's)
//   and converts positions to UTF-8 byte offsets for the locations of its
//   errors (as OCaml's byte positions; OCaml's [j - 1] after a token is
//   the last byte of its last character, [msyn_fmt_make_loc_before]).
// * The structural equality [(=)] of [read_recursive_format] on
//   [unparsing] values (which compares locations inside boxes) is
//   [msyn_unparsing_struct_eq].
// * [with_lib_stk_protection] restores the [Lib.Interp] state with [defer]
//   ([Util.protect_state] without memprof masking).
// * Registrations: the summaries "compat-custom-names",
//   "LOCAL-SYNTAX-NOTATIONS" and "LOCAL-CUSTOM-ENTRY", the library objects
//   "SYNTAX-EXTENSION", "NOTATION", "SCOPE", "DELIMITERS", "NOTATION-TOGGLE"
//   and "CUSTOM-ENTRIES", the warnings and the default handler of
//   [register_custom_grammar_for_print] are top-level [let]s (initialised
//   with the package, as OCaml does at module initialisation); the printer
//   of [UnknownCustomEntry] is registered in [fn init].

// ---------------------------------------------------------------------------
// Small list helpers (OCaml's List / CList functions)

///|
/// [List.assoc_opt] on identifiers
fn[V] msyn_assoc(x : String, l : @list.List[(String, V)]) -> V? {
  for p in l {
    if p.0 == x {
      return Some(p.1)
    }
  }
  None
}

///|
/// [List.mem_assoc] on identifiers
fn[V] msyn_mem_assoc(x : String, l : @list.List[(String, V)]) -> Bool {
  msyn_assoc(x, l) is Some(_)
}

///|
/// [List.assoc] on a key that is known to be present (an uncaught
/// [Not_found] upstream).
fn[V] msyn_assoc_exn(x : String, l : @list.List[(String, V)]) -> V {
  match msyn_assoc(x, l) {
    Some(v) => v
    None => abort("Metasyntax: List.assoc: Not_found (\{x})")
  }
}

///|
/// [List.remove_assoc] (removes the first binding only)
fn[V] msyn_remove_assoc(
  x : String,
  l : @list.List[(String, V)],
) -> @list.List[(String, V)] {
  match l {
    Empty => @list.List([])
    More(p, tail~) =>
      if p.0 == x {
        tail
      } else {
        msyn_remove_assoc(x, tail).prepend(p)
      }
  }
}

///|
/// [List.nth l i] on a valid index
fn[A] msyn_nth(l : @list.List[A], i : Int32) -> A {
  match l.nth(i) {
    Some(v) => v
    None => abort("Metasyntax: List.nth")
  }
}

///|
/// [List.combine] (aborts on lists of different lengths)
fn[A, B] msyn_combine(
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[(A, B)] {
  if l1.length() != l2.length() {
    abort("Metasyntax: List.combine")
  }
  l1.zip(l2)
}

///|
/// [List.for_all2] (aborts, when it is reached, on lists of different
/// lengths)
fn[A, B] msyn_for_all2(
  f : (A, B) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Bool {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(a, tail=l1), More(b, tail=l2)) => f(a, b) && msyn_for_all2(f, l1, l2)
    _ => abort("Metasyntax: List.for_all2")
  }
}

///|
/// [List.for_all2eq] (false on lists of different lengths)
fn[A, B] msyn_for_all2eq(
  f : (A, B) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> Bool {
  l1.length() == l2.length() && msyn_for_all2(f, l1, l2)
}

///|
/// [List.firstn] ([None] is OCaml's [Failure "firstn"])
fn[A] msyn_firstn(n : Int32, l : @list.List[A]) -> @list.List[A]? {
  if n < 0 || l.length() < n {
    None
  } else {
    Some(l.take(n))
  }
}

///|
/// [CList.duplicates eq l]: computed on the tail first, an element is
/// added (in front, unless already there) when it occurs again later.
fn[A] msyn_duplicates(
  eq : (A, A) -> Bool,
  l : @list.List[A],
) -> @list.List[A] {
  // iterate from the end, as the recursion on the tail does
  let arr = l.to_array()
  let mut res : @list.List[A] = @list.List([])
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    let x = arr[i]
    let mut occurs = false
    for j in (i + 1)..<arr.length() {
      if eq(x, arr[j]) {
        occurs = true
        break
      }
    }
    if occurs && !res.any(y => eq(x, y)) {
      res = res.prepend(x)
    }
  }
  res
}

///|
/// The head of [List.duplicates eq l] (not necessarily the first element
/// of [l] occurring twice: see [msyn_duplicates]).
fn[A] msyn_first_duplicate(eq : (A, A) -> Bool, l : @list.List[A]) -> A? {
  msyn_duplicates(eq, l).head()
}

///|
/// [Id.of_string]: checks that the string is a valid identifier.
fn msyn_id_of_string(s : String) -> String raise {
  match @clib.Unicode::ident_refutation(s) {
    Some((_, msg)) => @lib.user_err(@lib.str(msg))
    None => s
  }
}

///|
/// [Nametab.CustomEntries.pr], rendering a custom entry unknown to the name
/// table with its kernel name instead of raising [Not_found].
fn msyn_pr_custom(kn : @library.CustomName) -> @lib.Pp {
  @library.custom_entries.pr(kn) catch {
    _ => kn.print()
  }
}

///|
/// [Notation.pr_notation], rendering an unknown custom entry with its kernel
/// name.
fn msyn_pr_notation(ntn : @interp.Notation) -> @lib.Pp {
  @lib.qstring(ntn.ntn_key) +
  (match ntn.ntn_entry {
    InConstrEntry => @lib.mt()
    InCustomEntry(s) => @lib.str(" in custom ") + msyn_pr_custom(s)
  })
}

// ---------------------------------------------------------------------------
// Intern custom entry names (with compat layer)

///|
/// [exception UnknownCustomEntry of qualid]
pub(all) suberror UnknownCustomEntry {
  UnknownCustomEntry(@library.Qualid)
}

///|
fn init {
  @lib.CErrors::register_handler(e => {
    match e {
      UnknownCustomEntry(entry) =>
        Some(
          @lib.str("Unknown custom entry: ") +
          @library.pr_qualid(entry) +
          @lib.str("."),
        )
      _ => None
    }
  })
}

///|
/// [compat_custom_names]
let msyn_compat_custom_names : Ref[
  @sorted_map.SortedMap[String, @list.List[@library.CustomName]],
] = @library.Summary::ref_(
  stage=Synterp,
  name="compat-custom-names",
  @sorted_map.SortedMap::empty(),
)

///|
/// [add_custom_compat kn]
fn msyn_add_custom_compat(kn : @library.CustomName) -> Unit {
  let id = kn.get_label()
  let existing = msyn_compat_custom_names.val.get(id).unwrap_or(@list.List([]))
  msyn_compat_custom_names.val = msyn_compat_custom_names.val.insert(
    id,
    existing.prepend(kn),
  )
}

///|
/// [warn_compat_custom]
let msyn_warn_compat_custom : @lib.WarnMsg[@library.CustomName] = @lib.CWarnings::create(
  name="deprecated-unqualified-custom-entry",
  category=@lib.Deprecation::get_generic_cat("9.2"),
  quickfix=(loc, custom) => [@lib.Quickfix::make(loc~, msyn_pr_custom(custom))],
  custom => {
    @lib.str("Accessing custom entry ") +
    msyn_pr_custom(custom) +
    @lib.str(" by its unqualified name is deprecated.")
  },
)

///|
/// [intern_custom_name qid]: intern a custom entry name (with the compat
/// layer accepting unqualified names).
pub fn intern_custom_name(qid : @library.Qualid) -> @library.CustomName raise {
  @library.custom_entries.locate(qid) catch {
    @library.NotFound => {
      let compat = if @library.qualid_is_ident(qid) {
        msyn_compat_custom_names.val.get(@library.qualid_basename(qid))
      } else {
        None
      }
      match compat {
        None => @lib.Loc::raise_with_loc(UnknownCustomEntry(qid), loc?=qid.loc)
        Some(Empty) => abort("Metasyntax.intern_custom_name: assert false")
        Some(More(custom, tail=Empty)) => {
          msyn_warn_compat_custom.warn(custom, loc?=qid.loc)
          custom
        }
        Some(customs) =>
          @lib.user_err(
            loc?=qid.loc,
            @library.pr_qualid(qid) +
            @lib.str(" is ambiguous: it may refer to any of ") +
            @lib.pr_choice(msyn_pr_custom, customs) +
            @lib.str("."),
          )
      }
    }
    e => raise e
  }
}

///|
/// [intern_notation_entry]: intern the custom entry name of a notation
/// entry.
pub fn intern_notation_entry(
  e : @interp.NotationEntryGen[@library.Qualid],
) -> @interp.NotationEntry raise {
  match e {
    InConstrEntry => InConstrEntry
    InCustomEntry(qid) => InCustomEntry(intern_custom_name(qid))
  }
}

// ---------------------------------------------------------------------------
// Printing grammar entries

///|
/// [pr_entry ~flatten e]
fn msyn_pr_entry(flatten~ : Bool, e : @gramlib.Entry) -> @lib.Pp {
  @lib.str(@parsing.Procq::any_entry_print(flatten~, e))
}

///|
/// [error_unknown_entry ?loc name]
fn[T] msyn_error_unknown_entry(loc? : @lib.Loc, name : String) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str("Unknown or unprintable grammar entry ") +
    @lib.str(name) +
    @lib.str("."),
  )
}

///|
/// The bindings of a [String.Map], in OCaml's [String.compare] order.
fn[V] msyn_string_map_bindings(
  m : @sorted_map.SortedMap[String, V],
) -> Array[(String, V)] {
  let a = m.to_array()
  a.sort_by((x, y) => @clib.CString::compare(x.0, y.0))
  a
}

///|
/// [pr_grammar_subset ~flatten grammar]
fn msyn_pr_grammar_subset(
  flatten~ : Bool,
  grammar : @sorted_map.SortedMap[String, @list.List[@gramlib.Entry]],
) -> @lib.Pp {
  let pp = msyn_string_map_bindings(grammar).map(b => {
    let (name, l) = b
    match l {
      Empty => abort("Metasyntax.pr_grammar_subset: assert false")
      entries =>
        @lib.str("Entry ") +
        @lib.str(name) +
        @lib.str(" is") +
        @lib.fnl() +
        @lib.prlist_with_sep(
          () => @lib.str("or") + @lib.fnl(),
          e => msyn_pr_entry(flatten~, e),
          entries,
        )
    }
  })
  @lib.prlist_with_sep(@lib.fnl, x => x, @list.List(pp))
}

///|
/// [is_known name]
fn msyn_is_known(name : String) -> @list.List[@gramlib.Entry]? {
  match name {
    "constr" | "term" =>
      Some(
        @list.List([
          @parsing.Procq::entry_any(@parsing.constr),
          @parsing.Procq::entry_any(@parsing.lconstr),
          @parsing.Procq::entry_any(@parsing.term),
        ]),
      )
    "vernac" =>
      Some(
        @list.List([
          @parsing.Procq::entry_any(vernac_control),
          // main_entry="vernac", included not because it's interesting but
          // because otherwise it's shadowed by the "vernac" group defined here
          @parsing.Procq::entry_any(vernac_main_entry),
          @parsing.Procq::entry_any(command),
          @parsing.Procq::entry_any(syntax),
          @parsing.Procq::entry_any(gallina),
          @parsing.Procq::entry_any(gallina_ext),
        ]),
      )
    name =>
      match @parsing.Procq::find_grammars_by_name(name) {
        Empty => None
        entries => Some(entries)
      }
  }
}

///|
/// Convert the result of [Procq.Entry.accumulate_in] / [all_in] (arrays) to
/// lists.
fn msyn_grammar_of_arrays(
  m : @sorted_map.SortedMap[String, Array[@gramlib.Entry]],
) -> @sorted_map.SortedMap[String, @list.List[@gramlib.Entry]] {
  let mut r = @sorted_map.SortedMap::empty()
  for k, v in m {
    r = r.insert(k, @list.List(v))
  }
  r
}

///|
/// [full_grammar ()]
fn msyn_full_grammar() -> @sorted_map.SortedMap[
  String,
  @list.List[@gramlib.Entry],
] {
  let modes = msyn_string_map_bindings(list_proof_modes())
  let proof_modes = modes.map(b => @parsing.Procq::entry_any(b.1.command_entry))
  let entries = [
    @parsing.Procq::entry_any(vernac_main_entry),
    @parsing.Procq::entry_any(noedit_mode),
    ..proof_modes,
  ]
  msyn_grammar_of_arrays(@parsing.Procq::entry_accumulate_in(entries))
}

///|
/// [pr_grammar ~flatten names]: [Print Grammar names].
pub fn pr_grammar(flatten~ : Bool, names : @list.List[String]) -> @lib.Pp raise {
  match names {
    Empty => {
      let grammar = msyn_full_grammar()
      msyn_pr_grammar_subset(flatten~, grammar)
    }
    More("Full", tail=Empty) => {
      let grammar = msyn_grammar_of_arrays(@parsing.Procq::entry_all_in())
      msyn_pr_grammar_subset(flatten~, grammar)
    }
    names => {
      let (known, other) = names.fold(init=(@list.List([]), @list.List([])), (
        acc,
        name,
      ) => {
        let (known, other) = acc
        match msyn_is_known(name) {
          Some(v) => (v.concat(known), other)
          None => (known, other.prepend(name))
        }
      })
      let grammar = if other.is_empty() {
        @sorted_map.SortedMap::empty()
      } else {
        msyn_full_grammar()
      }
      for name in other {
        if !grammar.contains(name) {
          msyn_error_unknown_entry(name)
        }
      }
      let grammar = grammar.filter((name, _) => other.contains(name))
      let grammar = known.fold(init=grammar, (grammar, any) => {
        let name = any.name()
        match grammar.get(name) {
          None => grammar.insert(name, @list.List([any]))
          Some(vl) =>
            if vl.any(e => physical_equal(e, any) || e == any) {
              grammar
            } else {
              grammar.insert(name, vl.prepend(any))
            }
        }
      })
      msyn_pr_grammar_subset(flatten~, grammar)
    }
  }
}

///|
/// [custom_grammars]: the handlers of [Print Custom Grammar], most recent
/// first; the default handler (registered at initialisation upstream) looks
/// up the custom entries declared by [Notation].
let msyn_custom_grammars : Ref[
  @list.List[(@library.Qualid) -> @list.List[@gramlib.Entry]? raise],
] = Ref(@list.List([msyn_default_custom_grammar]))

///|
/// The handler registered by metasyntax.ml itself.
fn msyn_default_custom_grammar(
  name : @library.Qualid,
) -> @list.List[@gramlib.Entry]? raise {
  let name = intern_custom_name(name) catch {
    e if @lib.Loc::strip(e) is UnknownCustomEntry(_) => return None
    e => raise e
  }
  let (constr_entry, _) = find_custom_entry(name)
  Some(@list.List([@parsing.Procq::entry_any(constr_entry)]))
}

///|
/// [register_custom_grammar_for_print h]: register a handler for
/// [Print Custom Grammar]. The handler returns [None] for unknown entries
/// and [Some] of the associated entries for known entries.
pub fn register_custom_grammar_for_print(
  h : (@library.Qualid) -> @list.List[@gramlib.Entry]? raise,
) -> Unit {
  msyn_custom_grammars.val = msyn_custom_grammars.val.prepend(h)
}

///|
/// [get_custom_grammars name]
fn msyn_get_custom_grammars(
  name : @library.Qualid,
) -> @list.List[@gramlib.Entry] raise {
  let entries = msyn_custom_grammars.val.filter_map(f => f(name))
  match entries {
    Empty => raise UnknownCustomEntry(name)
    _ => entries.flatten()
  }
}

///|
/// [pr_custom_grammar ~flatten name]: [Print Custom Grammar name].
pub fn pr_custom_grammar(
  flatten~ : Bool,
  name : @library.Qualid,
) -> @lib.Pp raise {
  let entries = msyn_get_custom_grammars(name)
  let map = entries.fold(init=@sorted_map.SortedMap::empty(), (map, any) => {
    let n = any.name()
    map.insert(n, map.get(n).unwrap_or(@list.List([])).prepend(any))
  })
  msyn_pr_grammar_subset(flatten~, map)
}

///|
/// [pr_keywords ()]: [Print Keywords].
pub fn pr_keywords() -> @lib.Pp {
  @lib.prlist_with_sep(
    @lib.fnl,
    @lib.str,
    @list.List(@parsing.CLexer::keywords(@parsing.Procq::get_keyword_state())),
  )
}

// ---------------------------------------------------------------------------
// Parse a format (every terminal starting with a letter or a single quote
// (except a single quote alone) must be quoted)

///|
/// The state of [parse_format]: the string as code units, its length, the
/// UTF-8 byte offset of each code unit (and of the end), and the location of
/// the string.
priv struct MsynFormat {
  str : String
  len : Int32
  offs : Array[Int32]
  loc : @lib.Loc?
}

///|
/// A located unparsing.
type MsynLocUnp = (@lib.Loc?, @printing.Unparsing)

///|
/// The stack of boxes being read by [parse_format] (the innermost first):
/// each frame is the position of the closing bracket and the tokens read.
type MsynFmtStack = @list.List[(Int32, @list.List[MsynLocUnp])]

///|
fn msyn_fmt_char(f : MsynFormat, i : Int32) -> Int32 {
  if i < 0 || i >= f.len {
    abort("Metasyntax.parse_format: index out of bounds")
  }
  f.str[i].to_int()
}

///|
/// The byte offset of the code-unit position [i].
fn msyn_fmt_off(f : MsynFormat, i : Int32) -> Int32 {
  if i < 0 {
    i
  } else if i >= f.len {
    f.offs[f.len] + (i - f.len)
  } else {
    f.offs[i]
  }
}

///|
/// [make_loc i j]
fn msyn_fmt_make_loc(f : MsynFormat, i : Int32, j : Int32) -> @lib.Loc? {
  match f.loc {
    None => None
    Some(loc) =>
      Some(
        loc.shift_loc(
          msyn_fmt_off(f, i) + 1,
          msyn_fmt_off(f, j) - f.offs[f.len],
        ),
      )
  }
}

///|
/// [make_loc i (j - 1)] where [j] is a code-unit position: OCaml's [j - 1]
/// is the last byte before [j] (the last byte of a multi-byte character).
fn msyn_fmt_make_loc_before(
  f : MsynFormat,
  i : Int32,
  j : Int32,
) -> @lib.Loc? {
  match f.loc {
    None => None
    Some(loc) =>
      Some(
        loc.shift_loc(
          msyn_fmt_off(f, i) + 1,
          msyn_fmt_off(f, j) - 1 - f.offs[f.len],
        ),
      )
  }
}

///|
/// [push_token loc a l]
fn msyn_fmt_push_token(
  loc : @lib.Loc?,
  a : @printing.Unparsing,
  l : MsynFmtStack,
) -> MsynFmtStack {
  match l {
    More((i, cur), tail~) => tail.prepend((i, cur.prepend((loc, a))))
    Empty => abort("Metasyntax.parse_format: assert false")
  }
}

///|
/// [push_white i n l]
fn msyn_fmt_push_white(
  f : MsynFormat,
  i : Int32,
  n : Int32,
  l : MsynFmtStack,
) -> MsynFmtStack {
  if n == 0 {
    l
  } else if n < 0 {
    abort("Metasyntax.parse_format: String.make")
  } else {
    msyn_fmt_push_token(
      msyn_fmt_make_loc(f, i, i + n),
      UnpTerminal(String::make(n, ' ')),
      l,
    )
  }
}

///|
/// [close_box start stop b l]
fn msyn_fmt_close_box(
  f : MsynFormat,
  start : Int32,
  stop : Int32,
  b : @printing.PpBox,
  l : MsynFmtStack,
) -> MsynFmtStack raise {
  match l {
    More((_, a), tail=More(_, tail=_) as l) =>
      msyn_fmt_push_token(msyn_fmt_make_loc(f, start, stop), UnpBox(b, a), l)
    More(_, tail=Empty) =>
      @lib.user_err(
        loc?=msyn_fmt_make_loc(f, start, stop),
        @lib.str("Non terminated box in format."),
      )
    Empty => abort("Metasyntax.parse_format: assert false")
  }
}

///|
/// [close_quotation start i]
fn msyn_fmt_close_quotation(
  f : MsynFormat,
  start : Int32,
  i : Int32,
) -> Int32 raise {
  if i < f.len && msyn_fmt_char(f, i) == '\''.to_int() {
    if i + 1 == f.len || msyn_fmt_char(f, i + 1) == ' '.to_int() {
      i + 1
    } else {
      @lib.user_err(
        loc?=msyn_fmt_make_loc(f, i + 1, i + 1),
        @lib.str("Space expected after quoted expression."),
      )
    }
  } else {
    @lib.user_err(
      loc?=msyn_fmt_make_loc_before(f, start, i),
      @lib.str(
        "Beginning of quoted expression expected to be ended by a quote.",
      ),
    )
  }
}

///|
/// [spaces n i]
fn msyn_fmt_spaces(f : MsynFormat, n : Int32, i : Int32) -> Int32 {
  let mut n = n
  let mut i = i
  while i < f.len && msyn_fmt_char(f, i) == ' '.to_int() {
    n = n + 1
    i = i + 1
  }
  n
}

///|
/// [nonspaces quoted n i]
fn msyn_fmt_nonspaces(
  f : MsynFormat,
  quoted : Bool,
  n : Int32,
  i : Int32,
) -> Int32 raise {
  let mut n = n
  let mut i = i
  while true {
    if i < f.len && msyn_fmt_char(f, i) != ' '.to_int() {
      if msyn_fmt_char(f, i) == '\''.to_int() &&
        quoted &&
        (i + 1 >= f.len || msyn_fmt_char(f, i + 1) == ' '.to_int()) {
        if n == 0 {
          @lib.user_err(
            loc?=msyn_fmt_make_loc(f, i - 1, i),
            @lib.str("Empty quoted token."),
          )
        } else {
          return n
        }
      } else {
        n = n + 1
        i = i + 1
      }
    } else if quoted {
      @lib.user_err(
        loc?=msyn_fmt_make_loc(f, i, i),
        @lib.str("Spaces are not allowed in (quoted) symbols."),
      )
    } else {
      return n
    }
  }
  n
}

///|
/// [parse_non_format i]
fn msyn_fmt_parse_non_format(f : MsynFormat, i : Int32) -> MsynFmtStack raise {
  let n = msyn_fmt_nonspaces(f, false, 0, i)
  let rest = msyn_fmt_parse_token(f, 1, i + n)
  msyn_fmt_push_token(
    msyn_fmt_make_loc_before(f, i, i + n),
    UnpTerminal(f.str.unsafe_substring(start=i, end=i + n)),
    rest,
  )
}

///|
/// [parse_quoted n k i]
fn msyn_fmt_parse_quoted(
  f : MsynFormat,
  n : Int32,
  k : Int32,
  i : Int32,
) -> MsynFmtStack raise {
  let len = f.len
  if i < len {
    let c = msyn_fmt_char(f, i)
    if c == '/'.to_int() &&
      i + 1 < len &&
      msyn_fmt_char(f, i + 1) == '/'.to_int() {
      // Parse " // ": we discard the useless n spaces...
      let rest = msyn_fmt_parse_token(
        f,
        1,
        msyn_fmt_close_quotation(f, i, i + 2),
      )
      msyn_fmt_push_token(
        msyn_fmt_make_loc(f, i - n, i + 1),
        UnpCut(PpFnl),
        rest,
      )
    } else if c == '/'.to_int() && i + 1 < len {
      // Parse " .. / .. "
      let p = msyn_fmt_spaces(f, 0, i + 1)
      let rest = msyn_fmt_parse_token(
        f,
        1,
        msyn_fmt_close_quotation(f, i, i + p + 1),
      )
      msyn_fmt_push_token(
        msyn_fmt_make_loc(f, i - n, i + p),
        UnpCut(PpBrk(n, p)),
        rest,
      )
    } else {
      // The spaces are real spaces
      let l = if c == '['.to_int() {
        if i + 1 < len {
          let c1 = msyn_fmt_char(f, i + 1)
          if c1 == 'h'.to_int() && msyn_fmt_char(f, i + 2) == 'v'.to_int() {
            // Parse " [h .. "
            msyn_fmt_parse_box(f, i, n => PpHVB(n), i + 3)
          } else if c1 == 'v'.to_int() {
            // Parse " [v .. "
            msyn_fmt_parse_box(f, i, n => PpVB(n), i + 2)
          } else if c1 == ' '.to_int() || c1 == '\''.to_int() {
            // Parse " [ .. "
            msyn_fmt_parse_box(f, i, n => PpHOVB(n), i + 1)
          } else {
            @lib.user_err(
              loc?=msyn_fmt_make_loc(f, i, i),
              @lib.str("\"v\", \"hv\", \" \" expected after \"[\" in format."),
            )
          }
        } else {
          @lib.user_err(
            loc?=msyn_fmt_make_loc(f, i, i),
            @lib.str("\"v\", \"hv\" or \" \" expected after \"[\" in format."),
          )
        }
      } else if c == ']'.to_int() {
        // Parse "]"
        msyn_fmt_parse_token(f, 1, msyn_fmt_close_quotation(f, i, i + 1)).prepend(
          (i, @list.List([])),
        )
      } else {
        // Parse a non formatting token
        let n = msyn_fmt_nonspaces(f, true, 0, i)
        let rest = msyn_fmt_parse_token(
          f,
          1,
          msyn_fmt_close_quotation(f, i, i + n),
        )
        msyn_fmt_push_token(
          msyn_fmt_make_loc_before(f, i, i + n),
          UnpTerminal(f.str.unsafe_substring(start=i - 1, end=i - 1 + n + 2)),
          rest,
        )
      }
      msyn_fmt_push_white(f, i - n - 1 - k, n, l)
    }
  } else if n == 0 {
    @list.List([])
  } else {
    @lib.user_err(
      loc?=msyn_fmt_make_loc(f, len - n, len),
      @lib.str("Ending spaces non part of a format annotation."),
    )
  }
}

///|
/// [parse_box start box i]
fn msyn_fmt_parse_box(
  f : MsynFormat,
  start : Int32,
  box_ : (Int32) -> @printing.PpBox,
  i : Int32,
) -> MsynFmtStack raise {
  let n = msyn_fmt_spaces(f, 0, i)
  let rest = msyn_fmt_parse_token(f, 1, msyn_fmt_close_quotation(f, i, i + n))
  msyn_fmt_close_box(f, start, i + n - 1, box_(n), rest)
}

///|
/// [parse_token k i]
fn msyn_fmt_parse_token(
  f : MsynFormat,
  k : Int32,
  i : Int32,
) -> MsynFmtStack raise {
  let n = msyn_fmt_spaces(f, 0, i)
  let i = i + n
  if i < f.len {
    let c = msyn_fmt_char(f, i)
    if c == '\''.to_int() &&
      (i + 1 >= f.len || msyn_fmt_char(f, i + 1) == ' '.to_int()) {
      // Parse a '
      let rest = msyn_fmt_parse_token(f, 1, i + 1)
      msyn_fmt_push_white(
        f,
        i - n,
        n - k,
        msyn_fmt_push_token(
          msyn_fmt_make_loc(f, i, i + 1),
          UnpTerminal("'"),
          rest,
        ),
      )
    } else if c == '\''.to_int() {
      // Parse the beginning of a quoted expression
      msyn_fmt_parse_quoted(f, n - k, k, i + 1)
    } else {
      msyn_fmt_push_white(f, i - n, n - k, msyn_fmt_parse_non_format(f, i))
    }
  } else {
    msyn_fmt_push_white(f, i - n, n, @list.List([(f.len, @list.List([]))]))
  }
}

///|
/// The UTF-8 byte offsets of the code units of [s] (and of its end).
fn msyn_utf8_offsets(s : String) -> Array[Int32] {
  let offs = Array::make(s.length() + 1, 0)
  let mut b = 0
  for i in 0..<s.length() {
    offs[i] = b
    let c = s[i].to_int()
    b = b +
      (if c < 0x80 {
        1
      } else if c < 0x800 {
        2
      } else if c >= 0xD800 && c <= 0xDFFF {
        2
      } else {
        3
      })
  }
  offs[s.length()] = b
  offs
}

///|
/// [parse_format lstr]: parse the string of a [format] modifier.
fn msyn_parse_format(lstr : @lib.CAst[String]) -> @list.List[MsynLocUnp] raise {
  let str = lstr.v
  let f : MsynFormat = {
    str,
    len: str.length(),
    offs: msyn_utf8_offsets(str),
    loc: lstr.loc,
  }
  if str != "" {
    match msyn_fmt_parse_token(f, 0, 0) {
      More((_, l), tail=Empty) => l
      More((i, _), tail=_) =>
        @lib.user_err(
          loc?=msyn_fmt_make_loc(f, i, i),
          @lib.str("Box closed without being opened."),
        )
      Empty => abort("Metasyntax.parse_format: assert false")
    }
  } else {
    @list.List([])
  }
}

// ---------------------------------------------------------------------------
// Analyzing notations

///|
/// [quote_notation_token x]: to protect alphabetic tokens and quotes from
/// being seen as variables.
fn msyn_quote_notation_token(x : String) -> String {
  let n = x.length()
  let norm = @parsing.CLexer::is_ident(x)
  if (n > 0 && norm) || (n > 2 && x[0] == '\'') {
    "'" + x + "'"
  } else {
    x
  }
}

///|
/// The names of a leaf of [notation_raw_type] ([f x @ f y] on pairs).
fn msyn_leaf_names(l : @interp.NotationRawLeaf[String]) -> @list.List[String] {
  match l {
    NtnRawLeaf(x) => @list.List([x])
    NtnRawPair(x, y) => msyn_leaf_names(x).concat(msyn_leaf_names(y))
  }
}

///|
/// [notation_variables (fun x -> [x])]
fn msyn_notation_variables(
  t : @interp.NotationRawType[String],
) -> @list.List[String] {
  match t {
    NtnRawTypeVar(x) => msyn_leaf_names(x)
    NtnRawTypeVarList(typ) => msyn_notation_variables(typ)
    NtnRawTypeVarTuple(typs) => typs.flat_map(msyn_notation_variables)
  }
}

///|
/// [all_notation_variables]
fn msyn_all_notation_variables(
  l : @list.List[@interp.NotationRawType[String]],
) -> @list.List[String] {
  l.flat_map(msyn_notation_variables)
}

///|
/// [analyze_notation_tokens ~onlyprinting ~infix entry df]
fn msyn_analyze_notation_tokens(
  onlyprinting~ : Bool,
  infix~ : Bool,
  entry : @interp.NotationEntry,
  df : String,
) -> (@interp.NotationSymbols, Bool) raise {
  let df = if infix { msyn_quote_notation_token(df) } else { df }
  let res = @interp.decompose_raw_notation(df)
  // don't check for nonlinearity if printing only, see Bug 5526
  if !onlyprinting {
    match
      msyn_first_duplicate(
        (x, y) => x == y,
        msyn_all_notation_variables(res.maintypes),
      ) {
      Some(id) =>
        @lib.user_err(
          @lib.str("Variable ") +
          @lib.str(id) +
          @lib.str(" occurs more than once."),
        )
      None => ()
    }
  }
  let is_prim_token = @interp.is_prim_token_constant_in_constr(
    (entry, res.symbols),
  )
  (res, is_prim_token)
}

///|
/// [adjust_symbols vars notation_symbols]
fn msyn_adjust_symbols(
  vars : @sorted_set.SortedSet[String],
  ns : @interp.NotationSymbols,
) -> (String, String, @interp.NotationSymbols) {
  let x = @engine.next_ident_away("x", vars)
  let y = @engine.next_ident_away("y", vars.insert(x))
  let ns : @interp.NotationSymbols = {
    mainvars: ns.mainvars.concat(@list.List([y])).prepend(x),
    maintypes: ns.maintypes
    .concat(@list.List([NtnRawTypeVar(NtnRawLeaf(y))]))
    .prepend(NtnRawTypeVar(NtnRawLeaf(x))),
    symbols: ns.symbols
    .concat(@list.List([NonTerminal(y)]))
    .prepend(NonTerminal(x)),
  }
  (x, y, ns)
}

///|
/// [adjust_reserved_infix_notation notation_symbols]
fn msyn_adjust_reserved_infix_notation(
  ns : @interp.NotationSymbols,
) -> @interp.NotationSymbols {
  let vars = @sorted_set.SortedSet(
    ns.symbols
    .filter_map(s => {
      match s {
        NonTerminal(x) => Some(x)
        _ => None
      }
    })
    .to_array(),
  )
  let (_, _, ns) = msyn_adjust_symbols(vars, ns)
  ns
}

///|
/// [adjust_infix_notation df notation_symbols c]
fn msyn_adjust_infix_notation(
  df : String,
  ns : @interp.NotationSymbols,
  c : @interp.ConstrExpr,
) -> (String, @interp.NotationSymbols, @interp.ConstrExpr) {
  let vars = @interp.names_of_constr_expr(c)
  let (x, y, ns) = msyn_adjust_symbols(vars, ns)
  let df = x + " " + df + " " + y
  fn inject_var(x : String) -> @interp.ConstrExpr {
    @lib.CAst::make(CRef(@library.qualid_of_ident(x), None))
  }

  let metas = @list.List([inject_var(x), inject_var(y)])
  let c = @interp.mk_app_c(c, metas)
  (df, ns, c)
}

///|
/// [warn_unexpected_primitive_token_modifier]
let msyn_warn_unexpected_primitive_token_modifier : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="primitive-token-modifier",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.str(
      "Notations for numbers or strings are primitive; skipping this modifier.",
    )
  },
)

///|
/// [check_no_syntax_modifiers_for_numeral]
fn msyn_check_no_syntax_modifiers_for_numeral(
  l : @list.List[@lib.CAst[SyntaxModifier]],
) -> Unit raise {
  for m in l {
    msyn_warn_unexpected_primitive_token_modifier.warn((), loc?=m.loc)
  }
}

///|
/// [error_not_same_scope x y]
fn[T] msyn_error_not_same_scope(x : String, y : String) -> T raise {
  @lib.user_err(
    @lib.str("Variables ") +
    @lib.str(x) +
    @lib.str(" and ") +
    @lib.str(y) +
    @lib.str(" must be in the same scope."),
  )
}

///|
/// [error_not_same_binding_ids x y ids1 ids2] (prints [ids1] twice, as
/// upstream)
fn[T] msyn_error_not_same_binding_ids(
  x : String,
  y : String,
  ntn_binding_ids1 : @sorted_set.SortedSet[String],
  _ntn_binding_ids2 : @sorted_set.SortedSet[String],
) -> T raise {
  let ids1 = @list.List(@kernel.id_set_elements(ntn_binding_ids1))
  @lib.user_err(
    @lib.str("Variables ") +
    @lib.str(x) +
    @lib.str(" and ") +
    @lib.str(y) +
    @lib.str(" are in the scope of a different set of binders (respectively ") +
    @lib.pr_enum(@lib.str, ids1) +
    @lib.str(" and ") +
    @lib.pr_enum(@lib.str, ids1) +
    @lib.str(")."),
  )
}

// ---------------------------------------------------------------------------
// Build pretty-printing rules

///|
/// [pr_notation_entry]
fn msyn_pr_notation_entry(e : @interp.NotationEntry) -> @lib.Pp {
  match e {
    InConstrEntry => @lib.str("constr")
    InCustomEntry(s) => @lib.str("custom ") + msyn_pr_custom(s)
  }
}

///|
/// [side]
fn msyn_side(p : @parsing.ProductionPosition) -> @interp.Side? {
  match p {
    BorderProd(b, _) => Some(b)
    _ => None
  }
}

///|
/// [precedence_of_position_and_level from_level]
fn msyn_precedence_of_position_and_level(
  from_level : Int32,
  x : (@parsing.ProductionLevel, @parsing.ProductionPosition),
) -> @interp.NotationEntryRelativeLevel {
  match x {
    (NumLevel(n), BorderProd(b, Some(a))) => {
      let prec : @interp.EntryRelativeLevel = match (a, b) {
        (RightA, Left) => LevelLt(n)
        (RightA, Right) => LevelLe(n)
        (LeftA, Left) => LevelLe(n)
        (LeftA, Right) => LevelLt(n)
        (NonA, _) => LevelLt(n)
        (BothA, _) =>
          abort("Metasyntax.precedence_of_position_and_level: assert false")
      }
      {
        notation_subentry: InConstrEntry,
        notation_relative_level: prec,
        notation_position: Some(b),
      }
    }
    (NumLevel(n), b) =>
      {
        notation_subentry: InConstrEntry,
        notation_relative_level: LevelLe(n),
        notation_position: msyn_side(b),
      }
    (NextLevel, b) =>
      {
        notation_subentry: InConstrEntry,
        notation_relative_level: LevelLt(from_level),
        notation_position: msyn_side(b),
      }
    (DefaultLevel, b) =>
      {
        notation_subentry: InConstrEntry,
        notation_relative_level: LevelSome,
        notation_position: msyn_side(b),
      }
  }
}

///|
/// [precedence_of_entry_type from typ]: computing precedences of
/// non-terminals for parsing.
fn msyn_precedence_of_entry_type(
  from : @interp.NotationEntryLevel,
  typ : @parsing.ConstrEntryKey,
) -> @interp.EntryRelativeLevel raise {
  let from_custom = from.notation_entry
  let from_level = from.notation_level
  match typ {
    ETConstr(custom, _, x) if @interp.notation_entry_eq(custom, from_custom) =>
      msyn_precedence_of_position_and_level(from_level, x).notation_relative_level
    ETConstr(_, _, (NumLevel(n), _)) => LevelLe(n)
    ETConstr(custom, _, (NextLevel, _)) =>
      @lib.user_err(
        @lib.strbrk(
          "\"next level\" is only for sub-expressions in the same entry as where the notation is (",
        ) +
        @lib.quote(msyn_pr_notation_entry(custom)) +
        @lib.strbrk(" is different from ") +
        @lib.quote(msyn_pr_notation_entry(from_custom)) +
        @lib.str(")."),
      )
    ETPattern(_, n) => {
      let n = match n {
        None => 0
        Some(n) => n
      }
      LevelLe(n)
    }
    _ => LevelSome // should not matter
  }
}

///|
/// [pattern_entry_level]
fn msyn_pattern_entry_level(n : Int32?) -> Int32 {
  match n {
    None => 0
    Some(n) => n
  }
}

///|
/// [unparsing_precedence_of_entry_type from_level typ]: computing
/// precedences for future insertion of parentheses at the time of printing
/// using hard-wired constr levels.
fn msyn_unparsing_precedence_of_entry_type(
  from_level : Int32,
  typ : @parsing.ConstrEntryKey,
) -> @interp.NotationEntryRelativeLevel {
  match typ {
    ETConstr(InConstrEntry, _, x) =>
      // Possible insertion of parentheses at printing time to deal with
      // precedence in a constr entry is managed using [prec_less] in
      // [ppconstr.ml]
      msyn_precedence_of_position_and_level(from_level, x)
    ETConstr(custom, _, (_, b)) =>
      // Precedence of printing for a custom entry is managed using explicit
      // insertion of entry coercions at the time of building a
      // [constr_expr]
      {
        notation_subentry: custom,
        notation_relative_level: LevelSome,
        notation_position: msyn_side(b),
      }
    ETPattern(_, n) => // in constr
      {
        notation_subentry: InConstrEntry,
        notation_relative_level: LevelLe(msyn_pattern_entry_level(n)),
        notation_position: None,
      }
    _ => // should not matter
      {
        notation_subentry: InConstrEntry,
        notation_relative_level: LevelSome,
        notation_position: None,
      }
  }
}

// Utilities for building default printing rules

// Some breaking examples
// "x = y" : "x /1 = y" (breaks before any symbol)
// "x =S y" : "x /1 =S /1 y" (protect from confusion; each side for symmetry)
// "+ {" : "+ {" may breaks reversibility without space but oth. not elegant
// "x y" : "x spc y"
// "{ x } + { y }" : "{ x } / + { y }"
// "< x , y > { z , t }" : "< x , / y > / { z , / t }"

///|
fn msyn_starts_with_left_bracket(s : String) -> Bool {
  s.length() != 0 && (s[0] == '{' || s[0] == '[' || s[0] == '(')
}

///|
fn msyn_ends_with_right_bracket(s : String) -> Bool {
  let l = s.length()
  l != 0 && (s[l - 1] == '}' || s[l - 1] == ']' || s[l - 1] == ')')
}

///|
fn msyn_is_left_bracket(s : String) -> Bool {
  msyn_starts_with_left_bracket(s) && !msyn_ends_with_right_bracket(s)
}

///|
fn msyn_is_right_bracket(s : String) -> Bool {
  !msyn_starts_with_left_bracket(s) && msyn_ends_with_right_bracket(s)
}

///|
fn msyn_is_comma(s : String) -> Bool {
  s.length() != 0 && (s[0] == ',' || s[0] == ';')
}

///|
fn msyn_is_operator(s : String) -> Bool {
  s.length() != 0 &&
  (
    s[0] == '+' ||
    s[0] == '*' ||
    s[0] == '=' ||
    s[0] == '-' ||
    s[0] == '/' ||
    s[0] == '<' ||
    s[0] == '>' ||
    s[0] == '@' ||
    s[0] == '\\' ||
    s[0] == '&' ||
    s[0] == '~' ||
    s[0] == '$'
  )
}

///|
fn msyn_is_non_terminal(s : @interp.Symbol) -> Bool {
  match s {
    NonTerminal(_) | SProdList(_, _) => true
    _ => false
  }
}

///|
fn msyn_is_next_non_terminal(b : Bool, l : @list.List[@interp.Symbol]) -> Bool {
  match l {
    Empty => b
    More(pr, tail=_) => msyn_is_non_terminal(pr)
  }
}

///|
fn msyn_is_next_terminal(l : @list.List[@interp.Symbol]) -> Bool {
  l is More(Terminal(_), tail=_)
}

///|
fn msyn_is_next_break(l : @list.List[@interp.Symbol]) -> Bool {
  l is More(Break(_), tail=_)
}

///|
fn msyn_add_break(
  n : Int32,
  l : @list.List[MsynLocUnp],
) -> @list.List[MsynLocUnp] {
  l.prepend((None, UnpCut(PpBrk(n, 0))))
}

///|
fn msyn_add_break_if_none(
  n : Int32,
  b : Bool,
  l : @list.List[MsynLocUnp],
) -> @list.List[MsynLocUnp] {
  match l {
    More((_, UnpCut(PpBrk(_, _))), tail=_) => l
    Empty if !b => @list.List([])
    l => l.prepend((None, UnpCut(PpBrk(n, 0))))
  }
}

///|
/// [check_open_binder isopen sl m]
fn msyn_check_open_binder(
  isopen : Bool,
  sl : @list.List[@interp.Symbol],
  m : String,
) -> Unit raise {
  fn pr_token(s : @interp.Symbol) -> @lib.Pp {
    match s {
      Terminal(s) => @lib.str(s)
      Break(_) => @lib.str("␣")
      _ => abort("Metasyntax.check_open_binder: assert false")
    }
  }

  if isopen && !sl.is_empty() {
    @lib.user_err(
      @lib.str("as ") +
      @lib.str(m) +
      @lib.str(" is a non-closed binder, no such \"") +
      @lib.prlist_with_sep(@lib.spc, pr_token, sl) +
      @lib.strbrk("\" is allowed to occur."),
    )
  }
}

///|
/// [unparsing_metavar i from typs]
fn msyn_unparsing_metavar(
  i : Int32,
  from : Int32,
  typs : @list.List[@parsing.ConstrEntryKey],
) -> @printing.Unparsing {
  let x = msyn_nth(typs, i - 1)
  let subentry = msyn_unparsing_precedence_of_entry_type(from, x)
  match x {
    ETConstr(_, _, _) | ETGlobal | ETBigint => UnpMetaVar(subentry)
    ETPattern(_, _) | ETName | ETIdent =>
      UnpBinderMetaVar(subentry, NotQuotedPattern)
    ETBinder(_) => UnpBinderMetaVar(subentry, QuotedPattern)
  }
}

///|
/// [index_id id l] (1-based; the identifier is known to occur)
fn msyn_index_id(id : String, l : @list.List[String]) -> Int32 {
  match l.find_index(x => x == id) {
    Some(i) => i + 1
    None => abort("Metasyntax.index_id: Not_found")
  }
}

///|
/// The parameters of [make_hunks].
priv struct MsynHunksEnv {
  vars : @list.List[String]
  typs : @list.List[@parsing.ConstrEntryKey]
  from_level : Int32
}

///|
/// The list metavariable hunk of a recursive pattern of type [typ].
fn msyn_list_hunk(
  typ : @parsing.ConstrEntryKey,
  subentry : @interp.NotationEntryRelativeLevel,
  sl : @list.List[@interp.Symbol],
  m : String,
  sl_hunks : @list.List[@printing.Unparsing],
) -> @printing.Unparsing raise {
  match typ {
    ETConstr(_, _, _) => UnpListMetaVar(subentry, sl_hunks)
    ETBinder(isopen) => {
      msyn_check_open_binder(isopen, sl, m)
      UnpBinderListMetaVar(isopen, true, sl_hunks)
    }
    ETName | ETIdent => UnpBinderListMetaVar(false, true, sl_hunks)
    ETPattern(_, _) => UnpBinderListMetaVar(false, false, sl_hunks)
    _ => abort("Metasyntax: list hunk: assert false")
  }
}

///|
/// [make] of [make_hunks]
fn msyn_hunks_make(
  env : MsynHunksEnv,
  b : Bool,
  l : @list.List[@interp.Symbol],
) -> @list.List[MsynLocUnp] raise {
  match l {
    More(NonTerminal(m), tail=prods) => {
      let i = msyn_index_id(m, env.vars)
      let u = msyn_unparsing_metavar(i, env.from_level, env.typs)
      if msyn_is_next_non_terminal(b, prods) {
        msyn_add_break_if_none(1, b, msyn_hunks_make(env, b, prods)).prepend(
          (None, u),
        )
      } else {
        msyn_hunks_make_with_space(env, b, prods).prepend((None, u))
      }
    }
    More(Terminal(s), tail=prods) if b || prods.any(msyn_is_non_terminal) =>
      // true to simulate presence of non-terminal
      if msyn_is_comma(s) || msyn_is_operator(s) {
        // Always a breakable space after comma or separator
        msyn_add_break_if_none(1, b, msyn_hunks_make(env, b, prods)).prepend(
          (None, UnpTerminal(s)),
        )
      } else if msyn_is_right_bracket(s) && msyn_is_next_terminal(prods) {
        // Always no space after right bracked, but possibly a break
        msyn_add_break_if_none(0, b, msyn_hunks_make(env, b, prods)).prepend(
          (None, UnpTerminal(s)),
        )
      } else if msyn_is_left_bracket(s) && msyn_is_next_non_terminal(b, prods) {
        msyn_hunks_make(env, b, prods).prepend((None, UnpTerminal(s)))
      } else if !msyn_is_next_break(prods) {
        // Add rigid space, no break, unless user asked for something
        msyn_hunks_make(env, b, prods).prepend((None, UnpTerminal(s + " ")))
      } else {
        // Rely on user spaces
        msyn_hunks_make(env, b, prods).prepend((None, UnpTerminal(s)))
      }
    More(Terminal(s), tail=prods) =>
      // Separate but do not cut a trailing sequence of terminal
      match prods {
        More(Terminal(_), tail=_) =>
          msyn_hunks_make(env, b, prods).prepend((None, UnpTerminal(s + " ")))
        _ => msyn_hunks_make(env, b, prods).prepend((None, UnpTerminal(s)))
      }
    More(Break(n), tail=prods) =>
      msyn_add_break(n, msyn_hunks_make(env, b, prods))
    More(SProdList(m, sl), tail=prods) => {
      let i = msyn_index_id(m, env.vars)
      let typ = msyn_nth(env.typs, i - 1)
      let subentry = msyn_unparsing_precedence_of_entry_type(
        env.from_level,
        typ,
      )
      let sl2 = if sl.is_empty() {
        // If no separator: add a break
        msyn_add_break(1, @list.List([]))
      } else {
        // We add NonTerminal for simulation but remove it afterwards
        msyn_hunks_make(env, true, sl)
      }
      let hunk = msyn_list_hunk(typ, subentry, sl, m, sl2.map(x => x.1))
      msyn_hunks_make_with_space(env, b, prods).prepend((None, hunk))
    }
    Empty => @list.List([])
  }
}

///|
/// [make_with_space] of [make_hunks]
fn msyn_hunks_make_with_space(
  env : MsynHunksEnv,
  b : Bool,
  prods : @list.List[@interp.Symbol],
) -> @list.List[MsynLocUnp] raise {
  match prods {
    More(Terminal(s2), tail=prods2) =>
      if msyn_is_operator(s2) {
        // A rigid space before operator and a breakable after
        msyn_add_break_if_none(1, b, msyn_hunks_make(env, b, prods2)).prepend(
          (None, UnpTerminal(" " + s2)),
        )
      } else if msyn_is_comma(s2) {
        // No space whatsoever before comma
        msyn_hunks_make(env, b, prods)
      } else if msyn_is_right_bracket(s2) {
        msyn_hunks_make(env, b, prods)
      } else {
        // A breakable space between any other two terminals
        msyn_add_break_if_none(1, b, msyn_hunks_make(env, b, prods))
      }
    More(NonTerminal(_) | SProdList(_, _), tail=_) =>
      // A breakable space before a non-terminal
      msyn_add_break_if_none(1, b, msyn_hunks_make(env, b, prods))
    More(Break(_), tail=_) =>
      // Rely on user wish
      msyn_hunks_make(env, b, prods)
    Empty => @list.List([])
  }
}

///|
/// [make_hunks etyps symbols from_level]: heuristics for building default
/// printing rules.
fn msyn_make_hunks(
  etyps : @list.List[(String, @parsing.ConstrEntryKey)],
  symbols : @list.List[@interp.Symbol],
  from_level : Int32,
) -> @list.List[MsynLocUnp] raise {
  let (vars, typs) = etyps.unzip()
  msyn_hunks_make({ vars, typs, from_level, }, false, symbols)
}

// Build default printing rules from explicit format

///|
/// [error_format ?loc ()]
fn[T] msyn_error_format(loc? : @lib.Loc) -> T raise {
  @lib.user_err(loc?, @lib.str("The format does not match the notation."))
}

///|
/// [warn_format_break]
let msyn_warn_format_break : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="notation-both-format-and-spaces",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.strbrk(
      "Discarding format implicitly indicated by multiple spaces in notation because an explicit format modifier is given.",
    )
  },
)

///|
/// [has_ldots l]
fn msyn_has_ldots(l : @list.List[MsynLocUnp]) -> Bool {
  l.any(x => x.1 is UnpTerminal(s) && s == @interp.ldots_var)
}

///|
/// [split_format_at_ldots hd fmt] ([None] is OCaml's [Exit])
fn msyn_split_format_at_ldots(
  hd : @list.List[MsynLocUnp],
  fmt : @list.List[MsynLocUnp],
) -> (@lib.Loc?, @list.List[MsynLocUnp], @list.List[MsynLocUnp])? raise {
  match fmt {
    More((loc, UnpTerminal(s)), tail=fmt) if s == @interp.ldots_var =>
      Some((loc, hd.rev(), fmt))
    More(u, tail=fmt) => {
      msyn_check_no_ldots_in_box(u)
      msyn_split_format_at_ldots(hd.prepend(u), fmt)
    }
    Empty => None
  }
}

///|
/// [check_no_ldots_in_box u]
fn msyn_check_no_ldots_in_box(u : MsynLocUnp) -> Unit raise {
  match u {
    (_, UnpBox(_, fmt)) =>
      match msyn_split_format_at_ldots(@list.List([]), fmt) {
        Some((loc, _, _)) =>
          @lib.user_err(
            loc?,
            @lib.str(
              "The special symbol \"..\" must occur at the same formatting depth than the variables of which it is the ellipse.",
            ),
          )
        None => ()
      }
    _ => ()
  }
}

///|
/// [error_not_same ?loc ()]
fn[T] msyn_error_not_same(loc? : @lib.Loc) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str(
      "The format is not the same on the right- and left-hand sides of the special token \"..\".",
    ),
  )
}

///|
fn[A] msyn_hd(l : @list.List[A]) -> A {
  match l {
    More(x, tail=_) => x
    Empty => abort("Metasyntax: List.hd")
  }
}

///|
fn[A] msyn_last(l : @list.List[A]) -> A {
  match l.last() {
    Some(x) => x
    None => abort("Metasyntax: List.last")
  }
}

///|
/// [find_prod_list_loc sfmt fmt]
fn msyn_find_prod_list_loc(
  sfmt : @list.List[MsynLocUnp],
  fmt : @list.List[MsynLocUnp],
) -> @lib.Loc? raise {
  // [fmt] is some [UnpTerminal x :: sfmt @ UnpTerminal ".." :: sfmt @
  // UnpTerminal y :: rest]
  if sfmt.is_empty() {
    // No separators; we highlight the sequence "x .."
    @lib.Loc::merge_opt(msyn_hd(fmt).0, msyn_hd(fmt.unsafe_tail()).0)
  } else {
    // A separator; we highlight the separating sequence
    @lib.Loc::merge_opt(msyn_hd(sfmt).0, msyn_last(sfmt).0)
  }
}

///|
/// [is_blank s]
fn msyn_is_blank(s : String) -> Bool {
  for i in 0..<s.length() {
    if s[i] != ' ' {
      return false
    }
  }
  true
}

///|
/// [is_formatting]
fn msyn_is_formatting(u : MsynLocUnp) -> Bool {
  match u.1 {
    UnpCut(_) => true
    UnpTerminal(s) => msyn_is_blank(s)
    _ => false
  }
}

///|
/// [is_var_in_recursive_format]
fn msyn_is_var_in_recursive_format(u : MsynLocUnp) -> Bool raise {
  match u {
    (_, UnpTerminal(s)) if !msyn_is_blank(s) => true
    (loc, UnpBox(_, l)) =>
      match l.filter(a => !msyn_is_formatting(a)) {
        More(a, tail=Empty) => msyn_is_var_in_recursive_format(a)
        _ => msyn_error_not_same(loc?)
      }
    _ => false
  }
}

///|
/// [check_eq_var_upto_name]
fn msyn_check_eq_var_upto_name(p : (MsynLocUnp, MsynLocUnp)) -> Unit raise {
  match p {
    ((_, UnpTerminal(s1)), (_, UnpTerminal(s2))) if !(msyn_is_blank(s1) &&
      msyn_is_blank(s2)) ||
      s1 == s2 => ()
    ((_, UnpBox(b1, l1)), (_, UnpBox(b2, l2))) if b1 == b2 =>
      for x in msyn_combine(l1, l2) {
        msyn_check_eq_var_upto_name(x)
      }
    ((_, UnpCut(b1)), (_, UnpCut(b2))) if b1 == b2 => ()
    (_, (loc, _)) => msyn_error_not_same(loc?)
  }
}

///|
/// [skip_var_in_recursive_format]
fn msyn_skip_var_in_recursive_format(
  l : @list.List[MsynLocUnp],
) -> (MsynLocUnp, @list.List[MsynLocUnp]) raise {
  match l {
    More(a, tail=sl) if msyn_is_var_in_recursive_format(a) => (a, sl)
    More((loc, _), tail=_) => msyn_error_not_same(loc?)
    Empty => abort("Metasyntax.skip_var_in_recursive_format: assert false")
  }
}

///|
/// OCaml's structural equality [(=)] on [unparsing] values (locations
/// inside boxes included).
fn msyn_unparsing_struct_eq(
  a : @printing.Unparsing,
  b : @printing.Unparsing,
) -> Bool {
  match (a, b) {
    (UnpMetaVar(s1), UnpMetaVar(s2)) => s1 == s2
    (UnpBinderMetaVar(s1, q1), UnpBinderMetaVar(s2, q2)) => s1 == s2 && q1 == q2
    (UnpListMetaVar(s1, l1), UnpListMetaVar(s2, l2)) =>
      s1 == s2 && msyn_for_all2eq(msyn_unparsing_struct_eq, l1, l2)
    (UnpBinderListMetaVar(b1, q1, l1), UnpBinderListMetaVar(b2, q2, l2)) =>
      b1 == b2 && q1 == q2 && msyn_for_all2eq(msyn_unparsing_struct_eq, l1, l2)
    (UnpTerminal(s1), UnpTerminal(s2)) => s1 == s2
    (UnpBox(b1, l1), UnpBox(b2, l2)) =>
      b1 == b2 &&
      msyn_for_all2eq(
        (x : MsynLocUnp, y : MsynLocUnp) => {
          x.0 == y.0 && msyn_unparsing_struct_eq(x.1, y.1)
        },
        l1,
        l2,
      )
    (UnpCut(c1), UnpCut(c2)) => c1 == c2
    _ => false
  }
}

///|
/// [get_tail] of [read_recursive_format]
fn msyn_rf_get_tail(
  sepfmt : @list.List[MsynLocUnp],
  fmt : @list.List[MsynLocUnp],
) -> (MsynLocUnp, @list.List[MsynLocUnp]) raise {
  match (sepfmt, fmt) {
    (More((_, a), tail=sepfmt), More((_, b), tail=fmt)) if msyn_unparsing_struct_eq(
        a, b,
      ) => msyn_rf_get_tail(sepfmt, fmt) // FIXME
    (Empty, tail) => msyn_skip_var_in_recursive_format(tail)
    (More((loc, _), tail=_), Empty | More((_, UnpTerminal(_)), tail=_)) =>
      msyn_error_not_same(loc?)
    (_, More((loc, _), tail=_)) => msyn_error_not_same(loc?)
  }
}

///|
/// [read_recursive_format sl fmt]: turn [UnpTerminal s :: some-list @
/// UnpTerminal ".." :: same-some-list @ UnpTerminal s' :: rest] into
/// [(some-list, rest)].
fn msyn_read_recursive_format(
  fmt : @list.List[MsynLocUnp],
) -> (@list.List[MsynLocUnp], @list.List[MsynLocUnp]) raise {
  let (var1, sl) = msyn_skip_var_in_recursive_format(fmt)
  let (_, slfmt, fmt) = match msyn_split_format_at_ldots(@list.List([]), sl) {
    Some(r) => r
    None =>
      msyn_error_not_same(
        loc?=msyn_last(if sl.is_empty() { fmt } else { sl }).0,
      )
  }
  let (var2, res) = msyn_rf_get_tail(slfmt, fmt)
  msyn_check_eq_var_upto_name((var1, var2))
  // To do, though not so important: check that the names match the names
  // in the notation
  (slfmt, res)
}

///|
/// The parameters of [hunks_of_format].
priv struct MsynFormatEnv {
  from_level : Int32
  vars : @list.List[String]
  typs : @list.List[@parsing.ConstrEntryKey]
}

///|
/// [aux] of [hunks_of_format]
fn msyn_hunks_of_format_aux(
  env : MsynFormatEnv,
  symbs : @list.List[@interp.Symbol],
  fmt : @list.List[MsynLocUnp],
) -> (@list.List[@interp.Symbol], @list.List[@printing.Unparsing]) raise {
  match (symbs, fmt) {
    (symbs, More((_, UnpTerminal(s2) as u), tail=fmt)) if s2 ==
      String::make(s2.length(), ' ') => {
      let (symbs, l) = msyn_hunks_of_format_aux(env, symbs, fmt)
      (symbs, l.prepend(u))
    }
    (More(Terminal(s), tail=symbs), More((_, UnpTerminal(s2)), tail=fmt)) if s ==
      @clib.CString::drop_simple_quotes(s2) => {
      let (symbs, l) = msyn_hunks_of_format_aux(env, symbs, fmt)
      (symbs, l.prepend(UnpTerminal(s)))
    }
    (More(NonTerminal(s), tail=symbs), More((_, UnpTerminal(s2)), tail=fmt)) if s ==
      msyn_id_of_string(s2) => {
      let i = msyn_index_id(s, env.vars)
      let (symbs, l) = msyn_hunks_of_format_aux(env, symbs, fmt)
      (symbs, l.prepend(msyn_unparsing_metavar(i, env.from_level, env.typs)))
    }
    (symbs, More((_, UnpCut(_) as u), tail=fmt)) => {
      let (symbs, l) = msyn_hunks_of_format_aux(env, symbs, fmt)
      (symbs, l.prepend(u))
    }
    (More(SProdList(m, sl), tail=symbs), fmt) if msyn_has_ldots(fmt) => {
      let i = msyn_index_id(m, env.vars)
      let typ = msyn_nth(env.typs, i - 1)
      let subentry = msyn_unparsing_precedence_of_entry_type(
        env.from_level,
        typ,
      )
      let (loc_slfmt, rfmt) = msyn_read_recursive_format(fmt)
      let (sl, slfmt) = msyn_hunks_of_format_aux(env, sl, loc_slfmt)
      if !sl.is_empty() {
        msyn_error_format(loc?=msyn_find_prod_list_loc(loc_slfmt, fmt))
      }
      let (symbs, l) = msyn_hunks_of_format_aux(env, symbs, rfmt)
      let hunk = msyn_list_hunk(typ, subentry, sl, m, slfmt)
      (symbs, l.prepend(hunk))
    }
    (symbs, More((_, UnpBox(a, b)), tail=fmt)) => {
      let (symbs2, b2) = msyn_hunks_of_format_aux(env, symbs, b)
      let (symbs2, l) = msyn_hunks_of_format_aux(env, symbs2, fmt)
      (symbs2, l.prepend(UnpBox(a, b2.map(x => (None, x)))))
    }
    (symbs, Empty) => (symbs, @list.List([]))
    (More(Break(_), tail=symbs), fmt) => {
      msyn_warn_format_break.warn(())
      msyn_hunks_of_format_aux(env, symbs, fmt)
    }
    (_, fmt) => msyn_error_format(loc?=msyn_hd(fmt).0)
  }
}

///|
/// [hunks_of_format (from_level,(vars,typs)) (symbols,fmt)]
fn msyn_hunks_of_format(
  from_level : Int32,
  vars : @list.List[String],
  typs : @list.List[@parsing.ConstrEntryKey],
  symbols : @list.List[@interp.Symbol],
  fmt : @list.List[MsynLocUnp],
) -> @list.List[@printing.Unparsing] raise {
  match msyn_hunks_of_format_aux({ from_level, vars, typs, }, symbols, fmt) {
    (Empty, l) => l
    _ => msyn_error_format()
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(msyn_compat_custom_names)
  @clib.keep_alive(msyn_warn_compat_custom)
  @clib.keep_alive(msyn_warn_unexpected_primitive_token_modifier)
}
