// Port of parsing/notgram_ops.ml: register the grammar of notation for
// parsing and printing (also register the parsing rule if not
// onlyprinting).
//
// Deviations: [grammar_of_notation] and [non_terminals_of_notation] raise
// [@library.NotFound] (OCaml's [Not_found]); the summary references are
// declared at initialization (top-level [let]s).

///|
let notation_grammar_map : Ref[@interp.NotationMap[NotationGrammar]] = @library.Summary::ref_(
  stage=Synterp,
  name="notation_grammar_map",
  @sorted_map.SortedMap::empty(),
)

///|
/// The anomaly raised when [ntn] already has a grammar. As in OCaml, the
/// [Not_found] that [pr_notation] may raise is caught by the [try] of the
/// callers: then there is no anomaly ([None]).
fn already_assigned(ntn : @interp.Notation) -> Error? {
  if notation_grammar_map.val.get(ntn) is None {
    return None
  }
  let pp = @interp.pr_notation(ntn) catch { @library.NotFound => return None }
  Some(
    @lib.Anomaly(
      None,
      None,
      @lib.str("Notation ") + pp + @lib.str(" is already assigned a grammar."),
    ),
  )
}

///|
/// [declare_notation_grammar ntn rule]
pub fn declare_notation_grammar(
  ntn : @interp.Notation,
  rule : NotationGrammar,
) -> Unit raise {
  match already_assigned(ntn) {
    Some(e) => raise e
    None =>
      notation_grammar_map.val = notation_grammar_map.val.insert(ntn, rule)
  }
}

///|
/// [grammar_of_notation ntn]
pub fn grammar_of_notation(
  ntn : @interp.Notation,
) -> NotationGrammar raise @library.NotFound {
  match notation_grammar_map.val.get(ntn) {
    Some(g) => g
    None => raise @library.NotFound
  }
}

///|
fn list_prefixes(
  ntn : @interp.Notation,
) -> @list.List[(@interp.Notation, Int32)] {
  fn aux(
    inrec : Bool,
    l : @list.List[@interp.Symbol],
  ) -> @list.List[(@list.List[@interp.Symbol], Int32)] {
    match l {
      Empty => @list.List([])
      More(s, tail=symbols) => {
        let (nt, inrec) = match s {
          NonTerminal(_) => (if inrec { 0 } else { 1 }, false)
          // the following is horribly hackish but we plan to rewrite
          // recursive notations soon anyway
          Terminal(s) if s == @interp.ldots_var => (0, true)
          Terminal(_) | SProdList(_) | Break(_) => (0, inrec)
        }
        let q = aux(inrec, symbols).map(lk => (lk.0.prepend(s), lk.1 + nt))
        match (s, symbols) {
          // successive Terminal are considered at once by the parser,
          // don't list "'T1'" as prefix of "'T1' 'T2'"
          (Terminal(_), More(Terminal(_), ..)) => q
          _ => q.prepend((@list.List([s]), nt))
        }
      }
    }
  }

  let (entry, symbols) = @interp.decompose_notation_key(ntn)
  let symbols = match symbols {
    // don't consider notations "{ _ ..." that have a special treatment
    More(Terminal("{"), tail=More(NonTerminal(_), ..)) => @list.List([])
    _ => symbols
  }
  aux(false, symbols)
  // considering "_" as a prefix would make all infix notations
  // incompatible
  .filter(lk => !(lk.0 is More(NonTerminal(_), tail=Empty)))
  .map(lk => (@interp.make_notation_key(entry, lk.0), lk.1))
}

///|
let prefixes_map : Ref[@interp.NotationMap[@interp.Notation]] = @library.Summary::ref_(
  stage=Synterp,
  name="notation_prefixes_map",
  @sorted_map.SortedMap::empty(),
)

///|
fn declare_prefixes(ntn : @interp.Notation) -> Unit {
  for pk in list_prefixes(ntn) {
    let pref = pk.0
    if !prefixes_map.val.contains(pref) {
      prefixes_map.val = prefixes_map.val.insert(pref, ntn)
    }
  }
}

///|
let notation_non_terminals_map : Ref[@interp.NotationMap[EntryTypes]] = @library.Summary::ref_(
  stage=Synterp,
  name="notation_non_terminals_map",
  @sorted_map.SortedMap::empty(),
)

///|
/// [entry_types]
pub type EntryTypes = @list.List[ConstrEntryKey]

///|
/// [declare_notation_non_terminals ntn entries]
pub fn declare_notation_non_terminals(
  ntn : @interp.Notation,
  entries : EntryTypes,
) -> Unit raise {
  match already_assigned(ntn) {
    Some(e) => raise e
    None => {
      notation_non_terminals_map.val = notation_non_terminals_map.val.insert(
        ntn, entries,
      )
      declare_prefixes(ntn)
    }
  }
}

///|
/// [non_terminals_of_notation ntn]
pub fn non_terminals_of_notation(
  ntn : @interp.Notation,
) -> EntryTypes raise @library.NotFound {
  match notation_non_terminals_map.val.get(ntn) {
    Some(e) => e
    None => raise @library.NotFound
  }
}

///|
/// [longest_common_prefix ntn]: the notation registered for the longest
/// prefix of [ntn], with the number of non-terminals of the prefix.
pub fn longest_common_prefix(
  ntn : @interp.Notation,
) -> (@interp.Notation, Int32)? {
  for pk in list_prefixes(ntn).rev() {
    match prefixes_map.val.get(pk.0) {
      Some(n) => return Some((n, pk.1))
      None => ()
    }
  }
  None
}

///|
/// [get_defined_notations ()]
pub fn get_defined_notations() -> @list.List[@interp.Notation] {
  let r = []
  for k, _ in notation_grammar_map.val {
    r.push(k)
  }
  @list.List(r)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(notation_grammar_map)
  @clib.keep_alive(prefixes_map)
  @clib.keep_alive(notation_non_terminals_map)
}
