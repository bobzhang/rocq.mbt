// Tests of notgram_ops.mbt and extend.mbt.

///|
fn ntn(l : Array[@interp.Symbol]) -> @interp.Notation {
  @interp.make_notation_key(InConstrEntry, @list.List(l))
}

///|
test "notation prefixes" {
  let n1 = ntn([Terminal("[["), NonTerminal("x"), Terminal("]]")])
  let n2 = ntn([
    Terminal("[["),
    NonTerminal("x"),
    Terminal(";;"),
    NonTerminal("y"),
    Terminal("]]"),
  ])
  let n3 = ntn([NonTerminal("x"), Terminal("+++"), NonTerminal("y")])
  inspect(@parsing.longest_common_prefix(n2) is None, content="true")
  @parsing.declare_notation_non_terminals(n1, @list.List([ETIdent]))
  @debug.debug_inspect(
    @parsing.non_terminals_of_notation(n1)
    .to_array()
    .map(k => @parsing.constr_entry_key_eq(k, ETIdent)),
    content="[true]",
  )
  // the longest prefix of n2 that is a prefix of n1 is "[[ _", with one
  // non-terminal
  match @parsing.longest_common_prefix(n2) {
    Some((n, k)) => {
      inspect(n.ntn_key, content="[[ _ ]]")
      inspect(k, content="1")
    }
    None => fail("no prefix")
  }
  // "_" alone is not a prefix
  @parsing.declare_notation_non_terminals(n3, @list.List([]))
  let n4 = ntn([NonTerminal("x"), Terminal("---"), NonTerminal("y")])
  inspect(@parsing.longest_common_prefix(n4) is None, content="true")
  inspect(
    try {
      @parsing.non_terminals_of_notation(n4) |> ignore
      "found"
    } catch {
      @library.NotFound => "Not_found"
    },
    content="Not_found",
  )
}

///|
test "notation grammars" {
  let n = ntn([Terminal("<<<"), NonTerminal("x")])
  let defined = () => @parsing.get_defined_notations().contains(n)
  inspect(defined(), content="false")
  @parsing.declare_notation_grammar(n, @list.List([]))
  inspect(defined(), content="true")
  inspect(@parsing.grammar_of_notation(n).length(), content="0")
  inspect(
    try {
      @parsing.declare_notation_grammar(n, @list.List([]))
      "ok"
    } catch {
      @lib.Anomaly(_, _, pp) => @lib.string_of_ppcmds(pp)
      e => "\{e}"
    },
    content=(
      #|Notation "<<< _" is already assigned a grammar.
    ),
  )
  inspect(
    try {
      @parsing.declare_notation_non_terminals(n, @list.List([]))
      "ok"
    } catch {
      @lib.Anomaly(_, _, pp) => @lib.string_of_ppcmds(pp)
      e => "\{e}"
    },
    content=(
      #|Notation "<<< _" is already assigned a grammar.
    ),
  )
}

///|
test "entry keys" {
  let k1 : @parsing.ConstrEntryKey = ETConstr(
    InConstrEntry,
    None,
    (NumLevel(10), BorderProd(Left, Some(LeftA))),
  )
  let k2 : @parsing.ConstrEntryKey = ETConstr(
    InConstrEntry,
    None,
    (NumLevel(10), BorderProd(Left, None)),
  )
  let k3 : @parsing.ConstrEntryKey = ETConstr(
    InConstrEntry,
    Some(AsIdent),
    (NumLevel(10), BorderProd(Left, Some(LeftA))),
  )
  inspect(@parsing.constr_entry_key_eq(k1, k1), content="true")
  inspect(@parsing.constr_entry_key_eq(k1, k2), content="false")
  inspect(@parsing.constr_entry_key_eq(k1, k3), content="false")
  // the visible equality ignores binder kinds and levels
  inspect(@parsing.constr_entry_key_visible_eq(k1, k2), content="true")
  inspect(@parsing.constr_entry_key_visible_eq(k1, k3), content="true")
  inspect(@parsing.constr_entry_key_visible_eq(k1, ETIdent), content="false")
  inspect(
    @parsing.simple_constr_entry_key_eq(
      ETPattern(true, Some(0)),
      ETPattern(true, Some(0)),
    ),
    content="true",
  )
  inspect(
    @parsing.simple_constr_entry_key_eq(
      ETPattern(true, None),
      ETPattern(true, Some(0)),
    ),
    content="false",
  )
  inspect(
    @parsing.production_level_eq(NextLevel, DefaultLevel),
    content="false",
  )
}
