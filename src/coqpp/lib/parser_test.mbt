// Tests of the .mlg parser, on excerpts of real .mlg files whose code
// blocks are rewritten in MoonBit.

///|
fn parse(src : String) -> Array[@lib.Node] raise @lib.CoqppError {
  @lib.parse_string(src, fname="t.mlg")
}

///|
fn parse_error(src : String) -> String {
  try parse(src) catch {
    e => e.report().0
  } noraise {
    _ => "no error"
  }
}

///|
/// The tokens of a TACTIC EXTEND rule, to test `parse_user_entry`.
fn ext_tokens(toks : String) -> Array[@lib.ExtToken] raise {
  match
    parse("DECLARE PLUGIN \"p\" TACTIC EXTEND t | [ \{toks} ] -> { () } END") {
    [_, TacticExt(t)] => t.tacext_rules[0].tac_toks
    _ => fail("unexpected parse")
  }
}

///|
test "toplevel: code, DECLARE PLUGIN, IGNORE KEYWORDS" {
  let nodes = parse(
    "{ let x = 1 }\nDECLARE PLUGIN \"rocq-runtime.plugins.ltac\"\nDECLARE GLOBAL PLUGIN IGNORE KEYWORDS",
  )
  inspect(nodes.length(), content="4")
  inspect(nodes[0] is Code({ code: " let x = 1 ", .. }), content="true")
  debug_inspect(
    nodes[1:],
    content=(
      #|<ArrayView:
      #|  [
      #|    DeclarePlugin(Some("rocq-runtime.plugins.ltac")),
      #|    DeclarePlugin(None),
      #|    IgnoreKeywords,
      #|  ]>
    ),
  )
}

///|
test "GRAMMAR EXTEND" {
  // from parsing/g_prim.mlg
  let src =
    #|GRAMMAR EXTEND Gram
    #|  GLOBAL: bignat bigint natural Prim.name;
    #|  Prim.name: TOP [ [ IDENT "x" -> { 1 } ] ];
    #|  natural:
    #|    [ [ i = bignat -> { @strconv.parse_int(i) } ] ];
    #|  bigint:
    #|    [ [ i = bignat -> { i }
    #|      | test_minus_nat; "-"; i = bignat -> { "-" + i } ] ];
    #|  ident: LEVEL "x" [ [ ] ];
    #|  lvl: BEFORE "10"
    #|    [ "20" RIGHTA [ l = LIST1 ident SEP ","; o = OPT (x LEVEL "1") -> { l } ]
    #|    | NONA [ s = [ "a" -> { 1 } | "b" -> { 2 } ] -> { s } | -> { 0 } ] ];
    #|END
  let nodes = parse(src)
  guard nodes is [GramExt(g)] else { fail("expected a GRAMMAR EXTEND") }
  inspect(g.gramext_name, content="Gram")
  debug_inspect(
    g.gramext_globals,
    content=(
      #|["bignat", "bigint", "natural", "Prim.name"]
    ),
  )
  let entries = g.gramext_entries.map(e => {
    let kind = match e.gentry_rules {
      GDataReuse(lvl, prods) =>
        "reuse \{@debug.to_string(lvl)} (\{prods.length()} prods)"
      GDataFresh(pos, levels) =>
        "fresh \{@debug.to_string(pos)} (\{levels.length()} levels)"
    }
    e.gentry_name + ": " + kind
  })
  debug_inspect(
    entries,
    content=(
      #|[
      #|  "Prim.name: reuse None (1 prods)",
      #|  "natural: fresh None (1 levels)",
      #|  "bigint: fresh None (1 levels)",
      #|  "ident: reuse Some(\"x\") (0 prods)",
      #|  "lvl: fresh Some(Before(\"10\")) (2 levels)",
      #|]
    ),
  )
  guard g.gramext_entries[4].gentry_rules is GDataFresh(_, [l1, l2]) else {
    fail("levels")
  }
  debug_inspect(
    (l1.grule_label, l1.grule_assoc, l2.grule_label, l2.grule_assoc),
    content=(
      #|(Some("20"), Some(RightA), None, Some(NonA))
    ),
  )
  debug_inspect(
    l1.grule_prods[0].gprod_symbs,
    content=(
      #|[
      #|  (
      #|    Some("l"),
      #|    [
      #|      GSymbQualid("LIST1", None),
      #|      GSymbQualid("ident", None),
      #|      GSymbQualid("SEP", None),
      #|      GSymbString(","),
      #|    ],
      #|  ),
      #|  (
      #|    Some("o"),
      #|    [GSymbQualid("OPT", None), GSymbParen([GSymbQualid("x", Some("1"))])],
      #|  ),
      #|]
    ),
  )
  guard l2.grule_prods is [p1, p2] else { fail("prods") }
  inspect(p2.gprod_symbs.length(), content="0")
  guard p1.gprod_symbs is [(Some("s"), [GSymbProd([r1, r2])])] else {
    fail("anonymous rules")
  }
  inspect(r1.gprod_body.code + "/" + r2.gprod_body.code, content=" 1 / 2 ")
}

///|
test "VERNAC EXTEND" {
  // from vernac/g_proofs.mlg and plugins/ltac2/g_ltac2.mlg
  let src =
    #|VERNAC COMMAND EXTEND Unshelve STATE proof
    #|| [ "Unshelve" ]
    #|  => { @vernac.Vernacextend::classify_as_proofstep() }
    #|  -> { (pstate) => pstate.map(p => p.unshelve()) }
    #|END
    #|VERNAC { tactic_mode } EXTEND DeriveInversionClear CLASSIFIED AS SIDEFF
    #|| #[ polymorphic = Attributes.polymorphic; raw_attributes ] ![ proof ]
    #|  [ "Derive" identref(na) "with" ne_constr_list_sep(c, ",") ] DEPRECATED
    #|  SYNTERP AS v { synterp(na) }
    #|  -> { add_inversion_lemma(polymorphic, na, c, v) }
    #|END
  let nodes = parse(src)
  guard nodes is [VernacExt(v1), VernacExt(v2)] else { fail("expected 2") }
  debug_inspect(
    (
      v1.vernacext_name,
      v1.vernacext_entry,
      v1.vernacext_class,
      v1.vernacext_state,
    ),
    content=(
      #|("Unshelve", None, ClassifDefault, Some("proof"))
    ),
  )
  let r1 = v1.vernacext_rules[0]
  debug_inspect(
    (r1.vernac_toks, r1.vernac_depr, r1.vernac_atts, r1.vernac_synterp),
    content=(
      #|([ExtTerminal("Unshelve")], false, None, None)
    ),
  )
  inspect(
    r1.vernac_class.unwrap().code,
    content=" @vernac.Vernacextend::classify_as_proofstep() ",
  )
  inspect(v2.vernacext_entry.unwrap().code, content=" tactic_mode ")
  debug_inspect(v2.vernacext_class, content="ClassifName(\"SIDEFF\")")
  let r2 = v2.vernacext_rules[0]
  debug_inspect(
    r2.vernac_toks,
    content=(
      #|[
      #|  ExtTerminal("Derive"),
      #|  ExtNonTerminal(Uentry("identref"), TokName("na")),
      #|  ExtTerminal("with"),
      #|  ExtNonTerminal(Ulist1sep(Uentry("constr"), ","), TokName("c")),
      #|]
    ),
  )
  debug_inspect(
    (
      r2.vernac_atts.unwrap().map(a => (a.0, a.1.code)),
      r2.vernac_state,
      r2.vernac_depr,
      r2.vernac_synterp.map(s => (s.0, s.1.code)),
    ),
    content=(
      #|(
      #|  [
      #|    ("polymorphic", "Attributes.polymorphic"),
      #|    ("raw_attributes", "raw_attributes"),
      #|  ],
      #|  Some("proof"),
      #|  true,
      #|  Some(("v", " synterp(na) ")),
      #|)
    ),
  )
}

///|
test "TACTIC EXTEND" {
  // from plugins/ltac/extratactics.mlg
  let src =
    #|DECLARE PLUGIN "rocq-runtime.plugins.ltac"
    #|TACTIC EXTEND replace DEPRECATED { deprecated_replace } LEVEL 3
    #|| ["replace" uconstr(c1) "with" constr(c2) clause(cl) by_arg_tac(tac) ]
    #|-> { replace_in_clause_maybe_by(ist, c1, c2, cl, tac) }
    #|| [ "foo" tactic3(t) ne_ident_list(l) ident_opt(o) ] -> { () }
    #|END
  let nodes = parse(src)
  guard nodes is [_, TacticExt(t)] else { fail("expected a TACTIC EXTEND") }
  debug_inspect(
    (t.tacext_name, t.tacext_level, t.tacext_deprecated.map(d => d is Depr(_))),
    content=(
      #|("replace", Some(3), Some(true))
    ),
  )
  debug_inspect(
    t.tacext_rules[1].tac_toks,
    content=(
      #|[
      #|  ExtTerminal("foo"),
      #|  ExtNonTerminal(Uentryl("tactic", 3), TokName("t")),
      #|  ExtNonTerminal(Ulist1(Uentry("ident")), TokName("l")),
      #|  ExtNonTerminal(Uopt(Uentry("ident")), TokName("o")),
      #|]
    ),
  )
}

///|
test "user entries" {
  debug_inspect(
    ext_tokens(
      "tactic(t) tactic5(u) tactic6(v) ne_x_list_sep(a, \";\") x_list_sep(b, \",\") ne_y_list_opt(c) _natural",
    ),
    content=(
      #|[
      #|  ExtNonTerminal(Uentry("tactic"), TokName("t")),
      #|  ExtNonTerminal(Uentryl("tactic", 5), TokName("u")),
      #|  ExtNonTerminal(Uentry("tactic6"), TokName("v")),
      #|  ExtNonTerminal(Ulist1sep(Uentry("x"), ";"), TokName("a")),
      #|  ExtNonTerminal(Ulist0sep(Uentry("x"), ","), TokName("b")),
      #|  ExtNonTerminal(Uopt(Ulist1(Uentry("y"))), TokName("c")),
      #|  ExtNonTerminal(Uentry("_natural"), TokNone),
      #|]
    ),
  )
  // a separator is only allowed for `_list_sep` entries
  inspect(
    parse_error(
      "DECLARE PLUGIN \"p\" TACTIC EXTEND t | [ x_list(a, \",\") ] -> { () } END",
    ),
    content=(
      #|File "t.mlg", line 1, characters 52-53:
      #|Error: syntax error
    ),
  )
}

///|
test "ARGUMENT EXTEND and VERNAC ARGUMENT EXTEND" {
  // from plugins/ltac/extraargs.mlg
  let src =
    #|ARGUMENT EXTEND occurrences
    #|  TYPED AS (int * ident list) list option
    #|  PRINTED BY { pr_int_list_full }
    #|  INTERPRETED BY { interp_occs }
    #|  GLOBALIZED BY { glob_occs }
    #|  SUBSTITUTED BY { subst_occs }
    #|  RAW_PRINTED BY { pr_occurrences }
    #|  GLOB_PRINTED BY { pr_occurrences }
    #|| [ ne_integer_list(l) ] -> { ArgArg(l) }
    #|| [ hyp(id) ] -> { ArgVar(id) }
    #|END
    #|VERNAC ARGUMENT EXTEND reference_or_constr PRINTED BY { pr_reference_or_constr }
    #|  | [ global(rf) ] -> { HintsReference(rf) }
    #|  | [ constr(c) ] -> { HintsConstr(c) }
    #|END
  let nodes = parse(src)
  guard nodes is [ArgumentExt(a), VernacArgumentExt(v)] else {
    fail("expected two argument extensions")
  }
  debug_inspect(
    a.argext_type,
    content=(
      #|Some(OptArgType(ListArgType(PairArgType(ExtraArgType("int"), ListArgType(ExtraArgType("ident"))))))
    ),
  )
  debug_inspect(
    [
      a.argext_tprinter,
      a.argext_interp,
      a.argext_glob,
      a.argext_subst,
      a.argext_rprinter,
      a.argext_gprinter,
    ].map(c => c.unwrap().code),
    content=(
      #|[
      #|  " pr_int_list_full ",
      #|  " interp_occs ",
      #|  " glob_occs ",
      #|  " subst_occs ",
      #|  " pr_occurrences ",
      #|  " pr_occurrences ",
      #|]
    ),
  )
  inspect(a.argext_rules.length(), content="2")
  inspect(v.vernacargext_name, content="reference_or_constr")
  inspect(v.vernacargext_rules.length(), content="2")
  // only `list` and `option` are type constructors
  inspect(
    parse_error("ARGUMENT EXTEND a TYPED AS int set END"),
    content=(
      #|File "t.mlg", line 1, characters 31-34:
      #|Error: syntax error
    ),
  )
}

///|
test "DOC_GRAMMAR" {
  let src =
    #|DOC_GRAMMAR
    #|term: [ | term "+" term ; | "(" term ")" | ]
    #|empty: [ ]
  let nodes = parse(src)
  guard nodes is [GramExt(g)] else { fail("expected a DOC_GRAMMAR") }
  inspect(g.gramext_name, content="")
  guard g.gramext_entries is [e1, e2] else { fail("entries") }
  guard e1.gentry_rules is GDataFresh(None, [{ grule_prods: prods, .. }]) else {
    fail("rules")
  }
  debug_inspect(
    prods.map(p => p.gprod_symbs.length()),
    content=(
      #|[1, 1, 0]
    ),
  )
  inspect(
    @lib.pr_loc(prods[0].gprod_body.loc.unwrap()),
    content=(
      #|File "t.mlg", line 2, characters 10-25:
    ),
  )
  inspect(e2.gentry_name, content="empty")
}

///|
test "syntax errors" {
  inspect(
    parse_error("GRAMMAR EXTEND G\n  e: [ [ x = -> { 1 } ] ];\nEND"),
    content=(
      #|File "t.mlg", line 2, characters 13-15:
      #|Error: syntax error
    ),
  )
  inspect(
    parse_error("VERNAC COMMAND EXTEND V END"),
    content=(
      #|File "t.mlg", line 1, characters 24-27:
      #|Error: syntax error
    ),
  )
  inspect(
    parse_error("TACTIC EXTEND t | [ ] -> { () }"),
    content=(
      #|File "t.mlg", line 1, characters 31-31:
      #|Error: syntax error
    ),
  )
}
