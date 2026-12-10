// Tests of com_rewrite_rule.mbt (vernac/comRewriteRule.ml): [Symbol]
// declarations, [Rewrite Rules] (the rules fire in the reduction), and
// the errors of ill-formed symbols and rules. The commands are called as
// Vernacentries.vernac_symbol / vernac_rewrite_rules do; the
// "-allow-rewrite-rules" flag is [Global.set_rewrite_rules_allowed].

///|
fn crrt_symbol(s : String, unfold_fix~ : Bool = false) -> Unit raise {
  guard cdeft_parse(s).v.expr is VernacSynPure(VernacSymbol(l)) else {
    fail("\{s}: not a symbol declaration")
  }
  @vernac.do_symbols(
    poly=@engine.PolyFlags::of_univ_poly(false),
    unfold_fix~,
    l,
  )
}

///|
fn crrt_rules(s : String) -> Unit raise {
  guard cdeft_parse(s).v.expr is VernacSynPure(VernacAddRewRule(id, rules)) else {
    fail("\{s}: not a rewrite rules declaration")
  }
  @vernac.do_rules(id.v, rules)
}

///|
fn crrt_setup(name : String, allow~ : Bool = true) -> Unit raise {
  let _ = cit_setup(name)
  cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
  @library.Global::set_rewrite_rules_allowed(allow)
}

///|
/// The normal form of the term [s], printed.
fn crrt_eval(s : String) -> String raise {
  guard cdeft_parse("Check \{s}.").v.expr
    is VernacSynPure(VernacCheckMayEval(_, _, c)) else {
    fail("\{s}: not a term")
  }
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (c, _) = @interp.interp_constr(env, sigma, c)
  let c = @pretyping.nf_all(env, sigma, c)
  @lib.string_of_ppcmds(@printing.pr_lconstr_env(env, sigma, c))
}

///|
test "Symbol and Rewrite Rules: declaration and reduction" {
  crrt_setup("CrrtPlus")
  let msgs = cdeft_msgs(() => crrt_symbol("Symbol pplus : nat -> nat -> nat."))
  inspect(
    msgs,
    content=(
      #|Info: pplus is declared
    ),
  )
  inspect(cdeft_type("pplus"), content="nat -> nat -> nat")
  guard cdeft_global("pplus") is ConstRef(kn) else { fail("pplus") }
  assert_true(@library.Global::lookup_constant(kn).const_body is Symbol(false))
  crrt_rules(
    "Rewrite Rules plus_rew := | pplus ?n O => ?n | pplus ?n (S ?m) => S (pplus ?n ?m) | pplus O ?n => ?n | pplus (S ?n) ?m => S (pplus ?n ?m).",
  )
  inspect(crrt_eval("pplus (S (S O)) (S O)"), content="S (S (S O))")
  inspect(crrt_eval("fun n => pplus O n"), content="fun n : nat => n")
  // several symbols in one command, unfold_fix
  crrt_symbol("Symbol f g : nat -> nat.", unfold_fix=true)
  guard cdeft_global("g") is ConstRef(kn) else { fail("g") }
  assert_true(@library.Global::lookup_constant(kn).const_body is Symbol(true))
  crrt_rules("Rewrite Rule f_rew := f ?n => g ?n.")
  inspect(crrt_eval("f O"), content="g O")
}

///|
test "Symbol and Rewrite Rules need the flag" {
  crrt_setup("CrrtFlag", allow=false)
  inspect(
    cdeft_err(() => crrt_symbol("Symbol h : nat.")),
    content=(
      #|Symbol declaration requires passing the flag "-allow-rewrite-rules".
    ),
  )
  inspect(
    cdeft_err(() => crrt_rules("Rewrite Rule r := O => O.")),
    content=(
      #|Rewrite rule declaration requires passing the flag "-allow-rewrite-rules".
    ),
  )
}

///|
test "Symbol errors" {
  crrt_setup("CrrtSymbErr")
  inspect(
    cdeft_err(() => crrt_symbol("Symbol h@{u} k@{v} : nat.")),
    content=(
      #|When declaring multiple symbols in one command, only the first is allowed a
      #|universe binder (which will be shared by the whole block).
    ),
  )
  inspect(
    cdeft_err(() => crrt_symbol("Symbol h : true.")),
    content=(
      #|The reference true was not found in the current environment.
    ),
  )
}

///|
test "Rewrite Rules errors" {
  crrt_setup("CrrtRuleErr")
  crrt_symbol("Symbol pplus : nat -> nat -> nat.")
  inspect(
    cdeft_err(() => crrt_rules("Rewrite Rule r := S ?n => ?n.")),
    content=(
      #|Head head-pattern is not a symbol.
    ),
  )
  inspect(
    cdeft_err(() => crrt_rules("Rewrite Rule r := pplus ?n ?n => ?n.")),
    content=(
      #|Variable ?n is bound multiple times in the pattern (holes number 1 and 2).
    ),
  )
  inspect(
    cdeft_err(() => crrt_rules("Rewrite Rule r := pplus ?n (pplus O O) => ?n.")),
    content="no error",
  )
}
