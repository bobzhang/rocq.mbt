// Tests for tacsubst.mbt: substitution of glob tactics (kernel names in
// references, aliases, terms, patterns, generic arguments including
// composite ones and the registered substitutions of [wit_tactic] /
// [wit_int_or_var]).

///|
let tsub_test_mpa : @kernel.ModPath = MPfile(
  @kernel.DirPath::make(["TacsubstA"]),
)

///|
let tsub_test_mpb : @kernel.ModPath = MPfile(
  @kernel.DirPath::make(["TacsubstB"]),
)

///|
/// The substitution [TacsubstA |-> TacsubstB].
fn tsub_test_subst() -> @kernel.Substitution {
  @kernel.map_mp(
    tsub_test_mpa,
    tsub_test_mpb,
    @kernel.empty_delta_resolver(tsub_test_mpb),
  )
}

///|
fn tsub_test_kn(mp : @kernel.ModPath, l : String) -> @kernel.KerName {
  @kernel.KerName::make(mp, l)
}

///|
fn tsub_test_ref(kn : @kernel.KerName) -> @ltac.GlobTacticArg {
  Reference(ArgArg((None, kn)))
}

///|
/// [TacsubstA.c] as a glob term.
fn tsub_test_term() -> @ltac.GTrm {
  (
    @lib.DAst::make(
      GRef(
        ConstRef(@kernel.KerPair::make1(tsub_test_kn(tsub_test_mpa, "c"))),
        None,
      ),
    ),
    None,
  )
}

///|
/// The modpath of the kernel name of a [Reference] argument.
fn tsub_test_ref_mp(a : @ltac.GlobTacticArg) -> String {
  match a {
    Reference(ArgArg((_, kn))) => kn.get_modpath().to_string()
    _ => "not a reference"
  }
}

///|
fn tsub_test_term_mp(c : @ltac.GTrm) -> String {
  match c.0.get() {
    GRef(ConstRef(kn), _) => kn.get_modpath().to_string()
    _ => "not a constant"
  }
}

///|
/// A tactic using kernel names of [TacsubstA] in many positions.
fn tsub_test_tactic() -> @ltac.GlobTacticExpr {
  let wit_ints = @pretyping.Genarg::wit_list(@tactics.wit_int_or_var)
  let ints = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::glbwit(wit_ints),
    @list.List([ArgArg(1), ArgArg(2)]),
  )
  let inner : @ltac.GlobTacticExpr = @lib.CAst::make(
    TacAlias(tsub_test_kn(tsub_test_mpa, "inner_alias"), @list.List([])),
  )
  let tac_arg = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::glbwit(@ltac.wit_tactic),
    inner,
  )
  let opt_tac = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::glbwit(@pretyping.Genarg::wit_opt(@ltac.wit_tactic)),
    Some(inner),
  )
  let pat : @ltac.GPat = (
    @sorted_set.SortedSet::empty(),
    tsub_test_term(),
    PRef(ConstRef(@kernel.KerPair::make1(tsub_test_kn(tsub_test_mpa, "c")))),
  )
  let rule : @ltac.MatchRule[@ltac.GPat, @ltac.GlobTacticExpr] = Pat(
    @list.List([]),
    Term(pat),
    @lib.CAst::make(TacArg(tsub_test_ref(tsub_test_kn(tsub_test_mpa, "r")))),
  )
  let call : @ltac.GlobTacticArg = TacCall(
    @lib.CAst::make(
      (
        ArgArg((None, tsub_test_kn(tsub_test_mpa, "f"))),
        @list.List([tsub_test_ref(tsub_test_kn(tsub_test_mpa, "x"))]),
      ),
    ),
  )
  @lib.CAst::make(
    TacThen(
      @lib.CAst::make(TacArg(tsub_test_ref(tsub_test_kn(tsub_test_mpa, "t")))),
      @lib.CAst::make(
        TacAlias(
          tsub_test_kn(tsub_test_mpa, "alias"),
          @list.List([
            TacGeneric(None, ints),
            TacGeneric(None, tac_arg),
            TacGeneric(None, opt_tac),
            Tacexp(GTacexpr(@lib.CAst::make(TacArg(call)))),
            TacPretype(tsub_test_term()),
            Tacexp(
              GTacexpr(
                @lib.CAst::make(
                  TacMatch(
                    General,
                    @lib.CAst::make(TacId(@list.List([]))),
                    @list.List([rule]),
                  ),
                ),
              ),
            ),
          ]),
        ),
      ),
    ),
  )
}

///|
test "tacsubst: substitution of kernel names" {
  let t = @ltac.subst_tactic(tsub_test_subst(), tsub_test_tactic())
  guard t.v is TacThen(t1, t2) else { fail("TacThen expected") }
  guard t1.v is TacArg(a) else { fail("TacArg expected") }
  assert_eq(tsub_test_ref_mp(a), "TacsubstB")
  guard t2.v is TacAlias(kn, args) else { fail("TacAlias expected") }
  assert_eq(kn.get_modpath().to_string(), "TacsubstB")
  assert_eq(kn.get_label(), "alias")
  guard args
    is More(
      TacGeneric(_, ints),
      tail=More(
        TacGeneric(_, tac_arg),
        tail=More(
          TacGeneric(_, opt_tac),
          tail=More(
            Tacexp(call),
            tail=More(TacPretype(c), tail=More(Tacexp(m), tail=Empty)),
          ),
        ),
      ),
    ) else {
    fail("unexpected alias arguments")
  }
  // Composite generic argument (list of int_or_var): identity on elements
  let ints = @pretyping.Genarg::out_gen(
    @pretyping.Genarg::glbwit(
      @pretyping.Genarg::wit_list(@tactics.wit_int_or_var),
    ),
    ints,
  )
  guard ints is More(ArgArg(1), tail=More(ArgArg(2), tail=Empty)) else {
    fail("unexpected int list")
  }
  // wit_tactic: substituted through the registered substitution
  let inner = @pretyping.Genarg::out_gen(
    @pretyping.Genarg::glbwit(@ltac.wit_tactic),
    tac_arg,
  )
  guard inner.v is TacAlias(ikn, _) else { fail("inner alias expected") }
  assert_eq(ikn.get_modpath().to_string(), "TacsubstB")
  let inner = @pretyping.Genarg::out_gen(
    @pretyping.Genarg::glbwit(@pretyping.Genarg::wit_opt(@ltac.wit_tactic)),
    opt_tac,
  )
  guard inner is Some({ v: TacAlias(ikn, _), .. }) else {
    fail("inner optional alias expected")
  }
  assert_eq(ikn.get_modpath().to_string(), "TacsubstB")
  // TacCall
  guard call.0.v is TacArg(TacCall(cl)) else { fail("TacCall expected") }
  guard cl.v is (ArgArg((_, fkn)), More(x, tail=Empty)) else {
    fail("unexpected call")
  }
  assert_eq(fkn.get_modpath().to_string(), "TacsubstB")
  assert_eq(tsub_test_ref_mp(x), "TacsubstB")
  // Terms
  assert_eq(tsub_test_term_mp(c), "TacsubstB")
  // Match patterns and branches
  guard m.0.v
    is TacMatch(_, _, More(Pat(_, Term((_, pc, pp)), body), tail=Empty)) else {
    fail("TacMatch expected")
  }
  assert_eq(tsub_test_term_mp(pc), "TacsubstB")
  guard pp is PRef(ConstRef(pkn)) else { fail("PRef expected") }
  assert_eq(pkn.get_modpath().to_string(), "TacsubstB")
  guard body.v is TacArg(b) else { fail("TacArg expected") }
  assert_eq(tsub_test_ref_mp(b), "TacsubstB")
}

///|
test "tacsubst: the empty substitution is the identity on names" {
  let t = @ltac.subst_tactic(@kernel.empty_subst, tsub_test_tactic())
  guard t.v is TacThen(t1, t2) else { fail("TacThen expected") }
  guard t1.v is TacArg(a) else { fail("TacArg expected") }
  assert_eq(tsub_test_ref_mp(a), "TacsubstA")
  guard t2.v is TacAlias(kn, _) else { fail("TacAlias expected") }
  assert_eq(kn.get_modpath().to_string(), "TacsubstA")
  // A tactic without names
  let id : @ltac.GlobTacticExpr = @lib.CAst::make(
    TacFail(TacGlobal, ArgArg(2), @list.List([MsgString("x")])),
  )
  let id2 = @ltac.subst_tactic(tsub_test_subst(), id)
  guard id2.v is TacFail(TacGlobal, ArgArg(2), More(MsgString("x"), tail=Empty)) else {
    fail("TacFail expected")
  }
}

///|
test "tacsubst: reduction expressions and bindings" {
  let subst = tsub_test_subst()
  let r : @tactics.GlobRedExpr = Fold(@list.List([tsub_test_term()]))
  guard @ltac.subst_glob_red_expr(subst, r) is Fold(More(c, tail=Empty)) else {
    fail("Fold expected")
  }
  assert_eq(tsub_test_term_mp(c), "TacsubstB")
  let wb : @proofs.WithBindings[@interp.GlobConstrAndExpr] = (
    tsub_test_term(),
    ImplicitBindings(@list.List([tsub_test_term()])),
  )
  let (c, bl) = @ltac.subst_glob_with_bindings(subst, wb)
  assert_eq(tsub_test_term_mp(c), "TacsubstB")
  guard bl is ImplicitBindings(More(b, tail=Empty)) else {
    fail("ImplicitBindings expected")
  }
  assert_eq(tsub_test_term_mp(b), "TacsubstB")
}

///|
/// The substitutions run, in order (see [tsub_test_log_wit]).
let tsub_test_log : Array[String] = []

///|
/// A generic argument whose substitution logs its value.
let tsub_test_log_wit : @pretyping.GenargType[String, String, String] = @pretyping.Genarg::make0(
  "tsub_test_log",
)

///|
let tsub_test_log_registered : Ref[Bool] = Ref(false)

///|
/// A tactic [TacGeneric] of [tsub_test_log_wit] logging [s].
fn tsub_test_log_tac(s : String) -> @ltac.GlobTacticExpr {
  if !tsub_test_log_registered.val {
    tsub_test_log_registered.val = true
    @pretyping.Gensubst::register_subst0(tsub_test_log_wit, (_, s) => {
      tsub_test_log.push(s)
      s
    })
  }
  let arg = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::glbwit(tsub_test_log_wit),
    s,
  )
  @lib.CAst::make(TacArg(TacGeneric(None, arg)))
}

///|
/// The term [ltac:(tsub_test_log_tac(s))].
fn tsub_test_log_term(s : String) -> @ltac.GTrm {
  let g = @pretyping.GenConstr::glb(
    @ltac.wit_ltac_in_term,
    (@sorted_set.SortedSet::empty(), tsub_test_log_tac(s)),
  )
  (@lib.DAst::make(GGenarg(g)), None)
}

///|
fn tsub_test_order(t : @ltac.GlobTacticExprR) -> Array[String] {
  tsub_test_log.clear()
  ignore(@ltac.subst_tactic(tsub_test_subst(), @lib.CAst::make(t)))
  let r = tsub_test_log.copy()
  tsub_test_log.clear()
  r
}

///|
test "tacsubst: sub-terms are substituted in OCaml's evaluation order" {
  let cl : @pretyping.ClauseExpr[@ltac.GNam] = {
    onhyps: None,
    concl_occs: AllOccurrences,
  }
  // constructor arguments right to left
  assert_eq(
    tsub_test_order(
      TacAtom(
        TacAssert(
          false,
          true,
          Some(Some(GTacexpr(tsub_test_log_tac("tac")))),
          None,
          tsub_test_log_term("c"),
        ),
      ),
    ),
    ["c", "tac"],
  )
  assert_eq(
    tsub_test_order(
      TacAtom(
        TacChange(
          true,
          Some(tsub_test_log_term("op")),
          tsub_test_log_term("c"),
          cl,
        ),
      ),
    ),
    ["c", "op"],
  )
  assert_eq(
    tsub_test_order(
      TacAtom(
        TacRewrite(
          false,
          @list.List([
            (true, Precisely(1), (None, (tsub_test_log_term("l"), NoBindings))),
          ]),
          cl,
          Some(GTacexpr(tsub_test_log_tac("by"))),
        ),
      ),
    ),
    ["by", "l"],
  )
  assert_eq(
    tsub_test_order(
      TacAtom(
        TacElim(
          false,
          (None, (tsub_test_log_term("cb"), NoBindings)),
          Some((tsub_test_log_term("cbo"), NoBindings)),
        ),
      ),
    ),
    ["cbo", "cb"],
  )
  // a rule: its hypotheses and pattern (let-bound), then the following
  // rules, then its tactic
  let pat : @ltac.GPat = (
    @sorted_set.SortedSet::empty(),
    tsub_test_log_term("pat"),
    PRef(ConstRef(@kernel.KerPair::make1(tsub_test_kn(tsub_test_mpa, "c")))),
  )
  assert_eq(
    tsub_test_order(
      TacMatchGoal(
        General,
        false,
        @list.List([
          Pat(@list.List([]), Term(pat), tsub_test_log_tac("tc")),
          All(tsub_test_log_tac("all")),
        ]),
      ),
    ),
    ["pat", "all", "tc"],
  )
}
