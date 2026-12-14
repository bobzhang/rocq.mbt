// Port of plugins/ltac/pptactic.ml (+ .mli): pretty-printers for Ltac
// expressions (types, combinators, notation table; the tactic printers and
// the registrations are in pptactic_part2.mbt).
//
// Deviations:
// * Printers raise ([... raise]), as the printers of src/printing do: OCaml
//   printers propagate the exceptions of externalisation, of the name table
//   and of the hooks they call. The list combinators of [@lib.Pp] take
//   non-raising functions; the raising ones of pp_raise.mbt (and the private
//   [pptac_pr_opt], [pptac_pr_arg], [pptac_pr_non_empty_arg]) compute the
//   same documents. The generic public combinators whose stub signature is
//   error-polymorphic ([pr_with_occurrences], [pr_in_clause], ...) are
//   [raise?].
// * Where OCaml evaluates both operands of [++] (or the elements of [::],
//   or the arguments of a function) and both may raise, the right one is
//   computed first, as OCaml does (e.g. the second tactic of [t1; t2] is
//   printed before the first one, the arguments of a tactic notation are
//   printed from the last one).
// * Upstream quirk kept: [Pp.pr_non_empty_arg pr x] computes [pr x] twice
//   when it is not empty ([pptac_pr_non_empty_arg]), so the comments that
//   the first call extracts when beautifying are not printed.
// * [Miscprint.pr_intro_pattern], [pr_or_and_intro_pattern], [pr_bindings]
//   and [pr_bindings_no_with] of src/proofs take non-raising printers; this
//   file uses private raising copies ([pptac_misc_*], same documents, same
//   evaluation order).
// * The extra genarg printers ([raw_extra_genarg_printer], ...) are curried
//   in their environment, evar map, the three printers they receive and the
//   value ([(env) => (sigma) => (prc) => (prlc) => (prtac) => (v) => ..]),
//   as coqpp emits them for ARGUMENT EXTEND (see src/coqpp/lib/gen.mbt); the
//   printers they receive are uncurried ([prc(env, sigma, c)]).
// * [declare_extra_genarg_pprule(_with_level)] on a witness that is not an
//   [ExtraArg] is an uncaught [user_err] at plugin initialisation upstream;
//   it aborts with the same message here (the stub returns [Unit]).
// * [Pptactic.Internal.pr_tacvalue_ref] is [pptactic_pr_tacvalue_ref]; its
//   default ([fun _ _ -> assert false]) aborts.
// * The [prnotation_tab] summary is a [SortedMap] keyed by [KerName] (its
//   order is not observable).
// * [Not_found] (of the notation table, of [pack], or raised by a printer
//   inside [pr_alias_gen]'s [try]) is [@library.NotFound], looked for
//   through [@lib.LocatedError]; [CList.last []] raises
//   [Failure("List.last")].
// * [get_list]/[get_opt] of [pr_any_arg] use [GenericArgument::view]
//   (the printer is only called on raw and globalized arguments, where
//   OCaml's [Rawwit]/[Glbwit] cases apply).
// * [pr_with_occurrences] on [NoOccurrences] ([failwith] upstream) raises
//   [Failure], as [@tactics.pr_with_occurrences] does; the printers of
//   occurrences and clauses therefore raise.

///|
/// ['a grammar_tactic_prod_item_expr]
pub(all) enum GrammarTacticProdItemExpr[A] {
  TacTerm(String)
  TacNonTerm(@lib.Loc?, (A, String?))
}

///|
/// A printer of raw terms given to the raw extra genarg printers.
pub type RawConstrPrinter = (@kernel.Env, @engine.EvarMap, @interp.ConstrExpr) -> @lib.Pp raise

///|
/// A printer of raw tactics given to the raw extra genarg printers.
pub type RawTacticPrinter = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.EntryRelativeLevel,
  RawTacticExpr,
) -> @lib.Pp raise

///|
/// A printer of globalized terms given to the glob extra genarg printers.
pub type GlobConstrPrinter = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.GlobConstrAndExpr,
) -> @lib.Pp raise

///|
/// A printer of globalized tactics given to the glob extra genarg printers.
pub type GlobTacticPrinter = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.EntryRelativeLevel,
  GlobTacticExpr,
) -> @lib.Pp raise

///|
/// A printer of terms given to the extra genarg printers.
pub type ConstrPrinter = (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @lib.Pp raise

///|
/// A printer of tactic values given to the extra genarg printers.
pub type TacValuePrinter = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.EntryRelativeLevel,
  TacValue,
) -> @lib.Pp raise

///|
/// ['a raw_extra_genarg_printer]
pub type RawExtraGenargPrinter[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  RawConstrPrinter,
) -> (RawConstrPrinter) -> (RawTacticPrinter) -> (A) -> @lib.Pp raise

///|
/// ['a glob_extra_genarg_printer]
pub type GlobExtraGenargPrinter[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  GlobConstrPrinter,
) -> (GlobConstrPrinter) -> (GlobTacticPrinter) -> (A) -> @lib.Pp raise

///|
/// ['a extra_genarg_printer]
pub type ExtraGenargPrinter[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  ConstrPrinter,
) -> (ConstrPrinter) -> (TacValuePrinter) -> (A) -> @lib.Pp raise

///|
/// ['a raw_extra_genarg_printer_with_level]
pub type RawExtraGenargPrinterWithLevel[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  RawConstrPrinter,
) -> (RawConstrPrinter) -> (RawTacticPrinter) -> (@interp.EntryRelativeLevel) -> (
  A,
) -> @lib.Pp raise

///|
/// ['a glob_extra_genarg_printer_with_level]
pub type GlobExtraGenargPrinterWithLevel[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  GlobConstrPrinter,
) -> (GlobConstrPrinter) -> (GlobTacticPrinter) -> (@interp.EntryRelativeLevel) -> (
  A,
) -> @lib.Pp raise

///|
/// ['a extra_genarg_printer_with_level]
pub type ExtraGenargPrinterWithLevel[A] = (@kernel.Env) -> (@engine.EvarMap) -> (
  ConstrPrinter,
) -> (ConstrPrinter) -> (TacValuePrinter) -> (@interp.EntryRelativeLevel) -> (A) -> @lib.Pp raise

///|
/// [grammar_terminals]
pub type GrammarTerminals = @list.List[
  GrammarTacticProdItemExpr[@parsing.UserSymbol[@pretyping.ArgTAny]],
]

///|
/// [pp_tactic]
pub(all) struct PpTactic {
  pptac_level : Int32
  pptac_prods : GrammarTerminals
}

// Wrappers of the term printers ----------------------------------------------

///|
/// [pr_constr_expr env sigma c] with the current flags.
fn pptac_pr_constr_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  @printing.pr_constr_expr(flags=@printing.current_flags(), env, sigma, c)
}

///|
/// [pr_lconstr_expr env sigma c] with the current flags.
fn pptac_pr_lconstr_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  @printing.pr_lconstr_expr(flags=@printing.current_flags(), env, sigma, c)
}

///|
/// [pr_constr_pattern_expr env sigma c] with the current flags.
fn pptac_pr_constr_pattern_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  @printing.pr_constr_pattern_expr(
    flags=@printing.current_flags(),
    env,
    sigma,
    c,
  )
}

///|
/// [pr_lconstr_pattern_expr env sigma c] with the current flags.
fn pptac_pr_lconstr_pattern_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  @printing.pr_lconstr_pattern_expr(
    flags=@printing.current_flags(),
    env,
    sigma,
    c,
  )
}

// Tags -------------------------------------------------------------------------

///|
/// [Tag.keyword]
let pptac_tag_keyword_name : String = "tactic.keyword"

///|
/// [Tag.primitive]
let pptac_tag_primitive_name : String = "tactic.primitive"

///|
/// [Tag.string]
let pptac_tag_string_name : String = "tactic.string"

///|
/// [tag_string]
fn pptac_tag_string(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(pptac_tag_string_name, s)
}

///|
/// [keyword x]
fn pptac_keyword(x : String) -> @lib.Pp {
  @lib.tag(pptac_tag_keyword_name, @lib.str(x))
}

///|
/// [primitive x]
fn pptac_primitive(x : String) -> @lib.Pp {
  @lib.tag(pptac_tag_primitive_name, @lib.str(x))
}

///|
/// [pr_global x = Nametab.pr_global_env Id.Set.empty x]
fn pptac_pr_global(x : @kernel.GlobRef) -> @lib.Pp raise {
  @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), x)
}

///|
/// [Name.print]
fn pptac_name_print(n : @kernel.Name) -> @lib.Pp {
  match n {
    Anonymous => @lib.str("_")
    Name(id) => @printing.pr_id(id)
  }
}

// Raising variants of Pp combinators -----------------------------------------

///|
/// [Pp.pr_arg pr x = spc () ++ pr x]
fn[A] pptac_pr_arg(pr : (A) -> @lib.Pp raise?, x : A) -> @lib.Pp raise? {
  let p = pr(x)
  @lib.spc() + p
}

///|
/// [Pp.pr_opt pr x]
fn[A] pptac_pr_opt(pr : (A) -> @lib.Pp raise?, x : A?) -> @lib.Pp raise? {
  match x {
    None => @lib.mt()
    Some(x) => pptac_pr_arg(pr, x)
  }
}

///|
/// [Pp.pr_non_empty_arg pr x]: as upstream, [pr x] is computed a second
/// time when it is not empty (observable through the comments that
/// [pr_with_comments] extracts when beautifying: the second call no longer
/// sees the comments extracted by the first one).
fn[A] pptac_pr_non_empty_arg(
  pr : (A) -> @lib.Pp raise?,
  x : A,
) -> @lib.Pp raise? {
  let pp = pr(x)
  if @lib.ismt(pp) {
    @lib.mt()
  } else {
    @lib.spc() + pr(x)
  }
}

// Raising copies of Miscprint ------------------------------------------------

///|
/// [Miscprint.pr_intro_pattern prc]
fn[A] pptac_misc_pr_intro_pattern(
  prc : (A) -> @lib.Pp raise,
  pat : @lib.CAst[@proofs.IntroPatternExpr[A]],
) -> @lib.Pp raise {
  match pat.v {
    IntroForthcoming(true) => @lib.str("*")
    IntroForthcoming(false) => @lib.str("**")
    IntroNaming(p) => @proofs.pr_intro_pattern_naming(p)
    IntroAction(p) => pptac_misc_pr_intro_pattern_action(prc, p)
  }
}

///|
/// [Miscprint.pr_intro_pattern_action prc]
fn[A] pptac_misc_pr_intro_pattern_action(
  prc : (A) -> @lib.Pp raise,
  p : @proofs.IntroPatternActionExpr[A],
) -> @lib.Pp raise {
  match p {
    IntroWildcard => @lib.str("_")
    IntroOrAndPattern(pll) => pptac_misc_pr_or_and_intro_pattern(prc, pll)
    IntroInjection(pl) => {
      let ppl = prlist_with_sep_r(
        @lib.spc,
        x => pptac_misc_pr_intro_pattern(prc, x),
        pl,
      )
      @lib.str("[=") + @lib.hv(0, ppl) + @lib.str("]")
    }
    IntroApplyOn(c, pat) => {
      let pc = prc(c.v)
      let ppat = pptac_misc_pr_intro_pattern(prc, pat)
      ppat + @lib.str("%") + pc
    }
    IntroRewrite(true) => @lib.str("->")
    IntroRewrite(false) => @lib.str("<-")
  }
}

///|
/// [Miscprint.pr_or_and_intro_pattern prc]
fn[A] pptac_misc_pr_or_and_intro_pattern(
  prc : (A) -> @lib.Pp raise,
  p : @proofs.OrAndIntroPatternExpr[A],
) -> @lib.Pp raise {
  match p {
    IntroAndPattern(pl) => {
      let ppl = prlist_with_sep_r(
        @lib.pr_comma,
        x => pptac_misc_pr_intro_pattern(prc, x),
        pl,
      )
      @lib.str("(") + @lib.hv(0, ppl) + @lib.str(")")
    }
    IntroOrPattern(pll) => {
      let ppll = prlist_with_sep_r(
        @lib.pr_bar,
        pl => {
          prlist_with_sep_r(
            @lib.spc,
            x => pptac_misc_pr_intro_pattern(prc, x),
            pl,
          )
        },
        pll,
      )
      @lib.str("[") + @lib.hv(0, ppll) + @lib.str("]")
    }
  }
}

///|
/// [Miscprint.pr_binding prc]
fn[A] pptac_misc_pr_binding(
  prc : (A) -> @lib.Pp raise,
  b : @lib.CAst[(@proofs.QuantifiedHypothesis, A)],
) -> @lib.Pp raise {
  match b.v {
    (NamedHyp(id), c) => {
      let pc = prc(c)
      @lib.hov(1, @printing.pr_id(id.v) + @lib.str(" :=") + @lib.spc() + pc)
    }
    (AnonHyp(n), c) => {
      let pc = prc(c)
      @lib.hov(1, @lib.int(n) + @lib.str(" :=") + @lib.spc() + pc)
    }
  }
}

///|
/// [Miscprint.pr_bindings prc prlc]
fn[A] pptac_misc_pr_bindings(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  b : @proofs.Bindings[A],
) -> @lib.Pp raise {
  match b {
    ImplicitBindings(l) => {
      let pl = pr_sequence_r(prc, l)
      @lib.brk(1, 1) + @lib.str("with") + @lib.brk(1, 1) + pl
    }
    ExplicitBindings(l) => {
      let pl = pr_sequence_r(
        b => {
          let pb = pptac_misc_pr_binding(prlc, b)
          @lib.str("(") + pb + @lib.str(")")
        },
        l,
      )
      @lib.brk(1, 1) + @lib.str("with") + @lib.brk(1, 1) + pl
    }
    NoBindings => @lib.mt()
  }
}

///|
/// [Miscprint.pr_bindings_no_with prc prlc]
fn[A] pptac_misc_pr_bindings_no_with(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  b : @proofs.Bindings[A],
) -> @lib.Pp raise {
  match b {
    ImplicitBindings(l) => {
      let pl = prlist_with_sep_r(@lib.spc, prc, l)
      @lib.brk(0, 1) + pl
    }
    ExplicitBindings(l) => {
      let pl = prlist_with_sep_r(
        @lib.spc,
        b => {
          let pb = pptac_misc_pr_binding(prlc, b)
          @lib.str("(") + pb + @lib.str(")")
        },
        l,
      )
      @lib.brk(0, 1) + pl
    }
    NoBindings => @lib.mt()
  }
}

// Tactic notations -----------------------------------------------------------

///|
/// [prnotation_tab]
let pptac_prnotation_tab : Ref[@sorted_map.SortedMap[@kernel.KerName, PpTactic]] = @library.Summary::ref_(
  name="pptactic-notation",
  @sorted_map.SortedMap::empty(),
)

///|
/// [declare_notation_tactic_pprule kn pt]
pub fn declare_notation_tactic_pprule(
  kn : @kernel.KerName,
  pt : PpTactic,
) -> Unit {
  pptac_prnotation_tab.val = pptac_prnotation_tab.val.insert(kn, pt)
}

///|
/// [string_of_genarg_arg (ArgumentType arg)]
fn pptac_string_of_genarg_arg(arg : @pretyping.ArgumentType) -> String {
  match arg {
    ListArgType(t) => pptac_string_of_genarg_arg(t) + "_list"
    OptArgType(t) => pptac_string_of_genarg_arg(t) + "_opt"
    // No parsing/printing rule for it
    PairArgType(_, _) => abort("Assert_failure: Pptactic.string_of_genarg_arg")
    ExtraArgType(s) => s.repr()
  }
}

// Values ---------------------------------------------------------------------

///|
/// [pr_value env sigma lev v]
pub fn pr_value(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lev : @interp.EntryRelativeLevel,
  v : @pretyping.Val,
) -> @lib.Pp raise {
  if v.prj(@pretyping.Geninterp::val_typ_list()) is Some(l) {
    pr_sequence_r(x => pr_value(env, sigma, lev, x), l)
  } else if v.prj(@pretyping.Geninterp::val_typ_opt()) is Some(o) {
    pr_opt_no_spc_r(x => pr_value(env, sigma, lev, x), o)
  } else if v.prj(@pretyping.Geninterp::val_typ_pair()) is Some((v1, v2)) {
    let p2 = pr_value(env, sigma, lev, v2)
    let p1 = pr_value(env, sigma, lev, v1)
    @lib.str("(") + p1 + @lib.str(", ") + p2 + @lib.str(")")
  } else {
    match @printing.generic_val_print(v) {
      TopPrinterBasic(pr) => pr()
      TopPrinterNeedsContext(pr) => pr(env, sigma)
      TopPrinterNeedsContextAndLevel({ default_ensure_surrounded, printer, .. }) =>
        printer(env, sigma, default_ensure_surrounded)
    }
  }
}

// Reduction expressions and simple arguments --------------------------------

///|
/// [pr_with_occurrences prvar pr (occs, c)]
pub fn[V, A] pr_with_occurrences(
  prvar : (V) -> @lib.Pp raise,
  pr : (A) -> @lib.Pp raise,
  oc : (@pretyping.OccurrencesGen[V], A),
) -> @lib.Pp raise {
  @tactics.pr_with_occurrences(prvar, pr, pptac_keyword, oc)
}

///|
/// The printers given to [pr_red_expr]: [(pr_constr, pr_lconstr, pr_ref,
/// pr_pattern, pr_occvar, pr_user)].
pub type RedExprPrinters[A, B, C, O, U] = (
  (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  (B) -> @lib.Pp raise,
  (@kernel.Env, @engine.EvarMap, C) -> @lib.Pp raise,
  (O) -> @lib.Pp raise,
  (@kernel.Env, @engine.EvarMap, U) -> @lib.Pp raise,
)

///|
/// [pr_red_expr env sigma printers r]
pub fn[A, B, C, O, U] pr_red_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  printers : RedExprPrinters[A, B, C, O, U],
  r : @tactics.RedExprGen[A, B, C, O, U],
) -> @lib.Pp raise {
  @tactics.pr_red_expr_env(env, sigma, printers, pptac_keyword, r)
}

///|
/// [pr_may_eval env sigma prc prlc pr_ref pr_pattern pr_occvar pr_user c]
pub fn[A, B, C, O, U] pr_may_eval(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  prc : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  prlc : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
  pr_ref : (B) -> @lib.Pp raise,
  pr_pattern : (@kernel.Env, @engine.EvarMap, C) -> @lib.Pp raise,
  pr_occvar : (O) -> @lib.Pp raise,
  pr_user : (@kernel.Env, @engine.EvarMap, U) -> @lib.Pp raise,
  c : MayEval[A, B, C, O, U],
) -> @lib.Pp raise {
  match c {
    ConstrEval(r, c) => {
      let pc = prc(env, sigma, c)
      let pr = pr_red_expr(
        env,
        sigma,
        (prc, prlc, pr_ref, pr_pattern, pr_occvar, pr_user),
        r,
      )
      @lib.hov(
        0,
        pptac_keyword("eval") +
        @lib.brk(1, 1) +
        pr +
        @lib.spc() +
        pptac_keyword("in") +
        @lib.spc() +
        pc,
      )
    }
    ConstrContext(id, c) => {
      let pc = prlc(env, sigma, c)
      @lib.hov(
        0,
        pptac_keyword("context") +
        @lib.spc() +
        @printing.pr_id(id.v) +
        @lib.spc() +
        @lib.str("[ ") +
        pc +
        @lib.str(" ]"),
      )
    }
    ConstrTypeOf(c) => {
      let pc = prc(env, sigma, c)
      @lib.hov(1, pptac_keyword("type of") + @lib.spc() + pc)
    }
    ConstrTerm(c) => prc(env, sigma, c)
  }
}

///|
/// [pr_and_short_name pr (c, sn)]
pub fn[A] pr_and_short_name(
  pr : (A) -> @lib.Pp raise?,
  c : @tactics.AndShortName[A],
) -> @lib.Pp raise? {
  pr(c.0)
}

///|
/// [pr_evaluable_reference] (without environment)
fn pptac_pr_evaluable_reference(r : @pretyping.EvaluableRef) -> @lib.Pp raise {
  match r {
    EvalVarRef(id) => @printing.pr_id(id)
    EvalConstRef(sp) => pptac_pr_global(ConstRef(sp))
    // TODO
    EvalProjectionRef(_) => @lib.str("TODO projection")
  }
}

///|
/// [pr_quantified_hypothesis h]
pub fn pr_quantified_hypothesis(h : @proofs.QuantifiedHypothesis) -> @lib.Pp {
  match h {
    AnonHyp(n) => @lib.int(n)
    NamedHyp(id) => @printing.pr_id(id.v)
  }
}

///|
/// [pr_clear_flag clear_flag pp x]
fn[A] pptac_pr_clear_flag(
  clear_flag : Bool?,
  pp : (A) -> @lib.Pp raise,
  x : A,
) -> @lib.Pp raise {
  match clear_flag {
    Some(false) => @lib.surround(pp(x))
    Some(true) => {
      let p = pp(x)
      @lib.str(">") + p
    }
    None => pp(x)
  }
}

///|
/// [pr_with_bindings prc prlc (c, bl)] (no box, unlike Miscprint's)
fn[A] pptac_pr_with_bindings(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  cbl : @proofs.WithBindings[A],
) -> @lib.Pp raise {
  let (c, bl) = cbl
  let pbl = pptac_misc_pr_bindings(prc, prlc, bl)
  let pc = prc(c)
  pc + pbl
}

///|
/// [pr_with_bindings_arg prc prlc (clear_flag, c)]
fn[A] pptac_pr_with_bindings_arg(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  arg : WithBindingsArg[A],
) -> @lib.Pp raise {
  let (clear_flag, c) = arg
  pptac_pr_clear_flag(clear_flag, x => pptac_pr_with_bindings(prc, prlc, x), c)
}

///|
/// [pr_with_constr prc c]
fn[A] pptac_pr_with_constr(prc : (A) -> @lib.Pp raise, c : A?) -> @lib.Pp raise {
  match c {
    None => @lib.mt()
    Some(c) => {
      let pc = prc(c)
      @lib.spc() + @lib.hov(1, pptac_keyword("with") + @lib.spc() + pc)
    }
  }
}

///|
/// [pr_message_token prid t]
fn[N] pptac_pr_message_token(
  prid : (N) -> @lib.Pp raise,
  t : MessageToken[N],
) -> @lib.Pp raise {
  match t {
    MsgString(s) => pptac_tag_string(@lib.qs(s))
    MsgInt(n) => @lib.int(n)
    MsgIdent(id) => prid(id)
  }
}

///|
/// [pr_fresh_ids]
fn pptac_pr_fresh_ids(l : @list.List[@pretyping.OrVar[String]]) -> @lib.Pp {
  @lib.prlist(
    s => @lib.spc() + @printing.pr_or_var(s => pptac_tag_string(@lib.qs(s)), s),
    l,
  )
}

///|
/// [with_evars ev s]
fn pptac_with_evars(ev : Bool, s : String) -> String {
  if ev {
    "e" + s
  } else {
    s
  }
}

// Tactic notations and ML tactics ---------------------------------------------

///|
/// [tacarg_using_rule_token pr_gen l]: OCaml evaluates the tail of [::]
/// first, so the arguments are printed from the last one.
fn[A] pptac_tacarg_using_rule_token(
  pr_gen : (@parsing.UserSymbol[@pretyping.ArgTAny], A) -> @lib.Pp raise,
  l : Array[
    GrammarTacticProdItemExpr[(@parsing.UserSymbol[@pretyping.ArgTAny], A)],
  ],
  start : Int32,
) -> Array[@lib.Pp] raise {
  let n = l.length() - start
  let res : Array[@lib.Pp] = Array::make(n, @lib.mt())
  for i = l.length() - 1; i >= start; i = i - 1 {
    res[i - start] = match l[i] {
      TacTerm(s) => pptac_keyword(s)
      TacNonTerm(_, ((symb, arg), _)) => pr_gen(symb, arg)
    }
  }
  res
}

///|
/// [pr_tacarg_using_rule pr_gen l]
fn[A] pptac_pr_tacarg_using_rule(
  pr_gen : (@parsing.UserSymbol[@pretyping.ArgTAny], A) -> @lib.Pp raise,
  l : @list.List[
    GrammarTacticProdItemExpr[(@parsing.UserSymbol[@pretyping.ArgTAny], A)],
  ],
) -> @lib.Pp raise {
  let arr = l.to_array()
  let l = match l {
    More(TacTerm(s), tail=_) => {
      // First terminal token should be considered as the name of the tactic,
      // so we tag it differently than the other terminal tokens.
      let rest = pptac_tacarg_using_rule_token(pr_gen, arr, 1)
      let res = [pptac_primitive(s)]
      res.append(rest)
      res
    }
    _ => pptac_tacarg_using_rule_token(pr_gen, arr, 0)
  }
  @lib.pr_sequence(x => x, @list.List(l))
}

///|
/// [pr_extend_gen pr_gen _ ml l]
fn[A] pptac_pr_extend_gen(
  pr_gen : (A) -> @lib.Pp raise,
  _lev : Int32,
  ml : MlTacticEntry,
  l : @list.List[A],
) -> @lib.Pp raise {
  let s = ml.mltac_name
  let name = @lib.str(s.mltac_plugin) +
    @lib.str("::") +
    @lib.str(s.mltac_tactic) +
    @lib.str("@") +
    @lib.int(ml.mltac_index)
  let args = match l {
    Empty => @lib.mt()
    _ => {
      let p = pr_sequence_r(pr_gen, l)
      @lib.spc() + p
    }
  }
  @lib.str("<") + name + @lib.str(">") + args
}

///|
/// [pr_user_symbol]
fn pptac_pr_user_symbol(s : @parsing.UserSymbol[@pretyping.ArgTAny]) -> String {
  match s {
    Ulist1(tkn) => "ne_" + pptac_pr_user_symbol(tkn) + "_list"
    Ulist1sep(tkn, _) => "ne_" + pptac_pr_user_symbol(tkn) + "_list"
    Ulist0(tkn) => pptac_pr_user_symbol(tkn) + "_list"
    Ulist0sep(tkn, _) => pptac_pr_user_symbol(tkn) + "_list"
    Uopt(tkn) => pptac_pr_user_symbol(tkn) + "_opt"
    Uentry(tag) => tag.repr()
    Uentryl(_, lvl) => "tactic" + lvl.to_string()
  }
}

///|
/// [pr_alias_key key]
pub fn pr_alias_key(key : @kernel.KerName) -> @lib.Pp raise {
  match pptac_prnotation_tab.val.get(key) {
    Some(pp) => {
      let pr = (
        t : GrammarTacticProdItemExpr[@parsing.UserSymbol[@pretyping.ArgTAny]],
      ) => {
        match t {
          TacTerm(s) => pptac_primitive(s)
          TacNonTerm(_, (symb, _)) =>
            @lib.str("(" + pptac_pr_user_symbol(symb) + ")")
        }
      }
      @lib.pr_sequence(pr, pp.pptac_prods)
    }
    None =>
      // FIXME: This key, moreover printed with a low-level printer,
      // has no meaning user-side
      key.print()
  }
}

///|
/// [is_genarg tag wit]
fn pptac_is_genarg(
  tag : @pretyping.ArgTAny,
  wit : @pretyping.ArgumentType,
) -> Bool {
  @pretyping.Genarg::argument_type_eq(ExtraArgType(tag), wit)
}

///|
/// [pack prods args] of [pr_alias_gen]: raises [Not_found] when the
/// arguments do not match the productions.
fn[A] pptac_pack(
  prods : @list.List[
    GrammarTacticProdItemExpr[@parsing.UserSymbol[@pretyping.ArgTAny]],
  ],
  args : @list.List[A],
) -> @list.List[
  GrammarTacticProdItemExpr[(@parsing.UserSymbol[@pretyping.ArgTAny], A)],
] raise @library.NotFound {
  match (prods, args) {
    (Empty, Empty) => @list.List([])
    (More(TacTerm(s), tail=prods), args) =>
      pptac_pack(prods, args).prepend(TacTerm(s))
    (More(TacNonTerm(_, (_, None)), tail=prods), args) =>
      pptac_pack(prods, args)
    (
      More(TacNonTerm(loc, (symb, Some(_) as ido)), tail=prods),
      More(arg, tail=args),
    ) => pptac_pack(prods, args).prepend(TacNonTerm(loc, ((symb, arg), ido)))
    _ => raise @library.NotFound
  }
}

///|
/// [pr_alias_gen pr_gen lev key l]
fn[A] pptac_pr_alias_gen(
  pr_gen : (@parsing.UserSymbol[@pretyping.ArgTAny], A) -> @lib.Pp raise,
  lev : Int32,
  key : @kernel.KerName,
  l : @list.List[A],
) -> @lib.Pp raise {
  let body = fn() -> @lib.Pp raise {
    let pp = match pptac_prnotation_tab.val.get(key) {
      Some(pp) => pp
      None => raise @library.NotFound
    }
    let prods = pptac_pack(pp.pptac_prods, l)
    let p = pptac_pr_tacarg_using_rule(pr_gen, prods)
    let last_lev = {
      let is_tactic_arg = (e : @pretyping.ArgTAny) => {
        pptac_is_genarg(e, wit_tactic.argument_type())
      }
      let last = match prods.last() {
        Some(x) => x
        None => raise Failure("List.last")
      }
      match last {
        TacNonTerm(_, ((Uentry(e), _), _)) if is_tactic_arg(e) => 5
        TacNonTerm(_, ((Uentryl(e, lev), _), _)) if is_tactic_arg(e) => lev
        _ => 0 // XXX handle tactic_list or some such thing?
      }
    }
    let max_lev = if last_lev >= pp.pptac_level {
      last_lev
    } else {
      pp.pptac_level
    }
    if max_lev > lev {
      @lib.surround(p)
    } else {
      @lib.hov(2, p)
    }
  }
  body() catch {
    e if @lib.Loc::strip(e) is @library.NotFound => {
      let pr = (_ : A) => @lib.str("_")
      key.print() +
      @lib.spc() +
      @lib.pr_sequence(pr, l) +
      @lib.str(" (* Generic printer *)")
    }
    e => raise e
  }
}

///|
/// [pr_farg prtac arg]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_farg(
  prtac : (
    @interp.EntryRelativeLevel,
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  ) -> @lib.Pp raise,
  arg : GenTacticArg[T, D, P, RP, C, R, N, O, X, L],
) -> @lib.Pp raise {
  prtac(LevelSome, @lib.CAst::make(TacArg(arg)))
}

///|
/// [pr_any_arg prtac symb arg]
fn[L] pptac_pr_any_arg(
  prtac : (@interp.EntryRelativeLevel, @pretyping.GenericArgument[L]) -> @lib.Pp raise,
  symb : @parsing.UserSymbol[@pretyping.ArgTAny],
  arg : @pretyping.GenericArgument[L],
) -> @lib.Pp raise {
  let ltac_quote = () => {
    let p = prtac(LevelSome, arg)
    @lib.str("ltac:(") + p + @lib.str(")")
  }
  match symb {
    Uentry(tag) if pptac_is_genarg(tag, @pretyping.Genarg::genarg_tag(arg)) =>
      prtac(LevelSome, arg)
    Ulist1(s) | Ulist0(s) =>
      match arg.view() {
        GAList(_, l) => pr_sequence_r(x => pptac_pr_any_arg(prtac, s, x), l)
        _ => ltac_quote()
      }
    Ulist1sep(s, sep) | Ulist0sep(s, sep) =>
      match arg.view() {
        GAList(_, l) =>
          prlist_with_sep_r(
            () => @lib.str(sep),
            x => pptac_pr_any_arg(prtac, s, x),
            l,
          )
        _ => ltac_quote()
      }
    Uopt(s) =>
      match arg.view() {
        GAOpt(_, l) => pptac_pr_opt(x => pptac_pr_any_arg(prtac, s, x), l)
        _ => ltac_quote()
      }
    Uentry(_) | Uentryl(_, _) => ltac_quote()
  }
}

///|
/// [pr_targ prtac symb arg]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_targ(
  prtac : (
    @interp.EntryRelativeLevel,
    GenTacticArg[T, D, P, RP, C, R, N, O, X, L],
  ) -> @lib.Pp raise,
  symb : @parsing.UserSymbol[@pretyping.ArgTAny],
  arg : GenTacticArg[T, D, P, RP, C, R, N, O, X, L],
) -> @lib.Pp raise {
  match symb {
    Uentry(tag) if pptac_is_genarg(tag, wit_tactic.argument_type()) =>
      prtac(LevelSome, arg)
    Uentryl(_, l) => prtac(LevelLe(l), arg)
    _ =>
      match arg {
        TacGeneric(isquot, arg) => {
          let pr = (
            l : @interp.EntryRelativeLevel,
            arg : @pretyping.GenericArgument[L],
          ) => prtac(l, TacGeneric(isquot, arg))
          pptac_pr_any_arg(pr, symb, arg)
        }
        _ => {
          let p = prtac(LevelSome, arg)
          @lib.str("ltac:(") + p + @lib.str(")")
        }
      }
  }
}

///|
/// [pr_raw_extend_rec prtac] / [pr_glob_extend_rec prtac]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_extend_rec(
  prtac : (
    @interp.EntryRelativeLevel,
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  ) -> @lib.Pp raise,
  lev : Int32,
  ml : MlTacticEntry,
  args : @list.List[GenTacticArg[T, D, P, RP, C, R, N, O, X, L]],
) -> @lib.Pp raise {
  pptac_pr_extend_gen(arg => pptac_pr_farg(prtac, arg), lev, ml, args)
}

///|
/// [pr_raw_alias prtac] / [pr_glob_alias prtac]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_alias_rec(
  prtac : (
    @interp.EntryRelativeLevel,
    GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  ) -> @lib.Pp raise,
  lev : Int32,
  key : @kernel.KerName,
  args : @list.List[GenTacticArg[T, D, P, RP, C, R, N, O, X, L]],
) -> @lib.Pp raise {
  let prtac_arg = (
    l : @interp.EntryRelativeLevel,
    a : GenTacticArg[T, D, P, RP, C, R, N, O, X, L],
  ) => prtac(l, @lib.CAst::make(TacArg(a)))
  pptac_pr_alias_gen(
    (symb, arg) => pptac_pr_targ(prtac_arg, symb, arg),
    lev,
    key,
    args,
  )
}

// The tactic printer: combinators -----------------------------------------------

///|
/// [strip_prod_binders_expr n ty]
fn pptac_strip_prod_binders_expr(
  n : Int32,
  ty : @interp.ConstrExpr,
) -> (
  @list.List[(@list.List[@lib.CAst[@kernel.Name]], @interp.ConstrExpr)],
  @interp.ConstrExpr,
) raise {
  pptac_strip_ty_expr(@list.List([]), n, ty)
}

///|
fn pptac_strip_ty_expr(
  acc : @list.List[(@list.List[@lib.CAst[@kernel.Name]], @interp.ConstrExpr)],
  n : Int32,
  ty : @interp.ConstrExpr,
) -> (
  @list.List[(@list.List[@lib.CAst[@kernel.Name]], @interp.ConstrExpr)],
  @interp.ConstrExpr,
) raise {
  match ty.v {
    CProdN(bll, a) => {
      let res = []
      for b in bll {
        match b {
          CLocalAssum(nal, _, _, t) => res.push((nal, t))
          _ =>
            @lib.user_err(
              @lib.str("Cannot translate fix tactic: not only products"),
            )
        }
      }
      let bll = @list.List(res)
      let nb = bll.fold(init=0, (i, b) => i + b.0.length())
      if nb >= n {
        (bll.concat(acc).rev(), a)
      } else {
        pptac_strip_ty_expr(bll.concat(acc), n - nb, a)
      }
    }
    _ =>
      @lib.user_err(
        @lib.str("Cannot translate fix tactic: not enough products"),
      )
  }
}

///|
/// [pr_ltac_or_var pr]
fn[A] pptac_pr_ltac_or_var(
  pr : (A) -> @lib.Pp raise,
  x : @pretyping.OrVar[A],
) -> @lib.Pp raise {
  match x {
    ArgArg(x) => pr(x)
    ArgVar(id) => @printing.pr_with_comments(loc?=id.loc, @printing.pr_id(id.v))
  }
}

///|
/// [pr_ltac_constant kn]
pub fn pr_ltac_constant(kn : @kernel.KerName) -> @lib.Pp raise {
  if @lib.in_debugger.val {
    kn.print()
  } else {
    @printing.pr_qualid(shortest_qualid_of_tactic(kn)) catch {
      e if @lib.Loc::strip(e) is @library.NotFound =>
        // local tactic not accessible anymore
        @lib.str("<") + kn.print() + @lib.str(">")
      e => raise e
    }
  }
}

///|
/// [pr_evaluable_reference_env env r]
pub fn pr_evaluable_reference_env(
  env : @kernel.Env,
  r : @pretyping.EvaluableRef,
) -> @lib.Pp raise {
  match r {
    EvalVarRef(id) => @printing.pr_id(id)
    EvalConstRef(sp) => @engine.pr_global_env(env, ConstRef(sp))
    // TODO
    EvalProjectionRef(_) => @lib.str("TODO projection")
  }
}

///|
/// [pr_as_disjunctive_ipat prc ipatl]
fn[D] pptac_pr_as_disjunctive_ipat(
  prc : (D) -> @lib.Pp raise,
  ipatl : @pretyping.OrVar[@lib.CAst[@proofs.OrAndIntroPatternExpr[D]]],
) -> @lib.Pp raise {
  let p = @printing.pr_or_var(
    (p : @lib.CAst[@proofs.OrAndIntroPatternExpr[D]]) => {
      pptac_misc_pr_or_and_intro_pattern(prc, p.v)
    },
    ipatl,
  )
  pptac_keyword("as") + @lib.spc() + p
}

///|
/// [pr_eqn_ipat ipat]
fn pptac_pr_eqn_ipat(
  ipat : @lib.CAst[@engine.IntroPatternNamingExpr],
) -> @lib.Pp {
  pptac_keyword("eqn:") + @proofs.pr_intro_pattern_naming(ipat.v)
}

///|
/// [pr_with_induction_names prc (eqpat, ipat)]
fn[D] pptac_pr_with_induction_names(
  prc : (D) -> @lib.Pp raise,
  names : (
    @lib.CAst[@engine.IntroPatternNamingExpr]?,
    @pretyping.OrVar[@lib.CAst[@proofs.OrAndIntroPatternExpr[D]]]?,
  ),
) -> @lib.Pp raise {
  match names {
    (None, None) => @lib.mt()
    (Some(eqpat), None) => @lib.hov(1, pptac_pr_eqn_ipat(eqpat))
    (None, Some(ipat)) => @lib.hov(1, pptac_pr_as_disjunctive_ipat(prc, ipat))
    (Some(eqpat), Some(ipat)) => {
      let peq = pptac_pr_eqn_ipat(eqpat)
      let pas = pptac_pr_as_disjunctive_ipat(prc, ipat)
      @lib.hov(1, pas + @lib.spc() + peq)
    }
  }
}

///|
/// [pr_as_intro_pattern prc ipat]
fn[D] pptac_pr_as_intro_pattern(
  prc : (D) -> @lib.Pp raise,
  ipat : @lib.CAst[@proofs.IntroPatternExpr[D]],
) -> @lib.Pp raise {
  let p = pptac_misc_pr_intro_pattern(prc, ipat)
  @lib.spc() + @lib.hov(1, pptac_keyword("as") + @lib.spc() + p)
}

///|
/// [pr_with_inversion_names prc ipat]
fn[D] pptac_pr_with_inversion_names(
  prc : (D) -> @lib.Pp raise,
  ipat : @pretyping.OrVar[@lib.CAst[@proofs.OrAndIntroPatternExpr[D]]]?,
) -> @lib.Pp raise {
  match ipat {
    None => @lib.mt()
    Some(ipat) => pptac_pr_as_disjunctive_ipat(prc, ipat)
  }
}

///|
/// [pr_as_ipat prc ipat]
fn[D] pptac_pr_as_ipat(
  prc : (D) -> @lib.Pp raise,
  ipat : @lib.CAst[@proofs.IntroPatternExpr[D]]?,
) -> @lib.Pp raise {
  match ipat {
    None => @lib.mt()
    Some(ipat) => pptac_pr_as_intro_pattern(prc, ipat)
  }
}

///|
/// [pr_as_name na]
fn pptac_pr_as_name(na : @kernel.Name) -> @lib.Pp {
  match na {
    Anonymous => @lib.mt()
    Name(id) =>
      @lib.spc() +
      pptac_keyword("as") +
      @lib.spc() +
      @printing.pr_lident(@lib.CAst::make(id))
  }
}

///|
/// [pr_pose_as_style prc na c]
fn[A] pptac_pr_pose_as_style(
  prc : (A) -> @lib.Pp raise,
  na : @kernel.Name,
  c : A,
) -> @lib.Pp raise {
  let pc = prc(c)
  @lib.spc() + pc + pptac_pr_as_name(na)
}

///|
/// [pr_pose prc prlc na c]
fn[A] pptac_pr_pose(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  na : @kernel.Name,
  c : A,
) -> @lib.Pp raise {
  match na {
    Anonymous => {
      let pc = prc(c)
      @lib.spc() + pc
    }
    Name(id) => {
      let pc = prlc(c)
      @lib.spc() +
      @lib.surround(@printing.pr_id(id) + @lib.str(" :=") + @lib.spc() + pc)
    }
  }
}

///|
/// [pr_assertion prc prdc _prlc ipat c]
fn[A, D] pptac_pr_assertion(
  prc : (A) -> @lib.Pp raise,
  prdc : (D) -> @lib.Pp raise,
  _prlc : (A) -> @lib.Pp raise,
  ipat : @lib.CAst[@proofs.IntroPatternExpr[D]]?,
  c : A,
) -> @lib.Pp raise {
  // Use this "optimisation" or use only the general case ?
  // | IntroIdentifier id ->
  // spc() ++ surround (pr_intro_pattern ipat ++ str " :" ++ spc() ++ prlc c)
  let pi = pptac_pr_as_ipat(prdc, ipat)
  let pc = prc(c)
  @lib.spc() + pc + pi
}

///|
/// [pr_assumption prc prdc prlc ipat c]
fn[A, D] pptac_pr_assumption(
  prc : (A) -> @lib.Pp raise,
  prdc : (D) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  ipat : @lib.CAst[@proofs.IntroPatternExpr[D]]?,
  c : A,
) -> @lib.Pp raise {
  match ipat {
    // Use this "optimisation" or use only the general case ?
    // it seems that this "optimisation" is somehow more natural
    Some({ v: IntroNaming(IntroIdentifier(id)), .. }) => {
      let pc = prlc(c)
      @lib.spc() +
      @lib.surround(@printing.pr_id(id) + @lib.str(" :") + @lib.spc() + pc)
    }
    ipat => {
      let pi = pptac_pr_as_ipat(prdc, ipat)
      let pc = prc(c)
      @lib.spc() + pc + pi
    }
  }
}

///|
/// [pr_by_tactic prt tac]
fn[X] pptac_pr_by_tactic(prt : (X) -> @lib.Pp raise, tac : X?) -> @lib.Pp raise {
  match tac {
    Some(tac) => {
      let p = prt(tac)
      pptac_keyword("by") + @lib.spc() + p
    }
    None => @lib.mt()
  }
}

///|
/// [pr_with_occurrences (pr_or_var int) (fun x -> x) (occs, p)]: the
/// occurrences of a clause around an already printed document.
fn pptac_pr_occs_around(
  occs : @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]],
  p : @lib.Pp,
) -> @lib.Pp raise {
  @tactics.pr_with_occurrences(
    x => @printing.pr_or_var(@lib.int, x),
    (x : @lib.Pp) => x,
    pptac_keyword,
    (occs, p),
  )
}

///|
/// [pr_hyp_location pr_id]: [Ppred.pr_with_occurrences] prints the
/// occurrences before the hypothesis (observable through the comments that
/// [pr_lident] extracts, for occurrence variables and located hypotheses,
/// when beautifying).
fn[A] pptac_pr_hyp_location(
  pr_id : (A) -> @lib.Pp raise,
  h : (
    (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], A),
    @pretyping.HypLocationFlag,
  ),
) -> @lib.Pp raise {
  let (occs, flag) = h
  let prvar : (@pretyping.OrVar[Int32]) -> @lib.Pp raise = x => {
    @printing.pr_or_var(@lib.int, x)
  }
  match flag {
    InHyp => pr_with_occurrences(prvar, pr_id, occs)
    InHypTypeOnly =>
      pr_with_occurrences(
        prvar,
        id => {
          let p = pr_id(id)
          @lib.str("(") +
          pptac_keyword("type of") +
          @lib.spc() +
          p +
          @lib.str(")")
        },
        occs,
      )
    InHypValueOnly =>
      pr_with_occurrences(
        prvar,
        id => {
          let p = pr_id(id)
          @lib.str("(") +
          pptac_keyword("value of") +
          @lib.spc() +
          p +
          @lib.str(")")
        },
        occs,
      )
  }
}

///|
/// [pr_in pp]
fn pptac_pr_in(pp : @lib.Pp) -> @lib.Pp {
  @lib.hov(0, pptac_keyword("in") + pp)
}

///|
/// [pr_simple_hyp_clause pr_id l]
fn[A] pptac_pr_simple_hyp_clause(
  pr_id : (A) -> @lib.Pp raise,
  l : @list.List[A],
) -> @lib.Pp raise {
  match l {
    Empty => @lib.mt()
    l => {
      let p = prlist_with_sep_r(@lib.spc, pr_id, l)
      pptac_pr_in(@lib.spc() + p)
    }
  }
}

///|
/// [pr_in_hyp_as prc pr_id l]
fn[D, N] pptac_pr_in_hyp_as(
  prc : (D) -> @lib.Pp raise,
  pr_id : (N) -> @lib.Pp raise,
  l : @list.List[(N, @lib.CAst[@proofs.IntroPatternExpr[D]]?)],
) -> @lib.Pp raise {
  match l {
    Empty => @lib.mt()
    l => {
      let p = prlist_with_sep_r(
        @lib.pr_comma,
        x => {
          let (id, ipat) = x
          let pi = pptac_pr_as_ipat(prc, ipat)
          let pid = pr_id(id)
          pid + pi
        },
        l,
      )
      pptac_pr_in(@lib.spc() + p)
    }
  }
}

///|
/// [prlist_with_sep sep (pr_hyp_location pr_id) l] (with [spc ()] before
/// each element if [spc_before]); written with a loop because the element
/// printer is error-polymorphic.
fn[A] pptac_pr_hyp_locations(
  sep : String,
  spc_before : Bool,
  pr_id : (A) -> @lib.Pp raise,
  l : @list.List[
    (
      (@pretyping.OccurrencesGen[@pretyping.OrVar[Int32]], A),
      @pretyping.HypLocationFlag,
    ),
  ],
) -> @lib.Pp raise {
  let res = []
  for h in l {
    let p = pptac_pr_hyp_location(pr_id, h)
    res.push(if spc_before { @lib.spc() + p } else { p })
  }
  @lib.prlist_with_sep(() => @lib.str(sep), x => x, @list.List(res))
}

///|
/// [pr_in_clause pr cl]
pub fn[A] pr_in_clause(
  pr : (A) -> @lib.Pp raise,
  cl : @pretyping.ClauseExpr[A],
) -> @lib.Pp raise {
  match cl {
    { onhyps: None, concl_occs: NoOccurrences, } => @lib.str("* |-")
    { onhyps: None, concl_occs: occs, } =>
      pptac_pr_occs_around(occs, @lib.str("*"))
    { onhyps: Some(l), concl_occs: NoOccurrences, } =>
      pptac_pr_hyp_locations(", ", false, pr, l)
    { onhyps: Some(l), concl_occs: occs, } => {
      let pr_occs = pptac_pr_occs_around(occs, @lib.str(" |- *"))
      let pl = pptac_pr_hyp_locations(", ", false, pr, l)
      pl + pr_occs
    }
  }
}

///|
/// [pr_clauses default pr cl]: [Some true] = default is concl; [Some
/// false] = default is all; [None] = no default.
pub fn[A] pr_clauses(
  default : Bool?,
  pr : (A) -> @lib.Pp raise,
  cl : @pretyping.ClauseExpr[A],
) -> @lib.Pp raise {
  match cl {
    { onhyps: Some(Empty), concl_occs: occs, } if default is Some(true) =>
      pptac_pr_occs_around(occs, @lib.mt())
    { onhyps: None, concl_occs: AllOccurrences, } if default is Some(false) =>
      @lib.mt()
    { onhyps: None, concl_occs: NoOccurrences, } =>
      pptac_pr_in(@lib.str(" * |-"))
    { onhyps: None, concl_occs: occs, } =>
      pptac_pr_in(pptac_pr_occs_around(occs, @lib.str(" *")))
    { onhyps: Some(l), concl_occs: occs, } => {
      let pr_occs = match occs {
        NoOccurrences => @lib.mt()
        _ => pptac_pr_occs_around(occs, @lib.str(" |- *"))
      }
      let pl = pptac_pr_hyp_locations(",", true, pr, l)
      pptac_pr_in(pl + pr_occs)
    }
  }
}

// When the [ssreflect.SsrSynax] module is imported, ssreflect operates in
// reduced compatibility mode. During printing, we try to account for this
// when this module is imported.

///|
let pptac_ssr_rewrite_loaded : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  stage=Synterp,
  key=["SSRRewriteLoaded"],
  value=false,
) catch {
  e =>
    abort(
      "Pptactic: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [ssr_rewrite_loaded ()]
pub fn ssr_rewrite_loaded() -> Bool {
  (pptac_ssr_rewrite_loaded.get)()
}

///|
/// [pr_orient b]
fn pptac_pr_orient(b : Bool) -> @lib.Pp {
  if b {
    if ssr_rewrite_loaded() {
      @lib.str("-> ")
    } else {
      @lib.mt()
    }
  } else {
    @lib.str("<- ")
  }
}

///|
/// [pr_multi]
fn pptac_pr_multi(m : @tactics.Multi) -> @lib.Pp {
  match m {
    Precisely(1) => @lib.mt()
    Precisely(n) => @lib.int(n) + @lib.str("!")
    UpTo(n) => @lib.int(n) + @lib.str("?")
    RepeatStar => @lib.str("?")
    RepeatPlus => @lib.str("!")
  }
}

///|
/// [pr_core_destruction_arg prc prlc]
fn[A] pptac_pr_core_destruction_arg(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  d : @tactics.CoreDestructionArg[@proofs.WithBindings[A]],
) -> @lib.Pp raise {
  match d {
    ElimOnConstr(c) => pptac_pr_with_bindings(prc, prlc, c)
    ElimOnIdent(id) =>
      @printing.pr_with_comments(loc?=id.loc, @printing.pr_id(id.v))
    ElimOnAnonHyp(n) => @lib.int(n)
  }
}

///|
/// [pr_destruction_arg prc prlc (clear_flag, h)]
fn[A] pptac_pr_destruction_arg(
  prc : (A) -> @lib.Pp raise,
  prlc : (A) -> @lib.Pp raise,
  d : @tactics.DestructionArg[@proofs.WithBindings[A]],
) -> @lib.Pp raise {
  let (clear_flag, h) = d
  pptac_pr_clear_flag(
    clear_flag,
    x => pptac_pr_core_destruction_arg(prc, prlc, x),
    h,
  )
}

///|
/// [pr_inversion_kind]
fn pptac_pr_inversion_kind(k : @tactics.InversionKind) -> @lib.Pp {
  match k {
    SimpleInversion => pptac_primitive("simple inversion")
    FullInversion => pptac_primitive("inversion")
    FullInversionClear => pptac_primitive("inversion_clear")
  }
}

///|
/// [pr_goal_selector ~toplevel s]
pub fn pr_goal_selector(toplevel~ : Bool, s : @proofs.GoalSelect) -> @lib.Pp {
  (if toplevel { @lib.mt() } else { @lib.str("only ") }) +
  @proofs.pr_goal_selector(s) +
  @lib.str(":")
}

///|
/// [pr_lazy]
fn pptac_pr_lazy(lz : LazyFlag) -> @lib.Pp {
  match lz {
    General => pptac_keyword("multi")
    Select => pptac_keyword("lazy")
    Once => @lib.mt()
  }
}

///|
/// [pr_match_pattern pr p]
pub fn[A] pr_match_pattern(
  pr : (A) -> @lib.Pp raise?,
  p : MatchPattern[A],
) -> @lib.Pp raise? {
  match p {
    Term(a) => pr(a)
    Subterm(None, a) => {
      let pa = pr(a)
      pptac_keyword("context") + @lib.str(" [ ") + pa + @lib.str(" ]")
    }
    Subterm(Some(id), a) => {
      let pa = pr(a)
      pptac_keyword("context") +
      @lib.spc() +
      @printing.pr_id(id) +
      @lib.str("[ ") +
      pa +
      @lib.str(" ]")
    }
  }
}

///|
/// [pr_match_hyps pr_pat]
fn[A] pptac_pr_match_hyps(
  pr_pat : (A) -> @lib.Pp raise?,
  h : MatchContextHyps[A],
) -> @lib.Pp raise? {
  match h {
    Hyp(nal, mp) => {
      let pmp = pr_match_pattern(pr_pat, mp)
      @printing.pr_lname(nal) + @lib.str(":") + pmp
    }
    Def(nal, Term(_) as mv, Term(_) as mp) => {
      let pmp = pr_match_pattern(pr_pat, mp)
      let pmv = pr_match_pattern(pr_pat, mv)
      @printing.pr_lname(nal) + @lib.str(":=") + pmv + @lib.str(":") + pmp
    }
    Def(nal, mv, mp) => {
      let pmp = pr_match_pattern(pr_pat, mp)
      let pmv = pr_match_pattern(pr_pat, mv)
      @printing.pr_lname(nal) +
      @lib.str(":=") +
      @lib.str("[ ") +
      pmv +
      @lib.str(" ]") +
      @lib.str(":") +
      pmp
    }
  }
}

///|
/// [pr_match_rule m pr pr_pat r]
pub fn[A, B] pr_match_rule(
  m : Bool,
  pr : (A) -> @lib.Pp raise?,
  pr_pat : (B) -> @lib.Pp raise?,
  r : MatchRule[B, A],
) -> @lib.Pp raise? {
  match r {
    Pat(Empty, mp, t) if m => {
      let pt = pr(t)
      let pmp = pr_match_pattern(pr_pat, mp)
      pmp + @lib.spc() + @lib.str("=>") + @lib.brk(1, 4) + pt
    }
    Pat(rl, mp, t) => {
      let pt = pr(t)
      let pmp = pr_match_pattern(pr_pat, mp)
      let inner = @lib.hov(
        0,
        @lib.str("|-") +
        @lib.spc() +
        pmp +
        @lib.spc() +
        @lib.str("=>") +
        @lib.brk(1, 4) +
        pt,
      )
      let sep = if !rl.is_empty() { @lib.spc() } else { @lib.mt() }
      let phyps = []
      for h in rl {
        phyps.push(pptac_pr_match_hyps(pr_pat, h))
      }
      let prl = @lib.prlist_with_sep(@lib.pr_comma, x => x, @list.List(phyps))
      @lib.hov(0, @lib.hv(0, prl) + sep + inner)
    }
    All(t) => {
      let pt = pr(t)
      @lib.str("_") + @lib.spc() + @lib.str("=>") + @lib.brk(1, 4) + pt
    }
  }
}

///|
/// [pr_funvar n]
fn pptac_pr_funvar(n : @kernel.Name) -> @lib.Pp {
  @lib.spc() + pptac_name_print(n)
}

///|
/// [pr_seq_body pr tl]
fn[A] pptac_pr_seq_body(
  pr : (A) -> @lib.Pp raise,
  tl : @list.List[A],
) -> @lib.Pp raise {
  let p = prlist_with_sep_r(() => @lib.spc() + @lib.str("| "), pr, tl)
  @lib.hv(0, @lib.str("[ ") + p + @lib.str(" ]"))
}

///|
/// [pr_dispatch pr tl]
fn[A] pptac_pr_dispatch(
  pr : (A) -> @lib.Pp raise,
  tl : @list.List[A],
) -> @lib.Pp raise {
  let p = prlist_with_sep_r(() => @lib.spc() + @lib.str("| "), pr, tl)
  @lib.hv(0, @lib.str("[>") + p + @lib.str(" ]"))
}

///|
/// [pr_opt_tactic pr t]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_opt_tactic(
  pr : (GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]) -> @lib.Pp raise,
  t : GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
) -> @lib.Pp raise {
  match t.v {
    TacId(Empty) => @lib.mt()
    _ => pr(t)
  }
}

///|
/// [pr_tac_extend_gen pr tf tm tl]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_tac_extend_gen(
  pr : (GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]) -> @lib.Pp raise,
  tf : Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
  tm : GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  tl : Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
) -> @lib.Pp raise {
  let ptl = prvect_with_sep_r(
    @lib.mt,
    t => {
      let p = pr(t)
      @lib.spc() + @lib.str("| ") + p
    },
    tl[:],
  )
  let ptm = pptac_pr_opt_tactic(pr, tm)
  let ptf = prvect_with_sep_r(
    @lib.mt,
    t => {
      let p = pr(t)
      p + @lib.spc() + @lib.str("| ")
    },
    tf[:],
  )
  ptf + ptm + @lib.str("..") + ptl
}

///|
/// [pr_then_gen pr tf tm tl]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_then_gen(
  pr : (GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]) -> @lib.Pp raise,
  tf : Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
  tm : GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  tl : Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
) -> @lib.Pp raise {
  let p = pptac_pr_tac_extend_gen(pr, tf, tm, tl)
  @lib.hv(0, @lib.str("[ ") + p + @lib.str(" ]"))
}

///|
/// [pr_tac_extend pr tf tm tl]
fn[T, D, P, RP, C, R, N, O, X, L] pptac_pr_tac_extend(
  pr : (GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]) -> @lib.Pp raise,
  tf : Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
  tm : GenTacticExpr[T, D, P, RP, C, R, N, O, X, L],
  tl : Array[GenTacticExpr[T, D, P, RP, C, R, N, O, X, L]],
) -> @lib.Pp raise {
  let p = pptac_pr_tac_extend_gen(pr, tf, tm, tl)
  @lib.hv(0, @lib.str("[>") + p + @lib.str(" ]"))
}

///|
/// [pr_hintbases db]
pub fn pr_hintbases(db : @list.List[String]?) -> @lib.Pp {
  match db {
    None => pptac_keyword("with") + @lib.str(" *")
    Some(Empty) => @lib.mt()
    Some(l) =>
      @lib.hov(
        2,
        pptac_keyword("with") + @lib.prlist(s => @lib.spc() + @lib.str(s), l),
      )
  }
}

///|
/// [pr_auto_using prc l]
pub fn[C] pr_auto_using(
  prc : (C) -> @lib.Pp raise?,
  l : @list.List[C],
) -> @lib.Pp raise? {
  match l {
    Empty => @lib.mt()
    l => {
      let p = prlist_with_sep_r(@lib.pr_comma, prc, l)
      @lib.hov(2, pptac_keyword("using") + @lib.spc() + p)
    }
  }
}

///|
/// [pr_then ()]
fn pptac_pr_then() -> @lib.Pp {
  @lib.str(";")
}

// Levels ----------------------------------------------------------------------

///|
/// [ltop]
pub let ltop : @interp.EntryRelativeLevel = LevelLe(5)

///|
let pptac_lseq : Int32 = 4

///|
let pptac_ltactical : Int32 = 3

///|
let pptac_lorelse : Int32 = 2

///|
/// in principle necessary only on the left-hand side of binary operators
let pptac_llet : Int32 = 5

///|
let pptac_lfun : Int32 = 5

///|
let pptac_labstract : Int32 = 3

///|
let pptac_lmatch : Int32 = 1

///|
let pptac_latom : Int32 = 0

///|
let pptac_lcall : Int32 = 1

///|
let pptac_leval : Int32 = 1

///|
let pptac_ltatom : Int32 = 1

///|
/// [level_of p]
fn pptac_level_of(p : @interp.EntryRelativeLevel) -> Int32 {
  match p {
    LevelLe(n) => n
    LevelLt(n) => n - 1
    LevelSome => pptac_lseq
  }
}
