// Port of vernac/metasyntax.ml, second part: parsing rules, registration of
// syntax extensions, interpretation of the modifiers and computation of
// precedences. See metasyntax.mbt for the deviations.

// ---------------------------------------------------------------------------
// Build parsing rules

///|
/// [assoc_of_type from n (_,typ)]
fn msyn_assoc_of_type(
  from : @interp.NotationEntry,
  n : Int32,
  p : (String, @parsing.ConstrEntryKey),
) -> @interp.EntryRelativeLevel raise {
  msyn_precedence_of_entry_type(
    { notation_entry: from, notation_level: n, },
    p.1,
  )
}

///|
/// [is_not_small_constr]
fn msyn_is_not_small_constr(t : @parsing.ConstrProdEntryKey) -> Bool {
  t is ETProdConstr(_, _)
}

///|
/// [distribute a ll]
fn msyn_distribute(
  a : @list.List[@parsing.GrammarConstrProdItem],
  ll : @list.List[@list.List[@parsing.GrammarConstrProdItem]],
) -> @list.List[@list.List[@parsing.GrammarConstrProdItem]] {
  ll.map(l => a.concat(l))
}

///|
/// [expand_list_rule s typ tkl x n p ll]: expand [LIST1(t,sep);sep;t;...;t]
/// (with the trailing pattern occurring p times, possibly p=0) into the
/// combination of
///   t;sep;t;...;t;sep;t (p+1 times)
///   t;sep;t;...;t;sep;t;sep;t (p+2 times)
///   ...
///   t;sep;t;...;t;sep;t;...;t;sep;t (p+n times)
///   t;sep;t;...;t;sep;t;...;t;sep;t;LIST1(t,sep)
fn msyn_expand_list_rule(
  s : @interp.NotationEntry,
  typ : (@parsing.ProductionLevel, @parsing.ProductionPosition),
  tkl : @list.List[@parsing.TPattern],
  n : Int32,
  p : Int32,
  ll : @list.List[@list.List[@parsing.GrammarConstrProdItem]],
) -> @list.List[@list.List[@parsing.GrammarConstrProdItem]] {
  let main : @parsing.GrammarConstrProdItem = GramConstrNonTerminal(
    ETProdConstr(s, typ),
  )
  let tks : @list.List[@parsing.GrammarConstrProdItem] = tkl.map(tk => {
    GramConstrTerminal(tk)
  })
  fn aux(
    i : Int32,
    hds : @list.List[@parsing.GrammarConstrProdItem],
    ll : @list.List[@list.List[@parsing.GrammarConstrProdItem]],
  ) -> @list.List[@list.List[@parsing.GrammarConstrProdItem]] {
    if i < p {
      aux(i + 1, tks.concat(hds).prepend(main), ll)
    } else if i == p + n {
      let hds = hds
        .concat(
          @list.List([
            GramConstrNonTerminal(ETProdConstrList(s, typ, tkl.to_array())),
          ]),
        )
        .prepend(GramConstrListMark(p + n, true, p))
      msyn_distribute(hds, ll)
    } else {
      msyn_distribute(
        hds
        .concat(@list.List([main]))
        .prepend(GramConstrListMark(i + 1, false, p)),
        ll,
      ).concat(aux(i + 1, tks.concat(hds).prepend(main), ll))
    }
  }

  aux(0, @list.List([]), ll)
}

///|
/// [is_constr_typ (s,lev) x etyps]
fn msyn_is_constr_typ(
  typ : (@interp.NotationEntry, @parsing.ProductionLevel),
  x : String,
  etyps : @list.List[(String, @parsing.ConstrEntryKey)],
) -> Bool {
  let (s, lev) = typ
  match msyn_assoc_exn(x, etyps) {
    // TODO: factorize these rules with the ones computing the effective
    // sublevel sent to camlp5, so as to include the case of DefaultLevel
    // which are valid
    ETConstr(s2, _, (lev2, InternalProd))
    | ETConstr(s2, _, (NumLevel(_) | NextLevel as lev2, _)) =>
      @interp.notation_entry_eq(s, s2) &&
      @parsing.production_level_eq(lev, lev2)
    _ => false
  }
}

///|
/// [include_possible_similar_trailing_pattern typ etyps sl l]
fn msyn_include_possible_similar_trailing_pattern(
  typ : (@interp.NotationEntry, @parsing.ProductionLevel),
  etyps : @list.List[(String, @parsing.ConstrEntryKey)],
  sl : @list.List[@interp.Symbol],
  l : @list.List[@interp.Symbol],
) -> (Int32, @list.List[@interp.Symbol]) {
  // [aux n (sl, l)]; [None] is OCaml's [Exit]
  fn aux(
    n : Int32,
    sl1 : @list.List[@interp.Symbol],
    l1 : @list.List[@interp.Symbol],
  ) -> (Int32, @list.List[@interp.Symbol])? {
    match (sl1, l1) {
      (More(Terminal(s), tail=sl1), More(Terminal(s2), tail=l2)) if s == s2 =>
        aux(n, sl1, l2)
      (Empty, More(NonTerminal(x), tail=l2)) if msyn_is_constr_typ(
          typ, x, etyps,
        ) =>
        // [try_aux n l']
        match aux(n + 1, sl, l2) {
          Some(r) => Some(r)
          None => Some((n, l2))
        }
      (More(Break(_), tail=sl1), l1) => aux(n, sl1, l1)
      (sl1, More(Break(_), tail=l1)) => aux(n, sl1, l1)
      _ => None
    }
  }

  // [try_aux 0 l]
  match aux(1, sl, l) {
    Some(r) => r
    None => (0, l)
  }
}

///|
/// [prod_entry_type]
fn msyn_prod_entry_type(
  t : @parsing.ConstrEntryKey,
) -> @parsing.ConstrProdEntryKey {
  match t {
    ETIdent => ETProdIdent
    ETName => ETProdName
    ETGlobal => ETProdGlobal
    ETBigint => ETProdBigint
    ETBinder(o) => ETProdOneBinder(o)
    ETConstr(s, _, p) => ETProdConstr(s, p)
    ETPattern(_, n) => ETProdPattern(msyn_pattern_entry_level(n))
  }
}

///|
/// [terminal need_keyword s]: ensure that IDENT articulation terminal
/// symbols are keywords.
fn msyn_terminal(need_keyword : Bool, s : String) -> @parsing.TPattern raise {
  let p = @parsing.CLexer::terminal_exn(s)
  match p.pat {
    PIDENT(Exact(k)) =>
      if need_keyword {
        @lib.Flags::if_verbose(
          pp => @lib.Feedback::msg_info(pp),
          @lib.str("Identifier '") + @lib.str(k) + @lib.str("' now a keyword"),
        )
        @parsing.Procq::tpattern(@parsing.Tok::pkeyword(s))
      } else {
        @parsing.Procq::tpattern(p)
      }
    _ =>
      match @interp.NumUnsigned::parse_string(s) {
        Some(n) =>
          if need_keyword {
            @lib.Flags::if_verbose(
              pp => @lib.Feedback::msg_info(pp),
              @lib.str("Number '") + n.print() + @lib.str("' now a keyword"),
            )
            @parsing.Procq::tpattern(@parsing.Tok::pkeyword(s))
          } else {
            @parsing.Procq::tpattern(@parsing.Tok::pnumber(Some(n)))
          }
        None =>
          match @clib.CString::unquote_coq_string(s) {
            Some(s2) =>
              if need_keyword {
                @lib.Flags::if_verbose(
                  pp => @lib.Feedback::msg_info(pp),
                  @lib.str("String '") +
                  @lib.str(s) +
                  @lib.str("' now a keyword"),
                )
                @parsing.Procq::tpattern(@parsing.Tok::pkeyword(s))
              } else {
                @parsing.Procq::tpattern(@parsing.Tok::pstring(Some(s2)))
              }
            None => @parsing.Procq::tpattern(@parsing.Tok::pkeyword(s))
          }
      }
  }
}

///|
/// [aux] of [make_production]
fn msyn_make_production_aux(
  etyps : @list.List[(String, @parsing.ConstrEntryKey)],
  need : Bool,
  l : @list.List[@interp.Symbol],
) -> @list.List[@list.List[@parsing.GrammarConstrProdItem]] raise {
  match l {
    Empty => @list.List([@list.List([])])
    More(NonTerminal(m), tail=l) => {
      let typ = msyn_prod_entry_type(msyn_assoc_exn(m, etyps))
      msyn_distribute(
        @list.List([GramConstrNonTerminal(typ)]),
        msyn_make_production_aux(etyps, msyn_is_not_small_constr(typ), l),
      )
    }
    More(Terminal(s), tail=l) => {
      let terminal = msyn_terminal(need, s)
      msyn_distribute(
        @list.List([GramConstrTerminal(terminal)]),
        msyn_make_production_aux(etyps, false, l),
      )
    }
    More(Break(_), tail=l) => msyn_make_production_aux(etyps, need, l)
    More(SProdList(x, sl), tail=l) => {
      let tkl0 : Array[String] = []
      for s in sl {
        match s {
          Terminal(s) => tkl0.push(s)
          Break(_) => ()
          _ =>
            @lib.CErrors::anomaly(
              @lib.str(
                "Found a non terminal token in recursive notation separator.",
              ),
            )
        }
      }
      let tkl = @list.List(tkl0.mapi((i, x) => msyn_terminal(i == 0, x)))
      match msyn_assoc_exn(x, etyps) {
        ETConstr(s, _, (lev, _) as typ) => {
          let (p, l2) = msyn_include_possible_similar_trailing_pattern(
            (s, lev),
            etyps,
            sl,
            l,
          )
          msyn_expand_list_rule(
            s,
            typ,
            tkl,
            1,
            p,
            msyn_make_production_aux(etyps, true, l2),
          )
        }
        ETBinder(o) => {
          msyn_check_open_binder(o, sl, x)
          let typ : @parsing.BinderEntryKind = if o {
            if !tkl.is_empty() {
              abort("Metasyntax.make_production: assert (tkl = [])")
            }
            ETBinderOpen
          } else {
            ETBinderClosed(None, tkl.to_array())
          }
          msyn_distribute(
            @list.List([GramConstrNonTerminal(ETProdBinderList(typ))]),
            msyn_make_production_aux(etyps, false, l),
          )
        }
        ETIdent =>
          msyn_distribute(
            @list.List([
              GramConstrNonTerminal(
                ETProdBinderList(
                  ETBinderClosed(Some(ETProdIdent), tkl.to_array()),
                ),
              ),
            ]),
            msyn_make_production_aux(etyps, false, l),
          )
        ETName =>
          msyn_distribute(
            @list.List([
              GramConstrNonTerminal(
                ETProdBinderList(
                  ETBinderClosed(Some(ETProdName), tkl.to_array()),
                ),
              ),
            ]),
            msyn_make_production_aux(etyps, false, l),
          )
        ETPattern(_, n) =>
          msyn_distribute(
            @list.List([
              GramConstrNonTerminal(
                ETProdBinderList(
                  ETBinderClosed(
                    Some(ETProdPattern(msyn_pattern_entry_level(n))),
                    tkl.to_array(),
                  ),
                ),
              ),
            ]),
            msyn_make_production_aux(etyps, false, l),
          )
        _ =>
          @lib.user_err(
            @lib.str(
              "Components of recursive patterns in notation must be terms or binders.",
            ),
          )
      }
    }
  }
}

///|
/// [make_production ({notation_level = lev}, _) etyps symbols]
fn msyn_make_production(
  level : @interp.Level,
  etyps : @list.List[(String, @parsing.ConstrEntryKey)],
  symbols : @list.List[@interp.Symbol],
) -> @list.List[@list.List[@parsing.GrammarConstrProdItem]] raise {
  // a leading ident/number factorizes iff at level 0
  let need = level.0.notation_level != 0
  msyn_make_production_aux(etyps, need, symbols)
}

///|
/// [find_symbols c_current c_next c_last symbols]
fn msyn_find_symbols(
  c_current : @parsing.ProductionPosition,
  c_next : @parsing.ProductionPosition,
  c_last : @parsing.ProductionPosition,
  l : @list.List[@interp.Symbol],
) -> @list.List[(String, @parsing.ProductionPosition)] {
  match l {
    Empty => @list.List([])
    More(NonTerminal(id), tail=sl) => {
      let prec = if !sl.is_empty() { c_current } else { c_last }
      msyn_find_symbols(c_next, c_next, c_last, sl).prepend((id, prec))
    }
    More(Terminal(_), tail=sl) => msyn_find_symbols(c_next, c_next, c_last, sl)
    More(Break(_), tail=sl) => msyn_find_symbols(c_current, c_next, c_last, sl)
    More(SProdList(x, _), tail=sl) =>
      msyn_find_symbols(c_next, c_next, c_last, sl).prepend((x, c_next))
  }
}

///|
/// [border]
fn msyn_border(
  l : @list.List[(String, @parsing.ConstrEntryKey)],
) -> @gramlib.GAssoc? {
  match l {
    More((_, ETConstr(_, _, (_, BorderProd(_, a)))), tail=_) => a
    _ => None
  }
}

///|
/// [recompute_assoc typs]
fn msyn_recompute_assoc(
  typs : @list.List[(String, @parsing.ConstrEntryKey)],
) -> @gramlib.GAssoc? {
  match (msyn_border(typs), msyn_border(typs.rev())) {
    (Some(LeftA), Some(RightA)) =>
      abort("Metasyntax.recompute_assoc: assert false")
    (Some(LeftA), _) => Some(LeftA)
    (_, Some(RightA)) => Some(RightA)
    _ => None
  }
}

// ---------------------------------------------------------------------------
// Registration of syntax extensions (parsing/printing, no interpretation)

///|
/// [pr_arg_level from (lev,typ)]
fn[A] msyn_pr_arg_level(
  from : Int32,
  p : (
    @interp.EntryRelativeLevel,
    @parsing.ConstrEntryKeyGen[@library.CustomName, A],
  ),
) -> @lib.Pp {
  let (lev, typ) = p
  fn pplev(l : @interp.EntryRelativeLevel) -> @lib.Pp {
    match l {
      LevelLt(n) if n == from => @lib.spc() + @lib.str("at next level")
      LevelLe(n) => @lib.spc() + @lib.str("at level ") + @lib.int(n)
      LevelLt(n) => @lib.spc() + @lib.str("at level below ") + @lib.int(n)
      LevelSome => @lib.mt()
    }
  }

  pr_set_entry_type(msyn_pr_custom, _ => @lib.mt(), typ) +
  (match typ {
    ETPattern(_, Some(_)) => @lib.mt()
    _ => pplev(lev)
  })
}

///|
/// [pr_level level typs]: pretty print level information of a notation and
/// all of its arguments.
pub fn pr_level(
  level : @interp.Level,
  typs : @list.List[@parsing.ConstrEntryKey],
) -> @lib.Pp {
  let (from, args) = level
  let fromlevel = from.notation_level
  (match from.notation_entry {
    InConstrEntry => @lib.mt()
    InCustomEntry(s) => @lib.str("in ") + msyn_pr_custom(s) + @lib.spc()
  }) +
  @lib.str("at level ") +
  @lib.int(fromlevel) +
  (match args {
    Empty => @lib.mt()
    More(_, tail=_) =>
      @lib.spc() +
      @lib.str("with arguments") +
      @lib.spc() +
      @lib.prlist_with_sep(
        @lib.pr_comma,
        x => msyn_pr_arg_level(fromlevel, x),
        msyn_combine(args, typs),
      )
  })
}

///|
/// [error_incompatible_level ntn oldprec oldtyps prec typs]
fn[T] msyn_error_incompatible_level(
  ntn : @interp.Notation,
  oldprec : @interp.Level,
  oldtyps : @list.List[@parsing.ConstrEntryKey],
  prec : @interp.Level,
  typs : @list.List[@parsing.ConstrEntryKey],
) -> T raise {
  @lib.user_err(
    @lib.str("Notation ") +
    msyn_pr_notation(ntn) +
    @lib.str(" is already defined") +
    @lib.spc() +
    pr_level(oldprec, oldtyps) +
    @lib.spc() +
    @lib.str("while it is now required to be") +
    @lib.spc() +
    pr_level(prec, typs) +
    @lib.str("."),
  )
}

///|
/// [error_parsing_incompatible_level ntn ntn' oldprec oldtyps prec typs]
fn[T] msyn_error_parsing_incompatible_level(
  ntn : @interp.Notation,
  ntn2 : @interp.Notation,
  oldprec : @interp.Level,
  oldtyps : @list.List[@parsing.ConstrEntryKey],
  prec : @interp.Level,
  typs : @list.List[@parsing.ConstrEntryKey],
) -> T raise {
  @lib.user_err(
    @lib.str("Notation ") +
    msyn_pr_notation(ntn) +
    @lib.str(" relies on a parsing rule for ") +
    msyn_pr_notation(ntn2) +
    @lib.spc() +
    @lib.str(" which is already defined") +
    @lib.spc() +
    pr_level(oldprec, oldtyps) +
    @lib.spc() +
    @lib.str("while it is now required to be") +
    @lib.spc() +
    pr_level(prec, typs) +
    @lib.str("."),
  )
}

///|
/// [warn_incompatible_level]
let msyn_warn_incompatible_level : @lib.WarnMsg[
  (
    @interp.Notation,
    @interp.Level,
    @list.List[@parsing.ConstrEntryKey],
    @interp.Level,
    @list.List[@parsing.ConstrEntryKey],
    Bool,
  ),
] = @lib.CWarnings::create(
  name="notation-incompatible-level",
  category=@lib.CoreCategories::parsing(),
  x => {
    let (ntn, oldprec, oldtyps, prec, typs, no_parsing_rule) = x
    @lib.str("Notation ") +
    msyn_pr_notation(ntn) +
    @lib.str(" is already defined") +
    @lib.spc() +
    pr_level(oldprec, oldtyps) +
    @lib.spc() +
    @lib.str("while this declaration is") +
    @lib.spc() +
    pr_level(prec, typs) +
    @lib.str(".") +
    @lib.spc() +
    (if no_parsing_rule {
      @lib.strbrk(
        "It adds no parsing rule, so only printing with it is affected.",
      )
    } else {
      @lib.strbrk("The printing level may differ.")
    })
  },
)

///|
/// [warn_incompatible_format]
let msyn_warn_incompatible_format : @lib.WarnMsg[
  (@interp.NotationWithOptionalScope?, @interp.Notation),
] = @lib.CWarnings::create(
  name="notation-incompatible-format",
  category=@lib.CoreCategories::parsing(),
  x => {
    let (specific, ntn) = x
    let (head, scope) = match specific {
      None => (@lib.str("Notation"), @lib.mt())
      Some(LastLonelyNotation) => (@lib.str("Lonely notation"), @lib.mt())
      Some(NotationInScope(sc)) =>
        (@lib.str("Notation"), @lib.strbrk(" in scope " + sc))
    }
    head +
    @lib.spc() +
    msyn_pr_notation(ntn) +
    @lib.strbrk(" was already defined with a different format") +
    scope +
    @lib.str(".")
  },
)

///|
/// [syntax_extension]
priv struct MsynSyntaxExtension {
  synext_level : @interp.Level
  synext_hack_level : Bool
  synext_nottyps : @parsing.EntryTypes
  synext_notgram : @parsing.NotationGrammar?
  synext_notprint : @printing.GenericNotationPrintingRules?
  synext_location : @lib.Loc?
}

///|
/// [syntax_rules]
priv enum SyntaxRules {
  PrimTokenSyntax
  SpecificSyntax(MsynSyntaxExtension)
}

///|
/// [syntax_rules_iter f]
fn msyn_syntax_rules_iter(
  f : (MsynSyntaxExtension) -> Unit raise,
  r : SyntaxRules,
) -> Unit raise {
  match r {
    PrimTokenSyntax => ()
    SpecificSyntax(synext) => f(synext)
  }
}

///|
/// [check_reserved_format ntn rules rules']
fn msyn_check_reserved_format(
  ntn : @interp.Notation,
  rules : @printing.GenericNotationPrintingRules,
  rules2 : @printing.NotationPrintingRules,
) -> Unit raise {
  let reserved = rules.notation_printing_reserved
  let generic_rules = rules.notation_printing_rules
  if reserved &&
    !msyn_for_all2eq(
      @printing.unparsing_eq,
      rules2.notation_printing_unparsing,
      generic_rules.notation_printing_unparsing,
    ) {
    msyn_warn_incompatible_format.warn((None, ntn))
  }
}

///|
/// [specific_format_to_declare (specific,ntn) rules]
fn msyn_specific_format_to_declare(
  specific_ntn : (@interp.NotationWithOptionalScope, @interp.Notation),
  rules : @printing.NotationPrintingRules,
) -> Bool raise {
  let (specific, ntn) = specific_ntn
  match @printing.find_specific_notation_printing_rule(specific_ntn) {
    Some(specific_rules) =>
      if !msyn_for_all2eq(
          @printing.unparsing_eq,
          rules.notation_printing_unparsing,
          specific_rules.notation_printing_unparsing,
        ) {
        msyn_warn_incompatible_format.warn((Some(specific), ntn))
        true
      } else {
        false
      }
    None => true
  }
}

///|
/// [check_and_extend_constr_grammar ntn rule]
fn msyn_check_and_extend_constr_grammar(
  ntn : @interp.Notation,
  rule : @parsing.OneNotationGrammar,
) -> Unit raise {
  // [true] is the [Not_found] case of OCaml: extend the grammar
  fn needs_extension() -> Bool raise {
    let ntn_for_grammar = rule.notgram_notation
    if @interp.notation_eq(ntn, ntn_for_grammar) {
      return true
    }
    let prec = rule.notgram_level
    let typs = rule.notgram_typs
    let oldprec = @interp.level_of_notation(ntn_for_grammar) catch {
      _ => return true
    }
    let oldparsing = Some(@parsing.grammar_of_notation(ntn_for_grammar)) catch {
      _ => None
    }
    let oldtyps = @parsing.non_terminals_of_notation(ntn_for_grammar) catch {
      _ => return true
    }
    if !@interp.level_eq(prec, oldprec) && oldparsing is Some(_) {
      msyn_error_parsing_incompatible_level(
        ntn, ntn_for_grammar, oldprec, oldtyps, prec, typs,
      )
    }
    oldparsing is None
  }

  if needs_extension() {
    extend_constr_grammar(rule)
  }
}

///|
/// [warn_prefix_incompatible_level]
let msyn_warn_prefix_incompatible_level : @lib.WarnMsg[
  (
    @interp.Notation,
    @interp.Notation,
    @interp.Level,
    @list.List[@parsing.ConstrEntryKey],
    @interp.Level,
    @list.List[@parsing.ConstrEntryKey],
  ),
] = @lib.CWarnings::create(
  name="notation-incompatible-prefix",
  category=@lib.CoreCategories::parsing(),
  x => {
    let (pref, ntn, pref_prec, pref_nottyps, prec, nottyps) = x
    @lib.str("Notations ") +
    msyn_pr_notation(pref) +
    @lib.spc() +
    @lib.str("defined ") +
    pr_level(pref_prec, pref_nottyps) +
    @lib.spc() +
    @lib.str("and ") +
    msyn_pr_notation(ntn) +
    @lib.spc() +
    @lib.str("defined ") +
    pr_level(prec, nottyps) +
    @lib.spc() +
    @lib.str("have incompatible prefixes.") +
    @lib.spc() +
    @lib.str("One of them will likely not work.")
  },
)

///|
/// [level_firstn k (lvl, lvls)]
fn msyn_level_firstn(k : Int32, l : @interp.Level) -> @interp.Level {
  (l.0, msyn_firstn(k, l.1).unwrap_or(@list.List([])))
}

///|
/// [check_prefix_incompatible_level ntn prec nottyps]
fn msyn_check_prefix_incompatible_level(
  ntn : @interp.Notation,
  prec : @interp.Level,
  nottyps : @list.List[@parsing.ConstrEntryKey],
) -> Unit raise {
  match @parsing.longest_common_prefix(ntn) {
    None => ()
    Some((pref, k)) => {
      // [Not_found | Failure _ -> ()]
      let pref_prec = @interp.level_of_notation(pref) catch { _ => return }
      let pref_prec = msyn_level_firstn(k, pref_prec)
      let prec = msyn_level_firstn(k, prec)
      let pref_nottyps = @parsing.non_terminals_of_notation(pref) catch {
        _ => return
      }
      guard msyn_firstn(k, pref_nottyps) is Some(pref_nottyps) else { return }
      guard msyn_firstn(k, nottyps) is Some(nottyps) else { return }
      if !(@interp.level_eq(prec, pref_prec) &&
        msyn_for_all2(
          @parsing.constr_entry_key_visible_eq, nottyps, pref_nottyps,
        )) {
        msyn_warn_prefix_incompatible_level.warn(
          (pref, ntn, pref_prec, pref_nottyps, prec, nottyps),
        )
      }
    }
  }
}

///|
/// The [try] part of [cache_one_syntax_extension]: [None] when the level of
/// the notation is not declared ([Not_found]), [Some(oldparsing)] otherwise.
fn msyn_find_old_parsing(
  ntn : @interp.Notation,
  prec : @interp.Level,
  synext : MsynSyntaxExtension,
) -> @parsing.NotationGrammar?? raise {
  let oldprec = @interp.level_of_notation(ntn) catch { _ => return None }
  let oldparsing = Some(@parsing.grammar_of_notation(ntn)) catch { _ => None }
  let oldtyps = @parsing.non_terminals_of_notation(ntn) catch {
    _ => return None
  }
  if !(@interp.level_eq(prec, oldprec) &&
    msyn_for_all2(
      @parsing.constr_entry_key_visible_eq,
      synext.synext_nottyps,
      oldtyps,
    )) {
    if oldparsing is None || synext.synext_notgram is None {
      msyn_warn_incompatible_level.warn(
        (
          ntn,
          oldprec,
          oldtyps,
          prec,
          synext.synext_nottyps,
          synext.synext_notgram is None,
        ),
      )
    } else {
      msyn_error_incompatible_level(
        ntn,
        oldprec,
        oldtyps,
        prec,
        synext.synext_nottyps,
      )
    }
  }
  Some(oldparsing)
}

///|
/// [cache_one_syntax_extension (ntn,synext)]
fn msyn_cache_one_syntax_extension(
  ntn : @interp.Notation,
  synext : MsynSyntaxExtension,
) -> Unit raise {
  let prec = synext.synext_level
  let prec : @interp.Level = if synext.synext_hack_level {
    // binder_constr backwards compat hack
    ({ notation_entry: InConstrEntry, notation_level: 10, }, prec.1)
  } else {
    prec
  }
  // Check and ensure that the level and the precomputed parsing rule is
  // declared
  let oldparsing = match msyn_find_old_parsing(ntn, prec, synext) {
    Some(oldparsing) => oldparsing
    None => {
      msyn_check_prefix_incompatible_level(ntn, prec, synext.synext_nottyps)
      // Declare the level and the precomputed parsing rule
      @interp.declare_notation_level(ntn, prec)
      @parsing.declare_notation_non_terminals(ntn, synext.synext_nottyps)
      match synext.synext_notgram {
        Some(g) => @parsing.declare_notation_grammar(ntn, g)
        None => ()
      }
      None
    }
  }
  // Declare the parsing rule
  match (oldparsing, synext.synext_notgram) {
    (None, Some(grams)) =>
      for g in grams {
        msyn_check_and_extend_constr_grammar(ntn, g)
      }
    _ =>
      // The grammars rules are canonically derived from the string and the
      // precedence
      ()
  }
  // Printing
  match synext.synext_notprint {
    Some(r) => @printing.declare_generic_notation_printing_rules(ntn, r)
    None => ()
  }
  // Save the location for `Locate`:
  @interp.declare_ntn_gram_loc(ntn, synext.synext_location)
}

///|
/// [local_syntax_notations]
let msyn_local_syntax_notations : Ref[@interp.NotationSet] = @library.Summary::ref_(
  stage=Synterp,
  name="LOCAL-SYNTAX-NOTATIONS",
  @sorted_set.SortedSet::empty(),
)

///|
/// [is_local_syntax ntn]
fn msyn_is_local_syntax(ntn : @interp.Notation) -> Bool {
  msyn_local_syntax_notations.val.contains(ntn)
}

///|
/// [cache_syntax_extension (local,(ntn,_ as sy))]
fn msyn_cache_syntax_extension(
  o : (Bool, (@interp.Notation, MsynSyntaxExtension)),
) -> Unit raise {
  let (local_, (ntn, synext)) = o
  if !local_ {
    msyn_local_syntax_notations.val = msyn_local_syntax_notations.val.remove(
      ntn,
    )
  } else {
    ignore(@interp.level_of_notation(ntn)) catch {
      _ =>
        msyn_local_syntax_notations.val = msyn_local_syntax_notations.val.insert(
          ntn,
        )
    }
  }
  msyn_cache_one_syntax_extension(ntn, synext)
}

///|
/// [inSyntaxExtension]
let msyn_in_syntax_extension : ((Bool, (@interp.Notation, MsynSyntaxExtension))) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("SYNTAX-EXTENSION"),
    object_stage: Synterp,
    open_function: @library.simple_open(
      cat=@interp.notation_cat,
      msyn_cache_syntax_extension,
    ),
    cache_function: msyn_cache_syntax_extension,
    subst_function: (_, x) => x,
    classify_function: x => if x.0 { Dispose } else { Substitute },
  },
)

// ---------------------------------------------------------------------------
// Precedences: interpreting user-provided modifiers

///|
/// [NotationMods.notation_modifier]
priv struct MsynNotationModifier {
  assoc : @gramlib.GAssoc?
  level : Int32?
  etyps : @list.List[
    (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
  ]
}

///|
/// [NotationMods.default]
let msyn_mods_default : MsynNotationModifier = {
  assoc: None,
  level: None,
  etyps: @list.List([]),
}

///|
/// [intern_entry_type]
fn msyn_intern_entry_type(
  t : @parsing.SimpleConstrProdEntryKey[@library.Qualid],
) -> @parsing.SimpleConstrProdEntryKey[@library.CustomName] raise {
  match t {
    ETConstr(entry, x, y) => ETConstr(intern_notation_entry(entry), x, y)
    ETPattern(b, n) => ETPattern(b, n)
    ETIdent => ETIdent
    ETGlobal => ETGlobal
    ETBigint => ETBigint
    ETName => ETName
    ETBinder(b) => ETBinder(b)
  }
}

///|
/// [interp_modifiers entry modl]
fn msyn_interp_modifiers(
  entry : @interp.NotationEntry,
  modl : @list.List[@lib.CAst[SyntaxModifier]],
) -> MsynNotationModifier raise {
  let mut acc = msyn_mods_default
  let mut l = modl
  while l is More(m, tail=rest) {
    l = rest
    let loc = m.loc
    match m.v {
      SetEntryType(s, typ) => {
        let id = msyn_id_of_string(s)
        let typ = msyn_intern_entry_type(typ)
        if msyn_mem_assoc(id, acc.etyps) {
          @lib.user_err(
            loc?,
            @lib.str(s) +
            @lib.str(" is already assigned to an entry or constr level."),
          )
        }
        acc = { ..acc, etyps: acc.etyps.prepend((id, typ)), }
      }
      SetItemLevel(Empty, _, _) => ()
      SetItemLevel(More(s, tail=idl), bko, n) => {
        let id = msyn_id_of_string(s)
        if msyn_mem_assoc(id, acc.etyps) {
          @lib.user_err(
            loc?,
            @lib.str(s) +
            @lib.str(" is already assigned to an entry or constr level."),
          )
        }
        acc = {
          ..acc,
          etyps: acc.etyps.prepend((id, ETConstr(entry, bko, n))),
        }
        l = l.prepend(@lib.CAst::make(loc?, SetItemLevel(idl, bko, n)))
      }
      SetLevel(n) =>
        match entry {
          InCustomEntry(s) =>
            if acc.level is Some(_) {
              @lib.user_err(
                loc?,
                @lib.str(
                  "isolated \"at level " + n.to_string() + "\" unexpected.",
                ),
              )
            } else {
              // XXX could we print the qualid used for the custom entry by
              // the user instead of shortest_qualid?
              @lib.user_err(
                loc?,
                @lib.str("use \"in custom ") +
                msyn_pr_custom(s) +
                @lib.str(" at level ") +
                @lib.int(n) +
                @lib.str("\"") +
                @lib.spc() +
                @lib.str("rather than") +
                @lib.spc() +
                @lib.str("\"at level " + n.to_string() + "\"") +
                @lib.spc() +
                @lib.str("isolated."),
              )
            }
          InConstrEntry => {
            if acc.level is Some(_) {
              @lib.user_err(loc?, @lib.str("A level is already assigned."))
            }
            acc = { ..acc, level: Some(n), }
          }
        }
      SetCustomEntry(_, Some(n)) => {
        // Note: name of entry already registered in
        // interp_non_syntax_modifiers
        if acc.level is Some(lev) {
          @lib.user_err(
            loc?,
            @lib.str(
              "isolated \"at level " + lev.to_string() + "\" unexpected.",
            ),
          )
        }
        acc = { ..acc, level: Some(n), }
      }
      SetAssoc(a) => {
        if acc.assoc is Some(_) {
          @lib.user_err(
            loc?,
            @lib.str("An associativity is given more than once."),
          )
        }
        acc = { ..acc, assoc: Some(a), }
      }
      SetOnlyParsing
      | SetOnlyPrinting
      | SetCustomEntry(_, None)
      | SetFormat(_)
      | SetItemScope(_, _) =>
        // interpreted in interp_non_syntax_modifiers
        abort("Metasyntax.interp_modifiers: assert false")
    }
  }
  acc
}

///|
/// [check_useless_entry_types mainvars etyps]
fn[V] msyn_check_useless_entry_types(
  mainvars : @list.List[@interp.NotationRawType[String]],
  etyps : @list.List[(String, V)],
) -> Unit raise {
  let vars = msyn_all_notation_variables(mainvars)
  match etyps.filter(p => !vars.contains(p.0)) {
    More((x, _), tail=_) =>
      @lib.user_err(@lib.str(x) + @lib.str(" is unbound in the notation."))
    _ => ()
  }
}

///|
/// [notation_main_data]
priv struct NotationMainData {
  onlyparsing : Bool
  onlyprinting : Bool
  user_warns : @lib.UserWarn?
  entry : @interp.NotationEntry
  format : @list.List[MsynLocUnp]?
  itemscopes : @list.List[(String, String)]
}

///|
/// [warn_only_parsing_reserved_notation]
let msyn_warn_only_parsing_reserved_notation : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="irrelevant-reserved-notation-only-parsing",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.strbrk("The only parsing modifier has no effect in Reserved Notation.")
  },
)

///|
/// [warn_only_parsing_discarded_format]
let msyn_warn_only_parsing_discarded_format : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="discarded-format-only-parsing",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.strbrk("The format modifier has no effect for only-parsing notations.")
  },
)

///|
/// [error_onlyparsing_onlyprinting ?loc]
fn[T] msyn_error_onlyparsing_onlyprinting(loc? : @lib.Loc) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str(
      "A notation cannot be both \"only printing\" and \"only parsing\".",
    ),
  )
}

///|
/// [set_onlyparsing ?loc ~reserved main_data]
fn msyn_set_onlyparsing(
  loc? : @lib.Loc,
  reserved~ : Bool,
  main_data : NotationMainData,
) -> NotationMainData raise {
  if reserved {
    msyn_warn_only_parsing_reserved_notation.warn((), loc?)
    main_data
  } else {
    if main_data.onlyparsing {
      @lib.user_err(loc?, @lib.str("\"only parsing\" is given more than once."))
    }
    if main_data.onlyprinting {
      msyn_error_onlyparsing_onlyprinting(loc?)
    }
    { ..main_data, onlyparsing: true, }
  }
}

///|
/// [set_onlyprinting ?loc main_data]
fn msyn_set_onlyprinting(
  loc? : @lib.Loc,
  main_data : NotationMainData,
) -> NotationMainData raise {
  if main_data.onlyprinting {
    @lib.user_err(loc?, @lib.str("\"only printing\" is given more than once."))
  }
  if main_data.onlyparsing {
    msyn_error_onlyparsing_onlyprinting(loc?)
  }
  { ..main_data, onlyprinting: true, }
}

///|
/// [set_custom_entry ?loc main_data entry']
fn msyn_set_custom_entry(
  loc? : @lib.Loc,
  main_data : NotationMainData,
  entry2 : @library.Qualid,
) -> NotationMainData raise {
  let entry2 = intern_custom_name(entry2)
  match main_data.entry {
    InConstrEntry => { ..main_data, entry: InCustomEntry(entry2), }
    _ => @lib.user_err(loc?, @lib.str("\"in custom\" is given more than once."))
  }
}

///|
/// [warn_irrelevant_format]
let msyn_warn_irrelevant_format : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="irrelevant-format-only-parsing",
  category=@lib.CoreCategories::parsing(),
  _ => @lib.str("The format modifier is irrelevant for only-parsing rules."),
)

///|
/// [set_format ?loc main_data format]
fn msyn_set_format(
  loc? : @lib.Loc,
  main_data : NotationMainData,
  format : @lib.CAst[String],
) -> NotationMainData raise {
  if main_data.format is Some(_) {
    @lib.user_err(loc?, @lib.str("A format is given more than once."))
  }
  let format = if main_data.onlyparsing {
    msyn_warn_irrelevant_format.warn((), loc?)
    None
  } else {
    Some(msyn_parse_format(format))
  }
  { ..main_data, format, }
}

///|
/// [set_item_scope ?loc main_data ids sc]
fn msyn_set_item_scope(
  loc? : @lib.Loc,
  main_data : NotationMainData,
  ids : @list.List[String],
  sc : String,
) -> NotationMainData raise {
  let itemscopes = ids
    .map(id => (msyn_id_of_string(id), sc))
    .concat(main_data.itemscopes)
  match
    msyn_first_duplicate(
      (a : (String, String), b : (String, String)) => a.0 == b.0,
      itemscopes,
    ) {
    Some((id, _)) =>
      @lib.user_err(
        loc?,
        @lib.str("Notation scope for argument ") +
        @lib.str(id) +
        @lib.str(" can be specified only once."),
      )
    None => { ..main_data, itemscopes, }
  }
}

///|
/// [interp_non_syntax_modifiers ~reserved ~infix ~abbrev user_warns mods]
fn msyn_interp_non_syntax_modifiers(
  reserved~ : Bool,
  infix~ : Bool,
  abbrev~ : Bool,
  user_warns : @lib.UserWarn?,
  mods : @list.List[@lib.CAst[SyntaxModifier]],
) -> (NotationMainData, @list.List[@lib.CAst[SyntaxModifier]]) raise {
  let mut main_data : NotationMainData = {
    onlyparsing: false,
    onlyprinting: false,
    user_warns,
    entry: InConstrEntry,
    format: None,
    itemscopes: @list.List([]),
  }
  let mut rest : @list.List[@lib.CAst[SyntaxModifier]] = @list.List([])
  for m in mods {
    let loc = m.loc
    match m.v {
      SetOnlyParsing =>
        if main_data.format is Some(_) {
          msyn_warn_only_parsing_discarded_format.warn((), loc?)
        } else {
          main_data = msyn_set_onlyparsing(loc?, reserved~, main_data)
        }
      SetOnlyPrinting if !abbrev =>
        main_data = msyn_set_onlyprinting(loc?, main_data)
      SetCustomEntry(entry, None) if !abbrev =>
        main_data = msyn_set_custom_entry(loc?, main_data, entry)
      SetCustomEntry(entry, Some(_)) as x if !abbrev => {
        main_data = msyn_set_custom_entry(main_data, entry)
        rest = rest.prepend(@lib.CAst::make(loc?, x))
      }
      SetEntryType(_, _) if infix =>
        @lib.user_err(
          loc?,
          @lib.str("Unexpected entry type in infix notation."),
        )
      SetItemLevel(_, _, _) if infix =>
        @lib.user_err(
          loc?,
          @lib.str("Unexpected entry level in infix notation."),
        )
      SetFormat(TextFormat(s)) if !abbrev =>
        main_data = msyn_set_format(loc?, main_data, s)
      SetItemScope(ids, sc) =>
        main_data = msyn_set_item_scope(loc?, main_data, ids, sc)
      modif => rest = rest.prepend(@lib.CAst::make(loc?, modif))
    }
  }
  (main_data, rest.rev())
}

// Compute precedences from modifiers (or find default ones)

///|
/// [set_entry_type from n etyps (x,typ)]
fn msyn_set_entry_type(
  from : @interp.NotationEntry,
  n : Int32,
  etyps : @list.List[
    (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
  ],
  p : (String, @parsing.ProductionPosition),
) -> (String, @parsing.ConstrEntryKey) {
  let (x, typ) = p
  fn make_lev(n : Int32) -> @parsing.ProductionLevel {
    match typ {
      BorderProd(_, _) => NumLevel(n)
      InternalProd => DefaultLevel
    }
  }

  let typ : @parsing.ConstrEntryKey = match msyn_assoc(x, etyps) {
    Some(e) =>
      match (e, typ) {
        (ETConstr(s, bko, DefaultLevel), _) =>
          if @interp.notation_entry_eq(from, s) {
            ETConstr(s, bko, (make_lev(n), typ))
          } else {
            ETConstr(s, bko, (DefaultLevel, typ))
          }
        (ETConstr(s, bko, n), BorderProd(left, _)) =>
          ETConstr(s, bko, (n, BorderProd(left, None)))
        (ETConstr(s, bko, n), InternalProd) =>
          ETConstr(s, bko, (n, InternalProd))
        (ETPattern(b, n), _) => ETPattern(b, n)
        (ETIdent, _) => ETIdent
        (ETName, _) => ETName
        (ETBigint, _) => ETBigint
        (ETGlobal, _) => ETGlobal
        (ETBinder(b), _) => ETBinder(b)
      }
    None => ETConstr(from, None, (make_lev(n), typ))
  }
  (x, typ)
}

///|
/// [internalization_type_of_entry_type]
fn[C, A] msyn_internalization_type_of_entry_type(
  t : @parsing.ConstrEntryKeyGen[C, A],
) -> @interp.NotationVarInternalizationType {
  match t {
    ETBinder(_) | ETConstr(_, Some(_), _) => NtnInternTypeOnlyBinder
    ETConstr(_, None, _)
    | ETBigint
    | ETGlobal
    | ETIdent
    | ETName
    | ETPattern(_, _) => NtnInternTypeAny(None)
  }
}

///|
/// [default_interp_type]
let msyn_default_interp_type : @interp.NotationVarInternalizationType = NtnInternTypeAny(
  None,
)

///|
/// [join_variable_types etyps vars]
fn msyn_join_variable_types(
  etyps : @list.List[
    (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
  ],
  vars : @list.List[String],
) -> @list.List[
  (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
] raise {
  let typs = vars.map(x => (x, msyn_assoc(x, etyps)))
  fn check_and_remove(
    x : String,
    typ : @parsing.SimpleConstrProdEntryKey[@library.CustomName],
    typs : @list.List[
      (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]?),
    ],
    etyps : @list.List[
      (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
    ],
  ) -> @list.List[
    (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
  ] raise {
    let mut etyps = etyps
    for p in typs {
      match p {
        (_, None) => ()
        (x2, Some(typ2)) => {
          if !@parsing.simple_constr_entry_key_eq(typ, typ2) {
            @lib.user_err(
              @lib.strbrk("In ") +
              @lib.str(x) +
              @lib.str(" .. ") +
              @lib.str(x2) +
              @lib.strbrk(", both ends have incompatible types."),
            )
          }
          etyps = msyn_remove_assoc(x2, etyps)
        }
      }
    }
    etyps
  }

  match typs {
    Empty => etyps
    More((x, Some(typ)), tail=typs) =>
      // First name is the key: it already has a type
      check_and_remove(x, typ, typs, etyps)
    More((x, None), tail=typs) => {
      let mut typs = typs
      while typs is More(p, tail=rest) {
        match p {
          (_, None) => typs = rest
          (x2, Some(typ)) =>
            return check_and_remove(x2, typ, rest, msyn_remove_assoc(x2, etyps)).prepend(
              (x, typ),
            )
        }
      }
      etyps
    }
  }
}

///|
/// [join_types maintypes etyps]
fn msyn_join_types(
  maintypes : @list.List[@interp.NotationRawType[String]],
  etyps : @list.List[
    (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
  ],
) -> @list.List[
  (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
] raise {
  let allvars = maintypes.map(msyn_notation_variables)
  let mut etyps = etyps
  for vars in allvars {
    etyps = msyn_join_variable_types(etyps, vars)
  }
  etyps
}

///|
/// The [scl] argument of [make_interp_atom_type].
type MsynScl = (
  (
    @interp.NotationEntryRelativeLevel,
    @list.List[(@interp.DelimiterDepth, String)],
  ),
  @sorted_set.SortedSet[String],
)

///|
/// [make_interp_atom_type_rec used_as_binder default_if_binding scl typ]
fn msyn_make_interp_atom_type_rec(
  used_as_binder : Bool,
  default_if_binding : @interp.NotationBinderKind,
  scl : MsynScl,
  typ : @parsing.ConstrEntryKey,
) -> @interp.NotationVarType {
  match typ {
    // Parsed as constr, but intended to denote a specific kind of binder,
    // independently of the interpretation
    ETConstr(_, Some(bk), _) =>
      NtnTypeVar(scl, NtnTypeVarBinders(NtnBinderParsedAsConstr(bk)))
    // Parsed as constr list but known to be used as binder (and maybe also
    // as constr) in the interpretation
    ETConstr(_, None, _) if used_as_binder =>
      NtnTypeVar(
        scl,
        NtnTypeVarBinders(NtnBinderParsedAsConstr(default_if_binding)),
      )
    // Parsed as constr, interpreted as constr
    ETConstr(_, None, _) =>
      NtnTypeVarList(
        NtnTypeVar(
          scl,
          NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
        ),
      )
    // Different way of parsing binders, maybe interpreted also as constr,
    // but conventionally internally binders
    ETIdent =>
      NtnTypeVar(
        scl,
        NtnTypeVarBinders(NtnBinderParsedAsSomeBinderKind(AsIdent)),
      )
    ETName =>
      NtnTypeVar(
        scl,
        NtnTypeVarBinders(NtnBinderParsedAsSomeBinderKind(AsName)),
      )
    // Parsed as ident/pattern, primarily interpreted as binder; maybe strict
    // at printing
    ETPattern(ppstrict, _) =>
      NtnTypeVar(
        scl,
        NtnTypeVarBinders(
          NtnBinderParsedAsSomeBinderKind(
            if ppstrict {
              AsStrictPattern
            } else {
              AsAnyPattern
            },
          ),
        ),
      )
    ETBinder(_) => NtnTypeVar(scl, NtnTypeVarBinders(NtnBinderParsedAsBinder))
    // Others
    ETBigint | ETGlobal =>
      NtnTypeVarList(
        NtnTypeVar(
          scl,
          NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern),
        ),
      )
  }
}

///|
/// [make_interp_atom_type used_as_binder default_if_binding scl
/// is_only_in_constr typ]
fn msyn_make_interp_atom_type(
  used_as_binder : Bool,
  default_if_binding : @interp.NotationBinderKind,
  scl : MsynScl,
  is_only_in_constr : Bool,
  typ : @parsing.ConstrEntryKey,
) -> @interp.NotationVarType {
  match typ {
    // Parsed as constr, but intended to denote a specific kind of binder,
    // independently of the interpretation
    ETConstr(_, Some(bk), _) =>
      NtnTypeVar(scl, NtnTypeVarPattern(NtnBinderParsedAsConstr(bk)))
    // Parsed as constr list but known to be used as binder (and maybe also
    // as constr) in the interpretation
    ETConstr(_, None, _) if used_as_binder =>
      NtnTypeVar(
        scl,
        NtnTypeVarPattern(NtnBinderParsedAsConstr(default_if_binding)),
      )
    // Parsed as constr, interpreted as constr
    ETConstr(_, None, _) =>
      NtnTypeVar(
        scl,
        NtnTypeVarConstr(
          if is_only_in_constr {
            NtnAlwaysConstr
          } else {
            NtnConstrForConstrAndPatternForPattern
          },
        ),
      )
    // Different way of parsing binders, maybe interpreted also as constr,
    // but conventionally internally binders
    ETIdent =>
      NtnTypeVar(
        scl,
        NtnTypeVarPattern(NtnBinderParsedAsSomeBinderKind(AsIdent)),
      )
    ETName =>
      NtnTypeVar(
        scl,
        NtnTypeVarPattern(NtnBinderParsedAsSomeBinderKind(AsName)),
      )
    // Parsed as ident/pattern, primarily interpreted as binder; maybe strict
    // at printing
    ETPattern(ppstrict, _) =>
      NtnTypeVar(
        scl,
        NtnTypeVarPattern(
          NtnBinderParsedAsSomeBinderKind(
            if ppstrict {
              AsStrictPattern
            } else {
              AsAnyPattern
            },
          ),
        ),
      )
    ETBinder(_) => NtnTypeVar(scl, NtnTypeVarPattern(NtnBinderParsedAsBinder))
    // Others
    ETBigint | ETGlobal =>
      NtnTypeVar(scl, NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern))
  }
}

///|
/// [entry_relative_level_of_constr_prod_entry from_level typ]
fn msyn_entry_relative_level_of_constr_prod_entry(
  from_level : @interp.NotationEntryLevel,
  x : @parsing.ConstrEntryKey,
) -> @interp.NotationEntryRelativeLevel raise {
  match x {
    ETConstr(entry, _, (_, y)) => {
      let side = match y {
        BorderProd(side, _) => Some(side)
        _ => None
      }
      {
        notation_subentry: entry,
        notation_relative_level: msyn_precedence_of_entry_type(from_level, x),
        notation_position: side,
      }
    }
    _ => @interp.constr_some_level
  }
}

///|
/// [make_internalization_vars maintyps etyps]
fn msyn_make_internalization_vars(
  maintyps : @list.List[@interp.NotationRawType[String]],
  etyps : @list.List[(String, @parsing.ConstrEntryKey)],
) -> @sorted_map.SortedMap[String, @interp.NotationVarInternalizationType] {
  // [make_internalization_var f etyps typs typ], on the regular
  // representation of [notation_raw_type] (the pairs of [f] are the leaves)
  fn make_var(
    typs : @sorted_map.SortedMap[String, @interp.NotationVarInternalizationType],
    typ : @interp.NotationRawType[String],
  ) -> @sorted_map.SortedMap[String, @interp.NotationVarInternalizationType] {
    match typ {
      NtnRawTypeVar(x) =>
        match msyn_leaf_names(x) {
          Empty => abort("Metasyntax.make_internalization_var: assert false")
          More(mainname, tail=_) as allnames => {
            let t = match msyn_assoc(mainname, etyps) {
              Some(e) => msyn_internalization_type_of_entry_type(e)
              None => msyn_default_interp_type
            }
            allnames.fold(init=typs, (typs, x) => typs.insert(x, t))
          }
        }
      NtnRawTypeVarList(typ) => make_var(typs, typ)
      NtnRawTypeVarTuple(typl) => typl.fold(init=typs, make_var)
    }
  }

  maintyps.fold(init=@sorted_map.SortedMap::empty(), make_var)
}

///|
/// [Id.Map.find] on a variable known to be bound.
fn[V] msyn_find_var(x : String, m : @sorted_map.SortedMap[String, V]) -> V {
  match m.get(x) {
    Some(v) => v
    None => abort("Metasyntax: Id.Map.find: Not_found (\{x})")
  }
}

///|
/// [make_interpretation_vars ?default_if_binding maintypes (entry,_)
/// i_varscopes sy_typs]
fn msyn_make_interpretation_vars(
  default_if_binding~ : @interp.NotationBinderKind = AsName,
  maintypes : @list.List[@interp.NotationRawType[String]],
  level : @interp.Level,
  i_varscopes : @sorted_map.SortedMap[
    String,
    (
      Bool,
      @list.List[(@interp.DelimiterDepth, String)],
      @sorted_set.SortedSet[String],
      Bool,
    ),
  ],
  sy_typs : @list.List[(String, @parsing.ConstrEntryKey)],
) -> @list.List[@interp.NotationVarType] raise {
  let entry = level.0
  fn aux(t : @interp.NotationRawType[String]) -> @interp.NotationVarType raise {
    match t {
      NtnRawTypeVar(NtnRawLeaf(x)) => {
        let (used_as_binder, xscope, ntn_binding_ids, is_only_in_constr) = msyn_find_var(
          x, i_varscopes,
        )
        let sy_typ = msyn_assoc_exn(x, sy_typs)
        let entry = msyn_entry_relative_level_of_constr_prod_entry(
          entry, sy_typ,
        )
        msyn_make_interp_atom_type(
          used_as_binder,
          default_if_binding,
          ((entry, xscope), ntn_binding_ids),
          is_only_in_constr,
          sy_typ,
        )
      }
      NtnRawTypeVar(NtnRawPair(_, _)) =>
        abort("Metasyntax.make_interpretation_vars: ill-formed raw type")
      NtnRawTypeVarTuple(typl) => NtnTypeVarTuple(typl.map(aux))
      NtnRawTypeVarList(NtnRawTypeVar(NtnRawPair(NtnRawLeaf(x), NtnRawLeaf(y)))) => {
        // Maybe binders
        let (used_as_binder_x, xscope, ntn_binding_ids1, _) = msyn_find_var(
          x, i_varscopes,
        )
        let (used_as_binder_y, yscope, ntn_binding_ids2, _) = msyn_find_var(
          y, i_varscopes,
        )
        if used_as_binder_x != used_as_binder_y {
          @lib.user_err(
            @lib.str("The two ends ") +
            @lib.str(x) +
            @lib.str(" and ") +
            @lib.str(y) +
            @lib.strbrk(
              " of a recursive notation are not both used consistently in binding position.",
            ),
          )
        }
        if !@interp.subscopes_eq(xscope, yscope) {
          @lib.user_err(
            @lib.str("The two ends ") +
            @lib.str(x) +
            @lib.str(" and ") +
            @lib.str(y) +
            @lib.strbrk(
              " of a recursive notation are not both used consistently in the same scope.",
            ),
          )
        }
        if !@interp.subscopes_eq(xscope, yscope) {
          msyn_error_not_same_scope(x, y)
        }
        // Note: binding_ids should currently be the same, and even with
        // eventually more complex notations, such as e.g.
        //  Notation "!! x .. y , P .. Q" := (fun x => (P, .. (fun y => (Q, True)) ..)).
        // each occurrence of the recursive notation variables may have its
        // own binders. So the following test is currently useless
        if ntn_binding_ids1.to_array() != ntn_binding_ids2.to_array() {
          msyn_error_not_same_binding_ids(
            x, y, ntn_binding_ids1, ntn_binding_ids2,
          )
        }
        let sy_typ = msyn_assoc_exn(x, sy_typs)
        let entry = msyn_entry_relative_level_of_constr_prod_entry(
          entry, sy_typ,
        )
        msyn_make_interp_atom_type_rec(
          used_as_binder_y,
          default_if_binding,
          ((entry, yscope), ntn_binding_ids2),
          sy_typ,
        )
      }
      NtnRawTypeVarList(_) => abort("Failure: TODO: nested recursive patterns")
    }
  }

  maintypes.map(aux)
}

///|
/// [check_rule_productivity l]
fn msyn_check_rule_productivity(l : @list.List[@interp.Symbol]) -> Unit raise {
  if l.all(s => s is (NonTerminal(_) | Break(_))) {
    @lib.user_err(@lib.str("A notation must include at least one symbol."))
  }
  if l.filter(s => !(s is Break(_))) is More(SProdList(_, _), tail=_) {
    @lib.user_err(
      @lib.str("A recursive notation must start with at least one symbol."),
    )
  }
}

///|
/// [warn_notation_bound_to_variable]
let msyn_warn_notation_bound_to_variable : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="notation-bound-to-variable",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.strbrk(
      "This notation will not be used for printing as it is bound to a single variable.",
    )
  },
)

///|
/// [warn_non_reversible_notation]
let msyn_warn_non_reversible_notation : @lib.WarnMsg[
  @interp.ReversibilityStatus,
] = @lib.CWarnings::create(
  name="non-reversible-notation",
  category=@lib.CoreCategories::parsing(),
  r => {
    match r {
      APrioriReversible =>
        abort("Metasyntax.warn_non_reversible_notation: assert false")
      Forgetful({ forget_ltac: ltac, forget_volatile_cast: cast, }) => {
        let what : Array[String] = []
        if ltac {
          what.push("Ltac expressions")
        }
        if cast {
          what.push("volatile casts")
        }
        @lib.strbrk("This notation contains ") +
        @lib.prlist_with_sep(
          () => @lib.strbrk(" and "),
          @lib.str,
          @list.List(what),
        ) +
        @lib.str(":") +
        @lib.spc() +
        @lib.str("it will not be used for printing.")
      }
      NonInjective(ids) => {
        let n = ids.length()
        @lib.strbrk(@clib.CString::plural(n, "Variable")) +
        @lib.spc() +
        @lib.pr_enum(@lib.str, ids) +
        @lib.spc() +
        @lib.strbrk(if n > 1 { "do" } else { "does" }) +
        @lib.str(" not occur in the right-hand side.") +
        @lib.spc() +
        @lib.strbrk(
          "The notation will not be used for printing as it is not reversible.",
        )
      }
    }
  },
)

///|
/// [is_coercion level typs]
fn msyn_is_coercion(
  level : @interp.Level?,
  typs : @list.List[(String, @parsing.ConstrEntryKey)],
) -> @interp.EntryCoercionKind? raise {
  match (level, typs) {
    (Some((entry, _)), More((_, e), tail=Empty)) => {
      let custom = entry.notation_entry
      let n = entry.notation_level
      match (e, custom) {
        (ETConstr(_, _, _), _) => {
          let entry_relative = msyn_entry_relative_level_of_constr_prod_entry(
            entry, e,
          )
          if @interp.is_coercion(entry, entry_relative) {
            Some(IsEntryCoercion(entry, entry_relative))
          } else {
            None
          }
        }
        (ETGlobal, InCustomEntry(s)) => Some(IsEntryGlobal(s, n))
        (ETIdent, InCustomEntry(s)) => Some(IsEntryIdent(s, n))
        _ => None
      }
    }
    (Some(_), _) => abort("Metasyntax.is_coercion: assert false")
    (None, _) => None
  }
}

///|
/// [printability level typs vars onlyparsing reversibility c]
fn msyn_printability(
  level : @interp.Level?,
  typs : @list.List[(String, @parsing.ConstrEntryKey)],
  vars : @list.List[(String, @interp.NotationVarType)],
  onlyparsing : Bool,
  reversibility : @interp.ReversibilityStatus,
  c : @interp.NotationConstr,
) -> (Bool, @interp.EntryCoercionKind?) raise {
  match c {
    NVar(id) if reversibility == APrioriReversible && msyn_mem_assoc(id, vars) => {
      let coe = msyn_is_coercion(level, typs)
      let onlyparsing = if !onlyparsing && coe is None {
        msyn_warn_notation_bound_to_variable.warn(())
        true
      } else {
        onlyparsing
      }
      (onlyparsing, coe)
    }
    _ =>
      (
        if !onlyparsing && reversibility != APrioriReversible {
          msyn_warn_non_reversible_notation.warn(reversibility)
          true
        } else {
          onlyparsing
        },
        None,
      )
  }
}

///|
/// [warn_closed_notation_not_level_0]
let msyn_warn_closed_notation_not_level_0 : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="closed-notation-not-level-0",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.strbrk(
      "Closed notations (i.e. starting and ending with a terminal symbol) should usually be at level 0 (default).",
    )
  },
)

///|
/// [warn_level_0_notation_not_closed]
let msyn_warn_level_0_notation_not_closed : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="level-0-notation-not-closed",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.strbrk(
      "Notations at level 0 should be closed (first and last symbols should be terminal symbols).",
    )
  },
)

///|
/// [warn_postfix_notation_not_level_1]
let msyn_warn_postfix_notation_not_level_1 : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="postfix-notation-not-level-1",
  category=@lib.CoreCategories::parsing(),
  _ => {
    @lib.strbrk(
      "Postfix notations (i.e. starting with a nonterminal symbol and ending with a terminal symbol) should usually be at level 1 (default).",
    )
  },
)

///|
/// A message printed by [Flags.if_verbose (Feedback.msg_info ?loc:None)].
fn msyn_verbose_info(s : String) -> () -> Unit raise {
  () => {
    @lib.Flags::if_verbose(pp => @lib.Feedback::msg_info(pp), @lib.strbrk(s))
  }
}

///|
/// [find_precedence custom lev etyps symbols onlyprint]
fn msyn_find_precedence(
  custom : @interp.NotationEntry,
  lev : Int32?,
  etyps : @list.List[
    (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
  ],
  symbols : @list.List[@interp.Symbol],
  onlyprint : Bool,
) -> (@list.List[() -> Unit raise], Int32) raise {
  let first_symbol : @interp.Symbol? = symbols.find(s => !(s is Break(_)))
  fn last_is_terminal() -> Bool {
    let mut b = false
    for s in symbols {
      match s {
        Break(_) => ()
        Terminal(_) => b = true
        _ => b = false
      }
    }
    b
  }

  let (msgs, lev) : (@list.List[() -> Unit raise], Int32) = match first_symbol {
    None => (@list.List([]), 0)
    Some(NonTerminal(x)) => {
      let (msgs, lev) : (@list.List[() -> Unit raise], Int32?) = match
        (last_is_terminal(), lev) {
        (false, _) => (@list.List([]), lev)
        (true, None) =>
          (
            @list.List([
              msyn_verbose_info("Setting postfix notation at level 1."),
            ]),
            Some(1),
          )
        (true, Some(1)) => (@list.List([]), Some(1))
        (true, Some(n)) =>
          (
            @list.List([() => msyn_warn_postfix_notation_not_level_1.warn(())]),
            Some(n),
          )
      }
      fn check_level() -> (@list.List[() -> Unit raise], Int32) raise {
        if onlyprint {
          match lev {
            None =>
              @lib.user_err(
                @lib.str(
                  "Explicit level needed in only-printing mode when the level of the leftmost non-terminal is given.",
                ),
              )
            Some(l) => (msgs, l)
          }
        } else {
          @lib.user_err(
            @lib.str(
              "The level of the leftmost non-terminal cannot be changed.",
            ),
          )
        }
      }

      match msyn_assoc(x, etyps) {
        Some(e) =>
          match (e, custom) {
            (ETConstr(s, _, NumLevel(_) | NextLevel), s2) if @interp.notation_entry_eq(
                s, s2,
              ) => check_level()
            (ETIdent | ETName | ETBigint | ETGlobal, _) =>
              match lev {
                None =>
                  (
                    @list.List([
                      msyn_verbose_info("Setting notation at level 0."),
                    ]),
                    0,
                  )
                Some(0) => (msgs, 0)
                _ =>
                  @lib.user_err(
                    @lib.str(
                      "A notation starting with an atomic expression must be at level 0.",
                    ),
                  )
              }
            (ETPattern(_, _) | ETBinder(_), InConstrEntry) if !onlyprint =>
              // Don't know exactly if we can make sense of this case
              @lib.user_err(
                @lib.str(
                  "Binders or patterns not supported in leftmost position.",
                ),
              )
            (ETPattern(_, _) | ETBinder(_) | ETConstr(_, _, _), _) =>
              // Give a default ?
              match lev {
                None => @lib.user_err(@lib.str("Need an explicit level."))
                Some(l) => (msgs, l)
              }
          }
        None =>
          match lev {
            None =>
              @lib.user_err(
                @lib.str(
                  "A left-recursive notation must have an explicit level.",
                ),
              )
            Some(l) => (msgs, l)
          }
      }
    }
    Some(Terminal(_)) if last_is_terminal() =>
      match lev {
        None =>
          (@list.List([msyn_verbose_info("Setting notation at level 0.")]), 0)
        Some(0) => (@list.List([]), 0)
        Some(n) =>
          (
            @list.List([() => msyn_warn_closed_notation_not_level_0.warn(())]),
            n,
          )
      }
    Some(_) =>
      match lev {
        None => @lib.user_err(@lib.str("Cannot determine the level."))
        Some(l) => (@list.List([]), l)
      }
  }
  if lev != 0 {
    (msgs, lev)
  } else {
    match (first_symbol, last_is_terminal(), symbols) {
      // no warning for closed notations
      (Some(Terminal(_)), true, _)
      // nor for particular cases "" and "x"
      | (_, _, Empty | More(_, tail=Empty)) => (msgs, lev)
      _ =>
        (
          msgs.concat(
            @list.List([() => msyn_warn_level_0_notation_not_closed.warn(())]),
          ),
          lev,
        )
    }
  }
}

///|
/// [check_curly_brackets_notation_exists ()]
fn msyn_check_curly_brackets_notation_exists() -> Unit raise {
  ignore(@interp.level_of_notation(@interp.mk_ntn_in_constr("{ _ }"))) catch {
    _ =>
      @lib.user_err(
        @lib.str(
          "Notations involving patterns of the form \"{ _ }\" are treated \nspecially and require that the notation \"{ _ }\" is already reserved.",
        ),
      )
  }
}

///|
/// [skip_break acc l] of [remove_curly_brackets]
fn msyn_skip_break(
  l : @list.List[@interp.Symbol],
) -> (@list.List[@interp.Symbol], @list.List[@interp.Symbol]) {
  let acc : Array[@interp.Symbol] = []
  let mut l = l
  while l is More(Break(_) as br, tail~) {
    acc.push(br)
    l = tail
  }
  (@list.List(acc), l)
}

///|
/// [aux deb l] of [remove_curly_brackets]
fn msyn_remove_curly_aux(
  deb : Bool,
  l : @list.List[@interp.Symbol],
) -> @list.List[@interp.Symbol] raise {
  match l {
    Empty => @list.List([])
    More(Terminal("{") as t1, tail=l) => {
      let (br, next) = msyn_skip_break(l)
      match next {
        More(NonTerminal(_) as x, tail=l2) => {
          let (br2, next2) = msyn_skip_break(l2)
          match next2 {
            More(Terminal("}") as t2, tail=l3) =>
              if deb && l3.is_empty() {
                @list.List([t1, x, t2])
              } else {
                msyn_check_curly_brackets_notation_exists()
                msyn_remove_curly_aux(false, l3).prepend(x)
              }
            l1 => {
              let rest = msyn_remove_curly_aux(false, l1)
              br.concat(br2.concat(rest).prepend(x)).prepend(t1)
            }
          }
        }
        l0 => msyn_remove_curly_aux(false, l0).prepend(t1)
      }
    }
    More(x, tail=l) => msyn_remove_curly_aux(false, l).prepend(x)
  }
}

///|
/// [remove_curly_brackets l]: remove patterns of the form "{ _ }", unless it
/// is the "{ _ }" notation.
fn msyn_remove_curly_brackets(
  l : @list.List[@interp.Symbol],
) -> @list.List[@interp.Symbol] raise {
  msyn_remove_curly_aux(true, l)
}

///|
/// [has_implicit_format symbols]
fn msyn_has_implicit_format(symbols : @list.List[@interp.Symbol]) -> Bool {
  symbols.any(s => s is Break(_))
}

///|
/// [syn_pa_data]: because of the special treatment for { }, the grammar
/// rule sent to the parser may be different than what the user sees; e.g.
/// for "{ A } + { B }", it is "A + B" which is sent to the parser.
priv struct MsynSynPaData {
  ntn_for_grammar : @interp.Notation
  prec_for_grammar : @interp.Level
  typs_for_grammar : @list.List[@parsing.ConstrEntryKey]
  need_squash : Bool
  needs_hack : Bool
}

///|
/// [SynData.subentry_types]
type MsynSubentryTypes = @list.List[(String, @parsing.ConstrEntryKey)]

///|
/// [SynData.syn_data]
priv struct MsynSynData {
  // XXX: Callback to printing, must remove
  msgs : @list.List[() -> Unit raise]
  // Notation data for parsing
  level : @interp.Level
  subentries : MsynSubentryTypes
  pa_syntax_data : (MsynSubentryTypes, @list.List[@interp.Symbol])
  pp_syntax_data : (MsynSubentryTypes, @list.List[@interp.Symbol])
  not_data : MsynSynPaData
}

///|
/// [find_subentry_types from n assoc etyps symbols]
fn msyn_find_subentry_types(
  from : @interp.NotationEntry,
  n : Int32,
  assoc : @gramlib.GAssoc?,
  etyps : @list.List[
    (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
  ],
  symbols : @list.List[@interp.Symbol],
) -> (MsynSubentryTypes, @list.List[@interp.EntryRelativeLevel]) raise {
  let typs = msyn_find_symbols(
    BorderProd(Left, assoc),
    InternalProd,
    BorderProd(Right, assoc),
    symbols,
  )
  let sy_typs = typs.map(t => msyn_set_entry_type(from, n, etyps, t))
  let prec = sy_typs.map(t => msyn_assoc_of_type(from, n, t))
  (sy_typs, prec)
}

///|
/// [custom_entry_locality]: if the entry is present then local.
let msyn_custom_entry_locality : Ref[@sorted_set.SortedSet[@library.CustomName]] = @library.Summary::ref_(
  stage=Synterp,
  name="LOCAL-CUSTOM-ENTRY",
  @sorted_set.SortedSet::empty(),
)

///|
/// [locality_of_custom_entry s]
fn msyn_locality_of_custom_entry(s : @library.CustomName) -> Bool {
  msyn_custom_entry_locality.val.contains(s)
}

///|
/// [check_locality_compatibility local custom sy_typs]
fn msyn_check_locality_compatibility(
  local_ : Bool,
  custom : @interp.NotationEntry,
  sy_typs : MsynSubentryTypes,
) -> Unit raise {
  if !local_ {
    let subcustom = sy_typs.filter_map(p => {
      match p.1 {
        ETConstr(InCustomEntry(s), _, _) => Some(s)
        _ => None
      }
    })
    let allcustoms = match custom {
      InCustomEntry(s) => subcustom.prepend(s)
      _ => subcustom
    }
    // [List.uniquize]
    let seen : Array[@library.CustomName] = []
    for s in allcustoms {
      if !seen.contains(s) {
        seen.push(s)
      }
    }
    for s in seen {
      if msyn_locality_of_custom_entry(s) {
        @lib.user_err(
          @lib.strbrk(
            "Notation has to be declared local as it depends on custom entry ",
          ) +
          msyn_pr_custom(s) +
          @lib.strbrk(" which is local."),
        )
      }
    }
  }
}

///|
/// [longest_common_prefix_level ntn]
fn msyn_longest_common_prefix_level(
  ntn : @interp.Notation,
) -> (@interp.Notation, Int32, @list.List[@interp.EntryRelativeLevel])? raise {
  match @parsing.longest_common_prefix(ntn) {
    None => None
    Some((ntn, sz)) => {
      let (level, levels) = msyn_level_firstn(
        sz,
        @interp.level_of_notation(ntn),
      )
      Some((ntn, level.notation_level, levels))
    }
  }
}

///|
/// [default_prefix_level ntn_prefix lev]
fn msyn_default_prefix_level(
  ntn_prefix : (@interp.Notation, Int32, @list.List[@interp.EntryRelativeLevel])?,
  lev : Int32?,
) -> Int32? {
  match lev {
    Some(n) => Some(n)
    None =>
      match ntn_prefix {
        None => None
        Some((prefix, level, _)) => {
          @lib.Flags::if_verbose(
            pp => @lib.Feedback::msg_info(pp),
            @lib.strbrk("Setting notation at level ") +
            @lib.int(level) +
            @lib.spc() +
            @lib.str("to match previous notation with longest common prefix:") +
            @lib.spc() +
            @lib.str("\"") +
            @lib.str(prefix.ntn_key) +
            @lib.str("\"."),
          )
          Some(level)
        }
      }
  }
}

///|
/// [default_prefix_level_subentries ntn ntn_prefix symbols etyps]
fn msyn_default_prefix_level_subentries(
  ntn : @interp.Notation,
  ntn_prefix : (@interp.Notation, Int32, @list.List[@interp.EntryRelativeLevel])?,
  symbols : @list.List[@interp.Symbol],
  etyps : @list.List[
    (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
  ],
) -> @list.List[
  (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
] {
  match ntn_prefix {
    None => etyps
    Some((prefix, from_level, levels)) => {
      fn default_entry(
        etyps : @list.List[
          (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
        ],
        xl : (String, @interp.EntryRelativeLevel),
      ) -> @list.List[
        (String, @parsing.SimpleConstrProdEntryKey[@library.CustomName]),
      ] {
        let (x, l) = xl
        let l2 : @parsing.ProductionLevel = match l {
          LevelLt(n) if n == from_level => NextLevel
          LevelLe(n) | LevelLt(n) => NumLevel(n)
          LevelSome => DefaultLevel
        }
        let e : @parsing.SimpleConstrProdEntryKey[@library.CustomName] = match
          msyn_assoc(x, etyps) {
          Some(e) => e
          None => ETConstr(ntn.ntn_entry, None, DefaultLevel)
        }
        match (l2, e) {
          (NumLevel(_) | NextLevel, ETConstr(n, b, DefaultLevel)) => {
            @lib.Flags::if_verbose(
              pp => @lib.Feedback::msg_info(pp),
              @lib.strbrk("Setting ") +
              @lib.str(x) +
              @lib.str(" ") +
              msyn_pr_arg_level(from_level, (l, e)) +
              @lib.spc() +
              @lib.str("to match previous notation with longest common prefix:") +
              @lib.spc() +
              @lib.str("\"") +
              @lib.str(prefix.ntn_key) +
              @lib.str("\"."),
            )
            msyn_remove_assoc(x, etyps).prepend((x, ETConstr(n, b, l2)))
          }
          _ => etyps
        }
      }

      fn aux(
        levs : @list.List[@interp.EntryRelativeLevel],
        symbs : @list.List[@interp.Symbol],
      ) -> @list.List[(String, @interp.EntryRelativeLevel)] {
        match (levs, symbs) {
          (Empty, _) | (_, Empty) | (_, More(SProdList(_, _), tail=_)) =>
            @list.List([])
          // not handling recursive notations
          (_, More(Terminal(_) | Break(_), tail=symbs)) => aux(levs, symbs)
          (More(l, tail=levs), More(NonTerminal(x), tail=symbs)) =>
            aux(levs, symbs).prepend((x, l))
        }
      }

      let levels = match (levels, symbols) {
        // don't mess up with level of left border terminal
        (More(_, tail=levs), More(NonTerminal(_), tail=symbs)) =>
          aux(levs, symbs)
        (levs, symbs) => aux(levs, symbs)
      }
      levels.fold(init=etyps, default_entry)
    }
  }
}

///|
/// [List.equal]
fn[A] msyn_list_equal(
  eq : (A, A) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool {
  msyn_for_all2eq(eq, l1, l2)
}

///|
/// [compute_syntax_data ~local main_data notation_symbols ntn mods]
fn msyn_compute_syntax_data(
  local_~ : Bool,
  main_data : NotationMainData,
  notation_symbols : @interp.NotationSymbols,
  ntn : @interp.Notation,
  mods : MsynNotationModifier,
) -> MsynSynData raise {
  if !main_data.itemscopes.is_empty() {
    @lib.user_err(@lib.str("General notations don't support 'in scope'."))
  }
  let maintypes = notation_symbols.maintypes
  let symbols = notation_symbols.symbols
  let assoc = match mods.assoc {
    None => Some(@gramlib.GAssoc::NonA)
    a => a
  }
  msyn_check_useless_entry_types(maintypes, mods.etyps)

  // Notations for interp and grammar
  let ntn_prefix = msyn_longest_common_prefix_level(ntn)
  let level = msyn_default_prefix_level(ntn_prefix, mods.level)
  let (msgs, n) = msyn_find_precedence(
    main_data.entry,
    level,
    mods.etyps,
    symbols,
    main_data.onlyprinting,
  )
  let ntn_prefix = if n == 200 {
    match ntn_prefix {
      // binder_constr backwards compat hack: pretend that the prefix was
      // found at level 200 if this notation was declared at level 200 and
      // the prefix was at level 10 (n = 200 only if mods.level = Some 200).
      Some((prefix, plevel, args)) =>
        if plevel == 10 {
          Some((prefix, 200, args))
        } else {
          Some((prefix, plevel, args))
        }
      None => None
    }
  } else {
    ntn_prefix
  }
  let symbols_for_grammar = if main_data.entry is InConstrEntry {
    msyn_remove_curly_brackets(symbols)
  } else {
    symbols
  }
  let need_squash = !msyn_list_equal(
    @interp.symbol_eq, symbols, symbols_for_grammar,
  )
  let ntn_for_grammar = if need_squash {
    @interp.make_notation_key(main_data.entry, symbols_for_grammar)
  } else {
    ntn
  }
  if main_data.entry is InConstrEntry && !main_data.onlyprinting {
    msyn_check_rule_productivity(symbols_for_grammar)
  }
  // To globalize...
  let etyps = msyn_default_prefix_level_subentries(
    ntn,
    ntn_prefix,
    symbols,
    mods.etyps,
  )
  let etyps = msyn_join_types(maintypes, etyps)
  let (sy_typs, prec) = msyn_find_subentry_types(
    main_data.entry,
    n,
    assoc,
    etyps,
    symbols,
  )
  let (sy_typs_for_grammar, prec_for_grammar) = if need_squash {
    msyn_find_subentry_types(
      main_data.entry,
      n,
      assoc,
      etyps,
      symbols_for_grammar,
    )
  } else {
    (sy_typs, prec)
  }
  msyn_check_locality_compatibility(local_, main_data.entry, sy_typs)
  let pa_sy_data = (sy_typs_for_grammar, symbols_for_grammar)
  let pp_sy_data = (sy_typs, symbols)
  let needs_hack = match (main_data.entry, n, sy_typs_for_grammar) {
    (
      _,
      _,
      More((_, ETConstr(InConstrEntry, _, (_, BorderProd(Left, _)))), tail=_),
    ) => false
    (InConstrEntry, 200, _) => true
    _ => false
  }
  let sy_fulldata : MsynSynPaData = {
    ntn_for_grammar,
    prec_for_grammar: (
      { notation_entry: main_data.entry, notation_level: n, },
      prec_for_grammar,
    ),
    typs_for_grammar: sy_typs_for_grammar.map(x => x.1),
    need_squash,
    needs_hack,
  }

  // Return relevant data for interpretation and for parsing/printing
  {
    msgs,
    level: ({ notation_entry: main_data.entry, notation_level: n, }, prec),
    subentries: sy_typs,
    pa_syntax_data: pa_sy_data,
    pp_syntax_data: pp_sy_data,
    not_data: sy_fulldata,
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(msyn_warn_incompatible_level)
  @clib.keep_alive(msyn_warn_prefix_incompatible_level)
  @clib.keep_alive(msyn_in_syntax_extension)
  @clib.keep_alive(msyn_warn_only_parsing_reserved_notation)
  @clib.keep_alive(msyn_warn_only_parsing_discarded_format)
  @clib.keep_alive(msyn_warn_irrelevant_format)
  @clib.keep_alive(msyn_warn_closed_notation_not_level_0)
  @clib.keep_alive(msyn_warn_level_0_notation_not_closed)
  @clib.keep_alive(msyn_warn_postfix_notation_not_level_1)
  @clib.keep_alive(msyn_custom_entry_locality)
}
