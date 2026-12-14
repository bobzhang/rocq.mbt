// Port of plugins/ltac2/tac2extravals.ml (continued): the built-in
// notation entries (syntax classes). See tac2extravals.mbt for the
// deviations.

///|
fn[G : @clib.VoCodec] t2extravals_add_syntax_class_full(
  s : String,
  f : SyntaxClassDecl[G],
) -> Unit {
  register_syntax_class(s, f)
}

///|
fn[G : @clib.VoCodec] t2extravals_add_syntax_class(
  s : String,
  intern : (@list.List[Sexpr]) -> G raise,
  f : (G) -> SyntaxClassRule raise,
) -> Unit {
  t2extravals_add_syntax_class_full(s, {
    intern_synclass: s => (no_used_levels, intern(s)),
    interp_synclass: s => f(s),
  })
}

///|
fn[A] t2extravals_syntax_class_fail(
  s : String,
  args : @list.List[Sexpr],
) -> A raise {
  let args = @lib.str("(") +
    @lib.prlist_with_sep(() => @lib.str(", "), pr_syntax_class, args) +
    @lib.str(")")
  @lib.CErrors::user_err(
    @lib.str("Invalid arguments ") +
    args +
    @lib.str(" in syntactic class ") +
    @lib.str(s),
  )
}

///|
fn t2extravals_q_unit() -> RawTacexpr {
  @lib.CAst::make(CTacCst(AbsKn(Tuple(0))))
}

///|
fn[A] t2extravals_add_expr_syntax_class0(
  name : String,
  entry : SyntaxEntry[A],
  f : (A) -> RawTacexpr raise,
) -> Unit {
  t2extravals_add_syntax_class(
    name,
    arg => {
      match arg {
        Empty => ()
        arg => t2extravals_syntax_class_fail(name, arg)
      }
    },
    _ => syntax_rule(Syntax::nterm(entry), f),
  )
}

///|
fn[A] t2extravals_add_expr_syntax_class(
  name : String,
  entry : @parsing.Entry[A],
  f : (A) -> RawTacexpr raise,
) -> Unit {
  // XXX name for register_entry?
  let entry = Syntax::register_entry(entry)
  t2extravals_add_expr_syntax_class0(name, entry, f)
}

///|
fn[A, B] t2extravals_add_generic_syntax_class(
  s : String,
  entry : SyntaxEntry[A],
  arg : ArgTag[A, B],
) -> Unit {
  t2extravals_add_expr_syntax_class0(s, entry, x => {
    @lib.CAst::make(CTacExt(arg.inj_raw(x)))
  })
}

///|
/// [list0] / [list1]
fn t2extravals_add_list_syntax_class(
  name : String,
  list : (String?, Syntax[SynValue]) -> Syntax[@list.List[SynValue]],
) -> Unit {
  t2extravals_add_syntax_class_full(name, {
    intern_synclass: args => {
      match args {
        More(tok, tail=Empty) => {
          let (used, subclass) = intern_syntax_class(tok)
          (used, (subclass, None))
        }
        More(tok, tail=More(SexprStr({ v: str, .. }), tail=Empty)) => {
          let (used, subclass) = intern_syntax_class(tok)
          (used, (subclass, Some(str)))
        }
        arg => t2extravals_syntax_class_fail(name, arg)
      }
    },
    interp_synclass: p => {
      let (subclass, sep) = p
      let rule = interp_syntax_class(subclass)
      let syntax_class = list(sep, rule.rule_syntax)
      let act = rule.rule_act
      let act = (l : @list.List[SynValue]) => quote_of_list(act, l)
      syntax_rule(syntax_class, act)
    },
  })
}

///|
/// The syntax classes [keyword] to [thunk], in source order.
fn init_tac2extravals_2() -> Unit {
  t2extravals_add_syntax_class(
    "keyword",
    arg => {
      match arg {
        More(SexprStr({ v: s, .. }), tail=Empty) => s
        arg => t2extravals_syntax_class_fail("keyword", arg)
      }
    },
    s => {
      let syntax_class = Syntax::token(@parsing.Tok::pkeyword(s))
      syntax_rule(syntax_class, _ => t2extravals_q_unit())
    },
  )
  t2extravals_add_syntax_class(
    "terminal",
    arg => {
      match arg {
        More(SexprStr({ v: s, .. }), tail=Empty) => s
        arg => t2extravals_syntax_class_fail("terminal", arg)
      }
    },
    s => {
      let syntax_class = Syntax::token(@parsing.CLexer::terminal(s))
      syntax_rule(syntax_class, _ => t2extravals_q_unit())
    },
  )
  t2extravals_add_list_syntax_class("list0", (sep, s) => {
    match sep {
      None => Syntax::list0(s)
      Some(sep) => Syntax::list0(sep~, s)
    }
  })
  t2extravals_add_list_syntax_class("list1", (sep, s) => {
    match sep {
      None => Syntax::list1(s)
      Some(sep) => Syntax::list1(sep~, s)
    }
  })
  t2extravals_add_syntax_class_full("opt", {
    intern_synclass: args => {
      match args {
        More(tok, tail=Empty) => {
          let (used, subclass) = intern_syntax_class(tok)
          (used, subclass)
        }
        arg => t2extravals_syntax_class_fail("opt", arg)
      }
    },
    interp_synclass: subclass => {
      let rule = interp_syntax_class(subclass)
      let syntax_class = Syntax::opt(rule.rule_syntax)
      let act = rule.rule_act
      let act = (opt : SynValue?) => {
        match opt {
          None => @lib.CAst::make(CTacCst(AbsKn(Other(refs_c_none))))
          Some(x) =>
            @lib.CAst::make(
              CTacApp(
                @lib.CAst::make(CTacCst(AbsKn(Other(refs_c_some)))),
                @list.List([act(x)]),
              ),
            )
        }
      }
      syntax_rule(syntax_class, act)
    },
  })
  t2extravals_add_syntax_class(
    "self",
    arg => {
      match arg {
        Empty => ()
        arg => t2extravals_syntax_class_fail("self", arg)
      }
    },
    _ => {
      let syntax_class = Syntax::self_()
      syntax_rule(syntax_class, tac => tac)
    },
  )
  t2extravals_add_syntax_class(
    "next",
    arg => {
      match arg {
        Empty => ()
        arg => t2extravals_syntax_class_fail("next", arg)
      }
    },
    _ => {
      let syntax_class = Syntax::next()
      syntax_rule(syntax_class, tac => tac)
    },
  )
  t2extravals_add_syntax_class(
    "tactic",
    arg => {
      match arg {
        // Default to level 5 parsing
        Empty => 5
        More(SexprInt({ v: n, .. }), tail=Empty) => {
          if n < 0 || n > 6 {
            t2extravals_syntax_class_fail("tactic", arg)
          }
          n
        }
        arg => t2extravals_syntax_class_fail("tactic", arg)
      }
    },
    lev => {
      let syntax_class = Syntax::nterml(Syntax::ltac2_expr(), lev.to_string())
      syntax_rule(syntax_class, tac => tac)
    },
  )
  t2extravals_add_syntax_class_full("thunk", {
    intern_synclass: args => {
      match args {
        More(tok, tail=Empty) => {
          let (used, subclass) = intern_syntax_class(tok)
          (used, subclass)
        }
        arg => t2extravals_syntax_class_fail("thunk", arg)
      }
    },
    interp_synclass: subclass => {
      let rule = interp_syntax_class(subclass)
      let act = rule.rule_act
      let act = (e : SynValue) => quote_thunk(act(e))
      syntax_rule(rule.rule_syntax, act)
    },
  })
}

///|
/// [warn_unqualified_delimiters]
let t2extravals_warn_unqualified_delimiters : @lib.WarnMsg[
  (String, @list.List[String]),
] = {
  let w = @lib.CWarnings::create_warning(
    name="deprecated-ltac2-unqualified-delimiters",
    from=[
      @lib.CoreCategories::ltac2(),
      @lib.Deprecation::get_generic_cat("9.2"),
    ],
  )
  @lib.CWarnings::create_in(w, p => {
    let (s, delims) = p
    let delims = () => {
      @lib.prlist_with_sep(@lib.pr_comma, @lib.str, delims.rev())
    }
    @lib.str("Delimiter arguments to ") +
    @lib.str(s) +
    @lib.str(" must be qualified using \"delimiters\"") +
    @lib.fnl() +
    @lib.str("(e.g. \"") +
    @lib.str(s) +
    @lib.str("(delimiters(") +
    delims() +
    @lib.str("))\")") +
    @lib.spc() +
    @lib.str("unless there is a unique delimiter argument.")
  })
}

///|
fn t2extravals_qualid_of_string(s : String) -> @library.Qualid {
  @library.qualid_of_string(s) catch {
    _ => abort("Tac2extravals: qualid_of_string " + s)
  }
}

///|
/// [delimiters_qid]
fn t2extravals_delimiters_qid() -> @library.Qualid {
  t2extravals_qualid_of_string("delimiters")
}

///|
/// [level_qid]
fn t2extravals_level_qid() -> @library.Qualid {
  t2extravals_qualid_of_string("level")
}

///|
/// [custom_qid]
fn t2extravals_custom_qid() -> @library.Qualid {
  t2extravals_qualid_of_string("custom")
}

///|
/// The first [constr_args s arg].
fn t2extravals_constr_args0(
  s : String,
  arg : @list.List[Sexpr],
) -> (@lib.CAst[Int]?, @library.Qualid?, @list.List[String]) raise {
  let fail = () => t2extravals_syntax_class_fail(s, arg)
  let extract_id = (a : Sexpr) => {
    match a {
      SexprRec(_, { v: Some(qid), .. }, Empty) if @library.qualid_is_ident(qid) =>
        Some(@library.qualid_basename(qid))
      _ => None
    }
  }
  let force_id = (a : Sexpr) => {
    match extract_id(a) {
      Some(id) => id
      None => fail()
    }
  }
  let mut lev : @lib.CAst[Int]? = None
  let mut custom : @library.Qualid? = None
  let mut raw_delims : @list.List[String] = @list.List([])
  let mut all_delims : @list.List[@list.List[String]] = @list.List([])
  for a in arg {
    match a {
      SexprRec(_, { v: Some(qid), .. }, Empty) if @library.qualid_is_ident(qid) => {
        let id = @library.qualid_basename(qid)
        raw_delims = raw_delims.prepend(id)
        all_delims = all_delims.prepend(@list.List([id]))
      }
      SexprRec(_, { v: Some(qid), .. }, subargs) if @library.qualid_eq(
          qid,
          t2extravals_delimiters_qid(),
        ) => {
        let ids = subargs.map(force_id)
        all_delims = all_delims.prepend(ids)
      }
      SexprRec(_, { v: Some(qid), .. }, More(SexprInt(lev2), tail=Empty)) if @library.qualid_eq(
          qid,
          t2extravals_level_qid(),
        ) =>
        if lev is Some(_) {
          t2extravals_syntax_class_fail(s, arg)
        } else {
          lev = Some(lev2)
        }
      SexprRec(
        _,
        { v: Some(qid), .. },
        More(SexprRec(_, { v: Some(custom2), .. }, Empty), tail=Empty)
      ) if @library.qualid_eq(qid, t2extravals_custom_qid()) =>
        if custom is Some(_) {
          t2extravals_syntax_class_fail(s, arg)
        } else {
          custom = Some(custom2)
        }
      _ => t2extravals_syntax_class_fail(s, arg)
    }
  }
  let all_delims = all_delims.rev().fold(init=@list.List([]), (acc, l) => {
    acc.concat(l)
  })
  match (raw_delims, arg) {
    (Empty, _) => ()
    (More(delim, tail=Empty), More(a, tail=Empty)) if extract_id(a) ==
      Some(delim) => ()
    _ => t2extravals_warn_unqualified_delimiters.warn((s, raw_delims))
  }
  (lev, custom, all_delims.rev())
}

///|
fn t2extravals_constr_delimiters(
  s : String,
  arg : @list.List[Sexpr],
) -> @list.List[String] raise {
  let (lev, custom, scopes) = t2extravals_constr_args0(s, arg)
  if lev is Some(_) {
    @lib.CErrors::user_err(
      @lib.str("Specifying level not allowed for syntax class ") +
      @lib.str(s) +
      @lib.str("."),
    )
  }
  if custom is Some(_) {
    @lib.CErrors::user_err(
      @lib.str("Custom entry not allowed for syntax class ") +
      @lib.str(s) +
      @lib.str("."),
    )
  }
  scopes
}

///|
/// The second [constr_args s arg].
fn t2extravals_constr_args(
  s : String,
  arg : @list.List[Sexpr],
) -> ((String?, @kernel.KerName?), @list.List[String]) raise {
  let (lev, custom, scopes) = t2extravals_constr_args0(s, arg)
  let custom = match custom {
    None => None
    Some(custom) =>
      Some(
        @library.custom_entries.locate(custom) catch {
          e if @lib.Loc::strip(e) is @library.NotFound =>
            @lib.CErrors::user_err(
              loc?=custom.loc,
              @lib.str("Unknown custom entry ") +
              @library.pr_qualid(custom) +
              @lib.str("."),
            )
          e => raise e
        },
      )
  }
  match lev {
    Some(lev) =>
      if lev.v < 0 {
        @lib.CErrors::user_err(
          loc?=lev.loc,
          @lib.str("Level must be nonnegative."),
        )
      }
    None => ()
  }
  let lev = lev.map(lev => lev.v.to_string())
  ((lev, custom), scopes)
}

///|
fn t2extravals_constr_symb(
  p : (String?, @kernel.KerName?),
) -> Syntax[@interp.ConstrExpr] {
  let (lev, custom) = p
  let custom = custom.map(custom => Syntax::custom_constr(custom))
  match (lev, custom) {
    (None, None) => Syntax::nterm(Syntax::constr())
    (Some(lev), None) => Syntax::nterml(Syntax::term(), lev)
    (None, Some(custom)) => Syntax::nterm(custom)
    (Some(lev), Some(custom)) => Syntax::nterml(custom, lev)
  }
}

///|
fn t2extravals_add_constr_classes(
  names : (String, String),
  quote : (@list.List[String], @interp.ConstrExpr) -> RawTacexpr,
) -> Unit {
  let (name, lname) = names
  {
    let s = name
    t2extravals_add_syntax_class(s, arg => t2extravals_constr_args(s, arg), p => {
      let (symb, delimiters) = p
      syntax_rule(t2extravals_constr_symb(symb), e => quote(delimiters, e))
    })
  }
  {
    let s = lname
    t2extravals_add_syntax_class(
      s,
      arg => t2extravals_constr_delimiters(s, arg),
      delimiters => {
        syntax_rule(Syntax::nterm(Syntax::lconstr()), e => quote(delimiters, e))
      },
    )
  }
}

// seq syntax class, a bit hairy -----------------------------------------------

///|
/// [seqrule = SeqRule : 'a TacSyn.seq * ('a -> raw_tacexpr list)], erased.
priv struct T2extravalsSeqRule {
  syn : SyntaxSeq[SynValue]
  f : (SynValue) -> @list.List[RawTacexpr] raise
}

///|
fn t2extravals_interp_seq_rule0(
  toks : @list.List[(Bool, SyntaxClass)],
) -> T2extravalsSeqRule raise {
  match toks {
    Empty =>
      { syn: Syntax::nil().erase(), f: _ => @list.List([]) }
    More((skipx, synx), tail=rest) => {
      let { syn: synrest, f: frest } = t2extravals_interp_seq_rule0(rest)
      let rule = interp_syntax_class(synx)
      let fx = rule.rule_act
      let f = (v : SynValue) => {
        let (rest, x) = match v {
          SVPair(rest, x) => (rest, x)
          _ => abort("Tac2extravals: ill-typed seq value")
        }
        if skipx {
          frest(rest)
        } else {
          let x = fx(x)
          let rest = frest(rest)
          rest.prepend(x)
        }
      }
      { syn: Syntax::snoc(synrest, rule.rule_syntax).erase(), f }
    }
  }
}

///|
fn t2extravals_interp_seq_rule(
  toks : @list.List[(Bool, SyntaxClass)],
) -> SyntaxClassRule raise {
  let { syn, f } = t2extravals_interp_seq_rule0(toks.rev())
  let f = (x : SynValue) => quote_of_tuple(f(x).rev())
  syntax_rule(Syntax::seq(syn), f)
}

///|
fn t2extravals_intern_seq_rule(
  toks : @list.List[Sexpr],
) -> (UsedLevels, @list.List[(Bool, SyntaxClass)]) raise {
  let mut used = no_used_levels
  let rules = []
  for tok in toks {
    let (used2, rule) = intern_syntax_class(tok)
    let skip = match tok {
      SexprStr(_) => true // Leave out mere strings
      _ => false
    }
    used = union_used_levels(used, used2)
    rules.push((skip, rule))
  }
  (used, @list.List(rules))
}

///|
/// The syntax classes after [warn_unqualified_delimiters], in source order.
fn init_tac2extravals_3() -> Unit {
  t2extravals_add_constr_classes(("constr", "lconstr"), (d, e) => {
    quote_of_constr(delimiters=d, e)
  })
  t2extravals_add_constr_classes(("open_constr", "open_lconstr"), (d, e) => {
    of_open_constr(delimiters=d, e)
  })
  t2extravals_add_constr_classes(("preterm", "lpreterm"), (d, e) => {
    quote_of_preterm(delimiters=d, e)
  })
  t2extravals_add_expr_syntax_class("ident", q_ident, id => {
    of_anti(id => quote_of_ident(id), id)
  })
  t2extravals_add_expr_syntax_class("bindings", q_bindings, of_bindings)
  t2extravals_add_expr_syntax_class("with_bindings", q_with_bindings, of_bindings)
  t2extravals_add_expr_syntax_class(
    "intropattern",
    q_intropattern,
    of_intro_pattern,
  )
  t2extravals_add_expr_syntax_class(
    "intropatterns",
    q_intropatterns,
    of_intro_patterns,
  )
  t2extravals_add_expr_syntax_class(
    "destruction_arg",
    q_destruction_arg,
    of_destruction_arg,
  )
  t2extravals_add_expr_syntax_class(
    "induction_clause",
    q_induction_clause,
    of_induction_clause,
  )
  t2extravals_add_expr_syntax_class("conversion", q_conversion, of_conversion)
  t2extravals_add_expr_syntax_class("orient", q_orient, x => of_orient(x))
  t2extravals_add_expr_syntax_class("rewriting", q_rewriting, of_rewriting)
  t2extravals_add_expr_syntax_class("clause", q_clause, of_clause)
  t2extravals_add_expr_syntax_class("hintdb", q_hintdb, of_hintdb)
  t2extravals_add_expr_syntax_class(
    "occurrences",
    q_occurrences,
    of_occurrences,
  )
  t2extravals_add_expr_syntax_class("dispatch", q_dispatch, x => of_dispatch(x))
  t2extravals_add_expr_syntax_class(
    "strategy",
    q_strategy_flag,
    of_strategy_flag,
  )
  t2extravals_add_expr_syntax_class("reference", q_reference, quote_of_reference)
  t2extravals_add_expr_syntax_class(
    "move_location",
    q_move_location,
    of_move_location,
  )
  t2extravals_add_expr_syntax_class("pose", q_pose, of_pose)
  t2extravals_add_expr_syntax_class("assert", q_assert, of_assertion)
  t2extravals_add_expr_syntax_class(
    "constr_matching",
    q_constr_matching,
    of_constr_matching,
  )
  t2extravals_add_expr_syntax_class(
    "goal_matching",
    q_goal_matching,
    of_goal_matching,
  )
  t2extravals_add_expr_syntax_class("format", @parsing.lstring, of_format)
  t2extravals_add_expr_syntax_class("module", @parsing.qualid, x => of_module(x))
  t2extravals_add_generic_syntax_class("pattern", Syntax::constr(), wit_pattern)
  t2extravals_add_syntax_class_full("seq", {
    intern_synclass: t2extravals_intern_seq_rule,
    interp_synclass: t2extravals_interp_seq_rule,
  })
}
