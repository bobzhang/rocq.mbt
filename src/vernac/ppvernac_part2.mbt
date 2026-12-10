// Port of vernac/ppvernac.ml, second part: [pr_printable], [pr_using],
// [pr_extend] and the printers of the commands ([pr_synpure_vernac_expr],
// [pr_synterp_vernac_expr], [pr_vernac_expr], [pr_vernac]). See
// ppvernac.mbt for the deviations.

///|
/// [pr_printable]
fn ppv_pr_printable(p : Printable) -> @lib.Pp {
  match p {
    PrintFullContext => ppv_keyword("Print All")
    PrintSectionContext(s) =>
      ppv_keyword("Print Section") + @lib.spc() + @library.pr_qualid(s)
    PrintGrammar(flatten~, ent~) =>
      ppv_keyword("Print Grammar") +
      (if !flatten { @lib.str(" Tree") } else { @lib.mt() }) +
      @lib.spc() +
      @lib.prlist_with_sep(@lib.spc, @lib.str, ent)
    PrintCustomGrammar(flatten~, ent~) =>
      ppv_keyword("Print Custom Grammar") +
      (if !flatten { @lib.str(" Tree") } else { @lib.mt() }) +
      @lib.spc() +
      @printing.pr_qualid(ent)
    PrintKeywords => ppv_keyword("Print Keywords")
    PrintLoadPath(dir) =>
      ppv_keyword("Print LoadPath") +
      @lib.pr_opt((d : @kernel.DirPath) => d.print(), dir)
    PrintLibraries => ppv_keyword("Print Libraries")
    PrintMLLoadPath => ppv_keyword("Print ML Path")
    PrintMLModules => ppv_keyword("Print ML Modules")
    PrintDebugGC => ppv_keyword("Print ML GC")
    PrintDebugDelta(qid) => {
      let qid = match qid {
        None => @lib.mt()
        Some(qid) => @lib.spc() + @printing.pr_qualid(qid)
      }
      ppv_keyword("Print Debug Delta") + qid
    }
    PrintGraph => ppv_keyword("Print Graph")
    PrintClasses => ppv_keyword("Print Classes")
    PrintTypeclasses => ppv_keyword("Print Typeclasses")
    PrintInstances(qid) =>
      ppv_keyword("Print Instances") + @lib.spc() + ppv_pr_smart_global(qid)
    PrintCoercions => ppv_keyword("Print Coercions")
    PrintCoercionPaths(s, t) =>
      ppv_keyword("Print Coercion Paths") +
      @lib.spc() +
      ppv_pr_class_rawexpr(s) +
      @lib.spc() +
      ppv_pr_class_rawexpr(t)
    PrintCanonicalConversions(qids) =>
      ppv_keyword("Print Canonical Structures") +
      @lib.prlist(ppv_pr_smart_global, qids)
    PrintTypingFlags => ppv_keyword("Print Typing Flags")
    PrintTables => ppv_keyword("Print Tables")
    PrintHintGoal => ppv_keyword("Print Hint")
    PrintHint(qid) =>
      ppv_keyword("Print Hint") + @lib.spc() + ppv_pr_smart_global(qid)
    PrintHintDb => ppv_keyword("Print Hint *")
    PrintHintDbName(s) => ppv_keyword("Print HintDb") + @lib.spc() + @lib.str(s)
    PrintUniverses({ sort: b, subgraph: g, with_sources, file: fopt, }) => {
      let cmd = if b { "Print Sorted Universes" } else { "Print Universes" }
      let pr_debug_univ_name = (x : DebugUnivName) => {
        match x {
          NamedUniv(x) => @printing.pr_qualid(x)
          RawUniv({ v: x, .. }) => @lib.qstring(x)
        }
      }
      let pr_subgraph = (l : @list.List[DebugUnivName]) => {
        @lib.prlist_with_sep(@lib.spc, pr_debug_univ_name, l)
      }
      let pr_with_src = (b : Bool) => {
        if b {
          @lib.str("With Constraint Sources")
        } else {
          @lib.str("Without Constraint Sources")
        }
      }
      ppv_keyword(cmd) +
      @lib.pr_opt(pr_subgraph, g) +
      @lib.pr_opt(pr_with_src, with_sources) +
      @lib.pr_opt(@lib.str, fopt)
    }
    PrintSorts => ppv_keyword("Print Sorts")
    PrintName(items) =>
      ppv_keyword("Print") +
      @lib.spc() +
      @lib.prlist_with_sep(
        @lib.pr_comma,
        x => {
          let (qid, udecl) = x
          ppv_pr_smart_global(qid) + ppv_pr_full_univ_name_list(udecl)
        },
        items,
      )
    PrintModuleType(qid) =>
      ppv_keyword("Print Module Type") + @lib.spc() + @printing.pr_qualid(qid)
    PrintModule(qid) =>
      ppv_keyword("Print Module") + @lib.spc() + @printing.pr_qualid(qid)
    PrintInspect(n) => ppv_keyword("Inspect") + @lib.spc() + @lib.int(n)
    PrintScopes => ppv_keyword("Print Scopes")
    PrintScope(s) => ppv_keyword("Print Scope") + @lib.spc() + @lib.str(s)
    PrintVisibility(s) =>
      ppv_keyword("Print Visibility") + @lib.pr_opt(@lib.str, s)
    PrintAbout(items, gopt) =>
      @lib.pr_opt(
        g => @proofs.pr_goal_selector(g) + @lib.str(":") + @lib.spc(),
        gopt,
      ) +
      ppv_keyword("About") +
      @lib.spc() +
      @lib.prlist_with_sep(
        @lib.pr_comma,
        x => {
          let (qid, l) = x
          ppv_pr_smart_global(qid) + ppv_pr_full_univ_name_list(l)
        },
        items,
      )
    PrintImplicit(qid) =>
      ppv_keyword("Print Implicit") + @lib.spc() + ppv_pr_smart_global(qid)
    // spiwack: command printing all the axioms and section variables used
    // in a term
    PrintAssumptions(b, t, qids) => {
      let cmd = match (b, t) {
        (true, true) => "Print All Dependencies"
        (true, false) => "Print Opaque Dependencies"
        (false, true) => "Print Transparent Dependencies"
        (false, false) => "Print Assumptions"
      }
      ppv_keyword(cmd) +
      @lib.spc() +
      @lib.prlist_with_sep(@lib.spc, ppv_pr_smart_global, qids)
    }
    PrintNamespace(dp) => ppv_keyword("Print Namespace") + dp.print()
    PrintStrategy(None) => ppv_keyword("Print Strategies")
    PrintStrategy(Some(qid)) =>
      ppv_keyword("Print Strategy") + ppv_pr_smart_global(qid)
    PrintHeight(None) => ppv_keyword("Print Heights")
    PrintHeight(Some(qid)) =>
      ppv_keyword("Print Height") + ppv_pr_smart_global(qid)
    PrintRegistered => ppv_keyword("Print Registered")
    PrintRegisteredSchemes => ppv_keyword("Print Registered Schemes")
    PrintNotation(InConstrEntry, ntn_key) =>
      ppv_keyword("Print Notation") + @lib.spc() + @lib.str(ntn_key)
    PrintNotation(InCustomEntry(ent), ntn_key) =>
      ppv_keyword("Print Notation") +
      @lib.spc() +
      @printing.pr_qualid(ent) +
      @lib.str(ntn_key)
  }
}

///|
fn ppv_using_aux(e : SectionSubsetExpr) -> String {
  match e {
    SsEmpty => "()"
    SsType => "(Type)"
    SsSingl({ v: id, .. }) => "(" + id + ")"
    SsCompl(e) => "-" + ppv_using_aux(e) + ""
    SsUnion(e1, e2) => "(" + ppv_using_aux(e1) + " + " + ppv_using_aux(e2) + ")"
    SsSubstr(e1, e2) =>
      "(" + ppv_using_aux(e1) + " - " + ppv_using_aux(e2) + ")"
    SsFwdClose(e) => "(" + ppv_using_aux(e) + ")*"
  }
}

///|
/// [Ppvernac.pr_using]: prints a "proof using X" clause.
pub fn pr_using(e : SectionSubsetExpr) -> @lib.Pp {
  @lib.str(ppv_using_aux(e))
}

///|
/// [pr_extend s cl]
fn ppv_pr_extend(
  s : ExtendName,
  cl : @list.List[@pretyping.RawGenericArgument],
) -> @lib.Pp raise {
  let pr_arg = (a : @pretyping.RawGenericArgument) => {
    ppv_pr_gen(a) catch {
      e =>
        if @lib.Loc::strip(e) is Failure(_) {
          @lib.str("<error in ") + @lib.str(s.ext_entry) + @lib.str(">")
        } else {
          raise e
        }
    }
  }
  let todo = () => {
    @lib.hov(
      1,
      @lib.str("TODO(") +
      @lib.str(s.ext_entry) +
      @lib.spc() +
      ppv_prlist_with_sep(ppv_sep, pr_arg, cl) +
      @lib.str(")"),
    )
  }
  match Egramml::get_extend_vernac_rule(s) {
    None => todo()
    Some(rl) => {
      let pps = ppv_extend_aux(pr_arg, rl, cl) catch {
        e =>
          if @lib.Loc::strip(e) is @library.NotFound {
            return todo()
          } else {
            raise e
          }
      }
      @lib.hov(1, ppv_pr_sequence(x => x, pps))
    }
  }
}

///|
/// The [aux] of [pr_extend]: the elements of the rule [rl] (terminals and
/// printed arguments of [cl]). As OCaml's [pr_arg arg :: aux rl cl], the
/// rest of the list is computed first.
fn ppv_extend_aux(
  pr_arg : (@pretyping.RawGenericArgument) -> @lib.Pp raise,
  rl : @list.List[GrammarProdItem[VernacExpr]],
  cl : @list.List[@pretyping.RawGenericArgument],
) -> @list.List[@lib.Pp] raise {
  match (rl, cl) {
    (More(GramNonTerminal(_), tail=rl), More(arg, tail=cl)) => {
      let rest = ppv_extend_aux(pr_arg, rl, cl)
      rest.prepend(pr_arg(arg))
    }
    (More(GramTerminal(s), tail=rl), cl) => {
      let rest = ppv_extend_aux(pr_arg, rl, cl)
      rest.prepend(@lib.str(s))
    }
    (Empty, Empty) => @list.List([])
    _ => abort("Ppvernac.pr_extend: assert false")
  }
}

///|
/// [pr_synpure_vernac_expr]
fn ppv_pr_synpure_vernac_expr(v : SynpureVernacExpr) -> @lib.Pp raise {
  match v {
    // Proof management
    VernacAbortAll => ppv_keyword("Abort All")
    VernacRestart => ppv_keyword("Restart")
    VernacUnfocus => ppv_keyword("Unfocus")
    VernacUnfocused => ppv_keyword("Unfocused")
    VernacAbort => ppv_keyword("Abort")
    VernacUndo(i) =>
      if i == 1 {
        ppv_keyword("Undo")
      } else {
        ppv_keyword("Undo") + ppv_pr_intarg(i)
      }
    VernacUndoTo(i) =>
      ppv_keyword("Undo") + @lib.spc() + ppv_keyword("To") + ppv_pr_intarg(i)
    VernacFocus(i) => ppv_keyword("Focus") + @lib.pr_opt(@lib.int, i)
    VernacShow(s) => {
      let pr_goal_reference = (r : GoalReference) => {
        match r {
          OpenSubgoals => @lib.mt()
          NthGoal(n) => @lib.spc() + @lib.int(n)
          GoalId(id) => @lib.spc() + @printing.pr_qualid(id)
        }
      }
      match s {
        ShowGoal(n) => ppv_keyword("Show") + pr_goal_reference(n)
        ShowProof => ppv_keyword("Show Proof")
        ShowExistentials => ppv_keyword("Show Existentials")
        ShowUniverses => ppv_keyword("Show Universes")
        ShowProofNames => ppv_keyword("Show Conjectures")
        ShowIntros(b) =>
          ppv_keyword("Show ") +
          (if b { ppv_keyword("Intros") } else { ppv_keyword("Intro") })
        ShowMatch(id) => ppv_keyword("Show Match ") + @printing.pr_qualid(id)
      }
    }
    VernacCheckGuard => ppv_keyword("Guarded")
    VernacValidateProof => ppv_keyword("Validate Proof")

    // Resetting
    VernacResetName(id) =>
      ppv_keyword("Reset") + @lib.spc() + @printing.pr_lident(id)
    VernacResetInitial => ppv_keyword("Reset Initial")
    VernacBack(i) =>
      if i == 1 {
        ppv_keyword("Back")
      } else {
        ppv_keyword("Back") + ppv_pr_intarg(i)
      }

    // Syntax
    VernacOpenCloseScope(opening, sc) =>
      ppv_keyword(if opening { "Open " } else { "Close " }) +
      ppv_keyword("Scope") +
      @lib.spc() +
      @lib.str(sc)
    VernacDeclareScope(sc) =>
      ppv_keyword("Declare Scope") + @lib.spc() + @lib.str(sc)
    VernacDelimiters(sc, Some(key)) =>
      ppv_keyword("Delimit Scope") +
      @lib.spc() +
      @lib.str(sc) +
      @lib.spc() +
      ppv_keyword("with") +
      @lib.spc() +
      @lib.str(key)
    VernacDelimiters(sc, None) =>
      ppv_keyword("Undelimit Scope") + @lib.spc() + @lib.str(sc)
    VernacBindScope(sc, cll) =>
      ppv_keyword("Bind Scope") +
      @lib.spc() +
      @lib.str(sc) +
      @lib.spc() +
      ppv_keyword("with") +
      @lib.spc() +
      @lib.prlist_with_sep(@lib.spc, ppv_pr_class_rawexpr, cll)
    VernacEnableNotation(on, rule, _interp, flags, scope) => {
      let pr_flag = (f : NotationEnableModifier) => {
        match f {
          EnableNotationEntry(InConstrEntry) => @lib.str("in constr")
          EnableNotationEntry(InCustomEntry(s)) =>
            @lib.str("in custom ") + @printing.pr_qualid(s)
          EnableNotationOnly(OnlyParsing) => @lib.str("only parsing")
          EnableNotationOnly(OnlyPrinting) => @lib.str("only printing")
          EnableNotationOnly(ParsingAndPrinting) =>
            abort("Ppvernac: EnableNotationOnly ParsingAndPrinting")
          EnableNotationAll => @lib.str("all")
        }
      }
      let pr_flags = (l : @list.List[NotationEnableModifier]) => {
        match l {
          Empty => @lib.mt()
          l =>
            @lib.str("(") +
            @lib.prlist_with_sep(@lib.pr_comma, pr_flag, l) +
            @lib.str(")")
        }
      }
      let pr_rule = match rule {
        None => @lib.mt()
        Some(Inl(ntn)) => @lib.quote(@lib.str(ntn))
        Some(Inr(abbrev)) =>
          ppv_pr_abbreviation(q => @printing.pr_qualid(q), abbrev)
      }
      let pr_opt_scope = (s : @interp.NotationWithOptionalScope?) => {
        match s {
          None => @lib.mt()
          Some(NotationInScope(s)) => @lib.spc() + @lib.str(": ") + @lib.str(s)
          Some(LastLonelyNotation) =>
            @lib.str(":") + @lib.spc() + @lib.str("none")
        }
      }
      let pp = pr_rule + pr_flags(flags) + pr_opt_scope(scope)
      ppv_keyword(if on { "Enable Notation " } else { "Disable Notation " }) +
      pp
    }

    // Gallina
    VernacDefinition((_discharge, kind), id, b) => {
      // A verifier...
      let isgoal = id.0.v is Anonymous
      let pr_def_token = ppv_keyword(
        if isgoal {
          "Goal"
        } else {
          string_of_definition_object_kind(kind)
        },
      )
      let pr_reduce = (r : @tactics.RawRedExpr?) => {
        match r {
          None => @lib.mt()
          Some(r) =>
            ppv_keyword("Eval") +
            @lib.spc() +
            ppv_pr_red_expr(r) +
            ppv_keyword(" in") +
            @lib.spc()
        }
      }
      let pr_def_body = match b {
        DefineBody(bl, red, body, d) => {
          let ty = match d {
            None => @lib.mt()
            Some(ty) => @lib.spc() + @lib.str(":") + ppv_pr_spc_lconstr(ty)
          }
          ppv_pr_binders_arg(bl) +
          ty +
          @lib.str(" :=") +
          @lib.spc() +
          pr_reduce(red) +
          ppv_pr_lconstr_expr(body)
        }
        ProveBody(bl, t) => {
          let u = ppv_pr_spc_lconstr(t)
          let typ = if isgoal {
            if !bl.is_empty() {
              abort("Ppvernac: Goal with binders")
            }
            u
          } else {
            @lib.str(" :") + u
          }
          ppv_pr_binders_arg(bl) + typ
        }
      }
      @lib.hov(
        2,
        pr_def_token +
        (if isgoal { @lib.mt() } else { @lib.spc() + ppv_pr_lname_decl(id) }) +
        pr_def_body,
      )
    }
    VernacStartTheoremProof(ki, l) =>
      match l {
        Empty => abort("Ppvernac: List.hd")
        More(hd, tail=tl) =>
          @lib.hov(
            1,
            ppv_pr_statement(ppv_pr_thm_token(ki), hd) +
            ppv_prlist(
              x => ppv_pr_statement(@lib.spc() + ppv_keyword("with"), x),
              tl,
            ),
          )
      }
    VernacEndProof(Admitted) => ppv_keyword("Admitted")
    VernacEndProof(Proved(opac, o)) =>
      match o {
        None =>
          match opac {
            Transparent => ppv_keyword("Defined")
            Opaque => ppv_keyword("Qed")
          }
        Some(id) =>
          (if opac != Transparent {
            ppv_keyword("Save")
          } else {
            ppv_keyword("Defined")
          }) +
          @lib.spc() +
          @printing.pr_lident(id)
      }
    VernacExactProof(c) =>
      @lib.hov(2, ppv_keyword("Proof") + ppv_pr_lconstrarg(c))
    VernacAssumption((discharge, kind), t, l) => {
      let n = ppv_count_assumption_names(l)
      let assumptions = ppv_prlist_with_sep(
        @lib.spc,
        p => {
          @lib.hov(
            1,
            @lib.str("(") + ppv_pr_assumption_params(p) + @lib.str(")"),
          )
        },
        l,
      )
      @lib.hov(
        2,
        ppv_pr_assumption_token(n > 1, discharge, kind) +
        @lib.pr_non_empty_arg(ppv_pr_assumption_inline, t) +
        @lib.spc() +
        assumptions,
      )
    }
    VernacSymbol(l) => {
      let n = ppv_count_assumption_names(l)
      let assumptions = ppv_prlist_with_sep(
        @lib.spc,
        p => {
          @lib.hov(
            1,
            @lib.str("(") + ppv_pr_assumption_params(p) + @lib.str(")"),
          )
        },
        l,
      )
      @lib.hov(
        2,
        ppv_keyword(if n > 1 { "Symbols" } else { "Symbol" }) +
        @lib.spc() +
        assumptions,
      )
    }
    VernacInductive(f, l) => {
      let kind = match f {
        Record => "Record"
        Structure => "Structure"
        Inductive_kw => "Inductive"
        CoInductive => "CoInductive"
        Class(_) => "Class"
        Variant => "Variant"
      }
      match l {
        Empty => abort("Ppvernac: List.hd")
        More(hd, tail=tl) =>
          @lib.hov(1, ppv_pr_oneind(kind, hd)) +
          ppv_prlist(
            ind => @lib.fnl() + @lib.hov(1, ppv_pr_oneind("with", ind)),
            tl,
          )
      }
    }
    VernacFixpoint(local_, (rec_order, recs)) => {
      let local_ = match local_ {
        DoDischarge => "Let "
        NoDischarge => ""
      }
      if rec_order.length() != recs.length() {
        abort("Ppvernac: List.combine")
      }
      @lib.hov(
        0,
        @lib.str(local_) +
        ppv_keyword("Fixpoint") +
        @lib.spc() +
        ppv_prlist_with_sep(
          () => @lib.fnl() + ppv_keyword("with") + @lib.spc(),
          pr_rec_definition,
          rec_order.zip(recs),
        ),
      )
    }
    VernacCoFixpoint(local_, corecs) => {
      let local_ = match local_ {
        DoDischarge => ppv_keyword("Let") + @lib.spc()
        NoDischarge => @lib.str("")
      }
      let pr_onecorec = (r : RecursiveExprGen) => {
        let { fname, univs, binders, rtype, body_def, notations, } = r
        ppv_pr_ident_decl((fname, univs)) +
        @lib.spc() +
        ppv_pr_binders(binders) +
        @lib.spc() +
        @lib.str(":") +
        @lib.spc() +
        ppv_pr_lconstr_expr(rtype) +
        ppv_pr_opt(
          def => @lib.str(":=") + @lib.brk(1, 2) + ppv_pr_lconstr_expr(def),
          body_def,
        ) +
        ppv_prlist(ppv_pr_where_notation, notations)
      }
      @lib.hov(
        0,
        local_ +
        ppv_keyword("CoFixpoint") +
        @lib.spc() +
        ppv_prlist_with_sep(
          () => @lib.fnl() + ppv_keyword("with") + @lib.spc(),
          pr_onecorec,
          corecs,
        ),
      )
    }
    VernacSchemeAll(id, lid) =>
      @lib.hov(
        2,
        ppv_keyword("Scheme ") +
        ppv_keyword("All") +
        @lib.str(" for") +
        @lib.spc() +
        ppv_pr_smart_global(id) +
        @lib.pr_opt(
          x => {
            @lib.str(" over") +
            @lib.spc() +
            @lib.prlist_with_sep(@lib.pr_comma, @lib.str, @list.List(x))
          },
          lid.map(l => l.to_array()),
        ),
      )
    VernacScheme(l) =>
      @lib.hov(
        2,
        ppv_keyword("Scheme") +
        @lib.spc() +
        @lib.prlist_with_sep(
          () => @lib.fnl() + ppv_keyword("with") + @lib.spc(),
          pr_onescheme,
          l,
        ),
      )
    VernacSchemeEquality(sch, id) =>
      @lib.hov(2, ppv_keyword("Scheme ") + ppv_pr_equality_scheme_type(sch, id))
    VernacCombinedScheme(id, l) =>
      @lib.hov(
        2,
        ppv_keyword("Combined Scheme") +
        @lib.spc() +
        @printing.pr_lident(id) +
        @lib.spc() +
        ppv_keyword("from") +
        @lib.spc() +
        @lib.prlist_with_sep(
          () => @lib.fnl() + @lib.str(", "),
          @printing.pr_lident,
          l,
        ),
      )
    VernacUniverse(v) =>
      @lib.hov(
        2,
        ppv_keyword("Universe") +
        @lib.spc() +
        @lib.prlist_with_sep(() => @lib.str(","), @printing.pr_lident, v),
      )
    VernacSort(v) =>
      @lib.hov(
        2,
        ppv_keyword("Sort") +
        @lib.spc() +
        @lib.prlist_with_sep(() => @lib.str(","), @printing.pr_lident, v),
      )
    VernacConstraint(v) =>
      @lib.hov(
        2,
        ppv_keyword("Constraint") +
        @lib.spc() +
        @lib.prlist_with_sep(() => @lib.str(","), ppv_pr_pconstraint, v),
      )

    // Gallina extensions
    VernacNameSectionHypSet(id, set) =>
      @lib.hov(
        2,
        ppv_keyword("Collection") +
        @lib.spc() +
        @printing.pr_lident(id) +
        @lib.spc() +
        @lib.str(":=") +
        @lib.spc() +
        pr_using(set),
      )
    VernacCanonical(q) =>
      ppv_keyword("Canonical Structure") + @lib.spc() + ppv_pr_smart_global(q)
    VernacCoercion(id, Some((c1, c2))) =>
      @lib.hov(
        1,
        ppv_keyword("Coercion") +
        @lib.spc() +
        ppv_pr_smart_global(id) +
        @lib.spc() +
        @lib.str(":") +
        @lib.spc() +
        ppv_pr_class_rawexpr(c1) +
        @lib.spc() +
        @lib.str(">->") +
        @lib.spc() +
        ppv_pr_class_rawexpr(c2),
      )
    VernacCoercion(id, None) =>
      @lib.hov(
        1,
        ppv_keyword("Coercion") + @lib.spc() + ppv_pr_smart_global(id),
      )
    VernacIdentityCoercion(id, c1, c2) =>
      @lib.hov(
        1,
        ppv_keyword("Identity Coercion") +
        @lib.spc() +
        @printing.pr_lident(id) +
        @lib.spc() +
        @lib.str(":") +
        @lib.spc() +
        ppv_pr_class_rawexpr(c1) +
        @lib.spc() +
        @lib.str(">->") +
        @lib.spc() +
        ppv_pr_class_rawexpr(c2),
      )
    VernacInstance(instid, sup, cl, props, info) =>
      @lib.hov(
        1,
        ppv_keyword("Instance") +
        (match instid {
          ({ loc, v: Name(id), }, l) =>
            @lib.spc() +
            ppv_pr_ident_decl((@lib.CAst::make(id, loc?), l)) +
            @lib.spc()
          ({ v: Anonymous, .. }, _) => @lib.mt()
        }) +
        ppv_pr_and_type_binders_arg(sup) +
        @lib.str(":") +
        @lib.spc() +
        ppv_pr_constr_expr(cl) +
        ppv_pr_hint_info(ppv_pr_constr_pattern_expr, info) +
        (match props {
          Some((true, { v: CRecord(None, l), .. })) =>
            @lib.spc() +
            @lib.str(":=") +
            @lib.spc() +
            @printing.pr_record_body("{", "}", ppv_pr_lconstr_expr, None, l)
          Some((true, _)) => abort("Ppvernac: VernacInstance: assert false")
          Some((false, p)) =>
            @lib.spc() + @lib.str(":=") + @lib.spc() + ppv_pr_constr_expr(p)
          None => @lib.mt()
        }),
      )
    VernacDeclareInstance(instid, sup, cl, info) =>
      @lib.hov(
        1,
        ppv_keyword("Declare Instance") +
        @lib.spc() +
        ppv_pr_ident_decl(instid) +
        @lib.spc() +
        ppv_pr_and_type_binders_arg(sup) +
        @lib.str(":") +
        @lib.spc() +
        ppv_pr_constr_expr(cl) +
        ppv_pr_hint_info(ppv_pr_constr_pattern_expr, info),
      )
    VernacContext(l) =>
      @lib.hov(1, ppv_keyword("Context") + ppv_pr_and_type_binders_arg(l))
    VernacExistingInstance(insts) => {
      let pr_inst = (x : (@library.Qualid, HintInfoExpr)) => {
        let (id, info) = x
        @printing.pr_qualid(id) +
        ppv_pr_hint_info(ppv_pr_constr_pattern_expr, info)
      }
      @lib.hov(
        1,
        ppv_keyword("Existing") +
        @lib.spc() +
        ppv_keyword(@clib.CString::plural(insts.length(), "Instance")) +
        @lib.spc() +
        ppv_prlist_with_sep(@lib.spc, pr_inst, insts),
      )
    }
    VernacExistingClass(id) =>
      @lib.hov(
        1,
        ppv_keyword("Existing") +
        @lib.spc() +
        ppv_keyword("Class") +
        @lib.spc() +
        @printing.pr_qualid(id),
      )

    // Commands
    VernacCreateHintDb(dbname, b) =>
      @lib.hov(
        1,
        ppv_keyword("Create HintDb") +
        @lib.spc() +
        @lib.str(dbname) +
        (if b { @lib.str(" discriminated") } else { @lib.mt() }),
      )
    VernacRemoveHints(dbnames, ids) =>
      @lib.hov(
        1,
        ppv_keyword("Remove Hints") +
        @lib.spc() +
        @lib.prlist_with_sep(@lib.spc, r => @printing.pr_qualid(r), ids) +
        ppv_pr_opt_hintbases(dbnames),
      )
    VernacHints(dbnames, h) =>
      ppv_pr_hints(dbnames, h, ppv_pr_constr_expr, ppv_pr_constr_pattern_expr)
    VernacAbbreviation(id, (ids, c), l, _) =>
      @lib.hov(
        2,
        ppv_keyword("Abbreviation") +
        @lib.spc() +
        ppv_pr_abbreviation(@printing.pr_lident, (ids, id)) +
        @lib.str(":=") +
        ppv_pr_constrarg(c) +
        ppv_pr_syntax_modifiers(l),
      )
    VernacArguments(q, args, more_implicits, mods) =>
      @lib.hov(
        2,
        ppv_keyword("Arguments") +
        @lib.spc() +
        ppv_pr_smart_global(q) +
        ppv_pr_arguments_rest(args, more_implicits, mods),
      )
    VernacReserve(bl) => {
      let mut n = 0
      for sb in bl {
        n += sb.0.length()
      }
      @lib.hov(
        2,
        @lib.str("Implicit Type") +
        @lib.str(if n > 1 { "s " } else { " " }) +
        ppv_pr_ne_params_list(ppv_pr_lconstr_expr, bl.map(sb => (false, sb))),
      )
    }
    VernacGeneralizable(g) =>
      @lib.hov(
        1,
        @lib.str("Generalizable Variable") +
        (match g {
          None => @lib.str("s none")
          Some(Empty) => @lib.str("s all")
          Some(idl) =>
            @lib.str(if idl.length() > 1 { "s " } else { " " }) +
            @lib.prlist_with_sep(@lib.spc, @printing.pr_lident, idl)
        }),
      )
    VernacSetOpacity((k, l), b) if ppv_is_transparent(k) =>
      @lib.hov(
        1,
        ppv_keyword(if b { "Transparent!" } else { "Transparent" }) +
        @lib.spc() +
        @lib.prlist_with_sep(ppv_sep, ppv_pr_smart_global, l),
      )
    VernacSetOpacity((Opaque, l), b) =>
      @lib.hov(
        1,
        ppv_keyword(if b { "Opaque!" } else { "Opaque" }) +
        @lib.spc() +
        @lib.prlist_with_sep(ppv_sep, ppv_pr_smart_global, l),
      )
    VernacSetOpacity(_) =>
      @lib.CErrors::anomaly(
        ppv_keyword("VernacSetOpacity used to set something else."),
      )
    VernacSetStrategy(l) => {
      let pr_lev = (l : @kernel.OracleLevel) => {
        match l {
          Opaque => ppv_keyword("opaque")
          Expand => ppv_keyword("expand")
          l if ppv_is_transparent(l) => ppv_keyword("transparent")
          Level(n) => @lib.int(n)
        }
      }
      let pr_line = (
        x : (
          @kernel.OracleLevel,
          @list.List[@interp.OrByNotation[@library.Qualid]],
        ),
      ) => {
        let (l, q) = x
        @lib.hov(
          2,
          pr_lev(l) +
          @lib.spc() +
          @lib.str("[") +
          @lib.prlist_with_sep(ppv_sep, ppv_pr_smart_global, q) +
          @lib.str("]"),
        )
      }
      @lib.hov(
        1,
        ppv_keyword("Strategy") +
        @lib.spc() +
        @lib.hv(0, @lib.prlist_with_sep(ppv_sep, pr_line, l)),
      )
    }
    VernacAddOption(na, l) =>
      @lib.hov(
        2,
        ppv_keyword("Add") + @lib.spc() + ppv_pr_printoption(na, Some(l)),
      )
    VernacRemoveOption(na, l) =>
      @lib.hov(
        2,
        ppv_keyword("Remove") + @lib.spc() + ppv_pr_printoption(na, Some(l)),
      )
    VernacMemOption(na, l) =>
      @lib.hov(
        2,
        ppv_keyword("Test") + @lib.spc() + ppv_pr_printoption(na, Some(l)),
      )
    VernacPrintOption(na) =>
      @lib.hov(
        2,
        ppv_keyword("Test") + @lib.spc() + ppv_pr_printoption(na, None),
      )
    VernacCheckMayEval(r, io, c) => {
      let pr_mayeval = match r {
        Some(r0) =>
          @lib.hov(
            2,
            ppv_keyword("Eval") +
            @lib.spc() +
            ppv_pr_red_expr(r0) +
            @lib.spc() +
            ppv_keyword("in") +
            @lib.spc() +
            ppv_pr_lconstr_expr(c),
          )
        None =>
          @lib.hov(
            2,
            ppv_keyword("Check") + @lib.spc() + ppv_pr_lconstr_expr(c),
          )
      }
      let pr_i = match io {
        None => @lib.mt()
        Some(i) => @proofs.pr_goal_selector(i) + @lib.str(": ")
      }
      pr_i + pr_mayeval
    }
    VernacGlobalCheck(c) =>
      @lib.hov(2, ppv_keyword("Type") + ppv_pr_constrarg(c))
    VernacDeclareReduction(s, r) =>
      ppv_keyword("Declare Reduction") +
      @lib.spc() +
      @lib.str(s) +
      @lib.str(" := ") +
      ppv_pr_red_expr(r)
    VernacPrint(p) => ppv_pr_printable(p)
    VernacSearch(sea, g, sea_r) =>
      ppv_pr_search(sea, g, sea_r, ppv_pr_constr_pattern_expr)
    VernacLocate(loc) => {
      let pr_locate = match loc {
        LocateAny(qid) => ppv_pr_smart_global(qid)
        LocateTerm(qid) =>
          ppv_keyword("Term") + @lib.spc() + ppv_pr_smart_global(qid)
        LocateFile(f) => ppv_keyword("File") + @lib.spc() + @lib.qs(f)
        LocateLibrary(qid) =>
          ppv_keyword("Library") + @lib.spc() + ppv_pr_module(qid)
        LocateModule(qid) =>
          ppv_keyword("Module") + @lib.spc() + ppv_pr_module(qid)
        LocateOther(s, qid) =>
          ppv_keyword(s) + @lib.spc() + ppv_pr_ltac_ref(qid)
      }
      ppv_keyword("Locate") + @lib.spc() + pr_locate
    }
    VernacRegister(qid, RegisterCoqlib(name)) =>
      @lib.hov(
        2,
        ppv_keyword("Register") +
        @lib.spc() +
        @printing.pr_qualid(qid) +
        @lib.spc() +
        @lib.str("as") +
        @lib.spc() +
        @printing.pr_qualid(name),
      )
    VernacRegister(qid, RegisterScheme(ref_~, scheme_kind~)) =>
      @lib.hov(
        2,
        ppv_keyword("Register") +
        @lib.spc() +
        ppv_keyword("Scheme") +
        @lib.spc() +
        @printing.pr_qualid(qid) +
        @lib.spc() +
        @lib.str("as") +
        @lib.spc() +
        @printing.pr_qualid(scheme_kind) +
        @lib.spc() +
        @lib.str("for") +
        @lib.spc() +
        @printing.pr_qualid(ref_),
      )
    VernacRegister(qid, RegisterInline) =>
      @lib.hov(
        2,
        ppv_keyword("Register Inline") + @lib.spc() + @printing.pr_qualid(qid),
      )
    VernacPrimitive(id, r, typopt) =>
      @lib.hov(
        2,
        ppv_keyword("Primitive") +
        @lib.spc() +
        ppv_pr_ident_decl(id) +
        (match typopt {
          None => @lib.mt()
          Some(ty) => @lib.spc() + @lib.str(":") + ppv_pr_spc_lconstr(ty)
        }) +
        @lib.spc() +
        @lib.str(":=") +
        @lib.spc() +
        @lib.str(r.to_string()),
      )
    VernacComments(l) =>
      @lib.hov(
        2,
        ppv_keyword("Comments") +
        @lib.spc() +
        ppv_prlist_with_sep(
          ppv_sep,
          c => ppv_pr_comment(ppv_pr_constr_expr, c),
          l,
        ),
      )
    VernacAttributes(attrs) =>
      @lib.hov(
        2,
        ppv_keyword("Attributes") + @lib.spc() + pr_vernac_attributes(attrs),
      )
    VernacProof(None, None) => ppv_keyword("Proof")
    VernacProof(None, Some(e)) =>
      ppv_keyword("Proof ") +
      @lib.spc() +
      ppv_keyword("using") +
      @lib.spc() +
      pr_using(e)
    VernacProof(Some(te), None) =>
      ppv_keyword("Proof with") + @lib.spc() + ppv_pr_gentac(te)
    VernacProof(Some(te), Some(e)) =>
      ppv_keyword("Proof") +
      @lib.spc() +
      ppv_keyword("using") +
      @lib.spc() +
      pr_using(e) +
      @lib.spc() +
      ppv_keyword("with") +
      @lib.spc() +
      ppv_pr_gentac(te)
    VernacBullet(b) =>
      // XXX: Redundant with Proof_bullet.print
      match b {
        Dash(n) => @lib.str("-".repeat(n))
        Star(n) => @lib.str("*".repeat(n))
        Plus(n) => @lib.str("+".repeat(n))
      }
    VernacSubproof(GoalSubproof(None)) => @lib.str("{")
    VernacSubproof(GoalSubproof(Some(i))) =>
      @proofs.pr_goal_selector(i) + @lib.str(":") + @lib.spc() + @lib.str("{")
    VernacSubproof(AbstractSubproof({ transparent, using_, })) =>
      @lib.str("[:") +
      (if transparent {
        @lib.str("transparent") + @lib.spc()
      } else {
        @lib.mt()
      }) +
      @lib.str("abstract") +
      @lib.pr_opt(
        using_ => @lib.spc() + @lib.str("using") + @lib.spc() + @lib.str(using_),
        using_,
      ) +
      @lib.str("]:{")
    VernacEndSubproof => @lib.str("}")
    VernacAddRewRule(id, l) =>
      @lib.hov(
        0,
        ppv_keyword(
          if l.length() > 1 {
            "Rewrite Rules"
          } else {
            "Rewrite Rule"
          },
        ) +
        @lib.spc() +
        @printing.pr_lident(id) +
        @lib.str(":=") +
        ppv_prlist_with_sep(
          () => @lib.fnl() + ppv_keyword("with") + @lib.spc(),
          ppv_pr_rew_rule,
          l,
        ),
      )
  }
}

///|
/// [Conv_oracle.is_transparent]
fn ppv_is_transparent(k : @kernel.OracleLevel) -> Bool {
  k is Level(0)
}

///|
/// [n] of [VernacAssumption] / [VernacSymbol]: the number of declared names.
fn ppv_count_assumption_names(
  l : @list.List[
    WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
  ],
) -> Int32 {
  let mut n = 0
  for x in l {
    n += x.1.0.length()
  }
  n
}

///|
/// The [pr_params] of [VernacAssumption] / [VernacSymbol].
fn ppv_pr_assumption_params(
  p : WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
) -> @lib.Pp raise {
  let (c, (xl, t)) = p
  @lib.hov(
    2,
    @lib.prlist_with_sep(ppv_sep, ppv_pr_ident_decl, xl) +
    @lib.spc() +
    @lib.str(
      match c {
        AddCoercion => ":>"
        NoCoercion => ":"
      },
    ) +
    @lib.spc() +
    ppv_pr_lconstr_expr(t),
  )
}

///|
/// The [pr_oneind key (((coe,iddecl),(indupar,indpar),s,lc),ntn)] of
/// [VernacInductive].
fn ppv_pr_oneind(
  key : String,
  x : (InductiveExpr, @list.List[NotationDeclaration]),
) -> @lib.Pp raise {
  let (((coe, iddecl), (indupar, indpar), s, lc), ntn) = x
  @lib.hov(
    0,
    @lib.str(key) +
    @lib.spc() +
    @lib.str(
      match coe {
        AddCoercion => "> "
        NoCoercion => ""
      },
    ) +
    ppv_pr_cumul_ident_decl(iddecl) +
    ppv_pr_and_type_binders_arg(indupar) +
    ppv_pr_opt(
      p => @lib.str("|") + @lib.spc() + ppv_pr_and_type_binders_arg(p),
      indpar,
    ) +
    ppv_pr_opt(s => @lib.str(":") + @lib.spc() + ppv_pr_lconstr_expr(s), s) +
    @lib.str(" :="),
  ) +
  ppv_pr_constructor_list(lc) +
  ppv_prlist(ppv_pr_where_notation, ntn)
}

///|
/// The [pr_constructor] of [VernacInductive].
fn ppv_pr_constructor(x : ConstructorExpr) -> @lib.Pp raise {
  let ((attr, coe, ins), (id, c)) = x
  @lib.hov(
    2,
    pr_vernac_attributes(attr) +
    @printing.pr_lident(id) +
    ppv_pr_oc(coe, ins) +
    ppv_pr_spc_lconstr(c),
  )
}

///|
/// The [pr_constructor_list] of [VernacInductive].
fn ppv_pr_constructor_list(
  l : ConstructorListOrRecordDeclExpr,
) -> @lib.Pp raise {
  match l {
    Constructors(Empty) => @lib.mt()
    Constructors(l) => {
      let fst_sep = match l {
        More(_, tail=Empty) => "   "
        _ => " | "
      }
      @printing.pr_com_at(ppv_begin_of_inductive(l)) +
      @lib.fnl() +
      @lib.str(fst_sep) +
      ppv_prlist_with_sep(
        () => @lib.fnl() + @lib.str(" | "),
        ppv_pr_constructor,
        l,
      )
    }
    RecordDecl(c, fs, obinder) => ppv_pr_record_decl(c, fs, obinder)
  }
}

///|
/// The rest of the [VernacArguments] printer, after the reference.
fn ppv_pr_arguments_rest(
  args : @list.List[VernacArgumentStatus],
  more_implicits : @list.List[
    @list.List[(@kernel.Name, @pretyping.BindingKind)],
  ],
  mods : @list.List[ArgumentsModifier],
) -> @lib.Pp {
  let pp_args = ppv_print_arguments(args)
  pp_args +
  (if !more_implicits.is_empty() {
    @lib.prlist(l => @lib.str(",") + ppv_print_implicits(l), more_implicits)
  } else {
    @lib.mt() +
    (if !mods.is_empty() { @lib.str(" : ") } else { @lib.str("") }) +
    @lib.prlist_with_sep(
      () => @lib.str(", ") + @lib.spc(),
      m => {
        match m {
          SimplDontExposeCase => ppv_keyword("simpl nomatch")
          SimplNeverUnfold => ppv_keyword("simpl never")
          DefaultImplicits => ppv_keyword("default implicits")
          Rename => ppv_keyword("rename")
          Assert => ppv_keyword("assert")
          ExtraScopes => ppv_keyword("extra scopes")
          ClearImplicits => ppv_keyword("clear implicits")
          ClearReduction => ppv_keyword("clear simpl")
          ClearScopes => ppv_keyword("clear scopes")
          ClearBidiHint => ppv_keyword("clear bidirectionality hint")
        }
      },
      mods,
    )
  })
}

///|
/// [pr_s] of [VernacArguments]
fn ppv_args_pr_s(s : @list.List[@lib.CAst[@interp.ScopeDelimiter]]) -> @lib.Pp {
  @lib.prlist(
    (x : @lib.CAst[@interp.ScopeDelimiter]) => @interp.pr_scope_delimiter(x.v),
    s,
  )
}

///|
/// [pr_br imp force x] of [VernacArguments]
fn ppv_args_pr_br(
  imp : @pretyping.BindingKind,
  force : Bool,
  x : @lib.Pp,
) -> @lib.Pp {
  let (left, right) = match imp {
    NonMaxImplicit => (@lib.str("["), @lib.str("]"))
    MaxImplicit => (@lib.str("{"), @lib.str("}"))
    Explicit =>
      if force {
        (@lib.str("("), @lib.str(")"))
      } else {
        (@lib.mt(), @lib.mt())
      }
  }
  left + x + right
}

///|
/// [pr_one_arg (x,k)] of [VernacArguments]
fn ppv_args_pr_one_arg(x : (@kernel.Name, Bool)) -> @lib.Pp {
  let (x, k) = x
  (if k { @lib.str("!") } else { @lib.str("") }) + ppv_name_print(x)
}

///|
/// [get_arguments_like s imp tl] of [VernacArguments]
fn ppv_args_get_arguments_like(
  s : @list.List[@lib.CAst[@interp.ScopeDelimiter]],
  imp : @pretyping.BindingKind,
  tl : @list.List[VernacArgumentStatus],
) -> (@list.List[(@kernel.Name, Bool)], @list.List[VernacArgumentStatus]) {
  if s.is_empty() && imp == Explicit {
    (@list.List([]), tl)
  } else {
    let extra = []
    let mut args = tl
    while args is More(RealArg(arg), tail=tl) &&
          ppv_args_scopes_equal(arg.notation_scope, s) &&
          arg.implicit_status == imp {
      extra.push((arg.name, arg.recarg_like))
      args = tl
    }
    (@list.List(extra), args)
  }
}

///|
/// [List.equal (fun a b -> da = db && String.equal a b)] on scopes.
fn ppv_args_scopes_equal(
  l1 : @list.List[@lib.CAst[@interp.ScopeDelimiter]],
  l2 : @list.List[@lib.CAst[@interp.ScopeDelimiter]],
) -> Bool {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(a, tail=l1), More(b, tail=l2)) => {
      let (da, a) = a.v
      let (db, b) = b.v
      da == db && a == b && ppv_args_scopes_equal(l1, l2)
    }
    _ => false
  }
}

///|
/// [print_arguments] of [VernacArguments]
fn ppv_print_arguments(l : @list.List[VernacArgumentStatus]) -> @lib.Pp {
  match l {
    Empty => @lib.mt()
    More(VolatileArg, tail=l) =>
      @lib.spc() + @lib.str("/") + ppv_print_arguments(l)
    More(BidiArg, tail=l) => @lib.spc() + @lib.str("&") + ppv_print_arguments(l)
    More(
      RealArg(
        { name: id, recarg_like: k, notation_scope: s, implicit_status: imp, },
      ),
      tail=tl,
    ) => {
      let (extra, tl) = ppv_args_get_arguments_like(s, imp, tl)
      @lib.spc() +
      @lib.hov(
        1,
        ppv_args_pr_br(
          imp,
          !extra.is_empty(),
          @lib.prlist_with_sep(
            @lib.spc,
            ppv_args_pr_one_arg,
            extra.prepend((id, k)),
          ),
        ) +
        ppv_args_pr_s(s),
      ) +
      ppv_print_arguments(tl)
    }
  }
}

///|
/// [print_implicits] of [VernacArguments]
fn ppv_print_implicits(
  l : @list.List[(@kernel.Name, @pretyping.BindingKind)],
) -> @lib.Pp {
  match l {
    Empty => @lib.mt()
    More((name, impl_), tail=rest) =>
      @lib.spc() +
      ppv_args_pr_br(impl_, false, ppv_name_print(name)) +
      ppv_print_implicits(rest)
  }
}

///|
/// [pr_synterp_vernac_expr]
fn ppv_pr_synterp_vernac_expr(v : SynterpVernacExpr) -> @lib.Pp raise {
  match v {
    VernacLoad(f, s) =>
      ppv_keyword("Load") +
      (if f {
        @lib.spc() + ppv_keyword("Verbose") + @lib.spc()
      } else {
        @lib.spc() + @lib.qs(s)
      })
    VernacBeginSection(id) =>
      @lib.hov(2, ppv_keyword("Section") + @lib.spc() + @printing.pr_lident(id))
    VernacEndSegment(id) =>
      @lib.hov(2, ppv_keyword("End") + @lib.spc() + @printing.pr_lident(id))
    VernacNotation(infix, ntn_decl) =>
      @lib.hov(
        2,
        @lib.hov(
          0,
          ppv_keyword(if infix { "Infix" } else { "Notation" }) +
          @lib.spc() +
          ppv_pr_notation_declaration(ntn_decl),
        ),
      )
    VernacReservedNotation(_, (s, l)) =>
      ppv_keyword("Reserved Notation") +
      @lib.spc() +
      @printing.pr_ast(@lib.qs, s) +
      ppv_pr_syntax_modifiers(l)
    VernacDeclareCustomEntry(s) =>
      ppv_keyword("Declare Custom Entry ") + @lib.str(s)
    VernacRequire(from, exp, l) => {
      let from = match from {
        None => @lib.mt()
        Some(r) =>
          ppv_keyword("From") + @lib.spc() + ppv_pr_module(r) + @lib.spc()
      }
      @lib.hov(
        2,
        from +
        ppv_keyword("Require") +
        @lib.spc() +
        ppv_pr_require_token(exp) +
        @lib.prlist_with_sep(ppv_sep, ppv_pr_import_module, l),
      )
    }
    VernacImport(f, l) =>
      ppv_pr_export_with_cats(f) +
      @lib.spc() +
      @lib.prlist_with_sep(ppv_sep, ppv_pr_import_module, l)
    // Modules and Module Types
    VernacDefineModule(export_, m, bl, tys, bd) => {
      let b = ppv_pr_module_binders(bl, ppv_pr_lconstr_expr)
      @lib.hov(
        2,
        ppv_keyword("Module") +
        @lib.spc() +
        ppv_pr_require_token(export_) +
        @printing.pr_lident(m) +
        b +
        ppv_pr_of_module_type(ppv_pr_lconstr_expr, tys) +
        (if bd.is_empty() { @lib.mt() } else { @lib.str(":= ") }) +
        ppv_prlist_with_sep(
          () => @lib.str(" <+"),
          x => ppv_pr_module_ast_inl(true, ppv_pr_lconstr_expr, x),
          bd,
        ),
      )
    }
    VernacDeclareModule(export_, id, bl, m1) => {
      let b = ppv_pr_module_binders(bl, ppv_pr_lconstr_expr)
      @lib.hov(
        2,
        ppv_keyword("Declare Module") +
        @lib.spc() +
        ppv_pr_require_token(export_) +
        @printing.pr_lident(id) +
        b +
        @lib.str(" :") +
        ppv_pr_module_ast_inl(true, ppv_pr_lconstr_expr, m1),
      )
    }
    VernacDeclareModuleType(id, bl, tyl, m) => {
      let b = ppv_pr_module_binders(bl, ppv_pr_lconstr_expr)
      let pr_mt = (x : ModuleAstInl) => {
        ppv_pr_module_ast_inl(true, ppv_pr_lconstr_expr, x)
      }
      @lib.hov(
        2,
        ppv_keyword("Module Type ") +
        @printing.pr_lident(id) +
        b +
        ppv_prlist_strict(m => @lib.str(" <:") + pr_mt(m), tyl) +
        (if m.is_empty() { @lib.mt() } else { @lib.str(":= ") }) +
        ppv_prlist_with_sep(() => @lib.str(" <+ "), pr_mt, m),
      )
    }
    VernacInclude(mexprs) => {
      let pr_m = (x : ModuleAstInl) => {
        ppv_pr_module_ast_inl(false, ppv_pr_lconstr_expr, x)
      }
      @lib.hov(
        2,
        ppv_keyword("Include") +
        @lib.spc() +
        ppv_prlist_with_sep(() => @lib.str(" <+ "), pr_m, mexprs),
      )
    }

    // Auxiliary file and library management
    VernacDeclareMLModule(l) =>
      @lib.hov(
        2,
        ppv_keyword("Declare ML Module") +
        @lib.spc() +
        @lib.prlist_with_sep(ppv_sep, @lib.qs, l),
      )
    VernacChdir(None) => ppv_keyword("Pwd")
    VernacChdir(Some(s)) => ppv_keyword("Cd ") + @lib.qs(s)
    VernacSetOption(export_, na, v) => {
      let export_ = if export_ {
        ppv_keyword("Export") + @lib.spc()
      } else {
        @lib.mt()
      }
      let set = if v == OptionUnset { "Unset" } else { "Set" }
      @lib.hov(
        2,
        export_ + ppv_keyword(set) + @lib.spc() + ppv_pr_set_option(na, v),
      )
    }
    VernacExtraDependency(from, file, id) =>
      @lib.hov(
        2,
        ppv_keyword("From") +
        @lib.spc() +
        ppv_pr_module(from) +
        @lib.spc() +
        ppv_keyword("Extra") +
        @lib.spc() +
        ppv_keyword("Dependency") +
        @lib.spc() +
        @lib.qs(file) +
        @lib.pr_opt(
          x => @lib.spc() + ppv_keyword("as") + @lib.spc() + @printing.pr_id(x),
          id,
        ),
      )
    VernacExtend(s, c) => ppv_pr_extend(s, c)
    VernacProofMode(s) => ppv_keyword("Proof Mode") + @lib.str(s)
  }
}

///|
/// [pr_control_flag]
fn ppv_pr_control_flag(p : ControlFlag) -> @lib.Pp {
  let w = match p.v {
    ControlTime => ppv_keyword("Time")
    ControlInstructions => ppv_keyword("Instructions")
    ControlProfile(f) => ppv_keyword("Profile") + @lib.pr_opt(@lib.qstring, f)
    ControlRedirect(s) => ppv_keyword("Redirect") + @lib.spc() + @lib.qs(s)
    ControlTimeout(n) => ppv_keyword("Timeout ") + @lib.int(n)
    ControlAllocLimit(n) => ppv_keyword("AllocLimit ") + @lib.int64(n / 1000L)
    ControlFail => ppv_keyword("Fail")
    ControlSucceed => ppv_keyword("Succeed")
  }
  w + @lib.spc()
}

///|
/// [pr_vernac_control]
fn ppv_pr_vernac_control(flags : @list.List[ControlFlag]) -> @lib.Pp {
  @lib.prlist(ppv_pr_control_flag, flags)
}

///|
/// [Ppvernac.pr_vernac_expr]: prints a vernac expression without dot.
pub fn pr_vernac_expr(v : VernacExpr) -> @lib.Pp raise {
  match v {
    VernacSynPure(e) => ppv_pr_synpure_vernac_expr(e)
    VernacSynterp(e) => ppv_pr_synterp_vernac_expr(e)
  }
}

///|
/// [Ppvernac.pr_vernac]: prints a vernac expression and closes it with a
/// dot.
pub fn pr_vernac(v : VernacControl) -> @lib.Pp raise {
  let { control, attrs, expr, } = v.v
  ppv_pr_vernac_control(control) +
  pr_vernac_attributes(attrs) +
  pr_vernac_expr(expr) +
  ppv_sep_end(expr)
}
