// Port of vernac/himsg.ml (fourth part): registration of the generic error
// printers ([CErrors.register_handler]) and of the [bad-relevance] warning
// printer. See himsg.mbt for the deviations; specific to this part:
// * [explain_exn_default]: [Gramlib.Grammar.ParseError] is
//   [@gramlib.ParseError], [CLexer.Error.E] is [@parsing.LexerErrorE],
//   [Sys_error] is [SysError] (loadpath_system.mbt), [Sys.Break] is
//   [@lib.Break]. MoonBit has no [Out_of_memory] / [Stack_overflow]
//   exceptions (running out of memory or stack aborts the program), so
//   these two cases have no counterpart.
// * [Unhandled]/[wrap_unhandled] is an [Option] result; the handlers
//   cannot raise (see himsg.mbt), so an error raised by an explainer is
//   printed as [CErrors.print_gen] prints an exception raised by a printer.
// * [Tacticals.FailError]'s printer is already registered by
//   src/tactics/tacticals.mbt (with the same message), since tactics is
//   ported without vernac; [Logic_monad.TacticFailure e] is explained as
//   [e] when this handler explains [e] (otherwise the engine's own
//   [TacticFailure] handler prints [e]).
// * Handlers see errors without their location wrapper ([CErrors.print]
//   strips it); the error carried by [TacticFailure] is stripped here.
// * The printer of the [bad-relevance] warning cannot raise: an error
//   raised while explaining the bad relevance (which OCaml propagates out
//   of the warning) is rendered as an exception raised by a printer.

///|
/// [CErrors.print_anomaly askreport e] (private in src/lib).
fn himsg_print_anomaly(askreport : Bool, e : Error) -> @lib.Pp {
  let raw = match @lib.Loc::strip(e) {
    @lib.Anomaly(_, s, pps) =>
      (match s {
        None => @lib.mt()
        Some(s) => @lib.str("in ") + @lib.str(s) + @lib.str(":") + @lib.spc()
      }) +
      pps
    // OCaml's [Printexc.to_string (Failure msg)]: [Failure("msg")]
    Failure(msg) =>
      @lib.str("Uncaught exception ") +
      @lib.str("Failure(\"" + @clib.CString::escaped(msg) + "\")") +
      @lib.str(".")
    e =>
      @lib.str("Uncaught exception ") + @lib.str(e.to_string()) + @lib.str(".")
  }
  if askreport {
    @lib.hov(0, @lib.str("Anomaly") + @lib.spc() + @lib.quote(raw)) +
    @lib.spc() +
    @lib.hov(
      0,
      @lib.str("Please report at ") +
      @lib.str(@lib.wwwbugtracker) +
      @lib.str("."),
    )
  } else {
    @lib.hov(0, raw)
  }
}

///|
/// What [CErrors.print_gen] prints when the printer of [e] raises [exn]
/// (the extra information of [e] is appended by [CErrors.print]).
fn himsg_in_exception_printer(exn : Error, e : Error) -> @lib.Pp {
  @lib.str("<in exception printer>:") +
  @lib.spc() +
  himsg_print_anomaly(true, exn) +
  @lib.CErrors::print_extra(exn) +
  @lib.fnl() +
  @lib.str("<original exception>:") +
  @lib.spc() +
  himsg_print_anomaly(false, e)
}

///|
/// [wrap_unhandled f e], for handlers that may raise.
fn himsg_wrap_unhandled(f : (Error) -> @lib.Pp? raise, e : Error) -> @lib.Pp? {
  f(e) catch {
    exn => Some(himsg_in_exception_printer(exn, e))
  }
}

///|
/// [explain_exn_default]: basic interaction exceptions.
fn himsg_explain_exn_default(e : Error) -> @lib.Pp? {
  match e {
    @gramlib.ParseError(txt) =>
      Some(
        @lib.hov(0, @lib.str("Syntax error: ") + @lib.str(txt) + @lib.str(".")),
      )
    @parsing.LexerErrorE(err) => Some(@lib.hov(0, @lib.str(err.to_string())))
    SysError(msg) =>
      Some(@lib.hov(0, @lib.str("System error: ") + @lib.quote(@lib.str(msg))))
    @lib.Break => Some(@lib.hov(0, @lib.str("User interrupt.")))
    // Otherwise, not handled here
    _ => None
  }
}

///|
/// [Nametab.GlobalizationError q]: the reference was not found, with
/// suggestions of close names.
fn himsg_explain_globalization_error(
  q : @lib.CAst[@library.FullPath],
) -> @lib.Pp {
  // XXX also add quickfix handler
  let ppq = @library.string_of_qualid(q)
  let len = himsg_utf8_length(ppq)
  let others = if len <= 2 {
    // for very small strings results are bad (eg "x not found, did you mean
    // S")
    []
  } else {
    // limit copied from rust (but the distance algorithm isn't exactly the
    // same)
    @library.xrefs.locate_upto(limit=if len / 3 > 1 { len / 3 } else { 1 }, q)
  }
  let ppothers = if others.is_empty() {
    @lib.mt()
  } else {
    @lib.spc() +
    @lib.str("Did you mean") +
    @lib.spc() +
    @lib.pr_choice(
      (x : (@lib.CAst[@library.FullPath], @library.ExtendedGlobalReference)) => {
        @library.pr_qualid(x.0)
      },
      @list.List(others),
    ) +
    @lib.str("?")
  }
  @lib.str("The reference") +
  @lib.spc() +
  @lib.str(ppq) +
  @lib.spc() +
  @lib.str("was not found") +
  @lib.spc() +
  @lib.str("in the current") +
  @lib.spc() +
  @lib.str("environment.") +
  ppothers
}

///|
/// OCaml's [String.length]: the number of bytes of the UTF-8 encoding.
fn himsg_utf8_length(s : String) -> Int32 {
  let mut n = 0
  for c in s {
    let code = c.to_int()
    n += if code < 0x80 {
      1
    } else if code < 0x800 {
      2
    } else if code < 0x10000 {
      3
    } else {
      4
    }
  }
  n
}

///|
/// [vernac_interp_error_handler]
fn himsg_vernac_interp_error_handler(e : Error) -> @lib.Pp? raise {
  let pp = match e {
    @kernel.UniverseInconsistency(_, _, _, _) as i =>
      @lib.str("Universe inconsistency.") +
      @lib.spc() +
      himsg_explain_universe_inconsistency(
        @engine.sort_printer_of_binders(@engine.empty_binders),
        i,
      ) +
      @lib.str(".")
    @kernel.EliminationErrorExn(i) =>
      himsg_explain_elimination_error(
        @engine.quality_printer_of_binders(@engine.empty_binders),
        i,
      )
    @kernel.TypeError(env, te) =>
      explain_type_error(env, @engine.EvarMap::from_env(env), te)
    @pretyping.PretypeError(ctx, sigma, te) =>
      explain_pretype_error(ctx, sigma, te)
    @proofs.ClenvCannotUnify(env, sigma, clenv, t1, t2, reason) => {
      let (sigma, f) = @proofs.replace_clenv_metas(env, sigma, clenv)
      explain_pretype_error(env, sigma, CannotUnify(f(t1), f(t2), reason))
    }
    @interp.PrimTokenNotationError(kind, ctx, sigma, te) =>
      himsg_explain_prim_token_notation_error(kind, ctx, sigma, te)
    @pretyping.TypeClassError(env, sigma, te) =>
      explain_typeclass_error(env, sigma, te)
    @kernel.InductiveError(env, e) => explain_inductive_error(env, e)
    @kernel.IncompatTypes(typ, x, y) => himsg_explain_incompat_types(typ, x, y)
    @kernel.IncompatInd(ind, x, y) => himsg_explain_incompat_ind(ind, x, y)
    @kernel.ModuleTypingError(e) => explain_module_error(e)
    @interp.ModuleInternalizationError(e) =>
      explain_module_internalization_error(e)
    @pretyping.RecursionSchemeError(env, e) =>
      explain_recursion_scheme_error(env, e)
    @pretyping.PatternMatchingError(env, sigma, e) =>
      explain_pattern_matching_error(env, sigma, e)
    @pretyping.ReductionTacticError(e) =>
      himsg_explain_reduction_tactic_error(e)
    @pretyping.NotInductive(env, sigma, t) =>
      himsg_explain_not_inductive(env, sigma, t)
    @proofs.RefinerError(env, sigma, e) => explain_refiner_error(env, sigma, e)
    @library.GlobalizationError(q) => himsg_explain_globalization_error(q)
    @engine.TacticFailure(e) =>
      return himsg_vernac_interp_error_handler(@lib.Loc::strip(e))
    @kernel.RewriteRulesNotAllowed(symb_or_rule) =>
      himsg_error_not_allowed_rewrite_rules(symb_or_rule)
    _ => return None
  }
  Some(pp)
}

///|
fn init_himsg_part4() -> Unit {
  @lib.CErrors::register_handler(e => himsg_explain_exn_default(e))
  @lib.CErrors::register_handler(e => {
    himsg_wrap_unhandled(himsg_vernac_interp_error_handler, e)
  })
  @lib.CErrors::register_handler(e => {
    himsg_wrap_unhandled(
      e => {
        match e {
          @interp.NotationAsReferenceError(e) =>
            Some(himsg_explain_notation_not_reference(e))
          _ => None
        }
      },
      e,
    )
  })
  @pretyping.bad_relevance_msg.register_printer(x => {
    let (env, sigma, b) = x
    himsg_explain_bad_relevance(env, sigma, b) catch {
      exn =>
        @lib.str("<in exception printer>:") +
        @lib.spc() +
        himsg_print_anomaly(true, exn)
    }
  })
}
