// Port of vernac/metasyntax.ml, third part: registration of notation
// interpretations, scopes, the main entry points (Notation, Infix, Reserved
// Notation, where-notations), delimiters and scope classes, abbreviations,
// activation of notations and custom entries. See metasyntax.mbt for the
// deviations.

// ---------------------------------------------------------------------------
// Registration of notation interpretation

///|
/// [notation_obj]
priv struct MsynNotationObj {
  notobj_local : Bool
  notobj_scope : String?
  notobj_interp : @interp.Interpretation
  notobj_coercion : @interp.EntryCoercionKind?
  notobj_use : @interp.NotationUse?
  notobj_user_warns : @lib.UserWarn?
  notobj_notation : (@interp.Notation, @interp.NotationLocation)
  notobj_specific_pp_rules : @printing.NotationPrintingRules?
}

///|
/// [load_notation_common silently_define_scope_if_undefined _ nobj]
fn msyn_load_notation_common(
  silently_define_scope_if_undefined : Bool,
  _i : Int32,
  nobj : MsynNotationObj,
) -> Unit raise {
  // When the default shall be to require that a scope already exists the
  // call to ensure_scope will have to be removed
  match nobj.notobj_scope {
    None => ()
    Some(sc) =>
      if silently_define_scope_if_undefined {
        // Don't warn if the scope is not defined: there was already a
        // warning at "cache" time
        @interp.declare_scope(sc)
      } else {
        @interp.ensure_scope(sc)
      }
  }
}

///|
/// [open_notation nobj]
fn msyn_open_notation(nobj : MsynNotationObj) -> Unit raise {
  let scope = nobj.notobj_scope
  let (ntn, df) = nobj.notobj_notation
  let pat = nobj.notobj_interp
  let user_warns = nobj.notobj_user_warns
  let scope : @interp.NotationWithOptionalScope = match scope {
    None => LastLonelyNotation
    Some(sc) => NotationInScope(sc)
  }
  // Declare the notation
  match nobj.notobj_use {
    Some(use_) =>
      @interp.declare_notation(
        (scope, ntn),
        pat,
        df,
        use_~,
        nobj.notobj_coercion,
        user_warns,
      )
    None => ()
  }
  // Declare specific format if any
  match nobj.notobj_specific_pp_rules {
    Some(pp_sy) =>
      if msyn_specific_format_to_declare((scope, ntn), pp_sy) {
        @printing.declare_specific_notation_printing_rules((scope, ntn), pp_sy)
      }
    None => ()
  }
}

///|
/// [cache_notation o]
fn msyn_cache_notation(o : MsynNotationObj) -> Unit raise {
  msyn_load_notation_common(false, 1, o)
  msyn_open_notation(o)
}

///|
/// [inNotation]
let msyn_in_notation : (MsynNotationObj) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("NOTATION"),
    open_function: @library.simple_open(
      cat=@interp.notation_cat,
      msyn_open_notation,
    ),
    cache_function: msyn_cache_notation,
    subst_function: (subst, nobj) => {
      ..nobj,
      notobj_interp: @interp.subst_interpretation(subst, nobj.notobj_interp),
    },
    load_function: (i, o) => msyn_load_notation_common(true, i, o),
    classify_function: nobj => {
      if nobj.notobj_local {
        Dispose
      } else {
        Substitute
      }
    },
  },
)

// ---------------------------------------------------------------------------
// Registration of interpretation scopes opening/closing

///|
/// [cache_scope (local,op,sc)]
fn msyn_cache_scope(o : (Bool, Bool, String)) -> Unit {
  let (_, op, sc) = o
  if op {
    @interp.open_scope(sc)
  } else {
    @interp.close_scope(sc)
  }
}

///|
/// [inScope]
let msyn_in_scope : ((Bool, Bool, String)) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("SCOPE"),
    cache_function: o => msyn_cache_scope(o),
    open_function: @library.simple_open(cat=@interp.notation_cat, o => {
      msyn_cache_scope(o)
    }),
    subst_function: (_, sc) => sc,
    discharge_function: o => if o.0 { None } else { Some(o) },
    classify_function: o => if o.0 { Dispose } else { Substitute },
  },
)

///|
/// [open_close_scope local ~to_open sc]: [Open Scope] / [Close Scope].
pub fn open_close_scope(
  local_ : LocalityFlag,
  to_open~ : Bool,
  sc : String,
) -> Unit raise {
  @library.Lib::add_leaf(
    msyn_in_scope((local_, to_open, @interp.normalize_scope(sc))),
  )
}

// ---------------------------------------------------------------------------

///|
/// [with_lib_stk_protection f x]
fn[A, B] msyn_with_lib_stk_protection(f : (A) -> B raise, x : A) -> B raise {
  let st = @library.LibInterp::freeze()
  defer @library.LibInterp::unfreeze(st)
  f(x)
}

///|
/// [with_syntax_protection f x]: run [f x], restoring the library stack,
/// the grammar and the notation state afterwards.
pub fn[A, B] with_syntax_protection(f : (A) -> B raise, x : A) -> B raise {
  msyn_with_lib_stk_protection(
    y => {
      @parsing.Procq::with_grammar_rule_protection(
        z => @interp.with_notation_protection(f, z),
        y,
      )
    },
    x,
  )
}

// ---------------------------------------------------------------------------
// Recovering existing syntax

///|
/// [exception NoSyntaxRule]
priv suberror MsynNoSyntaxRule

///|
/// [recover_notation_syntax loc ntn]
fn msyn_recover_notation_syntax(
  loc : @lib.Loc?,
  ntn : @interp.Notation,
) -> MsynSyntaxExtension raise {
  let prec = @interp.level_of_notation(ntn) catch {
    _ => raise MsynNoSyntaxRule
  }
  let pa_typs = @parsing.non_terminals_of_notation(ntn) catch {
    _ => raise MsynNoSyntaxRule
  }
  let pa_rule = Some(@parsing.grammar_of_notation(ntn)) catch { _ => None }
  let pp_rule = @printing.find_generic_notation_printing_rule(ntn)
  {
    synext_level: prec,
    synext_hack_level: false,
    synext_nottyps: pa_typs,
    synext_notgram: pa_rule,
    synext_notprint: pp_rule,
    synext_location: loc,
  }
}

///|
/// [recover_squash_syntax sy]
fn msyn_recover_squash_syntax(
  sy : @parsing.OneNotationGrammar,
) -> @parsing.NotationGrammar raise {
  // use `None` because this entire function is a hack anyways...
  let sq = msyn_recover_notation_syntax(None, @interp.mk_ntn_in_constr("{ _ }"))
  match sq.synext_notgram {
    Some(gram) => gram.prepend(sy)
    None => raise MsynNoSyntaxRule
  }
}

// ---------------------------------------------------------------------------
// Main entry point for building parsing and printing rules

///|
/// [make_pa_rule (typs,symbols) parsing_data]
fn msyn_make_pa_rule(
  sy_data : (MsynSubentryTypes, @list.List[@interp.Symbol]),
  parsing_data : MsynSynPaData,
) -> @parsing.NotationGrammar raise {
  let (typs, symbols) = sy_data
  let assoc = msyn_recompute_assoc(typs)
  let prod = msyn_make_production(parsing_data.prec_for_grammar, typs, symbols)
  let sy : @parsing.OneNotationGrammar = {
    notgram_level: parsing_data.prec_for_grammar,
    notgram_needs_hack: parsing_data.needs_hack,
    notgram_assoc: assoc,
    notgram_notation: parsing_data.ntn_for_grammar,
    notgram_prods: prod,
    notgram_typs: parsing_data.typs_for_grammar,
  }
  // By construction, the rule for "{ _ }" is declared, but we need to
  // redeclare it because the file where it is declared needs not be open
  // when the current file opens (especially in presence of -nois)
  if parsing_data.need_squash {
    msyn_recover_squash_syntax(sy)
  } else {
    @list.List([sy])
  }
}

///|
/// [make_pp_rule level (typs,symbols) fmt]
fn msyn_make_pp_rule(
  level : Int32,
  sy_data : (MsynSubentryTypes, @list.List[@interp.Symbol]),
  fmt : @list.List[MsynLocUnp]?,
) -> @list.List[@printing.Unparsing] raise {
  let (typs, symbols) = sy_data
  match fmt {
    None => {
      let hunks = msyn_make_hunks(typs, symbols, level)
      if hunks.any(h => h.1 is (UnpCut(PpBrk(_, _)) | UnpListMetaVar(_, _))) {
        @list.List([UnpBox(PpHOVB(0), hunks)])
      } else {
        // Optimization to work around what seems an ocaml Format bug (see
        // Mantis #7804/#7807)
        hunks.map(h => h.1) // drop locations which are dummy
      }
    }
    Some(fmt) => {
      let (vars, typs) = typs.unzip()
      msyn_hunks_of_format(level, vars, typs, symbols, fmt)
    }
  }
}

///|
/// [make_parsing_rules main_data sd]
fn msyn_make_parsing_rules(
  main_data : NotationMainData,
  sd : MsynSynData,
) -> @parsing.NotationGrammar? raise {
  if main_data.onlyprinting {
    None
  } else {
    Some(msyn_make_pa_rule(sd.pa_syntax_data, sd.not_data))
  }
}

// ---------------------------------------------------------------------------
// Main functions about notations

///|
/// [make_generic_printing_rules reserved main_data ntn sd]
fn msyn_make_generic_printing_rules(
  reserved : Bool,
  main_data : NotationMainData,
  ntn : @interp.Notation,
  sd : MsynSynData,
) -> @printing.GenericNotationPrintingRules? raise {
  let level = sd.level.0.notation_level
  fn make_rule(
    rule : @list.List[@printing.Unparsing],
  ) -> @printing.GenericNotationPrintingRules {
    {
      notation_printing_reserved: reserved,
      notation_printing_rules: {
        notation_printing_unparsing: rule,
        notation_printing_level: level,
      },
    }
  }

  // the [Not_found] case
  fn fallback() -> @printing.GenericNotationPrintingRules? raise {
    Some(
      make_rule(msyn_make_pp_rule(level, sd.pp_syntax_data, main_data.format)),
    )
  }

  match @printing.find_generic_notation_printing_rule(ntn) {
    None => fallback()
    Some(rules) =>
      match main_data.format {
        None if !msyn_has_implicit_format(sd.pp_syntax_data.1) =>
          // A printing-only reservation may have supplied the default rule
          // at a different level, including through an explicit format.
          // Keep layouts that differ from the default.
          if main_data.onlyprinting {
            Some(rules)
          } else {
            let (variables, symbols) = sd.pp_syntax_data
            let previous_rules = rules.notation_printing_rules
            let previous_entries = @parsing.non_terminals_of_notation(ntn) catch {
              _ => return fallback()
            }
            let previous_variables = msyn_combine(
              variables.map(x => x.0),
              previous_entries,
            )
            let previous_default = msyn_make_pp_rule(
              previous_rules.notation_printing_level,
              (previous_variables, symbols),
              None,
            )
            // Compiled formats carry argument levels as well as layout.
            if msyn_for_all2eq(
                @printing.unparsing_eq,
                previous_rules.notation_printing_unparsing,
                previous_default,
              ) {
              let default_rules = make_rule(
                msyn_make_pp_rule(level, sd.pp_syntax_data, None),
              )
              Some({
                ..default_rules,
                notation_printing_reserved: rules.notation_printing_reserved,
              })
            } else {
              Some(rules)
            }
          }
        _ =>
          if !reserved && main_data.onlyprinting {
            // No intent to define a generic format
            Some(rules)
          } else {
            let rules2 = make_rule(
              msyn_make_pp_rule(level, sd.pp_syntax_data, main_data.format),
            )
            msyn_check_reserved_format(
              ntn,
              rules,
              rules2.notation_printing_rules,
            )
            Some(rules2)
          }
      }
  }
}

///|
/// [make_syntax_rules loc reserved main_data ntn sd]
fn msyn_make_syntax_rules(
  loc : @lib.Loc?,
  reserved : Bool,
  main_data : NotationMainData,
  ntn : @interp.Notation,
  sd : MsynSynData,
) -> MsynSyntaxExtension raise {
  for f in sd.msgs {
    f()
  }
  // Prepare the parsing and printing rules
  let pa_rules = msyn_make_parsing_rules(main_data, sd)
  let pp_rules = msyn_make_generic_printing_rules(reserved, main_data, ntn, sd)
  {
    synext_level: sd.level,
    synext_hack_level: sd.not_data.needs_hack,
    synext_nottyps: sd.subentries.map(x => x.1),
    synext_notgram: pa_rules,
    synext_notprint: pp_rules,
    synext_location: loc,
  }
}

// Main entry point for building specific printing rules

///|
/// [make_specific_printing_rules etyps symbols level pp_rule format]
fn msyn_make_specific_printing_rules(
  etyps : MsynSubentryTypes,
  symbols : @list.List[@interp.Symbol],
  level : @interp.Level?,
  pp_rule : @printing.GenericNotationPrintingRules?,
  format : @list.List[MsynLocUnp]?,
) -> @printing.NotationPrintingRules? raise {
  match level {
    None => None
    Some((lev, _)) => {
      let level = lev.notation_level
      match (format, pp_rule) {
        (None, Some(_)) if !msyn_has_implicit_format(symbols) => None
        _ =>
          Some({
            notation_printing_unparsing: msyn_make_pp_rule(
              level,
              (etyps, symbols),
              format,
            ),
            notation_printing_level: level,
          })
      }
    }
  }
}

// Miscellaneous

///|
/// [warn_unused_interpretation]
let msyn_warn_unused_interpretation : @lib.WarnMsg[Bool] = @lib.CWarnings::create(
  name="unused-notation",
  category=@lib.CoreCategories::parsing(),
  b => {
    @lib.strbrk("Interpretation is used neither for printing nor for parsing, ") +
    (if b {
      @lib.strbrk("the declaration could be replaced by \"Reserved Notation\".")
    } else {
      @lib.strbrk("the declaration could be removed.")
    })
  },
)

///|
/// [make_use reserved onlyparse onlyprint]
fn msyn_make_use(
  reserved : Bool,
  onlyparse : Bool,
  onlyprint : Bool,
) -> @interp.NotationUse? raise {
  match (onlyparse, onlyprint) {
    (false, false) => Some(ParsingAndPrinting)
    (true, false) => Some(OnlyParsing)
    (false, true) => Some(OnlyPrinting)
    (true, true) => {
      msyn_warn_unused_interpretation.warn(reserved)
      None
    }
  }
}

///|
/// [make_notation_interpretation ~local loc main_data notation_symbols ntn
/// syntax_rules df env ?impls c scope]
fn msyn_make_notation_interpretation(
  local_~ : Bool,
  loc : @lib.Loc?,
  main_data : NotationMainData,
  notation_symbols : @interp.NotationSymbols,
  ntn : @interp.Notation,
  syntax_rules : SyntaxRules,
  df : String,
  env : @kernel.Env,
  impls~ : @interp.InternalizationEnv = @interp.empty_internalization_env,
  c : @interp.ConstrExpr,
  scope : String?,
) -> MsynNotationObj raise {
  let mainvars = notation_symbols.mainvars
  let maintypes = notation_symbols.maintypes
  let symbols = notation_symbols.symbols
  // Recover types of variables and pa/pp rules; redeclare them if needed
  let (level, sy_typs, main_data, sy_pp_rules) = match syntax_rules {
    PrimTokenSyntax => (None, @list.List([]), main_data, None)
    SpecificSyntax(sy) => {
      // If the only printing flag has been explicitly requested, put it
      // back
      let main_data = {
        ..main_data,
        onlyprinting: main_data.onlyprinting ||
        (sy.synext_notgram is None && !main_data.onlyparsing),
      }
      (Some(sy.synext_level), sy.synext_nottyps, main_data, sy.synext_notprint)
    }
  }
  // Declare interpretation
  let sy_typs = msyn_combine(mainvars, sy_typs)
  let interp_types = msyn_make_internalization_vars(maintypes, sy_typs)
  let sy_pp_rules = msyn_make_specific_printing_rules(
    sy_typs,
    symbols,
    level,
    sy_pp_rules,
    main_data.format,
  )
  let path = (
    @library.Lib::library_dp(),
    @library.Lib::current_dirpath(true),
    loc,
  )
  let df2 = (ntn, (path, df))
  let nenv : @interp.NotationInterpEnv = {
    ninterp_var_type: interp_types,
    ninterp_raw_types: maintypes,
  }
  let (i_varscopes, ac, reversibility) = @interp.interp_notation_constr(
    env,
    impls~,
    nenv,
    c,
  )
  let plevel : @interp.Level = match level {
    Some(l) => l
    None => // numeral: irrelevant
      (@interp.constr_lowest_level, @list.List([]))
  }
  let interp = msyn_make_interpretation_vars(
    maintypes, plevel, i_varscopes, sy_typs,
  )
  let vars = msyn_combine(mainvars, interp)
  let (onlyparsing, coe) = msyn_printability(
    level,
    sy_typs,
    vars,
    main_data.onlyparsing,
    reversibility,
    ac,
  )
  let main_data = { ..main_data, onlyparsing, }
  let use_ = msyn_make_use(false, onlyparsing, main_data.onlyprinting)
  {
    notobj_local: local_,
    notobj_scope: scope,
    notobj_use: use_,
    notobj_interp: (vars, ac),
    notobj_coercion: coe,
    notobj_user_warns: main_data.user_warns,
    notobj_notation: df2,
    notobj_specific_pp_rules: sy_pp_rules,
  }
}

///|
/// [warn_at_level_200] (close #21670 once this hack is removed)
let msyn_warn_at_level_200 : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="at-level-200-changed",
  category=@lib.Deprecation::get_generic_cat("9.3"),
  _ => {
    @lib.str(
      "For backwards compatibility non left recursive notations declared at level 200",
    ) +
    @lib.spc() +
    @lib.str(
      "are actually at level 10, with any right-recursion being at level 200.",
    ) +
    @lib.spc() +
    @lib.str("In the future level 200 will be treated as a normal level.") +
    @lib.spc() +
    @lib.str("To keep the current behaviour, use \"at level 10\",") +
    @lib.spc() +
    @lib.str("remove any \"right associativity\" annotation,") +
    @lib.spc() +
    @lib.str(
      "and if right recursive add \"x at level 200\" where \"x\" is the last argument.",
    )
  },
)

///|
/// [warn_at_level_200 synext]
fn msyn_warn_at_level_200_if(synext : MsynSyntaxExtension) -> Unit raise {
  if synext.synext_hack_level {
    msyn_warn_at_level_200.warn(())
  }
}

// Notations without interpretation (Reserved Notation)

///|
/// [add_reserved_notation ~local ~infix (df, mods)]: [Reserved Notation] /
/// [Reserved Infix]; adds only the parsing/printing rule of a notation.
pub fn add_reserved_notation(
  local_~ : Bool,
  infix~ : Bool,
  d : (@lib.CAst[String], @list.List[@lib.CAst[SyntaxModifier]]),
) -> Unit raise {
  let (lstr, mods) = d
  let loc = lstr.loc
  let df = lstr.v
  let (main_data, mods) = msyn_interp_non_syntax_modifiers(
    reserved=true,
    infix~,
    abbrev=false,
    None,
    mods,
  )
  let mods = msyn_interp_modifiers(main_data.entry, mods)
  let (notation_symbols, is_prim_token) = msyn_analyze_notation_tokens(
    onlyprinting=main_data.onlyprinting,
    infix~,
    main_data.entry,
    df,
  )
  let notation_symbols = if infix {
    msyn_adjust_reserved_infix_notation(notation_symbols)
  } else {
    notation_symbols
  }
  let ntn = @interp.make_notation_key(main_data.entry, notation_symbols.symbols)
  if is_prim_token {
    @lib.user_err(
      loc?,
      @lib.str(
        "Notations for numbers or strings are primitive and need not be reserved.",
      ),
    )
  }
  let sd = msyn_compute_syntax_data(
    local_~,
    main_data,
    notation_symbols,
    ntn,
    mods,
  )
  let synext = msyn_make_syntax_rules(loc, true, main_data, ntn, sd)
  msyn_warn_at_level_200_if(synext)
  @library.Lib::add_leaf(msyn_in_syntax_extension((local_, (ntn, synext))))
}

///|
/// [notation_interpretation_decl]: all the information necessary to declare
/// a notation interpretation, once the syntax is declared or recovered from
/// a previous declaration.
struct NotationInterpretationDecl {
  decl : NotationDeclaration
  main_data : NotationMainData
  notation_symbols : @interp.NotationSymbols
  ntn : @interp.Notation
  syntax_rules : SyntaxRules
}

// Notations associated to a where clause

///|
/// [prepare_where_notation ntn_decl]: interpret the modifiers of a
/// where-notation (whose parsing rule must already exist).
pub fn prepare_where_notation(
  ntn_decl : NotationDeclaration,
) -> NotationInterpretationDecl raise {
  let df = ntn_decl.ntn_decl_string.v
  let modifiers = ntn_decl.ntn_decl_modifiers
  let ll = ntn_decl.ntn_decl_loc
  let (main_data, mods) = msyn_interp_non_syntax_modifiers(
    reserved=false,
    infix=false,
    abbrev=false,
    None,
    modifiers,
  )
  match mods {
    More(_, tail=_) =>
      @lib.user_err(
        @lib.str("Only modifiers not affecting parsing are supported here."),
      )
    Empty => {
      let (notation_symbols, is_prim_token) = msyn_analyze_notation_tokens(
        onlyprinting=main_data.onlyprinting,
        infix=false,
        main_data.entry,
        df,
      )
      let ntn = @interp.make_notation_key(
        main_data.entry,
        notation_symbols.symbols,
      )
      let syntax_rules = if is_prim_token {
        PrimTokenSyntax
      } else {
        SpecificSyntax(msyn_recover_notation_syntax(ll, ntn)) catch {
          MsynNoSyntaxRule =>
            @lib.user_err(
              @lib.str(
                "Parsing rule for this notation has to be previously declared.",
              ),
            )
          e => raise e
        }
      }
      { decl: ntn_decl, main_data, notation_symbols, ntn, syntax_rules, }
    }
  }
}

///|
/// [add_notation_interpretation ~local env decl]: declare the
/// interpretation of a notation.
pub fn add_notation_interpretation(
  local_~ : Bool,
  env : @kernel.Env,
  d : NotationInterpretationDecl,
) -> Unit raise {
  let ntn_decl = d.decl
  let loc = ntn_decl.ntn_decl_string.loc
  let df = ntn_decl.ntn_decl_string.v
  let c = ntn_decl.ntn_decl_interp
  let sc = ntn_decl.ntn_decl_scope
  let local_ = local_ || msyn_is_local_syntax(d.ntn)
  let notation = msyn_make_notation_interpretation(
    local_~,
    loc,
    d.main_data,
    d.notation_symbols,
    d.ntn,
    d.syntax_rules,
    df,
    env,
    c,
    sc,
  )
  @library.Lib::add_leaf(msyn_in_notation(notation))
  @interp.dump_notation(@lib.CAst::make(d.ntn, loc?), sc, true)
}

///|
/// [set_notation_for_interpretation env impls decl]: set the interpretation
/// of a where-notation for interpreting a mutual block.
pub fn set_notation_for_interpretation(
  env : @kernel.Env,
  impls : @interp.InternalizationEnv,
  d : NotationInterpretationDecl,
) -> Unit raise {
  let ntn_decl = d.decl
  let loc = ntn_decl.ntn_decl_string.loc
  let df = ntn_decl.ntn_decl_string.v
  let c = ntn_decl.ntn_decl_interp
  let sc = ntn_decl.ntn_decl_scope
  let notation = msyn_make_notation_interpretation(
    local_=true,
    loc,
    d.main_data,
    d.notation_symbols,
    d.ntn,
    d.syntax_rules,
    df,
    env,
    impls~,
    c,
    sc,
  )
  @library.Lib::add_leaf(msyn_in_notation(notation))
  match sc {
    Some(sc) => @library.Lib::add_leaf(msyn_in_scope((false, true, sc)))
    None => ()
  }
}

///|
/// [build_notation_syntax ~local ~infix user_warns ntn_decl]
fn msyn_build_notation_syntax(
  local_~ : Bool,
  infix~ : Bool,
  user_warns : @lib.UserWarn?,
  ntn_decl : NotationDeclaration,
) -> (
  NotationMainData,
  @interp.NotationSymbols,
  @interp.Notation,
  SyntaxRules,
  @interp.ConstrExpr,
  String,
) raise {
  let loc = ntn_decl.ntn_decl_string.loc
  let df = ntn_decl.ntn_decl_string.v
  let modifiers = ntn_decl.ntn_decl_modifiers
  let c = ntn_decl.ntn_decl_interp
  // Extract the modifiers not affecting the parsing rule
  let (main_data, syntax_modifiers) = msyn_interp_non_syntax_modifiers(
    reserved=false,
    infix~,
    abbrev=false,
    user_warns,
    modifiers,
  )
  let (notation_symbols, is_prim_token) = msyn_analyze_notation_tokens(
    onlyprinting=main_data.onlyprinting,
    infix~,
    main_data.entry,
    df,
  )
  // Add variables on both sides if an infix notation
  let (df, notation_symbols, c) = if infix {
    msyn_adjust_infix_notation(df, notation_symbols, c)
  } else {
    (df, notation_symbols, c)
  }
  // Build the canonical identifier of the syntactic part of the notation
  let ntn = @interp.make_notation_key(main_data.entry, notation_symbols.symbols)
  let syntax_rules = if is_prim_token {
    msyn_check_no_syntax_modifiers_for_numeral(syntax_modifiers)
    PrimTokenSyntax
  } else {
    match syntax_modifiers {
      Empty => {
        // No syntax data: try to rely on a previously declared rule
        fn recovered() -> SyntaxRules raise {
          let sy = msyn_recover_notation_syntax(loc, ntn)
          if sy.synext_notgram is Some(_) || main_data.onlyprinting {
            SpecificSyntax(sy)
          } else {
            let mods = {
              ..msyn_mods_default,
              level: Some(sy.synext_level.0.notation_level),
            }
            let sd = msyn_compute_syntax_data(
              local_~,
              main_data,
              notation_symbols,
              ntn,
              mods,
            )
            SpecificSyntax(
              msyn_make_syntax_rules(loc, false, main_data, ntn, sd),
            )
          }
        }

        recovered() catch {
          MsynNoSyntaxRule => {
            // Try to determine a default syntax rule
            let sd = msyn_compute_syntax_data(
              local_~,
              main_data,
              notation_symbols,
              ntn,
              msyn_mods_default,
            )
            SpecificSyntax(
              msyn_make_syntax_rules(loc, false, main_data, ntn, sd),
            )
          }
          e => raise e
        }
      }
      _ => {
        let mods = msyn_interp_modifiers(main_data.entry, syntax_modifiers)
        let sd = msyn_compute_syntax_data(
          local_~,
          main_data,
          notation_symbols,
          ntn,
          mods,
        )
        SpecificSyntax(msyn_make_syntax_rules(loc, false, main_data, ntn, sd))
      }
    }
  }
  (main_data, notation_symbols, ntn, syntax_rules, c, df)
}

///|
/// [add_notation_syntax ~local ~infix user_warns ntn_decl]: add the syntax
/// rules of a (constr) notation in the environment ([Notation] / [Infix],
/// synterp phase); the result is used by [add_notation_interpretation].
pub fn add_notation_syntax(
  local_~ : Bool,
  infix~ : Bool,
  user_warns : @lib.UserWarn?,
  ntn_decl : NotationDeclaration,
) -> NotationInterpretationDecl raise {
  // Build or rebuild the syntax rules
  let (main_data, notation_symbols, ntn, syntax_rules, c, df) = msyn_build_notation_syntax(
    local_~,
    infix~,
    user_warns,
    ntn_decl,
  )
  // Declare syntax
  msyn_syntax_rules_iter(
    sy => {
      msyn_warn_at_level_200_if(sy)
      @library.Lib::add_leaf(msyn_in_syntax_extension((local_, (ntn, sy))))
    },
    syntax_rules,
  )
  let ntn_decl_string = @lib.CAst::make(df, loc?=ntn_decl.ntn_decl_string.loc)
  let ntn_decl = { ..ntn_decl, ntn_decl_interp: c, ntn_decl_string, }
  { decl: ntn_decl, main_data, notation_symbols, ntn, syntax_rules, }
}

// ---------------------------------------------------------------------------
// Scopes, delimiters and classes bound to scopes

///|
/// [scope_command]
priv enum MsynScopeCommand {
  ScopeDeclare
  ScopeDelimAdd(String)
  ScopeDelimRemove
  ScopeClasses(@interp.AddScopeWhere?, @list.List[@pretyping.ClTyp])
}

///|
/// [load_scope_command_common silently_define_scope_if_undefined _
/// (local,scope,o)]
fn msyn_load_scope_command_common(
  silently_define_scope_if_undefined : Bool,
  _i : Int32,
  x : (Bool, String, MsynScopeCommand),
) -> Unit raise {
  let (_, scope, o) = x
  fn declare_scope_if_needed(s : String) -> Unit raise {
    if silently_define_scope_if_undefined {
      @interp.declare_scope(s)
    } else {
      @interp.ensure_scope(s)
    }
  }

  match o {
    ScopeDeclare => @interp.declare_scope(scope)
    // When the default shall be to require that a scope already exists the
    // call to declare_scope_if_needed will have to be removed below
    ScopeDelimAdd(_) => declare_scope_if_needed(scope)
    ScopeDelimRemove => declare_scope_if_needed(scope)
    ScopeClasses(_, _) => declare_scope_if_needed(scope)
  }
}

///|
/// [open_scope_command (noexport,scope,o)]
fn msyn_open_scope_command(x : (Bool, String, MsynScopeCommand)) -> Unit raise {
  let (_, scope, o) = x
  match o {
    ScopeDeclare => ()
    ScopeDelimAdd(dlm) => @interp.declare_delimiters(scope, dlm)
    ScopeDelimRemove => @interp.remove_delimiters(scope)
    ScopeClasses(where_, cl) => {
      let local_ = @library.Lib::sections_are_opened()
      for c in cl {
        match where_ {
          Some(w) => @interp.declare_scope_class(local_, scope, where_=w, c)
          None => @interp.declare_scope_class(local_, scope, c)
        }
      }
    }
  }
}

///|
/// [cache_scope_command o]
fn msyn_cache_scope_command(x : (Bool, String, MsynScopeCommand)) -> Unit raise {
  msyn_load_scope_command_common(false, 1, x)
  msyn_open_scope_command(x)
}

///|
/// [subst_scope_command (subst,(noexport,scope,o as x))]
fn msyn_subst_scope_command(
  subst : @kernel.Substitution,
  x : (Bool, String, MsynScopeCommand),
) -> (Bool, String, MsynScopeCommand) {
  let (noexport, scope, o) = x
  match o {
    ScopeClasses(where_, cl) => {
      let env = @library.Global::env()
      let cl2 = cl.filter_map(c => @interp.subst_scope_class(env, subst, c)) catch {
        e => abort("Metasyntax.subst_scope_command: \{e}")
      }
      (noexport, scope, ScopeClasses(where_, cl2))
    }
    _ => x
  }
}

///|
/// [inScopeCommand]
let msyn_in_scope_command : ((Bool, String, MsynScopeCommand)) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("DELIMITERS"),
    cache_function: msyn_cache_scope_command,
    open_function: @library.simple_open(
      cat=@interp.notation_cat,
      msyn_open_scope_command,
    ),
    load_function: (i, x) => msyn_load_scope_command_common(true, i, x),
    subst_function: msyn_subst_scope_command,
    classify_function: x => if x.0 { Dispose } else { Substitute },
  },
)

///|
/// [declare_scope local scope]: [Declare Scope].
pub fn declare_scope(local_ : LocalityFlag, scope : String) -> Unit raise {
  @library.Lib::add_leaf(msyn_in_scope_command((local_, scope, ScopeDeclare)))
}

///|
/// [add_delimiters local scope key]: [Delimit Scope].
pub fn add_delimiters(
  local_ : LocalityFlag,
  scope : String,
  key : String,
) -> Unit raise {
  @library.Lib::add_leaf(
    msyn_in_scope_command((local_, scope, ScopeDelimAdd(key))),
  )
}

///|
/// [remove_delimiters local scope]: [Undelimit Scope].
pub fn remove_delimiters(local_ : LocalityFlag, scope : String) -> Unit raise {
  @library.Lib::add_leaf(
    msyn_in_scope_command((local_, scope, ScopeDelimRemove)),
  )
}

///|
/// [add_class_scope local scope where cl]: [Bind Scope].
pub fn add_class_scope(
  local_ : LocalityFlag,
  scope : String,
  where_ : @interp.AddScopeWhere?,
  cl : @list.List[@pretyping.ClTyp],
) -> Unit raise {
  @library.Lib::add_leaf(
    msyn_in_scope_command((local_, scope, ScopeClasses(where_, cl))),
  )
}

///|
/// [interp_abbreviation_modifiers modl]
fn msyn_interp_abbreviation_modifiers(
  modl : @list.List[@lib.CAst[SyntaxModifier]],
) -> (Bool, @list.List[(String, String)]) raise {
  let (mods, skipped) = msyn_interp_non_syntax_modifiers(
    reserved=false,
    infix=false,
    abbrev=true,
    None,
    modl,
  )
  match skipped {
    More(modifier, tail=_) =>
      @lib.user_err(
        loc?=modifier.loc,
        @lib.str("Abbreviations don't support ") + pr_syntax_modifier(modifier),
      )
    Empty => (mods.onlyparsing, mods.itemscopes)
  }
}

///|
/// [add_abbreviation ~local user_warns env ident (vars,c) modl]: add a
/// syntactic definition (as in "Notation f := ...").
pub fn add_abbreviation(
  local_~ : @library.Locality,
  user_warns : @lib.UserWarnWithQf[@library.ExtendedGlobalReference]?,
  env : @kernel.Env,
  ident : String,
  def : (@list.List[String], @interp.ConstrExpr),
  modl : @list.List[@lib.CAst[SyntaxModifier]],
) -> Unit raise {
  let (vars, c) = def
  let (only_parsing, scopes) = msyn_interp_abbreviation_modifiers(modl)
  let maintypes : @list.List[@interp.NotationRawType[String]] = vars.map(v => {
    NtnRawTypeVar(NtnRawLeaf(v))
  })
  let scvars = vars.map(v => (v, msyn_assoc(v, scopes)))
  let (acvars, pat, reversibility) = match
    (vars, @interp.intern_name_alias(c)) {
    (Empty, Some((r, u))) =>
      // Check if abbreviation to a name and avoid early insertion of
      // maximal implicit arguments
      (
        @sorted_map.SortedMap::empty(),
        @interp.NotationConstr::NRef(r, u),
        @interp.ReversibilityStatus::APrioriReversible,
      )
    _ => {
      let i_vars = scvars.fold(init=@sorted_map.SortedMap::empty(), (accu, p) => {
        accu.insert(
          p.0,
          @interp.NotationVarInternalizationType::NtnInternTypeAny(p.1),
        )
      })
      let nenv : @interp.NotationInterpEnv = {
        ninterp_var_type: i_vars,
        ninterp_raw_types: @list.List([]),
      }
      @interp.interp_notation_constr(env, nenv, c)
    }
  }
  let level_arg : @parsing.ProductionLevel = NumLevel(9) // level of arguments of an application
  let sy_typs : MsynSubentryTypes = vars.map(id => {
    (id, ETConstr(InConstrEntry, None, (level_arg, InternalProd)))
  })
  let level : @interp.Level = (@interp.constr_lowest_level, @list.List([])) // not relevant
  let interp = msyn_make_interpretation_vars(
    default_if_binding=AsAnyPattern,
    maintypes,
    level,
    acvars,
    sy_typs,
  )
  let vars = msyn_combine(vars, interp)
  let onlyparsing = only_parsing ||
    msyn_printability(None, @list.List([]), vars, false, reversibility, pat).0
  @interp.Abbreviation::declare_(
    local_~,
    user_warns,
    ident,
    onlyparsing~,
    (vars, pat),
  )
}

// ---------------------------------------------------------------------------
// Activating/deactivating notations

///|
/// [cache_notation_toggle (local,(on,all,pat))]
fn msyn_cache_notation_toggle(
  x : (Bool, (Bool, Bool, @interp.NotationQueryPattern)),
) -> Unit raise {
  let (_, (on, all, pat)) = x
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let flags = @pretyping.ExternFlags::current()
  let flags = { ..flags, notations: false, }
  fn prglob(c : @pretyping.GlobConstr) -> @lib.Pp raise {
    @printing.pr_glob_constr_env(flags~, env, sigma, c)
  }

  @interp.toggle_notations(on~, all~, verbose=!@lib.quiet.val, prglob, pat)
}

///|
/// [subst_notation_toggle (subst,(local,(on,all,pat)))]
fn msyn_subst_notation_toggle(
  subst : @kernel.Substitution,
  x : (Bool, (Bool, Bool, @interp.NotationQueryPattern)),
) -> (Bool, (Bool, Bool, @interp.NotationQueryPattern)) {
  let (local_, (on, all, pat)) = x
  let interpretation_pattern = match pat.interpretation_pattern {
    Some(i) => Some(@interp.subst_interpretation(subst, i))
    None => None
  }
  (local_, (on, all, { ..pat, interpretation_pattern, }))
}

///|
/// [inNotationActivation]
let msyn_in_notation_activation : (
  (Bool, (Bool, Bool, @interp.NotationQueryPattern)),
) -> @clib.Dyn = @library.declare_object({
  ..@library.default_object("NOTATION-TOGGLE"),
  cache_function: msyn_cache_notation_toggle,
  open_function: @library.simple_open(msyn_cache_notation_toggle),
  subst_function: msyn_subst_notation_toggle,
  classify_function: x => if x.0 { Dispose } else { Substitute },
})

///|
/// [declare_notation_toggle local ~on ~all s]: [Enable Notation] /
/// [Disable Notation].
pub fn declare_notation_toggle(
  local_ : LocalityFlag,
  on~ : Bool,
  all~ : Bool,
  s : @interp.NotationQueryPattern,
) -> Unit raise {
  @library.Lib::add_leaf(msyn_in_notation_activation((local_, (on, all, s))))
}

// ---------------------------------------------------------------------------
// Declaration of custom entries

///|
/// [load_custom_entry i ((sp,kn),local)]
fn msyn_load_custom_entry(
  i : Int32,
  o : ((@library.FullPath, @kernel.KerName), Bool),
) -> Unit raise {
  let ((sp, kn), local_) = o
  @library.custom_entries.push(Until(i), sp, kn)
  msyn_add_custom_compat(kn)
  create_custom_entry(kn)
  if local_ {
    msyn_custom_entry_locality.val = msyn_custom_entry_locality.val.insert(kn)
  }
}

///|
/// [import_custom_entry i ((sp,kn),_)]
fn msyn_import_custom_entry(
  i : Int32,
  o : ((@library.FullPath, @kernel.KerName), Bool),
) -> Unit raise {
  let ((sp, kn), _) = o
  @library.custom_entries.push(Exactly(i), sp, kn)
}

///|
/// [inCustomEntry]
let msyn_in_custom_entry : (String, Bool) -> @clib.Dyn = @library.declare_named_object({
    ..@library.default_object("CUSTOM-ENTRIES"),
    object_stage: Synterp,
    cache_function: o => msyn_load_custom_entry(1, o),
    load_function: msyn_load_custom_entry,
    open_function: @library.filtered_open(msyn_import_custom_entry),
    subst_function: (_, x) => x,
    classify_function: local_ => if local_ { Dispose } else { Substitute },
  },
)

///|
/// [declare_custom_entry local s]: [Declare Custom Entry s].
pub fn declare_custom_entry(local_ : LocalityFlag, s : String) -> Unit raise {
  if ["constr", "pattern", "ident", "global", "binder", "bigint"].contains(s) {
    @lib.user_err(
      @lib.quote(@lib.str(s)) + @lib.str(" is a reserved entry name."),
    )
  }
  if @library.custom_entries.exists(@library.Lib::make_path(s)) {
    @lib.user_err(@lib.str(s) + @lib.str(" already exists."))
  }
  @library.Lib::add_leaf(msyn_in_custom_entry(s, local_))
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(msyn_in_scope)
  @clib.keep_alive(msyn_warn_at_level_200)
  @clib.keep_alive(msyn_in_scope_command)
  @clib.keep_alive(msyn_in_notation_activation)
  @clib.keep_alive(msyn_in_custom_entry)
}
