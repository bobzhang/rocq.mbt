// Port of vernac/vernacentries.ml, lines 726-1460 (second part; see the
// header of vernacentries.mbt for the split of the module, the shared
// conventions and the deviations): the "Locate" helpers, the syntax
// commands (scopes, delimiters, [Enable Notation]) and the Gallina
// commands (definitions, proofs, assumptions, inductive types and records,
// fixpoints, schemes, universes, sorts and constraints).

// ---------------------------------------------------------------------------
// "Locate" commands

///|
/// [locate_file f]
fn ve_locate_file(f : String) -> @lib.Pp raise {
  let file = @lib.Flags::silently(locate_file, f)
  @lib.str(file)
}

///|
/// [msg_found_library (fulldir, file)]
fn ve_msg_found_library(lib : (@kernel.DirPath, String)) -> @lib.Pp {
  let (fulldir, file) = lib
  if Library::library_is_loaded(fulldir) {
    @lib.hov(
      0,
      fulldir.print() +
      @lib.strbrk(" has been loaded from file ") +
      @lib.str(file),
    )
  } else {
    @lib.hov(
      0,
      fulldir.print() + @lib.strbrk(" is bound to file ") + @lib.str(file),
    )
  }
}

///|
/// [print_located_library qid]
fn print_located_library(qid : @library.Qualid) -> @lib.Pp raise {
  match locate_qualified_library(qid) {
    Ok(lib) => ve_msg_found_library(lib)
    Err(LibUnmappedDir) => raise UnmappedLibrary(None, qid)
    Err(LibNotFound) => raise NotFoundLibrary(None, qid)
  }
}

///|
/// [smart_global r] (of Vernacentries): [Smartlocate.smart_global] followed
/// by the glob dump of the reference.
fn ve_smart_global(
  r : @interp.OrByNotation[@library.Qualid],
) -> @kernel.GlobRef raise {
  let gr = @interp.smart_global(r)
  @interp.add_glob(loc?=r.loc, gr)
  gr
}

///|
/// [qualid_global id]
fn qualid_global(id : @library.Qualid) -> @kernel.GlobRef raise {
  ve_smart_global(@lib.CAst::make(loc?=id.loc, AN(id)))
}

// ---------------------------------------------------------------------------
// Syntax

///|
/// [vernac_declare_scope ~module_local sc]
fn vernac_declare_scope(module_local~ : Bool, sc : String) -> Unit raise {
  declare_scope(module_local, sc)
}

///|
/// [vernac_delimiters ~module_local sc action]
fn vernac_delimiters(
  module_local~ : Bool,
  sc : String,
  action : String?,
) -> Unit raise {
  match action {
    Some(lr) => add_delimiters(module_local, sc, lr)
    None => remove_delimiters(module_local, sc)
  }
}

///|
/// [vernac_bind_scope ~atts sc cll]
fn vernac_bind_scope(
  atts~ : VernacFlags,
  sc : String,
  cll : @list.List[CoercionClass],
) -> Unit raise {
  let (module_local, where_) = Attributes::parse(
    Attributes::combine(module_locality, attr_bind_scope_where),
    atts,
  )
  add_class_scope(module_local, sc, where_, cll.map(scope_class_of_qualid))
}

///|
/// [vernac_open_close_scope ~section_local (to_open, s)]
fn vernac_open_close_scope(
  section_local~ : Bool,
  p : (Bool, String),
) -> Unit raise {
  let (to_open, s) = p
  open_close_scope(section_local, to_open~, s)
}

///|
/// [parse_notation_enable_flags all query flags] of
/// [interp_enable_notation_rule].
fn ve_parse_notation_enable_flags(
  all : Bool,
  query : @interp.NotationQueryPattern,
  flags : @list.List[NotationEnableModifier],
) -> (Bool, @interp.NotationQueryPattern) raise {
  match flags {
    Empty => (all, query)
    More(EnableNotationEntry(entry), tail=flags) => {
      let entry = intern_notation_entry(entry)
      ve_parse_notation_enable_flags(
        all,
        {
          ..query,
          notation_entry_pattern: query.notation_entry_pattern.prepend(entry),
        },
        flags,
      )
    }
    More(EnableNotationOnly(use_), tail=flags) =>
      ve_parse_notation_enable_flags(
        all,
        { ..query, use_pattern: use_, },
        flags,
      )
    More(EnableNotationAll, tail=flags) =>
      ve_parse_notation_enable_flags(true, query, flags)
  }
}

///|
/// [interp_enable_notation_rule on ntn interp flags scope]
fn ve_interp_enable_notation_rule(
  on : Bool,
  ntn : @clib.Union[String, (@list.List[String], @library.Qualid)]?,
  interp : @interp.ConstrExpr?,
  flags : @list.List[NotationEnableModifier],
  scope : @interp.NotationWithOptionalScope?,
) -> (Bool, Bool, @interp.NotationQueryPattern) raise {
  let rule : @clib.Union[String, @library.Qualid]? = match ntn {
    None => None
    Some(Inl(ntn)) => Some(Inl(@interp.interpret_notation_string(ntn)))
    Some(Inr((_, qid))) => Some(Inr(qid))
  }
  let interp = match interp {
    None => None
    Some(c) => {
      let (vars, typs) : (
        @list.List[String],
        @list.List[@interp.NotationRawType[String]],
      ) = match ntn {
        None =>
          // We expect the right-hand side to mention "_" in place of proper
          // variables
          // Or should we instead deactivate the check of free variables?
          (@list.List([]), @list.List([]))
        Some(Inl(ntn)) => {
          let { mainvars, maintypes, .. } = @interp.decompose_raw_notation(ntn)
          (mainvars, maintypes)
        }
        Some(Inr((vars, _))) =>
          (vars, vars.map(x => NtnRawTypeVar(NtnRawLeaf(x))))
      }
      let ninterp_var_type = vars.fold(init=@sorted_map.SortedMap::empty(), (
        m,
        x,
      ) => {
        m.insert(
          x,
          @interp.NotationVarInternalizationType::NtnInternTypeAny(None),
        )
      })
      let nenv : @interp.NotationInterpEnv = {
        ninterp_var_type,
        ninterp_raw_types: typs,
      }
      let (_acvars, ac, _reversibility) = @interp.interp_notation_constr(
        @library.Global::env(),
        nenv,
        c,
      )
      Some((@list.List([]), ac))
    }
  }
  let default_notation_enable_pattern : @interp.NotationQueryPattern = {
    notation_entry_pattern: @list.List([]),
    interp_rule_key_pattern: rule,
    use_pattern: ParsingAndPrinting,
    scope_pattern: scope,
    interpretation_pattern: interp,
  }
  let (all, notation_pattern) = ve_parse_notation_enable_flags(
    false, default_notation_enable_pattern, flags,
  )
  (on, all, notation_pattern)
}

///|
/// [vernac_enable_notation ~module_local on rule interp flags scope]
fn vernac_enable_notation(
  module_local~ : Bool,
  on : Bool,
  rule : @clib.Union[String, (@list.List[String], @library.Qualid)]?,
  interp : @interp.ConstrExpr?,
  flags : @list.List[NotationEnableModifier],
  scope : @interp.NotationWithOptionalScope?,
) -> Unit raise {
  match (rule, interp, scope) {
    (None, None, None) => @lib.user_err(@lib.str("No notation provided."))
    _ => ()
  }
  let (on, all, notation_pattern) = ve_interp_enable_notation_rule(
    on, rule, interp, flags, scope,
  )
  declare_notation_toggle(module_local, on~, all~, notation_pattern)
}

// ---------------------------------------------------------------------------
// Gallina

///|
/// [check_name_freshness locality {loc; v = id}]: we check existence here,
/// it's a bit late at Qed time.
fn check_name_freshness(
  locality : @library.DefinitionScope,
  lid : Lident,
) -> Unit raise {
  let { loc, v: id, } = lid
  if @library.Global::env().mem_named(id) ||
    (
      !(locality is Discharge) &&
      @library.Nametab::exists_cci(@library.Lib::make_path(id))
    ) ||
    (
      !(locality is Discharge) &&
      @library.Nametab::exists_cci(@library.Lib::make_path_except_section(id))
    ) {
    @lib.user_err(loc?, @lib.str(id) + @lib.str(" already exists."))
  }
}

///|
/// [vernac_definition_hook ~hooks ~canonical_instance ~local ~poly
/// ~reversible kind]
fn vernac_definition_hook(
  hooks~ : @list.List[DeclareHook],
  canonical_instance~ : Bool,
  local_~ : Bool?,
  poly~ : @engine.PolyFlags,
  reversible~ : Bool,
  kind : @interp.DefinitionObjectKind,
) -> DeclareHook? {
  let hooks = match kind {
    Coercion => hooks.prepend(coercion_hook(reversible~))
    CanonicalStructure =>
      hooks.prepend(
        DeclareHook::make(s => declare_canonical_structure(local_?, s.dref)),
      )
    SubClass => hooks.prepend(subclass_hook(poly~, reversible~))
    Definition if canonical_instance =>
      hooks.prepend(
        DeclareHook::make(s => declare_canonical_structure(local_?, s.dref)),
      )
    Let if canonical_instance =>
      hooks.prepend(DeclareHook::make(s => declare_canonical_structure(s.dref)))
    _ => hooks
  }
  match hooks {
    Empty => None
    _ => Some(DeclareHook::seqs(hooks))
  }
}

///|
/// [default_thm_id]
let ve_default_thm_id : String = "Unnamed_thm"

///|
/// [fresh_name_for_anonymous_theorem ()]
fn ve_fresh_name_for_anonymous_theorem() -> String {
  @engine.next_global_ident_away(
    @library.Global::safe_env(),
    ve_default_thm_id,
    @sorted_set.SortedSet::empty(),
  )
}

///|
/// [vernac_definition_name lid local]
fn vernac_definition_name(
  lid : Lname,
  local_ : @library.DefinitionScope,
) -> String raise {
  let lid = match lid {
    { v: Anonymous, loc, } =>
      @lib.CAst::make(loc?, ve_fresh_name_for_anonymous_theorem())
    { v: Name(n), loc, } => @lib.CAst::make(loc?, n)
  }
  check_name_freshness(local_, lid)
  if @interp.dump() {
    match local_ {
      Discharge => @interp.dump_definition(lid, true, "var")
      Global(_) => @interp.dump_definition(lid, false, "def")
    }
  }
  lid.v
}

///|
/// [vernac_definition_interactive ~atts (discharge, kind) (lid, udecl) bl t]
fn vernac_definition_interactive(
  atts~ : DefAttributes,
  dk : (Discharge, @interp.DefinitionObjectKind),
  nd : @interp.NameDecl,
  bl : @list.List[@interp.LocalBinderExpr],
  t : @interp.ConstrExpr,
) -> DeclareProof raise {
  let (_, kind) = dk
  let (lid, udecl) = nd
  let {
    scope,
    locality: local_,
    poly,
    program: program_mode,
    hooks,
    user_warns,
    typing_flags,
    using_,
    clearbody,
    canonical_instance,
    reversible,
    ..
  } = atts
  let hook = vernac_definition_hook(
    hooks~,
    canonical_instance~,
    local_~,
    poly~,
    reversible~,
    kind,
  )
  let name = vernac_definition_name(lid, scope)
  do_definition_interactive(
    loc?=lid.loc,
    typing_flags~,
    program_mode~,
    name~,
    poly~,
    scope~,
    clearbody?,
    kind=IsDefinition(kind),
    user_warns?,
    using_?,
    hook?,
    udecl,
    bl,
    t,
  )
}

///|
/// [vernac_definition_refine ~atts (discharge, kind) (lid, udecl) bl
/// red_option c typ_opt]
fn vernac_definition_refine(
  atts~ : DefAttributes,
  dk : (Discharge, @interp.DefinitionObjectKind),
  nd : @interp.NameDecl,
  bl : @list.List[@interp.LocalBinderExpr],
  red_option : @tactics.RawRedExpr?,
  c : @interp.ConstrExpr,
  typ_opt : @interp.ConstrExpr?,
) -> DeclareProof raise {
  let (_, kind) = dk
  let (lid, udecl) = nd
  if red_option is Some(_) {
    @lib.user_err(loc?=c.loc, @lib.str("Cannot use Eval with #[refine]."))
  }
  let {
    scope,
    locality: local_,
    poly,
    hooks,
    user_warns,
    typing_flags,
    using_,
    clearbody,
    canonical_instance,
    reversible,
    ..
  } = atts
  let hook = vernac_definition_hook(
    hooks~,
    canonical_instance~,
    local_~,
    poly~,
    kind,
    reversible~,
  )
  let name = vernac_definition_name(lid, scope)
  do_definition_refine(
    name~,
    loc?=lid.loc,
    clearbody?,
    poly~,
    typing_flags~,
    scope~,
    kind=IsDefinition(kind),
    user_warns?,
    using_?,
    udecl,
    bl,
    c,
    typ_opt,
    hook?,
  )
}

///|
/// [vernac_definition ~atts ~pm (discharge, kind) (lid, udecl) bl
/// red_option c typ_opt]
fn vernac_definition(
  atts~ : DefAttributes,
  pm~ : OblState,
  dk : (Discharge, @interp.DefinitionObjectKind),
  nd : @interp.NameDecl,
  bl : @list.List[@interp.LocalBinderExpr],
  red_option : @tactics.RawRedExpr?,
  c : @interp.ConstrExpr,
  typ_opt : @interp.ConstrExpr?,
) -> OblState raise {
  let (_, kind) = dk
  let (lid, udecl) = nd
  let {
    scope,
    sealed_,
    locality: local_,
    poly,
    program: program_mode,
    hooks,
    user_warns,
    typing_flags,
    using_,
    clearbody,
    canonical_instance,
    reversible,
  } = atts
  let hook = vernac_definition_hook(
    hooks~,
    canonical_instance~,
    local_~,
    poly~,
    kind,
    reversible~,
  )
  let name = vernac_definition_name(lid, scope)
  let red_option = match red_option {
    None => None
    Some(r) => {
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      Some(@tactics.interp_redexp_no_ltac(env, sigma, r).1)
    }
  }
  if program_mode {
    let kind : @interp.LogicalKind = IsDefinition(kind)
    do_definition_program(
      loc?=lid.loc,
      pm~,
      name~,
      sealed_~,
      clearbody?,
      poly~,
      typing_flags?,
      scope~,
      kind~,
      user_warns?,
      using_?,
      udecl,
      bl,
      red_option,
      c,
      typ_opt,
      hook?,
    )
  } else {
    do_definition(
      name~,
      sealed_~,
      loc?=lid.loc,
      clearbody?,
      poly~,
      typing_flags?,
      scope~,
      kind~,
      user_warns?,
      using_?,
      udecl,
      bl,
      red_option,
      c,
      typ_opt,
      hook?,
    )
    pm
  }
}

///|
/// [vernac_start_proof ~atts kind l]
fn vernac_start_proof(
  atts~ : DefAttributes,
  kind : @interp.TheoremKind,
  l : @list.List[ProofExpr],
) -> DeclareProof raise {
  if @interp.dump() {
    l.each(p => @interp.dump_definition(p.0.0, false, "prf"))
  }
  let {
    scope,
    poly,
    program: program_mode,
    user_warns,
    typing_flags,
    using_,
    clearbody,
    hooks,
    ..
  } = atts
  // Run programmable-attribute hooks when the theorem/lemma is completed,
  // just as for [Definition]. The special coercion/canonical hooks of
  // [vernac_definition_hook] do not apply to proofs, so we only fold the
  // attribute-provided hooks.
  let hook = match hooks {
    Empty => None
    _ => Some(DeclareHook::seqs(hooks))
  }
  l.each(p => check_name_freshness(scope, p.0.0))
  match l {
    Empty => abort("assert false")
    More((({ v: name, loc, }, udecl), (bl, typ)), tail=Empty) =>
      do_definition_interactive(
        loc?,
        hook?,
        typing_flags~,
        program_mode~,
        name~,
        poly~,
        clearbody?,
        scope~,
        kind=IsProof(kind),
        user_warns?,
        using_?,
        udecl,
        bl,
        typ,
      )
    More(_, ..) => {
      let fix = l.map(p => {
        let ((fname, univs), (binders, rtype)) = p
        {
          fname,
          binders,
          rtype,
          body_def: None,
          univs,
          notations: @list.List([]),
        }
      })
      let (pm, proof) = do_mutually_recursive(
        sealed_=false,
        refine=false,
        program_mode~,
        use_inference_hook=program_mode,
        hook?,
        scope~,
        clearbody?,
        kind=IsProof(kind),
        poly~,
        typing_flags?,
        user_warns?,
        using_?,
        (CUnknownRecOrder, fix),
      )
      guard pm is None else { abort("assert false") }
      match proof {
        Some(proof) => proof
        None => abort("Option.get")
      }
    }
  }
}

///|
/// [vernac_end_proof ~lemma ~pm pe]
fn vernac_end_proof(
  lemma~ : DeclareProof,
  pm~ : OblState,
  pe : ProofEnd,
) -> OblState raise {
  match pe {
    Admitted => DeclareProof::save_admitted(pm~, proof=lemma)
    Proved(opaque_, idopt) => {
      let (pm, _) = DeclareProof::save(pm~, proof=lemma, opaque_~, idopt~)
      pm
    }
  }
}

///|
/// [vernac_abort ~lemma:_ ~pm]
fn vernac_abort(lemma~ : DeclareProof, pm~ : OblState) -> OblState {
  ignore(lemma)
  pm
}

///|
/// [deprecated_exact_proof]
let ve_deprecated_exact_proof : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="deprecated-exact-proof",
  category=@lib.Deprecation::get_generic_cat("9.2"),
  _ => {
    @lib.str(
      "\"Proof term.\" is deprecated. Use \"Proof. exact term. Qed.\" instead.",
    )
  },
)

///|
/// [vernac_exact_proof ~lemma ~pm c]
fn vernac_exact_proof(
  lemma~ : DeclareProof,
  pm~ : OblState,
  c : @interp.ConstrExpr,
) -> OblState raise {
  ve_deprecated_exact_proof.warn(())
  // spiwack: for simplicity I do not enforce that "Proof proof_term" is
  // called only at the beginning of a proof.
  let (lemma, status) = DeclareProof::by(
    @library.Global::env(),
    @tactics.exact_proof(c),
    lemma,
  )
  let (pm, _) = DeclareProof::save(pm~, proof=lemma, opaque_=Opaque, idopt=None)
  if !status {
    @lib.Feedback::feedback(AddedAxiom)
  }
  pm
}

///|
/// [vernac_assumption ~atts kind l inline]
fn vernac_assumption(
  atts~ : DefAttributes,
  kind : @interp.AssumptionObjectKind,
  l : @list.List[
    WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
  ],
  inline : Inline,
) -> Unit raise {
  let { scope, poly, program: program_mode, using_, user_warns, .. } = atts
  if using_ is Some(_) {
    Attributes::unsupported_attributes(
      @list.singleton(@lib.CAst::make(("using", VernacFlagEmpty))),
    )
  }
  do_assumptions(poly~, program_mode~, scope~, kind~, user_warns?, inline~, l)
}

///|
/// The option "Uniform Inductive Parameters".
let ve_uniform_inductive_parameters : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Uniform", "Inductive", "Parameters"],
  value=false,
) catch {
  e => abort("Vernacentries: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [should_treat_as_uniform ()]
fn ve_should_treat_as_uniform() -> UniformInductiveFlag {
  if (ve_uniform_inductive_parameters.get)() {
    UniformParameters
  } else {
    NonUniformParameters
  }
}

///|
/// A [vernac_record] input: [((is_coercion, name), binders, sort, nameopt,
/// cfs, ido)].
type VeRecordInput = (
  WithCoercion[Lident],
  @list.List[@interp.LocalBinderExpr],
  @interp.ConstrExpr?,
  Lident?,
  @list.List[
    (LocalDeclExpr, RecordProjectionFlags, @list.List[NotationDeclaration]),
  ],
  Lident?,
)

///|
/// [vernac_record records]
fn ve_vernac_record(
  records : @list.List[VeRecordInput],
) -> @list.List[RecordAst] {
  records.map(r => {
    let ((is_coercion, name), binders, sort, nameopt, cfs, ido) = r
    let idbuild = match nameopt {
      None => name.map(id => @engine.add_prefix("Build_", id))
      Some(lid) => lid
    }
    let default_inhabitant_id = ido.map(lid => lid.v)
    { name, is_coercion, binders, cfs, idbuild, sort, default_inhabitant_id, }
  })
}

///|
/// An [inductive_expr] whose universe declaration was extracted.
type VeInductiveExpr = (
  WithCoercion[Lident],
  InductiveParamsExpr,
  @interp.ConstrExpr?,
  ConstructorListOrRecordDeclExpr,
)

///|
/// [extract_inductive_udecl indl]
fn ve_extract_inductive_udecl(
  indl : @list.List[(InductiveExpr, @list.List[NotationDeclaration])],
) -> (
  @interp.CumulUnivDeclExpr?,
  @list.List[(VeInductiveExpr, @list.List[NotationDeclaration])],
) raise {
  match indl {
    Empty => abort("assert false")
    More((((coe, (id, udecl)), b, c, d), e), tail=rest) => {
      let rest = rest.map(x => {
        let (((coe, (id, udecl)), b, c, d), e) = x
        if udecl is Some(_) {
          @lib.user_err(
            @lib.strbrk(
              "Universe binders must be on the first inductive of the block.",
            ),
          )
        } else {
          (((coe, id), b, c, d), e)
        }
      })
      (udecl, rest.prepend((((coe, id), b, c, d), e)))
    }
  }
}

///|
/// [finite_of_kind]
fn ve_finite_of_kind(k : InductiveKind) -> @kernel.RecursivityKind {
  match k {
    Inductive_kw => Finite
    CoInductive => CoFinite
    Variant | Record | Structure | Class(_) => BiFinite
  }
}

///|
/// [private_ind]
let ve_private_ind : Attribute[Bool] = Attributes::bind(
  qualify_attribute(
    "private",
    attribute_of_list([
      (
        "matching",
        single_key_parser(
          name="Private (matching) inductive type",
          key="matching",
          (),
        ),
      ),
    ]),
  ),
  o => {
    match o {
      Some(_) => Attributes::return_(true)
      None => Attributes::return_(false)
    }
  },
)

///|
/// Flag governing use of primitive projections. Disabled by default.
let ve_primitive_flag : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Primitive", "Projections"],
  value=false,
) catch {
  e => abort("Vernacentries: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [primitive_proj]
let ve_primitive_proj : Attribute[Bool] = Attributes::bind(
  qualify_attribute("projections", bool_attribute(name="primitive")),
  o => {
    match o {
      Some(t) => Attributes::return_(t)
      None => Attributes::return_((ve_primitive_flag.get)())
    }
  },
)

///|
/// [mode_attr]
let ve_mode_attr : Attribute[@list.List[@tactics.HintMode]?] = Attributes::bind(
  payload_attribute(name="mode"),
  o => {
    match o {
      None => Attributes::return_(None)
      Some(mode) => Attributes::return_(Some(@tactics.parse_modes(mode)))
    }
  },
)

///|
/// [Preprocessed_Mind_decl.record]
pub(all) struct PreprocessedMindDeclRecord {
  flags : ComInductiveFlags
  udecl : @interp.CumulUnivDeclExpr?
  primitive_proj : Bool
  kind : InductiveKind
  records : @list.List[RecordAst]
}

///|
/// [Preprocessed_Mind_decl.inductive]
pub(all) struct PreprocessedMindDeclInductive {
  flags : ComInductiveFlags
  udecl : @interp.CumulUnivDeclExpr?
  typing_flags : @kernel.TypingFlags?
  private_ind : Bool
  uniform : UniformInductiveFlag
  inductives : @list.List[(OneInductiveExpr, @list.List[NotationDeclaration])]
}

///|
/// [Preprocessed_Mind_decl.t]: pre-processing and validation of
/// [VernacInductive].
pub(all) enum PreprocessedMindDecl {
  Record(PreprocessedMindDeclRecord)
  Inductive(PreprocessedMindDeclInductive)
}

///|
/// [record_field_attr]: intermediate type while parsing record field flags.
priv struct VeRecordFieldAttr {
  /// the projection is an implicit coercion
  rf_coercion : CoercionFlag
  /// coercion is reversible, if relevant
  rf_reversible : Bool?
  /// the projection is an instance
  rf_instance : InstanceFlag
  /// priority of the instance, if relevant
  rf_priority : Int32?
  /// locality of coercion and instance
  rf_locality : @library.OptionLocality
  /// use this projection in the search for canonical instances
  rf_canonical : Bool
}

///|
/// [check_proj_flags rf]
fn ve_check_proj_flags(rf : VeRecordFieldAttr) -> RecordProjectionFlags raise {
  match (rf.rf_coercion, rf.rf_instance) {
    (NoCoercion, NoInstance) =>
      if !(rf.rf_locality is OptDefault) {
        Attributes::unsupported_attributes(
          @list.singleton(
            @lib.CAst::make(("locality (without :> or ::)", VernacFlagEmpty)),
          ),
        )
      }
    (AddCoercion, NoInstance) =>
      if rf.rf_locality is OptExport {
        Attributes::unsupported_attributes(
          @list.singleton(
            @lib.CAst::make(("export (without ::)", VernacFlagEmpty)),
          ),
        )
      }
    _ => ()
  }
  let pf_coercion : RecordCoercionFlags? = match rf.rf_coercion {
    AddCoercion =>
      Some({
        coe_local: rf.rf_locality is OptLocal,
        coe_reversible: rf.rf_reversible.unwrap_or(true),
      })
    NoCoercion => {
      if rf.rf_reversible is Some(_) {
        Attributes::unsupported_attributes(
          @list.singleton(
            @lib.CAst::make(("reversible (without :>)", VernacFlagEmpty)),
          ),
        )
      }
      None
    }
  }
  let pf_instance : RecordInstanceFlags? = match rf.rf_instance {
    NoInstance => {
      if rf.rf_priority is Some(_) {
        @lib.user_err(@lib.str("Priority not allowed without \"::\"."))
      }
      None
    }
    BackInstance => {
      let local_ : @library.Locality = match rf.rf_locality {
        OptLocal => Local
        OptDefault | OptExport => Export
        OptGlobal => SuperGlobal
      }
      Some({ inst_locality: local_, inst_priority: rf.rf_priority, })
    }
  }
  { pf_coercion, pf_instance, pf_canonical: rf.rf_canonical, }
}

///|
/// [preprocess_defclass ~atts udecl (id, bl, c, l)]
fn ve_preprocess_defclass(
  atts~ : VernacFlags,
  udecl : @interp.CumulUnivDeclExpr?,
  x : (
    WithCoercion[Lident],
    InductiveParamsExpr,
    @interp.ConstrExpr?,
    ConstructorExpr,
  ),
) -> PreprocessedMindDecl raise {
  let (id, bl, c, l) = x
  let (poly, mode) = Attributes::parse(
    Attributes::combine(attr_poly(Definition), ve_mode_attr),
    atts,
  )
  let flags : ComInductiveFlags = {
    // flags which don't matter for definitional classes
    template: None,
    finite: BiFinite,
    schemes: NoSchemes,
    // real flags
    poly,
    mode,
  }
  let bl = match bl {
    (bl, None) => bl
    _ =>
      @lib.user_err(
        @lib.str("Definitional classes do not support the \"|\" syntax."),
      )
  }
  if id.0 is AddCoercion {
    @lib.user_err(
      @lib.str("Definitional classes do not support the \">\" syntax."),
    )
  }
  let ((attr, rf_coercion, rf_instance), (lid, ce)) = l
  let rf_locality : @library.OptionLocality = match (rf_coercion, rf_instance) {
    (AddCoercion, _) | (_, BackInstance) =>
      Attributes::parse(attr_option_locality, attr)
    _ => {
      Attributes::unsupported_attributes(attr)
      OptDefault
    }
  }
  let f = (
    AssumExpr(@lib.CAst::make(loc?=lid.loc, Name(lid.v)), @list.List([]), ce),
    ve_check_proj_flags({
      rf_coercion,
      rf_reversible: None,
      rf_instance,
      rf_priority: None,
      rf_locality,
      rf_canonical: true,
    }),
    @list.List([]),
  )
  let recordl : @list.List[VeRecordInput] = @list.singleton(
    (id, bl, c, None, @list.singleton(f), None),
  )
  let kind : InductiveKind = Class(true)
  let records = ve_vernac_record(recordl)
  PreprocessedMindDecl::Record({
    flags,
    udecl,
    primitive_proj: false,
    kind,
    records,
  })
}

///|
/// [preprocess_record ~atts udecl kind indl]
fn ve_preprocess_record(
  atts~ : VernacFlags,
  udecl : @interp.CumulUnivDeclExpr?,
  kind : InductiveKind,
  indl : @list.List[(VeInductiveExpr, @list.List[NotationDeclaration])],
) -> PreprocessedMindDecl raise {
  match kind {
    Variant =>
      @lib.user_err(
        @lib.str("The Variant keyword does not support syntax { ... }."),
      )
    Record | Structure | Class(_) | Inductive_kw | CoInductive => ()
  }
  let check_where = (x : (VeInductiveExpr, @list.List[NotationDeclaration])) => {
    match x.1 {
      Empty => ()
      More(_, ..) =>
        @lib.user_err(@lib.str("\"where\" clause not supported for records."))
    }
  }
  indl.each(check_where)
  let hint_mode_attr : Attribute[@list.List[@tactics.HintMode]?] = match kind {
    Class(_) => ve_mode_attr
    _ => Attributes::return_(None)
  }
  let ((((template, poly), primitive_proj), mode), schemes) = Attributes::parse(
    Attributes::combine(
      Attributes::combine(
        Attributes::combine(attr_template_poly, ve_primitive_proj),
        hint_mode_attr,
      ),
      schemes_attr,
    ),
    atts,
  )
  let finite = ve_finite_of_kind(kind)
  let flags : ComInductiveFlags = { template, poly, finite, mode, schemes, }
  let parse_record_field_attr = (p : (LocalDeclExpr, RecordFieldAttrUnparsed)) => {
    let (x, f) = p
    let attr = {
      let rev : Attribute[Bool?] = match f.rfu_coercion {
        AddCoercion => attr_reversible
        NoCoercion => Attributes::return_(None)
      }
      let loc : Attribute[@library.OptionLocality] = match
        (f.rfu_coercion, f.rfu_instance) {
        (AddCoercion, _) | (_, BackInstance) => attr_option_locality
        _ => Attributes::return_(OptDefault)
      }
      Attributes::combine(Attributes::combine(rev, loc), attr_canonical_field)
    }
    let ((rf_reversible, rf_locality), rf_canonical) = Attributes::parse(
      attr,
      f.rfu_attrs,
    )
    let flags = ve_check_proj_flags({
      rf_coercion: f.rfu_coercion,
      rf_reversible,
      rf_instance: f.rfu_instance,
      rf_priority: f.rfu_priority,
      rf_locality,
      rf_canonical,
    })
    (x, flags, f.rfu_notation)
  }
  let unpack = (x : (VeInductiveExpr, @list.List[NotationDeclaration])) => {
    let ((id, bl, c, decl), _) = x
    match decl {
      RecordDecl(oc, fs, ido) => {
        let bl = match bl {
          (bl, None) => bl
          _ =>
            @lib.user_err(@lib.str("Records do not support the \"|\" syntax."))
        }
        (id, bl, c, oc, fs.map(parse_record_field_attr), ido)
      }
      Constructors(_) => abort("assert false") // ruled out above
    }
  }
  let kind : InductiveKind = match kind {
    Class(_) => Class(false)
    _ => kind
  }
  let recordl = indl.map(unpack)
  let records = ve_vernac_record(recordl)
  PreprocessedMindDecl::Record({ flags, udecl, primitive_proj, kind, records, })
}

///|
/// [preprocess_inductive ~atts udecl kind indl]
fn ve_preprocess_inductive(
  atts~ : VernacFlags,
  udecl : @interp.CumulUnivDeclExpr?,
  kind : InductiveKind,
  indl : @list.List[(VeInductiveExpr, @list.List[NotationDeclaration])],
) -> PreprocessedMindDecl raise {
  match kind {
    Record | Structure =>
      @lib.user_err(
        @lib.str(
          "The Record keyword is for types defined using the syntax { ... }.",
        ),
      )
    Class(_) => @lib.user_err(@lib.str("Inductive classes not supported."))
    Variant | Inductive_kw | CoInductive => ()
  }
  let check_name = (x : (VeInductiveExpr, @list.List[NotationDeclaration])) => {
    match x.0.0 {
      (AddCoercion, _) =>
        @lib.user_err(
          @lib.str(
            "Variant types do not handle the \"> Name\" syntax, which is reserved for records. Use the \":>\" syntax on constructors instead.",
          ),
        )
      _ => ()
    }
  }
  indl.each(check_name)
  let hint_mode_attr : Attribute[@list.List[@tactics.HintMode]?] = match kind {
    Class(_) => ve_mode_attr
    _ => Attributes::return_(None)
  }
  let (((((template, poly), private_ind), typing_flags), mode), schemes) = Attributes::parse(
    Attributes::combine(
      Attributes::combine(
        Attributes::combine(
          Attributes::combine(attr_template_poly, ve_private_ind),
          attr_typing_flags,
        ),
        hint_mode_attr,
      ),
      schemes_attr,
    ),
    atts,
  )
  let finite = ve_finite_of_kind(kind)
  let flags : ComInductiveFlags = { template, poly, finite, mode, schemes, }
  let unpack = (x : (VeInductiveExpr, @list.List[NotationDeclaration])) => {
    let (((_, id), bl, c, decl), ntn) = x
    match decl {
      Constructors(l) => ((id, bl, c, l), ntn)
      RecordDecl(_) => abort("assert false") // ruled out above
    }
  }
  let inductives = indl.map(unpack)
  let uniform = ve_should_treat_as_uniform()
  PreprocessedMindDecl::Inductive({
    flags,
    udecl,
    typing_flags,
    private_ind,
    uniform,
    inductives,
  })
}

///|
/// [preprocess_inductive_decl ~atts kind indl] (the internal version, also
/// returning the declarations without their universe binders).
fn ve_preprocess_inductive_decl(
  atts~ : VernacFlags,
  kind : InductiveKind,
  indl : @list.List[(InductiveExpr, @list.List[NotationDeclaration])],
) -> (
  @list.List[(VeInductiveExpr, @list.List[NotationDeclaration])],
  PreprocessedMindDecl,
) raise {
  let (udecl, indl) = ve_extract_inductive_udecl(indl)
  let v = match (kind, indl) {
    (
      Class(_),
      More(((id, bl, c, Constructors(More(l, tail=Empty))), Empty), tail=Empty),
    ) => ve_preprocess_defclass(atts~, udecl, (id, bl, c, l))
    _ =>
      if indl.all(x => x.0.3 is RecordDecl(_)) {
        ve_preprocess_record(atts~, udecl, kind, indl)
      } else if indl.all(x => x.0.3 is Constructors(_)) {
        ve_preprocess_inductive(atts~, udecl, kind, indl)
      } else {
        @lib.user_err(
          @lib.str("Mixed record-inductive definitions are not allowed."),
        )
      }
  }
  (indl, v)
}

///|
/// [dump_inductive indl_for_glob decl]
fn ve_dump_inductive(
  indl_for_glob : @list.List[(VeInductiveExpr, @list.List[NotationDeclaration])],
  decl : PreprocessedMindDecl,
) -> Unit {
  if @interp.dump() {
    indl_for_glob.each(x => {
      let (((_, lid), _, _, cstrs), _) = x
      match cstrs {
        Constructors(cstrs) => {
          @interp.dump_definition(lid, false, "ind")
          cstrs.each(c => @interp.dump_definition(c.1.0, false, "constr"))
        }
        _ => ()
      }
    })
    match decl {
      Record({ records, .. }) => {
        let dump_glob_proj = (
          x : (
            LocalDeclExpr,
            RecordProjectionFlags,
            @list.List[NotationDeclaration],
          ),
        ) => {
          match x.0 {
            AssumExpr({ loc, v: Name(id), }, _, _)
            | DefExpr({ loc, v: Name(id), }, _, _, _) =>
              @interp.dump_definition(@lib.CAst::make(loc?, id), false, "proj")
            _ => ()
          }
        }
        records.each(r => {
          @interp.dump_definition(r.name, false, "rec")
          r.cfs.each(dump_glob_proj)
        })
      }
      Inductive(_) => ()
    }
  }
}

///|
/// [vernac_inductive ~atts kind indl]
fn vernac_inductive(
  atts~ : VernacFlags,
  kind : InductiveKind,
  indl : @list.List[(InductiveExpr, @list.List[NotationDeclaration])],
) -> Unit raise {
  let (indl_for_glob, decl) = ve_preprocess_inductive_decl(atts~, kind, indl)
  ve_dump_inductive(indl_for_glob, decl)
  match decl {
    Record({ flags, kind, udecl, primitive_proj, records, }) => {
      let _ : @list.List[@kernel.GlobRef] = definition_structure(
        flags~,
        udecl,
        kind,
        primitive_proj~,
        records,
      )
    }
    Inductive({ flags, udecl, typing_flags, private_ind, uniform, inductives, }) =>
      do_mutual_inductive(
        flags~,
        udecl,
        inductives,
        typing_flags?,
        private_ind~,
        uniform~,
      )
  }
}

///|
/// [preprocess_inductive_decl ~atts kind indl]: pre-processing and
/// validation of [VernacInductive].
pub fn preprocess_inductive_decl(
  atts~ : VernacFlags,
  kind : InductiveKind,
  indl : @list.List[(InductiveExpr, @list.List[NotationDeclaration])],
) -> PreprocessedMindDecl raise {
  ve_preprocess_inductive_decl(atts~, kind, indl).1
}

///|
/// [with_obligations program_mode f pm]
fn ve_with_obligations(
  program_mode : Bool,
  f : (OblState?, Bool) -> (OblState?, DeclareProof?) raise,
  pm : OblState?,
) -> (OblState?, DeclareProof?) raise {
  if program_mode {
    f(pm, true)
  } else {
    let (pm_, proof) = f(None, false)
    guard pm_ is None else { abort("assert false") }
    (pm, proof)
  }
}

///|
/// [vernac_fixpoint ~atts ~refine ~pm (rec_order, fixl)]
fn vernac_fixpoint(
  atts~ : DefAttributes,
  refine~ : Bool,
  pm~ : OblState?,
  fl : FixpointsExpr,
) -> (OblState?, DeclareProof?) raise {
  let (rec_order, fixl) = fl
  let {
    scope,
    poly,
    sealed_,
    typing_flags,
    program: program_mode,
    clearbody,
    using_,
    user_warns,
    ..
  } = atts
  if @interp.dump() {
    fixl.each(f => @interp.dump_definition(f.fname, false, "def"))
  }
  fixl.each(f => check_name_freshness(scope, f.fname))
  if program_mode {
    // XXX: Switch to the attribute system and match on ~atts
    let opens = fixl.any(f => f.body_def is None)
    if opens {
      @lib.user_err(@lib.str("Program Fixpoint requires a body."))
    }
  }
  ve_with_obligations(
    program_mode,
    (pm, program_mode) => {
      do_mutually_recursive(
        pm?,
        sealed_~,
        refine~,
        scope~,
        clearbody?,
        kind=IsDefinition(Fixpoint),
        poly~,
        typing_flags?,
        user_warns?,
        using_?,
        program_mode~,
        (CFixRecOrder(rec_order), fixl),
      )
    },
    pm,
  )
}

///|
/// [vernac_cofixpoint ~pm ~refine ~atts cofixl]
fn vernac_cofixpoint(
  pm~ : OblState?,
  refine~ : Bool,
  atts~ : DefAttributes,
  cofixl : CofixpointsExpr,
) -> (OblState?, DeclareProof?) raise {
  let {
    scope,
    poly,
    sealed_,
    typing_flags,
    program: program_mode,
    clearbody,
    using_,
    user_warns,
    ..
  } = atts
  if @interp.dump() {
    cofixl.each(f => @interp.dump_definition(f.fname, false, "def"))
  }
  cofixl.each(f => check_name_freshness(scope, f.fname))
  if program_mode {
    let opens = cofixl.any(f => f.body_def is None)
    if opens {
      @lib.user_err(@lib.str("Program CoFixpoint requires a body."))
    }
  }
  ve_with_obligations(
    program_mode,
    (pm, program_mode) => {
      do_mutually_recursive(
        sealed_~,
        pm?,
        refine~,
        scope~,
        clearbody?,
        kind=IsDefinition(CoFixpoint),
        poly~,
        typing_flags?,
        user_warns?,
        using_?,
        program_mode~,
        (CCoFixRecOrder, cofixl),
      )
    },
    pm,
  )
}

///|
/// [vernac_scheme atts l]
fn vernac_scheme(
  atts : VernacFlags,
  l : @list.List[(Lident?, Scheme)],
) -> Unit raise {
  if @interp.dump() {
    l.each(p => {
      match p.0 {
        Some(lid) => @interp.dump_definition(lid, false, "def")
        None => ()
      }
    })
  }
  let register = Attributes::parse(bool_attribute(name="register"), atts)
  let register = register.unwrap_or(true)
  do_scheme(register~, @library.Global::env(), l)
}

///|
/// [vernac_scheme_equality ?locmap sch id ~poly]
fn vernac_scheme_equality(
  locmap? : @tactics.Locmap,
  sch : EqualitySchemeType,
  id : @interp.OrByNotation[@library.Qualid],
  poly~ : @engine.PolyFlags,
) -> Unit raise {
  do_scheme_equality(locmap?, sch, id, poly~)
}

///|
/// [vernac_combined_scheme lid l ~locmap] ([locmap] is unused upstream
/// too).
fn vernac_combined_scheme(
  lid : Lident,
  l : @list.List[Lident],
  locmap~ : @tactics.Locmap,
) -> Unit raise {
  ignore(locmap)
  // XXX why does this take idents and not qualids
  let l = l.map(id => {
    match qualid_global(@library.qualid_of_ident(loc?=id.loc, id.v)) {
      ConstRef(c) => c
      _ =>
        @lib.user_err(
          loc?=id.loc,
          @printing.pr_lident(id) + @lib.str(" is not a constant."),
        )
    }
  })
  do_combined_scheme(lid, l)
}

///|
/// [vernac_universe ~poly l]
fn vernac_universe(poly~ : Bool, l : @list.List[Lident]) -> Unit raise {
  if poly && !@library.Lib::sections_are_opened() {
    @lib.user_err(
      @lib.str("Polymorphic universes can only be declared inside sections, ") +
      @lib.str("use Monomorphic Universe instead."),
    )
  }
  do_universe(poly~, l.to_array())
}

///|
/// [vernac_sort ~poly l]
fn vernac_sort(poly~ : Bool, l : @list.List[Lident]) -> Unit raise {
  if poly && !@library.Lib::sections_are_opened() {
    @lib.user_err(
      @lib.str("Polymorphic sorts can only be declared inside sections, ") +
      @lib.str(
        "use #[universes(polymorphic=no)] Sort in order to declare a global sort.",
      ),
    )
  }
  do_sort(poly~, l.to_array())
}

///|
/// [vernac_constraint ~poly l]
fn vernac_constraint(
  poly~ : Bool,
  l : @list.List[@interp.SortConstraintExpr],
) -> Unit raise {
  if poly && !@library.Lib::sections_are_opened() {
    @lib.user_err(
      @lib.str("Polymorphic constraints can only be declared") +
      @lib.str(" inside sections, use Monomorphic Constraint instead."),
    )
  }
  do_constraint(poly~, l.to_array())
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(ve_deprecated_exact_proof)
  @clib.keep_alive(ve_uniform_inductive_parameters)
  @clib.keep_alive(ve_primitive_flag)
}
