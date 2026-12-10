// Port of vernac/ppvernac.ml (+ ppvernac.mli): the printer of vernacular
// commands (used by Print/About-style messages, error messages, the
// command headers of [Topfmt.pr_cmd_header] and "beautify").
// ppvernac_part2.mbt has the printers of the commands themselves.
//
// Deviations:
// - Printers raise ([... -> Pp raise]): the printers of constr expressions,
//   generic arguments and tactics they call raise (see the Printing section
//   of PORTING.md), and the anomalies of upstream ([LetContext] kind, local
//   conjectures, [VernacSetOpacity] of a non-transparent level) are raised
//   as [@lib.Anomaly] errors. [assert false] ([SetAssoc BothA],
//   [EnableNotationOnly ParsingAndPrinting], [Some (true, _)] instance
//   bodies, mismatching [VernacExtend] rules), [List.hd []] and
//   [List.combine] on lists of different lengths abort.
// - Evaluation order: OCaml evaluates the operands of [++] right to left;
//   the documents are computed left to right here. Printing raw syntax has
//   no side effect, so only the choice between two errors raised by two
//   sub-printers of the same command could differ.
// - [factorize] (Implicit Types) compares the types of consecutive binders
//   with OCaml's structural equality [(=)], which also compares locations:
//   here [@interp.constr_expr_eq] (which ignores the locations of the
//   subterms) and the equality of the outer locations.
// - The private [Failure _] handler of [pr_extend] catches MoonBit's builtin
//   [Failure], looking through [@lib.LocatedError]; the [Not_found] of
//   [Egramml.get_extend_vernac_rule] is its [None] result, and the
//   [Not_found] the printers of the arguments may raise is
//   [@library.NotFound].
// - [tag_keyword]/[tag_vernac] are the identity, as upstream.
// - Upstream quirk reproduced: [Pp.pr_non_empty_arg] prints its argument
//   twice (the first result is only tested for emptiness), so comments
//   extracted while beautifying by the first call are lost.

///|
fn ppv_keyword(s : String) -> @lib.Pp {
  @lib.str(s)
}

// Error-polymorphic list combinators (the ones of src/lib take non-raising
// functions). They compute the same documents as [Pp.prlist], ... and apply
// the element printer left to right, as [List.map].

///|
fn[A] ppv_map_list(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> Array[@lib.Pp] raise? {
  let res = []
  for x in l {
    res.push(pr(x))
  }
  res
}

///|
fn ppv_insert_seps(
  es : ArrayView[@lib.Pp],
  sep : @lib.Pp,
  lastsep : @lib.Pp,
) -> @lib.Pp {
  match es {
    [] => @lib.mt()
    [e] => e
    [h, e] => h + lastsep + e
    [h, .. t] => h + sep + ppv_insert_seps(t, sep, lastsep)
  }
}

///|
/// [Pp.prlist_sep_lastsep]
fn[A] ppv_prlist_sep_lastsep(
  no_empty : Bool,
  sep_thunk : () -> @lib.Pp,
  lastsep_thunk : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let sep = sep_thunk()
  let lastsep = lastsep_thunk()
  let elems = ppv_map_list(elem, l)
  let filtered = if no_empty { elems.filter(e => !@lib.ismt(e)) } else { elems }
  ppv_insert_seps(filtered[:], sep, lastsep)
}

///|
/// [Pp.prlist]
fn[A] ppv_prlist(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let elems = ppv_map_list(pr, l)
  @lib.seq(elems[:])
}

///|
/// [Pp.prlist_with_sep]
fn[A] ppv_prlist_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  ppv_prlist_sep_lastsep(false, sep, sep, pr, l)
}

///|
/// [Pp.prlist_strict]
fn[A] ppv_prlist_strict(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  ppv_prlist_sep_lastsep(true, @lib.mt, @lib.mt, pr, l)
}

///|
/// [Pp.pr_sequence]
fn[A] ppv_pr_sequence(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  ppv_prlist_sep_lastsep(true, @lib.spc, @lib.spc, pr, l)
}

///|
/// [Pp.pr_opt]
fn[A] ppv_pr_opt(pr : (A) -> @lib.Pp raise?, x : A?) -> @lib.Pp raise? {
  match x {
    None => @lib.mt()
    Some(x) => {
      let p = pr(x)
      @lib.spc() + p
    }
  }
}

///|
/// [Pp.pr_non_empty_arg]: as upstream, [pr x] is computed a second time
/// when it is not empty (observable through the comments that
/// [pr_located] extracts when beautifying: the second call no longer sees
/// the comments extracted by the first one).
fn[A] ppv_pr_non_empty_arg(pr : (A) -> @lib.Pp raise?, x : A) -> @lib.Pp raise? {
  let pp = pr(x)
  if @lib.ismt(pp) {
    @lib.mt()
  } else {
    @lib.spc() + pr(x)
  }
}

///|
/// [Names.Name.print]
fn ppv_name_print(na : @kernel.Name) -> @lib.Pp {
  match na {
    Anonymous => @lib.str("_")
    Name(id) => @lib.str(id)
  }
}

///|
/// [pr_smart_global = Pputils.pr_or_by_notation pr_qualid]
fn ppv_pr_smart_global(q : @interp.OrByNotation[@library.Qualid]) -> @lib.Pp {
  @printing.pr_or_by_notation(qid => @printing.pr_qualid(qid), q)
}

///|
/// [pr_in_global_env]: the global environment and its evar map.
fn ppv_global_env() -> (@kernel.Env, @engine.EvarMap) {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  (env, sigma)
}

///|
/// [pr_constr_expr] (in the global environment, with the current flags)
fn ppv_pr_constr_expr(c : @interp.ConstrExpr) -> @lib.Pp raise {
  let flags = @printing.current_flags()
  let (env, sigma) = ppv_global_env()
  @printing.pr_constr_expr(flags~, env, sigma, c)
}

///|
/// [pr_lconstr_expr]
fn ppv_pr_lconstr_expr(c : @interp.ConstrExpr) -> @lib.Pp raise {
  let flags = @printing.current_flags()
  let (env, sigma) = ppv_global_env()
  @printing.pr_lconstr_expr(flags~, env, sigma, c)
}

///|
/// [pr_binders]
fn ppv_pr_binders(bl : @list.List[@interp.LocalBinderExpr]) -> @lib.Pp raise {
  let flags = @printing.current_flags()
  let (env, sigma) = ppv_global_env()
  @printing.pr_binders(flags~, env, sigma, bl)
}

///|
/// [pr_constr_pattern_expr]
fn ppv_pr_constr_pattern_expr(c : @interp.ConstrExpr) -> @lib.Pp raise {
  let flags = @printing.current_flags()
  let (env, sigma) = ppv_global_env()
  @printing.pr_constr_pattern_expr(flags~, env, sigma, c)
}

///|
/// [pr_user_red_expr]
fn ppv_pr_user_red_expr(
  r : @tactics.UserRedExpr[@pretyping.RLevel],
) -> @lib.Pp raise {
  let (env, sigma) = ppv_global_env()
  @tactics.pr_raw_user_red_expr(env, sigma, r)
}

///|
/// [pr_gen]
fn ppv_pr_gen(a : @pretyping.RawGenericArgument) -> @lib.Pp raise {
  let (env, sigma) = ppv_global_env()
  @printing.pr_raw_generic(env, sigma, a)
}

///|
/// [pr_gentac]
fn ppv_pr_gentac(t : @tactics.RawGenericTactic) -> @lib.Pp raise {
  let (env, sigma) = ppv_global_env()
  @tactics.Gentactic::print_raw(env, sigma, t)
}

///|
/// [pr_spc_lconstr = pr_sep_com spc pr_lconstr_expr]
fn ppv_pr_spc_lconstr(c : @interp.ConstrExpr) -> @lib.Pp raise {
  @printing.pr_sep_com(@lib.spc, ppv_pr_lconstr_expr, c)
}

///|
/// [pr_red_expr]
fn ppv_pr_red_expr(r : @tactics.RawRedExpr) -> @lib.Pp raise {
  let pr_c : (@interp.ConstrExpr) -> @lib.Pp raise = c => ppv_pr_constr_expr(c)
  let pr_lc : (@interp.ConstrExpr) -> @lib.Pp raise = c => {
    ppv_pr_lconstr_expr(c)
  }
  let pr_ref : (@interp.OrByNotation[@library.Qualid]) -> @lib.Pp raise = q => {
    ppv_pr_smart_global(q)
  }
  let pr_pat : (@interp.ConstrExpr) -> @lib.Pp raise = c => {
    ppv_pr_constr_expr(c)
  }
  let pr_var : (@pretyping.OrVar[Int32]) -> @lib.Pp raise = v => {
    @printing.pr_or_var(n => @lib.int(n), v)
  }
  let pr_user : (@tactics.UserRedExpr[@pretyping.RLevel]) -> @lib.Pp raise = u => {
    ppv_pr_user_red_expr(u)
  }
  @tactics.pr_red_expr(
    (pr_c, pr_lc, pr_ref, pr_pat, pr_var, pr_user),
    ppv_keyword,
    r,
  )
}

///|
/// [UnivConstraint.pr_kind]
fn ppv_univ_constraint_pr_kind(d : @kernel.ConstraintKind) -> @lib.Pp {
  match d {
    Lt => @lib.str(" < ")
    Le => @lib.str(" <= ")
    Eq => @lib.str(" = ")
  }
}

///|
/// [pr_uconstraint]
fn ppv_pr_uconstraint(c : @interp.UnivConstraintExpr) -> @lib.Pp {
  let (l, d, r) = c
  @printing.pr_sort_name_expr(l) +
  @lib.spc() +
  ppv_univ_constraint_pr_kind(d) +
  @lib.spc() +
  @printing.pr_sort_name_expr(r)
}

///|
/// [pr_elim_constraint]
fn ppv_pr_elim_constraint(c : @interp.ElimConstraintExpr) -> @lib.Pp {
  let (l, d, r) = c
  // [Sorts.ElimConstraint.pr_kind]
  let kind = match d {
    ElimTo => @lib.str("->")
  }
  @printing.pr_quality_expr(l) +
  @lib.spc() +
  kind +
  @lib.spc() +
  @printing.pr_quality_expr(r)
}

///|
/// [pr_pconstraint]
fn ppv_pr_pconstraint(c : @interp.SortConstraintExpr) -> @lib.Pp {
  match c {
    UnivCst(c) => ppv_pr_uconstraint(c)
    ElimCst(c) => ppv_pr_elim_constraint(c)
  }
}

///|
fn ppv_pr_lname_list(l : Array[@lib.CAst[@kernel.Name]]) -> @lib.Pp {
  @lib.prlist_with_sep(@lib.spc, @printing.pr_lname, @list.List(l))
}

///|
/// [pr_full_univ_name_list]
fn ppv_pr_full_univ_name_list(l : @engine.UnivNameList?) -> @lib.Pp {
  match l {
    None => @lib.mt()
    Some({ qualities, ext_ql, univlevels, ext_ul, }) => {
      let ext = (ext : Bool, l : Array[@lib.CAst[@kernel.Name]]) => {
        if ext {
          if l.is_empty() {
            @lib.str("+")
          } else {
            @lib.strbrk(" +")
          }
        } else {
          @lib.mt()
        }
      }
      let body = if !ext_ql && qualities.is_empty() {
        // If the list of qualities is empty and without ext_ql, then we
        // only print the universe levels
        ppv_pr_lname_list(univlevels) + ext(ext_ul, univlevels)
      } else {
        ppv_pr_lname_list(qualities) +
        ext(ext_ql, qualities) +
        @lib.strbrk(" ; ") +
        ppv_pr_lname_list(univlevels) +
        ext(ext_ul, univlevels)
      }
      @lib.str("@{") + body + @lib.str("}")
    }
  }
}

///|
/// [UVars.Variance.pr]
fn ppv_variance_pr(v : @kernel.Variance) -> @lib.Pp {
  match v {
    VIrrelevant => @lib.str("*")
    VCovariant => @lib.str("+")
    VInvariant => @lib.str("=")
  }
}

///|
/// [pr_variance_lident]
fn ppv_pr_variance_lident(
  x : (@lib.CAst[String], @kernel.Variance?),
) -> @lib.Pp {
  let (lid, v) = x
  let v = match v {
    None => @lib.mt()
    Some(v) => ppv_variance_pr(v)
  }
  v + @printing.pr_lident(lid)
}

///|
/// [pr_univ_decl_qualities]
fn ppv_pr_univ_decl_qualities(
  l : @list.List[@lib.CAst[String]],
  _extensible : Bool,
) -> @lib.Pp {
  // "extensible" not really supported in syntax currently
  if l.is_empty() {
    @lib.mt()
  } else {
    @lib.prlist_with_sep(@lib.spc, @printing.pr_lident, l) + @lib.strbrk(" ; ")
  }
}

///|
/// [pr_univ_decl_instance]
fn ppv_pr_univ_decl_instance(
  l : @list.List[@lib.CAst[String]],
  extensible : Bool,
) -> @lib.Pp {
  @lib.prlist_with_sep(@lib.spc, @printing.pr_lident, l) +
  (if extensible { @lib.str("+") } else { @lib.mt() })
}

///|
/// [pr_cumul_univ_decl_instance]
fn ppv_pr_cumul_univ_decl_instance(
  l : @list.List[(@lib.CAst[String], @kernel.Variance?)],
  extensible : Bool,
) -> @lib.Pp {
  @lib.prlist_with_sep(@lib.spc, ppv_pr_variance_lident, l) +
  (if extensible { @lib.str("+") } else { @lib.mt() })
}

///|
/// [pr_univ_decl_constraints]
fn ppv_pr_univ_decl_constraints(
  elims : @list.List[@interp.ElimConstraintExpr],
  univs : @list.List[@interp.UnivConstraintExpr],
  extensible : Bool,
) -> @lib.Pp {
  if elims.is_empty() && univs.is_empty() && extensible {
    @lib.mt()
  } else {
    @lib.pr_spcbar() +
    @lib.prlist_with_sep(@lib.pr_comma, ppv_pr_elim_constraint, elims) +
    @lib.prlist_with_sep(@lib.pr_comma, ppv_pr_uconstraint, univs) +
    (if extensible { @lib.str("+") } else { @lib.mt() })
  }
}

///|
/// [pr_universe_decl]
fn ppv_pr_universe_decl(l : @interp.UniverseDeclExpr?) -> @lib.Pp {
  match l {
    None => @lib.mt()
    Some(l) =>
      @lib.str("@{") +
      ppv_pr_univ_decl_qualities(
        l.univdecl_qualities,
        l.univdecl_extensible_qualities,
      ) +
      ppv_pr_univ_decl_instance(
        l.univdecl_instance,
        l.univdecl_extensible_instance,
      ) +
      ppv_pr_univ_decl_constraints(
        l.univdecl_elim_constraints,
        l.univdecl_univ_constraints,
        l.univdecl_extensible_constraints,
      ) +
      @lib.str("}")
  }
}

///|
/// [pr_cumul_univ_decl]
fn ppv_pr_cumul_univ_decl(l : @interp.CumulUnivDeclExpr?) -> @lib.Pp {
  match l {
    None => @lib.mt()
    Some(l) =>
      @lib.str("@{") +
      ppv_pr_univ_decl_qualities(
        l.univdecl_qualities,
        l.univdecl_extensible_qualities,
      ) +
      ppv_pr_cumul_univ_decl_instance(
        l.univdecl_instance,
        l.univdecl_extensible_instance,
      ) +
      ppv_pr_univ_decl_constraints(
        l.univdecl_elim_constraints,
        l.univdecl_univ_constraints,
        l.univdecl_extensible_constraints,
      ) +
      @lib.str("}")
  }
}

///|
/// [pr_ident_decl]
fn ppv_pr_ident_decl(d : @interp.IdentDecl) -> @lib.Pp {
  let (lid, l) = d
  @printing.pr_lident(lid) + ppv_pr_universe_decl(l)
}

///|
/// [pr_cumul_ident_decl]
fn ppv_pr_cumul_ident_decl(d : @interp.CumulIdentDecl) -> @lib.Pp {
  let (lid, l) = d
  @printing.pr_lident(lid) + ppv_pr_cumul_univ_decl(l)
}

///|
/// [string_of_fqid]
fn ppv_string_of_fqid(fqid : @list.List[String]) -> String {
  let buf = StringBuilder()
  for i, id in fqid.to_array() {
    if i > 0 {
      buf.write_string(".")
    }
    buf.write_string(id)
  }
  buf.to_string()
}

///|
/// [pr_fqid]
fn ppv_pr_fqid(fqid : @list.List[String]) -> @lib.Pp {
  @lib.str(ppv_string_of_fqid(fqid))
}

///|
/// [pr_lfqid]
fn ppv_pr_lfqid(x : @lib.CAst[@list.List[String]]) -> @lib.Pp {
  let fqid = x.v
  match x.loc {
    None => ppv_pr_fqid(fqid)
    Some(loc) => {
      let (b, _) = loc.unloc()
      // [String.length]: the length in bytes
      let len = @clib.CString::byte_length(ppv_string_of_fqid(fqid))
      @printing.pr_located(
        ppv_pr_fqid,
        (Some(@lib.Loc::make_loc(b, b + len)), fqid),
      )
    }
  }
}

///|
/// [pr_lname_decl]
fn ppv_pr_lname_decl(d : @interp.NameDecl) -> @lib.Pp {
  let (n, u) = d
  @printing.pr_lname(n) + ppv_pr_universe_decl(u)
}

///|
/// [pr_ltac_ref = Libnames.pr_qualid]
fn ppv_pr_ltac_ref(q : @library.Qualid) -> @lib.Pp {
  @library.pr_qualid(q)
}

///|
/// [pr_module = Libnames.pr_qualid]
fn ppv_pr_module(q : @library.Qualid) -> @lib.Pp {
  @library.pr_qualid(q)
}

///|
/// [pr_import_cats]
fn ppv_pr_import_cats(c : ImportCategories?) -> @lib.Pp {
  match c {
    None => @lib.mt()
    Some({ negative, import_cats: cats, }) =>
      (if negative { @lib.str("-") } else { @lib.mt() }) +
      @lib.str("(") +
      @lib.prlist_with_sep(
        () => @lib.str(","),
        (x : @lib.CAst[String]) => @lib.str(x.v),
        cats,
      ) +
      @lib.str(")")
  }
}

///|
/// [pr_one_import_filter_name]
fn ppv_pr_one_import_filter_name(x : OneImportFilterName) -> @lib.Pp {
  let (q, etc) = x
  @library.pr_qualid(q) + (if etc { @lib.str("(..)") } else { @lib.mt() })
}

///|
/// [pr_import_module]
fn ppv_pr_import_module(x : (@library.Qualid, ImportFilterExpr)) -> @lib.Pp {
  let (m, f) = x
  @library.pr_qualid(m) +
  (match f {
    ImportAll => @lib.mt()
    ImportNames(ns) =>
      @lib.surround(
        @lib.prlist_with_sep(@lib.pr_comma, ppv_pr_one_import_filter_name, ns),
      )
  })
}

///|
/// [sep_end]
fn ppv_sep_end(e : VernacExpr) -> @lib.Pp {
  match e {
    VernacSynPure(VernacBullet(_) | VernacSubproof(_) | VernacEndSubproof) =>
      @lib.mt()
    _ => @lib.str(".")
  }
}

///|
/// [sep = fun _ -> spc()]
fn ppv_sep() -> @lib.Pp {
  @lib.spc()
}

///|
/// [sep_v2 = fun _ -> str"," ++ spc()]
fn ppv_sep_v2() -> @lib.Pp {
  @lib.str(",") + @lib.spc()
}

///|
/// [Ppvernac.string_of_theorem_kind]
pub fn string_of_theorem_kind(k : @interp.TheoremKind) -> String {
  match k {
    Theorem => "Theorem"
    Lemma => "Lemma"
    Fact => "Fact"
    Remark => "Remark"
    Property => "Property"
    Proposition => "Proposition"
    Corollary => "Corollary"
  }
}

///|
/// [Ppvernac.string_of_definition_object_kind]
pub fn string_of_definition_object_kind(
  k : @interp.DefinitionObjectKind,
) -> String raise @lib.Anomaly {
  match k {
    Definition => "Definition"
    Example => "Example"
    Coercion => "Coercion"
    SubClass => "SubClass"
    CanonicalStructure => "Canonical Structure"
    Instance => "Instance"
    Let => "Let"
    Fixpoint => "Fixpoint"
    CoFixpoint => "CoFixpoint"
    Scheme => "Scheme"
    StructureComponent => "Field"
    Method => "Method"
    LetContext => @lib.CErrors::anomaly(@lib.str("Bound to Context."))
    IdentityCoercion =>
      @lib.CErrors::anomaly(@lib.str("Internal definition kind."))
  }
}

///|
/// [Ppvernac.string_of_assumption_kind]
pub fn string_of_assumption_kind(k : @interp.AssumptionObjectKind) -> String {
  match k {
    Definitional => "Parameter"
    Logical => "Axiom"
    Conjectural => "Conjecture"
    Context => "Context"
  }
}

///|
/// [Ppvernac.string_of_logical_kind]
pub fn string_of_logical_kind(
  k : @interp.LogicalKind,
) -> String raise @lib.Anomaly {
  match k {
    IsAssumption(k) => string_of_assumption_kind(k)
    IsDefinition(k) => string_of_definition_object_kind(k)
    IsProof(k) => string_of_theorem_kind(k)
    IsPrimitive => "Primitive"
    IsSymbol => "Symbol"
  }
}

///|
/// [pr_notation_entry]
fn[C] ppv_pr_notation_entry(
  prcustom : (C) -> @lib.Pp,
  e : @interp.NotationEntryGen[C],
) -> @lib.Pp {
  match e {
    InConstrEntry => ppv_keyword("constr")
    InCustomEntry(s) => ppv_keyword("custom") + @lib.spc() + prcustom(s)
  }
}

///|
/// [pr_abbreviation]
fn[A] ppv_pr_abbreviation(
  pr : (A) -> @lib.Pp,
  x : (@list.List[String], A),
) -> @lib.Pp {
  let (ids, c) = x
  pr(c) + @lib.spc() + @lib.prlist_with_sep(@lib.spc, @printing.pr_id, ids)
}

///|
/// [pr_at_level]
fn ppv_pr_at_level(l : @parsing.ProductionLevel) -> @lib.Pp {
  match l {
    NumLevel(n) =>
      @lib.spc() +
      ppv_keyword("at") +
      @lib.spc() +
      ppv_keyword("level") +
      @lib.spc() +
      @lib.int(n)
    NextLevel =>
      @lib.spc() +
      ppv_keyword("at") +
      @lib.spc() +
      ppv_keyword("next") +
      @lib.spc() +
      ppv_keyword("level")
    DefaultLevel => @lib.mt()
  }
}

///|
/// [level_of_pattern_level]
fn ppv_level_of_pattern_level(n : Int32?) -> @parsing.ProductionLevel {
  match n {
    None => DefaultLevel
    Some(n) => NumLevel(n)
  }
}

///|
/// [pr_constr_as_binder_kind]
fn ppv_pr_constr_as_binder_kind(k : @interp.NotationBinderKind) -> @lib.Pp {
  match k {
    AsIdent => @lib.spc() + ppv_keyword("as ident")
    AsName => @lib.spc() + ppv_keyword("as name")
    AsAnyPattern => @lib.spc() + ppv_keyword("as pattern")
    AsStrictPattern => @lib.spc() + ppv_keyword("as strict pattern")
  }
}

///|
/// [pr_strict]
fn ppv_pr_strict(b : Bool) -> @lib.Pp {
  if b {
    @lib.str("strict ")
  } else {
    @lib.mt()
  }
}

///|
/// [Ppvernac.pr_set_entry_type prcustom pr e]
pub fn[C, A] pr_set_entry_type(
  prcustom : (C) -> @lib.Pp,
  pr : (A) -> @lib.Pp,
  e : @parsing.ConstrEntryKeyGen[C, A],
) -> @lib.Pp {
  match e {
    ETIdent => @lib.str("ident")
    ETName => @lib.str("name")
    ETGlobal => @lib.str("global")
    ETPattern(b, n) =>
      ppv_pr_strict(b) +
      @lib.str("pattern") +
      ppv_pr_at_level(ppv_level_of_pattern_level(n))
    ETConstr(s, bko, lev) =>
      ppv_pr_notation_entry(prcustom, s) +
      pr(lev) +
      @lib.pr_opt(ppv_pr_constr_as_binder_kind, bko)
    ETBigint => @lib.str("bigint")
    ETBinder(true) => @lib.str("binder")
    ETBinder(false) => @lib.str("closed binder")
  }
}

///|
/// [pr_set_simple_entry_type]
fn ppv_pr_set_simple_entry_type(
  e : @parsing.SimpleConstrProdEntryKey[@library.Qualid],
) -> @lib.Pp {
  pr_set_entry_type(q => @printing.pr_qualid(q), ppv_pr_at_level, e)
}

///|
/// [pr_comment]
fn ppv_pr_comment(
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  c : Comment,
) -> @lib.Pp raise {
  match c {
    CommentConstr(c) => pr_c(c)
    CommentString(s) => @lib.qs(s)
    CommentInt(n) => @lib.int(n)
  }
}

///|
/// [pr_in_out_modules]
fn ppv_pr_in_out_modules(
  b : SearchRestriction[@list.List[@library.Qualid]],
) -> @lib.Pp {
  match b {
    SearchInside(l) =>
      @lib.spc() +
      ppv_keyword("inside") +
      @lib.spc() +
      @lib.prlist_with_sep(ppv_sep, ppv_pr_module, l)
    SearchOutside(Empty) => @lib.mt()
    SearchOutside(l) =>
      @lib.spc() +
      ppv_keyword("outside") +
      @lib.spc() +
      @lib.prlist_with_sep(ppv_sep, ppv_pr_module, l)
  }
}

///|
/// [pr_search_where]
fn ppv_pr_search_where(w : (GlobSearchWhere, Bool)) -> @lib.Pp {
  match w {
    (Anywhere, false) => @lib.mt()
    (Anywhere, true) => @lib.str("head:")
    (InHyp, true) => @lib.str("headhyp:")
    (InHyp, false) => @lib.str("hyp:")
    (InConcl, true) => @lib.str("headconcl:")
    (InConcl, false) => @lib.str("concl:")
  }
}

///|
/// [pr_assumption_token many discharge kind]
fn ppv_pr_assumption_token(
  many : Bool,
  discharge : Discharge,
  kind : @interp.AssumptionObjectKind,
) -> @lib.Pp raise @lib.Anomaly {
  match (discharge, kind) {
    (NoDischarge, Logical) => ppv_keyword(if many { "Axioms" } else { "Axiom" })
    (NoDischarge, Definitional) =>
      ppv_keyword(if many { "Parameters" } else { "Parameter" })
    (NoDischarge, Conjectural) => @lib.str("Conjecture")
    (DoDischarge, Logical) =>
      ppv_keyword(if many { "Hypotheses" } else { "Hypothesis" })
    (DoDischarge, Definitional) =>
      ppv_keyword(if many { "Variables" } else { "Variable" })
    (DoDischarge, Conjectural) =>
      @lib.CErrors::anomaly(
        @lib.str("Don't know how to beautify a local conjecture."),
      )
    (_, Context) =>
      @lib.CErrors::anomaly(@lib.str("Context is used only internally."))
  }
}

///|
/// [pr_logical_token]
fn ppv_pr_logical_token(
  discharge : Discharge,
  kind : @interp.LogicalKind,
) -> @lib.Pp raise @lib.Anomaly {
  match kind {
    IsAssumption(k) => ppv_pr_assumption_token(false, discharge, k)
    _ => @lib.str(string_of_logical_kind(kind))
  }
}

///|
/// [pr_search_item]
fn ppv_pr_search_item(a : SearchItem) -> @lib.Pp raise {
  match a {
    SearchSubPattern(where_, p) =>
      ppv_pr_search_where(where_) + ppv_pr_constr_pattern_expr(p)
    SearchString(where_, s, sc) =>
      ppv_pr_search_where(where_) +
      @lib.qs(s) +
      @lib.pr_opt(@interp.pr_scope_delimiter, sc)
    SearchKind((discharge, kind)) =>
      @lib.str("is:") + ppv_pr_logical_token(discharge, kind)
  }
}

///|
/// [pr_search_request]
fn ppv_pr_search_request(r : SearchRequest) -> @lib.Pp raise {
  match r {
    SearchLiteral(a) => ppv_pr_search_item(a)
    SearchDisjConj(l) => {
      let pr_conj : (@list.List[(Bool, SearchRequest)]) -> @lib.Pp raise = l => {
        ppv_prlist_with_sep(@lib.pr_bar, ppv_pr_search_default, l)
      }
      @lib.str("[") + ppv_prlist_with_sep(@lib.spc, pr_conj, l) + @lib.str("]")
    }
  }
}

///|
/// [pr_search_default]
fn ppv_pr_search_default(x : (Bool, SearchRequest)) -> @lib.Pp raise {
  let (b, s) = x
  (if b { @lib.mt() } else { @lib.str("-") }) + ppv_pr_search_request(s)
}

///|
/// [pr_search a gopt b pr_p]
fn ppv_pr_search(
  a : Searchable,
  gopt : @proofs.GoalSelect?,
  b : SearchRestriction[@list.List[@library.Qualid]],
  pr_p : (@interp.ConstrExpr) -> @lib.Pp raise,
) -> @lib.Pp raise {
  @lib.pr_opt(
    g => @proofs.pr_goal_selector(g) + @lib.str(":") + @lib.spc(),
    gopt,
  ) +
  (match a {
    SearchPattern(c) =>
      ppv_keyword("SearchPattern") +
      @lib.spc() +
      pr_p(c) +
      ppv_pr_in_out_modules(b)
    SearchRewrite(c) =>
      ppv_keyword("SearchRewrite") +
      @lib.spc() +
      pr_p(c) +
      ppv_pr_in_out_modules(b)
    Search(sl) =>
      ppv_keyword("Search") +
      @lib.spc() +
      ppv_prlist_with_sep(@lib.spc, ppv_pr_search_default, sl) +
      ppv_pr_in_out_modules(b)
  })
}

///|
/// [pr_option_ref_value]
fn ppv_pr_option_ref_value(v : @library.TableValue) -> @lib.Pp {
  match v {
    QualidRefValue(id) => @printing.pr_qualid(id)
    StringRefValue(s) => @lib.qs(s)
  }
}

///|
/// [pr_printoption table b]
fn ppv_pr_printoption(
  table : @library.OptionName,
  b : @list.List[@library.TableValue]?,
) -> @lib.Pp {
  @lib.prlist_with_sep(@lib.spc, @lib.str, @list.List(table)) +
  @lib.pr_opt(l => @lib.prlist_with_sep(ppv_sep, ppv_pr_option_ref_value, l), b)
}

///|
/// [pr_set_option a b]
fn ppv_pr_set_option(a : @library.OptionName, b : OptionSetting) -> @lib.Pp {
  ppv_pr_printoption(a, None) +
  (match b {
    OptionUnset | OptionSetTrue => @lib.mt()
    OptionSetInt(n) => @lib.spc() + @lib.int(n)
    OptionSetString(s) => @lib.spc() + @lib.quote(@lib.str(s))
  })
}

///|
/// [pr_opt_hintbases]
fn ppv_pr_opt_hintbases(l : @list.List[String]) -> @lib.Pp {
  match l {
    Empty => @lib.mt()
    z => @lib.str(":") + @lib.spc() + @lib.prlist_with_sep(ppv_sep, @lib.str, z)
  }
}

///|
/// [pr_reference_or_constr]
fn ppv_pr_reference_or_constr(
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  r : ReferenceOrConstr,
) -> @lib.Pp raise {
  match r {
    HintsReference(r) => @printing.pr_qualid(r)
    HintsConstr(c) => pr_c(c)
  }
}

///|
/// [pr_hint_mode]
fn ppv_pr_hint_mode(m : @tactics.HintMode) -> @lib.Pp {
  match m {
    ModeInput => @lib.str("+")
    ModeFrozen => @lib.str("=")
    ModeNoHeadEvar => @lib.str("!")
    ModeOutput => @lib.str("-")
  }
}

///|
/// [pr_hint_info pr_pat info]
fn ppv_pr_hint_info(
  pr_pat : (@interp.ConstrExpr) -> @lib.Pp raise,
  info : HintInfoExpr,
) -> @lib.Pp raise {
  let pri = info.hint_priority
  @lib.pr_opt(x => @lib.str("|") + @lib.int(x), pri) +
  ppv_pr_opt(
    y => (if pri is None { @lib.str("| ") } else { @lib.mt() }) + pr_pat(y),
    info.hint_pattern,
  )
}

///|
/// [pr_hints db h pr_c pr_pat]
fn ppv_pr_hints(
  db : @list.List[String],
  h : HintsExpr,
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  pr_pat : (@interp.ConstrExpr) -> @lib.Pp raise,
) -> @lib.Pp raise {
  let opth = ppv_pr_opt_hintbases(db)
  let pph = match h {
    HintsResolve(l) =>
      ppv_keyword("Resolve ") +
      ppv_prlist_with_sep(
        ppv_sep,
        x => {
          let (info, _, c) = x
          ppv_pr_reference_or_constr(pr_c, c) + ppv_pr_hint_info(pr_pat, info)
        },
        l,
      )
    HintsResolveIFF(l2r, l, _) =>
      ppv_keyword("Resolve ") +
      @lib.str(if l2r { "->" } else { "<-" }) +
      @lib.prlist_with_sep(ppv_sep, q => @printing.pr_qualid(q), l)
    HintsImmediate(l) =>
      ppv_keyword("Immediate") +
      @lib.spc() +
      ppv_prlist_with_sep(ppv_sep, c => ppv_pr_reference_or_constr(pr_c, c), l)
    HintsUnfold(l) =>
      ppv_keyword("Unfold") +
      @lib.spc() +
      @lib.prlist_with_sep(ppv_sep, q => @printing.pr_qualid(q), l)
    HintsTransparency(l, b) =>
      ppv_keyword(if b { "Transparent" } else { "Opaque" }) +
      @lib.spc() +
      (match l {
        HintsVariables => ppv_keyword("Variables")
        HintsConstants => ppv_keyword("Constants")
        HintsProjections => ppv_keyword("Projections")
        HintsReferences(l) =>
          @lib.prlist_with_sep(ppv_sep, q => @printing.pr_qualid(q), l)
      })
    HintsMode(m, l) =>
      ppv_keyword("Mode") +
      @lib.spc() +
      @printing.pr_qualid(m) +
      @lib.spc() +
      @lib.prlist_with_sep(@lib.spc, ppv_pr_hint_mode, l)
    HintsConstructors(c) =>
      ppv_keyword("Constructors") +
      @lib.spc() +
      @lib.prlist_with_sep(@lib.spc, q => @printing.pr_qualid(q), c)
    HintsExtern(n, c, tac) => {
      let pat = match c {
        None => @lib.mt()
        Some(pat) => pr_pat(pat)
      }
      ppv_keyword("Extern") +
      @lib.spc() +
      @lib.int(n) +
      @lib.spc() +
      pat +
      @lib.str(" =>") +
      @lib.spc() +
      ppv_pr_gentac(tac)
    }
  }
  @lib.hov(2, ppv_keyword("Hint ") + pph + opth)
}

///|
/// [pr_with_declaration pr_c]
fn ppv_pr_with_declaration(
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  d : @interp.WithDeclarationAst,
) -> @lib.Pp raise {
  match d {
    CWith_Definition(id, udecl, c) => {
      let p = pr_c(c)
      ppv_keyword("Definition") +
      @lib.spc() +
      ppv_pr_lfqid(id) +
      ppv_pr_universe_decl(udecl) +
      @lib.str(" := ") +
      p
    }
    CWith_Module(id, qid) =>
      ppv_keyword("Module") +
      @lib.spc() +
      ppv_pr_lfqid(id) +
      @lib.str(" := ") +
      @printing.pr_qualid(qid)
  }
}

///|
/// [pr_module_ast leading_space pr_c]
fn ppv_pr_module_ast(
  leading_space : Bool,
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  m : @interp.ModuleAst,
) -> @lib.Pp raise {
  match m.v {
    CMident(qid) =>
      if leading_space {
        @lib.spc() +
        @printing.pr_located(q => @printing.pr_qualid(q), (m.loc, qid))
      } else {
        @printing.pr_located(q => @printing.pr_qualid(q), (m.loc, qid))
      }
    CMwith(mty, decl) => {
      let m = ppv_pr_module_ast(leading_space, pr_c, mty)
      let p = ppv_pr_with_declaration(pr_c, decl)
      m + @lib.spc() + ppv_keyword("with") + @lib.spc() + p
    }
    CMapply(me1, me2) =>
      ppv_pr_module_ast(leading_space, pr_c, me1) +
      @lib.spc() +
      @printing.pr_located(q => @printing.pr_qualid(q), (me2.loc, me2))
  }
}

///|
/// [pr_inline]
fn ppv_pr_inline(i : Inline) -> @lib.Pp {
  match i {
    DefaultInline => @lib.mt()
    NoInline => @lib.str("[no inline]")
    InlineAt(i) => @lib.str("[inline at level ") + @lib.int(i) + @lib.str("]")
  }
}

///|
/// [pr_assumption_inline]
fn ppv_pr_assumption_inline(i : Inline) -> @lib.Pp {
  match i {
    DefaultInline => @lib.str("Inline")
    NoInline => @lib.mt()
    InlineAt(i) => @lib.str("Inline(") + @lib.int(i) + @lib.str(")")
  }
}

///|
/// [pr_module_ast_inl leading_space pr_c]
fn ppv_pr_module_ast_inl(
  leading_space : Bool,
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  x : ModuleAstInl,
) -> @lib.Pp raise {
  let (mast, inl) = x
  ppv_pr_module_ast(leading_space, pr_c, mast) + ppv_pr_inline(inl)
}

///|
/// [pr_of_module_type prc]
fn ppv_pr_of_module_type(
  prc : (@interp.ConstrExpr) -> @lib.Pp raise,
  m : ModuleSignature[ModuleAstInl],
) -> @lib.Pp raise {
  match m {
    Enforce(mty) => @lib.str(":") + ppv_pr_module_ast_inl(true, prc, mty)
    Check(mtys) =>
      ppv_prlist_strict(
        m => @lib.str("<:") + ppv_pr_module_ast_inl(true, prc, m),
        mtys,
      )
  }
}

///|
/// [pr_export_flag]
fn ppv_pr_export_flag(e : @library.ExportFlag) -> @lib.Pp {
  match e {
    Export => ppv_keyword("Export")
    Import => ppv_keyword("Import")
  }
}

///|
/// [pr_export_with_cats]
fn ppv_pr_export_with_cats(x : ExportWithCats) -> @lib.Pp {
  let (export_, cats) = x
  ppv_pr_export_flag(export_) + ppv_pr_import_cats(cats)
}

///|
/// [pr_require_token]
fn ppv_pr_require_token(x : ExportWithCats?) -> @lib.Pp {
  match x {
    Some(export_) => ppv_pr_export_with_cats(export_) + @lib.spc()
    None => @lib.mt()
  }
}

///|
/// [pr_module_vardecls pr_c]
fn ppv_pr_module_vardecls(
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  x : ModuleBinder,
) -> @lib.Pp raise {
  let (export_, idl, (mty, _inl)) = x
  let m = ppv_pr_module_ast(true, pr_c, mty)
  @lib.spc() +
  @lib.hov(
    1,
    @lib.str("(") +
    ppv_pr_require_token(export_) +
    @lib.prlist_with_sep(@lib.spc, @printing.pr_lident, idl) +
    @lib.str(":") +
    m +
    @lib.str(")"),
  )
}

///|
/// [pr_module_binders l pr_c]
fn ppv_pr_module_binders(
  l : @list.List[ModuleBinder],
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
) -> @lib.Pp raise {
  ppv_prlist_strict(b => ppv_pr_module_vardecls(pr_c, b), l)
}

///|
/// [pr_type_option pr_c]
fn ppv_pr_type_option(
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise {
  match c.v {
    CHole(Some(GNamedHole(_, _))) => @lib.brk(0, 2) + @lib.str(" :") + pr_c(c)
    CHole(_) => @lib.mt()
    _ => @lib.brk(0, 2) + @lib.str(" :") + pr_c(c)
  }
}

///|
/// [pr_binders_arg = pr_non_empty_arg pr_binders]
fn ppv_pr_binders_arg(
  bl : @list.List[@interp.LocalBinderExpr],
) -> @lib.Pp raise {
  ppv_pr_non_empty_arg(ppv_pr_binders, bl)
}

///|
/// [pr_and_type_binders_arg]
fn ppv_pr_and_type_binders_arg(
  bl : @list.List[@interp.LocalBinderExpr],
) -> @lib.Pp raise {
  ppv_pr_binders_arg(bl)
}

///|
/// [Ppvernac.pr_onescheme]
pub fn pr_onescheme(x : (Lident?, Scheme)) -> @lib.Pp {
  let (idop, { sch_type, sch_qualid, sch_sort, }) = x
  let str_identifier = match idop {
    Some(id) => @printing.pr_lident(id) + @lib.str(" :=")
    None => @lib.str("")
  }
  let str_scheme = match sch_type {
    SchemeInduction => ppv_keyword("Induction for")
    SchemeMinimality => ppv_keyword("Minimality for")
    SchemeElimination => ppv_keyword("Elimination for")
    SchemeCase => ppv_keyword("Case for")
  }
  @lib.hov(0, str_identifier) +
  @lib.spc() +
  @lib.hov(0, str_scheme + @lib.spc() + ppv_pr_smart_global(sch_qualid)) +
  @lib.spc() +
  @lib.hov(
    0,
    ppv_keyword("Sort") + @lib.spc() + sch_sort.pr(@engine.raw_quality_printer),
  )
}

///|
/// [pr_equality_scheme_type sch id]
fn ppv_pr_equality_scheme_type(
  sch : EqualitySchemeType,
  id : @interp.OrByNotation[@library.Qualid],
) -> @lib.Pp {
  let str_scheme = match sch {
    SchemeBooleanEquality => ppv_keyword("Boolean Equality")
    SchemeEquality => ppv_keyword("Equality")
    SchemeRewriting => ppv_keyword("Rewriting")
  }
  @lib.hov(
    0,
    str_scheme + @lib.str(" for") + @lib.spc() + ppv_pr_smart_global(id),
  )
}

///|
/// [begin_of_inductive]
fn ppv_begin_of_inductive(l : @list.List[ConstructorExpr]) -> Int32 {
  match l {
    Empty => 0
    More((_, (lid, _)), ..) =>
      match lid.loc {
        None => 0
        Some(loc) => loc.unloc().0
      }
  }
}

///|
/// [pr_class_rawexpr]
fn ppv_pr_class_rawexpr(c : CoercionClass) -> @lib.Pp {
  match c {
    FunClass => ppv_keyword("Funclass")
    SortClass => ppv_keyword("Sortclass")
    RefClass(qid) => ppv_pr_smart_global(qid)
  }
}

///|
/// [pr_params pr_c (xl,(c,t))]
fn ppv_pr_params(
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  p : (@list.List[Lident], (Bool, @interp.ConstrExpr)),
) -> @lib.Pp raise {
  let (xl, (c, t)) = p
  @lib.hov(
    2,
    @lib.prlist_with_sep(ppv_sep, @printing.pr_lident, xl) +
    @lib.spc() +
    (if c { @lib.str(":>") } else { @lib.str(":") + @lib.spc() + pr_c(t) }),
  )
}

///|
/// OCaml's structural equality on the types of [factorize] (see the header).
fn ppv_constr_expr_struct_eq(
  t : @interp.ConstrExpr,
  t2 : @interp.ConstrExpr,
) -> Bool {
  t.loc == t2.loc && @interp.constr_expr_eq(t, t2)
}

///|
/// [factorize]
fn ppv_factorize(
  l : @list.List[(Bool, SimpleBinder)],
) -> @list.List[(@list.List[Lident], (Bool, @interp.ConstrExpr))] {
  match l {
    Empty => @list.List([])
    More((c, (idl, t)), tail=l) =>
      match ppv_factorize(l) {
        More((xl, (c2, t2) as r), tail=l2) if c == c2 &&
          ppv_constr_expr_struct_eq(t, t2) => l2.prepend((idl.concat(xl), r))
        l2 => l2.prepend((idl, (c, t)))
      }
  }
}

///|
/// [pr_ne_params_list pr_c l]
fn ppv_pr_ne_params_list(
  pr_c : (@interp.ConstrExpr) -> @lib.Pp raise,
  l : @list.List[(Bool, SimpleBinder)],
) -> @lib.Pp raise {
  match ppv_factorize(l) {
    More(p, tail=Empty) => ppv_pr_params(pr_c, p)
    l =>
      ppv_prlist_with_sep(
        @lib.spc,
        p => @lib.hov(1, @lib.str("(") + ppv_pr_params(pr_c, p) + @lib.str(")")),
        l,
      )
  }
}

///|
/// [pr_thm_token]
fn ppv_pr_thm_token(k : @interp.TheoremKind) -> @lib.Pp {
  ppv_keyword(string_of_theorem_kind(k))
}

///|
/// [Ppvernac.pr_syntax_modifier]
pub fn pr_syntax_modifier(m : @lib.CAst[SyntaxModifier]) -> @lib.Pp {
  match m.v {
    SetItemLevel(l, bko, n) =>
      @lib.prlist_with_sep(ppv_sep_v2, @lib.str, l) +
      @lib.spc() +
      ppv_pr_at_level(n) +
      @lib.pr_opt(ppv_pr_constr_as_binder_kind, bko)
    SetItemScope(l, s) =>
      @lib.prlist_with_sep(ppv_sep_v2, @lib.str, l) +
      @lib.spc() +
      @lib.str("in scope") +
      @lib.str(s)
    SetLevel(n) => ppv_pr_at_level(NumLevel(n))
    SetCustomEntry(s, n) =>
      ppv_keyword("in") +
      @lib.spc() +
      ppv_keyword("custom") +
      @lib.spc() +
      @printing.pr_qualid(s) +
      (match n {
        None => @lib.mt()
        Some(n) => ppv_pr_at_level(NumLevel(n))
      })
    SetAssoc(BothA) => abort("Ppvernac.pr_syntax_modifier: assert false")
    SetAssoc(LeftA) => ppv_keyword("left associativity")
    SetAssoc(RightA) => ppv_keyword("right associativity")
    SetAssoc(NonA) => ppv_keyword("no associativity")
    SetEntryType(x, typ) =>
      @lib.str(x) + @lib.spc() + ppv_pr_set_simple_entry_type(typ)
    SetOnlyPrinting => ppv_keyword("only printing")
    SetOnlyParsing => ppv_keyword("only parsing")
    SetFormat(TextFormat(s)) =>
      ppv_keyword("format ") + @printing.pr_ast(@lib.qs, s)
  }
}

///|
/// [pr_syntax_modifiers]
fn ppv_pr_syntax_modifiers(
  l : @list.List[@lib.CAst[SyntaxModifier]],
) -> @lib.Pp {
  match l {
    Empty => @lib.mt()
    l =>
      @lib.spc() +
      @lib.hov(
        1,
        @lib.str("(") +
        @lib.prlist_with_sep(ppv_sep_v2, pr_syntax_modifier, l) +
        @lib.str(")"),
      )
  }
}

///|
/// [pr_notation_declaration]
fn ppv_pr_notation_declaration(ntn_decl : NotationDeclaration) -> @lib.Pp raise {
  let ntn = ntn_decl.ntn_decl_string.v
  let c = ntn_decl.ntn_decl_interp
  let modifiers = ntn_decl.ntn_decl_modifiers
  let scopt = ntn_decl.ntn_decl_scope
  @lib.qs(ntn) +
  @lib.spc() +
  @lib.str(":=") +
  @lib.spc() +
  ppv_pr_constr_expr(c) +
  ppv_pr_syntax_modifiers(modifiers) +
  @lib.pr_opt(
    sc => @lib.spc() + @lib.str(":") + @lib.spc() + @lib.str(sc),
    scopt,
  )
}

///|
/// [pr_where_notation]
fn ppv_pr_where_notation(decl_ntn : NotationDeclaration) -> @lib.Pp raise {
  @lib.fnl() + ppv_keyword("where ") + ppv_pr_notation_declaration(decl_ntn)
}

///|
/// [Ppvernac.pr_rec_definition]: prints a fixpoint body.
pub fn pr_rec_definition(x : FixpointExpr) -> @lib.Pp raise {
  let (rec_order, { fname, univs, binders, rtype, body_def, notations, }) = x
  let annot = @printing.pr_guard_annot(ppv_pr_lconstr_expr, binders, rec_order)
  ppv_pr_ident_decl((fname, univs)) +
  ppv_pr_binders_arg(binders) +
  annot +
  ppv_pr_type_option(c => @lib.spc() + ppv_pr_lconstr_expr(c), rtype) +
  ppv_pr_opt(
    def => @lib.str(":=") + @lib.brk(1, 2) + ppv_pr_lconstr_expr(def),
    body_def,
  ) +
  ppv_prlist(ppv_pr_where_notation, notations)
}

///|
/// [pr_statement head (idpl,(bl,c))]
fn ppv_pr_statement(head : @lib.Pp, x : ProofExpr) -> @lib.Pp raise {
  let (idpl, (bl, c)) = x
  @lib.hov(
    2,
    head +
    @lib.spc() +
    ppv_pr_ident_decl(idpl) +
    @lib.spc() +
    (match bl {
      Empty => @lib.mt()
      _ => ppv_pr_binders(bl) + @lib.spc()
    }) +
    @lib.str(":") +
    ppv_pr_spc_lconstr(c),
  )
}

///|
/// [pr_rew_rule (ubinders, lhs, rhs)]
fn ppv_pr_rew_rule(
  x : (@interp.UniverseDeclExpr?, @interp.ConstrExpr, @interp.ConstrExpr),
) -> @lib.Pp raise {
  let (ubinders, lhs, rhs) = x
  let binders = match ubinders {
    None => @lib.mt()
    _ => ppv_pr_universe_decl(ubinders) + @lib.spc() + @lib.str("|-")
  }
  binders +
  ppv_pr_lconstr_expr(lhs) +
  @lib.str("==>") +
  ppv_pr_lconstr_expr(rhs)
}

// Pretty printer for vernac commands

///|
/// [pr_constrarg]
fn ppv_pr_constrarg(c : @interp.ConstrExpr) -> @lib.Pp raise {
  @lib.spc() + ppv_pr_constr_expr(c)
}

///|
/// [pr_lconstrarg]
fn ppv_pr_lconstrarg(c : @interp.ConstrExpr) -> @lib.Pp raise {
  @lib.spc() + ppv_pr_lconstr_expr(c)
}

///|
/// [pr_intarg]
fn ppv_pr_intarg(n : Int32) -> @lib.Pp {
  @lib.spc() + @lib.int(n)
}

///|
/// [Ppvernac.pr_vernac_attributes]: prints attributes, including the
/// surrounding "#[" "]", followed by a space (empty on an empty list).
pub fn pr_vernac_attributes(flags : VernacFlags) -> @lib.Pp {
  match flags {
    Empty => @lib.mt()
    flags =>
      @lib.str("#[") +
      @lib.prlist_with_sep(@lib.pr_comma, pr_vernac_flag, flags) +
      @lib.str("]") +
      @lib.spc()
  }
}

///|
/// [pr_oc coe ins]
fn ppv_pr_oc(coe : CoercionFlag, ins : InstanceFlag) -> @lib.Pp {
  match (coe, ins) {
    (NoCoercion, NoInstance) => @lib.str(" :")
    (AddCoercion, NoInstance) => @lib.str(" :>")
    (NoCoercion, BackInstance) => @lib.str(" ::")
    (AddCoercion, BackInstance) => @lib.str(" ::>")
  }
}

///|
/// [pr_record_field]
fn ppv_pr_record_field(
  x : (LocalDeclExpr, RecordFieldAttrUnparsed),
) -> @lib.Pp raise {
  let (
    x,
    {
      rfu_attrs: attr,
      rfu_coercion: coe,
      rfu_instance: ins,
      rfu_priority: pri,
      rfu_notation: ntn,
    },
  ) = x
  let prx = match x {
    AssumExpr(id, binders, t) =>
      @lib.hov(
        1,
        pr_vernac_attributes(attr) +
        @printing.pr_lname(id) +
        ppv_pr_binders_arg(binders) +
        @lib.spc() +
        ppv_pr_oc(coe, ins) +
        @lib.spc() +
        ppv_pr_lconstr_expr(t),
      )
    DefExpr(id, binders, b, opt) =>
      match opt {
        Some(t) =>
          @lib.hov(
            1,
            pr_vernac_attributes(attr) +
            @printing.pr_lname(id) +
            ppv_pr_binders_arg(binders) +
            @lib.spc() +
            ppv_pr_oc(coe, ins) +
            @lib.spc() +
            ppv_pr_lconstr_expr(t) +
            @lib.str(" :=") +
            ppv_pr_lconstr_expr(b),
          )
        None =>
          @lib.hov(
            1,
            pr_vernac_attributes(attr) +
            @printing.pr_lname(id) +
            @lib.str(" :=") +
            @lib.spc() +
            ppv_pr_lconstr_expr(b),
          )
      }
  }
  let prpri = match pri {
    None => @lib.mt()
    Some(i) => @lib.str("| ") + @lib.int(i)
  }
  prx + prpri + ppv_prlist(ppv_pr_where_notation, ntn)
}

///|
/// [pr_record_decl c fs obinder]
fn ppv_pr_record_decl(
  c : Lident?,
  fs : @list.List[(LocalDeclExpr, RecordFieldAttrUnparsed)],
  obinder : Lident?,
) -> @lib.Pp raise {
  @lib.pr_opt(@printing.pr_lident, c) +
  @printing.pr_record("{", "}", None, ppv_pr_record_field, fs) +
  @lib.pr_opt(id => @lib.str("as ") + @printing.pr_lident(id), obinder)
}
