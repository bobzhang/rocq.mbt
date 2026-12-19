// Port of plugins/ltac2/tac2entries.ml: the vernacular side of Ltac2
// (definitions, types, externals, mutable redefinitions, abbreviations and
// notations, printing commands, Ltac2 Eval, calling Ltac2 tactics from
// proof scripts, the printer of uncaught Ltac2 exceptions).
//
// Deviations:
// * The submodule [Pltac] (grammar entries) is a set of package-level
//   [let]s with the OCaml names ([tac2expr_in_env], [q_ident], ...), except
//   [Pltac.ltac2_expr], which is [Tac2syn.Internal.ltac2_expr] itself: it is
//   re-exported as [pltac_ltac2_expr] (the same entry).
// * [Tac2entries.register_notation] is [entries_register_notation] and
//   [Tac2entries.register_notation_interpretation] is
//   [entries_register_notation_interpretation] (Tac2syn's keep the plain
//   names). The abstract [('scope, 'body) notation_interpretation_data] is
//   [NotationInterpretationData[S, B]] (read-only constructors).
// * The private records of the library objects are [T2entriesTacdef],
//   [T2entriesTypdef], [T2entriesTypext] (with [T2entriesExtensionData]) and
//   [T2entriesRedefinition]; their codecs are generated
//   (vo_codec_gen.mbt). The objects are top-level [let]s
//   ([t2entries_in_tac_def], ...).
// * [type ltac2_object = Type | Constructor | TacRef] is
//   [T2entriesLtac2Object] with the constructors [L2Type],
//   [L2Constructor], [L2TacRef].
// * [Not_found] of the Tac2env lookups is [@library.NotFound], looked
//   through [@lib.LocatedError] ([@lib.Loc::strip]).
// * The [CErrors] handler of [LtacError] and the additional error info
//   (Ltac2 backtrace) cannot raise: an error raised while printing (the
//   user printer [Ltac2.Control.print_exn] is caught as upstream; the
//   printers of the backtrace frames may raise) is printed as
//   "<in exception printer>: <error>" (as in plugins/ltac's taccoerce.mbt).
//   The backtrace is read with [exninfo_info] (tac2bt.mbt) from the error
//   itself (the port's [CErrors.register_additional_error_info] receives
//   the error, not its [Exninfo.info]); the info of a fatal error is
//   consumed there ([exninfo_take]), as upstream's toplevel consumes the
//   info of the last raise.
// * The additional error info is not printed for [TacticFailure e]: its
//   handler prints [e] with its info (the same, see tac2bt.mbt), where
//   upstream's [Exninfo.info] finds the info only once.
// * [CErrors.iprint (e, info)] is [exninfo_iprint] (tac2bt.mbt).
// * Optional arguments [?local], [?mut] are [local_?], [mut_?] ([mut] is a
//   keyword).
// * The module-level effects are [init_tac2entries_1] (grammar
//   registration), [init_tac2entries_2] (error printers),
//   [init_tac2entries_3] (locatable "Ltac2"), [init_tac2entries_4]
//   (primitive types unit and list), run by init_order.mbt.

// Grammar entries -----------------------------------------------------------

///|
/// [Pltac.ltac2_expr] ([Tac2syn.Internal.ltac2_expr]).
pub let pltac_ltac2_expr : @parsing.Entry[RawTacexpr] = internal_ltac2_expr

///|
/// [Pltac.tac2expr_in_env]
pub let tac2expr_in_env : @parsing.Entry[
  (@list.List[@lib.CAst[String]], RawTacexpr),
] = @parsing.Procq::entry_make("tac2expr_in_env")

///|
/// [Pltac.q_ident]
pub let q_ident : @parsing.Entry[OrAnti[@lib.CAst[String]]] = @parsing.Procq::entry_make(
  "q_ident",
)

///|
/// [Pltac.q_bindings]
pub let q_bindings : @parsing.Entry[QBindings] = @parsing.Procq::entry_make(
  "q_bindings",
)

///|
/// [Pltac.q_with_bindings]
pub let q_with_bindings : @parsing.Entry[QBindings] = @parsing.Procq::entry_make(
  "q_with_bindings",
)

///|
/// [Pltac.q_intropattern]
pub let q_intropattern : @parsing.Entry[QIntroPattern] = @parsing.Procq::entry_make(
  "q_intropattern",
)

///|
/// [Pltac.q_intropatterns]
pub let q_intropatterns : @parsing.Entry[@lib.CAst[@list.List[QIntroPattern]]] = @parsing.Procq::entry_make(
  "q_intropatterns",
)

///|
/// [Pltac.q_destruction_arg]
pub let q_destruction_arg : @parsing.Entry[QDestructionArg] = @parsing.Procq::entry_make(
  "q_destruction_arg",
)

///|
/// [Pltac.q_induction_clause]
pub let q_induction_clause : @parsing.Entry[QInductionClause] = @parsing.Procq::entry_make(
  "q_induction_clause",
)

///|
/// [Pltac.q_conversion]
pub let q_conversion : @parsing.Entry[QConversion] = @parsing.Procq::entry_make(
  "q_conversion",
)

///|
/// [Pltac.q_orient]
pub let q_orient : @parsing.Entry[QOrientation] = @parsing.Procq::entry_make(
  "q_orient",
)

///|
/// [Pltac.q_rewriting]
pub let q_rewriting : @parsing.Entry[QRewriting] = @parsing.Procq::entry_make(
  "q_rewriting",
)

///|
/// [Pltac.q_clause]
pub let q_clause : @parsing.Entry[QClause] = @parsing.Procq::entry_make(
  "q_clause",
)

///|
/// [Pltac.q_dispatch]
pub let q_dispatch : @parsing.Entry[QDispatch] = @parsing.Procq::entry_make(
  "q_dispatch",
)

///|
/// [Pltac.q_occurrences]
pub let q_occurrences : @parsing.Entry[QOccurrences] = @parsing.Procq::entry_make(
  "q_occurrences",
)

///|
/// [Pltac.q_reference]
pub let q_reference : @parsing.Entry[OrAnti[QReference]] = @parsing.Procq::entry_make(
  "q_reference",
)

///|
/// [Pltac.q_strategy_flag]
pub let q_strategy_flag : @parsing.Entry[QStrategyFlag] = @parsing.Procq::entry_make(
  "q_strategy_flag",
)

///|
/// [Pltac.q_constr_matching]
pub let q_constr_matching : @parsing.Entry[QConstrMatching] = @parsing.Procq::entry_make(
  "q_constr_matching",
)

///|
/// [Pltac.q_goal_matching]
pub let q_goal_matching : @parsing.Entry[QGoalMatching] = @parsing.Procq::entry_make(
  "q_goal_matching",
)

///|
/// [Pltac.q_hintdb]
pub let q_hintdb : @parsing.Entry[QHintdb] = @parsing.Procq::entry_make(
  "q_hintdb",
)

///|
/// [Pltac.q_move_location]
pub let q_move_location : @parsing.Entry[QMoveLocation] = @parsing.Procq::entry_make(
  "q_move_location",
)

///|
/// [Pltac.q_pose]
pub let q_pose : @parsing.Entry[QPose] = @parsing.Procq::entry_make("q_pose")

///|
/// [Pltac.q_assert]
pub let q_assert : @parsing.Entry[QAssertion] = @parsing.Procq::entry_make(
  "q_assert",
)

///|
fn init_tac2entries_1() -> Unit {
  let entries = @list.List([@parsing.Procq::entry_any(pltac_ltac2_expr)])
  @parsing.Procq::register_grammars_by_name("ltac2", entries)
}

// Helpers -------------------------------------------------------------------

///|
/// [prlist_with_sep] with a raising printer.
fn[A] t2entries_prlist_with_sep(
  sep : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  match l {
    Empty => @lib.mt()
    More(h, tail=Empty) => elem(h)
    More(h, tail=t) => {
      let e = elem(h)
      let s = sep()
      let r = t2entries_prlist_with_sep(sep, elem, t)
      e + s + r
    }
  }
}

///|
/// [CList.duplicates eq l]
fn[A] t2entries_duplicates(
  eq : (A, A) -> Bool,
  l : @list.List[A],
) -> @list.List[A] {
  match l {
    Empty => @list.List([])
    More(x, tail=l) => {
      let l2 = t2entries_duplicates(eq, l)
      if l.any(y => eq(x, y)) {
        if l2.any(y => eq(x, y)) {
          l2
        } else {
          l2.prepend(x)
        }
      } else {
        l2
      }
    }
  }
}

///|
/// [List.Smart.map f l]
fn[A] t2entries_list_smart_map(
  f : (A) -> A,
  l : @list.List[A],
) -> @list.List[A] {
  let changed = Ref(false)
  let l2 = l.map(x => {
    let y = f(x)
    if !physical_equal(x, y) {
      changed.val = true
    }
    y
  })
  if changed.val {
    l2
  } else {
    l
  }
}

///|
/// [List.init n f]
fn[A] t2entries_list_init(n : Int32, f : (Int32) -> A) -> @list.List[A] {
  @list.List(Array::makei(n, f))
}

///|
fn t2entries_is_not_found(e : Error) -> Bool {
  @lib.Loc::strip(e) is @library.NotFound
}

// Tactic definition ---------------------------------------------------------

///|
/// [tacdef]
priv struct T2entriesTacdef {
  tacdef_local : Bool
  tacdef_mutable : Bool
  tacdef_expr : GlbTacexpr
  tacdef_type : (Int32, GlbTypexpr[Int32])
  tacdef_deprecation : @lib.Deprecation?
}

///|
fn t2entries_define_tacdef(
  obj : (@library.ObjectName, T2entriesTacdef),
) -> Unit {
  let ((_, kn), def) = obj
  let data : GlobalData = {
    gdata_expr: def.tacdef_expr,
    gdata_type: def.tacdef_type,
    gdata_mutable: def.tacdef_mutable,
    gdata_deprecation: def.tacdef_deprecation,
    gdata_mutation_history: @list.List([]),
  }
  define_global(kn, data)
}

///|
fn t2entries_push_tacdef(
  visibility : @library.Visibility,
  obj : (@library.ObjectName, T2entriesTacdef),
) -> Unit raise {
  let ((sp, kn), def) = obj
  if !def.tacdef_local {
    push_ltac(visibility, sp, TacConstant(kn))
  }
}

///|
fn t2entries_load_tacdef(
  i : Int32,
  obj : (@library.ObjectName, T2entriesTacdef),
) -> Unit raise {
  t2entries_push_tacdef(Until(i), obj)
  t2entries_define_tacdef(obj)
}

///|
fn t2entries_open_tacdef(
  i : Int32,
  obj : (@library.ObjectName, T2entriesTacdef),
) -> Unit raise {
  t2entries_push_tacdef(Exactly(i), obj)
}

///|
/// Not sure if it's correct that we don't "open", do Until 1 and Exactly 1
/// have the same effect?
fn t2entries_cache_tacdef(
  obj : (@library.ObjectName, T2entriesTacdef),
) -> Unit raise {
  let ((sp, kn), _) = obj
  // unconditional unlike push_tacdef
  push_ltac(Until(1), sp, TacConstant(kn))
  t2entries_define_tacdef(obj)
}

///|
fn t2entries_subst_tacdef(
  subst : @kernel.Substitution,
  def : T2entriesTacdef,
) -> T2entriesTacdef {
  let expr2 = subst_expr(subst, def.tacdef_expr)
  let type2 = subst_type_scheme(subst, def.tacdef_type)
  if physical_equal(expr2, def.tacdef_expr) &&
    physical_equal(type2, def.tacdef_type) {
    def
  } else {
    { ..def, tacdef_expr: expr2, tacdef_type: type2, }
  }
}

///|
/// [inTacDef]
let t2entries_in_tac_def : (String, T2entriesTacdef) -> @library.Obj = @library.declare_named_object({
    ..@library.default_object("TAC2-DEFINITION"),
    cache_function: t2entries_cache_tacdef,
    load_function: t2entries_load_tacdef,
    open_function: @library.filtered_open(t2entries_open_tacdef),
    subst_function: t2entries_subst_tacdef,
    classify_function: _ => Substitute,
  },
)

// Type definition -----------------------------------------------------------

///|
/// [typdef]
priv struct T2entriesTypdef {
  typdef_local : Bool
  typdef_abstract : Bool
  typdef_expr : (Int32, GlbTypedef)
}

///|
fn t2entries_change_kn_label(
  kn : @kernel.KerName,
  id : String,
) -> @kernel.KerName {
  let mp = kn.get_modpath()
  @kernel.KerName::make(mp, id)
}

///|
fn t2entries_change_sp_label(
  sp : @library.FullPath,
  id : String,
) -> @library.FullPath {
  let (dp, _) = @library.repr_path(sp)
  @library.make_path(dp, id)
}

///|
fn t2entries_push_typedef_contents(
  visibility : @library.Visibility,
  sp : @library.FullPath,
  kn : @kernel.KerName,
  qdef : (Int32, GlbTypedef),
) -> Unit raise {
  match qdef.1 {
    GTydDef(_) => ()
    GTydAlg({ galg_constructors: cstrs, .. }) =>
      // Register constructors
      cstrs.each(cstr => {
        let (user_warns, c, _) = cstr
        let spc = t2entries_change_sp_label(sp, c)
        let knc = t2entries_change_kn_label(kn, c)
        push_constructor(user_warns?, visibility, spc, knc)
      })
    GTydRec(fields) =>
      // Register fields
      fields.each(field => {
        let (c, _, _) = field
        let spc = t2entries_change_sp_label(sp, c)
        let knc = t2entries_change_kn_label(kn, c)
        push_projection(visibility, spc, knc)
      })
    GTydOpn => ()
  }
}

///|
fn t2entries_push_typedef(
  visibility : @library.Visibility,
  sp : @library.FullPath,
  kn : @kernel.KerName,
  def : (Int32, GlbTypedef),
) -> Unit raise {
  push_type(visibility, sp, kn)
  t2entries_push_typedef_contents(visibility, sp, kn, def)
}

///|
fn t2entries_next(i : Ref[Int32]) -> Int32 {
  let ans = i.val
  i.val = i.val + 1
  ans
}

///|
fn t2entries_define_typedef(
  kn : @kernel.KerName,
  qdef : (Int32, GlbTypedef),
) -> Unit {
  let (params, def) = qdef
  match def {
    GTydDef(_) => define_type(kn, qdef)
    GTydAlg({ galg_constructors: cstrs, .. }) => {
      // Define constructors
      let constant = Ref(0)
      let nonconstant = Ref(0)
      define_type(kn, qdef)
      cstrs.each(cstr => {
        let (_warn, c, args) = cstr
        let knc = t2entries_change_kn_label(kn, c)
        let tag = if args.is_empty() {
          t2entries_next(constant)
        } else {
          t2entries_next(nonconstant)
        }
        let data : ConstructorData = {
          cdata_prms: params,
          cdata_type: kn,
          cdata_args: args,
          cdata_indx: Some(tag),
        }
        define_constructor(knc, data)
      })
    }
    GTydRec(fs) => {
      // Define projections
      define_type(kn, qdef)
      fs.eachi((i, f) => {
        let (id, mut_, t) = f
        let knp = t2entries_change_kn_label(kn, id)
        let proj : ProjectionData = {
          pdata_prms: params,
          pdata_type: kn,
          pdata_ptyp: t,
          pdata_mutb: mut_,
          pdata_indx: i,
        }
        define_projection(knp, proj)
      })
    }
    GTydOpn => define_type(kn, qdef)
  }
}

///|
fn t2entries_perform_typdef(
  vs : @library.Visibility,
  obj : (@library.ObjectName, T2entriesTypdef),
) -> Unit raise {
  let ((sp, kn), def) = obj
  let expr = def.typdef_expr
  let expr = if def.typdef_abstract { (expr.0, GTydDef(None)) } else { expr }
  if !def.typdef_local {
    t2entries_push_typedef(vs, sp, kn, expr)
  }
  t2entries_define_typedef(kn, expr)
}

///|
fn t2entries_load_typdef(
  i : Int32,
  obj : (@library.ObjectName, T2entriesTypdef),
) -> Unit raise {
  t2entries_perform_typdef(Until(i), obj)
}

///|
fn t2entries_open_typdef(
  i : Int32,
  obj : (@library.ObjectName, T2entriesTypdef),
) -> Unit raise {
  t2entries_perform_typdef(Exactly(i), obj)
}

///|
fn t2entries_cache_typdef(
  obj : (@library.ObjectName, T2entriesTypdef),
) -> Unit raise {
  let ((sp, kn), def) = obj
  t2entries_push_typedef(Until(1), sp, kn, def.typdef_expr)
  t2entries_define_typedef(kn, def.typdef_expr)
}

///|
fn t2entries_subst_typdef(
  subst : @kernel.Substitution,
  def : T2entriesTypdef,
) -> T2entriesTypdef {
  let expr2 = subst_quant_typedef(subst, def.typdef_expr)
  if physical_equal(expr2, def.typdef_expr) {
    def
  } else {
    { ..def, typdef_expr: expr2, }
  }
}

///|
/// [inTypDef]
let t2entries_in_typ_def : (String, T2entriesTypdef) -> @library.Obj = @library.declare_named_object({
    ..@library.default_object("TAC2-TYPE-DEFINITION"),
    cache_function: t2entries_cache_typdef,
    load_function: t2entries_load_typdef,
    open_function: @library.filtered_open(t2entries_open_typdef),
    subst_function: t2entries_subst_typdef,
    classify_function: _ => Substitute,
  },
)

// Type extension ------------------------------------------------------------

///|
/// [extension_data]
priv struct T2entriesExtensionData {
  edata_warn : @lib.UserWarn?
  edata_name : String
  edata_args : @list.List[GlbTypexpr[Int32]]
}

///|
/// [typext]
priv struct T2entriesTypext {
  typext_local : Bool
  typext_prms : Int32
  typext_type : @kernel.KerName
  typext_expr : @list.List[T2entriesExtensionData]
}

///|
fn t2entries_push_typext(
  vis : @library.Visibility,
  prefix : @library.ObjectPrefix,
  def : T2entriesTypext,
) -> Unit raise {
  def.typext_expr.each(data => {
    let spc = @library.add_path_suffix(prefix.obj_path, data.edata_name)
    let knc = @kernel.KerName::make(prefix.obj_mp, data.edata_name)
    let user_warns = data.edata_warn
    push_constructor(user_warns?, vis, spc, knc)
  })
}

///|
fn t2entries_define_typext(mp : @kernel.ModPath, def : T2entriesTypext) -> Unit {
  def.typext_expr.each(data => {
    let knc = @kernel.KerName::make(mp, data.edata_name)
    let cdata : ConstructorData = {
      cdata_prms: def.typext_prms,
      cdata_type: def.typext_type,
      cdata_args: data.edata_args,
      cdata_indx: None,
    }
    define_constructor(knc, cdata)
  })
}

///|
fn t2entries_cache_typext(
  obj : (@library.ObjectPrefix, T2entriesTypext),
) -> Unit raise {
  let (prefix, def) = obj
  t2entries_define_typext(prefix.obj_mp, def)
  t2entries_push_typext(Until(1), prefix, def)
}

///|
fn t2entries_perform_typext(
  vs : @library.Visibility,
  obj : (@library.ObjectPrefix, T2entriesTypext),
) -> Unit raise {
  let (prefix, def) = obj
  if !def.typext_local {
    t2entries_push_typext(vs, prefix, def)
  }
  t2entries_define_typext(prefix.obj_mp, def)
}

///|
fn t2entries_load_typext(
  i : Int32,
  obj : (@library.ObjectPrefix, T2entriesTypext),
) -> Unit raise {
  t2entries_perform_typext(Until(i), obj)
}

///|
fn t2entries_open_typext(
  i : Int32,
  obj : (@library.ObjectPrefix, T2entriesTypext),
) -> Unit raise {
  t2entries_perform_typext(Exactly(i), obj)
}

///|
fn t2entries_subst_typext(
  subst : @kernel.Substitution,
  e : T2entriesTypext,
) -> T2entriesTypext {
  let subst_data = (data : T2entriesExtensionData) => {
    let edata_args = t2entries_list_smart_map(
      e => subst_type(subst, e),
      data.edata_args,
    )
    if physical_equal(edata_args, data.edata_args) {
      data
    } else {
      { ..data, edata_args, }
    }
  }
  // OCaml evaluates the let-bindings in order
  let typext_type = @kernel.subst_kn(subst, e.typext_type)
  let typext_expr = t2entries_list_smart_map(subst_data, e.typext_expr)
  if physical_equal(typext_type, e.typext_type) &&
    physical_equal(typext_expr, e.typext_expr) {
    e
  } else {
    { ..e, typext_type, typext_expr, }
  }
}

///|
/// [inTypExt]
let t2entries_in_typ_ext : (T2entriesTypext) -> @library.Obj = @library.declare_named_object_gen({
    ..@library.default_object("TAC2-TYPE-EXTENSION"),
    cache_function: t2entries_cache_typext,
    load_function: t2entries_load_typext,
    open_function: @library.filtered_open(t2entries_open_typext),
    subst_function: t2entries_subst_typext,
    classify_function: _ => Substitute,
  },
)

// Toplevel entries ----------------------------------------------------------

///|
/// Mangle recursive tactics
fn t2entries_inline_rec_tactic(
  tactics : @list.List[(@lib.CAst[String], RawTacexpr)],
) -> @list.List[(@lib.CAst[String], RawTacexpr)] {
  let map = (p : (@lib.CAst[String], RawTacexpr)) => {
    let (id, e) = p
    let map_body = (p : (@lib.CAst[String], RawTacexpr)) => {
      let (lid, e) = p
      let pat : RawPatexpr = @lib.CAst::make(
        loc?=lid.loc,
        CPatVar(@kernel.Name::Name(lid.v)),
      )
      (pat, e)
    }
    let bnd = tactics.map(map_body)
    let var_of_id = (lid : @lib.CAst[String]) => {
      let qid = @library.qualid_of_ident(loc?=lid.loc, lid.v)
      @lib.CAst::make(loc?=lid.loc, CTacRef(RelId(qid)))
    }
    let loc0 = e.loc
    let e = @lib.CAst::make(loc?=loc0, CTacLet(true, bnd, var_of_id(id)))
    (id, e)
  }
  tactics.map(map)
}

///|
fn t2entries_check_lowercase(lid : @lib.CAst[String]) -> Unit raise {
  if is_constructor(@library.qualid_of_ident(lid.v)) {
    @lib.CErrors::user_err(
      loc?=lid.loc,
      @lib.str("The identifier ") +
      @lib.str(lid.v) +
      @lib.str(" must start with a lowercase letter."),
    )
  }
}

///|
fn t2entries_check_uppercase(lid : @lib.CAst[String]) -> Unit raise {
  if !is_constructor(@library.qualid_of_ident(lid.v)) {
    @lib.CErrors::user_err(
      loc?=lid.loc,
      @lib.str("The identifier ") +
      @lib.str(lid.v) +
      @lib.str(" must start with an uppercase letter."),
    )
  }
}

///|
fn t2entries_pp_not_value_reason(r : NotValueReason) -> @lib.Pp raise {
  match r {
    MutString =>
      @lib.str("(it contains a string literal, and strings are mutable)")
    Application => @lib.str("(it contains an application)")
    MutDef(kn) =>
      @lib.str("(it contains mutable definition ") +
      pr_tacref(@sorted_set.SortedSet::empty(), kn)
    MutCtor(kn) =>
      @lib.str("(it contains a constructor of type ") +
      pr_typref(kn) +
      @lib.str(" which has mutable fields)")
    MutProj(kn) =>
      @lib.str("(it contains a mutable projection from type ") +
      pr_typref(kn) +
      @lib.str(")")
    MaybeValButNotSupported => @lib.mt()
  }
}

///|
/// [check_value ?loc e]
fn t2entries_check_value(loc? : @lib.Loc, e : GlbTacexpr) -> Unit raise {
  match check_value(e) {
    None => ()
    Some(reason) => {
      let ppreason = t2entries_pp_not_value_reason(reason)
      @lib.CErrors::user_err(
        loc?,
        @lib.str("Tactic definition must be a syntactical value") +
        (if @lib.ismt(ppreason) { @lib.mt() } else { @lib.spc() + ppreason }) +
        @lib.str(".") +
        @lib.spc() +
        @lib.str("Consider using a thunk."),
      )
    }
  }
}

///|
fn t2entries_check_ltac_exists(lid : @lib.CAst[String]) -> Unit raise {
  let kn = @library.Lib::make_kn(lid.v)
  let exists = try {
    let _ = interp_global(kn)
    true
  } catch {
    _ => false
  }
  if exists {
    @lib.CErrors::user_err(
      loc?=lid.loc,
      @lib.str("Tactic ") + @lib.str(lid.v) + @lib.str(" already exists"),
    )
  }
}

///|
/// [register_ltac ?deprecation ?local ?mut isrec tactics]
pub fn register_ltac(
  deprecation? : @lib.Deprecation,
  local_~ : Bool = false,
  mut_~ : Bool = false,
  isrec : Bool,
  tactics : @list.List[(@vernac.Lname, RawTacexpr)],
) -> Unit raise {
  let map = (p : (@vernac.Lname, RawTacexpr)) => {
    let (na, e) = p
    let loc = na.loc
    let id = match na.v {
      Anonymous =>
        @lib.CErrors::user_err(
          loc?,
          @lib.str("Tactic definition must have a name"),
        )
      Name(id) => id
    }
    t2entries_check_lowercase(@lib.CAst::make(loc?, id))
    (@lib.CAst::make(loc?, id), e)
  }
  let tactics = tactics.map(map)
  let tactics = if isrec {
    t2entries_inline_rec_tactic(tactics)
  } else {
    tactics
  }
  let map = (p : (@lib.CAst[String], RawTacexpr)) => {
    let (lid, e) = p
    let eloc = e.loc
    let (e, t) = intern(strict=true, @engine.empty_binders, @list.List([]), e)
    t2entries_check_value(loc?=eloc, e)
    t2entries_check_ltac_exists(lid)
    (lid.v, e, t)
  }
  let defs = tactics.map(map)
  defs.each(d => {
    let (id, e, t) = d
    let def : T2entriesTacdef = {
      tacdef_local: local_,
      tacdef_mutable: mut_,
      tacdef_expr: e,
      tacdef_type: t,
      tacdef_deprecation: deprecation,
    }
    @library.Lib::add_leaf(t2entries_in_tac_def(id, def))
  })
}

///|
fn t2entries_qualid_to_ident(qid : @library.Qualid) -> @lib.CAst[String] raise {
  if @library.qualid_is_ident(qid) {
    @lib.CAst::make(loc?=qid.loc, @library.qualid_basename(qid))
  } else {
    @lib.CErrors::user_err(loc?=qid.loc, @lib.str("Identifier expected"))
  }
}

///|
fn t2entries_check_existing_ctor(id : @lib.CAst[String]) -> Unit raise {
  let (_, kn) = @library.Lib::make_foname(id.v)
  let found = try {
    let _ = interp_constructor(kn)
    true
  } catch {
    _ => false
  }
  if found {
    @lib.CErrors::user_err(
      @lib.str("Constructor already defined in this module ") + @lib.str(id.v),
    )
  }
}

///|
fn t2entries_register_typedef(
  local_~ : Bool = false,
  abstract_~ : Bool = false,
  isrec : Bool,
  types : @list.List[(@lib.CAst[String], RawQuantTypedef)],
) -> Unit raise {
  let same_name = (
    t1 : (@lib.CAst[String], RawQuantTypedef),
    t2 : (@lib.CAst[String], RawQuantTypedef),
  ) => t1.0.v == t2.0.v
  match t2entries_duplicates(same_name, types) {
    Empty => ()
    More((id, _), ..) =>
      @lib.CErrors::user_err(
        loc?=id.loc,
        @lib.str("Multiple definition of the type name ") + @lib.str(id.v),
      )
  }
  types.each(t => {
    let (id, _) = t
    let (_, kn) = @library.Lib::make_foname(id.v)
    let found = try {
      let _ = interp_type(kn)
      true
    } catch {
      _ => false
    }
    if found {
      @lib.CErrors::user_err(
        @lib.str("Multiple definition of the type name ") + @lib.str(id.v),
      )
    }
  })
  let check = (t : (@lib.CAst[String], RawQuantTypedef)) => {
    let (id, (params, def)) = t
    let loc = id.loc
    let same_name = (id1 : @lib.CAst[String], id2 : @lib.CAst[String]) => {
      id1.v == id2.v
    }
    match t2entries_duplicates(same_name, params) {
      Empty => ()
      More(pid, ..) =>
        @lib.CErrors::user_err(
          loc?=pid.loc,
          @lib.str("The type parameter ") +
          @lib.str(pid.v) +
          @lib.str(" occurs several times"),
        )
    }
    match def {
      CTydDef(_) =>
        if isrec {
          @lib.CErrors::user_err(
            loc?,
            @lib.str("The type abbreviation ") +
            @lib.str(id.v) +
            @lib.str(" cannot be recursive"),
          )
        }
      CTydAlg(cs) => {
        let same_name = (
          c1 : (@vernac.VernacFlags, @lib.CAst[String], @list.List[RawTypexpr]),
          c2 : (@vernac.VernacFlags, @lib.CAst[String], @list.List[RawTypexpr]),
        ) => c1.1.v == c2.1.v
        match t2entries_duplicates(same_name, cs) {
          Empty => ()
          More((_, cid, _), ..) =>
            @lib.CErrors::user_err(
              @lib.str("Multiple definitions of the constructor ") +
              @lib.str(cid.v),
            )
        }
        cs.each(c => t2entries_check_uppercase(c.1))
        cs.each(c => t2entries_check_existing_ctor(c.1))
      }
      CTydRec(ps) => {
        let same_name = (
          p1 : (String, Bool, RawTypexpr),
          p2 : (String, Bool, RawTypexpr),
        ) => p1.0 == p2.0
        match t2entries_duplicates(same_name, ps) {
          Empty => ()
          More((pid, _, _), ..) =>
            @lib.CErrors::user_err(
              @lib.str("Multiple definitions of the projection ") +
              @lib.str(pid),
            )
        }
      }
      CTydOpn => {
        if isrec {
          @lib.CErrors::user_err(
            loc?,
            @lib.str("The open type declaration ") +
            @lib.str(id.v) +
            @lib.str(" cannot be recursive"),
          )
        }
        if abstract_ {
          // Naive implementation allows to use and match on already
          // existing constructors but not declare new ones outside the
          // type's origin module. Not sure that's what we want so forbid it
          // for now.
          @lib.CErrors::user_err(
            loc?,
            @lib.str("Open types currently do not support #[abstract]."),
          )
        }
      }
    }
  }
  types.each(check)
  let self_ = if isrec {
    types.fold(init=@sorted_map.SortedMap::empty(), (accu, t) => {
      let (id, (params, _)) = t
      accu.insert(id.v, (@library.Lib::make_kn(id.v), params.length()))
    })
  } else {
    @sorted_map.SortedMap::empty()
  }
  let map = (t : (@lib.CAst[String], RawQuantTypedef)) => {
    let (id, def) = t
    let typdef : T2entriesTypdef = {
      typdef_local: local_,
      typdef_abstract: abstract_,
      typdef_expr: intern_typedef(self_, def),
    }
    (id.v, typdef)
  }
  let types = types.map(map)
  types.each(t => @library.Lib::add_leaf(t2entries_in_typ_def(t.0, t.1)))
}

///|
/// [register_primitive ?deprecation ?local lid t ml]
pub fn register_primitive(
  deprecation? : @lib.Deprecation,
  local_~ : Bool = false,
  lid : @vernac.Lident,
  t : RawTypexpr,
  ml : MlTacticName,
) -> Unit raise {
  t2entries_check_ltac_exists(lid)
  let t = intern_open_type(t)
  let registered = try {
    let _ = interp_primitive(ml)
    true
  } catch {
    _ => false
  }
  if !registered {
    @lib.CErrors::user_err(
      loc?=lid.loc,
      @lib.str("Unregistered primitive ") +
      @lib.quote(@lib.str(ml.mltac_plugin)) +
      @lib.spc() +
      @lib.quote(@lib.str(ml.mltac_tactic)),
    )
  }
  let e = GTacPrm(ml)
  let def : T2entriesTacdef = {
    tacdef_local: local_,
    tacdef_mutable: false,
    tacdef_expr: e,
    tacdef_type: t,
    tacdef_deprecation: deprecation,
  }
  @library.Lib::add_leaf(t2entries_in_tac_def(lid.v, def))
}

///|
fn t2entries_register_open(
  local_~ : Bool = false,
  qid : @library.Qualid,
  qdef : RawQuantTypedef,
) -> Unit raise {
  let (params, def) = qdef
  let kn = locate_type(qid) catch {
    e if t2entries_is_not_found(e) =>
      @lib.CErrors::user_err(
        loc?=qid.loc,
        @lib.str("Unbound type ") + @library.pr_qualid(qid),
      )
    e => raise e
  }
  let (tparams, t) = interp_type(kn)
  match t {
    GTydOpn => ()
    GTydAlg(_) | GTydRec(_) | GTydDef(_) =>
      @lib.CErrors::user_err(
        loc?=qid.loc,
        @lib.str("Type ") +
        @library.pr_qualid(qid) +
        @lib.str(" is not an open type"),
      )
  }
  if params.length() != tparams {
    error_nparams_mismatch(loc?=qid.loc, params.length(), tparams)
  }
  match def {
    CTydOpn => ()
    CTydAlg(def) => {
      let same_name = (
        c1 : (@vernac.VernacFlags, @lib.CAst[String], @list.List[RawTypexpr]),
        c2 : (@vernac.VernacFlags, @lib.CAst[String], @list.List[RawTypexpr]),
      ) => c1.1.v == c2.1.v
      match t2entries_duplicates(same_name, def) {
        Empty => ()
        More((_, id, _), ..) =>
          @lib.CErrors::user_err(
            @lib.str("Multiple definitions of the constructor ") +
            @lib.str(id.v),
          )
      }
      def.each(c => t2entries_check_existing_ctor(c.1))
      let intern_type = (t : RawTypexpr) => {
        let tpe = CTydDef(Some(t))
        let (_, ans) = intern_typedef(
          @sorted_map.SortedMap::empty(),
          (params, tpe),
        )
        match ans {
          GTydDef(Some(t)) => t
          _ => abort("Tac2entries.register_open: assertion failed")
        }
      }
      let map = (
        c : (@vernac.VernacFlags, @lib.CAst[String], @list.List[RawTypexpr]),
      ) => {
        let (atts, id, tpe) = c
        t2entries_check_uppercase(id)
        let warn = @vernac.Attributes::parse(@vernac.attr_user_warns, atts)
        let tpe = tpe.map(intern_type)
        { edata_warn: warn, edata_name: id.v, edata_args: tpe, }
      }
      let def = def.map(map)
      let def : T2entriesTypext = {
        typext_local: local_,
        typext_type: kn,
        typext_prms: tparams,
        typext_expr: def,
      }
      @library.Lib::add_leaf(t2entries_in_typ_ext(def))
    }
    CTydRec(_) | CTydDef(_) =>
      @lib.CErrors::user_err(
        loc?=qid.loc,
        @lib.str("Extensions only accept inductive constructors"),
      )
  }
}

///|
/// [register_type ?local ?abstract isrec types]
pub fn register_type(
  local_? : Bool,
  abstract_? : Bool,
  isrec : Bool,
  types : @list.List[(@library.Qualid, Bool, RawQuantTypedef)],
) -> Unit raise {
  match types {
    More((qid, true, def), tail=Empty) => {
      if isrec {
        @lib.CErrors::user_err(
          loc?=qid.loc,
          @lib.str("Extensions cannot be recursive."),
        )
      }
      if abstract_.unwrap_or(false) {
        @lib.CErrors::user_err(
          loc?=qid.loc,
          @lib.str("Extensions cannot be abstract."),
        )
      }
      t2entries_register_open(local_?, qid, def)
    }
    _ => {
      let map = (t : (@library.Qualid, Bool, RawQuantTypedef)) => {
        let (qid, redef, def) = t
        if redef {
          @lib.CErrors::user_err(
            loc?=qid.loc,
            @lib.str("Types can only be extended one by one"),
          )
        }
        (t2entries_qualid_to_ident(qid), def)
      }
      let types = types.map(map)
      t2entries_register_typedef(local_?, abstract_?, isrec, types)
    }
  }
}

///|
fn t2entries_load_import_type(
  i : Int32,
  obj : (@library.ObjectName, @kernel.KerName),
) -> Unit raise {
  let ((sp, _kn), orig) = obj
  let def = interp_type(orig)
  t2entries_push_typedef_contents(Until(i), sp, orig, def)
}

///|
fn t2entries_open_import_type(
  i : Int32,
  obj : (@library.ObjectName, @kernel.KerName),
) -> Unit raise {
  let ((sp, _kn), orig) = obj
  let def = interp_type(orig)
  t2entries_push_typedef_contents(Exactly(i), sp, orig, def)
}

///|
fn t2entries_cache_import_type(
  o : (@library.ObjectName, @kernel.KerName),
) -> Unit raise {
  t2entries_load_import_type(1, o)
}

///|
/// [inImportType]
let t2entries_in_import_type : (String, @kernel.KerName) -> @library.Obj = @library.declare_named_object({
    ..@library.default_object("TAC2-IMPORT-TYPE"),
    cache_function: t2entries_cache_import_type,
    load_function: t2entries_load_import_type,
    open_function: @library.filtered_open(t2entries_open_import_type),
    subst_function: (subst, kn) => @kernel.subst_kn(subst, kn),
    // NB don't bother supporting Local as it doesn't seem useful
    classify_function: _ => Substitute,
  },
)

///|
/// [import_type qid as_id]
pub fn import_type(qid : @library.Qualid, as_id : String) -> Unit raise {
  if @library.Lib::sections_are_opened() {
    // if you want to implement it take care that the "orig" type isn't
    // local to the section
    @lib.CErrors::user_err(
      @lib.str("Ltac2 Import Type not supported in sections."),
    )
  }
  let orig = locate_type(qid) catch {
    e if t2entries_is_not_found(e) =>
      @lib.CErrors::user_err(
        loc?=qid.loc,
        @lib.str("Unknown Ltac2 type ") +
        @library.pr_qualid(qid) +
        @lib.str("."),
      )
    e => raise e
  }
  let (params, _) = interp_type(orig)
  let alias_def = GTypRef(
    Other(orig),
    t2entries_list_init(params, i => GTypVar(i)),
  )
  @library.Lib::add_leaf(
    t2entries_in_typ_def(as_id, {
      typdef_local: false,
      typdef_abstract: false,
      typdef_expr: (params, GTydDef(Some(alias_def))),
    }),
  )
  @library.Lib::add_leaf(t2entries_in_import_type(as_id, orig))
}

// Parsing -------------------------------------------------------------------

///|
fn t2entries_perform_abbreviation(
  visibility : @library.Visibility,
  obj : (@library.ObjectName, AbbrevData),
) -> Unit raise {
  let ((sp, kn), abbr) = obj
  push_ltac(visibility, sp, TacAbbrev(kn))
  define_abbrev(kn, abbr)
}

///|
fn t2entries_load_abbreviation(
  i : Int32,
  obj : (@library.ObjectName, AbbrevData),
) -> Unit raise {
  t2entries_perform_abbreviation(Until(i), obj)
}

///|
fn t2entries_open_abbreviation(
  i : Int32,
  obj : (@library.ObjectName, AbbrevData),
) -> Unit raise {
  t2entries_perform_abbreviation(Exactly(i), obj)
}

///|
fn t2entries_cache_abbreviation(
  obj : (@library.ObjectName, AbbrevData),
) -> Unit raise {
  let ((sp, kn), abbr) = obj
  push_ltac(Until(1), sp, TacAbbrev(kn))
  define_abbrev(kn, abbr)
}

///|
fn t2entries_subst_abbreviation(
  subst : @kernel.Substitution,
  abbr : AbbrevData,
) -> AbbrevData {
  let ty2 = subst_type(subst, abbr.abbrev_ty)
  let body2 = subst_expr(subst, abbr.abbrev_body)
  if physical_equal(ty2, abbr.abbrev_ty) &&
    physical_equal(body2, abbr.abbrev_body) {
    abbr
  } else {
    { ..abbr, abbrev_body: body2, abbrev_ty: ty2, }
  }
}

///|
/// [inTac2Abbreviation]
let t2entries_in_tac2_abbreviation : (String, AbbrevData) -> @library.Obj = @library.declare_named_object({
    ..@library.default_object("TAC2-ABBREVIATION"),
    cache_function: t2entries_cache_abbreviation,
    load_function: t2entries_load_abbreviation,
    open_function: @library.filtered_open(
      cat=ltac2_notation_cat,
      t2entries_open_abbreviation,
    ),
    subst_function: t2entries_subst_abbreviation,
    classify_function: _ => Substitute,
  },
)

///|
/// [('scope, 'body) notation_interpretation_data]
pub enum NotationInterpretationData[S, B] {
  Abbreviation(String, @lib.Deprecation?, B)
  Synext(NotationInterpretation[S, B])
}

///|
/// [pr_register_abbreviation id body]
pub fn pr_register_abbreviation(
  id : @lib.CAst[String],
  body : RawTacexpr,
) -> @lib.Pp raise {
  @lib.str(id.v) +
  @lib.hov(
    2,
    @lib.str(":= ") +
    pr_rawexpr_gen(E5, avoid=@sorted_set.SortedSet::empty(), body),
  )
}

///|
/// [register_abbreviation atts id body]
pub fn[S, B] register_abbreviation(
  atts : @vernac.VernacFlags,
  id : @lib.CAst[String],
  body : B,
) -> NotationInterpretationData[S?, B] raise {
  let deprecation = @vernac.Attributes::parse(@vernac.attr_deprecation, atts)
  t2entries_check_lowercase(id)
  Abbreviation(id.v, deprecation, body)
}

///|
/// [warn_deprecated_notation_for_abbreviation]
let t2entries_warn_deprecated_notation_for_abbreviation : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="ltac2-notation-for-abbreviation",
  category=@lib.Deprecation::get_generic_cat("9.2"),
  _ => {
    @lib.strbrk(
      "Use of \"Ltac2 Notation\" keyword for abbreviations is deprecated, use \"Ltac2 Abbreviation\" instead.",
    )
  },
)

///|
fn t2entries_is_abbrev_target(target : NotationTarget) -> Bool {
  target.target_entry is None &&
  target.target_level is None &&
  target.target_scope is None
}

///|
/// [Tac2entries.register_notation atts tkn target body]
pub fn[B] entries_register_notation(
  atts : @vernac.VernacFlags,
  tkn : @list.List[Sexpr],
  target : NotationTarget,
  body : B,
) -> NotationInterpretationData[@library.Qualid?, B] raise {
  match (tkn, t2entries_is_abbrev_target(target)) {
    (More(SexprRec(_, { loc, v: Some(id), }, Empty), tail=Empty), true) => {
      t2entries_warn_deprecated_notation_for_abbreviation.warn(())
      let id = if @library.qualid_is_ident(id) {
        @library.qualid_basename(id)
      } else {
        @lib.CErrors::user_err(loc?=id.loc, @lib.str("Must be an identifier."))
      }
      register_abbreviation(atts, @lib.CAst::make(loc?, id), body)
    }
    _ => {
      let data = register_notation(atts, tkn, target, body)
      Synext(data)
    }
  }
}

///|
/// [register_notation_interpretation data]
pub fn entries_register_notation_interpretation(
  data : NotationInterpretationData[@library.Qualid?, RawTacexpr],
) -> Unit raise {
  match data {
    Abbreviation(id, deprecation, body) => {
      let abbr = intern_abbrev(deprecation, body)
      @library.Lib::add_leaf(t2entries_in_tac2_abbreviation(id, abbr))
    }
    Synext(data) => {
      let data = intern_notation_interpretation(
        (ids, body) => intern_notation_data(ids, body),
        data,
      )
      register_notation_interpretation(data)
    }
  }
}

// Redefinition --------------------------------------------------------------

///|
/// [redefinition]
priv struct T2entriesRedefinition {
  redef_local : @library.Locality
  redef_kn : @kernel.KerName
  redef_body : GlbTacexpr
  redef_old : String?
}

///|
fn t2entries_perform_redefinition(
  obj : (@library.ObjectPrefix, T2entriesRedefinition),
) -> Unit raise {
  let (prefix, redef) = obj
  let kn = redef.redef_kn
  let data = interp_global(kn)
  let body = match redef.redef_old {
    None => redef.redef_body
    Some(id) =>
      // Rebind the old value with a let-binding
      GTacLet(
        false,
        @list.List([(@kernel.Name::Name(id), data.gdata_expr)]),
        redef.redef_body,
      )
  }
  let history = if redef.redef_old is Some(_) {
    data.gdata_mutation_history
  } else {
    @list.List([])
  }
  let data = {
    ..data,
    gdata_expr: body,
    gdata_mutation_history: history.prepend(prefix.obj_mp),
  }
  define_global(kn, data)
}

///|
fn t2entries_load_redefinition(
  _i : Int32,
  o : (@library.ObjectPrefix, T2entriesRedefinition),
) -> Unit raise {
  match o.1.redef_local {
    Local => abort("Tac2entries.load_redefinition: assertion failed")
    Export => ()
    SuperGlobal => t2entries_perform_redefinition(o)
  }
}

///|
fn t2entries_open_redefinition(
  o : (@library.ObjectPrefix, T2entriesRedefinition),
) -> Unit raise {
  match o.1.redef_local {
    Local => abort("Tac2entries.open_redefinition: assertion failed")
    Export => t2entries_perform_redefinition(o)
    SuperGlobal => ()
  }
}

///|
fn t2entries_subst_redefinition(
  subst : @kernel.Substitution,
  redef : T2entriesRedefinition,
) -> T2entriesRedefinition {
  let kn = @kernel.subst_kn(subst, redef.redef_kn)
  let body = subst_expr(subst, redef.redef_body)
  if physical_equal(kn, redef.redef_kn) &&
    physical_equal(body, redef.redef_body) {
    redef
  } else {
    {
      redef_local: redef.redef_local,
      redef_kn: kn,
      redef_body: body,
      redef_old: redef.redef_old,
    }
  }
}

///|
fn t2entries_classify_redefinition(
  o : T2entriesRedefinition,
) -> @library.Substitutivity {
  match o.redef_local {
    Local => Dispose
    Export | SuperGlobal => Substitute
  }
}

///|
/// [inTac2Redefinition]
let t2entries_in_tac2_redefinition : (T2entriesRedefinition) -> @library.Obj = @library.declare_named_object_gen({
    ..@library.default_object("TAC2-REDEFINITION"),
    cache_function: t2entries_perform_redefinition,
    load_function: t2entries_load_redefinition,
    open_function: @library.simple_open(t2entries_open_redefinition),
    subst_function: t2entries_subst_redefinition,
    classify_function: t2entries_classify_redefinition,
  },
)

///|
fn t2entries_register_redefinition(
  local_~ : @library.Locality?,
  qid : @library.Qualid,
  old : @vernac.Lident?,
  e : RawTacexpr,
) -> Unit raise {
  let eloc = e.loc
  let local_ : @library.Locality = match local_ {
    None => if @library.Lib::sections_are_opened() { Local } else { Export }
    Some(local_) => {
      @library.check_locality_nodischarge(Local)
      local_
    }
  }
  let kn = locate_ltac(qid) catch {
    e if t2entries_is_not_found(e) =>
      @lib.CErrors::user_err(
        loc?=qid.loc,
        @lib.str("Unknown tactic ") + @library.pr_qualid(qid),
      )
    e => raise e
  }
  let kn = match kn {
    TacConstant(kn) => kn
    TacAbbrev(_) =>
      @lib.CErrors::user_err(
        loc?=qid.loc,
        @lib.str("Cannot redefine syntactic abbreviations"),
      )
  }
  let data = interp_global(kn)
  if !data.gdata_mutable {
    @lib.CErrors::user_err(
      loc?=qid.loc,
      @lib.str("The tactic ") +
      @library.pr_qualid(qid) +
      @lib.str(" is not declared as mutable"),
    )
  }
  let ctx = match old {
    None => @list.List([])
    Some(id) => @list.List([(id.v, data.gdata_type)])
  }
  let (e, t) = intern(strict=true, @engine.empty_binders, ctx, e)
  t2entries_check_value(loc?=eloc, e)
  if !check_subtype(t, data.gdata_type) {
    let name = int_name()
    // OCaml evaluates the operands of [++] right to left: the variables of
    // the expected type are named first
    let expected = pr_glbtype(name, data.gdata_type.1)
    let actual = pr_glbtype(name, t.1)
    @lib.CErrors::user_err(
      loc?=qid.loc,
      @lib.str("Type ") + actual + @lib.str(" is not a subtype of ") + expected,
    )
  }
  let old = old.map(id => id.v)
  let def : T2entriesRedefinition = {
    redef_local: local_,
    redef_kn: kn,
    redef_body: e,
    redef_old: old,
  }
  @library.Lib::add_leaf(t2entries_in_tac2_redefinition(def))
}

///|
/// [perform_eval ~pstate e]
pub fn perform_eval(
  pstate~ : @vernac.DeclareProof?,
  e : RawTacexpr,
) -> Unit raise {
  let env = @library.Global::env()
  let proof = match pstate {
    None => {
      let sigma = @engine.EvarMap::from_env(env)
      let name = "ltac2"
      @proofs.Proof::start(
        name~,
        poly=@engine.PolyFlags::default(),
        sigma,
        @list.List([]),
      )
    }
    Some(pstate) => pstate.get()
  }
  let sigma = proof.data().sigma
  let (e, ty) = intern(
    strict=false,
    sigma.universe_binders(),
    @list.List([]),
    e,
  )
  let v = interp(empty_environment, e)
  let (proof, _, ans) = @proofs.Proof::run_tactic(
    @library.Global::env(),
    v,
    proof,
  )
  let sigma = proof.data().sigma
  let name = int_name()
  @lib.Feedback::msg_notice(
    @lib.str("- : ") +
    pr_glbtype(name, ty.1) +
    @lib.spc() +
    @lib.str("=") +
    @lib.spc() +
    pr_valexpr(env, sigma, ans, ty.1),
  )
}

// Toplevel entries ----------------------------------------------------------

///|
/// [warn_modtype]
let t2entries_warn_modtype : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="ltac2-in-modtype",
  category=@lib.CoreCategories::ltac2(),
  default=AsError,
  what => {
    @lib.strbrk("Ltac2 ") +
    @lib.str(what) +
    @lib.strbrk(
      " should not be defined inside module types: functor application to arguments of this module type will be unchecked",
    )
  },
)

///|
fn t2entries_check_modtype(what : String) -> Unit raise {
  if @library.Lib::is_modtype() {
    t2entries_warn_modtype.warn(what)
  }
}

///|
/// [abstract_att]
fn t2entries_abstract_att() -> @vernac.Attribute[Bool?] {
  @vernac.bool_attribute(name="abstract")
}

///|
/// [register_struct atts str]
pub fn register_struct(atts : @vernac.VernacFlags, str : Strexpr) -> Unit raise {
  match str {
    StrVal(mut_, isrec, e) => {
      t2entries_check_modtype("definitions")
      let (deprecation, local_) = @vernac.Attributes::parse(
        @vernac.Attributes::combine(
          @vernac.attr_deprecation, @vernac.attr_locality,
        ),
        atts,
      )
      register_ltac(deprecation?, local_?, mut_~, isrec, e)
    }
    StrTyp(isrec, t) => {
      t2entries_check_modtype("types")
      let (local_, abstract_) = @vernac.Attributes::parse(
        @vernac.Attributes::combine(
          @vernac.attr_locality,
          t2entries_abstract_att(),
        ),
        atts,
      )
      register_type(local_?, abstract_?, isrec, t)
    }
    StrPrm(id, t, ml) => {
      t2entries_check_modtype("externals")
      let (deprecation, local_) = @vernac.Attributes::parse(
        @vernac.Attributes::combine(
          @vernac.attr_deprecation, @vernac.attr_locality,
        ),
        atts,
      )
      register_primitive(deprecation?, local_?, id, t, ml)
    }
    StrMut(qid, old, e) => {
      let local_ = @vernac.Attributes::parse(
        @vernac.attr_explicit_hint_locality, atts,
      )
      t2entries_register_redefinition(local_~, qid, old, e)
    }
  }
}
