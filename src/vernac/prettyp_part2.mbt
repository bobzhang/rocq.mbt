// Port of vernac/prettyp.ml (+ prettyp.mli), part 2: locatable objects,
// [print_name] (command [Print]), [print_notation] ([Print Notation]),
// [print_about] ([About]), [inspect], the printers of coercions, canonical
// projections and type classes, and [Locate]. See prettyp.mbt for the
// deviations common to both parts.
//
// Deviations specific to this part:
// - [Prettyp.inspect] is [Prettyp::inspect] (empty namespace enum): a
//   package-level [inspect] would shadow the builtin [inspect] in tests.
// - ['a locatable_info] is [LocatableInfo[A]]. The existential types
//   [Other : 'a * 'a locatable_info -> logical_name] and [locatable] are
//   erased: [PprOther] closes the object over the printers of its info, and
//   the table [locatable_map] holds [PprLocatable] records closing the
//   [LocatableInfo[A]] over the erasure. [String.Map] folds over this table
//   visit the names in OCaml's [String.compare] order.
// - [logical_name] is the private enum [PprLogicalName] (constructors
//   prefixed by [Ln]); [locatable_kind] is [PprLocatableKind].
// - The exception [PrintNotationNotFound] is a (package-private) suberror;
//   its printer is registered in [fn init]. [Nametab.CustomEntries.pr] in
//   that printer cannot raise: an entry unknown to the name table (impossible
//   for an entry interned by [print_notation]) prints as its kernel name.
// - [Coercionops.install_path_printer] takes a non-raising printer: an error
//   of [print_path] there (impossible for declared coercions) aborts.

///|
/// [type 'a locatable_info]: generic data structure representing locatable
/// objects.
pub(all) struct LocatableInfo[A] {
  /// Locate the most precise object with the provided name if any.
  locate : (@library.Qualid) -> A? raise
  /// Locate all objects whose name is a suffix of the provided name
  locate_all : (@library.Qualid) -> @list.List[A] raise
  /// Return the shortest name in the current context
  shortest_qualid : (A) -> @library.Qualid raise
  /// Data as printed by the Locate command
  name : (A) -> @lib.Pp raise
  /// Data as printed by the Print command
  print : (A) -> @lib.Pp raise
  /// Data as printed by the About command
  about : (A) -> @lib.Pp raise
}

///|
/// An object of [Other (obj, info)], closed over the printers of [info].
priv struct PprOther {
  name : () -> @lib.Pp raise
  print : () -> @lib.Pp raise
  about : () -> @lib.Pp raise
  shortest_qualid : () -> @library.Qualid raise
}

///|
fn[A] ppr_other(obj : A, info : LocatableInfo[A]) -> PprOther {
  {
    name: () => (info.name)(obj),
    print: () => (info.print)(obj),
    about: () => (info.about)(obj),
    shortest_qualid: () => (info.shortest_qualid)(obj),
  }
}

///|
/// [type locatable = Locatable : 'a locatable_info -> locatable]
priv struct PprLocatable {
  locate : (@library.Qualid) -> PprOther? raise
  locate_all : (@library.Qualid) -> @list.List[PprOther] raise
}

///|
/// [type logical_name]
priv enum PprLogicalName {
  LnTerm(@kernel.GlobRef)
  LnDir(@library.GlobDirRef)
  LnAbbreviation(@kernel.KerName)
  LnModule(@kernel.ModPath)
  LnModuleType(@kernel.ModPath)
  LnOther(PprOther)
}

///|
/// [locatable_map]: generic table for objects that are accessible through a
/// name.
let ppr_locatable_map : Map[String, PprLocatable] = Map([])

///|
/// The names of [locatable_map] in [String.compare] order.
fn ppr_locatable_names() -> Array[String] {
  let names = ppr_locatable_map.keys().to_array()
  names.sort_by((a, b) => @clib.CString::compare(a, b))
  names
}

///|
/// [Prettyp.register_locatable name f]: define a new type of locatable
/// objects that can be reached via the corresponding generic vernacular
/// commands. The string should be a unique name describing the kind of
/// objects considered and that is added as a grammar command prefix for
/// vernacular commands Locate.
pub fn[A] register_locatable(name : String, f : LocatableInfo[A]) -> Unit {
  ppr_locatable_map.set(name, {
    locate: qid => (f.locate)(qid).map(obj => ppr_other(obj, f)),
    locate_all: qid => (f.locate_all)(qid).map(obj => ppr_other(obj, f)),
  })
}

///|
/// [lookup e] catching [Not_found] (looking through located errors).
fn[A] ppr_try_not_found(f : () -> A raise) -> A? raise {
  Some(f()) catch {
    e if @lib.Loc::strip(e) is @library.NotFound => None
    e => raise e
  }
}

///|
fn ppr_locate_any_name(qid : @library.Qualid) -> Array[PprLogicalName] raise {
  // If we find the qid in the ExtRef nametab we just print that. Otherwise
  // there is no reason to prefer eg Module over Ltac or vice versa so print
  // all.
  let base : Array[PprLogicalName] = match
    ppr_try_not_found(() => @library.Nametab::locate_extended(qid)) {
    Some(TrueGlobal(r)) => [LnTerm(r)]
    Some(Abbrev(abr)) => [LnAbbreviation(abr)]
    None => []
  }
  if !base.is_empty() {
    base
  } else {
    // right to left, as OCaml evaluates [l1 @ l2 @ ...]
    let mut others : @list.List[PprLogicalName] = @list.List([])
    for s in ppr_locatable_names() {
      let info = ppr_locatable_map.get(s).unwrap()
      match (info.locate)(qid) {
        None => ()
        Some(ans) => others = others.prepend(LnOther(ans))
      }
    }
    let modtypes : Array[PprLogicalName] = match
      ppr_try_not_found(() => @library.Nametab::locate_modtype(qid)) {
      Some(mp) => [LnModuleType(mp)]
      None => []
    }
    let modules : Array[PprLogicalName] = match
      ppr_try_not_found(() => @library.Nametab::locate_module(qid)) {
      Some(mp) => [LnModule(mp)]
      None => []
    }
    let dirs : Array[PprLogicalName] = match
      ppr_try_not_found(() => @library.Nametab::locate_dir(qid)) {
      Some(d) => [LnDir(d)]
      None => []
    }
    dirs + modules + modtypes + others.to_array()
  }
}

///|
fn ppr_canonical_info(_env : @kernel.Env, r : @kernel.GlobRef) -> @lib.Pp raise {
  let cref = r.canonize()
  if r.user_equal(cref) {
    @lib.mt()
  } else {
    match ppr_try_not_found(() => @library.Nametab::path_of_global(cref)) {
      Some(path) =>
        @lib.spc() +
        @lib.str("(syntactically equal to") +
        @lib.spc() +
        @library.pr_path(path) +
        @lib.str(")")
      None => @lib.spc() + @lib.str("(missing canonical, bug?)")
    }
  }
}

///|
fn ppr_loc_info(gr : @library.ExtendedGlobalReference) -> @lib.Pp {
  match @library.Nametab::cci_src_loc(gr) {
    None => @lib.mt()
    Some(loc) =>
      @lib.cut() +
      @lib.hov(0, @lib.str("Declared in") + @lib.spc() + loc.pr_use_dp())
  }
}

///|
fn ppr_pr_dir(dir : @library.GlobDirRef) -> @lib.Pp {
  let (s, mp) = match dir {
    DirOpenModule(mp) => ("Open Module", mp.print())
    DirOpenModtype(mp) => ("Open Module Type", mp.print())
    DirOpenSection(dir) => ("Open Section", @library.pr_path(dir))
  }
  @lib.str(s) + @lib.spc() + mp
}

///|
fn ppr_pr_located_qualid(
  env : @kernel.Env,
  ln : PprLogicalName,
) -> @lib.Pp raise {
  match ln {
    LnTerm(r) => {
      let ref_str = match r {
        ConstRef(_) => "Constant"
        IndRef(_) => "Inductive"
        ConstructRef(_) => "Constructor"
        VarRef(_) => "Variable"
      }
      let extra = ppr_canonical_info(env, r)
      @lib.v(
        0,
        @lib.hov(
          0,
          @lib.str(ref_str) +
          @lib.spc() +
          @library.pr_path(@library.Nametab::path_of_global(r)) +
          extra,
        ),
      )
    }
    LnAbbreviation(kn) =>
      @lib.str("Abbreviation") +
      @lib.spc() +
      @library.pr_path(@library.Nametab::path_of_abbreviation(kn))
    LnDir(dir) => ppr_pr_dir(dir)
    LnModule(mp) =>
      @lib.str("Module") +
      @lib.spc() +
      @library.pr_path(@library.Nametab::path_of_module(mp))
    LnModuleType(mp) =>
      @lib.str("Module Type") +
      @lib.spc() +
      @library.pr_path(@library.Nametab::path_of_modtype(mp))
    LnOther(obj) => (obj.name)()
  }
}

///|
fn ppr_maybe_error_reject_univ_decl(
  na : PprLogicalName,
  udecl : @engine.UnivNameList?,
) -> Unit raise {
  match (na, udecl) {
    (_, None) | (LnTerm(ConstRef(_) | IndRef(_) | ConstructRef(_)), Some(_)) =>
      ()
    (
      LnTerm(VarRef(_))
      | LnAbbreviation(_)
      | LnDir(_)
      | LnModule(_)
      | LnModuleType(_)
      | LnOther(_),
      Some(_),
    ) =>
      // TODO Print na somehow
      @lib.user_err(@lib.str("This object does not support universe names."))
  }
}

///|
fn ppr_print_any_name(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  na : PprLogicalName,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  ppr_maybe_error_reject_univ_decl(na, udecl)
  match na {
    LnTerm(gref) => ppr_print_global_reference(access, env, sigma, gref, udecl)
    LnAbbreviation(kn) => print_abbreviation(access, env, sigma, kn)
    LnModule(mp) => print_module(with_body=true, mp)
    LnDir(d) => {
      let pctx = ppr_print_dir_context_typ(env, sigma, d)
      @lib.v(0, @lib.hov(0, ppr_pr_dir(d)) + @lib.spc() + pctx)
    }
    LnModuleType(mp) => print_modtype(mp)
    LnOther(obj) => (obj.print)()
  }
}

///|
fn ppr_print_notation_interpretation(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ntn : @interp.Notation,
  df : String,
  sc : @interp.NotationWithOptionalScope?,
  c : (@list.List[(String, @interp.NotationVarType)], @interp.NotationConstr),
) -> @lib.Pp raise {
  let filter : @interp.NotationQueryPatternGen[@library.Qualid] = {
    notation_entry_pattern: @list.List([ntn.ntn_entry]),
    interp_rule_key_pattern: Some(Inl(ntn.ntn_key)),
    use_pattern: OnlyPrinting,
    scope_pattern: sc,
    interpretation_pattern: Some(c),
  }
  VernacstateSystem::protect(
    _ => {
      @interp.toggle_notations(
        on=false,
        all=false,
        verbose=false,
        g => @printing.pr_glob_constr_env(env, sigma, g),
        filter,
      )
      @lib.hov(
        0,
        @lib.str("Notation") +
        @lib.spc() +
        @interp.pr_notation_info(
          g => @printing.pr_glob_constr_env(env, sigma, g),
          df,
          c.1,
        ),
      )
    },
    (),
  )
}

///|
/// [Prettyp.print_name access env sigma na udecl]: the output of the
/// command [Print na].
pub fn print_name(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  na : @interp.OrByNotation[@library.Qualid],
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  match na.v {
    ByNotation((ntn, sc)) => {
      let (ntn, df, sc, c, r) = @interp.interp_notation_as_global_reference_expanded(
        loc?=na.loc,
        head=false,
        _ => true,
        ntn,
        sc,
      )
      let pr = ppr_print_any_name(access, env, sigma, LnTerm(r), udecl)
      ppr_print_notation_interpretation(env, sigma, ntn, df, Some(sc), c) +
      @lib.fnl() +
      @lib.fnl() +
      pr
    }
    AN(r) =>
      match ppr_locate_any_name(r) {
        [] =>
          // A goal variable which is not a section variable?
          try {
            if !@library.qualid_is_ident(r) {
              raise @library.NotFound
            }
            ppr_print_named_decl(env, sigma, true, @library.qualid_basename(r))
          } catch {
            e if @lib.Loc::strip(e) is @library.NotFound =>
              @lib.user_err(
                loc?=r.loc,
                @library.pr_qualid(r) +
                @lib.spc() +
                @lib.str("not a defined object."),
              )
            e => raise e
          }
        objs =>
          pmod_prlist_with_sep(
            () => @lib.fnl() + @lib.fnl(),
            o => ppr_print_any_name(access, env, sigma, o, udecl),
            @list.List(objs),
          )
      }
  }
}

// ---------------------------------------------------------------------------
// Command [Print Notation]

///|
fn ppr_print_notation_grammar(
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  ntn : @interp.Notation,
) -> @lib.Pp raise {
  let ng = match @parsing.grammar_of_notation(ntn) {
    More(ng, ..) => ng
    Empty => raise Failure("hd")
  }
  let assoc = ng.notgram_assoc
  let prdf = () => @lib.str("no associativity")
  @lib.pr_opt_no_spc_default(
    prdf,
    (a : @gramlib.GAssoc) => @lib.str(a.pr()),
    assoc,
  )
}

///|
/// [exception PrintNotationNotFound of Constrexpr.notation_entry * string]
priv suberror PrintNotationNotFound {
  PrintNotationNotFound(@interp.NotationEntry, String)
}

///|
fn ppr_pr_custom_entry(kn : @library.CustomName) -> @lib.Pp {
  @library.custom_entries.pr(kn) catch {
    _ => kn.print()
  }
}

///|
fn init_prettyp_part2() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      PrintNotationNotFound(entry, ntn_str) => {
        let entry_string = match entry {
          InConstrEntry => @lib.str(".")
          InCustomEntry(e) =>
            @lib.str(" in ") + ppr_pr_custom_entry(e) + @lib.str(" entry.")
        }
        Some(
          @lib.str("\"") +
          @lib.str(ntn_str) +
          @lib.str("\"") +
          @lib.spc() +
          @lib.str("cannot be interpreted as a known notation") +
          entry_string +
          @lib.spc() +
          @lib.strbrk(
            "Make sure that symbols are surrounded by spaces and that holes are explicitly denoted by \"_\".",
          ),
        )
      }
      _ => None
    }
  })
  @pretyping.install_path_printer(x => {
    ppr_print_path(x) catch {
      e =>
        abort(
          "Prettyp.print_path: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)),
        )
    }
  })
}

///|
fn[A] ppr_error_print_notation_not_found(
  e : @interp.NotationEntry,
  s : String,
) -> A raise PrintNotationNotFound {
  raise PrintNotationNotFound(e, s)
}

///|
/// [Prettyp.print_notation env sigma entry raw_ntn]: the output of [Print
/// Notation].
pub fn print_notation(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  entry : @interp.NotationEntryGen[@library.Qualid],
  raw_ntn : String,
) -> @lib.Pp raise {
  // make sure entry exists
  let entry = intern_notation_entry(entry)
  // convert notation string to key. eg. "x + y" to "_ + _"
  let interp_ntn = @interp.interpret_notation_string(raw_ntn)
  let ntn = @interp.mk_ntn(entry, interp_ntn)
  try {
    let lvl = @interp.level_of_notation(ntn)
    let args = @parsing.non_terminals_of_notation(ntn)
    let pplvl = pr_level(lvl, args)
    let pgram = ppr_print_notation_grammar(env, sigma, ntn)
    @lib.str("Notation \"") +
    @lib.str(interp_ntn) +
    @lib.str("\"") +
    @lib.spc() +
    pplvl +
    @lib.pr_comma() +
    pgram +
    @lib.str(".")
  } catch {
    e if @lib.Loc::strip(e) is @library.NotFound =>
      ppr_error_print_notation_not_found(entry, raw_ntn)
    e => raise e
  }
}

// ---------------------------------------------------------------------------
// Command [About]

///|
fn ppr_print_about_global_reference(
  env : @kernel.Env,
  r : @kernel.GlobRef,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  // right to left, as OCaml evaluates [a :: b :: l1 @ l2 @ ...]
  let pli = ppr_loc_info(TrueGlobal(r))
  let pexp = @lib.hov(
      0,
      @lib.str("Expands to: ") + ppr_pr_located_qualid(env, LnTerm(r)),
    ) +
    pli
  let pbidi = ppr_print_bidi_hints(env, r)
  let popac = ppr_print_opacity(env, r)
  let pred = ppr_print_reduction_behaviour(r)
  let pinfos = ppr_print_name_infos(env, r)
  let psquash = ppr_print_squash(env, r, udecl)
  let ppoly = ppr_print_polymorphism(env, r)
  let pref = ppr_print_ref(env, false, r, udecl)
  ppr_pr_infos_list(
    ppr_concat([
      [pref, ppr_blankline(), ppoly],
      psquash,
      pinfos,
      pred,
      popac,
      pbidi,
      [pexp],
    ]),
  )
}

///|
fn ppr_print_abbreviation_argument_scopes(
  kn : @kernel.KerName,
) -> @lib.Pp raise {
  let (vars, _) = @interp.Abbreviation::find_interp(kn)
  let scoped = vars.filter_map(x => {
    let (id, typ) = x
    match typ {
      NtnTypeVar(((_, Empty), _), _) => None
      NtnTypeVar(((_, l), _), _) => Some((id, l))
      NtnTypeVarList(_) | NtnTypeVarTuple(_) => None
    }
  })
  if scoped.is_empty() {
    @lib.mt()
  } else {
    @lib.fnl() +
    @lib.hov(
      0,
      @lib.str("Arguments are in scopes:") +
      @lib.spc() +
      @lib.prlist_with_sep(
        @lib.pr_comma,
        x => {
          let (id, scs) = x
          @lib.str(id) + @lib.prlist(@interp.pr_scope_delimiter, scs)
        },
        scoped,
      ),
    )
  }
}

///|
fn ppr_print_about_abbreviation(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  kn : @kernel.KerName,
) -> @lib.Pp raise {
  let (vars, c) = ppr_glob_constr_of_abbreviation(kn)
  let pp = match c.get() {
    // TODO: don't drop universes?
    GRef(gref, _udecl) => [ppr_print_about_global_reference(env, gref, None)]
    _ => []
  }
  let pskip = ppr_with_line_skip(pp)
  let pli = ppr_loc_info(Abbrev(kn))
  let pexp = @lib.hov(
    0,
    @lib.str("Expands to: ") + ppr_pr_located_qualid(env, LnAbbreviation(kn)),
  )
  let pscopes = ppr_print_abbreviation_argument_scopes(kn)
  let pbody = ppr_print_abbreviation_body(env, kn, (vars, c))
  pbody + pscopes + @lib.fnl() + pexp + pli + pskip
}

///|
fn ppr_print_about_any(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  k : PprLogicalName,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  ppr_maybe_error_reject_univ_decl(k, udecl)
  match k {
    LnTerm(r) => {
      @interp.add_glob(loc?, r)
      ppr_print_about_global_reference(env, r, udecl)
    }
    LnAbbreviation(kn) =>
      @lib.v(0, ppr_print_about_abbreviation(env, sigma, kn))
    LnDir(_) | LnModule(_) | LnModuleType(_) =>
      @lib.hov(0, ppr_pr_located_qualid(env, k))
    LnOther(obj) => @lib.hov(0, (obj.about)())
  }
}

///|
/// [Prettyp.print_about env sigma na udecl]: the output of the command
/// [About na].
pub fn print_about(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  na : @interp.OrByNotation[@library.Qualid],
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  let loc = na.loc
  match na.v {
    ByNotation((ntn, sc)) => {
      let (ntn, df, sc, c, r) = @interp.interp_notation_as_global_reference_expanded(
        loc?,
        head=false,
        _ => true,
        ntn,
        sc,
      )
      let pr = ppr_print_about_any(loc?, env, sigma, LnTerm(r), udecl)
      ppr_print_notation_interpretation(env, sigma, ntn, df, Some(sc), c) +
      @lib.fnl() +
      @lib.fnl() +
      pr
    }
    AN(r) =>
      match ppr_locate_any_name(r) {
        [] =>
          @library.pr_qualid(r) + @lib.spc() + @lib.str("not a defined object.")
        objs =>
          pmod_prlist_with_sep(
            () => @lib.fnl() + @lib.fnl(),
            o => ppr_print_about_any(loc?, env, sigma, o, udecl),
            @list.List(objs),
          )
      }
  }
}

///|
/// Namespace for the functions of [Prettyp] whose names clash with MoonBit
/// builtins ([inspect]).
pub enum Prettyp {}

///|
/// [Prettyp.inspect env sigma depth]: command [Inspect], for debug.
/// Namespaced because a package-level [inspect] would shadow the builtin
/// [inspect] in the tests of the package.
pub fn Prettyp::inspect(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  depth : Int32,
) -> @lib.Pp raise {
  print_context(
    env,
    sigma,
    with_values=None,
    Some(depth),
    @library.Lib::contents(),
  )
}

// ---------------------------------------------------------------------------
// Pretty-printing functions coming from classops.ml

///|
fn ppr_print_coercion_value(v : @pretyping.CoeInfoTyp) -> @lib.Pp raise {
  @printing.pr_global(v.coe_value)
}

///|
fn ppr_print_path(
  x : ((@pretyping.ClTyp, @pretyping.ClTyp), @list.List[@pretyping.CoeInfoTyp]),
) -> @lib.Pp raise {
  let ((i, j), p) = x
  let pj = @pretyping.pr_class(j)
  let pi = @pretyping.pr_class(i)
  @lib.hov(
    2,
    @lib.str("[") +
    @lib.hov(
      0,
      pmod_prlist_with_sep(@lib.pr_semicolon, ppr_print_coercion_value, p),
    ) +
    @lib.str("] : "),
  ) +
  pi +
  @lib.str(" >-> ") +
  pj +
  @lib.str(if @pretyping.path_is_reversible(p) { " (reversible)" } else { "" })
}

///|
/// [Prettyp.print_graph ()]: command [Print Graph].
pub fn print_graph() -> @lib.Pp raise {
  pmod_prlist_with_sep(@lib.fnl, ppr_print_path, @pretyping.inheritance_graph())
}

///|
/// [Prettyp.print_classes ()]: command [Print Classes].
pub fn print_classes() -> @lib.Pp raise {
  let pps = []
  for c in @pretyping.classes() {
    pps.push(@pretyping.pr_class(c))
  }
  @lib.pr_sequence(x => x, @list.List(pps))
}

///|
/// [Prettyp.print_coercions ()]: command [Print Coercions].
pub fn print_coercions() -> @lib.Pp raise {
  let pps = []
  for c in @pretyping.coercions() {
    pps.push(ppr_print_coercion_value(c))
  }
  @lib.pr_sequence(x => x, @list.List(pps))
}

///|
/// [Prettyp.print_coercion_paths cls clt]: command [Print Coercion Paths].
pub fn print_coercion_paths(
  cls : @pretyping.ClTyp,
  clt : @pretyping.ClTyp,
) -> @lib.Pp raise {
  let p = match @pretyping.lookup_path_between_class((cls, clt)) {
    Some(p) => p
    None => {
      let pt = @pretyping.pr_class(clt)
      let ps = @pretyping.pr_class(cls)
      @lib.user_err(
        @lib.str("No path between ") +
        ps +
        @lib.str(" and ") +
        pt +
        @lib.str("."),
      )
    }
  }
  ppr_print_path(((cls, clt), p))
}

///|
/// [Prettyp.print_canonical_projections env sigma grefs]: command [Print
/// Canonical Projections].
pub fn print_canonical_projections(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  grefs : @list.List[@kernel.GlobRef],
) -> @lib.Pp raise {
  let match_proj_gref = (e : @pretyping.CSTableEntry, gr : @kernel.GlobRef) => {
    e.projection == gr ||
    (match e.value {
      Const_cs(y) => y == gr
      Proj_cs(p) =>
        @kernel.GlobRef::ConstRef(env.projection_repr_constant(p)) == gr
      _ => false
    }) ||
    e.solution == gr
  }
  let projs = @pretyping.CSTable::entries().filter(p => {
    grefs.all(gr => match_proj_gref(p, gr))
  })
  pmod_prlist_with_sep(
    @lib.fnl,
    (e : @pretyping.CSTableEntry) => {
      let psol = @printing.pr_global(e.solution)
      let pproj = @printing.pr_global(e.projection)
      e.value.print() +
      @lib.str(" <- ") +
      pproj +
      @lib.str(" ( ") +
      psol +
      @lib.str(" )")
    },
    projs,
  )
}

// ---------------------------------------------------------------------------
// Pretty-printing functions for type classes

///|
fn ppr_pr_typeclass(
  env : @kernel.Env,
  t : @pretyping.Typeclass,
) -> @lib.Pp raise {
  ppr_print_ref(env, false, t.cl_impl, None)
}

///|
/// [Prettyp.print_typeclasses ()]: command [Print Typeclasses].
pub fn print_typeclasses() -> @lib.Pp raise {
  let env = @library.Global::env()
  pmod_prlist_with_sep(
    @lib.fnl,
    t => ppr_pr_typeclass(env, t),
    @pretyping.typeclasses(),
  )
}

///|
fn ppr_pr_instance(env : @kernel.Env, i : @pretyping.Instance) -> @lib.Pp raise {
  // print_constant_with_infos i.is_impl
  // lighter
  let prio = match @pretyping.hint_priority(i) {
    None => @lib.mt()
    Some(i) => @lib.spc() + @lib.str("|") + @lib.spc() + @lib.int(i)
  }
  ppr_print_ref(env, false, @pretyping.instance_impl(i), None) + prio
}

///|
/// [Prettyp.print_all_instances ()]: command [Print Instances] without
/// argument.
pub fn print_all_instances() -> @lib.Pp raise {
  let env = @library.Global::env()
  let inst = @pretyping.all_instances()
  pmod_prlist_with_sep(@lib.fnl, i => ppr_pr_instance(env, i), inst)
}

///|
/// [Prettyp.print_instances r]: command [Print Instances r].
pub fn print_instances(r : @kernel.GlobRef) -> @lib.Pp raise {
  let env = @library.Global::env()
  let inst = @pretyping.instances_exn(env, @engine.EvarMap::from_env(env), r)
  pmod_prlist_with_sep(@lib.fnl, i => ppr_pr_instance(env, i), inst)
}

// ---------------------------------------------------------------------------
// Commands [Locate]

///|
/// [canonize_ref]
fn ppr_canonize_ref(r : @kernel.GlobRef) -> @kernel.GlobRef? {
  match r {
    ConstRef(c) => {
      let kn = c.canonical
      if c.user == kn {
        None
      } else {
        Some(ConstRef(@kernel.KerPair::make1(kn)))
      }
    }
    IndRef(ind) => {
      let kn = ind.mind.canonical
      if ind.mind.user == kn {
        None
      } else {
        Some(IndRef({ ..ind, mind: @kernel.KerPair::make1(kn), }))
      }
    }
    ConstructRef(c) => {
      let kn = c.ind.mind.canonical
      if c.ind.mind.user == kn {
        None
      } else {
        Some(
          ConstructRef({
            ..c,
            ind: { ..c.ind, mind: @kernel.KerPair::make1(kn), },
          }),
        )
      }
    }
    VarRef(_) => None
  }
}

///|
fn ppr_display_alias(ln : PprLogicalName) -> @lib.Pp raise {
  match ln {
    LnTerm(r) =>
      match ppr_canonize_ref(r) {
        None => @lib.mt()
        Some(r1) => {
          let q1 = @library.Nametab::shortest_qualid_of_global(
            @sorted_set.SortedSet::empty(),
            r1,
          )
          @lib.spc() +
          @lib.str("(alias of ") +
          @library.pr_qualid(q1) +
          @lib.str(")")
        }
      }
    _ => @lib.mt()
  }
}

///|
fn ppr_locate_term(
  qid : @library.Qualid,
) -> Array[(PprLogicalName, @library.Qualid)] raise {
  let res = []
  for x in @library.Nametab::locate_extended_all(qid) {
    match x {
      TrueGlobal(r) =>
        res.push(
          (
            LnTerm(r),
            @library.Nametab::shortest_qualid_of_global(
              @sorted_set.SortedSet::empty(),
              r,
            ),
          ),
        )
      Abbrev(kn) =>
        res.push(
          (
            LnAbbreviation(kn),
            @library.Nametab::shortest_qualid_of_abbreviation(
              @sorted_set.SortedSet::empty(),
              kn,
            ),
          ),
        )
    }
  }
  res
}

///|
fn ppr_locate_module(
  qid : @library.Qualid,
) -> Array[(PprLogicalName, @library.Qualid)] raise {
  let all = @library.Nametab::locate_extended_all_module(qid)
  let mods = []
  for mp in all {
    mods.push((LnModule(mp), @library.Nametab::shortest_qualid_of_module(mp)))
  }
  // Don't forget the opened modules: they are not part of the same name
  // tab.
  let all = @library.Nametab::locate_extended_all_dir(qid)
  for dir in all {
    match dir {
      DirOpenModule(_) => mods.push((LnDir(dir), qid))
      _ => ()
    }
  }
  mods
}

///|
fn ppr_locate_modtype(
  qid : @library.Qualid,
) -> Array[(PprLogicalName, @library.Qualid)] raise {
  let all = @library.Nametab::locate_extended_all_modtype(qid)
  let modtypes = []
  for mp in all {
    modtypes.push(
      (LnModuleType(mp), @library.Nametab::shortest_qualid_of_modtype(mp)),
    )
  }
  // Don't forget the opened module types: they are not part of the same
  // name tab.
  let all = @library.Nametab::locate_extended_all_dir(qid)
  for dir in all {
    match dir {
      DirOpenModtype(_) => modtypes.push((LnDir(dir), qid))
      _ => ()
    }
  }
  modtypes
}

///|
fn ppr_locate_other(
  s : String,
  qid : @library.Qualid,
) -> Array[(PprLogicalName, @library.Qualid)] raise {
  let info = match ppr_locatable_map.get(s) {
    Some(info) => info
    None => raise @library.NotFound
  }
  let ans = (info.locate_all)(qid)
  let res = []
  for obj in ans {
    res.push((LnOther(obj), (obj.shortest_qualid)()))
  }
  res
}

///|
/// [type locatable_kind]
priv enum PprLocatableKind {
  LocTerm
  LocModule
  LocOther(String)
  LocAny
}

///|
/// [print_located_qualid env name flags qid] (the generic one).
fn ppr_print_located_qualid_gen(
  env : @kernel.Env,
  name : String,
  flags : PprLocatableKind,
  qid : @library.Qualid,
) -> @lib.Pp raise {
  let located = match flags {
    LocTerm => ppr_locate_term(qid)
    LocModule => {
      let m = ppr_locate_module(qid)
      ppr_locate_modtype(qid) + m
    }
    LocOther(s) => ppr_locate_other(s, qid)
    LocAny => {
      // right to left, as OCaml evaluates [l1 @ l2 @ ...]
      let mut others = []
      for s in ppr_locatable_names() {
        others = ppr_locate_other(s, qid) + others
      }
      let m = ppr_locate_module(qid)
      let mt = ppr_locate_modtype(qid)
      let t = ppr_locate_term(qid)
      t + mt + m + others
    }
  }
  match located {
    [] => {
      let (dir, id) = @library.repr_qualid(qid)
      if dir.is_empty() {
        @lib.str("No ") +
        @lib.str(name) +
        @lib.str(" of basename") +
        @lib.spc() +
        @lib.str(id)
      } else {
        @lib.str("No ") +
        @lib.str(name) +
        @lib.str(" of suffix") +
        @lib.spc() +
        @library.pr_qualid(qid)
      }
    }
    l =>
      pmod_prlist_with_sep(
        @lib.fnl,
        (x : (PprLogicalName, @library.Qualid)) => {
          let (o, oqid) = x
          let palias = ppr_display_alias(o)
          let pshorter = if !@library.qualid_eq(oqid, qid) {
            @lib.spc() +
            @lib.str("(shorter name to refer to it in current context is ") +
            @library.pr_qualid(oqid) +
            @lib.str(")")
          } else {
            @lib.mt()
          }
          @lib.hov(2, ppr_pr_located_qualid(env, o) + pshorter + palias)
        },
        @list.List(l),
      )
  }
}

///|
/// [Prettyp.print_located_term env qid]: command [Locate Term qid].
pub fn print_located_term(
  env : @kernel.Env,
  r : @library.Qualid,
) -> @lib.Pp raise {
  ppr_print_located_qualid_gen(env, "term", LocTerm, r)
}

///|
/// [Prettyp.print_located_other env s qid]: command [Locate s qid].
pub fn print_located_other(
  env : @kernel.Env,
  s : String,
  r : @library.Qualid,
) -> @lib.Pp raise {
  ppr_print_located_qualid_gen(env, s, LocOther(s), r)
}

///|
/// [Prettyp.print_located_module env qid]: command [Locate Module qid].
pub fn print_located_module(
  env : @kernel.Env,
  r : @library.Qualid,
) -> @lib.Pp raise {
  ppr_print_located_qualid_gen(env, "module", LocModule, r)
}

///|
/// [Prettyp.print_located_qualid env qid]: command [Locate qid].
pub fn print_located_qualid(
  env : @kernel.Env,
  r : @library.Qualid,
) -> @lib.Pp raise {
  ppr_print_located_qualid_gen(env, "object", LocAny, r)
}
