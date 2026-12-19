// Port of plugins/ltac2/tac2syn.ml (continued): parsed notations, syntax
// classes, notation library objects and interpretation. See tac2syn.mbt
// for the API names and the deviations.

// ParsedNota ----------------------------------------------------------------

///|
/// ['a ParsedNota.t] and [ParsedNota.any]: parsing rule + which entry it is
/// in (XXX also include level?).
pub struct ParsedNota {
  seq : SyntaxSeqR
  entry : @kernel.KerName?
}

///|
/// [ParsedNota.compare]
pub impl Compare for ParsedNota with fn compare(a, b) {
  let c = match (a.entry, b.entry) {
    (None, None) => 0
    (None, Some(_)) => -1
    (Some(_), None) => 1
    (Some(a), Some(b)) => @kernel.KerName::raw_compare(a, b)
  }
  if c != 0 {
    c
  } else {
    t2syn_compare_seq(a.seq, b.seq)
  }
}

///|
pub impl Eq for ParsedNota with fn equal(a, b) {
  Compare::compare(a, b) == 0
}

// TacSyn --------------------------------------------------------------------

///|
/// [TacSyn.t] ([WithArgs : 'a ParsedNota.t * 'a -> t]), the [tacsyn] of the
/// raw ASTs ([CTacSyn]): the notation and the values parsed by its rule.
pub struct TacSyn {
  parsing : ParsedNota
  args : SynValue
}

///|
/// Notation uses are expanded by globalization, so they are never stored.
pub impl @clib.VoCodec for TacSyn with fn vo_encode(_, _) {
  abort("Tac2syn: notation uses (CTacSyn) are never stored")
}

///|
pub impl @clib.VoCodec for TacSyn with fn vo_decode(_) {
  raise @clib.VoDecodeError("Tac2syn: notation uses (CTacSyn) are never stored")
}

// Syntax classes ------------------------------------------------------------

///|
/// ['a token]
pub(all) enum NotaToken[A] {
  TacTerm(String)
  TacNonTerm(@kernel.Name, A)
}

///|
/// [syntax_class_rule] ([SyntaxRule : 'a Syntax.t * ('a -> raw_tacexpr) ->
/// syntax_class_rule]), with the existential type erased to [SynValue].
pub struct SyntaxClassRule {
  rule_syntax : Syntax[SynValue]
  rule_act : (SynValue) -> RawTacexpr raise
}

///|
/// [SyntaxRule (s, act)]
pub fn[A] syntax_rule(
  s : Syntax[A],
  act : (A) -> RawTacexpr raise,
) -> SyntaxClassRule {
  let prj = s.prj
  { rule_syntax: { repr: s.repr, prj: v => v, }, rule_act: v => act(prj(v)), }
}

///|
/// [used_levels]
pub type UsedLevels = @sorted_map.SortedMap[
  @kernel.KerName,
  @sorted_set.SortedSet[Int32],
]

///|
/// [no_used_levels]
pub let no_used_levels : UsedLevels = @sorted_map.SortedMap::empty()

///|
/// [union_used_levels a b]
pub fn union_used_levels(a : UsedLevels, b : UsedLevels) -> UsedLevels {
  b.fold(init=a, (acc, kn, lb) => {
    match acc.get(kn) {
      None => acc.insert(kn, lb)
      Some(la) => acc.insert(kn, la.union(lb))
    }
  })
}

///|
/// ['glb syntax_class_decl]: hardcoded syntactic classes, from ltac2 or
/// further plugins.
pub(all) struct SyntaxClassDecl[G] {
  intern_synclass : (@list.List[Sexpr]) -> (UsedLevels, G) raise
  interp_synclass : (G) -> SyntaxClassRule raise
}

///|
/// [SynclassDyn = Dyn.Make ()]
let t2syn_synclass_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// The codecs of the arguments of the syntax classes (by tag name).
let t2syn_synclass_codecs : @clib.VoDynCodecs = @clib.VoDynCodecs::new(
  "ltac2 syntax class",
)

///|
/// [syntax_class] ([SynclassDyn.t])
pub struct SyntaxClass {
  synclass_dyn : @clib.Dyn
}

///|
pub impl @clib.VoCodec for SyntaxClass with fn vo_encode(self, w) {
  t2syn_synclass_codecs.encode(self.synclass_dyn, w)
}

///|
pub impl @clib.VoCodec for SyntaxClass with fn vo_decode(r) {
  { synclass_dyn: t2syn_synclass_codecs.decode(r), }
}

///|
fn[G : @clib.VoCodec] t2syn_synclass_create(name : String) -> @clib.DynTag[G] {
  let tag : @clib.DynTag[G] = t2syn_synclass_dyn.create(name) catch {
    _ => abort("Dyn.create: already declared dynamic " + name)
  }
  t2syn_synclass_codecs.register(tag)
  tag
}

///|
/// [syntax_class_interns]
let t2syn_syntax_class_interns : Ref[
  @sorted_map.SortedMap[
    String,
    (@list.List[Sexpr]) -> (UsedLevels, SyntaxClass) raise,
  ],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// [syntax_class_interps] ([SynclassInterpMap], keyed by the tag id)
let t2syn_syntax_class_interps : Map[
  Int32,
  (@clib.Dyn) -> SyntaxClassRule raise,
] = Map([])

///|
fn[G] t2syn_add_interp(
  tag : @clib.DynTag[G],
  interp : (G) -> SyntaxClassRule raise,
) -> Unit {
  t2syn_syntax_class_interps[tag.id()] = d => {
    match d.prj(tag) {
      Some(x) => interp(x)
      None => abort("Tac2syn: ill-typed syntax class " + tag.repr())
    }
  }
}

///|
fn t2syn_check_custom_entry_name(id : String) -> Unit raise {
  // XXX allow it anyway? the name can be accessed by qualifying it
  if t2syn_syntax_class_interns.val.contains(id) {
    @lib.user_err(
      @lib.str("Cannot declare ") +
      @lib.str(id) +
      @lib.str(" as a ltac2 custom entry:") +
      @lib.spc() +
      @lib.str("that name is already used for a builtin syntactic class."),
    )
  } else if custom_tab.exists(@library.Lib::make_path(id)) {
    @lib.user_err(
      @lib.str("Ltac2 custom entry ") +
      @lib.str(id) +
      @lib.str(" already exists."),
    )
  }
}

///|
/// [register_custom_entry name]
pub fn register_custom_entry(name : @vernac.Lident) -> Unit raise {
  let name = name.v
  t2syn_check_custom_entry_name(name)
  // not yet implemented: module local custom entries
  // NB: will need checks that exported notations don't rely on the local
  // entries
  let local_ = false
  @library.Lib::add_leaf(t2syn_in_custom_entry(name, local_))
}

///|
/// [register_syntax_class id s]: create a new syntax class with the
/// provided name.
pub fn[G : @clib.VoCodec] register_syntax_class(
  id : String,
  s : SyntaxClassDecl[G],
) -> Unit {
  if t2syn_syntax_class_interns.val.contains(id) {
    abort("Assert_failure: Tac2syn.register_syntax_class")
  }
  let tag : @clib.DynTag[G] = t2syn_synclass_create(id)
  let intern = (args : @list.List[Sexpr]) => {
    let (used, data) = (s.intern_synclass)(args)
    (used, { synclass_dyn: @clib.Dyn::inj(data, tag), })
  }
  t2syn_syntax_class_interns.val = t2syn_syntax_class_interns.val.insert(
    id, intern,
  )
  t2syn_add_interp(tag, s.interp_synclass)
}

///|
fn t2syn_level_name(lev : Int32) -> String {
  lev.to_string()
}

///|
/// [terminal_synclass_tag]
let t2syn_terminal_synclass_tag : @clib.DynTag[String] = t2syn_synclass_create(
  "<terminal>",
)

///|
fn t2syn_interp_terminal(str : String) -> SyntaxClassRule {
  let v_unit = @lib.CAst::make(CTacCst(AbsKn(Tuple(0))))
  syntax_rule(Syntax::token(@parsing.Tok::pident_exact(str)), _ => v_unit)
}

///|
/// [let () = syntax_class_interps := SynclassInterpMap.add
/// terminal_synclass_tag interp_terminal !syntax_class_interps]
fn init_tac2syn_3() -> Unit {
  t2syn_add_interp(t2syn_terminal_synclass_tag, s => t2syn_interp_terminal(s))
}

///|
/// [custom_synclass_data]
priv struct T2synCustomSynclassData {
  custom_synclass_name : @kernel.KerName
  custom_synclass_level : Int32?
}

///|
fn t2syn_interp_custom_entry(data : T2synCustomSynclassData) -> SyntaxClassRule {
  let ename = data.custom_synclass_name
  let entry = Syntax::custom_ltac2(ename)
  match data.custom_synclass_level {
    None => syntax_rule(Syntax::nterm(entry), expr => expr)
    Some(lev) =>
      syntax_rule(Syntax::nterml(entry, t2syn_level_name(lev)), expr => expr)
  }
}

///|
/// [custom_synclass_tag]
let t2syn_custom_synclass_tag : @clib.DynTag[T2synCustomSynclassData] = t2syn_synclass_create(
  "<custom>",
)

///|
/// [let () = syntax_class_interps := SynclassInterpMap.add
/// custom_synclass_tag interp_custom_entry !syntax_class_interps]
fn init_tac2syn_4() -> Unit {
  t2syn_add_interp(t2syn_custom_synclass_tag, d => t2syn_interp_custom_entry(d))
}

///|
fn t2syn_intern_custom_entry(
  loc? : @lib.Loc,
  qid : @library.Qualid,
  ename : @kernel.KerName,
  args : @list.List[Sexpr],
) -> (UsedLevels, T2synCustomSynclassData) raise {
  let lev = match args {
    Empty => None
    More(SexprInt(lev), tail=Empty) => Some(lev.v)
    More(_) =>
      @lib.user_err(
        loc?,
        @lib.str("Invalid arguments for ltac2 custom entry ") +
        @library.pr_qualid(qid) +
        @lib.str("."),
      )
  }
  let used = match lev {
    None => no_used_levels
    Some(lev) =>
      @sorted_map.SortedMap::singleton(
        ename,
        @sorted_set.SortedSet::singleton(lev),
      )
  }
  (used, { custom_synclass_name: ename, custom_synclass_level: lev, })
}

///|
fn t2syn_intern_syntactic_class(
  loc? : @lib.Loc,
  qid : @library.Qualid,
  args : @list.List[Sexpr],
) -> (UsedLevels, SyntaxClass) raise {
  let is_class = if @library.qualid_is_ident(qid) {
    t2syn_syntax_class_interns.val.get(@library.qualid_basename(qid))
  } else {
    None
  }
  match is_class {
    Some(intern) => intern(args)
    None => {
      let kn = custom_tab.locate(qid) catch {
        @library.NotFound =>
          @lib.user_err(
            loc?,
            @lib.str("Unknown syntactic class") +
            @lib.spc() +
            @library.pr_qualid(qid),
          )
        e => raise e
      }
      let (used, data) = t2syn_intern_custom_entry(loc?, qid, kn, args)
      (used, { synclass_dyn: @clib.Dyn::inj(data, t2syn_custom_synclass_tag), })
    }
  }
}

// ParseToken ----------------------------------------------------------------

///|
/// [ParseToken.loc_of_token]
fn t2syn_loc_of_token(tok : Sexpr) -> @lib.Loc? {
  match tok {
    SexprStr(s) => s.loc
    SexprInt(i) => i.loc
    SexprRec(loc, _, _) => loc
  }
}

///|
/// [intern_syntax_class] ([ParseToken.intern_syntax_class]): use this to
/// internalize the syntax class arguments for interpretation functions.
pub fn intern_syntax_class(tok : Sexpr) -> (UsedLevels, SyntaxClass) raise {
  match tok {
    SexprRec(_, { v: Some(id), .. }, toks) =>
      t2syn_intern_syntactic_class(id, toks)
    SexprStr(str) =>
      (
        no_used_levels,
        { synclass_dyn: @clib.Dyn::inj(str.v, t2syn_terminal_synclass_tag), },
      )
    tok => {
      let loc = t2syn_loc_of_token(tok)
      @lib.user_err(loc?, @lib.str("Invalid parsing token"))
    }
  }
}

///|
/// [ParseToken.check_name]
fn t2syn_check_name(na : @lib.CAst[@library.Qualid?]) -> @kernel.Name raise {
  match na.v {
    None => Anonymous
    Some(id) => {
      let id = if @library.qualid_is_ident(id) {
        @library.qualid_basename(id)
      } else {
        @lib.user_err(loc?=id.loc, @lib.str("Must be an identifier."))
      }
      t2syn_check_lowercase(@lib.CAst::make(id, loc?=na.loc))
      Name(id)
    }
  }
}

///|
/// [ParseToken.parse_token]
fn t2syn_parse_token(tok : Sexpr) -> (UsedLevels, NotaToken[SyntaxClass]) raise {
  match tok {
    SexprStr({ loc, v: s, }) => {
      if s.iter().all(c => c == ' ') {
        @lib.user_err(loc?, @lib.str("Invalid empty string."))
      }
      (no_used_levels, TacTerm(s))
    }
    SexprRec(_, na, More(tok, tail=Empty)) => {
      let na = t2syn_check_name(na)
      let (used, syntax_class) = intern_syntax_class(tok)
      (used, TacNonTerm(na, syntax_class))
    }
    tok => {
      let loc = t2syn_loc_of_token(tok)
      @lib.user_err(loc?, @lib.str("Invalid parsing token"))
    }
  }
}

///|
/// [ParseToken.print_syntax_class]
fn t2syn_print_syntax_class(tok : Sexpr) -> @lib.Pp {
  let pr_na = (na : @library.Qualid?) => {
    match na {
      Some(q) => @library.pr_qualid(q)
      None => @lib.str("_")
    }
  }
  match tok {
    SexprStr(s) => @lib.str(s.v)
    SexprInt(i) => @lib.int(i.v)
    SexprRec(_, { v: na, .. }, Empty) => pr_na(na)
    SexprRec(_, { v: na, .. }, e) =>
      pr_na(na) +
      @lib.str("(") +
      @lib.pr_sequence(t2syn_print_syntax_class, e) +
      @lib.str(")")
  }
}

///|
/// [ParseToken.print_token]
fn t2syn_print_token(tok : Sexpr) -> @lib.Pp {
  match tok {
    SexprStr({ v: s, .. }) => @lib.quote(@lib.str(s))
    SexprRec(_, _, More(tok, tail=Empty)) => t2syn_print_syntax_class(tok)
    _ => abort("Assert_failure: Tac2syn.ParseToken.print_token")
  }
}

// Notations -----------------------------------------------------------------

///|
/// [synext]
priv struct T2synSynext {
  synext_used : UsedLevels
  synext_tok : ParsedNota
  synext_level : Int32
  synext_local : Bool
}

///|
/// [interp_syntax_class c]: use this to interpret the syntax class
/// arguments for interpretation functions.
pub fn interp_syntax_class(c : SyntaxClass) -> SyntaxClassRule raise {
  let interp = match t2syn_syntax_class_interps.get(c.synclass_dyn.tag_id()) {
    Some(f) => f
    None => raise @library.NotFound
  }
  interp(c.synclass_dyn)
}

///|
/// [get_nota_parsing]
fn t2syn_get_nota_parsing(
  tok : @list.List[NotaToken[SyntaxClass]],
) -> SyntaxSeqR raise {
  match tok {
    Empty => SynNil
    More(TacNonTerm(_, v), tail=tok) => {
      let { rule_syntax: syntax_class, .. } = interp_syntax_class(v)
      let rest = t2syn_get_nota_parsing(tok)
      SynSnoc(rest, syntax_class.repr)
    }
    More(TacTerm(t), tail=tok) => {
      let rest = t2syn_get_nota_parsing(tok)
      SynSnoc(rest, Syntax::token(@parsing.CLexer::terminal_exn(t)).repr)
    }
  }
}

///|
/// [deprecated_ltac2_notation]
let t2syn_deprecated_ltac2_notation : @lib.DeprecationWarning[
  @list.List[Sexpr],
  Unit,
] = @lib.Deprecation::create_warning(
  object_name="Ltac2 notation",
  warning_name_if_no_since="deprecated-ltac2-notation",
  toks => @lib.pr_sequence(t2syn_print_token, toks),
)

///|
/// [ltac2_levels]
let t2syn_ltac2_levels : @clib.DynTag[UsedLevels] = @parsing.GramState::field(
  "ltac2_levels",
)

///|
/// [fresh_level st entry lev] (XXX optional lev and do reusefirst like in
/// egramrocq?)
fn t2syn_fresh_level(
  st : @parsing.GramState,
  entry : @kernel.KerName?,
  lev : Int32,
) -> (@parsing.GramState, @gramlib.Position?) {
  match entry {
    None => (st, None)
    Some(entry) => {
      let all_levels = st
        .get(t2syn_ltac2_levels)
        .unwrap_or(@sorted_map.SortedMap::empty())
      let entry_levels = all_levels
        .get(entry)
        .unwrap_or(@sorted_set.SortedSet::empty())
      // Int.Set.find_first_opt (fun lev' -> lev' >= lev)
      let mut last_before : Int32? = None
      for lev_ in entry_levels {
        if lev_ >= lev {
          last_before = Some(lev_)
          break
        }
      }
      if last_before == Some(lev) {
        (st, None)
      } else {
        let pos : @gramlib.Position = match last_before {
          None => First
          Some(lev_) => After(t2syn_level_name(lev_))
        }
        let entry_levels = entry_levels.insert(lev)
        let all_levels = all_levels.insert(entry, entry_levels)
        let st = st.set(t2syn_ltac2_levels, all_levels)
        (st, Some(pos))
      }
    }
  }
}

///|
/// [check_levels st used_levels]
fn t2syn_check_levels(
  st : @parsing.GramState,
  used_levels : UsedLevels,
) -> Unit raise {
  let all_levels = st
    .get(t2syn_ltac2_levels)
    .unwrap_or(@sorted_map.SortedMap::empty())
  used_levels.each((kn, used) => {
    let known = all_levels.get(kn).unwrap_or(@sorted_set.SortedSet::empty())
    let missing = used.difference(known)
    if !missing.is_empty() {
      @lib.user_err(
        @lib.str("Unknown ") +
        @lib.str(@clib.CString::plural(missing.length(), "level")) +
        @lib.str(" for ltac2 custom entry ") +
        custom_tab.pr(kn),
      )
    }
  })
}

///|
/// [perform_notation syn st]
fn t2syn_perform_notation(
  syn : T2synSynext,
  st : @parsing.GramState,
) -> (@list.List[@parsing.ExtendRule], @parsing.GramState) raise {
  let parsing = syn.synext_tok
  let used = syn.synext_used
  let (_, rule) : (
    Bool,
    @parsing.Rule[
      RawTacexpr,
      (SynValue, @lib.Loc) -> RawTacexpr raise,
      RawTacexpr,
    ],
  ) = t2syn_seq_to_rule(parsing.seq, x => SVRaw(x))
  let g : (SynValue, @lib.Loc) -> RawTacexpr raise = (args, loc) => {
    @lib.CAst::make(CTacSyn({ parsing, args, }), loc~)
  }
  let rule = @parsing.Procq::production_make(rule, g)
  let lev = syn.synext_level
  let (st, fresh) = t2syn_fresh_level(st, parsing.entry, lev)
  t2syn_check_levels(st, used)
  let pos = Some(t2syn_level_name(lev))
  let rule : @parsing.ExtendStatement[RawTacexpr] = match fresh {
    None => @parsing.Procq::reuse(pos, [rule])
    Some(pos_) =>
      // BothA means we can have SELF on both the left and right of a rule.
      @parsing.Procq::fresh(pos_, [(pos, Some(BothA), [rule])])
  }
  let entry = match parsing.entry {
    None => internal_ltac2_expr
    Some(entry) => find_custom_entry(entry)
  }
  (@list.List([@parsing.Procq::extend_rule(entry, rule)]), st)
}

///|
/// [ltac2_notation]
let t2syn_ltac2_notation : @parsing.GrammarCommand[T2synSynext] = @parsing.Procq::create_grammar_command(
  "ltac2-notation",
  { gext_fun: t2syn_perform_notation, gext_eq: physical_equal, }, // FIXME
)

///|
fn t2syn_cache_synext(syn : T2synSynext) -> Unit raise {
  @parsing.Procq::extend_grammar_command(
    ignore_kw=false,
    t2syn_ltac2_notation,
    syn,
  )
}

///|
/// [ltac2_notation_cat]
pub let ltac2_notation_cat : @library.Category = @library.create_category(
  "ltac2.notations",
)

///|
/// [inTac2Notation]. XXX missing subst on custom entries, including
/// recursively in SynclassDyn.t.
let t2syn_in_tac2_notation : (T2synSynext) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object(stage=Synterp, "TAC2-NOTATION"),
    cache_function: t2syn_cache_synext,
    open_function: @library.simple_open(
      cat=ltac2_notation_cat,
      t2syn_cache_synext,
    ),
    subst_function: (_, syn) => syn,
    classify_function: o => if o.synext_local { Dispose } else { Substitute },
  },
)

///|
/// [notation_data]
pub(all) enum NotationData {
  UntypedNota(RawTacexpr)
  TypedNota(
    nota_prms~ : Int32,
    nota_argtys~ : @sorted_map.SortedMap[String, GlbTypexpr[Int32]],
    nota_ty~ : GlbTypexpr[Int32],
    nota_body~ : GlbTacexpr,
  )
}

///|
/// [('scope, 'body) notation_interpretation]
pub(all) struct NotationInterpretation[S, B] {
  nota_local : Bool
  /// sexpr used for printing deprecation message, XXX print the
  /// internalized version?
  nota_raw : @list.List[Sexpr]
  nota_depr : @lib.Deprecation?
  nota_parsing : ParsedNota
  nota_scope : S
  nota_tok : @list.List[NotaToken[SyntaxClass]]
  nota_body : B
}

///|
/// [notation_data] (the summary)
let t2syn_notation_data : Ref[
  @sorted_map.SortedMap[
    ParsedNota,
    @sorted_map.SortedMap[
      @kernel.KerName,
      NotationInterpretation[@kernel.KerName, NotationData],
    ],
  ],
] = @library.Summary::ref_(
  name="tac2notation-data",
  @sorted_map.SortedMap::empty(),
)

///|
/// [interp_notation_args]
fn t2syn_interp_notation_args(
  parsing : SyntaxSeqR,
  toks : @list.List[NotaToken[SyntaxClass]],
  args : SynValue,
) -> @list.List[(@vernac.Lname, RawTacexpr)] raise {
  match (parsing, toks, args) {
    (SynNil, More(_), _) | (SynSnoc(_), Empty, _) =>
      abort("Assert_failure: Tac2syn.interp_notation_args")
    (SynNil, Empty, SVUnit) => @list.List([])
    (SynSnoc(hd, _), More(TacTerm(_), tail=toks), SVPair(args, _)) =>
      t2syn_interp_notation_args(hd, toks, args)
    (SynSnoc(hd, x), More(TacNonTerm(na, tok), tail=toks), SVPair(args, arg)) => {
      let { rule_syntax: x_, rule_act: inj, } = interp_syntax_class(tok)
      if !t2syn_equal(x, x_.repr) {
        abort("Assert_failure: Tac2syn.interp_notation_args")
      }
      let arg = inj(arg)
      // XXX loc (only used for untyped notations though)
      t2syn_interp_notation_args(hd, toks, args).prepend(
        (@lib.CAst::make(na), arg),
      )
    }
    _ => t2syn_ill_typed("notation arguments")
  }
}

///|
/// [interp_notation ?loc scopes syn]. To have scoped notations: add a
/// scope stack argument here, per-scope notations in the notation_data map,
/// and user syntax for scopes.
pub fn interp_notation(
  loc? : @lib.Loc,
  scopes : @list.List[@kernel.KerName],
  syn : TacSyn,
) -> (NotationData, @list.List[(@vernac.Lname, RawTacexpr)]) raise {
  let { parsing, args, } = syn
  // NB no Reserve Notation for ltac2 so can't have a notation without
  // interp data
  let data = match t2syn_notation_data.val.get(parsing) {
    Some(data) => data
    None => abort("CMap.get: Tac2syn.interp_notation")
  }
  let mut found = None
  for sc in scopes {
    match data.get(sc) {
      Some(d) => {
        found = Some(d)
        break
      }
      None => ()
    }
  }
  let data = match found {
    Some(data) => data
    None => {
      // [Tac2Scope.Map.bindings] (an HMap: reverse order of the keys)
      let scs = data.to_array().rev().map(b => b.0)
      let pps = []
      for sc in scs {
        pps.push(scope_tab.pr(sc))
      }
      @lib.user_err(
        loc?,
        @lib.str(
          "Unknown interpretation for Ltac2 notation in currently open scopes",
        ) +
        @lib.spc() +
        @lib.str("(notation available in scopes: ") +
        @lib.pr_enum(x => x, @list.List(pps)) +
        @lib.str(")."),
      )
    }
  }
  match data.nota_depr {
    None => ()
    Some(depr) =>
      t2syn_deprecated_ltac2_notation.emit(
        data.nota_raw,
        @lib.Deprecation::with_empty_qf(depr),
        loc?,
      )
  }
  let args = t2syn_interp_notation_args(parsing.seq, data.nota_tok, args)
  (data.nota_body, args)
}

///|
fn t2syn_cache_synext_interp(
  data : NotationInterpretation[@kernel.KerName, NotationData],
) -> Unit {
  let add_data = (m : @sorted_map.SortedMap[_, _]?) => {
    let m = m.unwrap_or(@sorted_map.SortedMap::empty())
    let m = m.insert(data.nota_scope, data)
    Some(m)
  }
  t2syn_notation_data.val = t2syn_notation_data.val.update(
    data.nota_parsing,
    add_data,
  )
}

///|
/// [Id.Map.Smart.map]
fn[A] t2syn_smart_map(
  m : @sorted_map.SortedMap[String, A],
  f : (A) -> A,
) -> @sorted_map.SortedMap[String, A] {
  let changed = Ref(false)
  let m_ = m.map((_, x) => {
    let y = f(x)
    if !physical_equal(x, y) {
      changed.val = true
    }
    y
  })
  if changed.val {
    m_
  } else {
    m
  }
}

///|
fn t2syn_subst_notation_data(
  subst : @kernel.Substitution,
  n : NotationData,
) -> NotationData {
  match n {
    UntypedNota(body) => {
      let body_ = subst_rawexpr(subst, body)
      if physical_equal(body_, body) {
        n
      } else {
        UntypedNota(body_)
      }
    }
    TypedNota(nota_prms~, nota_argtys~, nota_ty~, nota_body~) => {
      let body_ = subst_expr(subst, nota_body)
      let argtys_ = t2syn_smart_map(nota_argtys, t => subst_type(subst, t))
      let ty_ = subst_type(subst, nota_ty)
      if physical_equal(body_, nota_body) &&
        physical_equal(argtys_, nota_argtys) &&
        physical_equal(ty_, nota_ty) {
        n
      } else {
        TypedNota(nota_body=body_, nota_argtys=argtys_, nota_ty=ty_, nota_prms~)
      }
    }
  }
}

///|
/// XXX missing subst on custom entries, recursively in SynclassDyn.t
fn t2syn_subst_synext_interp(
  subst : @kernel.Substitution,
  data : NotationInterpretation[@kernel.KerName, NotationData],
) -> NotationInterpretation[@kernel.KerName, NotationData] {
  let body_ = t2syn_subst_notation_data(subst, data.nota_body)
  if physical_equal(body_, data.nota_body) {
    data
  } else {
    { ..data, nota_body: body_, }
  }
}

///|
/// [inTac2NotationInterp]
let t2syn_in_tac2_notation_interp : (
  NotationInterpretation[@kernel.KerName, NotationData],
) -> @clib.Dyn = @library.declare_object({
  ..@library.default_object("TAC2-NOTATION-INTERP"),
  cache_function: data => t2syn_cache_synext_interp(data),
  open_function: @library.simple_open(cat=ltac2_notation_cat, data => {
    t2syn_cache_synext_interp(data)
  }),
  subst_function: t2syn_subst_synext_interp,
  classify_function: data => if data.nota_local { Dispose } else { Substitute },
})

///|
/// [notation_target]
pub(all) struct NotationTarget {
  target_entry : @library.Qualid?
  target_level : Int32?
  target_scope : @library.Qualid?
}

///|
/// [pr_register_notation tkn target body]
pub fn pr_register_notation(
  tkn : @list.List[Sexpr],
  target : NotationTarget,
  body : RawTacexpr,
) -> @lib.Pp raise {
  let pptarget = match (target.target_entry, target.target_level) {
    (None, None) => @lib.mt()
    (None, Some(lev)) => @lib.spc() + @lib.str(": ") + @lib.int(lev)
    (Some(entry), None) =>
      @lib.spc() + @lib.str(": ") + @library.pr_qualid(entry)
    (Some(entry), Some(lev)) =>
      @lib.spc() +
      @lib.str(": ") +
      @library.pr_qualid(entry) +
      @lib.str("(") +
      @lib.int(lev) +
      @lib.str(")")
  }
  // OCaml evaluates the right operand of [++] first
  let ppbody = @lib.hov(
    2,
    @lib.str(":= ") +
    pr_rawexpr_gen(E5, avoid=@sorted_set.SortedSet::empty(), body),
  )
  let pptkn = []
  for t in tkn {
    pptkn.push(pr_syntax_class(t))
  }
  @lib.prlist_with_sep(@lib.spc, x => x, @list.List(pptkn)) +
  pptarget +
  @lib.spc() +
  ppbody
}

///|
/// [tactic_qualid]
fn t2syn_tactic_qualid() -> @library.Qualid {
  @library.qualid_of_ident("tactic")
}

///|
/// [register_notation atts tkn target body]. Does not handle the deprecated
/// abbreviation syntax.
pub fn[B] register_notation(
  atts : @vernac.VernacFlags,
  tkn : @list.List[Sexpr],
  target : NotationTarget,
  body : B,
) -> NotationInterpretation[@library.Qualid?, B] raise {
  let (deprecation, local_) = @vernac.Attributes::parse(
    @vernac.Attributes::combine(@vernac.attr_deprecation, @vernac.attr_locality),
    atts,
  )
  let local_ = local_.unwrap_or(false)
  let entry = match target.target_entry {
    Some(entry) =>
      if @library.qualid_eq(entry, t2syn_tactic_qualid()) {
        None
      } else {
        Some(
          custom_tab.locate(entry) catch {
            @library.NotFound =>
              @lib.user_err(
                @lib.str("Unknown entry ") +
                @library.pr_qualid(entry) +
                @lib.str("."),
              )
            e => raise e
          },
        )
      }
    None => None
  }
  // Globalize so that names are absolute
  let lev = if entry is Some(_) {
    let lev = match target.target_level {
      Some(lev) => lev
      None => @lib.user_err(@lib.str("Custom entry level must be explicit."))
    }
    if lev < 0 {
      @lib.user_err(@lib.str("Custom entry levels must be nonnegative."))
    }
    lev
  } else {
    match target.target_level {
      Some(n) => {
        if n < 0 || n > 6 {
          @lib.user_err(@lib.str("Notation levels must range between 0 and 6"))
        }
        n
      }
      None =>
        // autodetect level
        match tkn {
          More(SexprStr(s), tail=_) if @clib.Unicode::ident_refutation(s.v)
            is None => 1
          _ => 5
        }
    }
  }
  // List.rev_map ParseToken.parse_token tkn (applied from left to right)
  let mut tokens = @list.List([])
  for t in tkn {
    tokens = tokens.prepend(t2syn_parse_token(t))
  }
  let used = tokens.map(p => p.0)
  let tokens = tokens.map(p => p.1)
  let used = used.fold(init=no_used_levels, union_used_levels)
  let parsing = t2syn_get_nota_parsing(tokens)
  let parsing = { seq: parsing, entry, }
  let ext = {
    synext_used: used,
    synext_tok: parsing,
    synext_level: lev,
    synext_local: local_,
  }
  @library.Lib::add_leaf(t2syn_in_tac2_notation(ext))
  {
    nota_local: local_,
    nota_raw: tkn,
    nota_depr: deprecation,
    nota_parsing: parsing,
    nota_tok: tokens,
    nota_scope: target.target_scope,
    nota_body: body,
  }
}

///|
/// [intern_notation_interpretation intern_body data]
pub fn[R, G] intern_notation_interpretation(
  intern_body : (@sorted_set.SortedSet[String], R) -> G raise,
  data : NotationInterpretation[@library.Qualid?, R],
) -> NotationInterpretation[@kernel.KerName, G] raise {
  let ids = data.nota_tok.fold(init=@sorted_set.SortedSet::empty(), (acc, t) => {
    match t {
      TacTerm(_) => acc
      TacNonTerm(Anonymous, _) => acc
      TacNonTerm(Name(id), _) => acc.insert(id)
    }
  })
  let body = intern_body(ids, data.nota_body)
  let scope = match data.nota_scope {
    None => default_scope()
    Some(sc) => t2syn_find_scope(sc)
  }
  {
    nota_local: data.nota_local,
    nota_raw: data.nota_raw,
    nota_depr: data.nota_depr,
    nota_parsing: data.nota_parsing,
    nota_scope: scope,
    nota_tok: data.nota_tok,
    nota_body: body,
  }
}

///|
/// [register_notation_interpretation data]
pub fn register_notation_interpretation(
  data : NotationInterpretation[@kernel.KerName, NotationData],
) -> Unit raise {
  @library.Lib::add_leaf(t2syn_in_tac2_notation_interp(data))
}
