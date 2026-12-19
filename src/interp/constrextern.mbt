// Port of interp/constrextern.ml: translation of patterns, cases patterns,
// glob_constr and terms into syntax trees (constr_expr) for printing.
//
// Split in constrextern.mbt (references, notations for cases patterns,
// applications, implicit arguments, records, coercions, sorts, the
// [extern_env]) and constrextern_part2.mbt (the main [extern] recursion,
// the public entry points from glob_constr / constr / closed glob terms /
// patterns / rel contexts, and [glob_of_pat]).
//
// Deviations:
// * The printing options (Printing Implicit, Printing Coercions, Printing
//   Notations, Printing Raw Literals, Printing Projections, Printing
//   Factorizable Match Patterns, Printing Records, ...) are not declared in
//   constrextern.ml of this Rocq version: they live in
//   pretyping/printingFlags.ml, ported in src/pretyping/printing_flags.mbt,
//   and reach this module through [@pretyping.ExternFlags] /
//   [@pretyping.PrintingFlags] (fields [extern_] / [detype]). This module
//   declares no option, warning or summary.
// * [extern_env] (the record) is the struct [ExternEnv]; the function
//   [extern_env ~flags env sigma] keeps its name.
// * [exception No_match] is [NoMatch] (from notation_ops.mbt); the private
//   exception [Expl] is the private suberror [CextExpl]. The extern
//   functions raise any error ([raise]): [NoMatch] is caught exactly where
//   OCaml catches [No_match], other errors propagate. [Not_found] raised by
//   the reference printer ([Nametab.shortest_qualid_of_global],
//   [shortest_qualid_of_abbreviation]) is [@library.NotFound] and is caught
//   where OCaml catches it ([extern_record], [extern_record_pattern]),
//   elsewhere it propagates as in OCaml; [Not_found] of
//   [Notation.level_of_notation] propagates too. [Structure.find],
//   [Structure.find_projections] and [Structure.projection_nparams] return
//   [Option]s in the port ([None] for [Not_found]).
//   [Coercionops.hide_coercion] raises [@library.NotFound], caught as in
//   OCaml.
// * Anomalies ([assert false], [anomaly], [List.chop] / [List.skipn] /
//   [List.sep_last] / [List.map2] failures that OCaml does not catch) are
//   [abort]s. [List.skipn] failures that OCaml catches ([with Failure _ ->
//   []]) are handled by [cext_skipn_opt].
// * [constr_expr Lazy.t] (the externed arguments of applications) is the
//   private memoizing thunk [CextLazy]: [force] evaluates once; an error
//   raised while forcing is stored and raised again by later forces (as
//   OCaml's [Lazy.force]). [application_style] is the private
//   [CextApplicationStyle] with constructors [UseCApp] / [UseCAppExpl].
// * The [depth] type is the private [CextDepth] (constructors
//   [CextUnlimited] / [CextUntil(current, max)]).
// * Hooks: [set_extern_reference] / [get_extern_reference] keep OCaml's
//   settable reference; the printer type is
//   [(@lib.Loc?, Id.Set.t, GlobRef.t) -> qualid raise] (the OCaml optional
//   [?loc] is an explicit [Loc?] argument). As in OCaml,
//   [extern_reference ?loc vars r] calls the printer WITHOUT the location
//   (OCaml writes [!my_extern_reference vars l]). The default printer is
//   the private [cext_default_extern_reference] (OCaml's
//   [default_extern_reference], not exported by the .mli).
// * [Lib.current_mp ()] / [Constant.modpath] / [Constant.label] are
//   [@library.Lib::current_mp()] and the [modpath] / [label] fields of the
//   kernel name; [ModPath.equal] is structural equality.
// * [Util.set_temporary_memory] (in [factorize_prod] / [factorize_lambda])
//   is inlined: the factorized equations are computed in the guard and
//   reused in the branch.
// * [Namegen.compute_displayed_name_in_gen] is monomorphised to kernel
//   terms in src/engine; [compute_displayed_name_in_pattern] (on
//   [constr_pattern]s) therefore calls it with an occurrence predicate that
//   returns the precomputed [Patternops.noccurn_pattern 1 c] and a dummy
//   kernel term (the predicate is the only use of the term, and it is
//   called once with [n = 1]), which is the same computation.
// * [Pstring.to_string] gives bytes; the [String] primitive token is
//   built by decoding them as UTF-8 ([@utf8.decode_lossy]), as OCaml
//   strings are byte strings (see primnotations.mbt).
// * [Id.of_string_soft] (used for the evar names of patterns and the
//   ellipsis "...") is the identity on strings (identifiers are strings).
// * OCaml's [max_int] (in [apply_notation_to_pattern]) is the largest
//   MoonBit [Int].
// * [extern_glob_type ?impargs], [extern_type ?impargs] and the other
//   OCaml optional arguments are MoonBit optional arguments placed last.
//   [extern_constr_pattern] / [extern_uninstantiated_pattern] take a
//   [names_context] ([@list.List[@kernel.Name]]).
// * [make_notation_gen] is generic in the result type ([T]); the unused
//   [destprim] argument of OCaml is dropped.

///|
/// [extern_env]
pub(all) struct ExternEnv {
  vars : @sorted_set.SortedSet[String]
  uvars : @engine.UniverseBinders
  flags : @pretyping.ExternFlags
}

///|
/// The scopes argument of the extern functions:
/// [((custom, lev_after), scopes)].
type CextAllScopes = ((NotationEntryRelativeLevel, Int32?), Subscopes)

///|
/// [Expl]: removal of implicit arguments is not possible.
priv suberror CextExpl

// ---------------------------------------------------------------------------
// Small list helpers

///|
/// [List.chop n l]; failure (an anomaly at the call sites) aborts.
fn[A] cext_chop(n : Int32, l : @list.List[A]) -> (@list.List[A], @list.List[A]) {
  if n < 0 || l.length() < n {
    abort("Constrextern: List.chop")
  }
  (l.take(n), l.drop(n))
}

///|
/// [try List.skipn n l with Failure _ -> []]
fn[A] cext_skipn_opt(n : Int32, l : @list.List[A]) -> @list.List[A] {
  if n < 0 || l.length() < n {
    @list.List([])
  } else {
    l.drop(n)
  }
}

///|
/// [List.skipn] whose failure is not caught (an anomaly).
fn[A] cext_skipn(n : Int32, l : @list.List[A]) -> @list.List[A] {
  if n < 0 || l.length() < n {
    abort("Constrextern: List.skipn")
  }
  l.drop(n)
}

///|
/// [List.skipn_at_best n l]
fn[A] cext_skipn_at_best(n : Int32, l : @list.List[A]) -> @list.List[A] {
  l.drop(n)
}

///|
/// [List.addn n x l]
fn[A] cext_addn(n : Int32, x : A, l : @list.List[A]) -> @list.List[A] {
  let mut l = l
  for _ in 0..<n {
    l = l.prepend(x)
  }
  l
}

///|
/// [List.sep_last l]: the last element and the others.
fn[A] cext_sep_last(l : @list.List[A]) -> (A, @list.List[A]) {
  let n = l.length()
  guard l.last() is Some(x) else { abort("Constrextern: List.sep_last") }
  (x, l.take(n - 1))
}

///|
/// [List.map2] on lists of the same length (anomaly otherwise).
fn[A, B, C] cext_map2(
  f : (A, B) -> C raise?,
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[C] raise? {
  if l1.length() != l2.length() {
    abort("Constrextern: List.map2")
  }
  let out = []
  for p in l1.zip(l2) {
    out.push(f(p.0, p.1))
  }
  @list.List(out)
}

///|
/// [Name.fold_right Id.Set.add na s]
fn cext_add_name_to_set(
  na : @kernel.Name,
  s : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  match na {
    Name(id) => s.insert(id)
    Anonymous => s
  }
}

///|
fn cext_cmk(loc : @lib.Loc?, c : ConstrExprR) -> ConstrExpr {
  @lib.CAst::make(c, loc?)
}

///|
fn cext_pmk(loc : @lib.Loc?, p : CasesPatternExprR) -> CasesPatternExpr {
  @lib.CAst::make(p, loc?)
}

///|
fn cext_gmk(
  loc : @lib.Loc?,
  g : @pretyping.GlobConstrR,
) -> @pretyping.GlobConstr {
  @lib.DAst::make(g, loc?)
}

///|
fn cext_patmk(
  loc : @lib.Loc?,
  p : @pretyping.CasesPatternR,
) -> @pretyping.CasesPattern {
  @lib.DAst::make(p, loc?)
}

// ---------------------------------------------------------------------------

///|
/// [hole]
fn cext_hole() -> ConstrExpr {
  cext_cmk(None, CHole(None))
}

///|
/// [is_reserved_type ~flags na t]
fn cext_is_reserved_type(
  flags : @pretyping.ExternFlags,
  na : @kernel.Name,
  t : @pretyping.GlobConstr,
) -> Bool raise {
  flags.use_implicit_types &&
  (match na {
    Anonymous => false
    Name(id) =>
      match find_reserved_type(id) {
        None => false
        Some(pat) => {
          ignore(
            match_notation_constr(
              print_parentheses=true,
              factorize_eqns=flags.factorize_eqns,
              t,
              vars=@sorted_set.SortedSet::empty(),
              (@list.List([]), pat),
            ) catch {
              NoMatch | @library.NotFound => return false
              e => raise e
            },
          )
          true
        }
      }
  })
}

// ---------------------------------------------------------------------------
// Various externalisation functions

///|
/// [insert_delimiters e key]
fn cext_insert_delimiters(e : ConstrExpr, key : String?) -> ConstrExpr {
  match key {
    None => e
    Some(sc) => cext_cmk(None, CDelimiters(DelimUnboundedScope, sc, e))
  }
}

///|
/// [insert_pat_delimiters ?loc p key]
fn cext_insert_pat_delimiters(
  loc : @lib.Loc?,
  p : CasesPatternExpr,
  key : String?,
) -> CasesPatternExpr {
  match key {
    None => p
    Some(sc) => cext_pmk(loc, CPatDelimiters(DelimUnboundedScope, sc, p))
  }
}

///|
/// [insert_pat_alias ?loc p na]
fn cext_insert_pat_alias(
  loc : @lib.Loc?,
  p : CasesPatternExpr,
  na : @kernel.Name,
) -> CasesPatternExpr {
  match na {
    Anonymous => p
    Name(_) => cext_pmk(loc, CPatAlias(p, @lib.CAst::make(na, loc?)))
  }
}

///|
/// [insert_entry_coercion ?loc l c]
fn cext_insert_entry_coercion(
  loc : @lib.Loc?,
  l : EntryCoercion,
  c : ConstrExpr,
) -> ConstrExpr {
  match l {
    Empty => c
    More((inscope, ntn), tail=l) =>
      cext_cmk(
        loc,
        CNotation(
          Some(inscope),
          ntn,
          @list.List([
            NtnTypeArg(NtnTypeArgConstr(cext_insert_entry_coercion(loc, l, c))),
          ]),
        ),
      )
  }
}

///|
/// [insert_pat_coercion ?loc l c]
fn cext_insert_pat_coercion(
  loc : @lib.Loc?,
  l : EntryCoercion,
  c : CasesPatternExpr,
) -> CasesPatternExpr {
  match l {
    Empty => c
    More((inscope, ntn), tail=l) =>
      cext_pmk(
        loc,
        CPatNotation(
          Some(inscope),
          ntn,
          @list.List([
            NtnTypeArg(
              NtnTypeArgPattern((cext_insert_pat_coercion(loc, l, c), Explicit)),
            ),
          ]),
          @list.List([]),
        ),
      )
  }
}

// ---------------------------------------------------------------------------
// Conversion of references

///|
/// [extern_evar n l]
fn cext_extern_evar(
  n : @lib.CAst[String],
  l : @list.List[(@lib.CAst[String], ConstrExpr)],
) -> ConstrExprR {
  CEvar(n, l)
}

///|
/// [default_extern_reference ?loc vars r]: we allow customization of the
/// global_reference printer. For instance, in the debugger the tables of
/// global references may be inaccurate.
fn cext_default_extern_reference(
  loc : @lib.Loc?,
  vars : @sorted_set.SortedSet[String],
  r : @kernel.GlobRef,
) -> @library.Qualid raise @library.NotFound {
  @library.Nametab::shortest_qualid_of_global(loc?, vars, r) catch {
    @library.NotFound =>
      match r {
        ConstRef(c) if @library.Lib::current_mp() == c.modpath =>
          // assume this is a side effect not yet in the nametab
          @library.qualid_of_ident(loc?, c.label)
        _ => raise @library.NotFound
      }
  }
}

///|
let cext_my_extern_reference : Ref[
  (@lib.Loc?, @sorted_set.SortedSet[String], @kernel.GlobRef) -> @library.Qualid raise,
] = Ref((loc, vars, r) => cext_default_extern_reference(loc, vars, r))

///|
/// [set_extern_reference f]: customization of the global_reference
/// printer.
pub fn set_extern_reference(
  f : (@lib.Loc?, @sorted_set.SortedSet[String], @kernel.GlobRef) -> @library.Qualid raise,
) -> Unit {
  cext_my_extern_reference.val = f
}

///|
/// [get_extern_reference ()]
pub fn get_extern_reference() -> (
  @lib.Loc?,
  @sorted_set.SortedSet[String],
  @kernel.GlobRef,
) -> @library.Qualid raise {
  cext_my_extern_reference.val
}

///|
/// [extern_reference ?loc vars r]. As in OCaml, the location is not passed
/// to the printer.
pub fn extern_reference(
  vars : @sorted_set.SortedSet[String],
  r : @kernel.GlobRef,
  loc? : @lib.Loc,
) -> @library.Qualid raise {
  ignore(loc)
  (cext_my_extern_reference.val)(None, vars, r)
}

// ---------------------------------------------------------------------------
// Utilities

///|
/// [fill_arg_scopes args subscopes scopes]
fn[A] cext_fill_arg_scopes(
  args : @list.List[A],
  subscopes : @list.List[Subscopes],
  scopes : Subscopes,
) -> @list.List[(A, CextAllScopes)] {
  match (args, subscopes) {
    (Empty, _) => @list.List([])
    (More(a, tail=args), More(scopt, tail=subscopes)) =>
      cext_fill_arg_scopes(args, subscopes, scopes).prepend(
        (a, ((constr_some_level, None), scopt.concat(scopes))),
      )
    (More(a, tail=args), Empty) =>
      cext_fill_arg_scopes(args, @list.List([]), scopes).prepend(
        (a, ((constr_some_level, None), scopes)),
      )
  }
}

///|
/// [overlap_right_left entry lev_after (typs, _)]
fn cext_overlap_right_left(
  entry : NotationEntryLevel,
  lev_after : Int32?,
  pat : Interpretation,
) -> Bool {
  pat.0.any(x => {
    match x.1 {
      NtnTypeVar(((sub, _), _), _) =>
        sub.notation_position is Some(Right) &&
        notation_entry_eq(entry.notation_entry, sub.notation_subentry) &&
        may_capture_cont_after(lev_after, sub.notation_relative_level)
      _ => false
    }
  })
}

///|
/// [update_with_subscope ~flags from_entry (entry, scl) lev_after closed
/// scopes]
fn cext_update_with_subscope(
  flags : @pretyping.ExternFlags,
  from_entry : NotationEntryLevel,
  subscopes : ExtendedSubscopes,
  lev_after : Int32?,
  closed : Bool,
  scopes : Subscopes,
) -> CextAllScopes {
  let (entry, scl) = subscopes
  let side = entry.notation_position
  let lev = if flags.parentheses && side is Some(_) {
    LevelLe(0) // min level
  } else {
    entry.notation_relative_level
  }
  let lev_after = match side {
    Some(Left) => Some(from_entry.notation_level)
    Some(Right) => if closed { None } else { lev_after }
    None => None
  }
  let subentry_ : NotationEntryRelativeLevel = {
    notation_subentry: entry.notation_subentry,
    notation_relative_level: lev,
    notation_position: side,
  }
  ((subentry_, lev_after), scl.concat(scopes))
}

///|
/// [find_entry_coercion_with_application ?non_included custom entry
/// is_empty_extra_args]
fn cext_find_entry_coercion_with_application(
  non_included : Bool,
  custom : NotationEntryRelativeLevel,
  entry : NotationEntryLevel,
  is_empty_extra_args : Bool,
) -> (EntryCoercion, EntryCoercion) raise NoMatch {
  if is_empty_extra_args {
    // We need a direct coercion from custom to entry
    match availability_of_entry_coercion(non_included~, custom, entry) {
      None => raise NoMatch
      Some(coercion) => (coercion, @list.List([]))
    }
  } else {
    // We need a coercion from custom to constr, then from constr to entry
    match availability_of_entry_coercion(custom, constr_lowest_level) {
      None => raise NoMatch
      Some(appcoercion) =>
        match availability_of_entry_coercion(constr_some_level, entry) {
          None => raise NoMatch
          Some(coercion) => (coercion, appcoercion)
        }
    }
  }
}

// ---------------------------------------------------------------------------
// Mapping patterns to cases_pattern_expr

///|
/// [add_patt_for_params ind l]
fn cext_add_patt_for_params(
  ind : @kernel.Inductive,
  l : @list.List[CasesPatternExpr],
) -> @list.List[CasesPatternExpr] {
  if @lib.in_debugger.val {
    l
  } else {
    cext_addn(
      @pretyping.inductive_nparamdecls(@library.Global::env(), ind),
      cext_pmk(None, CPatAtom(None)),
      l,
    )
  }
}

///|
/// [add_cpatt_for_params ind l]
fn cext_add_cpatt_for_params(
  ind : @kernel.Inductive,
  l : @list.List[@pretyping.CasesPattern],
) -> @list.List[@pretyping.CasesPattern] {
  if @lib.in_debugger.val {
    l
  } else {
    cext_addn(
      @pretyping.inductive_nparamdecls(@library.Global::env(), ind),
      cext_patmk(None, PatVar(Anonymous)),
      l,
    )
  }
}

///|
/// [impls_fit] of [drop_implicits_in_patt].
fn cext_impls_fit(
  l : @list.List[CasesPatternExpr],
  imps : @list.List[ImplicitStatus],
  args : @list.List[CasesPatternExpr],
  tags : @list.List[Bool],
) -> @list.List[CasesPatternExpr]? {
  match (imps, args, tags) {
    (Empty, t, _) => Some(l.rev_concat(t))
    (_, Empty, _) => None
    (t, More(hh, tail=tt), More(true, tail=tags)) =>
      cext_impls_fit(l.prepend(hh), t, tt, tags)
    (
      More(h, tail=t),
      More({ v: CPatAtom(None), .. }, tail=tt),
      More(false, tail=tags),
    ) if is_status_implicit(h) => cext_impls_fit(l, t, tt, tags)
    (More(h, tail=t), More({ v: CPatAtom(None), .. }, tail=tt), Empty as tags) if is_status_implicit(
        h,
      ) => cext_impls_fit(l, t, tt, tags)
    (More(h, tail=_), _, _) if is_status_implicit(h) => None
    (More(_, tail=t), More(hh, tail=tt), More(false, tail=tags)) =>
      cext_impls_fit(l.prepend(hh), t, tt, tags)
    (More(_, tail=t), More(hh, tail=tt), Empty as tags) =>
      cext_impls_fit(l.prepend(hh), t, tt, tags)
  }
}

///|
/// [try_impls_fit] of [drop_implicits_in_patt].
fn cext_try_impls_fit(
  flags : @pretyping.ExternFlags,
  imps : @list.List[ImplicitStatus],
  args : @list.List[CasesPatternExpr],
  tags : @list.List[Bool],
) -> @list.List[CasesPatternExpr]? {
  if !parsing_explicit.val && flags.implicits && imps.any(is_status_implicit) {
    // Note: !print_implicits_explicit_args=true not supported for patterns
    None
  } else {
    cext_impls_fit(@list.List([]), imps, args, tags)
  }
}

///|
/// [drop_implicits_in_patt ~flags cst nb_expl ?tags args]
fn cext_drop_implicits_in_patt(
  flags : @pretyping.ExternFlags,
  cst : @kernel.GlobRef,
  nb_expl : Int32,
  args : @list.List[CasesPatternExpr],
  tags~ : @list.List[Bool] = @list.List([]),
) -> @list.List[CasesPatternExpr]? {
  let impl_st = implicits_of_global(cst)
  let impl_data = extract_impargs_data(impl_st)
  if nb_expl == 0 {
    for x in impl_data {
      match cext_try_impls_fit(flags, x.1, args, tags) {
        None => continue
        r => return r
      }
    }
    None
  } else {
    let imps = cext_skipn_at_best(nb_expl, select_stronger_impargs(impl_st))
    cext_try_impls_fit(flags, imps, args, tags)
  }
}

///|
/// [parenthesis_notation ?loc subst]
fn cext_parenthesis_notation(
  loc : @lib.Loc?,
  subst : NotationSubstitution,
) -> ConstrExpr {
  cext_cmk(loc, CNotation(None, mk_ntn_in_constr("( _ )"), subst))
}

///|
/// [parenthesis_pat_notation ?loc subst]
fn cext_parenthesis_pat_notation(
  loc : @lib.Loc?,
  subst : NotationSubstitution,
) -> CasesPatternExpr {
  cext_pmk(
    loc,
    CPatNotation(None, mk_ntn_in_constr("( _ )"), subst, @list.List([])),
  )
}

///|
/// [make_notation_gen loc ntn mknot mkprim destprim subst]
fn[T] cext_make_notation_gen(
  loc : @lib.Loc?,
  ntn : Notation,
  mknot : (@lib.Loc?, Notation, NotationSubstitution) -> T,
  mkprim : (@lib.Loc?, PrimToken) -> T,
  subst : NotationSubstitution,
) -> T {
  match (ntn.ntn_key, subst) {
    ("- _", More(NtnTypeArg(x), tail=Empty)) =>
      match x {
        // Special case to avoid writing "- 3" for e.g. (Z.opp 3)
        NtnTypeArgConstr({ v: CPrim(Number(p)), .. }) if !signed_is_zero(p) =>
          mknot(
            loc,
            ntn,
            @list.List([
              NtnTypeArg(
                NtnTypeArgConstr(cext_parenthesis_notation(loc, subst)),
              ),
            ]),
          )
        NtnTypeArgPattern(({ v: CPatPrim(Number(p)), .. }, Explicit)) if !signed_is_zero(
            p,
          ) =>
          mknot(
            loc,
            ntn,
            @list.List([
              NtnTypeArg(
                NtnTypeArgPattern(
                  (cext_parenthesis_pat_notation(loc, subst), Explicit),
                ),
              ),
            ]),
          )
        _ => mknot(loc, ntn, subst)
      }
    _ =>
      match (decompose_notation_key(ntn), subst) {
        ((InConstrEntry, More(Terminal(x), tail=Empty)), Empty) =>
          match @clib.CString::unquote_coq_string(x) {
            Some(s) => mkprim(loc, PrimToken::String(s))
            None =>
              match NumUnsigned::parse_string(x) {
                Some(n) => mkprim(loc, Number((SPlus, n)))
                None => mknot(loc, ntn, subst)
              }
          }
        (
          (
            InConstrEntry,
            More(Terminal("-"), tail=More(Terminal(x), tail=Empty)),
          ),
          Empty,
        ) =>
          match NumUnsigned::parse_string(x) {
            Some(n) => mkprim(loc, Number((SMinus, n)))
            None => mknot(loc, ntn, subst)
          }
        _ => mknot(loc, ntn, subst)
      }
  }
}

///|
/// [make_notation loc (inscope, ntn) subst]
fn cext_make_notation(
  loc : @lib.Loc?,
  sntn : SpecificNotation,
  subst : NotationSubstitution,
) -> ConstrExpr {
  let (inscope, ntn) = sntn
  cext_make_notation_gen(
    loc,
    ntn,
    (loc, ntn, subst) => cext_cmk(loc, CNotation(Some(inscope), ntn, subst)),
    (loc, p) => cext_cmk(loc, CPrim(p)),
    subst,
  )
}

///|
/// [make_pat_notation ?loc (inscope, ntn) subst]
fn cext_make_pat_notation(
  loc : @lib.Loc?,
  sntn : SpecificNotation,
  subst : NotationSubstitution,
) -> CasesPatternExpr {
  let (inscope, ntn) = sntn
  cext_make_notation_gen(
    loc,
    ntn,
    (loc, ntn, subst) => {
      cext_pmk(loc, CPatNotation(Some(inscope), ntn, subst, @list.List([])))
    },
    (loc, p) => cext_pmk(loc, CPatPrim(p)),
    subst,
  )
}

///|
/// [apply_pat_notation c args]
fn cext_apply_pat_notation(
  c : CasesPatternExpr,
  args : @list.List[CasesPatternExpr],
) -> CasesPatternExpr raise NoMatch {
  if args.is_empty() {
    return c
  }
  match c.v {
    CPatNotation(sc, ntn, subst, Empty) =>
      cext_pmk(c.loc, CPatNotation(sc, ntn, subst, args))
    // TODO: add support for applied primitive token, see also
    // Constrexpr_ops.mkAppPattern
    CPatPrim(_) => raise NoMatch
    // TODO: add support for applied delimited patterns
    CPatDelimiters(_, _, _) => raise NoMatch
    _ => abort("Constrextern.apply_pat_notation")
  }
}

///|
/// [pattern_printable_in_both_syntax ~flags (ind, _ as c)]
fn cext_pattern_printable_in_both_syntax(
  flags : @pretyping.ExternFlags,
  c : @kernel.Constructor,
) -> Bool {
  let impl_st = extract_impargs_data(implicits_of_global(ConstructRef(c)))
  let nb_params = @pretyping.inductive_nparams(@library.Global::env(), c.ind)
  impl_st.any(x => {
    let impls = x.1
    impls.length() >= nb_params &&
    ({
      let (params, args) = cext_chop(nb_params, impls)
      !flags.implicits &&
      params.all(is_status_implicit) &&
      args.all(x => !is_status_implicit(x))
    })
  })
}

///|
/// [ip] of [extern_record_pattern]: raises [NoMatch] when a pattern cannot
/// be given a field name.
fn cext_record_pattern_ip(
  projs : @list.List[@kernel.Constant?],
  args : @list.List[CasesPatternExpr],
  acc : @list.List[(@library.Qualid, CasesPatternExpr)],
) -> @list.List[(@library.Qualid, CasesPatternExpr)] raise {
  match (projs, args) {
    (Empty, Empty) => acc
    (More(proj, tail=q), More(pat, tail~)) => {
      let acc = match (proj, pat) {
        (_, { v: CPatAtom(None), .. }) =>
          // we don't want to have 'x := _' in our patterns
          acc
        (Some(c), _) => {
          let loc = pat.loc
          acc.prepend(
            (
              extern_reference(
                @sorted_set.SortedSet::empty(),
                ConstRef(c),
                loc?,
              ),
              pat,
            ),
          )
        }
        _ => raise NoMatch
      }
      cext_record_pattern_ip(q, tail, acc)
    }
    _ => abort("Constrextern.extern_record_pattern")
  }
}

///|
/// [extern_record_pattern ~flags cstrsp args]
fn cext_extern_record_pattern(
  flags : @pretyping.ExternFlags,
  cstrsp : @kernel.Constructor,
  args : @list.List[CasesPatternExpr],
) -> @list.List[(@library.Qualid, CasesPatternExpr)]? raise {
  if !@pretyping.RecordsFlags::use_record_syntax(flags.records, cstrsp.ind) {
    return None
  }
  guard @pretyping.Structure::find_projections(
      @library.Global::env(),
      cstrsp.ind,
    )
    is Some(projs) else {
    return None
  }
  let l = cext_record_pattern_ip(projs, args, @list.List([])) catch {
    NoMatch | @library.NotFound => return None
    e => raise e
  }
  Some(l.rev())
}

///|
/// [extern_cases_pattern_in_scope ~flags allscopes vars pat]: better to use
/// extern_glob_constr composed with injection/retraction ??
fn cext_extern_cases_pattern_in_scope(
  flags : @pretyping.ExternFlags,
  allscopes : CextAllScopes,
  vars : @sorted_set.SortedSet[String],
  pat : @pretyping.CasesPattern,
) -> CasesPatternExpr raise {
  cext_cases_pattern_prim(flags, allscopes, pat) catch {
    NoMatch =>
      cext_cases_pattern_notation(flags, allscopes, vars, pat) catch {
        NoMatch => cext_cases_pattern_default(flags, allscopes, vars, pat)
        e => raise e
      }
    e => raise e
  }
}

///|
/// First case of [extern_cases_pattern_in_scope]: primitive tokens.
fn cext_cases_pattern_prim(
  flags : @pretyping.ExternFlags,
  allscopes : CextAllScopes,
  pat : @pretyping.CasesPattern,
) -> CasesPatternExpr raise {
  let ((custom, _), scopes) = allscopes
  if @lib.in_debugger.val || flags.raw_literals {
    raise NoMatch
  }
  let (na, p, key) = uninterp_prim_token_cases_pattern(
    print_float=flags.float,
    pat,
    scopes,
  )
  match availability_of_entry_coercion(custom, constr_lowest_level) {
    None => raise NoMatch
    Some(coercion) => {
      let loc = @pretyping.cases_pattern_loc(pat)
      cext_insert_pat_coercion(
        loc,
        coercion,
        cext_insert_pat_alias(
          loc,
          cext_insert_pat_delimiters(loc, cext_pmk(loc, CPatPrim(p)), key),
          na,
        ),
      )
    }
  }
}

///|
/// Second case of [extern_cases_pattern_in_scope]: notations.
fn cext_cases_pattern_notation(
  flags : @pretyping.ExternFlags,
  allscopes : CextAllScopes,
  vars : @sorted_set.SortedSet[String],
  pat : @pretyping.CasesPattern,
) -> CasesPatternExpr raise {
  if @lib.in_debugger.val || !flags.notations {
    raise NoMatch
  }
  cext_extern_notation_pattern(
    flags,
    allscopes,
    vars,
    pat,
    uninterp_cases_pattern_notations(@library.Global::env(), pat),
  )
}

///|
/// Last case of [extern_cases_pattern_in_scope]: variables and
/// constructors.
fn cext_cases_pattern_default(
  flags : @pretyping.ExternFlags,
  allscopes : CextAllScopes,
  vars : @sorted_set.SortedSet[String],
  pat : @pretyping.CasesPattern,
) -> CasesPatternExpr raise {
  let ((custom, _), scopes) = allscopes
  let loc = pat.loc
  match pat.get() {
    PatVar(Name(id)) if entry_has_global(custom) || entry_has_ident(custom) =>
      cext_pmk(loc, CPatAtom(Some(@library.qualid_of_ident(loc?, id))))
    p =>
      match availability_of_entry_coercion(custom, constr_lowest_level) {
        None => raise NoMatch
        Some(coercion) => {
          let allscopes : CextAllScopes = ((constr_some_level, None), scopes)
          let pat = match p {
            PatVar(Name(id)) =>
              cext_pmk(loc, CPatAtom(Some(@library.qualid_of_ident(loc?, id))))
            PatVar(Anonymous) => cext_pmk(loc, CPatAtom(None))
            PatCstr(cstrsp, args, na) => {
              let args = args.map(a => {
                cext_extern_cases_pattern_in_scope(flags, allscopes, vars, a)
              })
              let p : CasesPatternExprR = match
                cext_extern_record_pattern(flags, cstrsp, args) {
                Some(l) => CPatRecord(l)
                None => {
                  let c = extern_reference(vars, ConstructRef(cstrsp))
                  let full_args = cext_add_patt_for_params(cstrsp.ind, args)
                  let drop = (n : Int32) => {
                    // OCaml: [try constructor_alltags ... with _ when
                    // !Flags.in_debugger -> []]; the lookups that would
                    // raise are checked up front.
                    let tags = cext_constructor_alltags_debug(cstrsp)
                    let tags = cext_skipn_at_best(n, tags)
                    let args = cext_skipn_at_best(n, full_args)
                    match
                      cext_drop_implicits_in_patt(
                        flags,
                        ConstructRef(cstrsp),
                        n,
                        args,
                        tags~,
                      ) {
                      Some(true_args) => CPatCstr(c, None, true_args)
                      None => CPatCstr(c, Some(full_args), @list.List([]))
                    }
                  }
                  if get_asymmetric_patterns() {
                    if cext_pattern_printable_in_both_syntax(flags, cstrsp) {
                      CPatCstr(c, None, args)
                    } else if get_asymmetric_patterns_no_implicits() {
                      CPatCstr(c, Some(full_args), @list.List([]))
                    } else {
                      drop(
                        @pretyping.inductive_nparamdecls(
                          @library.Global::env(),
                          cstrsp.ind,
                        ),
                      )
                    }
                  } else {
                    drop(0)
                  }
                }
              }
              cext_insert_pat_alias(loc, cext_pmk(loc, p), na)
            }
          }
          cext_insert_pat_coercion(None, coercion, pat)
        }
      }
  }
}

///|
/// The substitution of a cases-pattern notation, as returned by
/// [match_notation_constr_cases_pattern].
type CextPatSubst = @sorted_map.SortedMap[
  String,
  NotationArgType[@pretyping.GlobConstr, @pretyping.CasesPattern, Unit],
]

///|
/// [apply_notation_to_pattern ?loc ~flags gr (subst, (no_implicit,
/// nb_to_drop, more_args)) allscopes vars pat rule]
fn cext_apply_notation_to_pattern(
  loc : @lib.Loc?,
  flags : @pretyping.ExternFlags,
  gr : @kernel.GlobRef,
  matched : (CextPatSubst, (Bool, Int32, @list.List[@pretyping.CasesPattern])),
  allscopes : CextAllScopes,
  vars : @sorted_set.SortedSet[String],
  pat : Interpretation,
  rule : InterpRule,
) -> CasesPatternExpr raise {
  let (subst, (no_implicit, nb_to_drop, more_args)) = matched
  let ((custom, lev_after), scopes) = allscopes
  let lev_after = if more_args.is_empty() { lev_after } else { Some(app_level) }
  let extra_args = {
    let subscopes = find_arguments_scope(@library.Global::env(), gr)
    let more_args_scopes = cext_skipn_opt(nb_to_drop, subscopes)
    let more_args = cext_fill_arg_scopes(more_args, more_args_scopes, scopes)
    let more_args = more_args.map(x => {
      cext_extern_cases_pattern_in_scope(flags, x.1, vars, x.0)
    })
    let has_list = subst.values().any(a => a is NtnTypeArgList(_))
    if get_asymmetric_patterns() || has_list {
      more_args
    } else if no_implicit {
      more_args
    } else {
      match cext_drop_implicits_in_patt(flags, gr, nb_to_drop, more_args) {
        Some(true_args) => true_args
        None => raise NoMatch
      }
    }
  }
  match rule {
    NotationRule(specific_ntn) => {
      let (_, ntn) = specific_ntn
      let entry = {
        let entry = level_of_notation(ntn).0
        if cext_overlap_right_left(entry, lev_after, pat) {
          { ..entry, notation_level: 2147483647, }
        } else {
          entry
        }
      }
      let (coercion, appcoercion) = cext_find_entry_coercion_with_application(
        false,
        custom,
        entry,
        extra_args.is_empty(),
      )
      let closed = !coercion.is_empty()
      match availability_of_notation(specific_ntn, scopes) {
        // Uninterpretation is not allowed in current context
        None => raise NoMatch
        // Uninterpretation is allowed in current context
        Some((scopt, key)) => {
          let scopes_ = scopt.concat(subscopes_unbounded(scopes))
          let fullscopes = (entry, lev_after, closed, scopes_, vars)
          let subst = pat.0.map(x => {
            let (id, typ) = x
            let a = match subst.get(id) {
              Some(a) => a
              None => raise NoMatch
            }
            cext_extern_cases_pattern_notation_substitution(
              flags, fullscopes, typ, a,
            )
          })
          cext_insert_pat_coercion(
            None,
            appcoercion,
            cext_insert_pat_delimiters(
              loc,
              cext_apply_pat_notation(
                cext_insert_pat_coercion(
                  None,
                  coercion,
                  cext_make_pat_notation(loc, specific_ntn, subst),
                ),
                extra_args,
              ),
              key,
            ),
          )
        }
      }
    }
    AbbrevRule(kn) =>
      match availability_of_entry_coercion(custom, constr_lowest_level) {
        None => raise NoMatch
        Some(coercion) => {
          let qid = @library.Nametab::shortest_qualid_of_abbreviation(
            loc?,
            vars,
            kn,
          )
          let fullscopes = (
            constr_lowest_level,
            lev_after,
            false,
            subscopes_unbounded(scopes),
            vars,
          )
          let subst = pat.0.map(x => {
            let (id, typ) = x
            let arg = match subst.get(id) {
              Some(a) => a
              None => raise NoMatch
            }
            cext_extern_cases_pattern_notation_substitution(
              flags, fullscopes, typ, arg,
            )
          })
          let l1 = subst.map(a => {
            match a {
              NtnTypeArg(NtnTypeArgPattern((c, _))) => c
              _ => abort("Constrextern.apply_notation_to_pattern")
            }
          })
          cext_insert_pat_coercion(
            loc,
            coercion,
            cext_pmk(loc, CPatCstr(qid, None, l1.rev_concat(extra_args))),
          )
        }
      }
  }
}

///|
/// [extern_notation_pattern ~flags allscopes vars t rules]
fn cext_extern_notation_pattern(
  flags : @pretyping.ExternFlags,
  allscopes : CextAllScopes,
  vars : @sorted_set.SortedSet[String],
  t : @pretyping.CasesPattern,
  rules : @list.List[NotationRule],
) -> CasesPatternExpr raise {
  for rule in rules {
    let keyrule = rule.not_rule
    let pat = rule.not_patt
    let r = (fn() -> CasesPatternExpr raise {
      if is_printing_inactive_rule(keyrule, pat) {
        raise NoMatch
      }
      let loc = t.loc
      match t.get() {
        PatCstr(cstr, args, na) => {
          let t = if na is Anonymous {
            t
          } else {
            cext_patmk(loc, PatCstr(cstr, args, Anonymous))
          }
          let p = cext_apply_notation_to_pattern(
            loc,
            flags,
            ConstructRef(cstr),
            match_notation_constr_cases_pattern(t, pat),
            allscopes,
            vars,
            pat,
            keyrule,
          )
          cext_insert_pat_alias(loc, p, na)
        }
        PatVar(Anonymous) => cext_pmk(loc, CPatAtom(None))
        PatVar(Name(id)) =>
          cext_pmk(loc, CPatAtom(Some(@library.qualid_of_ident(loc?, id))))
      }
    })() catch {
      NoMatch => continue
      e => raise e
    }
    return r
  }
  raise NoMatch
}

///|
/// [extern_cases_pattern_notation_substitution_arg ~flags (entry,
/// lev_after, closed, scopes', vars) subscopes typ arg]
fn cext_extern_cases_pattern_notation_substitution_arg(
  flags : @pretyping.ExternFlags,
  fullscopes : (
    NotationEntryLevel,
    Int32?,
    Bool,
    Subscopes,
    @sorted_set.SortedSet[String],
  ),
  subscopes : ExtendedSubscopes,
  typ : NotationVarKind,
  arg : NotationArgKind[@pretyping.GlobConstr, @pretyping.CasesPattern, Unit],
) -> NotationArgTypeExpr raise {
  let (entry, lev_after, closed, scopes_, vars) = fullscopes
  let scopes = cext_update_with_subscope(
    flags, entry, subscopes, lev_after, closed, scopes_,
  )
  match (typ, arg) {
    (
      NtnTypeVarConstr(NtnConstrForConstrAndPatternForPattern)
      | NtnTypeVarPattern(_),
      NtnTypeArgPattern(c),
    ) =>
      NtnTypeArg(
        NtnTypeArgPattern(
          (cext_extern_cases_pattern_in_scope(flags, scopes, vars, c), Explicit),
        ),
      )
    (NtnTypeVarBinders(_), NtnTypeArgBinders(_)) =>
      abort("Unexpected binders in pattern notation.")
    _ => abort("Constrextern: ill-typed pattern notation substitution")
  }
}

///|
/// [extern_cases_pattern_notation_substitution ~flags fullscopes typ arg]
fn cext_extern_cases_pattern_notation_substitution(
  flags : @pretyping.ExternFlags,
  fullscopes : (
    NotationEntryLevel,
    Int32?,
    Bool,
    Subscopes,
    @sorted_set.SortedSet[String],
  ),
  typ : NotationVarType,
  arg : NotationArgType[@pretyping.GlobConstr, @pretyping.CasesPattern, Unit],
) -> NotationArgTypeExpr raise {
  match (typ, arg) {
    (NtnTypeVar((scopes, _), typ), NtnTypeArg(c)) =>
      cext_extern_cases_pattern_notation_substitution_arg(
        flags, fullscopes, scopes, typ, c,
      )
    (NtnTypeVarList(typ), NtnTypeArgList(l)) =>
      NtnTypeArgList(
        l.map(a => {
          cext_extern_cases_pattern_notation_substitution(
            flags, fullscopes, typ, a,
          )
        }),
      )
    (NtnTypeVarTuple(typl), NtnTypeArgTuple(l)) =>
      NtnTypeArgTuple(
        cext_map2(
          (t, a) => {
            cext_extern_cases_pattern_notation_substitution(
              flags, fullscopes, t, a,
            )
          },
          typl,
          l,
        ),
      )
    _ => abort("Constrextern: ill-typed pattern notation substitution")
  }
}

///|
/// [extern_notation_ind_pattern ~flags allscopes vars ind args rules]
fn cext_extern_notation_ind_pattern(
  flags : @pretyping.ExternFlags,
  allscopes : CextAllScopes,
  vars : @sorted_set.SortedSet[String],
  ind : @kernel.Inductive,
  args : @list.List[@pretyping.CasesPattern],
  rules : @list.List[NotationRule],
) -> CasesPatternExpr raise {
  for rule in rules {
    let keyrule = rule.not_rule
    let pat = rule.not_patt
    let r = (fn() -> CasesPatternExpr raise {
      if is_printing_inactive_rule(keyrule, pat) {
        raise NoMatch
      }
      cext_apply_notation_to_pattern(
        None,
        flags,
        IndRef(ind),
        match_notation_constr_ind_pattern(ind, args, pat),
        allscopes,
        vars,
        pat,
        keyrule,
      )
    })() catch {
      NoMatch => continue
      e => raise e
    }
    return r
  }
  raise NoMatch
}

///|
/// [extern_ind_pattern_in_scope ~flags allscopes vars ind args]
fn cext_extern_ind_pattern_in_scope(
  flags : @pretyping.ExternFlags,
  allscopes : CextAllScopes,
  vars : @sorted_set.SortedSet[String],
  ind : @kernel.Inductive,
  args : @list.List[@pretyping.CasesPattern],
) -> CasesPatternExpr raise {
  // pboutill: There are letins in pat which is incompatible with notations
  // and not explicit application.
  if @lib.in_debugger.val {
    let c = extern_reference(vars, IndRef(ind))
    let args = args.map(a => {
      cext_extern_cases_pattern_in_scope(flags, allscopes, vars, a)
    })
    cext_pmk(None, CPatCstr(c, Some(args), @list.List([])))
  } else {
    let env = @library.Global::env()
    (fn() -> CasesPatternExpr raise {
      if !flags.notations || @pretyping.inductive_has_local_defs(env, ind) {
        raise NoMatch
      }
      cext_extern_notation_ind_pattern(
        flags,
        allscopes,
        vars,
        ind,
        args,
        uninterp_ind_pattern_notations(env, ind),
      )
    })() catch {
      NoMatch => {
        let c = extern_reference(vars, IndRef(ind))
        let args = args.map(a => {
          cext_extern_cases_pattern_in_scope(flags, allscopes, vars, a)
        })
        let tags = @pretyping.inductive_alltags(env, ind)
        match cext_drop_implicits_in_patt(flags, IndRef(ind), 0, args, tags~) {
          Some(true_args) => cext_pmk(None, CPatCstr(c, None, true_args))
          None => cext_pmk(None, CPatCstr(c, Some(args), @list.List([])))
        }
      }
      e => raise e
    }
  }
}

///|
/// [extern_cases_pattern ~flags vars p]
pub fn extern_cases_pattern(
  flags~ : @pretyping.ExternFlags,
  vars : @sorted_set.SortedSet[String],
  p : @pretyping.CasesPattern,
) -> CasesPatternExpr raise {
  cext_extern_cases_pattern_in_scope(
    flags,
    ((constr_some_level, None), @list.List([])),
    vars,
    p,
  )
}

// ---------------------------------------------------------------------------
// Externalising applications

///|
/// [constr_expr Lazy.t]: a memoizing thunk.
priv struct CextLazy {
  mut value : ConstrExpr?
  mut error : Error?
  thunk : () -> ConstrExpr raise
}

///|
fn CextLazy::make(thunk : () -> ConstrExpr raise) -> CextLazy {
  { value: None, error: None, thunk, }
}

///|
/// [Lazy.force]
fn CextLazy::force(self : CextLazy) -> ConstrExpr raise {
  if self.value is Some(v) {
    return v
  }
  if self.error is Some(e) {
    raise e
  }
  let v = (self.thunk)() catch {
    e => {
      self.error = Some(e)
      raise e
    }
  }
  self.value = Some(v)
  v
}

///|
/// [occur_name na aty]
fn cext_occur_name(na : @kernel.Name, aty : ConstrExpr) -> Bool {
  match na {
    Name(id) => occur_var_constr_expr(id, aty)
    Anonymous => false
  }
}

///|
/// [is_gvar id c]
fn cext_is_gvar(id : String, c : @pretyping.GlobConstr) -> Bool {
  match c.get() {
    GVar(id_) => id == id_
    _ => false
  }
}

///|
/// [is_projection ~flags nargs r]
fn cext_is_projection(
  flags : @pretyping.ExternFlags,
  nargs : Int32,
  r : @kernel.GlobRef,
) -> Int32? {
  if !@lib.in_debugger.val && flags.projections {
    match r {
      ConstRef(c) =>
        match
          @pretyping.Structure::projection_nparams(@library.Global::env(), c) {
          None => None
          Some(np) => {
            let n = np + 1
            if n <= nargs {
              Some(n)
            } else {
              None
            }
          }
        }
      _ => None
    }
  } else {
    None
  }
}

///|
/// [is_hole]
fn cext_is_hole(c : ConstrExprR) -> Bool {
  c is (CHole(_) | CEvar(_, _))
}

///|
/// [isCRef_no_univ]
fn cext_is_cref_no_univ(c : ConstrExprR) -> Bool {
  c is CRef(_, None)
}

///|
/// [is_significant_implicit a]
fn cext_is_significant_implicit(a : ConstrExpr) -> Bool {
  !cext_is_hole(a.v)
}

///|
/// [is_needed_for_correct_partial_application tail imp]
fn[A] cext_is_needed_for_correct_partial_application(
  tail : @list.List[A],
  imp : ImplicitStatus,
) -> Bool {
  tail.is_empty() && !maximal_insertion_of(imp)
}

///|
/// [adjust_implicit_arguments ~flags inctx n args impls]: take a list of
/// arguments starting at position [q] and their implicit status; decide
/// for each implicit argument if it skipped or made explicit; if the
/// removal of implicit arguments is not possible, raise [Expl]. [inctx]
/// tells if the term is in a context which will enforce the external type;
/// [n] is the total number of arguments block to which the [args] belong.
fn cext_adjust_implicit_arguments(
  flags : @pretyping.ExternFlags,
  inctx : Bool,
  n : Int32,
  args : @list.List[CextLazy],
  impls : @list.List[ImplicitStatus],
) -> @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)] raise {
  match (args, impls) {
    (More(a, tail=args), More(imp, tail=impls)) if is_status_implicit(imp) => {
      let tail = cext_adjust_implicit_arguments(flags, inctx, n, args, impls)
      let visible = (flags.implicits && flags.implicits_explicit_args) ||
        cext_is_needed_for_correct_partial_application(tail, imp) ||
        (
          flags.implicits_defensive &&
          !is_inferable_implicit(inctx, n, imp) &&
          cext_is_significant_implicit(a.force())
        )
      if visible {
        tail.prepend((a.force(), Some(@lib.CAst::make(explicitation(imp)))))
      } else {
        tail
      }
    }
    (More(a, tail=args), More(_, tail=impls)) => {
      let tail = cext_adjust_implicit_arguments(flags, inctx, n, args, impls)
      tail.prepend((a.force(), None))
    }
    // In case of polymorphism
    (args, Empty) => args.map(a => (a.force(), None))
    (Empty, More(imp, tail=_)) if is_status_implicit(imp) &&
      maximal_insertion_of(imp) =>
      // The non-explicit application cannot be parsed back with the same
      // type
      raise CextExpl
    (Empty, _) => @list.List([])
  }
}

///|
/// [extern_projection ~flags inctx f nexpectedparams args impls]
fn cext_extern_projection(
  flags : @pretyping.ExternFlags,
  inctx : Bool,
  f : (@library.Qualid, InstanceExpr?),
  nexpectedparams : Int32,
  args : @list.List[CextLazy],
  impls : @list.List[ImplicitStatus],
) -> ConstrExprR raise {
  let (args1, args2) = cext_chop(nexpectedparams + 1, args)
  let nextraargs = args2.length()
  let (impl1, impl2) = impargs_for_proj(nexpectedparams~, nextraargs~, impls)
  let n = nexpectedparams + 1 + nextraargs
  let args1 = cext_adjust_implicit_arguments(flags, inctx, n, args1, impl1)
  let args2 = cext_adjust_implicit_arguments(flags, inctx, n, args2, impl2)
  let ((c1, expl), args1) = cext_sep_last(args1)
  if expl is Some(_) {
    abort("Constrextern.extern_projection: explicit projected argument")
  }
  let c = CProj(false, f, args1, c1)
  if args2.is_empty() {
    c
  } else {
    CApp(cext_cmk(None, c), args2)
  }
}

///|
/// [is_start_implicit]
fn cext_is_start_implicit(impls : @list.List[ImplicitStatus]) -> Bool {
  match impls {
    More(imp, tail=_) => is_status_implicit(imp) && maximal_insertion_of(imp)
    Empty => false
  }
}

///|
/// [ip] of [extern_record]: raises [NoMatch] when the constructor is not
/// complete.
fn cext_record_ip(
  projs : @list.List[@pretyping.StructureProjection],
  args : @list.List[CextLazy],
  acc : @list.List[(@library.Qualid, ConstrExpr)],
) -> @list.List[(@library.Qualid, ConstrExpr)] raise {
  match projs {
    Empty => acc
    More({ proj_body: None, .. }, tail=_) => raise NoMatch
    More({ proj_body: Some(_), proj_true: false, .. }, tail=q) =>
      // we don't want to print locals
      cext_record_ip(q, args, acc)
    More({ proj_body: Some(c), proj_true: true, .. }, tail=q) =>
      match args {
        // we give up since the constructor is not complete
        Empty => raise NoMatch
        More(arg, tail~) => {
          let arg = arg.force()
          let loc = arg.loc
          let ref_ = extern_reference(
            @sorted_set.SortedSet::empty(),
            ConstRef(c),
            loc?,
          )
          cext_record_ip(q, tail, acc.prepend((ref_, arg)))
        }
      }
  }
}

///|
/// [extern_record ~flags ref args]
fn cext_extern_record(
  flags : @pretyping.ExternFlags,
  ref_ : @kernel.GlobRef,
  args : @list.List[CextLazy],
) -> @list.List[(@library.Qualid, ConstrExpr)]? raise {
  guard ref_ is ConstructRef(cstrsp) else { return None }
  if !@pretyping.RecordsFlags::use_record_syntax(flags.records, cstrsp.ind) {
    return None
  }
  guard @pretyping.Structure::find(@library.Global::env(), cstrsp.ind)
    is Some(struc) else {
    return None
  }
  let projs = struc.projections
  if args.length() < struc.nparams {
    return None
  }
  let args = args.drop(struc.nparams)
  let l = cext_record_ip(projs, args, @list.List([])) catch {
    NoMatch | @library.NotFound => return None
    e => raise e
  }
  Some(l.rev())
}

///|
/// [extern_global impls f us]
fn cext_extern_global(
  impls : @list.List[ImplicitStatus],
  f : @library.Qualid,
  us : InstanceExpr?,
) -> ConstrExprR {
  if !parsing_explicit.val && cext_is_start_implicit(impls) {
    CAppExpl((f, us), @list.List([]))
  } else {
    CRef(f, us)
  }
}

///|
/// [extern_applied_ref ~flags inctx impls (cf, f) us args]: implicit args
/// indexes are in ascending order; [inctx] is useful only if there is a
/// last argument to be deduced from ctxt.
fn cext_extern_applied_ref(
  flags : @pretyping.ExternFlags,
  inctx : Bool,
  impls : @list.List[ImplicitStatus],
  cff : (@kernel.GlobRef, @library.Qualid),
  us : InstanceExpr?,
  args : @list.List[CextLazy],
) -> ConstrExprR raise {
  let (cf, f) = cff
  (fn() -> ConstrExprR raise {
    if !parsing_explicit.val &&
      flags.implicits &&
      !flags.implicits_explicit_args &&
      impls.any(is_status_implicit) {
      raise CextExpl
    }
    let impls = if parsing_explicit.val { @list.List([]) } else { impls }
    let n = args.length()
    let ref_ = CRef(f, us)
    let r = cext_cmk(None, ref_)
    let ip = cext_is_projection(flags, n, cf)
    match ip {
      Some(i) =>
        // [t.(f args1) args2] projection-style notation
        cext_extern_projection(flags, inctx, (f, us), i - 1, args, impls)
      None => {
        let args = cext_adjust_implicit_arguments(flags, inctx, n, args, impls)
        if args.is_empty() {
          ref_
        } else {
          CApp(r, args)
        }
      }
    }
  })() catch {
    CextExpl => {
      // A [@f args] node
      let args = args.map(a => a.force())
      match cext_is_projection(flags, args.length(), cf) {
        Some(n) => {
          let args = args.map(c => (c, (None : @lib.CAst[Explicitation]?)))
          let (args1, args2) = cext_chop(n, args)
          let ((c1, _), args1) = cext_sep_last(args1)
          let c = CProj(true, (f, us), args1, c1)
          if args2.is_empty() {
            c
          } else {
            CApp(cext_cmk(None, c), args2)
          }
        }
        None => CAppExpl((f, us), args)
      }
    }
    e => raise e
  }
}

///|
/// [application_style]
priv enum CextApplicationStyle {
  UseCApp(@list.List[(ConstrExpr, @lib.CAst[Explicitation]?)])
  UseCAppExpl(@list.List[CextLazy])
}

///|
/// [is_empty_extra_args]
fn cext_is_empty_extra_args(s : CextApplicationStyle) -> Bool {
  match s {
    UseCApp(extra_args) => extra_args.is_empty()
    UseCAppExpl(extra_args) => extra_args.is_empty()
  }
}

///|
/// [extern_applied_abbreviation (cf, f) abbrevargs style]
fn cext_extern_applied_abbreviation(
  cff : (ConstrExprR, @library.Qualid),
  abbrevargs : @list.List[ConstrExpr],
  style : CextApplicationStyle,
) -> ConstrExprR raise {
  let (cf, f) = cff
  match style {
    UseCApp(extraargs) => {
      let abbrevargs = abbrevargs.map(a => {
        (a, (None : @lib.CAst[Explicitation]?))
      })
      let args = abbrevargs.concat(extraargs)
      if args.is_empty() {
        cf
      } else {
        CApp(cext_cmk(None, cf), args)
      }
    }
    UseCAppExpl(extraargs) => {
      let args = abbrevargs.concat(extraargs.map(a => a.force()))
      CAppExpl((f, None), args)
    }
  }
}

///|
/// [mkFlattenedCApp (head, args)]
fn cext_mk_flattened_capp(
  head : ConstrExpr,
  args : @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
) -> ConstrExprR {
  match head.v {
    CApp(g, args_) =>
      // may happen with notations for a prefix of an n-ary application
      // or after removal of a coercion to funclass
      CApp(g, args_.concat(args))
    h => if args.is_empty() { h } else { CApp(head, args) }
  }
}

///|
/// [extern_applied_notation f style]
fn cext_extern_applied_notation(
  f : ConstrExpr,
  style : CextApplicationStyle,
) -> ConstrExprR raise NoMatch {
  match style {
    UseCApp(args) => cext_mk_flattened_capp(f, args)
    UseCAppExpl(_) => raise NoMatch // No @f for notations
  }
}

///|
/// [match_coercion_app c]
fn cext_match_coercion_app(
  c : @pretyping.GlobConstr,
) -> (@lib.Loc?, @kernel.GlobRef, @list.List[@pretyping.GlobConstr])? {
  match c.get() {
    GApp(r, args) =>
      match r.get() {
        GRef(r, _) => Some((c.loc, r, args))
        _ => None
      }
    _ => None
  }
}

///|
/// [remove_one_coercion ~flags inctx c]
fn cext_remove_one_coercion(
  flags : @pretyping.ExternFlags,
  inctx : Bool,
  c : @pretyping.GlobConstr,
) -> (Int32, Bool, @pretyping.GlobConstr)? {
  match cext_match_coercion_app(c) {
    Some((loc, r, args)) if !flags.coercions => {
      let nargs = args.length()
      let hidden = @pretyping.hide_coercion(r) catch {
        @library.NotFound => return None
      }
      match hidden {
        Some(nparams) if ({
            let inctx = inctx ||
              // coercion to funclass implying being in context
              nparams + 1 < nargs
            nparams < nargs && inctx
          }) => {
          // We skip the coercion
          let l = cext_skipn(nparams, args)
          let (a, l) = match l {
            More(a, tail=l) => (a, l)
            Empty => abort("Constrextern.remove_one_coercion")
          }
          // Don't flatten App's in case of funclass so that (atomic)
          // notations on [a] work; should be compatible since printer does
          // not care whether App's are collapsed or not and notations with
          // an implicit coercion using funclass either would have already
          // been confused with ordinary application or would have need a
          // surrounding context and the coercion to funclass would have
          // been made explicit to match
          let a_ = if l.is_empty() { a } else { cext_gmk(loc, GApp(a, l)) }
          let inctx = inctx || !l.is_empty()
          Some((nparams + 1, inctx, a_))
        }
        _ => None
      }
    }
    _ => None
  }
}

///|
/// [flatten_application c]
fn cext_flatten_application(c : @pretyping.GlobConstr) -> @pretyping.GlobConstr {
  match c.get() {
    GApp(f, l) =>
      match f.get() {
        GApp(a, l_) => {
          let loc = c.loc
          cext_flatten_application(cext_gmk(loc, GApp(a, l_.concat(l))))
        }
        _ => c
      }
    _ => c
  }
}

///|
/// [same_binder_type ty nal c]
fn[A] cext_same_binder_type(
  ty : @pretyping.GlobConstr,
  nal : @list.List[A],
  c : @pretyping.GlobConstr,
) -> Bool {
  match (nal, c.get()) {
    (More(_), GProd(_, _, _, ty_, _) | GLambda(_, _, _, ty_, _)) =>
      @pretyping.glob_constr_eq(ty, ty_)
    (Empty, _) => true
    _ => abort("Constrextern.same_binder_type")
  }
}

// ---------------------------------------------------------------------------
// Mapping glob_constr to numerals (in presence of coercions, choose the one
// with no delimiter if possible)

///|
/// [extern_possible_prim_token ~flags ((custom, _), scopes) r]
fn cext_extern_possible_prim_token(
  flags : @pretyping.ExternFlags,
  allscopes : CextAllScopes,
  r : @pretyping.GlobConstr,
) -> ConstrExpr raise {
  let ((custom, _), scopes) = allscopes
  if flags.raw_literals {
    raise NoMatch
  }
  let (n, key) = uninterp_prim_token(print_float=flags.float, r, scopes)
  match availability_of_entry_coercion(custom, constr_lowest_level) {
    None => raise NoMatch
    Some(coercion) =>
      cext_insert_entry_coercion(
        None,
        coercion,
        cext_insert_delimiters(
          cext_cmk(@pretyping.loc_of_glob_constr(r), CPrim(n)),
          key,
        ),
      )
  }
}

///|
/// [filter_enough_applied nargs l]: this is to ensure that notations for
/// coercions are used only when the coercion is fully applied; not
/// explicitly done yet, but we could also expect that the notation is
/// exactly talking about the coercion.
fn cext_filter_enough_applied(
  nargs : Int32?,
  l : @list.List[NotationRule],
) -> @list.List[NotationRule] {
  match nargs {
    None => l
    Some(nargs) =>
      l.filter(rule => {
        match rule.not_status {
          AppBoundedNotation(n) => n >= nargs
          AppUnboundedNotation | NotAppNotation => false
        }
      })
  }
}

///|
/// [extern_prim_token_delimiter_if_required n key_n scope_n scopes]: helper
/// function for safe and optimal printing of primitive tokens such as
/// those for Int63.
fn cext_extern_prim_token_delimiter_if_required(
  n : PrimToken,
  key_n : String,
  scope_n : String,
  scopes : Subscopes,
) -> ConstrExprR {
  match availability_of_prim_token(n, scope_n, scopes) {
    Some(None) => CPrim(n)
    None => CDelimiters(DelimUnboundedScope, key_n, cext_cmk(None, CPrim(n)))
    Some(Some(key)) =>
      CDelimiters(DelimUnboundedScope, key, cext_cmk(None, CPrim(n)))
  }
}

// ---------------------------------------------------------------------------
// Mapping decl

///|
/// [extended_glob_local_binder_of_decl ?loc u]
fn cext_extended_glob_local_binder_of_decl(
  loc : @lib.Loc?,
  decl : @pretyping.GlobDecl,
) -> @pretyping.ExtendedGlobLocalBinder {
  let b : @pretyping.ExtendedGlobLocalBinderR = match decl {
    (p, r, bk, None, t) => GLocalAssum(p, r, bk, t)
    (p, r, bk, Some(x), t) => {
      if !(bk is Explicit) {
        abort("Constrextern.extended_glob_local_binder_of_decl")
      }
      match t.get() {
        GHole(GNamedHole(_, _)) => GLocalDef(p, r, x, Some(t))
        GHole(_) => GLocalDef(p, r, x, None)
        _ => GLocalDef(p, r, x, Some(t))
      }
    }
  }
  @lib.DAst::make(b, loc?)
}

///|
/// [glob_constr_of_local_binder_expr pat]
fn cext_glob_constr_of_local_binder_expr(
  pat : @pretyping.ExtendedGlobLocalBinder,
) -> @list.List[@pretyping.GlobConstr] raise {
  match pat.get() {
    GLocalPattern((disjpat, _), _, _, _) =>
      disjpat.map(p => {
        @pretyping.glob_constr_of_cases_pattern(@library.Global::env(), p)
      })
    GLocalAssum(Anonymous, _, _, t) => {
      let hole = cext_gmk(None, GHole(GBinderType(Anonymous)))
      @list.List([cext_gmk(None, GCast(hole, Some(DEFAULTcast), t))])
    }
    GLocalAssum(Name(id), _, _, t) =>
      @list.List([
        cext_gmk(None, GCast(cext_gmk(None, GVar(id)), Some(DEFAULTcast), t)),
      ])
    GLocalDef(_, _, _, _) => raise NoMatch
  }
}

///|
/// [glob_constr_of_disjunctive_cases_pattern]
fn cext_glob_constr_of_disjunctive_cases_pattern(
  l : @list.List[@pretyping.CasesPattern],
) -> @pretyping.GlobConstr raise {
  match l {
    More(pat, tail=Empty) =>
      @pretyping.glob_constr_of_cases_pattern(@library.Global::env(), pat)
    _ => raise NoMatch
  }
}

// ---------------------------------------------------------------------------
// Mapping special floats

///|
/// [qualid_of_ref n] (copied from notation.ml as it's not exported).
fn cext_qualid_of_ref(n : String) -> @library.Qualid raise {
  @library.Nametab::shortest_qualid_of_global(
    @sorted_set.SortedSet::empty(),
    @library.lib_ref(n),
  )
}

///|
/// [extern_float f scopes]
fn cext_extern_float(f : Double, scopes : Subscopes) -> ConstrExprR raise {
  if @kernel.float64_is_nan(f) {
    CRef(cext_qualid_of_ref("num.float.nan"), None)
  } else if @kernel.float64_is_infinity(f) {
    CRef(cext_qualid_of_ref("num.float.infinity"), None)
  } else if @kernel.float64_is_neg_infinity(f) {
    CRef(cext_qualid_of_ref("num.float.neg_infinity"), None)
  } else {
    let n = signed_of_string(@kernel.float64_to_hex_string(f))
    cext_extern_prim_token_delimiter_if_required(
      Number(n),
      "float",
      "float_scope",
      scopes,
    )
  }
}

// ---------------------------------------------------------------------------
// Mapping glob_constr to constr_expr

///|
/// [extern_env ~flags env sigma]
pub fn extern_env(
  flags~ : @pretyping.ExternFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> ExternEnv {
  { vars: @engine.vars_of_env(env), uvars: sigma.universe_binders(), flags, }
}

///|
/// [empty_extern_env ~flags] (probably shouldn't be used).
pub fn empty_extern_env(flags~ : @pretyping.ExternFlags) -> ExternEnv {
  { vars: @sorted_set.SortedSet::empty(), uvars: @engine.empty_binders, flags, }
}

///|
/// [on_eenv_vars f eenv]
fn cext_on_eenv_vars(
  f : (@sorted_set.SortedSet[String]) -> @sorted_set.SortedSet[String],
  eenv : ExternEnv,
) -> ExternEnv {
  { ..eenv, vars: f(eenv.vars), }
}

///|
/// [extern_glob_sort_name uvars n]
fn cext_extern_glob_sort_name(
  uvars : @engine.UniverseBinders,
  n : @pretyping.GlobSortName,
) -> SortNameExpr {
  match n {
    GSProp => CSProp
    GProp => CProp
    GSet => CSet
    GLocalUniv(u) => CType(@library.qualid_of_lident(u))
    GRawUniv(u) => CRawType(u)
    GUniv(u) =>
      match @engine.qualid_of_level(uvars, u) {
        Some(qid) => CType(qid)
        None => CRawType(u)
      }
  }
}

///|
/// [extern_glob_quality uvars q]
fn cext_extern_glob_quality(
  uvars : @engine.UniverseBinders,
  q : @pretyping.GlobQuality,
) -> QualityExpr {
  match q {
    GLocalQVar({ v: Anonymous, loc, }) => CQAnon(loc)
    GLocalQVar({ v: Name(id), loc, }) =>
      CQVar(@library.qualid_of_ident(loc?, id))
    GRawQVar(q) => CRawQuality(QVar(q))
    GQuality(q) =>
      match @engine.qualid_of_quality(uvars, q) {
        Some(qid) => CQVar(qid)
        None => CRawQuality(q)
      }
  }
}

///|
/// [extern_relevance uvars r]
fn cext_extern_relevance(
  uvars : @engine.UniverseBinders,
  r : @pretyping.GlobRelevance,
) -> RelevanceExpr {
  match r {
    GRelevant => CRelevant
    GIrrelevant => CIrrelevant
    GRelevanceVar(q) => CRelevanceVar(cext_extern_glob_quality(uvars, q))
  }
}

///|
/// [extern_relevance_info uvars r]
fn cext_extern_relevance_info(
  uvars : @engine.UniverseBinders,
  r : @pretyping.GlobRelevance?,
) -> RelevanceExpr? {
  r.map(r => cext_extern_relevance(uvars, r))
}

///|
/// [extern_glob_sort uvars (q, l)]
fn cext_extern_glob_sort(
  uvars : @engine.UniverseBinders,
  s : @pretyping.GlobSort,
) -> SortExpr {
  let (q, l) = s
  (
    q.map(q => cext_extern_glob_quality(uvars, q)),
    @pretyping.map_glob_sort_gen(
      (l : @list.List[(@pretyping.GlobSortName, Int32)]) => {
        l.map(x => (cext_extern_glob_sort_name(uvars, x.0), x.1))
      },
      l,
    ),
  )
}

///|
/// [extern_instance uvars i]
fn cext_extern_instance(
  uvars : @engine.UniverseBinders,
  i : @pretyping.GlobInstance?,
) -> InstanceExpr? {
  match i {
    Some(i) => {
      let ql = i.qualities.map(q => cext_extern_glob_quality(uvars, q))
      let ul = i.univlevels.map(l => {
        @pretyping.map_glob_sort_gen(
          n => cext_extern_glob_sort_name(uvars, n),
          l,
        )
      })
      Some({
        univannot_qualities: ql,
        univannot_extensible_qualities: i.extensible_qualities,
        univannot_levels: ul,
        univannot_extensible_levels: i.extensible_univlevels,
      })
    }
    None => None
  }
}

///|
/// [extern_ref eenv ref us]
fn cext_extern_ref(
  eenv : ExternEnv,
  ref_ : @kernel.GlobRef,
  us : @pretyping.GlobInstance?,
) -> ConstrExprR raise {
  cext_extern_global(
    select_stronger_impargs(implicits_of_global(ref_)),
    extern_reference(eenv.vars, ref_),
    cext_extern_instance(eenv.uvars, us),
  )
}

///|
/// [extern_var ?loc id]
fn cext_extern_var(loc : @lib.Loc?, id : String) -> ConstrExprR {
  CRef(@library.qualid_of_ident(loc?, id), None)
}

///|
/// [add_vname eenv na]
fn cext_add_vname(eenv : ExternEnv, na : @kernel.Name) -> ExternEnv {
  { ..eenv, vars: @engine.add_vname(eenv.vars, na), }
}

///|
/// [insert_impargs impargs r]
fn cext_insert_impargs(
  impargs : @list.List[@pretyping.BindingKind],
  r : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  match impargs {
    Empty => r
    More(bk, tail=rest) =>
      match r.get() {
        GProd(na, rinfo, _, t, c) =>
          cext_gmk(r.loc, GProd(na, rinfo, bk, t, cext_insert_impargs(rest, c)))
        GLetIn(na, rinfo, b, t, c) =>
          cext_gmk(
            r.loc,
            GLetIn(na, rinfo, b, t, cext_insert_impargs(impargs, c)),
          )
        _ => r
      }
  }
}

///|
/// [Inductiveops.constructor_alltags (Global.env ()) cstrsp], falling back
/// to [[]] when [!Flags.in_debugger] and the constructor is not (validly)
/// in the global environment, as constrextern.ml does with
/// [with _ when !Flags.in_debugger -> []].
fn cext_constructor_alltags_debug(
  cstrsp : @kernel.Constructor,
) -> @list.List[Bool] {
  let env = @library.Global::env()
  if @lib.in_debugger.val {
    match env.lookup_mind_opt(cstrsp.ind.mind) {
      Some(mib) if cstrsp.ind.idx >= 0 &&
        cstrsp.ind.idx < mib.mind_packets.length() &&
        cstrsp.idx >= 1 &&
        cstrsp.idx <= mib.mind_packets[cstrsp.ind.idx].mind_nf_lc.length() => ()
      _ => return @list.List([])
    }
  }
  @pretyping.constructor_alltags(env, cstrsp)
}
