// Port of interp/constrintern.ml (part 3): cases patterns (the
// intermediate raw patterns, expansion of notations and abbreviations in
// patterns, aliases, internalization of patterns of "match" and "in"
// clauses).
//
// Deviations: see constrintern.mbt.

// ---------------------------------------------------------------------------
// Cases: intermediate type common to the patterns of the "in" and of the
// "with" clause of "match"

///|
/// [raw_cases_pattern_expr_r]
priv enum CintRCPat {
  RCPatAlias(CintRawPat, @lib.CAst[@kernel.Name])
  RCPatCstr(@kernel.GlobRef, @list.List[CintRawPat])
  RCPatAtom((@lib.CAst[String], Subscopes)?)
  RCPatOr(@list.List[CintRawPat])
}

///|
/// [raw_cases_pattern_expr]
type CintRawPat = @lib.DAst[CintRCPat]

///|
fn cint_rcpat(r : CintRCPat, loc : @lib.Loc?) -> CintRawPat {
  @lib.DAst::make(r, loc?)
}

// Elementary bricks

///|
/// [apply_scope_env env scl]
fn cint_apply_scope_env(
  env : InternEnv,
  scl : @list.List[Subscopes],
) -> (InternEnv, @list.List[Subscopes]) {
  match scl {
    Empty => (cint_reset_tmp_scope(env), @list.List([]))
    More(sc, tail=scl) =>
      (cint_set_env_scopes(cint_reset_tmp_scope(env), sc), scl)
  }
}

///|
/// [simple_adjust_scopes n scopes]. Note: there can be less scopes than
/// arguments but also more scopes than arguments because extra scopes are
/// used in the presence of coercions to funclass.
fn cint_simple_adjust_scopes(
  n : Int32,
  scopes : @list.List[Subscopes],
) -> @list.List[Subscopes] {
  let acc = []
  let mut scopes = scopes
  for _ in 0..<n {
    match scopes {
      Empty => acc.push(@list.List([]))
      More(sc, tail~) => {
        acc.push(sc)
        scopes = tail
      }
    }
  }
  @list.List(acc)
}

///|
/// [adjust_to_up l l' default]
fn[A] cint_adjust_to_up(
  l : @list.List[Bool],
  l2 : @list.List[A],
  default : A,
) -> @list.List[A] {
  match (l, l2) {
    (_, Empty) => @list.List([])
    (Empty, l) => l
    (More(true, tail=l), l2) =>
      cint_adjust_to_up(l, l2, default).prepend(default)
    (More(false, tail=l), More(y, tail=l2)) =>
      cint_adjust_to_up(l, l2, default).prepend(y)
  }
}

///|
/// [adjust_to_down l l' default]
fn[A] cint_adjust_to_down(
  l : @list.List[Bool],
  l2 : @list.List[A],
  default : A,
) -> @list.List[A] {
  match (l, l2) {
    (Empty, _) => @list.List([])
    (More(true, tail=l), l2) => cint_adjust_to_down(l, l2, default)
    (More(false, tail=l), Empty) =>
      cint_adjust_to_down(l, @list.List([]), default).prepend(default)
    (More(false, tail=l), More(y, tail=l2)) =>
      cint_adjust_to_down(l, l2, default).prepend(y)
  }
}

///|
/// [loc_of_multiple_pattern pl]
fn cint_loc_of_multiple_pattern(
  pl : @list.List[CasesPatternExpr],
) -> @lib.Loc? raise {
  @lib.Loc::merge_opt(
    cases_pattern_expr_loc(cint_hd(pl)),
    cases_pattern_expr_loc(cint_last(pl)),
  )
}

///|
/// [check_linearity loc ids]
fn cint_check_linearity(
  loc : @lib.Loc?,
  ids : @list.List[@lib.CAst[String]],
) -> Unit raise {
  match
    cint_duplicates(
      (id1 : @lib.CAst[String], id2 : @lib.CAst[String]) => id1.v == id2.v,
      ids,
    ) {
    More(id, tail=_) =>
      @lib.Loc::raise_with_loc(
        InternalizationError(NonLinearPattern(id.v)),
        loc?,
      )
    Empty => ()
  }
}

///|
/// [check_number_of_pattern loc n l]: match the number of pattern against
/// the number of matched args.
fn[A] cint_check_number_of_pattern(
  loc : @lib.Loc?,
  n : Int32,
  l : @list.List[A],
) -> Unit raise {
  let p = l.length()
  if n != p {
    @lib.Loc::raise_with_loc(
      InternalizationError(BadPatternsNumber(n, p)),
      loc?,
    )
  }
}

///|
/// [check_or_pat_variables loc ids idsl]
fn cint_check_or_pat_variables(
  loc : @lib.Loc?,
  ids : @list.List[@lib.CAst[String]],
  idsl : @list.List[@list.List[@lib.CAst[String]]],
) -> Unit raise {
  let eq_id = (a : @lib.CAst[String], b : @lib.CAst[String]) => a.v == b.v
  // Collect remaining patterns which do not have the same variables as
  // the first pattern
  let idsl = idsl.filter(ids2 => !cint_eq_set(eq_id, ids, ids2))
  match idsl {
    More(ids2, tail=_) => {
      // Look for an [id] which is either in [ids] and not in [ids'] or in
      // [ids'] and not in [ids]
      let ids3 = cint_subtract(eq_id, ids, ids2)
      let ids3 = if ids3.is_empty() {
        cint_subtract(eq_id, ids2, ids)
      } else {
        ids3
      }
      @lib.user_err(
        loc?,
        @lib.strbrk(
          "The components of this disjunctive pattern must bind the same variables (",
        ) +
        @lib.str(cint_hd(ids3).v) +
        @lib.strbrk(" is not bound in all patterns)."),
      )
    }
    Empty => ()
  }
}

///|
/// [error_wrong_numarg ?loc g ~expanded ~nargs ~expected_nassums
/// ~expected_ndecls]
fn[T] cint_error_wrong_numarg(
  loc : @lib.Loc?,
  g : @kernel.GlobRef,
  expanded~ : Bool,
  nargs~ : Int32,
  expected_nassums~ : Int32,
  expected_ndecls~ : Int32,
) -> T raise {
  let env = @library.Global::env()
  match g {
    ConstructRef(cstr) =>
      @pretyping.error_wrong_numarg_constructor(
        loc?,
        env,
        cstr~,
        expanded~,
        nargs~,
        expected_nassums~,
        expected_ndecls~,
      )
    IndRef(ind) =>
      @pretyping.error_wrong_numarg_inductive(
        loc?,
        env,
        ind~,
        expanded~,
        nargs~,
        expected_nassums~,
        expected_ndecls~,
      )
    _ => abort("Constrintern.error_wrong_numarg")
  }
}

///|
/// [error_wrong_numarg_with_notation_patterns ?loc g nargs tags]
fn[T] cint_error_wrong_numarg_with_notation_patterns(
  loc : @lib.Loc?,
  g : @kernel.GlobRef,
  nargs : Int32,
  tags : @list.List[Bool],
) -> T raise {
  cint_error_wrong_numarg(
    loc,
    g,
    expanded=true,
    nargs~,
    expected_nassums=cint_count(x => !x, tags),
    expected_ndecls=tags.length(),
  )
}

///|
/// [check_has_letin ?loc g expanded nargs nimps tags]
fn cint_check_has_letin(
  loc : @lib.Loc?,
  g : @kernel.GlobRef,
  expanded : Bool,
  nargs : Int32,
  nimps : Int32,
  tags : @list.List[Bool],
) -> Bool raise {
  let expected_ndecls = tags.length() - nimps
  let expected_nassums = cint_count(x => !x, tags) - nimps
  if nargs == expected_nassums {
    false
  } else if nargs == expected_ndecls {
    true
  } else {
    cint_error_wrong_numarg(
      loc,
      g,
      expanded~,
      nargs~,
      expected_nassums~,
      expected_ndecls~,
    )
  }
}

///|
/// [chop_params_pattern loc ind args with_letin]: do not raise
/// NotEnoughArguments thanks to preconditions.
fn cint_chop_params_pattern(
  loc : @lib.Loc?,
  ind : @kernel.Inductive,
  args : @list.List[@pretyping.CasesPattern],
  with_letin : Bool,
) -> @list.List[@pretyping.CasesPattern] raise {
  let _ = loc
  let nparams = if with_letin {
    @pretyping.inductive_nparamdecls(@library.Global::env(), ind)
  } else {
    @pretyping.inductive_nparams(@library.Global::env(), ind)
  }
  guard nparams <= args.length() else {
    abort("Constrintern.chop_params_pattern: assert")
  }
  let (params, args) = cint_chop(nparams, args).unwrap()
  for c in params {
    match c.get() {
      PatVar(Anonymous) => ()
      PatVar(_) | PatCstr(_, _, _) => cint_error_parameter_not_implicit(c.loc)
    }
  }
  args
}

///|
/// [find_constructor_head ?loc ref]
fn cint_find_constructor_head(
  loc : @lib.Loc?,
  ref_ : @kernel.GlobRef,
) -> @kernel.Constructor raise {
  match ref_ {
    ConstructRef(cstr) => cstr
    IndRef(_) =>
      @lib.user_err(
        loc?,
        @lib.str("There is an inductive name deep in a \"in\" clause."),
      )
    ConstRef(_) | VarRef(_) =>
      @lib.user_err(loc?, @lib.str("This reference is not a constructor."))
  }
}

///|
/// [find_inductive_head ?loc ref]
fn cint_find_inductive_head(
  loc : @lib.Loc?,
  ref_ : @kernel.GlobRef,
) -> @kernel.Inductive raise {
  match ref_ {
    IndRef(ind) => ind
    _ => cint_error_bad_inductive_type(loc)
  }
}

///|
/// [find_pattern_variable qid]
fn cint_find_pattern_variable(qid : @library.Qualid) -> String raise {
  if @library.qualid_is_ident(qid) {
    @library.qualid_basename(qid)
  } else {
    @lib.Loc::raise_with_loc(
      InternalizationError(NotAConstructor(qid)),
      loc?=qid.loc,
    )
  }
}

///|
/// [check_duplicate ?loc fields]
fn[A] cint_check_duplicate(
  loc : @lib.Loc?,
  fields : @list.List[(@library.Qualid, A)],
) -> Unit raise {
  let eq = (a : (@library.Qualid, A), b : (@library.Qualid, A)) => {
    @library.qualid_eq(a.0, b.0)
  }
  match cint_duplicates(eq, fields) {
    Empty => ()
    More((r, _), tail=_) =>
      @lib.user_err(
        loc?,
        @lib.str("This record defines several times the field ") +
        @library.pr_qualid(r) +
        @lib.str("."),
      )
  }
}

///|
/// [sort_fields genv ~complete loc fields completer] expects a list
/// [fields] of field assignments [f = e1; g = e2; ...], where [f, g] are
/// fields of a record and [e1] are "values" (either terms, when interning a
/// record construction, or patterns, when intering record
/// pattern-matching). It will sort the fields according to the record
/// declaration order (which is important when type-checking them in
/// presence of dependencies between fields). If the parameter [complete] is
/// true, we require the assignment to be complete: all the fields of the
/// record must be present in the assignment. Otherwise the record
/// assignment may be partial (in a pattern, we may match on some fields
/// only), and we call the function [completer] to fill the missing fields;
/// the returned field assignment list is always complete.
fn[A] cint_sort_fields(
  genv : @kernel.Env,
  complete~ : Bool,
  loc : @lib.Loc?,
  fields : @list.List[(@library.Qualid, A)],
  completer : (Int32, @kernel.Constant?, @kernel.Constructor) -> A raise,
) -> (Int32, @kernel.GlobRef, @list.List[A])? raise {
  let _ = genv
  match fields {
    Empty => None
    More((first_field_ref, _), tail=_) => {
      let (_, record) = cint_intern_field_ref(first_field_ref)
      // the number of parameters
      let nparams = record.nparams
      // the reference constructor of the record
      let base_cstr : @kernel.Constructor = { ind: record.name, idx: 1, }
      let base_constructor = @kernel.GlobRef::ConstructRef(base_cstr)
      cint_check_duplicate(loc, fields)
      let proj_list = record.projections.mapi((i, proj) => {
        (i + 1, proj.proj_body, proj.proj_true)
      })
      // now we want to have all fields assignments indexed by their place
      // in the constructor
      let mut remaining_projs = proj_list
      let mut acc : @list.List[(Int32, A)] = @list.List([])
      for f in fields {
        let (field_ref, field_value) = f
        let (field_glob_ref, this_field_record) = cint_intern_field_ref(
          field_ref,
        )
        let the_proj = (p : (Int32, @kernel.Constant?, Bool)) => {
          match p {
            (_, Some(glob_id), _) =>
              field_glob_ref == @kernel.GlobRef::ConstRef(glob_id)
            (_, None, _) => false
          }
        }
        let (remaining, (field_index, _, regular)) = cint_extract_first(
          the_proj, remaining_projs,
        ) catch {
          @library.NotFound =>
            @lib.Loc::raise_with_loc(
              InternalizationError(
                ProjectionsOfDifferentRecords(record, this_field_record),
              ),
              loc?,
            )
        }
        remaining_projs = remaining
        if !regular && complete {
          // "regular" is false when the field is defined by a let-in in the
          // record declaration (its value is fixed from other fields).
          @lib.user_err(
            loc?,
            @lib.str("No local fields allowed in a record construction."),
          )
        }
        add_glob(loc?=field_ref.loc, field_glob_ref)
        acc = acc.prepend((field_index, field_value))
      }
      let remaining_fields = remaining_projs.filter_map(p => {
        let (idx, field_ref, regular) = p
        if !regular && complete {
          // For terms, we keep only regular fields
          None
        } else {
          Some((idx, completer(idx, field_ref, base_cstr)))
        }
      })
      let unsorted_indexed_fields = remaining_fields.rev().concat(acc)
      let arr = unsorted_indexed_fields.to_array()
      // indices are pairwise distinct: the sort need not be stable
      arr.sort_by_key(p => p.0)
      let sorted_fields = @list.List(arr).map(p => p.1)
      Some((nparams, base_constructor, sorted_fields))
    }
  }
}

// ---------------------------------------------------------------------------
// Manage multiple aliases

///|
/// The substitution of extra aliases by the first one.
type CintAliasSubst = @sorted_map.SortedMap[String, String]

///|
/// [alias]
priv struct CintAlias {
  alias_ids : @list.List[@lib.CAst[String]]
  alias_map : CintAliasSubst
}

///|
/// [empty_alias]
fn cint_empty_alias() -> CintAlias {
  { alias_ids: @list.List([]), alias_map: @sorted_map.SortedMap::empty(), }
}

///|
/// [merge_aliases aliases {loc; v = na}] returns the sets of all aliases
/// encountered at this point and a substitution mapping extra aliases to
/// the first one.
fn cint_merge_aliases(
  aliases : CintAlias,
  lna : @lib.CAst[@kernel.Name],
) -> CintAlias {
  match lna.v {
    Anonymous => aliases
    Name(id) => {
      let alias_ids = cint_add_set(
        (id1 : @lib.CAst[String], id2 : @lib.CAst[String]) => id1.v == id2.v,
        @lib.CAst::make(id, loc?=lna.loc),
        aliases.alias_ids,
      )
      // Note: assumes that add_set adds in front, see alias_of
      let alias_map = match aliases.alias_ids {
        Empty => aliases.alias_map
        More({ v: id2, .. }, tail=_) => aliases.alias_map.insert(id, id2)
      }
      { alias_ids, alias_map, }
    }
  }
}

///|
/// [alias_of als]
fn cint_alias_of(als : CintAlias) -> @kernel.Name {
  match als.alias_ids {
    Empty => Anonymous
    l => Name(cint_last(l).v)
  }
}

// Expanding notations: returns a raw_case_pattern_expr with no notations
// and syntactic definition, and global reference and identifier instead of
// reference.

///|
/// [merge_subst s1 s2]
fn cint_merge_subst(s1 : CintAliasSubst, s2 : CintAliasSubst) -> CintAliasSubst {
  s1.fold(init=s2, (acc, k, v) => acc.insert(k, v))
}

///|
/// The result of internalizing a pattern: the bound identifiers and a
/// disjunction of patterns with their alias substitution.
type CintInternedPat = (
  @list.List[@lib.CAst[String]],
  @list.List[(CintAliasSubst, @pretyping.CasesPattern)],
)

///|
/// [product_of_cases_patterns aliases idspl]: each [pl] is a disjunction of
/// patterns over common identifiers [ids]; we stepwise build a disjunction
/// of patterns [ptaill] over common [ids'].
fn cint_product_of_cases_patterns(
  aliases : CintAlias,
  idspl : @list.List[CintInternedPat],
) -> (
  @list.List[@lib.CAst[String]],
  @list.List[(CintAliasSubst, @list.List[@pretyping.CasesPattern])],
) {
  let mut ids2 = aliases.alias_ids
  let mut ptaill : @list.List[
    (CintAliasSubst, @list.List[@pretyping.CasesPattern]),
  ] = @list.List([(aliases.alias_map, @list.List([]))])
  for x in idspl.rev() {
    let (ids, pl) = x
    ids2 = ids.concat(ids2)
    // Cartesian prod of the or-pats for the nth arg and the tail args
    let tl = ptaill
    ptaill = pl.flat_map(sp => {
      let (subst, p) = sp
      tl.map(sp2 => {
        let (subst2, ptail) = sp2
        (cint_merge_subst(subst, subst2), ptail.prepend(p))
      })
    })
  }
  (ids2, ptaill)
}

///|
/// [subst_pat_iterator y t p]
fn cint_subst_pat_iterator(
  y : String,
  t : CintRawPat,
  p : CintRawPat,
) -> CintRawPat {
  p.map(r => {
    match r {
      RCPatAtom(Some(({ v: x, .. }, _))) if x == y => t.get()
      RCPatAtom(_) => r
      RCPatCstr(id, l) =>
        RCPatCstr(id, l.map(p => cint_subst_pat_iterator(y, t, p)))
      RCPatAlias(p, a) => RCPatAlias(cint_subst_pat_iterator(y, t, p), a)
      RCPatOr(pl) => RCPatOr(pl.map(p => cint_subst_pat_iterator(y, t, p)))
    }
  })
}

///|
/// [is_non_zero c]
fn cint_is_non_zero(c : ConstrExpr) -> Bool {
  match c.v {
    CPrim(Number(p)) => !signed_is_zero(p)
    _ => false
  }
}

///|
/// [is_non_zero_pat c]
fn cint_is_non_zero_pat(c : CasesPatternExpr) -> Bool {
  match c.v {
    CPatPrim(Number(p)) => !signed_is_zero(p)
    _ => false
  }
}

///|
/// [global_reference_test]
priv struct CintGlobalReferenceTest {
  for_ind : Bool
  test_kind : CintTestKind
}

///|
/// The fixed parameters of [drop_notations_pattern].
priv struct CintDnpCtx {
  test_kind_inner : CintGlobalReferenceTest
  genv : @kernel.Env
  env : CintPatternInternEnv
}

///|
/// [ensure_kind {test_kind} ?loc g]
fn cint_dnp_ensure_kind(
  tk : CintGlobalReferenceTest,
  loc : @lib.Loc?,
  g : @kernel.GlobRef,
) -> Unit raise {
  (tk.test_kind)(loc, g) catch {
    @library.NotFound => error_invalid_pattern_notation(loc?)
    e => raise e
  }
}

///|
/// [make_pars ?loc g]
fn cint_dnp_make_pars(
  loc : @lib.Loc?,
  g : @kernel.GlobRef,
) -> @list.List[CintRawPat] {
  let env = @library.Global::env()
  let n = match g {
    ConstructRef(c) => @pretyping.inductive_nparams(env, c.ind)
    _ => 0
  }
  @list.List::repeat(n, cint_rcpat(RCPatAtom(None), loc))
}

///|
/// [check_allowed_ref_in_pat test_kind]: check Ind/Construct structure of
/// patterns for primitive notation; raises [NotFound] if not allowed.
fn cint_dnp_check_allowed_ref_in_pat(
  ctx : CintDnpCtx,
  tk : CintGlobalReferenceTest,
  c : @pretyping.GlobConstr,
) -> Unit raise {
  let loc = c.loc
  match c.get() {
    GVar(_) | GHole(_) => ()
    GRef(g, _) => (tk.test_kind)(loc, g)
    GApp(f, l) =>
      match f.get() {
        GRef(g, _) => {
          (tk.test_kind)(loc, g)
          let nparams = match g {
            IndRef(ind) | ConstructRef({ ind, .. }) =>
              @pretyping.inductive_nparams(@library.Global::env(), ind)
            _ => abort("Constrintern.check_allowed_ref_in_pat")
          }
          let l = match cint_skipn(nparams, l) {
            Some(l) => l
            None => raise @library.NotFound
          }
          for a in l {
            cint_dnp_check_allowed_ref_in_pat(ctx, ctx.test_kind_inner, a)
          }
        }
        _ => raise @library.NotFound
      }
    _ => raise @library.NotFound
  }
}

///|
/// [rcp_of_glob scopes x]: interpret a primitive notation (part of
/// [Glob_ops.cases_pattern_of_glob_constr]).
fn cint_dnp_rcp_of_glob(
  ctx : CintDnpCtx,
  scopes : Subscopes,
  x : @pretyping.GlobConstr,
) -> CintRawPat raise {
  let loc = x.loc
  let r : CintRCPat = match x.get() {
    GVar(id) => RCPatAtom(Some((@lib.CAst::make(id, loc?), scopes)))
    GHole(_) => RCPatAtom(None)
    GRef(g, _) =>
      RCPatCstr(
        g,
        cint_dnp_in_patargs(
          ctx,
          loc,
          scopes,
          g,
          expanded=true,
          no_impl=false,
          @list.List([]),
          @list.List([]),
        ),
      )
    GApp(r, l) =>
      match r.get() {
        GRef(g, _) => {
          let allscs = find_arguments_scope(ctx.genv, g)
          let allscs = cint_simple_adjust_scopes(l.length(), allscs)
          let params = cint_dnp_make_pars(loc, g) // Rem: no letins
          let nparams = params.length()
          let allscs = cint_skipn(nparams, allscs).unwrap()
          let l = cint_skipn(nparams, l).unwrap()
          if allscs.length() != l.length() {
            abort("Constrintern.rcp_of_glob: List.map2")
          }
          let pl = allscs
            .zip(l)
            .map(p => {
              cint_dnp_rcp_of_glob(
                ctx,
                p.0.concat(subscopes_unbounded(scopes)),
                p.1,
              )
            })
          RCPatCstr(
            g,
            cint_dnp_in_patargs(
              ctx,
              loc,
              scopes,
              g,
              expanded=true,
              no_impl=false,
              params.concat(pl),
              @list.List([]),
            ),
          )
        }
        _ =>
          abort(
            "Invalid return pattern from Notation.interp_prim_token_cases_pattern_expr.",
          )
      }
    _ =>
      abort(
        "Invalid return pattern from Notation.interp_prim_token_cases_pattern_expr.",
      )
  }
  cint_rcpat(r, loc)
}

///|
/// [drop_abbrev {test_kind} ?loc scopes qid add_par_if_no_ntn_with_par
/// no_impl pats]
fn cint_dnp_drop_abbrev(
  ctx : CintDnpCtx,
  tk : CintGlobalReferenceTest,
  loc : @lib.Loc?,
  scopes : Subscopes,
  qid : @library.Qualid,
  add_par_if_no_ntn_with_par : Bool,
  no_impl : Bool,
  pats : @list.List[CasesPatternExpr],
) -> (@kernel.GlobRef, @list.List[CintRawPat])? raise {
  try {
    if @library.qualid_is_ident(qid) &&
      (match ctx.env.pat_ids {
        Some(ids) => ids.contains(@library.qualid_basename(qid))
        None => false
      }) &&
      pats.is_empty() {
      raise @library.NotFound
    }
    let intern_not = (subst : CintNtnSubst, pat : NotationConstr) => {
      cint_dnp_in_not(
        ctx,
        ctx.test_kind_inner,
        qid.loc,
        scopes,
        subst,
        @list.List([]),
        pat,
      )
    }
    let (g, expanded, ntnpats, pats) = cint_intern_qualid_for_pattern(
      g => (tk.test_kind)(loc, g),
      intern_not,
      qid,
      pats,
    )
    match ntnpats {
      None => {
        // deactivate implicit
        let ntnpats = if add_par_if_no_ntn_with_par {
          cint_dnp_make_pars(loc, g)
        } else {
          @list.List([])
        }
        Some(
          (
            g,
            cint_dnp_in_patargs(
              ctx,
              loc,
              scopes,
              g,
              expanded~,
              no_impl=true,
              ntnpats,
              pats,
            ),
          ),
        )
      }
      Some(ntnpats) => {
        let ntnpats = if add_par_if_no_ntn_with_par && ntnpats.is_empty() {
          cint_dnp_make_pars(loc, g)
        } else {
          ntnpats
        }
        Some(
          (
            g,
            cint_dnp_in_patargs(
              ctx,
              loc,
              scopes,
              g,
              expanded~,
              no_impl~,
              ntnpats,
              pats,
            ),
          ),
        )
      }
    }
  } catch {
    @library.NotFound => None
    e => raise e
  }
}

///|
/// [in_pat ({for_ind} as test_kind) scopes pt]
fn cint_dnp_in_pat(
  ctx : CintDnpCtx,
  tk : CintGlobalReferenceTest,
  scopes : Subscopes,
  pt : CasesPatternExpr,
) -> CintRawPat raise {
  let loc = pt.loc
  // The two policies implied by asymmetric pattern mode
  let add_par_if_no_ntn_with_par = get_asymmetric_patterns() && !tk.for_ind
  let no_impl = get_asymmetric_patterns_no_implicits() &&
    get_asymmetric_patterns() &&
    !tk.for_ind
  match pt.v {
    CPatAlias(p, id) =>
      cint_rcpat(RCPatAlias(cint_dnp_in_pat(ctx, tk, scopes, p), id), loc)
    CPatRecord(l) => {
      let sorted_fields = cint_sort_fields(ctx.genv, complete=false, loc, l, (
        _,
        _,
        _,
      ) => @lib.CAst::make(CPatAtom(None), loc?))
      match sorted_fields {
        None => cint_rcpat(RCPatAtom(None), loc)
        Some((_, head, pl)) => {
          let pars = cint_dnp_make_pars(loc, head)
          let pats = cint_dnp_in_patargs(
            ctx,
            loc,
            scopes,
            head,
            expanded=true,
            no_impl=true,
            pars,
            pl,
          )
          cint_rcpat(RCPatCstr(head, pats), loc)
        }
      }
    }
    CPatCstr(head, None, pl) =>
      match
        cint_dnp_drop_abbrev(
          ctx, tk, loc, scopes, head, add_par_if_no_ntn_with_par, no_impl, pl,
        ) {
        Some((g, pl)) => cint_rcpat(RCPatCstr(g, pl), loc)
        None =>
          @lib.Loc::raise_with_loc(
            InternalizationError(NotAConstructor(head)),
            loc?,
          )
      }
    CPatCstr(qid, Some(expl_pl), pl) =>
      match
        cint_dnp_drop_abbrev(
          ctx,
          tk,
          loc,
          scopes,
          qid,
          false,
          true,
          expl_pl.concat(pl),
        ) {
        Some((g, pl)) => cint_rcpat(RCPatCstr(g, pl), loc)
        None =>
          @lib.Loc::raise_with_loc(
            InternalizationError(NotAConstructor(qid)),
            loc?,
          )
      }
    CPatNotation(
      _,
      { ntn_entry: InConstrEntry, ntn_key: "- _", },
      More(NtnTypeArg(NtnTypeArgPattern((a, Explicit))), tail=Empty),
      Empty,
    ) if cint_is_non_zero_pat(a) => {
      let p = match a.v {
        CPatPrim(Number((_, p))) => p
        _ => abort("Constrintern.drop_notations_pattern")
      }
      let pat = interp_prim_token_cases_pattern_expr(
        loc?,
        g => cint_dnp_check_allowed_ref_in_pat(ctx, tk, g),
        Number((SMinus, p)),
        scopes,
      )
      cint_dnp_rcp_of_glob(ctx, scopes, pat)
    }
    CPatNotation(
      _,
      { ntn_entry: InConstrEntry, ntn_key: "( _ )", },
      More(NtnTypeArg(NtnTypeArgPattern((a, Explicit))), tail=Empty),
      Empty,
    ) => cint_dnp_in_pat(ctx, tk, scopes, a)
    CPatNotation(_, ntn, fullargs, extrargs) => {
      let (ntn, subst) = contract_curly_brackets_pat(ntn, fullargs)
      let ((ids2, c), df) = interp_notation(loc?, ntn, scopes)
      let subst = cint_split_by_type(ids2, subst)
      dump_notation_location(ntn_loc(loc?, fullargs, ntn), ntn, df)
      cint_dnp_in_not(ctx, tk, loc, scopes, subst, extrargs, c)
    }
    CPatDelimiters(depth, key, e) => {
      let sc = find_delimiters_scope(loc?, key)
      let scopes = scopes.prepend((depth, sc))
      cint_dnp_in_pat(ctx, tk, scopes, e)
    }
    CPatPrim(p) => {
      let pat = interp_prim_token_cases_pattern_expr(
        loc?,
        g => cint_dnp_check_allowed_ref_in_pat(ctx, tk, g),
        p,
        scopes,
      )
      cint_dnp_rcp_of_glob(ctx, scopes, pat)
    }
    CPatAtom(Some(id)) =>
      match
        cint_dnp_drop_abbrev(
          ctx,
          tk,
          loc,
          scopes,
          id,
          add_par_if_no_ntn_with_par,
          no_impl,
          @list.List([]),
        ) {
        Some((g, pl)) => cint_rcpat(RCPatCstr(g, pl), loc)
        None =>
          cint_rcpat(
            RCPatAtom(
              Some(
                (@lib.CAst::make(cint_find_pattern_variable(id), loc?), scopes),
              ),
            ),
            loc,
          )
      }
    CPatAtom(None) => cint_rcpat(RCPatAtom(None), loc)
    CPatOr(pl) =>
      cint_rcpat(RCPatOr(pl.map(p => cint_dnp_in_pat(ctx, tk, scopes, p))), loc)
    CPatCast(_, _) =>
      // We raise an error if the pattern contains a cast, due to current
      // restrictions on casts in patterns. Cast in patterns are supported
      // only in local binders and only at for_ind level. The only reason
      // they are in the [cases_pattern_expr] type is that the parser needs
      // to factor the "c : t" notation with user defined notations. In the
      // long term, we will try to support such casts everywhere, and
      // perhaps use them to print the domains of lambdas in the encoding of
      // match in constr. This check is here and not in the parser because
      // it would require duplicating the levels of the [pattern] rule.
      @lib.user_err(
        loc?,
        @lib.strbrk("Casts are not supported in this pattern."),
      )
  }
}

///|
/// [in_pat_sc scopes x]
fn cint_dnp_in_pat_sc(
  ctx : CintDnpCtx,
  scopes : Subscopes,
  x : Subscopes,
  p : CasesPatternExpr,
) -> CintRawPat raise {
  cint_dnp_in_pat(ctx, ctx.test_kind_inner, x.concat(scopes), p)
}

///|
/// [in_patargs ?loc scopes gr ~expanded ~no_impl ntnpats pats]: [gr] is the
/// head of the pattern, [expanded] tells if it comes from a notation (for
/// error reporting), [no_impl] tells if implicit are not expected (for
/// asymmetric patterns, or @, or {| |}), [ntnpats] is the prefix of
/// patterns obtained by expansion of notations or parameter insertion and
/// [pats] are the user given patterns.
fn cint_dnp_in_patargs(
  ctx : CintDnpCtx,
  loc : @lib.Loc?,
  scopes : Subscopes,
  gr : @kernel.GlobRef,
  expanded~ : Bool,
  no_impl~ : Bool,
  ntnpats : @list.List[CintRawPat],
  pats : @list.List[CasesPatternExpr],
) -> @list.List[CintRawPat] raise {
  let default = cint_rcpat(RCPatAtom(None), loc)
  let npats = pats.length()
  let n = ntnpats.length()
  let tags = match gr {
    ConstructRef(cstr) =>
      @pretyping.constructor_alltags(@library.Global::env(), cstr)
    IndRef(ind) => @pretyping.inductive_alltags(@library.Global::env(), ind)
    _ => abort("Constrintern.in_patargs")
  }
  let ntnpats_with_letin = cint_adjust_to_up(tags, ntnpats, default)
  let tags = match cint_skipn(ntnpats_with_letin.length(), tags) {
    Some(tags) => tags
    None =>
      cint_error_wrong_numarg_with_notation_patterns(loc, gr, n + npats, tags)
  }
  let imps : @list.List[ImplicitStatus] = if no_impl {
    @list.List([])
  } else {
    let impls_st = implicits_of_global(gr)
    if n == 0 {
      select_impargs_size(npats, impls_st)
    } else {
      cint_skipn_at_best(n, select_stronger_impargs(impls_st))
    }
  }
  let imps = cint_adjust_to_down(tags, imps, None)
  let subscopes = cint_adjust_to_down(
    tags,
    cint_skipn_at_best(n, find_arguments_scope(ctx.genv, gr)),
    @list.List([]),
  )
  let has_letin = cint_check_has_letin(
    loc,
    gr,
    expanded,
    npats,
    cint_count(is_status_implicit, imps),
    tags,
  )
  // OCaml's [aux] builds [in_pat_sc ... p :: aux ...], evaluating the
  // recursive call first: the shape is decided left to right (so the
  // [assert false] fires before any subpattern is internalised), then the
  // subpatterns are internalised right to left.
  // [None] is [default].
  let todo : Array[(Subscopes, CasesPatternExpr)?] = []
  let mut imps = imps
  let mut subscopes = subscopes
  let mut tags = tags
  let mut pats = pats
  while true {
    match (imps, subscopes, tags, pats) {
      (_, _, More(true, tail=tags2), More(p, tail=pats2)) if has_letin => {
        todo.push(Some((@list.List([]), p)))
        tags = tags2
        pats = pats2
      }
      (_, _, More(true, tail=tags2), _) => {
        todo.push(None)
        tags = tags2
      }
      (
        More(imp, tail=imps2),
        More(_, tail=subscopes2),
        More(false, tail=tags2),
        _,
      ) if is_status_implicit(imp) => {
        todo.push(None)
        imps = imps2
        subscopes = subscopes2
        tags = tags2
      }
      (
        More(_, tail=imps2),
        More(sc, tail=subscopes2),
        More(false, tail=tags2),
        More(p, tail=pats2),
      ) => {
        todo.push(Some((sc, p)))
        imps = imps2
        subscopes = subscopes2
        tags = tags2
        pats = pats2
      }
      (_, _, Empty, Empty) => break
      _ => abort("Constrintern.in_patargs: assert")
    }
  }
  let res = Array::make(todo.length(), default)
  for i = todo.length() - 1; i >= 0; i = i - 1 {
    match todo[i] {
      None => ()
      Some((sc, p)) => res[i] = cint_dnp_in_pat_sc(ctx, scopes, sc, p)
    }
  }
  ntnpats_with_letin.concat(@list.List(res))
}

///|
/// [in_not test_kind loc scopes subst args c]
fn cint_dnp_in_not(
  ctx : CintDnpCtx,
  tk : CintGlobalReferenceTest,
  loc : @lib.Loc?,
  scopes : Subscopes,
  subst : CintNtnSubst,
  args : @list.List[CasesPatternExpr],
  c : NotationConstr,
) -> CintRawPat raise {
  match c {
    NVar(id) =>
      // subst remembers the delimiters stack in the interpretation of the
      // notations
      try {
        let (pat, ((_, subscopes), _)) = cint_get_pattern(cint_find(id, subst))
        cint_dnp_in_pat(
          ctx,
          tk,
          subscopes.concat(subscopes_unbounded(scopes)),
          mk_app_pattern(loc?, pat, args),
        )
      } catch {
        @library.NotFound =>
          if id == ldots_var {
            if args.is_empty() {
              cint_rcpat(
                RCPatAtom(Some((@lib.CAst::make(id, loc?), scopes))),
                loc,
              )
            } else {
              @lib.user_err(
                @lib.str(
                  "Recursive notations with arguments not supported in patterns.",
                ),
              )
            }
          } else {
            abort("Unbound pattern notation variable: " + id + ".")
          }
        e => raise e
      }
    NApp(NVar(_), _) =>
      @lib.user_err(
        loc?,
        @lib.str(
          "Notations with an applied head variable not supported in patterns.",
        ),
      )
    NRef(g, _) => {
      cint_dnp_ensure_kind(tk, loc, g)
      cint_rcpat(
        RCPatCstr(
          g,
          cint_dnp_in_patargs(
            ctx,
            loc,
            scopes,
            g,
            expanded=true,
            no_impl=false,
            @list.List([]),
            args,
          ),
        ),
        loc,
      )
    }
    NApp(NRef(g, _), ntnpl) => {
      cint_dnp_ensure_kind(tk, loc, g)
      let ntnpl = ntnpl.map(c => {
        cint_dnp_in_not(
          ctx,
          ctx.test_kind_inner,
          loc,
          scopes,
          subst,
          @list.List([]),
          c,
        )
      })
      // Convention: if notation is @f, encoded as NApp(Nref g,[]), then
      // implicit arguments are not inherited
      let no_impl = ntnpl.is_empty()
      cint_rcpat(
        RCPatCstr(
          g,
          cint_dnp_in_patargs(
            ctx,
            loc,
            scopes,
            g,
            expanded=true,
            no_impl~,
            ntnpl,
            args,
          ),
        ),
        loc,
      )
    }
    NList(x, y, iter, terminator, revert) => {
      if !args.is_empty() {
        @lib.user_err(
          loc?,
          @lib.strbrk(
            "Application of arguments to a recursive notation not supported in patterns.",
          ),
        )
      }
      try {
        // All elements of the list are in scopes [subscopes]
        let l = cint_get_list(a => cint_get_pattern(a), cint_find(x, subst))
        let termin = cint_dnp_in_not(
          ctx,
          ctx.test_kind_inner,
          loc,
          scopes,
          subst,
          @list.List([]),
          terminator,
        )
        let l = if revert { l.rev() } else { l }
        let mut t = termin
        for p in l.rev() {
          let (a, scl) = p
          let subst = subst.insert(
            y,
            (
              NtnTypeArg(NtnTypeArgPattern((a, Explicit))),
              NtnTypeVar(
                scl,
                NtnTypeVarPattern(NtnBinderParsedAsConstr(AsAnyPattern)),
              ),
            ),
          )
          let u = cint_dnp_in_not(
            ctx,
            ctx.test_kind_inner,
            loc,
            scopes,
            subst,
            @list.List([]),
            iter,
          )
          t = cint_subst_pat_iterator(ldots_var, t, u)
        }
        t
      } catch {
        @library.NotFound =>
          abort("Inconsistent substitution of recursive notation.")
        e => raise e
      }
    }
    NHole(_) => {
      if !args.is_empty() {
        @lib.user_err(loc?, @lib.str("Such pattern cannot have arguments."))
      }
      cint_rcpat(RCPatAtom(None), loc)
    }
    NGenarg(_) =>
      @lib.user_err(loc?, @lib.str("Quotations not supported in patterns."))
    _ => error_invalid_pattern_notation(loc?)
  }
}

///|
/// [drop_notations_pattern (test_kind_top, test_kind_inner) genv env pat]:
/// at toplevel, Constructors and Inductives are accepted, in recursive
/// calls only constructor are allowed.
fn cint_drop_notations_pattern(
  test_kind_top : CintGlobalReferenceTest,
  test_kind_inner : CintGlobalReferenceTest,
  genv : @kernel.Env,
  env : CintPatternInternEnv,
  pat : CasesPatternExpr,
) -> CintRawPat raise {
  let ctx = { test_kind_inner, genv, env, }
  cint_dnp_in_pat(ctx, test_kind_top, env.pat_scopes, pat)
}

///|
/// [intern_pat genv ntnvars aliases pat]
fn cint_intern_pat(
  genv : @kernel.Env,
  ntnvars : CintNtnVars,
  aliases : CintAlias,
  pat : CintRawPat,
) -> CintInternedPat raise {
  let loc = pat.loc
  match pat.get() {
    RCPatAlias(p, id) => {
      let aliases2 = cint_merge_aliases(aliases, id)
      cint_intern_pat(genv, ntnvars, aliases2, p)
    }
    RCPatCstr(head, pl) => {
      let c = cint_find_constructor_head(loc, head)
      let idslpl = pl.map(p => {
        cint_intern_pat(genv, ntnvars, cint_empty_alias(), p)
      })
      let (ids2, pll) = cint_product_of_cases_patterns(aliases, idslpl)
      let pl2 = pll.map(ap => {
        let (asubst, pl) = ap
        (
          asubst,
          @lib.DAst::make(
            @pretyping.CasesPatternR::PatCstr(
              c,
              cint_chop_params_pattern(loc, c.ind, pl, true),
              cint_alias_of(aliases),
            ),
            loc?,
          ),
        )
      })
      (ids2, pl2)
    }
    RCPatAtom(Some(({ loc, v: id, }, _))) => {
      let aliases = cint_merge_aliases(
        aliases,
        @lib.CAst::make(@kernel.Name::Name(id), loc?),
      )
      cint_set_var_is_binder(id, ntnvars)
      (
        aliases.alias_ids,
        @list.List([
          (
            aliases.alias_map,
            @lib.DAst::make(
              @pretyping.CasesPatternR::PatVar(cint_alias_of(aliases)),
              loc?,
            ),
          ),
        ]),
      ) // TO CHECK: aura-t-on id?
    }
    RCPatAtom(None) =>
      (
        aliases.alias_ids,
        @list.List([
          (
            aliases.alias_map,
            @lib.DAst::make(
              @pretyping.CasesPatternR::PatVar(cint_alias_of(aliases)),
              loc?,
            ),
          ),
        ]),
      )
    RCPatOr(pl) => {
      guard !pl.is_empty() else { abort("Constrintern.intern_pat: assert") }
      let pl2 = pl.map(p => cint_intern_pat(genv, ntnvars, aliases, p))
      let (idsl, pl2) = pl2.unzip()
      let ids = cint_hd(idsl)
      for p in pl.zip(idsl) {
        cint_check_linearity(p.0.loc, p.1)
      }
      cint_check_or_pat_variables(loc, ids, cint_tl(idsl))
      (ids, pl2.flatten())
    }
  }
}

///|
/// [intern_cases_pattern test_kind genv ntnvars env aliases pat]
fn cint_intern_cases_pattern(
  test_kind : CintTestKind,
  genv : @kernel.Env,
  ntnvars : CintNtnVars,
  env : CintPatternInternEnv,
  aliases : CintAlias,
  pat : CasesPatternExpr,
) -> CintInternedPat raise {
  let tk = { for_ind: false, test_kind, }
  cint_intern_pat(
    genv,
    ntnvars,
    aliases,
    cint_drop_notations_pattern(tk, tk, genv, env, pat),
  )
}

///|
/// [intern_ind_pattern genv ntnvars env pat]
fn cint_intern_ind_pattern(
  genv : @kernel.Env,
  ntnvars : CintNtnVars,
  env : CintPatternInternEnv,
  pat : CasesPatternExpr,
) -> (
  @kernel.Inductive,
  @list.List[@lib.CAst[String]],
  CintAliasSubst,
  @list.List[@pretyping.CasesPattern],
) raise {
  let test_kind_top : CintTestKind = (loc, g) => {
    match g {
      IndRef(_) => ()
      ConstructRef(_) | ConstRef(_) | VarRef(_) =>
        // A non-inductive global reference at top is an error
        error_invalid_pattern_notation(loc?)
    }
  }
  let test_kind_inner : CintTestKind = (_, g) => {
    match g {
      ConstructRef(_) => ()
      IndRef(_) | ConstRef(_) | VarRef(_) =>
        // A non-constructor global reference deep in a pattern is seen as a
        // variable
        raise @library.NotFound
    }
  }
  let no_not = try {
    let test_top = { for_ind: true, test_kind: test_kind_top, }
    let test_inner = { for_ind: false, test_kind: test_kind_inner, }
    cint_drop_notations_pattern(test_top, test_inner, genv, env, pat)
  } catch {
    InternalizationError(NotAConstructor(_)) =>
      cint_error_bad_inductive_type(None)
    @lib.LocatedError(loc, InternalizationError(NotAConstructor(_))) =>
      cint_error_bad_inductive_type(Some(loc))
    e => raise e
  }
  let loc = no_not.loc
  match no_not.get() {
    RCPatCstr(head, pl) => {
      let ind = cint_find_inductive_head(loc, head)
      let idslpl = pl.map(p => {
        cint_intern_pat(genv, ntnvars, cint_empty_alias(), p)
      })
      match cint_product_of_cases_patterns(cint_empty_alias(), idslpl) {
        (ids, More((asubst, pl), tail=Empty)) =>
          (ind, ids, asubst, cint_chop_params_pattern(loc, ind, pl, true))
        _ => cint_error_bad_inductive_type(loc)
      }
    }
    _ => cint_error_bad_inductive_type(loc)
  }
}
