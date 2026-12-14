// Port of vernac/comSearch.ml (and comSearch.mli): interpretation of the
// search commands ([Search], [SearchPattern], [SearchRewrite]).
//
// Deviations:
// * [kind_searcher] answers the private enum [ComSearchKind] instead of
//   [Util.union]; the lazy set of schemes of [IsDefinition Scheme] is
//   computed on first use through a [Ref].
// * The private [interp_constr_pattern] is [comsearch_interp_constr_pattern]
//   (the name is taken by Constrintern's in src/interp); private helpers
//   carry the prefix [comsearch_].
// * The option "Search Output Name Only" is declared in [fn init].
// * [Not_found] of [Nametab.full_name_open_mod]/[full_name_module] is
//   [@library.NotFound] (looked through [LocatedError]).

///|
fn comsearch_open_or_global_module(
  qid : @library.Qualid,
) -> @library.FullPath raise {
  @library.Nametab::full_name_open_mod(qid) catch {
    e if @lib.Loc::strip(e) is @library.NotFound =>
      @library.Nametab::full_name_module(qid) catch {
        e if @lib.Loc::strip(e) is @library.NotFound =>
          @lib.user_err(
            loc?=qid.loc,
            @lib.str("Module/Section ") +
            @printing.pr_qualid(qid) +
            @lib.str(" not found."),
          )
        e => raise e
      }
    e => raise e
  }
}

///|
fn comsearch_interp_search_restriction(
  r : SearchRestriction[@list.List[@library.Qualid]],
) -> SearchRestriction[@list.List[@library.FullPath]] raise {
  match r {
    SearchOutside(l) =>
      SearchOutside(l.map(qid => comsearch_open_or_global_module(qid)))
    SearchInside(l) =>
      SearchInside(l.map(qid => comsearch_open_or_global_module(qid)))
  }
}

///|
/// The result of [kind_searcher] ([Util.union]).
priv enum ComSearchKind {
  KindKeyword(@interp.LogicalKind)
  KindFilter((@kernel.GlobRef) -> Bool raise)
}

///|
fn comsearch_kind_searcher(
  _env : @kernel.Env,
  k : @interp.LogicalKind,
) -> ComSearchKind {
  match k {
    // Kinds referring to the keyword introducing the object
    IsAssumption(_)
    | IsDefinition(
      Definition
      | Example
      | Fixpoint
      | CoFixpoint
      | Method
      | StructureComponent
      | Let
      | LetContext,
    )
    | IsProof(_)
    | IsPrimitive
    | IsSymbol => KindKeyword(k)
    // Kinds referring to the status of the object
    IsDefinition(Coercion | SubClass | IdentityCoercion as k_) => {
      let coercions = @pretyping.coercions()
      KindFilter(gr => {
        coercions.any(c => {
          c.coe_value == gr &&
          (
            (!(k_ is SubClass) && !(k_ is IdentityCoercion)) ||
            c.coe_is_identity
          )
        })
      })
    }
    IsDefinition(CanonicalStructure) => {
      let canonproj = @pretyping.CSTable::entries()
      KindFilter(gr => canonproj.any(c => c.solution == gr))
    }
    IsDefinition(Scheme) => {
      let schemes = @pretyping.all_schemes()
      let cache : Ref[@sorted_set.SortedSet[@kernel.GlobRef]?] = Ref(None)
      let force = () => {
        match cache.val {
          Some(s) => s
          None => {
            let mut acc : @sorted_set.SortedSet[@kernel.GlobRef] = @sorted_set.SortedSet::empty()
            for _, sch in schemes {
              for _, c in sch {
                acc = acc.insert(c)
              }
            }
            cache.val = Some(acc)
            acc
          }
        }
      }
      KindFilter(x => force().contains(x))
    }
    IsDefinition(Instance) => {
      let instances = @pretyping.all_instances()
      KindFilter(gr => instances.any(c => c.is_impl == gr))
    }
  }
}

///|
fn comsearch_interp_constr_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  expected_type~ : @pretyping.TypingConstraint = WithoutTypeConstraint,
  c : @interp.ConstrExpr,
) -> @pretyping.ConstrPattern raise {
  let c = @interp.intern_gen(expected_type, pattern_mode=true, env, sigma, c)
  let flags = {
    ..@pretyping.no_classes_no_fail_inference_flags,
    expand_evars: false,
  }
  let (sigma, c) = @pretyping.understand_tcc(
    flags~,
    env,
    sigma,
    expected_type~,
    c,
  )
  // FIXME: it is necessary to be unsafe here because of the way we handle
  // evars in the pretyper. Sometimes they get solved eagerly.
  @pretyping.legacy_bad_pattern_of_constr(env, sigma, c)
}

///|
/// [Id.is_valid_ident_part]
fn comsearch_is_valid_ident_part(s : String) -> Bool {
  @clib.Unicode::ident_refutation("x" + s) is None
}

///|
fn comsearch_interp_search_item(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  item : SearchItem,
) -> GlobSearchItem raise {
  match item {
    SearchSubPattern((where_, head), pat) => {
      let expected_type : @pretyping.TypingConstraint = if head {
        IsType
      } else {
        WithoutTypeConstraint
      }
      let pat = comsearch_interp_constr_pattern(env, sigma, expected_type~, pat) catch {
        e =>
          if @lib.CErrors::noncritical(e) {
            // We cannot ensure (yet?) that a typable pattern will actually
            // be typed, consider e.g. (forall A, A -> A /\ A) which fails,
            // not seeing that A can be Prop; so we use an untyped pattern
            // as a fallback (i.e w/o no insertion of coercions, no
            // compilation of pattern-matching)
            @interp.interp_constr_pattern(env, sigma, as_type=head, pat).1
          } else {
            raise e
          }
      }
      make_search_item_sub_pattern(where_, head, pat)
    }
    SearchString((Anywhere, false), s, None) if comsearch_is_valid_ident_part(s) &&
      @clib.CString::drop_simple_quotes(s) == s => make_search_item_string(s)
    SearchString((where_, head), s, sc) => {
      let sc = sc.map(x => x.1)
      let ref_ = @interp.interp_notation_as_global_reference(
        head=false,
        _ => true,
        s,
        sc,
      )
      make_search_item_sub_pattern(where_, head, PRef(ref_))
    }
    SearchKind((d, k)) =>
      match comsearch_kind_searcher(env, k) {
        KindKeyword(k) => make_search_item_kind((d, k))
        KindFilter(f) => make_search_item_filter(f)
      }
  }
}

///|
fn comsearch_interp_search_request(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  req : (Bool, SearchRequest),
) -> (Bool, GlobSearchRequest) raise {
  match req {
    (b, SearchLiteral(i)) =>
      (b, GlobSearchLiteral(comsearch_interp_search_item(env, sigma, i)))
    (b, SearchDisjConj(l)) =>
      (
        b,
        GlobSearchDisjConj(
          l.map(l => l.map(r => comsearch_interp_search_request(env, sigma, r))),
        ),
      )
  }
}

// 05f22a5d6d5b8e3e80f1a37321708ce401834430 introduced the
// `search_output_name_only` option to avoid excessive printing when
// searching.
//
// The motivation was to make search usable for IDE completion, however, it
// is still too slow due to the non-indexed nature of the underlying search
// mechanism.
//
// In the future we should deprecate the option and provide a fast, indexed
// name-searching interface.

///|
let comsearch_search_output_name_only : Ref[Bool] = Ref(false)

///|
fn init_com_search() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Search", "Output", "Name", "Only"],
    optread: () => comsearch_search_output_name_only.val,
    optwrite: b => comsearch_search_output_name_only.val = b,
  }) catch {
    e =>
      abort(
        "ComSearch: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [interp_search env sigma s r]: runs the search command [s] restricted
/// by [r], printing the results.
pub fn interp_search(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : Searchable,
  r : SearchRestriction[@list.List[@library.Qualid]],
) -> Unit raise {
  let r = comsearch_interp_search_restriction(r)
  let get_pattern = (c : @interp.ConstrExpr) => {
    @interp.interp_constr_pattern(env, sigma, c).1
  }
  let mut warnlist : @list.List[@lib.Pp] = @list.List([])
  let pr_search : SearchDisplayFunction = (ref_, _kind, env, sigma, c) => {
    let pr = @printing.pr_global(ref_)
    let pp = if comsearch_search_output_name_only.val {
      pr
    } else {
      let impls = @interp.implicits_of_global(ref_)
      let impargs = @interp.select_stronger_impargs(impls)
      let impargs = impargs.map(@interp.binding_kind_of_status)
      let n = @engine.nb_prod_modulo_zeta(sigma, c)
      if impls.length() > 1 ||
        impargs
        .drop(n)
        .any(k => {
          match k {
            Explicit => false
            MaxImplicit | NonMaxImplicit => true
          }
        }) {
        warnlist = warnlist.prepend(pr)
      }
      let pc = @printing.pr_ltype_env(env, sigma, impargs~, c)
      @lib.hov(2, pr + @lib.str(":") + @lib.spc() + pc)
    }
    @lib.Feedback::msg_notice(pp)
  }
  match s {
    SearchPattern(c) => {
      let pat = get_pattern(c)
      prioritize_search(
        fn_ => search_pattern(env, sigma, pat, r, fn_),
        pr_search,
      )
    }
    SearchRewrite(c) => {
      let pat = get_pattern(c)
      prioritize_search(
        fn_ => search_rewrite(env, sigma, pat, r, fn_),
        pr_search,
      )
    }
    Search(sl) => {
      let sigma0 = @engine.EvarMap::from_env(env)
      let items = sl.map(req => {
        comsearch_interp_search_request(env, sigma0, req)
      })
      prioritize_search(fn_ => search(env, sigma, items, r, fn_), pr_search)
    }
  }
  if !warnlist.is_empty() {
    @lib.Feedback::msg_notice(
      @lib.str("(") +
      @lib.hov(
        0,
        @lib.strbrk(
          "use \"About\" for full details on the implicit arguments of ",
        ) +
        @lib.pr_enum(x => x, warnlist) +
        @lib.str(")"),
      ),
    )
  }
}
