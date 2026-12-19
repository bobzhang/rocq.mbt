// Port of plugins/ltac2/tac2intern.ml: the Ltac2 type checker and
// internalizer (part 1: hardwired types, errors, type internalization,
// values, patterns). Parts 2-4 are tac2intern_part2.mbt (pattern-matching
// analysis and compilation), tac2intern_part3.mbt (term internalization)
// and tac2intern_part4.mbt (entry points, globalization, registration).
//
// Deviations:
// * Private items are prefixed [t2intern_]; the private types of the
//   module are [T2intern*] and their constructors are kept unless they
//   could clash in the package: [wip_pat_r]'s are [WPat*],
//   [missing_ctors]' are [MUnknown] / [MExtension] / [MKnown]; the
//   polymorphic [('a, 'b) field] is [T2internField[A, B]].
// * [Tac2typing_env]'s clashing names: [pr_glbtype] is
//   [typing_env_pr_glbtype], [unify] is [typing_env_unify], [subst_type]
//   is [typing_env_subst_type] (Tac2intern opens Tac2typing_env after
//   Tac2print).
// * [Not_found] of the nametab lookups is matched through
//   [@lib.Loc::strip]; [Not_found] of the [Tac2env.interp_*] functions is
//   [@library.NotFound]. Anomalies ("Missing hardwired ...") and
//   [assert false] abort.
// * The printers of the warnings ([warn_not_unit], the deprecation
//   warnings) cannot raise: an error of the printer (impossible: the
//   nametab lookups of printing succeed) aborts.
// * The ML objects' [ml_intern] returns a closed [GlbTypexpr[Int]]
//   (tac2env.mbt): it is mapped to a [GlbTypexpr[TVar]] by
//   [typing_env_subst_type] with a substitution that aborts on a variable.
// * [Id.Map.union] of the pattern variables reports the duplicated variable
//   which comes first in [Id.compare] order (upstream: the first one met by
//   the recursive union, which depends on the shape of the trees).
// * Iterations over identifier sets and maps whose order is observable
//   (unused variable warnings, error on the first variable, numbering of
//   the type variables of typed notations) use [@kernel.id_set_elements] /
//   [@kernel.id_map_bindings] (OCaml's order); [Id.Set.choose] is the
//   first of [id_set_elements].
// * [globalize] / [globalize_gen] (not exported upstream) are private:
//   [t2intern_globalize], [t2intern_globalize_gen].
// * [Tac2syn.notation_data]'s [TypedNota] inline record is the
//   constructor [TypedNota(nota_prms~, nota_argtys~, nota_ty~, nota_body~)].

// Hardwired types and constants ---------------------------------------------

///|
fn t2intern_rocq_type(n : String) -> @kernel.KerName {
  @kernel.KerName::make(rocq_prefix, n)
}

///|
let t2intern_t_int : @kernel.KerName = t2intern_rocq_type("int")

///|
let t2intern_t_string : @kernel.KerName = t2intern_rocq_type("string")

///|
let t2intern_t_constr : @kernel.KerName = t2intern_rocq_type("constr")

///|
let t2intern_t_preterm : @kernel.KerName = t2intern_rocq_type("preterm")

///|
let t2intern_t_pattern : @kernel.KerName = t2intern_rocq_type("pattern")

///|
let t2intern_t_ident : @kernel.KerName = t2intern_rocq_type("ident")

///|
let t2intern_t_bool : @kernel.KerName = t2intern_rocq_type("bool")

///|
/// [ltac2_env : Tac2typing_env.t Genintern.Store.field]
let t2intern_ltac2_env : @interp.StoreField[TypingEnv] = @interp.Store::field(
  "ltac2_env",
)

///|
/// [drop_ltac2_env store]
pub fn drop_ltac2_env(store : @interp.Store) -> @interp.Store {
  store.remove(t2intern_ltac2_env)
}

///|
/// [error_nargs_mismatch ?loc kn nargs nfound]
pub fn[T] error_nargs_mismatch(
  loc? : @lib.Loc,
  kn : @kernel.KerName,
  nargs : Int32,
  nfound : Int32,
) -> T raise {
  let cstr = shortest_qualid_of_constructor(kn)
  @lib.user_err(
    @lib.str("Constructor ") +
    @library.pr_qualid(cstr) +
    @lib.str(" expects ") +
    @lib.int(nargs) +
    @lib.str(" arguments, but is applied to ") +
    @lib.int(nfound) +
    @lib.str(" arguments"),
    loc?,
  )
}

///|
/// [error_nparams_mismatch ?loc nargs nfound]
pub fn[T] error_nparams_mismatch(
  loc? : @lib.Loc,
  nargs : Int32,
  nfound : Int32,
) -> T raise {
  @lib.user_err(
    @lib.str("Type expects ") +
    @lib.int(nargs) +
    @lib.str(" arguments, but is applied to ") +
    @lib.int(nfound) +
    @lib.str(" arguments"),
    loc?,
  )
}

///|
/// [intern_type env t]
fn t2intern_intern_type(
  env : TypingEnv,
  t : RawTypexpr,
) -> GlbTypexpr[Int32] raise {
  let loc = t.loc
  match t.v {
    CTypVar(Name(id)) => GTypVar(get_alias(@lib.CAst::make(id, loc?), env))
    CTypVar(Anonymous) => GTypVar(fresh_id(env))
    CTypRef(rel, args) => {
      let (kn, nparams) = match rel {
        RelId(qid) => {
          let rv = if @library.qualid_is_ident(qid) {
            find_rec_var(@library.qualid_basename(qid), env)
          } else {
            None
          }
          match rv {
            Some((kn, n)) => (Other(kn), n)
            None => {
              let kn = locate_type(qid) catch {
                e if @lib.Loc::strip(e) is @library.NotFound =>
                  @lib.user_err(
                    @lib.str("Unbound type constructor ") +
                    @library.pr_qualid(qid),
                    loc?,
                  )
                e => raise e
              }
              let (nparams, _) = interp_type(kn)
              (Other(kn), nparams)
            }
          }
        }
        AbsKn(Other(kn)) => {
          let (nparams, _) = interp_type(kn)
          (Other(kn), nparams)
        }
        AbsKn(Tuple(n)) => (Tuple(n), n)
      }
      let nargs = args.length()
      if nparams != nargs {
        let qid = match rel {
          RelId(lid) => lid
          AbsKn(Other(kn)) => shortest_qualid_of_type(loc?, kn)
          AbsKn(Tuple(_)) => abort("Tac2intern.intern_type: assertion failed")
        }
        @lib.user_err(
          @lib.strbrk("The type constructor ") +
          @library.pr_qualid(qid) +
          @lib.strbrk(" expects ") +
          @lib.int(nparams) +
          @lib.strbrk(" argument(s), but is here applied to ") +
          @lib.int(nargs) +
          @lib.strbrk("argument(s)"),
          loc?,
        )
      }
      GTypRef(kn, args.map(t => t2intern_intern_type(env, t)))
    }
    CTypArrow(t1, t2) => {
      // OCaml evaluates the arguments of the constructor right-to-left
      let t2 = t2intern_intern_type(env, t2)
      let t1 = t2intern_intern_type(env, t1)
      GTypArrow(t1, t2)
    }
  }
}

///|
/// [fresh_type_scheme env t]
fn t2intern_fresh_type_scheme(
  env : TypingEnv,
  t : (Int32, GlbTypexpr[Int32]),
) -> GlbTypexpr[Int32] {
  let (n, t) = t
  let subst = Array::makei(n, _ => fresh_id(env))
  let substf = (i : Int32) => GTypVar(subst[i])
  typing_env_subst_type(substf, t)
}

///|
/// [fresh_mix_type_scheme env t]
fn t2intern_fresh_mix_type_scheme(
  env : TypingEnv,
  t : MixTypeScheme,
) -> GlbTypexpr[Int32] {
  let (n, t) = t
  let subst = Array::makei(n, _ => fresh_id(env))
  let substf = (v : MixVar) => {
    match v {
      LVar(i) => GTypVar(subst[i])
      GVar(n) => GTypVar(n)
    }
  }
  typing_env_subst_type(substf, t)
}

// Term typing ---------------------------------------------------------------

///|
/// [is_pure_constructor kn]
pub fn is_pure_constructor(kn : @kernel.KerName) -> Bool raise {
  match interp_type(kn).1 {
    GTydAlg(_) | GTydOpn => true
    GTydRec(fields) => fields.all(f => !f.1)
    // Type definitions have no constructors
    GTydDef(_) => abort("Tac2intern.is_pure_constructor: assertion failed")
  }
}

///|
/// [is_pure_field kn i]
fn t2intern_is_pure_field(kn : @kernel.KerName, i : Int32) -> Bool raise {
  match interp_type(kn).1 {
    GTydRec(fields) =>
      match fields.nth(i) {
        Some((_, mut_, _)) => !mut_
        None => raise Failure("nth")
      }
    GTydAlg(_) | GTydOpn | GTydDef(_) =>
      abort("Tac2intern.is_pure_field: assertion failed")
  }
}

///|
/// [not_value_reason]
#derive(Eq, Debug)
pub(all) enum NotValueReason {
  MutString
  Application
  MutDef(@kernel.KerName)
  MutCtor(@kernel.KerName)
  MutProj(@kernel.KerName)
  MaybeValButNotSupported
}

///|
fn t2intern_find_map_value(
  el : @list.List[GlbTacexpr],
) -> NotValueReason? raise {
  for e in el {
    match check_value(e) {
      Some(r) => return Some(r)
      None => ()
    }
  }
  None
}

///|
/// [check_value e]: check that a term is a value. Only values are safe to
/// marshall between processes.
pub fn check_value(e : GlbTacexpr) -> NotValueReason? raise {
  match e {
    GTacAtm(AtmInt(_)) | GTacVar(_) | GTacPrm(_) => None
    GTacFun(bnd, _) => {
      guard !bnd.is_empty() else {
        abort("Tac2intern.check_value: assertion failed")
      }
      None
    }
    GTacAtm(AtmStr(_)) => Some(MutString)
    GTacApp(_) => Some(Application)
    GTacRef(kn) =>
      if interp_global(kn).gdata_mutable {
        Some(MutDef(kn))
      } else {
        None
      }
    GTacCst(Tuple(_), _, el) => t2intern_find_map_value(el)
    GTacCst(_, _, Empty) => None
    GTacOpn(_, el) => t2intern_find_map_value(el)
    GTacCst(Other(kn), _, el) =>
      if is_pure_constructor(kn) {
        t2intern_find_map_value(el)
      } else {
        Some(MutCtor(kn))
      }
    GTacLet(_, bnd, e) =>
      // in the recursive case the bnd are guaranteed to be values but it
      // doesn't hurt to check
      t2intern_find_map_value(@list.List::cons(e, bnd.map(b => b.1)))
    GTacPrj(kn, e, i) =>
      if t2intern_is_pure_field(kn, i) {
        check_value(e)
      } else {
        Some(MutProj(kn))
      }
    GTacCse(_) | GTacSet(_) | GTacExt(_) | GTacWth(_) | GTacFullMatch(_) =>
      Some(MaybeValButNotSupported)
  }
}

///|
/// [is_rec_rhs e]
fn t2intern_is_rec_rhs(e : GlbTacexpr) -> Bool {
  match e {
    GTacFun(_) => true
    GTacAtm(_)
    | GTacVar(_)
    | GTacRef(_)
    | GTacApp(_)
    | GTacLet(_)
    | GTacPrj(_)
    | GTacSet(_)
    | GTacExt(_)
    | GTacPrm(_)
    | GTacCst(_)
    | GTacCse(_)
    | GTacOpn(_)
    | GTacWth(_)
    | GTacFullMatch(_) => false
  }
}

///|
/// Runs a printer of a warning (which cannot raise).
fn t2intern_pp_or_abort(f : () -> @lib.Pp raise) -> @lib.Pp {
  f() catch {
    e =>
      abort(
        "Tac2intern: uncaught exception in a warning printer: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [warn_not_unit]
let t2intern_warn_not_unit : @lib.WarnMsg[(TypingEnv, GlbTypexpr[Int32])] = @lib.CWarnings::create(
  name="not-unit",
  category=@lib.CoreCategories::ltac2(),
  p => {
    let (env, t) = p
    t2intern_pp_or_abort(() => {
      @lib.strbrk("This expression should have type unit but has type ") +
      typing_env_pr_glbtype(env, t) +
      @lib.str(".")
    })
  },
)

///|
/// [check_elt_unit loc env t]
fn t2intern_check_elt_unit(
  loc : @lib.Loc?,
  env : TypingEnv,
  t : GlbTypexpr[Int32],
) -> Unit raise {
  let maybe_unit = match kind(env, t) {
    GTypVar(_) => true
    GTypArrow(_) => false
    GTypRef(Tuple(0), Empty) => true
    GTypRef(_) => false
  }
  if !maybe_unit {
    t2intern_warn_not_unit.warn((env, t), loc?)
  }
}

///|
/// [is_empty_type env t]
fn t2intern_is_empty_type(env : TypingEnv, t : GlbTypexpr[Int32]) -> Bool raise {
  match kind(env, t) {
    GTypVar(_) | GTypArrow(_) | GTypRef(Tuple(_), _) => false
    GTypRef(Other(kn), _) => {
      let def = interp_type(kn)
      match def {
        (_, GTydAlg({ galg_constructors: Empty, .. })) => true
        _ => false
      }
    }
  }
}

///|
/// [check_elt_empty loc env t]
fn t2intern_check_elt_empty(
  loc : @lib.Loc?,
  env : TypingEnv,
  t : GlbTypexpr[Int32],
) -> @kernel.KerName raise {
  match kind(env, t) {
    GTypVar(_) =>
      @lib.user_err(
        @lib.str("Cannot infer an empty type for this expression"),
        loc?,
      )
    GTypArrow(_) | GTypRef(Tuple(_), _) =>
      @lib.user_err(
        @lib.str("Type") +
        @lib.spc() +
        typing_env_pr_glbtype(env, t) +
        @lib.spc() +
        @lib.str("is not an empty type"),
        loc?,
      )
    GTypRef(Other(kn), _) => {
      let def = interp_type(kn)
      match def {
        (_, GTydAlg({ galg_constructors: Empty, .. })) => kn
        _ =>
          @lib.user_err(
            @lib.str("Type") +
            @lib.spc() +
            typing_env_pr_glbtype(env, t) +
            @lib.spc() +
            @lib.str("is not an empty type"),
            loc?,
          )
      }
    }
  }
}

///|
/// [check_unit ?loc t]
pub fn check_unit(
  loc? : @lib.Loc,
  t : (Int32, GlbTypexpr[Int32]),
) -> Unit raise {
  let env = empty_env(@engine.empty_binders)
  // Should not matter, t should be closed.
  let t = t2intern_fresh_type_scheme(env, t)
  let maybe_unit = match kind(env, t) {
    GTypVar(_) => true
    GTypArrow(_) => false
    GTypRef(Tuple(0), Empty) => true
    GTypRef(_) => false
  }
  if !maybe_unit {
    t2intern_warn_not_unit.warn((env, t), loc?)
  }
}

///|
/// [get_constructor env var]
fn[E] t2intern_get_constructor(
  _env : E,
  var_ : OrRelid[OrTuple[@kernel.KerName]],
) -> OrTuple[@kernel.KerName] raise {
  match var_ {
    RelId(qid) => {
      let c = Some(locate_constructor(qid)) catch {
        e if @lib.Loc::strip(e) is @library.NotFound => None
        e => raise e
      }
      match c {
        Some(knc) => Other(knc)
        None =>
          @lib.user_err(
            @lib.str("Unbound constructor ") + @library.pr_qualid(qid),
            loc?=qid.loc,
          )
      }
    }
    AbsKn(knc) => knc
  }
}

///|
/// [get_projection var]
fn t2intern_get_projection(
  var_ : OrRelid[@kernel.KerName],
) -> ProjectionData raise {
  match var_ {
    RelId(qid) => {
      let kn = locate_projection(qid) catch {
        e if @lib.Loc::strip(e) is @library.NotFound =>
          @lib.user_err(
            @library.pr_qualid(qid) + @lib.str(" is not a projection"),
            loc?=qid.loc,
          )
        e => raise e
      }
      interp_projection(kn)
    }
    AbsKn(kn) => interp_projection(kn)
  }
}

///|
/// [intern_atm env atm]
fn t2intern_intern_atm(
  _env : TypingEnv,
  atm : Atom,
) -> (GlbTacexpr, GlbTypexpr[Int32]) {
  match atm {
    AtmInt(n) =>
      (GTacAtm(AtmInt(n)), GTypRef(Other(t2intern_t_int), @list.List([])))
    AtmStr(s) =>
      (GTacAtm(AtmStr(s)), GTypRef(Other(t2intern_t_string), @list.List([])))
  }
}

// Internalization -----------------------------------------------------------

///|
/// [fresh_var avoid]: used to generate a fresh tactic variable for
/// pattern-expansion.
fn t2intern_fresh_var(avoid : @sorted_set.SortedSet[String]) -> String raise {
  let bad = (id : String) => {
    avoid.contains(id) ||
    (try {
      ignore(locate_ltac(@library.qualid_of_ident(id)))
      true
    } catch {
      e if @lib.Loc::strip(e) is @library.NotFound => false
      e => raise e
    })
  }
  @engine.next_ident_away_from("p", bad)
}

///|
/// [add_name accu na]
fn t2intern_add_name(
  accu : @sorted_set.SortedSet[String],
  na : @kernel.Name,
) -> @sorted_set.SortedSet[String] {
  match na {
    Name(id) => accu.insert(id)
    Anonymous => accu
  }
}

///|
/// [loc_of_relid]
fn[A] t2intern_loc_of_relid(r : OrRelid[A]) -> @lib.Loc? {
  match r {
    RelId(qid) => qid.loc
    AbsKn(_) => None
  }
}

///|
/// [is_unit_pattern]
fn t2intern_is_unit_pattern(p : RawPatexprR) -> Bool {
  match p {
    CPatRef(AbsKn(Tuple(0)), Empty) => true
    _ => false
  }
}

///|
/// [extract_pattern_type pat]
fn t2intern_extract_pattern_type(pat : RawPatexpr) -> (RawPatexpr, RawTypexpr?) {
  let loc = pat.loc
  match pat.v {
    CPatCnv(pat, ty) => (pat, Some(ty))
    CPatAtm(_)
    | CPatVar(_)
    | CPatRef(_)
    | CPatOr(_)
    | CPatAs(_)
    | CPatRecord(_) =>
      if t2intern_is_unit_pattern(pat.v) {
        // Special handling of () patterns
        let t_unit = @lib.CAst::make(
          CTypRef(AbsKn(Tuple(0)), @list.List([])),
          loc?,
        )
        (pat, Some(t_unit))
      } else {
        (pat, None)
      }
  }
}

///|
/// [expand_pattern avoid bnd]: expand pattern: [p => t] becomes
/// [x => match x with p => t end].
fn[T] t2intern_expand_pattern(
  avoid : @sorted_set.SortedSet[String],
  bnd : @list.List[(RawPatexpr, T)],
) -> (@list.List[@kernel.Name], (RawTacexpr) -> RawTacexpr) raise {
  let fold = (
    acc : (
      @sorted_set.SortedSet[String],
      @list.List[(@kernel.Name, RawPatexpr, OrRelid[Tacref]?)],
    ),
    pt : (RawPatexpr, T),
  ) => {
    let (avoid, bnd) = acc
    let (pat, _) = pt
    let (na, expand) = match pat.v {
      // Don't expand variable patterns
      CPatVar(na) => (na, None)
      _ =>
        if t2intern_is_unit_pattern(pat.v) {
          (@kernel.Name::Anonymous, None)
        } else {
          let id = t2intern_fresh_var(avoid)
          let qid = RelId(@library.qualid_of_ident(id, loc?=pat.loc))
          (@kernel.Name::Name(id), Some(qid))
        }
    }
    let avoid = ids_of_pattern(avoid, pat)
    let avoid = t2intern_add_name(avoid, na)
    (avoid, @list.List::cons((na, pat, expand), bnd))
  }
  let (_, bnd) = bnd.fold(init=(avoid, @list.List([])), fold)
  let expand = (e : RawTacexpr) => {
    bnd.fold(init=e, (e, x) => {
      let (_, pat, expand) = x
      match expand {
        None => e
        Some(qid) => {
          let loc = t2intern_loc_of_relid(qid)
          @lib.CAst::make(
            CTacCse(
              @lib.CAst::make(CTacRef(qid), loc?),
              @list.List::singleton((pat, e)),
            ),
            loc?,
          )
        }
      }
    })
  }
  let nas = bnd.rev_map(x => x.0)
  (nas, expand)
}

///|
/// [is_abbrev env qid]
fn t2intern_is_abbrev(env : TypingEnv, qid : OrRelid[Tacref]) -> Bool raise {
  match get_variable(env, qid) {
    ArgArg(TacAbbrev(_)) => true
    ArgVar(_) | ArgArg(TacConstant(_)) => false
  }
}

///|
/// [is_user_name qid]
fn[A] t2intern_is_user_name(qid : OrRelid[A]) -> Bool {
  match qid {
    AbsKn(_) => false
    RelId(_) => true
  }
}

///|
/// [deprecated_ltac2_abbrev]
let t2intern_deprecated_ltac2_abbrev : @lib.DeprecationWarning[
  @kernel.KerName,
  Unit,
] = @lib.Deprecation::create_warning(
  object_name="Ltac2 abbreviation",
  warning_name_if_no_since="deprecated-ltac2-abbreviation",
  kn => {
    t2intern_pp_or_abort(() => {
      @library.pr_qualid(
        shortest_qualid_of_ltac(@sorted_set.SortedSet::empty(), TacAbbrev(kn)),
      )
    })
  },
)

///|
/// [deprecated_ltac2_def]
let t2intern_deprecated_ltac2_def : @lib.DeprecationWarning[
  @kernel.KerName,
  Unit,
] = @lib.Deprecation::create_warning(
  object_name="Ltac2 definition",
  warning_name_if_no_since="deprecated-ltac2-definition",
  kn => {
    t2intern_pp_or_abort(() => {
      @library.pr_qualid(
        shortest_qualid_of_ltac(@sorted_set.SortedSet::empty(), TacConstant(kn)),
      )
    })
  },
)

///|
/// [check_deprecated_ltac2 ?loc qid def]
fn[A] t2intern_check_deprecated_ltac2(
  loc? : @lib.Loc,
  qid : OrRelid[A],
  def : Tacref,
) -> Unit raise {
  if t2intern_is_user_name(qid) {
    match def {
      TacAbbrev(kn) =>
        match interp_abbrev(kn).abbrev_depr {
          None => ()
          Some(depr) =>
            t2intern_deprecated_ltac2_abbrev.emit(
              kn,
              @lib.Deprecation::with_empty_qf(depr),
              loc?,
            )
        }
      TacConstant(kn) =>
        match interp_global(kn).gdata_deprecation {
          None => ()
          Some(depr) =>
            t2intern_deprecated_ltac2_def.emit(
              kn,
              @lib.Deprecation::with_empty_qf(depr),
              loc?,
            )
        }
    }
  }
}

///|
/// [('a, 'b) field]
priv enum T2internField[A, B] {
  PresentField(A)
  MissingField(B)
}

///|
/// [intern_record env loc fs]
fn[E] t2intern_intern_record(
  env : TypingEnv,
  loc : @lib.Loc?,
  fs : @list.List[(OrRelid[@kernel.KerName], E)],
) -> (
  @kernel.KerName,
  @list.List[GlbTypexpr[Int32]],
  Array[
    T2internField[
      (E, GlbTypexpr[Int32]),
      (Int32, String, GlbTypexpr[Int32], GlbTypexpr[Int32]),
    ],
  ],
) raise {
  let fs = fs.map(pe => {
    let (proj, e) = pe
    let loc = match proj {
      RelId(qid) => qid.loc
      AbsKn(_) => None
    }
    let proj = t2intern_get_projection(proj)
    (loc, proj, e)
  })
  let kn = match fs {
    Empty =>
      @lib.user_err(
        @lib.str("Cannot infer the corresponding record type"),
        loc?,
      )
    More((_, proj, _), ..) => proj.pdata_type
  }
  let (params, typdef) = match interp_type(kn) {
    (n, GTydRec(def)) => (n, def)
    _ => abort("Tac2intern.intern_record: assertion failed")
  }
  let subst = Array::makei(params, _ => fresh_id(env))
  // Set the answer [args] imperatively
  let args : Array[(E, GlbTypexpr[Int32])?] = Array::make(typdef.length(), None)
  for x in fs {
    let (loc, pinfo, e) = x
    if kn == pinfo.pdata_type {
      let index = pinfo.pdata_indx
      match args[index] {
        None => {
          let exp = typing_env_subst_type(
            (i : Int32) => GTypVar(subst[i]),
            pinfo.pdata_ptyp,
          )
          args[index] = Some((e, exp))
        }
        Some(_) => {
          let (name, _, _) = typdef.nth(pinfo.pdata_indx).unwrap()
          @lib.user_err(
            @lib.str("Field ") +
            @lib.str(name) +
            @lib.str(" is defined several times"),
            loc?,
          )
        }
      }
    } else {
      @lib.user_err(
        @lib.str("Field ") +
        @lib.str(" does not pertain to record definition ") +
        pr_typref(pinfo.pdata_type),
        loc?,
      )
    }
  }
  let args = args.mapi((i, arg) => {
    match arg {
      None => {
        let (field, _, typ) = typdef.nth(i).unwrap()
        let typ_ = typing_env_subst_type((i : Int32) => GTypVar(subst[i]), typ)
        MissingField((i, field, typ, typ_))
      }
      Some(arg) => PresentField(arg)
    }
  })
  let tparam = @list.List(Array::makei(params, i => GTypVar(subst[i])))
  (kn, tparam, args)
}

///|
/// [ctor_data_for_patterns kn data]
fn t2intern_ctor_data_for_patterns(
  kn : @kernel.KerName,
  data : ConstructorData,
) -> CtorDataForPatterns {
  {
    ctyp: Some(data.cdata_type),
    cnargs: data.cdata_args.length(),
    cindx: match data.cdata_indx {
      None => Open(kn)
      Some(i) => Closed(i)
    },
  }
}

///|
/// [ctor_data_of_tuple n]
fn t2intern_ctor_data_of_tuple(n : Int32) -> CtorDataForPatterns {
  { ctyp: None, cnargs: n, cindx: Closed(0), }
}

///|
/// [wip_pat_r]
priv enum T2internWipPatR {
  WPatVar(@kernel.Name)
  WPatAtm(Atom)
  WPatRef(CtorDataForPatterns, @list.List[@lib.CAst[T2internWipPatR]])
  WPatOr(@list.List[@lib.CAst[T2internWipPatR]])
  WPatAs(@lib.CAst[T2internWipPatR], @vernac.Lident)
}

///|
/// [catchall]
fn t2intern_catchall() -> @lib.CAst[T2internWipPatR] {
  @lib.CAst::make(WPatVar(Anonymous))
}

///|
/// [pat_or ?loc pats]
fn t2intern_pat_or(
  loc? : @lib.Loc,
  pats : @list.List[@lib.CAst[T2internWipPatR]],
) -> @lib.CAst[T2internWipPatR] {
  match pats {
    Empty => abort("Tac2intern.pat_or: assertion failed")
    More(x, tail=Empty) => x
    pats => @lib.CAst::make(WPatOr(pats), loc?)
  }
}

///|
/// [Id.Map.union (fun id _ (loc, _) -> user_err ...) patvars argvars]
fn t2intern_union_patvars(
  patvars : @sorted_map.SortedMap[String, (@lib.Loc?, GlbTypexpr[Int32])],
  argvars : @sorted_map.SortedMap[String, (@lib.Loc?, GlbTypexpr[Int32])],
) -> @sorted_map.SortedMap[String, (@lib.Loc?, GlbTypexpr[Int32])] raise {
  for b in @kernel.id_map_bindings(argvars) {
    let (id, (loc, _)) = b
    if patvars.contains(id) {
      @lib.user_err(
        @lib.str("Variable ") +
        @lib.str(id) +
        @lib.str(" is bound several times in this matching."),
        loc?,
      )
    }
  }
  argvars.fold(init=patvars, (acc, id, v) => acc.insert(id, v))
}

///|
/// [intern_pat_rec env cpat t]
fn t2intern_intern_pat_rec(
  env : TypingEnv,
  cpat : RawPatexpr,
  t : GlbTypexpr[Int32],
) -> (
  @sorted_map.SortedMap[String, (@lib.Loc?, GlbTypexpr[Int32])],
  @lib.CAst[T2internWipPatR],
) raise {
  let loc = cpat.loc
  match cpat.v {
    CPatVar(x) =>
      match x {
        Anonymous =>
          (@sorted_map.SortedMap::empty(), @lib.CAst::make(WPatVar(x), loc?))
        Name(id) => {
          let patvars = @sorted_map.SortedMap::singleton(id, (loc, t))
          (patvars, @lib.CAst::make(WPatVar(x), loc?))
        }
      }
    CPatAtm(atm) => {
      let (_, t_) = t2intern_intern_atm(env, atm)
      typing_env_unify(loc?, env, t, t_)
      (@sorted_map.SortedMap::empty(), @lib.CAst::make(WPatAtm(atm), loc?))
    }
    CPatAs(p, x) => {
      let (patvars, p) = t2intern_intern_pat_rec(env, p, t)
      let patvars = patvars.update(x.v, o => {
        match o {
          Some(_) =>
            @lib.user_err(
              @lib.str("Variable ") +
              @lib.str(x.v) +
              @lib.str(" is bound several times in this matching."),
              loc?,
            )
          None => Some((x.loc, t))
        }
      })
      (patvars, @lib.CAst::make(WPatAs(p, x), loc?))
    }
    CPatRef(ctor, args) => {
      let ctor = t2intern_get_constructor(env, ctor)
      let (ctor, argts) = {
        let nargs = args.length()
        match ctor {
          Tuple(n) => {
            guard nargs == n else {
              abort("Tac2intern.intern_pat_rec: assertion failed")
            }
            let ts = @list.List(Array::makei(n, _ => GTypVar(fresh_id(env))))
            typing_env_unify(loc?, env, t, GTypRef(ctor, ts))
            (t2intern_ctor_data_of_tuple(n), ts)
          }
          Other(kn) => {
            let data = interp_constructor(kn)
            let nexpectargs = data.cdata_args.length()
            if nargs != nexpectargs {
              error_nargs_mismatch(loc?, kn, nexpectargs, nargs)
            }
            let subst = Array::makei(data.cdata_prms, _ => fresh_id(env))
            let substf = (i : Int32) => GTypVar(subst[i])
            let types = data.cdata_args.map(t => {
              typing_env_subst_type(substf, t)
            })
            let targs = @list.List(Array::makei(data.cdata_prms, substf))
            let ans = GTypRef(Other(data.cdata_type), targs)
            typing_env_unify(loc?, env, t, ans)
            (t2intern_ctor_data_for_patterns(kn, data), types)
          }
        }
      }
      let args_a = args.to_array()
      let argts_a = argts.to_array()
      guard args_a.length() == argts_a.length() else {
        raise @clib.InvalidArgument("List.fold_left2")
      }
      let mut patvars = @sorted_map.SortedMap::empty()
      let pats = []
      for i in 0..<args_a.length() {
        let (argvars, arg) = t2intern_intern_pat_rec(env, args_a[i], argts_a[i])
        patvars = t2intern_union_patvars(patvars, argvars)
        pats.push(arg)
      }
      (patvars, @lib.CAst::make(WPatRef(ctor, @list.List(pats)), loc?))
    }
    CPatRecord(pats) => {
      let (kn, tparam, args) = t2intern_intern_record(env, loc, pats)
      typing_env_unify(loc?, env, t, GTypRef(Other(kn), tparam))
      let mut patvars = @sorted_map.SortedMap::empty()
      let pats = []
      for a in args {
        match a {
          MissingField(_) => pats.push(t2intern_catchall())
          PresentField((arg, argty)) => {
            let (argvars, arg) = t2intern_intern_pat_rec(env, arg, argty)
            patvars = t2intern_union_patvars(patvars, argvars)
            pats.push(arg)
          }
        }
      }
      let args = @list.List(pats)
      let ctor = { ctyp: Some(kn), cnargs: args.length(), cindx: Closed(0), }
      (patvars, @lib.CAst::make(WPatRef(ctor, args), loc?))
    }
    CPatCnv(pat, typ) => {
      let typ = t2intern_intern_type(env, typ)
      typing_env_unify(loc?, env, t, typ)
      t2intern_intern_pat_rec(env, pat, typ)
    }
    CPatOr(Empty) => abort("Tac2intern.intern_pat_rec: assertion failed")
    CPatOr(More(first, tail=rest)) => {
      let (patvars, first) = t2intern_intern_pat_rec(env, first, t)
      let rest = rest.map(pat => {
        let (patvars_, pat) = t2intern_intern_pat_rec(env, pat, t)
        // [Id.Map.equal (fun (_, t) (loc, t') -> unify ?loc env t t'; true)]
        let l = @kernel.id_map_bindings(patvars)
        let r = @kernel.id_map_bindings(patvars_)
        let mut eq = true
        let mut i = 0
        while true {
          if i >= l.length() || i >= r.length() {
            eq = l.length() == r.length()
            break
          }
          let (id1, (_, t1)) = l[i]
          let (id2, (loc2, t2)) = r[i]
          if id1 != id2 {
            eq = false
            break
          }
          typing_env_unify(loc?=loc2, env, t1, t2)
          i += 1
        }
        // TODO say what variables are differently bound
        if !eq {
          let leftdom = @sorted_set.SortedSet::from_iter(patvars.keys())
          let rightdom = @sorted_set.SortedSet::from_iter(patvars_.keys())
          let only_left = leftdom.difference(rightdom)
          let only_right = rightdom.difference(leftdom)
          let pp_side = (side : String, vars : @sorted_set.SortedSet[String]) => {
            if vars.is_empty() {
              @lib.mt()
            } else {
              @lib.spc() +
              @lib.str("(") +
              @lib.str(side) +
              @lib.str(" pattern also binds ") +
              @lib.pr_enum(
                (id : String) => @lib.str(id),
                @list.List(@kernel.id_set_elements(vars)),
              ) +
              @lib.str(")")
            }
          }
          @lib.user_err(
            @lib.str("These patterns do not bind the same variables") +
            pp_side("left", only_left) +
            pp_side("right", only_right) +
            @lib.str("."),
            loc?,
          )
        }
        pat
      })
      (patvars, @lib.CAst::make(WPatOr(@list.List::cons(first, rest)), loc?))
    }
  }
}

///|
/// [intern_pat env cpat t]
fn t2intern_intern_pat(
  env : TypingEnv,
  cpat : RawPatexpr,
  t : GlbTypexpr[Int32],
) -> (@sorted_map.SortedMap[String, MixTypeScheme], @lib.CAst[T2internWipPatR]) raise {
  let (patvars, pat) = t2intern_intern_pat_rec(env, cpat, t)
  (patvars.map((_, v) => monomorphic(v.1)), pat)
}

///|
/// [glb_of_wip_pat_r]
fn t2intern_glb_of_wip_pat_r(p : T2internWipPatR) -> GlbPat {
  match p {
    WPatVar(x) => GPatVar(x)
    WPatAtm(atm) => GPatAtm(atm)
    WPatRef(ctor, pats) => GPatRef(ctor, pats.map(t2intern_glb_of_wip_pat))
    WPatOr(pats) => GPatOr(pats.map(t2intern_glb_of_wip_pat))
    WPatAs(p, x) => GPatAs(t2intern_glb_of_wip_pat(p), x.v)
  }
}

///|
/// [glb_of_wip_pat]
fn t2intern_glb_of_wip_pat(pat : @lib.CAst[T2internWipPatR]) -> GlbPat {
  t2intern_glb_of_wip_pat_r(pat.v)
}
