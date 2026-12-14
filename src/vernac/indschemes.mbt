// Port of vernac/indschemes.ml (+ indschemes.mli): entry points for
// manually or automatically declaring new schemes (Boolean equality,
// decidable equality, case analysis, induction/recursion, rewriting and
// congruence schemes, the Scheme, Scheme Equality and Combined Scheme
// commands, the "All" predicate and its theorem, and the default schemes
// declared with every inductive type).
//
// Created by Hugo Herbelin from contents related to inductive schemes
// initially developed by Christine Paulin (induction schemes), Vincent
// Siles (decidable equality and boolean equality) and Matthieu Sozeau
// (combined scheme) in file command.ml, Sep 2009.
//
// Names: [resolved_scheme] is [ResolvedScheme], [declare_mind_function] is
// [DeclareMindFunction]; [Internal.do_scheme_all] is the plain
// [do_scheme_all] (DeclareInd's is [DeclareInd::do_scheme_all]). Private
// helpers carry the prefix [isch_].
//
// Deviations:
// - [CDebug] is not ported: the debug flag "indschemes" is the plain flag
//   [indschemes_debug] (messages are printed with [Feedback.msg_debug]).
// - [Exninfo]: the error re-raised by [try_declare_scheme] keeps the
//   location of the original error ([Loc.get_loc]), looking through
//   [TacticFailure] (whose info is the info of the error it carries
//   upstream); the original error is looked at through [LocatedError]
//   wrappers and [TacticFailure].
// - The optional [?all_depth] of [declare_mind_function] is an explicit
//   [Int?] argument of [DeclareMindFunction].
// - [Term.decompose_prod]/[decompose_prod_n] (not exported by src/kernel)
//   are private helpers; [Vars.universes_of_constr] is the second component
//   of [@kernel.sort_and_universes_of_constr], as upstream.
// - [List.hd []], [List.iter2]/[fold_left2] on lists of different lengths,
//   [assert false] abort; [list_split_rev_at] past the end raises
//   [Failure "List.split_when: Invalid argument"] and [fold_left' []]
//   [Invalid_argument "fold_left'"] as upstream.

///|
/// [Indschemes.resolved_scheme]: data of an inductive scheme with name
/// resolved (name, dependent flag, inductive, sort).
pub type ResolvedScheme = (
  Lident,
  Bool,
  @kernel.Inductive,
  @engine.QualityOrSet,
)

///|
/// [internal_flag]: flag for internal message display.
priv enum IschInternalFlag {
  /// kernel action, a message is displayed
  UserAutomaticRequest
  /// user action, a message is displayed
  UserIndividualRequest
}

// Flags governing automatic synthesis of schemes

///|
let isch_elim_flag : Ref[Bool] = Ref(true)

///|
let isch_bifinite_elim_flag : Ref[Bool] = Ref(false)

///|
let isch_case_flag : Ref[Bool] = Ref(false)

///|
let isch_eq_flag : Ref[Bool] = Ref(false)

///|
let isch_eq_dec_flag : Ref[Bool] = Ref(false)

///|
let isch_rewriting_flag : Ref[Bool] = Ref(false)

///|
fn isch_declare_flag(key : Array[String], r : Ref[Bool]) -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: key,
    optread: () => r.val,
    optwrite: b => r.val = b,
  }) catch {
    e =>
      abort(
        "Indschemes: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
fn init {
  isch_declare_flag(["Elimination", "Schemes"], isch_elim_flag)
  isch_declare_flag(
    ["Nonrecursive", "Elimination", "Schemes"],
    isch_bifinite_elim_flag,
  )
  isch_declare_flag(["Case", "Analysis", "Schemes"], isch_case_flag)
  isch_declare_flag(["Boolean", "Equality", "Schemes"], isch_eq_flag)
  isch_declare_flag(["Decidable", "Equality", "Schemes"], isch_eq_dec_flag)
  isch_declare_flag(["Rewriting", "Schemes"], isch_rewriting_flag)
}

///|
fn isch_is_eq_flag() -> Bool {
  isch_eq_flag.val
}

// Util

///|
fn isch_define(
  poly~ : @engine.PolyFlags,
  loc? : @lib.Loc,
  name : String,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  types : @kernel.Constr?,
) -> (@kernel.GlobRef, @engine.UniversesEntry) raise {
  ignore(loc)
  let info = DeclareInfo::make(poly~)
  let cinfo = CInfo::make(name~, typ=types)
  declare_definition_full(info~, cinfo~, opaque_=false, body=c, sigma)
}

// Boolean equality

///|
fn isch_declare_beq_scheme_gen(
  locmap : @tactics.Locmap?,
  poly : @engine.PolyFlags,
  names : @list.List[(Int32, String)],
  kn : @kernel.KerName,
) -> Unit raise {
  @tactics.define_mutual_scheme(locmap?, poly~, beq_scheme_kind, names, kn)
}

///|
/// [debug] (the CDebug flag "indschemes").
pub let indschemes_debug : Ref[Bool] = Ref(false)

///|
fn isch_alarm(
  what : @lib.Pp,
  internal : IschInternalFlag,
  msg : @lib.Pp,
) -> @lib.Pp? {
  match internal {
    UserAutomaticRequest => {
      if indschemes_debug.val {
        @lib.Feedback::msg_debug(
          @lib.hov(0, msg) + @lib.fnl() + what + @lib.str(" not defined."),
        )
      }
      None
    }
    UserIndividualRequest => Some(msg)
  }
}

///|
fn isch_extract_exn(e : Error) -> Error {
  match @lib.Loc::strip(e) {
    @engine.TacticFailure(e) => isch_extract_exn(e)
    e => e
  }
}

///|
/// The location of the [Exninfo.info] of [e]: [Proofview.apply] re-raises
/// the info of the tactic's error on [TacticFailure], so the location of
/// an error carried by [TacticFailure] is the location of the failure.
fn isch_exn_loc(e : Error) -> @lib.Loc? {
  match @lib.Loc::get_loc(e) {
    Some(loc) => Some(loc)
    None =>
      match @lib.Loc::strip(e) {
        @engine.TacticFailure(e) => isch_exn_loc(e)
        _ => None
      }
  }
}

///|
fn isch_try_declare_scheme(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  what : @lib.Pp,
  f : (
    @tactics.Locmap?,
    @engine.PolyFlags,
    @list.List[(Int32, String)],
    @kernel.KerName,
  ) -> Unit raise,
  internal : IschInternalFlag,
  names : @list.List[(Int32, String)],
  kn : @kernel.KerName,
) -> Unit raise {
  f(locmap, poly, names, kn) catch {
    e if @lib.CErrors::noncritical(e) => {
      let msg = match isch_extract_exn(e) {
        ParameterWithoutEquality(cst) =>
          isch_alarm(
            what,
            internal,
            @lib.str("Boolean equality not found for parameter ") +
            @printing.pr_global(cst) +
            @lib.str("."),
          )
        InductiveWithProduct =>
          isch_alarm(
            what,
            internal,
            @lib.str("Unable to decide equality of functional arguments."),
          )
        InductiveWithSort =>
          isch_alarm(
            what,
            internal,
            @lib.str("Unable to decide equality of type arguments."),
          )
        NonSingletonProp(ind) =>
          isch_alarm(
            what,
            internal,
            @lib.str("Cannot extract computational content from proposition ") +
            @lib.quote(@printing.pr_inductive(@library.Global::env(), ind)) +
            @lib.str("."),
          )
        EqNotFound(ind_) =>
          isch_alarm(
            what,
            internal,
            @lib.str("Boolean equality on ") +
            @lib.quote(@printing.pr_inductive(@library.Global::env(), ind_)) +
            @lib.strbrk(" is missing."),
          )
        UndefinedCst(s) =>
          isch_alarm(
            what,
            internal,
            @lib.strbrk("Required constant ") +
            @lib.str(s) +
            @lib.str(" undefined."),
          )
        AlreadyDeclared(_, _) as exn => {
          let msg = @lib.CErrors::print(exn)
          isch_alarm(what, internal, msg)
        }
        DecidabilityMutualNotSupported =>
          isch_alarm(
            what,
            internal,
            @lib.str(
              "Decidability lemma for mutual inductive types not supported.",
            ),
          )
        EqUnknown(s) =>
          isch_alarm(
            what,
            internal,
            @lib.str("Found unsupported ") +
            @lib.str(s) +
            @lib.str(" while building Boolean equality."),
          )
        NoDecidabilityCoInductive =>
          isch_alarm(
            what,
            internal,
            @lib.str("Scheme Equality is only for inductive types."),
          )
        DecidabilityIndicesNotSupported =>
          isch_alarm(
            what,
            internal,
            @lib.str("Inductive types with indices not supported."),
          )
        ConstructorWithNonParametricInductiveType(ind) =>
          isch_alarm(
            what,
            internal,
            @lib.strbrk(
              "Unsupported constructor with an argument whose type is a non-parametric inductive type.",
            ) +
            @lib.strbrk(" Type ") +
            @lib.quote(@printing.pr_inductive(@library.Global::env(), ind)) +
            @lib.str(" is applied to an argument which is not a variable."),
          )
        InternalDependencies =>
          isch_alarm(
            what,
            internal,
            @lib.strbrk(
              "Inductive types with internal dependencies in constructors not supported.",
            ),
          )
        e =>
          isch_alarm(
            what,
            internal,
            @lib.str("Unexpected error during scheme creation: ") +
            @lib.CErrors::print(e),
          )
      }
      match msg {
        None => ()
        Some(msg) => raise @lib.UserError(isch_exn_loc(e), msg)
      }
    }
    e => raise e
  }
}

///|
fn isch_beq_scheme_msg(mind : @kernel.KerName) -> @lib.Pp raise {
  let mib = @library.Global::lookup_mind(mind)
  // TODO: mutual inductive case
  let inds : Array[@kernel.Inductive] = Array::makei(
    mib.mind_packets.length(),
    i => { mind, idx: i, },
  )
  let prs = inds.map(ind => {
    @lib.quote(@printing.pr_inductive(@library.Global::env(), ind))
  })
  @lib.str("Boolean equality on ") + @lib.pr_enum(x => x, @list.List(prs))
}

///|
fn isch_declare_beq_scheme_with(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  l : @list.List[(Int32, String)],
  kn : @kernel.KerName,
) -> Unit raise {
  isch_try_declare_scheme(
    locmap?,
    poly~,
    isch_beq_scheme_msg(kn),
    isch_declare_beq_scheme_gen,
    UserIndividualRequest,
    l,
    kn,
  )
}

///|
fn isch_try_declare_beq_scheme(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  kn : @kernel.KerName,
) -> Unit raise {
  // TODO: handle Fix, eventually handle proof-irrelevance; improve
  // decidability by depending on decidability for the parameters rather
  // than on the bl and lb properties
  isch_try_declare_scheme(
    locmap?,
    poly~,
    isch_beq_scheme_msg(kn),
    isch_declare_beq_scheme_gen,
    UserAutomaticRequest,
    @list.List([]),
    kn,
  )
}

///|
/// [Indschemes.declare_beq_scheme ?locmap ~poly mind]: build and register
/// the boolean equalities associated to an inductive type.
pub fn declare_beq_scheme(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  mi : @kernel.KerName,
) -> Unit raise {
  isch_declare_beq_scheme_with(locmap?, poly~, @list.List([]), mi)
}

// Case analysis schemes

///|
fn isch_is_qprop(q : @kernel.Quality) -> Bool {
  q is QConstant(QProp)
}

///|
fn isch_declare_one_case_analysis_scheme(
  loc? : @lib.Loc,
  poly~ : @engine.PolyFlags,
  ind : @kernel.Inductive,
) -> Unit raise {
  let (mib, mip) as specif = @library.Global::lookup_inductive(ind)
  let kind = @tactics.pseudo_sort_quality_for_elim(ind, mip)
  let (dep, suff) = if isch_is_qprop(kind) {
    (@tactics.case_nodep, Some("case"))
  } else if !@pretyping.always_dependent_elim(specif) {
    (@tactics.case_nodep, None)
  } else {
    (@tactics.case_dep, Some("case"))
  }
  let id = match suff {
    None => None
    // the auto generated eliminator may be called "case" instead of eg
    // "case_nodep"
    Some(suff) => Some(mip.mind_typename + "_" + suff)
  }
  let kelim = @pretyping.elim_sort((mib, mip))
  if @kernel.raw_eliminates_to(kelim.quality(), @kernel.qtype) {
    @tactics.define_individual_scheme(loc?, poly~, dep, id, ind)
  }
}

// Induction/recursion schemes

///|
fn isch_declare_one_induction_scheme(
  loc? : @lib.Loc,
  poly~ : @engine.PolyFlags,
  ind : @kernel.Inductive,
) -> Unit raise {
  let (mib, mip) as specif = @library.Global::lookup_inductive(ind)
  let kind = @tactics.pseudo_sort_quality_for_elim(ind, mip)
  let from_prop = isch_is_qprop(kind)
  let depelim = @pretyping.always_dependent_elim(specif)
  let kelim = (mip : @kernel.OneInductiveBody) => {
    if mip.mind_sort.is_sprop() && @pretyping.mis_is_recursive(mip) {
      @list.List::singleton(@engine.quality_or_set_sprop)
    } else {
      @pretyping.constant_sorts_below(@pretyping.elim_sort((mib, mip)))
    }
  }
  let all : @list.List[@engine.QualityOrSet] = @list.List([
    @engine.quality_or_set_qtype,
    @engine.quality_or_set_prop,
    QSet,
    @engine.quality_or_set_sprop,
  ])
  // List.fold_right (fun x acc -> List.intersect equal acc x)
  let kelims = mib.mind_packets.map(kelim)
  let mut kelim_ = all
  for i = kelims.length() - 1; i >= 0; i = i - 1 {
    let x = kelims[i]
    kelim_ = kelim_.filter(s => x.contains(s))
  }
  let kelim = if @library.Global::sprop_allowed() {
    kelim_
  } else {
    kelim_.filter(s => !s.is_sprop())
  }
  let elims = @list.List([
    (@engine.quality_or_set_qtype, "rect"),
    (@engine.quality_or_set_prop, "ind"),
    (@engine.QualityOrSet::QSet, "rec"),
    (@engine.quality_or_set_sprop, "sind"),
  ]).filter(p => kelim.contains(p.0))
  let elims = elims.map(p => {
    let (to_kind, dflt_suff) = p
    if from_prop {
      (@tactics.elim_scheme(dep=false, to_kind~), Some(dflt_suff))
    } else if depelim {
      (@tactics.elim_scheme(dep=true, to_kind~), Some(dflt_suff))
    } else {
      (@tactics.elim_scheme(dep=false, to_kind~), None)
    }
  })
  for x in elims {
    let (kind, suff) = x
    let id = match suff {
      None => None
      // the auto generated eliminator may be called "rect" instead of eg
      // "rect_dep"
      Some(suff) => Some(mip.mind_typename + "_" + suff)
    }
    @tactics.define_individual_scheme(loc?, poly~, kind, id, ind)
  }
}

///|
fn isch_declare_induction_schemes(
  locmap~ : @tactics.Locmap = @tactics.Locmap::default(None),
  poly~ : @engine.PolyFlags,
  kn : @kernel.KerName,
) -> Unit raise {
  let mib = @library.Global::lookup_mind(kn)
  if mib.mind_finite != CoFinite {
    for i = 0; i < mib.mind_packets.length(); i = i + 1 {
      let loc = @tactics.Locmap::lookup(locmap~, { mind: kn, idx: i, })
      isch_declare_one_induction_scheme(loc?, poly~, { mind: kn, idx: i, })
    }
  }
}

// Decidable equality

///|
fn isch_declare_eq_decidability_gen(
  locmap : @tactics.Locmap?,
  poly : @engine.PolyFlags,
  names : @list.List[(Int32, String)],
  kn : @kernel.KerName,
) -> Unit raise {
  let mib = @library.Global::lookup_mind(kn)
  if mib.mind_finite != CoFinite {
    @tactics.define_mutual_scheme(locmap?, poly~, eq_dec_scheme_kind, names, kn)
  }
}

///|
fn isch_eq_dec_scheme_msg(ind : @kernel.Inductive) -> @lib.Pp raise {
  // TODO: mutual inductive case
  @lib.str("Decidable equality on ") +
  @lib.quote(@printing.pr_inductive(@library.Global::env(), ind))
}

///|
fn isch_declare_eq_decidability_scheme_with(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  l : @list.List[(Int32, String)],
  kn : @kernel.KerName,
) -> Unit raise {
  isch_try_declare_scheme(
    locmap?,
    poly~,
    isch_eq_dec_scheme_msg({ mind: kn, idx: 0, }),
    isch_declare_eq_decidability_gen,
    UserIndividualRequest,
    l,
    kn,
  )
}

///|
fn isch_try_declare_eq_decidability(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  kn : @kernel.KerName,
) -> Unit raise {
  isch_try_declare_scheme(
    locmap?,
    poly~,
    isch_eq_dec_scheme_msg({ mind: kn, idx: 0, }),
    isch_declare_eq_decidability_gen,
    UserAutomaticRequest,
    @list.List([]),
    kn,
  )
}

///|
/// [Indschemes.declare_eq_decidability ?locmap ~poly mind]
pub fn declare_eq_decidability(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  mi : @kernel.KerName,
) -> Unit raise {
  isch_declare_eq_decidability_scheme_with(locmap?, poly~, @list.List([]), mi)
}

///|
fn isch_ignore_error(f : () -> Unit raise) -> Unit raise {
  f() catch {
    e if @lib.CErrors::noncritical(e) => ()
    e => raise e
  }
}

///|
/// [Indschemes.declare_rewriting_schemes ?loc ~poly ind]: build and
/// register rewriting schemes for an equality-like inductive type.
pub fn declare_rewriting_schemes(
  loc? : @lib.Loc,
  poly~ : @engine.PolyFlags,
  ind : @kernel.Inductive,
) -> Unit raise {
  if @tactics.is_inductive_equality(@library.Global::env(), ind) {
    // Expect the equality to be symmetric
    isch_ignore_error(() => {
      @tactics.define_individual_scheme(
        loc?,
        poly~,
        @tactics.sym_scheme_kind,
        None,
        ind,
      )
    })
    @tactics.define_individual_scheme(
      loc?,
      poly~,
      @tactics.rew_r2l_scheme_kind,
      None,
      ind,
    )
    @tactics.define_individual_scheme(
      loc?,
      poly~,
      @tactics.rew_r2l_dep_scheme_kind,
      None,
      ind,
    )
    @tactics.define_individual_scheme(
      loc?,
      poly~,
      @tactics.rew_r2l_forward_dep_scheme_kind,
      None,
      ind,
    )
    // These ones expect the equality to be symmetric; the first one also
    // needs eq
    isch_ignore_error(() => {
      @tactics.define_individual_scheme(
        poly~,
        @tactics.rew_l2r_scheme_kind,
        None,
        ind,
      )
    })
    isch_ignore_error(() => {
      @tactics.define_individual_scheme(
        loc?,
        poly~,
        @tactics.sym_involutive_scheme_kind,
        None,
        ind,
      )
    })
    isch_ignore_error(() => {
      @tactics.define_individual_scheme(
        loc?,
        poly~,
        @tactics.rew_l2r_dep_scheme_kind,
        None,
        ind,
      )
    })
    isch_ignore_error(() => {
      @tactics.define_individual_scheme(
        loc?,
        poly~,
        @tactics.rew_l2r_forward_dep_scheme_kind,
        None,
        ind,
      )
    })
  }
}

///|
let isch_warn_cannot_build_congruence : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="cannot-build-congruence",
  category=@lib.CoreCategories::automation(),
  _ => @lib.strbrk("Cannot build congruence scheme because eq is not found."),
)

///|
fn isch_declare_congr_scheme(
  loc? : @lib.Loc,
  poly~ : @engine.PolyFlags,
  ind : @kernel.Inductive,
) -> Unit raise {
  let env = @library.Global::env()
  if @tactics.is_inductive_equality(env, ind) {
    match @library.lib_ref_opt("core.eq.type") {
      Some(_) =>
        @tactics.define_individual_scheme(
          loc?,
          poly~,
          @tactics.congr_scheme_kind,
          None,
          ind,
        )
      None => isch_warn_cannot_build_congruence.warn(())
    }
  }
}

// Scheme command

///|
/// Boolean on scheme_type checking if it is considered dependent.
fn isch_sch_isdep(t : SchemeType) -> Bool {
  match t {
    SchemeInduction | SchemeElimination => true
    SchemeMinimality | SchemeCase => false
  }
}

///|
fn isch_sch_isrec(t : SchemeType) -> Bool {
  match t {
    SchemeInduction | SchemeMinimality => true
    SchemeElimination | SchemeCase => false
  }
}

///|
/// Generate suffix for scheme given a target sort.
fn isch_scheme_suffix_gen(sch : Scheme, sort : @kernel.Quality) -> String {
  let ind_suffix = match (isch_sch_isrec(sch.sch_type), sch.sch_sort) {
    // The elimination suffix _ind/_sind/_rec/_rect
    (true, Qual(QConstant(QProp))) => "_ind"
    (true, Qual(QConstant(QSProp))) => "_sind"
    (true, Qual(QConstant(QType))) => "_rect"
    (true, QSet) => "_rec"
    // The _case suffix
    (false, Qual(QConstant(QSProp))) => "_scase"
    (false, Qual(QConstant(QType))) => "_caset"
    (false, _) => "_case"
    (_, Qual(QVar(_) | QGlobal(_))) =>
      abort("Indschemes.scheme_suffix_gen: assert false")
  }
  // Some schemes are deliminated with _dep or no_dep
  let dep_suffix = match (isch_sch_isdep(sch.sch_type), sort) {
    (true, QConstant(QProp)) => "_dep"
    (false, QConstant(QType)) | (false, QConstant(QSProp)) => "_nodep"
    (_, _) => ""
  }
  ind_suffix + dep_suffix
}

///|
fn isch_smart_ind(
  qid : @interp.OrByNotation[@library.Qualid],
) -> @kernel.Inductive raise {
  let ind = @interp.smart_global_inductive(qid)
  if @interp.dump() {
    @interp.add_glob(loc?=qid.loc, IndRef(ind))
  }
  ind
}

///|
/// Resolve the name of a scheme using an environment and extract some
/// important data such as the inductive type involved, whether it is a
/// dependent eliminator and its sort.
fn isch_name_and_process_scheme(
  env : @kernel.Env,
  x : (Lident?, Scheme),
) -> ResolvedScheme raise {
  match x {
    (Some(id), sch) =>
      (
        id,
        isch_sch_isdep(sch.sch_type),
        isch_smart_ind(sch.sch_qualid),
        sch.sch_sort,
      )
    (None, sch) => {
      // If no name has been provided, we build one from the types of the
      // ind requested
      let ind = isch_smart_ind(sch.sch_qualid)
      let sort_of_ind = @tactics.pseudo_sort_quality_for_elim(
        ind,
        @kernel.lookup_mind_specif(env, ind).1,
      )
      let suffix = isch_scheme_suffix_gen(sch, sort_of_ind)
      let newid = @engine.add_suffix(
        @library.Nametab::basename_of_global(IndRef(ind)),
        suffix,
      )
      let newref = @lib.CAst::make(newid)
      (newref, isch_sch_isdep(sch.sch_type), ind, sch.sch_sort)
    }
  }
}

///|
/// [Indschemes.do_mutual_induction_scheme ~register ?force_mutual env
/// ?isrec l]: mutual minimality/induction scheme. [force_mutual] forces
/// the construction of eliminators having the same predicates and methods
/// even if some of the inductives are not recursive. By default it is
/// [false] and some of the eliminators are defined as simple case
/// analysis. By default [isrec] is [true].
pub fn do_mutual_induction_scheme(
  register~ : Bool,
  force_mutual~ : Bool = false,
  env : @kernel.Env,
  isrec~ : Bool = true,
  l : @list.List[ResolvedScheme],
) -> Unit raise {
  let sigma = @engine.EvarMap::from_env(env)
  let (_, _, ind, _) = match l {
    More(x, tail=_) => x
    Empty => abort("Indschemes.do_mutual_induction_scheme: assert false")
  }
  let (sigma, (_, inst)) = sigma.fresh_inductive_instance(
    rigid=UnivRigid,
    env,
    ind,
  )
  let mut sigma = sigma
  let lrecspec = l.map(x => {
    let (_, dep, ind, sort) = x
    let (sigma_, sort) = sigma.fresh_sort_in_quality(rigid=UnivRigid, sort)
    sigma = sigma_
    (ind, dep, sort)
  })
  let (sigma, listdecl) = if isrec {
    @pretyping.build_mutual_induction_scheme(
      env,
      sigma,
      force_mutual~,
      lrecspec,
      inst,
    )
  } else {
    let mut sigma = sigma
    let cs = lrecspec.map(x => {
      let (ind, dep, sort) = x
      let (sigma_, c, _) = @pretyping.build_case_analysis_scheme(
        env,
        sigma,
        (ind, inst),
        dep,
        sort,
      )
      sigma = sigma_
      c
    })
    (sigma, cs)
  }
  let poly = get_current_poly()
  let is_mutual = isrec && listdecl.length() > 1
  let declare_one = (
    sigma : @engine.EvarMap,
    decl : @kernel.Constr,
    x : ResolvedScheme,
  ) => {
    let (fi, dep, ind, sort) = x
    let decltype = @pretyping.get_type_of(env, sigma, decl)
    // the schemes share the global levels replacing their unification levels
    let (cst, univs) = isch_define(
      loc?=fi.loc,
      poly~,
      fi.v,
      sigma,
      decl,
      Some(decltype),
    )
    let sigma = sigma.set_ustate(sigma.ustate().demote_global_univ_entry(univs))
    let kind = if !register {
      None
    } else if is_mutual {
      // don't make induction use mutual schemes
      None
    } else if isrec {
      Some(@tactics.elim_scheme(dep~, to_kind=sort))
    } else {
      match sort {
        Qual(QConstant(QType)) =>
          Some(if dep { @tactics.case_dep } else { @tactics.case_nodep })
        Qual(QConstant(QProp)) =>
          Some(if dep { @tactics.casep_dep } else { @tactics.casep_nodep })
        Qual(QConstant(QSProp)) =>
          Some(if dep { @tactics.scase_dep } else { @tactics.scase_nodep })
        // currently we don't have standard scheme kinds for this
        QSet | Qual(QVar(_) | QGlobal(_)) => None
      }
    }
    match kind {
      None => ()
      // TODO locality
      Some(kind) =>
        @pretyping.declare_scheme(
          SuperGlobal,
          @tactics.scheme_kind_name(kind),
          (IndRef(ind), cst),
        )
    }
    sigma
  }
  let decls = listdecl.to_array()
  let ls = l.to_array()
  if decls.length() != ls.length() {
    abort("Indschemes.do_mutual_induction_scheme: List.fold_left2")
  }
  let mut sigma = sigma
  for i, decl in decls {
    sigma = declare_one(sigma, decl, ls[i])
  }
  let lrecnames = l.map(x => x.0.v)
  fixpoint_message(None, lrecnames)
}

///|
/// [Indschemes.do_scheme ~register env l]: main call to interpret the
/// Scheme command.
pub fn do_scheme(
  register~ : Bool,
  env : @kernel.Env,
  l : @list.List[(Lident?, Scheme)],
) -> Unit raise {
  let isrec = match l {
    More((_, sch), tail=Empty) => isch_sch_isrec(sch.sch_type)
    _ =>
      if l.all(x => isch_sch_isrec(x.1.sch_type)) {
        true
      } else {
        @lib.user_err(@lib.str("Mutually defined schemes should be recursive."))
      }
  }
  let lnamedepindsort = l.map(x => isch_name_and_process_scheme(env, x))
  do_mutual_induction_scheme(register~, env, isrec~, lnamedepindsort)
}

///|
/// [Indschemes.do_scheme_equality ?locmap ~poly sch id]: main call to the
/// Scheme Equality command.
pub fn do_scheme_equality(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  sch : EqualitySchemeType,
  id : @interp.OrByNotation[@library.Qualid],
) -> Unit raise {
  let ind = isch_smart_ind(id)
  let mind = ind.mind
  match sch {
    SchemeBooleanEquality | SchemeEquality => {
      declare_beq_scheme(locmap?, poly~, mind)
      if sch == SchemeEquality {
        declare_eq_decidability(locmap?, poly~, mind)
      }
    }
    SchemeRewriting => {
      let loc = match locmap {
        None => None
        Some(locmap) => @tactics.Locmap::lookup(locmap~, ind)
      }
      declare_rewriting_schemes(loc?, poly~, ind)
    }
  }
}

// Combined scheme
// Matthieu Sozeau, Dec 2006

///|
fn[A] isch_list_split_rev_at(
  index : Int32,
  l : @list.List[A],
) -> (@list.List[A], @list.List[A]) raise {
  let mut i = 0
  let mut acc = @list.List([])
  let mut l = l
  while true {
    match l {
      More(hd, tail=tl) =>
        if i == index {
          return (acc, tl)
        } else {
          i = i + 1
          acc = acc.prepend(hd)
          l = tl
        }
      Empty => raise Failure("List.split_when: Invalid argument")
    }
  }
  abort("unreachable")
}

///|
fn[A] isch_fold_left_prime(f : (A, A) -> A, l : @list.List[A]) -> A raise {
  match l {
    Empty => raise @clib.InvalidArgument("fold_left'")
    More(hd, tail=tl) => tl.fold(init=hd, f)
  }
}

///|
fn isch_mk_rocq_and(
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(@library.Global::env(), @library.lib_ref("core.and.type"))
}

///|
fn isch_mk_rocq_conj(
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(@library.Global::env(), @library.lib_ref("core.and.conj"))
}

///|
fn isch_mk_rocq_prod(
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(@library.Global::env(), @library.lib_ref("core.prod.type"))
}

///|
fn isch_mk_rocq_pair(
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  sigma.fresh_global(
    @library.Global::env(),
    @library.lib_ref("core.prod.intro"),
  )
}

///|
/// [Term.decompose_prod]: the binders are innermost first.
fn isch_decompose_prod(
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  let mut l = @list.List([])
  let mut c = c
  while true {
    match c {
      Prod(na, t, b) => {
        l = l.prepend((na, t))
        c = b
      }
      Cast(t, _, _) => c = t
      _ => break
    }
  }
  (l, c)
}

///|
/// [Term.decompose_prod_n]
fn isch_decompose_prod_n(
  n : Int32,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  if n < 0 {
    @lib.anomaly(
      @lib.str("decompose_prod_n: integer parameter must be positive."),
    )
  }
  let mut l = @list.List([])
  let mut n = n
  let mut c = c
  while n != 0 {
    match c {
      Prod(na, t, b) => {
        l = l.prepend((na, t))
        n = n - 1
        c = b
      }
      Cast(t, _, _) => c = t
      _ => @lib.anomaly(@lib.str("decompose_prod_n: not enough products."))
    }
  }
  (l, c)
}

///|
fn isch_build_combined_scheme(
  env : @kernel.Env,
  schemes : @list.List[@kernel.KerName],
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  let mut sigma = @engine.EvarMap::from_env(env)
  let defs = schemes.map(cst => {
    let (sigma_, c) = sigma.fresh_constant_instance(env, cst)
    sigma = sigma_
    (c, @kernel.type_of_constant_in(env, c.0, c.1))
  })
  let sigma = sigma
  let find_inductive = (cst : @kernel.KerName, ty : @kernel.Constr) => {
    let (ctx, _arity) = isch_decompose_prod(ty)
    let error = () => {
      @lib.user_err(
        @lib.str("Combined Scheme: the type of ") +
        @printing.pr_constant(env, cst) +
        @lib.str(" does not end with a quantification over an inductive type."),
      )
    }
    match ctx {
      Empty => error()
      More((_, last), tail=_) =>
        match @kernel.decompose_app(last).0 {
          Ind(ind, u) => {
            let (_, spec) = @kernel.lookup_mind_specif(env, ind)
            (ctx, (ind, u), spec.mind_nrealargs)
          }
          _ => error()
        }
    }
  }
  let (_c, t) = match defs {
    More(x, tail=_) => x
    Empty => abort("Indschemes.build_combined_scheme: List.hd")
  }
  let schemes_a = schemes.to_array()
  let defs_a = defs.to_array()
  if schemes_a.length() != defs_a.length() {
    abort("Indschemes.build_combined_scheme: List.iter2")
  }
  for i, cst in schemes_a {
    ignore(find_inductive(cst, defs_a[i].1))
  }
  let (ctx, _ind, nargs) = find_inductive(schemes_a[0], t)
  // We check if ALL the predicates are in Prop, if so we use propositional
  // conjunction '/\', otherwise we use the simple product '*'.
  let inprop = defs.all(x => {
    isch_is_qprop(@pretyping.get_sort_quality_of(env, sigma, x.1))
  })
  let (mk_and, mk_conj) = if inprop {
    (isch_mk_rocq_and, isch_mk_rocq_conj)
  } else {
    (isch_mk_rocq_prod, isch_mk_rocq_pair)
  }
  // Number of clauses, including the predicates quantification
  let prods = @engine.nb_prod(sigma, t) - (nargs + 1)
  let (sigma, rocqand) = mk_and(sigma)
  let (sigma, rocqconj) = mk_conj(sigma)
  let relargs = @engine.rel_vect(0, prods)
  let mut concls = @list.List([])
  for x in defs {
    let (cst, t) = x
    concls = concls.prepend(
      (
        @kernel.mk_app(Const(cst.0, cst.1), relargs),
        isch_decompose_prod_n(prods, t).1,
      ),
    )
  }
  let (concl_bod, concl_typ) = isch_fold_left_prime(
    (
      acc : (@kernel.Constr, @kernel.Constr),
      x : (@kernel.Constr, @kernel.Constr),
    ) => {
      let (accb, acct) = acc
      let (cst, x) = x
      (
        @kernel.mk_app(rocqconj, [x, acct, cst, accb]),
        @kernel.mk_app(rocqand, [x, acct]),
      )
    },
    concls,
  )
  let decls : @list.List[@kernel.RelDecl] = ctx.rev_map(x => {
    LocalAssum(x.0, x.1)
  })
  let (ctx, _) = isch_list_split_rev_at(prods, decls)
  let typ = ctx.fold(init=concl_typ, (d, c) => @engine.mk_prod_wo_letin(c, d))
  let body = @kernel.it_mk_lambda_or_letin(concl_bod, { decls: ctx, })
  let sigma = @pretyping.check(env, sigma, body, typ)
  (sigma, body, typ)
}

///|
/// [Indschemes.do_combined_scheme name csts]: combine a list of schemes
/// into a conjunction of them.
pub fn do_combined_scheme(
  name : Lident,
  csts : @list.List[@kernel.KerName],
) -> Unit raise {
  let (sigma, body, typ) = isch_build_combined_scheme(
    @library.Global::env(),
    csts,
  )
  let poly = get_current_poly()
  let _ = isch_define(poly~, loc?=name.loc, name.v, sigma, body, Some(typ))
  fixpoint_message(None, @list.List::singleton(name.v))
}

// Scheme for the all predicate and its theorem

///|
/// [Indschemes.declare_mind_function]: [?all_depth ~poly entry univs].
pub type DeclareMindFunction = (
  Int32?,
  @engine.PolyFlags,
  @kernel.MutualInductiveEntry,
  @engine.NamedUniversesEntry,
) -> @kernel.KerName raise

///|
fn isch_all_poly_flag() -> @engine.PolyFlags raise {
  @engine.PolyFlags::make(
    univ_poly=true,
    collapse_sort_variables=true,
    cumulative=true,
  )
}

///|
fn isch_do_scheme_all_predicate(
  all_depth? : Int32,
  declare_mind~ : DeclareMindFunction,
  kn : @kernel.KerName,
  mib : @kernel.MutualInductiveBody,
  strpos : @list.List[Bool],
  s_all : String,
  key_all : String,
) -> @kernel.KerName raise {
  // generate all predicate
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, (_, u)) = sigma.fresh_inductive_instance(
    rigid=@engine.univ_rigid,
    env,
    { mind: kn, idx: 0, },
  )
  let (uctx, mentry) = @tactics.generate_all_predicate(
    env, sigma, kn, u, mib, strpos, s_all,
  )
  // declare it
  let poly_flag = isch_all_poly_flag()
  let univs = uctx.univ_entry(poly=poly_flag)
  let kn_nested = declare_mind(all_depth, poly_flag, mentry, univs)
  // register it
  for i, _ in mib.mind_packets {
    @pretyping.declare_scheme(
      SuperGlobal,
      key_all,
      (IndRef({ mind: kn, idx: i, }), IndRef({ mind: kn_nested, idx: i, })),
    )
  }
  kn_nested
}

///|
fn isch_do_scheme_all_theorem(
  kn : @kernel.KerName,
  mib : @kernel.MutualInductiveBody,
  kn_nested : @kernel.KerName,
  focus : Int32,
  strpos : @list.List[Bool],
  s_all_thm : String,
  key_all_thm : String,
) -> Unit raise {
  // generate all theorem
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, (_, u)) = sigma.fresh_inductive_instance(
    sort_rigid=true,
    rigid=@engine.univ_rigid,
    env,
    { mind: kn, idx: focus, },
  )
  let (sigma, thm) = @tactics.generate_all_theorem(
    env, sigma, kn, kn_nested, focus, u, mib, strpos,
  )
  // universe
  let uctx = sigma.ustate()
  let uctx = uctx.collapse_sort_variables(only_above_prop=true)
  let uctx = uctx.normalize_variables()
  let uctx = uctx.minimize()
  let sigma = sigma.set_ustate(uctx)
  let thm = uctx.nf_universes(thm)
  let uctx = uctx.restrict(@kernel.sort_and_universes_of_constr(thm).1)
  let sigma = sigma.set_ustate(uctx)
  // declare it
  let poly_flag = isch_all_poly_flag()
  let info = DeclareInfo::make(poly=poly_flag)
  let fth_name = @engine.add_suffix(
    mib.mind_packets[focus].mind_typename,
    s_all_thm,
  )
  let cinfo = CInfo::make(name=fth_name, typ=(None : @kernel.Constr?))
  let fth_ref = declare_definition(
    info~,
    cinfo~,
    opaque_=false,
    body=thm,
    sigma,
  )
  // register it
  @pretyping.declare_scheme(
    SuperGlobal,
    key_all_thm,
    (IndRef({ mind: kn, idx: focus, }), fth_ref),
  )
}

///|
fn isch_do_all_forall(
  user_call_scheme~ : Bool = false,
  all_depth? : Int32,
  declare_mind~ : DeclareMindFunction,
  kn : @kernel.KerName,
  strpos : @list.List[String]?,
) -> Unit raise {
  let env = @library.Global::env()
  let mib = env.lookup_mind(kn)
  let is_prim_record = mib.mind_packets
    .iter()
    .any(ind => ind.mind_record is PrimRecord(_))
  if !is_prim_record {
    let (strpos, (s_all, s_all_thm), (key_all, key_all_thm)) = @tactics.compute_positive_uparams_and_suffix(
      env, kn, mib, strpos,
    )
    if strpos.any(b => b) {
      let kn_nested = isch_do_scheme_all_predicate(
        all_depth?,
        declare_mind~,
        kn,
        mib,
        strpos,
        s_all,
        key_all,
      )
      for focus, _ in mib.mind_packets {
        isch_do_scheme_all_theorem(
          kn, mib, kn_nested, focus, strpos, s_all_thm, key_all_thm,
        )
      }
    }
  } else if user_call_scheme {
    @lib.user_err(@lib.str("Not implemented for primitive records."))
  }
}

///|
fn isch_map_inductive_block(
  locmap~ : @tactics.Locmap = @tactics.Locmap::default(None),
  poly~ : @engine.PolyFlags,
  f : (@lib.Loc?, @engine.PolyFlags, @kernel.Inductive) -> Unit raise,
  kn : @kernel.KerName,
  n : Int32,
) -> Unit raise {
  for i = 0; i < n; i = i + 1 {
    let loc = @tactics.Locmap::lookup(locmap~, { mind: kn, idx: i, })
    f(loc, poly, { mind: kn, idx: i, })
  }
}

///|
/// Depth Generation of all predicate at definition of a new inductive type
/// (option "Depth Scheme All").
let isch_default_all_depth_opt : @library.Getter[Int32] = @library.declare_int_option_and_ref(
  key=["Depth", "Scheme", "All"],
  value=0,
) catch {
  e =>
    abort(
      "Indschemes: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
fn isch_default_all_depth(
  kn : @kernel.KerName,
  _mib : @kernel.MutualInductiveBody,
) -> Int32 {
  let env = @library.Global::env()
  let mib = env.lookup_mind(kn)
  if @pretyping.mis_is_nested(env, kn, mib) {
    (isch_default_all_depth_opt.get)() - 1
  } else {
    (isch_default_all_depth_opt.get)()
  }
}

///|
/// [Indschemes.declare_default_schemes ?locmap ~poly ?all_depth
/// ~declare_mind kn]: hook called at each inductive type definition.
pub fn declare_default_schemes(
  locmap? : @tactics.Locmap,
  poly~ : @engine.PolyFlags,
  all_depth? : Int32,
  declare_mind~ : DeclareMindFunction,
  kn : @kernel.KerName,
) -> Unit raise {
  let mib = @library.Global::lookup_mind(kn)
  let all_depth = match all_depth {
    Some(d) => d
    None => isch_default_all_depth(kn, mib)
  }
  let n = mib.mind_packets.length()
  if isch_elim_flag.val &&
    (mib.mind_finite != BiFinite || isch_bifinite_elim_flag.val) &&
    mib.mind_typing_flags.check_positive {
    isch_declare_induction_schemes(locmap?, poly~, kn)
  }
  if all_depth > 0 && mib.mind_finite != CoFinite {
    isch_do_all_forall(all_depth=all_depth - 1, declare_mind~, kn, None)
  }
  if isch_case_flag.val {
    isch_map_inductive_block(
      locmap?,
      poly~,
      (loc, poly, ind) => {
        isch_declare_one_case_analysis_scheme(loc?, poly~, ind)
      },
      kn,
      n,
    )
  }
  if isch_is_eq_flag() {
    isch_try_declare_beq_scheme(locmap?, poly~, kn)
  }
  if isch_eq_dec_flag.val {
    isch_try_declare_eq_decidability(locmap?, poly~, kn)
  }
  if isch_rewriting_flag.val {
    isch_map_inductive_block(
      poly~,
      locmap?,
      (loc, poly, ind) => isch_declare_congr_scheme(loc?, poly~, ind),
      kn,
      n,
    )
  }
  if isch_rewriting_flag.val {
    isch_map_inductive_block(
      poly~,
      locmap?,
      (loc, poly, ind) => declare_rewriting_schemes(loc?, poly~, ind),
      kn,
      n,
    )
  }
}

///|
/// [Indschemes.Internal.do_scheme_all ~user_call_scheme ~declare_mind id
/// strpos]: create the All predicate with its theorem all_forall. Use
/// [DeclareInd::do_scheme_all] instead to avoid needing to pass
/// [declare_mind].
pub fn do_scheme_all(
  user_call_scheme~ : Bool,
  declare_mind~ : DeclareMindFunction,
  id : @interp.OrByNotation[@library.Qualid],
  strpos : @list.List[String]?,
) -> Unit raise {
  let ind = isch_smart_ind(id)
  isch_do_all_forall(user_call_scheme~, declare_mind~, ind.mind, strpos)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(isch_warn_cannot_build_congruence)
  @clib.keep_alive(isch_default_all_depth_opt)
}
