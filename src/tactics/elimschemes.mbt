// Port of tactics/elimschemes.ml: the schemes related to case analysis and
// recursion (registered scheme kinds "rect_dep", "ind_nodep", "case_dep",
// ...), and the lookup of default eliminators.
//
// Deviations:
// * The scheme kinds are top-level [let]s, as in OCaml; their declaration
//   cannot fail at initialisation (a duplicate key would be an anomaly),
//   so an error there aborts.
// * [Indset] is a sorted set of [@kernel.Inductive]; the summary is
//   registered by a top-level [let] ([Summary.ref]).
// * The printer of the "deprecated-lookup-elim-by-name" warning cannot
//   raise: a reference missing from the name table ([Not_found] escaping
//   from [Termops.pr_global_env] upstream) is printed in its debug form.
// * [Pp.fmt] is written out with [str]/[spc].
// * Names are single [KerName]s (see PORTING.md): the user and canonical
//   kernel names of [lookup_eliminator_by_name] coincide.

///|
/// [prop_but_default_dependent_elim]
let elsch_prop_but_default_dependent_elim : Ref[
  @sorted_set.SortedSet[@kernel.Inductive],
] = @library.Summary::ref_(
  name="PROP-BUT-DEFAULT-DEPENDENT-ELIM",
  @sorted_set.SortedSet::empty(),
)

///|
/// [inPropButDefaultDepElim]
let elsch_in_prop_but_default_dep_elim : (@kernel.Inductive) -> @library.Obj = @library.declare_object(
  @library.superglobal_object(
    "prop_but_default_dependent_elim",
    cache=i => {
      elsch_prop_but_default_dependent_elim.val = elsch_prop_but_default_dependent_elim.val.insert(
        i,
      )
    },
    subst=Some((subst, i) => @kernel.subst_ind(subst, i)),
    discharge=i => Some(i),
  ),
)

///|
/// [declare_prop_but_default_dependent_elim i]: declares that an inductive
/// should be eliminated dependently even though it is in Prop.
pub fn declare_prop_but_default_dependent_elim(
  i : @kernel.Inductive,
) -> Unit raise {
  @library.Lib::add_leaf(elsch_in_prop_but_default_dep_elim(i))
}

///|
/// [is_prop_but_default_dependent_elim i]
pub fn is_prop_but_default_dependent_elim(i : @kernel.Inductive) -> Bool {
  elsch_prop_but_default_dependent_elim.val.contains(i)
}

///|
/// [pseudo_sort_quality_for_elim ind mip]: the quality of the inductive,
/// except if it is prop_but_default_dependent_elim, in which case [Type].
pub fn pseudo_sort_quality_for_elim(
  ind : @kernel.Inductive,
  mip : @kernel.OneInductiveBody,
) -> @kernel.Quality {
  let s = mip.mind_sort
  if s.is_prop() && is_prop_but_default_dependent_elim(ind) {
    @kernel.qtype
  } else {
    s.quality()
  }
}

///|
/// [default_case_analysis_dependence env ind]: [false] on inductives which
/// cannot be eliminated dependently or are in Prop without being declared
/// prop_but_default_dependent_elim.
pub fn default_case_analysis_dependence(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Bool {
  let specif = @kernel.lookup_mind_specif(env, ind)
  let (_, mip) = specif
  @pretyping.always_dependent_elim(specif) &&
  (!mip.mind_sort.is_prop() || is_prop_but_default_dependent_elim(ind))
}

// Induction/recursion schemes ------------------------------------------------

///|
fn elsch_build_induction_scheme_in_type(
  env : @kernel.Env,
  dep : Bool,
  sort : @engine.QualityOrSet,
  ind : @kernel.Inductive,
) -> (@kernel.Constr, @engine.UState) raise {
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, pind) = sigma.fresh_inductive_instance(
    rigid=@engine.univ_rigid,
    env,
    ind,
  )
  let (sigma, sort) = sigma.fresh_sort_in_quality(rigid=UnivRigid, sort)
  let (sigma, c) = @pretyping.build_induction_scheme(env, sigma, pind, dep, sort)
  (@engine.to_constr(sigma, c), sigma.ustate())
}

///|
fn elsch_declare(
  key : String,
  f : IndividualSchemeObjectFunction,
) -> SchemeKind[Individual] {
  declare_individual_scheme_object(key, f) catch {
    e => abort("Elimschemes: " + e.to_string())
  }
}

///|
let elsch_rect_dep : SchemeKind[Individual] = elsch_declare("rect_dep", (
  env,
  _,
  x,
) => elsch_build_induction_scheme_in_type(
  env,
  true,
  @engine.quality_or_set_qtype,
  x,
))

///|
let elsch_rec_dep : SchemeKind[Individual] = elsch_declare("rec_dep", (
  env,
  _,
  x,
) => elsch_build_induction_scheme_in_type(env, true, QSet, x))

///|
let elsch_ind_dep : SchemeKind[Individual] = elsch_declare("ind_dep", (
  env,
  _,
  x,
) => elsch_build_induction_scheme_in_type(
  env,
  true,
  @engine.quality_or_set_prop,
  x,
))

///|
let elsch_sind_dep : SchemeKind[Individual] = elsch_declare("sind_dep", (
  env,
  _,
  x,
) => elsch_build_induction_scheme_in_type(
  env,
  true,
  @engine.quality_or_set_sprop,
  x,
))

///|
let elsch_rect_nodep : SchemeKind[Individual] = elsch_declare("rect_nodep", (
  env,
  _,
  x,
) => elsch_build_induction_scheme_in_type(
  env,
  false,
  @engine.quality_or_set_qtype,
  x,
))

///|
let elsch_rec_nodep : SchemeKind[Individual] = elsch_declare("rec_nodep", (
  env,
  _,
  x,
) => elsch_build_induction_scheme_in_type(env, false, QSet, x))

///|
let elsch_ind_nodep : SchemeKind[Individual] = elsch_declare("ind_nodep", (
  env,
  _,
  x,
) => elsch_build_induction_scheme_in_type(
  env,
  false,
  @engine.quality_or_set_prop,
  x,
))

///|
let elsch_sind_nodep : SchemeKind[Individual] = elsch_declare("sind_nodep", (
  env,
  _,
  x,
) => elsch_build_induction_scheme_in_type(
  env,
  false,
  @engine.quality_or_set_sprop,
  x,
))

///|
/// [elim_scheme ~dep ~to_kind]: induction/recursion schemes.
pub fn elim_scheme(
  dep~ : Bool,
  to_kind~ : @engine.QualityOrSet,
) -> SchemeKind[Individual] raise {
  match to_kind {
    Qual(q) =>
      match q {
        QConstant(QSProp) if dep => elsch_sind_dep
        QConstant(QProp) if dep => elsch_ind_dep
        QConstant(QType) | QVar(_) if dep => elsch_rect_dep
        QConstant(QSProp) => elsch_sind_nodep
        QConstant(QProp) => elsch_ind_nodep
        QConstant(QType) | QVar(_) => elsch_rect_nodep
        QGlobal(_) =>
          @lib.user_err(
            @lib.str(
              "Cannot automatically lookup elimination scheme for global sort.",
            ),
          )
      }
    QSet => if dep { elsch_rec_dep } else { elsch_rec_nodep }
  }
}

///|
/// [elimination_suffix s]
pub fn elimination_suffix(s : @engine.QualityOrSet) -> String raise {
  match s {
    Qual(QConstant(QSProp)) => "_sind"
    Qual(QConstant(QProp)) => "_ind"
    Qual(QConstant(QType)) | Qual(QVar(_)) => "_rect"
    QSet => "_rec"
    Qual(QGlobal(_)) =>
      @lib.user_err(
        @lib.str(
          "Cannot automatically lookup elimination scheme for global sort.",
        ),
      )
  }
}

///|
/// [make_elimination_ident id s]
pub fn make_elimination_ident(
  id : String,
  s : @engine.QualityOrSet,
) -> String raise {
  @engine.add_suffix(id, elimination_suffix(s))
}

// Look up function for the default elimination constant ----------------------

///|
fn elsch_lookup_eliminator_by_name_aux(
  env : @kernel.Env,
  ind_sp : @kernel.Inductive,
  s : @engine.QualityOrSet,
) -> @kernel.GlobRef raise {
  let kn = ind_sp.mind
  let i = ind_sp.idx
  let mpu = kn.get_modpath()
  let ind_id = env.lookup_mind(kn).mind_packets[i].mind_typename
  let id = make_elimination_ident(ind_id, s)
  let knu = @kernel.KerName::make(mpu, id)
  // Try first to get an eliminator defined in the same section as the
  // inductive type
  let cst = knu
  if env.mem_constant(cst) {
    ConstRef(cst)
  } else {
    // Then try to get a user-defined eliminator in some other places using
    // short name (e.g. for "eq_rec")
    @library.Nametab::locate(@library.qualid_of_ident(id)) catch {
      @library.NotFound =>
        @lib.user_err(
          @lib.strbrk("Cannot find the elimination combinator ") +
          @lib.str(id) +
          @lib.strbrk(", the elimination of the inductive definition ") +
          @library.Nametab::pr_global_env(
            @sorted_set.SortedSet::empty(),
            IndRef(ind_sp),
          ) +
          @lib.strbrk(" on sort ") +
          s.pr(@engine.quality_printer_of_binders(@engine.empty_binders)) +
          @lib.strbrk(" is probably not allowed."),
        )
      e => raise e
    }
  }
}

///|
fn elsch_pr_global_env(env : @kernel.Env, r : @kernel.GlobRef) -> @lib.Pp {
  @engine.pr_global_env(env, r) catch {
    @library.NotFound => @lib.str(r.to_string())
  }
}

///|
fn elsch_pp_scheme(s : SchemeKind[Individual]) -> @lib.Pp {
  @lib.str(scheme_kind_name(s))
}

///|
let elsch_deprecated_lookup_by_name : @lib.WarnMsg[
  (@kernel.Env, @kernel.Inductive, @engine.QualityOrSet, @kernel.GlobRef),
] = @lib.CWarnings::create(
  name="deprecated-lookup-elim-by-name",
  category=@lib.Deprecation::get_generic_cat("9.2"),
  w => {
    let (env, ind, to_kind, r) = w
    let pp_kind = (dep : Bool) => {
      let k = elim_scheme(dep~, to_kind~) catch {
        e => abort("Elimschemes.deprecated_lookup_by_name: " + e.to_string())
      }
      elsch_pp_scheme(k)
    }
    @lib.str("Found unregistered eliminator ") +
    elsch_pr_global_env(env, r) +
    @lib.str(" for ") +
    elsch_pr_global_env(env, IndRef(ind)) +
    @lib.str(" by name.") +
    @lib.spc() +
    @lib.str("Use \"Register Scheme\" with it instead") +
    @lib.spc() +
    @lib.str("(\"as ") +
    pp_kind(true) +
    @lib.str("\" if dependent or \"as ") +
    pp_kind(false) +
    @lib.str("\" if non dependent).")
  },
)

///|
fn elsch_lookup_eliminator_by_name(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  s : @engine.QualityOrSet,
) -> @kernel.GlobRef raise {
  let r = elsch_lookup_eliminator_by_name_aux(env, ind, s)
  elsch_deprecated_lookup_by_name.warn((env, ind, s, r))
  r
}

///|
/// [lookup_eliminator env ind s]: the default eliminator of [ind] on sort
/// [s]: a registered scheme, or (deprecated) a constant found by name.
pub fn lookup_eliminator(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  s : @engine.QualityOrSet,
) -> @kernel.GlobRef raise {
  let nodep_scheme_first = {
    // compat, add an option to control this and remove someday
    let (_, mip) = @kernel.lookup_mind_specif(env, ind)
    mip.mind_sort.is_prop() && !is_prop_but_default_dependent_elim(ind)
  }
  let deps = if nodep_scheme_first { [false, true] } else { [true, false] }
  let schemes = deps.map(dep => elim_scheme(dep~, to_kind=s))
  for scheme in schemes {
    match lookup_scheme(scheme, ind) {
      Some(c) => return c
      None => ()
    }
  }
  // XXX also lookup_scheme at less precise sort? eg if s=set try
  // to_kind:qtype
  elsch_lookup_eliminator_by_name(env, ind, s)
}

// Case Analysis ----------------------------------------------------------------

///|
fn elsch_build_case_analysis_scheme_in_type(
  env : @kernel.Env,
  dep : Bool,
  sort : @engine.QualityOrSet,
  ind : @kernel.Inductive,
) -> (@kernel.Constr, @engine.UState) raise {
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, indu) = sigma.fresh_inductive_instance(env, ind)
  let (sigma, sort) = sigma.fresh_sort_in_quality(rigid=UnivRigid, sort)
  let (sigma, c, _) = @pretyping.build_case_analysis_scheme(
    env, sigma, indu, dep, sort,
  )
  (c, sigma.ustate())
}

///|
/// [case_dep]
pub let case_dep : SchemeKind[Individual] = elsch_declare("case_dep", (
  env,
  _,
  x,
) => elsch_build_case_analysis_scheme_in_type(
  env,
  true,
  @engine.quality_or_set_qtype,
  x,
))

///|
/// [case_nodep]
pub let case_nodep : SchemeKind[Individual] = elsch_declare("case_nodep", (
  env,
  _,
  x,
) => elsch_build_case_analysis_scheme_in_type(
  env,
  false,
  @engine.quality_or_set_qtype,
  x,
))

///|
/// [casep_dep]
pub let casep_dep : SchemeKind[Individual] = elsch_declare("casep_dep", (
  env,
  _,
  x,
) => elsch_build_case_analysis_scheme_in_type(
  env,
  true,
  @engine.quality_or_set_prop,
  x,
))

///|
/// [casep_nodep]
pub let casep_nodep : SchemeKind[Individual] = elsch_declare("casep_nodep", (
  env,
  _,
  x,
) => elsch_build_case_analysis_scheme_in_type(
  env,
  false,
  @engine.quality_or_set_prop,
  x,
))

///|
/// [scase_dep]
pub let scase_dep : SchemeKind[Individual] = elsch_declare("scase_dep", (
  env,
  _,
  x,
) => elsch_build_case_analysis_scheme_in_type(
  env,
  true,
  @engine.quality_or_set_sprop,
  x,
))

///|
/// [scase_nodep]
pub let scase_nodep : SchemeKind[Individual] = elsch_declare("scase_nodep", (
  env,
  _,
  x,
) => elsch_build_case_analysis_scheme_in_type(
  env,
  false,
  @engine.quality_or_set_sprop,
  x,
))

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(elsch_in_prop_but_default_dep_elim)
  @clib.keep_alive(casep_nodep)
  @clib.keep_alive(scase_dep)
  @clib.keep_alive(scase_nodep)
}
