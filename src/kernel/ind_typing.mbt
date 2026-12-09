// Port of kernel/indTyping.ml: type checking of a mutual inductive entry
// (parameters, arities, constructors, universe constraints, squashing,
// primitive record eligibility, template polymorphism and cumulativity).
//
// Differences with the OCaml version:
// * [typecheck_inductive] returns a [TypecheckedInductive] record instead
//   of an 8-tuple, and each block is an [IndTypingBlock] record instead of
//   the nested tuple [((arity, lc), (indices, splayed_lc), squash, relies)].
// * [CErrors.user_err] is [@lib.user_err]; anomalies are [abort].

///|
/// IndTyping.NotPrimRecordReason.t
#derive(Eq, Debug)
pub(all) enum NotPrimRecordReason {
  MustNotBeSquashed
  MustHaveRelevantProj
  MustHaveProj
  MustNotHaveAnonProj
}

///|
/// IndTyping.inductive_arity
#derive(Eq, Debug)
pub(all) struct InductiveArity {
  user_arity : Constr
  sort : Sort
}

///|
/// One typechecked block of the mutual inductive:
/// [(arity, lc)] (with parameters), [(indices, splayed_lc)] (without
/// parameters), the squashing information and whether the inductive relies
/// on indices not mattering.
#derive(Debug)
pub(all) struct IndTypingBlock {
  arity : InductiveArity
  lc : Array[Constr]
  indices : RelContext
  splayed_lc : Array[(RelContext, Constr)]
  squashed : SquashInfo?
  relies_on_indices_not_mattering : Bool
}

///|
/// Result of [typecheck_inductive] (the OCaml tuple).
pub(all) struct TypecheckedInductive {
  /// environment with inductives + parameters in rel context
  env_ar_par : Env
  /// abstracted universes
  univs : Universes
  template : TemplateUniverses?
  /// checked variance info (section universes at the beginning)
  variance : Array[Variance]?
  /// record entry (checked to be OK)
  record : Array[String]??
  /// if a primitive record was requested: either why it is not OK, or
  /// whether it has eta
  not_prim_or_has_eta : Result[HasEta, NotPrimRecordReason]?
  params : RelContext
  data : Array[IndTypingBlock]
}

// ---------------------------------------------------------------------------
// Check name unicity.

///|
/// [check_constructors_names(env, idset, ids)] checks that all the
/// constructor names appearing in [ids] are not present in [idset], and
/// returns the new set of names.
fn check_constructors_names(
  env : Env,
  idset : @sorted_set.SortedSet[String],
  ids : Array[String],
) -> @sorted_set.SortedSet[String] raise InductiveError {
  let mut idset = idset
  for c in ids {
    if idset.contains(c) {
      raise InductiveError(env, SameNamesConstructors(c))
    }
    idset = idset.insert(c)
  }
  idset
}

///|
/// [mind_check_names(env, mie)] checks the names of an inductive types
/// declaration, and raises the corresponding exceptions when two types or
/// two constructors have the same name.
fn mind_check_names(
  env : Env,
  mie : MutualInductiveEntry,
) -> Unit raise InductiveError {
  let mut indset : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  let mut cstset : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  for ind in mie.mind_entry_inds {
    let id = ind.mind_entry_typename
    if indset.contains(id) {
      raise InductiveError(env, SameNamesTypes(id))
    }
    cstset = check_constructors_names(env, cstset, ind.mind_entry_consnames)
    indset = indset.insert(id)
  }
}

// ---------------------------------------------------------------------------
// Type checking

///|
priv enum RecordArgInfo {
  NoRelevantArg
  /// At least one arg with variable relevance.
  MaybeRelevantArg
  /// When the record is relevant at least one arg is relevant. When the
  /// record is in a polymorphic sort this can mean one arg is in the same
  /// sort.
  HasRelevantArg
}

///|
priv struct UnivInfo {
  ind_squashed : SquashInfo?
  record_arg_info : RecordArgInfo
  ind_template : Bool
  ind_univ : Sort
  /// missing u <= ind_univ constraints
  missing : @list.List[Sort]
}

///|
fn indtyping_add_squash(q : Quality, info : UnivInfo) -> UnivInfo {
  match (q, info.ind_univ.quality()) {
    (QVar(_), _) | (_, QVar(_)) =>
      match info.ind_squashed {
        None =>
          {
            ..info,
            ind_squashed: Some(
              SometimesSquashed(@sorted_set.SortedSet::singleton(q)),
            ),
          }
        Some(AlwaysSquashed) => info
        Some(SometimesSquashed(qs)) =>
          { ..info, ind_squashed: Some(SometimesSquashed(qs.insert(q))), }
      }
    // no qvar involved: no instantiation can resolve this constraint
    _ => { ..info, ind_squashed: Some(AlwaysSquashed), }
  }
}

///|
/// IndTyping.compute_elim_squash
fn compute_elim_squash(
  is_real_arg~ : Bool = false,
  env : Env,
  u : Sort,
  info : UnivInfo,
) -> UnivInfo {
  let info = if !is_real_arg {
    info
  } else {
    match info.record_arg_info {
      HasRelevantArg => info
      NoRelevantArg | MaybeRelevantArg =>
        match u.relevance() {
          Irrelevant => info
          Relevant => { ..info, record_arg_info: HasRelevantArg, }
          RelevanceVar(q) =>
            if env.universes().is_above_prop(q) ||
              QVar(q) == info.ind_univ.quality() {
              { ..info, record_arg_info: HasRelevantArg, }
            } else {
              { ..info, record_arg_info: MaybeRelevantArg, }
            }
        }
    }
  }
  if env.ignore_elim_constraints() {
    return info
  }
  let indu = info.ind_univ
  if !env.universes().check_leq(u.univ(), indu.univ()) {
    match indu {
      SProp | Prop => indtyping_add_squash(u.quality(), info)
      // Impredicative Set squashes must be AlwaysSquashed:
      // Inductive.is_squashed_gen only checks quality elimination for
      // SometimesSquashed, and Type eliminates to all qualities.
      Set if env.is_impredicative_set() =>
        { ..info, ind_squashed: Some(AlwaysSquashed), }
      Set | Type(_) | GSort(_, _) | VSort(_, _) =>
        { ..info, missing: info.missing.prepend(u), }
    }
  } else if env.qualities().eliminates_to(indu.quality(), u.quality()) {
    info
  } else {
    match (indu, u) {
      (VSort(q, _), SProp | Prop) if env.universes().is_above_prop(q) => info
      _ => indtyping_add_squash(u.quality(), info)
    }
  }
}

///|
fn check_context_univs(
  ctor~ : Bool,
  env : Env,
  info : UnivInfo,
  ctx : RelContext,
) -> UnivInfo raise {
  let mut info = info
  let mut env = env
  for d in ctx.oldest_first() {
    match d {
      LocalAssum(_, t) => {
        // could be retyping if it becomes available in the kernel
        let tj = infer_type(env, t)
        info = compute_elim_squash(is_real_arg=ctor, env, tj.utj_type, info)
      }
      LocalDef(_, _, _) => ()
    }
    env = env.push_rel(d)
  }
  info
}

///|
fn eq_squashed(a : SquashInfo, b : SquashInfo) -> Bool {
  match (a, b) {
    (SometimesSquashed(a), SometimesSquashed(b)) => a == b
    (AlwaysSquashed, AlwaysSquashed) => true
    _ => false
  }
}

///|
fn check_indices_matter(
  env_params : Env,
  info : UnivInfo,
  indices : RelContext,
) -> (UnivInfo, Bool) raise {
  let with_indices = check_context_univs(ctor=false, env_params, info, indices)
  let same_squashed = match (info.ind_squashed, with_indices.ind_squashed) {
    (None, None) => true
    (Some(a), Some(b)) => eq_squashed(a, b)
    _ => false
  }
  let relies_on_indices_not_mattering = !same_squashed ||
    info.missing.to_array() != with_indices.missing.to_array()
  if env_params.indices_matter() {
    // indices constraints are enforced, so this inductive does not rely on
    // indices not mattering
    (with_indices, false)
  } else {
    (info, relies_on_indices_not_mattering)
  }
}

///|
/// [env_ar] contains the inductives before the current ones in the block,
/// and no parameters.
fn indtyping_check_arity(
  template~ : Bool,
  env_params : Env,
  env_ar : Env,
  na : String,
  arity : Constr,
) -> (Env, (Constr, RelContext, UnivInfo)) raise {
  let arity = infer_type(env_params, arity).utj_val
  let (indices, ind_sort) = env_params.dest_arity(arity)
  let univ_info = {
    ind_squashed: None,
    record_arg_info: NoRelevantArg,
    ind_template: template,
    ind_univ: ind_sort,
    missing: @list.List([]),
  }
  // We do not need to generate the universe of the arity with params; if
  // later, after the validation of the inductive definition, full_arity is
  // used as argument or subject to cast, an upper universe will be generated
  let arity = it_mk_prod_or_letin(arity, env_params.rel_context())
  // An inductive type lives in a sort, so it is always Relevant
  (
    env_ar.push_rel(LocalAssum({ name: Name(na), relevance: Relevant, }, arity)),
    (arity, indices, univ_info),
  )
}

///|
fn check_constructor_univs(
  env_ar_par : Env,
  info : UnivInfo,
  splayed : (RelContext, Constr),
) -> UnivInfo raise {
  // We ignore the output, positivity will check that it's the expected
  // inductive type
  check_context_univs(ctor=true, env_ar_par, info, splayed.0)
}

///|
priv struct CheckedBlock {
  arity : Constr
  lc : Array[Constr]
  indices : RelContext
  splayed_lc : Array[(RelContext, Constr)]
  univ_info : UnivInfo
  relies_on_indices_not_mattering : Bool
}

///|
fn indtyping_check_constructors(
  env_params~ : Env,
  env_ar_par~ : Env,
  isrecord : Bool,
  params : RelContext,
  lc : Array[Constr],
  arity_data : (Constr, RelContext, UnivInfo),
) -> CheckedBlock raise {
  let (arity, indices, univ_info) = arity_data
  let lc = lc.map(c => infer_type(env_ar_par, c).utj_val)
  let splayed_lc = lc.map(c => env_ar_par.whd_decompose_prod_decls(c))
  let univ_info = if isrecord {
    // SProp and sort poly primitive records are OK, if we squash and become
    // fakerecord also OK
    univ_info
  } else {
    match lc.length() {
      // Empty type: sort poly must squash
      0 => compute_elim_squash(env_ar_par, SProp, univ_info)
      1 =>
        // 1 constructor with no arguments also OK in SProp (to make things
        // easier on ourselves when reducing we forbid letins) unless
        // ind_univ is sort polymorphic (for ease of implementation)
        if env_ar_par.typing_flags().allow_uip &&
          splayed_lc[0].0.length() == 0 &&
          params.decls.all(d => d.is_local_assum()) &&
          indices.decls.all(d => d.is_local_assum()) &&
          univ_info.ind_univ.is_sprop() {
          univ_info
        } else {
          // 1 constructor with arguments must squash if SProp / sort poly
          // (we could allow arguments in SProp but the reduction rule is a
          // pain)
          compute_elim_squash(env_ar_par, Prop, univ_info)
        }
      // More than 1 constructor: must squash if Prop/SProp
      _ => compute_elim_squash(env_ar_par, Set, univ_info)
    }
  }
  let mut univ_info = univ_info
  for s in splayed_lc {
    univ_info = check_constructor_univs(env_ar_par, univ_info, s)
  }
  if univ_info.ind_template {
    match univ_info.ind_squashed {
      None | Some(AlwaysSquashed) => ()
      Some(SometimesSquashed(_)) =>
        @lib.user_err(
          @lib.str(
            "Cannot handle sometimes squashed template polymorphic type.",
          ),
        )
    }
  }
  // generalize the constructors over the parameters
  let lc = lc.map(c => it_mk_prod_or_letin(c, params))
  let (univ_info, relies_on_indices_not_mattering) = check_indices_matter(
    env_params, univ_info, indices,
  )
  {
    arity,
    lc,
    indices,
    splayed_lc,
    univ_info,
    relies_on_indices_not_mattering,
  }
}

///|
/// Checks whether the record can have primitive projections, and if so,
/// whether it has eta.
fn indtyping_check_record(
  env : Env,
  ignore_elim~ : Bool,
  data : Array[CheckedBlock],
) -> Result[HasEta, NotPrimRecordReason] raise InductiveError {
  let mut res : Result[HasEta, NotPrimRecordReason] = Ok(NoEta)
  for blk in data {
    let info = blk.univ_info
    if blk.indices.length() != 0 {
      // Primitive projections substitute only parameters and the record
      // value into projection types, so indexed primitive records are
      // unsound.
      raise InductiveError(env, BadEntry)
    } else if res is Err(_) {
      ()
    } else if info.ind_squashed is Some(_) {
      // records must have all projections definable -> equivalent to not
      // being squashed
      res = Err(MustNotBeSquashed)
    } else {
      // records must have 1 constructor with at least 1 argument, and no
      // anonymous fields
      let reason : NotPrimRecordReason? = if blk.splayed_lc.length() == 1 {
        let ctx = blk.splayed_lc[0].0
        if !ctx.decls.any(d => d.is_local_assum()) {
          Some(MustHaveProj)
        } else if ctx.decls.any(d => d.is_local_assum() && d.name() is Anonymous) {
          Some(MustNotHaveAnonProj)
        } else {
          None
        }
      } else {
        abort("Indtyping.check_record: not 1 constructor")
      }
      res = match reason {
        Some(reason) => Err(reason)
        None =>
          // Otherwise, we allow primitive projections but check if it has
          // eta
          if ignore_elim {
            Ok(AlwaysEta)
          } else {
            match info.record_arg_info {
              HasRelevantArg => Ok(AlwaysEta)
              MaybeRelevantArg =>
                match info.ind_univ {
                  SProp => Ok(AlwaysEta)
                  _ => Ok(MaybeEta)
                }
              NoRelevantArg =>
                // If there is no relevant projection, then we consider the
                // sort of the record to decide if it has eta
                match info.ind_univ {
                  SProp => Ok(AlwaysEta)
                  // relevant sorts don't have eta
                  GSort(_, _) | Set | Type(_) | Prop => Ok(NoEta)
                  // For sort variables it depends on the instantiation
                  VSort(_, _) => Ok(MaybeEta)
                }
            }
          }
      }
    }
  }
  res
}

// ---------------------------------------------------------------------------
// Template polymorphism

///|
fn indtyping_levels_to_string(s : @sorted_set.SortedSet[Level]) -> String {
  let parts = s.to_array().map(l => l.to_string())
  "{" + parts.join(", ") + "}"
}

///|
fn indtyping_plural(n : Int32, s : String) -> String {
  if n > 1 {
    s + "s"
  } else {
    s
  }
}

///|
/// Template univs must be unbounded from below for subject reduction (with
/// partially applied template poly, cf RFC 90).
///
/// We also forbid strict bounds from above because they lead to problems
/// when instantiated with algebraic universes (template_u < v can become
/// w+1 < v which we cannot yet handle).
fn check_unbounded_from_below(
  univs : @sorted_set.SortedSet[Level],
  csts : @sorted_set.SortedSet[UnivConstraint],
) -> Unit raise @lib.UserError {
  for c in csts {
    let bad = match c.kind {
      Eq | Lt =>
        if univs.contains(c.left) {
          Some(c.left)
        } else if univs.contains(c.right) {
          Some(c.right)
        } else {
          None
        }
      Le => if univs.contains(c.right) { Some(c.right) } else { None }
    }
    if bad is Some(bad) {
      @lib.user_err(
        @lib.str(
          "Universe level " +
          bad.to_string() +
          " cannot be template because it appears in constraint " +
          c.left.to_string() +
          c.kind.to_string() +
          c.right.to_string(),
        ),
      )
    }
  }
}

///|
fn check_not_appearing_univs(
  template_univs~ : @sorted_set.SortedSet[Level],
  univs : @sorted_set.SortedSet[Level],
) -> Unit raise @lib.UserError {
  let univs = template_univs.intersection(univs)
  if !univs.is_empty() {
    @lib.user_err(
      @lib.str(
        "Template " +
        indtyping_plural(univs.length(), "universe") +
        " " +
        indtyping_levels_to_string(univs) +
        " appear in illegal positions.",
      ),
    )
  }
}

///|
fn get_template_binding_arity(
  template_univs~ : @sorted_set.SortedSet[Level],
  c : Constr,
) -> (RelContext, QVar?, Level?, Sort)? raise @lib.UserError {
  let (decls, c) = decompose_prod_decls(c)
  fn check_level(u : Universe) -> Level? raise @lib.UserError {
    match u.level() {
      None => {
        check_not_appearing_univs(
          template_univs~,
          @sorted_set.SortedSet(u.levels()),
        )
        None
      }
      Some(l) => if template_univs.contains(l) { Some(l) } else { None }
    }
  }

  match c {
    Sort(Type(u) as s) => Some((decls, None, check_level(u), s))
    Sort(VSort(q, u) as s) =>
      // XXX check if q is a template qvar in anticipation of global qvars
      // existing
      Some((decls, Some(q), check_level(u), s))
    _ => None
  }
}

///|
fn check_no_increment(
  template_univs~ : @sorted_set.SortedSet[Level],
  u : Universe,
) -> Unit raise @lib.UserError {
  // forbid template poly with an increment on a template univ in the
  // conclusion otherwise repeatedly applying it can generate universes with
  // +2 which we cannot yet handle.
  let has_increment = u.exprs
    .iter()
    .any(e => template_univs.contains(e.0) && e.1 != 0)
  if has_increment {
    @lib.user_err(
      @lib.str(
        "Template polymorphism with conclusion strictly larger than a bound universe not supported.",
      ),
    )
  }
}

///|
fn indtyping_qvars_to_string(s : Array[QVar]) -> String {
  s.map(q => q.to_string()).join(" ")
}

///|
/// UContext.to_context_set: ((qvars, elim constraints), (levels, univ
/// constraints)).
fn indtyping_ucontext_to_context_set(
  uctx : UContext,
) -> (
  (@sorted_set.SortedSet[QVar], @sorted_set.SortedSet[ElimConstraint]),
  (@sorted_set.SortedSet[Level], @sorted_set.SortedSet[UnivConstraint]),
) {
  let mut qvars : @sorted_set.SortedSet[QVar] = @sorted_set.SortedSet::empty()
  for q in uctx.instance.quals {
    match q {
      QVar(v) => qvars = qvars.insert(v)
      _ => abort("UContext.to_context_set: non variable quality")
    }
  }
  let levels = @sorted_set.SortedSet(uctx.instance.univs)
  ((qvars, uctx.constraints.elims), (levels, uctx.constraints.univs))
}

///|
fn check_not_appearing(
  template_qvars : @sorted_set.SortedSet[QVar],
  template_univs : @sorted_set.SortedSet[Level],
  c : Constr,
) -> Unit raise @lib.UserError {
  let (qs, us) = sort_and_universes_of_constr(c)
  let qappearing = template_qvars.filter(qv => qs.contains(QVar(qv)))
  if !qappearing.is_empty() {
    @lib.user_err(
      @lib.str(
        "Template " +
        (if qappearing.length() == 1 { "quality" } else { "qualities" }) +
        " " +
        indtyping_qvars_to_string(qappearing.to_array()) +
        " appear in illegal positions.",
      ),
    )
  } else {
    check_not_appearing_univs(template_univs~, us)
  }
}

///|
fn check_not_appearing_rel_ctx(
  template_qvars : @sorted_set.SortedSet[QVar],
  template_univs : @sorted_set.SortedSet[Level],
  ctx : RelContext,
) -> Unit raise @lib.UserError {
  for d in ctx.to_array() {
    // Context.Rel.Declaration.iter_constr: body then type
    match d {
      LocalAssum(_, t) => check_not_appearing(template_qvars, template_univs, t)
      LocalDef(_, b, t) => {
        check_not_appearing(template_qvars, template_univs, b)
        check_not_appearing(template_qvars, template_univs, t)
      }
    }
  }
}

///|
/// IndTyping.get_template
fn get_template(
  template_context : AbstractContext,
  default_univs : Instance,
  params : RelContext,
  arity : Constr,
  lc : Array[Constr],
) -> TemplateUniverses raise @lib.UserError {
  let ((template_qvars, _), (template_univs, template_csts)) = indtyping_ucontext_to_context_set(
    template_context.repr(),
  )
  check_unbounded_from_below(template_univs, template_csts)

  // Template univs must only appear in the conclusion of the inductive and
  // linearly in the conclusion of parameters. This makes them Irrelevant
  // for conversion and also makes them easy to substitute. The inductive
  // and binding parameter types must be syntactically arities.

  // params: for each non-letin param, find whether it binds a template univ
  // or qvar. [None]: let-in; [Some(None)]: non binding assumption.
  let template_params : Array[(QVar?, Level?, Sort)??] = []
  for param in params.to_array() {
    match param {
      LocalDef(_, b, t) => {
        check_not_appearing(template_qvars, template_univs, b)
        check_not_appearing(template_qvars, template_univs, t)
        template_params.push(None)
      }
      LocalAssum(_, t) =>
        match get_template_binding_arity(template_univs~, t) {
          None | Some((_, None, None, _)) => {
            check_not_appearing(template_qvars, template_univs, t)
            template_params.push(Some(None))
          }
          Some((decls, qopt, lopt, s)) => {
            check_not_appearing_rel_ctx(template_qvars, template_univs, decls)
            template_params.push(Some(Some((qopt, lopt, s))))
          }
        }
    }
  }
  let mut qbound : @sorted_set.SortedSet[QVar] = @sorted_set.SortedSet::empty()
  let mut ubound : @sorted_set.SortedSet[Level] = @sorted_set.SortedSet::empty()
  for p in template_params {
    match p {
      None | Some(None) => ()
      Some(Some((qopt, lopt, _))) => {
        match lopt {
          None => ()
          Some(l) =>
            if ubound.contains(l) {
              @lib.user_err(
                @lib.str("Non-linear template level " + l.to_string()),
              )
            } else {
              ubound = ubound.insert(l)
            }
        }
        if qopt is Some(q) {
          qbound = qbound.insert(q)
        }
      }
    }
  }
  let q_unbound = template_qvars.difference(qbound)
  if !q_unbound.is_empty() {
    @lib.user_err(
      @lib.str(
        "Template " +
        (if q_unbound.length() == 1 { "quality" } else { "qualities" }) +
        " " +
        indtyping_qvars_to_string(q_unbound.to_array()) +
        " not bound by parameters.",
      ),
    )
  }
  let u_unbound = template_univs.difference(ubound)
  if !u_unbound.is_empty() {
    @lib.user_err(
      @lib.str(
        "Template " +
        indtyping_plural(u_unbound.length(), "universe") +
        " " +
        indtyping_levels_to_string(u_unbound) +
        " not bound by parameters.",
      ),
    )
  }

  // arity: don't use get_template_binding_arity, we allow constant template
  // poly (eg eq)
  let template_concl = {
    let (decls, s) = decompose_prod_decls(arity)
    let s = match s {
      Sort(s) => s
      _ =>
        @lib.user_err(
          @lib.str(
            "Template polymorphic inductive's type must be a syntactic arity.",
          ),
        )
    }
    check_not_appearing_rel_ctx(template_qvars, template_univs, decls)
    match s {
      SProp | Prop | Set => ()
      // typechecking will fail with "unbound qvar" if the quality isn't in
      // template_qvars
      VSort(_, u) => check_no_increment(template_univs~, u)
      GSort(_, u) | Type(u) => check_no_increment(template_univs~, u)
    }
    s
  }

  // ctors
  for c in lc {
    check_not_appearing(template_qvars, template_univs, c)
  }
  let template_param_arguments : Array[Sort?] = []
  for p in template_params {
    match p {
      None => ()
      Some(x) => template_param_arguments.push(x.map(t => t.2))
    }
  }
  // List.rev_map: params are most recent first, the arguments oldest first
  template_param_arguments.rev_in_place()

  // don't forget to check the default_univs qualities are all QType
  if !eq_sizes(template_context.size(), default_univs.length()) {
    abort("Incorrect default template universes declaration.")
  }
  guard default_univs.quals.iter().all(q => q == qtype) else {
    abort("get_template: default template qualities must be QType")
  }
  {
    template_param_arguments,
    template_context,
    template_concl,
    template_defaults: default_univs,
  }
}

///|
/// Environ.Internal.push_template_context
fn push_template_context(env : Env, uctx : UContext) -> Env raise {
  env.check_ucontext(uctx)
  let env = env.push_context(uctx, strict=false)
  let ((qvars, _), _) = indtyping_ucontext_to_context_set(uctx)
  env.set_universes(env.universes().add_template_qvars(qvars))
}

///|
/// IndTyping.typecheck_inductive: type checking for some inductive entry.
pub fn typecheck_inductive(
  env : Env,
  sec_univs~ : Instance?,
  mie : MutualInductiveEntry,
) -> TypecheckedInductive raise {
  if mie.mind_entry_inds.length() == 0 {
    abort("empty inductive types declaration.")
  }
  // Check unicity of names (redundant with safe_typing's add_field checks)
  mind_check_names(env, mie)
  guard env.rel_context().length() == 0 else {
    abort("typecheck_inductive: non empty rel context")
  }

  // Abstract universes
  let (env_univs, univs, template) : (
    Env,
    Universes,
    (Instance, AbstractContext)?,
  ) = match mie.mind_entry_universes {
    Monomorphic_ind_entry => (env, Monomorphic, None)
    Template_ind_entry(uctx=auctx, default_univs~) => {
      let env = push_template_context(env, auctx.repr())
      (env, Monomorphic, Some((default_univs, auctx)))
    }
    Polymorphic_ind_entry(auctx) => {
      env.check_ucontext(auctx.repr())
      let env = env.push_context(auctx.repr())
      (env, Polymorphic(auctx), None)
    }
  }
  let params = mie.mind_entry_params
  let blocks = mie.mind_entry_inds
  let template = match template {
    None => None
    Some((default_univs, template_context)) => {
      let (arity, lc) = if blocks.length() == 1 {
        (blocks[0].mind_entry_arity, blocks[0].mind_entry_lc)
      } else {
        @lib.user_err(
          @lib.str("Template-polymorphism not allowed with mutual inductives."),
        )
      }
      Some(get_template(template_context, default_univs, params, arity, lc))
    }
  }
  let has_template_poly = template is Some(_)

  // Params
  let (env_params, params) = check_context(env_univs, params)

  // Arities
  let mut env_ar = env_univs
  let arity_data = []
  for blk in blocks {
    let (env_ar2, d) = indtyping_check_arity(
      template=has_template_poly,
      env_params,
      env_ar,
      blk.mind_entry_typename,
      blk.mind_entry_arity,
    )
    env_ar = env_ar2
    arity_data.push(d)
  }
  let env_ar_par = env_ar.push_rel_context(params)

  // Constructors
  let isrecord = mie.mind_entry_record is Some(Some(_))
  let data = []
  for i, blk in blocks {
    data.push(
      indtyping_check_constructors(
        env_params~,
        env_ar_par~,
        isrecord,
        params,
        blk.mind_entry_lc,
        arity_data[i],
      ),
    )
  }
  let record = mie.mind_entry_record
  let (data, record, not_prim_or_has_eta) : (
    Array[CheckedBlock],
    Array[String]??,
    Result[HasEta, NotPrimRecordReason]?,
  ) = match record {
    // NotRecord or FakeRecord
    None | Some(None) => (data, record, None)
    Some(Some(ids)) => {
      // PrimRecord
      if ids.length() != data.length() {
        raise InductiveError(env_ar_par, BadEntry)
      }
      // We check if it can actually have primitive projections & eta
      match
        indtyping_check_record(
          env_ar_par,
          ignore_elim=env_ar_par.ignore_elim_constraints(),
          data,
        ) {
        Ok(has_eta) => {
          let has_eta = match mie.mind_entry_finite {
            BiFinite => has_eta
            Finite | CoFinite => NoEta
          }
          (data, record, Some(Ok(has_eta)))
        }
        Err(_) as reason => {
          // if someone tried to declare a record as SProp but it can't be
          // primitive we must squash.
          let data = data.map(blk => {
            ..blk,
            univ_info: compute_elim_squash(env_ar_par, Prop, blk.univ_info),
          })
          // back to FakeRecord with a reason why
          (data, Some(None), Some(reason))
        }
      }
    }
  }
  let variance = match mie.mind_entry_variance {
    None => None
    Some(variances) =>
      match univs {
        Monomorphic =>
          @lib.user_err(
            @lib.str(
              "Inductive cannot be both monomorphic and universe cumulative.",
            ),
          )
        Polymorphic(auctx) => {
          // no variance for qualities
          let univs0 = auctx.repr().instance.univs
          if univs0.length() != variances.length() {
            abort("Array.map2: invalid argument")
          }
          let univs1 : Array[(Level, Variance?)] = univs0.mapi((i, a) => {
            (a, variances[i])
          })
          let univs1 = match sec_univs {
            None => univs1
            Some(sec_univs) => {
              // no variance for qualities
              let sec : Array[(Level, Variance?)] = sec_univs.univs.map(u => {
                (u, None)
              })
              sec + univs1
            }
          }
          let arities = blocks.map(b => b.mind_entry_arity)
          let ctors = blocks.map(b => b.mind_entry_lc)
          let nparams = params.length()
          Some(
            infer_inductive(
              env_params~,
              env_ar_par~,
              nparams~,
              arities~,
              ctors~,
              univs1,
            ),
          )
        }
      }
  }
  for blk in data {
    let univ_info = blk.univ_info
    if !univ_info.missing.is_empty() {
      raise InductiveError(
        env,
        MissingUnivConstraints(univ_info.missing.to_array(), univ_info.ind_univ),
      )
    }
  }
  let data = data.map(blk => {
    arity: { user_arity: blk.arity, sort: blk.univ_info.ind_univ, },
    lc: blk.lc,
    indices: blk.indices,
    splayed_lc: blk.splayed_lc,
    squashed: blk.univ_info.ind_squashed,
    relies_on_indices_not_mattering: blk.relies_on_indices_not_mattering,
  })
  {
    env_ar_par,
    univs,
    template,
    variance,
    record,
    not_prim_or_has_eta,
    params,
    data,
  }
}
