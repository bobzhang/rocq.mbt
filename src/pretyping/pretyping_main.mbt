// Port of pretyping/pretyping.ml, part 1: bidirectionality hints, guard
// search, universe interpretation, evar checking, the pretyper record and
// [eval_pretyper]. The Default pretyper is in pretyping_main_part2.mbt and
// the entry points ([understand] & co.) in pretyping_main_part3.mbt.
//
// Deviations:
// * [GlobRefMap] (an [Environ.QGlobRef.Map]) is a plain
//   [SortedMap[GlobRef, Int]]: the [env] argument of the hint functions is
//   unused.
// * The local exception [Found] of [search_guard] is an early [return].
// * Locations are attached to errors by wrapping them in [LocatedError]; the
//   handlers that OCaml writes on the bare exception ([TypeError] in
//   [esearch_guard], [UnableToUnify | PretypeError] in [path_convertible],
//   the [Not_found] of [pretype_instance], whose [try] covers the
//   pretyper) also look through [LocatedError] ([pretyping_unlocated]).
// * [Evd.universe_of_name] / [Evd.quality_of_name] / [Evd.evar_key] /
//   [lookup_named] return [Option]s ([None] is [Not_found]).
// * [frozen_and_pending]: the existential type is dropped; the lazy pending
//   set is a memoised thunk ([PretypingLazySet]). [Evar.Map.symmetric_diff_fold]
//   is computed by two traversals (the [Some _, Some _] case does nothing).
// * The [pretype_fun] fields of the [pretyper] record take [?loc ~flags tycon
//   env sigma] as ordinary (uncurried) arguments: [PretypeFn[A, R]].
// * [Typing.judge_of_product] does not raise here, so the [TypeError]
//   handler of [pretype_prod] is dropped.
// * [Typing.judge_of_int] / [judge_of_float] / [judge_of_string] raise the
//   kernel's [UserError] (as in OCaml); the [Invalid_argument] handlers of
//   [pretype_int] & co. are unreachable and dropped.
// * The "Strict Universe Declaration" option is declared by a top-level
//   [let] (evaluated at initialisation); the bidirectionality hints table
//   is a [Summary] reference.
// * [interp_known_glob_level] / [interp_univ_constraints] do not exist in
//   the ported version of pretyping.ml (its universe interpretation
//   functions are [glob_level], [glob_quality], [sort] and [instance]).

///|
/// [typing_constraint]
pub(all) enum TypingConstraint {
  /// Necessarily a type
  IsType
  /// A term of the expected type
  OfType(@kernel.Constr)
  /// A term of unknown expected type
  WithoutTypeConstraint
}

///|
/// [bidi_hints]
let pretyping_bidi_hints : Ref[@sorted_map.SortedMap[@kernel.GlobRef, Int32]] = @library.Summary::ref_(
  name="bidirectionalityhints",
  @sorted_map.SortedMap::empty(),
)

///|
/// [add_bidirectionality_hint env gr n]: a bidirectionality hint [n] for a
/// global [gr] tells the pretyper to use typing information from the context
/// after typing the [n] first arguments of an application of [gr].
pub fn add_bidirectionality_hint(
  _env : @kernel.Env,
  gr : @kernel.GlobRef,
  n : Int32,
) -> Unit {
  pretyping_bidi_hints.val = pretyping_bidi_hints.val.insert(gr, n)
}

///|
/// [get_bidirectionality_hint env gr]
pub fn get_bidirectionality_hint(
  _env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> Int32? {
  pretyping_bidi_hints.val.get(gr)
}

///|
/// [clear_bidirectionality_hint env gr]
pub fn clear_bidirectionality_hint(
  _env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> Unit {
  pretyping_bidi_hints.val = pretyping_bidi_hints.val.remove(gr)
}

// An auxiliary function for searching for fixpoint guard indices -------------

///|
/// [possible_fix_indices]: the possible indices liable to guard a fixpoint.
pub type PossibleFixIndices = @list.List[@list.List[Int32]]

///|
/// [possible_guard]: possibly a cofixpoint or a fixpoint over the given list
/// of possible indices. If no fix indices are given, it has to be a cofix.
pub(all) struct PossibleGuard {
  possibly_cofix : Bool
  possible_fix_indices : PossibleFixIndices
}

///|
/// The underlying error of a possibly located error.
fn pretyping_unlocated(e : Error) -> Error {
  match e {
    @lib.LocatedError(_, e) => pretyping_unlocated(e)
    _ => e
  }
}

///|
/// [nf_fix sigma (nas, cs, ts)]
fn nf_fix(sigma : @engine.EvarMap, fix : @kernel.RecDecl) -> @kernel.RecDecl {
  let inj = (c : @kernel.Constr) => {
    @engine.to_constr(abort_on_undefined_evars=false, sigma, c)
  }
  { names: fix.names, types: fix.types.map(inj), bodies: fix.bodies.map(inj), }
}

///|
/// [List.combinations]: [[a1; a2]; [b1]] gives [[a1; b1]; [a2; b1]].
fn pretyping_list_combinations(
  l : @list.List[@list.List[Int32]],
) -> @list.List[@list.List[Int32]] {
  match l {
    Empty => @list.List::singleton(@list.List([]))
    More(x, tail=rest) => {
      let rest = pretyping_list_combinations(rest)
      let out = []
      for a in x {
        for r in rest {
          out.push(r.prepend(a))
        }
      }
      @list.List(out)
    }
  }
}

///|
/// [search_guard ?loc env sigma possible_guard fixdefs]
pub fn search_guard(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pguard : PossibleGuard,
  fixdefs : @kernel.RecDecl,
) -> (@engine.EvarMap, Array[Int32])? raise {
  let { possibly_cofix, possible_fix_indices, } = pguard
  let is_singleton = (l : @list.List[Int32]) => l.length() == 1
  let one_fix_possibility = possible_fix_indices.all(is_singleton)
  if one_fix_possibility && !possibly_cofix {
    let indexes = possible_fix_indices
      .map(l => {
        match l {
          More(x, tail=_) => x
          Empty => abort("Failure: hd")
        }
      })
      .to_array()
    let fix : @kernel.Fixpoint = { recindxs: indexes, index: 0, decl: fixdefs, }
    try {
      let sigma = check_fix_with_elims(env, sigma, fix)
      Some((sigma, indexes))
    } catch {
      e => @lib.Loc::raise_with_loc(e, loc?)
    }
  } else {
    let zero_fix_possibility = possible_fix_indices.all(l => l.is_empty())
    if zero_fix_possibility && possibly_cofix {
      // Maybe can we skip this check since it will be done in the kernel
      // again
      let cofix : @kernel.CoFixpoint = { index: 0, decl: fixdefs, }
      try {
        @kernel.check_cofix(evars=sigma.evar_handler(), env, cofix)
        None
      } catch {
        e => @lib.Loc::raise_with_loc(e, loc?)
      }
    } else {
      // we now search recursively among all combinations
      let combinations = pretyping_list_combinations(possible_fix_indices)
      let flags = { ..env.typing_flags(), check_guarded: true, }
      let env = env.set_typing_flags(flags)
      for l in combinations {
        let indexes = l.to_array()
        let fix : @kernel.Fixpoint = {
          recindxs: indexes,
          index: 0,
          decl: fixdefs,
        }
        // spiwack: We search for a unspecified structural argument under
        // the assumption that we need to check the guardedness condition
        // (otherwise the first inductive argument will be chosen). A more
        // robust solution may be to raise an error when totality is assumed
        // but the strutural argument is not specified.
        let found = Some(check_fix_with_elims(env, sigma, fix)) catch {
          @kernel.TypeError(_) => None
          e => raise e
        }
        if found is Some(sigma) {
          return Some((sigma, indexes))
        }
      }
      if possibly_cofix {
        // Maybe can we skip this check since it will be done in the kernel
        // again
        let ok = try {
          @kernel.check_cofix(env, { index: 0, decl: fixdefs, })
          true
        } catch {
          @kernel.TypeError(_) => false
          e => raise e
        }
        if ok {
          return None
        }
      }
      let errmsg = "Cannot guess decreasing argument of fix."
      @lib.user_err(loc?, @lib.str(errmsg))
    }
  }
}

///|
/// [esearch_guard ?loc env sigma indexes fix]
pub fn esearch_guard(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indexes : PossibleGuard,
  fix : @kernel.RecDecl,
) -> (@engine.EvarMap, Array[Int32])? raise {
  // not sure if we still need to nf_fix when calling search_guard with
  // ~evars (here and other callers through the code) OTOH search_guard
  // needs to go through the whole term to see possible recursive calls so
  // we may as well upfront normalize
  let fix = nf_fix(sigma, fix)
  search_guard(loc?, env, sigma, indexes, fix) catch {
    e =>
      match pretyping_unlocated(e) {
        @kernel.TypeError(env, err) =>
          @lib.Loc::raise_with_loc(
            PretypeError(env, sigma, TypingError(of_type_error(err))),
            loc?,
          )
        _ => raise e
      }
  }
}

///|
/// [esearch_fix_guard ?loc env sigma possible_fix_indices fix] (for
/// fixpoints only)
pub fn esearch_fix_guard(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  possible_fix_indices : PossibleFixIndices,
  fix : @kernel.RecDecl,
) -> (@engine.EvarMap, Array[Int32]) raise {
  match
    esearch_guard(
      loc?,
      env,
      sigma,
      { possibly_cofix: false, possible_fix_indices, },
      fix,
    ) {
    Some(r) => r
    None => abort("Invalid_argument: Option.get")
  }
}

///|
/// [esearch_cofix_guard ?loc env sigma cofix]
pub fn esearch_cofix_guard(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cofix : @kernel.RecDecl,
) -> Unit raise {
  let res = esearch_guard(
    loc?,
    env,
    sigma,
    { possibly_cofix: true, possible_fix_indices: @list.List([]), },
    cofix,
  )
  if res is Some(_) {
    abort("Assert_failure: Pretyping.esearch_cofix_guard")
  }
}

// Universes ---------------------------------------------------------------------

///|
/// To force universe name declaration before use.
let pretyping_strict_universe_declarations : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Strict", "Universe", "Declaration"],
  value=true,
) catch {
  e =>
    abort(
      "Pretyping: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [is_strict_universe_declarations ()]
pub fn is_strict_universe_declarations() -> Bool {
  (pretyping_strict_universe_declarations.get)()
}

///|
/// [universe_level_name evd lid]
fn universe_level_name(
  evd : @engine.EvarMap,
  lid : @lib.CAst[String],
) -> (@engine.EvarMap, @kernel.Level) raise {
  let id = lid.v
  match evd.universe_of_name(id) {
    Some(u) => (evd, u)
    None =>
      if !is_strict_universe_declarations() {
        evd.new_univ_level_variable(loc?=lid.loc, name=id, @engine.univ_rigid)
      } else {
        @lib.user_err(
          loc?=lid.loc,
          @lib.str("Undeclared universe: ") + @lib.str(id) + @lib.str("."),
        )
      }
  }
}

///|
/// [level_name sigma l]
fn level_name(
  sigma : @engine.EvarMap,
  l : GlobSortName,
) -> (@engine.EvarMap, @kernel.Level)? raise {
  match l {
    GSProp | GProp => None
    GSet => Some((sigma, @kernel.Level::set()))
    GUniv(u) => Some((sigma, u))
    GRawUniv(u) => {
      let sigma = sigma.add_forgotten_univ(u) catch {
        // UGraph.AlreadyDeclared (the universe graph is a @lib.AcyclicGraph)
        @lib.AlreadyDeclared => sigma
        e => raise e
      }
      Some((sigma, u))
    }
    GLocalUniv(l) => {
      let (sigma, u) = universe_level_name(sigma, l)
      Some((sigma, u))
    }
  }
}

///|
/// [glob_level ?loc evd l]
pub fn glob_level(
  loc? : @lib.Loc,
  evd : @engine.EvarMap,
  l : GlobLevel,
) -> (@engine.EvarMap, @kernel.Level) raise {
  match l {
    UAnonymous(rigid~) => {
      if rigid is UnivFlexible(true) {
        abort("Assert_failure: Pretyping.glob_level")
      }
      evd.new_univ_level_variable(loc?, rigid)
    }
    UNamed(s) =>
      match level_name(evd, s) {
        None =>
          @lib.user_err(
            loc?,
            @lib.str("Universe instances cannot contain non-Set small levels,") +
            @lib.spc() +
            @lib.str(
              "polymorphic universe instances must be greater or equal to Set.",
            ),
          )
        Some(r) => r
      }
  }
}

///|
/// [glob_quality ?loc evd q]
pub fn glob_quality(
  loc? : @lib.Loc,
  evd : @engine.EvarMap,
  q : GlobQuality,
) -> (@engine.EvarMap, @kernel.Quality) raise {
  match q {
    GQuality(q) => (evd, q)
    GLocalQVar({ v: Anonymous, .. }) => {
      let (evd, q) = evd.new_quality_variable(loc?)
      (evd, QVar(q))
    }
    GRawQVar(q) => {
      let ctx : @engine.SortContextSet = {
        qvars: @sorted_set.SortedSet::singleton(q),
        levels: @sorted_set.SortedSet::empty(),
        csts: @kernel.empty_pconstraints,
      }
      let evd = evd.merge_sort_context_set(src=Static, @engine.univ_rigid, ctx)
      (evd, QVar(q))
    }
    GLocalQVar({ v: Name(id), loc, }) =>
      match evd.quality_of_name(id) {
        Some(q) => (evd, QVar(q))
        None =>
          if !is_strict_universe_declarations() {
            let (evd, q) = evd.new_quality_variable(loc?)
            (evd, QVar(q))
          } else {
            @lib.user_err(
              loc?,
              @lib.str("Undeclared quality: ") + @lib.str(id) + @lib.str("."),
            )
          }
      }
  }
}

///|
/// [inference_hook]: [hook env sigma ev] returns [Some (sigma', term)] if
/// [ev] can be instantiated with a solution, [None] otherwise.
pub type InferenceHook = (@kernel.Env, @engine.EvarMap, Int32) -> (
  @engine.EvarMap,
  @kernel.Constr,
)? raise

///|
/// [use_typeclasses]
#derive(Eq, Debug)
pub(all) enum UseTypeclasses {
  NoUseTC
  UseTCForConv
  UseTC
}

///|
/// [inference_flags]
pub(all) struct InferenceFlags {
  use_coercions : Bool
  use_typeclasses : UseTypeclasses
  solve_unification_constraints : Bool
  fail_evar : Bool
  expand_evars : Bool
  program_mode : Bool
  poly : @engine.PolyFlags
  undeclared_evars_rr : Bool
  unconstrained_sorts : Bool
}

///|
/// [pretype_flags]
pub(all) struct PretypeFlags {
  poly : @engine.PolyFlags
  resolve_tc : Bool
  program_mode : Bool
  use_coercions : Bool
  undeclared_evars_rr : Bool
  unconstrained_sorts : Bool
}

///|
/// [glob_opt_quality ?loc ~flags sigma q]
fn glob_opt_quality(
  loc? : @lib.Loc,
  flags~ : PretypeFlags,
  sigma : @engine.EvarMap,
  q : GlobQuality?,
) -> (@engine.EvarMap, @kernel.Quality) raise {
  match q {
    Some(q) => glob_quality(loc?, sigma, q)
    None =>
      if flags.unconstrained_sorts {
        let (sigma, q) = sigma.new_quality_variable(loc?)
        let sigma = sigma.set_above_prop(q, BelowType)
        (sigma, QVar(q))
      } else {
        (sigma, @kernel.qtype)
      }
  }
}

///|
/// [sort ?loc ~flags sigma (q, l)]
pub fn glob_sort_interp(
  loc? : @lib.Loc,
  flags~ : PretypeFlags,
  sigma : @engine.EvarMap,
  s : GlobSort,
) -> (@engine.EvarMap, @kernel.Sort) raise {
  let (q, l) = s
  match l {
    UNamed(Empty) => abort("Assert_failure: Pretyping.sort")
    UNamed(More((GSProp, 0), tail=Empty)) => {
      if q is Some(_) {
        abort("Assert_failure: Pretyping.sort")
      }
      (sigma, @engine.ESorts::sprop())
    }
    UNamed(More((GProp, 0), tail=Empty)) => {
      if q is Some(_) {
        abort("Assert_failure: Pretyping.sort")
      }
      (sigma, @engine.ESorts::prop())
    }
    UNamed(More((GSet, 0), tail=Empty)) if q is None =>
      (sigma, @engine.ESorts::set())
    UNamed(More((u, n), tail=us)) => {
      let (sigma, q) = glob_opt_quality(loc?, flags~, sigma, q)
      let get_level = (sigma : @engine.EvarMap, u : GlobSortName, n : Int32) => {
        match level_name(sigma, u) {
          None =>
            @lib.user_err(
              loc?,
              @lib.str(
                "Non-Set small universes cannot be used in algebraic expressions.",
              ),
            )
          Some((sigma, u)) => {
            let u = @kernel.Universe::make(u)
            let u = match n {
              0 => u
              1 => u.super_()
              n =>
                @lib.user_err(
                  loc?,
                  @lib.str("Cannot interpret universe increment +") +
                  @lib.int(n) +
                  @lib.str("."),
                )
            }
            (sigma, u)
          }
        }
      }
      let (sigma, u) = get_level(sigma, u, n)
      let mut sigma = sigma
      let mut u = u
      for x in us {
        let (sigma2, u2) = get_level(sigma, x.0, x.1)
        sigma = sigma2
        u = u.sup(u2)
      }
      let s = @kernel.Sort::make(q, u)
      (sigma, @engine.ESorts::make(s))
    }
    UAnonymous(rigid~) => {
      let (sigma, q) = glob_opt_quality(loc?, flags~, sigma, q)
      let (sigma, l) = sigma.new_univ_level_variable(loc?, rigid)
      let u = @kernel.Universe::make(l)
      let s = @kernel.Sort::make(q, u)
      (sigma, @engine.ESorts::make(s))
    }
  }
}

// Frozen and pending holes --------------------------------------------------------

///|
/// A memoised lazy set of evars.
priv struct PretypingLazySet {
  mut value : @sorted_set.SortedSet[Int32]?
  thunk : () -> @sorted_set.SortedSet[Int32]
}

///|
fn PretypingLazySet::force(
  self : PretypingLazySet,
) -> @sorted_set.SortedSet[Int32] {
  match self.value {
    Some(v) => v
    None => {
      let v = (self.thunk)()
      self.value = Some(v)
      v
    }
  }
}

///|
/// [frozen_and_pending]: the undefined evars of [sigma'] and the undefined
/// evars of [sigma'] which are neither in [sigma] nor aliases thereof
/// ([None] means empty).
priv struct FrozenAndPending {
  undf : @sorted_map.SortedMap[Int32, @engine.EvarInfo]
  pending : PretypingLazySet?
}

///|
/// [frozen_and_pending_holes (sigma, sigma') term]: partition the undefined
/// evars of [sigma'] into those already in [sigma] or deriving from an evar
/// in [sigma] by restriction, and the evars properly created in [sigma'].
fn frozen_and_pending_holes(
  sigma : @engine.EvarMap?,
  sigma2 : @engine.EvarMap,
  term : @kernel.Constr?,
) -> FrozenAndPending {
  let undefined0 = match sigma {
    Some(s) => s.undefined_map()
    None => @sorted_map.SortedMap::empty()
  }
  let included = match term {
    Some(t) => @engine.evars_of_term(sigma2, t)
    None => @sorted_set.SortedSet::empty()
  }
  let undefined2 = sigma2.undefined_map()
  let pending = if physical_equal(undefined0, undefined2) && included.is_empty() {
    None
  } else {
    Some(PretypingLazySet::{
      value: None,
      thunk: () => {
        let mut pending = @sorted_set.SortedSet::empty()
        let mut aliases = @sorted_set.SortedSet::empty()
        for ev, _ in undefined0 {
          if !undefined2.contains(ev) {
            // ev got defined in sigma', but is it an alias?
            match @engine.advance(sigma2, ev) {
              None => ()
              Some(ev) => aliases = aliases.insert(ev)
            }
          }
        }
        for ev, _ in undefined2 {
          if !undefined0.contains(ev) {
            // ev is new in sigma'
            pending = pending.insert(ev)
          }
        }
        included.union(pending.difference(aliases))
      },
    })
  }
  { undf: undefined2, pending, }
}

///|
/// [filter_frozen frozen]
fn filter_frozen(frozen : FrozenAndPending) -> (Int32) -> Bool {
  match frozen.pending {
    None => evk => frozen.undf.contains(evk)
    Some(p) => evk => !p.force().contains(evk) && frozen.undf.contains(evk)
  }
}

///|
/// [typeclasses_filter ~program_mode frozen]
fn typeclasses_filter(
  program_mode~ : Bool,
  frozen : FrozenAndPending,
) -> (Int32, () -> @engine.EvarKind) -> Bool {
  let ff = filter_frozen(frozen)
  if program_mode {
    (evk, evi) => no_goals_or_obligations(evk, evi) && !ff(evk)
  } else {
    (evk, evi) => no_goals(evk, evi) && !ff(evk)
  }
}

///|
/// [apply_typeclasses ~program_mode ~fail_evar env sigma frozen]
fn apply_typeclasses(
  program_mode~ : Bool,
  fail_evar~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  frozen : FrozenAndPending,
) -> @engine.EvarMap raise {
  let sigma = resolve_typeclasses(
    filter=typeclasses_filter(program_mode~, frozen),
    fail=fail_evar,
    env,
    sigma,
  )
  if program_mode {
    // Try optionally solving the obligations
    let ff = filter_frozen(frozen)
    resolve_typeclasses(
      filter=(evk, evi) => all_evars(evk, evi) && !ff(evk),
      fail=false,
      env,
      sigma,
    )
  } else {
    sigma
  }
}

///|
/// [apply_inference_hook hook env sigma frozen]
fn apply_inference_hook(
  hook : InferenceHook,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  frozen : FrozenAndPending,
) -> @engine.EvarMap raise {
  match frozen.pending {
    None => sigma
    Some(p) => {
      let mut sigma = sigma
      for evk in p.force() {
        // in particular not defined by side-effect
        if sigma.is_undefined(evk) {
          match hook(env, sigma, evk) {
            Some((sigma2, c)) => sigma = sigma2.define_(evk, c)
            None => ()
          }
        }
      }
      sigma
    }
  }
}

///|
/// [apply_heuristics env sigma]: resolve eagerly, potentially making wrong
/// choices.
fn apply_heuristics(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @engine.EvarMap raise {
  let flags = default_flags_of(env.oracle().get_transp_state())
  solve_unif_constraints_with_heuristics(env, flags~, sigma) catch {
    e if @lib.CErrors::noncritical(e) => sigma
    e => raise e
  }
}

///|
/// [check_typeclasses_instances_are_solved ~program_mode env sigma frozen]
fn check_typeclasses_instances_are_solved(
  program_mode~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  frozen : FrozenAndPending,
) -> Unit raise {
  let tcs = get_filtered_typeclass_evars(
    typeclasses_filter(program_mode~, frozen),
    sigma,
  )
  if !tcs.is_empty() {
    error_unresolvable(env, sigma, tcs)
  }
}

///|
/// [check_extra_evars_are_solved ~program_mode env current_sigma frozen]
fn check_extra_evars_are_solved(
  program_mode~ : Bool,
  env : @kernel.Env,
  current_sigma : @engine.EvarMap,
  frozen : FrozenAndPending,
) -> Unit raise {
  match frozen.pending {
    None => ()
    Some(p) =>
      for evk in p.force() {
        if !current_sigma.is_defined(evk) {
          let (loc, k) = @engine.evar_source(current_sigma.find_undefined(evk))
          match k {
            ImplicitArg(_, _, false) if program_mode => ()
            _ => error_unsolvable_implicit(loc?, env, current_sigma, evk, None)
          }
        }
      }
  }
}

///|
/// [check_evars env ?initial sigma c]: fails if some unresolved evar
/// remains in [c] which isn't in [initial] (any unresolved evar if
/// [initial] not provided).
pub fn check_evars(
  env : @kernel.Env,
  initial? : @engine.EvarMap,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Unit raise {
  fn proc_rec(c : @kernel.Constr) -> Unit raise {
    match @engine.kind(sigma, c) {
      Evar(evk, _) =>
        match initial {
          Some(initial) if initial.mem(evk) => ()
          _ => {
            let evi = sigma.find(evk)
            let (loc, _) = @engine.evar_source(evi)
            error_unsolvable_implicit(loc?, env, sigma, evk, None)
          }
        }
      // (not in upstream: deep applications by a loop)
      App(_) =>
        @kernel.fold_app_spine(
          c => @engine.kind(sigma, c),
          (_, c) => proc_rec(c),
          (),
          c,
        )
      _ => @engine.iter_e(sigma, proc_rec, c)
    }
  }

  proc_rec(c)
}

///|
/// The local [check_problems_are_solved env sigma frozen].
fn pretyping_check_problems_are_solved(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  frozen : FrozenAndPending,
) -> Unit raise {
  match frozen.pending {
    None => ()
    Some(p) => check_problems_are_solved(evars=p.force(), env, sigma)
  }
}

///|
/// [check_evars_are_solved_from ~program_mode env sigma frozen
/// frozen_for_pb]
fn check_evars_are_solved_from(
  program_mode~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  frozen : FrozenAndPending,
  frozen_for_pb : FrozenAndPending,
) -> Unit raise {
  check_typeclasses_instances_are_solved(program_mode~, env, sigma, frozen)
  pretyping_check_problems_are_solved(env, sigma, frozen_for_pb)
  check_extra_evars_are_solved(program_mode~, env, sigma, frozen)
}

///|
/// [solve_remaining_evars_from ?hook flags env ?initial sigma term]: try
/// typeclasses, hooks, unification heuristics ...
fn solve_remaining_evars_from(
  hook? : InferenceHook,
  flags : InferenceFlags,
  env : @kernel.Env,
  initial? : @engine.EvarMap,
  sigma : @engine.EvarMap,
  term : @kernel.Constr?,
) -> @engine.EvarMap raise {
  let program_mode = flags.program_mode
  let sigma = match flags.use_typeclasses {
    UseTC => {
      let frozen = frozen_and_pending_holes(initial, sigma, None)
      apply_typeclasses(program_mode~, fail_evar=false, env, sigma, frozen)
    }
    NoUseTC | UseTCForConv => sigma
  }
  let sigma = match hook {
    None => sigma
    Some(hook) => {
      let frozen = frozen_and_pending_holes(initial, sigma, None)
      apply_inference_hook(hook, env, sigma, frozen)
    }
  }
  let sigma = if flags.solve_unification_constraints {
    apply_heuristics(env, sigma)
  } else {
    sigma
  }
  if flags.fail_evar {
    let frozen = frozen_and_pending_holes(initial, sigma, None)
    let frozen_for_pb = frozen_and_pending_holes(initial, sigma, term)
    check_evars_are_solved_from(
      program_mode~,
      env,
      sigma,
      frozen,
      frozen_for_pb,
    )
  }
  sigma
}

///|
/// [solve_remaining_evars ?hook flags env ?initial sigma]: trying to solve
/// remaining evars and remaining conversion problems possibly using type
/// classes, heuristics, external tactic solver hook depending on given
/// flags.
pub fn solve_remaining_evars(
  hook? : InferenceHook,
  flags : InferenceFlags,
  env : @kernel.Env,
  initial? : @engine.EvarMap,
  sigma : @engine.EvarMap,
) -> @engine.EvarMap raise {
  solve_remaining_evars_from(hook?, flags, env, initial?, sigma, None)
}

///|
/// [check_evars_are_solved ~program_mode env ?initial current_sigma]:
/// checking evars and pending conversion problems are all solved, reporting
/// an appropriate error message.
pub fn check_evars_are_solved(
  program_mode~ : Bool,
  env : @kernel.Env,
  initial? : @engine.EvarMap,
  current_sigma : @engine.EvarMap,
) -> Unit raise {
  let frozen = frozen_and_pending_holes(initial, current_sigma, None)
  check_evars_are_solved_from(program_mode~, env, current_sigma, frozen, frozen)
}

///|
/// [process_inference_flags flags env initial (sigma, c, cty)]
fn process_inference_flags(
  flags : InferenceFlags,
  env : @kernel.Env,
  initial : @engine.EvarMap,
  x : (@engine.EvarMap, @kernel.Constr, @kernel.Constr),
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  let (sigma, c, cty) = x
  let sigma = solve_remaining_evars_from(flags, env, initial~, sigma, Some(cty))
  let c = if flags.expand_evars { @engine.nf_evar(sigma, c) } else { c }
  (sigma, c, cty)
}

///|
/// [adjust_evar_source sigma na c]
fn adjust_evar_source(
  sigma : @engine.EvarMap,
  na : @kernel.Name,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match (na, @engine.kind(sigma, c)) {
    (Name(_), Evar(evk, args)) => {
      let evi = sigma.find_undefined(evk)
      match @engine.evar_source(evi) {
        (loc, QuestionMark({ qm_name: Anonymous, .. } as qm)) => {
          let src : (@lib.Loc?, @engine.EvarKind) = (
            loc,
            QuestionMark({ ..qm, qm_name: na, }),
          )
          // Evd.update_source doesn't work for some reason, cf test
          // bug_18260_1.v
          let (sigma, evk2) = sigma.restrict(
            evk,
            @engine.evar_filter(evi),
            src~,
          )
          (sigma, @engine.mk_evar((evk2, args)))
        }
        _ => (sigma, c)
      }
    }
    _ => (sigma, c)
  }
}

///|
/// [inh_conv_coerce_to_tycon ?loc ~flags env sigma j tycon]: coerce to
/// tycon if any.
fn inh_conv_coerce_to_tycon(
  loc? : @lib.Loc,
  flags~ : PretypeFlags,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
  tycon : TypeConstraint,
) -> (@engine.EvarMap, @kernel.Judgment, CoercionTrace?) raise {
  match tycon {
    None => (sigma, j, Some(empty_coercion_trace))
    Some(t) =>
      inh_conv_coerce_to(
        loc?,
        program_mode=flags.program_mode,
        resolve_tc=flags.resolve_tc,
        use_coercions=flags.use_coercions,
        env.env(),
        sigma,
        j,
        t,
      )
  }
}

///|
/// [check_instance subst inst]
fn check_instance(
  subst : @list.List[(String, @kernel.Constr)],
  inst : @list.List[(@lib.CAst[String], GlobConstr)],
) -> Unit raise {
  match inst {
    Empty => ()
    More(({ loc, v: id, }, _), tail=_) =>
      if subst.any(x => x.0 == id) {
        @lib.user_err(loc?, @lib.str(id) + @lib.str("appears more than once."))
      } else {
        @lib.user_err(
          loc?,
          @lib.str(
            "No such variable in the signature of the existential variable: ",
          ) +
          @lib.str(id) +
          @lib.str("."),
        )
      }
  }
}

///|
/// [orelse_name name name']: used to enforce a name in Lambda when the type
/// constraints itself is named, hence possibly dependent.
fn orelse_name(name : @kernel.Name, name2 : @kernel.Name) -> @kernel.Name {
  match name {
    Anonymous => name2
    _ => name
  }
}

///|
/// [pretype_id pretype loc env sigma id]
fn pretype_id(
  pretype : (GlobEnv, @engine.EvarMap, GlobConstr) -> (
    @engine.EvarMap,
    @kernel.Judgment,
  ) raise,
  loc : @lib.Loc?,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  id : String,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  // Look for the binder of [id]
  let rel = Some(@engine.lookup_rel_id(id, env.env().rel_context())) catch {
    @library.NotFound => None
  }
  match rel {
    Some((n, _, typ)) =>
      return (
        sigma,
        { uj_val: @engine.mk_rel(n), uj_type: @kernel.lift(n, typ), },
      )
    None => ()
  }
  match
    GlobEnv::interp_ltac_variable(
      loc?,
      (e, c) => pretype(e, sigma, c),
      env,
      sigma,
      id,
    ) {
    Some(r) => return r
    None => ()
  }
  // Check if [id] is a section or goal variable
  match @engine.lookup_named(id, env.env()) {
    Some(decl) =>
      (sigma, { uj_val: @engine.mk_var(id), uj_type: decl.get_type(), })
    // [id] not found, standard error message
    None => error_var_not_found(loc?, env.env(), sigma, id)
  }
}

// Main pretyping function ---------------------------------------------------------

///|
/// [instance ?loc evd i auctx]
fn pretyping_instance(
  loc? : @lib.Loc,
  evd : @engine.EvarMap,
  i : GlobInstance,
  auctx : @kernel.AbstractContext,
) -> (@engine.EvarMap, @kernel.Instance?) raise {
  let (expected_nqualities, expected_nuniverses) = auctx.size()
  let ql = i.qualities
  let ul = i.univlevels
  let q_anon : GlobQuality = GLocalQVar(@lib.CAst::make(loc?, Anonymous))
  let u_anon : GlobLevel = UAnonymous(rigid=@engine.univ_flexible)
  let ql_extended = if i.extensible_qualities {
    let n = pretyping_max(expected_nqualities - ql.length(), 0)
    ql.concat(@list.List::repeat(n, q_anon))
  } else {
    ql
  }
  let ul_extended = if i.extensible_univlevels {
    let n = pretyping_max(expected_nuniverses - ul.length(), 0)
    ul.concat(@list.List::repeat(n, u_anon))
  } else {
    ul
  }
  let mut evd = evd
  let quals = []
  for l in ql_extended {
    let (evd2, l) = glob_quality(loc?, evd, l)
    evd = evd2
    quals.push(l)
  }
  let univs = []
  for l in ul_extended {
    let (evd2, l) = glob_level(loc?, evd, l)
    evd = evd2
    univs.push(l)
  }
  (evd, Some({ quals, univs, }))
}

///|
/// [pretype_global ?loc rigid env evd gr us]
fn pretype_global(
  loc? : @lib.Loc,
  rigid : @engine.Rigid,
  env : GlobEnv,
  evd : @engine.EvarMap,
  gr : @kernel.GlobRef,
  us : GlobInstance?,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let _ = rigid
  let auctx = @engine.get_abstract(env.env(), evd, gr)
  let (evd, instance) = match us {
    None => (evd, None)
    Some(l) => pretyping_instance(loc?, evd, l, auctx)
  }
  evd.fresh_global(loc?, names?=instance, env.env(), gr)
}

///|
/// [pretype_ref ?loc sigma env ref us]
fn pretype_ref(
  loc? : @lib.Loc,
  sigma : @engine.EvarMap,
  env : GlobEnv,
  gref : @kernel.GlobRef,
  us : GlobInstance?,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  match gref {
    VarRef(id) =>
      // Section variable
      match @engine.lookup_named(id, env.env()) {
        Some(decl) => {
          let ty = decl.get_type()
          match us {
            None | Some({ qualities: Empty, univlevels: Empty, .. }) => ()
            Some({ qualities: qs, univlevels: us, .. }) =>
              @lib.Loc::raise_with_loc(
                @engine.UniverseLengthMismatch(loc, {
                  gref,
                  actual: (qs.length(), us.length()),
                  expect: (0, 0),
                }),
                loc?,
              )
          }
          (sigma, @kernel.make_judge(@engine.mk_var(id), ty))
        }
        None =>
          // This may happen if env is a goal env and section variables
          // have been cleared - section variables should be different from
          // goal variables
          error_var_not_found(loc?, env.env(), sigma, id)
      }
    gref => {
      let (sigma, c) = pretype_global(
        loc?,
        @engine.univ_flexible,
        env,
        sigma,
        gref,
        us,
      )
      let ty = get_type_of(env.env(), sigma, c)
      (sigma, @kernel.make_judge(c, ty))
    }
  }
}

///|
/// [judge_of_sort ?loc evd s]
fn judge_of_sort(
  evd : @engine.EvarMap,
  s : @kernel.Sort,
) -> (@engine.EvarMap, @kernel.Judgment) {
  let judge : @kernel.Judgment = {
    uj_val: @engine.mk_sort(s),
    uj_type: @engine.mk_sort(@engine.ESorts::super_(evd, s)),
  }
  (evd, judge)
}

///|
/// [pretype_sort ?loc ~flags sigma s]
fn pretype_sort(
  loc? : @lib.Loc,
  flags~ : PretypeFlags,
  sigma : @engine.EvarMap,
  s : GlobSort,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (sigma, s) = glob_sort_interp(loc?, flags~, sigma, s)
  judge_of_sort(sigma, s)
}

///|
/// [new_typed_evar env sigma ?naming ?rrpat ~src tycon]
fn new_typed_evar(
  env : GlobEnv,
  sigma : @engine.EvarMap,
  naming~ : @engine.IntroPatternNamingExpr = IntroAnonymous,
  rrpat? : Bool,
  src~ : (@lib.Loc?, @engine.EvarKind),
  tycon : TypeConstraint,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  match tycon {
    Some(ty) => {
      let (sigma, c) = env.new_evar(sigma, src~, rrpat?, naming~, ty)
      (sigma, c, ty)
    }
    None => {
      let (sigma, ty) = env.new_type_evar(sigma, src~)
      let (sigma, c) = env.new_evar(sigma, src~, rrpat?, naming~, ty)
      let evk = @engine.dest_evar(sigma, c).0
      let ido = sigma.evar_ident(evk).map(@library.basename)
      let src : (@lib.Loc?, @engine.EvarKind) = (src.0, EvarType(ido, evk))
      let sigma = sigma.update_source(@engine.dest_evar(sigma, ty).0, src)
      (sigma, c, ty)
    }
  }
}

///|
/// [mark_obligation_evar sigma k evc]
fn mark_obligation_evar(
  sigma : @engine.EvarMap,
  k : @engine.EvarKind,
  evc : @kernel.Constr,
) -> @engine.EvarMap raise {
  match k {
    QuestionMark(_) | ImplicitArg(_, _, false) =>
      sigma.set_obligation_evar(@engine.dest_evar(sigma, evc).0)
    _ => sigma
  }
}

// The pretyper record --------------------------------------------------------------

///|
/// ['a pretype_fun] applied to the [pretyper] and the node arguments:
/// [self args ?loc ~flags tycon env sigma].
pub type PretypeFn[A, R] = (
  Pretyper,
  A,
  @lib.Loc?,
  PretypeFlags,
  TypeConstraint,
  GlobEnv,
  @engine.EvarMap,
) -> (@engine.EvarMap, R) raise

///|
/// [pretyper]: type of pretyping algorithms in open-recursion style. A
/// typical way to implement a pretyping variant is to copy some pretyper
/// replacing particular fields. Recursive calls to the subterms should call
/// the [pretyper] provided as the first argument to the function.
pub(all) struct Pretyper {
  pretype_ref : PretypeFn[(@kernel.GlobRef, GlobInstance?), @kernel.Judgment]
  pretype_var : PretypeFn[String, @kernel.Judgment]
  pretype_evar : PretypeFn[
    (@lib.CAst[String], @list.List[(@lib.CAst[String], GlobConstr)]),
    @kernel.Judgment,
  ]
  pretype_patvar : PretypeFn[@engine.MatchingVarKind, @kernel.Judgment]
  pretype_app : PretypeFn[
    (GlobConstr, @list.List[GlobConstr]),
    @kernel.Judgment,
  ]
  pretype_proj : PretypeFn[
    ((@kernel.Constant, GlobInstance?), @list.List[GlobConstr], GlobConstr),
    @kernel.Judgment,
  ]
  pretype_lambda : PretypeFn[
    (@kernel.Name, BindingKind, GlobConstr, GlobConstr),
    @kernel.Judgment,
  ]
  pretype_prod : PretypeFn[
    (@kernel.Name, BindingKind, GlobConstr, GlobConstr),
    @kernel.Judgment,
  ]
  pretype_letin : PretypeFn[
    (@kernel.Name, GlobConstr, GlobConstr?, GlobConstr),
    @kernel.Judgment,
  ]
  pretype_cases : PretypeFn[
    (
      @kernel.CaseStyle,
      GlobConstr?,
      @list.List[TomatchTuple],
      @list.List[CasesClause],
    ),
    @kernel.Judgment,
  ]
  pretype_lettuple : PretypeFn[
    (
      @list.List[@kernel.Name],
      (@kernel.Name, GlobConstr?),
      GlobConstr,
      GlobConstr,
    ),
    @kernel.Judgment,
  ]
  pretype_if : PretypeFn[
    (GlobConstr, (@kernel.Name, GlobConstr?), GlobConstr, GlobConstr),
    @kernel.Judgment,
  ]
  pretype_rec : PretypeFn[
    (
      GlobFixKind,
      Array[String],
      Array[@list.List[GlobDecl]],
      Array[GlobConstr],
      Array[GlobConstr],
    ),
    @kernel.Judgment,
  ]
  pretype_sort : PretypeFn[GlobSort, @kernel.Judgment]
  pretype_hole : PretypeFn[@engine.GlobEvarKind, @kernel.Judgment]
  pretype_genarg : PretypeFn[GenConstrGlb, @kernel.Judgment]
  pretype_cast : PretypeFn[
    (GlobConstr, @kernel.CastKind?, GlobConstr),
    @kernel.Judgment,
  ]
  pretype_int : PretypeFn[Int64, @kernel.Judgment]
  pretype_float : PretypeFn[Double, @kernel.Judgment]
  pretype_string : PretypeFn[Bytes, @kernel.Judgment]
  pretype_array : PretypeFn[
    (GlobInstance?, Array[GlobConstr], GlobConstr, GlobConstr),
    @kernel.Judgment,
  ]
  pretype_type : PretypeFn[GlobConstr, @kernel.TypeJudgment]
}

///|
/// [eval_pretyper self ~flags tycon env sigma t]: tie the loop.
pub fn eval_pretyper(
  self : Pretyper,
  flags~ : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  t : GlobConstr,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let loc = t.loc
  match t.get() {
    GRef(gref, u) =>
      (self.pretype_ref)(self, (gref, u), loc, flags, tycon, env, sigma)
    GVar(id) => (self.pretype_var)(self, id, loc, flags, tycon, env, sigma)
    GEvar(evk, args) =>
      (self.pretype_evar)(self, (evk, args), loc, flags, tycon, env, sigma)
    GPatVar(knd) =>
      (self.pretype_patvar)(self, knd, loc, flags, tycon, env, sigma)
    GApp(c, args) =>
      (self.pretype_app)(self, (c, args), loc, flags, tycon, env, sigma)
    GProj(hd, args, c) =>
      (self.pretype_proj)(self, (hd, args, c), loc, flags, tycon, env, sigma)
    GLambda(na, _, bk, t, c) =>
      (self.pretype_lambda)(self, (na, bk, t, c), loc, flags, tycon, env, sigma)
    GProd(na, _, bk, t, c) =>
      (self.pretype_prod)(self, (na, bk, t, c), loc, flags, tycon, env, sigma)
    GLetIn(na, _, b, t, c) =>
      (self.pretype_letin)(self, (na, b, t, c), loc, flags, tycon, env, sigma)
    GCases(st, c, tm, cl) =>
      (self.pretype_cases)(self, (st, c, tm, cl), loc, flags, tycon, env, sigma)
    GLetTuple(na, b, t, c) =>
      (self.pretype_lettuple)(
        self,
        (na, b, t, c),
        loc,
        flags,
        tycon,
        env,
        sigma,
      )
    GIf(c, r, t1, t2) =>
      (self.pretype_if)(self, (c, r, t1, t2), loc, flags, tycon, env, sigma)
    GRec(knd, nas, decl, c, t) =>
      (self.pretype_rec)(
        self,
        (knd, nas, decl, c, t),
        loc,
        flags,
        tycon,
        env,
        sigma,
      )
    GSort(s) => (self.pretype_sort)(self, s, loc, flags, tycon, env, sigma)
    GHole(knd) => (self.pretype_hole)(self, knd, loc, flags, tycon, env, sigma)
    GGenarg(arg) =>
      (self.pretype_genarg)(self, arg, loc, flags, tycon, env, sigma)
    GCast(c, k, t) =>
      (self.pretype_cast)(self, (c, k, t), loc, flags, tycon, env, sigma)
    GInt(n) => (self.pretype_int)(self, n, loc, flags, tycon, env, sigma)
    GFloat(f) => (self.pretype_float)(self, f, loc, flags, tycon, env, sigma)
    GString(s) => (self.pretype_string)(self, s, loc, flags, tycon, env, sigma)
    GArray(u, t, def, ty) =>
      (self.pretype_array)(self, (u, t, def, ty), loc, flags, tycon, env, sigma)
  }
}

///|
/// [eval_type_pretyper self ~flags tycon env sigma t]
pub fn eval_type_pretyper(
  self : Pretyper,
  flags~ : PretypeFlags,
  tycon : TypeConstraint,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  t : GlobConstr,
) -> (@engine.EvarMap, @kernel.TypeJudgment) raise {
  (self.pretype_type)(self, t, None, flags, tycon, env, sigma)
}

///|
/// [pretype_instance self ~flags env sigma loc hyps evk update]
fn pretype_instance(
  self : Pretyper,
  flags~ : PretypeFlags,
  env : GlobEnv,
  sigma : @engine.EvarMap,
  loc : @lib.Loc?,
  hyps : @list.List[@kernel.NamedDecl],
  evk : Int32,
  update : @list.List[(@lib.CAst[String], GlobConstr)],
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  let genv = env.env()
  let cannot_interpret = (sigma : @engine.EvarMap) => {
    @lib.str("Cannot interpret ") + @engine.pr_existential_key(genv, sigma, evk)
  }
  let f = (
    decl : @kernel.NamedDecl,
    acc : (
      @list.List[(String, @kernel.Constr)],
      @list.List[(@lib.CAst[String], GlobConstr)],
      @engine.EvarMap,
    ),
  ) => {
    let (subst, update, sigma) = acc
    let id = decl.id()
    let b = decl
      .get_value()
      .map(c => @engine.Vars::replace_vars(sigma, subst, c))
    let t = @engine.Vars::replace_vars(sigma, subst, decl.get_type())
    let check_body = (sigma : @engine.EvarMap, id : String, c : @kernel.Constr?) => {
      match (b, c) {
        (Some(b), Some(c)) =>
          unify_delay(genv, sigma, b, c) catch {
            UnableToUnify(sigma, _) =>
              @lib.user_err(
                loc?,
                cannot_interpret(sigma) +
                @lib.strbrk(" in current context: binding for ") +
                @lib.str(id) +
                @lib.strbrk(
                  " is not convertible to its expected definition (cannot unify ",
                ) +
                @lib.quote(@engine.Internal::print_constr_env(genv, sigma, b)) +
                @lib.strbrk(" and ") +
                @lib.quote(@engine.Internal::print_constr_env(genv, sigma, c)) +
                @lib.str(")."),
              )
            e => raise e
          }
        (Some(_), None) =>
          @lib.user_err(
            loc?,
            cannot_interpret(sigma) +
            @lib.strbrk(" in current context: ") +
            @lib.str(id) +
            @lib.strbrk(" should be bound to a local definition."),
          )
        (None, _) => sigma
      }
    }
    let check_type = (sigma : @engine.EvarMap, id : String, t2 : @kernel.Constr) => {
      unify_delay(genv, sigma, t, t2) catch {
        UnableToUnify(sigma, _) =>
          @lib.user_err(
            loc?,
            cannot_interpret(sigma) +
            @lib.strbrk(" in current context: binding for ") +
            @lib.str(id) +
            @lib.strbrk(" is not well-typed."),
          )
        e => raise e
      }
    }
    let (sigma, c, update) = try {
      let c = match update.find(x => x.0.v == id) {
        Some(x) => x.1
        None => raise @library.NotFound
      }
      let (sigma, c) = eval_pretyper(self, flags~, mk_tycon(t), env, sigma, c)
      let sigma = check_body(sigma, id, Some(c.uj_val))
      (
        sigma,
        c.uj_val,
        pretyping_remove_first(
          (x : (@lib.CAst[String], GlobConstr)) => x.0.v == id,
          update,
        ),
      )
    } catch {
      // the [Not_found] may come from the pretyper, hence be located
      e if pretyping_unlocated(e) is @library.NotFound =>
        try {
          let (n, b2, t2) = @engine.lookup_rel_id(id, genv.rel_context())
          let sigma = check_type(sigma, id, @kernel.lift(n, t2))
          let sigma = check_body(sigma, id, b2.map(c => @kernel.lift(n, c)))
          (sigma, @engine.mk_rel(n), update)
        } catch {
          @library.NotFound => {
            let decl = match @engine.lookup_named(id, genv) {
              Some(d) => d
              None =>
                @lib.user_err(
                  loc?,
                  cannot_interpret(sigma) +
                  @lib.str(" in current context: no binding for ") +
                  @lib.str(id) +
                  @lib.str("."),
                )
            }
            let sigma = check_type(sigma, id, decl.get_type())
            let sigma = check_body(sigma, id, decl.get_value())
            (sigma, @engine.mk_var(id), update)
          }
          e => raise e
        }
      e => raise e
    }
    (subst.prepend((id, c)), update, sigma)
  }
  // [List.fold_right f hyps ([], update, sigma)]
  let ha = hyps.to_array()
  let mut acc = (@list.List([]), update, sigma)
  for i = ha.length() - 1; i >= 0; i = i - 1 {
    acc = f(ha[i], acc)
  }
  let (subst, inst, sigma) = acc
  check_instance(subst, inst)
  (sigma, subst.map(x => x.1))
}

///|
/// [List.remove_first p l]: [Not_found] if no element satisfies [p].
fn[A] pretyping_remove_first(
  p : (A) -> Bool,
  l : @list.List[A],
) -> @list.List[A] raise @library.NotFound {
  match l {
    Empty => raise @library.NotFound
    More(x, tail=rest) =>
      if p(x) {
        rest
      } else {
        pretyping_remove_first(p, rest).prepend(x)
      }
  }
}

///|
fn pretyping_max(a : Int32, b : Int32) -> Int32 {
  if a >= b {
    a
  } else {
    b
  }
}
