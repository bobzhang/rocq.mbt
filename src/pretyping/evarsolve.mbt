// Port of pretyping/evarsolve.ml (part 1): allowed evars, unification
// flags and results, [refresh_universes], restriction of evars,
// [noccur_evar], alias chains and pattern-unification tests.
//
// The second part (projectable substitutions, inversion, evar-evar
// problems, [evar_define], [solve_simple_eqn]) is in evarsolve_part2.mbt.
//
// Deviations:
// * [AllowedEvars.t] is the enum [AllowedEvars]; its functions are methods
//   ([AllowedEvars::all()], [allowed.mem(sigma, evk)], [allowed.remove(evk)]
//   — OCaml's argument order is [remove evk allowed]).
// * The OCaml type [alias] is [Alias]; the module [Alias] (a mutable,
//   lazily lifted term) is [LazyAlias].
// * The internal exceptions of evarsolve.ml ([Occur], [Not_found] of the
//   projection functions, [NotUnique], [NotUniqueInType],
//   [MorePreciseOccurCheckNeeeded], [NotEnoughInformationToInvert],
//   [EvarSolvedWhileRestricting], [DoesNotPreserveCandidateRestriction],
//   [CannotProject], [EvarSolvedOnTheFly], [NoCandidates],
//   [IncompatibleCandidates], [NotInvertibleUsingOurAlgorithm],
//   [NotEnoughInformationToProgress], [NotEnoughInformationEvarEvar],
//   [OccurCheckIn], [MetaOccurInBodyInternal]) are the constructors of the
//   private suberror [EvarsolveExn]; each [try ... with] catches exactly
//   the constructors the OCaml handler catches and re-raises the others.
//   [IllTypedInstance] and [IllTypedInstanceFun] are public suberrors (they
//   escape [evar_define] / [check_evar_instance]).
// * [Loc.raise ?loc (IllTypedInstance ...)] wraps the error in
//   [@lib.LocatedError] when the evar has a location; handlers of
//   [IllTypedInstance] look through that wrapper ([@lib.Loc::strip]), as the
//   OCaml handlers ignore the location stored in the exception info.
// * [Evarsolve.type_of_hook] is not a hook: [recheck_type] calls the
//   function Typing installs ([typing_type_of_hook], same package).
// * Lists of candidates are arrays ([Evd.evar_candidates] is an array in
//   the engine port); [Evd.expand_existential] returns an array.

///|
/// [Evarsolve.AllowedEvars.t]: the set of evars that can be defined by the
/// pretyper.
pub(all) enum AllowedEvars {
  AllowAll
  AllowFun((Int32) -> Bool, @sorted_set.SortedSet[Int32])
}

///|
/// [AllowedEvars.all]: all evars can be defined.
pub fn AllowedEvars::all() -> AllowedEvars {
  AllowAll
}

///|
/// [AllowedEvars.mem allowed sigma evk]: true iff [evk] can be defined.
pub fn AllowedEvars::mem(
  self : AllowedEvars,
  sigma : @engine.EvarMap,
  evk : Int32,
) -> Bool {
  match self {
    AllowAll => !sigma.is_rewrite_rule_evar(evk)
    AllowFun(f, except) =>
      f(evk) && !except.contains(evk) && !sigma.is_rewrite_rule_evar(evk)
  }
}

///|
/// [AllowedEvars.remove evk allowed]
pub fn AllowedEvars::remove(self : AllowedEvars, evk : Int32) -> AllowedEvars {
  match self {
    AllowAll => AllowFun(_ => true, @sorted_set.SortedSet::singleton(evk))
    AllowFun(f, except) => AllowFun(f, except.insert(evk))
  }
}

///|
/// [AllowedEvars.except evars]: all evars except [evars] can be defined.
pub fn AllowedEvars::except(
  evars : @sorted_set.SortedSet[Int32],
) -> AllowedEvars {
  AllowFun(_ => true, evars)
}

///|
/// [AllowedEvars.from_pred f]: evars satisfying [f] can be defined.
pub fn AllowedEvars::from_pred(f : (Int32) -> Bool) -> AllowedEvars {
  AllowFun(f, @sorted_set.SortedSet::empty())
}

///|
/// [Evarsolve.unify_flags]
pub(all) struct UnifyFlags {
  /// Enable beta-iota reductions during unification
  modulo_betaiota : Bool
  /// Enable delta reduction according to open_ts for open terms
  open_ts : @kernel.TransparentState
  /// Enable delta reduction according to closed_ts for closed terms (when
  /// calling conversion)
  closed_ts : @kernel.TransparentState
  /// Enable delta reduction according to subterm_ts for selection of
  /// subterms during higher-order unifications.
  subterm_ts : @kernel.TransparentState
  /// Disallowed evars are treated like rigid variables during unification:
  /// they can not be instantiated.
  allowed_evars : AllowedEvars
  /// Enable canonical structure resolution during unification
  with_cs : Bool
}

///|
/// [is_evar_allowed flags sigma evk]
pub fn is_evar_allowed(
  flags : UnifyFlags,
  sigma : @engine.EvarMap,
  evk : Int32,
) -> Bool {
  flags.allowed_evars.mem(sigma, evk)
}

///|
/// [unification_kind]
#derive(Eq, Debug)
pub(all) enum UnificationKind {
  TypeUnification
  TermUnification
}

///|
/// [unification_result]
pub(all) enum UnificationResult {
  Success(@engine.EvarMap)
  UnifFailure(@engine.EvarMap, UnificationError)
}

///|
/// [is_success]
pub fn is_success(r : UnificationResult) -> Bool {
  match r {
    Success(_) => true
    UnifFailure(_) => false
  }
}

///|
/// [unifier]: a unification function parameterized by the unification
/// flags, the kind of unification, the environment, sigma, the conversion
/// problem and the two terms to unify.
pub type Unifier = (
  UnifyFlags,
  UnificationKind,
  @kernel.Env,
  @engine.EvarMap,
  @kernel.ConvPb,
  @kernel.Constr,
  @kernel.Constr,
) -> UnificationResult raise

///|
/// [conversion_check]: like [Unifier] but conversion is not allowed to
/// instantiate evars.
pub type ConversionCheck = (
  UnifyFlags,
  UnificationKind,
  @kernel.Env,
  @engine.EvarMap,
  @kernel.ConvPb,
  @kernel.Constr,
  @kernel.Constr,
) -> Bool raise

///|
/// [test_success unify flags b env evd c c' rhs]
fn test_success(unify : Unifier) -> ConversionCheck {
  (flags, b, env, evd, pb, c, c2) => {
    is_success(unify(flags, b, env, evd, pb, c, c2))
  }
}

///|
/// [normalize_evar evd ev]
fn normalize_evar(
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
) -> (Int32, @clib.SList[@kernel.Constr]) {
  match @engine.kind(evd, @engine.mk_evar(ev)) {
    Evar(evk, args) => (evk, args)
    _ => abort("Evarsolve.normalize_evar")
  }
}

///|
/// [get_polymorphic_positions env sigma f]
fn get_polymorphic_positions(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : @kernel.Constr,
) -> Array[@kernel.Sort?] {
  match @engine.kind(sigma, f) {
    Ind(ind, _) | Construct({ ind, .. }, _) => {
      let (mib, _) = @kernel.lookup_mind_specif(env, ind)
      match mib.mind_template {
        None => abort("Evarsolve.get_polymorphic_positions")
        Some(templ) => templ.template_param_arguments
      }
    }
    _ => abort("Evarsolve.get_polymorphic_positions")
  }
}

///|
/// [refresh_universes ?allowed_evars ?status ?onlyalg ?refreshset pbty env
/// evd t]: refresh the universes of [t]; [pbty] is the direction ([Some
/// true] for fresh universes lower than the existing ones).
/// [allowed_evars]: don't refresh disallowed evars. [onlyalg]: only
/// algebraic universes. [refreshset]: also refresh Prop and Set universes.
pub fn refresh_universes(
  allowed_evars~ : AllowedEvars = AllowedEvars::all(),
  status~ : @engine.Rigid = @engine.univ_rigid,
  onlyalg~ : Bool = false,
  refreshset~ : Bool = false,
  pbty : Bool?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let evdref : Ref[@engine.EvarMap] = { val: evd, }
  // direction: true for fresh universes lower than the existing ones
  fn refresh_sort(
    status : @engine.Rigid,
    direction : Bool,
    s : @kernel.Sort,
  ) -> @kernel.Constr raise {
    let (sigma, l) = evdref.val.new_univ_level_variable(status)
    let s2 = @kernel.Sort::make(
      @engine.ESorts::kind(sigma, s).quality(),
      @kernel.Universe::make(l),
    )
    let s2 = @engine.ESorts::make(s2)
    evdref.val = sigma
    let evd = if direction {
      evdref.val.set_leq_sort(s2, s)
    } else {
      evdref.val.set_leq_sort(s, s2)
    }
    evdref.val = evd
    @engine.mk_sort(s2)
  }

  fn refresh(
    onlyalg : Bool,
    status : @engine.Rigid,
    direction : Bool,
    t : @kernel.Constr,
  ) -> @kernel.Constr raise {
    match @engine.kind(evdref.val, t) {
      Sort(s) =>
        match @engine.ESorts::kind(evdref.val, s) {
          Type(u) | GSort(_, u) | VSort(_, u) =>
            // TODO: check if max(l,u) is not ok as well
            match u.level() {
              None => refresh_sort(status, direction, s)
              Some(l) =>
                if evdref.val.universe_context_set().levels.contains(l) {
                  if evdref.val.ustate().is_algebraic(l) {
                    evdref.val = evdref.val.make_nonalgebraic_variable(l)
                  }
                  t
                } else if !onlyalg &&
                  (!l.is_set() || (refreshset && !direction)) {
                  refresh_sort(status, direction, s)
                } else {
                  t
                }
            }
          // Cannot make a universe "lower" than "Set", only refreshing
          // when we want higher universes.
          Set if refreshset && !direction => refresh_sort(status, direction, s)
          Prop | SProp | Set => t
        }
      Prod(na, u, v) => {
        let v2 = refresh(onlyalg, status, direction, v)
        if physical_equal(v2, v) {
          t
        } else {
          @engine.mk_prod(na, u, v2)
        }
      }
      _ => t
    }
  }

  // Refresh the types of evars under template polymorphic references
  fn refresh_term_evars(
    onevars : Bool,
    top : Bool,
    t : @kernel.Constr,
  ) -> @kernel.Constr raise {
    match @engine.kind(evdref.val, t) {
      App(f, args) if @engine.is_template_polymorphic_ref(env, evdref.val, f) => {
        let pos = get_polymorphic_positions(env, evdref.val, f)
        // refresh_polymorphic_positions args pos
        for i, p in pos {
          if i < args.length() {
            ignore(refresh_term_evars(p is Some(_), false, args[i]))
          }
        }
        t
      }
      App(f, args) if top && @engine.is_evar(evdref.val, f) => {
        let f2 = refresh_term_evars(true, false, f)
        let args2 = args.map(a => refresh_term_evars(onevars, false, a))
        if physical_equal(f2, f) &&
          args2.iter().zip(args.iter()).all(p => physical_equal(p.0, p.1)) {
          t
        } else {
          @kernel.mk_app(f2, args2)
        }
      }
      Evar(ev, _) if onevars && allowed_evars.mem(evdref.val, ev) => {
        let evi = evdref.val.find_undefined(ev)
        let ty = @engine.evar_concl(evi)
        let ty2 = refresh(onlyalg, @engine.univ_flexible, true, ty)
        if physical_equal(ty, ty2) {
          t
        } else {
          evdref.val = evdref.val.downcast_(ev, ty2)
          t
        }
      }
      Sort(s) =>
        match @engine.ESorts::kind(evdref.val, s) {
          Type(u) if !u.is_levels() =>
            refresh_sort(@engine.univ_flexible, false, s)
          _ => t
        }
      // (not in upstream: deep applications by a loop; the last arguments
      // that are applications of other heads than those of the cases above
      // (with [top] false) are those of this case)
      App(_) as tv =>
        @kernel.map_app_spine_view(
          tv,
          c => @engine.kind(evdref.val, c),
          u => {
            !(u is App(f, _) &&
            @engine.is_template_polymorphic_ref(env, evdref.val, f))
          },
          c => refresh_term_evars(onevars, false, c),
        )
      _ =>
        @engine.map_e(evdref.val, c => refresh_term_evars(onevars, false, c), t)
    }
  }

  let t2 = if @engine.is_arity_e(evdref.val, t) {
    match pbty {
      // No cumulativity needed, but we still need to refresh the algebraics
      None => refresh(true, @engine.univ_flexible, false, t)
      Some(direction) => refresh(onlyalg, status, direction, t)
    }
  } else {
    refresh_term_evars(false, true, t)
  }
  (evdref.val, t2)
}

///|
/// [get_type_of_refresh ?lax env evars t]
pub fn get_type_of_refresh(
  lax~ : Bool = false,
  env : @kernel.Env,
  evars : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  ignore(lax)
  let tty = get_type_of(env, evars, t)
  refresh_universes(
    onlyalg=true,
    status=UnivFlexible(false),
    Some(false),
    env,
    evars,
    tty,
  )
}

///|
/// [add_conv_oriented_pb ?tail (pbty,env,t1,t2) evd]
fn add_conv_oriented_pb(
  tail~ : Bool = true,
  pb : (Bool?, @kernel.Env, @kernel.Constr, @kernel.Constr),
  evd : @engine.EvarMap,
) -> @engine.EvarMap {
  let (pbty, env, t1, t2) = pb
  match pbty {
    Some(true) => evd.add_conv_pb(tail~, (CUMUL, env, t1, t2))
    Some(false) => evd.add_conv_pb(tail~, (CUMUL, env, t2, t1))
    None => evd.add_conv_pb(tail~, (CONV, env, t1, t2))
  }
}

///|
/// [exception IllTypedInstance of env * evar_map * types option * types]
pub(all) suberror IllTypedInstance {
  IllTypedInstance(
    @kernel.Env,
    @engine.EvarMap,
    @kernel.Constr?,
    @kernel.Constr,
  )
}

///|
/// [exception IllTypedInstanceFun of env * evar_map * constr * types]
pub(all) suberror IllTypedInstanceFun {
  IllTypedInstanceFun(
    @kernel.Env,
    @engine.EvarMap,
    @kernel.Constr,
    @kernel.Constr,
  )
}

///|
/// The internal exceptions of evarsolve.ml (see the header).
priv suberror EvarsolveExn {
  EvsOccur
  EvsNotFound
  NotUnique
  NotUniqueInType(@list.List[(String, EvarProjection)])
  MorePreciseOccurCheckNeeeded
  NotEnoughInformationToInvert
  EvarSolvedWhileRestricting(@engine.EvarMap, @kernel.Constr)
  DoesNotPreserveCandidateRestriction
  CannotProject(@engine.EvarMap, (Int32, @clib.SList[@kernel.Constr]))
  EvarSolvedOnTheFly(@engine.EvarMap, @kernel.Constr)
  NoCandidates
  IncompatibleCandidates(@kernel.Constr)
  NotInvertibleUsingOurAlgorithm(@kernel.Constr)
  NotEnoughInformationToProgress(@list.List[(String, EvarProjection)])
  NotEnoughInformationEvarEvar(@kernel.Constr)
  OccurCheckIn(@engine.EvarMap, @kernel.Constr)
  MetaOccurInBodyInternal
}

///|
/// [recheck_type env sigma evi t]
fn recheck_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  evi : @engine.EvarInfo,
  t : @kernel.Constr,
) -> @engine.EvarMap raise {
  let evenv = @engine.evar_env(env, evi)
  typing_type_of_hook(evenv, sigma, t).0 catch {
    e =>
      match @lib.Loc::strip(e) {
        PretypeError(env, sigma2, e) =>
          match e {
            CantApplyBadTypeExplained(((_, expected, argty), _, _), _) =>
              raise IllTypedInstance(env, sigma2, Some(argty), expected)
            TypingError(CantApplyNonFunctional(fj, _)) =>
              raise IllTypedInstanceFun(env, sigma2, fj.uj_val, fj.uj_type)
            _ =>
              raise IllTypedInstance(
                evenv,
                sigma,
                None,
                @engine.evar_concl(evi),
              )
          }
        _ => raise e
      }
  }
}

// Restricting existing evars ------------------------------------------------

///|
/// ['a update]
priv enum Update[A] {
  UpdateWith(A)
  NoUpdate
}

///|
fn[A] Update::is_no_update(self : Update[A]) -> Bool {
  self is NoUpdate
}

///|
/// [restrict_evar_key evd evk filter candidates]
fn restrict_evar_key(
  evd : @engine.EvarMap,
  evk : Int32,
  filter : @engine.Filter?,
  candidates : Update[Array[@kernel.Constr]],
) -> (@engine.EvarMap, Int32) raise {
  match (filter, candidates) {
    (None, NoUpdate) => (evd, evk)
    _ => {
      let evi = evd.find_undefined(evk)
      let oldfilter = @engine.evar_filter(evi)
      match (filter, candidates) {
        (Some(filter), NoUpdate) if oldfilter.equal(filter) => (evd, evk)
        _ => {
          let filter = match filter {
            None => @engine.evar_filter(evi)
            Some(filter) => filter
          }
          let candidates = match candidates {
            NoUpdate => @engine.evar_candidates(evi)
            UpdateWith(c) => Some(c)
          }
          @engine.restrict_evar(evd, evk, filter, candidates)
        }
      }
    }
  }
}

///|
/// [restrict_applied_evar evd (evk,argsv) filter candidates]: restrict an
/// applied evar and returns its restriction in the same context (the
/// filter is assumed to be at least stronger than the original one).
fn restrict_applied_evar(
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  filter : @engine.Filter?,
  candidates : Update[Array[@kernel.Constr]],
) -> (@engine.EvarMap, (Int32, @clib.SList[@kernel.Constr])) raise {
  let (evk, argsv) = ev
  let (evd, newevk) = restrict_evar_key(evd, evk, filter, candidates)
  let newargsv = match filter {
    None => argsv // optim
    Some(filter) => {
      let evi = evd.find(evk)
      let subfilter = @engine.evar_filter(evi).compose(filter)
      subfilter.filter_slist(argsv)
    }
  }
  (evd, (newevk, newargsv))
}

///|
/// [restrict_evar evd evk filter candidates]: restrict an evar in the
/// current evar_map.
fn evs_restrict_evar(
  evd : @engine.EvarMap,
  evk : Int32,
  filter : @engine.Filter?,
  candidates : Update[Array[@kernel.Constr]],
) -> @engine.EvarMap raise {
  restrict_evar_key(evd, evk, filter, candidates).0
}

///|
/// [restrict_instance evd evk filter argsv]
fn restrict_instance(
  evd : @engine.EvarMap,
  evk : Int32,
  filter : @engine.Filter?,
  argsv : @clib.SList[@kernel.Constr],
) -> @clib.SList[@kernel.Constr] raise {
  match filter {
    None => argsv
    Some(filter) => {
      let evi = evd.find(evk)
      @engine.evar_filter(evi).compose(filter).filter_slist(argsv)
    }
  }
}

///|
/// [EConstr.iter_with_full_binders env sigma g f n c]
fn[A] evs_iter_with_full_binders(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  g : (@kernel.RelDecl, A) -> A,
  f : (A, @kernel.Constr) -> Unit raise,
  n : A,
  c : @kernel.Constr,
) -> Unit raise {
  let g : (@kernel.RelDecl, A) -> A raise = (d, a) => g(d, a)
  @engine.fold_constr_with_full_binders(
    env,
    sigma,
    g,
    (n, _, c) => f(n, c),
    n,
    (),
    c,
  )
}

///|
/// [noccur_evar env evd evk c]
pub fn noccur_evar(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evk : Int32,
  c : @kernel.Constr,
) -> Bool raise {
  let cache : Ref[@sorted_set.SortedSet[Int32]] = {
    val: @sorted_set.SortedSet::empty(),
  } // cache for let-ins
  fn occur_rec(
    check_types : Bool,
    acc : (Int32, @kernel.Env),
    c : @kernel.Constr,
  ) -> Unit raise {
    let (k, env) = acc
    match @engine.kind(evd, c) {
      Evar(evk2, args2) =>
        if evk == evk2 {
          raise EvsOccur
        } else {
          if check_types {
            occur_rec(false, acc, @engine.existential_type(evd, (evk2, args2)))
          }
          args2.skip_iter(a => occur_rec(check_types, acc, a))
        }
      Rel(i) if i > k =>
        if !cache.val.contains(i - k) {
          let decl = env.lookup_rel(i)
          if check_types {
            cache.val = cache.val.insert(i - k)
            occur_rec(false, acc, @kernel.lift(i, decl.get_type()))
          }
          match decl {
            LocalAssum(_) => ()
            LocalDef(_, b, _) => {
              cache.val = cache.val.insert(i - k)
              occur_rec(false, acc, @kernel.lift(i, b))
            }
          }
        }
      Proj(_, _, c) => occur_rec(true, acc, c)
      _ =>
        evs_iter_with_full_binders(
          env,
          evd,
          (rd, acc : (Int32, @kernel.Env)) => (acc.0 + 1, acc.1.push_rel(rd)),
          (acc, c) => occur_rec(check_types, acc, c),
          acc,
          c,
        )
    }
  }

  occur_rec(false, (0, env), c) catch {
    EvsOccur => return false
    e => raise e
  }
  true
}

// Managing chains of local definitions -------------------------------------

///|
/// [alias]
#derive(Eq, Debug)
pub(all) enum Alias {
  RelAlias(Int32)
  VarAlias(String)
}

///|
/// [compare_alias] (pretyping/evarsolve.ml:332): the order of [AlsMap].
pub impl Compare for Alias with fn compare(a, b) {
  match (a, b) {
    (RelAlias(n), RelAlias(m)) => n.compare(m)
    (VarAlias(id1), VarAlias(id2)) => @clib.CString::compare(id1, id2)
    (RelAlias(_), VarAlias(_)) => -1
    (VarAlias(_), RelAlias(_)) => 1
  }
}

///|
/// [of_alias]
pub fn of_alias(a : Alias) -> @kernel.Constr {
  match a {
    RelAlias(n) => @engine.mk_rel(n)
    VarAlias(id) => @engine.mk_var(id)
  }
}

///|
/// [to_alias sigma c]
fn to_alias(sigma : @engine.EvarMap, c : @kernel.Constr) -> Alias? {
  match @engine.kind(sigma, c) {
    Rel(n) => Some(RelAlias(n))
    Var(id) => Some(VarAlias(id))
    _ => None
  }
}

///|
/// [is_alias sigma c alias]
fn is_alias(sigma : @engine.EvarMap, c : @kernel.Constr, als : Alias) -> Bool {
  match (@engine.kind(sigma, c), als) {
    (Var(id), VarAlias(id2)) => id == id2
    (Rel(n), RelAlias(n2)) => n == n2
    _ => false
  }
}

///|
/// A chain of let-in ended either by a declared variable or a non-variable
/// term; e.g. [x:=t;y:=x;z:=y] binds [z] to [NonVarAliasChain ([y;x],t)]
/// and [a:T;x:=a;y:=x;z:=y] binds [z] to [VarAliasChain ([y;x],a)].
priv enum AliasChain[A] {
  VarAliasChain(@list.List[Alias], Alias)
  NonVarAliasChain(@list.List[Alias], A)
}

///|
fn[A] push_alias(chain : AliasChain[A], a : Alias) -> AliasChain[A] {
  // most recent variables come first
  match chain {
    VarAliasChain(l, last) => VarAliasChain(l.prepend(a), last)
    NonVarAliasChain(l, last) => NonVarAliasChain(l.prepend(a), last)
  }
}

///|
/// The OCaml module [Alias]: a term with a pending lift.
priv struct LazyAlias {
  mut lift : Int32
  mut data : @kernel.Constr
}

///|
fn LazyAlias::make(c : @kernel.Constr) -> LazyAlias {
  { lift: 0, data: c, }
}

///|
fn LazyAlias::lift_by(self : LazyAlias, n : Int32) -> LazyAlias {
  { lift: self.lift + n, data: self.data, }
}

///|
fn LazyAlias::eval(self : LazyAlias) -> @kernel.Constr {
  let c = @engine.Vars::lift(self.lift, self.data)
  self.lift = 0
  self.data = c
  c
}

///|
fn LazyAlias::repr(self : LazyAlias, sigma : @engine.EvarMap) -> Alias? {
  match @engine.kind(sigma, self.data) {
    Rel(n) => Some(RelAlias(n + self.lift))
    Var(id) => Some(VarAlias(id))
    _ => None
  }
}

///|
fn lift_alias_chain(
  n : Int32,
  alias_chain : AliasChain[LazyAlias],
) -> AliasChain[LazyAlias] {
  fn map(a : Alias) -> Alias {
    match a {
      VarAlias(_) => a
      RelAlias(m) => RelAlias(m + n)
    }
  }

  match alias_chain {
    VarAliasChain(l, als) => VarAliasChain(l.map(map), map(als))
    NonVarAliasChain(l, als) => NonVarAliasChain(l.map(map), als.lift_by(n))
  }
}

///|
fn cast_alias_chain(c : AliasChain[@kernel.Constr]) -> AliasChain[LazyAlias] {
  match c {
    VarAliasChain(l, v) => VarAliasChain(l, v)
    NonVarAliasChain(l, c) => NonVarAliasChain(l, LazyAlias::make(c))
  }
}

///|
/// [aliases]
priv struct Aliases {
  rel_aliases : @sorted_map.SortedMap[Int32, AliasChain[LazyAlias]]
  /// Only contains [VarAlias]
  var_aliases : @sorted_map.SortedMap[String, AliasChain[@kernel.Constr]]
}

///|
/// [compute_var_aliases sign sigma]
fn compute_var_aliases(
  sign : @list.List[@kernel.NamedDecl],
  sigma : @engine.EvarMap,
) -> @sorted_map.SortedMap[String, AliasChain[@kernel.Constr]] {
  // push from oldest to more recent variables
  sign
  .to_array()
  .rev_fold(init=@sorted_map.SortedMap::empty(), (aliases, decl) => {
    let id = decl.id()
    match decl {
      NLocalDef(_, _, t, _) => {
        let aliases_of_id = match @engine.kind(sigma, t) {
          Var(id2) =>
            match aliases.get(id2) {
              Some(ch) => push_alias(ch, VarAlias(id2))
              None => VarAliasChain(@list.List([]), VarAlias(id2))
            }
          _ => NonVarAliasChain(@list.List([]), t)
        }
        aliases.insert(id, aliases_of_id)
      }
      NLocalAssum(_) => aliases
    }
  })
}

///|
/// [compute_rel_aliases var_aliases rels sigma]
fn compute_rel_aliases(
  var_aliases : @sorted_map.SortedMap[String, AliasChain[@kernel.Constr]],
  rels : @kernel.RelContext,
  sigma : @engine.EvarMap,
) -> @sorted_map.SortedMap[Int32, AliasChain[LazyAlias]] {
  // push from oldest to more recent variables
  let (_, aliases) = rels.decls
    .to_array()
    .rev_fold(init=(rels.decls.length(), @sorted_map.SortedMap::empty()), (
      acc,
      decl,
    ) => {
      let (n, aliases) = acc
      (
        n - 1,
        match decl {
          LocalDef(_, t, u) => {
            let aliases_of_n = match @engine.kind(sigma, t) {
              Var(id2) => {
                let als = VarAlias(id2)
                match var_aliases.get(id2) {
                  Some(ch) => push_alias(cast_alias_chain(ch), als)
                  None => VarAliasChain(@list.List([]), als)
                }
              }
              Rel(p) => {
                let als = RelAlias(p + n)
                match aliases.get(p + n) {
                  Some(ch) => push_alias(ch, als)
                  None => VarAliasChain(@list.List([]), als)
                }
              }
              _ =>
                NonVarAliasChain(
                  @list.List([]),
                  LazyAlias::make(@engine.mk_cast(t, DEFAULTcast, u)).lift_by(n),
                )
            }
            aliases.insert(n, aliases_of_n)
          }
          LocalAssum(_) => aliases
        },
      )
    })
  aliases
}

///|
/// [make_alias_map env sigma]
fn make_alias_map(env : @kernel.Env, sigma : @engine.EvarMap) -> Aliases {
  // We compute the chain of aliases for each var and rel
  let var_aliases = compute_var_aliases(env.named_context(), sigma)
  let rel_aliases = compute_rel_aliases(var_aliases, env.rel_context(), sigma)
  { var_aliases, rel_aliases, }
}

///|
/// [lift_aliases n aliases]
fn lift_aliases(n : Int32, aliases : Aliases) -> Aliases {
  if n == 0 {
    aliases
  } else {
    let rel_aliases = aliases.rel_aliases.fold(
      init=@sorted_map.SortedMap::empty(),
      (acc, p, l) => acc.insert(p + n, lift_alias_chain(n, l)),
    )
    { ..aliases, rel_aliases, }
  }
}

///|
/// [get_alias_chain_of aliases x]
fn get_alias_chain_of(aliases : Aliases, x : Alias) -> AliasChain[LazyAlias]? {
  match x {
    RelAlias(n) => aliases.rel_aliases.get(n)
    VarAlias(id) => aliases.var_aliases.get(id).map(cast_alias_chain)
  }
}

///|
/// [normalize_alias aliases x]: expand an alias as much as possible while
/// remaining a variable, i.e. returns either a declared variable [y], or
/// the last expansion of [x] defined to be [c] and [c] is not a variable.
fn normalize_alias(aliases : Aliases, x : Alias) -> Alias {
  match get_alias_chain_of(aliases, x) {
    None | Some(NonVarAliasChain(Empty, _)) => x
    Some(NonVarAliasChain(l, _)) => l.last().unwrap()
    Some(VarAliasChain(_, a)) => a
  }
}

///|
/// [normalize_alias_var var_aliases id]
fn normalize_alias_var(
  var_aliases : @sorted_map.SortedMap[String, AliasChain[@kernel.Constr]],
  id : String,
) -> String {
  let aliases = { var_aliases, rel_aliases: @sorted_map.SortedMap::empty(), }
  match normalize_alias(aliases, VarAlias(id)) {
    VarAlias(id) => id
    RelAlias(_) => abort("Evarsolve.normalize_alias_var") // var only aliases to variables
  }
}

///|
/// [extend_alias sigma decl aliases]
fn extend_alias(
  sigma : @engine.EvarMap,
  decl : @kernel.RelDecl,
  aliases : Aliases,
) -> Aliases {
  let { var_aliases, rel_aliases, } = aliases
  let rel_aliases = rel_aliases.fold(init=@sorted_map.SortedMap::empty(), (
    acc,
    n,
    l,
  ) => acc.insert(n + 1, lift_alias_chain(1, l)))
  let rel_aliases = match decl {
    LocalDef(_, t, _) => {
      let aliases_of_binder = match @engine.kind(sigma, t) {
        Var(id2) => {
          let als = VarAlias(id2)
          match var_aliases.get(id2) {
            Some(ch) => push_alias(cast_alias_chain(ch), als)
            None => VarAliasChain(@list.List([]), als)
          }
        }
        Rel(p) => {
          let als = RelAlias(p + 1)
          match rel_aliases.get(p + 1) {
            Some(ch) => push_alias(ch, als)
            None => VarAliasChain(@list.List([]), als)
          }
        }
        _ => NonVarAliasChain(@list.List([]), LazyAlias::make(t).lift_by(1))
      }
      rel_aliases.insert(1, aliases_of_binder)
    }
    LocalAssum(_) => rel_aliases
  }
  { var_aliases, rel_aliases, }
}

///|
/// [expand_alias_once aliases x]
fn expand_alias_once(aliases : Aliases, x : Alias) -> LazyAlias? {
  match get_alias_chain_of(aliases, x) {
    None => None
    Some(VarAliasChain(More(x, ..), _))
    | Some(NonVarAliasChain(More(x, ..), _))
    | Some(VarAliasChain(Empty, x)) => Some(LazyAlias::make(of_alias(x)))
    Some(NonVarAliasChain(Empty, a)) => Some(a)
  }
}

///|
/// [expansions_of_var aliases x]
fn expansions_of_var(aliases : Aliases, x : Alias) -> @list.List[Alias] {
  match get_alias_chain_of(aliases, x) {
    None => @list.List([x])
    Some(VarAliasChain(l, y)) => l.concat(@list.List([y])).prepend(x)
    Some(NonVarAliasChain(l, _)) => l.prepend(x)
  }
}

///|
/// [expansion_of_var sigma aliases x]
fn expansion_of_var(
  sigma : @engine.EvarMap,
  aliases : Aliases,
  x : Alias,
) -> (Bool, Alias?, @list.List[Alias]) {
  match get_alias_chain_of(aliases, x) {
    None => (false, Some(x), @list.List([]))
    Some(VarAliasChain(l, x)) => (true, Some(x), l)
    Some(NonVarAliasChain(l, a)) => (true, a.repr(sigma), l)
  }
}

///|
/// [expand_vars_in_term_using env sigma aliases t]
fn expand_vars_in_term_using(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  aliases : Aliases,
  t : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, t) {
    Rel(n) => of_alias(normalize_alias(aliases, RelAlias(n)))
    Var(id) => of_alias(normalize_alias(aliases, VarAlias(id)))
    _ =>
      @engine.map_constr_with_full_binders(
        env,
        sigma,
        (d, a) => extend_alias(sigma, d, a),
        (aliases, c) => expand_vars_in_term_using(env, sigma, aliases, c),
        aliases,
        t,
      )
  }
}

///|
/// [expand_vars_in_term env sigma t]: replace the vars and rels that are
/// aliases to other vars and rels by their representative that is most
/// ancient in the context.
pub fn expand_vars_in_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  expand_vars_in_term_using(env, sigma, make_alias_map(env, sigma), t)
}

///|
/// [free_vars_and_rels_up_alias_expansion env sigma aliases c]
fn free_vars_and_rels_up_alias_expansion(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  aliases : Aliases,
  c : @kernel.Constr,
) -> (
  @sorted_set.SortedSet[Int32],
  @sorted_set.SortedSet[String],
  @sorted_set.SortedSet[Int32],
  @sorted_set.SortedSet[String],
) {
  let fv_rels : Ref[@sorted_set.SortedSet[Int32]] = {
    val: @sorted_set.SortedSet::empty(),
  }
  let fv_ids : Ref[@sorted_set.SortedSet[String]] = {
    val: @sorted_set.SortedSet::empty(),
  }
  let let_rels : Ref[@sorted_set.SortedSet[Int32]] = {
    val: @sorted_set.SortedSet::empty(),
  }
  let let_ids : Ref[@sorted_set.SortedSet[String]] = {
    val: @sorted_set.SortedSet::empty(),
  }
  let cache_rel : Ref[@sorted_set.SortedSet[Int32]] = {
    val: @sorted_set.SortedSet::empty(),
  }
  let cache_var : Ref[@sorted_set.SortedSet[String]] = {
    val: @sorted_set.SortedSet::empty(),
  }
  fn is_in_cache(depth : Int32, a : Alias) -> Bool {
    match a {
      RelAlias(n) => cache_rel.val.contains(n - depth)
      VarAlias(s) => cache_var.val.contains(s)
    }
  }

  fn put_in_cache(depth : Int32, a : Alias) -> Unit {
    match a {
      RelAlias(n) => cache_rel.val = cache_rel.val.insert(n - depth)
      VarAlias(s) => cache_var.val = cache_var.val.insert(s)
    }
  }

  fn frec(acc : (Aliases, Int32), c : @kernel.Constr) -> Unit {
    let (aliases, depth) = acc
    match @engine.kind(sigma, c) {
      Rel(_) | Var(_) as ck => {
        let ck = match ck {
          Rel(n) => RelAlias(n)
          Var(id) => VarAlias(id)
          _ => abort("Evarsolve.free_vars_and_rels_up_alias_expansion")
        }
        if !is_in_cache(depth, ck) {
          put_in_cache(depth, ck)
          let (expanded, c2, l) = expansion_of_var(sigma, aliases, ck)
          if expanded {
            // expansion, hence a let-in
            l
            .prepend(ck)
            .each(a => {
              match a {
                VarAlias(id) => let_ids.val = let_ids.val.insert(id)
                RelAlias(n) =>
                  if n >= depth + 1 {
                    let_rels.val = let_rels.val.insert(n - depth)
                  }
              }
            })
          }
          match c2 {
            Some(VarAlias(id)) => fv_ids.val = fv_ids.val.insert(id)
            Some(RelAlias(n)) =>
              if n >= depth + 1 {
                fv_rels.val = fv_rels.val.insert(n - depth)
              }
            None => frec(acc, c)
          }
        }
      }
      Const(_) | Ind(_) | Construct(_) => {
        // XXX should be Evarutil.vars_of_global to handle abstracted
        // constants?
        let (r, _) = @engine.dest_ref(sigma, c) catch {
          _ => abort("Evarsolve.free_vars_and_rels_up_alias_expansion")
        }
        fv_ids.val = env.vars_of_global(r).union(fv_ids.val)
      }
      _ =>
        @engine.fold_constr_with_full_binders(
          env,
          sigma,
          (d, acc : (Aliases, Int32)) => {
            (extend_alias(sigma, d, acc.0), acc.1 + 1)
          },
          (acc, _, c) => frec(acc, c),
          acc,
          (),
          c,
        )
    }
  }

  frec((aliases, 0), c)
  (fv_rels.val, fv_ids.val, let_rels.val, let_ids.val)
}

// Managing pattern-unification ----------------------------------------------

///|
/// [expand_and_check_vars aliases l]
fn expand_and_check_vars(
  aliases : Aliases,
  l : @list.List[Alias],
) -> @list.List[Alias]? {
  fn map(a : Alias) -> Alias? {
    match get_alias_chain_of(aliases, a) {
      None => Some(a)
      Some(VarAliasChain(_, a)) => Some(a)
      Some(NonVarAliasChain(Empty, _)) => None
      Some(NonVarAliasChain(l, _)) => l.last()
    }
  }

  option_list_map(l, map)
}

///|
/// [Option.List.map f l]
fn[A, B] option_list_map(
  l : @list.List[A],
  f : (A) -> B? raise?,
) -> @list.List[B]? raise? {
  let out = []
  for x in l {
    match f(x) {
      Some(y) => out.push(y)
      None => return None
    }
  }
  Some(@list.List(out))
}

///|
/// [alias_distinct l]
fn alias_distinct(l : @list.List[Alias]) -> Bool {
  let mut rels : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  let mut vars : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  for a in l {
    match a {
      RelAlias(n) => {
        if rels.contains(n) {
          return false
        }
        rels = rels.insert(n)
      }
      VarAlias(id) => {
        if vars.contains(id) {
          return false
        }
        vars = vars.insert(id)
      }
    }
  }
  true
}

///|
/// [distinct_actual_deps env evd aliases l t]
fn distinct_actual_deps(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  aliases : Aliases,
  l : @list.List[Alias],
  t : @kernel.Constr,
) -> Bool {
  // If the aliases are already unique, any subset will also be.
  if alias_distinct(l) {
    true
    // The instance of a meta can virtually contains any variable of the
    // context
  } else if @engine.occur_meta(evd, t) {
    false
  } else {
    // Probably strong restrictions coming from t being evar-closed
    let (fv_rels, fv_ids, _, _) = free_vars_and_rels_up_alias_expansion(
      env, evd, aliases, t,
    )
    alias_distinct(
      l.filter(a => {
        match a {
          VarAlias(id) => fv_ids.contains(id)
          RelAlias(n) => fv_rels.contains(n)
        }
      }),
    )
  }
}

///|
/// [remove_instance_local_defs evd evk args]
pub fn[A] remove_instance_local_defs(
  evd : @engine.EvarMap,
  evk : Int32,
  args : @list.List[A],
) -> @list.List[A] raise {
  let evi = evd.find(evk)
  let out = []
  let mut sign = @engine.evar_filtered_context(evi)
  let mut args = args
  while true {
    match (sign, args) {
      (Empty, Empty) => break
      (More(NLocalAssum(_), tail=sign2), More(c, tail=args2)) => {
        out.push(c)
        sign = sign2
        args = args2
      }
      (More(NLocalDef(_), tail=sign2), More(_, tail=args2)) => {
        sign = sign2
        args = args2
      }
      _ => abort("Evarsolve.remove_instance_local_defs")
    }
  }
  @list.List(out)
}

///|
/// [find_unification_pattern_args env evd l t]: check if an applied evar
/// "?X[args] l" is a Miller's pattern.
fn find_unification_pattern_args(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  l : @list.List[Alias],
  t : @kernel.Constr,
) -> @list.List[Alias]? {
  let aliases = make_alias_map(env, evd)
  match expand_and_check_vars(aliases, l) {
    Some(l) as x if distinct_actual_deps(env, evd, aliases, l, t) => x
    _ => None
  }
}

///|
/// [is_unification_pattern_meta env evd nb m l t]
fn is_unification_pattern_meta(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  nb : Int32,
  m : Int32,
  l : @list.List[@kernel.Constr],
  t : @kernel.Constr,
) -> @list.List[Alias]? {
  // Variables from context and rels > nb are implicitly all there so we
  // need to be a rel <= nb
  fn map(a : @kernel.Constr) -> Alias? {
    match @engine.kind(evd, a) {
      Rel(n) => if n <= nb { Some(RelAlias(n)) } else { None }
      _ => None
    }
  }

  match option_list_map(l, map) {
    Some(l) =>
      match find_unification_pattern_args(env, evd, l, t) {
        Some(_) as x if !@engine.occur_metavariable(evd, m, t) => x
        _ => None
      }
    None => None
  }
}

///|
/// [is_unification_pattern_evar env evd (evk,args) l t]
pub fn is_unification_pattern_evar(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  l : @list.List[@kernel.Constr],
  t : @kernel.Constr,
) -> @list.List[Alias]? raise {
  let (evk, _) = ev
  match option_list_map(l, c => to_alias(evd, c)) {
    Some(l) if noccur_evar(env, evd, evk, t) => {
      let args = @list.List(@engine.expand_existential(evd, ev))
      let args = remove_instance_local_defs(evd, evk, args)
      let args = option_list_map(args, c => to_alias(evd, c))
      match args {
        None => None
        Some(args) => {
          let n = args.length()
          match find_unification_pattern_args(env, evd, args.concat(l), t) {
            Some(l) => Some(l.drop(n))
            _ => None
          }
        }
      }
    }
    _ => None
  }
}

///|
/// [is_unification_pattern_pure_evar env evd ev t]
fn is_unification_pattern_pure_evar(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  ev : (Int32, @clib.SList[@kernel.Constr]),
  t : @kernel.Constr,
) -> Bool raise {
  is_unification_pattern_evar(env, evd, ev, @list.List([]), t) is Some(_)
}

///|
/// [is_unification_pattern (env,nb) evd f l t]
pub fn is_unification_pattern(
  envnb : (@kernel.Env, Int32),
  evd : @engine.EvarMap,
  f : @kernel.Constr,
  l : @list.List[@kernel.Constr],
  t : @kernel.Constr,
) -> @list.List[Alias]? raise {
  let (env, nb) = envnb
  match @engine.kind(evd, f) {
    Meta(m) => is_unification_pattern_meta(env, evd, nb, m, l, t)
    Evar(evk, args) => is_unification_pattern_evar(env, evd, (evk, args), l, t)
    _ => None
  }
}

///|
/// [solve_pattern_eqn env sigma l c]: from a unification problem
/// "?X l = c", build "\x1...xn.(term1 l2)" (pattern unification). It is
/// assumed that l is made of rel's that are distinct and not bound to
/// aliases, and that c does not contain metas.
pub fn solve_pattern_eqn(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[Alias],
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let c2 = l
    .to_array()
    .rev_fold(init=c, (c, a) => {
      let c2 = @engine.subst_term(
        sigma,
        @engine.Vars::lift(1, of_alias(a)),
        @engine.Vars::lift(1, c),
      )
      match a {
        // Rem: if [a] links to a let-in, do as if it were an assumption
        RelAlias(n) => {
          let d = env.lookup_rel(n).map(t => @engine.Vars::lift(n, t))
          @engine.mk_lambda_or_letin(d, c2)
        }
        VarAlias(id) =>
          match env.lookup_named(id) {
            Some(d) => @engine.mk_named_lambda_or_letin(sigma, d, c2)
            None => raise @clib.NotFound
          }
      }
    })
  // Warning: we may miss some opportunity to eta-reduce more since c' is
  // not in normal form
  shrink_eta(sigma, c2)
}

///|
/// Link the stage-2 forward reference [evarsolve_refresh_universes_ref]
/// (stage3_forward.mbt) to [refresh_universes].
fn init_evarsolve() -> Unit {
  evarsolve_refresh_universes_ref.val = (
    allowed_evars,
    status,
    onlyalg,
    refreshset,
    pbty,
    env,
    sigma,
    t,
  ) => {
    refresh_universes(
      allowed_evars~,
      status~,
      onlyalg~,
      refreshset~,
      pbty,
      env,
      sigma,
      t,
    )
  }
}
