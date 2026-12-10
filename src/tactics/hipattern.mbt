// Port of tactics/hipattern.ml: high-order patterns, recognisers of
// conjunctions, disjunctions, empty types, equalities, ...
//
// I implemented the following functions which test whether a term t is an
// inductive but non-recursive type, a general conjunction, a general
// disjunction, or a type with no constructors. They are more general than
// matching with or_term, and_term, etc, since they do not depend on the name
// of the type. Hence, they also work on ad-hoc disjunctions introduced by
// the user. -- Eduardo (6/8/97).
//
// Deviations:
// * ['a matching_function] / [testing_function] are the function types
//   [MatchingFunction[A]] / [TestingFunction]; the matchers are top-level
//   functions of these types. [?strict] / [?onlybinary] are optional
//   arguments placed last.
// * [equation_kind] is [EquationKind]; [NoEquationFound] is a suberror.
// * The lazy patterns ([rocq_sig_pattern], [rocq_eqdec_*]) are cached in
//   [HipatLazy] cells which, like OCaml's [Lazy.t], remember the exception
//   ([Rocqlib.NotFoundRef]) raised the first time they are forced.
// * Uncaught OCaml exceptions on internal invariants ([destProd] /
//   [destInd] failing with [DestKO], an applied equality with too few
//   arguments ([Invalid_argument "index out of bounds"]), [List.chop]
//   failing, [assert]) abort.
// * [matches] raises only [PatternMatchingFailure] (see
//   src/pretyping/constr_matching.mbt); [Id.Map.bindings] on its result is
//   the [@sorted_map.SortedMap] in key order (the keys used here, "X1",
//   "X2", "X3", have the same order under OCaml's [String.compare]).

///|
/// ['a matching_function]
pub type MatchingFunction[A] = (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> A?

///|
/// [testing_function]
pub type TestingFunction = (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> Bool

///|
fn hipat_mkmeta(n : Int) -> String {
  @engine.make_ident("X", Some(n))
}

///|
let hipat_meta1 : String = hipat_mkmeta(1)

///|
let hipat_meta2 : String = hipat_mkmeta(2)

///|
/// OCaml's [Lazy.t] for the patterns referring to the standard library:
/// the value or the exception of the first forcing is remembered.
priv struct HipatLazy {
  mut value : Result[@pretyping.ConstrPattern, Error]?
  thunk : () -> @pretyping.ConstrPattern raise
}

///|
fn hipat_lazy(thunk : () -> @pretyping.ConstrPattern raise) -> HipatLazy {
  { value: None, thunk }
}

///|
fn HipatLazy::force(self : HipatLazy) -> @pretyping.ConstrPattern raise {
  let r = match self.value {
    Some(r) => r
    None => {
      let r : Result[@pretyping.ConstrPattern, Error] = try (self.thunk)() catch {
        e => Err(e)
      } noraise {
        p => Ok(p)
      }
      self.value = Some(r)
      r
    }
  }
  match r {
    Ok(p) => p
    Err(e) => raise e
  }
}

///|
pub fn match_with_non_recursive_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr])? {
  match @engine.kind(sigma, t) {
    App(_, _) => {
      let (hdapp, args) = @engine.decompose_app_list(sigma, t)
      match @engine.kind(sigma, hdapp) {
        Ind(ind, _) =>
          if env.lookup_mind(ind.mind).mind_finite is CoFinite {
            Some((hdapp, args))
          } else {
            None
          }
        _ => None
      }
    }
    _ => None
  }
}

// Test dependencies

// NB: we consider also the let-in case in the following function, since they
// may appear in types of inductive constructors (see #2629)

///|
fn hipat_has_nodep_prod_after(
  n : Int,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  match @engine.kind(sigma, c) {
    Prod(_, _, b) | LetIn(_, _, _, b) =>
      (n > 0 || @engine.Vars::noccurn(sigma, 1, b)) &&
      hipat_has_nodep_prod_after(n - 1, env, sigma, b)
    _ => true
  }
}

///|
fn hipat_has_nodep_prod(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  hipat_has_nodep_prod_after(0, env, sigma, c)
}

// A general conjunctive type is a non-recursive with-no-indices inductive
// type with only one constructor and no dependencies between argument; it is
// strict if it has the form "Inductive I A1 ... An := C (_:A1) ... (_:An)"

// style: None = record; Some false = conjunction; Some true = strict conj

///|
fn hipat_is_strict_conjunction(style : Bool?) -> Bool {
  style is Some(true)
}

///|
fn hipat_is_lax_conjunction(style : Bool?) -> Bool {
  style is Some(false)
}

///|
/// whd_beta normalize the types of arguments in a product
fn hipat_whd_beta_prod(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, c) {
    Prod(n, t, c) =>
      @engine.mk_prod(
        n,
        @pretyping.whd_beta(env, sigma, t),
        hipat_whd_beta_prod(env, sigma, c),
      )
    LetIn(n, d, t, c) =>
      @engine.mk_letin(n, d, t, hipat_whd_beta_prod(env, sigma, c))
    _ => c
  }
}

///|
fn hipat_is_rel(c : @kernel.Constr) -> Bool {
  c is Rel(_)
}

///|
fn hipat_dest_rel(c : @kernel.Constr) -> Int {
  match c {
    Rel(n) => n
    _ => abort("Constr.destRel")
  }
}

///|
fn hipat_match_with_one_constructor(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  style : Bool?,
  onlybinary : Bool,
  allow_rec : Bool,
  t : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr])? raise {
  let (hdapp, args) = @engine.decompose_app_list(sigma, t)
  let res = match @engine.kind(sigma, hdapp) {
    Ind(ind, _) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
      if mip.mind_consnames.length() == 1 &&
        (allow_rec || !@pretyping.mis_is_recursive(mip)) &&
        mip.mind_nrealargs == 0 {
        if hipat_is_strict_conjunction(style) {
          // strict conjunction
          let (ctx, _) = mip.mind_nf_lc[0]
          let ctx = ctx.decls.rev().drop(mib.mind_params_ctxt.length())
          if ctx.iter().all(decl => {
              let c = decl.get_type()
              decl.is_local_assum() &&
              hipat_is_rel(c) &&
              hipat_dest_rel(c) == mib.mind_nparams
            }) {
            // Constructor has a type of the form
            // c : forall (a_0 ... a_n : Type) (x_0 : A_0) ... (x_n : A_n). T
            Some((hdapp, args))
          } else {
            None
          }
        } else {
          let (ctx, cty) = mip.mind_nf_lc[0]
          let cty = @engine.of_constr(@kernel.it_mk_prod_or_letin(cty, ctx))
          let ctyp = hipat_whd_beta_prod(
            env,
            sigma,
            @engine.prod_applist_decls(
              sigma,
              mib.mind_params_ctxt.length(),
              cty,
              args.to_array(),
            ),
          )
          let cargs = @engine.prod_decls(sigma, ctyp).decls.map(d => d.get_type())
          if !hipat_is_lax_conjunction(style) ||
            hipat_has_nodep_prod(env, sigma, ctyp) {
            // Record or non strict conjunction
            Some((hdapp, cargs.rev()))
          } else {
            None
          }
        }
      } else {
        None
      }
    }
    _ => None
  }
  match res {
    Some(_) if !onlybinary => res
    Some((_, More(_, tail=More(_, tail=Empty)))) => res
    _ => None
  }
}

///|
/// Non recursive tuple (one constructor and no indices) with no inner
/// dependencies; canonical definition of n-ary conjunction if strict.
pub fn match_with_conjunction(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  strict? : Bool = false,
  onlybinary? : Bool = false,
) -> (@kernel.Constr, @list.List[@kernel.Constr])? raise {
  hipat_match_with_one_constructor(
    env,
    sigma,
    Some(strict),
    onlybinary,
    false,
    t,
  )
}

///|
/// Non recursive tuple, possibly with inner dependencies.
pub fn match_with_record(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr])? raise {
  hipat_match_with_one_constructor(env, sigma, None, false, false, t)
}

///|
pub fn is_conjunction(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  strict? : Bool = false,
  onlybinary? : Bool = false,
) -> Bool raise {
  match_with_conjunction(env, sigma, strict~, onlybinary~, t) is Some(_)
}

///|
pub fn is_record(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool raise {
  match_with_record(env, sigma, t) is Some(_)
}

///|
/// Like record but supports and tells if recursive (e.g. Acc).
pub fn match_with_tuple(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr], Bool)? raise {
  let t = hipat_match_with_one_constructor(env, sigma, None, false, true, t)
  t.map(hl => {
    let (hd, l) = hl
    let (ind, _) = @engine.dest_ind(sigma, hd) catch {
      _ => abort("EConstr.destInd")
    }
    let (_, mip) = @kernel.lookup_mind_specif(env, ind)
    let isrec = @pretyping.mis_is_recursive(mip)
    (hd, l, isrec)
  })
}

// A general disjunction type is a non-recursive with-no-indices inductive
// type with of which all constructors have a single argument; it is strict if
// it has the form "Inductive I A1 ... An := C1 (_:A1) | ... | Cn : (_:An)"

///|
fn hipat_test_strict_disjunction(
  mib : @kernel.MutualInductiveBody,
  mip : @kernel.OneInductiveBody,
) -> Bool {
  let n = mib.mind_params_ctxt.length()
  let check = (i : Int, ctxc : (@kernel.RelContext, @kernel.Constr)) => {
    let (ctx, _) = ctxc
    match ctx.decls.rev().drop(n) {
      More(LocalAssum(_, c), tail=Empty) =>
        hipat_is_rel(c) && hipat_dest_rel(c) == n - i
      _ => false
    }
  }
  // Array.for_all_i check 0
  for i, x in mip.mind_nf_lc {
    if !check(i, x) {
      return false
    }
  }
  true
}

///|
/// Non recursive type with no indices and exactly one argument for each
/// constructor; canonical definition of n-ary disjunction if strict.
pub fn match_with_disjunction(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  strict? : Bool = false,
  onlybinary? : Bool = false,
) -> (@kernel.Constr, @list.List[@kernel.Constr])? {
  let (hdapp, args) = @engine.decompose_app_list(sigma, t)
  let res = match @engine.kind(sigma, hdapp) {
    Ind(ind, _) => {
      let car = @pretyping.constructors_nrealargs(env, ind)
      let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
      if car.iter().all(ar => ar == 1) &&
        !@pretyping.mis_is_recursive(mip) &&
        mip.mind_nrealargs == 0 {
        if strict {
          if hipat_test_strict_disjunction(mib, mip) {
            Some((hdapp, args))
          } else {
            None
          }
        } else {
          let args_arr = args.to_array()
          let map = (ctxc : (@kernel.RelContext, @kernel.Constr)) => {
            let (ctx, cty) = ctxc
            let ar = @engine.of_constr(@kernel.it_mk_prod_or_letin(cty, ctx))
            let (_, a, _) = @engine.dest_prod(
              sigma,
              @engine.prod_applist(sigma, ar, args_arr),
            ) catch {
              _ => abort("EConstr.destProd")
            }
            a
          }
          let cargs = mip.mind_nf_lc.map(map)
          Some((hdapp, @list.List(cargs)))
        }
      } else {
        None
      }
    }
    _ => None
  }
  match res {
    Some(_) if !onlybinary => res
    Some((_, More(_, tail=More(_, tail=Empty)))) => res
    _ => None
  }
}

///|
pub fn is_disjunction(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  strict? : Bool = false,
  onlybinary? : Bool = false,
) -> Bool {
  match_with_disjunction(strict~, onlybinary~, env, sigma, t) is Some(_)
}

// An empty type is an inductive type, possible with indices, that has no
// constructors

///|
/// No constructor, possibly with indices.
pub fn match_with_empty_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr? {
  let (hdapp, _) = @engine.decompose_app_e(sigma, t)
  match @engine.kind(sigma, hdapp) {
    Ind(ind, _) => {
      let (_, mip) = @kernel.lookup_mind_specif(env, ind)
      let nconstr = mip.mind_consnames.length()
      if nconstr == 0 {
        Some(hdapp)
      } else {
        None
      }
    }
    _ => None
  }
}

///|
pub fn is_empty_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool {
  match_with_empty_type(env, sigma, t) is Some(_)
}

// This filters inductive types with one constructor with no arguments;
// Parameters and indices are allowed

///|
/// Type with only one constructor and no arguments, possibly with indices.
pub fn match_with_unit_or_eq_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr? {
  let (hdapp, _) = @engine.decompose_app_e(sigma, t)
  match @engine.kind(sigma, hdapp) {
    Ind(ind, _) => {
      let (_, mip) = @kernel.lookup_mind_specif(env, ind)
      let nconstr = mip.mind_consnames.length()
      if nconstr == 1 && mip.mind_consnrealargs[0] == 0 {
        Some(hdapp)
      } else {
        None
      }
    }
    _ => None
  }
}

///|
pub fn is_unit_or_eq_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Bool {
  match_with_unit_or_eq_type(env, sigma, t) is Some(_)
}

// Checks if a given term is an application of an inductive binary relation
// R, so that R has only one constructor establishing its reflexivity.

///|
/// [equation_kind]
pub(all) enum EquationKind {
  MonomorphicLeibnizEq(@kernel.Constr, @kernel.Constr)
  PolymorphicLeibnizEq(@kernel.Constr, @kernel.Constr, @kernel.Constr)
  HeterogenousEq(@kernel.Constr, @kernel.Constr, @kernel.Constr, @kernel.Constr)
}

///|
/// [NoEquationFound]
pub(all) suberror NoEquationFound

///|
fn hipat_mk_prel(n : Int) -> @pretyping.ConstrPattern {
  PRel(n)
}

///|
fn hipat_mk_papp(
  f : @pretyping.ConstrPattern,
  args : Array[@pretyping.ConstrPattern],
) -> @pretyping.ConstrPattern {
  PApp(f, args)
}

///|
let hipat_mk_phole : @pretyping.ConstrPattern = PMeta(None)

///|
fn hipat_mk_pprod(
  id : String,
  c1 : @pretyping.ConstrPattern,
  c2 : @pretyping.ConstrPattern,
) -> @pretyping.ConstrPattern {
  PProd(Name(id), c1, c2)
}

///|
fn hipat_mk_parrow(
  c1 : @pretyping.ConstrPattern,
  c2 : @pretyping.ConstrPattern,
) -> @pretyping.ConstrPattern {
  PProd(Anonymous, c1, c2)
}

///|
fn hipat_mk_ppatvar(id : String) -> @pretyping.ConstrPattern {
  PMeta(Some(id))
}

///|
fn hipat_mk_pref(r : String) -> @pretyping.ConstrPattern raise @library.NotFoundRef {
  PRef(@library.lib_ref(r))
}

///|
fn hipat_mk_papp_ref(
  r : String,
  args : Array[@pretyping.ConstrPattern],
) -> @pretyping.ConstrPattern raise @library.NotFoundRef {
  hipat_mk_papp(hipat_mk_pref(r), args)
}

///|
/// forall x : _, _ x x
let hipat_rocq_refl_leibniz1_pattern : @pretyping.ConstrPattern = hipat_mk_pprod(
  "x",
  hipat_mk_phole,
  hipat_mk_papp(hipat_mk_phole, [hipat_mk_prel(1), hipat_mk_prel(1)]),
)

///|
/// forall A:_, forall x:A, _ A x x
let hipat_rocq_refl_leibniz2_pattern : @pretyping.ConstrPattern = hipat_mk_pprod(
  "A",
  hipat_mk_phole,
  hipat_mk_pprod(
    "x",
    hipat_mk_prel(1),
    hipat_mk_papp(hipat_mk_phole, [
      hipat_mk_prel(2),
      hipat_mk_prel(1),
      hipat_mk_prel(1),
    ]),
  ),
)

///|
/// forall A:_, forall x:A, _ A x A x
let hipat_rocq_refl_jm_pattern : @pretyping.ConstrPattern = hipat_mk_pprod(
  "A",
  hipat_mk_phole,
  hipat_mk_pprod(
    "x",
    hipat_mk_prel(1),
    hipat_mk_papp(hipat_mk_phole, [
      hipat_mk_prel(2),
      hipat_mk_prel(1),
      hipat_mk_prel(2),
      hipat_mk_prel(1),
    ]),
  ),
)

///|
/// Recognize inductive relation defined by reflexivity. Raises
/// [NoEquationFound] (or [Rocqlib.NotFoundRef] if an equality is registered
/// but its lemmas are not).
pub fn match_with_equation(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@library.RocqEqData?, @kernel.Constr, EquationKind) raise {
  if !@engine.is_app(sigma, t) {
    raise NoEquationFound
  }
  let (hdapp, args) = @engine.dest_app(sigma, t) catch {
    _ => abort("EConstr.destApp")
  }
  match @engine.kind(sigma, hdapp) {
    Ind(ind, _) => {
      let body = fn() -> (@library.RocqEqData?, @kernel.Constr, EquationKind) raise {
        let gr : @kernel.GlobRef = IndRef(ind)
        if @library.check_ref("core.eq.type", gr) {
          (
            Some(@library.build_rocq_eq_data()),
            hdapp,
            PolymorphicLeibnizEq(args[0], args[1], args[2]),
          )
        } else if @library.check_ref("core.identity.type", gr) {
          (
            Some(@library.build_rocq_identity_data()),
            hdapp,
            PolymorphicLeibnizEq(args[0], args[1], args[2]),
          )
        } else if @library.check_ref("core.JMeq.type", gr) {
          (
            Some(@library.build_rocq_jmeq_data()),
            hdapp,
            HeterogenousEq(args[0], args[1], args[2], args[3]),
          )
        } else {
          let (_, mip) = @kernel.lookup_mind_specif(env, ind)
          let constr_types = mip.mind_nf_lc
          let nconstr = mip.mind_consnames.length()
          if nconstr == 1 {
            let (ctx, cty) = constr_types[0]
            let cty = @engine.of_constr(@kernel.it_mk_prod_or_letin(cty, ctx))
            if @pretyping.is_matching(
                env,
                sigma,
                hipat_rocq_refl_leibniz1_pattern,
                cty,
              ) {
              (None, hdapp, MonomorphicLeibnizEq(args[0], args[1]))
            } else if @pretyping.is_matching(
                env,
                sigma,
                hipat_rocq_refl_leibniz2_pattern,
                cty,
              ) {
              (None, hdapp, PolymorphicLeibnizEq(args[0], args[1], args[2]))
            } else if @pretyping.is_matching(
                env,
                sigma,
                hipat_rocq_refl_jm_pattern,
                cty,
              ) {
              (
                None,
                hdapp,
                HeterogenousEq(args[0], args[1], args[2], args[3]),
              )
            } else {
              raise NoEquationFound
            }
          } else {
            raise NoEquationFound
          }
        }
      }
      body() catch {
        @lib.UserError(_, _) => raise NoEquationFound
        e => raise e
      }
    }
    _ => raise NoEquationFound
  }
}

// Note: An "equality type" is any type with a single argument-free
// constructor: it captures eq, eq_dep, JMeq, eq_true, etc. but also
// True/unit which is the degenerate equality type (isomorphic to ()=()); in
// particular, True/unit are provable by "reflexivity"

///|
/// Type with only one constructor, no arguments and at least one dependency.
pub fn is_inductive_equality(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> Bool {
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  let nconstr = mip.mind_consnames.length()
  nconstr == 1 && @pretyping.constructor_nrealargs(env, { ind, idx: 1 }) == 0
}

///|
pub fn match_with_equality_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr])? {
  let (hdapp, args) = @engine.decompose_app_list(sigma, t)
  match @engine.kind(sigma, hdapp) {
    Ind(ind, _) if is_inductive_equality(env, ind) => Some((hdapp, args))
    _ => None
  }
}

// Arrows/Implication/Negation

///|
/// X1 -> X2
let hipat_rocq_arrow_pattern : @pretyping.ConstrPattern = hipat_mk_parrow(
  hipat_mk_ppatvar("X1"),
  hipat_mk_ppatvar("X2"),
)

///|
fn hipat_match_arrow_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let result = @pretyping.matches(env, sigma, hipat_rocq_arrow_pattern, t)
  match result.to_array() {
    [(m1, arg), (m2, mind)] => {
      guard m1 == hipat_meta1 && m2 == hipat_meta2 else {
        abort("Assert_failure: Hipattern.match_arrow_pattern")
      }
      (arg, mind)
    }
    _ => abort("Anomaly: Incorrect pattern matching.")
  }
}

///|
pub fn match_with_imp_term(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr)? {
  match @engine.kind(sigma, c) {
    Prod(_, a, b) if @engine.Vars::noccurn(sigma, 1, b) => Some((a, b))
    _ => None
  }
}

///|
pub fn match_with_nottype(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr)? raise {
  let (arg, mind) = hipat_match_arrow_pattern(env, sigma, t) catch {
    @pretyping.PatternMatchingFailure => return None
    e => raise e
  }
  if is_empty_type(env, sigma, mind) {
    Some((mind, arg))
  } else {
    None
  }
}

// Forall

///|
pub fn match_with_forall_term(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr)? {
  match @engine.kind(sigma, c) {
    Prod(nam, a, b) => Some((nam, a, b))
    _ => None
  }
}

///|
/// I added these functions to test whether a type contains dependent
/// products or not, and if an inductive has constructors with dependent
/// types (excluding parameters). this is useful to check whether a
/// conjunction is a real conjunction and not a dependent tuple. (Pierre
/// Corbineau, 13/5/2002)
pub fn match_with_nodep_ind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr], Int)? {
  let (hdapp, args) = @engine.decompose_app_list(sigma, t)
  match @engine.kind(sigma, hdapp) {
    Ind(ind, _) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
      if mib.mind_packets.length() > 1 {
        None
      } else {
        let nodep_constr = (ctxc : (@kernel.RelContext, @kernel.Constr)) => {
          let (ctx, cty) = ctxc
          let c = @engine.of_constr(@kernel.it_mk_prod_or_letin(cty, ctx))
          hipat_has_nodep_prod_after(
            mib.mind_params_ctxt.length(),
            env,
            sigma,
            c,
          )
        }
        if mip.mind_nf_lc.iter().all(nodep_constr) {
          let params = if mip.mind_nrealargs == 0 {
            args
          } else {
            if args.length() < mib.mind_nparams {
              abort("Failure: List.chop")
            }
            args.take(mib.mind_nparams)
          }
          Some((hdapp, params, mip.mind_nrealargs))
        } else {
          None
        }
      }
    }
    _ => None
  }
}

///|
pub fn match_with_sigma_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @list.List[@kernel.Constr])? {
  let (hdapp, args) = @engine.decompose_app_list(sigma, t)
  match @engine.kind(sigma, hdapp) {
    Ind(ind, _) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
      if mib.mind_packets.length() == 1 &&
        mip.mind_nrealargs == 0 &&
        mip.mind_consnames.length() == 1 &&
        hipat_has_nodep_prod_after(
          mib.mind_params_ctxt.length() + 1,
          env,
          sigma,
          {
            let (ctx, cty) = mip.mind_nf_lc[0]
            @engine.of_constr(@kernel.it_mk_prod_or_letin(cty, ctx))
          },
        ) {
        // allowing only 1 existential
        Some((hdapp, args))
      } else {
        None
      }
    }
    _ => None
  }
}

// Equality

///|
fn hipat_match_eq(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eqn : @kernel.Constr,
  data : () -> @library.RocqEqData raise @library.NotFoundRef,
  hetero : Bool,
) -> (@library.RocqEqData, EquationKind)? {
  let data = data() catch { @library.NotFoundRef(_) => return None }
  let ref_ = data.eq
  let kind : EquationKind? = match @engine.kind(sigma, eqn) {
    App(c, [t, x, y]) =>
      if !hetero && @engine.is_ref_x(env, sigma, ref_, c) {
        Some(PolymorphicLeibnizEq(t, x, y))
      } else {
        None
      }
    App(c, [t, x, t2, x2]) =>
      if hetero && @engine.is_ref_x(env, sigma, ref_, c) {
        Some(HeterogenousEq(t, x, t2, x2))
      } else {
        None
      }
    _ => None
  }
  kind.map(kind => (data, kind))
}

///|
let hipat_equalities : Array[
  (() -> @library.RocqEqData raise @library.NotFoundRef, Bool),
] = [
  (() => @library.build_rocq_eq_data(), false),
  (() => @library.build_rocq_jmeq_data(), true),
  (() => @library.build_rocq_identity_data(), false),
]

///|
/// A variant of [find_eq_data_decompose] that returns more informative
/// structure on the equality found. Fails with [PatternMatchingFailure].
pub fn find_eq_data(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eqn : @kernel.Constr,
) -> (@library.RocqEqData, @kernel.Instance, EquationKind) raise @pretyping.PatternMatchingFailure {
  let mut found : (@library.RocqEqData, EquationKind)? = None
  for e in hipat_equalities {
    match hipat_match_eq(env, sigma, eqn, e.0, e.1) {
      Some(v) => {
        found = Some(v)
        break
      }
      None => ()
    }
  }
  let (d, k) = match found {
    None => raise PatternMatchingFailure
    Some(v) => v
  }
  let (hd, _) = @engine.dest_app(sigma, eqn) catch {
    _ => abort("EConstr.destApp")
  }
  let (_, u) = @engine.dest_ind(sigma, hd) catch {
    _ => abort("EConstr.destInd")
  }
  (d, u, k)
}

///|
fn hipat_extract_eq_args(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  k : EquationKind,
) -> (@kernel.Constr, @kernel.Constr, @kernel.Constr) raise {
  match k {
    MonomorphicLeibnizEq(e1, e2) => {
      let t = @pretyping.get_type_of(env, sigma, e1)
      (t, e1, e2)
    }
    PolymorphicLeibnizEq(t, e1, e2) => (t, e1, e2)
    HeterogenousEq(t1, e1, t2, e2) =>
      if @pretyping.is_conv(env, sigma, t1, t2) {
        (t1, e1, e2)
      } else {
        raise @pretyping.PatternMatchingFailure
      }
  }
}

///|
/// Match terms [eq A t u], [identity A t u] or [JMeq A t A u]. Returns
/// associated lemmas and [A,t,u] or fails with [PatternMatchingFailure].
pub fn find_eq_data_decompose(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eqn : @kernel.Constr,
) -> (
  @library.RocqEqData,
  @kernel.Instance,
  (@kernel.Constr, @kernel.Constr, @kernel.Constr),
) raise {
  let (lbeq, u, eq_args) = find_eq_data(env, sigma, eqn)
  (lbeq, u, hipat_extract_eq_args(env, sigma, eq_args))
}

///|
/// Idem but fails with an error message instead of
/// [PatternMatchingFailure].
pub fn find_this_eq_data_decompose(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eqn : @kernel.Constr,
) -> (
  @library.RocqEqData,
  @kernel.Instance,
  (@kernel.Constr, @kernel.Constr, @kernel.Constr),
) raise {
  let (lbeq, u, eq_args) = find_eq_data(env, sigma, eqn) catch {
    PatternMatchingFailure =>
      @lib.user_err(@lib.str("No primitive equality found."))
  }
  let eq_args = hipat_extract_eq_args(env, sigma, eq_args) catch {
    @pretyping.PatternMatchingFailure =>
      @lib.user_err(
        @lib.str(
          "Don't know what to do with JMeq on arguments not of same type.",
        ),
      )
    e => raise e
  }
  (lbeq, u, eq_args)
}

// Sigma-types

///|
fn hipat_match_sigma_data(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ex : @kernel.Constr,
) -> (
  @library.RocqSigmaData,
  (
    @kernel.Instance,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Constr,
  ),
) raise {
  match @engine.kind(sigma, ex) {
    App(f, [a, p, car, cdr]) if @engine.is_lib_ref(
        env,
        sigma,
        "core.sig.intro",
        f,
      ) => {
      let (_, u) = @engine.dest_construct(sigma, f) catch {
        _ => abort("EConstr.destConstruct")
      }
      (@library.build_sigma(), (u, a, p, car, cdr))
    }
    App(f, [a, p, car, cdr]) if @engine.is_lib_ref(
        env,
        sigma,
        "core.sigT.intro",
        f,
      ) => {
      let (_, u) = @engine.dest_construct(sigma, f) catch {
        _ => abort("EConstr.destConstruct")
      }
      (@library.build_sigma_type(), (u, a, p, car, cdr))
    }
    _ => raise @pretyping.PatternMatchingFailure
  }
}

///|
/// Match a term of the form [(existT A P t p)]. Returns associated lemmas
/// and [A,P,t,p]; fails with [PatternMatchingFailure].
pub fn find_sigma_data_decompose(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ex : @kernel.Constr,
) -> (
  @library.RocqSigmaData,
  (
    @kernel.Instance,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Constr,
  ),
) raise {
  hipat_match_sigma_data(env, sigma, ex)
}

///|
/// Pattern "(sig ?1 ?2)"
let hipat_rocq_sig_pattern : HipatLazy = hipat_lazy(() => hipat_mk_papp_ref(
  "core.sig.type",
  [hipat_mk_ppatvar("X1"), hipat_mk_ppatvar("X2")],
))

///|
/// Match a term of the form [{x:A|P}], returns [A] and [P].
pub fn match_sigma(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let pat = hipat_rocq_sig_pattern.force()
  match @pretyping.matches(env, sigma, pat, t).to_array() {
    [(_, a), (_, p)] => (a, p)
    _ => abort("Anomaly: Unexpected pattern.")
  }
}

// Decidable equalities

// The expected form of the goal for the tactic Decide Equality

// Pattern "{<?1>x=y}+{~(<?1>x=y)}"
// i.e. "(sumbool (eq ?1 x y) ~(eq ?1 x y))"

///|
fn hipat_rocq_eqdec(sum~ : String, rev~ : Bool) -> HipatLazy {
  hipat_lazy(() => {
    let eqn = hipat_mk_papp_ref(
      "core.eq.type",
      ["X1", "X2", "X3"].map(hipat_mk_ppatvar),
    )
    let args = [eqn, hipat_mk_papp_ref("core.not.type", [eqn])]
    let args = if rev { [args[1], args[0]] } else { args }
    hipat_mk_papp_ref(sum, args)
  })
}

///|
let hipat_sumbool_type : String = "core.sumbool.type"

///|
let hipat_or_type : String = "core.or.type"

///|
/// [{ ?X2 = ?X3 :> ?X1 } + { ~ ?X2 = ?X3 :> ?X1 }]
let hipat_rocq_eqdec_inf_pattern : HipatLazy = hipat_rocq_eqdec(
  sum=hipat_sumbool_type,
  rev=false,
)

///|
/// [{ ~ ?X2 = ?X3 :> ?X1 } + { ?X2 = ?X3 :> ?X1 }]
let hipat_rocq_eqdec_inf_rev_pattern : HipatLazy = hipat_rocq_eqdec(
  sum=hipat_sumbool_type,
  rev=true,
)

///|
/// [%rocq_or_ref (?X2 = ?X3 :> ?X1) (~ ?X2 = ?X3 :> ?X1)]
let hipat_rocq_eqdec_pattern : HipatLazy = hipat_rocq_eqdec(
  sum=hipat_or_type,
  rev=false,
)

///|
/// [%rocq_or_ref (~ ?X2 = ?X3 :> ?X1) (?X2 = ?X3 :> ?X1)]
let hipat_rocq_eqdec_rev_pattern : HipatLazy = hipat_rocq_eqdec(
  sum=hipat_or_type,
  rev=true,
)

///|
fn hipat_try_eqdec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : HipatLazy,
  t : @kernel.Constr,
) -> @pretyping.PatvarMap raise {
  @pretyping.matches(env, sigma, pat.force(), t)
}

///|
/// Match a decidable equality judgement (e.g [{t=u:>T}+{~t=u}]), returns
/// [t,u,T] and a boolean telling if equality is on the left side.
pub fn match_eqdec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (Bool, @kernel.GlobRef, @kernel.Constr, @kernel.Constr, @kernel.Constr) raise {
  let (eqonleft, op, subst) = try
    (
      true,
      hipat_sumbool_type,
      hipat_try_eqdec(env, sigma, hipat_rocq_eqdec_inf_pattern, t),
    )
  catch {
    @pretyping.PatternMatchingFailure =>
      try
        (
          false,
          hipat_sumbool_type,
          hipat_try_eqdec(env, sigma, hipat_rocq_eqdec_inf_rev_pattern, t),
        )
      catch {
        @pretyping.PatternMatchingFailure =>
          try
            (
              true,
              hipat_or_type,
              hipat_try_eqdec(env, sigma, hipat_rocq_eqdec_pattern, t),
            )
          catch {
            @pretyping.PatternMatchingFailure =>
              (
                false,
                hipat_or_type,
                hipat_try_eqdec(env, sigma, hipat_rocq_eqdec_rev_pattern, t),
              )
            e => raise e
          }
        e => raise e
      }
    e => raise e
  }
  match subst.to_array() {
    [(_, typ), (_, c1), (_, c2)] =>
      (eqonleft, @library.lib_ref(op), c1, c2, typ)
    _ => abort("Anomaly: Unexpected pattern.")
  }
}

// Remark: patterns that have references to the standard library must be
// evaluated lazily (i.e. at the time they are used, not a the time coqtop
// starts)

///|
/// Test if a homogeneous relation (in Prop) and, if so, returns the domain.
pub fn is_homogeneous_relation(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rel : @kernel.Constr,
  loc? : @lib.Loc,
) -> @kernel.Constr raise {
  let relty = @pretyping.get_type_of(env, sigma, rel)
  let error = fn() -> @kernel.Constr raise {
    @lib.user_err(
      loc?,
      @printing.pr_econstr_env(env, sigma, rel) +
      @lib.str(" is not a homogeneous binary relation."),
    )
  }
  let (ctx, ar) = @pretyping.whd_decompose_prod_n(env, sigma, 2, relty) catch {
    @clib.InvalidArgument(_) => return error()
    e => raise e
  }
  match (ctx, @engine.kind(sigma, ar)) {
    (More((_, t), tail=More((_, u), tail=Empty)), Sort(s)) if @engine.ESorts::kind(
          sigma,
          s,
        ).is_prop() &&
      @pretyping.is_conv(env, sigma, t, u) => t
    _ => error()
  }
}
