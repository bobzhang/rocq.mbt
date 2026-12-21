// Port of plugins/ssrmatching/ssrmatching.ml (+ ssrmatching.mli): the
// ssreflect pattern matching engine (rpattern / cpattern interpretation,
// keyed matching of tpatterns, occurrence selection) and the tactics
// [ssrpattern] and [ssrinstancesoftpat].
//
// The port is split in three files: ssrmatching.mbt (utilities, printing,
// constr_expr/glob_constr builders, EQ/FO/HO unification), _part2
// (universe and evar map extensions, tpatterns, keyed matching, occurrence
// selection, matching failures) and _part3 (patterns, their
// interpretation and evaluation, the tactics, [Internal]). The
// registrations are run from init_order.mbt.
//
// Deviations:
// - [EConstr.t] and [Constr.t] are both [@kernel.Constr]; [Evar.t] is
//   [Int]; [Evar.print ev] is ["?X" ^ ev].
// - The [Internal] submodule is flattened into package-level functions of
//   the same names ([wit_rpatternty], [glob_rpattern], [subst_rpattern],
//   [pr_rpattern], [mk_rpattern], [mk_lterm], [mk_term], [glob_cpattern],
//   [subst_ssrterm], [interp_ssrterm] (4 arguments)), except
//   [Internal.interp_rpattern] (upstream's [interp_rpattern0]), which is
//   [internal_interp_rpattern], and [Internal.pr_ssrterm] (= [pr_term]),
//   which is [pr_ssrterm]. The definitions shadowed upstream are renamed:
//   the 2-argument [interp_ssrterm] is [interp_ssrterm0], the 2-argument
//   [interp_rpattern] is [interp_rpattern_ist]; the public
//   [interp_rpattern env sigma red] is upstream's final [interp_rpattern]
//   ([interp_rpattern ~wit_ssrpatternarg] with [wit_ssrpatternarg =
//   wit_rpatternty]). The internal [mk_tpattern] (with [?hack]) is
//   [mk_tpattern_gen]; the public [mk_tpattern] is the "clean interface".
// - [let pp = CDebug.create ~name:"ssrmatching" ()] is [ssrm_debug] and
//   [pp] takes a thunk instead of a [Lazy.t]; the getter of the option
//   "SsrMatching LegacyFoUnif" is [ssrm_legacy_fo_unif] and
//   [option_LegacyFoUnif] is [option_legacy_fo_unif].
// - The labelled argument [~k] of a [find_P] is its last positional
//   argument ([FindP[A]], [Conclude] and [Subst] are type aliases).
//   [evar_map_extension ~env ~base sigma] returns the function of the
//   terms, as its partial application does upstream.
// - [pr_guarded]'s argument [guard] is [guard_] ([guard] is a MoonBit
//   keyword); [skip_wschars] and [guard_term] read an [Array[Char]].
// - Local closures with optional arguments ([mkG ?k], [decode ?reccall],
//   [mk_upat_for ?hack] in [eval_pattern]) take them explicitly.
// - Errors: [Not_found] is [@clib.NotFound], and handlers look through
//   [@lib.LocatedError] ([@lib.Loc::strip]); [assert false] and
//   [Option.get] on [None] abort. OCaml's array accesses out of bounds
//   raise [Invalid_argument], MoonBit's abort: the only reachable one,
//   [occ_set.(i - 1)] in [create_occ_state] for an occurrence [i < 1], is
//   checked and raises [@clib.InvalidArgument("index out of bounds")]
//   (hence [mk_tpattern_matcher] raises); [List.fold_left2] in
//   [match_upats_HO] raises [@clib.InvalidArgument("List.fold_left2")]
//   after folding the common prefix, [List.firstn] [Failure("firstn")],
//   [List.chop] [Failure("List.chop")] and [List.last]
//   [Failure("List.last")].
// - The CErrors printer of [SsrMatchingFailure] cannot raise: an error
//   raised while printing the failure is printed as
//   "<in exception printer>:" followed by the error (as the other printers
//   of the port, e.g. Taccoerce's).
// - OCaml evaluates function and constructor arguments, tuples and lists
//   from the right: this order is kept where it is observable (the calls of
//   [put] in [evars_for_FO], [Evd.downcast] in [nf_open_term], [same_hd],
//   the globalizations in [glob_cpattern] and [glob_rpattern]). The
//   operands of [Pp.(++)] are evaluated from the left (observable only if
//   two printers raise).
// - [List.memq] on the postponed unification problems of [base]
//   ([evar_map_extension]) compares their components physically (a tuple
//   has no physical identity in MoonBit); [List.assq_opt] on tpatterns
//   ([upat_ise]) compares them physically.
// - [Environ.QConstant.equal] is [==] on [KerPair] (the canonical names;
//   see PORTING.md, Names).
// - [UGraph.check_constraint] does not raise in the port: the
//   [CErrors.noncritical] guard of [needed] in [univ_extension] is moot.
// - The exceptions [FoundUnif], [NoMatchTC] and [SsrMatchingFailure] are
//   private suberrors; [in_pattern] (abstract upstream) is a read-only
//   [pub struct]; [tpatterns], [evar_map_extension] and
//   [pattern_extension] are abstract.
// - [Retyping.relevance_of_sort] on an [ESorts.t] is
//   [@pretyping.relevance_of_sort] on the sort (EConstr sorts are kernel
//   sorts in the port).
// - [ehole_var] is computed in [pr_econstr_pat] (a pure value).
// - The [let _ = CErrors.register_handler ...] and [let () = ...]
//   ("ssrpattern") blocks are [init_ssrmatching_1] and
//   [init_ssrmatching_2], called from init_order.mbt; the plugin name of
//   the ML tactic and of the cache object is [ssrmatching_plugin_name]
//   (upstream's literal "rocq-runtime.plugins.ssrmatching").

///|
/// [ssrtermkind]: the parsing/printing flag of ssreflect terms ([x], [@x],
/// [(x)]); [Cpattern] is a temporary flag that becomes [InParens] ASAP.
#derive(Eq, Debug)
pub(all) enum SsrTermKind {
  InParens
  WithAt
  NoFlag
  Cpattern
}

///|
/// [cpattern]: the patterns of the [:] tactical, identifying a precise
/// subterm.
pub(all) struct Cpattern {
  kind : SsrTermKind
  pattern : @interp.GlobConstrAndExpr
  interpretation : @ltac.InterpSign?
}

///|
/// [exception NoMatch]
pub(all) suberror NoMatch

///|
/// [exception NoProgress]
pub(all) suberror NoProgress

///|
/// [('inpat, 'term) ssrpattern]
pub(all) enum SsrPattern[InPat, Term] {
  T(Term)
  In_T(Term)
  X_In_T(InPat)
  In_X_In_T(InPat)
  E_In_X_In_T(Term, InPat)
  E_As_X_In_T(Term, InPat)
}

///|
/// [in_pattern] (abstract upstream)
pub struct InPattern {
  in_hole : @engine.EExistential
  in_func : @kernel.Constr
  /// [in_patt := in_func{#1 := in_hole}]
  in_patt : @kernel.Constr
}

///|
/// [pattern]
pub(all) struct Pattern {
  pat_sigma : @engine.EvarMap
  pat_pat : SsrPattern[InPattern, @kernel.Constr]
}

///|
/// [rpattern]: the patterns of [rewrite] & co, which also include patterns
/// identifying all the subterms of a context ("in" prefix).
pub type Rpattern = SsrPattern[(Cpattern, Cpattern), Cpattern]

///|
/// [occ]: the set of occurrences to be matched. The boolean is set to true
/// to signal the complement of this set (i.e. [{-1 3}]); [Some (false,
/// [])] ([noindex]) is the full occurrence set.
pub type Occ = (Bool, @list.List[Int32])?

///|
/// [ssrdir]
#derive(Eq, Debug)
pub(all) enum SsrDir {
  L2R
  R2L
}

///|
/// [subst]: [subst env us p t i] maps the subterm [t] matched by [p] under
/// [i] binders; [us] is the current universe state.
pub type Subst = (
  @kernel.Env,
  @engine.UState,
  @kernel.Constr,
  @kernel.Constr,
  Int32,
) -> (@kernel.Constr, @engine.UState) raise

///|
/// [errorstrm] ([CErrors.user_err])
fn[T] errorstrm(msg : @lib.Pp) -> T raise {
  @lib.user_err(msg)
}

///|
/// [loc_error loc msg]
fn[T] loc_error(loc : @lib.Loc?, msg : String) -> T raise {
  @lib.user_err(@lib.str(msg), loc?)
}

///|
/// [ppnl] ([Feedback.msg_info])
fn ppnl(msg : @lib.Pp) -> Unit {
  @lib.Feedback::msg_info(msg)
}

///|
/// [let pp = CDebug.create ~name:"ssrmatching" ()]
let ssrm_debug : @lib.CDebugT = @lib.CDebug::create(name="ssrmatching") catch {
  _ => abort("Ssrmatching: the debug name ssrmatching is already used")
}

///|
/// [pp s]: prints the message [s] (a thunk, OCaml's [Lazy.t]) when the debug
/// flag "ssrmatching" is set.
fn pp(s : () -> @lib.Pp raise) -> Unit raise {
  ssrm_debug(s)
}

///|
/// [let { Goptions.get = option_LegacyFoUnif } =
///  Goptions.declare_bool_option_and_ref ~key:["SsrMatching";"LegacyFoUnif"]
///  ~depr ~value:false ()]
let ssrm_legacy_fo_unif : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["SsrMatching", "LegacyFoUnif"],
  depr=@lib.Deprecation::make(
    since="9.2",
    note="Use this flag only to port scripts from 9.1 to 9.2, do not leave it in final scripts.",
  ),
  value=false,
) catch {
  e => abort("Ssrmatching: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [option_LegacyFoUnif ()]
fn option_legacy_fo_unif() -> Bool {
  (ssrm_legacy_fo_unif.get)()
}

// Utils ---------------------------------------------------------------------

///|
/// [env_size env]
fn env_size(env : @kernel.Env) -> Int32 {
  env.named_context().length()
}

///|
/// [safeDestApp sigma c]
fn safe_dest_app(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr]) {
  match @engine.kind(sigma, c) {
    App(f, a) => (f, a)
    _ => (c, [])
  }
}

///|
/// [glob_constr ist genv sigma t]: toplevel constr must be globalized
/// twice!
fn glob_constr(
  ist : @ltac.InterpSign?,
  genv : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @interp.GlobConstrAndExpr,
) -> @lib.DAst[@pretyping.GlobConstrR] raise {
  match (t, ist) {
    ((_, Some(ce)), Some(ist)) => {
      let vars = ist.lfun.fold(init=@sorted_set.SortedSet::empty(), (accu, x, _) => {
        accu.insert(x)
      })
      let ltacvars = { ..@interp.empty_ltac_sign, ltac_vars: vars, }
      @interp.intern_gen(WithoutTypeConstraint, genv, sigma, ce, ltacvars~)
    }
    ((rc, None), _) => rc
    ((_, Some(_)), None) =>
      @lib.anomaly(@lib.str("glob_constr: term with no ist"))
  }
}

// Term printing utilities functions for deciding bracketing.

///|
/// [pr_paren prx x]
fn[A] pr_paren(prx : (A) -> @lib.Pp raise, x : A) -> @lib.Pp raise {
  @lib.hov(1, @lib.str("(") + prx(x) + @lib.str(")"))
}

///|
/// [skip_wschars s i]: the first index from [i] whose character is not in
/// ['\n'..' '] (string lexing utilities).
fn skip_wschars(s : Array[Char], i : Int32) -> Int32 {
  let mut i = i
  while s[i] >= '\n' && s[i] <= ' ' {
    i = i + 1
  }
  i
}

///|
/// [guard_term kind s i]: we also guard characters that might interfere
/// with the ssreflect tactic syntax.
fn guard_term(kind : SsrTermKind, s : Array[Char], i : Int32) -> Bool {
  match s[i] {
    '(' => false
    '{' | '/' | '=' => true
    _ => kind == InParens
  }
}

///|
/// [pr_guarded guard prc c] ([guard] is [guard_]): the call [guard s i] should return true if the
/// contents of [s] starting at [i] need bracketing to avoid ambiguities.
fn[A] pr_guarded(
  guard_ : (Array[Char], Int32) -> Bool,
  prc : (A) -> @lib.Pp raise,
  c : A,
) -> @lib.Pp raise {
  let s = (@lib.string_of_ppcmds(prc(c)) + "$").to_array()
  if guard_(s, skip_wschars(s, 0)) {
    pr_paren(prc, c)
  } else {
    prc(c)
  }
}

///|
/// [prl_glob_constr] ([with_global_env_evm pr_lglob_constr_env])
fn prl_glob_constr(c : @lib.DAst[@pretyping.GlobConstrR]) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @printing.pr_lglob_constr_env(env, sigma, c)
}

///|
/// [pr_glob_constr] ([with_global_env_evm pr_glob_constr_env])
fn pr_glob_constr(c : @lib.DAst[@pretyping.GlobConstrR]) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @printing.pr_glob_constr_env(env, sigma, c)
}

///|
/// [prl_glob_constr_and_expr env sigma c]
fn prl_glob_constr_and_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> @lib.Pp raise {
  match c {
    (_, Some(c)) =>
      @printing.pr_lconstr_expr(flags=@printing.current_flags(), env, sigma, c)
    (c, None) => prl_glob_constr(c)
  }
}

///|
/// [pr_glob_constr_and_expr env sigma c]
fn pr_glob_constr_and_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.GlobConstrAndExpr,
) -> @lib.Pp raise {
  match c {
    (_, Some(c)) =>
      @printing.pr_constr_expr(flags=@printing.current_flags(), env, sigma, c)
    (c, None) => pr_glob_constr(c)
  }
}

///|
/// [add_genarg tag pr]: adding a new uninterpreted generic argument type.
fn[A : @clib.VoCodec] add_genarg(
  tag : String,
  pr : (@kernel.Env, @engine.EvarMap, A) -> @lib.Pp raise,
) -> @pretyping.GenargType[A, A, A] {
  let wit : @pretyping.GenargType[A, A, A] = @pretyping.Genarg::make0(tag)
  let tag : @pretyping.ValTyp[A] = @pretyping.Geninterp::val_create(tag)
  let glob : (@interp.GlobSign, A) -> (@interp.GlobSign, A) raise = (ist, x) => {
    (ist, x)
  }
  let subst = (_ : @kernel.Substitution, x : A) => x
  let interp : (@ltac.InterpSign, A) -> @engine.Tactic[@ltac.Focus[A]] raise = (
    _,
    x,
  ) => @ltac.ftactic_return(x)
  @interp.register_intern0(wit, glob)
  @pretyping.Gensubst::register_subst0(wit, subst)
  @ltac.register_interp0(wit, interp)
  @pretyping.Geninterp::register_val0(
    wit,
    Some(@pretyping.Geninterp::val_base(tag)),
  )
  // [gen_pr env sigma _ _ _ = pr env sigma], at the three levels
  @ltac.declare_extra_genarg_pprule(
    wit,
    env => sigma => _ => _ => _ => x => pr(env, sigma, x),
    env => sigma => _ => _ => _ => x => pr(env, sigma, x),
    env => sigma => _ => _ => _ => x => pr(env, sigma, x),
  )
  wit
}

// Constructors for constr_expr

///|
/// [isCVar c]
fn is_c_var(c : @interp.ConstrExpr) -> Bool {
  match c.v {
    CRef(qid, _) => @library.qualid_is_ident(qid)
    _ => false
  }
}

///|
/// [destCVar c]
fn dest_c_var(c : @interp.ConstrExpr) -> String raise {
  match c.v {
    CRef(qid, _) if @library.qualid_is_ident(qid) =>
      @library.qualid_basename(qid)
    _ => @lib.anomaly(@lib.str("not a CRef."))
  }
}

///|
/// [isGLambda c]
fn is_g_lambda(c : @lib.DAst[@pretyping.GlobConstrR]) -> Bool {
  match c.get() {
    GLambda(Name(_), _, _, _, _) => true
    _ => false
  }
}

///|
/// [destGLambda c]
fn dest_g_lambda(
  c : @lib.DAst[@pretyping.GlobConstrR],
) -> (String, @lib.DAst[@pretyping.GlobConstrR]) raise {
  match c.get() {
    GLambda(Name(id), _, _, _, c) => (id, c)
    _ => @lib.anomaly(@lib.str("not a GLambda"))
  }
}

///|
/// [isGHole c]
fn is_g_hole(c : @lib.DAst[@pretyping.GlobConstrR]) -> Bool {
  c.get() is GHole(_)
}

///|
/// [mkCHole ~loc]
fn mk_c_hole(loc : @lib.Loc?) -> @interp.ConstrExpr {
  @lib.CAst::make(CHole(None), loc?)
}

///|
/// [mkCLambda ?loc name ty t]
fn mk_c_lambda(
  loc? : @lib.Loc,
  name : @kernel.Name,
  ty : @interp.ConstrExpr,
  t : @interp.ConstrExpr,
) -> @interp.ConstrExpr {
  @lib.CAst::make(
    CLambdaN(
      @list.List([
        CLocalAssum(
          @list.List([@lib.CAst::make(name, loc?)]),
          None,
          Default(Explicit),
          ty,
        ),
      ]),
      t,
    ),
    loc?,
  )
}

///|
/// [mkCCast ?loc t ty]
fn mk_c_cast(
  loc? : @lib.Loc,
  t : @interp.ConstrExpr,
  ty : @interp.ConstrExpr,
) -> @interp.ConstrExpr {
  @lib.CAst::make(CCast(t, Some(DEFAULTcast), ty), loc?)
}

// Constructors for rawconstr

///|
/// [mkRHole]
let mk_r_hole : @lib.DAst[@pretyping.GlobConstrR] = @lib.DAst::make(
  GHole(GInternalHole),
)

///|
/// [mkRApp f args]
fn mk_r_app(
  f : @lib.DAst[@pretyping.GlobConstrR],
  args : @list.List[@lib.DAst[@pretyping.GlobConstrR]],
) -> @lib.DAst[@pretyping.GlobConstrR] {
  if args.is_empty() {
    f
  } else {
    @lib.DAst::make(GApp(f, args))
  }
}

///|
/// [mkRCast rc rt]
fn mk_r_cast(
  rc : @lib.DAst[@pretyping.GlobConstrR],
  rt : @lib.DAst[@pretyping.GlobConstrR],
) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GCast(rc, Some(DEFAULTcast), rt))
}

///|
/// [mkRLambda n s t]
fn mk_r_lambda(
  n : @kernel.Name,
  s : @lib.DAst[@pretyping.GlobConstrR],
  t : @lib.DAst[@pretyping.GlobConstrR],
) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GLambda(n, None, Explicit, s, t))
}

// Unification procedures.
//
// To enforce the rigidity of the rooted match we always split top
// applications, so the unification procedures operate on arrays of
// patterns and terms. We perform three kinds of unification:
//  EQ: exact conversion check
//  FO: first-order unification of evars, without conversion
//  HO: higher-order unification with conversion
// The subterm unification strategy is to find the first FO match, if
// possible, and the first HO match otherwise, then compute all the
// occurrences that are EQ matches for the relevant subterm.
//   Additional twists:
//    - If FO/HO fails then we attempt to fill evars using typeclasses
//      before raising an outright error. We also fill typeclasses even
//      after a successful match, since beta-reduction and canonical
//      instances may leave undefined evars.
//    - We do postchecks to rule out matches that are not closed or that
//      assign to a global evar; these can be disabled for rewrite or
//      dependent family matches.
//    - We do a full FO scan before turning to HO, as the FO comparison can
//      be much faster than the HO one.

///|
/// [unif_EQ env sigma p c]
fn unif_EQ(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Constr,
  c : @kernel.Constr,
) -> @engine.EvarMap? raise {
  let env = env.set_universes(sigma.universes())
  @pretyping.infer_conv(env, sigma, p, c)
}

///|
/// [unif_EQ_ref env ise p c]
fn unif_EQ_ref(
  env : @kernel.Env,
  ise : Ref[@engine.EvarMap],
  p : @kernel.Constr,
  c : @kernel.Constr,
) -> Bool raise {
  match unif_EQ(env, ise.val, p, c) {
    None => false
    Some(ise2) => {
      ise.val = ise2
      true
    }
  }
}

///|
/// [unif_EQ_args env sigma pa a]
fn unif_EQ_args(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pa : Array[@kernel.Constr],
  a : Array[@kernel.Constr],
) -> @engine.EvarMap? raise {
  let n = pa.length()
  let ise = Ref(sigma)
  fn loop_(i : Int32) -> Bool raise {
    i == n || (unif_EQ_ref(env, ise, pa[i], a[i]) && loop_(i + 1))
  }

  if loop_(0) {
    Some(ise.val)
  } else {
    None
  }
}

///|
/// [unif_HO ?flags env ise p c]
fn unif_HO(
  flags? : @pretyping.UnifyFlags,
  env : @kernel.Env,
  ise : @engine.EvarMap,
  p : @kernel.Constr,
  c : @kernel.Constr,
) -> @engine.EvarMap raise {
  @pretyping.unify_delay(flags?, env, ise, p, c) catch {
    e =>
      match @lib.Loc::strip(e) {
        @pretyping.UnableToUnify(ise, err) =>
          raise @pretyping.PretypeError(env, ise, CannotUnify(p, c, Some(err)))
        _ => raise e
      }
  }
}

///|
/// [unif_HO_args env ise0 pa i ca]
fn unif_HO_args(
  env : @kernel.Env,
  ise0 : @engine.EvarMap,
  pa : Array[@kernel.Constr],
  i : Int32,
  ca : Array[@kernel.Constr],
) -> @engine.EvarMap raise {
  let n = pa.length()
  let mut ise = ise0
  for j in 0..<n {
    ise = unif_HO(env, ise, pa[j], ca[i + j])
  }
  ise
}

///|
/// [flags_FO env]: FO unification should boil down to calling w_unify with
/// no_delta, but alas things are not so simple: w_unify does partial
/// type-checking, which breaks down when the no-delta flag is on (as the
/// Rocq type system requires full convertibility. The workaround here is
/// to convert all evars into metas, since 8.2 does not TC metas. This means
/// some lossage for HO evars, though hopefully Miller patterns can pick up
/// some of those cases, and HO matching will mop up the rest.
fn flags_FO(env : @kernel.Env) -> @pretyping.UnificationFlags {
  let oracle = env.oracle()
  let ts = oracle.get_transp_state()
  let flags : @pretyping.CoreUnifyFlags = {
    ..@pretyping.default_no_delta_unify_flags(ts).core_unify_flags,
    modulo_conv_on_closed_terms: None,
    modulo_eta: true,
    modulo_betaiota: true,
    modulo_delta_types: ts,
  }
  {
    core_unify_flags: flags,
    merge_unify_flags: flags,
    subterm_unify_flags: flags,
    allow_K_in_toplevel_higher_order_unification: false,
    resolve_evars: @pretyping.default_no_delta_unify_flags(ts).resolve_evars,
  }
}

///|
/// [legacy_unif_FO env ise metas p c]
fn legacy_unif_FO(
  env : @kernel.Env,
  ise : @engine.EvarMap,
  metas : @pretyping.Meta,
  p : @kernel.Constr,
  c : @kernel.Constr,
) -> Unit raise {
  let _ = @pretyping.w_unify(metas~, env, ise, CONV, flags=flags_FO(env), p, c)
}

///|
/// [hd_comparison]
priv enum HdComparison {
  CompareArgs(
    @engine.EvarMap,
    @pretyping.Meta,
    @list.List[@interp.ImplicitStatus],
  )
  CanonicalInfRequired
  CanonicalRedRequired(@engine.EvarMap, @kernel.Constr, Int32)
  Different
}

///|
/// [implicits_for_rewrite_of gr]
fn implicits_for_rewrite_of(
  gr : @kernel.GlobRef,
) -> @list.List[@interp.ImplicitStatus] raise {
  match @interp.implicits_of_global(gr).last() {
    Some((_, imps)) => imps
    None => raise Failure("List.last")
  }
}

///|
/// [failure_FO ()]
fn[T] failure_FO() -> T raise {
  @lib.user_err(@lib.mt())
}

///|
/// [same_proj env p1 p2]: the folded and unfolded forms of a primitive
/// projection are the same head.
fn same_proj(
  _env : @kernel.Env,
  p1 : @kernel.Projection,
  p2 : @kernel.Projection,
) -> Bool {
  p1.repr == p2.repr
}

///|
/// [is_structure_proj env p]
fn is_structure_proj(env : @kernel.Env, p : @kernel.Projection) -> Bool {
  @pretyping.Structure::is_projection(env.projection_repr_constant(p.repr))
}

///|
/// [same_hd env ise metas p c]
fn same_hd(
  env : @kernel.Env,
  ise : @engine.EvarMap,
  metas : @pretyping.Meta,
  p : @kernel.Constr,
  c : @kernel.Constr,
) -> HdComparison raise {
  match (@engine.kind(ise, p), @engine.kind(ise, c)) {
    (Const(c1, _), Const(c2, _)) if c1 == c2 =>
      CompareArgs(ise, metas, implicits_for_rewrite_of(ConstRef(c1)))
    (Ind(c1, _), Ind(c2, _)) if c1 == c2 =>
      CompareArgs(ise, metas, implicits_for_rewrite_of(IndRef(c1)))
    (Construct(c1, _), Construct(c2, _)) if c1 == c2 =>
      CompareArgs(ise, metas, implicits_for_rewrite_of(ConstructRef(c1)))
    (Const(c1, _), _) if @pretyping.Structure::is_projection(c1) =>
      CanonicalInfRequired
    (Proj(p1, _, x), Proj(p2, _, y)) if same_proj(env, p1, p2) => {
      let (metas, ise) = unif_FO_skip_impl(env, ise, metas, x, y)
      CompareArgs(ise, metas, @list.List([]))
    }
    (Proj(p1, _, _), _) if is_structure_proj(env, p1) => CanonicalInfRequired
    (_, Const(c2, i)) if @pretyping.Structure::is_projection(c2) => {
      // right-to-left evaluation of the constructor arguments
      let nparams = match @pretyping.Structure::projection_nparams(env, c2) {
        Some(n) => n
        None => raise @clib.NotFound
      }
      let b = env.constant_value_in(c2, @engine.EInstance::kind(ise, i))
      CanonicalRedRequired(ise, @engine.of_constr(b), nparams)
    }
    (_, Proj(p2, r, y)) if !p2.unfolded && is_structure_proj(env, p2) =>
      // The unfolding of a primitive projection is its unfolded form
      CanonicalRedRequired(ise, @engine.mk_proj(p2.unfold(), r, y), -1)
    (Rel(c1), Rel(c2)) if c1 == c2 => CompareArgs(ise, metas, @list.List([]))
    (Var(c1), Var(c2)) if c1 == c2 =>
      CompareArgs(ise, metas, implicits_for_rewrite_of(VarRef(c1)))
    _ => Different
  }
}

///|
/// [unif_FO_skip_impl env ise metas p c]
fn unif_FO_skip_impl(
  env : @kernel.Env,
  ise : @engine.EvarMap,
  metas : @pretyping.Meta,
  p : @kernel.Constr,
  c : @kernel.Constr,
) -> (@pretyping.Meta, @engine.EvarMap) raise {
  match (@engine.kind(ise, p), @engine.kind(ise, c)) {
    (Meta(i), _) if metas.meta_opt_fvalue(i) is None => {
      let (ise, metas) = @pretyping.Meta::meta_assign(
        i,
        (c, TypeNotProcessed),
        metas,
        ise,
      )
      (metas, ise)
    }
    (Meta(i), _) =>
      match metas.meta_opt_fvalue(i) {
        None => abort("Assert_failure: Ssrmatching.unif_FO_skip_impl")
        Some({ rebus: p, .. }) => unif_FO_skip_impl(env, ise, metas, p, c)
      }
    (Proj(p1, _, x), Proj(p2, _, y)) if same_proj(env, p1, p2) =>
      unif_FO_skip_impl3(
        env,
        ise,
        metas,
        @list.List([x]),
        @list.List([y]),
        @list.List([]),
      )
    (App(_) | Proj(_), App(_) | Proj(_)) if !@engine.is_meta(
        ise,
        @engine.decompose_app_e(ise, p).0,
      ) => {
      // A primitive projection [r.(p)] is the application of [p] to [r]
      let (hd1, args1) = @engine.decompose_app_e(ise, p)
      let (hd2, args2) = @engine.decompose_app_e(ise, c)
      match same_hd(env, ise, metas, hd1, hd2) {
        CanonicalRedRequired(ise, proj, narg) if args2.length() > narg => {
          pp(() => @lib.str("Red in ") + @printing.pr_econstr_env(env, ise, c))
          let c2 = {
            let metas : @pretyping.MetaHandler = {
              meta_value: i => {
                match metas.meta_opt_fvalue(i) {
                  Some(x) => Some(x.rebus)
                  None => None
                }
              },
            }
            @pretyping.stack_zip(
              ise,
              @pretyping.whd_betaiota_deltazeta_for_iota_state(
                @kernel.transparent_state_full,
                env,
                ise,
                metas~,
                (@kernel.mk_app(proj, args2), @pretyping.stack_empty()),
              ),
            )
          }
          pp(() => @lib.str("Red out ") + @printing.pr_econstr_env(env, ise, c2))
          if @engine.eq_constr_e(ise, c, c2) {
            failure_FO()
          } else {
            unif_FO_skip_impl(env, ise, metas, p, c2)
          }
        }
        CanonicalInfRequired => {
          pp(() => @lib.str("Skip"))
          (metas, ise)
        }
        CompareArgs(ise, metas, imp) => {
          pp(() => @lib.str("Rec"))
          unif_FO_skip_impl3(
            env,
            ise,
            metas,
            @list.List(args1),
            @list.List(args2),
            imp,
          )
        }
        _ => {
          pp(() => @lib.str("Fail"))
          failure_FO()
        }
      }
    }
    _ => {
      let kludge = v => {
        @engine.mk_lambda(
          @kernel.BinderAnnot::make(Anonymous, @engine.ERelevance::relevant()),
          @engine.mk_prop,
          v,
        )
      }
      @pretyping.w_unify(
        metas~,
        env,
        ise,
        CONV,
        flags=flags_FO(env),
        kludge(p),
        kludge(c),
      )
    }
  }
}

///|
/// [unif_FO_skip_impl3 env ise metas args1 args2 imp]
fn unif_FO_skip_impl3(
  env : @kernel.Env,
  ise : @engine.EvarMap,
  metas : @pretyping.Meta,
  args1 : @list.List[@kernel.Constr],
  args2 : @list.List[@kernel.Constr],
  imp : @list.List[@interp.ImplicitStatus],
) -> (@pretyping.Meta, @engine.EvarMap) raise {
  match (args1, args2, imp) {
    (More(a1, tail=args1), More(a2, tail=args2), More(Some(_), tail=imp)) => {
      pp(() => {
        @lib.str("skip impl ") +
        @printing.pr_econstr_env(env, ise, a1) +
        @lib.str(" = ") +
        @printing.pr_econstr_env(env, ise, a2)
      })
      unif_FO_skip_impl3(env, ise, metas, args1, args2, imp)
    }
    (More(a1, tail=args1), More(a2, tail=args2), More(None, tail=imp)) => {
      pp(() => {
        @lib.str("do ") +
        @printing.pr_econstr_env(env, ise, a1) +
        @lib.str(" = ") +
        @printing.pr_econstr_env(env, ise, a2)
      })
      let (metas, ise) = unif_FO_skip_impl(env, ise, metas, a1, a2)
      unif_FO_skip_impl3(env, ise, metas, args1, args2, imp)
    }
    (More(a1, tail=args1), More(a2, tail=args2), Empty) => {
      pp(() => {
        @lib.str("do ") +
        @printing.pr_econstr_env(env, ise, a1) +
        @lib.str(" = ") +
        @printing.pr_econstr_env(env, ise, a2)
      })
      let (metas, ise) = unif_FO_skip_impl(env, ise, metas, a1, a2)
      unif_FO_skip_impl3(env, ise, metas, args1, args2, @list.List([]))
    }
    (Empty, Empty, _) => {
      pp(() => @lib.str("good"))
      (metas, ise)
    }
    _ => {
      pp(() => @lib.str("bad"))
      failure_FO()
    }
  }
}

///|
/// [new_unif_FO env ise metas p c]
fn new_unif_FO(
  env : @kernel.Env,
  ise : @engine.EvarMap,
  metas : @pretyping.Meta,
  p : @kernel.Constr,
  c : @kernel.Constr,
) -> Unit raise {
  pp(() => {
    @lib.str("NEW FO ") +
    @printing.pr_econstr_env(env, ise, p) +
    @lib.str(" = ") +
    @printing.pr_econstr_env(env, ise, c)
  })
  let _ = unif_FO_skip_impl(env, ise, metas, p, c)
}

///|
/// [unif_FO env ise metas p c]
fn unif_FO(
  env : @kernel.Env,
  ise : @engine.EvarMap,
  metas : @pretyping.Meta,
  p : @kernel.Constr,
  c : @kernel.Constr,
) -> Unit raise {
  if option_legacy_fo_unif() {
    legacy_unif_FO(env, ise, metas, p, c)
  } else {
    new_unif_FO(env, ise, metas, p, c)
  }
}

///|
/// [nf_open_term sigma0 ise c]: perform evar substitution in main term and
/// prune substitution. The returned evar map extends [sigma0] with the
/// evars of [ise] needed by the term, and carries the universe state of
/// [ise], which must extend the one of [sigma0].
fn nf_open_term(
  sigma0 : @engine.EvarMap,
  ise : @engine.EvarMap,
  c : @kernel.Constr,
) -> (Bool, @engine.EvarMap, @kernel.Constr) raise {
  let s2 = Ref(sigma0)
  fn nf(c2 : @kernel.Constr) -> @kernel.Constr raise {
    match @engine.kind(ise, c2) {
      Evar(k, a) => {
        let a2 = a.skip_map(nf)
        if !s2.val.mem(k) {
          s2.val = s2.val.add(
            k,
            @engine.nf_evar_info(ise, ise.find_undefined(k)),
          )
        }
        @engine.mk_evar((k, a2))
      }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(tv, c => @engine.kind(ise, c), _ => true, nf)
      _ => @engine.map_e(ise, nf, c2)
    }
  }

  let copy_def = (k : Int32, evi0 : @engine.EvarInfo, _ : Unit) => {
    let evi = ise.find(k)
    match @engine.evar_body(evi) {
      EvarDefined(c2) => {
        let c2 = nf(c2)
        s2.val = s2.val.define_(k, c2)
      }
      EvarEmpty => {
        let concl = @engine.evar_concl(evi)
        if !physical_equal(concl, @engine.evar_concl(evi0)) {
          // [Evd.downcast k (nf concl) !s']: OCaml reads [!s'] before
          // computing [nf concl]
          let s_old = s2.val
          let c3 = nf(concl)
          s2.val = s_old.downcast_(k, c3)
        }
      }
    }
  }
  let c2 = nf(c)
  let _ = sigma0.fold_undefined(copy_def, ())
  let changed = !physical_equal(sigma0, s2.val)
  (changed, s2.val.set_ustate(ise.ustate()), c2)
}

///|
/// [unif_end ?flags ?(solve_TC=true) env sigma0 ise0 pt ok]
fn unif_end(
  flags? : @pretyping.UnifyFlags,
  solve_TC~ : Bool = true,
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  ise0 : @engine.EvarMap,
  pt : @kernel.Constr,
  ok : (@engine.EvarMap) -> Bool raise,
) -> (Bool, @engine.EvarMap, @kernel.Constr) raise {
  let ise = @pretyping.solve_unif_constraints_with_heuristics(flags?, env, ise0)
  let tcs = ise.get_typeclass_evars()
  let (c, s, t) = nf_open_term(sigma0, ise, pt)
  let ise1 = s.create_evar_defs()
  let ise1 = ise1.set_typeclass_evars(tcs.filter(ev => ise1.is_undefined(ev)))
  let ise2 = if solve_TC {
    @pretyping.resolve_typeclasses(fail=true, env, ise1)
  } else {
    ise1
  }
  if !ok(ise) {
    raise NoProgress
  }
  if physical_equal(ise2, ise1) {
    (c, s, t)
  } else {
    // [ise2] is a refinement of [ise1], so its universe state extends [s]'s
    nf_open_term(sigma0, ise2, t)
  }
}

///|
/// [unify_HO_gen ?flags env sigma0 t1 t2]
fn unify_HO_gen(
  flags? : @pretyping.UnifyFlags,
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> @engine.EvarMap raise {
  let sigma = unif_HO(flags?, env, sigma0, t1, t2)
  let (_, sigma, _) = unif_end(flags?, solve_TC=false, env, sigma0, sigma, t2, _ => {
    true
  })
  sigma
}

///|
/// [iter_constr_LR sigma f c]: this is what the definition of iter_constr
/// should be...
fn iter_constr_LR(
  sigma : @engine.EvarMap,
  f : (@kernel.Constr) -> Unit raise,
  c : @kernel.Constr,
) -> Unit raise {
  match @engine.kind(sigma, c) {
    Evar(_, a) => a.skip_iter(f)
    Cast(cc, _, t) => {
      f(cc)
      f(t)
    }
    Prod(_, t, b) | Lambda(_, t, b) => {
      f(t)
      f(b)
    }
    LetIn(_, v, t, b) => {
      f(v)
      f(t)
      f(b)
    }
    App(cf, a) => {
      f(cf)
      a.each(f)
    }
    Case(_, _, pms, ret, iv, v, b) => {
      f(v)
      pms.each(f)
      f(ret.body)
      match iv {
        NoInvert => ()
        CaseInvert(indices) => indices.each(f)
      }
      b.each(br => f(br.body))
    }
    Fix({ decl: { types: t, bodies: b, .. }, .. })
    | CoFix({ decl: { types: t, bodies: b, .. }, .. }) =>
      for i in 0..<t.length() {
        f(t[i])
        f(b[i])
      }
    Proj(_, _, a) => f(a)
    Array(_, t, def, ty) => {
      t.each(f)
      f(def)
      f(ty)
    }
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_) => ()
  }
}
