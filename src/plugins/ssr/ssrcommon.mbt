// Port of plugins/ssr/ssrcommon.ml (+ ssrcommon.mli): the common
// infrastructure of the ssreflect tactics: bound assumptions and hints,
// glob_constr / constr_expr builders, term interpretation, internal
// (inaccessible) names, the abstraction of open terms over their evars
// ([abs_evars], [abs_cterm], [pf_interp_ty]), [saturate] and
// [refine_with], the generalisation and clear tactics, the intro
// tactics ([tclINTRO] & co.), [unprotecttac] and the per-goal state functor
// [MakeState].
//
// The port is split in three files: ssrcommon.mbt (hypotheses, hints,
// glob_constr builders, term interpretation, internal names, reduction
// helpers), _part2 (evar abstraction, ssreflect references, [pf_interp_ty],
// [saturate], [refine_with]) and _part3 (basic tactics and tacticals,
// generalisation, the "new code" tactics, [MakeState]).
//
// Deviations:
// - Names are the snake_case of the OCaml ones: [mkRHole] is [mk_r_hole],
//   [mkRltacVar] [mk_rltac_var], [mkRnat] [mk_rnat], [mkCHole]
//   [mk_c_hole], [isCHoles] [is_c_holes], [isCxHoles] [is_cx_holes],
//   [isAppInd] [is_app_ind], [mkSsrRef] [mk_ssr_ref], [mkSsrRRef]
//   [mk_ssr_r_ref], [mkSsrConst] [mk_ssr_const], [mkProt] [mk_prot],
//   [mkEtaApp] [mk_eta_app], [mkRefl] [mk_refl], [tclMULT] [tcl_mult],
//   [tclINTRO] [tcl_intro], [tclINTRO_ID] [tcl_intro_id], [tclINTRO_ANON]
//   [tcl_intro_anon], [tclRENAME_HD_PROD] [tcl_rename_hd_prod], [tcl0G]
//   [tcl0g], [tclFIRSTa] [tcl_firsta], [tclFIRSTi] [tcl_firsti],
//   [tacTYPEOF] [tac_typeof], [tacCONSTR_NAME] [tac_constr_name],
//   [tacMKPROD] [tac_mkprod], [tacINTERP_CPATTERN] [tac_interp_cpattern],
//   [tacUNIFY] [tac_unify], [tacIS_INJECTION_CASE]
//   [tac_is_injection_case], [tclWITHTOP] [tcl_withtop],
//   [tacMK_SSR_CONST] [tac_mk_ssr_const],
//   [tclINTERP_AST_CLOSURE_TERM_AS_CONSTR]
//   [tcl_interp_ast_closure_term_as_constr]; the type [name_hint] is
//   [NameHint] and [intro_id] is [IntroId] (constructors [Anon], [Id],
//   [Seed]). Private helpers are prefixed with [ssrc_].
// - Optional arguments are MoonBit optional arguments placed last
//   ([abs_evars(env, sigma0, (sigma, c), rigid?)], [saturate(env, sigma, c,
//   m, beta?, bi_types?, ty?)], [tac_mkprod(c, cl, name?)],
//   [rewritetac(dir, c, under?)], [refine_with(oc, first_goes_last?,
//   beta?, with_evars?)], [abs_ssrterm(..., resolve_typeclasses?)],
//   [pf_interp_ty(..., resolve_typeclasses?)], [introid(name, orig?)],
//   [tcl_intro_anon(seed?)], [tac_constr_name(c, name?)],
//   [tac_is_injection_case(t, ty?)]). [resolve_typeclasses]'s labelled
//   argument [~where] is [where_~]; [tcl0g]'s [~default] is [default~].
// - Types: [Context.Named.pt] is [@kernel.NamedContext];
//   [Reductionops.reduction_function] is the alias [ReductionFunction];
//   [Tacarg.tacvalue] is [@ltac.TacValue]; [Evar.t] is [Int].
// - The polymorphic values [nullhint] and [nohint] are functions of no
//   argument; [mkSsrRRef]'s polymorphic [None] is a generic result.
// - [tclINTRO]'s continuation [~conclusion:(fun ~orig_name ~new_name ->
//   ...)] takes its two arguments positionally (orig_name, new_name).
// - [MakeState(S)] is the struct [MakeState[S]] built by
//   [make_state(StateType[S])] (which declares the [StateStore] field
//   named [S.name], like the functor application); its functions are
//   methods ([st.tcl_get(k)], [st.tcl_get1(k)], [st.tcl_set(s)],
//   [st.tac_update(upd)], [st.get(gl)]). [Proofview_monad.StateStore] is
//   the engine's [Store] (its fields are [@engine.store_field]s).
// - Identifiers are strings: [Id.of_string] / [Id.of_string_soft] are the
//   identity and [Id.print] is [Pp.str]. The internal-name machinery
//   ([is_dll], [is_tagged], [same_prefix], [skip_digits], [max_suffix],
//   [mk_anon_id], [nb_evar_deps], ...) works, as upstream, on the UTF-8
//   bytes of the strings (OCaml strings are byte strings); out-of-bounds
//   byte accesses abort (they are unreachable for the names built here,
//   which all end with the 3-byte '‗'), except [has_wildcard_tag]'s
//   [String.sub], which raises [@clib.InvalidArgument("String.sub /
//   Bytes.sub")] on the names shorter than its suffix that pass its
//   (upstream) length test, e.g. [mk_anon_id "the_" ...]: internal-name
//   predicates may therefore raise, and so do [is_internal_name] and
//   [mk_anon_id]. [nb_evar_deps]'s [int_of_string]
//   returns 0 for a digit string that overflows a 32-bit [Int] (OCaml:
//   63 bits).
// - Errors: [Not_found] is [@clib.NotFound] (handlers look through
//   [@lib.LocatedError]); [invalid_arg] is [@clib.InvalidArgument];
//   [CList.firstn] raises [Failure("firstn")] and [List.hd] [Failure("hd")];
//   [assert false] aborts; [CErrors.anomaly] is [@lib.anomaly].
//   [Logic_monad.TacticFailure e] caught in [call_on_evar] re-raises [e]
//   with the location of the failure. The exception value
//   [dependent_apply_error] is a function building the error.
//   [abs_cterm]'s [eva.(j)] for a negative [j] (a free [Rel] beyond the
//   abstracted evars) raises [@clib.InvalidArgument("index out of
//   bounds")] as OCaml's array access does.
// - OCaml's right-to-left evaluation is kept where an error can observe it:
//   [mkRnat] builds the argument before looking up "num.nat.S", [mkProt]
//   destructures the domain of [protect_term]'s type before computing the
//   sort of [t].
// - [Environ.QGlobRef.equal] is [==] on global references (the canonical
//   names; see PORTING.md, Names).
// - The module-level effects: [let _ = add_internal_name ...] (three of
//   them) are the functions [init_ssrcommon_1] .. [init_ssrcommon_3], and
//   [top_id] (which registers an internal name) is a registering top-level
//   [let]; both are run from init_order.mbt. [internal_names] and
//   [ssrautoprop_tac] are top-level references.

///|
/// [errorstrm x] (= [CErrors.user_err x])
pub fn[T] errorstrm(x : @lib.Pp) -> T raise {
  @lib.user_err(x)
}

///|
/// [allocc]: the "all occurrences" switch [Some (false, [])].
pub let allocc : SsrOcc = Some((false, @list.List([])))

// Bound assumption argument
//
// The Ltac API does have a type for assumptions but it is level-dependent
// and therefore impractical to use for complex arguments, so we substitute
// our own to have a uniform representation. Also, we refuse to intern
// idents that match global/section constants, since this would lead to
// fragile Ltac scripts.

///|
/// [hyp_id (SsrHyp (_, id))]
pub fn hyp_id(h : SsrHyp) -> String {
  let SsrHyp((_, id)) = h
  id
}

///|
/// [hyp_err ?loc msg id]
pub fn[T] hyp_err(loc? : @lib.Loc, msg : String, id : String) -> T raise {
  @lib.user_err(loc?, @lib.str(msg) + @lib.str(id))
}

///|
/// [not_section_id id]
pub fn not_section_id(id : String) -> Bool {
  !@engine.is_section_variable(@library.Global::env(), id)
}

///|
/// [hyps_ids] (= [List.map hyp_id])
pub fn hyps_ids(hyps : SsrHyps) -> @list.List[String] {
  hyps.map(hyp_id)
}

///|
/// [check_hyps_uniq ids hyps]: fails on the first duplicate assumption.
pub fn check_hyps_uniq(ids : @list.List[String], hyps : SsrHyps) -> Unit raise {
  match hyps {
    More(SsrHyp((loc, id)), ..) if ids.contains(id) =>
      hyp_err(loc?, "Duplicate assumption ", id)
    More(SsrHyp((_, id)), tail=hyps) => check_hyps_uniq(ids.prepend(id), hyps)
    Empty => ()
  }
}

///|
/// [pf_check_hyps_uniq ids hyps]
fn ssrc_pf_check_hyps_uniq(
  ids : @list.List[String],
  hyps : SsrHyps,
) -> @engine.Tactic[Unit] {
  match hyps {
    More(SsrHyp((loc, id)), ..) if ids.contains(id) =>
      @tactics.tcl_zeromsg(
        loc?,
        @lib.str("Duplicate assumption ") + @lib.str(id),
      )
    More(SsrHyp((_, id)), tail=hyps) =>
      ssrc_pf_check_hyps_uniq(ids.prepend(id), hyps)
    Empty => @engine.tcl_unit(())
  }
}

///|
/// [Context.Named.lookup id hyps], [None] for [Not_found].
fn ssrc_named_lookup(
  id : String,
  hyps : @kernel.NamedContext,
) -> @kernel.NamedDecl? {
  hyps.find(d => d.id() == id)
}

///|
/// [check_hyp_exists hyps (SsrHyp (_, id))]
pub fn check_hyp_exists(hyps : @kernel.NamedContext, h : SsrHyp) -> Unit raise {
  let SsrHyp((_, id)) = h
  match ssrc_named_lookup(id, hyps) {
    Some(_) => ()
    None => errorstrm(@lib.str("No assumption is named ") + @lib.str(id))
  }
}

///|
/// [test_hyp_exists hyps (SsrHyp (_, id))]
pub fn test_hyp_exists(hyps : @kernel.NamedContext, h : SsrHyp) -> Bool {
  let SsrHyp((_, id)) = h
  ssrc_named_lookup(id, hyps) is Some(_)
}

///|
/// [hoik f]: applies [f] to the hypothesis of a [Hyp] or an [Id].
pub fn[A] hoik(f : (SsrHyp) -> A raise?, h : SsrHypOrId) -> A raise? {
  match h {
    Hyp(x) => f(x)
    Id_(x) => f(x)
  }
}

///|
/// [hoi_id] (= [hoik hyp_id])
pub fn hoi_id(h : SsrHypOrId) -> String {
  hoik(hyp_id, h)
}

// Hints

///|
/// [mk_hint tac] (= [false, [Some tac]])
pub fn[A] mk_hint(tac : A) -> SsrHint[A] {
  (false, @list.List::singleton(Some(tac)))
}

///|
/// [mk_orhint tacs] (= [true, tacs])
pub fn[A] mk_orhint(tacs : A) -> (Bool, A) {
  (true, tacs)
}

///|
/// [nullhint] (= [true, []])
pub fn[A] nullhint() -> (Bool, @list.List[A]) {
  (true, @list.List([]))
}

///|
/// [nohint] (= [false, []])
pub fn[A] nohint() -> SsrHint[A] {
  (false, @list.List([]))
}

// Misc

///|
/// [anomaly s] (= [CErrors.anomaly (str s)])
pub fn[T] anomaly(s : String) -> T raise {
  @lib.anomaly(@lib.str(s))
}

///|
/// [array_fold_right_from n f v a]: folds [f] from the right over the
/// elements of [v] from index [n].
pub fn[A, B] array_fold_right_from(
  n : Int32,
  f : (A, B) -> B raise?,
  v : Array[A],
  a : B,
) -> B raise? {
  // [f v.(n) (fold (succ n))]: the fold of the tail is computed first, so
  // [f] is applied from the last element.
  let mut acc = a
  for i = v.length() - 1; i >= n; i = i - 1 {
    acc = f(v[i], acc)
  }
  acc
}

///|
/// [array_app_tl v l]: the tail of [v] prepended to [l].
pub fn[A] array_app_tl(v : Array[A], l : @list.List[A]) -> @list.List[A] raise {
  if v.length() == 0 {
    raise @clib.InvalidArgument("array_app_tl")
  }
  array_fold_right_from(1, (e, l) => l.prepend(e), v, l)
}

///|
/// [array_list_of_tl v]: the tail of [v] as a list.
pub fn[A] array_list_of_tl(v : Array[A]) -> @list.List[A] raise {
  if v.length() == 0 {
    raise @clib.InvalidArgument("array_list_of_tl")
  }
  array_fold_right_from(1, (e, l) => l.prepend(e), v, @list.List([]))
}

///|
/// [option_assert_get o msg]: an anomaly with [msg] on [None].
pub fn[A] option_assert_get(o : A?, msg : @lib.Pp) -> A raise {
  match o {
    None => @lib.anomaly(msg)
    Some(x) => x
  }
}

///|
/// [CList.firstn n l]
fn[A] ssrc_firstn(n : Int32, l : @list.List[A]) -> @list.List[A] raise {
  if n < 0 || l.length() < n {
    raise Failure("firstn")
  }
  l.take(n)
}

// Constructors for rawconstr

///|
/// [mkRHole]: an internal hole.
pub let mk_r_hole : @lib.DAst[@pretyping.GlobConstrR] = @lib.DAst::make(
  GHole(GInternalHole),
)

///|
/// [mkRHoles n]
pub fn mk_r_holes(n : Int32) -> @list.List[@lib.DAst[@pretyping.GlobConstrR]] {
  if n > 0 {
    mk_r_holes(n - 1).prepend(mk_r_hole)
  } else {
    @list.List([])
  }
}

///|
/// [isRHoles cl]
pub fn is_r_holes(cl : @list.List[@lib.DAst[@pretyping.GlobConstrR]]) -> Bool {
  match cl {
    Empty => true
    More(c, tail=l) =>
      match c.get() {
        GHole(_) => is_r_holes(l)
        _ => false
      }
  }
}

///|
/// [mkRApp f args]
pub fn mk_r_app(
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
/// [mkRVar id]
pub fn mk_r_var(id : String) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GRef(VarRef(id), None))
}

///|
/// [mkRltacVar id]
pub fn mk_rltac_var(id : String) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GVar(id))
}

///|
/// [mkRCast rc rt]
pub fn mk_r_cast(
  rc : @lib.DAst[@pretyping.GlobConstrR],
  rt : @lib.DAst[@pretyping.GlobConstrR],
) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GCast(rc, Some(DEFAULTcast), rt))
}

///|
/// [mkRType]
pub let mk_r_type : @lib.DAst[@pretyping.GlobConstrR] = @lib.DAst::make(
  GSort(@pretyping.glob_type_sort),
)

///|
/// [mkRProp]
pub let mk_r_prop : @lib.DAst[@pretyping.GlobConstrR] = @lib.DAst::make(
  GSort(@pretyping.glob_prop_sort),
)

///|
/// [mkRArrow rt1 rt2]
pub fn mk_r_arrow(
  rt1 : @lib.DAst[@pretyping.GlobConstrR],
  rt2 : @lib.DAst[@pretyping.GlobConstrR],
) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GProd(Anonymous, None, Explicit, rt1, rt2))
}

///|
/// [mkRConstruct c]
pub fn mk_r_construct(
  c : @kernel.Constructor,
) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GRef(ConstructRef(c), None))
}

///|
/// [mkRInd mind]
pub fn mk_r_ind(mind : @kernel.Inductive) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GRef(IndRef(mind), None))
}

///|
/// [mkRLambda n s t]
pub fn mk_r_lambda(
  n : @kernel.Name,
  s : @lib.DAst[@pretyping.GlobConstrR],
  t : @lib.DAst[@pretyping.GlobConstrR],
) -> @lib.DAst[@pretyping.GlobConstrR] {
  @lib.DAst::make(GLambda(n, None, Explicit, s, t))
}

///|
/// [mkRnat n]: the unary natural number [n] (as [S (S ... O)]).
pub fn mk_rnat(n : Int32) -> @lib.DAst[@pretyping.GlobConstrR] raise {
  if n <= 0 {
    @lib.DAst::make(GRef(@library.lib_ref("num.nat.O"), None))
  } else {
    // OCaml evaluates the argument list before the function.
    let arg = mk_rnat(n - 1)
    mk_r_app(
      @lib.DAst::make(GRef(@library.lib_ref("num.nat.S"), None)),
      @list.List::singleton(arg),
    )
  }
}

///|
/// [glob_constr ist genv]: interns the [constr_expr] of a glob term, the
/// Ltac variables of [ist] being bound.
fn ssrc_glob_constr(
  ist : @ltac.InterpSign,
  genv : @kernel.Env,
  c : @interp.GlobConstrAndExpr,
) -> @lib.DAst[@pretyping.GlobConstrR] raise {
  match c {
    (_, Some(ce)) => {
      let vars = ist.lfun.fold(init=@sorted_set.SortedSet::empty(), (accu, x, _) => {
        accu.insert(x)
      })
      let ltacvars = { ..@interp.empty_ltac_sign, ltac_vars: vars, }
      @interp.intern_gen(
        WithoutTypeConstraint,
        genv,
        @engine.EvarMap::from_env(genv),
        ce,
        ltacvars~,
      )
    }
    (rc, None) => rc
  }
}

///|
/// [intern_term ist env (_, c)]
pub fn intern_term(
  ist : @ltac.InterpSign,
  env : @kernel.Env,
  t : SsrTerm,
) -> @lib.DAst[@pretyping.GlobConstrR] raise {
  ssrc_glob_constr(ist, env, t.1)
}

// Estimate a bound on the number of arguments of a raw constr.
// This is not perfect, because the unifier may fail to
// typecheck the partial application, so we use a minimum of 5.
// Also, we don't handle delayed or iterated coercions to
// FUNCLASS, which is probably just as well since these can
// lead to infinite arities.

///|
/// [splay_open_constr env (sigma, c)]: the products of the type of [c].
pub fn splay_open_constr(
  env : @kernel.Env,
  oc : (@engine.EvarMap, @kernel.Constr),
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  let (sigma, c) = oc
  let t = @pretyping.get_type_of(env, sigma, c)
  @pretyping.whd_decompose_prod(env, sigma, t)
}

///|
/// [isAppInd env sigma c]: is [c] (in weak head normal form) an applied
/// inductive type?
pub fn is_app_ind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool raise {
  let c = @pretyping.clos_whd_flags(@kernel.red_all, env, sigma, c)
  let (c, _) = @engine.decompose_app_e(sigma, c)
  @engine.is_ind(sigma, c)
}

// Generic argument-based globbing/typing utilities

///|
/// [interp_refine env sigma ist ~concl rc]
pub fn interp_refine(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ist : @ltac.InterpSign,
  concl~ : @kernel.Constr,
  rc : @lib.DAst[@pretyping.GlobConstrR],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let constrvars = @ltac.extract_ltac_constr_values(ist, env)
  let vars = {
    ..@pretyping.empty_lvar,
    ltac_constrs: constrvars,
    ltac_genargs: ist.lfun,
  }
  let kind : @pretyping.TypingConstraint = OfType(concl)
  let flags : @pretyping.InferenceFlags = {
    use_coercions: true,
    use_typeclasses: UseTC,
    solve_unification_constraints: true,
    fail_evar: false,
    expand_evars: true,
    program_mode: false,
    poly: @engine.PolyFlags::default(),
    undeclared_evars_rr: false,
    unconstrained_sorts: false,
  }
  let (sigma, c) = @pretyping.understand_ltac(flags, env, sigma, vars, kind, rc)
  debug_ssr(() => {
    @lib.str("c@interp_refine=") + @printing.pr_econstr_env(env, sigma, c)
  })
  (sigma, c)
}

///|
/// [interp_open_constr env sigma ist gc]
pub fn interp_open_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ist : @ltac.InterpSign,
  gc : @interp.GlobConstrAndExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, (c, _)) = @ltac.interp_open_constr_with_bindings(
    ist,
    env,
    sigma,
    (gc, NoBindings),
  )
  (sigma, c)
}

///|
/// [interp_term env sigma ist (_, c)]
pub fn interp_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ist : @ltac.InterpSign,
  t : SsrTerm,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  interp_open_constr(env, sigma, ist, t.1)
}

///|
/// [interp_hyp ist env sigma (SsrHyp (loc, id))]: interprets an Ltac
/// variable; section hypotheses cannot be cleared.
pub fn interp_hyp(
  ist : Ist,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  h : SsrHyp,
) -> SsrHyp raise {
  let SsrHyp((loc, id)) = h
  let id_ = @ltac.interp_hyp(ist, env, sigma, @lib.CAst::make(id, loc?))
  if not_section_id(id_) {
    SsrHyp((loc, id_))
  } else {
    hyp_err(loc?, "Can't clear section hypothesis ", id_)
  }
}

///|
/// [interp_hyps ist env sigma ghyps]
pub fn interp_hyps(
  ist : Ist,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ghyps : SsrHyps,
) -> SsrHyps raise {
  let hyps = ghyps.map(h => interp_hyp(ist, env, sigma, h))
  check_hyps_uniq(@list.List([]), hyps)
  hyps
}

// Old terms

///|
/// [mk_term k c] (= [k, (mkRHole, Some c)])
pub fn mk_term(k : SsrTermKind, c : @interp.ConstrExpr) -> SsrTerm {
  (k, (mk_r_hole, Some(c)))
}

///|
/// [mk_lterm c] (= [mk_term NoFlag c])
pub fn mk_lterm(c : @interp.ConstrExpr) -> SsrTerm {
  mk_term(NoFlag, c)
}

// New terms

///|
/// [mk_ast_closure_term a t]
pub fn mk_ast_closure_term(
  a : AstAnnotation,
  t : @interp.ConstrExpr,
) -> AstClosureTerm {
  { annotation: a, body: t, interp_env: None, glob_env: None, }
}

///|
/// [glob_ast_closure_term ist t]: records the globalization context.
pub fn glob_ast_closure_term(
  ist : @interp.GlobSign,
  t : AstClosureTerm,
) -> AstClosureTerm {
  let ist = {
    ast_ltacvars: ist.ltacvars,
    ast_intern_sign: ist.intern_sign,
    ast_extra: ist.extra,
  }
  { ..t, glob_env: Some(ist), }
}

///|
/// [subst_ast_closure_term _s t] (= [t]: the substitution makes sense only
/// for glob constr)
pub fn subst_ast_closure_term(
  _s : @kernel.Substitution,
  t : AstClosureTerm,
) -> AstClosureTerm {
  t
}

///|
/// [interp_ast_closure_term ist env sigma t]: records the interpretation
/// context ([sigma] is only useful if we want to interp *now*, later we
/// have a potentially different gl.sigma).
pub fn interp_ast_closure_term(
  ist : @ltac.InterpSign,
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  t : AstClosureTerm,
) -> AstClosureTerm {
  { ..t, interp_env: Some(ist), }
}

///|
/// [ssrterm_of_ast_closure_term { body; annotation }]
pub fn ssrterm_of_ast_closure_term(t : AstClosureTerm) -> SsrTerm {
  let c : SsrTermKind = match t.annotation {
    AParens => InParens
    AAt => WithAt
    _ => NoFlag
  }
  mk_term(c, t.body)
}

///|
/// [ssrdgens_of_parsed_dgens]
pub fn ssrdgens_of_parsed_dgens(
  p : (@list.List[@list.List[(SsrDocc, @ssrmatching.Cpattern)]], SsrClear),
) -> SsrDgens {
  match p {
    (Empty, clr) => { dgens: @list.List([]), gens: @list.List([]), clr, }
    (More(gens, tail=Empty), clr) => { dgens: @list.List([]), gens, clr, }
    (More(dgens, tail=More(gens, tail=Empty)), clr) => { dgens, gens, clr, }
    _ => abort("Ssrcommon.ssrdgens_of_parsed_dgens: assert false")
  }
}

///|
/// [nbargs_open_constr env oc]
pub fn nbargs_open_constr(
  env : @kernel.Env,
  oc : (@engine.EvarMap, @kernel.Constr),
) -> Int32 raise {
  let (pl, _) = splay_open_constr(env, oc)
  pl.length()
}

///|
/// [pf_nbargs env sigma c]
pub fn pf_nbargs(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Int32 raise {
  nbargs_open_constr(env, (sigma, c))
}

// Internal names ------------------------------------------------------------

///|
/// [internal_names]: the predicates recognising internal names.
let internal_names : Ref[@list.List[(String) -> Bool raise]] = Ref(
  @list.List([]),
)

///|
/// [add_internal_name pt]
pub fn add_internal_name(pt : (String) -> Bool raise) -> Unit {
  internal_names.val = internal_names.val.prepend(pt)
}

///|
/// [is_internal_name s]
pub fn is_internal_name(s : String) -> Bool raise {
  internal_names.val.any(p => p(s))
}

///|
/// The UTF-8 bytes of [s] (OCaml strings are byte strings).
fn ssrc_bytes_of_string(s : String) -> Array[Byte] {
  let b : Array[Byte] = []
  for c in s {
    let k = c.to_int()
    if k < 0x80 {
      b.push(k.to_byte())
    } else if k < 0x800 {
      b.push((0xC0 | (k >> 6)).to_byte())
      b.push((0x80 | (k & 0x3F)).to_byte())
    } else if k < 0x10000 {
      b.push((0xE0 | (k >> 12)).to_byte())
      b.push((0x80 | ((k >> 6) & 0x3F)).to_byte())
      b.push((0x80 | (k & 0x3F)).to_byte())
    } else {
      b.push((0xF0 | (k >> 18)).to_byte())
      b.push((0x80 | ((k >> 12) & 0x3F)).to_byte())
      b.push((0x80 | ((k >> 6) & 0x3F)).to_byte())
      b.push((0x80 | (k & 0x3F)).to_byte())
    }
  }
  b
}

///|
/// The string of the UTF-8 bytes [b] (always well-formed here).
fn ssrc_string_of_bytes(b : Array[Byte]) -> String {
  let bytes = Bytes::from_array(b[:])
  let buf = StringBuilder()
  let mut i = 0
  while i < bytes.length() {
    let (size, code) = @clib.Unicode::next_utf8(bytes[:], i) catch {
      _ => abort("Ssrcommon: ill-formed UTF-8 name")
    }
    buf.write_char(code.unsafe_to_char())
    i = i + size
  }
  buf.to_string()
}

///|
/// [mk_internal_id s]: the internal identifier [‗s‗] (spaces replaced by
/// underscores), recorded as an internal name.
pub fn mk_internal_id(s : String) -> String {
  let s_ = "‗\{s}‗"
  let buf = StringBuilder()
  for c in s_ {
    buf.write_char(if c == ' ' { '_' } else { c })
  }
  let s_ = buf.to_string()
  add_internal_name(x => x == s_)
  s_
}

///|
/// [same_prefix s t n]: [s] and [t] agree on their first [n] bytes.
fn ssrc_same_prefix(s : Array[Byte], t : Array[Byte], n : Int32) -> Bool {
  for i = 0; i < n; i = i + 1 {
    if s[i] != t[i] {
      return false
    }
  }
  true
}

///|
/// [is_digit c]
fn ssrc_is_digit(c : Byte) -> Bool {
  c >= b'0' && c <= b'9'
}

///|
/// [skip_digits s i]: the position of the first non-digit of [s] from [i].
fn ssrc_skip_digits(s : Array[Byte], i : Int32) -> Int32 {
  let n = s.length()
  let mut i = i
  while i < n && ssrc_is_digit(s[i]) {
    i = i + 1
  }
  i
}

///|
/// [mk_tagged_id t i] (= [Printf.sprintf "%s%d‗" t i])
pub fn mk_tagged_id(t : String, i : Int32) -> String {
  "\{t}\{i}‗"
}

///|
/// [is_dll] on bytes.
fn ssrc_is_dll(s : Array[Byte], n : Int32) -> Bool {
  s[n] == b'\xE2' && s[n + 1] == b'\x80' && s[n + 2] == b'\x97'
}

///|
/// [is_dll s n]: is the byte at position [n] of [s] (in UTF-8) the start
/// of the double low line '‗'? Assumes [n] <= [String.length s - 3] (in
/// bytes).
pub fn is_dll(s : String, n : Int32) -> Bool {
  ssrc_is_dll(ssrc_bytes_of_string(s), n)
}

///|
/// [is_tagged] on bytes.
fn ssrc_is_tagged(t : Array[Byte], s : Array[Byte]) -> Bool {
  let n = s.length()
  let m = t.length()
  m < n - 3 &&
  ssrc_is_dll(s, n - 3) &&
  ssrc_same_prefix(s, t, m) &&
  ssrc_skip_digits(s, m) == n - 3
}

///|
/// [is_tagged t s]: is [s] of the form [t] followed by digits and '‗'?
pub fn is_tagged(t : String, s : String) -> Bool {
  ssrc_is_tagged(ssrc_bytes_of_string(t), ssrc_bytes_of_string(s))
}

///|
/// [evar_tag]
let ssrc_evar_tag : String = "‗evar_"

///|
/// [let _ = add_internal_name (is_tagged evar_tag)]
pub fn init_ssrcommon_1() -> Unit {
  add_internal_name(s => is_tagged(ssrc_evar_tag, s))
}

///|
/// [mk_evar_name n] (= [Name (mk_tagged_id evar_tag n)])
pub fn mk_evar_name(n : Int32) -> @kernel.Name {
  Name(mk_tagged_id(ssrc_evar_tag, n))
}

///|
/// [ssr_anon_hyp]
pub let ssr_anon_hyp : String = "Hyp"

///|
/// [wildcard_tag]
let ssrc_wildcard_tag : String = "‗the_"

///|
/// [wildcard_post]
let ssrc_wildcard_post : String = "_wildcard‗"

///|
/// [has_wildcard_tag s] (the length test is upstream's; [String.sub]
/// raises [Invalid_argument] when [s] is shorter than [wildcard_post])
fn ssrc_has_wildcard_tag(s : String) -> Bool raise {
  let s = ssrc_bytes_of_string(s)
  let t = ssrc_bytes_of_string(ssrc_wildcard_tag)
  let post = ssrc_bytes_of_string(ssrc_wildcard_post)
  let n = s.length()
  let m = t.length()
  let m_ = post.length()
  n < m + m_ + 2 &&
  ssrc_same_prefix(s, t, m) &&
  ssrc_sub_equal(s, n - m_, m_, post) &&
  ssrc_skip_digits(s, m) == n - m_ - 2
}

///|
/// [String.sub s i len = t] on bytes.
fn ssrc_sub_equal(
  s : Array[Byte],
  i : Int32,
  len : Int32,
  t : Array[Byte],
) -> Bool raise {
  if i < 0 || len < 0 || i > s.length() - len {
    raise @clib.InvalidArgument("String.sub / Bytes.sub")
  }
  len == t.length() && ssrc_same_prefix(s[i:i + len].to_owned(), t, len)
}

///|
/// [let _ = add_internal_name has_wildcard_tag]
pub fn init_ssrcommon_2() -> Unit {
  add_internal_name(s => ssrc_has_wildcard_tag(s))
}

///|
/// [discharged_tag]
let ssrc_discharged_tag : String = "‗discharged_"

///|
/// [mk_discharged_id id]
pub fn mk_discharged_id(id : String) -> String {
  "\{ssrc_discharged_tag}\{id}‗"
}

///|
/// [has_discharged_tag s]
pub fn has_discharged_tag(s : String) -> Bool {
  let t = ssrc_bytes_of_string(ssrc_discharged_tag)
  let s = ssrc_bytes_of_string(s)
  let m = t.length()
  let n = s.length()
  m < n - 3 && ssrc_is_dll(s, n - 3) && ssrc_same_prefix(s, t, m)
}

///|
/// [let _ = add_internal_name has_discharged_tag]
pub fn init_ssrcommon_3() -> Unit {
  add_internal_name(s => has_discharged_tag(s))
}

///|
/// [is_discharged_id id]
pub fn is_discharged_id(id : String) -> Bool {
  has_discharged_tag(id)
}

///|
/// [max_suffix m (t, j0) id]: the larger of the numbered names [t] (whose
/// numeral starts at [j0]) and [id] when [id] has the same prefix of
/// length [m] (on bytes).
fn ssrc_max_suffix(
  m : Int32,
  tj0 : (Array[Byte], Int32),
  id : String,
) -> (Array[Byte], Int32) {
  let (t, j0) = tj0
  let s = ssrc_bytes_of_string(id)
  let n = s.length() - 3
  let dn = t.length() - 3 - n
  let i0 = j0 - dn
  if !(i0 >= m && ssrc_is_dll(s, n) && ssrc_same_prefix(s, t, m)) {
    return tj0
  }
  fn le_s_t(i : Int32) -> Bool {
    let ds = s[i]
    let dt = t[i + dn]
    if ds == dt {
      i == n || le_s_t(i + 1)
    } else {
      dt < ds && ssrc_skip_digits(s, i) == n
    }
  }

  let mut i = m
  while i < i0 && s[i] == b'0' {
    i = i + 1
  }
  if (if i < i0 { ssrc_skip_digits(s, i) == n } else { le_s_t(i) }) {
    (s, i)
  } else {
    tj0
  }
}

///|
/// [mk_anon_id t gl_ids]: creates a fresh (w.r.t. [gl_ids] and internal
/// names) inaccessible name of the form [‗tXX‗].
pub fn mk_anon_id(t : String, gl_ids : @kernel.NamedContextVal) -> String raise {
  let gl_ids = gl_ids.env_named_ctx.map(d => d.id())
  let (m, si0, id0) = {
    let mut s = "‗\{t}‗"
    if is_internal_name(s) {
      s = "‗" + s
    }
    let sb = ssrc_bytes_of_string(s)
    let n = sb.length() - 3
    let mut i = n - 1
    let mut j = n
    while ssrc_is_digit(sb[i]) {
      if sb[i] != b'0' {
        j = i
      }
      i = i - 1
    }
    (i + 1, (sb, j), s)
  }
  if !gl_ids.contains(id0) {
    return id0
  }
  let (s, _) = gl_ids.fold(init=si0, (tj0, id) => ssrc_max_suffix(m, tj0, id))
  let s = s.copy()
  let n = s.length() - 3
  let mut i = n - 1
  while s[i] == b'9' {
    s[i] = b'0'
    i = i - 1
  }
  if i < m {
    s[n] = b'0'
    s[m] = b'1'
    s[n + 1] = b'\xE2'
    s[n + 2] = b'\x80'
    s.push(b'\x97')
  } else {
    s[i] = (s[i].to_int() + 1).to_byte()
  }
  ssrc_string_of_bytes(s)
}

///|
/// [convert_concl_no_check t]
pub fn convert_concl_no_check(t : @kernel.Constr) -> @engine.Tactic[Unit] {
  @tactics.convert_concl(cast=false, check=false, t, DEFAULTcast)
}

///|
/// [convert_concl ~check t]
pub fn convert_concl(check~ : Bool, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  @tactics.convert_concl(cast=false, check~, t, DEFAULTcast)
}

// Reduction that preserves the Prod/Let spine of the "in" tactical.

///|
/// [inc_safe n]
fn ssrc_inc_safe(n : Int32) -> Int32 {
  if n == 0 {
    n
  } else {
    n + 1
  }
}

///|
/// [safe_depth s c]
fn ssrc_safe_depth(s : @engine.EvarMap, c : @kernel.Constr) -> Int32 {
  match @engine.kind(s, c) {
    LetIn({ name: Name(x), .. }, _, _, c_) if is_discharged_id(x) =>
      ssrc_safe_depth(s, c_) + 1
    LetIn(_, _, _, c_) | Prod(_, _, c_) => ssrc_inc_safe(ssrc_safe_depth(s, c_))
    _ => 0
  }
}

///|
/// [Reductionops.reduction_function]
pub type ReductionFunction = (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @kernel.Constr raise

///|
/// [red_safe r e s c0]: reduces [c0] with [r], preserving the Prod/Let
/// spine of the "in" tactical.
pub fn red_safe(
  r : ReductionFunction,
  e : @kernel.Env,
  s : @engine.EvarMap,
  c0 : @kernel.Constr,
) -> @kernel.Constr raise {
  fn red_to(
    e : @kernel.Env,
    c : @kernel.Constr,
    n : Int32,
  ) -> @kernel.Constr raise {
    match @engine.kind(s, c) {
      Prod(x, t, c_) if n > 0 => {
        let t_ = r(e, s, t)
        let e_ = @engine.push_rel(LocalAssum(x, t_), e)
        @engine.mk_prod(x, t_, red_to(e_, c_, n - 1))
      }
      LetIn(x, b, t, c_) if n > 0 => {
        let t_ = r(e, s, t)
        let e_ = @engine.push_rel(LocalAssum(x, t_), e)
        // OCaml evaluates the tuple from the right.
        let body = red_to(e_, c_, n - 1)
        @engine.mk_letin(x, r(e, s, b), t_, body)
      }
      _ => r(e, s, c)
    }
  }

  red_to(e, c0, ssrc_safe_depth(s, c0))
}

///|
/// [is_id_constr sigma c]: is [c] the identity function [fun x => x]?
fn ssrc_is_id_constr(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(sigma, c) {
    Lambda(_, _, c) if @engine.is_rel(sigma, c) =>
      @engine.kind(sigma, c) is Rel(1)
    _ => false
  }
}

///|
/// [red_product_skip_id env sigma c]
pub fn red_product_skip_id(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, c) {
    App(hd, args) if args.length() == 1 && ssrc_is_id_constr(sigma, hd) =>
      args[0]
    _ =>
      match @pretyping.red_product(env, sigma, c) {
        Some(c) => c
        None => c
      }
  }
}

///|
/// [ssrevaltac ist gtac] (= [Tacinterp.tactic_of_value ist gtac])
pub fn ssrevaltac(
  ist : @ltac.InterpSign,
  gtac : @ltac.TacValue,
) -> @engine.Tactic[Unit] raise {
  @ltac.tactic_of_value(ist, gtac)
}
