// Port of tactics/equality.ml, first part (lines 1-760 of the OCaml file):
// options, rewriting tactics ([general_rewrite], [general_rewrite_clause],
// [general_multi_rewrite], [rewriteLR]/[rewriteRL]), the lookup of
// equality eliminators and the replacing tactics ([replace*]). The
// discrimination / injection tactics are in equality_part2.mbt, the
// substitution tactics in equality_part3.mbt.
//
// Deviations:
// * [dep_proof_flag], [freeze_evars_flag], [orientation] are [Bool];
//   [conditions] is [Conditions], [multi] is [Multi], [inj_flags] is
//   [InjFlags]. [?tac] arguments are [tac? : (Tactic[Unit], Conditions)];
//   [~where] of [general_rewrite] is [where_~] (reserved word).
// * The [Hook] [general_setoid_rewrite_clause] (set by rewrite.ml) is a
//   direct call to Rewrite's [general_s_rewrite]. The hooks Equality sets
//   in Tactics ([Tactics.general_rewrite_clause], [Tactics.subst_one]) are
//   direct calls from Tactics to [general_rewrite_clause] / [subst_one];
//   [Tactics.declare_intro_decomp_eq] is called in [fn init].
// * [Lazy.t] sets of new evars are memoised thunks. They cannot raise
//   (they are stored in the unification flags): an error of [clenv_type]
//   inside the thunk of [general_elim_clause] is an [abort] (non-raising
//   closure).
// * [exception MissingScheme] (not exported) is the private suberror
//   [EqMissingScheme] over [EqSchemeKind]; its printer is registered in
//   [fn init]. [Pp.fmt] messages are built with the same pieces ([@ ] is a
//   [spc ()]). Non-raising closure: that printer
//   ([CErrors.register_handler]) cannot raise, so a [Not_found] of
//   [Nametab.pr_global_env] in it aborts (OCaml's printer machinery prints
//   it as an error inside the exception printer).
// * [Sorts.raw_pr] is [@engine.pr_sort(@engine.raw_sort_printer, _)];
//   [Sorts.univ_of_sort] is [Sort::univ].
// * The [Not_found] of [lookup_eq_eliminator_tc] (from [Hints.searchtable_map]
//   or [Class_tactics.resolve_one_typeclass]) is [@library.NotFound].
// * [Environ.QGlobRef.equal] / [QConstruct.equal] are [==] (the canonical
//   equality).
// * [Constr.destConst] raises [@engine.DestKO] and [Globnames.destConstRef]
//   / [destIndRef] are [@library.dest_const_ref] / [dest_ind_ref] (which
//   raise a [Failure]): all are caught as noncritical errors, as upstream.

///|
/// [inj_flags]
pub(all) struct InjFlags {
  keep_proof_equalities : Bool // One may want it or not
  injection_pattern_l2r_order : Bool // Compatibility option: no reason not to want it
}

///|
fn eq_use_injection_pattern_l2r_order(flags : InjFlags?) -> Bool {
  match flags {
    None => true
    Some(flags) => flags.injection_pattern_l2r_order
  }
}

///|
/// Option "Structural Injection".
let eq_injection_in_context_getter : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Structural", "Injection"],
  value=false,
) catch {
  e =>
    abort(
      "Equality: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
fn eq_injection_in_context_flag() -> Bool {
  (eq_injection_in_context_getter.get)()
}

// Rewriting tactics ------------------------------------------------------------

///|
/// [conditions]
#derive(Eq, Debug)
pub(all) enum Conditions {
  Naive // Only try the first occurrence of the lemma (default)
  FirstSolved // Use the first match whose side-conditions are solved
  AllMatches // Rewrite all matches whose side-conditions are solved
}

// Warning : rewriting from left to right only works
// if there exists in the context a theorem named <eqname>_<suffsort>_r
// with type (A:<sort>)(x:A)(P:A->Prop)(P x)->(y:A)(eqname A y x)->(P y).
// If another equality myeq is introduced, then corresponding theorems
// myeq_ind_r, myeq_rec_r and myeq_rect_r have to be proven. See below.
// -- Eduardo (19/8/97)

///|
let eq_rewrite_core_unif_flags : @pretyping.CoreUnifyFlags = {
  modulo_conv_on_closed_terms: None,
  use_metas_eagerly_in_conv_on_closed_terms: true,
  use_evars_eagerly_in_conv_on_closed_terms: false,
  modulo_delta: @kernel.transparent_state_empty,
  modulo_delta_types: @kernel.transparent_state_empty,
  check_applied_meta_types: true,
  use_pattern_unification: true,
  use_meta_bound_pattern_unification: true,
  allowed_evars: @pretyping.AllowedEvars::all(),
  restrict_conv_on_strict_subterms: false,
  modulo_betaiota: false,
  modulo_eta: true,
}

///|
let eq_rewrite_unif_flags : @pretyping.UnificationFlags = {
  core_unify_flags: eq_rewrite_core_unif_flags,
  merge_unify_flags: eq_rewrite_core_unif_flags,
  subterm_unify_flags: eq_rewrite_core_unif_flags,
  // allow_K does not matter in practice because calls w_typed_unify
  allow_K_in_toplevel_higher_order_unification: false,
  resolve_evars: true,
}

///|
/// Memoised [Evar.Set.t Lazy.t].
fn eq_lazy_evars(
  f : () -> @sorted_set.SortedSet[Int32],
) -> () -> @sorted_set.SortedSet[Int32] {
  let cell : Ref[@sorted_set.SortedSet[Int32]?] = Ref(None)
  () => {
    match cell.val {
      Some(s) => s
      None => {
        let s = f()
        cell.val = Some(s)
        s
      }
    }
  }
}

///|
fn eq_freeze_initial_evars(
  sigma : @engine.EvarMap,
  flags : @pretyping.UnificationFlags,
  newevars : () -> @sorted_set.SortedSet[Int32],
) -> @pretyping.UnificationFlags {
  let initial = sigma.undefined_map()
  let allowed = (evk : Int32) => {
    if initial.contains(evk) {
      false
    } else {
      newevars().contains(evk)
    }
  }
  let allowed_evars = @pretyping.AllowedEvars::from_pred(allowed)
  {
    ..flags,
    core_unify_flags: { ..flags.core_unify_flags, allowed_evars, },
    merge_unify_flags: { ..flags.merge_unify_flags, allowed_evars, },
    subterm_unify_flags: { ..flags.subterm_unify_flags, allowed_evars, },
  }
}

///|
fn eq_make_flags(
  frzevars : Bool,
  sigma : @engine.EvarMap,
  flags : @pretyping.UnificationFlags,
  newevars : () -> @sorted_set.SortedSet[Int32],
) -> @pretyping.UnificationFlags {
  if frzevars {
    eq_freeze_initial_evars(sigma, flags, newevars)
  } else {
    flags
  }
}

///|
fn eq_side_tac(
  tac : @engine.Tactic[Unit],
  sidetac : @engine.Tactic[Unit]?,
) -> @engine.Tactic[Unit] {
  match sidetac {
    None => tac
    Some(sidetac) => tcl_thensfirstn(tac, [@engine.tcl_unit(())], sidetac)
  }
}

///|
fn eq_instantiate_lemma_all(
  env : @kernel.Env,
  flags : @pretyping.UnificationFlags,
  eqclause : @proofs.Clausenv,
  l2r : Bool,
  concl : @kernel.Constr,
) -> @list.List[(@pretyping.Meta, @engine.EvarMap)] raise {
  let (_, args) = @engine.decompose_app_e(
    @proofs.clenv_evd(eqclause),
    @proofs.clenv_type(eqclause),
  )
  let arglen = args.length()
  if arglen < 2 {
    @lib.user_err(@lib.str("The term provided is not an applied relation."))
  }
  let c1 = args[arglen - 2]
  let c2 = args[arglen - 1]
  let metas = @proofs.clenv_meta_list(eqclause)
  @pretyping.w_unify_to_subterm_all(
    metas~,
    flags~,
    env,
    @proofs.clenv_evd(eqclause),
    (if l2r { c1 } else { c2 }, concl),
  )
}

///|
let eq_rewrite_conv_closed_core_unif_flags : @pretyping.CoreUnifyFlags = {
  // We have this flag for historical reasons, it has e.g. the consequence
  // to rewrite "?x+2" in "y+(1+1)=0" or to rewrite "?x+?x" in "2+(1+1)=0"
  modulo_conv_on_closed_terms: Some(@kernel.transparent_state_full),
  use_metas_eagerly_in_conv_on_closed_terms: true,
  // Combined with modulo_conv_on_closed_terms, this flag allows since 8.2
  // to rewrite e.g. "?x+(2+?x)" in "1+(1+2)=0"
  use_evars_eagerly_in_conv_on_closed_terms: false,
  modulo_delta: @kernel.transparent_state_empty,
  modulo_delta_types: @kernel.transparent_state_full,
  check_applied_meta_types: true,
  // To rewrite "?n x y" in "y+x=0" when ?n is
  // a preexisting evar of the goal
  use_pattern_unification: true,
  use_meta_bound_pattern_unification: true,
  allowed_evars: @pretyping.AllowedEvars::all(),
  restrict_conv_on_strict_subterms: false,
  modulo_betaiota: false,
  modulo_eta: true,
}

///|
let eq_rewrite_conv_closed_unif_flags : @pretyping.UnificationFlags = {
  core_unify_flags: eq_rewrite_conv_closed_core_unif_flags,
  merge_unify_flags: eq_rewrite_conv_closed_core_unif_flags,
  subterm_unify_flags: eq_rewrite_conv_closed_core_unif_flags,
  allow_K_in_toplevel_higher_order_unification: false,
  resolve_evars: false,
}

///|
let eq_rewrite_keyed_core_unif_flags : @pretyping.CoreUnifyFlags = {
  // We have this flag for historical reasons, it has e.g. the consequence
  // to rewrite "?x+2" in "y+(1+1)=0" or to rewrite "?x+?x" in "2+(1+1)=0"
  modulo_conv_on_closed_terms: Some(@kernel.transparent_state_full),
  use_metas_eagerly_in_conv_on_closed_terms: true,
  // Combined with modulo_conv_on_closed_terms, this flag allows since 8.2
  // to rewrite e.g. "?x+(2+?x)" in "1+(1+2)=0"
  use_evars_eagerly_in_conv_on_closed_terms: false,
  modulo_delta: @kernel.transparent_state_full,
  modulo_delta_types: @kernel.transparent_state_full,
  check_applied_meta_types: true,
  // To rewrite "?n x y" in "y+x=0" when ?n is
  // a preexisting evar of the goal
  use_pattern_unification: true,
  use_meta_bound_pattern_unification: true,
  allowed_evars: @pretyping.AllowedEvars::all(),
  restrict_conv_on_strict_subterms: false,
  modulo_betaiota: true,
  modulo_eta: true,
}

///|
let eq_rewrite_keyed_unif_flags : @pretyping.UnificationFlags = {
  core_unify_flags: eq_rewrite_keyed_core_unif_flags,
  merge_unify_flags: eq_rewrite_keyed_core_unif_flags,
  subterm_unify_flags: eq_rewrite_keyed_core_unif_flags,
  allow_K_in_toplevel_higher_order_unification: false,
  resolve_evars: false,
}

///|
let eq_rewrite_db : String = "rewrite_instances"

///|
/// [tclNOTSAMEGOAL tac]
fn eq_tcl_notsamegoal(tac : @engine.Tactic[Unit]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let ev = gl.goal()
    @engine.tcl_bind(tac, _ => {
      @engine.tcl_bind(@engine.Goal::goals(), gls => {
        let check = (accu : Bool, gl2 : @engine.Tactic[@engine.Goal]) => {
          @engine.tcl_bind(gl2, gl2 => {
            let accu = accu ||
              @engine.Progress::goal_equal(
                evd=sigma,
                extended_evd=gl2.sigma(),
                ev,
                gl2.goal(),
              )
            @engine.tcl_unit(accu)
          })
        }
        @engine.tcl_bind(@engine.tac_list_fold_left(check, false, gls), has_same => {
          if has_same {
            tcl_zeromsg(
              @lib.str(
                "Tactic generated a subgoal identical to the original goal.",
              ),
            )
          } else {
            @engine.tcl_unit(())
          }
        })
      })
    })
  })
}

///|
fn eq_elim_wrapper(
  cls : String?,
  rwtac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  @engine.tcl_orelse(
    match cls {
      // was tclWEAK_PROGRESS which only fails for tactics generating one
      // subgoal and did not fail for useless conditional rewritings
      // generating an extra condition
      None => eq_tcl_notsamegoal(rwtac)
      Some(_) => rwtac
    },
    e => {
      match @lib.Loc::strip(e) {
        @pretyping.PretypeError(env, evd, NoOccurrenceFound(c1, _)) => {
          // [tclZERO ~info]: the location of the original error is kept
          let e1 = @pretyping.PretypeError(env, evd, NoOccurrenceFound(c1, cls))
          @engine.tcl_zero(
            match @lib.Loc::get_loc(e) {
              Some(loc) => @lib.Loc::add_loc(e1, loc)
              None => e1
            },
          )
        }
        _ => @engine.tcl_zero(e)
      }
    },
  )
}

///|
fn eq_general_elim_clause(
  with_evars : Bool,
  frzevars : Bool,
  tac : (@engine.Tactic[Unit], Conditions)?,
  cls : String?,
  c : @kernel.Constr,
  t : (@kernel.RelContext, @kernel.Constr, @list.List[@kernel.Constr]),
  l : @proofs.Bindings[@kernel.Constr],
  l2r : Bool,
  elim : @kernel.Constr,
  indargs : EqualityPositionOnElim,
) -> @engine.Tactic[Unit] {
  let (ctx, eqn, args) = t
  // Ad hoc asymmetric general_elim_clause
  let general_elim_clause0 = (rew : @proofs.Clausenv) => {
    let rewrite_elim = @engine.Goal::enter(gl => {
      let sigma = gl.sigma()
      let flags = if @pretyping.is_keyed_unification() {
        eq_rewrite_keyed_unif_flags
      } else {
        eq_rewrite_conv_closed_unif_flags
      }
      // We take evars of the type: this may include old evars! For excluding
      // all old evars, including the ones occurring in the rewriting lemma,
      // we would have to take the clenv_value
      // kept: non-raising closure type (the lazy evar set is stored in the
      // unification flags)
      let newevars = eq_lazy_evars(() => {
        @engine.undefined_evars_of_term(
          sigma,
          @proofs.clenv_type(rew) catch {
            e =>
              abort(
                "Equality.general_elim_clause: " +
                @lib.string_of_ppcmds(@lib.CErrors::print(e)),
              )
          },
        )
      })
      let flags = eq_make_flags(frzevars, sigma, flags, newevars)
      let metas = @proofs.clenv_meta_list(rew)
      let submetas = (@proofs.clenv_arguments(rew), metas)
      general_elim_clause(
        with_evars,
        flags,
        cls,
        (submetas, c, @proofs.clenv_type(rew)),
        elim,
        indargs,
      )
    })
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(@proofs.clenv_evd(rew)),
      eq_elim_wrapper(cls, rewrite_elim),
    )
  }
  let (strat, tac) : (Conditions, @engine.Tactic[Unit]?) = match tac {
    None => (Naive, None)
    Some((tac, Naive)) => (Naive, Some(tac))
    Some((tac, FirstSolved)) => (FirstSolved, Some(tcl_complete(tac)))
    Some((tac, AllMatches)) => (AllMatches, Some(tcl_complete(tac)))
  }
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let typ = match cls {
      None => concl
      Some(id) => @proofs.pf_get_hyp_typ(id, gl)
    }
    let ty = @engine.it_mk_prod_or_letin_e(@engine.applist(eqn, args), ctx)
    let eqclause = @proofs.make_clenv_binding(env, sigma, (c, ty), l)
    let try_clause = (x : (@pretyping.Meta, @engine.EvarMap)) => {
      let (metas, evd1) = x
      let clenv = @proofs.update_clenv_evd(eqclause, evd1, metas)
      let clenv = @proofs.clenv_pose_dependent_evars(with_evars=true, clenv)
      eq_side_tac(general_elim_clause0(clenv), tac)
    }
    match strat {
      Naive => eq_side_tac(general_elim_clause0(eqclause), tac)
      FirstSolved => {
        let flags = eq_make_flags(frzevars, sigma, eq_rewrite_unif_flags, () => {
          @sorted_set.SortedSet::empty()
        })
        let cs = eq_instantiate_lemma_all(env, flags, eqclause, l2r, typ)
        tcl_first(cs.map(try_clause))
      }
      AllMatches => {
        let flags = eq_make_flags(frzevars, sigma, eq_rewrite_unif_flags, () => {
          @sorted_set.SortedSet::empty()
        })
        let cs = eq_instantiate_lemma_all(env, flags, eqclause, l2r, typ)
        tcl_map(x => tcl_try(try_clause(x)), cs)
      }
    }
  })
}

// The next function decides in particular whether to try a regular
// rewrite or a generalized rewrite.
// Approach is to break everything, if [eq] appears in head position
// then regular rewrite else try general rewrite.
// If occurrences are set, use general rewrite.

///|
/// [general_setoid_rewrite_clause]: the hook set by rewrite.ml upstream,
/// here a direct call to Rewrite's [general_s_rewrite].
fn eq_general_setoid_rewrite_clause(
  cls : String?,
  l2r : Bool,
  occs : @pretyping.Occurrences,
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
  new_goals~ : @list.List[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  general_s_rewrite(cls, l2r, occs, cb, new_goals~)
}

///|
/// [scheme_name] returns the generic elimination principle to be used,
/// depending on dep(endency), in conclusion or not and left-to-right.
fn eq_scheme_name(
  dep : Bool,
  lft2rgt : Bool,
  inccl : Bool,
) -> SchemeKind[Individual] {
  match (dep, lft2rgt, inccl) {
    // Non dependent case
    (false, true, true) => rew_l2r_scheme_kind
    (false, true, false) => rew_r2l_scheme_kind
    (false, false, false) => rew_l2r_scheme_kind
    (false, false, true) => rew_r2l_scheme_kind
    // Dependent case
    (true, true, true) => rew_l2r_dep_scheme_kind
    (true, true, false) => rew_l2r_forward_dep_scheme_kind
    (true, false, true) => rew_r2l_dep_scheme_kind
    (true, false, false) => rew_r2l_forward_dep_scheme_kind
  }
}

///|
fn eq_lib_ref_opt_pos(
  name : String,
  pos : EqualityPositionOnElim,
) -> (@kernel.GlobRef, EqualityPositionOnElim)? {
  match @library.lib_ref_opt(name) {
    None => None
    Some(x) => Some((x, pos))
  }
}

///|
/// [eq_scheme_pattern] returns the elimination principle to be used,
/// depending on dep(endency), in conclusion or not and left-to-right.
/// This could be handled by has_J_ref as well, but is more efficient as it
/// bypasses the typeclass search.
fn eq_eq_scheme_pattern(
  dep : Bool,
  lft2rgt : Bool,
  inccl : Bool,
  target : @kernel.Quality,
  is_set : Bool,
) -> String? {
  match (dep, lft2rgt, inccl, target, is_set) {
    // Non dependent case
    (false, true, true, QConstant(QType), false) => Some("rect_r")
    (false, true, true, QConstant(QType), true) => Some("rec_r")
    (false, true, true, QConstant(QProp), _) => Some("ind_r")
    (false, true, true, QConstant(QSProp), _) => Some("sind_r")
    (false, true, false, QConstant(QType), false) => Some("rect")
    (false, true, false, QConstant(QType), true) => Some("rec")
    (false, true, false, QConstant(QProp), _) => Some("ind")
    (false, true, false, QConstant(QSProp), _) => Some("sind")
    (false, false, false, QConstant(QType), false) => Some("rect_r")
    (false, false, false, QConstant(QType), true) => Some("rec_r")
    (false, false, false, QConstant(QProp), _) => Some("ind_r")
    (false, false, false, QConstant(QSProp), _) => Some("sind_r")
    (false, false, true, QConstant(QProp), _) => Some("ind")
    (false, false, true, QConstant(QSProp), _) => Some("sind")
    (false, false, true, QConstant(QType), false) => Some("rect")
    (false, false, true, QConstant(QType), true) => Some("rec")
    // Dependent case
    (true, true, true, QConstant(QType), _) => Some("rect_r_dep")
    (true, true, true, QConstant(QProp), _) => Some("ind_r_dep")
    (true, false, true, QConstant(QType), _) => Some("rect_dep")
    (true, false, true, QConstant(QProp), _) => Some("ind_dep")
    _ => None
  }
}

///|
fn eq_eq_scheme_name(
  name : String,
  dep : Bool,
  lft2rgt : Bool,
  inccl : Bool,
  target : @kernel.Quality,
  is_set : Bool,
) -> (@kernel.GlobRef, EqualityPositionOnElim)? {
  match eq_eq_scheme_pattern(dep, lft2rgt, inccl, target, is_set) {
    None => None
    Some(recursor) =>
      eq_lib_ref_opt_pos("core." + name + "." + recursor, AtPosition(5))
  }
}

///|
/// [has_J_ref] returns the name of the class to be used, depending on
/// dep(endency), in conclusion or not and left-to-right. The integer
/// encodes the position of the equality argument in the elimination
/// principle, starting from 0.
fn eq_has_J_ref(
  dep : Bool,
  lft2rgt : Bool,
  inccl : Bool,
) -> (@kernel.GlobRef, EqualityPositionOnElim) raise {
  match (dep, lft2rgt, inccl) {
    // Non dependent case
    (false, true, true) =>
      (@library.lib_ref("core.Has_Leibniz_r"), AtPosition(5))
    (false, true, false) =>
      (@library.lib_ref("core.Has_Leibniz"), AtPosition(5))
    (false, false, false) =>
      (@library.lib_ref("core.Has_Leibniz_r"), AtPosition(5))
    (false, false, true) =>
      (@library.lib_ref("core.Has_Leibniz"), AtPosition(5))
    // Dependent case
    (true, true, true) => (@library.lib_ref("core.Has_J_r"), AtPosition(5))
    (true, true, false) =>
      (@library.lib_ref("core.Has_J_r_forward"), AtPosition(4))
    (true, false, true) => (@library.lib_ref("core.Has_J"), AtPosition(5))
    (true, false, false) =>
      (@library.lib_ref("core.Has_J_forward"), AtPosition(4))
  }
}

///|
fn eq_level_init(
  l : @list.List[@kernel.Universe],
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @list.List[@kernel.Level]) raise {
  match l {
    Empty => (sigma, @list.List([]))
    More(_, tail=ls) => {
      let (sigma, new_level) = sigma.new_univ_level_variable(
        @engine.univ_flexible,
      )
      let (sigma, r) = eq_level_init(ls, sigma)
      (sigma, r.prepend(new_level))
    }
  }
}

///|
fn eq_lookup_eq_eliminator(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eq : @kernel.Constr,
  het_eq : Bool,
  dep~ : Bool,
  inccl~ : Bool,
  l2r~ : Bool,
  e_sort~ : @kernel.Sort,
  c_sort~ : @kernel.Sort,
  p_sort~ : @kernel.Sort,
) -> (@engine.EvarMap, (@kernel.Constr, EqualityPositionOnElim)) raise {
  let (has_elim_ref, indarg) = eq_has_J_ref(dep, l2r, inccl)
  let has_refl_ref = @library.lib_ref("core.Has_refl")
  let c_quality = @engine.ESorts::quality(sigma, c_sort)
  let e_quality = @engine.ESorts::quality(sigma, e_sort)
  let p_quality = @engine.ESorts::quality(sigma, p_sort)
  let qs = [c_quality, e_quality, p_quality]
  let c_level = @engine.ESorts::kind(sigma, c_sort).univ()
  let e_level = @engine.ESorts::kind(sigma, e_sort).univ()
  let p_level = @engine.ESorts::kind(sigma, p_sort).univ()
  let (sigma, univs) = eq_level_init(
    @list.List([c_level, e_level, p_level]),
    sigma,
  )
  let univs = univs.to_array()
  let names = @engine.EInstance::make({ quals: qs, univs, })
  // eta-expansion for equality fun A => eq A
  let eta_expand = (name : String, typ : @kernel.Constr, f : @kernel.Constr) => {
    let body = @kernel.mk_app(@kernel.lift(1, f), [@engine.mk_rel(1)])
    @engine.mk_lambda(@engine.name_r(name), typ, body)
  }
  // Special eta-expansion for heterogeneous equality fun A x => JMeq A x A
  let eta_expand_het_eq = (
    name : String,
    namevar : String,
    typ : @kernel.Constr,
    f : @kernel.Constr,
  ) => {
    let body = @kernel.mk_app(@kernel.lift(2, f), [@engine.mk_rel(2)])
    let body = @kernel.mk_app(body, [@engine.mk_rel(1)])
    let body = @kernel.mk_app(body, [@engine.mk_rel(2)])
    let body = @engine.mk_lambda(
      @engine.name_r(namevar),
      @engine.mk_rel(1),
      body,
    )
    @engine.mk_lambda(@engine.name_r(name), typ, body)
  }
  // This patch is to handle template poly equality with carrier in Prop,
  // because of cumulativity of Prop into Type
  let c_type = @engine.mk_sort(
    @engine.ESorts::make(
      @kernel.Sort::make(c_quality, @kernel.Universe::make(univs[0])),
    ),
  )
  let eq = if het_eq {
    eta_expand_het_eq("A", "x", c_type, eq)
  } else {
    eta_expand("A", c_type, eq)
  }
  let (sigma, has_J_class) = sigma.fresh_global(names~, env, has_elim_ref)
  if dep {
    let has_refl_names = @engine.EInstance::make({
      quals: [qs[0], qs[1]],
      univs: [univs[0], univs[1]],
    })
    let (sigma, has_refl_class) = sigma.fresh_global(
      names=has_refl_names,
      env,
      has_refl_ref,
    )
    let (sigma, apprefl) = @pretyping.checked_appvect(
      env,
      sigma,
      has_refl_class,
      [eq],
    )
    let (sigma, has_refl) = @engine.new_evar(
      typeclass_candidate=true,
      env,
      sigma,
      apprefl,
    )
    let (sigma, app) = @pretyping.checked_appvect(env, sigma, has_J_class, [
      eq, has_refl,
    ])
    (sigma, (app, indarg))
  } else {
    let (sigma, app) = @pretyping.checked_appvect(env, sigma, has_J_class, [eq])
    (sigma, (app, indarg))
  }
}

///|
fn eq_lookup_eq_eliminator_tc(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eq : @kernel.Constr,
  het_eq : Bool,
  dep~ : Bool,
  inccl~ : Bool,
  l2r~ : Bool,
  c_sort~ : @kernel.Sort,
  e_sort~ : @kernel.Sort,
  p_sort~ : @kernel.Sort,
) -> ((@engine.EvarMap, @kernel.Constr), EqualityPositionOnElim) raise {
  let (sigma, (query, indarg)) = eq_lookup_eq_eliminator(
    env,
    sigma,
    eq,
    het_eq,
    dep~,
    inccl~,
    l2r~,
    c_sort~,
    e_sort~,
    p_sort~,
  )
  let db = searchtable_map(eq_rewrite_db)
  let (sigma, c) = resolve_one_typeclass(db~, env, sigma, query)
  let (hd, _) = @engine.decompose_app_e(sigma, c)
  let c_name = match @engine.to_constr(sigma, hd) {
    Const(kn, _) => kn
    _ => raise @engine.DestKO
  }
  let c = @pretyping.whd_const(c_name, env, sigma, c)
  ((sigma, c), indarg)
}

///|
fn eq_which_equality_opt(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @list.List[String] {
  let find_eq = (name : String) => {
    match @library.lib_ref_opt("core." + name + ".type") {
      Some(gr) =>
        if @engine.is_ref_x(env, sigma, gr, c) {
          Some(name)
        } else {
          None
        }
      None => None
    }
  }
  let res = []
  for name in ["eq", "identity"] {
    match find_eq(name) {
      Some(n) => res.push(n)
      None => ()
    }
  }
  @list.List(res)
}

///|
/// [lookup_eq_eliminator_with_error ?het_eq env sigma eq ~dep ~inccl ~l2r
/// ~c_sort ~e_sort ~p_sort]
pub fn lookup_eq_eliminator_with_error(
  het_eq~ : Bool = false,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eq : @kernel.Constr,
  dep~ : Bool,
  inccl~ : Bool,
  l2r~ : Bool,
  c_sort~ : @kernel.Sort,
  e_sort~ : @kernel.Sort,
  p_sort~ : @kernel.Sort,
) -> ((@engine.EvarMap, @kernel.Constr), EqualityPositionOnElim) raise {
  let which_eq = eq_which_equality_opt(env, sigma, eq)
  let eq_scheme = []
  for name in which_eq {
    match
      eq_eq_scheme_name(
        name,
        dep,
        l2r,
        inccl,
        @engine.ESorts::quality(sigma, p_sort),
        @engine.ESorts::is_set(sigma, p_sort),
      ) {
      Some(x) => eq_scheme.push(x)
      None => ()
    }
  }
  match eq_scheme {
    [(r, indarg), ..] => {
      let elim = @library.dest_const_ref(r)
      let (sigma, (c, u)) = sigma.fresh_constant_instance(env, elim)
      ((sigma, @engine.mk_const_u(c, u)), indarg)
    }
    _ =>
      eq_lookup_eq_eliminator_tc(
        env,
        sigma,
        eq,
        het_eq,
        dep~,
        inccl~,
        l2r~,
        c_sort~,
        e_sort~,
        p_sort~,
      ) catch {
        @library.NotFound =>
          @lib.user_err(
            @lib.str("Eliminator not found for query for equality carrier: ") +
            @engine.pr_sort(
              @engine.raw_sort_printer,
              @engine.ESorts::kind(sigma, e_sort),
            ) +
            @lib.str(" carrier quality: ") +
            @engine.pr_sort(
              @engine.raw_sort_printer,
              @engine.ESorts::kind(sigma, c_sort),
            ) +
            @lib.str(" target quality: ") +
            @engine.pr_sort(
              @engine.raw_sort_printer,
              @engine.ESorts::kind(sigma, p_sort),
            ),
          )
        e => raise e
      }
  }
}

///|
fn eq_lookup_eq_eliminator_opt(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eq : @kernel.Constr,
  dep~ : Bool,
  het_eq : Bool,
  inccl~ : Bool,
  l2r : Bool,
  c_sort~ : @kernel.Sort,
  e_sort~ : @kernel.Sort,
  p_sort~ : @kernel.Sort,
) -> ((@engine.EvarMap, @kernel.Constr), EqualityPositionOnElim)? {
  Some(
    lookup_eq_eliminator_with_error(
      het_eq~,
      env,
      sigma,
      eq,
      dep~,
      inccl~,
      l2r~,
      e_sort~,
      c_sort~,
      p_sort~,
    ),
  ) catch {
    _ => None
  }
}

///|
/// [eq_scheme_kind]
priv enum EqSchemeKind {
  Minimality(@engine.QualityOrSet)
  Rewriting
  Equality
}

///|
/// [exception MissingScheme of eq_scheme_kind * string * inductive]
priv suberror EqMissingScheme {
  EqMissingScheme(EqSchemeKind, String, @kernel.Inductive)
}

///|
fn init_equality() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      EqMissingScheme(kind, name, ind) => {
        let ind = @library.Nametab::pr_global_env(
          @sorted_set.SortedSet::empty(),
          IndRef(ind),
        ) catch {
          _ => abort("Not_found: Equality: Nametab.pr_global_env")
        }
        let cmd = match kind {
          Minimality(s) =>
            @lib.str("Scheme Minimality for ") +
            ind +
            @lib.str(" Sort ") +
            s.raw_pr()
          Rewriting => @lib.str("Scheme Rewriting for ") + ind
          Equality => @lib.str("Scheme Equality for ") + ind
        }
        let msg = @lib.hv(
          0,
          @lib.str("Missing \"") +
          @lib.str(name) +
          @lib.str("\" scheme for ") +
          ind +
          @lib.str(".") +
          @lib.spc() +
          @lib.str("Use \"") +
          cmd +
          @lib.str("\" to explicitly generate it.") +
          @lib.spc() +
          @lib.str("This will become an error in the future."),
        )
        Some(msg)
      }
      _ => None
    }
  })
}

///|
/// [find_scheme kind scheme_name ind]: [find_elim] determines which
/// elimination principle is necessary to eliminate lbeq on sort_of_gl.
fn[A] eq_find_scheme(
  kind : EqSchemeKind,
  scheme_name : SchemeKind[A],
  ind : @kernel.Inductive,
) -> @engine.Tactic[@kernel.GlobRef] {
  match lookup_scheme(scheme_name, ind) {
    Some(s) => @engine.tcl_unit(s)
    None =>
      @engine.tcl_zero(
        EqMissingScheme(kind, scheme_kind_name(scheme_name), ind),
      )
  }
}

///|
fn eq_find_elim(
  lft2rgt : Bool,
  dep : Bool,
  inccl : Bool,
  type_of_cls : @kernel.Constr,
  t : (@kernel.RelContext, @kernel.Constr, @list.List[@kernel.Constr]),
) -> @engine.Tactic[(@kernel.Constr, EqualityPositionOnElim)] {
  let (ctx, hdcncl, args) = t
  @engine.Goal::enter_one(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let gen_elim = () => {
      match @engine.kind(sigma, hdcncl) {
        Ind(ind, _) =>
          @engine.tcl_bind(
            eq_find_scheme(Rewriting, eq_scheme_name(dep, lft2rgt, inccl), ind),
            elim => {
              @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
                let (sigma, gref) = sigma.fresh_global(env, elim)
                @engine.tcl_then(
                  @engine.PvUnsafe::tcl_evars(sigma),
                  @engine.tcl_unit(
                    (gref, (UnknownPosition : EqualityPositionOnElim)),
                  ),
                )
              })
            },
          )
        _ => abort("Assert_failure: Equality.find_elim")
      }
    }
    let nb_args = args.length()
    let maybe_eq = nb_args == 3
    let maybe_het_eq = nb_args == 4
    if maybe_eq || maybe_het_eq {
      let env1 = @engine.push_rel_context(ctx, env)
      let args = args.to_array()
      let e_sort = @pretyping.get_sort_of(
        env1,
        sigma,
        @kernel.mk_app(hdcncl, args),
      )
      let c_sort = @pretyping.get_sort_of(env1, sigma, args[0])
      let p_sort = @pretyping.get_sort_of(env, sigma, type_of_cls)
      match
        eq_lookup_eq_eliminator_opt(
          env,
          sigma,
          hdcncl,
          maybe_het_eq,
          dep~,
          inccl~,
          lft2rgt,
          c_sort~,
          e_sort~,
          p_sort~,
        ) {
        Some(((sigma, c), indarg)) =>
          @engine.tcl_then(
            @engine.PvUnsafe::tcl_evars(sigma),
            @engine.tcl_unit((c, indarg)),
          )
        None => gen_elim()
      }
    } else {
      gen_elim()
    }
  })
}

///|
fn eq_leibniz_rewrite_ebindings_clause(
  cls : String?,
  lft2rgt : Bool,
  tac : (@engine.Tactic[Unit], Conditions)?,
  c : @kernel.Constr,
  t : (@kernel.RelContext, @kernel.Constr, @list.List[@kernel.Constr]),
  l : @proofs.Bindings[@kernel.Constr],
  with_evars : Bool,
  frzevars : Bool,
  dep_proof_ok : Bool,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let evd = gl.sigma()
    let type_of_cls = match cls {
      None => gl.concl()
      Some(id) => @proofs.pf_get_hyp_typ(id, gl)
    }
    let dep = dep_proof_ok && @engine.dependent_no_evar(evd, c, type_of_cls)
    let inccl = cls is None
    @engine.tcl_bind(eq_find_elim(lft2rgt, dep, inccl, type_of_cls, t), r => {
      let (elim, indarg) = r
      eq_general_elim_clause(
        with_evars, frzevars, tac, cls, c, t, l, lft2rgt, elim, indarg,
      )
    })
  })
}

///|
fn eq_adjust_rewriting_direction(
  args : @list.List[@kernel.Constr],
  lft2rgt : Bool,
) -> Bool raise {
  match args {
    More(_, tail=Empty) => {
      // equality to a constant, like in eq_true
      // more natural to see -> as the rewriting to the constant
      if !lft2rgt {
        @lib.user_err(
          @lib.str(
            "Rewriting non-symmetric equality not allowed from right-to-left.",
          ),
        )
      }
      false
    }
    // other equality
    _ => lft2rgt
  }
}

///|
fn eq_rewrite_side_tac(
  tac : @engine.Tactic[Unit],
  sidetac : (@engine.Tactic[Unit], Conditions)?,
) -> @engine.Tactic[Unit] {
  eq_side_tac(tac, sidetac.map(x => x.0))
}

///|
/// [general_rewrite ~where ~l2r occs ~freeze ~dep ~with_evars ?tac (c,l)]:
/// main function for dispatching which kind of rewriting it is about.
pub fn general_rewrite(
  where_~ : String?,
  l2r~ : Bool,
  occs : @pretyping.Occurrences,
  freeze~ : Bool,
  dep~ : Bool,
  with_evars~ : Bool,
  tac? : (@engine.Tactic[Unit], Conditions),
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @engine.Tactic[Unit] {
  let cls = where_
  let lft2rgt = l2r
  let frzevars = freeze
  let dep_proof_ok = dep
  let (c, l) = cb
  if !@pretyping.is_all_occurrences(occs) {
    eq_rewrite_side_tac(
      eq_general_setoid_rewrite_clause(
        cls,
        lft2rgt,
        occs,
        (c, l),
        new_goals=@list.List([]),
      ),
      tac,
    )
  } else {
    @engine.Goal::enter(gl => {
      let sigma = gl.sigma()
      let env = gl.env()
      let ctype = @pretyping.get_type_of(env, sigma, c)
      let (rels, t) = @engine.decompose_prod_decls_e(
        sigma,
        @pretyping.whd_betaiotazeta(env, sigma, ctype),
      )
      match match_with_equality_type(env, sigma, t) {
        Some((hdcncl, args)) => {
          // Fast path: direct leibniz-like rewrite
          let lft2rgt = eq_adjust_rewriting_direction(args, lft2rgt)
          eq_leibniz_rewrite_ebindings_clause(
            cls,
            lft2rgt,
            tac,
            c,
            (rels, hdcncl, args),
            l,
            with_evars,
            frzevars,
            dep_proof_ok,
          )
        }
        None =>
          @engine.tcl_orelse(
            eq_rewrite_side_tac(
              eq_general_setoid_rewrite_clause(
                cls,
                lft2rgt,
                occs,
                (c, l),
                new_goals=@list.List([]),
              ),
              tac,
            ),
            e => {
              @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
                let env1 = @engine.push_rel_context(rels, env)
                // Search for underlying eq
                let (rels1, t1) = @pretyping.whd_decompose_prod_decls(
                  env1, sigma, t,
                )
                match match_with_equality_type(env1, sigma, t1) {
                  Some((hdcncl, args)) => {
                    let lft2rgt = eq_adjust_rewriting_direction(args, lft2rgt)
                    eq_leibniz_rewrite_ebindings_clause(
                      cls,
                      lft2rgt,
                      tac,
                      c,
                      (rels.append(rels1), hdcncl, args),
                      l,
                      with_evars,
                      frzevars,
                      dep_proof_ok,
                    )
                  }
                  None => @engine.tcl_zero(e)
                  // error "The provided term does not end with an equality or a declared rewrite relation."
                }
              })
            },
          )
      }
    })
  }
}

///|
fn eq_clear_for_rewrite_in_hyps(
  cache? : @engine.ClearCache,
  ids : @list.List[String],
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  let ids = @sorted_set.SortedSet::from_iter(ids.iter())
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    // Is this the right err?
    let err : @engine.ClearDependencyErrorKind = OccurHypInSimpleClause(None)
    let sigma = @engine.check_and_clear_in_constr(
      cache?,
      env,
      sigma,
      err,
      ids,
      c,
    ) catch {
      @engine.ClearDependencyError(id, _, _) =>
        @lib.CErrors::user_err(
          @lib.str("Cannot rewrite due to dependency on ") +
          @lib.str(id) +
          @lib.str("."),
        )
      e => raise e
    }
    @engine.PvUnsafe::tcl_evars(sigma)
  })
}

///|
fn eq_occs_of(occs : @pretyping.OccurrencesExpr) -> @pretyping.Occurrences {
  @pretyping.occurrences_map(
    l => {
      l.fold(init=@list.List([]), (acc, x) => {
        match x {
          @pretyping.ArgArg(x) => acc.prepend(x)
          @pretyping.ArgVar(_) => acc
        }
      })
    },
    occs,
  )
}

///|
/// [general_rewrite_clause l2r with_evars ?tac c cl]
pub fn general_rewrite_clause(
  l2r : Bool,
  with_evars : Bool,
  tac? : (@engine.Tactic[Unit], Conditions),
  c : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  match cl.onhyps {
    Some(l) => {
      // If a precise list of locations is given, success is mandatory for
      // each of these locations.
      fn do_hyps(
        l : @list.List[
          ((@pretyping.OccurrencesExpr, String), @pretyping.HypLocationFlag),
        ],
      ) -> @engine.Tactic[Unit] {
        match l {
          Empty => @engine.tcl_unit(())
          More(((occs, id), _), tail=l) =>
            tcl_thenfirst(
              general_rewrite(
                where_=Some(id),
                l2r~,
                eq_occs_of(occs),
                freeze=false,
                dep=true,
                with_evars~,
                tac?,
                c,
              ),
              do_hyps(l),
            )
        }
      }

      let t = if cl.concl_occs is NoOccurrences {
        do_hyps(l)
      } else {
        tcl_thenfirst(
          general_rewrite(
            where_=None,
            l2r~,
            eq_occs_of(cl.concl_occs),
            freeze=false,
            dep=true,
            with_evars~,
            tac?,
            c,
          ),
          do_hyps(l),
        )
      }
      match l {
        // don't clear when rewriting in 1 hyp
        Empty | More(_, tail=Empty) => t
        _ => tcl_then(eq_clear_for_rewrite_in_hyps(l.map(x => x.0.1), c.0), t)
      }
    }
    None => {
      // Otherwise, if we are told to rewrite in all hypothesis via the
      // syntax "* |-", we fail iff all the different rewrites fail
      fn do_hyps_atleastonce(
        cache : @engine.ClearCache,
        l : @list.List[String],
      ) -> @engine.Tactic[Unit] {
        match l {
          Empty => tcl_zeromsg(@lib.str("Nothing to rewrite."))
          More(id, tail=l) =>
            tcl_ifthenfirsttryelsemust(
              tcl_then(
                eq_clear_for_rewrite_in_hyps(cache~, @list.List([id]), c.0),
                general_rewrite(
                  where_=Some(id),
                  l2r~,
                  AllOccurrences,
                  freeze=false,
                  dep=true,
                  with_evars~,
                  tac?,
                  c,
                ),
              ),
              do_hyps_atleastonce(cache, l),
            )
        }
      }

      let do_hyps = @engine.Goal::enter(gl => {
        let cache = @engine.make_clear_cache()
        do_hyps_atleastonce(cache, @proofs.pf_ids_of_hyps(gl))
      })
      if cl.concl_occs is NoOccurrences {
        do_hyps
      } else {
        tcl_ifthenfirsttryelsemust(
          general_rewrite(
            where_=None,
            l2r~,
            eq_occs_of(cl.concl_occs),
            freeze=false,
            dep=true,
            with_evars~,
            tac?,
            c,
          ),
          do_hyps,
        )
      }
    }
  }
}

///|
fn eq_apply_special_clear_request(
  clear_flag : Bool?,
  f : @proofs.DelayedOpenConstrWithBindings,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    try {
      let (sigma, (c, _)) = f(env, sigma)
      let c = Some(@engine.dest_var(sigma, c)) catch { @engine.DestKO => None }
      apply_clear_request(clear_flag, use_clear_hyp_by_default(), c)
    } catch {
      e => if @lib.CErrors::noncritical(e) { tcl_idtac() } else { raise e }
    }
  })
}

///|
/// [multi]
#derive(Eq, Debug)
pub(all) enum Multi {
  Precisely(Int32)
  UpTo(Int32)
  RepeatStar
  RepeatPlus
}

///|
/// [general_multi_rewrite with_evars l cl tac]
pub fn general_multi_rewrite(
  with_evars : Bool,
  l : @list.List[(Bool, Multi, Bool?, @proofs.DelayedOpenConstrWithBindings)],
  cl : @pretyping.Clause,
  tac : (@engine.Tactic[Unit], Conditions)?,
) -> @engine.Tactic[Unit] {
  let do1 = (l2r : Bool, f : @proofs.DelayedOpenConstrWithBindings) => {
    @engine.Goal::enter(gl => {
      let sigma = gl.sigma()
      let env = gl.env()
      let (sigma, c) = f(env, sigma)
      tcl_withholes(
        with_evars,
        general_rewrite_clause(l2r, with_evars, tac?, c, cl),
        sigma,
      )
    })
  }
  fn do_n(
    l2r : Bool,
    c : @proofs.DelayedOpenConstrWithBindings,
    m : Multi,
  ) -> @engine.Tactic[Unit] {
    match m {
      Precisely(n) if n <= 0 => @engine.tcl_unit(())
      Precisely(1) => do1(l2r, c)
      Precisely(n) => tcl_thenfirst(do1(l2r, c), do_n(l2r, c, Precisely(n - 1)))
      RepeatStar => tcl_repeat_main(do1(l2r, c))
      RepeatPlus => tcl_thenfirst(do1(l2r, c), do_n(l2r, c, RepeatStar))
      UpTo(n) if n <= 0 => @engine.tcl_unit(())
      UpTo(n) => tcl_thenfirst(tcl_try(do1(l2r, c)), do_n(l2r, c, UpTo(n - 1)))
    }
  }

  fn loop_(
    l : @list.List[(Bool, Multi, Bool?, @proofs.DelayedOpenConstrWithBindings)],
  ) -> @engine.Tactic[Unit] {
    match l {
      Empty => @engine.tcl_unit(())
      More((l2r, m, clear_flag, c), tail=l) =>
        tcl_thenfirst(
          tcl_then(
            do_n(l2r, c, m),
            eq_apply_special_clear_request(clear_flag, c),
          ),
          loop_(l),
        )
    }
  }

  loop_(l)
}

///|
/// [rewriteLR c]: equivalent to [general_rewrite l2r].
pub fn rewrite_lr(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  general_rewrite(
    where_=None,
    l2r=true,
    AllOccurrences,
    freeze=true,
    dep=true,
    with_evars=false,
    (c, NoBindings),
  )
}

///|
/// [rewriteRL c]
pub fn rewrite_rl(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  general_rewrite(
    where_=None,
    l2r=false,
    AllOccurrences,
    freeze=true,
    dep=true,
    with_evars=false,
    (c, NoBindings),
  )
}

// Replacing tactics ------------------------------------------------------------

///|
let eq_classes_dirpath : @kernel.DirPath = @kernel.DirPath::make([
  "Corelib", "Classes",
])

///|
fn eq_init_setoid() -> Unit raise {
  if @library.is_dirpath_prefix_of(
      eq_classes_dirpath,
      @library.dirpath_of_path(@library.Lib::cwd()),
    ) {
    ()
  } else {
    @library.check_required_library(["Corelib", "Setoids", "Setoid"])
  }
}

///|
fn eq_check_setoid(cl : @pretyping.Clause) -> Bool {
  let concloccs = @pretyping.occurrences_map(x => x, cl.concl_occs)
  let init = !@pretyping.is_all_occurrences(concloccs) &&
    concloccs != NoOccurrences
  match cl.onhyps {
    None => init
    Some(l) =>
      l.fold(init~, (b, h) => {
        let ((occ, _), _) = h
        b ||
        !@pretyping.is_all_occurrences(@pretyping.occurrences_map(x => x, occ))
      })
  }
}

///|
fn eq_replace_core(
  clause : @pretyping.Clause,
  l2r : Bool,
  eq : @kernel.Constr,
) -> @engine.Tactic[Unit] raise {
  if eq_check_setoid(clause) {
    eq_init_setoid()
  }
  tcl_thenfirst(
    assert_after(Anonymous, eq),
    on_last_hyp_id(id => {
      tcl_then(
        tcl_try(
          general_rewrite_clause(
            l2r,
            false,
            (@engine.mk_var(id), NoBindings),
            clause,
          ),
        ),
        clear(@list.List([id])),
      )
    }),
  )
}

///|
/// eq,sym_eq : equality on Type and its symmetry theorem
/// c1 c2 : c1 is to be replaced by c2
/// unsafe : If true, do not check that c1 and c2 are convertible
/// tac : Used to prove the equality c1 = c2
fn eq_replace_using_leibniz(
  clause : @pretyping.Clause,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
  l2r : Bool,
  unsafe_ : Bool,
  try_prove_eq_opt : @engine.Tactic[Unit]?,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let t1 = @pretyping.get_type_of(env, sigma, c1)
    let t2 = @pretyping.get_type_of(env, sigma, c2)
    let evd = if unsafe_ {
      Some(sigma)
    } else {
      Some(@pretyping.unify_delay(env, sigma, t1, t2)) catch {
        e =>
          match @lib.Loc::strip(e) {
            @pretyping.UnableToUnify(_) => None
            _ => raise e
          }
      }
    }
    match evd {
      None => tcl_fail(@lib.str("Terms do not have convertible types"))
      Some(evd) => {
        let (e, sym) = try {
          let sym = @library.lib_ref("core.eq.sym")
          (@library.lib_ref("core.eq.type"), sym)
        } catch {
          @library.NotFoundRef(_) =>
            try {
              let sym = @library.lib_ref("core.identity.sym")
              (@library.lib_ref("core.identity.type"), sym)
            } catch {
              @library.NotFoundRef(_) =>
                @lib.user_err(
                  @lib.strbrk(
                    "Need a registration for either core.eq.type and core.eq.sym or core.identity.type and core.identity.sym.",
                  ),
                )
            }
        }
        @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(evd), _ => {
          @engine.tcl_bind(pf_constr_of_global(sym), sym => {
            @engine.tcl_bind(pf_constr_of_global(e), e => {
              let eq = @engine.applist(e, @list.List([t1, c1, c2]))
              let solve_tac = match try_prove_eq_opt {
                None =>
                  tcl_first(
                    @list.List([
                      assumption(),
                      tcl_then(apply(sym), assumption()),
                      @engine.tcl_unit(()),
                    ]),
                  )
                Some(tac) => tcl_complete(tac)
              }
              tcl_thenlast(eq_replace_core(clause, l2r, eq), solve_tac)
            })
          })
        })
      }
    }
  })
}

///|
/// [replace c1 c2]
pub fn replace(
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  eq_replace_using_leibniz(@pretyping.on_concl(), c2, c1, false, false, None)
}

///|
/// [replace_by c1 c2 tac]
pub fn replace_by(
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  eq_replace_using_leibniz(
    @pretyping.on_concl(),
    c2,
    c1,
    false,
    false,
    Some(tac),
  )
}

///|
/// [replace_in_clause_maybe_by dir_opt c1 c2 cl tac_opt]
pub fn replace_in_clause_maybe_by(
  dir_opt : Bool?,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
  cl : @pretyping.Clause,
  tac_opt : @engine.Tactic[Unit]?,
) -> @engine.Tactic[Unit] {
  let (c1, c2, dir) = match dir_opt {
    None | Some(false) => (c1, c2, false)
    Some(true) => (c2, c1, true)
  }
  eq_replace_using_leibniz(cl, c2, c1, dir, false, tac_opt)
}
