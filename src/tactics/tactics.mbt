// Port of tactics/tactics.ml, lines 1-891 (primitive tactics, clearing,
// renaming, fresh names, the cut rule, reduction and conversion tactics).
// The rest of the file is in tactics_part2.mbt (introduction and
// elimination tactics, up to the "Resolution tactics" banner) and
// tactics_part3.mbt / tactics_part4.mbt (another port).
//
// Deviations:
// * Tactic constants of OCaml ([red_in_concl], [hnf_in_concl], ...) are
//   functions of no argument.
// * Tactics that raise an exception while being *built* in OCaml (outside
//   of [Proofview.Goal.enter]) are [raise] functions:
//   [apply_clear_request] (keep/clear modifier on a non-hypothesis) and
//   [unfold_constr] (non-unfoldable reference).
// * [change_arg] is the uncurried [ChangeArg = (PatvarMap, Env, EvarMap) ->
//   Change[(EvarMap, Constr)] raise]; the reduction functions are
//   [Redexpr]'s [ReductionFunction] / [EReductionFunction] (aliases of
//   [Reductionops.reduction_function] / [e_reduction_function]).
// * [Id.Set.choose] (the least element) is [tac_id_set_choose], in OCaml's
//   [String.compare] order.
// * [Exninfo] is dropped: the location of a caught error (OCaml
//   [Loc.get_loc info]) is [@lib.Loc::get_loc] (the one stored in a
//   [UserError]/[Anomaly] or in a [LocatedError] wrapper), and
//   handlers that OCaml writes on a bare exception look through
//   [LocatedError].
// * The trace printer of [reduce] (a lazy, non-raising message in
//   [Proofview.Trace.name_tactic]) prints the error message if the
//   pretty-printer raises.
// * [Vars.esubst Vars.lift_substituend] is [@kernel.esubst_constr] (same
//   result: lifting a closed term is the identity).

///|
/// The location attached to an error (OCaml [Loc.get_loc info]).
fn tac_loc_of_error(e : Error) -> @lib.Loc? {
  @lib.Loc::get_loc(e)
}

///|
/// The error without its location wrappers.
fn tac_strip_loc(e : Error) -> Error {
  match e {
    @lib.LocatedError(_, e) => tac_strip_loc(e)
    e => e
  }
}

///|
/// [typ_of env sigma c]
fn tac_typ_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.get_type_of(lax=true, env, sigma, c) catch {
    @pretyping.RetypeError(e) =>
      @lib.CErrors::user_err(@pretyping.print_retype_error(e))
    e => raise e
  }
}

///|
let tac_clear_hyp_by_default : Ref[Bool] = Ref(false)

///|
/// [use_clear_hyp_by_default ()] returns the default clear flag used by
/// [apply] and related tactics.
pub fn use_clear_hyp_by_default() -> Bool {
  tac_clear_hyp_by_default.val
}

///|
fn init_tactics() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Default", "Clearing", "Used", "Hypotheses"],
    optread: () => tac_clear_hyp_by_default.val,
    optwrite: b => tac_clear_hyp_by_default.val = b,
  }) catch {
    e =>
      abort(
        "Tactics: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

// Primitive tactics -----------------------------------------------------------

///|
/// This tactic creates a partial proof realizing the introduction rule, but
/// does not check anything.
fn tac_unsafe_intro(
  env : @kernel.Env,
  decl : @kernel.NamedDecl,
  relevance~ : @kernel.Relevance,
  b : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @proofs.refine_with_principal(typecheck=false, sigma => {
    let ctx = env.named_context_val()
    let nctx = ctx.push(ProofVar, decl)
    let inst = @engine.identity_subst_val(ctx)
    let ninst = @clib.SList::cons(@engine.mk_rel(1), inst)
    let nb = @engine.Vars::subst1(@engine.mk_var(decl.id()), b)
    let (sigma, ev) = @engine.new_pure_evar(nctx, sigma, relevance~, nb)
    (
      sigma,
      @engine.mk_lambda_or_letin(
        decl.to_rel_decl(),
        @engine.mk_evar((ev, ninst)),
      ),
      Some(ev),
    )
  })
}

///|
/// [introduction id] is a low-level tactic which introduces a single
/// variable with name [id].
pub fn introduction(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let concl = gl.concl()
    let relevance = gl.relevance()
    let sigma = gl.sigma()
    let hyps = gl.env().named_context_val()
    let env = gl.env()
    if @engine.mem_named_context_val(id, hyps) {
      intro_already_declared(id)
    }
    match @engine.kind(sigma, concl) {
      Prod(id0, t, b) =>
        tac_unsafe_intro(env, NLocalAssum(id, id0.relevance, t), relevance~, b)
      LetIn(id0, c, t, b) =>
        tac_unsafe_intro(
          env,
          NLocalDef(id, id0.relevance, c, t),
          relevance~,
          b,
        )
      _ => raise @proofs.RefinerError(env, sigma, IntroNeedsProduct)
    }
  })
}

///|
/// [convert_concl ~cast ~check new_concl kind] changes the conclusion to
/// [new_concl], which should be convertible to the old conclusion.
pub fn convert_concl(
  cast~ : Bool,
  check~ : Bool,
  ty : @kernel.Constr,
  k : @kernel.CastKind,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let conclty = gl.concl()
    @proofs.refine_with_principal(typecheck=false, sigma => {
      let sigma = if check {
        let (sigma, _) = @pretyping.type_of(env, sigma, ty)
        match @pretyping.infer_conv(env, sigma, ty, conclty) {
          None => not_convertible_terms(env, sigma, ty, conclty)
          Some(sigma) => sigma
        }
      } else {
        sigma
      }
      let (sigma, x) = @engine.new_evar(env, sigma, ty)
      let ans = if !cast { x } else { @engine.mk_cast(x, k, conclty) }
      (sigma, ans, Some(@engine.dest_evar(sigma, x).0))
    })
  })
}

///|
/// [convert_hyp ~check ~reorder decl] changes the declaration of [x] to
/// [decl], where [x] is the variable bound by [decl].
pub fn convert_hyp(
  check~ : Bool,
  reorder~ : Bool,
  d : @kernel.NamedDecl,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let ty = gl.concl()
    let sign = @proofs.convert_hyp(check~, reorder~, env, sigma, d)
    let env = env.reset_with_named_context(sign)
    @proofs.refine_with_principal(typecheck=false, sigma => {
      let (sigma, ev) = @engine.new_evar(env, sigma, ty)
      (sigma, ev, Some(@engine.dest_evar(sigma, ev).0))
    })
  })
}

///|
fn tac_convert_gen(
  pb : @kernel.ConvPb,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let r = @pretyping.infer_conv(pb~, env, sigma, x, y) catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          // FIXME (upstream): Sometimes an anomaly is raised from conversion
          not_convertible_terms(env, sigma, x, y, loc?=tac_loc_of_error(e))
        } else {
          raise e
        }
    }
    match r {
      Some(sigma) => @engine.PvUnsafe::tcl_evars(sigma)
      None => not_convertible_terms(env, sigma, x, y)
    }
  })
}

///|
/// [convert x y] checks that [x] and [y] are convertible.
pub fn convert(x : @kernel.Constr, y : @kernel.Constr) -> @engine.Tactic[Unit] {
  tac_convert_gen(CONV, x, y)
}

///|
/// [convert_leq x y] checks that [x] is smaller than [y] for cumulativity.
pub fn convert_leq(
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  tac_convert_gen(CUMUL, x, y)
}

///|
/// this should be an error but random code relies on it, eg
/// "match goal with H : _ |- _ => destruct H; clear H end"
let tac_warn_clear_nohyp : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="clear-no-such-hyp",
  category=@lib.CoreCategories::tactics(),
  (id : String) => @lib.str("No such hypothesis: ") +
    @lib.str(id) +
    @lib.str("."),
)

///|
/// [clear_gen fail ids] ([Tactics.Internal.clear_gen])
fn tac_clear_gen(
  fail : (
    @kernel.Env,
    @engine.EvarMap,
    String,
    @engine.ClearDependencyErrorKind,
    @kernel.GlobRef?,
  ) -> (@engine.EvarMap, @kernel.NamedContextVal, @kernel.Constr) raise,
  ids : @list.List[String],
) -> @engine.Tactic[Unit] {
  match ids {
    Empty => @engine.tcl_unit(())
    _ =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let concl = gl.concl()
        // List.fold_right add ids Id.Set.empty
        let mut acc : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
        for id in ids.to_array().rev() {
          if env.mem_named(id) {
            acc = acc.insert(id)
          } else {
            tac_warn_clear_nohyp.warn(id)
          }
        }
        let ids = acc
        let (sigma, hyps, concl) = @engine.clear_hyps_in_evi(
          env,
          sigma,
          env.named_context_val(),
          concl,
          ids,
        ) catch {
          @engine.ClearDependencyError(id, err, inglobal) =>
            fail(env, sigma, id, err, inglobal)
          e => raise e
        }
        let env = env.reset_with_named_context(hyps)
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @proofs.refine_with_principal(typecheck=false, sigma => {
            let (sigma, ev) = @engine.new_evar(env, sigma, concl)
            (sigma, ev, Some(@engine.dest_evar(sigma, ev).0))
          }),
        )
      })
  }
}

///|
/// [clear ids] removes hypotheses [ids] from the context.
pub fn clear(ids : @list.List[String]) -> @engine.Tactic[Unit] {
  let fail = (env, sigma, id, err, inglobal) => clear_dependency(
    env,
    sigma,
    Some(id),
    err,
    inglobal,
  )
  tac_clear_gen(fail, ids)
}

///|
/// [clear_for_replacing ids]
fn tac_clear_for_replacing(ids : @list.List[String]) -> @engine.Tactic[Unit] {
  let fail = (env, sigma, id, err, inglobal) => replacing_dependency(
    env,
    sigma,
    id,
    err,
    inglobal,
  )
  tac_clear_gen(fail, ids)
}

///|
/// [apply_clear_request c1 c2 id] implements the clear behaviour of
/// [apply] and friends.
pub fn apply_clear_request(
  clear_flag : Bool?,
  dft : Bool,
  c : String?,
) -> @engine.Tactic[Unit] raise {
  let doclear = match clear_flag {
    None => if dft { c } else { None }
    Some(true) =>
      match c {
        None => keep_and_clear_modifier_only_for_hypotheses()
        Some(id) => Some(id)
      }
    Some(false) => None
  }
  match doclear {
    None => @engine.tcl_unit(())
    Some(id) => clear(@list.List([id]))
  }
}

///|
/// [move_hyp id loc] moves hypothesis [id] to location [loc].
pub fn move_hyp(
  id : String,
  dest : @proofs.MoveLocation[String],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let ty = gl.concl()
    let sign = env.named_context_val()
    let sign2 = @proofs.move_hyp_in_named_context(env, sigma, id, dest, sign)
    let env = env.reset_with_named_context(sign2)
    @proofs.refine_with_principal(typecheck=false, sigma => {
      let (sigma, ev) = @engine.new_evar(env, sigma, ty)
      (sigma, ev, Some(@engine.dest_evar(sigma, ev).0))
    })
  })
}

///|
/// [Id.Set.choose]: the least identifier in [Id.compare] order (Id.Set
/// order), [None] on the empty set ([Not_found]).
fn tac_id_set_choose(s : @sorted_set.SortedSet[String]) -> String? {
  let mut best : String? = None
  for id in s {
    match best {
      Some(b) if @clib.CString::compare(b, id) <= 0 => ()
      _ => best = Some(id)
    }
  }
  best
}

///|
fn[T] tac_error_renaming_implicit_dependency(
  loc? : @lib.Loc,
  env : @kernel.Env,
  where_ : String?,
  ids : @sorted_set.SortedSet[String],
  gr : @kernel.GlobRef,
) -> T raise {
  let pwhere = match where_ {
    None => @lib.str("the conclusion")
    Some(h) => @lib.str("hypothesis ") + @lib.str(h)
  }
  @lib.CErrors::user_err(
    loc?,
    @lib.str("Cannot rename section variable ") +
    @lib.str(tac_id_set_choose(ids).unwrap()) +
    @lib.spc() +
    @lib.str("because it is used implicitly through ") +
    @engine.pr_global_env(env, gr) +
    @lib.spc() +
    @lib.str("in ") +
    pwhere +
    @lib.str("."),
  )
}

///|
fn tac_check_renaming(
  src~ : @sorted_set.SortedSet[String],
  dst~ : @sorted_set.SortedSet[String],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
) -> Unit raise {
  let sign = env.named_context_val()
  // Check that we do not mess variables
  let vars = sign.ids()
  if !src.is_subset(vars) {
    let hyp = tac_id_set_choose(src.difference(vars)).unwrap()
    raise @proofs.RefinerError(env, sigma, NoSuchHyp(hyp))
  }
  let mods = vars.difference(src)
  match tac_id_set_choose(dst.intersection(mods)) {
    Some(elt) => already_used(elt)
    None => ()
  }
  let secvars = src.filter(id => sign.var_status(id) is SecVar)
  let checked : Ref[@sorted_set.SortedSet[@kernel.GlobRef]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  let check_constr = (where_ : String?, c : @kernel.Constr) => {
    fn aux(c : @kernel.Constr) -> Unit raise {
      let gr : @kernel.GlobRef? = match @engine.kind(sigma, c) {
        Var(id) => Some(VarRef(id))
        Const(kn, _) => Some(ConstRef(kn))
        Ind(ind, _) => Some(IndRef(ind))
        Construct(cstr, _) => Some(ConstructRef(cstr))
        _ => None
      }
      match gr {
        Some(VarRef(_)) =>
          // we only refuse implicit dependencies, because they can't be
          // substituted
          ()
        Some(gr) =>
          if checked.val.contains(gr) {
            ()
          } else {
            let deps = @engine.vars_of_global(env, sigma, gr)
            let bad = deps.intersection(secvars)
            if !bad.is_empty() {
              tac_error_renaming_implicit_dependency(env, where_, bad, gr)
            }
            checked.val = checked.val.insert(gr)
          }
        None => @engine.iter_e(sigma, c => aux(c), c)
      }
    }

    aux(c)
  }
  if secvars.is_empty() {
    // not renaming any secvars -> no problem
    ()
  } else {
    check_constr(None, concl)
    for d in env.named_context() {
      let where_ = Some(d.id())
      match d {
        NLocalAssum(_, _, ty) => check_constr(where_, ty)
        NLocalDef(_, _, v, ty) => {
          check_constr(where_, v)
          check_constr(where_, ty)
        }
      }
    }
  }
}

///|
/// [rename_hyp [(x1, y1); (x2; y2); ...]] renames hypotheses [xi] into
/// [yi].
pub fn rename_hyp(repl : @list.List[(String, String)]) -> @engine.Tactic[Unit] {
  let mut dom : (@sorted_set.SortedSet[String], @sorted_set.SortedSet[String])? = Some(
    (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty()),
  )
  for p in repl {
    let (src, dst) = p
    dom = match dom {
      None => None
      Some((srcs, dsts)) =>
        if srcs.contains(src) {
          None
        } else if dsts.contains(dst) {
          None
        } else {
          Some((srcs.insert(src), dsts.insert(dst)))
        }
    }
  }
  match dom {
    None => tcl_zeromsg(@lib.str("Not a one-to-one name mapping"))
    Some((src, dst)) =>
      @engine.Goal::enter(gl => {
        let concl = gl.concl()
        let env = gl.env()
        let sigma = gl.sigma()
        let relevance = gl.relevance()
        tac_check_renaming(src~, dst~, env, sigma, concl)
        // All is well
        let subst = repl.map(p => (p.0, @engine.mk_var(p.1)))
        let subst = (c : @kernel.Constr) => @engine.Vars::replace_vars(
          sigma,
          subst,
          c,
        )
        let map = (sd : (@kernel.VarStatus, @kernel.NamedDecl)) => {
          let (status, decl) = sd
          let decl = decl.map(subst)
          let oid = decl.id()
          match repl.find(p => p.0 == oid) {
            None => (status, decl)
            Some((_, id)) =>
              (
                @kernel.VarStatus::ProofVar,
                match decl {
                  NLocalAssum(_, r, t) => NLocalAssum(id, r, t)
                  NLocalDef(_, r, b, t) => NLocalDef(id, r, b, t)
                },
              )
          }
        }
        let ohyps = env.named_context_val().named_context_with_status()
        let nhyps = ohyps.map(map)
        let nconcl = subst(concl)
        let nctx = @kernel.val_of_named_context(nhyps)
        // List.fold_right2 fold ohyps nhyps SList.empty
        let oarr = ohyps.to_array()
        let narr = nhyps.to_array()
        let mut instance : @clib.SList[@kernel.Constr] = @clib.SList::empty()
        for i = oarr.length() - 1; i >= 0; i = i - 1 {
          let odecl = oarr[i].1
          let ndecl = narr[i].1
          instance = if odecl.id() == ndecl.id() {
            @clib.SList::default(instance)
          } else {
            @clib.SList::cons(@engine.mk_var(odecl.id()), instance)
          }
        }
        @proofs.refine_with_principal(typecheck=false, sigma => {
          let (sigma, ev) = @engine.new_pure_evar(
            nctx,
            sigma,
            relevance~,
            nconcl,
          )
          (sigma, @engine.mk_evar((ev, instance)), Some(ev))
        })
      })
  }
}

// Fresh names -----------------------------------------------------------------

///|
/// [fresh_id_in_env avoid id env] generates a fresh identifier built from
/// [id].
pub fn fresh_id_in_env(
  avoid : @sorted_set.SortedSet[String],
  id : String,
  env : @kernel.Env,
) -> String {
  let avoid2 = env.named_context_val().ids()
  let avoid = if avoid.is_empty() { avoid2 } else { avoid2.union(avoid) }
  @engine.next_ident_away_in_goal(@library.Global::env(), id, avoid)
}

///|
/// [new_fresh_id avoid id gl]
fn tac_new_fresh_id(
  avoid : @sorted_set.SortedSet[String],
  id : String,
  gl : @engine.Goal,
) -> String {
  fresh_id_in_env(avoid, id, gl.env())
}

///|
fn tac_id_of_name_with_default(id : String, na : @kernel.Name) -> String {
  match na {
    Anonymous => id
    Name(id) => id
  }
}

///|
fn tac_default_id_of_sort(sigma : @engine.EvarMap, s : @kernel.Sort) -> String {
  match @engine.ESorts::kind(sigma, s) {
    SProp | Prop | Set => @engine.default_small_ident
    Type(_) | GSort(_, _) | VSort(_, _) => @engine.default_type_ident
  }
}

///|
/// [default_id env sigma decl]
fn tac_default_id(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : @kernel.RelDecl,
) -> String raise {
  match decl {
    LocalAssum(name, t) => {
      let dft = tac_default_id_of_sort(
        sigma,
        @pretyping.get_sort_of(env, sigma, t),
      )
      tac_id_of_name_with_default(dft, name.name)
    }
    LocalDef(name, b, _) =>
      @engine.id_of_name_using_hdchar(env, sigma, b, name.name)
  }
}

///|
/// Non primitive introduction tactics are treated by intro_then_gen.
/// There is possibly renaming, with possibly names to avoid and possibly a
/// move to do after the introduction ([name_flag]).
pub(all) enum TacNameFlag {
  NamingAvoid(@sorted_set.SortedSet[String])
  NamingBasedOn(String, @sorted_set.SortedSet[String])
  NamingMustBe(@lib.CAst[String])
}

///|
/// [naming_of_name]
fn tac_naming_of_name(na : @kernel.Name) -> TacNameFlag {
  match na {
    Anonymous => NamingAvoid(@sorted_set.SortedSet::empty())
    Name(id) => NamingMustBe(@lib.CAst::make(id))
  }
}

///|
/// [find_name mayrepl decl naming gl]
fn tac_find_name(
  mayrepl : Bool,
  decl : @kernel.RelDecl,
  naming : TacNameFlag,
  gl : @engine.Goal,
) -> String raise {
  match naming {
    NamingAvoid(idl) => {
      // This case must be compatible with [find_intro_names] below.
      let env = gl.env()
      let sigma = gl.sigma()
      tac_new_fresh_id(idl, tac_default_id(env, sigma, decl), gl)
    }
    NamingBasedOn(id, idl) => tac_new_fresh_id(idl, id, gl)
    NamingMustBe({ loc, v: id }) => {
      // When name is given, we allow to hide a global name.
      let ids_of_hyps = @proofs.pf_ids_set_of_hyps(gl)
      if !mayrepl && ids_of_hyps.contains(id) {
        already_used(loc?, id)
      }
      id
    }
  }
}

// Computing position of hypotheses for replacing ------------------------------

///|
/// [get_next_hyp_position env sigma id hyps]
fn tac_get_next_hyp_position(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
  hyps : @list.List[@kernel.NamedDecl],
) -> @proofs.MoveLocation[String] raise {
  for hyps = hyps {
    match hyps {
      Empty => break @proofs.error_no_such_hypothesis(env, sigma, id)
      More(decl, tail=right) =>
        if decl.id() == id {
          break match right {
            More(decl, ..) => MoveBefore(decl.id())
            Empty => MoveFirst
          }
        } else {
          continue right
        }
    }
  }
}

///|
/// [get_previous_hyp_position env sigma id hyps]
fn tac_get_previous_hyp_position(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
  hyps : @list.List[@kernel.NamedDecl],
) -> @proofs.MoveLocation[String] raise {
  for dest = @proofs.MoveLocation::MoveLast, hyps = hyps {
    match hyps {
      Empty => break @proofs.error_no_such_hypothesis(env, sigma, id)
      More(decl, tail=right) => {
        let hyp = decl.id()
        if hyp == id {
          break dest
        } else {
          continue MoveAfter(hyp), right
        }
      }
    }
  }
}

// Cut rule --------------------------------------------------------------------

///|
fn tac_clear_hyps2(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ids : @sorted_set.SortedSet[String],
  sign : @kernel.NamedContextVal,
  t : @kernel.Constr,
  cl : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.NamedContextVal, @kernel.Constr, @kernel.Constr) raise {
  @engine.clear_hyps2_in_evi(env, sigma, sign, t, cl, ids) catch {
    @engine.ClearDependencyError(id, err, inglobal) =>
      replacing_dependency(env, sigma, id, err, inglobal)
    e => raise e
  }
}

///|
/// [internal_cut ?check replace id t]
fn tac_internal_cut(
  check? : Bool = true,
  replace : Bool,
  id : String,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let sign = env.named_context_val()
    let r = @pretyping.relevance_of_type(env, sigma, t)
    let (env2, t, concl, sigma) = if replace {
      let nexthyp = tac_get_next_hyp_position(
        env,
        sigma,
        id,
        sign.env_named_ctx,
      )
      let (sigma, sign2, t, concl) = tac_clear_hyps2(
        env,
        sigma,
        @sorted_set.SortedSet::singleton(id),
        sign,
        t,
        concl,
      )
      let sign2 = @proofs.insert_decl_in_named_context(
        env,
        sigma,
        (ProofVar, NLocalAssum(id, r, t)),
        nexthyp,
        sign2,
      )
      (env.reset_with_named_context(sign2), t, concl, sigma)
    } else {
      if check && @engine.mem_named_context_val(id, sign) {
        intro_already_declared(id)
      }
      (@engine.push_named(ProofVar, NLocalAssum(id, r, t), env), t, concl, sigma)
    }
    let nf_t = @pretyping.nf_betaiota(env, sigma, t)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @proofs.refine_with_principal(typecheck=false, sigma => {
        let (sigma, ev) = @engine.new_evar(env, sigma, nf_t)
        let (sigma, ev2) = @engine.new_evar(env2, sigma, concl)
        let term = @engine.mk_letin(
          { name: Name(id), relevance: r },
          ev,
          t,
          @engine.Vars::subst_var(sigma, id, ev2),
        )
        (sigma, term, Some(@engine.dest_evar(sigma, ev2).0))
      }),
    )
  })
}

///|
/// [assert_before_then_gen b naming t tac]
fn tac_assert_before_then_gen(
  b : Bool,
  naming : TacNameFlag,
  t : @kernel.Constr,
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let id = tac_find_name(
      b,
      LocalAssum({ name: Anonymous, relevance: Relevant }, t),
      naming,
      gl,
    )
    tcl_thenlast(tac_internal_cut(b, id, t), tac(id))
  })
}

///|
/// [assert_before_gen b naming t]
fn tac_assert_before_gen(
  b : Bool,
  naming : TacNameFlag,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  tac_assert_before_then_gen(b, naming, t, _ => @engine.tcl_unit(()))
}

///|
/// [assert_before x T] first asks to prove [T], then to prove the original
/// goal augmented with a new hypothesis of type [x : T].
pub fn assert_before(na : @kernel.Name, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  tac_assert_before_gen(false, tac_naming_of_name(na), t)
}

///|
/// Variant of [assert_before] which allows replacing hypotheses.
pub fn assert_before_replacing(
  id : String,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  tac_assert_before_gen(true, NamingMustBe(@lib.CAst::make(id)), t)
}

///|
/// [replace_error_option err tac]
fn tac_replace_error_option(
  err : Error?,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  match err {
    None => tac
    Some(e) => @engine.tcl_orelse(tac, _ => @engine.tcl_zero(e))
  }
}

///|
/// [assert_after_then_gen b naming t tac]
fn tac_assert_after_then_gen(
  b : Bool,
  naming : TacNameFlag,
  t : @kernel.Constr,
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let id = tac_find_name(
      b,
      LocalAssum({ name: Anonymous, relevance: Relevant }, t),
      naming,
      gl,
    )
    tcl_thenfirst(
      @engine.tcl_then(tac_internal_cut(b, id, t), @engine.cycle(1)),
      tac(id),
    )
  })
}

///|
/// [assert_after_gen b naming t]
fn tac_assert_after_gen(
  b : Bool,
  naming : TacNameFlag,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  tac_assert_after_then_gen(b, naming, t, _ => @engine.tcl_unit(()))
}

///|
/// [assert_after x T] first asks the original goal augmented with a new
/// hypothesis of type [x : T], then to prove [T].
pub fn assert_after(na : @kernel.Name, t : @kernel.Constr) -> @engine.Tactic[Unit] {
  tac_assert_after_gen(false, tac_naming_of_name(na), t)
}

///|
/// Variant of [assert_after] which allows replacing hypotheses.
pub fn assert_after_replacing(
  id : String,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  tac_assert_after_gen(true, NamingMustBe(@lib.CAst::make(id)), t)
}

// Reduction and conversion tactics --------------------------------------------

///|
/// [tactic_reduction]
pub type TacticReduction = ReductionFunction

///|
/// [e_tactic_reduction]
pub type ETacticReduction = EReductionFunction

///|
/// [redfun deep env sigma c]: a change function knowing whether it applies
/// to the body of a local definition.
type TacDeepChangeFunction = (Bool, @kernel.Env, @engine.EvarMap, @kernel.Constr) -> @pretyping.Change[
  (@engine.EvarMap, @kernel.Constr),
] raise

///|
/// A change function on declarations.
type TacDeclChangeFunction = (@kernel.Env, @engine.EvarMap, @kernel.NamedDecl) -> @pretyping.Change[
  (@engine.EvarMap, @kernel.NamedDecl),
] raise

///|
/// [e_pf_change_decl redfun where env sigma decl]
/// should secvar status change when Changed?
fn tac_e_pf_change_decl(
  redfun : TacDeepChangeFunction,
  where_ : @pretyping.HypLocationFlag,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  decl : @kernel.NamedDecl,
) -> @pretyping.Change[(@engine.EvarMap, @kernel.NamedDecl)] raise {
  match decl {
    NLocalAssum(id, r, ty) => {
      if where_ is InHypValueOnly {
        variable_has_no_value(id)
      }
      match redfun(false, env, sigma, ty) {
        NoChange => NoChange
        Changed((sigma, ty2)) => Changed((sigma, NLocalAssum(id, r, ty2)))
      }
    }
    NLocalDef(id, r, b, ty) => {
      let (sigma, b2) : (@engine.EvarMap, @kernel.Constr?) = if !(
          where_ is InHypTypeOnly
        ) {
        match redfun(true, env, sigma, b) {
          NoChange => (sigma, None)
          Changed((sigma, b2)) => (sigma, Some(b2))
        }
      } else {
        (sigma, None)
      }
      let (sigma, ty2) : (@engine.EvarMap, @kernel.Constr?) = if !(
          where_ is InHypValueOnly
        ) {
        match redfun(false, env, sigma, ty) {
          NoChange => (sigma, None)
          Changed((sigma, ty2)) => (sigma, Some(ty2))
        }
      } else {
        (sigma, None)
      }
      match (b2, ty2) {
        (None, None) => NoChange
        (Some(b2), None) => Changed((sigma, NLocalDef(id, r, b2, ty)))
        (None, Some(ty2)) => Changed((sigma, NLocalDef(id, r, b, ty2)))
        (Some(b2), Some(ty2)) => Changed((sigma, NLocalDef(id, r, b2, ty2)))
      }
    }
  }
}

///|
/// [bind_change_occurrences occs c]
fn tac_bind_change_occurrences(
  occs : @pretyping.OccurrencesExpr,
  c : @pretyping.ConstrPattern?,
) -> (@pretyping.Occurrences, @pretyping.ConstrPattern)? raise {
  match c {
    None => None
    Some(c) => Some(out_with_occurrences((occs, c)))
  }
}

///|
/// Tactic reduction modulo evars (for universes essentially):
/// [e_change_in_concl ~cast ~check (redfun, sty)]
fn tac_e_change_in_concl(
  cast~ : Bool,
  check~ : Bool,
  redfun_sty : (@pretyping.ChangeFunction, @kernel.CastKind),
) -> @engine.Tactic[Unit] {
  let (redfun, sty) = redfun_sty
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    match redfun(env, sigma, concl) {
      NoChange => @engine.tcl_unit(())
      Changed((sigma, c2)) =>
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          convert_concl(cast~, check~, c2, sty),
        )
    }
  })
}

///|
/// [e_change_in_hyp ~check ~reorder redfun (id, where)]
fn tac_e_change_in_hyp(
  check~ : Bool,
  reorder~ : Bool,
  redfun : TacDeepChangeFunction,
  hyploc : @pretyping.HypLocation,
) -> @engine.Tactic[Unit] {
  let (id, where_) = hyploc
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let hyp = @proofs.pf_get_hyp(id, gl)
    match tac_e_pf_change_decl(redfun, where_, gl.env(), sigma, hyp) {
      NoChange => @engine.tcl_unit(())
      Changed((sigma, c)) =>
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          convert_hyp(check~, reorder~, c),
        )
    }
  })
}

///|
/// [e_change_option ~check ~reorder (redfun, sty) where]
fn tac_e_change_option(
  check~ : Bool,
  reorder~ : Bool,
  redfun_sty : (@pretyping.ChangeFunction, @kernel.CastKind),
  where_ : @pretyping.GoalLocation,
) -> @engine.Tactic[Unit] {
  match where_ {
    None => tac_e_change_in_concl(cast=true, check~, redfun_sty)
    Some(id) => {
      let redfun0 = redfun_sty.0
      let redfun : TacDeepChangeFunction = (_, env, sigma, c) => redfun0(
        env,
        sigma,
        c,
      )
      tac_e_change_in_hyp(check~, reorder~, redfun, id)
    }
  }
}

///|
/// [hyp_conversion]
#derive(Eq)
enum TacHypConversion {
  /// Arbitrary conversion
  AnyHypConv
  /// Does not introduce new dependencies on variables
  StableHypConv
  /// Same as above plus no dependence on the named environment
  LocalHypConv
}

///|
/// [e_change_in_hyps ~nofail ~check ~reorder f args]
fn[A] tac_e_change_in_hyps(
  nofail~ : Bool,
  check~ : Bool,
  reorder~ : TacHypConversion,
  f : (A) -> (String, TacDeclChangeFunction) raise,
  args : @list.List[A],
) -> @engine.Tactic[Unit] {
  match args {
    Empty => @engine.tcl_unit(())
    More(_, ..) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (env, sigma) = match reorder {
          LocalHypConv => {
            // If the reduction function is known not to depend on the named
            // context, then we can perform it in parallel.
            let mut reds : @sorted_map.SortedMap[
              String,
              @list.List[TacDeclChangeFunction],
            ] = @sorted_map.SortedMap::empty()
            for arg in args {
              let (id, redfun) = f(arg)
              let old = match reds.get(id) {
                Some(l) => l
                None => @list.List([])
              }
              reds = reds.insert(id, old.prepend(redfun))
            }
            let evdref = Ref(sigma)
            let map = (status : @kernel.VarStatus, d : @kernel.NamedDecl) => {
              let id = d.id()
              match reds.get(id) {
                Some(reds) => {
                  let d = @engine.of_named_decl(d)
                  // List.fold_right fold reds (sigma, d)
                  let mut acc = (sigma, d)
                  for redfun in reds.to_array().rev() {
                    let (sigma, d) = acc
                    acc = match redfun(env, sigma, d) {
                      NoChange => (sigma, d)
                      Changed((sigma, d)) => (sigma, d)
                    }
                  }
                  let (sigma, d) = acc
                  evdref.val = sigma
                  (status, @engine.Unsafe::to_named_decl(d))
                }
                None => (status, d)
              }
            }
            let sign = env.named_context_val().map(map)
            let env = env.reset_with_named_context(sign)
            (env, evdref.val)
          }
          StableHypConv | AnyHypConv => {
            let reorder = reorder == AnyHypConv
            let mut acc = (env, sigma)
            for arg in args {
              let (env, sigma) = acc
              let (id, redfun) = f(arg)
              let hyp = match @engine.lookup_named(id, env) {
                Some(hyp) => hyp
                None => raise @proofs.RefinerError(env, sigma, NoSuchHyp(id))
              }
              acc = match redfun(env, sigma, hyp) {
                NoChange => (env, sigma)
                Changed((sigma2, d)) => {
                  let sign = @proofs.convert_hyp(
                    check~,
                    reorder~,
                    env,
                    sigma2,
                    d,
                  ) catch {
                    @proofs.SelfReferringHyp(_) if nofail => None
                    e => raise e
                  } noraise {
                    sign => Some(sign)
                  }
                  match sign {
                    Some(sign) => (env.reset_with_named_context(sign), sigma2)
                    None => (env, sigma)
                  }
                }
              }
            }
            acc
          }
        }
        let ty = gl.concl()
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @proofs.refine_with_principal(typecheck=false, sigma => {
            let (sigma, ev) = @engine.new_evar(env, sigma, ty)
            (sigma, ev, Some(@engine.dest_evar(sigma, ev).0))
          }),
        )
      })
  }
}

///|
/// Same as [reduct_in_concl] but the reduction function can update the
/// evar map.
pub fn e_reduct_in_concl(
  cast~ : Bool,
  check~ : Bool,
  redfun_sty : (ETacticReduction, @kernel.CastKind),
) -> @engine.Tactic[Unit] {
  let (redfun0, sty) = redfun_sty
  let redfun : @pretyping.ChangeFunction = (env, sigma, c) => Changed(
    redfun0(env, sigma, c),
  )
  tac_e_change_in_concl(cast~, check~, (redfun, sty))
}

///|
/// [reduct_in_concl ~cast ~check (red_fun, kind)] applies the reduction
/// function [red_fun] to the conclusion.
pub fn reduct_in_concl(
  cast~ : Bool,
  check~ : Bool,
  redfun_sty : (TacticReduction, @kernel.CastKind),
) -> @engine.Tactic[Unit] {
  let (redfun0, sty) = redfun_sty
  let redfun : @pretyping.ChangeFunction = (env, sigma, c) => Changed(
    (sigma, redfun0(env, sigma, c)),
  )
  tac_e_change_in_concl(cast~, check~, (redfun, sty))
}

///|
/// [e_reduct_in_hyp ~check ~reorder redfun (id, where)]
fn tac_e_reduct_in_hyp(
  check~ : Bool,
  reorder~ : Bool,
  redfun0 : ETacticReduction,
  hyploc : @pretyping.HypLocation,
) -> @engine.Tactic[Unit] {
  let redfun : TacDeepChangeFunction = (_, env, sigma, c) => Changed(
    redfun0(env, sigma, c),
  )
  tac_e_change_in_hyp(check~, reorder~, redfun, hyploc)
}

///|
/// [reduct_in_hyp ~check ~reorder red_fun hyp] applies the reduction
/// function [red_fun] in hypothesis [hyp].
pub fn reduct_in_hyp(
  check~ : Bool,
  reorder~ : Bool,
  redfun0 : TacticReduction,
  hyploc : @pretyping.HypLocation,
) -> @engine.Tactic[Unit] {
  let redfun : TacDeepChangeFunction = (_, env, sigma, c) => Changed(
    (sigma, redfun0(env, sigma, c)),
  )
  tac_e_change_in_hyp(check~, reorder~, redfun, hyploc)
}

///|
/// [e_reduct_option ~check redfun where]
fn tac_e_reduct_option(
  check~ : Bool,
  redfun : (ETacticReduction, @kernel.CastKind),
  where_ : @pretyping.GoalLocation,
) -> @engine.Tactic[Unit] {
  match where_ {
    Some(id) => tac_e_reduct_in_hyp(check~, reorder=check, redfun.0, id)
    None => e_reduct_in_concl(cast=true, check~, redfun)
  }
}

///|
/// [reduct_option] combines the behaviour of [reduct_in_hyp] and
/// [reduct_in_concl]. If reducing in the conclusion it will insert a cast.
pub fn reduct_option(
  check~ : Bool,
  redfun_sty : (TacticReduction, @kernel.CastKind),
  where_ : @pretyping.GoalLocation,
) -> @engine.Tactic[Unit] {
  let (redfun0, sty) = redfun_sty
  let redfun : ETacticReduction = (env, sigma, c) => (
    sigma,
    redfun0(env, sigma, c),
  )
  tac_e_reduct_option(check~, (redfun, sty), where_)
}

///|
/// [change_arg]
pub type ChangeArg = (@pretyping.PatvarMap, @kernel.Env, @engine.EvarMap) -> @pretyping.Change[
  (@engine.EvarMap, @kernel.Constr),
] raise

///|
/// [make_change_arg c]
pub fn make_change_arg(c : @kernel.Constr) -> ChangeArg {
  (pats, _env, sigma) => Changed(
    (sigma, @engine.Vars::replace_vars(sigma, @list.List(pats.to_array()), c)),
  ) // TODO (upstream): fast-path
}

///|
fn tac_is_partial_template_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> Bool {
  let (hd, args) = @engine.decompose_app_e(sigma, c)
  let ind : @kernel.Inductive? = match @engine.kind(sigma, hd) {
    Construct(cstr, _) => Some(cstr.ind)
    Ind(ind, _) => Some(ind)
    _ => None // VarRef, ConstRef, or DestKO
  }
  match ind {
    None => false
    Some(ind) => {
      let (mib, _) = @kernel.lookup_mind_specif(env, ind)
      match mib.mind_template {
        None => false
        Some(_) => args.length() < mib.mind_nparams
      }
    }
  }
}

///|
fn tac_check_types(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mayneedglobalcheck : Ref[Bool],
  deep : Bool,
  newc : @kernel.Constr,
  origc : @kernel.Constr,
) -> @engine.EvarMap raise {
  let t1 = @pretyping.get_type_of(env, sigma, newc)
  if deep {
    // When changing a partially applied template term in a context, one
    // must be careful to resynthetize the constraints as the implicit
    // levels from the arguments are not written in the term.
    if tac_is_partial_template_head(env, sigma, newc) ||
      tac_is_partial_template_head(env, sigma, origc) {
      mayneedglobalcheck.val = true
    }
    let t2 = @pretyping.get_type_of(env, sigma, origc)
    let (sigma, t2) = @pretyping.refresh_universes(
      onlyalg=true,
      Some(false),
      env,
      sigma,
      t2,
    )
    match @pretyping.infer_conv(pb=CUMUL, env, sigma, t1, t2) {
      None =>
        if @engine.is_sort_e(sigma, @pretyping.whd_all(env, sigma, t1)) &&
          @engine.is_sort_e(sigma, @pretyping.whd_all(env, sigma, t2)) {
          mayneedglobalcheck.val = true
          sigma
        } else {
          convert_incompatible_types(env, sigma, t2, t1)
        }
      Some(sigma) => sigma
    }
  } else if !@engine.is_sort_e(sigma, @pretyping.whd_all(env, sigma, t1)) {
    convert_not_a_type()
  } else {
    sigma
  }
}

///|
/// Now we introduce different instances of the previous tacticals:
/// [change_and_check cv_pb mayneedglobalcheck deep t env sigma c]
fn tac_change_and_check(
  cv_pb : @kernel.ConvPb,
  mayneedglobalcheck : Ref[Bool],
  deep : Bool,
  t : (@kernel.Env, @engine.EvarMap) -> @pretyping.Change[
    (@engine.EvarMap, @kernel.Constr),
  ] raise,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @pretyping.Change[(@engine.EvarMap, @kernel.Constr)] raise {
  match t(env, sigma) {
    NoChange => NoChange
    Changed((sigma, t2)) => {
      let sigma = tac_check_types(env, sigma, mayneedglobalcheck, deep, t2, c)
      match @pretyping.infer_conv(pb=cv_pb, env, sigma, t2, c) {
        None => not_convertible_terms(env, sigma, c, t2)
        Some(sigma) => Changed((sigma, t2))
      }
    }
  }
}

///|
/// Use cumulativity only if changing the conclusion not a subterm:
/// [change_on_subterm ~check cv_pb deep t where env sigma c]
fn tac_change_on_subterm(
  check~ : Bool,
  cv_pb : @kernel.ConvPb,
  deep : Bool,
  t : ChangeArg,
  where_ : (@pretyping.Occurrences, @pretyping.ConstrPattern)?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @pretyping.Change[(@engine.EvarMap, @kernel.Constr)] raise {
  let mayneedglobalcheck = Ref(false)
  let empty : @pretyping.PatvarMap = @sorted_map.SortedMap::empty()
  let ans = match where_ {
    None =>
      if check {
        tac_change_and_check(
          cv_pb,
          mayneedglobalcheck,
          deep,
          (env, sigma) => t(empty, env, sigma),
          env,
          sigma,
          c,
        )
      } else {
        t(empty, env, sigma)
      }
    Some(occl) => {
      let f = (subst : @pretyping.PatvarMap) => {
        let g : @pretyping.ChangeFunction = if check {
          (env, sigma, c) => tac_change_and_check(
            CONV,
            mayneedglobalcheck,
            true,
            (env, sigma) => t(subst, env, sigma),
            env,
            sigma,
            c,
          )
        } else {
          (env, sigma, _c) => t(subst, env, sigma)
        }
        g
      }
      @pretyping.e_contextually(false, occl, f)(env, sigma, c)
    }
  }
  match ans {
    NoChange => NoChange
    Changed((sigma, c)) => {
      let sigma = if mayneedglobalcheck.val {
        @pretyping.type_of(env, sigma, c).0 catch {
          e =>
            if @lib.CErrors::noncritical(e) {
              replacement_ill_typed(e)
            } else {
              raise e
            }
        }
      } else {
        sigma
      }
      Changed((sigma, c))
    }
  }
}

///|
/// [change_in_concl ~check where change_fun] changes the conclusion (or
/// subterms of the conclusion) using the change function [change_fun].
pub fn change_in_concl(
  check~ : Bool,
  occl : (@pretyping.Occurrences, @pretyping.ConstrPattern)?,
  t : ChangeArg,
) -> @engine.Tactic[Unit] {
  // No need to check in e_change_in_concl, the check is done in
  // change_on_subterm
  tac_e_change_in_concl(
    cast=false,
    check=false,
    (
      (env, sigma, c) => tac_change_on_subterm(
        check~,
        CUMUL,
        false,
        t,
        occl,
        env,
        sigma,
        c,
      ),
      DEFAULTcast,
    ),
  )
}

///|
/// [change_in_hyp ~check where change_fun hyp] is analogous to
/// [change_in_concl] but works on the hypothesis [hyp].
pub fn change_in_hyp(
  check~ : Bool,
  occl : (@pretyping.Occurrences, @pretyping.ConstrPattern)?,
  t : ChangeArg,
  id : @pretyping.HypLocation,
) -> @engine.Tactic[Unit] {
  // Same as above
  tac_e_change_in_hyp(
    check=false,
    reorder=check,
    (x, env, sigma, c) => tac_change_on_subterm(
      check~,
      CONV,
      x,
      t,
      occl,
      env,
      sigma,
      c,
    ),
    id,
  )
}

///|
/// [concrete_clause_of enum_hyps cl]
fn tac_concrete_clause_of(
  enum_hyps : () -> @list.List[String],
  cl : @pretyping.Clause,
) -> @list.List[(String, @pretyping.OccurrencesExpr, @pretyping.HypLocationFlag)] {
  match cl.onhyps {
    None => enum_hyps().map(id => (id, AllOccurrences, InHyp))
    Some(l) => l.map(x => (x.0.1, x.0.0, x.1))
  }
}

///|
/// [change ~check where change_fun clause] applies the change function
/// [change_fun].
pub fn change(
  check~ : Bool,
  chg : @pretyping.ConstrPattern?,
  c : ChangeArg,
  cls : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = tac_concrete_clause_of(() => @proofs.pf_ids_of_hyps(gl), cls)
    let f = (h : (String, @pretyping.OccurrencesExpr, @pretyping.HypLocationFlag)) => {
      let (id, occs, where_) = h
      let occl = tac_bind_change_occurrences(occs, chg)
      let redfun : TacDeepChangeFunction = (deep, env, sigma, t) => tac_change_on_subterm(
        check~,
        CONV,
        deep,
        c,
        occl,
        env,
        sigma,
        t,
      )
      let redfun : TacDeclChangeFunction = (env, sigma, d) => tac_e_pf_change_decl(
        redfun,
        where_,
        env,
        sigma,
        d,
      )
      (id, redfun)
    }
    let reorder = if check { AnyHypConv } else { StableHypConv }
    let nofail = cls.onhyps is None
    // Don't check, we do it already in [change_on_subterm].
    let rest = tac_e_change_in_hyps(nofail~, check=false, reorder~, f, hyps)
    let first = match cls.concl_occs {
      NoOccurrences => @engine.tcl_unit(())
      occs =>
        change_in_concl(check~, tac_bind_change_occurrences(occs, chg), c)
    }
    @engine.tcl_then(first, rest)
  })
}

///|
/// [change_concl new_concl] replaces the conclusion with [new_concl].
pub fn change_concl(t : @kernel.Constr) -> @engine.Tactic[Unit] {
  change_in_concl(check=true, None, make_change_arg(t))
}

///|
fn tac_red_product_exn(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  match @pretyping.red_product(env, sigma, c) {
    None => @lib.CErrors::user_err(@lib.str("No head constant to reduce."))
    Some(c) => c
  }
}

// Pour usage interne (le niveau User est pris en compte par reduce)

///|
/// [red_in_concl] reduces the conclusion using the [red] reduction strategy.
pub fn red_in_concl() -> @engine.Tactic[Unit] {
  reduct_in_concl(cast=true, check=false, (tac_red_product_exn, DEFAULTcast))
}

///|
/// [red_in_hyp hyp] reduces hypothesis [hyp] using [red].
pub fn red_in_hyp(hyp : @pretyping.HypLocation) -> @engine.Tactic[Unit] {
  reduct_in_hyp(check=false, reorder=false, tac_red_product_exn, hyp)
}

///|
/// [red_option loc] reduces the hypothesis or conclusion [loc] using [red].
pub fn red_option(loc : @pretyping.GoalLocation) -> @engine.Tactic[Unit] {
  reduct_option(check=false, (tac_red_product_exn, DEFAULTcast), loc)
}

///|
/// [hnf_in_concl] reduces the conclusion to head normal form.
pub fn hnf_in_concl() -> @engine.Tactic[Unit] {
  reduct_in_concl(cast=true, check=false, (
    (env, sigma, c) => @pretyping.hnf_constr(env, sigma, c),
    DEFAULTcast,
  ))
}

///|
/// [hnf_in_hyp hyp] reduces hypothesis [hyp] to head normal form.
pub fn hnf_in_hyp(hyp : @pretyping.HypLocation) -> @engine.Tactic[Unit] {
  reduct_in_hyp(
    check=false,
    reorder=false,
    (env, sigma, c) => @pretyping.hnf_constr(env, sigma, c),
    hyp,
  )
}

///|
/// [hnf_option loc]
pub fn hnf_option(loc : @pretyping.GoalLocation) -> @engine.Tactic[Unit] {
  reduct_option(
    check=false,
    ((env, sigma, c) => @pretyping.hnf_constr(env, sigma, c), DEFAULTcast),
    loc,
  )
}

///|
/// [simpl_in_concl] reduces the conclusion using [simpl].
pub fn simpl_in_concl() -> @engine.Tactic[Unit] {
  reduct_in_concl(cast=true, check=false, (
    (env, sigma, c) => @pretyping.simpl(env, sigma, c),
    DEFAULTcast,
  ))
}

///|
/// [simpl_in_hyp hyp]
pub fn simpl_in_hyp(hyp : @pretyping.HypLocation) -> @engine.Tactic[Unit] {
  reduct_in_hyp(
    check=false,
    reorder=false,
    (env, sigma, c) => @pretyping.simpl(env, sigma, c),
    hyp,
  )
}

///|
/// [simpl_option loc]
pub fn simpl_option(loc : @pretyping.GoalLocation) -> @engine.Tactic[Unit] {
  reduct_option(
    check=false,
    ((env, sigma, c) => @pretyping.simpl(env, sigma, c), DEFAULTcast),
    loc,
  )
}

///|
/// [normalise_in_concl] reduces the conclusion to normal form.
pub fn normalise_in_concl() -> @engine.Tactic[Unit] {
  reduct_in_concl(cast=true, check=false, (
    (env, sigma, c) => @pretyping.compute(env, sigma, c),
    DEFAULTcast,
  ))
}

///|
/// [normalise_in_hyp hyp]
pub fn normalise_in_hyp(hyp : @pretyping.HypLocation) -> @engine.Tactic[Unit] {
  reduct_in_hyp(
    check=false,
    reorder=false,
    (env, sigma, c) => @pretyping.compute(env, sigma, c),
    hyp,
  )
}

///|
/// [normalise_option loc]
pub fn normalise_option(loc : @pretyping.GoalLocation) -> @engine.Tactic[Unit] {
  reduct_option(
    check=false,
    ((env, sigma, c) => @pretyping.compute(env, sigma, c), DEFAULTcast),
    loc,
  )
}

///|
/// [normalise_vm_in_concl] reduces the conclusion to normal form using VM
/// compute.
pub fn normalise_vm_in_concl() -> @engine.Tactic[Unit] {
  reduct_in_concl(cast=true, check=false, (
    (env, sigma, c) => cbv_vm(env, sigma, c),
    VMcast,
  ))
}

///|
/// [unfold_in_concl cs] unfolds a list of constants [cs] in the conclusion.
pub fn unfold_in_concl(
  loccname : @list.List[(@pretyping.Occurrences, @pretyping.EvaluableRef)],
) -> @engine.Tactic[Unit] {
  reduct_in_concl(cast=true, check=false, (
    (env, sigma, c) => @pretyping.unfoldn(loccname, env, sigma, c),
    DEFAULTcast,
  ))
}

///|
/// [unfold_in_hyp cs hyp]
pub fn unfold_in_hyp(
  loccname : @list.List[(@pretyping.Occurrences, @pretyping.EvaluableRef)],
  hyp : @pretyping.HypLocation,
) -> @engine.Tactic[Unit] {
  reduct_in_hyp(
    check=false,
    reorder=false,
    (env, sigma, c) => @pretyping.unfoldn(loccname, env, sigma, c),
    hyp,
  )
}

///|
/// [unfold_option cs loc]
pub fn unfold_option(
  loccname : @list.List[(@pretyping.Occurrences, @pretyping.EvaluableRef)],
  loc : @pretyping.GoalLocation,
) -> @engine.Tactic[Unit] {
  reduct_option(
    check=false,
    (
      (env, sigma, c) => @pretyping.unfoldn(loccname, env, sigma, c),
      DEFAULTcast,
    ),
    loc,
  )
}

///|
/// [pattern_option [(occs1, t1); ...] loc] implements the [pattern] user
/// tactic.
pub fn pattern_option(
  l : @list.List[(@pretyping.Occurrences, @kernel.Constr)],
  loc : @pretyping.GoalLocation,
) -> @engine.Tactic[Unit] {
  tac_e_change_option(
    check=false,
    reorder=false,
    (@pretyping.pattern_occs(l), DEFAULTcast),
    loc,
  )
}

// The main reduction function -------------------------------------------------

///|
fn tac_is_local_flag(
  env : @kernel.Env,
  flags : GlobRedFlag[@pretyping.EvaluableRef],
) -> Bool {
  if flags.r_delta {
    false
  } else {
    flags.r_const.all(r => match r {
      EvalVarRef(_) => false
      EvalConstRef(c) => env.vars_of_global(ConstRef(c)).is_empty()
      EvalProjectionRef(_) => false // FIXME (upstream)
    })
  }
}

///|
fn tac_is_local_unfold(
  env : @kernel.Env,
  flags : @list.List[(@pretyping.OccurrencesGen[Int], @pretyping.EvaluableRef)],
) -> Bool {
  flags.all(oc => match oc.1 {
    EvalVarRef(_) => false
    EvalConstRef(c) => env.vars_of_global(ConstRef(c)).is_empty()
    EvalProjectionRef(_) => false // FIXME (upstream)
  })
}

///|
/// [change_of_red_expr_val ?occs redexp]
fn tac_change_of_red_expr_val(
  occs? : (@pretyping.Occurrences, Int),
  redexp : RedExprVal,
) -> (@pretyping.ChangeFunction, @kernel.CastKind) raise {
  let (redfun, kind) = reduction_of_red_expr_val(occs?, redexp)
  let redfun : @pretyping.ChangeFunction = (env, sigma, c) => Changed(
    redfun(env, sigma, c),
  ) // TODO (upstream): fast-path
  (redfun, kind)
}

///|
/// [reduce redexp cl]
pub fn reduce(redexp : RedExpr, cl : @pretyping.Clause) -> @engine.Tactic[Unit] {
  let trace = (env : @kernel.Env, sigma : @engine.EvarMap) => {
    let pr_c : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @lib.Pp raise = (
      env,
      sigma,
      c,
    ) => @printing.pr_econstr_env(env, sigma, c)
    let pr_lc : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @lib.Pp raise = (
      env,
      sigma,
      c,
    ) => @printing.pr_leconstr_env(env, sigma, c)
    let pr_ref : (@pretyping.EvaluableRef) -> @lib.Pp raise = e => @printing.pr_evaluable_reference(
      env, e,
    )
    let pr_pat : (@kernel.Env, @engine.EvarMap, @pretyping.ConstrPattern) -> @lib.Pp raise = (
      env,
      sigma,
      p,
    ) => @printing.pr_constr_pattern_env(env, sigma, p)
    let pr_var : (Int) -> @lib.Pp raise = i => @lib.int(i)
    let pr_user : (
      @kernel.Env,
      @engine.EvarMap,
      UserRedExpr[@pretyping.GLevel],
    ) -> @lib.Pp raise = (env, sigma, u) => pr_glob_user_red_expr(env, sigma, u)
    let pr = (pr_c, pr_lc, pr_ref, pr_pat, pr_var, pr_user)
    @lib.hov(
      2,
      pr_red_expr_env(env, sigma, pr, s => @lib.str(s), redexp) catch {
        e => @lib.CErrors::print(e)
      },
    )
  }
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let hyps = tac_concrete_clause_of(() => @proofs.pf_ids_of_hyps(gl), cl)
    let nbcl = (if cl.concl_occs is NoOccurrences { 0 } else { 1 }) +
      hyps.length()
    let check = match redexp {
      Fold(_) | Pattern(_) => true
      _ => false
    }
    let reorder = match redexp {
      Fold(_) | Pattern(_) => AnyHypConv
      Simpl(flags, _) | Cbv(flags) | Cbn(flags) | Lazy(flags) =>
        if tac_is_local_flag(env, flags) {
          LocalHypConv
        } else {
          StableHypConv
        }
      Unfold(flags) =>
        if tac_is_local_unfold(env, flags) {
          LocalHypConv
        } else {
          StableHypConv
        }
      Red | Hnf | CbvVm(_) | CbvNative(_) => StableHypConv
      ExtraRedExpr(_) => StableHypConv // Should we be that lenient ?
      UserRed(_) => AnyHypConv // TODO (upstream): ask it in the API
    }
    let redexp = eval_red_expr(env, redexp)
    let f = (h : (String, @pretyping.OccurrencesExpr, @pretyping.HypLocationFlag)) => {
      let (id, occs, where_) = h
      let occs = out_occurrences(occs)
      let (redfun, _) = tac_change_of_red_expr_val(occs=(occs, nbcl), redexp)
      let redfun : TacDeepChangeFunction = (_, env, sigma, c) => redfun(
        env, sigma, c,
      )
      let redfun : TacDeclChangeFunction = (env, sigma, d) => tac_e_pf_change_decl(
        redfun, where_, env, sigma, d,
      )
      (id, redfun)
    }
    let nofail = cl.onhyps is None
    let rest = tac_e_change_in_hyps(nofail~, check~, reorder~, f, hyps)
    let first = match cl.concl_occs {
      NoOccurrences => @engine.tcl_unit(())
      occs => {
        let occs = out_occurrences(occs)
        let redfun = tac_change_of_red_expr_val(occs=(occs, nbcl), redexp)
        tac_e_change_in_concl(cast=true, check~, redfun)
      }
    }
    @engine.PvTrace::name_tactic(
      () => trace(env, sigma),
      @engine.tcl_then(first, rest),
    )
  })
}

///|
/// [unfold_constr x] unfolds all occurences of [x] in the conclusion.
pub fn unfold_constr(gr : @kernel.GlobRef) -> @engine.Tactic[Unit] raise {
  match gr {
    ConstRef(sp) =>
      unfold_in_concl(@list.List([(AllOccurrences, EvalConstRef(sp))]))
    VarRef(id) => unfold_in_concl(@list.List([(AllOccurrences, EvalVarRef(id))]))
    _ => not_unfoldable()
  }
}
