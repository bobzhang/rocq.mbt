// Port of vernac/declare.ml, fifth part: the modules [Internal] (namespace
// [DeclareInternal::]) and [Obls] (namespace [Obls::], the user-level
// obligation commands), and the final aliases of declare.ml. See
// declare.mbt for the names and deviations.
//
// Deviations:
// - [Internal.Constant.t] is [DclConstantObj]; [Internal.Constant.tag] and
//   [Internal.Constant.kind] are [DeclareInternal::constant_tag] and
//   [DeclareInternal::constant_kind]; [Internal.objVariable] is
//   [DeclareInternal::obj_variable].
// - The reference [Obls.default_tactic] is returned by
//   [Obls::default_tactic()].
// - [Obls.fixpoint_kind] is [OblsFixpointKind] (declare_part3.mbt).

// Internal --------------------------------------------------------------------

///|
/// [Declare.Internal]: for internal support, do not use.
pub enum DeclareInternal {}

///|
/// [Internal.Constant.tag]
pub fn DeclareInternal::constant_tag() -> @clib.DynTag[(String, DclConstantObj)] {
  dcl_obj_constant
}

///|
/// [Internal.Constant.kind obj]
pub fn DeclareInternal::constant_kind(
  obj : DclConstantObj,
) -> @interp.LogicalKind {
  obj.cst_kind
}

///|
/// [Internal.objVariable]
pub fn DeclareInternal::obj_variable() -> @clib.DynTag[String] {
  dcl_obj_variable
}

///|
/// [Internal.export_side_effects eff]: makes the side effects [eff] global.
/// This usually happens at the end of a proof (during Qed or Defined), but
/// one may need to declare them by hand, for example because the tactic was
/// run as part of a command.
pub fn DeclareInternal::export_side_effects(
  eff : @engine.SideEffects,
) -> Unit raise {
  dcl_export_side_effects(dcl_side_eff_make(eff))
}

///|
/// [Internal.register_side_effects pf]
pub fn DeclareInternal::register_side_effects(
  pf : DeclareProof,
) -> DeclareProof raise {
  let (proof, eff) = dcl_register_side_effects(pf.proof)
  let sideff = dcl_side_eff_concat(eff, pf.sideff)
  { ..pf, proof, sideff, }
}

// Obls ------------------------------------------------------------------------

///|
/// [Declare.Obls]: Rocq's Program mode support (user-level commands on
/// obligations).
pub enum Obls {}

///|
/// [Obls.reduce c]
fn dcl_obls_reduce(c : @kernel.Constr) -> @kernel.Constr raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @pretyping.clos_norm_flags(@kernel.red_betaiota, env, sigma, c)
}

///|
fn dcl_explain_no_obligations(n : String?) -> @lib.Pp {
  match n {
    Some(ident) => @lib.str("No obligations for program ") + @lib.str(ident)
    None => @lib.str("No obligations remaining")
  }
}

///|
/// [Error.no_obligations n]
fn[A] dcl_error_no_obligations(n : String?) -> A raise {
  @lib.CErrors::user_err(dcl_explain_no_obligations(n))
}

///|
/// [Error.ambiguous_program id ids]
fn[A] dcl_error_ambiguous_program(
  id : String,
  ids : @list.List[String],
) -> A raise {
  @lib.CErrors::user_err(
    @lib.str("More than one program with unsolved obligations: ") +
    @lib.prlist(x => @lib.str(x), ids) +
    @lib.str("; use the \"of\" clause to specify, as in \"Obligation 1 of ") +
    @lib.str(id) +
    @lib.str("\""),
  )
}

///|
/// [Error.unknown_obligation num]
fn[A] dcl_error_unknown_obligation(num : Int32) -> A raise {
  @lib.CErrors::user_err(
    @lib.str("Unknown obligation number " + (num + 1).to_string()),
  )
}

///|
/// [Error.already_solved num]
fn[A] dcl_error_already_solved(num : Int32) -> A raise {
  @lib.CErrors::user_err(
    @lib.str("Obligation ") + @lib.int(num) + @lib.str(" already solved."),
  )
}

///|
/// [Error.depends num rem]
fn[A] dcl_error_depends(num : Int32, rem : @list.List[Int32]) -> A raise {
  @lib.CErrors::user_err(
    @lib.str("Obligation ") +
    @lib.int(num) +
    @lib.str(" depends on obligation(s) ") +
    @lib.pr_sequence(x => @lib.int(x + 1), rem),
  )
}

///|
let dcl_obls_default_tactic : Ref[@engine.Tactic[Unit]] = Ref(
  @engine.tcl_unit(()),
)

///|
/// [Obls.default_tactic]: the reference holding the default tactic used to
/// solve obligations.
pub fn Obls::default_tactic() -> Ref[@engine.Tactic[Unit]] {
  dcl_obls_default_tactic
}

///|
fn dcl_subst_deps(
  expand : Bool,
  obls : Array[DclObligation],
  deps : @sorted_set.SortedSet[Int32],
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let osubst = dcl_obl_substitution(expand, obls, deps)
  dcl_replace_vars(osubst.map(x => (x.0, x.1.1)), t)
}

///|
fn dcl_subst_deps_obl(
  obls : Array[DclObligation],
  obl : DclObligation,
) -> DclObligation raise {
  let t2 = dcl_subst_deps(true, obls, obl.obl_deps, obl.obl_type)
  dcl_obligation_set_type(typ=t2, obl)
}

///|
fn dcl_is_defined(obls : Array[DclObligation], x : Int32) -> Bool {
  obls[x].obl_body is Some(_)
}

///|
/// [deps_remaining obls deps]: in decreasing order (fold prepending).
fn dcl_deps_remaining(
  obls : Array[DclObligation],
  deps : @sorted_set.SortedSet[Int32],
) -> @list.List[Int32] {
  let mut acc : @list.List[Int32] = @list.List([])
  for x in deps {
    if !dcl_is_defined(obls, x) {
      acc = acc.prepend(x)
    }
  }
  acc
}

///|
fn dcl_kind_of_obligation(
  o : @engine.ObligationDefinitionStatus,
) -> @interp.LogicalKind {
  match o {
    Define(false) | Expand => IsDefinition(Definition)
    _ => IsProof(Lemma)
  }
}

///|
/// Solve an obligation using tactics, return the corresponding proof term
let dcl_warn_solve_errored : @lib.WarnMsg[@lib.Pp] = @lib.CWarnings::create(
  name="solve_obligation_error",
  category=@lib.CoreCategories::tactics(),
  err => {
    @lib.seq([
      @lib.str("Solve Obligations tactic returned error: "),
      err,
      @lib.fnl(),
      @lib.str("This will become an error in the future"),
    ])
  },
)

///|
fn dcl_solve_by_tac(
  prg : ProgramDecl,
  obls : Array[DclObligation],
  i : Int32,
  tac : @engine.Tactic[Unit]?,
) -> (@kernel.Constr, @kernel.Constr, @engine.UState)? raise {
  let obl = obls[i]
  let obl = dcl_subst_deps_obl(obls, obl)
  let tac = match tac {
    Some(t) => t
    None =>
      match obl.obl_tac {
        Some(t) => t
        None => dcl_obls_default_tactic.val
      }
  }
  let uctx = prg.get_uctx()
  let uctx = uctx.update_sigma_univs(@library.Global::universes())
  let poly = prg.get_poly()
  try {
    let env = @library.Global::env()
    let typ = obl.obl_type
    // If the proof is open we absorb the error and leave the obligation open
    match @proofs.build_by_tactic_opt(env, uctx~, poly~, typ~, tac) {
      None => None
      Some((body, types, _univs, uctx)) => {
        @pretyping.control_only_guard(
          env,
          @engine.EvarMap::from_ustate(uctx),
          body,
        )
        Some((body, types, uctx))
      }
    }
  } catch {
    e =>
      match @lib.Loc::strip(e) {
        @tactics.FailError(_, s) => {
          let loc = obl.obl_location.0
          @lib.CErrors::user_err(loc?, s())
        }
        _ =>
          if @lib.CErrors::noncritical(e) {
            let err = @lib.CErrors::print(e)
            let loc = obl.obl_location.0
            dcl_warn_solve_errored.warn(err, loc?)
            None
          } else {
            raise e
          }
      }
  }
}

///|
fn dcl_solve_and_declare_by_tac(
  prg : ProgramDecl,
  obls : Array[DclObligation],
  i : Int32,
  tac : @engine.Tactic[Unit]?,
) -> ProgramDecl? raise {
  match dcl_solve_by_tac(prg, obls, i, tac) {
    None => None
    Some((t, ty, uctx)) => {
      let obl = obls[i]
      let (prg, obl2, _cst) = dcl_declare_obligation(
        prg,
        obl,
        body=t,
        types=Some(ty),
        uctx~,
      )
      obls[i] = obl2
      Some(prg)
    }
  }
}

///|
fn dcl_solve_obligation_by_tac(
  prg : ProgramDecl,
  obls : Array[DclObligation],
  i : Int32,
  tac : @engine.Tactic[Unit]?,
) -> ProgramDecl? raise {
  let obl = obls[i]
  match obl.obl_body {
    Some(_) => None
    None =>
      if dcl_deps_remaining(obls, obl.obl_deps).is_empty() {
        dcl_solve_and_declare_by_tac(prg, obls, i, tac)
      } else {
        None
      }
  }
}

///|
fn dcl_get_unique_prog(pm~ : OblState, prg : String?) -> ProgramDecl raise {
  match dcl_state_get_unique_open_prog(pm, prg) {
    Ok(prg) => prg
    Err(Empty) => dcl_error_no_obligations(None)
    Err(More(id, tail=_) as ids) => dcl_error_ambiguous_program(id, ids)
  }
}

///|
fn dcl_solve_prg_obligations(
  pm~ : OblState,
  prg : ProgramDecl,
  oblset? : @sorted_set.SortedSet[Int32],
  tac : @engine.Tactic[Unit]?,
) -> (OblState, DclProgress) raise {
  let { obls, remaining, } = prg.get_obligations()
  let mut rem = remaining
  let obls2 = obls.copy()
  let mut set : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  let use_set = match oblset {
    None => false
    Some(s) => {
      set = s
      true
    }
  }
  let mut prg = prg
  for i in 0..<obls2.length() {
    if !use_set || set.contains(i) {
      match dcl_solve_obligation_by_tac(prg, obls2, i, tac) {
        None => ()
        Some(prg2) => {
          let deps = dcl_dependencies(obls, i)
          set = set.union(deps)
          rem = rem - 1
          prg = prg2
        }
      }
    }
  }
  dcl_update_obls(pm~, prg, obls2, rem)
}

///|
fn dcl_auto_solve_obligations(
  pm~ : OblState,
  n : String?,
  oblset? : @sorted_set.SortedSet[Int32],
  tac : @engine.Tactic[Unit]?,
) -> (OblState, DclProgress) raise {
  dcl_msg_info_if_verbose(@lib.str("Solving obligations automatically..."))
  let prg = dcl_get_unique_prog(pm~, n)
  dcl_solve_prg_obligations(pm~, prg, oblset?, tac)
}

///|
fn dcl_solve_obligation(
  check_final? : DclOblCheckFinal,
  prg : ProgramDecl,
  num : Int32,
  tac : @tactics.GlobGenericTactic?,
) -> DeclareProof raise {
  let user_num = num + 1
  let { obls, .. } = prg.get_obligations()
  let obl = obls[num]
  let remaining = dcl_deps_remaining(obls, obl.obl_deps)
  if obl.obl_body is Some(_) {
    dcl_error_already_solved(user_num)
  }
  if !remaining.is_empty() {
    dcl_error_depends(user_num, remaining)
  }
  let obl = dcl_subst_deps_obl(obls, obl)
  let kind = dcl_kind_of_obligation(obl.obl_status.1)
  let evd = @engine.EvarMap::from_ustate(prg.get_uctx())
  let evd = evd.update_sigma_univs(@library.Global::universes())
  let auto : DclObligationResolver = (pm, n, oblset, tac) => {
    dcl_auto_solve_obligations(pm~, n, oblset~, tac).0
  }
  let proof_ending = {
    let name = prg.get_name()
    DclEndObligation({ name, num, auto, check_final, })
  }
  let cinfo = CInfo::make(
    loc?=dcl_fallback_loc(warn=false, obl.obl_name, None),
    name=obl.obl_name,
    typ=obl.obl_type,
  )
  let using_ = {
    let using_ = prg.get_using()
    let env = @library.Global::env()
    match using_ {
      None => None
      Some(u) =>
        Some(dcl_interp_proof_using_cinfo(env, evd, @list.List([cinfo]), u))
    }
  }
  let poly = prg.get_poly()
  let info = DeclareInfo::make(kind~, poly~)
  let lemma = dcl_start_core(cinfo~, info~, proof_ending~, using_?, evd)
  let lemma = DeclareProof::finish_late_init(lemma, NotRequired)
  let lemma = DeclareProof::by(
      @library.Global::env(),
      dcl_obls_default_tactic.val,
      lemma,
    ).0
  match tac {
    None => lemma
    Some(tac) => DeclareProof::set_endline_tactic(tac, lemma)
  }
}

///|
/// [Obls.solve_obligations ~pm n tac]: implements [Solve Obligations of
/// name with tac].
pub fn Obls::solve_obligations(
  pm~ : OblState,
  n : String?,
  tac : @engine.Tactic[Unit]?,
) -> OblState raise {
  let prg = dcl_get_unique_prog(pm~, n)
  dcl_solve_prg_obligations(pm~, prg, tac).0
}

///|
/// [Obls.solve_all_obligations ~pm tac]: implements [Solve All Obligations
/// with tac].
pub fn Obls::solve_all_obligations(
  pm~ : OblState,
  tac : @engine.Tactic[Unit]?,
) -> OblState raise {
  dcl_state_fold(pm, init=pm, f=(_k, v, pm) => {
    dcl_solve_prg_obligations(pm~, v, tac).0
  })
}

///|
/// [Obls.obligation (user_num, name) ~pm tac]: implements [Obligation n of
/// name with tac].
pub fn Obls::obligation(
  num_name : (Int32, String?),
  pm~ : OblState,
  tac : @tactics.GlobGenericTactic?,
) -> DeclareProof raise {
  let (user_num, name) = num_name
  let num = user_num - 1
  let prg = dcl_get_unique_prog(pm~, name)
  let { obls, .. } = prg.get_obligations()
  if num >= 0 && num < obls.length() {
    let obl = obls[num]
    match obl.obl_body {
      None => dcl_solve_obligation(prg, num, tac)
      Some(_) => dcl_error_already_solved(user_num)
    }
  } else {
    dcl_error_unknown_obligation(num)
  }
}

///|
/// Implements [Obligations of name]
fn dcl_show_single_obligation(
  i : Int32,
  name : String,
  obls : Array[DclObligation],
  x : DclObligation,
) -> Unit raise {
  let x = dcl_subst_deps_obl(obls, x)
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let msg = @lib.str("Obligation") +
    @lib.spc() +
    @lib.int(i + 1) +
    @lib.spc() +
    @lib.str("of") +
    @lib.spc() +
    @lib.str(name) +
    @lib.str(":") +
    @lib.spc() +
    @lib.hov(
      1,
      @printing.pr_constr_env(env, sigma, x.obl_type) +
      @lib.str(".") +
      @lib.fnl(),
    )
  @lib.Feedback::msg_info(msg)
}

///|
fn dcl_show_obligations_of_prg(
  msg~ : Bool = true,
  prg : ProgramDecl,
) -> Unit raise {
  let name = prg.get_name()
  let { obls, remaining, } = prg.get_obligations()
  let mut showed = 5
  if msg {
    @lib.Feedback::msg_info(
      @lib.int(remaining) + @lib.str(" obligation(s) remaining: "),
    )
  }
  for i, x in obls {
    match x.obl_body {
      None =>
        if showed > 0 {
          showed = showed - 1
          dcl_show_single_obligation(i, name, obls, x)
        }
      Some(_) => ()
    }
  }
}

///|
/// [Obls.show_obligations ~pm ?msg name]: implementation of the
/// [Obligations of id] command.
pub fn Obls::show_obligations(
  pm~ : OblState,
  msg~ : Bool = true,
  name : String?,
) -> Unit raise {
  let progs = match name {
    None => dcl_state_all(pm)
    Some(name) =>
      match dcl_state_find(pm, name) {
        Some(prg) => @list.List([prg])
        None => dcl_error_no_obligations(Some(name))
      }
  }
  for x in progs {
    dcl_show_obligations_of_prg(msg~, x)
  }
}

///|
/// [Obls.show_term ~pm name]: implementation of the [Preterm of id]
/// command.
pub fn Obls::show_term(pm~ : OblState, name : String?) -> @lib.Pp raise {
  let prg = dcl_get_unique_prog(pm~, name)
  ProgramDecl::show(prg)
}

///|
fn dcl_msg_generating_obl(name : String, obls : Array[DclObligation]) -> Unit {
  let len = obls.length()
  let info = @lib.str(name) + @lib.str(" has type-checked")
  @lib.Feedback::msg_info(
    if len == 0 {
      info + @lib.str(".")
    } else {
      info +
      @lib.str(", generating ") +
      @lib.int(len) +
      @lib.str(@clib.CString::plural(len, " obligation"))
    },
  )
}

///|
/// [Obls.add_definition ~pm ~info ~cinfo ~opaque ~uctx ?body ?tactic
/// ?reduce ?using ?obl_hook obls]: start a [Program Definition c] proof.
/// [uctx] [udecl] [impargs] [kind] [scope] [poly] etc... come from the
/// interpretation of the vernacular; [obligation_info] was generated by
/// [RetrieveObl]. It will return whether all the obligations were solved;
/// if so, it will also register [c] with the kernel.
pub fn Obls::add_definition(
  pm~ : OblState,
  info~ : DeclareInfo,
  cinfo~ : CInfo[@kernel.Constr],
  opaque_~ : Bool,
  uctx~ : @engine.UState,
  body? : @kernel.Constr,
  tactic? : @engine.Tactic[Unit],
  reduce~ : (@kernel.Constr) -> @kernel.Constr raise = c => dcl_obls_reduce(c),
  using_? : SectionSubsetExpr,
  obl_hook? : DeclareHookG[OblState],
  obls : ObligationInfo,
) -> OblState raise {
  let prg = ProgramDecl::make(
    info~,
    cinfo~,
    body~,
    opaque_~,
    uctx~,
    reduce~,
    deps=@list.List([]),
    possible_guard=None,
    obl_hook?,
    using_?,
    obls,
  )
  let name = cinfo.get_name()
  let { obls, .. } = prg.get_obligations()
  if obls.length() == 0 {
    @lib.Flags::if_verbose(o => dcl_msg_generating_obl(name, o), obls)
    let (pm, _cst) = dcl_obls_declare_definition(pm~, prg)
    pm
  } else {
    @lib.Flags::if_verbose(o => dcl_msg_generating_obl(name, o), obls)
    let pm = dcl_state_add(pm, name, prg)
    let (pm, res) = dcl_auto_solve_obligations(pm~, Some(name), tactic)
    match res {
      DclRemain =>
        if !@lib.quiet.val {
          Obls::show_obligations(pm~, msg=false, Some(name))
        }
      DclDependent | DclDefined => ()
    }
    pm
  }
}

///|
/// [Obls.add_mutual_definitions ~pm ~info ~cinfo ~opaque ~uctx ~bodies
/// ~possible_guard ?tactic ?reduce ?using ?obl_hook obls]: start a
/// [Program Fixpoint] declaration, similar to the above, except it takes a
/// list now.
pub fn Obls::add_mutual_definitions(
  pm~ : OblState,
  info~ : DeclareInfo,
  cinfo~ : @list.List[CInfo[@kernel.Constr]],
  opaque_~ : Bool,
  uctx~ : @engine.UState,
  bodies~ : @list.List[@kernel.Constr],
  possible_guard~ : (@pretyping.PossibleGuard, @list.List[@kernel.Relevance]),
  tactic? : @engine.Tactic[Unit],
  reduce~ : (@kernel.Constr) -> @kernel.Constr raise = c => dcl_obls_reduce(c),
  using_? : SectionSubsetExpr,
  obl_hook? : DeclareHookG[OblState],
  obls : @list.List[ObligationInfo],
) -> OblState raise {
  let deps = cinfo.map(c => c.get_name())
  if cinfo.length() != bodies.length() || cinfo.length() != obls.length() {
    abort("List.fold_left3: lists of different lengths")
  }
  let bodies = bodies.to_array()
  let obls = obls.to_array()
  let mut pm = pm
  for i, c in cinfo {
    let prg = ProgramDecl::make(
      info~,
      cinfo=c,
      opaque_~,
      body=Some(bodies[i]),
      uctx~,
      deps~,
      possible_guard=Some(possible_guard),
      reduce~,
      obl_hook?,
      using_?,
      obls[i],
    )
    pm = dcl_state_add(pm, c.get_name(), prg)
  }
  let mut finished = false
  for x in deps {
    if !finished {
      let (pm2, res) = dcl_auto_solve_obligations(pm~, Some(x), tactic)
      pm = pm2
      match res {
        // If one definition is turned into a constant, the whole block is
        // defined.
        DclDefined => finished = true
        DclDependent | DclRemain => finished = false
      }
    }
  }
  pm
}

///|
/// [first i such that obls.(i) is open and has no remaining dependency]
fn dcl_find_open_obligation(obls : Array[DclObligation]) -> Int32? {
  for i, x in obls {
    if x.obl_body is None && dcl_deps_remaining(obls, x.obl_deps).is_empty() {
      return Some(i)
    }
  }
  None
}

///|
/// [admit_prog ~pm prg]
fn dcl_admit_prog(pm~ : OblState, prg : ProgramDecl) -> OblState raise {
  let mut pm = pm
  let mut prg = prg
  while true {
    let { obls, .. } = prg.get_obligations()
    let i = match dcl_find_open_obligation(obls) {
      Some(i) => i
      None =>
        @lib.CErrors::anomaly(@lib.str("Could not find a solvable obligation."))
    }
    let proof = dcl_solve_obligation(prg, i, None)
    pm = DeclareProof::save_admitted(pm~, proof~)
    match dcl_state_find(pm, prg.get_name()) {
      Some(prg2) => prg = prg2
      None => break
    }
  }
  pm
}

///|
fn dcl_admit_all_obligations(pm~ : OblState) -> OblState raise {
  let mut pm = pm
  while true {
    let prg = dcl_state_first_pending(pm)
    match prg {
      None => break
      Some(prg) => pm = dcl_admit_prog(pm~, prg)
    }
  }
  pm
}

///|
/// [Obls.admit_obligations ~pm name]: implementation of the [Admit
/// Obligations of id] command.
pub fn Obls::admit_obligations(
  pm~ : OblState,
  name : String?,
) -> OblState raise {
  match name {
    None => dcl_admit_all_obligations(pm~)
    Some(_) => {
      let prg = dcl_get_unique_prog(pm~, name)
      let pm = dcl_admit_prog(pm~, prg)
      pm
    }
  }
}

///|
/// [Obls.next_obligation ~pm ?final name tac]: implementation of the [Next
/// Obligation of id with tac] and [Final Obligation of id with tac]
/// commands.
pub fn Obls::next_obligation(
  pm~ : OblState,
  final_~ : Bool = false,
  name : String?,
  tac : @tactics.GlobGenericTactic?,
) -> DeclareProof raise {
  let prg = match name {
    None =>
      match dcl_state_first_pending(pm) {
        Some(prg) => prg
        None => dcl_error_no_obligations(None)
      }
    Some(_) => dcl_get_unique_prog(pm~, name)
  }
  let { obls, .. } = prg.get_obligations()
  let i = match dcl_find_open_obligation(obls) {
    Some(i) => i
    None =>
      match name {
        None =>
          @lib.CErrors::anomaly(
            @lib.str("Could not find a solvable obligation."),
          )
        Some(name) =>
          @lib.CErrors::user_err(
            @lib.str("No more obligations for ") +
            @lib.str(name) +
            @lib.str("."),
          )
      }
  }
  let check_final : DclOblCheckFinal? = if !final_ {
    None
  } else {
    match name {
      None => Some(AllFinal)
      Some(name) => Some(SpecificFinal(name))
    }
  }
  dcl_solve_obligation(check_final?, prg, i, tac)
}

///|
/// [Obls.check_program_libraries ()]
pub fn Obls::check_program_libraries() -> Unit raise {
  @library.check_required_library(@library.datatypes_module_name)
  @library.check_required_library(["Corelib", "Init", "Specif"])
}

///|
/// [Obls.program_inference_hook env sigma ev]
pub fn Obls::program_inference_hook(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ev : Int32,
) -> (@engine.EvarMap, @kernel.Constr)? raise {
  let tac = dcl_obls_default_tactic.val
  let evi = sigma.find_undefined(ev)
  let evi = @engine.nf_evar_info(sigma, evi)
  let env = @engine.evar_filtered_env(env, evi)
  try {
    let concl = @engine.evar_concl(evi)
    if !(@engine.is_ground_env(sigma, env) &&
      @engine.is_ground_term(sigma, concl)) {
      None
    } else {
      let (c, sigma) = @proofs.refine_by_tactic(
        name="program_subproof",
        poly=@engine.PolyFlags::default(),
        env,
        sigma,
        concl,
        @tactics.tcl_solve(@list.List([tac])),
      )
      Some((sigma, c))
    }
  } catch {
    e => {
      let handled = match @lib.Loc::strip(e) {
        DeclareOpenProof(_, _) => @lib.CErrors::noncritical(e)
        @engine.TacticFailure(e2) => @lib.CErrors::noncritical(e2)
        _ => false
      }
      if handled {
        @lib.CErrors::user_err(
          @lib.str(
            "The statement obligations could not be resolved automatically, write a statement definition first.",
          ),
        )
      } else {
        raise e
      }
    }
  }
}

///|
/// [Obls.prepare_obligations ~name poly ?types ~body env sigma]: prepare
/// API, to be removed once we provide the corresponding 1-step API.
pub fn Obls::prepare_obligations(
  name~ : String,
  poly : @engine.PolyFlags,
  types? : @kernel.Constr,
  body~ : @kernel.Constr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (
  @kernel.Constr,
  @kernel.Constr,
  @engine.UState,
  ObligationNameLifter,
  ObligationInfo,
) raise {
  prepare_obligations(name~, poly, types?, body~, env, sigma)
}

///|
/// [Obls.check_solved_obligations ~pm ~what_for]: check obligations are
/// properly solved before closing the [what_for] section / module.
pub fn Obls::check_solved_obligations(
  pm~ : OblState,
  what_for~ : @lib.Pp,
) -> Unit raise {
  let is_empty = (prg : ProgramDecl) => {
    let obls = prg.get_obligations().obls
    dcl_find_open_obligation(obls) is Some(_)
  }
  dcl_check_solved_obligations(is_empty, pm~, what_for~)
}
