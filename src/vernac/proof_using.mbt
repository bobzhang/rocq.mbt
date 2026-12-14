// Port of vernac/proof_using.ml (+ proof_using.mli): utility code for
// section variables handling in Proof using...
//
// Namespace [ProofUsing::].
//
// Deviations:
// - [Proof_using.t] ([Id.Set.t]) is [@sorted_set.SortedSet[String]];
//   printed sets use [@kernel.id_set_elements] (OCaml's order).
// - OCaml evaluates the arguments of [Id.Set.union (aux e1) (aux e2)] and
//   [Id.Set.diff (aux e1) (aux e2)] right to left: [aux e2] runs first (its
//   warnings are emitted, and its errors raised, first). This is kept.
// - [Aux_file] is not ported: [Aux_file.recording ()] /
//   [Aux_file.record_in_aux "suggest_proof_using"] go through the hook
//   [ProofUsing::set_aux_recorder] (default: not recording).
// - [CDebug] is not ported: the debug flag "proof-using" is the plain flag
//   [proof_using_debug]; when set, its message goes through
//   [Feedback.msg_debug].
// - [suggest_variable] on an unknown variable ([Not_found] upstream) or on
//   an assumption ([assert false]) aborts.
// - The functions emitting warnings raise ([@lib.WarnError] when the
//   warning is an error), and [suggest_constant] also propagates the
//   [@library.NotFound] of [Printer.pr_constant].
// - The options are declared at initialisation; a failure to declare them
//   aborts.

///|
/// Namespace for the functions of OCaml's [Proof_using] module.
pub enum ProofUsing {}

///|
let pu_all_collection_id : String = "All"

///|
/// [known_names]: most recent first.
let pu_known_names : Ref[@list.List[(String, SectionSubsetExpr)]] = @library.Summary::ref_(
  name="proofusing-nameset",
  @list.List([]),
)

///|
fn pu_assoc(
  id : String,
  l : @list.List[(String, SectionSubsetExpr)],
) -> SectionSubsetExpr? {
  for x in l {
    if x.0 == id {
      return Some(x.1)
    }
  }
  None
}

///|
fn pu_is_known_name(id : String) -> Bool {
  pu_assoc(id, pu_known_names.val) is Some(_)
}

///|
/// [close_fwd env sigma s]
fn pu_close_fwd(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  let mut s1 = s
  for decl in @engine.named_context(env) {
    let vb = match decl {
      NLocalAssum(_) => @sorted_set.SortedSet::empty()
      NLocalDef(_, _, b, _) => @engine.global_vars_set(env, sigma, b)
    }
    let vty = @engine.global_vars_set(env, sigma, decl.get_type())
    let vbty = vb.union(vty)
    if vbty.any(v => s1.contains(v)) {
      s1 = s1.union(vbty).insert(decl.id())
    }
  }
  if s == s1 {
    s
  } else {
    pu_close_fwd(env, sigma, s1)
  }
}

///|
/// [set_of_type env sigma ty]
fn pu_set_of_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : @list.List[@kernel.Constr],
) -> @sorted_set.SortedSet[String] {
  let mut s = @sorted_set.SortedSet::empty()
  for t in ty {
    s = @engine.global_vars_set(env, sigma, t).union(s)
  }
  s.intersection(env.section_variables())
}

///|
let pu_deprecation_cat : @lib.WarnCategory = @lib.Deprecation::get_generic_cat(
  "8.15",
)

///|
let pu_warn_all_collection_precedence : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="all-collection-precedence",
  category=pu_deprecation_cat,
  _ => {
    @lib.str("Variable ") +
    @lib.str(pu_all_collection_id) +
    @lib.str(" is shadowed by Collection named ") +
    @lib.str(pu_all_collection_id) +
    @lib.str(" containing all variables.")
  },
)

///|
let pu_warn_collection_precedence : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="collection-precedence",
  category=pu_deprecation_cat,
  id => {
    @lib.str(id) +
    @lib.str(" is both name of a Collection and Variable, Collection ") +
    @lib.str(id) +
    @lib.str(" takes precedence over Variable.")
  },
)

///|
let pu_warn_redefine_collection : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="collection-redefinition",
  category=pu_deprecation_cat,
  id => {
    @lib.str("New Collection definition of ") +
    @lib.str(id) +
    @lib.str(" shadows the previous one.")
  },
)

///|
let pu_warn_variable_shadowing : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="variable-shadowing",
  category=pu_deprecation_cat,
  id => {
    @lib.str(id) +
    @lib.str(" was already a defined Variable, the name ") +
    @lib.str(id) +
    @lib.str(
      " will refer to Collection when executing \"Proof using\" command.",
    )
  },
)

///|
fn pu_err_redefine_all_collection() -> Unit raise @lib.UserError {
  @lib.CErrors::user_err(
    @lib.str("\"") +
    @lib.str(pu_all_collection_id) +
    @lib.str(
      "\" is a predefined collection containing all variables. It can't be redefined.",
    ),
  )
}

///|
/// The first [process_expr env sigma e v_ty].
fn pu_process_expr_aux(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : SectionSubsetExpr,
  v_ty : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] raise {
  let variable_exists = (id : String) => {
    @engine.is_section_variable_env(check=false, env, id)
  }
  match e {
    SsEmpty => @sorted_set.SortedSet::empty()
    SsType => v_ty
    SsSingl({ v: id, .. }) =>
      if id == pu_all_collection_id {
        if variable_exists(pu_all_collection_id) {
          pu_warn_all_collection_precedence.warn(())
        }
        env.section_variables()
      } else if pu_assoc(id, pu_known_names.val) is Some(e) {
        if variable_exists(id) {
          pu_warn_collection_precedence.warn(id)
        }
        pu_process_expr_aux(env, sigma, e, v_ty)
      } else if !env.mem_named(id) {
        @lib.CErrors::user_err(
          @lib.str("Unknown variable: ") + @lib.str(id) + @lib.str("."),
        )
      } else if !variable_exists(id) {
        @lib.CErrors::user_err(
          @lib.str(id) + @lib.str(" is not a section variable."),
        )
      } else {
        @sorted_set.SortedSet::singleton(id)
      }
    SsUnion(e1, e2) => {
      let s2 = pu_process_expr_aux(env, sigma, e2, v_ty)
      let s1 = pu_process_expr_aux(env, sigma, e1, v_ty)
      s1.union(s2)
    }
    SsSubstr(e1, e2) => {
      let s2 = pu_process_expr_aux(env, sigma, e2, v_ty)
      let s1 = pu_process_expr_aux(env, sigma, e1, v_ty)
      s1.difference(s2)
    }
    SsCompl(e) =>
      env
      .section_variables()
      .difference(pu_process_expr_aux(env, sigma, e, v_ty))
    SsFwdClose(e) =>
      pu_close_fwd(env, sigma, pu_process_expr_aux(env, sigma, e, v_ty))
  }
}

///|
/// [Proof_using.process_expr env sigma e ty]: the section variables of
/// [using] and of the types [ty] (in the order of [Id.Set.elements]).
pub fn ProofUsing::process_expr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  e : SectionSubsetExpr,
  ty : @list.List[@kernel.Constr],
) -> Array[String] raise {
  let v_ty = pu_set_of_type(env, sigma, ty)
  let s = v_ty.union(pu_process_expr_aux(env, sigma, e, v_ty))
  @kernel.id_set_elements(s)
}

///|
/// [Proof_using.definition_using env evd ~using ~terms]: the set of
/// section variables used by a definition.
pub fn ProofUsing::definition_using(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  using_~ : SectionSubsetExpr,
  terms~ : @list.List[@kernel.Constr],
) -> @sorted_set.SortedSet[String] raise {
  let l = ProofUsing::process_expr(env, evd, using_, terms)
  @sorted_set.SortedSet(l)
}

///|
/// [Proof_using.name_set id expr]: declares the collection [id].
pub fn ProofUsing::name_set(
  id : String,
  expr : SectionSubsetExpr,
) -> Unit raise {
  if id == pu_all_collection_id {
    pu_err_redefine_all_collection()
  }
  if pu_is_known_name(id) {
    pu_warn_redefine_collection.warn(id)
  }
  // but we won't warn if id gets declared as a section variable later
  if @library.Global::env().mem_named(id) {
    pu_warn_variable_shadowing.warn(id)
  }
  pu_known_names.val = pu_known_names.val.prepend((id, expr))
}

///|
/// [minimize_hyps env ids]
fn pu_minimize_hyps(
  env : @kernel.Env,
  ids : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  let mut alive = ids
  for id in ids {
    let impl_by_id = env
      .really_needed(@sorted_set.SortedSet::singleton(id))
      .remove(id)
    if !impl_by_id.is_empty() {
      alive = alive.difference(impl_by_id)
    }
  }
  if ids == alive {
    ids
  } else {
    pu_minimize_hyps(env, alive)
  }
}

///|
/// [remove_ids_and_lets env s ids]
fn pu_remove_ids_and_lets(
  env : @kernel.Env,
  s : @sorted_set.SortedSet[String],
  ids : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  let not_ids = (id : String) => !ids.contains(id)
  let no_body = (id : String) => env.named_body(id) is None
  let deps = (id : String) => {
    env.really_needed(@sorted_set.SortedSet::singleton(id))
  }
  s.filter(id => {
    not_ids(id) && (no_body(id) || deps(id).filter(no_body).any(not_ids))
  })
}

///|
/// The [Aux_file] recorder (see the header).
let pu_aux_recorder : Ref[((String) -> Unit)?] = Ref(None)

///|
/// Install the recorder of the "suggest_proof_using" entries of the
/// auxiliary file ([Aux_file.recording] / [Aux_file.record_in_aux]);
/// [None] (the default) for not recording.
pub fn ProofUsing::set_aux_recorder(f : ((String) -> Unit)?) -> Unit {
  pu_aux_recorder.val = f
}

///|
/// [debug_proof_using] (a plain flag: CDebug is not ported)
pub let proof_using_debug : Ref[Bool] = Ref(false)

///|
/// [pr_set parens s] of [valid_exprs]
fn pu_pr_set(parens : Bool, s : @sorted_set.SortedSet[String]) -> @lib.Pp {
  let ppcmds = @lib.prlist_with_sep(
    () => @lib.str(" "),
    @lib.str,
    @list.List(@kernel.id_set_elements(s)),
  )
  if parens && s.length() > 1 {
    @lib.str("(") + ppcmds + @lib.str(")")
  } else {
    ppcmds
  }
}

///|
/// The private [valid_exprs env ~used ~ids_typ ~skip]. Variables in [skip]
/// come from after the definition, so don't count for "All". Used in the
/// variable case since the env contains the variable itself.
fn pu_valid_exprs(
  env : @kernel.Env,
  used~ : @sorted_set.SortedSet[String],
  ids_typ~ : @sorted_set.SortedSet[String],
  skip~ : @sorted_set.SortedSet[String],
) -> @list.List[@lib.Pp] {
  let needed = pu_minimize_hyps(env, pu_remove_ids_and_lets(env, used, ids_typ))
  let all_needed = env.really_needed(needed)
  let all = env.section_variables()
  let all = all.difference(skip)
  let fwd_typ = pu_close_fwd(env, @engine.EvarMap::from_env(env), ids_typ)
  if proof_using_debug.val {
    @lib.Feedback::msg_debug(
      @lib.str("All ") +
      pu_pr_set(false, all) +
      @lib.fnl() +
      @lib.str("Type ") +
      pu_pr_set(false, ids_typ) +
      @lib.fnl() +
      @lib.str("needed ") +
      pu_pr_set(false, needed) +
      @lib.fnl() +
      @lib.str("all_needed ") +
      pu_pr_set(false, all_needed) +
      @lib.fnl() +
      @lib.str("Type* ") +
      pu_pr_set(false, fwd_typ),
    )
  }
  let mut valid_exprs = @list.List([])
  if needed.is_empty() {
    valid_exprs = valid_exprs.prepend(@lib.str("Type"))
  }
  if all_needed == fwd_typ {
    valid_exprs = valid_exprs.prepend(@lib.str("Type*"))
  }
  if all == all_needed {
    valid_exprs = valid_exprs.prepend(@lib.str("All"))
  }
  valid_exprs = valid_exprs.prepend(pu_pr_set(false, needed))
  valid_exprs
}

///|
/// [suggest_common env used ids_typ skip]
fn pu_suggest_common(
  env : @kernel.Env,
  used : @sorted_set.SortedSet[String],
  ids_typ : @sorted_set.SortedSet[String],
  skip : @sorted_set.SortedSet[String],
) -> @list.List[@lib.Pp] {
  let valid_exprs = pu_valid_exprs(env, used~, ids_typ~, skip~)
  if pu_aux_recorder.val is Some(record) {
    let s = @lib.string_of_ppcmds(
      @lib.prlist_with_sep(() => @lib.str(";"), x => x, valid_exprs),
    )
    record(s)
  }
  valid_exprs
}

///|
/// [Proof_using.valid_exprs env ~type_vars ~used]: the expressions which
/// are valid "Proof using" clauses for a proof using [used] and whose type
/// uses [type_vars].
pub fn ProofUsing::valid_exprs(
  env : @kernel.Env,
  type_vars~ : @sorted_set.SortedSet[String],
  used~ : @sorted_set.SortedSet[String],
) -> @list.List[@lib.Pp] {
  pu_valid_exprs(
    env,
    used~,
    ids_typ=type_vars,
    skip=@sorted_set.SortedSet::empty(),
  )
}

///|
let pu_warn_proof_using_flag : @lib.Warning = @lib.CWarnings::create_warning(
  default=Disabled,
  name="proof-using",
)

///|
/// The payload of the "proof-using" warning: the location of the [Proof]
/// command, the name of the proved object and the valid expressions.
let pu_warn_proof_using_msg : @lib.WarnMsg[
  (@lib.Loc?, @lib.Pp, @list.List[@lib.Pp]),
] = @lib.CWarnings::create_msg(pu_warn_proof_using_flag)

///|
fn init {
  pu_warn_proof_using_msg.register_quickfix_gen((_, x) => {
    let (proofloc, _, valid) = x
    match proofloc {
      None => []
      Some(proofloc) =>
        valid
        .map(valid => {
          @lib.Quickfix::make(loc=proofloc, @lib.str("Proof using ") + valid)
        })
        .to_array()
    }
  })
  pu_warn_proof_using_msg.register_printer(x => {
    let (_, ppid, valid_exprs) = x
    @lib.str("The proof of ") +
    ppid +
    @lib.spc() +
    @lib.str("should start with one of the following commands:") +
    @lib.spc() +
    @lib.v(
      0,
      @lib.prlist_with_sep(
        @lib.cut,
        x => @lib.str("Proof using ") + x + @lib.str(". "),
        valid_exprs,
      ),
    )
  })
}

///|
fn pu_warn_proof_using(
  loc? : @lib.Loc,
  v : (@lib.Loc?, @lib.Pp, @list.List[@lib.Pp]),
) -> Unit raise {
  pu_warn_proof_using_msg.warn(v, loc?)
}

///|
fn pu_suggest_on() -> Bool {
  match @lib.CWarnings::warning_status(pu_warn_proof_using_flag) {
    Disabled => false
    Enabled | AsError => true
  }
}

///|
fn init {
  @library.declare_option(no_summary=true, kind=@library.bool_kind, {
    optstage: Interp,
    optdepr: None,
    optkey: ["Suggest", "Proof", "Using"],
    optread: pu_suggest_on,
    optwrite: b => {
      let flag = if b { "proof-using" } else { "-proof-using" }
      @lib.CWarnings::set_flags(@lib.CWarnings::get_flags() + "," + flag)
    },
  }) catch {
    e =>
      abort(
        "Proof_using: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [Proof_using.suggest_constant ~proofloc env kn]: emits the
/// "proof-using" warning (when enabled) for the constant [kn].
pub fn ProofUsing::suggest_constant(
  proofloc~ : @lib.Loc?,
  env : @kernel.Env,
  kn : @kernel.KerName,
) -> Unit raise {
  if pu_suggest_on() {
    let body = env.lookup_constant(kn)
    let used = @sorted_set.SortedSet(
      body.const_hyps.map(d => d.id()).to_array(),
    )
    let ids_typ = env.global_vars_set(body.const_type)
    let valid_exprs = pu_suggest_common(
      env,
      used,
      ids_typ,
      @sorted_set.SortedSet::empty(),
    )
    pu_warn_proof_using((proofloc, @printing.pr_constant(env, kn), valid_exprs))
  }
}

///|
/// [Proof_using.suggest_variable ~proofloc env id]: emits the "proof-using"
/// warning (when enabled) for the section variable [id] (a let-in).
pub fn ProofUsing::suggest_variable(
  proofloc~ : @lib.Loc?,
  env : @kernel.Env,
  id : String,
) -> Unit raise {
  if pu_suggest_on() {
    match env.lookup_named(id) {
      Some(NLocalDef(_, _, body, typ)) => {
        let ids_typ = env.global_vars_set(typ)
        let ids_body = env.global_vars_set(body)
        let used = ids_body.union(ids_typ)
        let valid_exprs = pu_suggest_common(
          env,
          used,
          ids_typ,
          @sorted_set.SortedSet::singleton(id),
        )
        pu_warn_proof_using((proofloc, @lib.str(id), valid_exprs))
      }
      Some(NLocalAssum(_)) =>
        abort("Proof_using.suggest_variable: assert false")
      None => abort("Proof_using.suggest_variable: Not_found")
    }
  }
}

///|
/// [value]: the "Default Proof Using" value.
let pu_value : Ref[SectionSubsetExpr?] = Ref(None)

///|
/// [Proof_using.using_to_string]
pub fn ProofUsing::using_to_string(us : SectionSubsetExpr) -> String {
  @lib.string_of_ppcmds(pr_using(us))
}

///|
/// [entry]
let pu_entry : @parsing.Entry[SectionSubsetExpr] = @parsing.Procq::eoi_entry(
  section_subset_expr,
)

///|
/// [Proof_using.using_from_string]
pub fn ProofUsing::using_from_string(us : String) -> SectionSubsetExpr raise {
  @parsing.Procq::entry_parse(
    pu_entry,
    @parsing.Procq::parsable_make(@gramlib.Stream::of_string("( " + us + " )")),
  )
}

///|
/// [Proof_using.proof_using_opt_name]
pub let proof_using_opt_name : Array[String] = ["Default", "Proof", "Using"]

///|
fn init {
  @library.declare_stringopt_option({
    optstage: Synterp,
    optdepr: None,
    optkey: proof_using_opt_name,
    optread: () => pu_value.val.map(ProofUsing::using_to_string),
    optwrite: b => {
      pu_value.val = match b {
        None => None
        Some(b) => Some(ProofUsing::using_from_string(b))
      }
    },
  }) catch {
    e =>
      abort(
        "Proof_using: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [Proof_using.get_default_proof_using]
pub fn ProofUsing::get_default_proof_using() -> SectionSubsetExpr? {
  pu_value.val
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(pu_warn_redefine_collection)
  @clib.keep_alive(pu_warn_variable_shadowing)
}
