// Port of vernac/vernacgoal.ml: printing of the open goals of a proof
// (as coqtop shows them after each tactic), with proof diffs.
// These functions obey [Hyps Limit] and [Compact contexts].
//
// Deviations:
// * The options "Printing Goal Tags", "Printing Unfocused",
//   "Printing Goal Names" and "Printing Dependent Evars Line" are declared
//   by top-level [let]s (evaluated eagerly at initialisation, as the
//   [Goptions] declarations of src/printing).
// * Optional arguments: [?(flags=current_combined ())] is [flags? : T]
//   resolved inside the function; [?(oldp=None)] (a
//   [Proof.t option option]) is [oldp~ : @proofs.Proof?? = None];
//   [?(ogoal=None)] is [ogoal~ : ProofDiffGoal?? = None]; the optional
//   [?goalmap] of [pr_subgoals] is [goalmap? : GoalMap?] (a
//   [goal_map option option] inside); [?(quiet=false)] is
//   [quiet~ : Bool = false].
// * [Not_found]: [Evd.find] on an unknown evar raises [@library.NotFound]
//   ([vgoal_evd_find]), caught by [pr_goal_by_id] and [pr_goal_emacs] as
//   upstream ("No such goal."); [Evd.evar_key] returning [None] is the
//   [Not_found] of upstream.
// * [get_goal_map]: [Proof_diffs.make_goal_map] cannot raise
//   [Diff_Failure] (nor can it upstream), so the handler that notifies the
//   failure is not reachable and is omitted.
// * [Context.Named.equal]/[Context.Rel.equal] with [Sorts.relevance_equal]
//   and [Constr.equal] are the private [vgoal_named_context_equal] /
//   [vgoal_rel_context_equal] (binder names and relevances compared,
//   terms with [@kernel.eq_constr]).
// * [Queue] (in [gather_dependent_evars]) is an array with a read index.
// * OCaml evaluates the operands of [++] (and application arguments) right
//   to left: where both sides print terms (and so may emit warnings or
//   raise), the right side is computed first ([pr_goal], [print_evar_constraints],
//   [pr_subgoals], [pr_goal_emacs]).
// * [Evar.print] ([pr_internal_existential_key]) prints [?X<n>], as
//   src/engine.

///|
/// This is set on by proofgeneral proof-tree mode. But may be used for
/// other purposes
let vgoal_print_goal_tag_opt_name : Array[String] = ["Printing", "Goal", "Tags"]

///|
fn vgoal_declare_bool(key : Array[String]) -> @library.Getter[Bool] {
  @library.declare_bool_option_and_ref(key~, value=false) catch {
    e =>
      abort(
        "Vernacgoal: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
let vgoal_should_tag : @library.Getter[Bool] = vgoal_declare_bool(
  vgoal_print_goal_tag_opt_name,
)

///|
let vgoal_should_unfoc : @library.Getter[Bool] = vgoal_declare_bool([
  "Printing", "Unfocused",
])

///|
let vgoal_should_gname : @library.Getter[Bool] = vgoal_declare_bool([
  "Printing", "Goal", "Names",
])

///|
let vgoal_should_print_dependent_evars : @library.Getter[Bool] = vgoal_declare_bool([
    "Printing", "Dependent", "Evars", "Line",
  ],
)

///|
fn vgoal_should_tag_get() -> Bool {
  (vgoal_should_tag.get)()
}

///|
fn vgoal_should_gname_get() -> Bool {
  (vgoal_should_gname.get)()
}

///|
/// [Vernacgoal.print_goal_name]: tells if the goal name should be printed,
/// i.e., either the "Printing Goal Names" flag is activated, or the evar
/// was given a name.
pub fn print_goal_name(sigma : @engine.EvarMap, ev : Int32) -> Bool {
  vgoal_should_gname_get() || sigma.evar_has_unambiguous_name(ev)
}

///|
fn vgoal_current_combined(
  flags : @pretyping.PrintingFlags?,
) -> @pretyping.PrintingFlags {
  match flags {
    Some(f) => f
    None => @pretyping.PrintingFlags::current()
  }
}

///|
/// [Evd.find], raising [Not_found] on an unknown evar.
fn vgoal_evd_find(
  sigma : @engine.EvarMap,
  g : Int32,
) -> @engine.EvarInfo raise @library.NotFound {
  match sigma.find_opt(g) {
    Some(evi) => evi
    None => raise @library.NotFound
  }
}

// display goal parts (Proof mode)

///|
fn vgoal_goal_repr(
  sigma : @engine.EvarMap,
  g : Int32,
) -> (@kernel.Env, @kernel.Constr) raise {
  let evi = vgoal_evd_find(sigma, g)
  let env = @engine.evar_filtered_env(@library.Global::env(), evi)
  let concl = match @engine.evar_body(evi) {
    EvarEmpty => @engine.evar_concl(evi)
    EvarDefined(b) => @pretyping.get_type_of(env, sigma, b)
  }
  (env, concl)
}

///|
/// display complete goal
/// [ogoal] has goal+sigma on the previous proof step for diffs
fn vgoal_pr_goal(
  flags? : @pretyping.PrintingFlags,
  ogoal~ : ProofDiffGoal?? = None,
  sigma : @engine.EvarMap,
  g : Int32,
) -> @lib.Pp raise {
  let flags = vgoal_current_combined(flags)
  let goal = match ogoal {
    Some(og_s) => {
      let g = make_goal(@library.Global::env(), sigma, g)
      let (hyps_pp_list, concl_pp) = diff_goal(og_s?, flags~, g)
      let hyp_list_to_pp = (hyps : @list.List[@lib.Pp]) => {
        match hyps {
          More(h, tail~) => tail.fold(init=h, (x, y) => x + @lib.cut() + y)
          Empty => @lib.mt()
        }
      }
      @lib.v(
        0,
        hyp_list_to_pp(hyps_pp_list) +
        @lib.cut() +
        @lib.str("============================") +
        @lib.cut() +
        concl_pp,
      )
    }
    None => {
      let (env, concl) = vgoal_goal_repr(sigma, g)
      // right operand first, as OCaml
      let pconcl = @lib.hov(
        0,
        @printing.pr_letype_env(
          goal_concl_style=true,
          flags~,
          env,
          sigma,
          concl,
        ),
      )
      @printing.pr_context_of(flags~, env, sigma) +
      @lib.cut() +
      @lib.str("============================") +
      @lib.cut() +
      pconcl
    }
  }
  @lib.str("  ") + @lib.v(0, goal)
}

///|
/// display a goal tag
fn vgoal_pr_goal_tag(g : Int32) -> @lib.Pp {
  let s = " (ID " + @proofs.goal_uid(g) + ")"
  @lib.str(s)
}

///|
/// display a goal name
fn vgoal_pr_goal_name(sigma : @engine.EvarMap, g : Int32) -> @lib.Pp raise {
  if print_goal_name(sigma, g) {
    @lib.str(" ") +
    @lib.surround(
      @printing.pr_existential_key(@library.Global::env(), sigma, g),
    )
  } else {
    @lib.mt()
  }
}

///|
fn vgoal_pr_goal_header(
  nme : @lib.Pp,
  sigma : @engine.EvarMap,
  g : Int32,
) -> @lib.Pp raise {
  @lib.str("goal ") +
  nme +
  (if vgoal_should_tag_get() { vgoal_pr_goal_tag(g) } else { @lib.str("") }) +
  (if print_goal_name(sigma, g) {
    @lib.str(" ") +
    @lib.surround(
      @printing.pr_existential_key(@library.Global::env(), sigma, g),
    )
  } else {
    @lib.mt()
  })
}

///|
/// display the conclusion of a goal
fn vgoal_pr_concl(
  flags? : @pretyping.PrintingFlags,
  n : Int32,
  ogoal~ : ProofDiffGoal?? = None,
  sigma : @engine.EvarMap,
  g : Int32,
) -> @lib.Pp raise {
  let flags = vgoal_current_combined(flags)
  let (env, concl) = vgoal_goal_repr(sigma, g)
  let pc = match ogoal {
    Some(og_s) => diff_concl(og_s?, flags~, make_goal(env, sigma, g))
    None =>
      @printing.pr_letype_env(goal_concl_style=true, flags~, env, sigma, concl)
  }
  let header = vgoal_pr_goal_header(@lib.int(n), sigma, g)
  header + @lib.str(" is:") + @lib.cut() + @lib.str(" ") + pc
}

///|
fn vgoal_get_goal_map(
  oldp : @proofs.Proof??,
  proof : @proofs.Proof,
) -> GoalMap?? {
  if !show_diffs() {
    return None
  }
  match oldp {
    Some(None) => Some(None) // do diffs for first step in proof (ie, no previous proof state)
    Some(Some(op)) => Some(Some(make_goal_map(op, proof))) // do diffs
    None => None // don't do diffs
  }
}

///|
fn vgoal_get_ogoal(goal_map : GoalMap??, g : Int32) -> ProofDiffGoal?? raise {
  let get_ogs = (map : GoalMap?, g : Int32) => {
    match map {
      None => None
      Some(map) => map_goal(g, map)
    }
  }
  goal_map.map(map => get_ogs(map, g))
}

///|
fn vgoal_pr_selected_subgoal(
  flags? : @pretyping.PrintingFlags,
  ogoal~ : ProofDiffGoal?? = None,
  name : @lib.Pp,
  sigma : @engine.EvarMap,
  g : Int32,
) -> @lib.Pp raise {
  let flags = vgoal_current_combined(flags)
  let pg = vgoal_pr_goal(flags~, ogoal~, sigma, g)
  let header = vgoal_pr_goal_header(name, sigma, g)
  @lib.v(0, header + @lib.str(" is:") + @lib.cut() + pg)
}

///|
fn vgoal_pr_subgoal(
  flags~ : @pretyping.PrintingFlags,
  oldp : @proofs.Proof??,
  proof : @proofs.Proof,
  n : Int32,
  sigma : @engine.EvarMap,
  goals : @list.List[Int32],
) -> @lib.Pp raise {
  let mut p = n
  let mut l = goals
  while true {
    match l {
      Empty => @lib.CErrors::user_err(@lib.str("No such goal."))
      More(g, tail=rest) =>
        if p == 1 {
          let goal_map = vgoal_get_goal_map(oldp, proof)
          let ogoal = vgoal_get_ogoal(goal_map, g)
          return vgoal_pr_selected_subgoal(
            flags~,
            ogoal~,
            @lib.int(n),
            sigma,
            g,
          )
        } else {
          p = p - 1
          l = rest
        }
    }
  }
  panic()
}

///|
fn vgoal_pr_internal_existential_key(ev : Int32) -> @lib.Pp {
  @lib.str("?X" + ev.to_string())
}

///|
/// [Context.Named.equal Sorts.relevance_equal Constr.equal]
fn vgoal_named_context_equal(
  l1 : @list.List[@kernel.NamedDecl],
  l2 : @list.List[@kernel.NamedDecl],
) -> Bool {
  l1.length() == l2.length() &&
  l1
  .iter()
  .zip(l2.iter())
  .all(p => {
    match p {
      (NLocalAssum(id1, r1, ty1), NLocalAssum(id2, r2, ty2)) =>
        id1 == id2 && r1 == r2 && @kernel.eq_constr(ty1, ty2)
      (NLocalDef(id1, r1, v1, ty1), NLocalDef(id2, r2, v2, ty2)) =>
        id1 == id2 &&
        r1 == r2 &&
        @kernel.eq_constr(v1, v2) &&
        @kernel.eq_constr(ty1, ty2)
      _ => false
    }
  })
}

///|
/// [Context.Rel.equal Sorts.relevance_equal Constr.equal]
fn vgoal_rel_context_equal(
  c1 : @kernel.RelContext,
  c2 : @kernel.RelContext,
) -> Bool {
  let l1 = c1.decls
  let l2 = c2.decls
  l1.length() == l2.length() &&
  l1
  .iter()
  .zip(l2.iter())
  .all(p => {
    match p {
      (LocalAssum(na1, ty1), LocalAssum(na2, ty2)) =>
        na1.name == na2.name &&
        na1.relevance == na2.relevance &&
        @kernel.eq_constr(ty1, ty2)
      (LocalDef(na1, v1, ty1), LocalDef(na2, v2, ty2)) =>
        na1.name == na2.name &&
        na1.relevance == na2.relevance &&
        @kernel.eq_constr(v1, v2) &&
        @kernel.eq_constr(ty1, ty2)
      _ => false
    }
  })
}

///|
fn[A] vgoal_prlist_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let pps = []
  for x in l {
    pps.push(pr(x))
  }
  @lib.prlist_with_sep(sep, x => x, @list.List(pps))
}

///|
fn vgoal_print_evar_constraints(
  flags? : @pretyping.PrintingFlags,
  gl : Int32?,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  let flags = vgoal_current_combined(flags)
  let pr_env : (@kernel.Env) -> @lib.Pp raise = match gl {
    None => e2 => @printing.pr_context_of(e2, flags~, sigma)
    Some(g) => {
      let (env, _) = vgoal_goal_repr(sigma, g)
      e2 => {
        if vgoal_named_context_equal(env.named_context(), e2.named_context()) {
          if vgoal_rel_context_equal(env.rel_context(), e2.rel_context()) {
            @lib.mt()
          } else {
            @printing.pr_rel_context_of(flags~, e2, sigma) +
            @lib.str(" |-") +
            @lib.spc()
          }
        } else {
          @printing.pr_context_of(flags~, e2, sigma) +
          @lib.str(" |-") +
          @lib.spc()
        }
      }
    }
  }
  let pr_evconstr = (
    cstr : (@kernel.ConvPb, @kernel.Env, @kernel.Constr, @kernel.Constr),
  ) => {
    let (pbty, env, t1, t2) = cstr
    let t1 = @engine.nf_evar(sigma, t1)
    let t2 = @engine.nf_evar(sigma, t2)
    // We currently allow evar instances to refer to anonymous de Bruijn
    // indices, so we protect the error printing code in this case by giving
    // names to every de Bruijn variable in the rel_context of the conversion
    // problem. MS: we should rather stop depending on anonymous variables,
    // they can be used to indicate independency. Also, this depends on a
    // strategy for naming/renaming
    let env = @engine.make_all_name_different(env, sigma)
    // right operands first, as OCaml
    let p2 = @printing.pr_leconstr_env(flags~, env, sigma, t2)
    let p1 = @printing.pr_leconstr_env(flags~, env, sigma, t1)
    let penv = pr_env(env)
    @lib.str(" ") +
    @lib.hov(
      2,
      penv +
      p1 +
      @lib.spc() +
      @lib.str(
        match pbty {
          CONV => "=="
          CUMUL => "<="
        },
      ) +
      @lib.spc() +
      p2,
    )
  }
  let pr_candidate = (
    ev : Int32,
    evi : @engine.EvarInfo,
    acc : (Int32, @lib.Pp),
  ) => {
    let (candidates, pp) = acc
    if @engine.evar_candidates(evi) is Some(_) {
      (
        candidates + 1,
        pp + @printing.pr_evar(flags~, sigma, (ev, evi)) + @lib.fnl(),
      )
    } else {
      (candidates, pp)
    }
  }
  let constraints = {
    let (_, cstrs) = sigma.extract_all_conv_pbs()
    if cstrs.is_empty() {
      @lib.mt()
    } else {
      let pcstrs = vgoal_prlist_with_sep(@lib.fnl, pr_evconstr, cstrs)
      @lib.fnl() +
      @lib.str(@clib.CString::plural(cstrs.length(), "unification constraint")) +
      @lib.str(":") +
      @lib.fnl() +
      @lib.hov(0, pcstrs)
    }
  }
  let (candidates, ppcandidates) = sigma.fold_undefined(
    pr_candidate,
    (0, @lib.mt()),
  )
  constraints +
  (if candidates > 0 {
    @lib.fnl() +
    @lib.str(@clib.CString::plural(candidates, "existential")) +
    @lib.str(" with candidates:") +
    @lib.fnl() +
    @lib.hov(0, ppcandidates)
  } else {
    @lib.mt()
  })
}

///|
fn vgoal_evar_nodes_of_term_rec(
  acc : @sorted_set.SortedSet[Int32],
  c : @kernel.Constr,
) -> @sorted_set.SortedSet[Int32] {
  match c {
    Evar(n, l) => l.skip_fold(init=acc, vgoal_evar_nodes_of_term_rec).insert(n)
    _ => @kernel.fold_constr(vgoal_evar_nodes_of_term_rec, acc, c)
  }
}

///|
fn vgoal_evar_nodes_of_term(c : @kernel.Constr) -> @sorted_set.SortedSet[Int32] {
  vgoal_evar_nodes_of_term_rec(@sorted_set.SortedSet::empty(), c)
}

// spiwack: a few functions to gather evars on which goals depend.

///|
/// [Queue.t]: a FIFO of [(is_dependent, evar)].
priv struct VgoalQueue {
  items : Array[(Bool, Int32)]
  mut head : Int32
}

///|
fn vgoal_queue_set(
  q : VgoalQueue,
  is_dependent : Bool,
  set : @sorted_set.SortedSet[Int32],
) -> Unit {
  for a in set {
    q.items.push((is_dependent, a))
  }
}

///|
fn vgoal_queue_term(
  q : VgoalQueue,
  is_dependent : Bool,
  c : @kernel.Constr,
) -> Unit {
  vgoal_queue_set(q, is_dependent, vgoal_evar_nodes_of_term(c))
}

///|
fn vgoal_process_dependent_evar(
  q : VgoalQueue,
  acc : @sorted_map.SortedMap[Int32, @sorted_set.SortedSet[Int32]?],
  evm : @engine.EvarMap,
  is_dependent : Bool,
  e : Int32,
) -> @sorted_map.SortedMap[Int32, @sorted_set.SortedSet[Int32]?] raise {
  let evi = vgoal_evd_find(evm, e)
  // Queues evars appearing in the types of the goal (conclusion, then
  // hypotheses), they are all dependent.
  match @engine.evar_body(evi) {
    EvarEmpty => vgoal_queue_term(q, true, @engine.evar_concl(evi))
    EvarDefined(b) => {
      let env = @engine.evar_filtered_env(@library.Global::env(), evi)
      vgoal_queue_term(q, true, @pretyping.get_type_of(env, evm, b))
    }
  }
  for decl in @engine.evar_hyps(evi).env_named_ctx {
    vgoal_queue_term(q, true, decl.get_type())
    match decl {
      NLocalAssum(_) => ()
      NLocalDef(_, _, b, _) => vgoal_queue_term(q, true, b)
    }
  }
  match @engine.evar_body(evi) {
    EvarEmpty => if is_dependent { acc.insert(e, None) } else { acc }
    EvarDefined(b) => {
      let subevars = vgoal_evar_nodes_of_term(b)
      // evars appearing in the definition of an evar [e] are marked as
      // dependent when [e] is dependent itself: if [e] is a non-dependent
      // goal, then, unless they are reach from another path, these evars
      // are just other non-dependent goals.
      vgoal_queue_set(q, is_dependent, subevars)
      if is_dependent {
        acc.insert(e, Some(subevars))
      } else {
        acc
      }
    }
  }
}

///|
/// [gather_dependent_evars evm seeds] classifies the evars in [evm] as
/// dependent_evars and goals (these may overlap). A goal is an evar
/// appearing in the (partial) definition [seeds] (including defined
/// evars). A dependent evar is an evar appearing in the type (hypotheses
/// and conclusion) of a goal, or in the type or (partial) definition of a
/// dependent evar. The value return is a map associating to each dependent
/// evar [None] if it has no (partial) definition or [Some s] if [s] is the
/// list of evars appearing in its (partial) definition.
fn vgoal_gather_dependent_evars(
  evm : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> @sorted_map.SortedMap[Int32, @sorted_set.SortedSet[Int32]?] raise {
  let q : VgoalQueue = { items: [], head: 0, }
  for c in l {
    vgoal_queue_term(q, false, c)
  }
  let mut acc = @sorted_map.SortedMap::empty()
  while q.head < q.items.length() {
    let (is_dependent, e) = q.items[q.head]
    q.head = q.head + 1
    // checks if [e] has already been added to [!acc]
    if !acc.contains(e) {
      acc = vgoal_process_dependent_evar(q, acc, evm, is_dependent, e)
    }
  }
  acc
}

// /spiwack

///|
fn vgoal_gather_dependent_evars_goal(
  sigma : @engine.EvarMap,
  goals : @list.List[Int32],
) -> @sorted_map.SortedMap[Int32, @sorted_set.SortedSet[Int32]?] raise {
  let map = (evk : Int32) => {
    let evi = vgoal_evd_find(sigma, evk)
    @engine.mk_evar((evk, @engine.evar_identity_subst(evi)))
  }
  vgoal_gather_dependent_evars(sigma, goals.map(map))
}

///|
fn vgoal_print_dependent_evars_core(
  gl : Int32?,
  sigma : @engine.EvarMap,
  evars : @sorted_map.SortedMap[Int32, @sorted_set.SortedSet[Int32]?],
) -> @lib.Pp raise {
  let mt_pp = @lib.mt()
  let evars_pp = evars.fold(init=mt_pp, (s, e, i) => {
    let e1 = vgoal_pr_internal_existential_key(e)
    let sep = if s == mt_pp { "" } else { ", " }
    s +
    @lib.str(sep) +
    e1 +
    (match i {
      None =>
        @lib.str(":") +
        @engine.pr_existential_key(@library.Global::env(), sigma, e)
      Some(i) => {
        let using_ = i.fold(init=mt_pp, (s, d) => {
          s + @lib.str(" ") + vgoal_pr_internal_existential_key(d)
        })
        @lib.str(" using") + using_
      }
    })
  })
  let evars_current_pp = match gl {
    None => mt_pp
    Some(gl) => {
      let evars_current = vgoal_gather_dependent_evars_goal(
        sigma,
        @list.List::singleton(gl),
      )
      evars_current.fold(init=mt_pp, (s, e, _) => {
        s + @lib.str(" ") + vgoal_pr_internal_existential_key(e)
      })
    }
  }
  @lib.cut() +
  @lib.cut() +
  @lib.str("(dependent evars: ") +
  evars_pp +
  @lib.str("; in current goal:") +
  evars_current_pp +
  @lib.str(")")
}

///|
fn vgoal_print_dependent_evars(
  gl : Int32?,
  sigma : @engine.EvarMap,
  seeds : @list.List[Int32],
) -> @lib.Pp raise {
  if (vgoal_should_print_dependent_evars.get)() {
    let evars = vgoal_gather_dependent_evars_goal(sigma, seeds)
    vgoal_print_dependent_evars_core(gl, sigma, evars)
  } else {
    @lib.mt()
  }
}

///|
fn vgoal_print_dependent_evars_entry(
  gl : Int32?,
  sigma : @engine.EvarMap,
  entry : @engine.Entry?,
) -> @lib.Pp raise {
  match entry {
    None => @lib.mt()
    Some(entry) =>
      if (vgoal_should_print_dependent_evars.get)() {
        let terms = @engine.initial_goals(entry).map(x => x.1)
        let evars = vgoal_gather_dependent_evars(sigma, terms)
        vgoal_print_dependent_evars_core(gl, sigma, evars)
      } else {
        @lib.mt()
      }
  }
}

///|
fn vgoal_print_stack(a : Int32, l : @list.List[Int32]) -> @lib.Pp {
  match l {
    Empty => @lib.int(a)
    More(b, tail=l) => @lib.int(a) + @lib.str("-") + vgoal_print_stack(b, l)
  }
}

///|
/// Print open subgoals. Checks for uninstantiated existential variables.
/// spiwack: [entry] is for printing dependent evars in emacs mode.
/// spiwack: [pr_first] is true when the first goal must be singled out and
/// printed in its entirety.
/// [goalmap] is derived from the previous proof step, used for diffs
fn vgoal_pr_subgoals(
  pr_first~ : Bool = true,
  goalmap? : GoalMap?,
  entry? : @engine.Entry,
  flags~ : @pretyping.PrintingFlags,
  sigma : @engine.EvarMap,
  shelf~ : @list.List[Int32],
  stack~ : @list.List[Int32],
  unfocused~ : @list.List[Int32],
  goals~ : @list.List[Int32],
) -> @lib.Pp raise {
  // Printing functions for the extra informations.
  let print_unfocused_nums = (l : @list.List[Int32]) => {
    match l {
      Empty => None
      More(a, tail=l) => Some(@lib.str("unfocused: ") + vgoal_print_stack(a, l))
    }
  }
  let print_shelf = (l : @list.List[Int32]) => {
    match l {
      Empty => None
      _ => Some(@lib.str("shelved: ") + @lib.int(l.length()))
    }
  }
  let print_comma_separated_list = (a : @lib.Pp, l : @list.List[@lib.Pp]) => {
    l.fold(init=a, (a, b) => a + @lib.str(", ") + b)
  }
  let print_extra_list = (l : @list.List[@lib.Pp]) => {
    match l {
      Empty => @lib.mt()
      More(a, tail=l) =>
        @lib.spc() +
        @lib.str("(") +
        print_comma_separated_list(a, l) +
        @lib.str(")")
    }
  }
  let extra = @list.List(
    [print_unfocused_nums(stack), print_shelf(shelf)].filter_map(x => x),
  )
  let print_extra = print_extra_list(extra)
  let focused_if_needed = {
    let needed = !extra.is_empty() && pr_first
    if needed {
      @lib.str(" focused ")
    } else {
      @lib.str(" ") // non-breakable space
    }
  }
  fn pr_rec(n : Int32, l : @list.List[Int32]) -> @lib.Pp raise {
    match l {
      Empty => @lib.mt()
      More(g, tail=rest) => {
        let ogoal = vgoal_get_ogoal(goalmap, g)
        let pc = vgoal_pr_concl(flags~, n, ogoal~, sigma, g)
        let prest = pr_rec(n + 1, rest)
        @lib.cut() + pc + prest
      }
    }
  }

  let print_multiple_goals = (g : Int32, l : @list.List[Int32]) => {
    if pr_first {
      let ogoal = vgoal_get_ogoal(goalmap, g)
      // right operand first, as OCaml
      let prest = pr_rec(2, l)
      let pg = vgoal_pr_goal(flags~, ogoal~, sigma, g)
      pg + (if l.is_empty() { @lib.mt() } else { @lib.cut() }) + prest
    } else {
      pr_rec(1, l.prepend(g))
    }
  }
  let pr_evar_info = (gl : Int32?) => {
    let first_goal = if pr_first { gl } else { None }
    // right operand first, as OCaml
    let pdep = vgoal_print_dependent_evars_entry(first_goal, sigma, entry)
    vgoal_print_evar_constraints(flags~, gl, sigma) + pdep
  }

  // Main function
  match goals {
    Empty => {
      let exl = sigma.undefined_map()
      if exl.is_empty() {
        @lib.v(0, @lib.str("No more goals.") + pr_evar_info(None))
      } else {
        let pei = @printing.pr_evars_int(
          flags~,
          sigma,
          shelf~,
          given_up=@list.List([]),
          1,
          exl,
        )
        let pinfo = pr_evar_info(None)
        @lib.v(
          0,
          @lib.str("No more goals,") +
          @lib.str(" but there are non-instantiated existential variables:") +
          @lib.cut() +
          @lib.hov(0, pei) +
          pinfo +
          @lib.cut() +
          @lib.str("You can use Unshelve."),
        )
      }
    }
    More(g1, tail=rest) => {
      let goals = print_multiple_goals(g1, rest)
      let ngoals = rest.length() + 1
      // right operands first, as OCaml
      let pinfo = pr_evar_info(Some(g1))
      let punfocused = if unfocused.is_empty() {
        @lib.str("")
      } else {
        @lib.cut() +
        @lib.cut() +
        @lib.str("*** Unfocused goals:") +
        @lib.cut() +
        pr_rec(rest.length() + 2, unfocused)
      }
      @lib.v(
        0,
        @lib.hov(
          0,
          @lib.int(ngoals) +
          focused_if_needed +
          @lib.str(@clib.CString::plural(ngoals, "goal")) +
          print_extra,
        ) +
        @lib.str(
          if pr_first && vgoal_should_gname_get() && ngoals > 1 {
            ", goal 1"
          } else {
            ""
          },
        ) +
        (if pr_first && vgoal_should_tag_get() {
          vgoal_pr_goal_tag(g1)
        } else {
          @lib.str("")
        }) +
        (if pr_first { vgoal_pr_goal_name(sigma, g1) } else { @lib.mt() }) +
        @lib.cut() +
        goals +
        punfocused +
        pinfo,
      )
    }
  }
}

///|
/// [Vernacgoal.pr_open_subgoals ~quiet ?oldp proof]: shows the context for
/// [proof] as used by, for example, coqtop. The first active goal is
/// printed with all its antecedents and the conclusion. The other active
/// goals only show their conclusions. If [oldp] is [Some(oproof)],
/// highlight the differences between the old proof [oproof], and [proof].
/// [quiet] disables printing messages as Feedback.
pub fn pr_open_subgoals(
  quiet~ : Bool = false,
  oldp~ : @proofs.Proof?? = None,
  flags? : @pretyping.PrintingFlags,
  proof : @proofs.Proof,
) -> @lib.Pp raise {
  let flags = vgoal_current_combined(flags)
  // spiwack: it shouldn't be the job of the printer to look up stuff in
  // the [evar_map], I did stuff that way because it was more
  // straightforward, but seriously, [Proof.proof] should return
  // [evar_info]-s instead.
  let p = proof
  let { goals, stack, sigma, entry, .. } = p.data()
  let shelf = @list.List(sigma.shelf())
  let given_up = sigma.given_up()
  let stack = stack.map(lr => lr.0.length() + lr.1.length())
  match goals {
    Empty => {
      let bgoals = p.background_subgoals()
      match (bgoals, shelf) {
        (Empty, Empty) if given_up.is_empty() =>
          vgoal_pr_subgoals(
            flags~,
            sigma,
            entry~,
            shelf~,
            stack~,
            unfocused=@list.List([]),
            goals~,
          )
        (Empty, Empty) => {
          @lib.Feedback::msg_info(
            @lib.str("No more goals, but there are some goals you gave up:"),
          )
          @lib.fnl() +
          vgoal_pr_subgoals(
            pr_first=false,
            flags~,
            sigma,
            entry~,
            shelf=@list.List([]),
            stack=@list.List([]),
            unfocused=@list.List([]),
            goals=@list.List(given_up.to_array()),
          ) +
          @lib.fnl() +
          @lib.str("You need to go back and solve them.")
        }
        (Empty, _) => {
          @lib.Feedback::msg_info(
            @lib.str("All the remaining goals are on the shelf."),
          )
          @lib.fnl() +
          vgoal_pr_subgoals(
            pr_first=false,
            flags~,
            sigma,
            entry~,
            shelf=@list.List([]),
            stack=@list.List([]),
            unfocused=@list.List([]),
            goals=shelf,
          )
        }
        (_, _) => {
          if !quiet {
            let s = @proofs.Bullet::suggest(p)
            @lib.Feedback::msg_info(
              @lib.str(
                "This subproof is complete, but there are some unfocused goals.",
              ) +
              (if @lib.ismt(s) { s } else { @lib.fnl() + s }) +
              @lib.fnl(),
            )
          }
          vgoal_pr_subgoals(
            pr_first=false,
            flags~,
            sigma,
            entry~,
            shelf~,
            stack=@list.List([]),
            unfocused=@list.List([]),
            goals=bgoals,
          )
        }
      }
    }
    _ => {
      let bgoals = p.background_subgoals()
      let bgoals_focused = bgoals.filter(x => goals.contains(x))
      let bgoals_unfocused = bgoals.filter(x => !goals.contains(x))
      let unfocused_if_needed = if (vgoal_should_unfoc.get)() {
        bgoals_unfocused
      } else {
        @list.List([])
      }
      let goalmap = vgoal_get_goal_map(oldp, proof)
      vgoal_pr_subgoals(
        flags~,
        pr_first=true,
        goalmap?,
        sigma,
        entry~,
        shelf~,
        stack=@list.List([]),
        unfocused=unfocused_if_needed,
        goals=bgoals_focused,
      )
    }
  }
}

///|
/// [Vernacgoal.pr_nth_open_subgoal]
pub fn pr_nth_open_subgoal(
  flags? : @pretyping.PrintingFlags,
  oldp~ : @proofs.Proof?? = None,
  proof~ : @proofs.Proof,
  n : Int32,
) -> @lib.Pp raise {
  let flags = vgoal_current_combined(flags)
  let { goals, sigma, .. } = proof.data()
  vgoal_pr_subgoal(flags~, oldp, proof, n, sigma, goals)
}

///|
/// [Vernacgoal.pr_goal_by_id]
pub fn pr_goal_by_id(
  flags? : @pretyping.PrintingFlags,
  oldp~ : @proofs.Proof?? = None,
  proof~ : @proofs.Proof,
  id : @library.Qualid,
) -> @lib.Pp raise {
  let flags = vgoal_current_combined(flags)
  try {
    let { sigma, .. } = proof.data()
    let g = match sigma.evar_key(id) {
      Some(g) => g
      None => raise @library.NotFound
    }
    let goal_map = vgoal_get_goal_map(oldp, proof)
    let ogoal = vgoal_get_ogoal(goal_map, g)
    vgoal_pr_selected_subgoal(flags~, ogoal~, @library.pr_qualid(id), sigma, g)
  } catch {
    @library.NotFound => @lib.CErrors::user_err(@lib.str("No such goal."))
    e => raise e
  }
}

///|
/// [Vernacgoal.pr_goal_emacs]: print a goal identified by the goal id as it
/// appears in -emacs mode. [sid] should be the Stm state id corresponding
/// to proof. Used to support the Prooftree tool in Proof General
/// (https://askra.de/software/prooftree/).
pub fn pr_goal_emacs(
  flags? : @pretyping.PrintingFlags,
  proof~ : @proofs.Proof?,
  gid : Int32,
  sid : Int32,
) -> @lib.Pp raise {
  let flags = vgoal_current_combined(flags)
  match proof {
    None => @lib.CErrors::user_err(@lib.str("No proof for that state."))
    Some(proof) => {
      let pr = (sigma : @engine.EvarMap, gs : Int32) => {
        @lib.v(
          0,
          @lib.str("goal ID ") +
          @lib.int(gid) +
          @lib.str(" at state ") +
          @lib.int(sid) +
          @lib.cut() +
          vgoal_pr_goal(flags~, sigma, gs),
        )
      }
      try {
        let { sigma, .. } = proof.data()
        let gl = gid
        // right operand first, as OCaml
        let pdep = vgoal_print_dependent_evars(
          Some(gl),
          sigma,
          @list.List::singleton(gl),
        )
        @lib.v(0, pr(sigma, gl) + pdep)
      } catch {
        @library.NotFound => @lib.CErrors::user_err(@lib.str("No such goal."))
        e => raise e
      }
    }
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(vgoal_should_tag)
  @clib.keep_alive(vgoal_should_unfoc)
  @clib.keep_alive(vgoal_should_gname)
  @clib.keep_alive(vgoal_should_print_dependent_evars)
}
