// Port of vernac/proof_diffs.ml: displays the differences between
// successive proof steps in coqtop and RocqIDE (see lib/pp_diff for how the
// diff works). Diffs are computed for the hypotheses and conclusion of each
// goal of the new proof against its matching goal in the old proof. They
// are enabled with 'Set Diffs "on"|"off"|"removed"': "on" shows only the
// new item with added text, "removed" shows each modified item twice (the
// old value with removed text, the new value with added text).
//
// Deviations:
// * Names: [goal] is [ProofDiffGoal], [goal_map] is [GoalMap], [diffOpt]
//   is [DiffOpt], [hyp_info] is [HypInfo]; [CString.Map] is
//   [@sorted_map.SortedMap[String, _]] and [Evar.Map]/[Evar.Set] are sorted
//   maps/sets of [Int]. Private helpers are prefixed [pdiff_].
// * The option "Diffs" is declared by a top-level [let] (evaluated eagerly
//   at initialisation, as the [Goptions] declarations of src/printing).
// * [?og_s] / [?old] are MoonBit optional arguments; [?show_removed] of
//   [Pp_diff.diff_pp_combined] is passed as a plain [Bool] (always [Some]
//   here). [?(short=false)] is [short~ : Bool = false].
// * [tokenize_string]: [Fun.protect ~finally] is [defer]; the [Exit]
//   raised when the token stream ends without [EOI] is a private error,
//   caught (as every non-critical error) and turned into
//   [DiffFailure("Input string is not lexable")]; critical errors
//   (anomalies, [Timeout], [Break]) propagate.
// * [log_out_ch] (an [out_channel ref], [stdout] by default) is a settable
//   [Ref[(String) -> Unit]] writer; its default is line-buffered stdout
//   (each completed line is printed with [println]). The debug function
//   [db_goal_map] (unused upstream) prints with [Printf.printf] to stdout:
//   here it writes to the private settable writer [pdiff_stdout] (same
//   line-buffered default).
// * OCaml evaluates application arguments right to left: [diff_goal]
//   computes the info of the new goal before the old one.
// * [Evd.find_undefined] on an unknown evar ([make_goal]; [Not_found]
//   upstream, never caught by the callers) aborts; [List.hd] of an empty
//   list (impossible: hypothesis lines are never empty) aborts.

///|
let pdiff_term_color : Ref[Bool] = Ref(true)

///|
/// [Proof_diffs.write_color_enabled]: controls whether color output is
/// enabled.
pub fn write_color_enabled(enabled : Bool) -> Unit {
  pdiff_term_color.val = enabled
}

///|
/// [Proof_diffs.color_enabled]: true indicates that color output is
/// enabled.
pub fn color_enabled() -> Bool {
  pdiff_term_color.val
}

///|
/// [Proof_diffs.diffOpt]
#derive(Eq, Debug)
pub(all) enum DiffOpt {
  DiffOff
  DiffOn
  DiffRemoved
}

///|
fn pdiff_diffs_to_string(d : DiffOpt) -> String {
  match d {
    DiffOff => "off"
    DiffOn => "on"
    DiffRemoved => "removed"
  }
}

///|
fn pdiff_assert_color_enabled() -> Unit raise @lib.UserError {
  if !color_enabled() {
    @lib.CErrors::user_err(
      @lib.str(
        "Enabling Diffs requires setting the \"-color\" command line argument to \"on\" or \"auto\".",
      ),
    )
  }
}

///|
/// [Proof_diffs.string_to_diffs]
pub fn string_to_diffs(s : String) -> DiffOpt raise @lib.UserError {
  match s {
    "off" => DiffOff
    "on" => {
      pdiff_assert_color_enabled()
      DiffOn
    }
    "removed" => {
      pdiff_assert_color_enabled()
      DiffRemoved
    }
    _ =>
      @lib.CErrors::user_err(
        @lib.str(
          "Diffs option only accepts the following values: \"off\", \"on\", \"removed\".",
        ),
      )
  }
}

///|
/// [Proof_diffs.opt_name]: the name of the Diffs option.
pub let opt_name : Array[String] = ["Diffs"]

///|
let pdiff_diff_option : @library.Getter[DiffOpt] = @library.declare_interpreted_string_option_and_ref(
  s => string_to_diffs(s),
  pdiff_diffs_to_string,
  key=opt_name,
  value=DiffOff,
) catch {
  e =>
    abort(
      "Proof_diffs: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [Proof_diffs.show_diffs]: true if the diffs option is "on" or "removed".
pub fn show_diffs() -> Bool {
  match (pdiff_diff_option.get)() {
    DiffOff => false
    _ => true
  }
}

///|
/// [Proof_diffs.show_removed]: true if the diffs option is "removed".
pub fn show_removed() -> Bool {
  match (pdiff_diff_option.get)() {
    DiffRemoved => true
    _ => false
  }
}

// DEBUG/UNIT TEST

///|
let pdiff_stdout_line : StringBuilder = StringBuilder()

///|
/// [stdout]: completed lines are printed with [println].
fn pdiff_stdout_default(s : String) -> Unit {
  for c in s {
    if c == '\n' {
      println(pdiff_stdout_line.to_string())
      pdiff_stdout_line.reset()
    } else {
      pdiff_stdout_line.write_char(c)
    }
  }
}

///|
/// The writer of [Printf.printf] (debug output of [db_goal_map]).
let pdiff_stdout : Ref[(String) -> Unit] = Ref(pdiff_stdout_default)

///|
/// [Proof_diffs.log_out_ch]: output channel for the test log file (exposed
/// for unit tests).
pub let log_out_ch : Ref[(String) -> Unit] = Ref(pdiff_stdout_default)

///|
/// [cprintf] (unused upstream as well: [@@@ocaml.warning "-32"])
#warnings("-unused_value")
fn pdiff_cprintf(s : String) -> Unit {
  (log_out_ch.val)(s)
}

///|
priv suberror PdiffExit

///|
/// [Proof_diffs.tokenize_string]: converts a string to a list of token
/// strings using the lexer ([CLexer.LexerDiff]).
pub fn tokenize_string(s : String) -> @list.List[String] raise {
  // todo: cLexer changes buff as it proceeds. Seems like that should be
  // saved, too. But I don't understand how it's used--it looks like things
  // get appended to it but it never gets cleared.
  let kwstate = @parsing.Procq::get_keyword_state()
  let lexer = @parsing.CLexer::lexer()
  let st = (lexer.state_get)()
  defer (lexer.state_set)(st)
  try {
    let istr = @gramlib.Stream::of_string(s)
    let lex = (@parsing.CLexer::lexer_diff().tok_func)(None, istr)
    let acc = []
    while true {
      match lex.next(kwstate) {
        Some(EOI) => break
        Some(e) => acc.push(@parsing.Tok::extract_string(true, e))
        None => raise PdiffExit
      }
    }
    @list.List(acc)
  } catch {
    e =>
      if @lib.CErrors::noncritical(e) {
        raise @lib.DiffFailure("Input string is not lexable")
      } else {
        raise e
      }
  }
}

///|
/// [Proof_diffs.hyp_info]
#derive(Eq, Debug)
pub(all) struct HypInfo {
  idents : @list.List[String]
  rhs_pp : @lib.Pp
}

///|
fn pdiff_list_hd(l : @list.List[String]) -> String {
  match l {
    More(x, ..) => x
    Empty => abort("hd")
  }
}

///|
/// [Proof_diffs.diff_hyps]: diff the old and new hypotheses. The RHS
/// (starting at ":" or ":=") is diffed with the same token-based diff used
/// for goal conclusions. Identifiers in the LHS are handled differently:
///
/// The order and grouping of LHS identifiers in the added/unchanged lines
/// is always the same as when diff is not enabled. Identifiers existing in
/// the old context that are present in the new context with the same RHS
/// are not highlighted. New identifiers are always highlighted.
///
/// If all the existing identifiers in a line have a new RHS, those
/// identifiers are not highlighted (in this case, the RHS will be
/// highlighted, making the change clear).
///
/// Removed and added lines are generated in separate passes. Removed lines
/// appear before the added line that has most identifiers in common with
/// the old. (For a tie, use the first one found. For zero in common, put
/// the removal before the first addition/common line.)
pub fn diff_hyps(
  o_idents_in_lines : @list.List[@list.List[String]],
  o_map : @sorted_map.SortedMap[String, HypInfo],
  n_idents_in_lines : @list.List[@list.List[String]],
  n_map : @sorted_map.SortedMap[String, HypInfo],
) -> @list.List[@lib.Pp] raise {
  let rv : Ref[@list.List[@lib.Pp]] = Ref(@list.List([]))
  let removals : Ref[@sorted_map.SortedMap[String, @list.List[@lib.Pp]]] = Ref(
    @sorted_map.SortedMap::empty(),
  )

  // get the first identifier on the new line with the most ids in common
  // with the given old idents
  let best_match = (old_ids : @list.List[String]) => {
    let mut best = ""
    let mut best_score = 0
    for nl_idents in n_idents_in_lines {
      let score = old_ids.fold(init=0, (rv, ident) => {
        if nl_idents.contains(ident) {
          rv + 1
        } else {
          rv
        }
      })
      if score > best_score {
        best = pdiff_list_hd(nl_idents)
        best_score = score
      }
    }
    best
  }

  // generate the Pp.t for a single line of the hypotheses
  let gen_pp = (ids : @list.List[String], hyp : @lib.Pp) => {
    match ids {
      Empty => ("", @lib.mt())
      More(hd, tail~) => {
        let hyp_pp = tail.fold(init=@lib.str(hd), (l1, l2) => {
            l1 + @lib.str(", ") + @lib.str(l2)
          }) +
          hyp
        (@lib.string_of_ppcmds(hyp_pp), hyp_pp)
      }
    }
  }
  let gen_line = (
    old_ids : @list.List[String],
    old_rhs : @lib.Pp,
    new_ids : @list.List[String],
    new_rhs : @lib.Pp,
    otype : @lib.DiffType,
  ) => {
    let (o_line, o_pp) = gen_pp(old_ids, old_rhs)
    let (n_line, n_pp) = gen_pp(new_ids, new_rhs)
    let hyp_diffs = @lib.diff_str(
      tokenize_string=s => tokenize_string(s),
      o_line,
      n_line,
    )
    if otype == Added {
      let rems = removals.val
        .get(pdiff_list_hd(new_ids))
        .unwrap_or(@list.List([]))
      rv.val = rems
        .concat(rv.val)
        .prepend(@lib.add_diff_tags(otype, n_pp, hyp_diffs))
    } else {
      let (_has_added, has_removed) = @lib.has_changes(hyp_diffs)
      if has_removed {
        let d_line = @lib.add_diff_tags(otype, o_pp, hyp_diffs)
        let best = best_match(old_ids)
        if best == "" {
          rv.val = rv.val.prepend(d_line)
        } else {
          let ent = removals.val.get(best).unwrap_or(@list.List([]))
          removals.val = removals.val.insert(best, ent.prepend(d_line))
        }
      }
    }
  }

  // generate only the removals or only the additions for all hypotheses
  let half_diff = (
    o_map : @sorted_map.SortedMap[String, HypInfo],
    n_idents_in_lines : @list.List[@list.List[String]],
    n_map : @sorted_map.SortedMap[String, HypInfo],
    otype : @lib.DiffType,
  ) => {
    for ids_in_line in n_idents_in_lines {
      let (nl_idents, new_rhs) = match n_map.get(pdiff_list_hd(ids_in_line)) {
        Some(ent) => (ent.idents, ent.rhs_pp)
        None => (@list.List([]), @lib.mt())
      }
      let ol_idents_rev = []
      let mut old_rhs : @lib.Pp? = None
      for ident in nl_idents {
        match o_map.get(ident) {
          Some(o_ent) => {
            let eq = o_ent.rhs_pp == new_rhs
            if eq {
              ol_idents_rev.push(ident)
            }
            if eq || old_rhs is None {
              old_rhs = Some(o_ent.rhs_pp)
            }
          }
          None => ()
        }
      }
      let ol_idents = @list.List(ol_idents_rev)
      let old_rhs = old_rhs.unwrap_or(@lib.mt())
      let rhs_eq = old_rhs == new_rhs
      // if RHS differs, only highlight idents new to the context
      let filter_ol = () => {
        if rhs_eq {
          ol_idents
        } else {
          nl_idents.filter(ident => o_map.contains(ident))
        }
      }
      if otype == Added {
        let ol_idents = filter_ol()
        gen_line(ol_idents, old_rhs, nl_idents, new_rhs, otype)
      } else if !rhs_eq || nl_idents.length() != ol_idents.length() {
        let ol_idents = filter_ol()
        gen_line(nl_idents, new_rhs, ol_idents, old_rhs, otype)
      }
    }
  }

  if show_removed() {
    // note reversal of new and old
    half_diff(n_map, o_idents_in_lines, o_map, Removed)
  }
  half_diff(o_map, n_idents_in_lines, n_map, Added)
  rv.val.rev()
}

///|
/// [Proof_diffs.goal]
pub struct ProofDiffGoal {
  ty : @kernel.Constr
  env : @kernel.Env
  sigma : @engine.EvarMap
}

///|
/// [Proof_diffs.make_goal]
pub fn make_goal(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  g : Int32,
) -> ProofDiffGoal raise {
  let evi = sigma.find_undefined(g)
  let env = @engine.evar_filtered_env(env, evi)
  let ty = @engine.evar_concl(evi)
  { ty, env, sigma, }
}

///|
fn pdiff_pr_letype_env(
  goal_concl_style? : Bool,
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impargs? : @list.List[@pretyping.BindingKind],
  t : @kernel.Constr,
) -> @lib.Pp raise {
  let c = @interp.extern_type(
    flags~,
    goal_concl_style?,
    env,
    sigma,
    impargs?,
    t,
  )
  let ppflags = @printing.of_printing_flags(flags)
  @printing.pr_lconstr_expr(flags=ppflags, env, sigma, c)
}

///|
fn pdiff_pp_of_type(
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : @kernel.Constr,
) -> @lib.Pp raise {
  pdiff_pr_letype_env(goal_concl_style=true, flags~, env, sigma, ty)
}

///|
fn pdiff_pr_leconstr_env(
  inctx? : Bool,
  scope? : String,
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @lib.Pp raise {
  let c = @interp.extern_constr(inctx?, scope?, flags~, env, sigma, t)
  let ppflags = @printing.of_printing_flags(flags)
  @printing.pr_lconstr_expr(flags=ppflags, env, sigma, c)
}

///|
fn pdiff_pr_econstr_env(
  inctx? : Bool,
  scope? : String,
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @lib.Pp raise {
  let c = @interp.extern_constr(inctx?, scope?, flags~, env, sigma, t)
  let ppflags = @printing.of_printing_flags(flags)
  @printing.pr_constr_expr(flags=ppflags, env, sigma, c)
}

///|
/// [Proof_diffs.diff_concl]: computes diffs for a single conclusion.
pub fn diff_concl(
  og_s? : ProofDiffGoal,
  flags~ : @pretyping.PrintingFlags,
  ng : ProofDiffGoal,
) -> @lib.Pp raise {
  let o_concl_pp = match og_s {
    Some({ ty: oty, env: oenv, sigma: osigma, }) =>
      pdiff_pp_of_type(flags~, oenv, osigma, oty)
    None => @lib.mt()
  }
  let { ty: nty, env: nenv, sigma: nsigma, } = ng
  let n_concl_pp = pdiff_pp_of_type(flags~, nenv, nsigma, nty)
  let show_removed = show_removed()
  @lib.diff_pp_combined(
    tokenize_string=s => tokenize_string(s),
    show_removed~,
    o_concl_pp,
    n_concl_pp,
  )
}

///|
/// The information of a goal: [(idents, map, concl_pp)].
type PdiffGoalInfo = (
  @list.List[@list.List[String]],
  @sorted_map.SortedMap[String, HypInfo],
  @lib.Pp,
)

///|
/// Fetch info from a goal, returning [(idents, map, concl_pp)] where
/// [idents] is a list with one entry for each hypothesis, in which each
/// entry is the list of idents on the lhs of the hypothesis. [map] is a map
/// from ident to [HypInfo] records. For example: for the hypotheses
///   b : bool
///   n, m : nat
/// [idents] will be [ ["b"]; ["n"; "m"] ] and [map] will contain
///   "b" -> { ["b"], Pp.t for ": bool" }
///   "n" -> { ["n"; "m"], Pp.t for ": nat" }
///   "m" -> { ["n"; "m"], Pp.t for ": nat" }
/// [concl_pp] is the conclusion as a Pp.t
fn pdiff_goal_info(
  flags~ : @pretyping.PrintingFlags,
  goal : ProofDiffGoal,
) -> PdiffGoalInfo raise {
  let map : Ref[@sorted_map.SortedMap[String, HypInfo]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  let line_idents : Ref[@list.List[@list.List[String]]] = Ref(@list.List([]))
  let build_hyp_info = (
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    hyp : @printing.CompactedDecl,
  ) => {
    let (names, body, ty) = hyp.to_tuple()
    let idents = names.map(x => x.0)
    line_idents.val = line_idents.val.prepend(idents)
    let mid = match body {
      Some(c) => {
        let pb = pdiff_pr_leconstr_env(flags~, env, sigma, c)
        let pb = if @engine.is_cast(sigma, c) { @lib.surround(pb) } else { pb }
        @lib.str(" := ") + pb
      }
      None => @lib.mt()
    }
    let ts = pdiff_pp_of_type(flags~, env, sigma, ty)
    let rhs_pp = mid + @lib.str(" : ") + ts
    let make_entry = () => { idents, rhs_pp, }
    for ident in idents {
      map.val = map.val.insert(ident, make_entry())
    }
  }
  try {
    let { ty, env, sigma, } = goal
    // compaction is usually desired [eg for better display]
    let hyps = @printing.compact_named_context(sigma, env.named_context_val())
    for hyp in hyps.rev() {
      build_hyp_info(env, sigma, hyp)
    }
    let concl_pp = pdiff_pp_of_type(flags~, env, sigma, ty)
    (line_idents.val.rev(), map.val, concl_pp)
  } catch {
    e =>
      if @lib.CErrors::noncritical(e) {
        (@list.List([]), map.val, @lib.mt())
      } else {
        raise e
      }
  }
}

///|
fn pdiff_diff_goal_info(
  short~ : Bool,
  o_info : PdiffGoalInfo,
  n_info : PdiffGoalInfo,
) -> (@list.List[@lib.Pp], @lib.Pp) raise {
  let (o_idents_in_lines, o_hyp_map, o_concl_pp) = o_info
  let (n_idents_in_lines, n_hyp_map, n_concl_pp) = n_info
  let show_removed = show_removed()
  let concl_pp = @lib.diff_pp_combined(
    tokenize_string=s => tokenize_string(s),
    show_removed~,
    o_concl_pp,
    n_concl_pp,
  )
  let hyp_diffs_list = if short {
    @list.List([])
  } else {
    diff_hyps(o_idents_in_lines, o_hyp_map, n_idents_in_lines, n_hyp_map)
  }
  (hyp_diffs_list, concl_pp)
}

///|
fn pdiff_unwrap(
  flags~ : @pretyping.PrintingFlags,
  g_s : ProofDiffGoal?,
) -> PdiffGoalInfo raise {
  match g_s {
    Some(g_s) => pdiff_goal_info(flags~, g_s)
    None => (@list.List([]), @sorted_map.SortedMap::empty(), @lib.mt())
  }
}

///|
/// [Proof_diffs.diff_goal]: computes the diff between the goals of two
/// Proofs and returns the highlighted lists of hypotheses and conclusions.
///
/// If the strings used to display the goal are not lexable (this is
/// believed unlikely), this routine will raise [DiffFailure]. This routine
/// may also raise [DiffFailure] under some "impossible" conditions.
///
/// The [short] flag skips computing the diffs of the hypotheses, which
/// allows the Subgoals XML command to fetch just the conclusion of a goal.
pub fn diff_goal(
  short~ : Bool = false,
  og_s? : ProofDiffGoal,
  flags~ : @pretyping.PrintingFlags,
  ng : ProofDiffGoal,
) -> (@list.List[@lib.Pp], @lib.Pp) raise {
  // OCaml evaluates the arguments right to left
  let n_info = pdiff_goal_info(flags~, ng)
  let o_info = pdiff_unwrap(flags~, og_s)
  pdiff_diff_goal_info(short~, o_info, n_info)
}

// Code to determine which calls to compare between the old and new proofs

///|
fn pdiff_goal_to_evar(g : Int32, sigma : @engine.EvarMap) -> String raise {
  @engine.evar_string(@library.Global::env(), sigma, g)
}

///|
/// [db_goal_map] (debug, unused upstream: [@@@ocaml.warning "-32"])
#warnings("-unused_value")
fn pdiff_db_goal_map(
  op : @proofs.Proof?,
  np : @proofs.Proof,
  ng_to_og : @sorted_map.SortedMap[Int32, Int32],
) -> Unit raise {
  let printf = (s : String) => (pdiff_stdout.val)(s)
  let pr_goals = (title : String, prf : @proofs.Proof) => {
    printf("\{title}: ")
    let { goals, sigma, .. } = prf.data()
    for g in goals {
      printf("\{g} -> \{pdiff_goal_to_evar(g, sigma)}  ")
    }
    let gs = prf
      .all_goals()
      .difference(
        goals.fold(init=@sorted_set.SortedSet::empty(), (s, g) => s.insert(g)),
      )
    for g in gs {
      printf("\{g}  ")
    }
  }
  pr_goals("New Goals", np)
  match op {
    Some(op) => pr_goals("\nOld Goals", op)
    None => ()
  }
  printf("\nGoal map: ")
  ng_to_og.each((ng, og) => printf("\{ng} -> \{og}  "))
  let mut unmapped = np.all_goals()
  ng_to_og.each((ng, _) => unmapped = unmapped.remove(ng))
  if unmapped.length() > 0 {
    printf("\nUnmapped goals: ")
    for ng in unmapped {
      printf("\{ng}  ")
    }
  }
  printf("\n")
}

///|
/// [Proof_diffs.goal_map]
pub struct GoalMap {
  priv osigma : @engine.EvarMap
  priv map : @sorted_map.SortedMap[Int32, Int32]
}

///|
/// [Proof_diffs.map_goal]: if not found, returning [None] treats the goal
/// as new and it will be diff highlighted.
pub fn map_goal(g : Int32, gm : GoalMap) -> ProofDiffGoal? raise {
  match gm.map.get(g) {
    None => None
    Some(g) => Some(make_goal(@library.Global::env(), gm.osigma, g))
  }
}

///|
/// Create a map from new goals to old goals for proof diff.
fn pdiff_make_goal_map_i(
  op : @proofs.Proof,
  np : @proofs.Proof,
) -> @sorted_map.SortedMap[Int32, Int32] {
  let ogs = op.all_goals()
  let ngs = np.all_goals()
  let { sigma, .. } = np.data()
  let fold_old_evar = (acc : @sorted_map.SortedMap[Int32, Int32], oevk : Int32) => {
    match sigma.find_opt(oevk) {
      None => acc // evar got deleted, maybe by Optimize Proof?
      Some(evi) =>
        match @engine.evar_body(evi) {
          EvarEmpty =>
            if ngs.contains(oevk) {
              acc.insert(oevk, oevk)
            } else {
              // lost evar, probably a bug but we don't want to assert false
              // in proof diffs
              acc
            }
          EvarDefined(body) => {
            let evars = @engine.evars_of_term(sigma, body)
            // remove lost evars (not sure if worth doing)
            let evars = evars.intersection(ngs)
            evars.fold(init=acc, (acc, e) => {
              if acc.contains(e) {
                acc
              } else {
                acc.insert(e, oevk)
              }
            })
          }
        }
    }
  }
  ogs.fold(init=@sorted_map.SortedMap::empty(), fold_old_evar)
}

///|
/// [Proof_diffs.make_goal_map]: generates a map from [np] to [op] that maps
/// changed goals to their prior forms. The map doesn't include entries for
/// unchanged goals; unchanged goals will have the same goal id in both
/// versions. [op] and [np] must be from the same proof document and [op]
/// must be for a state before [np].
pub fn make_goal_map(op : @proofs.Proof, np : @proofs.Proof) -> GoalMap {
  let map = pdiff_make_goal_map_i(op, np)
  { osigma: op.data().sigma, map, }
}

///|
/// [Proof_diffs.notify_proof_diff_failure]
pub fn notify_proof_diff_failure(msg : String) -> Unit {
  @lib.Feedback::msg_notice(
    @lib.str("Unable to compute diffs: ") + @lib.str(msg),
  )
}

///|
/// [Pp.prlist_with_sep fnl pr l] with a raising [pr] (applied left to
/// right, as [List.map]).
fn[A] pdiff_prlist_with_sep(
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
/// [Proof_diffs.diff_proofs]
pub fn diff_proofs(
  diff_opt~ : DiffOpt,
  old? : @proofs.Proof,
  flags~ : @pretyping.PrintingFlags,
  proof : @proofs.Proof,
) -> @lib.Pp raise {
  let pp_proof = (p : @proofs.Proof) => {
    let (sigma, env) = p.get_proof_context()
    let pprf = p.partial_proof()
    pdiff_prlist_with_sep(
      @lib.fnl,
      c => pdiff_pr_econstr_env(flags~, env, sigma, c),
      pprf,
    )
  }
  match diff_opt {
    DiffOff => pp_proof(proof)
    _ =>
      try {
        let n_pp = pp_proof(proof)
        let o_pp = match old {
          None => @lib.mt()
          Some(old) => pp_proof(old)
        }
        let show_removed = diff_opt == DiffRemoved
        @lib.diff_pp_combined(
          tokenize_string=s => tokenize_string(s),
          show_removed~,
          o_pp,
          n_pp,
        )
      } catch {
        @lib.DiffFailure(msg) => {
          notify_proof_diff_failure(msg)
          pp_proof(proof)
        }
        e => raise e
      }
  }
}
