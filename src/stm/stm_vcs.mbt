// Port of stm/stm.ml, part 1: the types of the document (transactions,
// steps, cached states, boxes), [Vcs_aux] and the imperative [VCS] module
// (the document Rocq is currently processing).
//
// Deviations:
// - Names: [aast] is [Aast], [branch_type] is [BranchType] ([Master],
//   [Proof], [Edit]), [cmd_t] [CmdT], [qed_t] [QedT], [seff_t] [SeffT]
//   ([ReplayCommand], [CherryPickEnv]), [transaction] [Transaction], [step]
//   [Step], [visit] [Visit], [cached_state] [CachedState], [backup]
//   [Backup], [box] [Box] ([ProofTask], [ProofBlock]), [pt] [Pt],
//   [VCS.state_info] [StateInfo], [VCS.vcs] [StmVcs]. [fork_t] and
//   [alias_t] are tuples. The modules [VCS] and [Vcs_aux] are the private
//   namespaces [VCS::] and [VcsAux::]; [VCS.branch_info] is
//   [BranchInfo[Stateid, BranchType]].
// - [Vcs_aux.Expired] (= [VCS.Expired]) is the suberror [VcsExpired].
// - [type doc = int] is the struct [Doc] (always [Doc::dummy()], as the
//   OCaml [dummy_doc]).
// - [Vcs_aux.find_proof_at_depth] returns [None] where OCaml raises
//   [Failure "find_proof_at_depth"] (always caught by its callers).
// - [AsyncTaskQueue.cancel_switch] is [Ref[Bool]].
// - [DynBlockData] ([Dyn.Make ()]) is [@clib.Dyn] with the private
//   registry [dyn_block_data].
// - [assert false], [Option.get None] and the [assert]s abort.
// - [VCS.print] (which writes a .dot file in /tmp and runs [dot] when the
//   debug flag [misc] is set) does nothing: no file system or processes;
//   [VCS.NB] (its non-blocking thread) is not ported.
// - [Vernacstate.Synterp.parsing] raises [@library.NotFound] on a state
//   without parser summary (OCaml: [Not_found]); [get_parsing_state]
//   propagates it.

///|
/// [Vcs_aux.Expired]: the state is not (or no more) in the document.
pub(all) suberror VcsExpired

///|
/// [type doc]: a document (there is only one, [dummy_doc]).
#derive(Eq, Debug)
pub struct Doc {
  priv id : Int32
}

///|
/// [dummy_doc]
pub fn Doc::dummy() -> Doc {
  { id: 0, }
}

///|
/// [Feedback.doc_id] of a document.
pub fn Doc::to_int(self : Doc) -> Int32 {
  self.id
}

///|
let dummy_doc : Doc = { id: 0, }

///|
/// [aast]
pub struct Aast {
  priv verbose : Bool
  priv indentation : Int32
  priv strlen : Int32
  /// mutable: Proof using hinted by aux file
  priv mut expr : @vernac.VernacControl
}

///|
/// [pr_ast]
fn pr_ast(a : Aast) -> @lib.Pp raise {
  @lib.int(a.indentation) + @lib.str(" ") + @vernac.pr_vernac(a.expr)
}

///|
/// [may_pierce_opaque]: commands piercing opaque.
fn may_pierce_opaque(e : @vernac.VernacExpr) -> Bool {
  match e {
    VernacSynPure(VernacPrint(_)) => true
    VernacSynterp(VernacExtend(n, _)) =>
      n.ext_plugin == "rocq-runtime.plugins.extraction"
    _ => false
  }
}

///|
/// [branch_type] (= [Vcs_.Branch.t Kind.t]); [depth] is [Int].
pub(all) enum BranchType {
  Master
  Proof(Int32)
  Edit(@lib.Stateid, @lib.Stateid, @vernac.VernacQedType, Branch)
}

///|
/// [cqueue]
#derive(Eq)
enum CQueue {
  MainQueue
  SkipQueue
}

///|
/// [cmd_t]
pub struct CmdT {
  /// is a tactic
  priv ctac : Bool
  /// is a side-effecting command in the middle of a proof
  priv ceff : Bool
  priv cast : Aast
  priv cids : @list.List[String]
  priv cblock : String?
  priv cqueue : CQueue
  priv cancel_switch : Ref[Bool]
}

///|
/// [fork_t]
pub type ForkT = (Aast, Branch, @vernac.OpacityGuarantee, @list.List[String])

///|
/// [future_proof]
pub type FutureProof = @vernac.Future[@vernac.ClosedProofOutput?]

///|
/// [qed_t]
pub struct QedT {
  priv qast : Aast
  priv keep : @vernac.VernacQedType
  priv mut fproof : (FutureProof?, Ref[Bool])?
  priv brname : Branch
  priv brinfo : BranchInfo[@lib.Stateid, BranchType]
}

///|
/// [seff_t]
pub enum SeffT {
  ReplayCommand(Aast)
  CherryPickEnv
}

///|
/// [alias_t]
pub type AliasT = (@lib.Stateid, Aast)

///|
/// [transaction]
pub enum Transaction {
  Cmd(CmdT)
  Fork(ForkT)
  Qed(QedT)
  Sideff(SeffT)
  Alias(AliasT)
  Noop
}

///|
/// [step]
enum Step {
  SCmd(CmdT)
  SFork(ForkT, @lib.Stateid?)
  SQed(QedT, @lib.Stateid)
  SSideff(SeffT, @lib.Stateid)
  SAlias(AliasT)
}

///|
/// [visit]
struct Visit {
  step : Step
  next : @lib.Stateid
}

///|
/// [mkTransTac cast cblock cqueue]
fn mk_trans_tac(cast : Aast, cblock : String?, cqueue : CQueue) -> Transaction {
  Cmd({
    ctac: true,
    cast,
    cblock,
    cqueue,
    cids: @list.empty(),
    ceff: false,
    cancel_switch: Ref(false),
  })
}

///|
/// [mkTransCmd cast cids ceff cqueue]
fn mk_trans_cmd(
  cast : Aast,
  cids : @list.List[String],
  ceff : Bool,
  cqueue : CQueue,
) -> Transaction {
  Cmd({
    ctac: false,
    cast,
    cblock: None,
    cqueue,
    cids,
    ceff,
    cancel_switch: Ref(false),
  })
}

///|
/// [cached_state]
pub enum CachedState {
  EmptyState
  ParsingState(@parsing.FrozenT)
  FullState(@vernac.Vernacstate)
  ErrorState(@parsing.FrozenT?, @vernac.FutureIExn)
}

///|
/// [branch]
pub type BranchPair = (Branch, BranchInfo[@lib.Stateid, BranchType])

///|
/// [backup]
pub struct Backup {
  priv mine : BranchPair
  priv others : @list.List[BranchPair]
}

///|
/// [DynBlockData]
let dyn_block_data : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [static_block_declaration]: a proof block. Example of document:
///
///    .. { tac1. tac2. } ..
///
/// Corresponding DAG:
///
///    .. (3) <-- { -- (4) <-- tac1 -- (5) <-- tac2 -- (6) <-- } -- (7) ..
///
/// [block_start = 5] (the first state that could fail in the block),
/// [block_stop = 7] (the node that may absorb the error),
/// [dynamic_switch = 4] (dynamic check on this node), [carry_on_data]
/// (extra data from static to dynamic checks).
pub(all) struct StaticBlockDeclaration {
  block_start : @lib.Stateid
  block_stop : @lib.Stateid
  dynamic_switch : @lib.Stateid
  carry_on_data : @clib.Dyn
}

///|
/// [pt]
pub struct Pt {
  priv lemma : @lib.Stateid
  priv qed : @lib.Stateid
}

///|
/// [box]: clusters of nodes implemented as Dag properties (proof blocks and
/// entire proofs), which must not overlap.
pub enum Box {
  ProofTask(Pt)
  ProofBlock(StaticBlockDeclaration, String)
}

///|
/// [VCS.vcs]
pub type StmVcs = Vcs[@lib.Stateid, BranchType, Transaction, StateInfo, Box]

///|
/// [VCS.state_info]
pub struct StateInfo {
  /// debug cache: how many times was computed
  priv mut n_reached : Int32
  /// open goals: indentation
  priv mut n_goals : Int32
  /// state value
  priv mut state : CachedState
  priv proof_mode : String?
  priv mut vcs_backup : (StmVcs?, Backup?)
}

///|
/// [stm_doc_type]: the main document type associated to a VCS.
#derive(Eq, Debug)
pub(all) enum StmDocType {
  /// file path
  VoDoc(String)
  /// file path
  VosDoc(String)
  /// module path
  Interactive(@sysinit.Top)
}

// ---------------------------------------------------------------------------
// Vcs_aux: functions that work on a Vcs with a specific branch type

///|
enum VcsAux {}

///|
/// [Vcs_aux.proof_nesting vcs]
fn[E, I, D] VcsAux::proof_nesting(
  vcs : Vcs[@lib.Stateid, BranchType, E, I, D],
) -> Int32 raise {
  let mut m = 0
  for b in vcs.branches() {
    match vcs.get_branch(b).kind {
      Proof(n) => m = if n > m { n } else { m }
      Edit(_) => m = if 1 > m { 1 } else { m }
      Master => ()
    }
  }
  m
}

///|
/// [Vcs_aux.find_proof_at_depth vcs pl] ([None]: OCaml's [Failure]).
fn[E, I, D] VcsAux::find_proof_at_depth(
  vcs : Vcs[@lib.Stateid, BranchType, E, I, D],
  pl : Int32,
) -> BranchPair? raise {
  let l = vcs.branches().map(h => (h, vcs.get_branch(h)))
  for p in l {
    match p.1.kind {
      Proof(n) => if n == pl { return Some(p) }
      Edit(_) => @lib.anomaly(@lib.str("find_proof_at_depth"))
      Master => ()
    }
  }
  None
}

///|
/// [Vcs_aux.visit vcs id]
fn[I, D] VcsAux::visit(
  vcs : Vcs[@lib.Stateid, BranchType, Transaction, I, D],
  id : @lib.Stateid,
) -> Visit raise {
  if id == @lib.Stateid::initial() {
    @lib.anomaly(@lib.str("Visiting the initial state id."))
  } else if id == @lib.Stateid::dummy() {
    @lib.anomaly(@lib.str("Visiting the dummy state id."))
  } else {
    guard vcs.dag().from_node(id) is Some(l) else { raise VcsExpired }
    match l.to_array() {
      [(n, Cmd(x))] => { step: SCmd(x), next: n, }
      [(n, Alias(x))] => { step: SAlias(x), next: n, }
      [(n, Fork(x))] => { step: SFork(x, None), next: n, }
      [(n, Fork(x)), (p, Noop)] | [(p, Noop), (n, Fork(x))] =>
        { step: SFork(x, Some(p)), next: n, }
      [(n, Qed(x)), (p, Noop)] | [(p, Noop), (n, Qed(x))] =>
        { step: SQed(x, p), next: n, }
      [(n, Sideff(CherryPickEnv)), (p, Noop)]
      | [(p, Noop), (n, Sideff(CherryPickEnv))] =>
        { step: SSideff(CherryPickEnv, p), next: n, }
      [(n, Sideff(ReplayCommand(x))), (p, Noop)]
      | [(p, Noop), (n, Sideff(ReplayCommand(x)))] =>
        { step: SSideff(ReplayCommand(x), p), next: n, }
      [(n, Sideff(ReplayCommand(x)))] =>
        { step: SSideff(ReplayCommand(x), @lib.Stateid::dummy()), next: n, }
      _ =>
        @lib.anomaly(@lib.str("Malformed VCS at node " + id.to_string() + "."))
    }
  }
}

// ---------------------------------------------------------------------------
// VCS: imperative wrap around Vcs

///|
enum VCS {}

///|
fn VCS::default_info(proof_mode : String?) -> StateInfo {
  {
    n_reached: 0,
    n_goals: 0,
    state: EmptyState,
    proof_mode,
    vcs_backup: (None, None),
  }
}

///|
let vcs_cur : Ref[StmVcs] = Ref(Vcs::empty(@lib.Stateid::dummy(), Master))

///|
let vcs_doc_type : Ref[StmDocType] = Ref(Interactive(TopLogical("")))

///|
let vcs_ldir : Ref[@kernel.DirPath] = Ref(@kernel.DirPath::empty())

///|
/// [VCS.init dt id ps]
fn VCS::init(dt : StmDocType, id : @lib.Stateid, ps : @parsing.FrozenT) -> Doc {
  vcs_doc_type.val = dt
  vcs_cur.val = Vcs::empty(id, Master)
  let info = { ..VCS::default_info(None), state: ParsingState(ps), }
  vcs_cur.val = vcs_cur.val.set_info(id, info)
  dummy_doc
}

///|
fn VCS::set_ldir(ld : @kernel.DirPath) -> Unit {
  vcs_ldir.val = ld
}

///|
fn VCS::get_ldir() -> @kernel.DirPath {
  vcs_ldir.val
}

///|
fn VCS::is_interactive() -> Bool {
  vcs_doc_type.val is Interactive(_)
}

///|
fn VCS::is_vos_doc() -> Bool {
  vcs_doc_type.val is VosDoc(_)
}

///|
fn VCS::current_branch() -> Branch {
  vcs_cur.val.current_branch()
}

///|
fn VCS::checkout(head : Branch) -> Unit {
  vcs_cur.val = vcs_cur.val.checkout(head)
}

///|
fn VCS::branches() -> @list.List[Branch] {
  vcs_cur.val.branches()
}

///|
fn VCS::get_branch(head : Branch) -> BranchInfo[@lib.Stateid, BranchType] raise {
  vcs_cur.val.get_branch(head)
}

///|
fn VCS::get_branch_pos(head : Branch) -> @lib.Stateid raise {
  VCS::get_branch(head).pos
}

///|
/// [VCS.new_node ?id proof_mode ()]
fn VCS::new_node(id? : @lib.Stateid, proof_mode : String?) -> @lib.Stateid {
  let id = match id {
    Some(id) => id
    None => @lib.Stateid::fresh()
  }
  guard vcs_cur.val.get_info(id) is None else {
    abort("Stm.VCS.new_node: the node " + id.to_string() + " already exists")
  }
  vcs_cur.val = vcs_cur.val.set_info(id, VCS::default_info(proof_mode))
  id
}

///|
fn VCS::merge(
  id : @lib.Stateid,
  ours~ : Transaction,
  into? : Branch,
  branch : Branch,
) -> Unit raise {
  vcs_cur.val = vcs_cur.val.merge(id, ours~, theirs=Noop, into?, branch)
}

///|
fn VCS::delete_branch(branch : Branch) -> Unit {
  vcs_cur.val = vcs_cur.val.delete_branch(branch)
}

///|
fn VCS::reset_branch(branch : Branch, id : @lib.Stateid) -> Unit {
  vcs_cur.val = vcs_cur.val.reset_branch(branch, id)
}

///|
fn VCS::commit(id : @lib.Stateid, t : Transaction) -> Unit raise {
  vcs_cur.val = vcs_cur.val.commit(id, t)
}

///|
fn VCS::rewrite_merge(
  id : @lib.Stateid,
  ours~ : Transaction,
  at~ : @lib.Stateid,
  branch : Branch,
) -> Unit raise {
  vcs_cur.val = vcs_cur.val.rewrite_merge(id, ours~, theirs=Noop, at~, branch)
}

///|
fn VCS::reachable(id : @lib.Stateid) -> @sorted_set.SortedSet[@lib.Stateid] {
  vcs_cur.val.reachable(id)
}

///|
/// [VCS.mk_branch_name]
fn VCS::mk_branch_name(a : Aast) -> Branch {
  Branch::make(
    match a.expr.v.expr {
      VernacSynPure(VernacDefinition(_, ({ v: Name(i), .. }, _), _)) => i
      VernacSynPure(
        VernacStartTheoremProof(_, More((({ v: i, .. }, _), _), tail=Empty)),
      ) => i
      VernacSynPure(VernacInstance(({ v: Name(i), .. }, _), _, _, _, _)) => i
      _ => "branch"
    },
  )
}

///|
/// [VCS.edit_branch]
let vcs_edit_branch : Branch = Branch::make("edit")

///|
fn VCS::branch(
  root? : @lib.Stateid,
  pos? : @lib.Stateid,
  name : Branch,
  kind : BranchType,
) -> Unit raise {
  vcs_cur.val = vcs_cur.val.branch(root?, pos?, name, kind)
}

///|
fn VCS::get_info(id : @lib.Stateid) -> StateInfo raise VcsExpired {
  match vcs_cur.val.get_info(id) {
    Some(x) => x
    None => raise VcsExpired
  }
}

///|
fn VCS::set_state(id : @lib.Stateid, s : CachedState) -> Unit raise {
  let info = VCS::get_info(id)
  info.state = s
  let is_full_state_valid = s is FullState(_)
  if async_proofs_is_master(cur_opt()) && is_full_state_valid {
    // XXX should be taken in input
    (hook_state_ready.val)(dummy_doc, id)
  }
}

///|
fn VCS::get_state(id : @lib.Stateid) -> CachedState raise VcsExpired {
  VCS::get_info(id).state
}

///|
fn VCS::get_parsing_state(id : @lib.Stateid) -> @parsing.FrozenT? raise {
  stm_pperr_endline(() => {
    @lib.str("retrieve parsing state state ") +
    @lib.str(id.to_string()) +
    @lib.str(" }}}")
  })
  match VCS::get_info(id).state {
    FullState(s) => Some(s.synterp.parsing())
    ParsingState(s) => Some(s)
    ErrorState(s, _) => s
    EmptyState => None
  }
}

///|
fn VCS::set_parsing_state(
  id : @lib.Stateid,
  ps : @parsing.FrozenT,
) -> Unit raise VcsExpired {
  let info = VCS::get_info(id)
  let new_state = match info.state {
    FullState(_) | ParsingState(_) | ErrorState(_) =>
      abort("Stm.VCS.set_parsing_state: the state is not empty")
    EmptyState => ParsingState(ps)
  }
  info.state = new_state
}

///|
fn VCS::get_proof_mode(id : @lib.Stateid) -> String? raise VcsExpired {
  VCS::get_info(id).proof_mode
}

///|
fn VCS::reached(id : @lib.Stateid) -> Unit raise VcsExpired {
  let info = VCS::get_info(id)
  info.n_reached = info.n_reached + 1
}

///|
fn VCS::goals(id : @lib.Stateid, n : Int32) -> Unit raise VcsExpired {
  VCS::get_info(id).n_goals = n
}

///|
fn VCS::cur_tip() -> @lib.Stateid raise {
  VCS::get_branch_pos(VCS::current_branch())
}

///|
fn VCS::proof_nesting() -> Int32 raise {
  VcsAux::proof_nesting(vcs_cur.val)
}

///|
fn VCS::checkout_shallowest_proof_branch() -> Unit raise {
  if vcs_cur.val.branches().any(b => b.equal(vcs_edit_branch)) {
    VCS::checkout(vcs_edit_branch)
  } else {
    let pl = VCS::proof_nesting()
    match VcsAux::find_proof_at_depth(vcs_cur.val, pl) {
      Some((branch, _)) => VCS::checkout(branch)
      None => VCS::checkout(branch_master)
    }
  }
}

///|
/// [VCS.propagate_sideff ~action]: copies the transaction on every open
/// branch.
fn VCS::propagate_sideff(action~ : SeffT) -> @list.List[@lib.Stateid] raise {
  VCS::branches()
  .filter(b => !b.equal(branch_master))
  .map(b => {
    VCS::checkout(b)
    let proof_mode = VCS::get_proof_mode(VCS::get_branch_pos(b))
    let id = VCS::new_node(proof_mode)
    VCS::merge(id, ours=Sideff(action), into=b, branch_master)
    id
  })
}

///|
/// [VCS.propagate_qed ()]
fn VCS::propagate_qed() -> Unit raise {
  VCS::branches()
  .filter(b => !b.equal(branch_master))
  .each(b => {
    VCS::checkout(b)
    let proof_mode = VCS::get_proof_mode(VCS::get_branch_pos(b))
    let id = VCS::new_node(proof_mode)
    guard VCS::get_parsing_state(VCS::get_branch_pos(b)) is Some(parsing) else {
      abort("Stm.VCS.propagate_qed: no parsing state")
    }
    VCS::merge(id, ours=Sideff(CherryPickEnv), into=b, branch_master)
    VCS::set_parsing_state(id, parsing)
  })
}

///|
fn VCS::visit(id : @lib.Stateid) -> Visit raise {
  VcsAux::visit(vcs_cur.val, id)
}

///|
/// The first [nodes_in_slice] of upstream (with the transactions, from
/// [block_stop] back to [block_start]).
fn VCS::nodes_in_slice_tr(
  block_start~ : @lib.Stateid,
  block_stop~ : @lib.Stateid,
) -> @list.List[(@lib.Stateid, Transaction)] raise {
  fn aux(id : @lib.Stateid) -> @list.List[(@lib.Stateid, Transaction)] raise {
    if id == block_start {
      @list.empty()
    } else {
      match VCS::visit(id) {
        { next: n, step: SCmd(x), } => aux(n).prepend((id, Cmd(x)))
        { next: n, step: SAlias(x), } => aux(n).prepend((id, Alias(x)))
        { next: n, step: SSideff(ReplayCommand(x), _), } =>
          aux(n).prepend((id, Sideff(ReplayCommand(x))))
        _ =>
          @lib.anomaly(
            @lib.str(
              "Cannot slice from " +
              block_start.to_string() +
              " to " +
              block_stop.to_string() +
              ".",
            ),
          )
      }
    }
  }

  aux(block_stop)
}

///|
/// [VCS.slice ~block_start ~block_stop]: copies a slice of the DAG, keeping
/// only the last known valid state. When it copies a state, it drops the
/// libobjects and keeps only the structure.
fn VCS::slice(
  block_start~ : @lib.Stateid,
  block_stop~ : @lib.Stateid,
) -> StmVcs raise {
  let l = VCS::nodes_in_slice_tr(block_start~, block_stop~)
  fn copy_info(v : StmVcs, id : @lib.Stateid) -> StmVcs raise {
    let info = VCS::get_info(id)
    v.set_info(id, { ..info, state: EmptyState, vcs_backup: (None, None), })
  }

  fn make_shallow(s : CachedState) -> CachedState {
    match s {
      FullState(st) => FullState(@vernac.VernacstateStm::make_shallow(st))
      x => x
    }
  }

  fn copy_info_w_state(v : StmVcs, id : @lib.Stateid) -> StmVcs raise {
    let info = VCS::get_info(id)
    v.set_info(id, {
      ..info,
      state: make_shallow(info.state),
      vcs_backup: (None, None),
    })
  }

  fn copy_proof_blockes(v : StmVcs) -> StmVcs {
    let nodes = v.dag().all_nodes()
    let props = nodes.fold(init=@list.empty(), (pl, n) => {
      vcs_cur.val.property_of(n).concat(pl)
    })
    // CList.sort_uniquize Dag.Property.compare
    let props = props.to_array()
    props.sort_by((a, b) => a.compare(b))
    let uniq : Array[DagProperty[@lib.Stateid, Box]] = []
    for p in props {
      if uniq.last() is Some(q) && q.equal(p) {
        continue
      }
      uniq.push(p)
    }
    uniq.fold(init=v, (v, p) => {
      v.create_property(@list.from_iter(p.having_it().iter()), p.data())
    })
  }

  let v : StmVcs = Vcs::empty(block_start, Master)
  let v = copy_info(v, block_start)
  let v = l
    .rev()
    .fold(init=v, (v, tr) => {
      let v = v.commit(tr.0, tr.1)
      copy_info(v, tr.0)
    })
  // Stm should have reached the beginning of proof
  guard VCS::get_state(block_start) is FullState(_) else {
    abort("Stm.VCS.slice: the beginning of the proof is not reached")
  }
  // We put in the new dag the most recent state known to master
  fn fill(id : @lib.Stateid) -> StmVcs raise {
    match VCS::get_state(id) {
      EmptyState | ErrorState(_) | ParsingState(_) =>
        fill(VcsAux::visit(v, id).next)
      FullState(_) => copy_info_w_state(v, id)
    }
  }

  let v = fill(block_stop)
  // We put in the new dag the first state (since Qed shall run on it, see
  // check_task_aux)
  let v = copy_info_w_state(v, block_start)
  copy_proof_blockes(v)
}

///|
/// [VCS.nodes_in_slice ~block_start ~block_stop]
fn VCS::nodes_in_slice(
  block_start~ : @lib.Stateid,
  block_stop~ : @lib.Stateid,
) -> @list.List[@lib.Stateid] raise {
  VCS::nodes_in_slice_tr(block_start~, block_stop~).map(x => x.0).rev()
}

///|
fn VCS::topo_invariant(l : @list.List[@lib.Stateid]) -> Bool {
  let all = l.rev_fold(init=@sorted_set.SortedSet::empty(), (s, x) => {
    s.insert(x)
  })
  l.all(x => {
    let props = vcs_cur.val.property_of(x)
    let sets = props.map(p => p.having_it())
    sets.all(s => s.is_subset(all) || all.is_subset(s))
  })
}

///|
fn VCS::create_proof_task_box(
  l : @list.List[@lib.Stateid],
  qed~ : @lib.Stateid,
  block_start~ : @lib.Stateid,
) -> Unit raise {
  if !VCS::topo_invariant(l) {
    @lib.anomaly(@lib.str("overlapping boxes."))
  }
  vcs_cur.val = vcs_cur.val.create_property(
    l,
    ProofTask({ qed, lemma: block_start, }),
  )
}

///|
fn VCS::create_proof_block(
  decl : StaticBlockDeclaration,
  name : String,
) -> Unit raise {
  let l = VCS::nodes_in_slice(
    block_start=decl.block_start,
    block_stop=decl.block_stop,
  )
  if !VCS::topo_invariant(l) {
    @lib.anomaly(@lib.str("overlapping boxes."))
  }
  vcs_cur.val = vcs_cur.val.create_property(l, ProofBlock(decl, name))
}

///|
fn VCS::box_of(id : @lib.Stateid) -> @list.List[Box] {
  vcs_cur.val.property_of(id).map(p => p.data())
}

///|
fn VCS::delete_boxes_of(id : @lib.Stateid) -> Unit {
  vcs_cur.val
  .property_of(id)
  .each(x => vcs_cur.val = vcs_cur.val.delete_property(x))
}

///|
fn VCS::proof_task_box_of(id : @lib.Stateid) -> Pt? raise {
  let l = VCS::box_of(id).filter_map(b => {
    match b {
      ProofTask(x) => Some(x)
      _ => None
    }
  })
  match l {
    Empty => None
    More(x, tail=Empty) => Some(x)
    _ => @lib.anomaly(@lib.str("node with more than 1 proof task box."))
  }
}

///|
fn VCS::gc() -> Unit raise {
  let old_vcs = vcs_cur.val
  let (new_vcs, erased_nodes) = old_vcs.gc()
  for id in erased_nodes {
    match VcsAux::visit(old_vcs, id).step {
      SQed({ fproof: Some((_, cancel_switch)), .. }, _)
      | SCmd({ cancel_switch, .. }) => cancel_switch.val = true
      _ => ()
    }
  }
  vcs_cur.val = new_vcs
}

///|
/// [VCS.print ?now ()]: see the header.
fn VCS::print() -> Unit {

}

///|
fn VCS::backup() -> StmVcs {
  vcs_cur.val
}

///|
fn VCS::restore(v : StmVcs) -> Unit {
  vcs_cur.val = v
}
