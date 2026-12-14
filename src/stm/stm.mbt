// Port of stm/stm.ml (+ stm.mli), part 4: the STM API (initialization,
// documents, add / observe / finish / join / edit_at / query, the TTY API
// and the hooks).
//
// The modules of src/stm: dag.mbt (dag.ml), vcs.mbt (vcs.ml), stm.ml split
// into async_opts.mbt (AsyncOpts, Hooks), stm_vcs.mbt (document types,
// Vcs_aux, VCS), stm_state.mbt (State, Backtrack, hints, proof blocks),
// stm_reach.mbt (ProofTask, Slaves, Reach) and this file,
// proof_block_delimiter.mbt (proofBlockDelimiter.ml) and stmargs.mbt
// (stmargs.ml).
//
// Not ported (no processes, threads or marshalling): asyncTaskQueue.ml,
// workerPool.ml, tQueue.ml, spawned.ml, partac.ml, the worker side of
// [ProofTask] and [QueryTask], and CoqworkmgrApi (see stm_reach.mbt for
// the behaviour of the scheduler without workers).
//
// Names: the API is the namespace [Stm::] ([Stm::new_doc],
// [Stm::add], ...); [stm_init_options] is [StmInitOptions], [add_focus]
// is [AddFocus] ([NewAddTip], [Unfocus]), [focus] is [StmFocus],
// [edit_focus] is [EditFocus] ([NewTip], [Focus]), [document] is
// [StmVcs]. The hooks are set with [Stm::state_computed_hook], ...
//
// Deviations:
// - [~doc] arguments are kept but unused (there is a single document, as
//   upstream).
// - [init_process]: [Spawned.init_channels], [CoqworkmgrApi.init],
//   [Control.enable_thread_delay] (no threads) and [Partac.enable_par]
//   (the parallel [par:] solver, which needs workers) are not ported; with
//   [-async-proofs-tac-j n > 0], [par:] uses the sequential solver of
//   ComTactic.
// - [new_doc]: the private flag [extra-env=...] (environment of workers) is
//   parsed and ignored.
// - [current_proof_depth] keeps the upstream behaviour (the inner
//   [distance] starts at the branch position, so it returns 0).
// - [Stm::stop_worker] does nothing (no workers).
// - Errors carry the state ids [(valid, id)] attached by [Stateid.add]
//   (see stm_state.mbt): [@vernac.FutureIExn::capture(e).state_id] (as
//   upstream [Stateid.get (snd (Exninfo.capture e))]).

///|
/// The STM API.
pub enum Stm {}

///|
/// [stm_init_options]
pub(all) struct StmInitOptions {
  /// The STM does set some internal flags differently depending on the
  /// specified [doc_type].
  doc_type : StmDocType
  /// Injects Require and Set/Unset commands before the initial state is
  /// ready
  injections : @list.List[@sysinit.InjectionCommand]
}

///|
/// [add_focus]
#derive(Eq, Debug)
pub(all) enum AddFocus {
  NewAddTip
  Unfocus(@lib.Stateid)
}

///|
/// [focus]
#derive(Eq, Debug)
pub(all) struct StmFocus {
  start : @lib.Stateid
  stop : @lib.Stateid
  tip : @lib.Stateid
}

///|
/// [edit_focus]
#derive(Eq, Debug)
pub(all) enum EditFocus {
  NewTip
  Focus(StmFocus)
}

///|
/// [branch_result]
enum BranchResult {
  BrOk
  BrUnfocus(@lib.Stateid)
}

///|
/// [async_proofs_workers_extra_env]
let async_proofs_workers_extra_env : Ref[Array[String]] = Ref([])

///|
/// [init_process stm_flags]
pub fn Stm::init_process(stm_flags : StmOpt) -> Unit raise {
  // Spawned.init_channels (): no channels
  stm_set_cur_opt(stm_flags)
  // CoqworkmgrApi.init priority: no worker manager
  // Control.enable_thread_delay := true when APon: no threads
  if @lib.async_proofs_worker_id.val == "master" &&
    cur_opt().async_proofs_n_tacworkers > 0 {
    // Partac.enable_par ~spawn_args ~nworkers: not ported (no workers)
    ()
  }
}

///|
/// [init_core ()]
pub fn Stm::init_core() -> Unit {
  State::register_root_state()
}

///|
/// [Str.split_delim (Str.regexp c) s]
fn stm_split_delim(s : String, c : String) -> Array[String] {
  s.split(c).map(x => x.to_string()).to_array()
}

///|
/// [new_doc { doc_type; injections }]
pub fn Stm::new_doc(opts : StmInitOptions) -> (Doc, @lib.Stateid) raise {
  let { doc_type, injections, } = opts
  // We must reset the whole state before creating a document!
  State::restore_root_state()
  let doc = {
    let ps = @parsing.Procq::freeze()
    VCS::init(doc_type, @lib.Stateid::initial(), ps)
  }
  @kernel.allow_delayed_constants.val = cur_opt().async_proofs_mode != APoff
  let top = match doc_type {
    Interactive(top) => @sysinit.dirpath_of_top(top)
    VoDoc(f) | VosDoc(f) => {
      let ldir = @sysinit.dirpath_of_top(TopPhysical(f))
      VCS::set_ldir(ldir)
      stm_set_compilation_hints(f)
      ldir
    }
  }
  // Start this library and import initial libraries.
  @sysinit.start_library(intern=@vernac.fs_intern, top~, injections)
  // We record the state at this point!
  State::define_(
    doc~,
    cache=true,
    redefine=true,
    () => (),
    @lib.Stateid::initial(),
  )
  Backtrack::record()
  Slaves::init()
  if async_proofs_is_master(cur_opt()) {
    stm_prerr_endline(() => "Initializing workers")
    // Query.init: no workers
    let opts = match cur_opt().async_proofs_private_flags {
      None => []
      Some(s) => stm_split_delim(s, ",")
    }
    for s in opts {
      if s.has_prefix("extra-env=") {
        let env = s.substring(start="extra-env=".length())
        async_proofs_workers_extra_env.val = stm_split_delim(env, ";")
        break
      }
    }
  }
  (doc, VCS::cur_tip())
}

///|
/// [observe ~doc id]
pub fn Stm::observe(doc~ : Doc, id : @lib.Stateid) -> Unit raise {
  (hook_sentence_exec.val)(id)
  let vcs = VCS::backup()
  Reach::known_state(doc~, cache=VCS::is_interactive(), id) catch {
    e => {
      let e = exn_capture(e)
      VCS::print()
      VCS::restore(vcs)
      e.iraise()
    }
  }
  VCS::print()
}

///|
/// [finish ~doc]
pub fn Stm::finish(doc~ : Doc) -> @vernac.Vernacstate raise {
  let head = VCS::current_branch()
  Stm::observe(doc~, VCS::get_branch_pos(head))
  let tip = VCS::cur_tip()
  if !State::is_cached(cache=true, tip) {
    @lib.anomaly(@lib.str("Stm.finish: tip not cached"))
  }
  VCS::print()
  State::get_cached(tip)
}

///|
/// [wait ~doc]
pub fn Stm::wait(doc~ : Doc) -> Unit raise {
  Stm::observe(doc~, VCS::get_branch_pos(branch_master))
  Slaves::wait_all_done()
  VCS::print()
}

///|
/// [join_admitted_proofs id]
fn join_admitted_proofs(id : @lib.Stateid) -> Unit raise {
  if id == @lib.Stateid::initial() {
    ()
  } else {
    let view = VCS::visit(id)
    match view.step {
      SQed({ keep: VtKeep(VtKeepAxiom), fproof: Some((fp, _)), .. }, _) => {
        if fp is Some(fp) {
          ignore(fp.force())
        }
        join_admitted_proofs(view.next)
      }
      _ => join_admitted_proofs(view.next)
    }
  }
}

///|
/// [check_no_err_states ~doc visited id]: error resiliency may have
/// tolerated some broken commands.
fn check_no_err_states(
  visited : @sorted_set.SortedSet[@lib.Stateid],
  id : @lib.Stateid,
) -> @sorted_set.SortedSet[@lib.Stateid] raise {
  if visited.contains(id) {
    visited
  } else {
    match state_of_id(id) {
      Error(e) => raise e
      _ => {
        let view = VCS::visit(id)
        match view.step {
          SQed(_, id) => {
            let visited = check_no_err_states(visited.insert(id), id)
            check_no_err_states(visited, view.next)
          }
          _ => check_no_err_states(visited.insert(id), view.next)
        }
      }
    }
  }
}

///|
/// [join ~doc]
pub fn Stm::join(doc~ : Doc) -> Unit raise {
  Stm::wait(doc~)
  stm_prerr_endline(() => "Joining the environment")
  @vernac.OpaquesSummary::join()
  stm_prerr_endline(() => "Joining Admitted proofs")
  join_admitted_proofs(VCS::get_branch_pos(branch_master))
  stm_prerr_endline(() => "Checking no error states")
  ignore(
    check_no_err_states(
      @sorted_set.SortedSet::singleton(@lib.Stateid::initial()),
      VCS::get_branch_pos(branch_master),
    ),
  )
  let tip = VCS::cur_tip()
  if !State::is_cached(cache=true, tip) {
    @lib.anomaly(@lib.str("Stm.join: tip not cached"))
  }
  VCS::print()
}

///|
/// [merge_proof_branch ~valid ?id qast keep brname]
fn merge_proof_branch(
  valid~ : @lib.Stateid,
  id? : @lib.Stateid,
  qast : Aast,
  keep : @vernac.VernacQedType,
  brname : Branch,
) -> BranchResult raise {
  let brinfo = VCS::get_branch(brname)
  let qed = (fproof : (FutureProof?, Ref[Bool])?) => {
    Qed({ qast, keep, brname, brinfo, fproof, })
  }
  match brinfo {
    { kind: Proof(_), .. } => {
      VCS::checkout(branch_master)
      let id = VCS::new_node(id?, None)
      guard VCS::get_parsing_state(VCS::cur_tip()) is Some(parsing) else {
        abort("Stm.merge_proof_branch: no parsing state")
      }
      VCS::merge(id, ours=qed(None), brname)
      VCS::set_parsing_state(id, parsing)
      VCS::delete_branch(brname)
      VCS::propagate_qed()
      BrOk
    }
    { kind: Edit(qed_id, master_id, _, _), .. } => {
      let ofp = match VCS::visit(qed_id) {
        { step: SQed({ fproof, .. }, _), .. } => fproof
        _ => abort("Stm.merge_proof_branch: not a Qed")
      }
      VCS::rewrite_merge(qed_id, ours=qed(ofp), at=master_id, brname)
      VCS::delete_branch(brname)
      VCS::gc()
      // XXX should be taken in input
      Reach::known_state(doc=dummy_doc, redefine_qed=true, cache=false, qed_id)
      VCS::checkout(branch_master)
      BrUnfocus(qed_id)
    }
    { kind: Master, .. } =>
      State::exn_on(
        valid~,
        @lib.Stateid::dummy(),
        exn_null(@vernac.NoCurrentProof),
      ).iraise()
  }
}

///|
/// [handle_failure (e, info) vcs]
fn[T] handle_failure(e : @vernac.FutureIExn, vcs : StmVcs) -> T raise {
  VCS::restore(vcs)
  VCS::print()
  e.iraise()
}

///|
/// [snapshot_vos ~doc ~output_native_objects ldir long_f_dot_vo]
pub fn Stm::snapshot_vos(
  doc~ : Doc,
  output_native_objects~ : Bool,
  ldir : @kernel.DirPath,
  long_f_dot_vo : String,
) -> Unit raise {
  let _ : @vernac.Vernacstate = Stm::finish(doc~)
  if VCS::branches().length() > 1 {
    @lib.user_err(@lib.str("Cannot dump a vos with open proofs."))
  }
  // LATER: when create_vos is true, it could be more efficient to not
  // allocate the futures; but for now it seems useful for synchronization
  // of the workers, below, [snapshot] gets computed even if [create_vos] is
  // true.
  let tasks = Slaves::dump_snapshot()
  let except = tasks.fold(init=@sorted_set.SortedSet::empty(), (e, t) => {
    e.insert(t.0.uuid)
  })
  let todo_proofs = @vernac.TodoProofs::ProofsTodoSomeEmpty(except)
  @vernac.Library::save_library_to(
    todo_proofs,
    output_native_objects~,
    ldir,
    long_f_dot_vo,
  )
}

///|
/// [reset_task_queue ()]: clears the task queue (after having built a .vos
/// in batch mode).
pub fn Stm::reset_task_queue() -> Unit {
  Slaves::reset_task_queue()
}

///|
/// [process_back_meta_command ~newtip ~head oid aast]: we process a meta
/// command found in the document.
fn process_back_meta_command(
  newtip~ : @lib.Stateid,
  head~ : Branch,
  oid : @lib.Stateid,
  aast : Aast,
) -> BranchResult raise {
  let valid = VCS::get_branch_pos(head)
  guard VCS::get_parsing_state(oid) is Some(old_parsing) else {
    abort("Stm.process_back_meta_command: no parsing state")
  }
  // Merge in and discard all the branches currently open that were not
  // open in [oid]
  let { mine, others, } = Backtrack::branches_of(oid)
  let mine_others = others.prepend(mine)
  VCS::branches().each(branch => {
    if !mine_others.any(p => p.0.equal(branch)) {
      ignore(merge_proof_branch(valid~, aast, VtDrop, branch))
    }
  })
  // We add a node on top of every branch, to represent state aliasing
  VCS::checkout_shallowest_proof_branch()
  let head = VCS::current_branch()
  VCS::branches().each(b => {
    VCS::checkout(b)
    let id = if b.equal(head) { Some(newtip) } else { None }
    let proof_mode = VCS::get_proof_mode(VCS::cur_tip())
    let id = VCS::new_node(id?, proof_mode)
    VCS::commit(id, Alias((oid, aast)))
    VCS::set_parsing_state(id, old_parsing)
  })
  VCS::checkout_shallowest_proof_branch()
  Backtrack::record()
  BrOk
}

///|
/// [get_allow_nested_proofs]: the option "Nested Proofs Allowed".
let get_allow_nested_proofs : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=@vernac.stm_allow_nested_proofs_option_name,
  value=false,
) catch {
  _ => abort("Stm: cannot declare the option Nested Proofs Allowed")
}

///|
/// [process_transaction ~doc ?newtip x c]: adds a node in the document.
fn process_transaction(
  newtip? : @lib.Stateid,
  x : Aast,
  c : @vernac.VernacClassification,
) -> BranchResult raise {
  let newtip = match newtip {
    Some(t) => t
    None => @lib.Stateid::fresh()
  }
  let { expr, .. } = x
  stm_pperr_endline(() => @lib.str("{{{ processing: ") + pr_ast(x))
  let vcs = VCS::backup()
  try {
    let head = VCS::current_branch()
    VCS::checkout(head)
    guard VCS::get_parsing_state(VCS::get_branch_pos(head))
      is Some(head_parsing) else {
      abort("Stm.process_transaction: no parsing state")
    }
    let proof_mode = VCS::get_proof_mode(VCS::get_branch_pos(head))
    let rc = {
      stm_prerr_endline(() => {
        "  classified as: " + @vernac.string_of_vernac_classification(c)
      })
      match c {
        // Meta
        VtMeta => {
          let id = Backtrack::undo_vernac_classifier(expr)
          process_back_meta_command(newtip~, head~, id, x)
        }
        // Query
        VtQuery => {
          let id = VCS::new_node(id=newtip, proof_mode)
          let queue = if VCS::is_vos_doc() &&
            VCS::get_branch(head).kind is Master &&
            may_pierce_opaque(x.expr.v.expr) {
            SkipQueue
          } else {
            MainQueue
          }
          VCS::commit(id, mk_trans_cmd(x, @list.empty(), false, queue))
          VCS::set_parsing_state(id, head_parsing)
          Backtrack::record()
          BrOk
        }
        // Proof
        VtStartProof((guarantee, names)) =>
          if !(get_allow_nested_proofs.get)() && VCS::proof_nesting() > 0 {
            let msg = @lib.strbrk(
              "Nested proofs are discouraged and not allowed by default. " +
              "This error probably means that you forgot to close the last \"Proof.\" with \"Qed.\" or \"Defined.\". " +
              "If you really intended to use nested proofs, you can do so by turning the \"Nested Proofs Allowed\" flag on.",
            )
            State::exn_on(
              valid=@lib.Stateid::dummy(),
              newtip,
              exn_null(@lib.UserError(None, msg)),
            ).iraise()
          } else {
            let proof_mode = Some(@vernac.Synterp::get_default_proof_mode())
            let id = VCS::new_node(id=newtip, proof_mode)
            let bname = VCS::mk_branch_name(x)
            VCS::checkout(branch_master)
            if head.equal(branch_master) {
              VCS::commit(id, Fork((x, bname, guarantee, names)))
              VCS::branch(bname, Proof(VCS::proof_nesting() + 1))
            } else {
              VCS::branch(bname, Proof(VCS::proof_nesting() + 1))
              VCS::merge(id, ours=Fork((x, bname, guarantee, names)), head)
            }
            VCS::set_parsing_state(id, head_parsing)
            Backtrack::record()
            BrOk
          }
        VtProofStep(proof_block_detection=cblock) => {
          let id = VCS::new_node(id=newtip, proof_mode)
          let queue = MainQueue
          VCS::commit(id, mk_trans_tac(x, cblock, queue))
          // Static proof block detection delayed until an error really
          // occurs. If/when and UI will make something useful with this
          // piece of info, detection should occur here.
          VCS::set_parsing_state(id, head_parsing)
          Backtrack::record()
          BrOk
        }
        VtQed(keep) => {
          let valid = VCS::get_branch_pos(head)
          let rc = merge_proof_branch(valid~, id=newtip, x, keep, head)
          VCS::checkout_shallowest_proof_branch()
          Backtrack::record()
          rc
        }
        // Side effect in a (still open) proof is replayed on all branches
        VtSideff((l, w)) => {
          let id = VCS::new_node(id=newtip, proof_mode)
          let new_ids = match VCS::get_branch(head).kind {
            Edit(_) => {
              VCS::commit(id, mk_trans_cmd(x, l, true, MainQueue))
              @list.empty()
            }
            Master => {
              VCS::commit(id, mk_trans_cmd(x, l, false, MainQueue))
              @list.empty()
            }
            Proof(_) => {
              VCS::checkout(branch_master)
              VCS::commit(id, mk_trans_cmd(x, l, true, MainQueue))
              // We can't replay a Definition since universes may be
              // differently inferred. This holds in Coq >= 8.5
              let action = match x.expr.v.expr {
                VernacSynPure(VernacDefinition(_, _, DefineBody(_))) =>
                  CherryPickEnv
                _ => ReplayCommand(x)
              }
              VCS::propagate_sideff(action~)
            }
          }
          VCS::checkout_shallowest_proof_branch()
          Backtrack::record()
          let parsing_state = match w {
            VtNow => {
              // We need to execute to get the new parsing state
              Stm::observe(
                doc=dummy_doc,
                VCS::get_branch_pos(VCS::current_branch()),
              )
              let parsing = @parsing.Procq::freeze()
              // If execution has not been put in cache, we need to save the
              // parsing state
              if VCS::get_info(id).state is EmptyState {
                VCS::set_parsing_state(id, parsing)
              }
              parsing
            }
            VtLater => {
              VCS::set_parsing_state(id, head_parsing)
              head_parsing
            }
          }
          // We save the parsing state on non-master branches
          new_ids.each(id => {
            if VCS::get_info(id).state is EmptyState {
              VCS::set_parsing_state(id, parsing_state)
            }
          })
          BrOk
        }
        VtProofMode(proof_mode) => {
          let id = VCS::new_node(id=newtip, Some(proof_mode))
          VCS::commit(id, mk_trans_cmd(x, @list.empty(), false, MainQueue))
          VCS::set_parsing_state(id, head_parsing)
          Backtrack::record()
          BrOk
        }
      }
    }
    stm_pperr_endline(() => {
      @lib.str("processed with ") +
      (match rc {
        BrOk =>
          @lib.seq([
            @lib.str("newtip ("),
            @lib.str(VCS::cur_tip().to_string()),
            @lib.str(")"),
          ])
        _ => @lib.str("unfocus")
      }) +
      @lib.str(" }}}")
    })
    VCS::print()
    rc
  } catch {
    e => handle_failure(exn_capture(e), vcs)
  }
}

///|
/// [get_ast ~doc id]
pub fn Stm::get_ast(
  doc~ : Doc,
  id : @lib.Stateid,
) -> @vernac.VernacControl? raise {
  ignore(doc)
  match VCS::visit(id).step {
    SCmd({ cast: { expr, .. }, .. })
    | SFork(({ expr, .. }, _, _, _), _)
    | SSideff(ReplayCommand({ expr, .. }), _)
    | SQed({ qast: { expr, .. }, .. }, _) => Some(expr)
    SAlias(_) | SSideff(CherryPickEnv, _) => None
  }
}

///|
/// [stop_worker n]: no workers.
pub fn Stm::stop_worker(n : String) -> Unit {
  ignore(n)
}

///|
/// [parse_sentence ~doc sid ~entry pa]: reads a sentence from [pa] with
/// the parsing state of [sid]; [entry] receives the current proof mode.
pub fn[A] Stm::parse_sentence(
  doc~ : Doc,
  sid : @lib.Stateid,
  entry~ : (String?) -> @parsing.Entry[A],
  pa : @parsing.Parsable,
) -> A raise {
  ignore(doc)
  guard VCS::get_parsing_state(sid) is Some(ps) else {
    abort("Stm.parse_sentence: no parsing state")
  }
  let proof_mode = VCS::get_proof_mode(sid)
  @parsing.Procq::unfreeze(ps)
  @parsing.Procq::entry_parse(entry(proof_mode), pa)
}

///|
/// [ind_len_loc_of_id sid]
fn ind_len_loc_of_id(sid : @lib.Stateid) -> (Int32, Int32, @lib.Loc?)? raise {
  if sid == @lib.Stateid::initial() {
    None
  } else {
    match VCS::visit(sid).step {
      SCmd({ ctac: true, cast: { indentation, strlen, expr, .. }, .. }) =>
        Some((indentation, strlen, expr.loc))
      _ => None
    }
  }
}

///|
/// [compute_indentation ?loc sid]: if the beginning of the command is
/// different than the start we are in a new line, thus indentation follows
/// from the starting position. Otherwise, we use the previous one plus the
/// offset.
fn compute_indentation(
  loc : @lib.Loc?,
  sid : @lib.Stateid,
) -> (Int32, Int32) raise {
  match loc {
    None => (0, 0)
    Some(loc) => {
      // The effective length is the length on the last line
      let len = loc.ep - loc.bp
      let prev_indent = match ind_len_loc_of_id(sid) {
        None => 0
        Some((i, l, _)) => i + l
      }
      // Now if the line has not changed, the need to add the previous
      // indent
      let eff_indent = loc.bp - loc.bol_pos
      if loc.bol_pos == 0 {
        (eff_indent + prev_indent, len)
      } else {
        (eff_indent, len)
      }
    }
  }
}

///|
/// [add ~doc ~ontop ?newtip verbose ast]: adds a new line to the document;
/// [ontop] must be the current tip. If [newtip] is provided, then the
/// returned state id is guaranteed to be [newtip].
pub fn Stm::add(
  doc~ : Doc,
  ontop~ : @lib.Stateid,
  newtip? : @lib.Stateid,
  verb : Bool,
  ast : @vernac.VernacControl,
) -> (Doc, @lib.Stateid, AddFocus) raise {
  (hook_document_add.val)(ast, ontop)
  let loc = ast.loc
  let cur_tip = VCS::cur_tip()
  if ontop != cur_tip {
    @lib.user_err(
      loc?,
      @lib.str("Stm.add called for a different state (") +
      @lib.str(ontop.to_string()) +
      @lib.str(") than the tip: ") +
      @lib.str(cur_tip.to_string()) +
      @lib.str(".") +
      @lib.fnl() +
      @lib.str("This is not supported yet, sorry."),
    )
  }
  let (indentation, strlen) = compute_indentation(loc, ontop)
  // XXX: Classifiy vernac should be moved inside process transaction
  let clas = @vernac.classify_vernac(ast)
  let aast = { verbose: verb, indentation, strlen, expr: ast, }
  match process_transaction(newtip?, aast, clas) {
    BrOk => (doc, VCS::cur_tip(), NewAddTip)
    BrUnfocus(qed_id) => (doc, qed_id, Unfocus(VCS::cur_tip()))
  }
}

///|
/// [query ~doc ~at ~route s]: [s] is parsed and executed on the state
/// [at], throwing away side effects except messages.
pub fn Stm::query(
  doc~ : Doc,
  at~ : @lib.Stateid,
  route~ : Int32,
  s : @parsing.Parsable,
) -> Unit raise {
  State::purify(
    (s : @parsing.Parsable) => {
      if at == @lib.Stateid::dummy() {
        ignore(Stm::finish(doc=dummy_doc))
      } else {
        Reach::known_state(doc~, cache=true, at)
      }
      while true {
        match
          Stm::parse_sentence(doc~, at, entry=pm => @vernac.main_entry(pm), s) {
          None => break
          Some(ast) => {
            let loc = ast.loc
            let (indentation, strlen) = compute_indentation(loc, at)
            let st = State::get_cached(at)
            let aast = { verbose: true, indentation, strlen, expr: ast, }
            ignore(stm_vernac_interp(route~, at, st, aast))
          }
        }
      }
    },
    s,
  )
}

///|
/// [on_cur_branch id] of [edit_at].
fn edit_on_cur_branch(id : @lib.Stateid) -> Bool raise {
  fn aux(cur : @lib.Stateid) -> Bool raise {
    match VCS::visit(cur) {
      { step: SFork(_), .. } => false
      { next, .. } => if id == cur { true } else { aux(next) }
    }
  }

  aux(VCS::get_branch_pos(VCS::current_branch()))
}

///|
/// [is_pure_aux id] of [edit_at].
fn edit_is_pure_aux(id : @lib.Stateid) -> Bool raise {
  let view = VCS::visit(id)
  match view.step {
    SCmd(_) => edit_is_pure_aux(view.next)
    SFork(_) => true
    _ => false
  }
}

///|
/// [master_for_br root tip] of [edit_at].
fn edit_master_for_br(
  root : @lib.Stateid,
  tip : @lib.Stateid,
) -> @lib.Stateid raise {
  if tip == @lib.Stateid::initial() {
    tip
  } else {
    match VCS::visit(tip) {
      { step: SFork(_) | SQed(_), .. } => tip
      { step: SSideff(ReplayCommand(_), id), .. } => id
      { step: SSideff(_), .. } => tip
      { next, .. } => edit_master_for_br(root, next)
    }
  }
}

///|
/// [edit_at ~doc id]: [NewTip] when the requested [id] is the new document
/// tip (the document portion following [id] is dropped); [Focus fo] when
/// [fo.tip] is the new document tip, the document between [id] and
/// [fo.stop] has been dropped, the portion between [fo.stop] and [fo.tip]
/// has been kept ([fo.start] is the start of the editing zone).
pub fn Stm::edit_at(doc~ : Doc, id : @lib.Stateid) -> (Doc, EditFocus) raise {
  guard VCS::is_interactive() else {
    abort("Stm.edit_at: not an interactive document")
  }
  (hook_document_edit.val)(id)
  if id == @lib.Stateid::dummy() {
    @lib.anomaly(@lib.str("edit_at dummy."))
  }
  let vcs = VCS::backup()
  let is_pure = (id : @lib.Stateid) => {
    match VCS::visit(id).step {
      SQed(_, last_step) => edit_is_pure_aux(last_step)
      _ => abort("Stm.edit_at: not a Qed")
    }
  }
  let is_ancestor_of_cur_branch = (id : @lib.Stateid) => {
    VCS::reachable(VCS::get_branch_pos(VCS::current_branch())).contains(id)
  }
  let has_failed = (qed_id : @lib.Stateid) => {
    match VCS::visit(qed_id) {
      { step: SQed({ fproof: Some((Some(fp), _)), .. }, _), .. } => fp.is_exn()
      _ => false
    }
  }
  let reopen_branch = (
    start : @lib.Stateid,
    at_id : @lib.Stateid,
    qed_id : @lib.Stateid,
    tip : @lib.Stateid,
    old_branch : Branch,
  ) => {
    ignore(at_id)
    let (master_id, cancel_switch, keep) = match VCS::visit(qed_id) {
      // Hum, this should be the real start_id in the cluster and not next
      { step: SQed({ fproof: Some((_, cs)), keep, .. }, _), .. } =>
        (start, cs, keep)
      _ => @lib.anomaly(@lib.str("ProofTask not ending with Qed."))
    }
    VCS::branch(
      root=master_id,
      pos=id,
      vcs_edit_branch,
      Edit(qed_id, master_id, keep, old_branch),
    )
    VCS::delete_boxes_of(id)
    cancel_switch.val = true
    Reach::known_state(doc~, cache=VCS::is_interactive(), id)
    VCS::checkout_shallowest_proof_branch()
    Focus({ stop: qed_id, start: master_id, tip, })
  }
  let no_edit = (k : BranchType) => {
    match k {
      Edit(_) => Proof(1)
      x => x
    }
  }
  let backto = (id : @lib.Stateid, bn : Branch?) => {
    VCS::branches().each(b => VCS::delete_branch(b))
    let ancestors = VCS::reachable(id)
    let { mine: (brname, brinfo), others, } = Backtrack::branches_of(id)
    others.each(p => {
      let (name, { kind: k, root, pos, }) = p
      if !name.equal(branch_master) && ancestors.contains(root) {
        VCS::branch(root~, pos~, name, k)
      }
    })
    VCS::reset_branch(branch_master, edit_master_for_br(brinfo.root, id))
    VCS::branch(
      root=brinfo.root,
      pos=brinfo.pos,
      bn.unwrap_or(brname),
      no_edit(brinfo.kind),
    )
    VCS::delete_boxes_of(id)
    VCS::gc()
    VCS::print()
    Reach::known_state(doc~, cache=VCS::is_interactive(), id)
    VCS::checkout_shallowest_proof_branch()
    NewTip
  }
  try {
    let rc = {
      let focused = VCS::branches().any(b => b.equal(vcs_edit_branch))
      let branch_info = match VCS::get_info(id).vcs_backup.1 {
        Some({ mine: (bn, { kind: Proof(_), .. }), .. }) => Some(bn)
        Some({ mine: (_, { kind: Edit(_, _, _, bn), .. }), .. }) => Some(bn)
        _ => None
      }
      match (focused, VCS::proof_task_box_of(id), branch_info) {
        (_, Some(_), None) => abort("Stm.edit_at: proof box without branch")
        (false, Some({ qed: qed_id, lemma: start, }), Some(bn)) => {
          let tip = VCS::cur_tip()
          if has_failed(qed_id) &&
            is_pure(qed_id) &&
            !cur_opt().async_proofs_never_reopen_branch {
            reopen_branch(start, id, qed_id, tip, bn)
          } else {
            backto(id, Some(bn))
          }
        }
        (true, Some(_), Some(bn)) =>
          if edit_on_cur_branch(id) {
            abort("Stm.edit_at: on the current branch")
          } else if is_ancestor_of_cur_branch(id) {
            backto(id, Some(bn))
          } else {
            @lib.anomaly(@lib.str("Cannot leave an Edit branch open."))
          }
        (true, None, _) =>
          if edit_on_cur_branch(id) {
            VCS::reset_branch(VCS::current_branch(), id)
            Reach::known_state(doc~, cache=VCS::is_interactive(), id)
            VCS::checkout_shallowest_proof_branch()
            NewTip
          } else if is_ancestor_of_cur_branch(id) {
            backto(id, None)
          } else {
            @lib.anomaly(@lib.str("Cannot leave an Edit branch open."))
          }
        (false, None, Some(bn)) => backto(id, Some(bn))
        (false, None, None) => backto(id, None)
      }
    }
    VCS::print()
    (doc, rc)
  } catch {
    // OCaml's [with Vcs_aux.Expired] also matches a located [Expired] (the
    // location is in the exninfo upstream, a wrapper here).
    e if @lib.Loc::strip(e) is VcsExpired =>
      @lib.user_err(@lib.str("Unknown state ") + id.print() + @lib.str("."))
    e => {
      let ie = exn_capture(e)
      match ie.state_id {
        None => {
          VCS::print()
          @lib.anomaly(
            @lib.str("edit_at " + id.to_string() + ": ") +
            @lib.CErrors::print_no_report(ie.exn) +
            @lib.str("."),
          )
        }
        Some((_, id)) => {
          stm_prerr_endline(() => "Failed at state " + id.to_string())
          VCS::restore(vcs)
          VCS::print()
          ie.iraise()
        }
      }
    }
  }
}

///|
/// [get_current_state ~doc]
pub fn Stm::get_current_state(doc~ : Doc) -> @lib.Stateid raise {
  ignore(doc)
  VCS::cur_tip()
}

///|
/// [get_ldir ~doc]
pub fn Stm::get_ldir(doc~ : Doc) -> @kernel.DirPath {
  ignore(doc)
  VCS::get_ldir()
}

///|
/// [get_doc did]
pub fn Stm::get_doc(did : Int32) -> Doc {
  ignore(did)
  dummy_doc
}

///|
/// [state_of_id ~doc id]
pub fn Stm::state_of_id(doc~ : Doc, id : @lib.Stateid) -> StmState {
  ignore(doc)
  state_of_id(id)
}

///|
/// [get_proof ~doc id]
pub fn Stm::get_proof(doc~ : Doc, id : @lib.Stateid) -> @proofs.Proof? raise {
  ignore(doc)
  Backtrack::get_proof(id)
}

///|
/// [get_prev_proof ~doc id]: the first state before [id] that has a proof
/// with differences in the underlying proof (ignoring proofview-only
/// changes). Used to compute proof diffs.
pub fn Stm::get_prev_proof(
  doc~ : Doc,
  id : @lib.Stateid,
) -> @proofs.Proof? raise {
  ignore(doc)
  Backtrack::get_prev_proof(id)
}

///|
/// [set_compilation_hints file]
pub fn Stm::set_compilation_hints(file : String) -> Unit {
  stm_set_compilation_hints(file)
}

///|
/// [register_proof_block_delimiter name static dynamic]
pub fn Stm::register_proof_block_delimiter(
  name : String,
  static_ : StaticBlockDetection,
  dynamic : DynamicBlockErrorRecovery,
) -> Unit raise @lib.UserError {
  register_proof_block_delimiter_gen(name, static_, dynamic)
}

// ---------------------------------------------------------------------------
// TTY API (PG, coqtop, coqc)

///|
/// [current_proof_depth ~doc]
pub fn Stm::current_proof_depth(doc~ : Doc) -> Int32 raise {
  ignore(doc)
  let head = VCS::current_branch()
  match VCS::get_branch(head) {
    { kind: Master, .. } => 0
    { pos: cur, kind: Proof(_) | Edit(_), root: _, } => {
      fn distance(root : @lib.Stateid) -> Int32 raise {
        if cur == root {
          0
        } else {
          1 + distance(VCS::visit(cur).next)
        }
      }

      distance(cur)
    }
  }
}

///|
/// [unmangle n]
fn unmangle(n : Branch) -> String raise {
  let n = n.to_string()
  guard n.find("_") is Some(i) else { raise @clib.NotFound }
  let idx = i + 1
  n.substring(start=idx)
}

///|
/// [get_all_proof_names ~doc]
pub fn Stm::get_all_proof_names(doc~ : Doc) -> @list.List[String] raise {
  ignore(doc)
  VCS::branches()
  .filter_map(b => {
    match VCS::get_branch(b) {
      { kind: Proof(_) | Edit(_), .. } => Some(b)
      _ => None
    }
  })
  .map(unmangle)
}

///|
/// [state_computed_hook]
pub fn Stm::state_computed_hook(
  v : (Doc, @lib.Stateid, Bool) -> Unit raise,
) -> Unit {
  hook_state_computed.val = v
}

///|
/// [state_ready_hook]
pub fn Stm::state_ready_hook(v : (Doc, @lib.Stateid) -> Unit raise) -> Unit {
  hook_state_ready.val = v
}

///|
/// [forward_feedback_hook]
pub fn Stm::forward_feedback_hook(v : (@lib.Feedback) -> Unit raise) -> Unit {
  hook_forward_feedback.val = v
}

///|
/// [unreachable_state_hook]
pub fn Stm::unreachable_state_hook(
  v : (Doc, @lib.Stateid, @vernac.FutureIExn) -> Unit raise,
) -> Unit {
  hook_unreachable_state.val = v
}

///|
/// [document_add_hook]
pub fn Stm::document_add_hook(
  v : (@vernac.VernacControl, @lib.Stateid) -> Unit raise,
) -> Unit {
  hook_document_add.val = v
}

///|
/// [document_edit_hook]
pub fn Stm::document_edit_hook(v : (@lib.Stateid) -> Unit raise) -> Unit {
  hook_document_edit.val = v
}

///|
/// [sentence_exec_hook]
pub fn Stm::sentence_exec_hook(v : (@lib.Stateid) -> Unit raise) -> Unit {
  hook_sentence_exec.val = v
}

///|
/// [backup ()]
pub fn Stm::backup() -> StmVcs {
  VCS::backup()
}

///|
/// [restore d]
pub fn Stm::restore(d : StmVcs) -> Unit {
  VCS::restore(d)
}

///|
/// The global state of the document manager (not upstream): the VCS and
/// the per-document globals ([VCS.doc_type], [VCS.ldir], the current state
/// id, the compilation hints and the task queue) and the options
/// ([AsyncOpts.cur_opt], see [set_nested_options]). A toplevel that compiles a
/// library in the middle of another document (the on-demand compilation of
/// dependencies of src/toplevel, a separate process upstream) saves and
/// restores it around the nested document.
pub struct StmGlobals {
  priv vcs : StmVcs
  priv doc_type : StmDocType
  priv ldir : @kernel.DirPath
  priv cur_id : @lib.Stateid
  priv hints : AuxFile
  priv queue : Array[(ProofTaskBuild, Ref[Bool])]?
  priv cur_opt : StmOpt?
}

///|
/// Save the global state of the document manager (not upstream).
pub fn Stm::save_globals() -> StmGlobals {
  {
    vcs: VCS::backup(),
    doc_type: vcs_doc_type.val,
    ldir: vcs_ldir.val,
    cur_id: state_cur_id.val,
    hints: stm_hints.val,
    queue: slaves_queue.val,
    cur_opt: stm_cur_opt_ref.val,
  }
}

///|
/// Restore the global state saved by [save_globals] (not upstream).
pub fn Stm::restore_globals(g : StmGlobals) -> Unit {
  VCS::restore(g.vcs)
  vcs_doc_type.val = g.doc_type
  vcs_ldir.val = g.ldir
  state_cur_id.val = g.cur_id
  stm_hints.val = g.hints
  slaves_queue.val = g.queue
  stm_cur_opt_ref.val = g.cur_opt
}

///|
/// Replace the options set by [init_process] (not upstream): the options of
/// a nested document, compiled between [save_globals] and [restore_globals]
/// (a separate process upstream, initialised with its own options).
pub fn Stm::set_nested_options(o : StmOpt) -> Unit {
  stm_cur_opt_ref.val = Some(o)
}
