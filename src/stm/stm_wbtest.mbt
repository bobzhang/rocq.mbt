// End-to-end tests of the STM: sentences are parsed with
// [Stm::parse_sentence] (with the parsing state and proof mode of the
// tip), added with [Stm::add] and executed with [Stm::observe], on an
// interactive document [Interactive(TopLogical("Top"))]. The Ltac plugin
// is activated by [Declare ML Module "rocq-runtime.plugins.ltac"].
//
// Global state (grammar, summaries, test mode, STM options and hooks) is
// restored after each test.

///|
struct StmT {
  doc : Doc
  /// the position of the next sentence in the whole input
  mut offset : Int32
  /// the messages printed so far
  msgs : Array[String]
  /// the states reported as unreachable
  unreachable_ : Array[String]
}

///|
fn stmt_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse the sentences of [s] one at a time, adding each one on top of the
/// tip and observing the new tip, until the first error.
fn StmT::exec(self : StmT, s : String) -> Unit raise {
  let start = self.offset
  self.offset = start + s.length() + 1
  let pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::create(ToplevelInput, 1, 0, start, start),
    @gramlib.Stream::of_string(offset=start, s),
  )
  while true {
    let tip = Stm::get_current_state(doc=self.doc)
    match
      Stm::parse_sentence(
        doc=self.doc,
        tip,
        entry=pm => @vernac.main_entry(pm),
        pa,
      ) {
      None => break
      Some(ast) => {
        let (_, id, _) = Stm::add(doc=self.doc, ontop=tip, true, ast)
        Stm::observe(doc=self.doc, id)
      }
    }
  }
}

///|
/// Add the sentences of [s] without observing them.
fn StmT::add_only(self : StmT, s : String) -> Unit raise {
  let start = self.offset
  self.offset = start + s.length() + 1
  let pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::create(ToplevelInput, 1, 0, start, start),
    @gramlib.Stream::of_string(offset=start, s),
  )
  while true {
    let tip = Stm::get_current_state(doc=self.doc)
    match
      Stm::parse_sentence(
        doc=self.doc,
        tip,
        entry=pm => @vernac.main_entry(pm),
        pa,
      ) {
      None => break
      Some(ast) => ignore(Stm::add(doc=self.doc, ontop=tip, true, ast))
    }
  }
}

///|
/// Run sentences that must not fail.
fn StmT::ok(self : StmT, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    self.exec(s) catch {
      e => fail("\{s}: " + stmt_msg(e))
    }
  }
}

///|
/// Run a sentence that must fail; return the error and its state ids
/// [(valid, id)] relative to [base] (the tip before the sentence).
fn StmT::err(self : StmT, s : String) -> String raise {
  let base = Stm::get_current_state(doc=self.doc).to_int()
  self.exec(s) catch {
    e => {
      let ie = @vernac.FutureIExn::capture(e)
      let ids = match ie.state_id {
        None => "no state id"
        Some((valid, id)) => {
          let valid = if valid == @lib.Stateid::dummy() {
            "dummy"
          } else {
            "+\{valid.to_int() - base}"
          }
          "valid=\{valid} id=+\{id.to_int() - base}"
        }
      }
      let loc = match @lib.Loc::get_loc(e) {
        Some(loc) =>
          " at \{loc.bp - (self.offset - s.length() - 1)}-\{loc.ep - (self.offset - s.length() - 1)}"
        None => ""
      }
      return ids + loc + ": " + stmt_msg(e)
    }
  }
  fail("\{s}: no error")
}

///|
let stmt_prelude : Array[String] = [
  "Declare ML Module \"rocq-runtime.plugins.ltac\".", "Set Default Proof Mode \"Classic\".",
  "Inductive True : Prop := I : True.", "Inductive nat : Set := O : nat | S : forall _ : nat, nat.",
]

///|
/// A new interactive document with the prelude; [f] runs in it.
fn stmt_with(opts? : StmOpt, f : (StmT) -> Unit raise) -> Unit raise {
  let gram = @parsing.Procq::freeze()
  defer (@parsing.Procq::unfreeze(gram) catch { _ => () })
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  let opt0 = stm_cur_opt_ref.val
  stm_cur_opt_ref.val = None
  defer {
    stm_cur_opt_ref.val = opt0
  }
  let unreachable0 = hook_unreachable_state.val
  defer {
    hook_unreachable_state.val = unreachable0
  }
  let msgs = []
  let unreachable_ = []
  let fid = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(_, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(fid)
  Stm::init_process(opts.unwrap_or(stm_default_opts(spawn_args=@list.List([]))))
  @library.Lib::init()
  @vernac.OpaquesSummary::init()
  @library.Global::set_indices_matter(false)
  Stm::init_core()
  let (doc, _) = Stm::new_doc({
    doc_type: Interactive(TopLogical("Top")),
    injections: @list.List([]),
  })
  Stm::unreachable_state_hook((_, id, ie) => {
    unreachable_.push(id.to_string() + ": " + stmt_msg(ie.exn))
  })
  let t = { doc, offset: 0, msgs, unreachable_, }
  t.ok(stmt_prelude)
  msgs.clear()
  f(t)
}

///|
/// The kind of the transaction of the state [id].
fn stmt_kind(id : @lib.Stateid) -> String raise {
  match VCS::visit(id).step {
    SCmd({ ctac, ceff, .. }) => "Cmd(tac=\{ctac}, eff=\{ceff})"
    SFork((_, _, _, names), _) => "Fork(\{@debug.to_string(names)})"
    SQed({ keep, .. }, _) =>
      "Qed(" +
      (match keep {
        VtKeep(VtKeepOpaque) => "opaque"
        VtKeep(VtKeepDefined) => "defined"
        VtKeep(VtKeepAxiom) => "axiom"
        VtDrop => "drop"
      }) +
      ")"
    SSideff(ReplayCommand(_), _) => "Sideff(replay)"
    SSideff(CherryPickEnv, _) => "Sideff(cherry-pick)"
    SAlias(_) => "Alias"
  }
}

///|
test "stm: Definition, Check, Lemma ... Qed" {
  stmt_with(t => {
    inspect(
      Stm::get_ldir(doc=t.doc).to_string(),
      content=(
        #|
      ),
    )
    t.ok([
      "Definition one := S O.", "Check one.", "Lemma triv : True.", "Proof.",
    ])
    let tip = Stm::get_current_state(doc=t.doc)
    // the proof is open: one proof branch
    inspect(Stm::current_proof_depth(doc=t.doc), content="0")
    debug_inspect(
      Stm::get_all_proof_names(doc=t.doc),
      content=(
        #|<List: ["triv"]>
      ),
    )
    inspect(Stm::get_proof(doc=t.doc, tip) is Some(_), content="true")
    t.ok(["exact I.", "Qed.", "Check triv."])
    debug_inspect(
      t.msgs,
      content=(
        #|["one is defined", "one\n     : nat", "triv\n     : True"]
      ),
    )
    debug_inspect(
      Stm::get_all_proof_names(doc=t.doc),
      content=(
        #|<List: []>
      ),
    )
    let st = Stm::finish(doc=t.doc)
    inspect(st.interp.lemmas is None, content="true")
    Stm::join(doc=t.doc)
  })
}

///|
test "stm: classification of the transactions" {
  stmt_with(t => {
    let base = Stm::get_current_state(doc=t.doc)
    t.ok([
      "Definition one := S O.", "Check one.", "Lemma triv : True.", "Proof.", "exact I.",
      "Defined.",
    ])
    let kinds = []
    let classes = []
    let mut id = Stm::get_current_state(doc=t.doc)
    while id != base {
      kinds.push(stmt_kind(id))
      if Stm::get_ast(doc=t.doc, id) is Some(ast) {
        classes.push(
          @vernac.string_of_vernac_classification(@vernac.classify_vernac(ast)),
        )
      }
      id = VCS::visit(id).next
    }
    kinds.rev_in_place()
    classes.rev_in_place()
    // the Qed is merged on master: its parent on master is the Fork
    debug_inspect(
      kinds,
      content=(
        #|[
        #|  "Cmd(tac=false, eff=false)",
        #|  "Cmd(tac=false, eff=false)",
        #|  "Fork(<List: [\"triv\"]>)",
        #|  "Qed(defined)",
        #|]
      ),
    )
    debug_inspect(
      classes,
      content=(
        #|["Sideff Later", "Query", "StartProof", "Qed(keep)"]
      ),
    )
  })
}

///|
test "stm: errors carry their state ids; edit_at and re-add" {
  stmt_with(t => {
    t.ok(["Definition one := S O."])
    let good = Stm::get_current_state(doc=t.doc)
    // the error is raised when the new state is observed
    inspect(
      t.err("Definition two := S tw."),
      content=(
        #|valid=+0 id=+1 at 20-22: The reference tw was not found in the current environment.
      ),
    )
    // the error state is not cached: observing it again fails again
    let bad = Stm::get_current_state(doc=t.doc)
    inspect(bad == good, content="false")
    inspect(
      try Stm::observe(doc=t.doc, bad) catch {
        e => stmt_msg(e)
      } noraise {
        _ => "no error"
      },
      content=(
        #|The reference tw was not found in the current environment.
      ),
    )
    inspect(t.unreachable_.length() > 0, content="true")
    inspect(Stm::state_of_id(doc=t.doc, bad) is Error(_), content="true")
    // go back to the last good state and retry
    let (_, focus) = Stm::edit_at(doc=t.doc, good)
    inspect(focus is NewTip, content="true")
    inspect(Stm::get_current_state(doc=t.doc) == good, content="true")
    t.ok(["Definition two := S one.", "Check two."])
    debug_inspect(
      t.msgs,
      content=(
        #|[
        #|  "one is defined",
        #|  "The reference tw was not found in the current environment.",
        #|  "two is defined",
        #|  "two\n     : nat",
        #|]
      ),
    )
    // unknown states
    inspect(
      try Stm::edit_at(doc=t.doc, bad) |> ignore catch {
        e => stmt_msg(e).replace_all(old=bad.to_string(), new="<bad>")
      } noraise {
        _ => "no error"
      },
      content=(
        #|Unknown state <bad>.
      ),
    )
  })
}

///|
test "stm: errors in proofs, nested proofs, pending proofs" {
  stmt_with(t => {
    t.ok(["Lemma triv : True.", "Proof."])
    inspect(
      t.err("exact O."),
      content=(
        #|valid=+0 id=+1 at 6-7: The term "O" has type "nat" while it is expected to have type "True".
      ),
    )
    let (_, _) = Stm::edit_at(
      doc=t.doc,
      VCS::visit(Stm::get_current_state(doc=t.doc)).next,
    )
    inspect(
      t.err("Lemma nested : True."),
      content=(
        #|valid=dummy id=+2: Nested proofs are discouraged and not allowed by default. This error probably
        #|means that you forgot to close the last "Proof." with "Qed." or "Defined.".
        #|If you really intended to use nested proofs, you can do so by turning the
        #|"Nested Proofs Allowed" flag on.
      ),
    )
    // finish with an open proof: the state has a pending proof
    let st = Stm::finish(doc=t.doc)
    inspect(st.interp.lemmas is Some(_), content="true")
    debug_inspect(
      Stm::get_all_proof_names(doc=t.doc),
      content=(
        #|<List: ["triv"]>
      ),
    )
    t.ok(["exact I.", "Qed."])
    inspect(Stm::finish(doc=t.doc).interp.lemmas is None, content="true")
  })
}

///|
test "stm: add on a state that is not the tip" {
  stmt_with(t => {
    let base = Stm::get_current_state(doc=t.doc)
    t.ok(["Definition one := S O."])
    let pa = @parsing.Procq::parsable_make(
      @gramlib.Stream::of_string("Check one."),
    )
    let ast = Stm::parse_sentence(
      doc=t.doc,
      base,
      entry=pm => @vernac.main_entry(pm),
      pa,
    ).unwrap()
    inspect(
      try Stm::add(doc=t.doc, ontop=base, true, ast) |> ignore catch {
        e =>
          stmt_msg(e)
          .replace_all(old=base.to_string(), new="<base>")
          .replace_all(
            old=Stm::get_current_state(doc=t.doc).to_string(),
            new="<tip>",
          )
      } noraise {
        _ => "no error"
      },
      content=(
        #|Stm.add called for a different state (<base>) than the tip: <tip>.
        #|This is not supported yet, sorry.
      ),
    )
  })
}

///|
test "stmargs: parse_args" {
  let (opts, rest) = Stmargs::parse_args(
    @sysinit.coqargs_default,
    @list.List([
      "-async-proofs", "on", "-foo", "-async-proofs-j", "3", "-async-proofs-tactic-error-resilience",
      "curly,par", "-async-proofs-delegation-threshold", "0.5", "bar", "-async-proofs-never-reopen-branch",
    ]),
  )
  debug_inspect(
    rest,
    content=(
      #|<List: ["-foo", "bar"]>
    ),
  )
  inspect(opts.async_proofs_mode == APon, content="true")
  inspect(opts.async_proofs_n_workers, content="3")
  @debug.debug_inspect(
    opts.async_proofs_tac_error_resilience,
    content=(
      #|FOnly(<List: ["curly", "par"]>)
    ),
  )
  inspect(opts.async_proofs_delegation_threshold, content="0.5")
  inspect(opts.async_proofs_never_reopen_branch, content="true")
  debug_inspect(
    opts.spawn_args,
    content=(
      #|<List:
      #|  [
      #|    "-async-proofs-never-reopen-branch",
      #|    "-native-output-dir",
      #|    ".coq-native",
      #|    "-q",
      #|    "-noinit",
      #|  ]>
    ),
  )
  let d = stm_default_opts(spawn_args=@list.List([]))
  debug_inspect(
    (
      d.async_proofs_n_workers,
      d.async_proofs_n_tacworkers,
      d.async_proofs_cmd_error_resilience,
      d.async_proofs_delegation_threshold,
    ),
    content=(
      #|(1, 2, true, 0.03)
    ),
  )
  @debug.debug_inspect(
    d.async_proofs_tac_error_resilience,
    content=(
      #|FOnly(<List: ["curly"]>)
    ),
  )
}

///|
test "stm: async proofs (no workers) and error recovery in a { } block" {
  let opts = {
    ..stm_default_opts(spawn_args=@list.List([])),
    async_proofs_mode: APon,
  }
  let delayed0 = @kernel.allow_delayed_constants.val
  stmt_with(opts~, t => {
    inspect(@kernel.allow_delayed_constants.val, content="true")
    // the error in the block is absorbed: its goal is admitted and the
    // proof goes on after the [}]
    t.add_only("Lemma t2 : True. Proof. { exact O. } Qed.")
    let tip = Stm::get_current_state(doc=t.doc)
    Stm::observe(doc=t.doc, tip)
    t.ok(["Check t2."])
    // the proof is delegated (no compilation hints: its build time is
    // estimated to 1s) and built lazily: nothing failed yet
    debug_inspect(
      t.unreachable_,
      content=(
        #|[]
      ),
    )
    debug_inspect(
      t.msgs,
      content=(
        #|["t2\n     : True"]
      ),
    )
    // join builds the proof: the error is absorbed by the block, whose
    // goal is given up, so the proof is incomplete
    t.msgs.clear()
    inspect(
      try Stm::join(doc=t.doc) catch {
        e => stmt_msg(e)
      } noraise {
        _ => "no error"
      },
      content=(
        #| (in proof t2): Attempt to save an incomplete proof
        #|(the proof term is not complete because of given up (admitted) goals).
        #|If this is really what you want to do, use Admitted in place of Qed.
      ),
    )
    inspect(
      t.unreachable_.length(),
      content=(
        #|1
      ),
    )
    debug_inspect(
      t.msgs,
      content=(
        #|[
        #|  "The term \"O\" has type \"nat\" while it is expected to have type \"True\".",
        #|  " (in proof t2): Attempt to save an incomplete proof\n(the proof term is not complete because of given up (admitted) goals).\nIf this is really what you want to do, use Admitted in place of Qed.",
        #|]
      ),
    )
  })
  @kernel.allow_delayed_constants.val = delayed0
}

///|
/// test-suite/output/Partac.v: [par:] solves each goal in a task of its
/// own (Partac.enable_par) and reports the error of a failed goal as a
/// [RemoteException] "(for goal N)" located at the command.
test "stm: par: (Partac)" {
  stmt_with(t => {
    t.ok([
      "Inductive prod (A B : Type) : Type := pair : forall (_ : A) (_ : B), prod A B.",
      "Goal prod nat True.", "Proof.", "split.",
    ])
    inspect(
      t.err("par: exact I."),
      content=(
        #|valid=+0 id=+1 at 0-13: The term "I" has type "True" while it is expected to have type "nat".
        #|(for goal 1)
      ),
    )
  })
  // after a failure, [par:] solves the goals
  stmt_with(t => {
    t.ok([
      "Inductive prod (A B : Type) : Type := pair : forall (_ : A) (_ : B), prod A B.",
      "Goal prod nat True.", "Proof.", "split.", "Fail par: exact O.", "par: constructor.",
      "Qed.",
    ])
    debug_inspect(
      t.msgs,
      content=(
        #|[
        #|  "prod is defined",
        #|  "prod_rect is defined",
        #|  "prod_ind is defined",
        #|  "prod_rec is defined",
        #|  "prod_sind is defined",
        #|  "The command has indeed failed with message:\nThe term \"O\" has type \"nat\" while it is expected to have type \"True\".\n(for goal 2)",
        #|]
      ),
    )
  })
}

///|
/// The tasks of [par:] start from the same state: the universes of each goal
/// need names of their own (those of a worker), or the results of two goals
/// share a universe, here [i] and [Set] (from Fiat-Crypto's AffineProofs.v).
test "stm: par: the universes of the goals are distinct" {
  stmt_with(t => {
    t.ok([
      "Inductive prod (A B : Type) : Type := pair : forall (_ : A) (_ : B), prod A B.",
      "Polymorphic Inductive pbox@{u} (A : Type@{u}) : Type@{u} := pb : forall (_ : A), pbox A.",
      "Polymorphic Definition pid@{u} (A : Type@{u}) (x : pbox@{u} A) : pbox@{u} A := x.",
      "Universe i.", "Axiom F : Type@{i}.", "Goal prod (forall _ : pbox@{i} F, pbox@{i} F) (forall _ : pbox@{Set} nat, pbox@{Set} nat).",
      "Proof.", "split.", "par: (intros x; exact (pid _ x)).", "Qed.", "Goal prod (forall _ : pbox@{i} F, pbox@{i} F) (forall _ : pbox@{Set} nat, pbox@{Set} nat).",
      "Proof.", "split.", "par: abstract (intros x; exact (pid _ x)).", "Qed.",
    ])
  })
}

///|
/// The names of a tactic run by a worker are not in the .glob file: here
/// those of [all:] and not those of [par:].
test "stm: par: no .glob output" {
  stmt_with(t => {
    t.ok([
      "Inductive prod (A B : Type) : Type := pair : forall (_ : A) (_ : B), prod A B.",
      "Inductive T : Set := c : T.", "Definition par_name := c.", "Definition all_name := c.",
      "Goal prod T T.", "Proof.", "split.",
    ])
    @interp.push_output(File("par.glob"))
    t.ok([
      "par: exact par_name.", "Qed.", "Goal prod T T.", "Proof.", "split.", "all: exact all_name.",
    ])
    @interp.pop_output()
    let glob = @interp.glob_buffer_contents("par.glob").unwrap()
    assert_true(glob.contains("all_name"))
    assert_false(glob.contains("par_name"))
  })
}

///|
/// test-suite/output/unification.v: rewriting with a hypothesis in a goal
/// with an evar ([eexists]) hashes the evar in the matching of
/// Unification (an [AConstr] leaf), which needs [EConstr]'s hash, not the
/// kernel's hash-consing one ("hash_term: Evar").
test "stm: rewrite in a goal with an evar (unification.v)" {
  stmt_with(t => {
    t.ok([
      "Inductive eq (A : Type) (x : A) : forall (_ : A), Prop := eq_refl : eq A x x.",
      "Scheme Rewriting for eq.", "Inductive ex (A : Type) (P : forall (_ : A), Prop) : Prop := ex_intro : forall (x : A) (_ : P x), ex A P.",
      "Goal forall (H : forall x, eq nat (S (S (S x))) x), ex nat (fun x => eq nat (S x) O).",
      "Proof.", "intros H.", "eexists.", "rewrite H.", "Show.",
    ])
    debug_inspect(
      t.msgs.filter(m => m.contains("focused")),
      content=(
        #|["1 focused goal (shelved: 1)\n  \n  H : forall x : nat, eq nat (S (S (S x))) x\n  ============================\n  eq nat ?x O"]
      ),
    )
  })
}
