// Port of vernac/vernacinterp.ml (+ vernacinterp.mli): the interpretation
// phase of vernacular commands (after the syntactic interpretation of
// Synterp), with the management of the state, and the filesystem-based
// library interning function used by Require.
//
// Deviations:
// - [Exninfo.capture] / [Exninfo.iraise] (backtraces) are not needed: the
//   located error is re-raised. [Loc.add_loc] / [Loc.get_loc] act on the
//   error itself (see src/lib/loc.mbt).
// - [NewProfile.profile] (no profiler) is not ported: [interp] and
//   [interp_qed_delayed_proof] just run their body.
// - [Util.try_finally] is a [defer]; the cache invalidation of [interp_gen]
//   on an exception is an [errdefer] (run after locating the error, as
//   upstream).
// - [Vernacstate.Declare.set ontop [@ocaml.warning "-3"]] is
//   [VernacstateDeclare::set].

///|
/// [vernac_pperr_endline]: the debug printer "vernacinterp".
let vint_vernac_pperr_endline : @lib.CDebugT = @lib.CDebug::create(
  name="vernacinterp",
) catch {
  _ => abort("Vernacinterp: the debug name vernacinterp is already used")
}

///|
/// [real_error_loc ~cmdloc ~eloc]
fn vint_real_error_loc(cmdloc~ : @lib.Loc?, eloc~ : @lib.Loc?) -> @lib.Loc? {
  if @lib.Loc::finer(eloc, cmdloc) {
    eloc
  } else {
    cmdloc
  }
}

///|
/// [locate_if_not_already ?loc (e, info)]
fn vint_locate_if_not_already(loc? : @lib.Loc, e : Error) -> Error {
  match vint_real_error_loc(cmdloc=loc, eloc=@lib.Loc::get_loc(e)) {
    None => e
    Some(l) => @lib.Loc::add_loc(e, l)
  }
}

///|
/// [with_interp_state ~unfreeze_transient st]
fn[S0] vint_with_interp_state(
  unfreeze_transient~ : (S0) -> Unit raise,
  st : Vernacstate,
) -> WithLocalState[S0, Unit] {
  WithLocalState::new((synterp_st, f) => {
    unfreeze_transient(synterp_st)
    f()
    VernacstateInterp::invalidate_cache()
    unfreeze_full_state(st)
  })
}

///|
/// The state threaded by the interpretation: the proof stack and the
/// program obligations.
type VintOntop = (LemmaStack?, @clib.NeList[OblState])

///|
/// [interp_control_gen ~loc ~st ~unfreeze_transient control f]
fn[S0] vint_interp_control_gen(
  loc~ : @lib.Loc?,
  st~ : Vernacstate,
  unfreeze_transient~ : (S0) -> Unit raise,
  control : ControlEntries[S0],
  f : () -> VintOntop raise,
) -> VintOntop raise {
  let noop = (st.interp.lemmas, st.interp.program)
  let (control, res) = under_control(
    loc~,
    with_local_state=vint_with_interp_state(unfreeze_transient~, st),
    control,
    noop~,
    () => {
      @lib.Flags::with_modified_ref(
        @lib.in_synterp_phase,
        _ => Some(false),
        _ => f(),
        (),
      )
    },
  )
  if after_last_phase(loc~, control) {
    noop
  } else {
    res
  }
}

///|
/// [interp_expr ?loc ~st cmd]: [loc] is the [Loc.t] of the vernacular
/// command being interpreted.
fn vint_interp_expr(
  loc? : @lib.Loc,
  st~ : Vernacstate,
  cmd : VernacControlGenR[ControlEntry[VernacstateSynterp], SynterpEntry],
) -> VintOntop raise {
  let before_univs = @library.Global::universes()
  let (pstack, pm) = with_generic_atts(check=false, cmd.attrs, atts => {
    vint_interp_expr_core(loc?, atts~, st~, cmd.expr)
  })
  let after_univs = @library.Global::universes()
  if physical_equal(before_univs, after_univs) {
    (pstack, pm)
  } else {
    let f = (p : DeclareProof) => {
      DeclareProof::update_sigma_univs(after_univs, p)
    }
    let pstack = match pstack {
      None => None
      Some(s) => Some(s.map(f~))
    }
    (pstack, pm)
  }
}

///|
/// [interp_expr_core ?loc ~atts ~st c]
fn vint_interp_expr_core(
  loc? : @lib.Loc,
  atts~ : VernacFlags,
  st~ : Vernacstate,
  c : VernacEntry,
) -> VintOntop raise {
  match c {
    // The STM should handle that, but LOAD bypasses the STM...
    VernacSynPure(VernacAbortAll) =>
      @lib.user_err(
        @lib.str("AbortAll cannot be used through the Load command"),
      )
    VernacSynPure(VernacRestart) =>
      @lib.user_err(@lib.str("Restart cannot be used through the Load command"))
    VernacSynPure(VernacUndo(_)) =>
      @lib.user_err(@lib.str("Undo cannot be used through the Load command"))
    VernacSynPure(VernacUndoTo(_)) =>
      @lib.user_err(@lib.str("UndoTo cannot be used through the Load command"))
    // Resetting
    VernacSynPure(VernacResetName(_)) =>
      @lib.anomaly(@lib.str("VernacResetName not handled by Stm."))
    VernacSynPure(VernacResetInitial) =>
      @lib.anomaly(@lib.str("VernacResetInitial not handled by Stm."))
    VernacSynPure(VernacBack(_)) =>
      @lib.anomaly(@lib.str("VernacBack not handled by Stm."))
    VernacSynterp(EVernacLoad(verbosely, fname)) => {
      Attributes::unsupported_attributes(atts)
      vint_vernac_load(verbosely~, st~, fname)
    }
    v => {
      let fv = translate_vernac(loc?, atts~, v)
      let stack = st.interp.lemmas
      let program = st.interp.program
      let (res, _) = Vernactypes::run(loc?, fv, {
        prog: program,
        proof: stack,
        opaque_access: (),
      })
      (res.proof, res.prog)
    }
  }
}

///|
/// [vernac_load ~verbosely ~st entries]
fn vint_vernac_load(
  verbosely~ : Bool,
  st~ : Vernacstate,
  entries : @list.List[(VernacControlEntry, VernacstateSynterp)],
) -> VintOntop raise {
  let interp_entry = (
    acc : VintOntop,
    x : (VernacControlEntry, VernacstateSynterp),
  ) => {
    let (stack, pm) = acc
    let ({ loc, v: cmd, }, synterp_st) = x
    VernacstateSynterp::unfreeze(synterp_st)
    let st : Vernacstate = {
      synterp: synterp_st,
      interp: {
        ..VernacstateInterp::freeze_interp_state(),
        lemmas: stack,
        program: pm,
      },
    }
    let c = @lib.CAst::make(loc?, cmd)
    if verbosely {
      @lib.Flags::verbosely(c => vint_interp_control(st~, c), c)
    } else {
      @lib.Flags::silently(c => vint_interp_control(st~, c), c)
    }
  }
  let pm = st.interp.program
  let stack = st.interp.lemmas
  let (stack, pm) = @interp.with_glob_output(NoGlob, () => {
    let mut acc = (stack, pm)
    for e in entries {
      acc = interp_entry(acc, e)
    }
    acc
  })
  // If Load left a proof open, we fail too.
  if stack is Some(_) {
    @lib.user_err(@lib.str("Files processed by Load cannot leave open proofs."))
  }
  (stack, pm)
}

///|
/// [interp_control ~st { CAst.v = cmd; loc }]
fn vint_interp_control(
  st~ : Vernacstate,
  c : VernacControlEntry,
) -> VintOntop raise {
  let { v: cmd, loc, } = c
  defer @lib.Loc::set_current_command_loc(None)
  @lib.Loc::set_current_command_loc(loc)
  vint_interp_control_gen(
    loc~,
    st~,
    cmd.control,
    unfreeze_transient=VernacstateSynterp::unfreeze,
    () => vint_interp_expr(loc?, st~, cmd),
  )
}

// XXX: This won't properly set the proof mode, as of today, it is
// controlled by the STM. Thus, we would need access information from the
// classifier. The proper fix is to move it to the STM, however, the way the
// proof mode is set there makes the task non trivial without a considerable
// amount of refactoring.

///|
/// [interp_qed_delayed ~proof ~st pe]: interpreting a possibly delayed
/// proof.
fn vint_interp_qed_delayed(
  proof~ : ProofObject,
  st~ : Vernacstate,
  pe : ProofEnd,
) -> VintOntop raise {
  let stack = st.interp.lemmas
  let pm = st.interp.program
  let stack = match stack {
    None => None
    Some(stack) => stack.pop().1
  }
  let pm = pm.map_head(pm => {
    match pe {
      Admitted => DeclareProof::save_lemma_admitted_delayed(pm~, proof~)
      Proved(_, idopt) => {
        let pm = DeclareProof::save_lemma_proved_delayed(pm~, proof~, idopt~)
        pm
      }
    }
  })
  (stack, pm)
}

///|
/// [interp_qed_delayed_control ~proof ~st ~control { CAst.loc; v=pe }]
fn vint_interp_qed_delayed_control(
  proof~ : ProofObject,
  st~ : Vernacstate,
  control~ : ControlEntries[Unit],
  e : @lib.CAst[ProofEnd],
) -> VintOntop raise {
  vint_interp_control_gen(loc=e.loc, st~, control, unfreeze_transient=_ => (), () => {
    vint_interp_qed_delayed(proof~, st~, e.v)
  })
}

///|
/// [interp_gen ~verbosely ~st ~interp_fn cmd]: general interp with
/// management of state. Be careful with the cache here in case of an
/// exception.
fn[C] vint_interp_gen(
  verbosely~ : Bool,
  st~ : Vernacstate,
  interp_fn~ : (Vernacstate, @lib.CAst[C]) -> VintOntop raise,
  cmd : @lib.CAst[C],
) -> VernacstateInterp raise {
  errdefer VernacstateInterp::invalidate_cache()
  try {
    let ontop = if verbosely {
      @lib.Flags::verbosely(cmd => interp_fn(st, cmd), cmd)
    } else {
      @lib.Flags::silently(cmd => interp_fn(st, cmd), cmd)
    }
    VernacstateDeclare::set(ontop)
    VernacstateInterp::freeze_interp_state()
  } catch {
    exn => raise vint_locate_if_not_already(loc?=cmd.loc, exn)
  }
}

///|
/// [Vernacinterp.interp ~intern ?verbosely ~st cmd]: regular interp.
pub fn interp(
  intern~ : LibraryIntern,
  verbosely~ : Bool = true,
  st~ : Vernacstate,
  cmd : VernacControl,
) -> Vernacstate raise {
  unfreeze_full_state(st)
  vint_vernac_pperr_endline(() => {
    @lib.str("interpreting: ") + pr_vernac_expr(cmd.v.expr)
  })
  let entry = synterp_control(intern~, cmd)
  let interp = vint_interp_gen(
    verbosely~,
    st~,
    interp_fn=(st, c) => vint_interp_control(st~, c),
    entry,
  )
  { synterp: VernacstateSynterp::freeze(), interp, }
}

///|
/// [Vernacinterp.interp_entry ?verbosely ~st entry]
pub fn interp_entry(
  verbosely~ : Bool = true,
  st~ : Vernacstate,
  entry : VernacControlEntry,
) -> VernacstateInterp raise {
  unfreeze_full_state(st)
  vint_interp_gen(
    verbosely~,
    st~,
    interp_fn=(st, c) => vint_interp_control(st~, c),
    entry,
  )
}

///|
/// [Vernacinterp.fs_intern]: interns a library by looking it up in the
/// loadpath and loading its file.
pub fn fs_intern(
  dp : @kernel.DirPath,
) -> (Result[LibraryT, Error], LibraryProvenance) raise {
  match locate_absolute_library(dp) {
    Ok(file) => {
      @lib.Feedback::feedback(FileDependency(Some(file), dp.to_string()))
      let (res, provenance) = Library::intern_from_file(file)
      if res is Ok(_) {
        @lib.Feedback::feedback(FileLoaded(dp.to_string(), file))
      }
      (res, provenance)
    }
    Err(e) => e.raise_(dp)
  }
}

///|
/// [Vernacinterp.interp_qed_delayed_proof ~proof ~st ~control pe]: Interpret
/// an already parsed (with Pcoq) or delayed proof end, with the given
/// control. The proof is not forced.
pub fn interp_qed_delayed_proof(
  proof~ : ProofObject,
  st~ : Vernacstate,
  control~ : ControlEntries[Unit],
  e : @lib.CAst[ProofEnd],
) -> VernacstateInterp raise {
  vint_interp_gen(
    verbosely=false,
    st~,
    interp_fn=(st, e) => {
      vint_interp_qed_delayed_control(proof~, control~, st~, e)
    },
    e,
  )
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(vint_vernac_pperr_endline)
}
