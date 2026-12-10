// Port of vernac/vernactypes.ml (+ vernactypes.mli): interpretation of
// extended vernac phrases, typed by the parts of the state (program
// obligations, proofs, opaque tables) they read and write.
//
// Namespace [Vernactypes::] (the API coqpp emits, see src/coqpp/lib/gen.mbt).
//
// Deviations:
// - The GADTs [('a, 'b) Prog.t], [('a, 'b) Proof.t] and ['a OpaqueAccess.t]
//   are the typed structs [Prog[I, O]], [VernactypesProof[I, O]] ([Proof] is
//   ambiguous in src/vernac) and [OpaqueAccess[A]], built only by their smart
//   constructors ([Prog::modify()], [VernactypesProof::close(check_late_init~)],
//   [OpaqueAccess::access()], ...), so that the in/out types always agree
//   with the constructor, as the GADT indices guarantee. Each holds its
//   untyped constructor ([ProgKind], [ProofKind], [OpaqueAccessKind], for
//   inspection) and its runner: the branch of [runner ty] for that
//   constructor.
// - [('a, 'b, 'x) runner] (a record whose field is polymorphic in the extra
//   data ['d]) is a closure [(Loc?, X, (A) -> B raise) -> X raise]; the
//   extra data is passed through a captured reference instead of being
//   returned. [combine_runners], [tuple] and [untuple] are inlined in
//   [typed_vernac_gen]: as in OCaml, the program runner runs outermost, then
//   the proof runner, then the opaque-access runner (same order of checks
//   and effects).
// - ['r typed_vernac_gen] (existential in the in/out types) is the struct
//   [TypedVernacGen[R]]: the untyped [spec] (the constructors, for
//   inspection) and the erased run function.
// - The labelled arguments of the callbacks of the [vt*] constructors
//   ([~lemma ~pm], [~pstate], [~pm], [~opaque_access]) are curried
//   positional arguments, as coqpp emits them
//   ([Vernactypes::vtcloseproof((lemma) => (pm) => ...)]); the callbacks
//   raise. [?check_late_init] is [check_late_init?].
// - [assert (not (CList.is_empty pm))] (popping the last program state)
//   aborts.
// - [OpaqueAccess.access] ([Library.indirect_accessor], a value) is
//   computed when the command runs ([Library::indirect_accessor()]).

///|
/// Namespace for the functions of OCaml's [Vernactypes] module.
pub enum Vernactypes {}

// ---------------------------------------------------------------------------
// Prog

///|
/// [Prog.state]
pub type ProgState = OblState

///|
/// [Prog.stack]
pub type ProgStack = @clib.NeList[OblState]

///|
/// The constructors of [Prog.t].
#derive(Eq, Debug)
pub(all) enum ProgKind {
  Ignore
  Modify
  Read
  Push
  Pop
}

///|
/// [('a, 'b) Prog.t]: how a command uses the program (obligations) state.
pub struct Prog[I, O] {
  kind : ProgKind
  priv runner : (@lib.Loc?, ProgStack, (I) -> O raise) -> ProgStack raise
}

///|
/// [Prog.Ignore]
pub fn Prog::ignore() -> Prog[Unit, Unit] {
  {
    kind: Ignore,
    runner: (_, pm, f) => {
      f(())
      pm
    },
  }
}

///|
/// [Prog.Modify]
pub fn Prog::modify() -> Prog[OblState, OblState] {
  {
    kind: Modify,
    runner: (_, pm, f) => {
      let (st, pm) = pm.repr()
      let st = f(st)
      @clib.NeList::of_repr((st, pm))
    },
  }
}

///|
/// [Prog.Read]
pub fn Prog::read() -> Prog[OblState, Unit] {
  {
    kind: Read,
    runner: (_, pm, f) => {
      f(pm.head())
      pm
    },
  }
}

///|
/// [Prog.Push]
pub fn Prog::push() -> Prog[Unit, Unit] {
  {
    kind: Push,
    runner: (_, pm, f) => {
      f(())
      @clib.NeList::push(OblState::empty(), Some(pm))
    },
  }
}

///|
/// [Prog.Pop]
pub fn Prog::pop() -> Prog[OblState, Unit] {
  {
    kind: Pop,
    runner: (_, pm, f) => {
      let (st, pm) = pm.repr()
      if pm.is_empty() {
        abort("Assert_failure vernac/vernactypes.ml: Prog.Pop")
      }
      f(st)
      @clib.NeList::of_list(pm)
    },
  }
}

// ---------------------------------------------------------------------------
// Proof

///|
/// [Proof.state]
pub type ProofState = DeclareProof

///|
/// [Proof.stack]
pub type ProofStack = LemmaStack?

///|
/// The constructors of [Proof.t].
#derive(Eq, Debug)
pub(all) enum ProofKind {
  Ignore
  Modify(check_late_init~ : Bool)
  Read
  ReadOpt
  Reject
  Close(check_late_init~ : Bool)
  Open
}

///|
/// [('a, 'b) Proof.t]: how a command uses the proof state.
pub struct VernactypesProof[I, O] {
  kind : ProofKind
  priv runner : (@lib.Loc?, ProofStack, (I) -> O raise) -> ProofStack raise
}

///|
/// [Proof.use]
fn vty_use(stack : ProofStack) -> (DeclareProof, LemmaStack?) raise {
  match stack {
    None =>
      @lib.user_err(
        @lib.str("Command not supported (No proof-editing in progress)."),
      )
    Some(stack) => stack.pop()
  }
}

///|
/// [Proof.quickfix_missing_proof]: quickfix is purely additive so the loc
/// is 0 characters long, at the beginning of the command.
fn vty_quickfix_missing_proof(
  loc : @lib.Loc,
  _ : SectionSubsetExpr?,
) -> Array[@lib.Quickfix] {
  let loc = { ..loc, ep: loc.bp, }
  [@lib.Quickfix::make(loc~, @lib.str("Proof.") + @lib.fnl())]
}

///|
/// [Proof.warn_missing_proof]
let vty_warn_missing_proof : @lib.WarnMsg[SectionSubsetExpr?] = @lib.CWarnings::create(
  name="missing-proof-command",
  category=@lib.CoreCategories::fragile(),
  quickfix=vty_quickfix_missing_proof,
  default_using => {
    @lib.str("This interactive proof is not started by the \"Proof\" command.") +
    (match default_using {
      None => @lib.mt()
      Some(using_) =>
        @lib.spc() +
        @lib.str("Default Proof Using ") +
        @lib.quote(pr_using(using_)) +
        @lib.str(" will be ignored.")
    })
  },
)

///|
/// [Proof.check_late_init ?loc p]
fn vty_check_late_init(loc : @lib.Loc?, p : DeclareProof) -> DeclareProof raise {
  if DeclareProof::has_late_init(p) is Some(_) {
    p
  } else {
    let missing_using = if @library.Global::sections_are_opened() {
      ProofUsing::get_default_proof_using()
    } else {
      None
    }
    vty_warn_missing_proof.warn(missing_using, loc?)
    DeclareProof::finish_late_init(p, Implicit)
  }
}

///|
/// [Proof.Ignore]
pub fn VernactypesProof::ignore() -> VernactypesProof[Unit, Unit] {
  {
    kind: Ignore,
    runner: (_, stack, f) => {
      f(())
      stack
    },
  }
}

///|
/// [Proof.Modify { check_late_init }]
pub fn VernactypesProof::modify(
  check_late_init~ : Bool,
) -> VernactypesProof[DeclareProof, DeclareProof] {
  {
    kind: Modify(check_late_init~),
    runner: (loc, stack, f) => {
      let (p, rest) = vty_use(stack)
      let p = if check_late_init { vty_check_late_init(loc, p) } else { p }
      let p = f(p)
      Some(LemmaStack::push(rest, p))
    },
  }
}

///|
/// [Proof.Read]
pub fn VernactypesProof::read() -> VernactypesProof[DeclareProof, Unit] {
  {
    kind: Read,
    runner: (_, stack, f) => {
      let (p, _) = vty_use(stack)
      f(p)
      stack
    },
  }
}

///|
/// [Proof.ReadOpt]
pub fn VernactypesProof::read_opt() -> VernactypesProof[DeclareProof?, Unit] {
  {
    kind: ReadOpt,
    runner: (_, stack, f) => {
      let p = match stack {
        None => None
        Some(s) => Some(s.get_top())
      }
      f(p)
      stack
    },
  }
}

///|
/// [Proof.Reject]
pub fn VernactypesProof::reject() -> VernactypesProof[Unit, Unit] {
  {
    kind: Reject,
    runner: (_, stack, f) => {
      if stack is Some(_) {
        @lib.user_err(@lib.str("Command not supported (Open proofs remain)."))
      }
      f(())
      stack
    },
  }
}

///|
/// [Proof.Close { check_late_init }]
pub fn VernactypesProof::close(
  check_late_init~ : Bool,
) -> VernactypesProof[DeclareProof, Unit] {
  {
    kind: Close(check_late_init~),
    runner: (loc, stack, f) => {
      let (p, rest) = vty_use(stack)
      let p = if check_late_init { vty_check_late_init(loc, p) } else { p }
      f(p)
      rest
    },
  }
}

///|
/// [Proof.Open]
pub fn VernactypesProof::open_() -> VernactypesProof[Unit, DeclareProof] {
  {
    kind: Open,
    runner: (_, stack, f) => {
      let p = f(())
      Some(LemmaStack::push(stack, p))
    },
  }
}

// ---------------------------------------------------------------------------
// OpaqueAccess
//
// Modification of opaque tables (by Require registering foreign tables and
// Qed/abstract/etc adding entries to the local table) is currently not
// tracked by vernactypes.

///|
/// The constructors of [OpaqueAccess.t].
#derive(Eq, Debug)
pub(all) enum OpaqueAccessKind {
  Ignore
  Access
}

///|
/// ['a OpaqueAccess.t]: whether a command accesses the opaque tables.
pub struct OpaqueAccess[A] {
  kind : OpaqueAccessKind
  priv runner : (@lib.Loc?, Unit, (A) -> Unit raise) -> Unit raise
}

///|
/// [OpaqueAccess.Ignore]
pub fn OpaqueAccess::ignore() -> OpaqueAccess[Unit] {
  { kind: Ignore, runner: (_, _, f) => f(()), }
}

///|
/// [OpaqueAccess.Access]
pub fn OpaqueAccess::access() -> OpaqueAccess[@library.IndirectAccessor] {
  { kind: Access, runner: (_, _, f) => f(Library::indirect_accessor()), }
}

// ---------------------------------------------------------------------------
// Typed vernac commands

///|
/// [('prog, 'proof, 'opaque_access) state_gen]
pub(all) struct StateGen[P, Pf, A] {
  prog : P
  proof : Pf
  opaque_access : A
}

///|
/// [no_state]
pub type NoState = StateGen[Unit, Unit, Unit]

///|
/// [no_state]: useful for patterns like [{ ..no_state, proof: newproof }]
/// when modifying a subset of the state.
pub let no_state : NoState = { prog: (), proof: (), opaque_access: (), }

///|
/// [ignore_state]
pub let ignore_state : StateGen[
  Prog[Unit, Unit],
  VernactypesProof[Unit, Unit],
  OpaqueAccess[Unit],
] = {
  prog: Prog::ignore(),
  proof: VernactypesProof::ignore(),
  opaque_access: OpaqueAccess::ignore(),
}

///|
/// [full_state]
pub type FullState = StateGen[ProgStack, LemmaStack?, Unit]

///|
/// ['r typed_vernac_gen]: a command, with the parts of the state it uses
/// ([spec], untyped) and its interpretation (erased, see the header).
pub struct TypedVernacGen[R] {
  spec : StateGen[ProgKind, ProofKind, OpaqueAccessKind]
  priv run : (@lib.Loc?, FullState) -> (FullState, R) raise
}

///|
/// [typed_vernac]
pub type TypedVernac = TypedVernacGen[Unit]

///|
/// [typed_vernac_gen spec run]
pub fn[IP, OP, IPf, OPf, IA, R] Vernactypes::typed_vernac_gen(
  spec : StateGen[Prog[IP, OP], VernactypesProof[IPf, OPf], OpaqueAccess[IA]],
  run : (StateGen[IP, IPf, IA]) -> (StateGen[OP, OPf, Unit], R) raise,
) -> TypedVernacGen[R] {
  let kinds = {
    prog: spec.prog.kind,
    proof: spec.proof.kind,
    opaque_access: spec.opaque_access.kind,
  }
  // [Prog.runner prog * Proof.runner proof * OpaqueAccess.runner
  // opaque_access] applied to [run]
  let full_run = fn(loc : @lib.Loc?, st : FullState) -> (FullState, R) raise {
    let result : Ref[R?] = Ref(None)
    let proof_out : Ref[LemmaStack?] = Ref(st.proof)
    let prog = (spec.prog.runner)(loc, st.prog, x => {
      let prog_out : Ref[OP?] = Ref(None)
      proof_out.val = (spec.proof.runner)(loc, st.proof, y => {
        let pf_out : Ref[OPf?] = Ref(None)
        (spec.opaque_access.runner)(loc, st.opaque_access, z => {
          let (st, v) = run({ prog: x, proof: y, opaque_access: z, })
          prog_out.val = Some(st.prog)
          pf_out.val = Some(st.proof)
          result.val = Some(v)
        })
        pf_out.val.unwrap()
      })
      prog_out.val.unwrap()
    })
    ({ prog, proof: proof_out.val, opaque_access: (), }, result.val.unwrap())
  }
  { spec: kinds, run: full_run, }
}

///|
/// [map_typed_vernac f v]
pub fn[A, B] Vernactypes::map_typed_vernac(
  f : (A) -> B raise,
  v : TypedVernacGen[A],
) -> TypedVernacGen[B] {
  {
    spec: v.spec,
    run: (loc, st) => {
      let (st, a) = (v.run)(loc, st)
      (st, f(a))
    },
  }
}

///|
/// [typed_vernac spec run]
pub fn[IP, OP, IPf, OPf, IA] Vernactypes::typed_vernac(
  spec : StateGen[Prog[IP, OP], VernactypesProof[IPf, OPf], OpaqueAccess[IA]],
  run : (StateGen[IP, IPf, IA]) -> StateGen[OP, OPf, Unit] raise,
) -> TypedVernac {
  Vernactypes::typed_vernac_gen(spec, st => (run(st), ()))
}

///|
/// [run ?loc v st]
pub fn[R] Vernactypes::run(
  loc? : @lib.Loc,
  v : TypedVernacGen[R],
  st : FullState,
) -> (FullState, R) raise {
  (v.run)(loc, st)
}

// Some convenient typed_vernac constructors. Used by coqpp.

///|
/// [vtdefault f]
pub fn Vernactypes::vtdefault(f : () -> Unit raise) -> TypedVernac {
  Vernactypes::typed_vernac(ignore_state, (_ : NoState) => {
    f()
    no_state
  })
}

///|
/// [vtnoproof f]
pub fn Vernactypes::vtnoproof(f : () -> Unit raise) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::ignore(),
      proof: VernactypesProof::reject(),
      opaque_access: OpaqueAccess::ignore(),
    },
    (_ : NoState) => {
      f()
      no_state
    },
  )
}

///|
/// [vtcloseproof ?check_late_init f]
pub fn Vernactypes::vtcloseproof(
  check_late_init~ : Bool = true,
  f : (DeclareProof) -> (OblState) -> OblState raise,
) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::modify(),
      proof: VernactypesProof::close(check_late_init~),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      let prog = f(st.proof)(st.prog)
      { prog, proof: (), opaque_access: (), }
    },
  )
}

///|
/// [vtopenproof f]
pub fn Vernactypes::vtopenproof(f : () -> DeclareProof raise) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::ignore(),
      proof: VernactypesProof::open_(),
      opaque_access: OpaqueAccess::ignore(),
    },
    (_ : NoState) => {
      let proof = f()
      { prog: (), proof, opaque_access: (), }
    },
  )
}

///|
/// [vtmodifyproof ?check_late_init f]
pub fn Vernactypes::vtmodifyproof(
  check_late_init~ : Bool = true,
  f : (DeclareProof) -> DeclareProof raise,
) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::ignore(),
      proof: VernactypesProof::modify(check_late_init~),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      let proof = f(st.proof)
      { prog: (), proof, opaque_access: (), }
    },
  )
}

///|
/// [vtreadproofopt f]
pub fn Vernactypes::vtreadproofopt(
  f : (DeclareProof?) -> Unit raise,
) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::ignore(),
      proof: VernactypesProof::read_opt(),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      f(st.proof)
      no_state
    },
  )
}

///|
/// [vtreadproof f]
pub fn Vernactypes::vtreadproof(
  f : (DeclareProof) -> Unit raise,
) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::ignore(),
      proof: VernactypesProof::read(),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      f(st.proof)
      no_state
    },
  )
}

///|
/// [vtreadprogram f]
pub fn Vernactypes::vtreadprogram(f : (OblState) -> Unit raise) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::read(),
      proof: VernactypesProof::ignore(),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      f(st.prog)
      no_state
    },
  )
}

///|
/// [vtmodifyprogram f]
pub fn Vernactypes::vtmodifyprogram(
  f : (OblState) -> OblState raise,
) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::modify(),
      proof: VernactypesProof::ignore(),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      let prog = f(st.prog)
      { prog, proof: (), opaque_access: (), }
    },
  )
}

///|
/// [vtdeclareprogram f]
pub fn Vernactypes::vtdeclareprogram(
  f : (OblState) -> DeclareProof raise,
) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::read(),
      proof: VernactypesProof::open_(),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      let proof = f(st.prog)
      { prog: (), proof, opaque_access: (), }
    },
  )
}

///|
/// [vtopenproofprogram f]
pub fn Vernactypes::vtopenproofprogram(
  f : (OblState) -> (OblState, DeclareProof) raise,
) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::modify(),
      proof: VernactypesProof::open_(),
      opaque_access: OpaqueAccess::ignore(),
    },
    st => {
      let (prog, proof) = f(st.prog)
      { prog, proof, opaque_access: (), }
    },
  )
}

///|
/// [vtopaqueaccess f]
pub fn Vernactypes::vtopaqueaccess(
  f : (@library.IndirectAccessor) -> Unit raise,
) -> TypedVernac {
  Vernactypes::typed_vernac(
    {
      prog: Prog::ignore(),
      proof: VernactypesProof::ignore(),
      opaque_access: OpaqueAccess::access(),
    },
    st => {
      f(st.opaque_access)
      no_state
    },
  )
}
