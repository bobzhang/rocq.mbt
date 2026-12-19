// End-to-end tests of modules: the files of upstream's test-suite/modules
// (tests of success: there is no expected output upstream, the output is the
// port's), run with the harness of ltac_e2e_test.mbt after its prelude, as
// compilation units named after the files. The prelude stands for Corelib's
// Init: it is completed by [modules_prelude] (numerals [0] and [1] are
// notations of [nat_scope], [plus] is [add]). The messages are
// [Level|text] ([|text] for notices; the [Info] messages of the
// declarations, printed in verbose mode only, are left out), prefixed with their location in the
// file when they have one; an error stops the file ([error: ...]).
//
// Most of these files used to raise anomalies: the port had lost the
// user/canonical distinction of the names of constants and inductive types
// (Names.KerPair), so that the fields of a module built by [Include] or by
// an alias were added to the environment under the names of the fields
// they are equal to, and their own names were missing from it.

///|
/// What Corelib's Init provides to these files beyond [le2e_prelude]. The
/// prelude sets [Implicit Arguments] (locally to Logic.v upstream).
let modules_prelude : Array[String] = [
  "Unset Implicit Arguments.", "Notation plus := add (only parsing).", "Notation \"0\" := O : nat_scope.",
  "Notation \"1\" := (S O) : nat_scope.", "Inductive unit : Set := tt : unit.",
]

///|
/// Run the file [src] as the compilation unit [name]: its messages (but
/// the informational ones), and the error that stopped it if any.
fn modules_file(name : String, src : String) -> String raise {
  let mut res = ""
  le2e_with(name, t => {
    t.ok(modules_prelude)
    let start = t.offset
    let (msgs, err) = t.exec(src)
    if err is Some(e) {
      msgs.push("error: " + le2e_msg(e, start))
    }
    // as [rocq compile] (not verbose): without the messages of the
    // declarations
    res = msgs.filter(m => !m.has_prefix("Info: |")).join("\n")
  })
  res
}

///|
/// test-suite/modules/grammar.v (verbatim).
test "modules e2e: modules/grammar.v" {
  let src =
    #|Module N.
    #|Definition f := plus.
    #|(* <Warning> : Syntax is discontinued *)
    #|Check (f 0 0).
    #|End N.
    #|Check (N.f 0 0).
    #|Import N.
    #|Check (f 0 0).
    #|Check (f 0 0).
    #|Module M := N.
    #|Check (f 0 0).
    #|Check (f 0 0).
    #|Import M.
    #|Check (f 0 0).
    #|Check (N.f 0 0).
  inspect(
    modules_file("grammar", src),
    content=(
      #||f 0 0
      #|     : nat
      #||N.f 0 0
      #|     : nat
      #||f 0 0
      #|     : nat
      #||f 0 0
      #|     : nat
      #||f 0 0
      #|     : nat
      #||f 0 0
      #|     : nat
      #||f 0 0
      #|     : nat
      #||N.f 0 0
      #|     : nat
    ),
  )
}

///|
/// test-suite/modules/ind.v (verbatim).
test "modules e2e: modules/ind.v" {
  let src =
    #|Module Type SIG.
    #|  Inductive w : Set :=
    #|      A : w.
    #|  Parameter f : w -> w.
    #|End SIG.
    #|
    #|Module M : SIG.
    #|  Inductive w : Set :=
    #|      A : w.
    #|  Definition f x := match x with
    #|                    | A => A
    #|                    end.
    #|End M.
    #|
    #|Module N := M.
    #|
    #|Check (N.f M.A).
    #|
    #|(* Check use of equivalence on inductive types (bug #1242) *)
    #|
    #|  Module Type ASIG.
    #|  Inductive t : Set := a | b : t.
    #|  Definition f := fun x => match x with a => true | b => false end.
    #|  End ASIG.
    #|
    #|  Module Type BSIG.
    #|  Declare Module A : ASIG.
    #|  Definition f := fun x => match x with A.a => true | A.b => false end.
    #|  End BSIG.
    #|
    #|  Module C (A : ASIG) (B : BSIG with Module A:=A).
    #|
    #|  (* Check equivalence is considered in "case_info" *)
    #|  Lemma test : forall x, A.f x = B.f x.
    #|  intro x. unfold B.f, A.f.
    #|  destruct x; reflexivity.
    #|  Qed.
    #|
    #|  (* Check equivalence is considered in pattern-matching *)
    #|  Definition f (x : A.t) := match x with B.A.a => true | B.A.b => false end.
    #|
    #|  End C.
    #|
    #|(* Check subtyping of the context of parameters of the inductive types *)
    #|(* Only the number of expected uniform parameters and the convertibility *)
    #|(* of the inductive arities and constructors types are checked *)
    #|
    #|Module Type S. Inductive I (x:=0) (y:nat): Set := c: x=y -> I y. End S.
    #|Module P.  Inductive I (y':nat) (z:=y'): Set := c : 0=y' -> I y'. End P.
    #|Fail Module PP : S := P.
  inspect(
    modules_file("ind", src),
    content=(
      #||N.f M.A
      #|     : N.w
      #|Warning: |[747-755] This interactive proof is not started by the "Proof" command.
      #|[missing-proof-command,fragile,default]
      #||[1318-1342] The command has indeed failed with message:
      #|Signature components for field I do not match: parameters differs: expected
      #|(x : nat := 0) (y : nat) but found (y' : nat) (z : nat := y').
    ),
  )
}

///|
/// test-suite/modules/obj.v (verbatim).
test "modules e2e: modules/obj.v" {
  let src =
    #|Set Implicit Arguments.
    #|Unset Strict Implicit.
    #|
    #|Module M.
    #|  Definition a (s : Set) := s.
    #|  Print a.
    #|End M.
    #|
    #|Print M.a.
    #|
    #|Module K.
    #|  Definition app (A B : Set) (f : A -> B) (x : A) := f x.
    #|  Module N.
    #|    Definition apap (A B : Set) := app (app (A:=A) (B:=B)).
    #|    Print app.
    #|    Print apap.
    #|  End N.
    #|  Print N.apap.
    #|End K.
    #|
    #|Print K.app.
    #|Print K.N.apap.
    #|
    #|Module W := K.N.
    #|
    #|Print W.apap.
  inspect(
    modules_file("obj", src),
    content=(
      #||a = fun s : Set => s
      #|     : Set -> Set
      #|
      #|Arguments a s%_type_scope
      #||M.a = fun s : Set => s
      #|     : Set -> Set
      #|
      #|Arguments M.a s%_type_scope
      #||app =
      #|fun (A B : Set) (f : A -> B) (x : A) => f x
      #|     : forall [A B : Set], (A -> B) -> A -> B
      #|
      #|Arguments app [A B]%_type_scope f%_function_scope x
      #||apap =
      #|fun A B : Set => app (app (B:=B))
      #|     : forall [A B : Set], (A -> B) -> A -> B
      #|
      #|Arguments apap [A B]%_type_scope x%_function_scope x
      #||N.apap =
      #|fun A B : Set => app (app (B:=B))
      #|     : forall [A B : Set], (A -> B) -> A -> B
      #|
      #|Arguments N.apap [A B]%_type_scope x%_function_scope x
      #||K.app =
      #|fun (A B : Set) (f : A -> B) (x : A) => f x
      #|     : forall [A B : Set], (A -> B) -> A -> B
      #|
      #|Arguments K.app [A B]%_type_scope f%_function_scope x
      #||K.N.apap =
      #|fun A B : Set => K.app (K.app (B:=B))
      #|     : forall [A B : Set], (A -> B) -> A -> B
      #|
      #|Arguments K.N.apap [A B]%_type_scope x%_function_scope x
      #||W.apap =
      #|fun A B : Set => K.app (K.app (B:=B))
      #|     : forall [A B : Set], (A -> B) -> A -> B
      #|
      #|Arguments W.apap [A B]%_type_scope x%_function_scope x
    ),
  )
}

///|
/// test-suite/modules/sig.v (verbatim).
test "modules e2e: modules/sig.v" {
  let src =
    #|Module M.
    #|  Module Type SIG.
    #|    Parameter T : Set.
    #|    Parameter x : T.
    #|  End SIG.
    #|  Module N : SIG.
    #|    Definition T := nat.
    #|    Definition x := 0.
    #|  End N.
    #|End M.
    #|
    #|Module N := M.
    #|
    #|Module Type SPRYT.
    #|  Module N.
    #|    Definition T := M.N.T.
    #|    Parameter x : T.
    #|  End N.
    #|End SPRYT.
    #|
    #|Module K : SPRYT := N.
    #|Module K' : SPRYT := M.
    #|
    #|Module Type SIG.
    #|  Definition T : Set := M.N.T.
    #|  Parameter x : T.
    #|End SIG.
    #|
    #|Module J : SIG := M.N.
  inspect(modules_file("sig", src), content="")
}

///|
/// test-suite/modules/sub_objects.v (verbatim).
test "modules e2e: modules/sub_objects.v" {
  let src =
    #|Set Implicit Arguments.
    #|Unset Strict Implicit.
    #|
    #|
    #|Module M.
    #|  Definition id (A : Set) (x : A) := x.
    #|
    #|  Module Type SIG.
    #|    Parameter idid : forall A : Set, A -> A.
    #|  End SIG.
    #|
    #|  Module N.
    #|    Definition idid (A : Set) (x : A) := id x.
    #|    (* <Warning> : Grammar is replaced by Notation *)
    #|    Notation inc := (plus 1).
    #|  End N.
    #|
    #|  Definition zero := N.idid 0.
    #|
    #|End M.
    #|
    #|Definition zero := M.N.idid 0.
    #|Definition jeden := M.N.inc 0.
    #|
    #|Module Goly := M.N.
    #|
    #|Definition Gole_zero := Goly.idid 0.
    #|Definition Goly_jeden := Goly.inc 0.
    #|
    #|Module Ubrany : M.SIG := M.N.
    #|
    #|Definition Ubrane_zero := Ubrany.idid 0.
  inspect(
    modules_file("sub_objects", src),
    content=(
      #|Warning: |[293-301] Use of "Notation" keyword for abbreviations is deprecated, use "Abbreviation"
      #|instead. [notation-for-abbreviation,deprecated-since-9.2,deprecated,default]
    ),
  )
}

///|
/// test-suite/modules/resolver.v (verbatim).
test "modules e2e: modules/resolver.v" {
  let src =
    #|Module Type TA.
    #|Parameter t : Set.
    #|End TA.
    #|
    #|Module Type TB.
    #|Declare Module A: TA.
    #|End TB.
    #|
    #|Module Type TC.
    #|Declare Module B : TB.
    #|End TC.
    #|
    #|Module Type TD.
    #|
    #|Declare Module B: TB .
    #|Declare Module C: TC
    #|   with Module B := B  .
    #|End TD.
    #|
    #|Module Type TE.
    #|Declare Module D : TD.
    #|End TE.
    #|
    #|Module Type TF.
    #|Declare Module E:  TE.
    #|End TF.
    #|
    #|Module G (D: TD).
    #|Module B' := D.C.B.
    #|End G.
    #|
    #|Module H  (F: TF).
    #|Module I := G(F.E.D).
    #|End H.
    #|
    #|Declare Module F:  TF.
    #|Module K := H(F).
  inspect(modules_file("resolver", src), content="")
}

///|
/// test-suite/modules/resolver_prefix_marker.v (verbatim).
test "modules e2e: modules/resolver_prefix_marker.v" {
  let src =
    #|(* A delta-resolver binding on a modpath records either the canonical form of
    #|   that path, or a marker saying that the prefix rule must not be extrapolated
    #|   into it ([Mod_subst.lift_mp_delta_resolver], recorded by
    #|   [Modops.strengthen_and_subst_struct] for every functor field and every module
    #|   type field of the module it builds).
    #|
    #|   The two transport differently -- a canonical name is left alone, a marker
    #|   travels with its key -- and while both were spelled [p -> p] they were
    #|   indistinguishable, so α-renaming a resolver turned a marker into a genuine
    #|   alias to the source. The two directions of the equivalence check that
    #|   [Subtyping.check_signatures] runs on a module type field then disagreed on
    #|   the canonical name of the inductive declared inside it, and the sealing below
    #|   was rejected with an error that could not even be printed. *)
    #|
    #|Module Type HasS. Module Type S. Inductive I := c. End S. End HasS.
    #|Module Type T. Declare Module M : HasS. End T.
    #|
    #|Module B.
    #|  Module Type S. Inductive I := c. End S.
    #|End B.
    #|
    #|Module C := B. (* first hop: marks C.S *)
    #|
    #|Module D : T.
    #|  Module M := C. (* second hop: used to lose the mark *)
    #|End D.
    #|
    #|(* The same shape with a functor field rather than a module type field, the
    #|   other kind of field [strengthen_and_subst_struct] marks. It takes a
    #|   [with Module] to make the parameter type's [M] be [B'] itself, so that the
    #|   two sides of the check compare the resolver of [B'] with the ambient one;
    #|   sealing against a module type that merely declares a functor field of the
    #|   same shape gives them nothing in common to disagree about. The parameter type
    #|   of [Fn] must have content, for the same reason.
    #|
    #|   On its own this no longer trips anything -- the [subst_mp_delta] fix of
    #|   #22445 is enough for it -- so it is kept as a guard on the marker of a
    #|   functor field, not as a reproducer. *)
    #|
    #|Module Type Any. End Any.
    #|Module Type TAny. Declare Module M : Any. End TAny.
    #|
    #|Module Type WithI. Inductive I := c. End WithI.
    #|
    #|Module B'.
    #|  Module Fn (X : WithI) := X.
    #|End B'.
    #|
    #|Module D' : TAny with Module M := B'.
    #|  Module M := B'.
    #|End D'.
    #|
    #|(* Another funky test. *)
    #|
    #|Module Other.
    #|
    #|Module A.
    #|  Module E. Definition n := false. End E.
    #|  Module B.
    #|    Module P. Include A.E. End P.
    #|  End B.
    #|  Include B.
    #|End A.
    #|
    #|Include A.
    #|
    #|Definition p := P.n.
    #|
    #|End Other.
  inspect(modules_file("resolver_prefix_marker", src), content="")
}

///|
/// test-suite/modules/include_application_transient.v (verbatim).
test "modules e2e: modules/include_application_transient.v" {
  let src =
    #|(* Including a functor application relates each copied field to the canonical
    #|   name the application's resolver gives it. That answer is a name of the
    #|   application, which lives at the functor's own path and names nothing: when
    #|   it points at another field of the application -- here [F.m] is δ-equal to
    #|   [F.A.m], [F] including its own submodule [A] -- it must be read in the
    #|   includer's naming scheme, as [N.A.m], and not recorded as [F.A.m].
    #|
    #|   Recorded as [F.A.m] it is not merely dangling: it is the same name for every
    #|   inclusion of [F], so the fields two different includers get are identified,
    #|   and since they are computed from each includer's own [n] that is a proof of
    #|   [true = false]. *)
    #|
    #|Module Type T. Parameter n : bool. End T.
    #|
    #|Module F (X : T).
    #|  Module A. Definition m := X.n. End A.
    #|  Include A.
    #|End F.
    #|
    #|Module N1. Definition n := true.  Include F. End N1.
    #|Module N2. Definition n := false. Include F. End N2.
    #|
    #|(* Each copy is its own field, ... *)
    #|Definition c1 : N1.m = N1.A.m := eq_refl.
    #|Definition c2 : N2.m = N2.A.m := eq_refl.
    #|Definition v1 : N1.m = true := eq_refl.
    #|Definition v2 : N2.m = false := eq_refl.
    #|
    #|(* ... and the two inclusions must not be confused. *)
    #|Fail Definition same : N1.m = N2.m := eq_refl.
  inspect(
    modules_file("include_application_transient", src),
    content=(
      #||[1240-1247] The command has indeed failed with message:
      #|The term "eq_refl" has type "N1.m = N1.m" while it is expected to have type
      #| "N1.m = N2.m"
      #|(cannot unify "N1.m" and "N2.m").
    ),
  )
}

///|
/// test-suite/modules/include_functor_alias.v (verbatim).
test "modules e2e: modules/include_functor_alias.v" {
  let src =
    #|(* An inclusion must not add a delta-equivalence for the includer itself.
    #|
    #|   The body of a functor can be algebraically one of its arguments, in which
    #|   case its codomain delta-resolver holds an equivalence for the functor path
    #|   itself. Applying the functor turns it into an equivalence for the path of
    #|   the module being built, and [find_prefix] then applies it to *every* label
    #|   under that path -- including fields that are not part of the included
    #|   signature. Those fields used to be identified with unrelated fields of the
    #|   included module, which made False provable:
    #|
    #|     Module P. Include Id A. Definition extra := false. End P.
    #|     Definition h1 : A.extra = true  := eq_refl.
    #|     Definition h2 : P.extra = false := eq_refl.
    #|     Definition h3 : A.extra = P.extra := eq_refl.   (* accepted! *)
    #|
    #|   Each [Fail] below is one way to build such a functor, and each of them used
    #|   to be accepted. The positive checks guard the converse: the per-field
    #|   equivalences an inclusion legitimately provides must be preserved. *)
    #|
    #|Module Type T. Parameter n : bool. End T.
    #|Module Type TS. Parameter n : bool. Declare Module Sub : T. End TS.
    #|Module Type EXTRA. Parameter extra : bool. End EXTRA.
    #|
    #|Module A.
    #|  Definition n := true.
    #|  Definition extra := true.
    #|  Inductive I : Prop := c : I.
    #|  Module Sub. Definition n := true. Definition extra := true. End Sub.
    #|End A.
    #|
    #|(* Functors whose body is algebraically built from their arguments. *)
    #|Module Id (X : T) := X.
    #|Module IdS (X : TS) := X.
    #|Module Proj (X : TS) := X.Sub.
    #|Module Id2 (X : T) := Id X.
    #|Module Bin (X : T) (Y : T) := X.
    #|
    #|(* The identity functor. *)
    #|Module C1.
    #|  Include Id A.
    #|  Definition extra := false.
    #|End C1.
    #|Definition c1_ok : C1.n = A.n := eq_refl.
    #|Fail Definition c1_ko : A.extra = C1.extra := eq_refl.
    #|
    #|(* Same, on an inductive type: no conversion check can ever repair that one. *)
    #|Module C2.
    #|  Include Id A.
    #|  Inductive I : Prop := .
    #|End C2.
    #|Fail Definition c2_ko : C2.I := A.c.
    #|
    #|(* Through an indirection. *)
    #|Module C3.
    #|  Include Id2 A.
    #|  Definition extra := false.
    #|End C3.
    #|Definition c3_ok : C3.n = A.n := eq_refl.
    #|Fail Definition c3_ko : A.extra = C3.extra := eq_refl.
    #|
    #|(* A binary functor projecting its first argument. *)
    #|Module C4.
    #|  Include Bin A A.
    #|  Definition extra := false.
    #|End C4.
    #|Definition c4_ok : C4.n = A.n := eq_refl.
    #|Fail Definition c4_ko : A.extra = C4.extra := eq_refl.
    #|
    #|(* A functor projecting a submodule of its argument. *)
    #|Module C5.
    #|  Include Proj A.
    #|  Definition extra := false.
    #|End C5.
    #|Definition c5_ok : C5.n = A.Sub.n := eq_refl.
    #|Fail Definition c5_ko : A.Sub.extra = C5.extra := eq_refl.
    #|
    #|(* The [<+] form, the extra fields coming from a module type. *)
    #|(* Module C6 := Id A <+ EXTRA. *)
    #|(* Definition c6_ok : C6.n = A.n := eq_refl. *)
    #|(* Fail Definition c6_ko : A.extra = C6.extra := eq_refl. *)
    #|
    #|(* The inclusion happening inside a functor: the bogus equivalence is then
    #|   created afresh at every instantiation. *)
    #|Module F7 (X : T).
    #|  Include Id X.
    #|  Definition extra := false.
    #|End F7.
    #|Module C7 := F7 A.
    #|Definition c7_ok : C7.n = A.n := eq_refl.
    #|Fail Definition c7_ko : A.extra = C7.extra := eq_refl.
    #|
    #|(* The clashing field declared *before* the inclusion. *)
    #|Module C8.
    #|  Definition extra := false.
    #|  Include Id A.
    #|End C8.
    #|Definition c8_ok : C8.n = A.n := eq_refl.
    #|Fail Definition c8_ko : A.extra = C8.extra := eq_refl.
    #|
    #|Module C9.
    #|  Inductive I : Prop := .
    #|  Include Id A.
    #|End C9.
    #|Fail Definition c9_ko : C9.I := A.c.
    #|
    #|(* Including the result of an inclusion. This one was never a wrongdoer --
    #|   [C10a] is not a functor, so the non-functor case already drops the
    #|   equivalence -- but the assertion is the same and worth pinning down. *)
    #|Module C10a. Include Id A. End C10a.
    #|Module C10.
    #|  Include C10a.
    #|  Definition extra := false.
    #|End C10.
    #|Definition c10_ok : C10.n = A.n := eq_refl.
    #|Fail Definition c10_ko : A.extra = C10.extra := eq_refl.
    #|
    #|(* The equivalence has to be *removed*, not neutralised by mapping the includer
    #|   to itself: [mp_in_delta] is also how [strengthen] recognises an already
    #|   strengthened module, so an equivalence [C12 -> C12] would keep [C12.m] from
    #|   being strengthened and the ascription below would be rejected. Before the
    #|   fix this raised Anomaly "Constant A.m does not appear in the environment",
    #|   [m] not being a field of [A]. *)
    #|Module C12.
    #|  Include Id A.
    #|  Parameter m : bool.
    #|End C12.
    #|Module Type S12. Parameter n : bool. Definition m := C12.m. End S12.
    #|Module Q12 : S12 := C12.
    #|
    #|(* Submodule fields of the included signature are legitimately shared, and
    #|   must stay so: a fix that simply dropped the equivalence would break this. *)
    #|Module C11.
    #|  Include IdS A.
    #|End C11.
    #|Definition c11_ok1 : C11.n = A.n := eq_refl.
    #|Definition c11_ok2 : C11.Sub.n = A.Sub.n := eq_refl.
  inspect(
    modules_file("include_functor_alias", src),
    content=(
      #||[1772-1779] The command has indeed failed with message:
      #|The term "eq_refl" has type "A.extra = A.extra"
      #|while it is expected to have type "A.extra = C1.extra"
      #|(cannot unify "A.extra" and "C1.extra").
      #||[1955-1958] The command has indeed failed with message:
      #|The term "A.c" has type "A.I" while it is expected to have type "C2.I".
      #||[2144-2151] The command has indeed failed with message:
      #|The term "eq_refl" has type "A.extra = A.extra"
      #|while it is expected to have type "A.extra = C3.extra"
      #|(cannot unify "A.extra" and "C3.extra").
      #||[2363-2370] The command has indeed failed with message:
      #|The term "eq_refl" has type "A.extra = A.extra"
      #|while it is expected to have type "A.extra = C4.extra"
      #|(cannot unify "A.extra" and "C4.extra").
      #||[2591-2598] The command has indeed failed with message:
      #|The term "eq_refl" has type "A.Sub.extra = A.Sub.extra"
      #|while it is expected to have type "A.Sub.extra = C5.extra"
      #|(cannot unify "A.Sub.extra" and "C5.extra").
      #||[3109-3116] The command has indeed failed with message:
      #|The term "eq_refl" has type "A.extra = A.extra"
      #|while it is expected to have type "A.extra = C7.extra"
      #|(cannot unify "A.extra" and "C7.extra").
      #||[3329-3336] The command has indeed failed with message:
      #|The term "eq_refl" has type "A.extra = A.extra"
      #|while it is expected to have type "A.extra = C8.extra"
      #|(cannot unify "A.extra" and "C8.extra").
      #||[3432-3435] The command has indeed failed with message:
      #|The term "A.c" has type "A.I" while it is expected to have type "C9.I".
      #||[3853-3860] The command has indeed failed with message:
      #|The term "eq_refl" has type "A.extra = A.extra"
      #|while it is expected to have type "A.extra = C10.extra"
      #|(cannot unify "A.extra" and "C10.extra").
    ),
  )
}

///|
/// test-suite/modules/include_module_type.v (verbatim).
test "modules e2e: modules/include_module_type.v" {
  let src =
    #|Module Type type1.
    #|  Parameter A : Prop.
    #|End type1.
    #|
    #|Module Type type2.
    #|  Parameter B : Prop.
    #|End type2.
    #|
    #|Module Type type3 := type1 <+ type2 with Definition B := True.
    #|Print type3.
    #|
    #|Module Type type3''.
    #|  Include type1 <+ type2 with Definition B := True.
    #|End type3''.
  inspect(
    modules_file("include_module_type", src),
    content=(
      #||Module Type type3 = Sig Parameter A : Prop. Definition B : Prop. End
    ),
  )
}

///|
/// test-suite/modules/include_partial_application.v (verbatim).
test "modules e2e: modules/include_partial_application.v" {
  let src =
    #|(* An [Include] need not supply every argument of the functor it applies: the
    #|   remaining parameters are instantiated with the module being built, as for an
    #|   unapplied functor ([Include Self]). Applying [F] to the fields [R] has
    #|   accumulated is what makes the second parameter below. The elaboration of the
    #|   inclusion used to assume a total application and destructed the result as a
    #|   structure, failing with "Module F of ... not expected to be a functor". *)
    #|
    #|Module Type T. Parameter n : bool. End T.
    #|Module F (X : T) (Y : T). Definition m := X.n. End F.
    #|Module M. Definition n := true. End M.
    #|
    #|Module R.
    #|  Include M.
    #|  Include F M.
    #|End R.
    #|
    #|(* The same shape is what Stdlib's Numbers/Natural/Abstract/NLog.v uses. *)
    #|Module Type ST (X : T) (Y : T). Parameter q : bool. End ST.
    #|Module Type U. Include T. Include ST M. End U.
  inspect(modules_file("include_partial_application", src), content="")
}

///|
/// test-suite/modules/inline_declaration_alias.v (verbatim).
test "modules e2e: modules/inline_declaration_alias.v" {
  let src =
    #|(* An inlining declaration is a property of a module type, and must not be
    #|   inherited by the modules implementing it. Here [F]'s parameter type declares
    #|   [n] inlinable; [Inner] is an alias of the parameter, and the declaration used
    #|   to be carried over to [Inner.n] and, through the [Include] and the
    #|   [with Module], all the way to [MT'], whose use as a functor parameter type
    #|   then asked for the body of [A.M.Sub.Inner.n]. That constant does not exist,
    #|   [A.M.Sub.Inner] being an alias of [M1], and the application below was
    #|   rejected with "The field n is missing in ...". *)
    #|
    #|Module Type T. Parameter n : bool. End T.
    #|Module M1. Definition n := false. End M1.
    #|
    #|Module Type TI. Parameter Inline n : bool. End TI.
    #|Module F (X : TI). Definition n := X.n. Module Inner := X. End F.
    #|
    #|Module E. Module Sub := F M1. Definition n := Sub.n. End E.
    #|Module B (Y : T). Module IY := Y. End B.
    #|Module R. Include B E. End R.
    #|
    #|Module Type MT. Declare Module M : T. End MT.
    #|Module Type MT' := MT with Module M := R.IY.
    #|Module A : MT'. Module M := R.IY. End A.
    #|
    #|Module G (X : MT'). End G.
    #|Module R2 := G A.
  inspect(modules_file("inline_declaration_alias", src), content="")
}

///|
/// test-suite/modules/inline_parameter.v (verbatim).
test "modules e2e: modules/inline_parameter.v" {
  let src =
    #|(* Inlining declarations ([Parameter Inline]) belong to module types: they are
    #|   read back when a module type is used as a functor parameter, and turned into
    #|   an actual substitution of bodies when the functor is applied. They are
    #|   meaningless anywhere else. *)
    #|
    #|Set Warnings "+inline-parameter-in-module".
    #|
    #|(* A plain module cannot declare an inlinable parameter. *)
    #|Module M.
    #|  Fail Parameter Inline(1) x : Type.
    #|End M.
    #|
    #|Module Type E. End E.
    #|Module VE. End VE.
    #|
    #|Module Type T.
    #|  Parameter Inline t : Type.
    #|  Parameter u : t -> t.
    #|End T.
    #|
    #|Module Type BadT.
    #|  Module F(X:E).
    #|    Fail Parameter Inline x : nat.
    #|    Fail Include T.
    #|  End F.
    #|End BadT.
    #|
    #|(* The declaration survives the various ways of building a module type out of
    #|   another one. *)
    #|Module Type T2 := T.
    #|Module Type T3. Include T. End T3.
    #|Module Type T4. Declare Module Sub : T. End T4.
    #|Module Type T5.
    #|  Module Sub.
    #|    Parameter Inline t : Type.
    #|    Parameter u : t -> t.
    #|  End Sub.
    #|End T5.
    #|Module Type T6(X:E) := T.
    #|Module Type T7(X:E). Include T. End T7.
    #|
    #|Module A.
    #|  Definition t := nat.
    #|  Definition u (x : nat) := x.
    #|End A.
    #|
    #|Module F (X : T) := X.
    #|Module F2 (X : T2) := X.
    #|Module F3 (X : T3) := X.
    #|Module F4 (X : T4) := X.
    #|Module F5 (X : T5) := X.
    #|Module F6 (X : T6 VE) := X.
    #|Module F7 (X : T7 VE) := X.
    #|Module B. Module Sub := A. End B.
    #|
    #|Module A1 := F A.
    #|Module A2 := F2 A.
    #|Module A3 := F3 A.
    #|Module B4 := F4 B.
    #|Module B5 := F5 B.
    #|Module A6 := F6 A.
    #|Module A7 := F7 A.
    #|
    #|(* A functor whose parameter type is itself a functor type mentioning [T]: the
    #|   subtyping check of the argument against [FS] must not confuse the inlining
    #|   declaration of [T] with an actual body. *)
    #|Module Type FS (X : T). Parameter v : X.t -> X.t. End FS.
    #|Module G (X : T). Definition v := X.u. End G.
    #|Module H (K : FS) (X : T) := K X.
    #|Module C := H G A.
    #|
    #|(* The application may also be reached through an [Include], possibly nested. *)
    #|Module I1. Include F A. End I1.
    #|Module I2. Module Inner. Include F A. End Inner. End I2.
    #|Module I3. Module N := F A. End I3.
    #|
    #|(* Applying a functor type. *)
    #|Module Type FT (X : T). Definition u := X.u. End FT.
    #|Module Type S1 := FT A.
    #|Module Type S2. Include FT A. End S2.
    #|Module J1 : S1. Definition u := A.u. End J1.
    #|Module J2 : S2. Definition u := A.u. End J2.
    #|
    #|(* [A1.u] is [A.u], whose argument is in [nat_scope]; the notation below would
    #|   otherwise make [1] a [bool]. Getting this right requires the body [nat] of
    #|   the inlinable field [t] to reach the objects of the functor. See also
    #|   test-suite/bugs/bug_15403.v. *)
    #|Notation "1" := true.
    #|
    #|Abbreviation check x :=
    #|  ltac:(let t := type of x in match t with (nat -> nat) => exact tt end)
    #|  (only parsing).
    #|
    #|Check check A1.u.
    #|Check A1.u 1.
    #|Check check A2.u.
    #|Check A2.u 1.
    #|Check check A3.u.
    #|Check A3.u 1.
    #|Check check B4.Sub.u.
    #|Check B4.Sub.u 1.
    #|Check check B5.Sub.u.
    #|Check B5.Sub.u 1.
    #|Check check A6.u.
    #|Check A6.u 1.
    #|Check check A7.u.
    #|Check A7.u 1.
    #|Check check C.v.
    #|Check C.v 1.
    #|Check check I1.u.
    #|Check I1.u 1.
    #|Check check I2.Inner.u.
    #|Check I2.Inner.u 1.
    #|Check check I3.N.u.
    #|Check I3.N.u 1.
    #|Check check J1.u.
    #|Check J1.u 1.
    #|Check check J2.u.
    #|Check J2.u 1.
    #|
    #|(* An inlinable field of a functor argument stays identified with the
    #|   argument's field: the inlining does not replace the name equivalence. *)
    #|Module K (X : T). Include F X. End K.
    #|Module K1 := K A.
    #|Definition check_alias : K1.t = A.t := eq_refl.
    #|Definition check_alias' : K1.u = A.u := eq_refl.
  inspect(
    modules_file("inline_parameter", src),
    content=(
      #||[384-418] The command has indeed failed with message:
      #|Ignoring the Inline annotation of inline_parameter.M.x outside of a module
      #|type or inside a module functor.
      #|[inline-parameter-in-module,vernacular,default]
      #||[584-614] The command has indeed failed with message:
      #|Ignoring the Inline annotation of inline_parameter.BadT.F.x outside of a
      #|module type or inside a module functor.
      #|[inline-parameter-in-module,vernacular,default]
      #||[619-634] The command has indeed failed with message:
      #|Inclusion of the module type inline_parameter.T in the plain module inline_parameter.BadT.F is deprecated.
      #|[include-module-type-in-module,deprecated,default]
      #||tt
      #|     : unit
      #||A1.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||A2.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||A3.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||B4.Sub.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||B5.Sub.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||A6.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||A7.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||C.v 1
      #|     : nat
      #||tt
      #|     : unit
      #||I1.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||I2.Inner.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||I3.N.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||J1.u 1
      #|     : nat
      #||tt
      #|     : unit
      #||J2.u 1
      #|     : nat
    ),
  )
}

///|
/// test-suite/modules/modeq.v (verbatim).
test "modules e2e: modules/modeq.v" {
  let src =
    #|(* coq-prog-args: ("-top" "modeq") *)
    #|Module M.
    #|  Definition T := nat.
    #|  Definition x : T := 0.
    #|End M.
    #|
    #|Module Type SIG.
    #|  Module M := modeq.M.
    #|  Module Type SIG.
    #|    Parameter T : Set.
    #|  End SIG.
    #|  Declare Module N: SIG.
    #|End SIG.
    #|
    #|Module Z.
    #|  Module M := modeq.M.
    #|  Module Type SIG.
    #|    Parameter T : Set.
    #|  End SIG.
    #|  Module N := M.
    #|End Z.
    #|
    #|Module A : SIG := Z.
  inspect(modules_file("modeq", src), content="")
}

///|
/// test-suite/modules/injection_discriminate_inversion.v ([tauto] is [auto] (the tauto plugin is not linked in these tests)).
test "modules e2e: modules/injection_discriminate_inversion.v" {
  let src =
    #|Module M.
    #|  Inductive I : Set := C : nat -> I.
    #|End M.
    #|
    #|Module M1 := M.
    #|
    #|
    #|Goal forall x, M.C x = M1.C 0 -> x = 0 .
    #|  intros x H.
    #|  (*
    #|     injection sur deux constructeurs egaux mais appeles
    #|     par des modules differents
    #|     *)
    #|  injection H.
    #|  auto.
    #|Qed.
    #|
    #|Goal  M.C 0 <> M1.C 1.
    #|  (*
    #|     Discriminate sur deux constructeurs egaux mais appeles
    #|     par des modules differents
    #|     *)
    #|  intro H;discriminate H.
    #|Qed.
    #|
    #|
    #|Goal forall x,  M.C x = M1.C 0 -> x = 0.
    #|  intros x H.
    #|  (*
    #|     inversion sur deux constructeurs egaux mais appeles
    #|     par des modules differents
    #|     *)
    #|  inversion H. reflexivity.
    #|Qed.
  inspect(
    modules_file("injection_discriminate_inversion", src),
    content=(
      #|Warning: |[116-127] This interactive proof is not started by the "Proof" command.
      #|[missing-proof-command,fragile,default]
      #|Warning: |[389-412] This interactive proof is not started by the "Proof" command.
      #|[missing-proof-command,fragile,default]
      #|Warning: |[463-474] This interactive proof is not started by the "Proof" command.
      #|[missing-proof-command,fragile,default]
    ),
  )
}

///|
/// Constants and inductive types reached through [Include], aliases and
/// functor applications (no upstream counterpart: the report of the bug
/// fixed by restoring Names.KerPair, completed with the commands that show
/// user and canonical names); the output is the port's.
test "modules e2e: fields of inclusions and aliases" {
  let src =
    #|Module A. Definition u := 0. End A.
    #|Module Abis. Include A. End Abis.
    #|Definition t := Abis.u.
    #|Print t.
    #|Print Abis.u.
    #|Check (eq_refl : Abis.u = A.u).
    #|Locate u.
    #|Locate Abis.u.
    #|Print Module Abis.
    #|Module B := A.
    #|Definition t2 := B.u.
    #|Print t2.
    #|Locate B.u.
    #|About B.u.
    #|Print Assumptions t2.
    #|Module Type T. Parameter x : nat. Definition y := x. End T.
    #|Module Type T2. Include T. Parameter z : nat. End T2.
    #|Print Module Type T2.
    #|Module F (X : T). Definition w := X.y. End F.
    #|Module M. Definition x := S (S (S O)). Definition y := x. End M.
    #|Module FM := F M.
    #|Print FM.w.
    #|Eval compute in FM.w.
    #|Module N. Include F M. End N.
    #|Print N.w.
    #|Eval compute in N.w.
    #|Module G (X : T). Module Y := X. Definition v := Y.y. End G.
    #|Module GM := G M.
    #|Eval compute in GM.v.
    #|Module IM. Inductive J := d1. End IM.
    #|Module IM2 := IM.
    #|Check IM2.d1.
    #|Definition f (x : IM2.J) : IM.J := x.
    #|Check (eq_refl : IM2.d1 = IM.d1).
  inspect(
    modules_file("Inc", src),
    content=(
      #||t = Abis.u
      #|     : nat
      #||Abis.u = 0
      #|     : nat
      #||eq_refl : Abis.u = A.u
      #|     : Abis.u = A.u
      #||Constant Inc.A.u (shorter name to refer to it in current context is A.u)
      #|Constant Inc.Abis.u (syntactically equal to Inc.A.u)
      #|  (shorter name to refer to it in current context is Abis.u) (alias of A.u)
      #||Constant Inc.Abis.u (syntactically equal to Inc.A.u) (alias of A.u)
      #||Module Abis := Struct Definition u : nat. End
      #||t2 = B.u
      #|     : nat
      #||Constant Inc.B.u (syntactically equal to Inc.A.u) (alias of A.u)
      #||B.u : nat
      #|
      #|B.u is not universe polymorphic
      #|B.u is transparent
      #|Expands to: Constant Inc.B.u (syntactically equal to Inc.A.u)
      #|Declared in toplevel input, characters 6182-6183
      #||Closed under the global context
      #||Module Type
      #| T2 =
      #| Sig Parameter x : nat. Definition y : nat. Parameter z : nat. End
      #||FM.w = M.y
      #|     : nat
      #||     = S (S 1)
      #|     : nat
      #||N.w = M.y
      #|     : nat
      #||     = S (S 1)
      #|     : nat
      #||     = S (S 1)
      #|     : nat
      #||IM2.d1
      #|     : IM2.J
      #||eq_refl : IM2.d1 = IM.d1
      #|     : IM2.d1 = IM.d1
    ),
  )
}
