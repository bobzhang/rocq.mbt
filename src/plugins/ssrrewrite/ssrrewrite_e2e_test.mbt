// End-to-end tests of the ssreflect plugins with the ssreflect `rewrite`
// tactic (plugin ssreflect_rewrite): scripts are parsed with the real
// grammar and run through [Vernacinterp.interp], in Rocq's test mode, after
// a prelude made of the beginning of Corelib's Init and of Corelib's
// ssrmatching.v, ssrclasses.v, ssrunder.v, ssreflect_rw.v and ssreflect.v
// (see [ssrrwe2e_prelude]); the outputs are compared with what Rocq prints
// (the .out files of test-suite/output, and the messages of the scripts of
// test-suite/ssr, which upstream only checks to succeed or to fail: their
// expected messages come from the error strings of plugins/ssr*, the
// tactics and the printers). The tests without the ssreflect `rewrite` are
// in src/plugins/ssr/ssr_e2e_test.mbt (this package links the ssr package,
// whose tests cannot link this one), with the same harness and prelude
// (except ssreflect.v). The compilation unit is named Corelib.Init.Logic,
// so that the [Logic.I] of ssreflect_rw.v resolves as in Corelib.
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message].

///|
/// The interpretation state of a test.
struct SsrRwE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn ssrrwe2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn ssrrwe2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(
    @lib.str("ssrrewrite e2e: no library ") + @lib.str(dp.to_string()),
  )
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn ssrrwe2e_msg(e : Error, start : Int32) -> String {
  ssrrwe2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn SsrRwE2e::exec(self : SsrRwE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + ssrrwe2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
        )
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  // the sentences of [s] are parsed one at a time from the same parsable,
  // each one after the interpretation of the previous one, as the toplevel
  // does (bullets and braces are sentences)
  let pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::create(ToplevelInput, 1, 0, start, start),
    @gramlib.Stream::of_string(offset=start, s),
  )
  try {
    while true {
      let mode = if self.lst.interp.lemmas is Some(_) {
        Some(@vernac.get_default_proof_mode())
      } else {
        None
      }
      match @parsing.Procq::entry_parse(@vernac.main_entry(mode), pa) {
        Some(cmd) =>
          self.lst = @vernac.interp(intern=ssrrwe2e_no_intern, st=self.lst, cmd)
        None => break
      }
    }
  } catch {
    e => return (msgs, Some(e))
  }
  (msgs, None)
}

///|
/// Parse and interpret one sentence; return the messages it printed.
fn SsrRwE2e::run(self : SsrRwE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn SsrRwE2e::script(self : SsrRwE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + ssrrwe2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn SsrRwE2e::ok(self : SsrRwE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + ssrrwe2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests, one sentence per string (sentences split
/// over several lines upstream are joined, comments are dropped): the one
/// of src/plugins/ssr/ssr_e2e_test.mbt, then Corelib's ssr/ssreflect.v,
/// verbatim, except its [Require] and its five [Abbreviation]s naming
/// constants of ssreflect_rw.v ([unkeyed], [phant], [Phant], [phantom],
/// [Phantom]: here ssreflect_rw.v and ssreflect.v are in the same
/// compilation unit, where these names are already taken):
/// - the parts of Corelib's Init that the files below and the tests use,
///   verbatim: Notations.v, Ltac.v, Logic.v, Datatypes.v, the decimal
///   number notation of [nat] (parts of Decimal.v, Hexadecimal.v, Number.v,
///   Nat.v, and the [Export Nat.NumberNotations] of Prelude.v), Peano.v,
///   and [easy] / [now] of Tactics.v;
/// - Corelib's ssrmatching/ssrmatching.v, ssr/ssrclasses.v, ssr/ssrunder.v
///   and ssr/ssreflect_rw.v, whole and verbatim, except their [Require]s
///   (ssrclasses.v and ssrunder.v, required by ssreflect_rw.v, come first);
/// - [Unset Implicit Arguments], [Set Strict Implicit] and [Set Printing
///   Implicit Defensive], not in Corelib, stand for the file boundaries
///   (the implicit-arguments options set by Logic.v, Datatypes.v and
///   ssreflect_rw.v are local to these files);
/// - ssr/ssreflect.v.
let ssrrwe2e_prelude : Array[String] = [
  // Notations.v
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Reserved Notation \"x <-> y\" (at level 95, no associativity).",
  "Reserved Notation \"x /\\ y\" (at level 80, right associativity).",
  "Reserved Notation \"x \\/ y\" (at level 85, right associativity).",
  "Reserved Notation \"~ x\" (at level 75, right associativity).",
  "Reserved Notation \"x = y  :>  T\" (at level 70, y at next level, no associativity).",
  "Reserved Notation \"x = y\" (at level 70, no associativity).",
  "Reserved Notation \"x <> y  :>  T\" (at level 70, y at next level, no associativity).",
  "Reserved Notation \"x <> y\" (at level 70, no associativity).",
  "Reserved Notation \"x <= y\" (at level 70, no associativity).",
  "Reserved Notation \"x < y\" (at level 70, no associativity).",
  "Reserved Notation \"x >= y\" (at level 70, no associativity).",
  "Reserved Notation \"x > y\" (at level 70, no associativity).",
  "Reserved Notation \"x + y\" (at level 50, left associativity).",
  "Reserved Notation \"x - y\" (at level 50, left associativity).",
  "Reserved Notation \"x * y\" (at level 40, left associativity).",
  "Reserved Notation \"- x\" (at level 35, right associativity).",
  "Reserved Notation \"x ^ y\" (at level 30, right associativity).",
  "Reserved Notation \"x || y\" (at level 50, left associativity).",
  "Reserved Notation \"x && y\" (at level 40, left associativity).",
  "Reserved Notation \"x ++ y\" (at level 60, right associativity).",
  "Reserved Notation \"( x , y , .. , z )\" (at level 0, format \"( '[' x ,  '/' y ,  '/' .. ,  '/' z ']' )\").",
  "Declare Scope core_scope.",
  "Delimit Scope core_scope with core.",
  "Declare Scope function_scope.",
  "Delimit Scope function_scope with function.",
  "Bind Scope function_scope with Funclass.",
  "Declare Scope type_scope.",
  "Delimit Scope type_scope with type.",
  "Bind Scope type_scope with Sortclass.",
  "Open Scope core_scope.",
  "Open Scope function_scope.",
  "Open Scope type_scope.",
  "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.",
  "Create HintDb typeclass_instances discriminated.",
  // Ltac.v
  "Declare ML Module \"rocq-runtime.plugins.ltac\".",
  "Set Default Proof Mode \"Classic\".",
  // Logic.v
  "Set Implicit Arguments.",
  "Inductive True : Prop := I : True.",
  "Register True as core.True.type.",
  "Register I as core.True.I.",
  "Inductive False : Prop :=.",
  "Register False as core.False.type.",
  "Definition not (A:Prop) := A -> False.",
  "Notation \"~ x\" := (not x) : type_scope.",
  "Register not as core.not.type.",
  "Create HintDb core.",
  "#[global] Hint Variables Opaque : core.",
  "#[global] Hint Constants Opaque : core.",
  "#[global] Hint Unfold not: core.",
  "Inductive and (A B:Prop) : Prop := conj : A -> B -> A /\\ B where \"A /\\ B\" := (and A B) : type_scope.",
  "Register and as core.and.type.",
  "Register conj as core.and.conj.",
  "Section Conjunction.",
  "Variables A B : Prop.",
  "Theorem proj1 : A /\\ B -> A.",
  "Proof.",
  "destruct 1; trivial.",
  "Qed.",
  "Theorem proj2 : A /\\ B -> B.",
  "Proof.",
  "destruct 1; trivial.",
  "Qed.",
  "End Conjunction.",
  "Inductive or (A B:Prop) : Prop := | or_introl : A -> A \\/ B | or_intror : B -> A \\/ B where \"A \\/ B\" := (or A B) : type_scope.",
  "Arguments or_introl [A B] _, [A] B _.",
  "Arguments or_intror [A B] _, A [B] _.",
  "Register or as core.or.type.",
  "Definition iff (A B:Prop) := (A -> B) /\\ (B -> A).",
  "Notation \"A <-> B\" := (iff A B) : type_scope.",
  "Register iff as core.iff.type.",
  "Register proj1 as core.iff.proj1.",
  "Register proj2 as core.iff.proj2.",
  "Section Equivalence.",
  "Theorem iff_refl : forall A:Prop, A <-> A.",
  "Proof.",
  "split; auto.",
  "Qed.",
  "End Equivalence.",
  "Inductive ex (A:Type) (P:A -> Prop) : Prop := ex_intro : forall x:A, P x -> ex (A:=A) P.",
  "Register ex as core.ex.type.",
  "Register ex_intro as core.ex.intro.",
  "Notation \"'exists' x .. y , p\" := (ex (fun x => .. (ex (fun y => p)) ..)) (at level 200, x binder, right associativity, format \"'[' 'exists'  '/  ' x  ..  y ,  '/  ' p ']'\") : type_scope.",
  "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : x = x :>A where \"x = y :> A\" := (@eq A x y) : type_scope.",
  "Arguments eq {A} x _.",
  "Arguments eq_refl {A x} , [A] x.",
  "Arguments eq_ind [A] x P _ y _ : rename.",
  "Arguments eq_rec [A] x P _ y _ : rename.",
  "Arguments eq_rect [A] x P _ y _ : rename.",
  "Notation \"x = y\" := (eq x y) : type_scope.",
  "Notation \"x <> y  :> T\" := (~ x = y :>T) : type_scope.",
  "Notation \"x <> y\" := (~ (x = y)) : type_scope.",
  "#[global] Hint Resolve I conj or_introl or_intror : core.",
  "#[global] Hint Resolve eq_refl: core.",
  "#[global] Hint Resolve ex_intro: core.",
  "Register eq as core.eq.type.",
  "Register eq_refl as core.eq.refl.",
  "Register eq_ind as core.eq.ind.",
  "Register eq_rect as core.eq.rect.",
  "Register eq_rec as core.eq.rec.",
  "Section Logic_lemmas.",
  "Section equality.",
  "Variables A B : Type.",
  "Variable f : A -> B.",
  "Variables x y z : A.",
  "Theorem eq_sym : x = y -> y = x.",
  "Proof.",
  "destruct 1; trivial.",
  "Defined.",
  "Register eq_sym as core.eq.sym.",
  "Theorem eq_trans : x = y -> y = z -> x = z.",
  "Proof.",
  "destruct 2; trivial.",
  "Defined.",
  "Register eq_trans as core.eq.trans.",
  "Theorem f_equal : x = y -> f x = f y.",
  "Proof.",
  "destruct 1; trivial.",
  "Defined.",
  "Register f_equal as core.eq.congr.",
  "Theorem not_eq_sym : x <> y -> y <> x.",
  "Proof.",
  "red; intros h1 h2; apply h1; destruct h2; trivial.",
  "Qed.",
  "End equality.",
  "Definition eq_ind_r : forall (A:Type) (x:A) (P:A -> Prop), P x -> forall y:A, y = x -> P y.",
  "Proof.",
  "intros A x P H y H0.",
  "elim eq_sym with (1 := H0); assumption.",
  "Defined.",
  "Register eq_ind_r as core.eq.ind_r.",
  "Definition eq_rect_r : forall (A:Type) (x:A) (P:A -> Type), P x -> forall y:A, y = x -> P y.",
  "Proof.",
  "intros A x P H y H0.",
  "elim eq_sym with (1 := H0); assumption.",
  "Defined.",
  "Register eq_rect_r as core.eq.rect_r.",
  "End Logic_lemmas.",
  "Abbreviation refl_equal := eq_refl (only parsing).",
  "Abbreviation sym_equal := eq_sym (only parsing).",
  // Datatypes.v
  "Inductive unit : Set := tt : unit.",
  "Register unit as core.unit.type.",
  "Register tt as core.unit.tt.",
  "Inductive bool : Set := | true : bool | false : bool.",
  "Declare Scope bool_scope.",
  "Delimit Scope bool_scope with bool.",
  "Bind Scope bool_scope with bool.",
  "Register bool as core.bool.type.",
  "Register true as core.bool.true.",
  "Register false as core.bool.false.",
  "Definition andb (b1 b2:bool) : bool := if b1 then b2 else false.",
  "Definition orb (b1 b2:bool) : bool := if b1 then true else b2.",
  "Definition negb (b:bool) := if b then false else true.",
  "Infix \"||\" := orb : bool_scope.",
  "Infix \"&&\" := andb : bool_scope.",
  "Inductive eq_true : bool -> Prop := is_eq_true : eq_true true.",
  "#[global] Create HintDb eq_true.",
  "#[global] Hint Constructors eq_true : eq_true.",
  "Inductive nat : Set := | O : nat | S : nat -> nat.",
  "Declare Scope hex_nat_scope.",
  "Delimit Scope hex_nat_scope with xnat.",
  "Declare Scope nat_scope.",
  "Delimit Scope nat_scope with nat.",
  "Bind Scope nat_scope with nat.",
  "Arguments S _%_nat.",
  "Register nat as num.nat.type.",
  "Register O as num.nat.O.",
  "Register S as num.nat.S.",
  "#[universes(template)] Inductive option (A:Type) : Type := | Some : A -> option A | None : option A.",
  "Arguments Some {A} a.",
  "Arguments None {A}.",
  "Register option as core.option.type.",
  "Register Some as core.option.Some.",
  "Register None as core.option.None.",
  "#[universes(template)] Inductive prod (A B:Type) : Type := pair : A -> B -> A * B where \"x * y\" := (prod x y) : type_scope.",
  "Add Printing Let prod.",
  "Notation \"( x , y , .. , z )\" := (pair .. (pair x y) .. z) : core_scope.",
  "Arguments pair {A B} _ _.",
  "Register prod as core.prod.type.",
  "Register pair as core.prod.intro.",
  "Register prod_rect as core.prod.rect.",
  "Section projections.",
  "Context {A : Type} {B : Type}.",
  "Definition fst (p:A * B) := match p with (x, y) => x end.",
  "Definition snd (p:A * B) := match p with (x, y) => y end.",
  "Register fst as core.prod.proj1.",
  "Register snd as core.prod.proj2.",
  "End projections.",
  "#[universes(template)] Inductive list (A : Type) : Type := | nil : list A | cons : A -> list A -> list A.",
  "Arguments nil {A}.",
  "Arguments cons {A} a l.",
  "Declare Scope list_scope.",
  "Delimit Scope list_scope with list.",
  "Bind Scope list_scope with list.",
  "Register list as core.list.type.",
  "Register nil as core.list.nil.",
  "Register cons as core.list.cons.",
  // (end of Datatypes.v: its Set Implicit Arguments is local to it)
  "Unset Implicit Arguments.",
  // Decimal.v
  "Declare ML Module \"rocq-runtime.plugins.number_string_notation\".",
  "Module Decimal.",
  "Inductive uint := | Nil | D0 (_:uint) | D1 (_:uint) | D2 (_:uint) | D3 (_:uint) | D4 (_:uint) | D5 (_:uint) | D6 (_:uint) | D7 (_:uint) | D8 (_:uint) | D9 (_:uint).",
  "Abbreviation zero := (D0 Nil).",
  "Variant signed_int := Pos (d:uint) | Neg (d:uint).",
  "Abbreviation int := signed_int.",
  "Variant decimal := | Decimal (i:int) (f:uint) | DecimalExp (i:int) (f:uint) (e:int).",
  "Register uint as num.uint.type.",
  "Register int as num.int.type.",
  "Register decimal as num.decimal.type.",
  "Fixpoint revapp (d d' : uint) := match d with | Nil => d' | D0 d => revapp d (D0 d') | D1 d => revapp d (D1 d') | D2 d => revapp d (D2 d') | D3 d => revapp d (D3 d') | D4 d => revapp d (D4 d') | D5 d => revapp d (D5 d') | D6 d => revapp d (D6 d') | D7 d => revapp d (D7 d') | D8 d => revapp d (D8 d') | D9 d => revapp d (D9 d') end.",
  "Definition rev d := revapp d Nil.",
  "Module Little.",
  "Fixpoint succ d := match d with | Nil => D1 Nil | D0 d => D1 d | D1 d => D2 d | D2 d => D3 d | D3 d => D4 d | D4 d => D5 d | D5 d => D6 d | D6 d => D7 d | D7 d => D8 d | D8 d => D9 d | D9 d => D0 (succ d) end.",
  "End Little.",
  "End Decimal.",
  // Hexadecimal.v
  "Module Hexadecimal.",
  "Inductive uint := | Nil | D0 (_:uint) | D1 (_:uint) | D2 (_:uint) | D3 (_:uint) | D4 (_:uint) | D5 (_:uint) | D6 (_:uint) | D7 (_:uint) | D8 (_:uint) | D9 (_:uint) | Da (_:uint) | Db (_:uint) | Dc (_:uint) | Dd (_:uint) | De (_:uint) | Df (_:uint).",
  "Variant signed_int := Pos (d:uint) | Neg (d:uint).",
  "Abbreviation int := signed_int.",
  "Variant hexadecimal := | Hexadecimal (i:int) (f:uint) | HexadecimalExp (i:int) (f:uint) (e:Decimal.int).",
  "Register uint as num.hexadecimal_uint.type.",
  "Register int as num.hexadecimal_int.type.",
  "Register hexadecimal as num.hexadecimal.type.",
  "End Hexadecimal.",
  // Number.v
  "Module Number.",
  "Variant uint := UIntDecimal (u:Decimal.uint) | UIntHexadecimal (u:Hexadecimal.uint).",
  "Variant signed_int := IntDecimal (i:Decimal.int) | IntHexadecimal (i:Hexadecimal.int).",
  "Abbreviation int := signed_int.",
  "Variant number := Decimal (d:Decimal.decimal) | Hexadecimal (h:Hexadecimal.hexadecimal).",
  "Register uint as num.num_uint.type.",
  "Register int as num.num_int.type.",
  "Register number as num.number.type.",
  "End Number.",
  // Nat.v
  "Module Nat.",
  "Local Open Scope nat_scope.",
  "Local Notation \"0\" := O.",
  "Definition pred n := match n with | 0 => n | S u => u end.",
  "Register pred as num.nat.pred.",
  "Fixpoint add n m := match n with | 0 => m | S p => S (p + m) end where \"n + m\" := (add n m) : nat_scope.",
  "Register add as num.nat.add.",
  "Fixpoint mul n m := match n with | 0 => 0 | S p => m + p * m end where \"n * m\" := (mul n m) : nat_scope.",
  "Register mul as num.nat.mul.",
  "Fixpoint sub n m := match n, m with | S k, S l => k - l | _, _ => n end where \"n - m\" := (sub n m) : nat_scope.",
  "Register sub as num.nat.sub.",
  "Fixpoint tail_add n m := match n with | O => m | S n => tail_add n (S m) end.",
  "Fixpoint tail_addmul r n m := match n with | O => r | S n => tail_addmul (tail_add m r) n m end.",
  "Definition tail_mul n m := tail_addmul 0 n m.",
  "Local Abbreviation ten := (S (S (S (S (S (S (S (S (S (S O)))))))))).",
  "Fixpoint of_uint_acc (d:Decimal.uint)(acc:nat) := match d with | Decimal.Nil => acc | Decimal.D0 d => of_uint_acc d (tail_mul ten acc) | Decimal.D1 d => of_uint_acc d (S (tail_mul ten acc)) | Decimal.D2 d => of_uint_acc d (S (S (tail_mul ten acc))) | Decimal.D3 d => of_uint_acc d (S (S (S (tail_mul ten acc)))) | Decimal.D4 d => of_uint_acc d (S (S (S (S (tail_mul ten acc))))) | Decimal.D5 d => of_uint_acc d (S (S (S (S (S (tail_mul ten acc)))))) | Decimal.D6 d => of_uint_acc d (S (S (S (S (S (S (tail_mul ten acc))))))) | Decimal.D7 d => of_uint_acc d (S (S (S (S (S (S (S (tail_mul ten acc)))))))) | Decimal.D8 d => of_uint_acc d (S (S (S (S (S (S (S (S (tail_mul ten acc))))))))) | Decimal.D9 d => of_uint_acc d (S (S (S (S (S (S (S (S (S (tail_mul ten acc)))))))))) end.",
  "Definition of_uint (d:Decimal.uint) := of_uint_acc d O.",
  "Local Abbreviation sixteen := (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S O)))))))))))))))).",
  "Fixpoint of_hex_uint_acc (d:Hexadecimal.uint)(acc:nat) := match d with | Hexadecimal.Nil => acc | Hexadecimal.D0 d => of_hex_uint_acc d (tail_mul sixteen acc) | Hexadecimal.D1 d => of_hex_uint_acc d (S (tail_mul sixteen acc)) | Hexadecimal.D2 d => of_hex_uint_acc d (S (S (tail_mul sixteen acc))) | Hexadecimal.D3 d => of_hex_uint_acc d (S (S (S (tail_mul sixteen acc)))) | Hexadecimal.D4 d => of_hex_uint_acc d (S (S (S (S (tail_mul sixteen acc))))) | Hexadecimal.D5 d => of_hex_uint_acc d (S (S (S (S (S (tail_mul sixteen acc)))))) | Hexadecimal.D6 d => of_hex_uint_acc d (S (S (S (S (S (S (tail_mul sixteen acc))))))) | Hexadecimal.D7 d => of_hex_uint_acc d (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))) | Hexadecimal.D8 d => of_hex_uint_acc d (S (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))) | Hexadecimal.D9 d => of_hex_uint_acc d (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))))) | Hexadecimal.Da d => of_hex_uint_acc d (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))))) | Hexadecimal.Db d => of_hex_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))))))) | Hexadecimal.Dc d => of_hex_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))))))) | Hexadecimal.Dd d => of_hex_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))))))))) | Hexadecimal.De d => of_hex_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc))))))))))))))) | Hexadecimal.Df d => of_hex_uint_acc d (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (tail_mul sixteen acc)))))))))))))))) end.",
  "Definition of_hex_uint (d:Hexadecimal.uint) := of_hex_uint_acc d O.",
  "Definition of_num_uint (d:Number.uint) := match d with | Number.UIntDecimal d => of_uint d | Number.UIntHexadecimal d => of_hex_uint d end.",
  "Fixpoint to_little_uint n acc := match n with | O => acc | S n => to_little_uint n (Decimal.Little.succ acc) end.",
  "Definition to_uint n := Decimal.rev (to_little_uint n Decimal.zero).",
  "Definition to_num_uint n := Number.UIntDecimal (to_uint n).",
  "Module Export NumberNotations.",
  "Number Notation nat of_num_uint to_num_uint (abstract after 5000) : nat_scope.",
  "End NumberNotations.",
  "End Nat.",
  // Prelude.v
  "Export Nat.NumberNotations.",
  // Peano.v
  "Open Scope nat_scope.",
  "Definition f_equal_nat := f_equal (A:=nat).",
  "#[global] Hint Resolve f_equal_nat: core.",
  "Abbreviation plus := Nat.add (only parsing).",
  "Infix \"+\" := Nat.add : nat_scope.",
  "Lemma plus_n_O : forall n:nat, n = n + 0.",
  "Proof.",
  "intro n; induction n; simpl; auto.",
  "Qed.",
  "#[global] Remove Hints eq_refl : core.",
  "#[global] Hint Resolve plus_n_O eq_refl: core.",
  "Lemma plus_n_Sm : forall n m:nat, S (n + m) = n + S m.",
  "Proof.",
  "intros n m; induction n; simpl; auto.",
  "Qed.",
  "#[global] Hint Resolve plus_n_Sm: core.",
  "Infix \"*\" := Nat.mul : nat_scope.",
  "Infix \"-\" := Nat.sub : nat_scope.",
  "Inductive le (n:nat) : nat -> Prop := | le_n : n <= n | le_S : forall m:nat, n <= m -> n <= S m where \"n <= m\" := (le n m) : nat_scope.",
  "Register le_n as num.nat.le_n.",
  "#[global] Hint Constructors le: core.",
  "Definition lt (n m:nat) := S n <= m.",
  "#[global] Hint Unfold lt: core.",
  "Infix \"<\" := lt : nat_scope.",
  "Definition ge (n m:nat) := m <= n.",
  "#[global] Hint Unfold ge: core.",
  "Infix \">=\" := ge : nat_scope.",
  // Tactics.v
  "Ltac easy := let rec use_hyp H := match type of H with | _ /\\ _ => exact H || destruct_hyp H | _ => try solve [inversion H] end with do_intro := let H := fresh in intro H; use_hyp H with destruct_hyp H := case H; clear H; do_intro; do_intro in let rec use_hyps := match goal with | H : _ /\\ _ |- _  => exact H || (destruct_hyp H; use_hyps) | H : _ |- _ => solve [inversion H] | _ => idtac end in let do_atom := solve [ trivial with eq_true | reflexivity | symmetry; trivial | contradiction ] in let rec do_ccl := try do_atom; repeat (do_intro; try do_atom); solve [ split; do_ccl ] in solve [ do_atom | use_hyps; do_ccl ] || fail \"Cannot solve this goal\".",
  "Tactic Notation \"now\" tactic(t) := t; easy.",
  // ssrmatching/ssrmatching.v
  "Declare ML Module \"rocq-runtime.plugins.ssrmatching\".",
  "Module SsrMatchingSyntax.",
  "Reserved Notation \"( a 'in' b )\"        (at level 0).",
  "Reserved Notation \"( a 'as' b )\"        (at level 0).",
  "Reserved Notation \"( a 'in' b 'in' c )\" (at level 0).",
  "Reserved Notation \"( a 'as' b 'in' c )\" (at level 0).",
  "Declare Scope ssrpatternscope.",
  "Delimit Scope ssrpatternscope with pattern.",
  "Notation \"( X 'in' t )\" := (_ : fun X => t) (only parsing) : ssrpatternscope.",
  "Abbreviation RHS := (X in _ = X)%pattern.",
  "Abbreviation LHS := (X in X = _)%pattern.",
  "End SsrMatchingSyntax.",
  "Export SsrMatchingSyntax.",
  "Tactic Notation \"ssrpattern\" ssrpatternarg(p) := ssrpattern p .",
  // ssr/ssrclasses.v
  "Section Defs.",
  "Context {A : Type}.",
  "Class Reflexive (R : A -> A -> Prop) := reflexivity : forall x : A, R x x.",
  "End Defs.",
  "Register Reflexive as plugins.ssreflect.reflexive_type.",
  "Register reflexivity as plugins.ssreflect.reflexive_proof.",
  "#[global] Instance eq_Reflexive {A : Type} : Reflexive (@eq A) := @eq_refl A.",
  "#[global] Instance iff_Reflexive : Reflexive iff := iff_refl.",
  // ssr/ssrunder.v
  "Module Type UNDER_REL.",
  "Parameter Under_rel : forall (A : Type) (eqA : A -> A -> Prop), A -> A -> Prop.",
  "Parameter Under_rel_from_rel : forall (A : Type) (eqA : A -> A -> Prop) (x y : A), @Under_rel A eqA x y -> eqA x y.",
  "Parameter Under_relE : forall (A : Type) (eqA : A -> A -> Prop), @Under_rel A eqA = eqA.",
  "Parameter Over_rel : forall (A : Type) (eqA : A -> A -> Prop), A -> A -> Prop.",
  "Parameter over_rel : forall (A : Type) (eqA : A -> A -> Prop) (x y : A), @Under_rel A eqA x y = @Over_rel A eqA x y.",
  "Parameter over_rel_done : forall (A : Type) (eqA : A -> A -> Prop) (EeqA : Reflexive eqA) (x : A), @Over_rel A eqA x x.",
  "Parameter under_rel_done : forall (A : Type) (eqA : A -> A -> Prop) (EeqA : Reflexive eqA) (x : A), @Under_rel A eqA x x.",
  "Notation \"''Under[' x ]\" := (@Under_rel _ _ x _) (at level 0, format \"''Under['  x  ]\", only printing).",
  "End UNDER_REL.",
  "Module Export Under_rel : UNDER_REL.",
  "Definition Under_rel (A : Type) (eqA : A -> A -> Prop) := eqA.",
  "Lemma Under_rel_from_rel : forall (A : Type) (eqA : A -> A -> Prop) (x y : A), @Under_rel A eqA x y -> eqA x y.",
  "Proof.",
  "now trivial.",
  "Qed.",
  "Lemma Under_relE (A : Type) (eqA : A -> A -> Prop) : @Under_rel A eqA = eqA.",
  "Proof.",
  "now trivial.",
  "Qed.",
  "Definition Over_rel := Under_rel.",
  "Lemma over_rel : forall (A : Type) (eqA : A -> A -> Prop) (x y : A), @Under_rel A eqA x y = @Over_rel A eqA x y.",
  "Proof.",
  "now trivial.",
  "Qed.",
  "Lemma over_rel_done : forall (A : Type) (eqA : A -> A -> Prop) (EeqA : Reflexive eqA) (x : A), @Over_rel A eqA x x.",
  "Proof.",
  "now unfold Over_rel.",
  "Qed.",
  "Lemma under_rel_done : forall (A : Type) (eqA : A -> A -> Prop) (EeqA : Reflexive eqA) (x : A), @Under_rel A eqA x x.",
  "Proof.",
  "now trivial.",
  "Qed.",
  "End Under_rel.",
  // ssr/ssreflect_rw.v
  "Declare ML Module \"rocq-runtime.plugins.ssreflect\".",
  "Set Implicit Arguments.",
  "Unset Strict Implicit.",
  "Unset Printing Implicit Defensive.",
  "Module SsrSyntax.",
  "Reserved Notation \"(******* // /= //= *******)\".",
  "Reserved Notation \"<hidden n >\" (at level 0, n at level 0, only printing, format \"<hidden  n >\").",
  "#[warning=\"-postfix-notation-not-level-1\"] Reserved Notation \"T (* n *)\" (at level 200, only printing, format \"T  (* n *)\").",
  "End SsrSyntax.",
  "Export SsrMatchingSyntax.",
  "Export SsrSyntax.",
  "Reserved Notation \"[ 'the' sT 'of' v 'by' f ]\" (at level 0, format \"[ 'the'  sT  'of'  v  'by'  f ]\").",
  "Reserved Notation \"[ 'the' sT 'of' v ]\" (at level 0, format \"[ 'the'  sT  'of'  v ]\").",
  "Reserved Notation \"{ 'type' 'of' c 'for' s }\" (at level 0, format \"{ 'type'  'of'  c  'for'  s }\").",
  "Reserved Notation \"[ 'unlockable' 'of' C ]\" (at level 0, format \"[ 'unlockable'  'of'  C ]\").",
  "Reserved Notation \"=^~ r\" (at level 100, format \"=^~  r\").",
  "Reserved Notation \"[ 'unlockable' 'fun' C ]\" (at level 0, format \"[ 'unlockable'  'fun'  C ]\").",
  "Reserved Notation \"[ 'elaborate' x ]\" (at level 0).",
  "Declare Scope ssripat_scope.",
  "Delimit Scope ssripat_scope with ssripat.",
  "Declare Scope form_scope.",
  "Delimit Scope form_scope with FORM.",
  "Open Scope form_scope.",
  "Definition abstract_lock := unit.",
  "Definition abstract_key := tt.",
  "Definition abstract (statement : Type) (id : nat) (lock : abstract_lock) := let: tt := lock in statement.",
  "Declare Scope ssr_scope.",
  "Notation \"<hidden n >\" := (abstract _ n _) (only printing) : ssr_scope.",
  "Notation \"T (* n *)\" := (abstract T n abstract_key) (only printing) : ssr_scope.",
  "Open Scope ssr_scope.",
  "Register abstract_lock as plugins.ssreflect.abstract_lock.",
  "Register abstract_key as plugins.ssreflect.abstract_key.",
  "Register abstract as plugins.ssreflect.abstract.",
  "Inductive external_view : Type := tactic_view of Type.",
  "Module TheCanonical.",
  "Variant put vT sT (v1 v2 : vT) (s : sT) : Prop := Put.",
  "Definition get vT sT v s (p : @put vT sT v v s) := let: Put _ _ _ := p in s.",
  "Definition get_by vT sT & sT -> vT := @get vT sT.",
  "End TheCanonical.",
  "Import TheCanonical.",
  "Local Arguments get_by _%_type_scope _%_type_scope _ _ _ _.",
  "Notation \"[ 'the' sT 'of' v 'by' f ]\" := (@get_by _ sT f _ _ ((fun v' (s : sT) => Put v' (f s) s) v _)) (only parsing) : form_scope.",
  "Notation \"[ 'the' sT 'of' v ]\" := (get ((fun s : sT => Put v s s) _)) (only parsing) : form_scope.",
  "Notation \"[ 'the' sT 'of' v 'by' f ]\" := (@get_by _ sT f v _ _) (only printing) : form_scope.",
  "Notation \"[ 'the' sT 'of' v ]\" := (@get _ sT v _ _) (only printing) : form_scope.",
  "Definition argumentType T P & forall x : T, P x := T.",
  "Definition dependentReturnType T P & forall x : T, P x := P.",
  "Definition returnType aT rT & aT -> rT := rT.",
  "Notation \"{ 'type' 'of' c 'for' s }\" := (dependentReturnType c s) : type_scope.",
  "Variant phantom T (p : T) : Prop := Phantom.",
  "Arguments phantom : clear implicits.",
  "Arguments Phantom : clear implicits.",
  "Variant phant (p : Type) : Prop := Phant.",
  "Definition protect_term (A : Type) (x : A) : A := x.",
  "Register protect_term as plugins.ssreflect.protect_term.",
  "Abbreviation unkeyed x := (let flex := x in flex) (only parsing).",
  "Definition ssr_converse R (r : R) := (Logic.I, r).",
  "Notation \"=^~ r\" := (ssr_converse r) : form_scope.",
  "Abbreviation nosimpl t := (let: tt := tt in t).",
  "Lemma master_key : unit.",
  "Proof.",
  "exact tt.",
  "Qed.",
  "Definition locked A := let: tt := master_key in fun x : A => x.",
  "Register master_key as plugins.ssreflect.master_key.",
  "Register locked as plugins.ssreflect.locked.",
  "Lemma lock A x : x = locked x :> A.",
  "Proof.",
  "unlock; reflexivity.",
  "Qed.",
  "Ltac done := trivial; hnf; intros; solve [ do ![solve [trivial | simple refine (@sym_equal _ _ _ _); trivial] | discriminate | contradiction | split] | match goal with H : ~ _ |- _ => solve [case H; trivial] end ].",
  "Ltac ssrdone0 := trivial; hnf; intros; solve [ do ![solve [trivial | apply: sym_equal; trivial] | discriminate | contradiction ] | match goal with H : ~ _ |- _ => solve [case H; trivial] end ].",
  "#[universes(template)] Structure unlockable T v := Unlockable {unlocked : T; _ : unlocked = v}.",
  "Lemma unlock T x C : @unlocked T x C = x.",
  "Proof.",
  "by case: C.",
  "Qed.",
  "Notation \"[ 'unlockable' 'of' C ]\" := (@Unlockable _ _ C (unlock _)) : form_scope.",
  "Notation \"[ 'unlockable' 'fun' C ]\" := (@Unlockable _ (fun _ => _) C (unlock _)) : form_scope.",
  "Definition locked_with k := let: tt := k in fun T x => x : T.",
  "Lemma locked_withE T k x : unkeyed (locked_with k x) = x :> T.",
  "Proof.",
  "by case: k.",
  "Qed.",
  "Canonical locked_with_unlockable T k x := @Unlockable T x (locked_with k x) (locked_withE k x).",
  "Lemma unlock_with T k x : unlocked (locked_with_unlockable k x) = x :> T.",
  "Proof.",
  "exact: unlock.",
  "Qed.",
  "Notation \"[ 'elaborate' x ]\" := (ltac:(refine x)) (only parsing).",
  "Lemma ssr_have (Plemma : Prop) (Pgoal : Prop) (step : Plemma) (rest : Plemma -> Pgoal) : Pgoal.",
  "Proof.",
  "exact: rest step.",
  "Qed.",
  "Register ssr_have as plugins.ssreflect.ssr_have.",
  "Polymorphic Lemma ssr_have_upoly@{s1 s2;u1 u2} (Plemma : Univ@{s1;u1}) (Pgoal : Univ@{s2;u2}) (step : Plemma) (rest : Plemma -> Pgoal) : Pgoal.",
  "Proof.",
  "exact: rest step.",
  "Qed.",
  "Register ssr_have_upoly as plugins.ssreflect.ssr_have_upoly.",
  "Fixpoint nary_congruence_statement (n : nat) : (forall B, (B -> B -> Prop) -> Prop) -> Prop := match n with | O => fun k => forall B, k B (fun x1 x2 : B => x1 = x2) | S n' => let k' A B e (f1 f2 : A -> B) := forall x1 x2, x1 = x2 -> (e (f1 x1) (f2 x2) : Prop) in fun k => forall A, nary_congruence_statement n' (fun B e => k _ (k' A B e)) end.",
  "Lemma nary_congruence n (k := fun B e => forall y : B, (e y y : Prop)) : nary_congruence_statement n k.",
  "Proof.",
  "have: k _ _ := _; rw {1}/k.",
  "elim: n k => [|n IHn] k k_P /= A; first exact: k_P.",
  "by apply: IHn => B e He; apply: k_P => f x1 x2 <-.",
  "Qed.",
  "Lemma ssr_congr_arrow Plemma Pgoal : Plemma = Pgoal -> Plemma -> Pgoal.",
  "Proof.",
  "by move->.",
  "Qed.",
  "Arguments ssr_congr_arrow : clear implicits.",
  "Register nary_congruence as plugins.ssreflect.nary_congruence.",
  "Register ssr_congr_arrow as plugins.ssreflect.ssr_congr_arrow.",
  "Section ApplyIff.",
  "Variables P Q : Prop.",
  "Hypothesis eqPQ : P <-> Q.",
  "Lemma iffLR : P -> Q.",
  "Proof.",
  "by case: eqPQ.",
  "Qed.",
  "Lemma iffRL : Q -> P.",
  "Proof.",
  "by case: eqPQ.",
  "Qed.",
  "Lemma iffLRn : ~P -> ~Q.",
  "Proof.",
  "by move=> nP tQ; case: nP; case: eqPQ tQ.",
  "Qed.",
  "Lemma iffRLn : ~Q -> ~P.",
  "Proof.",
  "by move=> nQ tP; case: nQ; case: eqPQ tP.",
  "Qed.",
  "End ApplyIff.",
  "Hint View for move/ iffLRn|2 iffRLn|2 iffLR|2 iffRL|2.",
  "Hint View for apply/ iffRLn|2 iffLRn|2 iffRL|2 iffLR|2.",
  "Lemma abstract_context T (P : T -> Type) x : (forall Q, Q = P -> Q x) -> P x.",
  "Proof.",
  "by move=> /(_ P); apply.",
  "Qed.",
  "#[global] Hint Extern 0 (@Under_rel.Over_rel _ _ _ _) => solve [ apply: Under_rel.over_rel_done ] : core.",
  "#[global] Hint Resolve Under_rel.over_rel_done : core.",
  "Register Under_rel.Under_rel as plugins.ssreflect.Under_rel.",
  "Register Under_rel.Under_rel_from_rel as plugins.ssreflect.Under_rel_from_rel.",
  "Definition over := over_rel.",
  "Ltac over := by [ apply: Under_rel.under_rel_done | rw over ].",
  "Definition UnderE := Under_relE.",
  "Module NonPropType.",
  "Structure call_of (condition : unit) (result : bool) := Call {callee : Type}.",
  "Definition maybeProp (T : Type) := tt.",
  "Definition call T := Call (maybeProp T) false T.",
  "Structure test_of (result : bool) := Test {condition :> unit}.",
  "Definition test_Prop (P : Prop) := Test true (maybeProp P).",
  "Definition test_negative := Test false tt.",
  "Structure type := Check {result : bool; test : test_of result; frame : call_of test result}.",
  "Definition check result test frame := @Check result test frame.",
  "Module Exports.",
  "Canonical call.",
  "Canonical test_Prop.",
  "Canonical test_negative.",
  "Canonical check.",
  "Abbreviation nonPropType := type.",
  "Coercion callee : call_of >-> Sortclass.",
  "Coercion frame : type >-> call_of.",
  "Abbreviation notProp T := (@check false test_negative (call T)).",
  "End Exports.",
  "End NonPropType.",
  "Export NonPropType.Exports.",
  "Module Export ipat.",
  "Notation \"'[' 'apply' ']'\" := (ltac:(let f := fresh \"_top_\" in move=> f {}/f)) (at level 0, only parsing) : ssripat_scope.",
  "Notation \"'[' 'swap' ']'\" := (ltac:(move; let x := lazymatch goal with | |- forall (x : _), _ => fresh x | |- let x := _ in _ => fresh x | _ => fresh \"_top_\" end in intro x; move; let y := lazymatch goal with | |- forall (y : _), _ => fresh y | |- let y := _ in _ => fresh y | _ => fresh \"_top_\" end in intro y; revert x; revert y)) (at level 0, only parsing) : ssripat_scope.",
  "Notation \"'[' 'dup' ']'\" := (ltac:(move; lazymatch goal with | |- forall (x : _), _ => let x := fresh x in intro x; let copy := fresh x in have copy := x; revert x; revert copy | |- let x := _ in _ => let x := fresh x in intro x; let copy := fresh x in pose copy := x; do [unfold x in (value of copy)]; revert x; revert copy | |- _ => let x := fresh \"_top_\" in move=> x; let copy := fresh \"_top\" in have copy := x; revert x; revert copy end)) (at level 0, only parsing) : ssripat_scope.",
  "Notation \"'[' '1' '!' rules ']'\" := (ltac:(rw rules)) (at level 0, rules at level 200, only parsing) : ssripat_scope.",
  "Notation \"'[' '!' rules ']'\" := (ltac:(rw !rules)) (at level 0, rules at level 200, only parsing) : ssripat_scope.",
  "End ipat.",
  "Class vm_compute_eq {T : Type} (x y : T) := vm_compute : x = y.",
  "#[global] Hint Extern 0 (@vm_compute_eq _ _ _) => vm_compute; reflexivity : typeclass_instances.",
  // (end of ssreflect_rw.v: its implicit-arguments options are local to it)
  "Unset Implicit Arguments.",
  "Set Strict Implicit.",
  "Set Printing Implicit Defensive.",
  // ssr/ssreflect.v
  "Declare ML Module \"rocq-runtime.plugins.ssreflect_rewrite\".",
  "Module SsrIsSyntax.",
  "Reserved Notation \"(******* x 'is' y 'isn't' *******)\".",
  "End SsrIsSyntax.",
  "Export SsrIsSyntax.",
  "#[export] Set SSRRewriteLoaded.",
  "Local Abbreviation RocqGenericIf c vT vF := (if c then vT else vF) (only parsing).",
  "Local Abbreviation RocqGenericDependentIf c x R vT vF := (if c as x return R then vT else vF) (only parsing).",
  "Reserved Notation \"'if' c 'then' vT 'else' vF\" (at level 10, c, vT, vF at level 200).",
  "Reserved Notation \"'if' c 'return' R 'then' vT 'else' vF\" (at level 10, c, R, vT, vF at level 200).",
  "Reserved Notation \"'if' c 'as' x 'return' R 'then' vT 'else' vF\" (at level 10, c, R, vT, vF at level 200, x name).",
  "Declare Scope general_if_scope.",
  "Delimit Scope general_if_scope with GEN_IF.",
  "Notation \"'if' c 'then' vT 'else' vF\" := (RocqGenericIf c vT vF) (only parsing) : general_if_scope.",
  "Notation \"'if' c 'return' R 'then' vT 'else' vF\" := (RocqGenericDependentIf c c R vT vF) (only parsing) : general_if_scope.",
  "Notation \"'if' c 'as' x 'return' R 'then' vT 'else' vF\" := (RocqGenericDependentIf c x R vT vF) (only parsing) : general_if_scope.",
  "Declare Scope boolean_if_scope.",
  "Delimit Scope boolean_if_scope with BOOL_IF.",
  "Notation \"'if' c 'return' R 'then' vT 'else' vF\" := (if c is true as c in bool return R then vT else vF) : boolean_if_scope.",
  "Notation \"'if' c 'then' vT 'else' vF\" := (if c%bool is true as _ in bool return _ then vT else vF) : boolean_if_scope.",
  "Notation \"'if' c 'as' x 'return' R 'then' vT 'else' vF\" := (if c%bool is true as x in bool return R then vT else vF) : boolean_if_scope.",
  "Open Scope boolean_if_scope.",
]

///|
/// A new compilation unit Corelib.Init.Logic with the prelude, in Rocq's
/// test mode; [f] runs in it, then the grammar, the state and the test
/// mode are restored (tests share the process).
fn ssrrwe2e_with(f : (SsrRwE2e) -> Unit raise) -> Unit raise {
  // the number notation plugin, declared by the prelude, is linked
  ignore(@syntax.number_string_plugin_name)
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(["Corelib", "Init", "Logic"]))
  @vernac.OpaquesSummary::init()
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  let t : SsrRwE2e = { lst: @vernac.freeze_full_state(), offset: 0 }
  t.ok(ssrrwe2e_prelude)
  f(t)
}

///|
/// The expected messages are test-suite/output/warn_ssr_rewrite.out (the
/// quickfixes are not part of the messages).
test "ssrrewrite e2e: test-suite/output/warn_ssr_rewrite.v" {
  ssrrwe2e_with(t => {
    inspect(
      t.script([
        "Ltac foo H := rewrite H.",
        "Goal forall x, x = x + 1 -> x = x + 2.",
        "Proof.",
        "intros x H.",
        "foo H.",
        "rewrite H.",
        "Abort.",
      ]),
      content=(
        #|Ltac foo H := rewrite H. => Warning: |[14-21] The ssreflect 'rewrite' tactic has been renamed 'rw' (available from Rocq 9.3).
        #|[rewrite-rw,deprecated-since-9.3,deprecated,default]
        #|Info: |foo is defined
        #|rewrite H. => Warning: |[0-7] The ssreflect 'rewrite' tactic has been renamed 'rw' (available from Rocq 9.3).
        #|[rewrite-rw,deprecated-since-9.3,deprecated,default]
      ),
    )
  })
}

///|
/// [rewrite !rule] with a universe polymorphic constant. Upstream only checks
/// that the script compiles.
test "ssrrewrite e2e: test-suite/ssr/bang_rewrite.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Set Universe Polymorphism.",
        "Axiom mult@{i} : nat -> nat -> nat.",
        "Notation \"m * n\" := (mult m n).",
        "Axiom multA : forall a b c, (a * b) * c = a * (b * c).",
        "Lemma multAA a b c d : ((a * b) * c) * d = a * (b * (c * d)).",
        "Proof.",
        "by rewrite !multA.",
        "Qed.",
      ]),
      content=(
        #|Axiom mult@{i} : nat -> nat -> nat. => Info: |mult is declared
        #|Axiom multA : forall a b c, (a * b) * c = a * (b * c). => Info: |multA is declared
        #|Qed. => Info: |multAA is defined
      ),
    )
  })
}

///|
/// [rewrite /x] with [x] opaque: the error of [Tacred.unfoldn]
/// (pretyping/tacred.ml).
test "ssrrewrite e2e: test-suite/ssr/unfold_Opaque.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Definition x := 3.",
        "Opaque x.",
        "Goal x = 3.",
        "Fail rewrite /x.",
        "Admitted.",
      ]),
      content=(
        #|Definition x := 3. => Info: |x is defined
        #|Fail rewrite /x. => Warning: |[0-16] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #||[5-15] The command has indeed failed with message:
        #|x is opaque.
        #|Admitted. => Warning: |[0-9] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Info: |Unnamed_thm is declared
      ),
    )
  })
}

///|
/// [move E: (pattern)] and the generated equation. Upstream only checks that
/// the script compiles.
test "ssrrewrite e2e: test-suite/ssr/caseeqltac.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Goal (1 + 2 = 3).",
        "Proof.",
        "let E := fresh \"F\" in move E: (2 in LHS) => n.",
        "rewrite F.",
        "by [].",
        "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
/// [rewrite /def => -[x ->]]. Upstream only checks that the script compiles.
test "ssrrewrite e2e: test-suite/ssr/bug_15753_2.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Class FromPureT (φ : Type) := from_pureT : exists ψ : Prop, φ = ψ.",
        "Lemma into_forall_impl_pure φ : FromPureT φ -> φ -> True.",
        "Proof.",
        "rewrite /FromPureT => -[φ' ->].",
        "constructor.",
        "Qed.",
      ]),
      content=(
        #|Qed. => Info: |into_forall_impl_pure is defined
      ),
    )
  })
}

///|
/// First-order matching of rewrite rules; the outputs are those of [Show] and
/// [idtac], and the deprecation warning of the option [SsrMatching
/// LegacyFoUnif] (plugins/ssrmatching/ssrmatching.ml).
test "ssrrewrite e2e: test-suite/ssr/rew_FO.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Axiom R : Type.",
        "Axiom op : nat -> R -> R -> R.",
        "Axiom lemma : forall n x y z, op n (op n x y) z = z.",
        "Arguments op {_} _ _.",
        "Goal forall a b c : R, @op (0+1) (@op 1 a b) c = @op 2 (@op 2 a b) c.",
        "intros a b c.",
        "Show.",
        "rewrite lemma.",
        "Show.",
        "match goal with | |- c = _ => idtac \"ok\" end.",
        "Abort.",
        "Record foo := F { f : nat }.",
        "Definition c := F (1 + 2).",
        "Goal (forall x, 1 + (1 + x) = 5) -> 1 + f c = 1 + (1 + 7) .",
        "Show.",
        "move->.",
        "Show.",
        "match goal with |- 5 = 1 + (1 + 7) => idtac \"ok\" end.",
        "Abort.",
        "Goal (forall x, 1 + (1 + x) = 5) -> 1 + f c = 1 + (1 + 7) .",
        "Show.",
        "Set SsrMatching LegacyFoUnif.",
        "move->.",
        "Unset SsrMatching LegacyFoUnif.",
        "Show.",
        "match goal with |- 1 + f c = 5 => idtac \"ok\" end.",
        "Abort.",
        "Goal (forall x, 1 + (S x) = 5) -> 1 + f c = 1 + (1 + 7) .",
        "Show.",
        "move->.",
        "Show.",
        "match goal with |- 1 + f c = 1 + 5 => idtac \"ok\" end.",
        "Abort.",
      ]),
      content=(
        #|Axiom R : Type. => Info: |R is declared
        #|Axiom op : nat -> R -> R -> R. => Info: |op is declared
        #|Axiom lemma : forall n x y z, op n (op n x y) z = z. => Info: |lemma is declared
        #|intros a b c. => Warning: |[0-13] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Show. => |1 goal
        #|  
        #|  a, b, c : R
        #|  ============================
        #|  op (op a b) c = op (op a b) c
        #|Show. => |1 goal
        #|  
        #|  a, b, c : R
        #|  ============================
        #|  c = op (op a b) c
        #|match goal with | |- c = _ => idtac "ok" end. => Info: |ok
        #|Record foo := F { f : nat }. => Info: |foo is defined
        #|Info: |f is defined
        #|Definition c := F (1 + 2). => Info: |c is defined
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  (forall x : nat, 1 + (1 + x) = 5) -> 1 + f c = 1 + (1 + 7)
        #|move->. => Warning: |[0-7] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  5 = 1 + (1 + 7)
        #|match goal with |- 5 = 1 + (1 + 7) => idtac "ok" end. => Info: |ok
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  (forall x : nat, 1 + (1 + x) = 5) -> 1 + f c = 1 + (1 + 7)
        #|Set SsrMatching LegacyFoUnif. => Warning: |Option SsrMatching LegacyFoUnif is deprecated since 9.2.
        #|Use this flag only to port scripts from 9.1 to 9.2, do not leave it in final scripts.
        #|[deprecated-option-since-9.2,deprecated-since-9.2,deprecated-option,deprecated,default]
        #|move->. => Warning: |[0-7] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Unset SsrMatching LegacyFoUnif. => Warning: |Option SsrMatching LegacyFoUnif is deprecated since 9.2.
        #|Use this flag only to port scripts from 9.1 to 9.2, do not leave it in final scripts.
        #|[deprecated-option-since-9.2,deprecated-since-9.2,deprecated-option,deprecated,default]
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  1 + f c = 5
        #|match goal with |- 1 + f c = 5 => idtac "ok" end. => Info: |ok
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  (forall x : nat, 1 + S x = 5) -> 1 + f c = 1 + (1 + 7)
        #|move->. => Warning: |[0-7] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  1 + f c = 1 + 5
        #|match goal with |- 1 + f c = 1 + 5 => idtac "ok" end. => Info: |ok
      ),
    )
  })
}

///|
/// Tactics and notations as intro patterns, [do n!]; the warnings are those of
/// Metasyntax for the notations.
test "ssrrewrite e2e: test-suite/ssr/ipat_tac.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Ltac fancy := case; last first.",
        "Notation fancy := (ltac:( fancy )).",
        "Ltac replicate n := let what := fresh \"_replicate_\" in move=> what; do n! [ have := what ]; clear what.",
        "Notation replicate n := (ltac:( replicate n )).",
        "Lemma foo x (w : nat) (J : bool -> nat -> nat) : exists y, x=0+y.",
        "Proof.",
        "move: (w) => /ltac:(idtac) _.",
        "move: w => /(replicate 6) w1 w2 w3 w4 w5 w6.",
        "move: w1 => /J/fancy [w'||];last exact: false.",
        "move: w' => /J/fancy[w''||]; last exact: false.",
        "by exists x.",
        "by exists x.",
        "by exists x.",
        "Qed.",
        "Ltac unfld what := rewrite /what.",
        "Notation \"% n\" := (ltac:( unfld n )) (at level 1) : ssripat_scope.",
        "Notation \"% n\" := n : nat_scope.",
        "Open Scope nat_scope.",
        "Definition def := 4.",
        "Lemma test : True -> def = 4.",
        "Proof.",
        "move=> _ /(% def).",
        "match goal with |- 4 = 4 => reflexivity end.",
        "Qed.",
      ]),
      content=(
        #|Ltac fancy := case; last first. => Info: |fancy is defined
        #|Notation fancy := (ltac:( fancy )). => Warning: |[0-8] Use of "Notation" keyword for abbreviations is deprecated, use "Abbreviation"
        #|instead. [notation-for-abbreviation,deprecated-since-9.2,deprecated,default]
        #|Warning: |This notation contains Ltac expressions: it will not be used for printing.
        #|[non-reversible-notation,parsing,default]
        #|Ltac replicate n := let what := fresh "_replicate_" in move=> what; do n! [ have := what ]; clear what. => Info: |replicate is defined
        #|Notation replicate n := (ltac:( replicate n )). => Warning: |[0-8] Use of "Notation" keyword for abbreviations is deprecated, use "Abbreviation"
        #|instead. [notation-for-abbreviation,deprecated-since-9.2,deprecated,default]
        #|Warning: |This notation contains Ltac expressions: it will not be used for printing.
        #|[non-reversible-notation,parsing,default]
        #|Qed. => Info: |foo is defined
        #|Ltac unfld what := rewrite /what. => Info: |unfld is defined
        #|Notation "% n" := (ltac:( unfld n )) (at level 1) : ssripat_scope. => Warning: |This notation contains Ltac expressions: it will not be used for printing.
        #|[non-reversible-notation,parsing,default]
        #|Notation "% n" := n : nat_scope. => Warning: |This notation will not be used for printing as it is bound to a single
        #|variable. [notation-bound-to-variable,parsing,default]
        #|Definition def := 4. => Info: |def is defined
        #|Qed. => Info: |test is defined
      ),
    )
  })
}

///|
/// The [over] tactic and rewrite rule of ssreflect_rw.v; the errors are those
/// of [done] (no applicable tactic).
test "ssrrewrite e2e: test-suite/ssr/over.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Axiom daemon : False.",
        "Ltac myadmit := case: daemon.",
        "Lemma test_over_1_1 : False.",
        "intros.",
        "evar (I : Type); evar (R : Type); evar (x2 : I -> R).",
        "assert (H : forall i : nat, i + 2 * i - i = x2 i).",
        "intros i.",
        "unfold x2 in *; clear x2; unfold R in *; clear R; unfold I in *; clear I.",
        "apply Under_rel_from_rel.",
        "Fail done.",
        "over.",
        "myadmit.",
        "Qed.",
        "Lemma test_over_1_2 : False.",
        "intros.",
        "evar (I : Type); evar (R : Type); evar (x2 : I -> R).",
        "assert (H : forall i : nat, i + 2 * i - i = x2 i).",
        "intros i.",
        "unfold x2 in *; clear x2; unfold R in *; clear R; unfold I in *; clear I.",
        "apply Under_rel_from_rel.",
        "Fail done.",
        "by rewrite over.",
        "myadmit.",
        "Qed.",
        "Lemma test_over_2_1 : False.",
        "intros.",
        "evar (I : Type); evar (J : Type); evar (R : Type); evar (x2 : I -> J -> R).",
        "assert (H : forall i j, i + 2 * j - i = x2 i j).",
        "intros i j.",
        "unfold x2 in *; clear x2; unfold R in *; clear R; unfold J in *; clear J; unfold I in *; clear I.",
        "apply Under_rel_from_rel.",
        "Fail done.",
        "over.",
        "myadmit.",
        "Qed.",
        "Lemma test_over_2_2 : False.",
        "intros.",
        "evar (I : Type); evar (J : Type); evar (R : Type); evar (x2 : I -> J -> R).",
        "assert (H : forall i j : nat, i + 2 * j - i = x2 i j).",
        "intros i j.",
        "unfold x2 in *; clear x2; unfold R in *; clear R; unfold J in *; clear J; unfold I in *; clear I.",
        "apply Under_rel_from_rel.",
        "Fail done.",
        "rewrite over.",
        "done.",
        "myadmit.",
        "Qed.",
      ]),
      content=(
        #|Axiom daemon : False. => Info: |daemon is declared
        #|Ltac myadmit := case: daemon. => Info: |myadmit is defined
        #|intros. => Warning: |[0-7] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Fail done. => |[5-9] The command has indeed failed with message:
        #|No applicable tactic.
        #|Qed. => Info: |test_over_1_1 is defined
        #|intros. => Warning: |[0-7] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Fail done. => |[5-9] The command has indeed failed with message:
        #|No applicable tactic.
        #|Qed. => Info: |test_over_1_2 is defined
        #|intros. => Warning: |[0-7] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Fail done. => |[5-9] The command has indeed failed with message:
        #|No applicable tactic.
        #|Qed. => Info: |test_over_2_1 is defined
        #|intros. => Warning: |[0-7] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Fail done. => |[5-9] The command has indeed failed with message:
        #|No applicable tactic.
        #|Qed. => Info: |test_over_2_2 is defined
      ),
    )
  })
}

///|
/// An ill-typed rewrite rule: the error is the one of the interpretation of the
/// rule (Pretype_errors).
test "ssrrewrite e2e: test-suite/ssr/rewrtite_err_msg.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v [reflect] of Init/Datatypes.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
      "Set Implicit Arguments.",
      "Inductive reflect (P : Prop) : bool -> Set := | ReflectT : P -> reflect P true | ReflectF : ~ P -> reflect P false.",
      "Arguments ReflectT : clear implicits.",
      "Arguments ReflectF : clear implicits.",
      "Unset Implicit Arguments.",
    ])
    inspect(
      t.script([
        "Set Implicit Arguments.",
        "Unset Strict Implicit.",
        "Unset Printing Implicit Defensive.",
        "Axiom finGroupType : Type.",
        "Axiom group : finGroupType -> Type.",
        "Axiom abelian : forall gT : finGroupType, group gT -> Prop.",
        "Arguments abelian {_} _.",
        "Axiom carrier : finGroupType -> Type.",
        "Coercion carrier : finGroupType >-> Sortclass.",
        "Axiom mem : forall gT : finGroupType, gT -> group gT -> Prop.",
        "Arguments mem {_} _ _.",
        "Axiom mul : forall gT : finGroupType, gT -> gT -> gT.",
        "Arguments mul {_} _ _.",
        "Definition centralised gT (G : group gT) (x : gT) := forall y, mul x y = mul y x.",
        "Arguments centralised {gT} _.",
        "Axiom b : bool.",
        "Axiom centsP : forall (gT : finGroupType) (A B : group gT), reflect (forall a, mem a A -> centralised B a) b.",
        "Arguments centsP {_ _ _}.",
        "Lemma commute_abelian (gT : finGroupType) (G : group gT) (G_abelian : abelian G) (g g' : gT) (gG : mem g G) (g'G : mem g' G) : mul g g' = mul g' g.",
        "Proof.",
        "Fail rewrite (centsP _).",
        "Abort.",
      ]),
      content=(
        #|Axiom finGroupType : Type. => Info: |finGroupType is declared
        #|Axiom group : finGroupType -> Type. => Info: |group is declared
        #|Axiom abelian : forall gT : finGroupType, group gT -> Prop. => Info: |abelian is declared
        #|Axiom carrier : finGroupType -> Type. => Info: |carrier is declared
        #|Coercion carrier : finGroupType >-> Sortclass. => Info: |carrier is now a coercion
        #|Axiom mem : forall gT : finGroupType, gT -> group gT -> Prop. => Info: |mem is declared
        #|Axiom mul : forall gT : finGroupType, gT -> gT -> gT. => Info: |mul is declared
        #|Definition centralised gT (G : group gT) (x : gT) := forall y, mul x y = mul y x. => Info: |centralised is defined
        #|Axiom b : bool. => Info: |b is declared
        #|Axiom centsP : forall (gT : finGroupType) (A B : group gT), reflect (forall a, mem a A -> centralised B a) b. => Info: |centsP is declared
        #|Fail rewrite (centsP _). => |[14-22] The command has indeed failed with message:
        #|Illegal application (Non-functional construction): 
        #|The expression "centsP" of type
        #| "reflect (forall a : ?gT, mem a ?A -> centralised ?B a) b"
        #|cannot be applied to the term
        #| "?y" : "?T"
      ),
    )
  })
}

///|
/// Rewriting and views with type class resolution; the errors are a unification
/// error and the one of [clear] for the view subject.
test "ssrrewrite e2e: test-suite/ssr/tc.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Class foo (A : Type) : Type := mkFoo { val : A }.",
        "#[export] Instance foo_pair {A B} {f1 : foo A} {f2 : foo B} : foo (A * B) | 2 := {| val := (@val _ f1, @val _ f2) |}.",
        "#[export] Instance foo_nat : foo nat | 3 := {| val := 0 |}.",
        "Definition id {A} (x : A) := x.",
        "Axiom E : forall A {f : foo A} (a : A), id a = (@val _ f).",
        "Lemma test (x : nat) : id true = true -> id x = 0.",
        "Proof.",
        "Fail move=> _; reflexivity.",
        "Timeout 2 rewrite E => _; reflexivity.",
        "Qed.",
        "Definition P {A} (x : A) : Prop := x = x.",
        "Axiom V : forall A {f : foo A} (x:A), P x -> P (id x).",
        "Lemma test1 (x : nat) : P x -> P (id x).",
        "Proof.",
        "move=> px.",
        "Timeout 2 Fail move/V: px.",
        "Timeout 2 move/V : (px) => _.",
        "move/(V nat) : px => H; exact H.",
        "Qed.",
      ]),
      content=(
        #|Class foo (A : Type) : Type := mkFoo { val : A }. => Info: |foo is defined
        #|Info: |val is defined
        #|#[export] Instance foo_pair {A B} {f1 : foo A} {f2 : foo B} : foo (A * B) | 2 := {| val := (@val _ f1, @val _ f2) |}. => Info: |foo_pair is defined
        #|#[export] Instance foo_nat : foo nat | 3 := {| val := 0 |}. => Info: |foo_nat is defined
        #|Definition id {A} (x : A) := x. => Info: |id is defined
        #|Axiom E : forall A {f : foo A} (a : A), id a = (@val _ f). => Info: |E is declared
        #|Fail move=> _; reflexivity. => |[15-26] The command has indeed failed with message:
        #|In environment
        #|x : nat
        #|Unable to unify "0" with "id x".
        #|Qed. => Info: |test is defined
        #|Definition P {A} (x : A) : Prop := x = x. => Info: |P is defined
        #|Axiom V : forall A {f : foo A} (x:A), P x -> P (id x). => Info: |V is declared
        #|Timeout 2 Fail move/V: px. => |[15-25] The command has indeed failed with message:
        #|px is used in conclusion.
        #|Qed. => Info: |test1 is defined
      ),
    )
  })
}

///|
/// Rewrite rules with holes under binders. Upstream only checks that the script
/// compiles.
test "ssrrewrite e2e: test-suite/ssr/rw_rule_evar_under_binder.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v [id] of Init/Datatypes.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
      "Set Implicit Arguments.",
      "Definition ID := forall A:Type, A -> A.",
      "Definition id : ID := fun A x => x.",
      "Unset Implicit Arguments.",
    ])
    inspect(
      t.script([
        "Definition apply {A B : Type} (f : A -> B) (a : A) := f a.",
        "Lemma applyE {A B : Type} (f : A -> B) (a : A) : apply f a = f a.",
        "Proof.",
        "by [].",
        "Qed.",
        "Lemma rw_hole_under_binder : apply (fun y : nat => S y) 0 = 1.",
        "Proof.",
        "by rewrite (applyE (fun (y : id _) => _)).",
        "Qed.",
        "Lemma rw_multi_hole_under_binder : apply (fun y : nat => S y) 0 + apply (fun n : nat => n) 1 = 1 + 1.",
        "Proof.",
        "by rewrite !(applyE (fun (y : id _) => _), applyE).",
        "Qed.",
        "Set Universe Polymorphism.",
        "Definition papply@{u v} {A : Type@{u}} {B : Type@{v}} (f : A -> B) (a : A) := f a.",
        "Lemma papplyE@{u v} {A : Type@{u}} {B : Type@{v}} (f : A -> B) (a : A) : papply f a = f a.",
        "Proof.",
        "by [].",
        "Qed.",
        "Lemma rw_poly_hole_under_binder (A : Type) (a : A) (g : A -> A) : papply (fun y : A => g y) a = g a.",
        "Proof.",
        "by rewrite (papplyE (fun (y : id _) => _)).",
        "Qed.",
      ]),
      content=(
        #|Definition apply {A B : Type} (f : A -> B) (a : A) := f a. => Info: |apply is defined
        #|Qed. => Info: |applyE is defined
        #|Qed. => Info: |rw_hole_under_binder is defined
        #|Qed. => Info: |rw_multi_hole_under_binder is defined
        #|Definition papply@{u v} {A : Type@{u}} {B : Type@{v}} (f : A -> B) (a : A) := f a. => Info: |papply is defined
        #|Qed. => Info: |papplyE is defined
        #|Qed. => Info: |rw_poly_hole_under_binder is defined
      ),
    )
  })
}

///|
/// The [if _ isn't _] syntax of ssreflect.v. Upstream only checks that the
/// script compiles.
test "ssrrewrite e2e: test-suite/ssr/if_isnt.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
    ])
    inspect(
      t.script([
        "Definition unopt (x : option bool) := if x isn't Some x then false else x.",
        "Lemma test1 : unopt None = false /\\ unopt (Some false) = false /\\ unopt (Some true) = true.",
        "Proof.",
        "by auto.",
        "Qed.",
      ]),
      content=(
        #|Definition unopt (x : option bool) := if x isn't Some x then false else x. => Info: |unopt is defined
        #|Qed. => Info: |test1 is defined
      ),
    )
  })
}

///|
/// [wlog] and [wlog suff]. Upstream only checks that the script compiles.
test "ssrrewrite e2e: test-suite/ssr/wlog_suff.v" {
  ssrrwe2e_with(t => {
    // the deprecation warning of `rewrite` is tested by
    // test-suite/output/warn_ssr_rewrite.v [is_true] of Init/Datatypes.v, the
    // coercion [is_true], the opening of [bool_scope], the notation [~~] and
    // the lemma [orbC] of ssrbool.v, and [commutative] of ssrfun.v (with the
    // implicit-arguments options of these files)
    t.ok([
      "Set Warnings \"-rewrite-rw\".",
      "Definition is_true b := b = true.",
      "Coercion is_true : bool >-> Sortclass.",
      "Open Scope bool_scope.",
      "Reserved Notation \"~~ b\" (at level 35, right associativity).",
      "Notation \"~~ b\" := (negb b) : bool_scope.",
      "Set Implicit Arguments.",
      "Unset Strict Implicit.",
      "Unset Printing Implicit Defensive.",
      "Section OperationProperties.",
      "Variables S T R : Type.",
      "Section SopSisT.",
      "Implicit Type op :  S -> S -> T.",
      "Definition commutative op := forall x y, op x y = op y x.",
      "End SopSisT.",
      "End OperationProperties.",
      "Unset Implicit Arguments.",
      "Set Strict Implicit.",
      "Set Printing Implicit Defensive.",
      "Set Implicit Arguments.",
      "Unset Strict Implicit.",
      "Unset Printing Implicit Defensive.",
      "Lemma orbC : commutative orb.",
      "Proof.",
      "by do 2!case.",
      "Qed.",
      "Unset Implicit Arguments.",
      "Set Strict Implicit.",
      "Set Printing Implicit Defensive.",
    ])
    inspect(
      t.script([
        "Lemma test b : b || ~~b.",
        "wlog _ : b / b = true.",
        "case: b; [ by apply | by rewrite orbC ].",
        "wlog suff: b / b || ~~b.",
        "by case: b.",
        "by case: b.",
        "Qed.",
        "Lemma test2 b c (H : c = b) : b || ~~b.",
        "wlog _ : b {c H} / b = true.",
        "by case: b H.",
        "by case: b.",
        "Qed.",
      ]),
      content=(
        #|wlog _ : b / b = true. => Warning: |[0-22] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Qed. => Info: |test is defined
        #|wlog _ : b {c H} / b = true. => Warning: |[0-28] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Qed. => Info: |test2 is defined
      ),
    )
  })
}
