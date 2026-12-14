// End-to-end tests of the ssreflect plugin (with ssrmatching): scripts
// are parsed with the real grammar and run through [Vernacinterp.interp],
// in Rocq's test mode, after a prelude made of the beginning of Corelib's
// Init and of Corelib's ssrmatching.v, ssrclasses.v, ssrunder.v and
// ssreflect_rw.v (see [ssre2e_prelude]); the outputs are compared with what
// Rocq prints (the .out files of test-suite/output, and the messages of
// the scripts of test-suite/ssr, which upstream only checks to succeed or
// to fail: their expected messages come from the error strings of
// plugins/ssr*, plugins/ltac and the printers). The `rewrite` tactic of
// ssreflect (plugin ssreflect_rewrite, which links this package) is tested
// in src/plugins/ssrrewrite/ssrrewrite_e2e_test.mbt; here `rewrite` is the
// one of Ltac, as in a file that requires ssreflect_rw.v without
// ssreflect.v. The harness is the one of src/plugins/cc/cc_e2e_test.mbt.
// The compilation unit is named Corelib.Init.Logic, so that the [Logic.I]
// of ssreflect_rw.v resolves as in Corelib.
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message].

///|
/// The interpretation state of a test.
struct SsrE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn ssre2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn ssre2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("ssr e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn ssre2e_msg(e : Error, start : Int32) -> String {
  ssre2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn SsrE2e::exec(self : SsrE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + ssre2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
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
          self.lst = @vernac.interp(intern=ssre2e_no_intern, st=self.lst, cmd)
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
fn SsrE2e::run(self : SsrE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn SsrE2e::script(self : SsrE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + ssre2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn SsrE2e::ok(self : SsrE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + ssre2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests, one sentence per string (sentences split
/// over several lines upstream are joined, comments are dropped):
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
///   ssreflect_rw.v are local to these files).
let ssre2e_prelude : Array[String] = [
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
]

///|
/// A new compilation unit Corelib.Init.Logic with the prelude, in Rocq's
/// test mode; [f] runs in it, then the grammar, the state and the test
/// mode are restored (tests share the process).
fn ssre2e_with(f : (SsrE2e) -> Unit raise) -> Unit raise {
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
  let t : SsrE2e = { lst: @vernac.freeze_full_state(), offset: 0 }
  t.ok(ssre2e_prelude)
  f(t)
}

///|
/// The expected messages are test-suite/output/ssr_clear.out.
test "ssr e2e: test-suite/output/ssr_clear.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Example foo : True -> True.",
        "Proof.",
        "Fail move=> {NO_SUCH_NAME}.",
        "Abort.",
      ]),
      content=(
        #|Fail move=> {NO_SUCH_NAME}. => |[5-26] The command has indeed failed with message:
        #|No assumption is named NO_SUCH_NAME
      ),
    )
  })
}

///|
/// The expected messages are
/// test-suite/output/ssr_error_multiple_intro_after_case.out.
test "ssr e2e: test-suite/output/ssr_error_multiple_intro_after_case.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Goal forall p : nat * nat , True.",
        "Proof.",
        "Fail case => x x.",
        "Abort.",
      ]),
      content=(
        #|Fail case => x x. => |[5-16] The command has indeed failed with message:
        #|x already used
      ),
    )
  })
}

///|
/// The expected messages are test-suite/output/ssr_explain_match.out (without
/// the notation-overridden warnings of its [Require] of ssr_mini_mathcomp).
test "ssr e2e: test-suite/output/ssr_explain_match.v" {
  ssre2e_with(t => {
    // the definitions of ssrfun.v and ssr_mini_mathcomp.v used by the script,
    // verbatim, with the implicit-arguments options of these files (restored
    // afterwards), except the proofs of [addnC] and [addnA] (which use other
    // lemmas of ssr_mini_mathcomp in upstream)
    t.ok([
      "Set Implicit Arguments.",
      "Unset Strict Implicit.",
      "Unset Printing Implicit Defensive.",
      "Section OperationProperties.",
      "Variables S T R : Type.",
      "Section SopSisT.",
      "Implicit Type op :  S -> S -> T.",
      "Definition commutative op := forall x y, op x y = op y x.",
      "End SopSisT.",
      "Section SopSisS.",
      "Implicit Type op :  S -> S -> S.",
      "Definition associative op := forall x y z, op x (op y z) = op (op x y) z.",
      "End SopSisS.",
      "End OperationProperties.",
      "Definition addn_rec := plus.",
      "Notation \"m + n\" := (addn_rec m n) : nat_rec_scope.",
      "Definition addn := nosimpl addn_rec.",
      "Notation \"m + n\" := (addn m n) : nat_scope.",
      "Lemma addnC : commutative addn.",
      "Proof. intros m n; unfold addn, addn_rec; simpl; induction m; simpl; [ apply plus_n_O | rewrite IHm; apply plus_n_Sm ]. Qed.",
      "Lemma addnA : associative addn.",
      "Proof. intros m n p; unfold addn, addn_rec; simpl; induction m; simpl; [ reflexivity | rewrite IHm; reflexivity ]. Qed.",
      "Unset Implicit Arguments.",
      "Set Strict Implicit.",
      "Set Printing Implicit Defensive.",
    ])
    inspect(
      t.script([
        "Definition addnAC := (addnA, addnC).",
        "Lemma test x y z : x + y + z = x + y.",
        "Proof.",
        "ssrinstancesoftpat (_ + _).",
        "ssrinstancesofruleL2R addnC.",
        "ssrinstancesofruleR2L addnA.",
        "ssrinstancesofruleR2L addnAC.",
        "Fail ssrinstancesoftpat (_ + _ in RHS).",
        "Admitted.",
      ]),
      content=(
        #|Definition addnAC := (addnA, addnC). => Info: |addnAC is defined
        #|ssrinstancesoftpat (_ + _). => Info: |BEGIN INSTANCES
        #|Info: |instance: (x + y + z) matches: (x + y + z)
        #|Info: |instance: (x + y) matches: (x + y)
        #|Info: |instance: (x + y) matches: (x + y)
        #|Info: |END INSTANCES
        #|ssrinstancesofruleL2R addnC. => Info: |BEGIN INSTANCES
        #|Info: |instance: (addnC (x + y) z) matches: (x + y + z)
        #|Info: |instance: (addnC x y) matches: (x + y)
        #|Info: |instance: (addnC x y) matches: (x + y)
        #|Info: |END INSTANCES
        #|ssrinstancesofruleR2L addnA. => Info: |BEGIN INSTANCES
        #|Info: |instance: (addnA x y z) matches: (x + y + z)
        #|Info: |END INSTANCES
        #|ssrinstancesofruleR2L addnAC. => Info: |BEGIN INSTANCES
        #|Info: |instance: (addnA x y z) matches: (x + y + z)
        #|Info: |instance: (addnC z (x + y)) matches: (x + y + z)
        #|Info: |instance: (addnC y x) matches: (x + y)
        #|Info: |instance: (addnC y x) matches: (x + y)
        #|Info: |END INSTANCES
        #|Fail ssrinstancesoftpat (_ + _ in RHS). => |[5-38] The command has indeed failed with message:
        #|Not supported
        #|Admitted. => Info: |test is declared
      ),
    )
  })
}

///|
/// The expected messages are test-suite/output/ssr_under.out.
test "ssr e2e: test-suite/output/ssr_under.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Axiom subnn : forall n : nat, n - n = 0.",
        "Parameter G : (nat -> nat) -> nat -> nat.",
        "Axiom eq_G : forall F1 F2 : nat -> nat, (forall n : nat, F1 n = F2 n) -> forall n : nat, G F1 n = G F2 n.",
        "Ltac show := match goal with [|-?g] => idtac g end.",
        "Lemma example_G (n : nat) : G (fun n => n - n) n >= 0.",
        "Proof.",
        "under eq_G => m do [show; rw subnn].",
        "show.",
        "Abort.",
        "Parameters (R Rbar : Set) (R0 : R) (Rbar0 : Rbar).",
        "Parameter Rbar_le : Rbar -> Rbar -> Prop.",
        "Parameter Lub_Rbar : (R -> Prop) -> Rbar.",
        "Parameter Lub_Rbar_eqset : forall E1 E2 : R -> Prop, (forall x : R, E1 x <-> E2 x) -> Lub_Rbar E1 = Lub_Rbar E2.",
        "Lemma test_Lub_Rbar (E : R -> Prop) : Rbar_le Rbar0 (Lub_Rbar (fun x => x = R0 \\/ E x)).",
        "Proof.",
        "under Lub_Rbar_eqset => r do show.",
        "show.",
        "Abort.",
      ]),
      content=(
        #|Axiom subnn : forall n : nat, n - n = 0. => Info: |subnn is declared
        #|Parameter G : (nat -> nat) -> nat -> nat. => Info: |G is declared
        #|Axiom eq_G : forall F1 F2 : nat -> nat, (forall n : nat, F1 n = F2 n) -> forall n : nat, G F1 n = G F2 n. => Info: |eq_G is declared
        #|Ltac show := match goal with [|-?g] => idtac g end. => Info: |show is defined
        #|under eq_G => m do [show; rw subnn]. => Info: |'Under[ m - m ]
        #|show. => Info: |(G (fun _ : nat => 0) n >= 0)
        #|Parameters (R Rbar : Set) (R0 : R) (Rbar0 : Rbar). => Info: |R is declared
        #|Info: |Rbar is declared
        #|Info: |R0 is declared
        #|Info: |Rbar0 is declared
        #|Parameter Rbar_le : Rbar -> Rbar -> Prop. => Info: |Rbar_le is declared
        #|Parameter Lub_Rbar : (R -> Prop) -> Rbar. => Info: |Lub_Rbar is declared
        #|Parameter Lub_Rbar_eqset : forall E1 E2 : R -> Prop, (forall x : R, E1 x <-> E2 x) -> Lub_Rbar E1 = Lub_Rbar E2. => Info: |Lub_Rbar_eqset is declared
        #|under Lub_Rbar_eqset => r do show. => Info: |'Under[ r = R0 \/ E r ]
        #|show. => Info: |(Rbar_le Rbar0 (Lub_Rbar (fun r : R => r = R0 \/ E r)))
      ),
    )
  })
}

///|
/// Clears and renamings in a case intro pattern. The warning is the one of
/// [Ssripats.intro_clear] (plugins/ssr/ssripats.ml).
test "ssr e2e: test-suite/ssr/delayed_clear_rename.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Example foo (t t1 t2 : True) : True /\\ True -> True -> True.",
        "Proof.",
        "move=>[{t1 t2 t} t1 t2] t.",
        "Abort.",
      ]),
      content=(
        #|move=>[{t1 t2 t} t1 t2] t. => Warning: |Duplicate clear of t1. Use {}t1 instead of {t1}t1
        #|[duplicate-clear,ssr,default]
      ),
    )
  })
}

///|
/// [{}/(view)]: the view is cleared. Upstream only checks that the script
/// compiles.
test "ssr e2e: test-suite/ssr/autoclean.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Lemma view_disappears A B (AB : A -> B) : A -> False.",
        "Proof.",
        "move=> {}/(AB).",
        "have := AB.",
        "Abort.",
      ]),
      content="",
    )
  })
}

///|
/// Views in the intro patterns of [case]. Upstream only checks that the script
/// compiles.
test "ssr e2e: test-suite/ssr/caseview.v" {
  ssre2e_with(t => {
    // [id] of Init/Datatypes.v
    t.ok([
      "Set Implicit Arguments.",
      "Definition ID := forall A:Type, A -> A.",
      "Definition id : ID := fun A x => x.",
      "Unset Implicit Arguments.",
    ])
    inspect(
      t.script([
        "Lemma test (A B : Prop) : A /\\ B -> True.",
        "Proof.",
        "by case=> _ /id _.",
        "Qed.",
      ]),
      content=(
        #|Qed. => Info: |test is defined
      ),
    )
  })
}

///|
/// Intro patterns [/=], [{A}], [?], [_], [{1}->], [*]. Upstream only checks
/// that the script compiles. The warning is the one of Vernacentries for proofs
/// without [Proof].
test "ssr e2e: test-suite/ssr/ipatalternation.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Lemma test1 : Prop -> Prop -> Prop -> Prop -> Prop -> True = False -> Prop -> True \\/ True.",
        "by move=> A /= /= /= B C {A} {B} ? _ {C} {1}-> *; right.",
        "Qed.",
      ]),
      content=(
        #|by move=> A /= /= /= B C {A} {B} ? _ {C} {1}-> *; right. => Warning: |[0-56] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Qed. => Info: |test1 is defined
      ),
    )
  })
}

///|
/// [{}H] (replace) intro patterns. Upstream only checks that the script
/// compiles.
test "ssr e2e: test-suite/ssr/ipat_replace.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Lemma test : True.",
        "Proof.",
        "have H : True.",
        "by [].",
        "have {}H : True.",
        "by apply: H.",
        "by apply: H.",
        "Qed.",
        "Lemma test2 (H : True) : False -> False -> False.",
        "Proof.",
        "move=> {}W.",
        "move=> {}H.",
        "by apply: H.",
        "Qed.",
      ]),
      content=(
        #|Qed. => Info: |test is defined
        #|Qed. => Info: |test2 is defined
      ),
    )
  })
}

///|
/// Intro patterns [+] and [>]. Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/ipat_fast_any.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Goal forall y x : nat, x = y -> x = x.",
        "Proof.",
        "move=> + > ->.",
        "match goal with |- forall y, y = y => by [] end.",
        "Qed.",
        "Goal forall y x : nat, le x y -> x = y.",
        "Proof.",
        "move=> > [|].",
        "by [].",
        "match goal with |- forall a, _ <= a -> _ = S a => admit end.",
        "Admitted.",
        "Goal forall y x : nat, le x y -> x = y.",
        "Proof.",
        "move=> y x.",
        "case E: x => >.",
        "admit.",
        "match goal with |- S _ <= y -> S _ = y => admit end.",
        "Admitted.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Admitted. => Info: |Unnamed_thm0 is declared
        #|Admitted. => Info: |Unnamed_thm1 is declared
      ),
    )
  })
}

///|
/// Intro patterns [>H]. Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/ipat_fastid.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Axiom odd : nat -> Prop.",
        "Lemma simple : forall x, 3 <= x -> forall y, odd (y+x) -> x = y -> True.",
        "Proof.",
        "move=> >x_ge_3 >xy_odd.",
        "lazymatch goal with | |- ?x = ?y -> True => done end.",
        "Qed.",
        "Lemma simple2 : forall x, 3 <= x -> forall y, odd (y+x) -> x = y -> True.",
        "Proof.",
        "move=> >; move=>x_ge_3; move=> >; move=>xy_odd.",
        "lazymatch goal with | |- ?x = ?y -> True => done end.",
        "Qed.",
        "Definition stuff x := 3 <= x -> forall y, odd (y+x) -> x = y -> True.",
        "Lemma harder : forall x, stuff x.",
        "Proof.",
        "move=> >x_ge_3 >xy_odd.",
        "lazymatch goal with | |- ?x = ?y -> True => done end.",
        "Qed.",
        "Lemma harder2 : forall x, stuff x.",
        "Proof.",
        "move=> >; move=>x_ge_3;move=> >; move=>xy_odd.",
        "lazymatch goal with | |- ?x = ?y -> True => done end.",
        "Qed.",
        "Lemma homotop : forall x : nat, forall e : x = x, e = e -> True.",
        "Proof.",
        "move=> >eq_ee.",
        "lazymatch goal with | |- True => done end.",
        "Qed.",
      ]),
      content=(
        #|Axiom odd : nat -> Prop. => Info: |odd is declared
        #|Qed. => Info: |simple is defined
        #|Qed. => Info: |simple2 is defined
        #|Definition stuff x := 3 <= x -> forall y, odd (y+x) -> x = y -> True. => Info: |stuff is defined
        #|Qed. => Info: |harder is defined
        #|Qed. => Info: |harder2 is defined
        #|Qed. => Info: |homotop is defined
      ),
    )
  })
}

///|
/// Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/intro_beta.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Axiom T : Type.",
        "Definition C (P : T -> Prop) := forall x, P x.",
        "Axiom P : T -> T -> Prop.",
        "Lemma foo : C (fun x => forall y, let z := x in P y x).",
        "move=> a b.",
        "match goal with |- (let y := _ in _) => idtac end.",
        "Admitted.",
      ]),
      content=(
        #|Axiom T : Type. => Info: |T is declared
        #|Definition C (P : T -> Prop) := forall x, P x. => Info: |C is defined
        #|Axiom P : T -> T -> Prop. => Info: |P is declared
        #|move=> a b. => Warning: |[0-11] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Admitted. => Info: |foo is declared
      ),
    )
  })
}

///|
/// [move H after H']. Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/move_after.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Goal True -> True -> True.",
        "move=> H1 H2.",
        "move H1 after H2.",
        "Admitted.",
      ]),
      content=(
        #|move=> H1 H2. => Warning: |[0-13] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Admitted. => Info: |Unnamed_thm is declared
      ),
    )
  })
}

///|
/// The [/[apply]] intro pattern of ssreflect_rw.v. Upstream only checks that
/// the script compiles.
test "ssr e2e: test-suite/ssr/ipat_apply.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Section Apply.",
        "Variable P : nat -> Prop.",
        "Lemma test_apply A B : forall (f : A -> B) (a : A), B.",
        "Proof.",
        "move=> /[apply] b.",
        "exact.",
        "Qed.",
        "End Apply.",
      ]),
      content=(
        #|Variable P : nat -> Prop. => Info: |P is declared
        #|Qed. => Info: |test_apply is defined
      ),
    )
  })
}

///|
/// The [/[swap]] intro pattern of ssreflect_rw.v. Upstream only checks that the
/// script compiles.
test "ssr e2e: test-suite/ssr/ipat_swap.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Section Swap.",
        "Definition P n := match n with 1 => true | _ => false end.",
        "Lemma test_swap1 : forall (n : nat) (b : bool), P n = b.",
        "Proof.",
        "move=> /[swap] b n; suff: P n = b by [].",
        "Abort.",
        "Lemma test_swap2 : let n := 1 in let b := true in False.",
        "Proof.",
        "move=> /[swap] b n; have : P n = b := eq_refl.",
        "Abort.",
        "Lemma test_swap_plus P Q R : P -> Q -> R -> False.",
        "Proof.",
        "move=> + /[swap].",
        "suff: P -> R -> Q -> False by [].",
        "Abort.",
        "Lemma test_swap_plus2 P : P -> let x := 0 in let y := 1 in False.",
        "Proof.",
        "move=> + /[swap].",
        "suff: P -> let y := 1 in let x := 0 in False by [].",
        "Abort.",
        "End Swap.",
      ]),
      content=(
        #|Definition P n := match n with 1 => true | _ => false end. => Info: |P is defined
      ),
    )
  })
}

///|
/// The [/[dup]] intro pattern of ssreflect_rw.v. Upstream only checks that the
/// script compiles.
test "ssr e2e: test-suite/ssr/ipat_dup.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Section Dup.",
        "Section withP.",
        "Variable P : nat -> Prop.",
        "Lemma test_dup1 : forall n : nat, P n.",
        "Proof.",
        "move=> /[dup] m n; suff: P n by [].",
        "Abort.",
        "Lemma test_dup2 : let n := 1 in False.",
        "Proof.",
        "move=> /[dup] m n; have : m = n := eq_refl.",
        "Abort.",
        "End withP.",
        "Lemma test_dup_plus P Q : P -> Q -> False.",
        "Proof.",
        "move=> + /[dup] q.",
        "suff: P -> Q -> False by [].",
        "Abort.",
        "Lemma test_dup_plus2 P : P -> let x := 0 in False.",
        "Proof.",
        "move=> + /[dup] y.",
        "suff: P -> let x := 0 in False by [].",
        "Abort.",
        "End Dup.",
      ]),
      content=(
        #|Variable P : nat -> Prop. => Info: |P is declared
      ),
    )
  })
}

///|
/// Intro patterns [[^ prefix]] and [[^~ suffix]]; the outputs are those of
/// [Check].
test "ssr e2e: test-suite/ssr/ipat_seed.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Section foo.",
        "Variable A : Type.",
        "Record bar (X : Type) := mk_bar { a : X * A; b : A; c := (a,7); _ : X; _ : X }.",
        "Inductive baz (X : Type) (Y : Type) : nat -> Type := | K1 x (e : 0=1) (f := 3) of x=x:>X : baz X Y O | K2 n of n=n & baz X nat 0 : baz X Y (n+1).",
        "Axiom Q : nat -> Prop.",
        "Axiom Qx : forall x, Q x.",
        "Axiom my_ind : forall P : nat -> Prop, P O -> (forall n m (w : P n /\\ P m), P (n+m)) -> forall w, P w.",
        "Lemma test x : bar nat -> baz nat nat x -> forall n : nat, Q n.",
        "Proof.",
        "move => [^~ _ccc ].",
        "Check (refl_equal _ : c_ccc = (a_ccc, 7)).",
        "move=> [^ xxx_ ].",
        "Check (refl_equal _ : xxx_f = 3).",
        "by [].",
        "Check (refl_equal _ : xxx_n = xxx_n).",
        "elim/my_ind => [^ wow_ ].",
        "exact: Qx 0.",
        "Check (wow_w : Q wow_n /\\ Q wow_m).",
        "exact: Qx (wow_n + wow_m).",
        "Qed.",
        "Arguments mk_bar A x y z w : rename.",
        "Arguments K1 A B a b c : rename.",
        "Lemma test2 x : bar nat -> baz nat nat x -> forall n : nat, Q n.",
        "Proof.",
        "move=> [^~ _ccc ].",
        "Check (refl_equal _ : c_ccc = (x_ccc, 7)).",
        "move=> [^ xxx_ ].",
        "Check (refl_equal _ : xxx_f = 3).",
        "by [].",
        "Check (refl_equal _ : xxx_n = xxx_n).",
        "Abort.",
        "End foo.",
      ]),
      content=(
        #|Variable A : Type. => Info: |A is declared
        #|Record bar (X : Type) := mk_bar { a : X * A; b : A; c := (a,7); _ : X; _ : X }. => Info: |bar is defined
        #|Info: |a is defined
        #|Info: |b is defined
        #|Info: |c is defined
        #|Inductive baz (X : Type) (Y : Type) : nat -> Type := | K1 x (e : 0=1) (f := 3) of x=x:>X : baz X Y O | K2 n of n=n & baz X nat 0 : baz X Y (n+1). => Info: |baz is defined
        #|Info: |baz_rect is defined
        #|Info: |baz_ind is defined
        #|Info: |baz_rec is defined
        #|Info: |baz_sind is defined
        #|Axiom Q : nat -> Prop. => Info: |Q is declared
        #|Axiom Qx : forall x, Q x. => Info: |Qx is declared
        #|Axiom my_ind : forall P : nat -> Prop, P O -> (forall n m (w : P n /\ P m), P (n+m)) -> forall w, P w. => Info: |my_ind is declared
        #|Check (refl_equal _ : c_ccc = (a_ccc, 7)). => |eq_refl : c_ccc = (a_ccc, 7)
        #|     : c_ccc = (a_ccc, 7)
        #|Check (refl_equal _ : xxx_f = 3). => |eq_refl : xxx_f = 3
        #|     : xxx_f = 3
        #|Check (refl_equal _ : xxx_n = xxx_n). => |eq_refl : xxx_n = xxx_n
        #|     : xxx_n = xxx_n
        #|Check (wow_w : Q wow_n /\ Q wow_m). => |wow_w : Q wow_n /\ Q wow_m
        #|     : Q wow_n /\ Q wow_m
        #|Qed. => Info: |test is defined
        #|Check (refl_equal _ : c_ccc = (x_ccc, 7)). => |eq_refl : c_ccc = (x_ccc, 7)
        #|     : c_ccc = (x_ccc, 7)
        #|Check (refl_equal _ : xxx_f = 3). => |eq_refl : xxx_f = 3
        #|     : xxx_f = 3
        #|Check (refl_equal _ : xxx_n = xxx_n). => |eq_refl : xxx_n = xxx_n
        #|     : xxx_n = xxx_n
      ),
    )
  })
}

///|
/// Intro patterns [=>>], [+], dispatch, tactics as views. Upstream only checks
/// that the script compiles.
test "ssr e2e: test-suite/ssr/misc_extended.v" {
  ssre2e_with(t => {
    // [app] of Init/Datatypes.v (with its implicit arguments and notation
    // scope)
    t.ok([
      "Set Implicit Arguments.",
      "Infix \"::\" := cons (at level 60, right associativity) : list_scope.",
      "Local Open Scope list_scope.",
      "Definition app (A : Type) : list A -> list A -> list A := fix app l m := match l with | nil => m | a :: l1 => a :: app l1 m end.",
      "Unset Implicit Arguments.",
      "Close Scope list_scope.",
    ])
    inspect(
      t.script([
        "Lemma test_elim_pattern_1 : forall A (l:list A), app l nil = l.",
        "Proof.",
        "intros A.",
        "elim/list_ind => [^~ 1 ].",
        "by [].",
        "match goal with |- app (cons a1 l1) nil = cons a1 l1 => idtac end.",
        "Abort.",
        "Lemma test_elim_pattern_2 : forall A (l:list A), app l nil = l.",
        "Proof.",
        "intros.",
        "elim: l => [^~ 1 ].",
        "by [].",
        "match goal with |- app (cons a1 l1) nil = cons a1 l1 => idtac end.",
        "Abort.",
        "Lemma test_elim_pattern_3 : forall A (l:list A), app l nil = l.",
        "Proof.",
        "intros.",
        "elim: l => [ | x l' IH ].",
        "by [].",
        "match goal with |- app (cons x l') nil = cons x l' => idtac end.",
        "Abort.",
        "Generalizable Variables A.",
        "Class Inhab (A:Type) : Type := { arbitrary : A }.",
        "Lemma test_intro_typeclass_1 : forall A `{Inhab A} (l1 l2:list A), l2 = nil -> app l1 l2 = l1.",
        "Proof.",
        "move =>> H.",
        "match goal with |- _ = _ => idtac end.",
        "Abort.",
        "Lemma test_intro_typeclass_2 : forall A `{Inhab A} (x:A), x = arbitrary -> x = arbitrary.",
        "Proof.",
        "move =>> H.",
        "match goal with |- _ = _ => idtac end.",
        "Abort.",
        "Lemma test_intro_temporary_1 : forall A (l1 l2:list A), l2 = nil -> app l1 l2 = l1.",
        "Proof.",
        "move => A + l2.",
        "match goal with |- forall l1, l2 = nil -> app l1 l2 = l1 => idtac end.",
        "Abort.",
        "Lemma test_intro_temporary_2 : forall A `{Inhab A} (l1 l2:list A), l2 = nil -> app l1 l2 = l1.",
        "Proof.",
        "move => > E.",
        "match goal with |- _ = _ => idtac end.",
        "Abort.",
        "Lemma test_dispatch : (forall x:nat, x= x )/\\ (forall y:nat, y = y).",
        "Proof.",
        "intros.",
        "split => [ a | b ].",
        "match goal with |- a = a => by [] end.",
        "match goal with |- b = b => by [] end.",
        "Abort.",
        "Lemma test_tactics_as_view_1 : forall A (l1:list A), app nil l1 = l1.",
        "Proof.",
        "move => /ltac:(simpl).",
        "Abort.",
        "Lemma test_tactics_as_view_2 : forall A, (forall (l1:list A), app nil l1 = l1) /\\ (app nil nil = @nil A).",
        "Proof.",
        "move => A.",
        "split => [| /ltac:(simpl)].",
        "Abort.",
        "Notation \"%%\" := (ltac:(simpl)) (only parsing) : ssripat_scope.",
        "Lemma test_tactics_as_view_3 : forall A, (forall (l1:list A), app nil l1 = l1) /\\ (app nil nil = @nil A).",
        "Proof.",
        "move => /ltac:(split) [ | /%% ].",
        "Abort.",
      ]),
      content=(
        #|Class Inhab (A:Type) : Type := { arbitrary : A }. => Info: |Inhab is defined
        #|Info: |arbitrary is defined
        #|Notation "%%" := (ltac:(simpl)) (only parsing) : ssripat_scope. => Info: |Setting notation at level 0.
      ),
    )
  })
}

///|
/// [=>>] with type class instances. Upstream only checks that the script
/// compiles.
test "ssr e2e: test-suite/ssr/misc_tc.v" {
  ssre2e_with(t => {
    // [app] of Init/Datatypes.v (with its implicit arguments and notation
    // scope)
    t.ok([
      "Set Implicit Arguments.",
      "Infix \"::\" := cons (at level 60, right associativity) : list_scope.",
      "Local Open Scope list_scope.",
      "Definition app (A : Type) : list A -> list A -> list A := fix app l m := match l with | nil => m | a :: l1 => a :: app l1 m end.",
      "Unset Implicit Arguments.",
      "Close Scope list_scope.",
    ])
    inspect(
      t.script([
        "Generalizable Variables A B.",
        "Class Inhab (A:Type) : Type := { arbitrary : A }.",
        "Lemma test_intro_typeclass_1 : forall A `{Inhab A} (x:A), x = arbitrary -> x = arbitrary.",
        "Proof.",
        "move =>> H.",
        "Abort.",
        "Lemma test_intro_typeclass_2 : forall A `{Inhab A} (l1 l2:list A), l2 = nil -> app l1 l2 = l1.",
        "Proof.",
        "move =>> H.",
        "Abort.",
        "Lemma test_intro_typeclass_3 : forall `{Inhab A, Inhab B} (x:A) (y:B), True -> x = x.",
        "Proof.",
        "move =>> y H.",
        "Abort.",
        "Class Foo `{Inhab A} : Type := { foo : A }.",
        "Lemma test_intro_typeclass_4 : forall `{Foo A}, True -> True.",
        "Proof.",
        "move =>> H.",
        "Abort.",
      ]),
      content=(
        #|Class Inhab (A:Type) : Type := { arbitrary : A }. => Info: |Inhab is defined
        #|Info: |arbitrary is defined
        #|Class Foo `{Inhab A} : Type := { foo : A }. => Info: |Foo is defined
        #|Info: |foo is defined
      ),
    )
  })
}

///|
/// A forward view needing a type class instance. Upstream only checks that the
/// script compiles.
test "ssr e2e: test-suite/ssr/tcfwd.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Axioms A B D : Type.",
        "Class C := {}.",
        "Axiom f : C -> A -> B.",
        "Axiom g : D -> C.",
        "Local Hint Extern 0 C => apply g;shelve : typeclass_instances.",
        "Lemma foo : A -> Type.",
        "Proof.",
        "move=> /f.",
        "intro;exact nat.",
        "Qed.",
      ]),
      content=(
        #|Axioms A B D : Type. => Info: |A is declared
        #|Info: |B is declared
        #|Info: |D is declared
        #|Class C := {}. => Info: |C is defined
        #|Axiom f : C -> A -> B. => Info: |f is declared
        #|Axiom g : D -> C. => Info: |g is declared
        #|Qed. => Info: |foo is defined
      ),
    )
  })
}

///|
/// [have suff], [suff have]. Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/havesuff.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Parameters P G : Prop.",
        "Lemma test1 : (P -> G) -> P -> G.",
        "Proof.",
        "move=> pg p.",
        "have suff {pg} H : P.",
        "match goal with |- P -> G => move=> _; exact: pg p | _ => fail end.",
        "match goal with H : P -> G |- G => exact: H p | _ => fail end.",
        "Qed.",
        "Lemma test2 : (P -> G) -> P -> G.",
        "Proof.",
        "move=> pg p.",
        "have suffices {pg} H : P.",
        "match goal with |- P -> G => move=> _; exact: pg p | _ => fail end.",
        "match goal with H : P -> G |- G => exact: H p | _ => fail end.",
        "Qed.",
        "Lemma test3 : (P -> G) -> P -> G.",
        "Proof.",
        "move=> pg p.",
        "suff have {pg} H : P.",
        "match goal with H : P |- G => exact: pg H | _ => fail end.",
        "match goal with |- (P -> G) -> G => move=> H; exact: H p | _ => fail end.",
        "Qed.",
        "Lemma test4 : (P -> G) -> P -> G.",
        "Proof.",
        "move=> pg p.",
        "suffices have {pg} H: P.",
        "match goal with H : P |- G => exact: pg H | _ => fail end.",
        "match goal with |- (P -> G) -> G => move=> H; exact: H p | _ => fail end.",
        "Qed.",
        "Lemma test7 : (P -> G) -> P -> G.",
        "Proof.",
        "move=> pg p.",
        "have suff {pg} H : P := pg.",
        "match goal with H : P -> G |- G => exact: H p | _ => fail end.",
        "Qed.",
        "Lemma test8 : (P -> G) -> P -> G.",
        "Proof.",
        "move=> pg p.",
        "have suff {pg} H := pg.",
        "match goal with H : P -> G |- G => exact: H p | _ => fail end.",
        "Qed.",
        "Goal forall x y : bool, x = y -> x = y.",
        "move=> x y E.",
        "by have {x E} -> : x = y by [].",
        "Qed.",
      ]),
      content=(
        #|Parameters P G : Prop. => Info: |P is declared
        #|Info: |G is declared
        #|Qed. => Info: |test1 is defined
        #|Qed. => Info: |test2 is defined
        #|Qed. => Info: |test3 is defined
        #|Qed. => Info: |test4 is defined
        #|Qed. => Info: |test7 is defined
        #|Qed. => Info: |test8 is defined
        #|move=> x y E. => Warning: |[0-13] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
/// [have [: ...]] (abstract variables); the error is the one of
/// [Ssrfwd.havetac] (plugins/ssr/ssrfwd.ml).
test "ssr e2e: test-suite/ssr/abstract_var2.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Set Implicit Arguments.",
        "Axiom P : nat -> nat -> Prop.",
        "Axiom tr : forall x y z, P x y -> P y z -> P x z.",
        "Lemma test a b c : P a c -> P a b.",
        "Proof.",
        "intro H.",
        "Fail have [: s1 s2] H1 : P a b := @tr _ _ _ s1 s2.",
        "have [: w s1 s2] H1 : P a b := @tr _ w _ s1 s2.",
        "Abort.",
      ]),
      content=(
        #|Axiom P : nat -> nat -> Prop. => Info: |P is declared
        #|Axiom tr : forall x y z, P x y -> P y z -> P x z. => Info: |tr is declared
        #|Fail have [: s1 s2] H1 : P a b := @tr _ _ _ s1 s2. => |[5-49] The command has indeed failed with message:
        #|Automatic generalization of unresolved implicit arguments together with
        #|abstract variables is not supported
      ),
    )
  })
}

///|
/// [have] and type classes, [Set SsrHave NoTCResolution]; the errors are
/// unification errors of [reflexivity].
test "ssr e2e: test-suite/ssr/have_TC.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Axiom daemon : False.",
        "Ltac myadmit := case: daemon.",
        "Class foo (T : Type) := { n : nat }.",
        "#[export] Instance five : foo nat := {| n := 5 |}.",
        "Definition bar T {f : foo T} m : Prop := @n _ f = m.",
        "Eval compute in (bar nat 7).",
        "Lemma a : True.",
        "set toto := bar _ 8.",
        "have titi : bar _ 5.",
        "reflexivity.",
        "have titi2 : bar _ 5 := .",
        "Fail reflexivity.",
        "by myadmit.",
        "have totoc (H : bar _ 5) : 3 = 3 := eq_refl.",
        "move/totoc: nat => _.",
        "exact I.",
        "Qed.",
        "Set SsrHave NoTCResolution.",
        "Lemma a' : True.",
        "set toto := bar _ 8.",
        "have titi : bar _ 5.",
        "Fail reflexivity.",
        "by myadmit.",
        "have titi2 : bar _ 5 := .",
        "Fail reflexivity.",
        "by myadmit.",
        "have totoc (H : bar _ 5) : 3 = 3 := eq_refl.",
        "move/totoc: nat => _.",
        "exact I.",
        "Qed.",
        "Unset SsrHave NoTCResolution.",
        "#[export] Instance test : foo bool.",
        "Proof.",
        "have : foo nat.",
        "Abort.",
      ]),
      content=(
        #|Axiom daemon : False. => Info: |daemon is declared
        #|Ltac myadmit := case: daemon. => Info: |myadmit is defined
        #|Class foo (T : Type) := { n : nat }. => Info: |foo is defined
        #|Info: |n is defined
        #|#[export] Instance five : foo nat := {| n := 5 |}. => Info: |five is defined
        #|Definition bar T {f : foo T} m : Prop := @n _ f = m. => Info: |bar is defined
        #|Eval compute in (bar nat 7). => |     = 5 = 7
        #|     : Prop
        #|set toto := bar _ 8. => Warning: |[0-20] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Fail reflexivity. => |[5-16] The command has indeed failed with message:
        #|In environment
        #|toto := bar nat 8 : Prop
        #|titi : bar nat 5
        #|T : Type
        #|f : foo T
        #|Unable to unify "5" with "n".
        #|Qed. => Info: |a is defined
        #|set toto := bar _ 8. => Warning: |[0-20] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Fail reflexivity. => |[5-16] The command has indeed failed with message:
        #|In environment
        #|toto := bar nat 8 : Prop
        #|T : Type
        #|f : foo T
        #|Unable to unify "5" with "n".
        #|Fail reflexivity. => |[5-16] The command has indeed failed with message:
        #|In environment
        #|toto := bar nat 8 : Prop
        #|titi : forall (T : Type) (f : foo T), bar T 5
        #|T : Type
        #|f : foo T
        #|Unable to unify "5" with "n".
        #|Qed. => Info: |a' is defined
      ),
    )
  })
}

///|
/// Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/bug_16720.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Class Trivial := trivial {}.",
        "#[local] Existing Instance trivial.",
        "Goal Trivial.",
        "Succeed assert True.",
        "have: True.",
        "Abort.",
      ]),
      content=(
        #|Class Trivial := trivial {}. => Info: |Trivial is defined
        #|Succeed assert True. => Warning: |[0-20] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|have: True. => Warning: |[0-11] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
      ),
    )
  })
}

///|
/// [elim/E: (t)] and [elim] without quantification. Upstream only checks that
/// the script compiles.
test "ssr e2e: test-suite/ssr/elim_noquant.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Axiom app : forall T, list T -> list T -> list T.",
        "Arguments app {_}.",
        "Infix \"++\" := app.",
        "Lemma test (aT rT : Type) (pmap : (aT -> option rT) -> list aT -> list rT) (perm_eq : list rT -> list rT -> Prop) (f : aT -> option rT) (g : rT -> aT) (s t : list aT) (E : forall T : list aT -> Type, (forall s1 s2 s3 : list aT, T (s1 ++ s2 ++ s3) -> T (s2 ++ s1 ++ s3)) -> T s -> T t) : perm_eq (pmap f s) (pmap f t).",
        "Proof.",
        "elim/E: (t).",
        "Admitted.",
        "Lemma test2 (a b : nat) : a = b -> b = 1.",
        "Proof.",
        "elim.",
        "match goal with |- a = 1 => idtac end.",
        "Admitted.",
      ]),
      content=(
        #|Axiom app : forall T, list T -> list T -> list T. => Info: |app is declared
        #|Admitted. => Info: |test is declared
        #|Admitted. => Info: |test2 is declared
      ),
    )
  })
}

///|
/// [case]/[elim] with an ill-typed motive: the errors are the type errors of
/// the motive (Pretype_errors / Himsg).
test "ssr e2e: test-suite/ssr/elim_illtyped_motive.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Inductive vec : nat -> Type := | vnil : vec 0 | vcons n : nat -> vec n -> vec (S n).",
        "Axiom P : forall n, vec n -> Prop.",
        "Goal forall n (v : vec n), P n v.",
        "Proof.",
        "move=> n v.",
        "Fail case: n.",
        "Fail elim: n.",
        "Fail case E: n.",
        "Fail elim E: n.",
        "case: n / v.",
        "Abort.",
        "Goal forall n (v : vec n), n = n -> P n v.",
        "Proof.",
        "move=> n v.",
        "case: {2}n.",
        "Abort.",
      ]),
      content=(
        #|Inductive vec : nat -> Type := | vnil : vec 0 | vcons n : nat -> vec n -> vec (S n). => Info: |vec is defined
        #|Info: |vec_rect is defined
        #|Info: |vec_ind is defined
        #|Info: |vec_rec is defined
        #|Info: |vec_sind is defined
        #|Axiom P : forall n, vec n -> Prop. => Info: |P is declared
        #|Fail case: n. => |[5-12] The command has indeed failed with message:
        #|Illegal application: 
        #|The term "P" of type "forall n : nat, vec n -> Prop"
        #|cannot be applied to the terms
        #| "n0" : "nat"
        #| "v" : "vec n"
        #|The 2nd term has type "vec n" which should be a subtype of 
        #|"vec n0".
        #|Fail elim: n. => |[5-12] The command has indeed failed with message:
        #|Illegal application: 
        #|The term "P" of type "forall n : nat, vec n -> Prop"
        #|cannot be applied to the terms
        #| "n0" : "nat"
        #| "v" : "vec n"
        #|The 2nd term has type "vec n" which should be a subtype of 
        #|"vec n0".
        #|Fail case E: n. => |[5-14] The command has indeed failed with message:
        #|Illegal application: 
        #|The term "P" of type "forall n : nat, vec n -> Prop"
        #|cannot be applied to the terms
        #| "n0" : "nat"
        #| "v" : "vec n"
        #|The 2nd term has type "vec n" which should be a subtype of 
        #|"vec n0".
        #|Fail elim E: n. => |[5-14] The command has indeed failed with message:
        #|Illegal application: 
        #|The term "P" of type "forall n : nat, vec n -> Prop"
        #|cannot be applied to the terms
        #| "n0" : "nat"
        #| "v" : "vec n"
        #|The 2nd term has type "vec n" which should be a subtype of 
        #|"vec n0".
      ),
    )
  })
}

///|
/// Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/bug_15770.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Axiom xget : forall {T} (P : T -> Prop), T.",
        "Variant xget_spec {T} (P : T -> Prop) : T -> Prop -> Type := | XGetSome x of P x : xget_spec P x True.",
        "Axiom xgetP : forall {T} (P : T -> Prop), xget_spec P (xget P) (P (xget P)).",
        "Lemma xgetPex {T} (P : T -> Prop) : P (xget P).",
        "Proof.",
        "case: xgetP.",
        "constructor.",
        "Qed.",
      ]),
      content=(
        #|Axiom xget : forall {T} (P : T -> Prop), T. => Info: |xget is declared
        #|Variant xget_spec {T} (P : T -> Prop) : T -> Prop -> Type := | XGetSome x of P x : xget_spec P x True. => Info: |xget_spec is defined
        #|Axiom xgetP : forall {T} (P : T -> Prop), xget_spec P (xget P) (P (xget P)). => Info: |xgetP is declared
        #|Qed. => Info: |xgetPex is defined
      ),
    )
  })
}

///|
/// Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/try_case.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Axiom T : Type.",
        "Axiom R : T -> T -> Type.",
        "Goal forall (a b : T) (Hab : R a b), True.",
        "Proof.",
        "intros.",
        "try (case: Hab).",
        "Abort.",
      ]),
      content=(
        #|Axiom T : Type. => Info: |T is declared
        #|Axiom R : T -> T -> Type. => Info: |R is declared
      ),
    )
  })
}

///|
/// [//=] on several goals; the error is the one of [progress].
test "ssr e2e: test-suite/ssr/simpl_done.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Inductive lit : Set := | LitP : lit | LitL : lit .",
        "Inductive val : Set := | Val : lit -> val.",
        "Definition tyref := fun (vl : list val) => match vl with | cons (Val LitL) (cons (Val LitP) _) => False | _ => False end.",
        "Goal exists vl1 : list val, cons (Val LitL) (cons (Val LitL) nil) = vl1 /\\ (tyref vl1) .",
        "Proof.",
        "eexists (cons _ (cons _ _)).",
        "split =>//=.",
        "Fail progress simpl.",
        "Abort.",
      ]),
      content=(
        #|Inductive lit : Set := | LitP : lit | LitL : lit . => Info: |lit is defined
        #|Info: |lit_rect is defined
        #|Info: |lit_ind is defined
        #|Info: |lit_rec is defined
        #|Info: |lit_sind is defined
        #|Inductive val : Set := | Val : lit -> val. => Info: |val is defined
        #|Info: |val_rect is defined
        #|Info: |val_ind is defined
        #|Info: |val_rec is defined
        #|Info: |val_sind is defined
        #|Definition tyref := fun (vl : list val) => match vl with | cons (Val LitL) (cons (Val LitP) _) => False | _ => False end. => Info: |tyref is defined
        #|Fail progress simpl. => |[0-20] The command has indeed failed with message:
        #|Failed to progress.
      ),
    )
  })
}

///|
/// Intro patterns after a tactic and [[ .. | .. ]] dispatch. Upstream only
/// checks that the script compiles.
test "ssr e2e: test-suite/ssr/typeof.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Ltac mycut x := let tx := type of x in cut tx.",
        "Lemma test : True.",
        "Proof.",
        "by mycut I=> [ x | ]; [ exact x | exact I ].",
        "Qed.",
      ]),
      content=(
        #|Ltac mycut x := let tx := type of x in cut tx. => Info: |mycut is defined
        #|Qed. => Info: |test is defined
      ),
    )
  })
}

///|
/// The [last n first] tactical. Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/first_n.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Lemma test : False -> (bool -> False -> True -> True) -> True.",
        "move=> F; let w := constr:(2) in apply; last w first.",
        "- by apply: F.",
        "- by apply: I.",
        "- by apply: true.",
        "Qed.",
      ]),
      content=(
        #|move=> F; let w := constr:(2) in apply; last w first. => Warning: |[0-53] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #|Qed. => Info: |test is defined
      ),
    )
  })
}

///|
/// The [ssrpattern] tactic of ssrmatching.v. Upstream only checks that the
/// script compiles.
test "ssr e2e: test-suite/ssr/ssrpattern.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Goal forall n, match n with 0 => 0 | _ => 0 end = 0.",
        "Proof.",
        "intro n.",
        "ssrpattern (match _ with 0 => _ | S n' => _ end).",
        "Abort.",
      ]),
      content="",
    )
  })
}

///|
/// [ssrpattern] with [X in _] patterns. Upstream only checks that the script
/// compiles.
test "ssr e2e: test-suite/ssr/pattern.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Tactic Notation \"at\" \"[\" ssrpatternarg(pat) \"]\" tactic(t) := let name := fresh in let def_name := fresh in ssrpattern pat; intro name; pose proof (refl_equal name) as def_name; unfold name at 1 in def_name; t def_name; [ rewrite <- def_name | idtac.. ]; clear name def_name.",
        "Lemma test (H : True -> True -> 3 = 7) : 28 = 3 * 4.",
        "Proof.",
        "at [ X in X * 4 ] ltac:(fun place => rewrite -> H in place).",
        "- reflexivity.",
        "- trivial.",
        "- trivial.",
        "Qed.",
      ]),
      content=(
        #|Qed. => Info: |test is defined
      ),
    )
  })
}

///|
/// [set] with universe polymorphism. Upstream only checks that the script
/// compiles.
test "ssr e2e: test-suite/ssr/set_polyuniv.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Set Default Proof Using \"Type\".",
        "Local Set Universe Polymorphism.",
        "Axiom foo : Type -> Prop.",
        "Lemma test : foo nat.",
        "Proof.",
        "set x := foo _.",
        "Abort.",
      ]),
      content=(
        #|Axiom foo : Type -> Prop. => Info: |foo is declared
      ),
    )
  })
}

///|
/// [case B: b] with a universe polymorphic equality. Upstream only checks that
/// the script compiles.
test "ssr e2e: test-suite/ssr/case_polyuniv.v" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Set Universe Polymorphism.",
        "Cumulative Variant paths {A} (x:A) : A -> Type := idpath : paths x x.",
        "Register paths as core.eq.type.",
        "Register idpath as core.eq.refl.",
        "Lemma case_test (b:bool) : paths b b.",
        "Proof.",
        "case B:b; reflexivity.",
        "Qed.",
      ]),
      content=(
        #|Cumulative Variant paths {A} (x:A) : A -> Type := idpath : paths x x. => Info: |paths is defined
        #|Qed. => Info: |case_test is defined
      ),
    )
  })
}

///|
/// [rw] with patterns and occurrences; the errors are those of [Ssrequality]
/// (plugins/ssr/ssrequality.ml) and of ssrmatching.
test "ssr e2e: test-suite/ssr/rewrite_typing.v" {
  ssre2e_with(t => {
    // [sig] of Init/Specif.v
    t.ok([
      "Set Implicit Arguments.",
      "#[universes(template)] Inductive sig (A:Type) (P:A -> Prop) : Type := exist : forall x:A, P x -> sig P.",
      "Register sig as core.sig.type.",
      "Register exist as core.sig.intro.",
      "Register sig_rect as core.sig.rect.",
      "Unset Implicit Arguments.",
    ])
    inspect(
      t.script([
        "Axiom f : nat -> nat.",
        "Axiom L : f 0 = 1.",
        "Goal (fun n : nat => f (fst (0, n))) = (fun _ => 1).",
        "Proof.",
        "Fail rw L.",
        "Fail rw [f _]L.",
        "Abort.",
        "Lemma closed_redex_from_pattern : (fun n : nat => f (fst (0, n)) + 0) = (fun _ => 1 + 0).",
        "Proof.",
        "rw [f _ as X in fun n => X + _]L.",
        "reflexivity.",
        "Qed.",
        "Axiom D : nat -> Prop.",
        "Axiom d : forall n, D n.",
        "Goal exist D (f 0) (d (f 0)) = exist D (f 0) (d (f 0)).",
        "Proof.",
        "Fail rw {1}L.",
        "rw L.",
        "reflexivity.",
        "Qed.",
        "Universes u v.",
        "Constraint u < v.",
        "Axiom X Y : Type@{u}.",
        "Axiom P : Type@{u} -> Prop.",
        "Axiom E : @eq Type@{v} X Y.",
        "Goal P X.",
        "Proof.",
        "Fail rw E.",
        "Abort.",
        "Lemma motive_universe_flex (E' : @eq Type X Y) : P Y -> P X.",
        "Proof.",
        "intros H.",
        "rw E'.",
        "exact H.",
        "Qed.",
        "Axiom Q : Type@{v} -> Prop.",
        "Lemma motive_universe_flex_up (E' : @eq Type X Y) : Q Y -> Q X.",
        "Proof.",
        "intros H.",
        "rw E'.",
        "exact H.",
        "Qed.",
      ]),
      content=(
        #|Axiom f : nat -> nat. => Info: |f is declared
        #|Axiom L : f 0 = 1. => Info: |L is declared
        #|Fail rw L. => |[5-9] The command has indeed failed with message:
        #|The rewrite redex mentions variables bound in the goal
        #|Fail rw [f _]L. => |[5-14] The command has indeed failed with message:
        #|partial term (f _) does not match any subterm of the goal
        #|Qed. => Info: |closed_redex_from_pattern is defined
        #|Axiom D : nat -> Prop. => Info: |D is declared
        #|Axiom d : forall n, D n. => Info: |d is declared
        #|Fail rw {1}L. => |[5-12] The command has indeed failed with message:
        #|Dependent type error in rewrite of (fun ‗pattern_value‗ : nat =>
        #|                                    exist D ‗pattern_value‗ (d (f 0)) =
        #|                                    exist D (f 0) (d (f 0)))
        #|Type error was: Illegal application: 
        #|The term "exist" of type
        #| "forall (A : Set) (P : A -> Prop) (x : A), P x -> sig P"
        #|cannot be applied to the terms
        #| "nat" : "Set"
        #| "D" : "nat -> Prop"
        #| "‗pattern_value‗" : "nat"
        #| "d (f 0)" : "D (f 0)"
        #|The 4th term has type "D (f 0)" which should be a subtype of
        #| "D ‗pattern_value‗".
        #|Qed. => Info: |Unnamed_thm is defined
        #|Axiom X Y : Type@{u}. => Info: |X is declared
        #|Info: |Y is declared
        #|Axiom P : Type@{u} -> Prop. => Info: |P is declared
        #|Axiom E : @eq Type@{v} X Y. => Info: |E is declared
        #|Fail rw E. => |[5-9] The command has indeed failed with message:
        #|Dependent type error in rewrite of (fun ‗pattern_value‗ : Type =>
        #|                                    P ‗pattern_value‗)
        #|Type error was: Illegal application: 
        #|The term "P" of type "Type -> Prop"
        #|cannot be applied to the term
        #| "‗pattern_value‗" : "Type"
        #|This term has type "Type@{v}" which should be a subtype of 
        #|"Type@{u}". (universe inconsistency: Cannot enforce v <= u because u < v)
        #|Qed. => Info: |motive_universe_flex is defined
        #|Axiom Q : Type@{v} -> Prop. => Info: |Q is declared
        #|Qed. => Info: |motive_universe_flex_up is defined
      ),
    )
  })
}

///|
/// The spurious-ssr-injection warning of [Ssripats] as an error.
test "ssr e2e: test-suite/ssr/noting_to_inject.v" {
  ssre2e_with(t => {
    // [is_true] of Init/Datatypes.v and its coercion of ssrbool.v
    t.ok([
      "Definition is_true b := b = true.",
      "Coercion is_true : bool >-> Sortclass.",
    ])
    inspect(
      t.script([
        "Goal forall b : bool, b -> False.",
        "Set Warnings \"+spurious-ssr-injection\".",
        "Fail move=> b [].",
        "Set Warnings \"-spurious-ssr-injection\".",
        "move=> b [].",
        "Abort.",
      ]),
      content=(
        #|Fail move=> b []. => Warning: |[0-17] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
        #||[0-17] The command has indeed failed with message:
        #|SSReflect: cannot obtain new equations out of
        #|  (is_true b)
        #|Did you write an extra [] in the intro pattern?
        #|[spurious-ssr-injection,ssr,default]
        #|move=> b []. => Warning: |[0-12] This interactive proof is not started by the "Proof" command.
        #|[missing-proof-command,fragile,default]
      ),
    )
  })
}

///|
/// [gen have] with a clear switch: the lemma [clear_test] of
/// test-suite/ssr/gen_have.v, verbatim (with the beginning of the file); the
/// error is the one of the interpretation of [b1], cleared by [{b1}].
test "ssr e2e: test-suite/ssr/gen_have.v (clear_test)" {
  ssre2e_with(t => {
    // [erefl] of ssrfun.v
    t.ok([
      "Abbreviation erefl := refl_equal.",
    ])
    inspect(
      t.script([
        "Axiom daemon : False.",
        "Ltac myadmit := case: daemon.",
        "Axiom P : nat -> Prop.",
        "Lemma clear_test (b1 b2 : bool) : b2 = b2.",
        "Proof.",
        "gen have {b1} H, gH : (b3 := b2) (w := erefl 3) / b2 = b3.",
        "myadmit.",
        "Fail exact (H b1).",
        "exact (H b2 (erefl _)).",
        "Qed.",
      ]),
      content=(
        #|Axiom daemon : False. => Info: |daemon is declared
        #|Ltac myadmit := case: daemon. => Info: |myadmit is defined
        #|Axiom P : nat -> Prop. => Info: |P is declared
        #|Fail exact (H b1). => |[14-16] The command has indeed failed with message:
        #|The variable b1 was not found in the current environment.
        #|Qed. => Info: |clear_test is defined
      ),
    )
  })
}

///|
/// [congr]: the lemmas of test-suite/ssr/congr.v that do not need
/// ssr_mini_mathcomp, verbatim ([+] is the one of Peano.v instead of [addn]).
/// Upstream only checks that the script compiles.
test "ssr e2e: test-suite/ssr/congr.v (test3, test5, test6)" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Definition equals T (A B : T) := A = B.",
        "Lemma test3 : forall a b : nat, a = b -> equals nat (a + b) (b + b).",
        "Proof.",
        "move=> a b E; congr (_ + _); exact E.",
        "Qed.",
        "Open Scope type_scope.",
        "Lemma test5 : forall (P Q Q' : Type) (h : Q = Q'), P * Q = P * Q'.",
        "Proof.",
        "move=>*; by congr (_ * _).",
        "Qed.",
        "Lemma test6 : forall (P Q Q' : Type) (h : Q = Q'), P * Q -> P * Q'.",
        "Proof.",
        "move=> P Q Q' h; by congr (_ * _).",
        "Qed.",
      ]),
      content=(
        #|Definition equals T (A B : T) := A = B. => Info: |equals is defined
        #|Qed. => Info: |test3 is defined
        #|Qed. => Info: |test5 is defined
        #|Qed. => Info: |test6 is defined
      ),
    )
  })
}

///|
/// Abstract variables ([have [: s1]]) closed by the [abstract:] tactic or by
/// the proof term, in the style of test-suite/ssr/have_transp.v (which needs
/// ssr_mini_mathcomp).
test "ssr e2e: abstract:" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Lemma test_abstract (n : nat) : True.",
        "Proof.",
        "have [:s1] h m : n + m = n + m /\\ True.",
        "split; last by [].",
        "abstract: s1 m.",
        "by [].",
        "by [].",
        "Qed.",
        "Lemma test_abstract2 (n : nat) : True.",
        "Proof.",
        "have [:s1] @h m : n + m = n + m /\\ True := conj (s1 m) I.",
        "by move=> m.",
        "by [].",
        "Qed.",
      ]),
      content=(
        #|Qed. => Info: |test_abstract is defined
        #|Qed. => Info: |test_abstract2 is defined
      ),
    )
  })
}

///|
/// The view hints declared by ssreflect_rw.v and a new one ([Print Hint View]:
/// [print_view_hints] of plugins/ssr/ssrvernac.mlg, the hints in declaration
/// order); [Prenex Implicits] and its errors ([declare_one_prenex_implicit] of
/// ssrvernac.mlg).
test "ssr e2e: Hint View, Prenex Implicits" {
  ssre2e_with(t => {
    inspect(
      t.script([
        "Print Hint View for move/.",
        "Print Hint View for apply/.",
        "Lemma andE (A B : Prop) : A /\\ B -> B /\\ A.",
        "Proof.",
        "by case.",
        "Qed.",
        "Hint View for move/ andE|2.",
        "Print Hint View for move/.",
        "Set Implicit Arguments.",
        "Definition comp A B C (f : B -> C) (g : A -> B) x := f (g x).",
        "Unset Implicit Arguments.",
        "Definition two (n : nat) := n.",
        "Definition mid (A : Type) {B : Type} (x : A) (y : B) := x.",
        "Print Implicit comp.",
        "Prenex Implicits comp.",
        "Print Implicit comp.",
        "Fail Prenex Implicits two.",
        "Fail Prenex Implicits mid.",
        "Fail Prenex Implicits nothing_here.",
      ]),
      content=(
        #|Print Hint View for move/. => |Hint View for move/ iffLRn|2 iffRLn|2 iffLR|2 iffRL|2
        #|Print Hint View for apply/. => |Hint View for apply/ iffRLn|2 iffLRn|2 iffRL|2 iffLR|2
        #|Qed. => Info: |andE is defined
        #|Print Hint View for move/. => |Hint View for move/ andE|2 iffLRn|2 iffRLn|2 iffLR|2 iffRL|2
        #|Definition comp A B C (f : B -> C) (g : A -> B) x := f (g x). => Info: |comp is defined
        #|Definition two (n : nat) := n. => Info: |two is defined
        #|Definition mid (A : Type) {B : Type} (x : A) (y : B) := x. => Info: |mid is defined
        #|Print Implicit comp. => |comp : forall [A B C : Type], (B -> C) -> (A -> B) -> A -> C
        #|
        #|Arguments A, B, C are implicit
        #|Print Implicit comp. => |comp : forall {A B C : Type}, (B -> C) -> (A -> B) -> A -> C
        #|
        #|Arguments A, B, C are implicit and maximally inserted
        #|Fail Prenex Implicits two. => |[0-26] The command has indeed failed with message:
        #|Expected some implicits for two
        #|Fail Prenex Implicits mid. => |[0-26] The command has indeed failed with message:
        #|Expected prenex implicits for mid
        #|Fail Prenex Implicits nothing_here. => |[0-35] The command has indeed failed with message:
        #|nothing_here is not declared
      ),
    )
  })
}
