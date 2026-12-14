// End-to-end tests of the micromega plugin: scripts are parsed with the
// real grammar and run through [Vernacinterp.interp], in Rocq's test mode
// (the harness is the one of src/plugins/cc/cc_e2e_test.mbt).
//
// Stdlib's micromega theory (Tauto.v, RingMicromega.v, ZMicromega.v,
// QMicromega.v, VarMap.v, Lia.v, ...) is not available: the prelude
// defines, with the shapes and the [Register] names of Stdlib, the
// constants that coq_micromega.ml looks up (the logical connectives, the
// booleans, lists, positive, N, Z, Q, the syntax of the formulas
// [GFormula], [Formula], [PExpr], [Pol], [Psatz], [ZArithProof], the
// varmaps), the evaluation of the reified formulas ([eval_bf],
// [Zeval_formula], [Qeval_formula], [find]), and the Ltac front ends
// [lia], [nia], [lra] (Lia.v / Lqa.v: [xlia zchecker], ...). The
// operations of Z and Q are parameters, and the reflexive checkers
// [ZTautoChecker] / [QTautoChecker] are axioms, as well as the
// computation of their result ([..._computes], standing for Stdlib's
// [@eq_refl bool true <: ZTautoChecker __ff __wit = true]): the
// certificates themselves are checked against the extracted checkers of
// micromega_core by the unit tests of certificate_wbtest.mbt. What these
// tests check is the whole tactic: the reification of the goal and the
// hypotheses, the provers (Simplex, Certificate), the pruning of the
// proofs, the dumping of the formula, the varmap and the certificates,
// the construction of the [__arith] goal, and that the kernel accepts the
// proof at [Qed] (the evaluation of the reified formula is convertible
// with the goal).
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message].

///|
/// The interpretation state of a test.
struct McE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn mme2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn mme2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("micromega e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn mme2e_msg(e : Error, start : Int32) -> String {
  mme2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn McE2e::exec(self : McE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + mme2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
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
          self.lst = @vernac.interp(intern=mme2e_no_intern, st=self.lst, cmd)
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
fn McE2e::run(self : McE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn McE2e::script(self : McE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + mme2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn McE2e::ok(self : McE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + mme2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests.
let mme2e_prelude : Array[String] = [
  // Notations.v
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Reserved Notation \"x = y\" (at level 70, no associativity).",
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
  // Ltac.v
  "Declare ML Module \"rocq-runtime.plugins.ltac\".",
  "Set Default Proof Mode \"Classic\".",
  // Logic.v
  "Inductive True : Prop := I : True.",
  "Register True as core.True.type.",
  "Inductive False : Prop := .",
  "Register False as core.False.type.",
  "Definition not (A:Prop) := A -> False.",
  "Register not as core.not.type.",
  "Inductive and (A B:Prop) : Prop := conj : A -> B -> and A B.",
  "Register and as core.and.type.",
  "Inductive or (A B:Prop) : Prop := or_introl : A -> or A B | or_intror : B -> or A B.",
  "Register or as core.or.type.",
  "Definition iff (A B:Prop) := and (A -> B) (B -> A).",
  "Register iff as core.iff.type.",
  "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.",
  "Arguments eq {A} x _.",
  "Arguments eq_refl {A x} , [A] x.",
  "Notation \"x = y\" := (eq x y) : type_scope.",
  "Register eq as core.eq.type.",
  "Register eq_refl as core.eq.refl.",
  // Datatypes.v
  "Inductive unit : Set := tt : unit.",
  "Register unit as core.unit.type.",
  "Register tt as core.unit.tt.",
  "Inductive bool : Set := true : bool | false : bool.",
  "Register bool as core.bool.type.",
  "Register true as core.bool.true.",
  "Register false as core.bool.false.",
  "Definition andb (b1 b2:bool) : bool := match b1 with true => b2 | false => false end.",
  "Definition orb (b1 b2:bool) : bool := match b1 with true => true | false => b2 end.",
  "Definition implb (b1 b2:bool) : bool := match b1 with true => b2 | false => true end.",
  "Definition negb (b:bool) : bool := match b with true => false | false => true end.",
  "Definition eqb (b1 b2:bool) : bool := match b1 with true => b2 | false => negb b2 end.",
  "Register andb as core.bool.andb.",
  "Register orb as core.bool.orb.",
  "Register implb as core.bool.implb.",
  "Register negb as core.bool.negb.",
  "Register eqb as core.bool.eqb.",
  "Inductive nat : Set := O : nat | S : nat -> nat.",
  "Register nat as num.nat.type.",
  "Register O as num.nat.O.",
  "Register S as num.nat.S.",
  "Inductive option (A:Type) : Type := Some : A -> option A | None : option A.",
  "Arguments Some {A} a.",
  "Arguments None {A}.",
  "Register None as core.option.None.",
  "Inductive sum (A B:Type) : Type := inl : A -> sum A B | inr : B -> sum A B.",
  "Register inl as core.sum.inl.",
  "Register inr as core.sum.inr.",
  "Inductive list (A : Type) : Type := nil : list A | cons : A -> list A -> list A.",
  "Arguments nil {A}.",
  "Arguments cons {A} a l.",
  "Register list as core.list.type.",
  "Register nil as core.list.nil.",
  "Register cons as core.list.cons.",
  // BinNums.v
  "Inductive positive : Set := xI : positive -> positive | xO : positive -> positive | xH : positive.",
  "Register positive as num.pos.type.",
  "Register xI as num.pos.xI.",
  "Register xO as num.pos.xO.",
  "Register xH as num.pos.xH.",
  "Inductive N : Set := N0 : N | Npos : positive -> N.",
  "Register N as num.N.type.",
  "Register N0 as num.N.N0.",
  "Register Npos as num.N.Npos.",
  "Inductive Z : Set := Z0 : Z | Zpos : positive -> Z | Zneg : positive -> Z.",
  "Register Z as num.Z.type.",
  "Register Z0 as num.Z.Z0.",
  "Register Zpos as num.Z.Zpos.",
  "Register Zneg as num.Z.Zneg.",
  // the operations of Z (BinInt.v): parameters (the checker is an axiom)
  "Definition Z_of_N (n:N) : Z := match n with N0 => Z0 | Npos p => Zpos p end.",
  "Parameter Zadd Zsub Zmul Zpow : Z -> Z -> Z.",
  "Parameter Zopp : Z -> Z.",
  "Parameter Zle Zlt Zge Zgt : Z -> Z -> Prop.",
  "Parameter Zleb Zltb Zgeb Zgtb Zeqb : Z -> Z -> bool.",
  "Register Zadd as num.Z.add.",
  "Register Zsub as num.Z.sub.",
  "Register Zmul as num.Z.mul.",
  "Register Zpow as num.Z.pow.",
  "Register Zopp as num.Z.opp.",
  "Register Zle as num.Z.le.",
  "Register Zlt as num.Z.lt.",
  "Register Zge as num.Z.ge.",
  "Register Zgt as num.Z.gt.",
  "Register Zleb as num.Z.leb.",
  "Register Zltb as num.Z.ltb.",
  "Register Zgeb as num.Z.geb.",
  "Register Zgtb as num.Z.gtb.",
  "Register Zeqb as num.Z.eqb.",
  // QArith_base.v: Q and its operations (parameters)
  "Inductive Q : Set := Qmake : Z -> positive -> Q.",
  "Register Q as rat.Q.type.",
  "Register Qmake as rat.Q.Qmake.",
  "Parameter Qplus Qminus Qmult : Q -> Q -> Q.",
  "Parameter Qopp : Q -> Q.",
  "Parameter Qpower : Q -> Z -> Q.",
  "Parameter Qeq Qle Qlt : Q -> Q -> Prop.",
  "Parameter Qeq_bool Qle_bool Qlt_bool : Q -> Q -> bool.",
  "Register Qplus as rat.Q.Qplus.",
  "Register Qminus as rat.Q.Qminus.",
  "Register Qmult as rat.Q.Qmult.",
  "Register Qopp as rat.Q.Qopp.",
  "Register Qpower as rat.Q.Qpower.",
  "Register Qeq as rat.Q.Qeq.",
  "Register Qle as rat.Q.Qle.",
  "Register Qlt as rat.Q.Qlt.",
  // EnvRing.v
  "Inductive PExpr (C:Type) : Type := PEc : C -> PExpr C | PEX : positive -> PExpr C | PEadd : PExpr C -> PExpr C -> PExpr C | PEsub : PExpr C -> PExpr C -> PExpr C | PEmul : PExpr C -> PExpr C -> PExpr C | PEopp : PExpr C -> PExpr C | PEpow : PExpr C -> N -> PExpr C.",
  "Register PEc as micromega.PExpr.PEc.",
  "Register PEX as micromega.PExpr.PEX.",
  "Register PEadd as micromega.PExpr.PEadd.",
  "Register PEsub as micromega.PExpr.PEsub.",
  "Register PEmul as micromega.PExpr.PEmul.",
  "Register PEopp as micromega.PExpr.PEopp.",
  "Register PEpow as micromega.PExpr.PEpow.",
  "Inductive Pol (C:Type) : Type := Pc : C -> Pol C | Pinj : positive -> Pol C -> Pol C | PX : Pol C -> positive -> Pol C -> Pol C.",
  "Register Pc as micromega.Pol.Pc.",
  "Register Pinj as micromega.Pol.Pinj.",
  "Register PX as micromega.Pol.PX.",
  // Tauto.v
  "Inductive kind : Type := isProp : kind | isBool : kind.",
  "Register isProp as micromega.kind.isProp.",
  "Register isBool as micromega.kind.isBool.",
  "Definition eKind (k:kind) : Type := match k with isProp => Prop | isBool => bool end.",
  "Register eKind as micromega.eKind.",
  "Inductive GFormula (TA:Type) (TX:kind -> Type) (AA AF:Type) : kind -> Type := TT : forall k:kind, GFormula TA TX AA AF k | FF : forall k:kind, GFormula TA TX AA AF k | X : forall k:kind, TX k -> GFormula TA TX AA AF k | A : forall k:kind, TA -> AA -> GFormula TA TX AA AF k | AND : forall k:kind, GFormula TA TX AA AF k -> GFormula TA TX AA AF k -> GFormula TA TX AA AF k | OR : forall k:kind, GFormula TA TX AA AF k -> GFormula TA TX AA AF k -> GFormula TA TX AA AF k | NOT : forall k:kind, GFormula TA TX AA AF k -> GFormula TA TX AA AF k | IMPL : forall k:kind, GFormula TA TX AA AF k -> option AF -> GFormula TA TX AA AF k -> GFormula TA TX AA AF k | IFF : forall k:kind, GFormula TA TX AA AF k -> GFormula TA TX AA AF k -> GFormula TA TX AA AF k | EQ : GFormula TA TX AA AF isBool -> GFormula TA TX AA AF isBool -> GFormula TA TX AA AF isProp.",
  "Register TT as micromega.GFormula.TT.",
  "Register FF as micromega.GFormula.FF.",
  "Register X as micromega.GFormula.X.",
  "Register A as micromega.GFormula.A.",
  "Register AND as micromega.GFormula.AND.",
  "Register OR as micromega.GFormula.OR.",
  "Register NOT as micromega.GFormula.NOT.",
  "Register IMPL as micromega.GFormula.IMPL.",
  "Register IFF as micromega.GFormula.IFF.",
  "Register EQ as micromega.GFormula.EQ.",
  "Definition BFormula (TA:Type) := GFormula TA eKind unit unit.",
  "Register BFormula as micromega.BFormula.type.",
  "Definition eTT (k:kind) : eKind k := match k as k0 return eKind k0 with isProp => True | isBool => true end.",
  "Definition eFF (k:kind) : eKind k := match k as k0 return eKind k0 with isProp => False | isBool => false end.",
  "Definition eAND (k:kind) : eKind k -> eKind k -> eKind k := match k as k0 return eKind k0 -> eKind k0 -> eKind k0 with isProp => and | isBool => andb end.",
  "Definition eOR (k:kind) : eKind k -> eKind k -> eKind k := match k as k0 return eKind k0 -> eKind k0 -> eKind k0 with isProp => or | isBool => orb end.",
  "Definition eNOT (k:kind) : eKind k -> eKind k := match k as k0 return eKind k0 -> eKind k0 with isProp => not | isBool => negb end.",
  "Definition eIMPL (k:kind) : eKind k -> eKind k -> eKind k := match k as k0 return eKind k0 -> eKind k0 -> eKind k0 with isProp => fun x y : Prop => x -> y | isBool => implb end.",
  "Definition eIFF (k:kind) : eKind k -> eKind k -> eKind k := match k as k0 return eKind k0 -> eKind k0 -> eKind k0 with isProp => iff | isBool => eqb end.",
  "Fixpoint eval_f (TA:Type) (ea : forall k:kind, TA -> eKind k) (k:kind) (f : BFormula TA k) {struct f} : eKind k := match f in GFormula _ _ _ _ k0 return eKind k0 with @TT _ _ _ _ k0 => eTT k0 | @FF _ _ _ _ k0 => eFF k0 | @X _ _ _ _ k0 p => p | @A _ _ _ _ k0 a _ => ea k0 a | @AND _ _ _ _ k0 f1 f2 => eAND k0 (eval_f TA ea k0 f1) (eval_f TA ea k0 f2) | @OR _ _ _ _ k0 f1 f2 => eOR k0 (eval_f TA ea k0 f1) (eval_f TA ea k0 f2) | @NOT _ _ _ _ k0 f1 => eNOT k0 (eval_f TA ea k0 f1) | @IMPL _ _ _ _ k0 f1 _ f2 => eIMPL k0 (eval_f TA ea k0 f1) (eval_f TA ea k0 f2) | @IFF _ _ _ _ k0 f1 f2 => eIFF k0 (eval_f TA ea k0 f1) (eval_f TA ea k0 f2) | @EQ _ _ _ _ f1 f2 => eq (eval_f TA ea isBool f1) (eval_f TA ea isBool f2) end.",
  "Definition eval_bf (TA:Type) (ea : forall k:kind, TA -> eKind k) (f : BFormula TA isProp) : Prop := eval_f TA ea isProp f.",
  // RingMicromega.v
  "Inductive Op2 : Set := OpEq : Op2 | OpNEq : Op2 | OpLe : Op2 | OpGe : Op2 | OpLt : Op2 | OpGt : Op2.",
  "Register OpEq as micromega.Op2.OpEq.",
  "Register OpNEq as micromega.Op2.OpNEq.",
  "Register OpLe as micromega.Op2.OpLe.",
  "Register OpGe as micromega.Op2.OpGe.",
  "Register OpLt as micromega.Op2.OpLt.",
  "Register OpGt as micromega.Op2.OpGt.",
  "Inductive Formula (T:Type) : Type := Build_Formula : PExpr T -> Op2 -> PExpr T -> Formula T.",
  "Register Formula as micromega.Formula.type.",
  "Register Build_Formula as micromega.Formula.Build_Formula.",
  "Inductive Psatz (C:Type) : Type := PsatzLet : Psatz C -> Psatz C -> Psatz C | PsatzIn : nat -> Psatz C | PsatzSquare : Pol C -> Psatz C | PsatzMulC : Pol C -> Psatz C -> Psatz C | PsatzMulE : Psatz C -> Psatz C -> Psatz C | PsatzAdd : Psatz C -> Psatz C -> Psatz C | PsatzC : C -> Psatz C | PsatzZ : Psatz C.",
  "Register PsatzLet as micromega.Psatz.PsatzLet.",
  "Register PsatzIn as micromega.Psatz.PsatzIn.",
  "Register PsatzSquare as micromega.Psatz.PsatzSquare.",
  "Register PsatzMulC as micromega.Psatz.PsatzMulC.",
  "Register PsatzMulE as micromega.Psatz.PsatzMulE.",
  "Register PsatzAdd as micromega.Psatz.PsatzAdd.",
  "Register PsatzC as micromega.Psatz.PsatzC.",
  "Register PsatzZ as micromega.Psatz.PsatzZ.",
  // VarMap.v
  "Inductive VarMap (A:Type) : Type := Empty : VarMap A | Elt : A -> VarMap A | Branch : VarMap A -> A -> VarMap A -> VarMap A.",
  "Register VarMap as micromega.VarMap.type.",
  "Register Empty as micromega.VarMap.Empty.",
  "Register Elt as micromega.VarMap.Elt.",
  "Register Branch as micromega.VarMap.Branch.",
  "Fixpoint find (A:Type) (default:A) (vm:VarMap A) (p:positive) {struct vm} : A := match vm with @Empty _ => default | @Elt _ i => i | @Branch _ l e r => match p with xI p2 => find A default r p2 | xO p2 => find A default l p2 | xH => e end end.",
  "Arguments find {A} default vm p.",
  // ZMicromega.v: the checker and its soundness are axioms
  "Definition Zeval_expr (env : positive -> Z) : PExpr Z -> Z := fix eval (e : PExpr Z) : Z := match e with @PEc _ c => c | @PEX _ x => env x | @PEadd _ e1 e2 => Zadd (eval e1) (eval e2) | @PEsub _ e1 e2 => Zsub (eval e1) (eval e2) | @PEmul _ e1 e2 => Zmul (eval e1) (eval e2) | @PEopp _ e1 => Zopp (eval e1) | @PEpow _ e1 n => Zpow (eval e1) (Z_of_N n) end.",
  "Definition Zeval_pop2 (o : Op2) : Z -> Z -> Prop := match o with OpEq => fun x y : Z => x = y | OpNEq => fun x y : Z => not (x = y) | OpLe => Zle | OpGe => Zge | OpLt => Zlt | OpGt => Zgt end.",
  "Definition Zeval_bop2 (o : Op2) : Z -> Z -> bool := match o with OpEq => Zeqb | OpNEq => fun x y : Z => negb (Zeqb x y) | OpLe => Zleb | OpGe => Zgeb | OpLt => Zltb | OpGt => Zgtb end.",
  "Definition Zeval_op2 (k:kind) : Op2 -> Z -> Z -> eKind k := match k as k0 return Op2 -> Z -> Z -> eKind k0 with isProp => Zeval_pop2 | isBool => Zeval_bop2 end.",
  "Definition Zeval_formula (env : positive -> Z) (k:kind) (f : Formula Z) : eKind k := match f with @Build_Formula _ l o r => Zeval_op2 k o (Zeval_expr env l) (Zeval_expr env r) end.",
  "Inductive ZArithProof : Type := DoneProof : ZArithProof | RatProof : Psatz Z -> ZArithProof -> ZArithProof | CutProof : Psatz Z -> ZArithProof -> ZArithProof | SplitProof : Pol Z -> ZArithProof -> ZArithProof -> ZArithProof | EnumProof : Psatz Z -> Psatz Z -> list ZArithProof -> ZArithProof | ExProof : positive -> ZArithProof -> ZArithProof.",
  "Register ZArithProof as micromega.ZArithProof.type.",
  "Register DoneProof as micromega.ZArithProof.DoneProof.",
  "Register RatProof as micromega.ZArithProof.RatProof.",
  "Register CutProof as micromega.ZArithProof.CutProof.",
  "Register SplitProof as micromega.ZArithProof.SplitProof.",
  "Register EnumProof as micromega.ZArithProof.EnumProof.",
  "Register ExProof as micromega.ZArithProof.ExProof.",
  "Parameter ZTautoChecker : BFormula (Formula Z) isProp -> list ZArithProof -> bool.",
  "Axiom ZTautoChecker_sound : forall (f : BFormula (Formula Z) isProp) (w : list ZArithProof), ZTautoChecker f w = true -> forall env : positive -> Z, eval_bf (Formula Z) (Zeval_formula env) f.",
  "Axiom ZTautoChecker_computes : forall (f : BFormula (Formula Z) isProp) (w : list ZArithProof), ZTautoChecker f w = true.",
  // QMicromega.v: the same over Q
  "Definition QWitness := Psatz Q.",
  "Register QWitness as micromega.QWitness.type.",
  "Definition Qeval_expr (env : positive -> Q) : PExpr Q -> Q := fix eval (e : PExpr Q) : Q := match e with @PEc _ c => c | @PEX _ x => env x | @PEadd _ e1 e2 => Qplus (eval e1) (eval e2) | @PEsub _ e1 e2 => Qminus (eval e1) (eval e2) | @PEmul _ e1 e2 => Qmult (eval e1) (eval e2) | @PEopp _ e1 => Qopp (eval e1) | @PEpow _ e1 n => Qpower (eval e1) (Z_of_N n) end.",
  "Definition Qeval_pop2 (o : Op2) : Q -> Q -> Prop := match o with OpEq => Qeq | OpNEq => fun x y : Q => not (Qeq x y) | OpLe => Qle | OpGe => fun x y : Q => Qle y x | OpLt => Qlt | OpGt => fun x y : Q => Qlt y x end.",
  "Definition Qeval_bop2 (o : Op2) : Q -> Q -> bool := match o with OpEq => Qeq_bool | OpNEq => fun x y : Q => negb (Qeq_bool x y) | OpLe => Qle_bool | OpGe => fun x y : Q => Qle_bool y x | OpLt => Qlt_bool | OpGt => fun x y : Q => Qlt_bool y x end.",
  "Definition Qeval_op2 (k:kind) : Op2 -> Q -> Q -> eKind k := match k as k0 return Op2 -> Q -> Q -> eKind k0 with isProp => Qeval_pop2 | isBool => Qeval_bop2 end.",
  "Definition Qeval_formula (env : positive -> Q) (k:kind) (f : Formula Q) : eKind k := match f with @Build_Formula _ l o r => Qeval_op2 k o (Qeval_expr env l) (Qeval_expr env r) end.",
  "Parameter QTautoChecker : BFormula (Formula Q) isProp -> list QWitness -> bool.",
  "Axiom QTautoChecker_sound : forall (f : BFormula (Formula Q) isProp) (w : list QWitness), QTautoChecker f w = true -> forall env : positive -> Q, eval_bf (Formula Q) (Qeval_formula env) f.",
  "Axiom QTautoChecker_computes : forall (f : BFormula (Formula Q) isProp) (w : list QWitness), QTautoChecker f w = true.",
  // Lia.v, Lqa.v (Stdlib)
  "Declare ML Module \"rocq-runtime.plugins.micromega\".",
  "Ltac zchecker := intros __wit __varmap __ff; exact (ZTautoChecker_sound __ff __wit (ZTautoChecker_computes __ff __wit) (@find Z Z0 __varmap)).",
  "Ltac lia := xlia zchecker.",
  "Ltac nia := xnia zchecker.",
  "Ltac rchecker := intros __wit __varmap __ff; exact (QTautoChecker_sound __ff __wit (QTautoChecker_computes __ff __wit) (@find Q (Qmake Z0 xH) __varmap)).",
  "Ltac lra := xlra_Q rchecker.",
]

///|
/// A new compilation unit [name] with the prelude (which activates the Ltac
/// plugin), in Rocq's test mode; [f] runs in it, then the grammar, the
/// state and the test mode are restored (tests share the process).
fn mme2e_with(name : Array[String], f : (McE2e) -> Unit raise) -> Unit raise {
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(name))
  @vernac.OpaquesSummary::init()
  // the default of Coqinit (-indices-matter not given)
  @library.Global::set_indices_matter(false)
  let t : McE2e = { lst: @vernac.freeze_full_state(), offset: 0, }
  t.ok(mme2e_prelude)
  f(t)
}


///|
test "micromega e2e: lia on a transitivity" {
  mme2e_with(["MicromegaTop"], t => {
    inspect(
      t.script([
        "Goal forall x y z : Z, Zle x y -> Zle y z -> Zle x z.", "Proof.",
        "intros x y z H1 H2.", "lia.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
test "micromega e2e: the reified goal" {
  mme2e_with(["MicromegaTop"], t => {
    inspect(
      t.script([
        "Goal forall x y : Z, Zle x y -> Zle y x -> x = y.", "Proof.",
        "intros x y H1 H2.", "xlia (match goal with |- ?g => idtac g end; zchecker).", "Qed.",
      ]),
      content=(
        #|xlia (match goal with |- ?g => idtac g end; zchecker). => Info: |(let __wit := nil in
        #| let __varmap := Branch Z (Elt Z __x2) __x1 (Empty Z) in
        #| let __ff :=
        #|   IMPL (Formula Z) eKind unit unit isProp
        #|     (A (Formula Z) eKind unit unit isProp
        #|        (Build_Formula Z (PEX Z (xO xH)) OpLe (PEX Z xH)) tt)
        #|     None
        #|     (IMPL (Formula Z) eKind unit unit isProp
        #|        (A (Formula Z) eKind unit unit isProp
        #|           (Build_Formula Z (PEX Z xH) OpLe (PEX Z (xO xH))) tt)
        #|        None
        #|        (A (Formula Z) eKind unit unit isProp
        #|           (Build_Formula Z (PEX Z xH) OpEq (PEX Z (xO xH))) tt))
        #|   in
        #| Zle __x2 __x1 -> Zle __x1 __x2 -> __x1 = __x2)
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
test "micromega e2e: lia with integer reasoning" {
  mme2e_with(["MicromegaTop"], t => {
    inspect(
      t.script([
        "Goal forall x : Z, Zlt (Zpos xH) x -> Zle (Zpos (xO xH)) x.", "Proof.",
        "intros x H.", "lia.", "Qed.",
        "Goal forall x : Z, Zmul (Zpos (xO xH)) x = Zpos xH -> False.", "Proof.",
        "intros x H.", "lia.", "Qed.",
        "Goal forall x y : Z, Zle (Zadd x y) Z0 -> Zle Z0 x -> Zle Z0 y -> x = Z0.", "Proof.",
        "intros x y H1 H2 H3.", "lia.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
      ),
    )
  })
}

///|
test "micromega e2e: lia with propositional structure" {
  mme2e_with(["MicromegaTop"], t => {
    inspect(
      t.script([
        "Goal forall x : Z, iff (Zlt x Z0) (not (Zle Z0 x)).", "Proof.",
        "intros x.", "lia.", "Qed.",
        "Goal forall x : Z, or (Zlt x Z0) (Zle Z0 x).", "Proof.",
        "intros x.", "lia.", "Qed.",
        "Goal forall x : Z, not (and (Zlt x Z0) (Zgt x Z0)).", "Proof.",
        "intros x.", "lia.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Qed. => Info: |Unnamed_thm1 is defined
      ),
    )
  })
}

///|
test "micromega e2e: failures" {
  mme2e_with(["MicromegaTop"], t => {
    inspect(
      t.script([
        "Goal forall x y : Z, Zle x y.", "Proof.", "intros x y.", "lia.",
        "xsos_Z zchecker.", "xpsatz_Z 2 zchecker.", "Abort.",
      ]),
      content=(
        #|lia. => error: [0-3] Tactic failure:  Cannot find witness.
        #|xsos_Z zchecker. => error: [0-15] Tactic failure: Skipping the rest of this tactic: the complexity of the goal requires the use of an external tool called CSDP. 
        #|
        #|However, the "csdp" binary is not present in the search path. 
        #|
        #|Some OS distributions include CSDP (package "coinor-csdp" on Debian for instance). You can download binaries and source code from <https://github.com/coin-or/csdp>..
        #|xpsatz_Z 2 zchecker. => error: [0-19] Tactic failure: Skipping the rest of this tactic: the complexity of the goal requires the use of an external tool called CSDP. 
        #|
        #|However, the "csdp" binary is not present in the search path. 
        #|
        #|Some OS distributions include CSDP (package "coinor-csdp" on Debian for instance). You can download binaries and source code from <https://github.com/coin-or/csdp>..
      ),
    )
  })
}

///|
test "micromega e2e: nia" {
  mme2e_with(["MicromegaTop"], t => {
    inspect(
      t.script([
        "Goal forall x : Z, Zle Z0 (Zmul x x).", "Proof.", "intros x.", "nia.", "Qed.",
        "Goal forall x : Z, Zlt (Zmul x x) Z0 -> False.", "Proof.", "intros x H.", "lia.",
        "nia.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|lia. => error: [0-3] Tactic failure:  Cannot find witness.
        #|Qed. => Info: |Unnamed_thm0 is defined
      ),
    )
  })
}

///|
test "micromega e2e: lra" {
  mme2e_with(["MicromegaTop"], t => {
    inspect(
      t.script([
        "Goal forall x y : Q, Qlt x y -> Qle y x -> False.", "Proof.", "intros x y H1 H2.",
        "lra.", "Qed.",
        "Goal forall x : Q, Qle (Qmult (Qmake (Zpos (xO xH)) xH) x) (Qmake (Zpos xH) xH) -> Qle x (Qmake (Zpos xH) (xO xH)).",
        "Proof.", "intros x H.", "lra.", "Qed.",
      ]),
      content=(
        #|Qed. => Info: |Unnamed_thm is defined
        #|Qed. => Info: |Unnamed_thm0 is defined
      ),
    )
  })
}

///|
test "micromega e2e: the witness generators and the options" {
  mme2e_with(["MicromegaTop"], t => {
    // reset the profile of the simplex (global to the process)
    t.ok(["Show Lia Profile."])
    inspect(
      t.script([
        "Goal True.", "Proof.",
        "wlia w (IMPL (Formula Z) eKind unit unit isProp (A (Formula Z) eKind unit unit isProp (Build_Formula Z (PEX Z xH) OpLe (PEX Z (xO xH))) tt) None (IMPL (Formula Z) eKind unit unit isProp (A (Formula Z) eKind unit unit isProp (Build_Formula Z (PEX Z (xO xH)) OpLe (PEX Z (xI xH))) tt) None (A (Formula Z) eKind unit unit isProp (Build_Formula Z (PEX Z xH) OpLe (PEX Z (xI xH))) tt))).",
        "Show.", "exact I.", "Qed.",
        "Set Info Micromega.",
        "Goal forall x : Z, Zle x Z0 -> Zle Z0 x -> Zle x (Zpos xH) -> x = Z0.", "Proof.",
        "intros x H1 H2 H3.", "lia.", "Qed.", "Unset Info Micromega.",
        "Set Lia Depth 3.", "Show Lia Profile.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  w :=
        #|    cons
        #|      (RatProof
        #|         (PsatzAdd Z (PsatzIn Z (S (S O)))
        #|            (PsatzAdd Z (PsatzIn Z (S O)) (PsatzIn Z O)))
        #|         DoneProof)
        #|      nil
        #|    : list ZArithProof
        #|  ============================
        #|  True
        #|Qed. => Info: |Unnamed_thm is defined
        #|lia. => Info: |Micromega used hypotheses: H2 and H1
        #|Qed. => Info: |Unnamed_thm0 is defined
        #|Set Lia Depth 3. => Warning: |Option Lia Depth is deprecated since 8.14.
        #|[deprecated-option-since-8.14,deprecated-since-8.14,deprecated-option,deprecated,default]
        #|Show Lia Profile. => |number of successes: 1
        #|number of success pivots: 2
        #|number of failures: 0
        #|number of failure pivots: 0
        #|average number of pivots: 2
        #|maximum number of pivots: 2
        #|
      ),
    )
  })
}
