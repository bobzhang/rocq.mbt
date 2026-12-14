// End-to-end tests of the nsatz plugin: scripts (with a prelude defining
// the constants that nsatz.ml looks up, registered as Corelib and Stdlib
// register them: lists, positive, N, Z (Corelib's Datatypes.v and
// BinNums.v) and the polynomial expressions [PExpr] of Stdlib's
// Ring_polynom.v, and [Declare ML Module "rocq-runtime.plugins.nsatz_core"]
// / ["rocq-runtime.plugins.nsatz"]) are parsed with the real grammar and run
// through [Vernacinterp.interp], in Rocq's test mode. Stdlib's Nsatz.v (the
// Ltac front end [nsatz], which reifies the goal and checks the
// certificate) is not available: the tests call [nsatz_compute] on reified
// problems written by hand and check the certificate it adds to the goal
// ([t = t -> goal] where [t] is the certificate). The harness is the one of
// src/plugins/cc/cc_e2e_test.mbt.
//
// Each line of a transcript is [sentence => output] for the sentences that
// printed something or failed; messages are [Level|text] ([|text] for
// notices), prefixed with their location [bp-ep] (relative to the sentence)
// when they have one; errors are [error: [bp-ep] message].

///|
/// The interpretation state of a test.
struct NsE2e {
  mut lst : @vernac.Vernacstate
  /// the position of the next sentence in the whole input
  mut offset : Int32
}

///|
/// [loc], relative to the sentence starting at [start].
fn nse2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn nse2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("nsatz e2e: no library ") + @lib.str(dp.to_string()))
}

///|
/// The message of an error, with its location relative to the sentence
/// starting at [start].
fn nse2e_msg(e : Error, start : Int32) -> String {
  nse2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Parse and interpret the sentences of [s] (in the default proof mode
/// when a proof is open, as the document manager does), until the first
/// error; return the messages they printed, and the error. The locations
/// of the messages are relative to [s] (the error keeps its absolute
/// location: [s] starts at [self.offset] before the call).
fn NsE2e::exec(self : NsE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() + "|" + nse2e_loc(loc, start) + @lib.string_of_ppcmds(pp),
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
          self.lst = @vernac.interp(intern=nse2e_no_intern, st=self.lst, cmd)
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
fn NsE2e::run(self : NsE2e, s : String) -> String raise {
  match self.exec(s) {
    (msgs, None) => msgs.join("\n")
    (_, Some(e)) => raise e
  }
}

///|
/// Run sentences; return, one per line, the sentences that printed
/// something or failed, with their messages and errors.
fn NsE2e::script(self : NsE2e, sentences : Array[String]) -> String {
  let out = []
  for s in sentences {
    let start = self.offset
    let (msgs, err) = self.exec(s)
    if err is Some(e) {
      msgs.push("error: " + nse2e_msg(e, start))
    }
    if msgs.length() > 0 {
      out.push(s + " => " + msgs.join("\n"))
    }
  }
  out.join("\n")
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn NsE2e::ok(self : NsE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    ignore(self.run(s)) catch {
      e => fail("\{s}: " + nse2e_msg(e, start))
    }
  }
}

///|
/// The prelude of these tests.
let nse2e_prelude : Array[String] = [
  // Notations.v
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Reserved Notation \"x = y\" (at level 70, no associativity).", "Declare Scope core_scope.",
  "Delimit Scope core_scope with core.", "Declare Scope function_scope.", "Delimit Scope function_scope with function.",
  "Bind Scope function_scope with Funclass.", "Declare Scope type_scope.", "Delimit Scope type_scope with type.",
  "Bind Scope type_scope with Sortclass.", "Open Scope core_scope.", "Open Scope function_scope.",
  "Open Scope type_scope.", "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.",
  // Ltac.v
   "Declare ML Module \"rocq-runtime.plugins.ltac\".", "Set Default Proof Mode \"Classic\".",
  // Logic.v
   "Inductive True : Prop := I : True.", "Register True as core.True.type.", "Register I as core.True.I.",
  "Inductive eq (A:Type) (x:A) : A -> Prop := eq_refl : eq A x x.", "Arguments eq {A} x _.",
  "Arguments eq_refl {A x} , [A] x.", "Notation \"x = y\" := (eq x y) : type_scope.",
  "Register eq as core.eq.type.", "Register eq_refl as core.eq.refl.",
  // Datatypes.v
   "Inductive list (A : Type) : Type := nil : list A | cons : A -> list A -> list A.",
  "Arguments nil {A}.", "Arguments cons {A} a l.", "Register list as core.list.type.",
  "Register nil as core.list.nil.", "Register cons as core.list.cons.",
  // BinNums.v
   "Inductive positive : Set := xI : positive -> positive | xO : positive -> positive | xH : positive.",
  "Register positive as num.pos.type.", "Register xI as num.pos.xI.", "Register xO as num.pos.xO.",
  "Register xH as num.pos.xH.", "Inductive N : Set := N0 : N | Npos : positive -> N.",
  "Register N as num.N.type.", "Register N0 as num.N.N0.", "Register Npos as num.N.Npos.",
  "Inductive Z : Set := Z0 : Z | Zpos : positive -> Z | Zneg : positive -> Z.", "Register Z as num.Z.type.",
  "Register Z0 as num.Z.Z0.", "Register Zpos as num.Z.Zpos.", "Register Zneg as num.Z.Zneg.",
  // Ring_polynom.v (Stdlib)
   "Inductive PExpr (C:Type) : Type := PEO : PExpr C | PEI : PExpr C | PEc : C -> PExpr C | PEX : positive -> PExpr C | PEadd : PExpr C -> PExpr C -> PExpr C | PEsub : PExpr C -> PExpr C -> PExpr C | PEmul : PExpr C -> PExpr C -> PExpr C | PEopp : PExpr C -> PExpr C | PEpow : PExpr C -> N -> PExpr C.",
  "Arguments PEO {C}.", "Arguments PEI {C}.", "Arguments PEc {C} c.", "Arguments PEX {C} p.",
  "Arguments PEadd {C} p1 p2.", "Arguments PEsub {C} p1 p2.", "Arguments PEmul {C} p1 p2.",
  "Arguments PEopp {C} p.", "Arguments PEpow {C} p n.", "Register PExpr as plugins.ring.pexpr.",
  "Register PEc as plugins.ring.const.", "Register PEX as plugins.ring.var.", "Register PEadd as plugins.ring.add.",
  "Register PEsub as plugins.ring.sub.", "Register PEmul as plugins.ring.mul.", "Register PEopp as plugins.ring.opp.",
  "Register PEpow as plugins.ring.pow.",
  // Nsatz.v (Stdlib)
   "Declare ML Module \"rocq-runtime.plugins.nsatz_core\".", "Declare ML Module \"rocq-runtime.plugins.nsatz\".",
]

///|
/// A new compilation unit [name] with the prelude (which activates the Ltac
/// plugin), in Rocq's test mode; [f] runs in it, then the grammar, the
/// state and the test mode are restored (tests share the process).
fn nse2e_with(name : Array[String], f : (NsE2e) -> Unit raise) -> Unit raise {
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
  let t : NsE2e = { lst: @vernac.freeze_full_state(), offset: 0, }
  t.ok(nse2e_prelude)
  f(t)
}

///|
/// The reified problem is [sugar :: nparam :: goal :: hypotheses]
/// (hypotheses in reverse order); the certificate is
/// [[c; r; q_1; ...]; lci...] with [c * goal^r = sum q_i h_i]
/// ([PEpow (PEc 0) r] encodes [r]). Here x1 = 1 * x1.
test "nsatz e2e: a hypothesis equal to the goal" {
  nse2e_with(["NsatzTop"], t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "nsatz_compute (cons (PEc Z0) (cons (PEc Z0) (cons (PEX xH) (cons (PEX xH) nil)))).",
        "Show.", "intros _.", "exact I.", "Qed.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH)) (cons (PEc (Zpos xH)) nil)))
        #|    nil =
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH)) (cons (PEc (Zpos xH)) nil)))
        #|    nil ->
        #|  True
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
/// The goal reduces to 0 by the hypothesis: 1 * (x1^2 - x2^2) =
/// (x2 + x1) * (x1 - x2).
test "nsatz e2e: x1^2 - x2^2 = (x1 + x2) (x1 - x2)" {
  nse2e_with(["NsatzTop"], t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "nsatz_compute (cons (PEc Z0) (cons (PEc Z0) (cons (PEsub (PEpow (PEX xH) (Npos (xO xH))) (PEpow (PEX (xO xH)) (Npos (xO xH)))) (cons (PEsub (PEX xH) (PEX (xO xH))) nil)))).",
        "Show.", "intros _.", "exact I.", "Qed.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH))
        #|          (cons (PEadd (PEX (xO xH)) (PEX xH)) nil)))
        #|    nil =
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH))
        #|          (cons (PEadd (PEX (xO xH)) (PEX xH)) nil)))
        #|    nil ->
        #|  True
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
/// h1 = x1^2 - x2, h2 = x1 x2 - 1, goal x2^2 - x1 (degree reverse
/// lexicographic order): the goal is not reduced by h1, h2; the
/// s-polynomial of (h1, h2) is h3 = x2 h1 - x1 h2 = x1 - x2^2 (the second
/// list, [lci]: the coefficients of h2 and h1), and -1 * goal = 1 * h3 +
/// 0 * h2 + 0 * h1.
test "nsatz e2e: a Groebner basis with an s-polynomial" {
  nse2e_with(["NsatzTop"], t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "nsatz_compute (cons (PEc Z0) (cons (PEc Z0) (cons (PEsub (PEpow (PEX (xO xH)) (Npos (xO xH))) (PEX xH)) (cons (PEsub (PEmul (PEX xH) (PEX (xO xH))) (PEc (Zpos xH))) (cons (PEsub (PEpow (PEX xH) (Npos (xO xH))) (PEX (xO xH))) nil))))).",
        "Show.", "intros _.", "exact I.", "Qed.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  cons
        #|    (cons (PEc (Zneg xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH))
        #|          (cons (PEc (Zpos xH)) (cons (PEc Z0) (cons (PEc Z0) nil)))))
        #|    (cons (cons (PEmul (PEX xH) (PEc (Zneg xH))) (cons (PEX (xO xH)) nil))
        #|       nil) =
        #|  cons
        #|    (cons (PEc (Zneg xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH))
        #|          (cons (PEc (Zpos xH)) (cons (PEc Z0) (cons (PEc Z0) nil)))))
        #|    (cons (cons (PEmul (PEX xH) (PEc (Zneg xH))) (cons (PEX (xO xH)) nil))
        #|       nil) ->
        #|  True
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
/// Sugar parameter 2 (lexicographic order): the same s-polynomial, and
/// 1 * goal = -1 * h3.
test "nsatz e2e: the same problem in the lexicographic order" {
  nse2e_with(["NsatzTop"], t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "nsatz_compute (cons (PEc (Zpos (xO xH))) (cons (PEc Z0) (cons (PEsub (PEpow (PEX (xO xH)) (Npos (xO xH))) (PEX xH)) (cons (PEsub (PEmul (PEX xH) (PEX (xO xH))) (PEc (Zpos xH))) (cons (PEsub (PEpow (PEX xH) (Npos (xO xH))) (PEX (xO xH))) nil))))).",
        "Show.", "intros _.", "exact I.", "Qed.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH))
        #|          (cons (PEc (Zneg xH)) (cons (PEc Z0) (cons (PEc Z0) nil)))))
        #|    (cons (cons (PEmul (PEX xH) (PEc (Zneg xH))) (cons (PEX (xO xH)) nil))
        #|       nil) =
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH))
        #|          (cons (PEc (Zneg xH)) (cons (PEc Z0) (cons (PEc Z0) nil)))))
        #|    (cons (cons (PEmul (PEX xH) (PEc (Zneg xH))) (cons (PEX (xO xH)) nil))
        #|       nil) ->
        #|  True
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
/// With one parameter (x1 is a coefficient): x1 x2 = x1 * x2.
test "nsatz e2e: a parameter" {
  nse2e_with(["NsatzTop"], t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "nsatz_compute (cons (PEc Z0) (cons (PEc (Zpos xH)) (cons (PEmul (PEX xH) (PEX (xO xH))) (cons (PEX (xO xH)) nil)))).",
        "Show.", "intros _.", "exact I.", "Qed.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH)) (cons (PEX xH) nil)))
        #|    nil =
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH)) (cons (PEX xH) nil)))
        #|    nil ->
        #|  True
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
/// The hypotheses x1, 0, x1 (reversed: x1, 0, x1): [clean_pol] removes
/// the zero and the duplicate (the last occurrence of the reversed list is
/// kept) and [expand_pol] puts zeros back in the certificate.
test "nsatz e2e: zero and duplicated hypotheses" {
  nse2e_with(["NsatzTop"], t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "nsatz_compute (cons (PEc Z0) (cons (PEc Z0) (cons (PEX xH) (cons (PEX xH) (cons (PEc Z0) (cons (PEX xH) nil)))))).",
        "Show.", "intros _.", "exact I.", "Qed.",
      ]),
      content=(
        #|Show. => |1 goal
        #|  
        #|  ============================
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH))
        #|          (cons (PEc (Zpos xH)) (cons (PEc Z0) (cons (PEc Z0) nil)))))
        #|    nil =
        #|  cons
        #|    (cons (PEc (Zpos xH))
        #|       (cons (PEpow (PEc Z0) (Npos xH))
        #|          (cons (PEc (Zpos xH)) (cons (PEc Z0) (cons (PEc Z0) nil)))))
        #|    nil ->
        #|  True
        #|Qed. => Info: |Unnamed_thm is defined
      ),
    )
  })
}

///|
/// A goal not in the ideal, and a bad sugar parameter.
test "nsatz e2e: failures" {
  nse2e_with(["NsatzTop"], t => {
    inspect(
      t.script([
        "Goal True.", "Proof.", "nsatz_compute (cons (PEc Z0) (cons (PEc Z0) (cons (PEX xH) (cons (PEX (xO xH)) nil)))).",
        "nsatz_compute (cons (PEc (Zpos (xO (xO (xO xH))))) (cons (PEc Z0) (cons (PEX xH) (cons (PEX xH) nil)))).",
        "Abort.",
      ]),
      content=(
        #|nsatz_compute (cons (PEc Z0) (cons (PEc Z0) (cons (PEX xH) (cons (PEX (xO xH)) nil)))). => error: [0-86] nsatz cannot solve this problem
        #|nsatz_compute (cons (PEc (Zpos (xO (xO (xO xH))))) (cons (PEc Z0) (cons (PEX xH) (cons (PEX xH) nil)))). => error: [0-103] nsatz: bad parameter
      ),
    )
  })
}

///|
/// Replace the time printed by [theoremedeszeros] by [<time>].
fn nse2e_hide_time(s : String) -> String {
  let lines = s.split("\n").map(l => l.to_owned()).collect()
  lines
  .map(l => {
    if l.has_prefix("Debug: |time: @[") {
      "Debug: |time: @[<time>@]s"
    } else {
      l
    }
  })
  .join("\n")
}

///|
/// The debug messages of nsatz (debug flag "misc") on the first problem.
test "nsatz e2e: debug messages" {
  nse2e_with(["NsatzTop"], t => {
    inspect(
      nse2e_hide_time(
        t.script([
          "Goal True.", "Proof.", "Set Debug \"misc\".", "nsatz_compute (cons (PEc Z0) (cons (PEc Z0) (cons (PEX xH) (cons (PEX xH) nil)))).",
          "Set Debug \"-misc\".", "Abort.",
        ]),
      ),
      content=(
        #|nsatz_compute (cons (PEc Z0) (cons (PEc Z0) (cons (PEX xH) (cons (PEX xH) nil)))). => Debug: |computation without sugar
        #|Debug: |homogeneous polynomials
        #|Debug: |p: [1]*a 
        #|Debug: |lp:
        #|[1]*a 
        #|
        #|Debug: |computation of the Groebner basis
        #|Debug: |[1,0]
        #|Debug: |remainder: 0
        #|Debug: |polynomial reduced to 0
        #|Debug: |r ok
        #|Debug: |r: 0
        #|Debug: |verif sum: 0
        #|Debug: |coefficient: [1] 
        #|Debug: |computed
        #|Debug: |time: @[<time>@]s
        #|Debug: |cert ok
        #|Debug: |useless spolynomials: 0
        #|Debug: |useful spolynomials: 1 
        #|Debug: |number of parameters: 0
        #|Debug: |term computed
        #|Debug: |term computed
      ),
    )
  })
}
