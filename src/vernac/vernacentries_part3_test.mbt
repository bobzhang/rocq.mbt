// Tests of vernacentries_part3.mbt / vernacentries_part4.mbt
// (vernac/vernacentries.ml, lines 1462-3117): real sentences parsed with
// the vernacular grammar and run through [translate_vernac] by
// [Vernacinterp.interp]; the feedback messages are checked.

///|
fn ve3_t_msgs(f : () -> Unit raise) -> Array[String] raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(lvl.prefix() + "|" + @lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  f()
  msgs
}

///|
fn ve3_t_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("ve3_t: no library ") + @lib.str(dp.to_string()))
}

///|
struct Ve3T {
  mut st : @vernac.Vernacstate
}

///|
fn ve3_t_new(name : String) -> Ve3T raise {
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make([name]))
  // a fresh opaque table, as in a fresh process
  @vernac.OpaquesSummary::init()
  { st: @vernac.freeze_full_state(), }
}

///|
fn Ve3T::run(self : Ve3T, s : String) -> String raise {
  let cmd = match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
  let msgs = ve3_t_msgs(() => {
    self.st = @vernac.interp(intern=ve3_t_no_intern, st=self.st, cmd)
  })
  msgs.join("\n")
}

///|
fn Ve3T::err(self : Ve3T, s : String) -> String {
  try self.run(s) catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  } noraise {
    _ => "no error"
  }
}

///|
fn Ve3T::nat(self : Ve3T) -> Unit raise {
  ignore(self.run("Inductive nat : Set := O | S (n : nat)."))
}

///|
test "vernacentries part3: sections and variables" {
  let t = ve3_t_new("Ve3T1")
  t.nat()
  inspect(t.run("Section Sec."), content="")
  inspect(
    t.run("Variable n : nat."),
    content=(
      #|Info: |n is declared
    ),
  )
  inspect(
    t.run("Definition f := S n."),
    content=(
      #|Info: |f is defined
    ),
  )
  inspect(
    t.run("Check f."),
    content=(
      #||f
      #|     : nat
    ),
  )
  inspect(
    t.err("End Other."),
    content=(
      #|Last block to end has name Sec.
    ),
  )
  inspect(t.run("End Sec."), content="")
  inspect(
    t.run("Check f."),
    content=(
      #||f
      #|     : forall _ : nat, nat
    ),
  )
  inspect(
    t.err("Check n."),
    content=(
      #|The reference n was not found in the current environment.
    ),
  )
  inspect(
    t.err("End Sec."),
    content=(
      #|There is nothing to end.
    ),
  )
}

///|
test "vernacentries part3: modules" {
  let t = ve3_t_new("Ve3T2")
  t.nat()
  inspect(
    t.run("Module M."),
    content=(
      #|Info: |Interactive Module M started
    ),
  )
  inspect(
    t.run("Definition a := O."),
    content=(
      #|Info: |a is defined
    ),
  )
  inspect(
    t.run("End M."),
    content=(
      #|Info: |Module M is defined
    ),
  )
  inspect(
    t.run("Check M.a."),
    content=(
      #||M.a
      #|     : nat
    ),
  )
  inspect(
    t.err("Check a."),
    content=(
      #|The reference a was not found in the current environment.
    ),
  )
  inspect(t.run("Import M."), content="")
  inspect(
    t.run("Check a."),
    content=(
      #||a
      #|     : nat
    ),
  )
  inspect(
    t.run("Module Type T."),
    content=(
      #|Info: |Interactive Module Type T started
    ),
  )
  inspect(
    t.run("Parameter p : nat."),
    content=(
      #|Info: |p is declared
    ),
  )
  inspect(
    t.run("End T."),
    content=(
      #|Info: |Module Type T is defined
    ),
  )
  inspect(
    t.run("Module N : T."),
    content=(
      #|Info: |Interactive Module N started
    ),
  )
  inspect(
    t.run("Definition p := S O."),
    content=(
      #|Info: |p is defined
    ),
  )
  inspect(
    t.run("End N."),
    content=(
      #|Info: |Module N is defined
    ),
  )
  inspect(
    t.run("Print N."),
    content=(
      #||Module N : T := Struct Definition p : nat. End
    ),
  )
  inspect(
    t.run("Print Module Type T."),
    content=(
      #||Module Type T = Sig Parameter p : nat. End
    ),
  )
  inspect(
    t.err("Import NoSuchModule."),
    content=(
      #|Cannot find module NoSuchModule
    ),
  )
  inspect(
    t.err("End N."),
    content=(
      #|There is nothing to end.
    ),
  )
}

///|
test "vernacentries part3: options" {
  let t = ve3_t_new("Ve3T3")
  inspect(
    t.run("Test Printing Width."),
    content=(
      #||Current value of Printing Width is 78
    ),
  )
  inspect(t.run("Set Printing Width 60."), content="")
  inspect(
    t.run("Test Printing Width."),
    content=(
      #||Current value of Printing Width is 60
    ),
  )
  inspect(t.run("Unset Printing Width."), content="")
  inspect(
    t.run("Test Printing Width."),
    content=(
      #||Current value of Printing Width is 78
    ),
  )
  inspect(
    t.run("Test Silent."),
    content=(
      #||Silent is off
    ),
  )
  inspect(t.run("Unset Universe Checking."), content="")
  inspect(
    t.run("Test Universe Checking."),
    content=(
      #||Universe Checking is off
    ),
  )
  inspect(t.run("Set Universe Checking."), content="")
  inspect(
    t.run("Set No Such Option."),
    content=(
      #|Warning: |There is no flag or option with this name: "No Such Option".
      #|[unknown-option,default]
    ),
  )
  inspect(
    t.run("Set Debug \"+\"."),
    content=(
      #|Warning: |There is no debug flag "+". [unknown-debug-flag,default]
    ),
  )
}

///|
test "vernacentries part4: Locate, About, Print" {
  let t = ve3_t_new("Ve3T4")
  t.nat()
  inspect(
    t.run("Definition x := O."),
    content=(
      #|Info: |x is defined
    ),
  )
  inspect(
    t.run("Locate x."),
    content=(
      #||Constant Ve3T4.x
    ),
  )
  inspect(
    t.run("Locate nat."),
    content=(
      #||Inductive Ve3T4.nat
    ),
  )
  inspect(
    t.run("Locate Module Ve3T4."),
    content=(
      #||Open Module Ve3T4
    ),
  )
  inspect(
    t.run("Locate y."),
    content=(
      #||No object of basename y
    ),
  )
  inspect(
    t.run("About x."),
    content=(
      #||x : nat
      #|
      #|x is not universe polymorphic
      #|x is transparent
      #|Expands to: Constant Ve3T4.x
      #|Declared in toplevel input, characters 11-12
    ),
  )
  inspect(
    t.run("Print nat."),
    content=(
      #||Inductive nat : Set :=  O : nat | S : forall _ : nat, nat.
      #|
      #|Arguments S n
    ),
  )
  inspect(
    t.run("Print Assumptions x."),
    content=(
      #||Closed under the global context
    ),
  )
  inspect(
    t.run("Print Hint *."),
    content=(
      #||
    ),
  )
}

///|
test "vernacentries part4: proof management" {
  let t = ve3_t_new("Ve3T5")
  t.nat()
  inspect(
    t.err("Show."),
    content=(
      #|This command requires an open proof.
    ),
  )
  inspect(
    t.err("Guarded."),
    content=(
      #|Command not supported (No proof-editing in progress).
    ),
  )
  inspect(t.run("Lemma l : nat."), content="")
  inspect(
    t.run("Show."),
    content=(
      #||1 goal
      #|  
      #|  ============================
      #|  nat
    ),
  )
  inspect(
    t.run("Unfocused."),
    content=(
      #||The proof is indeed fully unfocused.
    ),
  )
  inspect(
    t.run("Focus 1."),
    content=(
      #|Warning: |This interactive proof is not started by the "Proof" command.
      #|[missing-proof-command,fragile,default]
    ),
  )
  inspect(
    t.err("Unfocused."),
    content=(
      #|The proof is not fully unfocused.
    ),
  )
  inspect(t.run("Unfocus."), content="")
  inspect(
    t.err("Focus 0."),
    content=(
      #|Invalid goal number: 0. Goal numbering starts with 1.
    ),
  )
  inspect(
    t.run("Guarded."),
    content=(
      #||The condition holds up to here.
    ),
  )
  inspect(
    t.run("Validate Proof."),
    content=(
      #||No issues found.
    ),
  )
  inspect(
    t.run("Show Proof."),
    content=(
      #||?Goal
    ),
  )
  inspect(
    t.run("Proof O."),
    content=(
      #|Warning: |"Proof term." is deprecated. Use "Proof. exact term. Qed." instead.
      #|[deprecated-exact-proof,deprecated-since-9.2,deprecated,default]
      #|Info: |l is defined
    ),
  )
  inspect(
    t.run("Print l."),
    content=(
      #||l = O
      #|     : nat
    ),
  )
}

///|
test "vernacentries part4: Register, Comments, Reserve" {
  let t = ve3_t_new("Ve3T6")
  t.nat()
  inspect(
    t.err("Register O as kernel.ind_foo."),
    content=(
      #|Register: unknown identifier “ind_foo” in the "kernel" namespace.
    ),
  )
  inspect(
    t.err("Register O as kernel.ind_bool."),
    content=(
      #|Register in kernel: expecting an inductive type.
    ),
  )
  inspect(
    t.err("Register Inline nat."),
    content=(
      #|Register Inline: expecting a constant.
    ),
  )
  inspect(
    t.run("Comments \"hello\" 3."),
    content=(
      #|Info: |Comments ok
      #|
    ),
  )
  inspect(t.run("Implicit Type n : nat."), content="")
  inspect(
    t.run("Hint Resolve O : ve3db."),
    content=(
      #|Warning: |Implicitly declaring hint databases is deprecated. Please explicitly create
      #|"ve3db" [implicit-create-hint-db,deprecated-since-9.2,deprecated,default]
    ),
  )
  inspect(
    t.run("Print HintDb ve3db."),
    content=(
      #||Non-discriminated database
      #|Unfoldable variable definitions: none
      #|Unfoldable constant definitions: none
      #|Unfoldable projection definitions: none
      #|Cut: emp
      #|For any goal ->   
      #|For nat ->   exact O (cost 0, pattern nat, id 0)
      #|
    ),
  )
}

///|
test "vernacentries part3: Require, Eval, Strategy, Hints, abbreviations" {
  let t = ve3_t_new("Ve3T7")
  t.nat()
  inspect(
    t.err("Require Ve3NoSuchLib."),
    content=(
      #|Cannot find a physical path bound to logical path Ve3NoSuchLib.
    ),
  )
  inspect(
    t.run("Definition two := S (S O)."),
    content=(
      #|Info: |two is defined
    ),
  )
  inspect(
    t.run("Eval cbv in two."),
    content=(
      #||     = S (S O)
      #|     : nat
    ),
  )
  inspect(
    t.run("Eval lazy delta [two] in two."),
    content=(
      #||     = S (S O)
      #|     : nat
    ),
  )
  inspect(t.run("Opaque two."), content="")
  inspect(
    t.run("Print Strategy two."),
    content=(
      #||two : opaque
    ),
  )
  inspect(t.run("Strategy 10 [two]."), content="")
  inspect(
    t.run("Print Strategy two."),
    content=(
      #||two : level 10
    ),
  )
  inspect(t.run("Transparent two."), content="")
  inspect(
    t.run("Print Strategy two."),
    content=(
      #||two : transparent
    ),
  )
  inspect(t.run("Declare Reduction myred := cbv delta."), content="")
  inspect(
    t.run("Eval myred in two."),
    content=(
      #||     = S (S O)
      #|     : nat
    ),
  )
  inspect(t.run("Create HintDb ve3db2."), content="")
  inspect(t.run("Hint Resolve O : ve3db2."), content="")
  inspect(t.run("Remove Hints O : ve3db2."), content="")
  inspect(
    t.run("Notation zero := O."),
    content=(
      #|Warning: |Use of "Notation" keyword for abbreviations is deprecated, use "Abbreviation"
      #|instead. [notation-for-abbreviation,deprecated-since-9.2,deprecated,default]
    ),
  )
  inspect(
    t.run("Check zero."),
    content=(
      #||zero
      #|     : nat
    ),
  )
  inspect(t.run("Generalizable Variables n."), content="")
  inspect(t.run("Generalizable No Variables."), content="")
  inspect(t.run("Section S."), content="")
  inspect(
    t.run("Variable v : nat."),
    content=(
      #|Info: |v is declared
    ),
  )
  inspect(
    t.run("Let w := S v."),
    content=(
      #|Info: |w is defined
    ),
  )
  inspect(t.run("Collection vs := v."), content="")
  inspect(t.run("End S."), content="")
}
