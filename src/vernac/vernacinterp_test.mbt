// Tests of vernacinterp.mbt (vernac/vernacinterp.ml): sentences parsed
// with the real grammar ([main_entry]), syntactically interpreted
// ([synterp_control]) and interpreted ([Vernacinterp.interp] /
// [interp_entry]); the feedback messages are checked.

///|
/// Start a fresh compilation unit [name] and return the initial state.
fn vint_t_start(name : String) -> @vernac.Vernacstate raise {
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make([name]))
  // a fresh opaque table, as in a fresh process
  @vernac.OpaquesSummary::init()
  @vernac.freeze_full_state()
}

///|
/// An interning function that never finds a library.
fn vint_t_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(@lib.str("vint_t: no library ") + @lib.str(dp.to_string()))
}

///|
/// Runs [f], returning the messages it printed ("Level|text").
fn vint_t_msgs(f : () -> Unit raise) -> Array[String] raise {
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
/// The interpretation state of a test: the current state of the system.
struct VintT {
  mut st : @vernac.Vernacstate
}

///|
/// Parse and interpret the sentence [s] with [Vernacinterp.interp]; return
/// the messages printed.
fn VintT::run(self : VintT, s : String) -> String raise {
  let cmd = match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
  let msgs = vint_t_msgs(() => {
    self.st = @vernac.interp(intern=vint_t_no_intern, st=self.st, cmd)
  })
  msgs.join("\n")
}

///|
/// The error raised by [self.run(s)], printed with its location, if any.
fn VintT::err(self : VintT, s : String) -> String {
  try self.run(s) catch {
    e => {
      let loc = match @lib.Loc::get_loc(e) {
        Some(loc) => "[\{loc.bp}-\{loc.ep}] "
        None => ""
      }
      loc + @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
    }
  } noraise {
    _ => "no error"
  }
}

///|
fn vint_t_new(name : String) -> VintT raise {
  { st: vint_t_start(name), }
}

///|
test "vernacinterp: Inductive, Definition, Check" {
  let t = vint_t_new("VintT1")
  inspect(
    t.run("Inductive nat : Set := O | S (n : nat)."),
    content=(
      #|Info: |nat is defined
      #|Info: |nat_rect is defined
      #|Info: |nat_ind is defined
      #|Info: |nat_rec is defined
      #|Info: |nat_sind is defined
    ),
  )
  inspect(
    t.run("Definition x := S O."),
    content=(
      #|Info: |x is defined
    ),
  )
  inspect(
    t.run("Check x."),
    content=(
      #||x
      #|     : nat
    ),
  )
  inspect(
    t.run("Check (S x)."),
    content=(
      #||S x
      #|     : nat
    ),
  )
  inspect(
    t.run("Print x."),
    content=(
      #||x = S O
      #|     : nat
    ),
  )
}

///|
test "vernacinterp: errors are located and leave the state unchanged" {
  let t = vint_t_new("VintT2")
  inspect(
    t.run("Inductive nat : Set := O | S (n : nat)."),
    content=(
      #|Info: |nat is defined
      #|Info: |nat_rect is defined
      #|Info: |nat_ind is defined
      #|Info: |nat_rec is defined
      #|Info: |nat_sind is defined
    ),
  )
  let before = t.st
  inspect(
    t.err("Definition y := S S."),
    content=(
      #|[18-19] The term "S" has type "forall _ : nat, nat" while it is expected to have type
      #| "nat".
    ),
  )
  // the state of the system was not modified
  assert_true(physical_equal(t.st, before))
  inspect(
    t.err("Check y."),
    content=(
      #|[6-7] The reference y was not found in the current environment.
    ),
  )
  inspect(
    t.run("Definition y := S O."),
    content=(
      #|Info: |y is defined
    ),
  )
}

///|
test "vernacinterp: control flags" {
  let t = vint_t_new("VintT3")
  inspect(
    t.run("Inductive nat : Set := O | S (n : nat)."),
    content=(
      #|Info: |nat is defined
      #|Info: |nat_rect is defined
      #|Info: |nat_ind is defined
      #|Info: |nat_rec is defined
      #|Info: |nat_sind is defined
    ),
  )
  inspect(
    t.run("Fail Definition z := S S."),
    content=(
      #||The command has indeed failed with message:
      #|The term "S" has type "forall _ : nat, nat" while it is expected to have type
      #| "nat".
    ),
  )
  // Fail restores the state: z is not defined
  inspect(
    t.err("Check z."),
    content=(
      #|[6-7] The reference z was not found in the current environment.
    ),
  )
  inspect(
    t.err("Fail Definition z := O."),
    content=(
      #|[0-23] The command has not failed!
    ),
  )
  inspect(
    t.run("Succeed Definition z := O."),
    content=(
      #|Info: |z is defined
    ),
  )
  inspect(
    t.err("Check z."),
    content=(
      #|[6-7] The reference z was not found in the current environment.
    ),
  )
}

///|
test "vernacinterp: proofs" {
  let t = vint_t_new("VintT4")
  inspect(
    t.run("Inductive nat : Set := O | S (n : nat)."),
    content=(
      #|Info: |nat is defined
      #|Info: |nat_rect is defined
      #|Info: |nat_ind is defined
      #|Info: |nat_rec is defined
      #|Info: |nat_sind is defined
    ),
  )
  inspect(t.run("Definition w : nat."), content="")
  inspect(t.run("Proof."), content="")
  inspect(
    t.err("Proof."),
    content=(
      #|[0-6] Multiple "Proof" commands not supported.
    ),
  )
  inspect(
    t.run("Show."),
    content=(
      #||1 goal
      #|  
      #|  ============================
      #|  nat
    ),
  )
  inspect(t.run("Abort."), content="")
  inspect(
    t.err("Show."),
    content=(
      #|[0-5] This command requires an open proof.
    ),
  )
  inspect(t.run("Definition w : nat."), content="")
  inspect(
    t.run("Proof O."),
    content=(
      #|Warning: |"Proof term." is deprecated. Use "Proof. exact term. Qed." instead.
      #|[deprecated-exact-proof,deprecated-since-9.2,deprecated,default]
      #|Info: |w is defined
    ),
  )
  inspect(
    t.run("Print w."),
    content=(
      #||w = O
      #|     : nat
    ),
  )
  inspect(t.run("Lemma w' : nat."), content="")
  inspect(
    t.run("Admitted."),
    content=(
      #|Warning: |This interactive proof is not started by the "Proof" command.
      #|[missing-proof-command,fragile,default]
      #|Info: |w' is declared
    ),
  )
  inspect(
    t.run("Print Assumptions w'."),
    content=(
      #||Axioms:
      #|w' : nat
    ),
  )
  inspect(
    t.err("Qed."),
    content=(
      #|[0-4] Command not supported (No proof-editing in progress).
    ),
  )
}

///|
test "vernacinterp: interp_entry" {
  let t = vint_t_new("VintT5")
  let cmd = match
    @parsing.Procq::parse_string(
      @vernac.main_entry(None),
      "Inductive bool : Set := true | false.",
    ) {
    Some(cmd) => cmd
    None => fail("end of input")
  }
  @vernac.unfreeze_full_state(t.st)
  let entry = @vernac.synterp_control(intern=vint_t_no_intern, cmd)
  let msgs = vint_t_msgs(() => {
    let interp = @vernac.interp_entry(st=t.st, entry)
    t.st = { synterp: @vernac.VernacstateSynterp::freeze(), interp, }
  })
  inspect(
    msgs.join("\n"),
    content=(
      #|Info: |bool is defined
      #|Info: |bool_rect is defined
      #|Info: |bool_ind is defined
      #|Info: |bool_rec is defined
      #|Info: |bool_sind is defined
    ),
  )
  inspect(
    t.run("Check true."),
    content=(
      #||true
      #|     : bool
    ),
  )
}

///|
test "vernacinterp: fs_intern on a missing library" {
  ignore(vint_t_start("VintT6"))
  let msg = try
    ignore(@vernac.fs_intern(@kernel.DirPath::make(["Lib", "VintTNoSuch"])))
  catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  } noraise {
    _ => "no error"
  }
  inspect(
    msg,
    content=(
      #|Cannot load Lib.VintTNoSuch: no physical path bound to Lib
      #|
    ),
  )
}

///|
/// The source files of the Load test.
let vint_t_files : Map[String, String] = {
  "/vint/ok.v": "Definition q := O.\nCheck q.\n",
  "/vint/open.v": "Lemma open_lemma : nat.\n",
  "/vint/bad.v": "Definition q2 := O.\nCheck nope.\n",
  "/vint/ok2.v": "Definition q3 := S O.\n",
}

///|
fn vint_t_install_files() -> Unit {
  let is_dir = (p : String) => p == "/" || p == "/vint"
  @vernac.set_file_system({
    getcwd: () => "/",
    chdir: p => {
      if !is_dir(p) {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    file_exists: p => is_dir(p) || vint_t_files.contains(p),
    is_directory: p => {
      if is_dir(p) {
        true
      } else if vint_t_files.contains(p) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      if p == "/vint" {
        vint_t_files
        .keys()
        .map(f => f.unsafe_substring(start=6, end=f.length()))
        .to_array()
      } else {
        []
      }
    },
    stat: _ => raise @vernac.UnixError("stat"),
  })
  @vernac.set_source_file_reader(f => {
    match vint_t_files.get(f) {
      Some(s) => s
      None => @lib.user_err(@lib.str("vint_t: no file ") + @lib.str(f))
    }
  })
}

///|
test "vernacinterp: Load" {
  let t = vint_t_new("VintT7")
  vint_t_install_files()
  ignore(t.run("Inductive nat : Set := O | S (n : nat)."))
  inspect(
    t.run("Load \"/vint/ok.v\"."),
    content=(
      #||q
      #|     : nat
    ),
  )
  inspect(
    t.run("Check q."),
    content=(
      #||q
      #|     : nat
    ),
  )
  inspect(
    t.err("Load \"/vint/open.v\"."),
    content=(
      #|[0-20] Files processed by Load cannot leave open proofs.
    ),
  )
  inspect(
    t.err("Check open_lemma."),
    content=(
      #|[6-16] The reference open_lemma was not found in the current environment.
    ),
  )
  inspect(
    t.err("Load \"/vint/bad.v\"."),
    content=(
      #|[0-19] The reference nope was not found in the current environment.
    ),
  )
  inspect(
    t.err("Check q2."),
    content=(
      #|[6-8] The reference q2 was not found in the current environment.
    ),
  )
  inspect(
    t.run("Load Verbose \"/vint/ok2\"."),
    content=(
      #|Info: |q3 is defined
    ),
  )
}
