// Tests of synterp.mbt: the syntactic interpretation of parsed commands
// (Module / End / Section / Notation / Set / Import / Require / Fail /
// attributes), through [Pvernac.main_entry] and [synterp_control].

///|
/// The header of a feedback message of the given level (warnings only).
fn synt_level(lvl : @lib.FeedbackLevel) -> String {
  match lvl {
    Warning => "Warning: "
    _ => ""
  }
}

///|
fn synt_fresh(name : String) -> Unit raise {
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make([name]))
}

///|
fn synt_intern(
  _ : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  fail("no library can be interned in these tests")
}

///|
fn synt_parse(s : String) -> @vernac.VernacControl raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
}

///|
fn synt_run(s : String) -> @vernac.VernacControlEntry raise {
  @vernac.synterp_control(intern=synt_intern, synt_parse(s))
}

///|
fn synt_entry(s : String) -> @vernac.SynterpEntry raise {
  match synt_run(s).v.expr {
    VernacSynterp(e) => e
    VernacSynPure(_) => fail("\{s}: unexpected synpure command")
  }
}

///|
fn synt_err(f : () -> Unit raise) -> String {
  f() catch {
    e => return @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  "no error"
}

///|
fn synt_messages(f : () -> Unit raise) -> Array[String] raise {
  let msgs = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(synt_level(lvl) + @lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  f()
  msgs
}

///|
test "synterp: modules and sections" {
  synt_fresh("SynT")
  guard synt_entry("Module M.")
    is EVernacDefineModule(None, lid, args, argsexport, _, expr) else {
    fail("Module M.: unexpected entry")
  }
  assert_eq(lid.v, "M")
  assert_true(args.is_empty())
  assert_true(argsexport.is_empty())
  assert_true(expr.is_empty())
  // the module is opened in the synterp lib stack
  assert_true(
    @library.LibSynterp::find_opening_node("M") is OpenedModule(false, _, _, _),
  )
  guard synt_entry("End M.") is EVernacEndSegment(lid) else {
    fail("End M.: unexpected entry")
  }
  assert_eq(lid.v, "M")
  // Module types
  guard synt_entry("Module Type T.")
    is EVernacDeclareModuleType(lid, _, _, _, _) else {
    fail("Module Type T.: unexpected entry")
  }
  assert_eq(lid.v, "T")
  assert_true(synt_entry("End T.") is EVernacEndSegment(_))
  // Sections
  assert_true(synt_entry("Section S.") is EVernacBeginSection({ v: "S", .. }))
  assert_true(@library.Lib::sections_are_opened())
  assert_eq(
    synt_err(() => ignore(synt_run("Module X."))),
    "Modules and Module Types are not allowed inside sections.",
  )
  assert_eq(
    synt_err(() => ignore(synt_run("Module Type X."))),
    "Modules and Module Types are not allowed inside sections.",
  )
  assert_true(synt_entry("End S.") is EVernacEndSegment(_))
  assert_false(@library.Lib::sections_are_opened())
}

///|
test "synterp: functor arguments cannot be imported in a definition" {
  synt_fresh("SynF")
  assert_eq(
    synt_err(() => ignore(synt_run("Module F (Import X : T) := M."))),
    "Arguments of a functor definition can be imported only if the definition is interactive. Remove the \"Export\" and \"Import\" keywords from every functor argument.",
  )
  assert_eq(
    synt_err(() => ignore(synt_run("Declare Module F (Import X : T) : T."))),
    "Arguments of a functor declaration cannot be exported. Remove the \"Export\" and \"Import\" keywords from every functor argument.",
  )
}

///|
test "synterp: Import of an unknown module" {
  synt_fresh("SynI")
  assert_eq(
    synt_err(() => ignore(synt_run("Import Unknown."))),
    "Cannot find module Unknown",
  )
  assert_eq(
    synt_err(() => ignore(synt_run("Import (notations) Unknown(foo)."))),
    "Cannot combine importing by categories and importing by names.",
  )
}

///|
test "synterp: Set and Unset at the synterp stage" {
  synt_fresh("SynO")
  guard synt_entry("Set Default Timeout 7.")
    is EVernacSetOption(export_=false, key~, ..) else {
    fail("unexpected entry")
  }
  assert_eq(key, ["Default", "Timeout"])
  assert_eq(@vernac.from_syntax(@list.List([])).length(), 1)
  ignore(synt_run("Unset Default Timeout."))
  assert_eq(@vernac.from_syntax(@list.List([])).length(), 0)
  // the legacy "Export Set" syntax
  let msgs = synt_messages(() => {
    ignore(synt_run("Export Set Default Timeout 7."))
    ignore(synt_run("Unset Default Timeout."))
  })
  assert_eq(msgs, [
    "Warning: Syntax \"Export Set\" is deprecated, use the attribute syntax \"#[export] Set\"\ninstead. [legacy-export-set,deprecated-since-8.18,deprecated,default]",
  ])
}

///|
test "synterp: Fail" {
  synt_fresh("SynFail")
  let msgs = synt_messages(() => {
    let e = synt_run("Fail Module Type X := Unknown.")
    // the failure produced a noop entry with no remaining control
    assert_true(e.v.expr is VernacSynterp(EVernacNoop))
    assert_true(e.v.control.is_empty())
  })
  assert_eq(msgs.length(), 1)
  assert_true(
    msgs[0].has_prefix("The command has indeed failed with message:\n"),
  )
  // a successful command under Fail keeps its control flag (and the state
  // is restored)
  let e = synt_run("Fail Section S.")
  assert_eq(e.v.control.length(), 1)
  assert_false(@library.Lib::sections_are_opened())
  assert_true(e.v.expr is VernacSynterp(EVernacBeginSection(_)))
}

///|
test "synterp: notations" {
  synt_fresh("SynN")
  // the grammar extensions are global to the test binary: restore it
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  assert_true(
    synt_entry(
      "Reserved Notation \"x +++ y\" (at level 50, left associativity).",
    )
    is EVernacNoop,
  )
  assert_true(synt_entry("Declare Custom Entry synt_entry.") is EVernacNoop)
  guard synt_entry("Local Notation \"x **** y\" := (x y) (at level 40).")
    is EVernacNotation(local_~, ..) else {
    fail("unexpected entry")
  }
  assert_eq(local_, true)
}

///|
test "synterp: Require From Coq" {
  synt_fresh("SynR")
  let mut err = ""
  let msgs = synt_messages(() => {
    err = synt_err(() => ignore(synt_run("From Coq Require Import Foo.")))
  })
  assert_eq(msgs, [
    "Warning: \"From Coq\" has been replaced by \"From Stdlib\".\n[deprecated-from-Coq,deprecated-since-9.0,deprecated,default]",
  ])
  assert_eq(
    err, "Cannot find a physical path bound to logical path Foo with prefix Stdlib.",
  )
  // warnings attribute
  let msgs = synt_messages(() => {
    err = synt_err(() => {
      ignore(
        synt_run("#[warnings=\"-deprecated-from-Coq\"] From Coq Require Foo."),
      )
    })
  })
  assert_eq(msgs, [])
  assert_eq(
    err, "Cannot find a physical path bound to logical path Foo with prefix Stdlib.",
  )
}

///|
test "synterp: unsupported attributes" {
  synt_fresh("SynA")
  let e = synt_err(() => ignore(synt_run("#[local] Proof Mode \"Classic\".")))
  // unsupported-attributes is a warning turned into an error by default
  assert_eq(
    e, "This command does not support this attribute: local.\n[unsupported-attributes,parsing,default]",
  )
  assert_true(synt_entry("Proof Mode \"Classic\".") is EVernacNoop)
}

///|
test "synterp: synpure commands are unchanged" {
  synt_fresh("SynP")
  assert_true(
    synt_run("Check foo.").v.expr is VernacSynPure(VernacCheckMayEval(_, _, _)),
  )
  assert_eq(
    @vernac.Synterp::get_default_proof_mode(),
    @vernac.get_default_proof_mode(),
  )
}
