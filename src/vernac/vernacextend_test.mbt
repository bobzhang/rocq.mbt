// Tests of vernacextend.mbt / vernactypes.mbt: a command declared as coqpp's
// VERNAC EXTEND declares it ([static_vernac_extend]), parsed through the
// vernacular main entry, classified and interpreted; and the commands of
// g_proofs.mlg / g_obligations.mlg declared at initialisation.

///|
fn vxt_parse(s : String) -> @vernac.VernacExpr raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v.v.expr
    None => fail("\{s}: end of input")
  }
}

///|
fn vxt_extend(
  s : String,
) -> (@vernac.ExtendName, @list.List[@pretyping.RawGenericArgument]) raise {
  match vxt_parse(s) {
    VernacSynterp(VernacExtend(name, args)) => (name, args)
    _ => fail("\{s}: not an extended command")
  }
}

///|
fn vxt_full_state() -> @vernac.FullState {
  {
    prog: @clib.NeList::of_list(@list.List([@vernac.OblState::empty()])),
    proof: None,
    opaque_access: (),
  }
}

///|
/// The value set by the interpretation of the test command.
let vxt_seen : Ref[Int32] = Ref(0)

///|
/// [VERNAC COMMAND EXTEND VxtTestCmd
///  | [ "VxtTestCmd" natural(n) ] => { classify_as_query } -> { seen := n }
///  | [ "VxtTestCmd" "twice" natural(n) ] -> { seen := 2 * n }
///  END] (CLASSIFIED AS SIDEFF), as coqpp generates it.
fn vxt_declare() -> Unit {
  @vernac.Vernacextend::static_vernac_extend(
    plugin=None,
    command="VxtTestCmd",
    classifier=_ => _ => @vernac.Vernacextend::classify_as_sideeff(),
    ignore_kw=false,
    entry?=None,
    [
      @vernac.Vernacextend::ty_ml(
        false,
        @vernac.Vernacextend::ty_terminal(
          "VxtTestCmd",
          @vernac.Vernacextend::ty_non_terminal(
            @parsing.Extend::tuentry(
              @pretyping.Genarg::get_arg_tag(@tactics.wit_natural),
            ),
            @vernac.Vernacextend::ty_nil(),
          ),
        ),
        {
          let coqpp_body = (n : Int32, _ : Unit) => {
            @vernac.Vernactypes::vtdefault(() => vxt_seen.val = n)
          }
          n => {
            _ => {
              atts => {
                () => {
                  coqpp_body(
                    n,
                    @vernac.Attributes::unsupported_attributes(atts),
                  )
                }
              }
            }
          }
        },
        Some(_ => _ => @vernac.Vernacextend::classify_as_query()),
      ),
      @vernac.Vernacextend::ty_ml(
        false,
        @vernac.Vernacextend::ty_terminal(
          "VxtTestCmd",
          @vernac.Vernacextend::ty_terminal(
            "twice",
            @vernac.Vernacextend::ty_non_terminal(
              @parsing.Extend::tuentry(
                @pretyping.Genarg::get_arg_tag(@tactics.wit_natural),
              ),
              @vernac.Vernacextend::ty_nil(),
            ),
          ),
        ),
        {
          let coqpp_body = (n : Int32, _ : Unit) => {
            @vernac.Vernactypes::vtdefault(() => vxt_seen.val = 2 * n)
          }
          n => {
            _ => {
              atts => {
                () => {
                  coqpp_body(
                    n,
                    @vernac.Attributes::unsupported_attributes(atts),
                  )
                }
              }
            }
          }
        },
        None,
      ),
    ],
  )
}

///|
test "static_vernac_extend: parse, classify and interpret" {
  vxt_declare()
  // parsing: the rule index and the raw argument
  let (name, args) = vxt_extend("VxtTestCmd 3.")
  vxt_inspect(name.ext_plugin, content="__")
  vxt_inspect(name.ext_entry, content="VxtTestCmd")
  vxt_inspect(name.ext_index, content="0")
  vxt_inspect(args.length(), content="1")
  let (name2, args2) = vxt_extend("VxtTestCmd twice 5.")
  vxt_inspect(name2.ext_index, content="1")
  // classification: the clause classifier has precedence over the global one
  let cl = @vernac.Vernacextend::get_vernac_classifier(name)(args)(
    @list.List([]),
  )
  assert_true(cl is VtQuery)
  let cl2 = @vernac.Vernacextend::get_vernac_classifier(name2)(args2)(
    @list.List([]),
  )
  assert_true(cl2 is VtSideff(_))
  // interpretation
  let v = @vernac.Vernacextend::type_vernac(name, args, atts=@list.List([]))()
  let _ = @vernac.Vernactypes::run(v, vxt_full_state())
  vxt_inspect(vxt_seen.val, content="3")
  let v2 = @vernac.Vernacextend::type_vernac(name2, args2, atts=@list.List([]))()
  let _ = @vernac.Vernactypes::run(v2, vxt_full_state())
  vxt_inspect(vxt_seen.val, content="10")
  // unsupported attributes
  let msg = try {
    let atts : @vernac.VernacFlags = @list.List([
      @lib.CAst::make(("foo", VernacFlagEmpty)),
    ])
    ignore(@vernac.Vernacextend::type_vernac(name, args, atts~)())
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  }
  vxt_inspect(
    msg,
    content=(
      #|This command does not support this attribute: foo.
      #|[unsupported-attributes,parsing,default]
    ),
  )
}

///|
test "type_vernac: unknown command" {
  let ext : @vernac.ExtendName = {
    ext_plugin: "__",
    ext_entry: "VxtNoSuchCommand",
    ext_index: 0,
  }
  let msg = try {
    ignore(
      @vernac.Vernacextend::type_vernac(
        ext,
        @list.List([]),
        atts=@list.List([]),
      ),
    )
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  }
  vxt_inspect(msg, content="Cannot find vernac command VxtNoSuchCommand.")
  let found = try {
    ignore(@vernac.Vernacextend::get_vernac_classifier(ext))
    true
  } catch {
    _ => false
  }
  assert_false(found)
}

///|
test "g_proofs / g_obligations VERNAC EXTEND commands" {
  let (n, _) = vxt_extend("Optimize Proof.")
  vxt_inspect(n.ext_entry, content="OptimizeProof")
  let (n, _) = vxt_extend("Unshelve.")
  vxt_inspect(n.ext_entry, content="Unshelve")
  let (n, args) = vxt_extend("Derive Inversion_clear foo with (P x).")
  vxt_inspect(n.ext_entry, content="DeriveInversionClear")
  vxt_inspect(n.ext_index, content="1")
  vxt_inspect(args.length(), content="2")
  let (n, _) = vxt_extend("Typeclasses eauto := debug (bfs) 3.")
  vxt_inspect(n.ext_entry, content="Typeclasses_Settings")
  let (n, _) = vxt_extend("Hint Cut [ (_*) foo ] : db.")
  vxt_inspect(n.ext_entry, content="HintCut")
  let (n, _) = vxt_extend("Print Equivalent Keys.")
  vxt_inspect(n.ext_entry, content="Print_keys")
  let (n, _) = vxt_extend("Next Obligation of foo.")
  vxt_inspect(n.ext_entry, content="Obligations")
  vxt_inspect(n.ext_index, content="2")
  let (n, args) = vxt_extend("Obligation 2.")
  vxt_inspect(n.ext_entry, content="Obligations")
  vxt_inspect(n.ext_index, content="1")
  vxt_inspect(args.length(), content="2")
  let (n, _) = vxt_extend("Solve All Obligations.")
  vxt_inspect(n.ext_entry, content="Solve_All_Obligations")
  let (n, _) = vxt_extend("Show Obligation Tactic.")
  vxt_inspect(n.ext_entry, content="Show_Solver")
  // classifiers
  let (n, args) = vxt_extend("Obligation 1.")
  let cl = @vernac.Vernacextend::get_vernac_classifier(n)(args)(@list.List([]))
  assert_true(cl is VtStartProof((DoesntGuaranteeOpacity, Empty)))
  let (n, args) = vxt_extend("Derive Inversion foo with (P x).")
  let cl = @vernac.Vernacextend::get_vernac_classifier(n)(args)(@list.List([]))
  match cl {
    VtSideff((ids, VtLater)) =>
      vxt_inspect(ids.to_array().join(" "), content="foo")
    _ => fail("not a side effect")
  }
}

///|
test "Vernactypes: program and proof state checks" {
  // vtreadproof without an open proof is rejected
  let v = @vernac.Vernactypes::vtreadproof(_ => ())
  let msg = try {
    ignore(@vernac.Vernactypes::run(v, vxt_full_state()))
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  }
  vxt_inspect(
    msg,
    content="Command not supported (No proof-editing in progress).",
  )
  // vtmodifyprogram replaces the top of the program stack
  let seen = Ref(false)
  let v = @vernac.Vernactypes::vtmodifyprogram(pm => {
    seen.val = true
    pm
  })
  let (st, _) = @vernac.Vernactypes::run(v, vxt_full_state())
  assert_true(seen.val)
  assert_true(st.proof is None)
}

///|
/// [inspect] (the package's own [inspect], the port of [Prettyp.inspect],
/// shadows the builtin one in this test file).
fn[T : Show] vxt_inspect(x : T, content~ : String) -> Unit raise {
  assert_eq(x.to_string(), content)
}
