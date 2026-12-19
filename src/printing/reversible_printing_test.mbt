// Tests of the [Printing Reversible Up To ...] flags (reversible_printing.mbt
// and its use by [Printer]).

///|
let pt_rev_started : Ref[Bool] = Ref(false)

///|
/// Declares [Definition pt_zero_c := O.] and the printing-only notation
/// [Notation "'pt_zero'" := pt_zero_c (only printing).], whose printed form
/// cannot be parsed back.
fn pt_rev_setup() -> @kernel.Env raise {
  ignore(pt_setup())
  if !pt_rev_started.val {
    pt_rev_started.val = true
    ignore(@library.Global::add_constant("pt_zero_c", it_def(pt_o())))
    it_push("pt_zero_c", ConstRef(it_kn("pt_zero_c")))
    let ntn = @interp.make_notation_key(
      InConstrEntry,
      @interp.decompose_raw_notation("'pt_zero'").symbols,
    )
    let nenv : @interp.NotationInterpEnv = {
      ninterp_var_type: @sorted_map.SortedMap::empty(),
      ninterp_raw_types: @list.List([]),
    }
    let (nc, _) = @interp.notation_constr_of_glob_constr(
      nenv,
      pt_gref(ConstRef(it_kn("pt_zero_c"))),
    )
    @interp.declare_notation_level(
      ntn,
      ({ notation_entry: InConstrEntry, notation_level: 0, }, @list.List([])),
    )
    @interp.declare_notation(
      (LastLonelyNotation, ntn),
      (@list.List([]), nc),
      ((it_dp(), @kernel.DirPath::empty(), None), "'pt_zero'"),
      use_=OnlyPrinting,
      None,
      None,
    )
    @printing.declare_generic_notation_printing_rules(ntn, {
      notation_printing_reserved: false,
      notation_printing_rules: {
        notation_printing_unparsing: @list.List([UnpTerminal("pt_zero")]),
        notation_printing_level: 0,
      },
    })
  }
  @library.Global::env()
}

///|
test "reversible printing: the ladder of printing flags" {
  let env = pt_rev_setup()
  let c = @kernel.mk_app(pt_s(), [pt_const("pt_zero_c")])
  let flags = pt_flags_with(e => { ..e, raw_literals: true, })
  // without the check, the notation is used
  assert_eq(pt_pr(flags~, env, c), "S pt_zero")
  let key = ["Printing", "Reversible", "Up", "To", "Conversion"]
  let r = {
    @library.set_bool_option_value(key, true)
    defer (@library.set_bool_option_value(key, false) catch { _ => () })
    // "S pt_zero" does not reparse: notations are turned off
    let s1 = pt_pr(flags~, env, c)
    // a reversible printing is kept as is
    let s2 = pt_pr(
      flags~,
      env,
      @kernel.mk_app(pt_const("pt_id"), [it_nat(), pt_o()]),
    )
    let s3 = pt_pr(
      flags~,
      env,
      @kernel.mk_app(pt_const("pt_add"), [pt_o(), pt_o()]),
    )
    (s1, s2, s3)
  }
  // (the notation "x + y" of the tests has no parsing rule in the grammar:
  // "O + O" does not reparse either)
  assert_eq(r, ("S pt_zero_c", "pt_id O", "pt_add O O"))
  // the flags are radio buttons: setting one unsets the others
  @library.set_bool_option_value(key, true)
  @library.set_bool_option_value(
    ["Printing", "Reversible", "Up", "To", "Unification"],
    true,
  )
  @library.set_bool_option_value(key, false)
  let s = pt_pr(flags~, env, c)
  @library.set_bool_option_value(
    ["Printing", "Reversible", "Up", "To", "Unification"],
    false,
  )
  assert_eq(s, "S pt_zero_c")
  assert_eq(pt_pr(flags~, env, c), "S pt_zero")
}
