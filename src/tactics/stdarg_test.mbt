// Tests of stdarg.mbt: witness names, aliases, value tags and the grammar
// entries registered for the witnesses.

///|
fn[R, G, T] stdarg_test_name(wit : @pretyping.GenargType[R, G, T]) -> String {
  @lib.string_of_ppcmds(
    @pretyping.Genarg::pr_argument_type(wit.argument_type()),
  )
}

///|
fn[R, G, T] stdarg_test_parse(
  wit : @pretyping.GenargType[R, G, T],
  s : String,
) -> R raise {
  let e = @parsing.Procq::genarg_grammar(wit)
  @parsing.Procq::parse_string(@parsing.Procq::eoi_entry(e), s)
}

///|
test "stdarg: witness names and aliases" {
  inspect(stdarg_test_name(@tactics.wit_unit), content="unit")
  inspect(stdarg_test_name(@tactics.wit_bool), content="bool")
  inspect(stdarg_test_name(@tactics.wit_int), content="int")
  inspect(stdarg_test_name(@tactics.wit_nat), content="nat")
  inspect(stdarg_test_name(@tactics.wit_string), content="string")
  inspect(stdarg_test_name(@tactics.wit_pre_ident), content="preident")
  inspect(stdarg_test_name(@tactics.wit_int_or_var), content="int_or_var")
  inspect(stdarg_test_name(@tactics.wit_nat_or_var), content="nat_or_var")
  inspect(stdarg_test_name(@tactics.wit_ident), content="ident")
  inspect(stdarg_test_name(@tactics.wit_identref), content="identref")
  inspect(stdarg_test_name(@tactics.wit_hyp), content="hyp")
  inspect(stdarg_test_name(@tactics.wit_ref), content="ref")
  inspect(stdarg_test_name(@tactics.wit_smart_global), content="smart_global")
  inspect(
    stdarg_test_name(@tactics.wit_sort_quality_or_set),
    content="sort_quality_or_set",
  )
  inspect(stdarg_test_name(@tactics.wit_constr), content="constr")
  inspect(stdarg_test_name(@tactics.wit_uconstr), content="uconstr")
  inspect(stdarg_test_name(@tactics.wit_open_constr), content="open_constr")
  inspect(
    stdarg_test_name(@tactics.wit_clause_dft_concl),
    content="clause_dft_concl",
  )
  inspect(stdarg_test_name(@tactics.wit_open_binders), content="open_binders")
  inspect(
    stdarg_test_name(@tactics.wit_generic_tactic),
    content="generic_tactic",
  )
  inspect(stdarg_test_name(@tactics.wit_integer), content="int")
  inspect(stdarg_test_name(@tactics.wit_natural), content="nat")
  inspect(stdarg_test_name(@tactics.wit_preident), content="preident")
  inspect(stdarg_test_name(@tactics.wit_reference), content="ref")
  inspect(stdarg_test_name(@tactics.wit_global), content="ref")
  inspect(stdarg_test_name(@tactics.wit_clause), content="clause_dft_concl")
}

///|
fn[R, G, T] stdarg_test_tag_of(wit : @pretyping.GenargType[R, G, T]) -> String {
  match @pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit)).repr() {
    VBase(s, _) => s
    _ => "?"
  }
}

///|
test "stdarg: value tags" {
  // the values of [int_or_var] are those of [int], ...
  inspect(stdarg_test_tag_of(@tactics.wit_int_or_var), content="int")
  inspect(stdarg_test_tag_of(@tactics.wit_nat_or_var), content="nat")
  inspect(stdarg_test_tag_of(@tactics.wit_hyp), content="ident")
  inspect(stdarg_test_tag_of(@tactics.wit_smart_global), content="ref")
  inspect(stdarg_test_tag_of(@tactics.wit_open_constr), content="constr")
  // ... while the other witnesses have their own value type
  inspect(stdarg_test_tag_of(@tactics.wit_uconstr), content="uconstr")
  inspect(stdarg_test_tag_of(@tactics.wit_bool), content="bool")
  let v = @pretyping.Geninterp::val_inject(
    @pretyping.Geninterp::val_tag(
      @pretyping.Genarg::topwit(@tactics.wit_int_or_var),
    ),
    7,
  )
  let t_int = @pretyping.Geninterp::val_tag(
    @pretyping.Genarg::topwit(@tactics.wit_int),
  )
  inspect(@pretyping.Geninterp::val_project(t_int, v).unwrap(), content="7")
}

///|
test "stdarg: grammar entries" {
  inspect(stdarg_test_parse(@tactics.wit_nat, "42"), content="42")
  inspect(stdarg_test_parse(@tactics.wit_int, "7"), content="7")
  inspect(stdarg_test_parse(@tactics.wit_string, "\"abc\""), content="abc")
  inspect(stdarg_test_parse(@tactics.wit_ident, "foo"), content="foo")
  inspect(stdarg_test_parse(@tactics.wit_pre_ident, "bar"), content="bar")
  inspect(stdarg_test_parse(@tactics.wit_identref, "H").v, content="H")
  inspect(stdarg_test_parse(@tactics.wit_hyp, "H0").v, content="H0")
  inspect(
    @library.string_of_qualid(stdarg_test_parse(@tactics.wit_ref, "A.b")),
    content="A.b",
  )
  let c = stdarg_test_parse(@tactics.wit_constr, "(f x)")
  inspect(c.v is CApp(_, _), content="true")
}
