// White-box tests of tacentries.mbt: the parsing of the entry names of
// Tactic Notation ("ne_constr_list_sep", "tactic3", ...) and the helpers
// emulating OCaml's [int_of_string] and [Printf.sprintf "%08X"].

///|
fn tent_test_show_symbol(s : @parsing.UserSymbol[String]) -> String {
  match s {
    Ulist1(e) => "Ulist1(" + tent_test_show_symbol(e) + ")"
    Ulist1sep(e, sep) =>
      "Ulist1sep(" + tent_test_show_symbol(e) + ", " + sep + ")"
    Ulist0(e) => "Ulist0(" + tent_test_show_symbol(e) + ")"
    Ulist0sep(e, sep) =>
      "Ulist0sep(" + tent_test_show_symbol(e) + ", " + sep + ")"
    Uopt(e) => "Uopt(" + tent_test_show_symbol(e) + ")"
    Uentry(s) => "Uentry(" + s + ")"
    Uentryl(s, n) => "Uentryl(" + s + ", " + n.to_string() + ")"
  }
}

///|
fn tent_test_parse(s : String, sep : String?) -> String {
  tent_test_show_symbol(tent_parse_user_entry(None, s, sep)) catch {
    e => "error: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
test "tacentries: parse_user_entry" {
  inspect(tent_test_parse("constr", None), content="Uentry(constr)")
  inspect(tent_test_parse("constr5", None), content="Uentryl(constr, 5)")
  inspect(tent_test_parse("constr201", None), content="Uentry(constr201)")
  inspect(tent_test_parse("tactic3", None), content="Uentryl(tactic, 3)")
  inspect(tent_test_parse("tactic6", None), content="Uentry(tactic6)")
  inspect(tent_test_parse("tactic", None), content="Uentry(tactic)")
  inspect(
    tent_test_parse("open_constr0x10", None),
    content="Uentryl(open_constr, 16)",
  )
  inspect(tent_test_parse("uconstr1_0", None), content="Uentryl(uconstr, 10)")
  inspect(tent_test_parse("uconstr+7", None), content="Uentryl(uconstr, 7)")
  inspect(tent_test_parse("uconstr-1", None), content="Uentry(uconstr-1)")
  inspect(
    tent_test_parse("ne_constr_list", None),
    content="Ulist1(Uentry(constr))",
  )
  inspect(
    tent_test_parse("ne_ident_list_sep", Some(",")),
    content="Ulist1sep(Uentry(ident), ,)",
  )
  inspect(
    tent_test_parse("hyp_list_sep", Some(";")),
    content="Ulist0sep(Uentry(hyp), ;)",
  )
  inspect(
    tent_test_parse("tactic2_list_opt", None),
    content="Uopt(Ulist0(Uentryl(tactic, 2)))",
  )
  inspect(
    tent_test_parse("ne_constr_list_sep", None),
    content="error: Missing separator.",
  )
  inspect(
    tent_test_parse("constr_list", Some(",")),
    content="error: Separator is only for arguments with suffix _list_sep.",
  )
  inspect(
    tent_test_parse("constr3", Some(",")),
    content="error: Separator is only for arguments with suffix _list_sep.",
  )
  inspect(
    tent_test_parse("ident", Some(",")),
    content="error: Separator is only for arguments with suffix _list_sep.",
  )
  // "_list" alone has an empty base name: an entry name
  inspect(tent_test_parse("_list", None), content="Uentry(_list)")
}

///|
test "tacentries: int_of_string and %08X" {
  inspect(tent_int_of_string("12").unwrap_or(-1), content="12")
  inspect(tent_int_of_string("").unwrap_or(-1), content="-1")
  inspect(tent_int_of_string("_1").unwrap_or(-1), content="-1")
  inspect(tent_int_of_string("1_").unwrap_or(-1), content="1")
  inspect(tent_int_of_string("0b101").unwrap_or(-1), content="5")
  inspect(tent_int_of_string("0o17").unwrap_or(-1), content="15")
  inspect(tent_int_of_string("0u42").unwrap_or(-1), content="42")
  inspect(tent_int_of_string("0x").unwrap_or(-1), content="-1")
  inspect(tent_int_of_string("1a").unwrap_or(-1), content="-1")
  inspect(
    tent_int_of_string("99999999999999999999999").unwrap_or(-1),
    content="-1",
  )
  inspect(tent_hex08(0), content="00000000")
  inspect(tent_hex08(0x7FFFFFFF), content="7FFFFFFF")
  inspect(tent_hex08(0xABC), content="00000ABC")
}

///|
test "tacentries: clause and shape of a TACTIC EXTEND signature" {
  let constr_tag = @pretyping.Genarg::get_arg_tag(@tactics.wit_constr)
  let sig_ = Tacentries::ty_ident(
    "foo",
    Tacentries::ty_arg(
      @parsing.Extend::tuentry(constr_tag),
      Tacentries::ty_arg(
        @parsing.Extend::tulist1(@parsing.Extend::tuentry(constr_tag)),
        Tacentries::ty_nil(),
      ),
    ),
  )
  let shape = sig_.items
    .to_array()
    .map(i => {
      match i {
        SigIdent(s) => "ident " + s
        SigArg(_, b) => "arg " + b.to_string()
      }
    })
  inspect(shape.join(","), content="ident foo,arg true,arg false")
  inspect(tent_only_constr(sig_.items), content="false")
  inspect(
    tent_mk_sign_vars(1, sig_.items)
    .to_array()
    .map(n => n.to_string())
    .join(","),
    content="$1,$2",
  )
}
