// Unit tests of Common (renaming, pretty-printing utilities, native
// chars, the registry of languages, the state) and of Table's flags.

///|
fn set_of(l : Array[String]) -> @sorted_set.SortedSet[String] {
  @sorted_set.SortedSet(l)
}

///|
test "common: rename_id and rename_vars" {
  assert_eq(rename_id("x", set_of(["y"])), "x")
  assert_eq(rename_id("x", set_of(["x", "x0"])), "x1")
  // the tail is renamed first; names are lowercased
  let (ids, avoid) = rename_vars(set_of([]), @list.List(["X", "y", "y"])) catch {
    _ => fail("rename_vars")
  }
  assert_eq(ids.to_array(), ["x", "y0", "y"])
  assert_eq(avoid.to_array(), set_of(["x", "y", "y0"]).to_array())
  // dummy binders are kept
  let (ids, _) = rename_vars(set_of([]), @list.List([dummy_name, "a"])) catch {
    _ => fail("rename_vars")
  }
  assert_eq(ids.to_array(), ["_", "a"])
  let tv = rename_tvars(set_of([]), @list.List(["A", "a", "b"])) catch {
    _ => fail("rename_tvars")
  }
  assert_eq(tv.to_array(), ["a", "a0", "b"])
  let (ids, env) = push_vars(
    @list.List(["z"]),
    (@list.List(["w"]), set_of(["z"])),
  ) catch {
    _ => fail("push_vars")
  }
  assert_eq(ids.to_array(), ["z0"])
  assert_eq(get_db_name(1, env), "z0")
  assert_eq(get_db_name(2, env), "w")
}

///|
test "common: pretty-printing utilities" {
  let p = (pp : @lib.Pp) => @lib.string_of_ppcmds(pp)
  let args = @list.List([@lib.str("a"), @lib.str("b")])
  assert_eq(p(pp_apply(@lib.str("f"), false, args)), "f a b")
  assert_eq(p(pp_apply(@lib.str("f"), true, args)), "(f a b)")
  assert_eq(p(pp_apply(@lib.str("f"), true, @list.List([]))), "f")
  assert_eq(p(pp_apply2(@lib.str("f"), false, args)), "(f) a b")
  assert_eq(p(pp_tuple(@lib.str, @list.List(["x", "y"]))), "(x, y)")
  assert_eq(p(pp_tuple(@lib.str, @list.List(["x"]))), "x")
  assert_eq(
    p(
      pp_tuple_light(
        (b, s) => @lib.str(if b { "!" + s } else { s }),
        @list.List(["x"]),
      ),
    ),
    "!x",
  )
  assert_eq(p(pr_binding(@list.List(["a", "b"]))), " a b")
  assert_eq(dottify(@list.List(["", "A", "b"])), "A.b")
  assert_eq(pseudo_qualify(@list.List(["A", "B", "c"])), "A__B__c")
}

///|
test "common: identifier classes" {
  assert_true(begins_with_CoqXX("Coq12_x"))
  assert_true(begins_with_CoqXX("Coq_"))
  assert_true(begins_with_CoqXX("Coq8"))
  assert_false(begins_with_CoqXX("Coq"))
  assert_false(begins_with_CoqXX("Coqa"))
  assert_true(is_upper("Abc"))
  assert_false(is_upper("abc"))
  assert_true(is_lower("_x"))
  assert_eq(uppercase_id("_x") catch { _ => fail("uppercase_id") }, "Rocq__x")
  assert_eq(uppercase_id("abc") catch { _ => fail("uppercase_id") }, "Abc")
  assert_eq(lowercase_prefix(), "rocq")
}

///|
test "common: native chars and strings escapes" {
  assert_eq(com_char_escaped(b'\n'), "\\n")
  assert_eq(com_char_escaped(b'\''), "\\'")
  assert_eq(com_char_escaped(b'"'), "\"")
  assert_eq(com_char_escaped(b'a'), "a")
  assert_eq(com_char_escaped(b'\xC8'), "\\200")
  assert_eq(com_bytes_escaped(b"a\"'\\"), "a\\\"'\\\\")
  // ascii 'A' = 65 = 0b1000001: constructor 1 is true, 2 is false
  let ind : @kernel.Inductive = {
    mind: @kernel.KerPair::make2(MPfile(@kernel.DirPath::make(["T"])), "bool"),
    idx: 0,
  }
  let bit = (b : Bool) => {
    MLcons(
      Tunknown,
      {
        glob: ConstructRef({ ind, idx: if b { 1 } else { 2 }, }),
        inst: InfvInst::empty(),
      },
      @list.List([]),
    )
  }
  let bits = [true, false, false, false, false, false, true, false].map(bit)
  let c = MLcons(Tunknown, test_cons(1), @list.List(bits))
  assert_eq(get_native_char(c), b'A')
  assert_eq(@lib.string_of_ppcmds(pp_native_char(c)), "'A'")
  // [Char.chr] out of range: a noncritical [Invalid_argument] (nine bits,
  // or a constructor index above 2)
  let nine = MLcons(Tunknown, test_cons(1), @list.List([..bits, bit(true)]))
  let e = try get_native_char(nine) |> Ok catch {
    e => Err(e)
  }
  assert_true(e is Err(@clib.InvalidArgument("Char.chr")))
  let third = MLcons(
    Tunknown,
    { glob: ConstructRef({ ind, idx: 3, }), inst: InfvInst::empty(), },
    @list.List([]),
  )
  let e = try
    get_native_char(MLcons(Tunknown, test_cons(1), @list.List([third]))) |> Ok
  catch {
    e => Err(e)
  }
  assert_true(e is Err(@clib.InvalidArgument("Char.chr")))
}

///|
fn test_descr(upper_types : Bool) -> LanguageDescr[State] {
  {
    keywords: set_of(["let"]),
    file_suffix: ".t",
    file_naming: (_, _) => "f",
    preamble: (_, _, _, _, _) => @lib.mt(),
    pp_struct: (_, _) => @lib.mt(),
    sig_suffix: None,
    sig_preamble: (_, _, _, _, _) => @lib.mt(),
    pp_sig: (_, _) => @lib.mt(),
    pp_decl: (_, _) => @lib.mt(),
    unquote: s => s + "'",
    upper_types,
    char_type: None,
    string_type: None,
    modular: false,
    id_of_filename: s => s,
  }
}

///|
test "common: registry of languages" {
  let l = External("common-wbtest")
  assert_false(is_registered_language(l))
  register_language(l, test_descr(true))
  assert_true(is_registered_language(l))
  let saved = lang_ref.val
  lang_ref.val = l
  let d = descr() catch { _ => fail("descr") }
  assert_eq(d.file_suffix, ".t")
  assert_eq(unquote("x") catch { _ => fail("unquote") }, "x'")
  assert_true(upperkind(Type) catch { _ => fail("upperkind") })
  lang_ref.val = External("common-wbtest-missing")
  let msg = try descr() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => ""
  }
  lang_ref.val = saved
  assert_eq(
    msg, "Extraction language common-wbtest-missing is not available (is the plugin providing it loaded?).",
  )
}

///|
test "common: state, visibility and duplicates" {
  let mp = @kernel.ModPath::MPfile(@kernel.DirPath::make(["Top", "Lib"]))
  let s = State::make(modular=true, library=false, keywords=set_of(["let"]))
  assert_true(s.get_modular())
  assert_false(s.get_library())
  assert_eq(s.get_phase(), Impl)
  let s1 = s.set_phase(Pre)
  assert_eq(s1.get_phase(), Pre)
  assert_eq(s.get_phase(), Impl)
  let top = s.with_visibility(mp, @list.List([]), s => s.get_top_visible_mp())
  assert_true(top == mp)
  // the first-level content of an MPfile is recorded in the Impl phase
  s.with_visibility(mp, @list.List([]), s => {
    s.add_visible({ kind: Term, s: "f", }, "f")
  })
  let content = match s.modular {
    Some(mdl) => mdl.get_mpfiles_content(@kernel.DirPath::make(["Top", "Lib"]))
    None => None
  }
  assert_true(content is Some(c) && c.contains({ kind: Term, s: "f", }))
  // duplicates are numbered from 1, with the prefix
  assert_true(s.get_duplicate(mp, "M") is None)
  s.add_duplicate(mp, "M")
  s.add_duplicate(mp, "N")
  assert_eq(s.get_duplicate(mp, "M"), Some("Rocq__1"))
  assert_eq(s.get_duplicate(mp, "N"), Some("Rocq__2"))
  s.reset()
  assert_true(s.get_duplicate(mp, "M") is None)
  assert_eq(s.get_global_ids().to_array(), ["let"])
}

///|
test "common: modular renaming" {
  let s = State::make(modular=true, library=false, keywords=set_of(["let"]))
  assert_eq(modular_rename(s, Term, "x") catch { _ => fail("") }, "x")
  assert_eq(modular_rename(s, Term, "X") catch { _ => fail("") }, "rocq_X")
  assert_eq(modular_rename(s, Term, "let") catch { _ => fail("") }, "rocq_let")
  assert_eq(
    modular_rename(s, Term, "rocq_x") catch {
      _ => fail("")
    },
    "rocq_rocq_x",
  )
  assert_eq(modular_rename(s, Mod, "m") catch { _ => fail("") }, "Rocq_m")
  // first-level modules of a monolithic extraction
  assert_eq(modfstlev_rename(s, "M") catch { _ => fail("") }, "M")
  assert_eq(modfstlev_rename(s, "M") catch { _ => fail("") }, "Rocq_M")
  assert_eq(modfstlev_rename(s, "M") catch { _ => fail("") }, "Rocq0_M")
  assert_eq(modfstlev_rename(s, "m") catch { _ => fail("") }, "Rocq_m")
  assert_eq(modfstlev_rename(s, "m") catch { _ => fail("") }, "Rocq0_m")
}

///|
test "table: optimisation flags" {
  let o = flag_of_int(int_flag_init)
  assert_true(
    o.opt_kill_dum && o.opt_fix_fun && o.opt_case_iot && o.opt_case_idr,
  )
  assert_false(o.opt_case_idg)
  assert_true(
    o.opt_case_cst && o.opt_case_fun && o.opt_case_app && o.opt_let_app,
  )
  assert_false(o.opt_lin_let || o.opt_lin_beta)
  assert_eq(optims(), o)
  assert_eq(flag_of_int(0), flag_of_int(2048))
}
