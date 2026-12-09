///|
test "goptions: bool option declare / set / get" {
  lt_ensure_started()
  let key = ["Test", "Goptions", "Flag"]
  let g = @library.declare_bool_option_and_ref(key~, value=false)
  assert_false((g.get)())
  @library.set_bool_option_value(key, true)
  assert_true((g.get)())
  match @library.get_option_value(key) {
    Some(read) => assert_eq(read(), BoolValue(true))
    None => fail("option not found")
  }
  @library.unset_option_value_gen(key)
  assert_false((g.get)())
  // A flag does not take a value
  let err = try {
    @library.set_int_option_value(key, Some(3))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(err)
  // Declaring twice is an error
  let dup = try {
    ignore(@library.declare_bool_option_and_ref(key~, value=true))
    false
  } catch {
    @lib.UserError(_) => true
  }
  assert_true(dup)
}

///|
test "goptions: int / string options and summary" {
  lt_ensure_started()
  let ikey = ["Test", "Goptions", "Int"]
  let skey = ["Test", "Goptions", "String"]
  let nkey = ["Test", "Goptions", "Nat"]
  let gi = @library.declare_int_option_and_ref(key=ikey, value=3)
  let gs = @library.declare_stringopt_option_and_ref(key=skey, value=None)
  let gn = @library.declare_nat_option_and_ref(key=nkey, value=1)
  assert_eq((gi.get)(), 3)
  let frozen = @library.InterpFrozen::freeze_summaries()
  @library.set_int_option_value(ikey, Some(10))
  @library.set_string_option_value(skey, "hello")
  assert_eq((gi.get)(), 10)
  assert_eq((gs.get)(), Some("hello"))
  // Unsetting an int option restores its default
  @library.unset_option_value_gen(ikey)
  assert_eq((gi.get)(), 3)
  @library.set_int_option_value(ikey, Some(11))
  // Type errors
  let bad = try {
    @library.set_string_option_value(ikey, "x")
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(bad)
  let neg = try {
    @library.set_int_option_value(nkey, Some(-1))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(neg)
  assert_eq((gn.get)(), 1)
  // Stage filtering: an Interp option is not set at stage Synterp
  @library.set_int_option_value(stage=Synterp, ikey, Some(99))
  assert_eq((gi.get)(), 11)
  // Backtracking
  frozen.unfreeze_summaries()
  assert_eq((gi.get)(), 3)
  assert_eq((gs.get)(), None)
  // Unknown options only warn
  @library.set_bool_option_value(["Test", "Goptions", "Unknown"], true)
  assert_true(
    @library.get_option_value(["Test", "Goptions", "Unknown"]) is None,
  )
  let tables = @library.get_tables()
  assert_true(
    tables.iter().any(t => t.0 == ikey && t.1.opt_value == IntValue(Some(3))),
  )
  let printed = @lib.string_of_ppcmds(@library.print_tables())
  assert_true(printed.contains("Test Goptions Int: 3"))
}

///|
test "goptions: append-only option" {
  lt_ensure_started()
  let v = Ref("a")
  @library.declare_append_only_option(sep=",", {
    optstage: Interp,
    optdepr: None,
    optkey: ["Test", "Goptions", "Append"],
    optread: () => v.val,
    optwrite: x => v.val = x,
  })
  @library.set_string_option_value(["Test", "Goptions", "Append"], "b")
  @library.set_string_option_value(["Test", "Goptions", "Append"], "c")
  assert_eq(v.val, "a,b,c")
}

///|
test "goptions: string tables" {
  lt_ensure_started()
  let key = ["Test", "Table"]
  let t = @library.make_string_table(key~, title="Test table", member_message=(
    s,
    b,
  ) => @lib.str(s + (if b { " in" } else { " out" })))
  assert_false(t.active("foo"))
  t.set(Local, "foo", true)
  assert_true(t.active("foo"))
  let env = @kernel.Env::empty()
  let tbl = @library.get_string_table(key)
  (tbl.add)(env, Local, "bar")
  assert_true(t.active("bar"))
  (tbl.remove)(env, Local, "foo")
  assert_false(t.active("foo"))
  assert_eq(t.v().to_array(), ["bar"])
  // references are not supported by string tables
  let err = try {
    (@library.get_ref_table(key).add)(env, Local, @library.qualid_of_ident("x"))
    false
  } catch {
    @lib.UserError(_) => true
    _ => false
  }
  assert_true(err)
  let unknown = try {
    ignore(@library.get_table(["No", "Such"]))
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(unknown)
}
