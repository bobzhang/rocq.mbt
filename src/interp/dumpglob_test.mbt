// Tests for dumpglob.mbt (with the default in-memory output files) and
// decls.mbt.

///|
fn dgt_loc(b : Int32, e : Int32) -> @lib.Loc {
  @lib.Loc::make_loc(b, e)
}

///|
test "decls: variable and constant tables" {
  let env = it_setup()
  assert_false(@interp.variable_exists("dgt_v"))
  let missing = (f : () -> Unit raise @library.NotFound) => {
    f() catch {
      @library.NotFound => return true
    }
    false
  }
  assert_true(missing(() => ignore(@interp.variable_kind("dgt_v"))))
  @interp.add_variable_data("dgt_v", {
    opaque_: true,
    kind: IsAssumption(Definitional),
  })
  assert_true(@interp.variable_exists("dgt_v"))
  assert_true(@interp.variable_opacity("dgt_v"))
  assert_eq(@interp.variable_kind("dgt_v"), IsAssumption(Definitional))
  assert_eq(
    @library.string_of_qualid(@interp.variable_secpath("dgt_v")),
    // the section path relative to the library
    "dgt_v",
  )
  assert_true(
    missing(() => ignore(@interp.constant_kind(env, it_kn("dgt_nothing")))),
  )
  @interp.add_constant_kind(env, it_plus_one_kn(), IsProof(Lemma))
  assert_eq(@interp.constant_kind(env, it_plus_one_kn()), IsProof(Lemma))
}

///|
test "dumpglob: type_of_global_ref" {
  let env = it_setup()
  assert_eq(@interp.type_of_global_ref(IndRef(it_nat_ind())), "ind")
  assert_eq(@interp.type_of_global_ref(ConstructRef(it_s_c())), "constr")
  // no kind registered: a definition
  assert_eq(@interp.type_of_global_ref(ConstRef(it_id_kn())), "def")
  assert_eq(@interp.type_of_global_ref(VarRef("dgt_unknown")), "vardef")
  @interp.add_constant_kind(env, it_kn("dgt_ax"), IsAssumption(Logical))
  assert_eq(@interp.type_of_global_ref(ConstRef(it_kn("dgt_ax"))), "prfax")
  @interp.add_variable_data("dgt_w", {
    opaque_: false,
    kind: IsDefinition(Let),
  })
  assert_eq(@interp.type_of_global_ref(VarRef("dgt_w")), "vardef")
}

///|
test "dumpglob: glob file output" {
  ignore(it_setup())
  assert_false(@interp.dump())
  // nothing is written without output
  @interp.dump_string("lost")
  @interp.push_output(File("dgt.glob"))
  assert_true(@interp.dump())
  @interp.dump_string("hello\n")
  @interp.dump_definition(
    @lib.CAst::make(loc=dgt_loc(3, 7), "foo"),
    false,
    "def",
  )
  @interp.dump_constraint(
    @lib.CAst::make(loc=dgt_loc(1, 2), Anonymous),
    false,
    "x",
  )
  @interp.dump_constraint(
    @lib.CAst::make(loc=dgt_loc(1, 2), Name("bar")),
    false,
    "binder",
  )
  @interp.add_glob(loc=dgt_loc(10, 13), IndRef(it_nat_ind()))
  // the same reference at the same place is written once
  @interp.add_glob(loc=dgt_loc(10, 13), IndRef(it_nat_ind()))
  // no location: nothing is written
  @interp.add_glob(IndRef(it_nat_ind()))
  @interp.add_glob(loc=dgt_loc(14, 16), ConstRef(it_id_kn()))
  @interp.dump_reference(loc=dgt_loc(20, 21), "x", RefVariable)
  @interp.dump_reference(loc=dgt_loc(22, 24), "I", RefInductive)
  @interp.dump_secvar(loc=dgt_loc(25, 26), "dgt_v2") catch {
    @library.NotFound => @interp.dump_string("no secvar\n")
  }
  @interp.dump_notation(
    @lib.CAst::make(loc=dgt_loc(30, 37), {
      ntn_entry: InConstrEntry,
      ntn_key: "_ + _",
    }),
    Some("nat_scope"),
    false,
  )
  @interp.dump_notation(
    @lib.CAst::make(loc=dgt_loc(40, 50), {
      ntn_entry: InConstrEntry,
      ntn_key: "{ _ } '_ x",
    }),
    None,
    false,
  )
  @interp.dump_notation_location(
    @list.List([(60, 63)]),
    { ntn_entry: InConstrEntry, ntn_key: "_ _", },
    (((it_dp(), @kernel.DirPath::make([]), None), ""), None),
  )
  @interp.dump_binding(loc=dgt_loc(70, 71), "x:1")
  @interp.dump_libref(
    loc=dgt_loc(80, 84),
    @kernel.DirPath::make(["A", "B"]),
    "lib",
  )
  @interp.dump_modref(
    loc=dgt_loc(90, 91),
    MPdot(MPdot(MPfile(it_dp()), "M"), "N"),
    "mod",
  )
  @interp.dump_moddef(loc=dgt_loc(92, 93), MPdot(MPfile(it_dp()), "M"), "mod")
  @interp.dump_end_section(loc=dgt_loc(94, 95), "S")
  // pause / continue
  @interp.pause()
  assert_false(@interp.dump())
  @interp.dump_string("hidden\n")
  @interp.continue_()
  assert_false(@interp.with_glob_output(NoGlob, () => @interp.dump()))
  assert_true(@interp.dump())
  // the output is restored when the function raises
  let r = @interp.with_glob_output(NoGlob, () => {
    if !@interp.dump() {
      raise @library.NotFound
    }
    1
  }) catch {
    @library.NotFound => 2
    _ => 3
  }
  assert_eq(r, 2)
  assert_true(@interp.dump())
  @interp.pop_output()
  assert_false(@interp.dump())
  inspect(
    @interp.glob_buffer_contents("dgt.glob").unwrap(),
    content=(
      #|DIGEST NO
      #|hello
      #|def 3:6 <> foo
      #|binder 1:1 <> bar
      #|R10:12 InterpTest <> nat ind
      #|R14:15 InterpTest <> id def
      #|R20:20 InterpTest <> x var
      #|R22:23 InterpTest <> I ind
      #|no secvar
      #|not 30:30 <> ::nat_scope:x_'+'_x
      #|not 40:40 <> :::'{'_x_'}'_'''_'_'x'
      #|R60:62 InterpTest <> :::x_x not
      #|binder 70:70 <> x:1
      #|R80:83 A.B <> <> lib
      #|R90:90 InterpTest M.N <> mod
      #|mod 92:92 <> M
      #|R94:94 InterpTest S <> sec
      #|
    ),
  )
}

///|
test "dumpglob: one glob file per .v file" {
  ignore(it_setup())
  @interp.set_glob_digest_file(f => "digest-of-" + f)
  @interp.push_output(MultFiles({ vfile: "dir/Dgt.v", vofile: "dir/Dgt.vo", }))
  @interp.dump_string("x\n")
  @interp.pop_output()
  assert_eq(
    @interp.glob_buffer_contents("dir/Dgt.glob"),
    Some("DIGEST digest-of-dir/Dgt.v\nx\n"),
  )
}

///|
fn mit_error(f : () -> Unit raise) -> @interp.ModuleInternalizationErrorKind? {
  f() catch {
    @interp.ModuleInternalizationError(k) => return Some(k)
    @lib.LocatedError(_, @interp.ModuleInternalizationError(k)) =>
      return Some(k)
    _ => return None
  }
  None
}

///|
test "modintern: unknown modules" {
  ignore(it_setup())
  let qid = @library.qualid_of_ident("MitNope")
  let m : @interp.ModuleAst = @lib.CAst::make(CMident(qid))
  assert_eq(
    mit_error(() => ignore(@interp.intern_module_ast(Module, m))),
    Some(NotAModule(qid)),
  )
  assert_eq(
    mit_error(() => ignore(@interp.intern_module_ast(ModType, m))),
    Some(NotAModuleType(qid)),
  )
  assert_eq(
    mit_error(() => ignore(@interp.intern_module_ast(ModAny, m))),
    Some(NotAModuleNorModtype(qid)),
  )
}

///|
test "modintern: known modules" {
  let env = it_setup()
  let mp_m : @kernel.ModPath = MPdot(MPfile(it_dp()), "MitM")
  let mp_t : @kernel.ModPath = MPdot(MPfile(it_dp()), "MitT")
  @library.Nametab::push_module(
    Until(1),
    @library.make_path(it_dp(), "MitM"),
    mp_m,
  )
  @library.Nametab::push_modtype(
    Until(1),
    @library.make_path(it_dp(), "MitT"),
    mp_t,
  )
  let qm = @library.qualid_of_ident("MitM")
  let qt = @library.qualid_of_ident("MitT")
  let ident = (q : @library.Qualid) => {
    let m : @interp.ModuleAst = @lib.CAst::make(CMident(q))
    m
  }
  // ModAny finds a module, then a module type
  let (me, base, kind) = @interp.intern_module_ast(ModAny, ident(qm))
  assert_true(me is MEident(mp) && mp == mp_m)
  assert_eq(base, mp_m)
  assert_eq(kind, Module)
  let (_, _, kind) = @interp.intern_module_ast(ModAny, ident(qt))
  assert_eq(kind, ModType)
  // a module is not a module type
  assert_eq(
    mit_error(() => ignore(@interp.intern_module_ast(ModType, ident(qm)))),
    Some(NotAModuleType(qm)),
  )
  // application to a module type
  let app : @interp.ModuleAst = @lib.CAst::make(CMapply(ident(qm), qt))
  assert_eq(
    mit_error(() => ignore(@interp.intern_module_ast(Module, app))),
    Some(IncorrectModuleApplication),
  )
  let app : @interp.ModuleAst = @lib.CAst::make(CMapply(ident(qt), qm))
  let (me, base, kind) = @interp.intern_module_ast(ModAny, app)
  assert_true(me is MEapply(MEident(a), b) && a == mp_t && b == mp_m)
  assert_eq(base, mp_t)
  assert_eq(kind, ModType)
  // "with" in a module
  let w : @interp.ModuleAst = @lib.CAst::make(
    CMwith(ident(qm), CWith_Module(@lib.CAst::make(@list.List(["X"])), qm)),
  )
  assert_eq(
    mit_error(() => ignore(@interp.intern_module_ast(Module, w))),
    Some(IncorrectWithInModule),
  )
  let w : @interp.ModuleAst = @lib.CAst::make(
    CMwith(ident(qt), CWith_Module(@lib.CAst::make(@list.List(["X"])), qm)),
  )
  let (me, _, _) = @interp.intern_module_ast(ModType, w)
  assert_true(
    me is MEwith(MEident(a), WithMod(p, b)) &&
    a == mp_t &&
    p == ["X"] &&
    b == mp_m,
  )
  // interpretation of expressions without definitions
  let (e, cst) = @interp.interp_module_ast(env, ModType, mp_t, me)
  assert_true(e is MEwith(MEident(_), WithMod(_, _)))
  assert_true(cst.is_empty())
}
