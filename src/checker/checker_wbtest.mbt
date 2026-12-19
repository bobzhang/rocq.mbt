// Unit tests of the checker's helpers (the whole checker is tested on
// compiled libraries in src/toplevel/checker_wbtest.mbt).

///|
fn ckt_annot(s : String) -> @kernel.BinderAnnot {
  @kernel.BinderAnnot::make(Name(s), Relevant)
}

///|
test "terms and contexts are compared with the kernel's equality" {
  let pz : @kernel.Constr = Float(0.0)
  let nz : @kernel.Constr = Float(-0.0)
  let nan : @kernel.Constr = Float(0.0 / 0.0)
  // Constr.equal compares floats bitwise: 0 and -0 differ, NaN = NaN
  assert_false(chk_eq_constrs([pz], [nz]))
  assert_true(chk_eq_constrs([nan], [nan]))
  assert_false(chk_eq_constrs([pz], [pz, pz]))
  // binder names inside terms are ignored
  let p1 : @kernel.Constr = Prod(ckt_annot("x"), pz, Rel(1))
  let p2 : @kernel.Constr = Prod(ckt_annot("y"), pz, Rel(1))
  assert_true(chk_eq_constrs([p1], [p2]))
  // the names of the declarations of a context are compared
  let ctx = (na : String, t : @kernel.Constr) => {
    @kernel.RelContext::of_oldest_first([LocalAssum(ckt_annot(na), t)])
  }
  assert_true(chk_eq_rel_context(ctx("x", p1), ctx("x", p2)))
  assert_false(chk_eq_rel_context(ctx("x", p1), ctx("y", p1)))
  assert_false(chk_eq_rel_context(ctx("x", pz), ctx("x", nz)))
  assert_true(chk_eq_in_context((ctx("x", nan), nan), (ctx("x", nan), nan)))
  assert_false(chk_eq_in_context((ctx("x", pz), pz), (ctx("x", pz), nz)))
}

///|
test "private universes of a monomorphic opaque proof must be empty" {
  let env = @kernel.Env::empty()
  let empty = @kernel.empty_context_set
  let one = @kernel.ContextSet::singleton(@kernel.Level::make_var(0))
  assert_true(chk_opaque_universes(env, empty, Monomorphic) is Some(_))
  // upstream's [PrivatePolymorphic _, Monomorphic]: assert false
  assert_true(chk_opaque_universes(env, one, Monomorphic) is None)
}

///|
test "rewrite rule holes: WriteOnceArray's errors" {
  let msg = (f : () -> Unit raise) => {
    try f() catch {
      @clib.InvalidArgument(m) => "Invalid_argument " + m
      e => "other " + e.to_string()
    } noraise {
      _ => "ok"
    }
  }
  inspect(
    msg(() => ignore(ChkLincheck::make((-1, 0, 0)))),
    content="Invalid_argument Array.make",
  )
  inspect(
    msg(() => {
      let l = ChkLincheck::make((1, 1, 0))
      ignore(l.add_term(1, 0).add_term(1, 0))
    }),
    content="Invalid_argument Tried to add duplicate in NoDupArray.",
  )
  inspect(
    msg(() => ignore(ChkLincheck::make((1, 0, 0)).holes_profile())),
    content="Invalid_argument Tried to cast non-full NoDupArray.",
  )
  inspect(
    msg(() => {
      let l = ChkLincheck::make((1, 1, 0))
      ignore(l.add_term(1, 0).maybe_add_quality(Some(0)).holes_profile())
    }),
    content="ok",
  )
}

///|
test "split_dirpath, exit codes" {
  let r = try chk_split_dirpath(@kernel.DirPath::make([])) catch {
    Failure(m) => "Failure " + m
    _ => "other"
  } noraise {
    _ => "ok"
  }
  inspect(r, content="Failure hd")
  inspect(chk_exit_code(@lib.UserError(None, @lib.str("u"))), content="1")
  inspect(chk_exit_code(Failure("x")), content="129")
  inspect(chk_exit_code(@lib.Anomaly(None, None, @lib.str("a"))), content="129")
  inspect(
    @lib.string_of_ppcmds(chk_print_other(@clib.Exit)),
    content=(
      #|Anomaly "Uncaught exception Stdlib.Exit."
      #|Please report at http://rocq-prover.org/bugs/.
    ),
  )
}

///|
test "votour: int_of_string, String.escaped" {
  let i = (s : String) => {
    match vt_int_of_string(s) {
      Some(v) => v.to_string()
      None => "Failure"
    }
  }
  inspect(i("12"), content="12")
  inspect(i("-3"), content="-3")
  inspect(i("+0x1F"), content="31")
  inspect(i("0b101"), content="5")
  inspect(i("0o17"), content="15")
  inspect(i("0u42"), content="42")
  inspect(i("1_000"), content="1000")
  inspect(i("_1"), content="Failure")
  inspect(i("1000000000000"), content="1000000000000")
  inspect(i("4611686018427387903"), content="4611686018427387903")
  inspect(i("4611686018427387904"), content="Failure")
  inspect(i("-4611686018427387904"), content="-4611686018427387904")
  inspect(i("-0x4000000000000000"), content="-4611686018427387904")
  inspect(i("0x7FFFFFFFFFFFFFFF"), content="-1")
  inspect(i("0x8000000000000000"), content="Failure")
  inspect(i(""), content="Failure")
  inspect(i("-"), content="Failure")
  inspect(i("0x"), content="Failure")
  inspect(i("12a"), content="Failure")
  inspect(
    vt_escaped("a\"b\\c\n\t\r\u{08}\u{01}é"),
    content="a\\\"b\\\\c\\n\\t\\r\\b\\001\\195\\169",
  )
  // shortened to 1024 bytes, possibly in the middle of a character
  let s = String::make(1023, 'a') + "é"
  inspect(vt_escaped(s).length(), content="1027")
  inspect(vt_escaped(s).has_suffix("a\\195"), content="true")
}

///|
test "votour: segment summaries in the order of the file" {
  let data = @lib.ObjFile::open_out()
  ignore(data.marshal_out_segment("summary", b"ab"))
  ignore(data.marshal_out_segment("library", b"cde"))
  ignore(data.marshal_out_segment("opaques", b""))
  let bytes = data.contents()
  let (magic, version, segs) = vt_parse_segments(bytes)
  assert_eq(magic, @lib.obj_magic_number)
  assert_eq(version, @lib.obj_vo_version)
  inspect(
    segs.map(s => "\{s.name} \{s.pos} \{s.len}").join(", "),
    content="library 34 3, opaques 53 0, summary 16 2",
  )
  // the version is not checked
  let a = bytes.to_array()
  a[7] = b'\x09'
  let (_, version, _) = vt_parse_segments(Bytes::from_array(a))
  assert_eq(version, (@lib.obj_vo_version & 0x7FFFFF00) | 0x09)
  // a summary past the end of the file
  let r = try vt_parse_segments(bytes[0:bytes.length() - 1].to_owned()) catch {
    e => e.to_string()
  } noraise {
    _ => "ok"
  }
  inspect(r, content="End_of_file")
}
