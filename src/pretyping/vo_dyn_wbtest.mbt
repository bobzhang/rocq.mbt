// The decoders of the dynamic values of compiled libraries (generic
// arguments, generic terms) check that each payload has the tag and level
// implied by the enclosing value: a malformed segment is a VoDecodeError,
// not an ill-typed value that aborts when projected.

///|
let vdt_wit_a : GenargType[Int32, String, Int32] = Genarg::create_arg(
  "vo_dyn_test_a",
)

///|
let vdt_wit_b : GenargType[Int32, String, Int32] = Genarg::create_arg(
  "vo_dyn_test_b",
)

///|
let vdt_constr_a : GenConstrTag[Int32, String] = GenConstr::create(
  "vo_dyn_test_ca",
)

///|
let vdt_constr_b : GenConstrTag[Int32, String] = GenConstr::create(
  "vo_dyn_test_cb",
)

///|
/// "ok", or the message of the [VoDecodeError] raised by [f].
fn vdt_err(f : () -> Unit raise @clib.VoDecodeError) -> String {
  try {
    f()
    "ok"
  } catch {
    @clib.VoDecodeError(s) => s
  }
}

///|
fn vdt_raw(b : Bytes) -> String {
  vdt_err(() => ignore((@clib.vo_of_bytes(b) : RawGenericArgument)))
}

///|
fn vdt_glb(b : Bytes) -> String {
  vdt_err(() => ignore((@clib.vo_of_bytes(b) : GlobGenericArgument)))
}

///|
test "generic arguments: payloads of another level or type are rejected" {
  let raw = Genarg::in_gen(Genarg::rawwit(vdt_wit_a), 3)
  let glb = Genarg::in_gen(Genarg::glbwit(vdt_wit_a), "x")
  let braw = @clib.vo_to_bytes(raw)
  let bglb = @clib.vo_to_bytes(glb)
  let r : RawGenericArgument = @clib.vo_of_bytes(braw)
  assert_eq(Genarg::out_gen_opt(Genarg::rawwit(vdt_wit_a), r), Some(3))
  let g : GlobGenericArgument = @clib.vo_of_bytes(bglb)
  assert_eq(Genarg::out_gen_opt(Genarg::glbwit(vdt_wit_a), g), Some("x"))
  // a raw argument read as a glob one, and conversely
  inspect(
    vdt_glb(braw),
    content="ill-typed generic argument: vo_dyn_test_a@raw instead of vo_dyn_test_a@glb",
  )
  inspect(
    vdt_raw(bglb),
    content="ill-typed generic argument: vo_dyn_test_a@glb instead of vo_dyn_test_a@raw",
  )
  // the payload of another type
  let forged : RawGenericArgument = {
    repr: ExtraArgType(vdt_wit_a.tag.unwrap().any),
    v: GVBase(@clib.Dyn::inj(3, vdt_wit_b.tag.unwrap().raw)),
  }
  inspect(
    vdt_raw(@clib.vo_to_bytes(forged)),
    content="ill-typed generic argument: vo_dyn_test_b@raw instead of vo_dyn_test_a@raw",
  )
  // a structure that is not that of the type
  let forged : RawGenericArgument = {
    repr: ListArgType(ExtraArgType(vdt_wit_a.tag.unwrap().any)),
    v: GVBase(@clib.Dyn::inj(3, vdt_wit_a.tag.unwrap().raw)),
  }
  inspect(
    vdt_raw(@clib.vo_to_bytes(forged)),
    content="ill-typed generic argument",
  )
  let l = Genarg::in_gen(
    Genarg::rawwit(Genarg::list_arg(vdt_wit_a)),
    @list.List([1, 2]),
  )
  let r : RawGenericArgument = @clib.vo_of_bytes(@clib.vo_to_bytes(l))
  assert_eq(
    Genarg::out_gen_opt(Genarg::rawwit(Genarg::list_arg(vdt_wit_a)), r),
    Some(@list.List([1, 2])),
  )
  // a negative list length
  let w = @clib.VoWriter::new()
  @clib.vo_encode(ListArgType(ExtraArgType(vdt_wit_a.tag.unwrap().any)), w)
  w.tag(1)
  w.uvarint(-1)
  inspect(vdt_raw(w.contents()), content="bad length")
}

///|
test "generic terms: payloads of another tag or level are rejected" {
  let raw = GenConstr::raw(vdt_constr_a, 3)
  let glb = GenConstr::glb(vdt_constr_a, "x")
  let r : GenConstrRaw = @clib.vo_of_bytes(@clib.vo_to_bytes(raw))
  assert_eq(r.prj(vdt_constr_a), Some(3))
  let g : GenConstrGlb = @clib.vo_of_bytes(@clib.vo_to_bytes(glb))
  assert_eq(g.prj(vdt_constr_a), Some("x"))
  inspect(
    vdt_err(() => {
      ignore((@clib.vo_of_bytes(@clib.vo_to_bytes(glb)) : GenConstrRaw))
    }),
    content="ill-typed generic term: vo_dyn_test_ca@glb instead of vo_dyn_test_ca@raw",
  )
  let forged : GenConstrRaw = {
    tag: vdt_constr_a.any,
    v: @clib.Dyn::inj(3, vdt_constr_b.raw),
  }
  inspect(
    vdt_err(() => {
      ignore((@clib.vo_of_bytes(@clib.vo_to_bytes(forged)) : GenConstrRaw))
    }),
    content="ill-typed generic term: vo_dyn_test_cb@raw instead of vo_dyn_test_ca@raw",
  )
}
