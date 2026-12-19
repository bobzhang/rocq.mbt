///|
test "the runtime module and an empty module are valid WebAssembly" {
  let rt = validate_text(runtime_module_wat())
  assert_true(rt.length() > 10000)
  let bytes = compile([], [])
  assert_true(bytes.length() > 0)
  // the empty module imports no function of the runtime
  assert_true(used_runtime_funcs(wat_of_globals([], [])).is_empty())
}

///|
test "used_runtime_funcs" {
  let code = "(call $apply2 (call $mk_accu x)) (return_call $apply2 y) (call $f12 z)"
  assert_eq(used_runtime_funcs(code), ["apply2", "mk_accu"])
}

///|
test "worker protocol" {
  let r1 = decode_request(
    encode_request(Instantiate("Rocq_native1", b"\x00asm")),
  )
  assert_true(r1 is Instantiate("Rocq_native1", b) && b == b"\x00asm")
  let r2 = decode_request(encode_request(Call(3, "rt_int", [-1L, 1L << 40])))
  assert_true(r2 is Call(3, "rt_int", [-1L, 1099511627776L]))
  let many = Array::makei(300, i => i.to_int64())
  assert_true(
    decode_request(encode_request(Call(1, "f", many))) is Call(1, "f", a) &&
    a == many,
  )
  assert_true(decode_reply(encode_reply(Ok(-5L))) is Ok(-5L))
  assert_true(decode_reply(encode_reply(Err("trap: é"))) is Err("trap: é"))
}
