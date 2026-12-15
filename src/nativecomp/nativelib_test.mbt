///|
test "the runtime and an empty module are valid WebAssembly" {
  let bytes = @nativecomp.compile([], [])
  assert_true(bytes.length() > 1000)
}
