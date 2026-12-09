// Checks that the committed arith.mbt is the output of coqpp on arith.mlg
// (file system access: native and wasm only).

///|
/// The committed arith.mbt is the output of coqpp on arith.mlg.
async test "arith.mbt is up to date" {
  let src = @fs.read_text("src/coqpp/e2e/arith.mlg")
  let expected = @fs.read_text("src/coqpp/e2e/arith.mbt")
  let config = @coqpplib.Config::default()
  config.set_api("Procq", "Procq::")
  config.set_api("Tok", "Tok::")
  let out = @coqpplib.translate(src, fname="src/coqpp/e2e/arith.mlg", config~)
  assert_eq(out, expected)
}
