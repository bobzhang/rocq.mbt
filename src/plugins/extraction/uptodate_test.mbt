// Checks that the committed g_extraction.mbt is the output of coqpp on
// g_extraction.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/extraction/g_extraction.mbt \
//     --init g_extraction_init src/plugins/extraction/g_extraction.mlg

///|
async test "g_extraction.mbt is up to date" {
  let name = "g_extraction"
  let mlg = "src/plugins/extraction/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/extraction/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
