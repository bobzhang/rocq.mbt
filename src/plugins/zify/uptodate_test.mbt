// Checks that the committed g_zify.mbt is the output of coqpp on
// g_zify.mlg (file system access: native and wasm only). The configuration
// is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/zify/g_zify.mbt \
//     --init g_zify_init src/plugins/zify/g_zify.mlg

///|
async test "g_zify.mbt is up to date" {
  let name = "g_zify"
  let mlg = "src/plugins/zify/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/zify/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
