// Checks that the committed g_tify.mbt is the output of coqpp on
// g_tify.mlg (file system access: native and wasm only). The configuration
// is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/micromega_tify/g_tify.mbt \
//     --init g_tify_init src/plugins/micromega_tify/g_tify.mlg

///|
async test "g_tify.mbt is up to date" {
  let name = "g_tify"
  let mlg = "src/plugins/micromega_tify/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/micromega_tify/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
