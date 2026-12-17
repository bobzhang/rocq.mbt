// Checks that the committed g_micromega.mbt is the output of coqpp on
// g_micromega.mlg (file system access: native and wasm only). The configuration
// is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/micromega_plugin/g_micromega.mbt \
//     --init g_micromega_init src/plugins/micromega_plugin/g_micromega.mlg

///|
async test "g_micromega.mbt is up to date" {
  let name = "g_micromega"
  let mlg = "src/plugins/micromega_plugin/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/micromega_plugin/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
