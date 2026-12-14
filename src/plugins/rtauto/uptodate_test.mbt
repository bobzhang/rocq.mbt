// Checks that the committed g_rtauto.mbt is the output of coqpp on
// g_rtauto.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/rtauto/g_rtauto.mbt \
//     --init g_rtauto_init src/plugins/rtauto/g_rtauto.mlg

///|
async test "g_rtauto.mbt is up to date" {
  let name = "g_rtauto"
  let mlg = "src/plugins/rtauto/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/rtauto/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
