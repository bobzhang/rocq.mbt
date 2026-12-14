// Checks that the committed g_btauto.mbt is the output of coqpp on
// g_btauto.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/btauto/g_btauto.mbt \
//     --init g_btauto_init src/plugins/btauto/g_btauto.mlg

///|
async test "g_btauto.mbt is up to date" {
  let name = "g_btauto"
  let mlg = "src/plugins/btauto/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/btauto/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
