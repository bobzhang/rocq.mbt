// Checks that the committed g_nsatz.mbt is the output of coqpp on
// g_nsatz.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/nsatz/g_nsatz.mbt \
//     --init g_nsatz_init src/plugins/nsatz/g_nsatz.mlg

///|
async test "g_nsatz.mbt is up to date" {
  let name = "g_nsatz"
  let mlg = "src/plugins/nsatz/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/nsatz/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
