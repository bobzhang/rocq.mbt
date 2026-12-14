// Checks that the committed g_congruence.mbt is the output of coqpp on
// g_congruence.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/cc/g_congruence.mbt \
//     --init g_congruence_init src/plugins/cc/g_congruence.mlg

///|
async test "g_congruence.mbt is up to date" {
  let name = "g_congruence"
  let mlg = "src/plugins/cc/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/cc/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
