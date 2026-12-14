// Checks that the committed g_ltac2_ltac1.mbt is the output of coqpp on
// g_ltac2_ltac1.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/ltac2_ltac1/g_ltac2_ltac1.mbt \
//     --init g_ltac2_ltac1_init src/plugins/ltac2_ltac1/g_ltac2_ltac1.mlg

///|
async test "g_ltac2_ltac1.mbt is up to date" {
  let name = "g_ltac2_ltac1"
  let mlg = "src/plugins/ltac2_ltac1/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/ltac2_ltac1/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
