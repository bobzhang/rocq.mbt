// Checks that the committed g_ssrmatching.mbt is the output of coqpp on
// g_ssrmatching.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/ssrmatching/g_ssrmatching.mbt \
//     --init g_ssrmatching_init src/plugins/ssrmatching/g_ssrmatching.mlg

///|
async test "g_ssrmatching.mbt is up to date" {
  let name = "g_ssrmatching"
  let mlg = "src/plugins/ssrmatching/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/ssrmatching/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
