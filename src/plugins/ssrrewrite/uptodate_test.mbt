// Checks that the committed ssrrewrite.mbt is the output of coqpp on
// ssrrewrite.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/ssrrewrite/ssrrewrite.mbt \
//     --init ssrrewrite_init src/plugins/ssrrewrite/ssrrewrite.mlg

///|
async test "ssrrewrite.mbt is up to date" {
  let name = "ssrrewrite"
  let mlg = "src/plugins/ssrrewrite/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/ssrrewrite/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
