///|
// Checks that the committed ssrtacs.mbt is the output of coqpp on
// ssrtacs.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/ssr/ssrtacs.mbt \
//     --qualid Prim=@parsing. \
//     --init ssrtacs_init src/plugins/ssr/ssrtacs.mlg

///|
async test "ssrtacs.mbt is up to date" {
  let name = "ssrtacs"
  let mlg = "src/plugins/ssr/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/ssr/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_qualid("Prim", "@parsing.")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
