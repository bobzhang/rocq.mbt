///|
// Checks that the committed ssrparser.mbt is the output of coqpp on
// ssrparser.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/ssr/ssrparser.mbt \
//     --qualid Prim=@parsing. --qualid Procq.Constr=@parsing. \
//     --init ssrparser_init src/plugins/ssr/ssrparser.mlg

///|
async test "ssrparser.mbt is up to date" {
  let name = "ssrparser"
  let mlg = "src/plugins/ssr/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/ssr/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_qualid("Prim", "@parsing.")
  config.set_qualid("Procq.Constr", "@parsing.")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
