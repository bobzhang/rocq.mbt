// Checks that the committed ssrvernac.mbt is the output of coqpp on
// ssrvernac.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/ssr/ssrvernac.mbt \
//     --qualid Attributes=@vernac.attr_ \
//     --init ssrvernac_init src/plugins/ssr/ssrvernac.mlg

///|
async test "ssrvernac.mbt is up to date" {
  let name = "ssrvernac"
  let mlg = "src/plugins/ssr/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/ssr/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_qualid("Attributes", "@vernac.attr_")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
