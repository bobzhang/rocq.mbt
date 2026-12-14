// Checks that the committed g_derive.mbt is the output of coqpp on
// g_derive.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/derive/g_derive.mbt \
//     --qualid Vernacentries.DefAttributes=gderive_ \
//     --init g_derive_init src/plugins/derive/g_derive.mlg

///|
async test "g_derive.mbt is up to date" {
  let name = "g_derive"
  let mlg = "src/plugins/derive/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/derive/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_qualid("Vernacentries.DefAttributes", "gderive_")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
