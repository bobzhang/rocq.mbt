// Checks that the committed g_number_string.mbt is the output of coqpp on
// g_number_string.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/syntax/g_number_string.mbt \
//     --qualid Attributes=@vernac.attr_ \
//     --init g_number_string_init src/plugins/syntax/g_number_string.mlg

///|
async test "g_number_string.mbt is up to date" {
  let name = "g_number_string"
  let mlg = "src/plugins/syntax/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/syntax/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_qualid("Attributes", "@vernac.attr_")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
