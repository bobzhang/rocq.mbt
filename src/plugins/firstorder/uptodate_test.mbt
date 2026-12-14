// Checks that the committed g_ground.mbt is the output of coqpp on
// g_ground.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/firstorder/g_ground.mbt \
//     --qualid Attributes=@vernac.attr_ --qualid Tactic_option=@vernac. \
//     --init g_ground_init src/plugins/firstorder/g_ground.mlg

///|
async test "g_ground.mbt is up to date" {
  let name = "g_ground"
  let mlg = "src/plugins/firstorder/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/firstorder/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_qualid("Attributes", "@vernac.attr_")
  config.set_qualid("Tactic_option", "@vernac.")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
