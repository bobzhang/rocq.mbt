// Checks that the committed g_indfun.mbt is the output of coqpp on
// g_indfun.mlg (file system access: native and wasm only). The
// configuration is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/funind/g_indfun.mbt \
//     --qualid Vernac=@vernac. --init g_indfun_init \
//     src/plugins/funind/g_indfun.mlg

///|
async test "g_indfun.mbt is up to date" {
  let name = "g_indfun"
  let mlg = "src/plugins/funind/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/funind/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_qualid("Vernac", "@vernac.")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
