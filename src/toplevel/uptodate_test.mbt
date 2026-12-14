// Checks that the committed g_toplevel.mbt is the output of coqpp on
// g_toplevel.mlg (the package is native-only). The configuration is the
// command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/toplevel/g_toplevel.mbt \
//     --api Procq=@parsing.Procq:: --api Tok=@parsing.Tok:: \
//     --api CLexer=@parsing.CLexer:: \
//     --qualid Pvernac.Vernac_=@vernac.vernac_ \
//     --init g_toplevel_init src/toplevel/g_toplevel.mlg

///|
test "g_toplevel.mbt is up to date" {
  let name = "g_toplevel"
  let mlg = "src/toplevel/" + name + ".mlg"
  let src = @fs.read_file_to_string(mlg)
  let expected = @fs.read_file_to_string("src/toplevel/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_api("Procq", "@parsing.Procq::")
  config.set_api("Tok", "@parsing.Tok::")
  config.set_api("CLexer", "@parsing.CLexer::")
  config.set_qualid("Pvernac.Vernac_", "@vernac.vernac_")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
