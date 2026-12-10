// Checks that the committed .mbt files generated from the grammar files of
// the plugin are the output of coqpp on the corresponding .mlg files (file
// system access: native and wasm only). The configuration is the command
// line given in the header of each .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/ltac/NAME.mbt \
//     --api Procq=@parsing.Procq:: --api Tok=@parsing.Tok:: \
//     --api CLexer=@parsing.CLexer:: --api Tacentries=Tacentries:: \
//     --qualid Constr=@parsing. --qualid Prim=@parsing. --qualid Pltac= \
//     [per-file options] --init NAME_init src/plugins/ltac/NAME.mlg
//
// The common part is set by [ltac_check_generated], the per-file part by
// its [extra] argument. The tests of the individual files are in
// uptodate_*_test.mbt.

///|
async fn ltac_check_generated(
  name : String,
  extra~ : (@coqpplib.Config) -> Unit = _ => (),
) -> Unit {
  let mlg = "src/plugins/ltac/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/ltac/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_api("Procq", "@parsing.Procq::")
  config.set_api("Tok", "@parsing.Tok::")
  config.set_api("CLexer", "@parsing.CLexer::")
  config.set_api("Tacentries", "Tacentries::")
  config.set_qualid("Constr", "@parsing.")
  config.set_qualid("Prim", "@parsing.")
  config.set_qualid("Pltac", "")
  extra(config)
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
