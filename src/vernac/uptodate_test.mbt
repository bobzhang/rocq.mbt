// Checks that the committed g_vernac.mbt, g_redexpr.mbt, g_proofs.mbt and
// g_obligations.mbt are the output of coqpp on the corresponding .mlg files
// (file system access: native and wasm only). The configuration is the
// command line given in the header of each .mlg file: the common part
// (Procq, Tok, CLexer, Constr, the init function) is set by
// [check_generated], the per-file part by its [extra] argument.

///|
async fn check_generated(
  name : String,
  extra~ : (@coqpplib.Config) -> Unit = _ => (),
) -> Unit {
  let mlg = "src/vernac/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/vernac/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_api("Procq", "@parsing.Procq::")
  config.set_api("Tok", "@parsing.Tok::")
  config.set_api("CLexer", "@parsing.CLexer::")
  config.set_qualid("Constr", "@parsing.")
  extra(config)
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}

///|
/// The [--api] / [--qualid] options of the VERNAC EXTEND files
/// (g_proofs.mlg and g_obligations.mlg).
fn uptodate_vernac_extend_config(config : @coqpplib.Config) -> Unit {
  config.set_api("Vernacextend", "Vernacextend::")
  config.set_api("Vernactypes", "Vernactypes::")
  config.set_api("Attributes", "Attributes::")
  config.set_api("Egramml", "Egramml::")
  config.set_qualid("Attributes", "attr_")
}

///|
/// The committed g_vernac.mbt is the output of coqpp on g_vernac.mlg.
async test "g_vernac.mbt is up to date" {
  check_generated("g_vernac")
}

///|
/// The committed g_redexpr.mbt is the output of coqpp on g_redexpr.mlg.
async test "g_redexpr.mbt is up to date" {
  check_generated("g_redexpr")
}

///|
/// The committed g_proofs.mbt is the output of coqpp on g_proofs.mlg.
async test "g_proofs.mbt is up to date" {
  check_generated("g_proofs", extra=config => {
    uptodate_vernac_extend_config(config)
    config.set_qualid("G_vernac", "")
    config.set_qualid("Synterp", "")
  })
}

///|
/// The committed g_obligations.mbt is the output of coqpp on
/// g_obligations.mlg.
async test "g_obligations.mbt is up to date" {
  check_generated("g_obligations", extra=config => {
    uptodate_vernac_extend_config(config)
    config.set_qualid("Tactic_option", "")
  })
}
