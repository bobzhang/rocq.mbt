// Checks that the committed g_prim.mbt and g_constr.mbt are the output of
// coqpp on g_prim.mlg and g_constr.mlg (file system access: native and
// wasm only).

///|
async fn check_generated(name : String) -> Unit {
  let mlg = "src/parsing/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/parsing/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_api("Procq", "Procq::")
  config.set_api("Tok", "Tok::")
  config.set_api("CLexer", "CLexer::")
  config.set_api("NumTok", "numtok_")
  config.set_qualid("Prim", "")
  config.set_qualid("Constr", "constr_")
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}

///|
/// The committed g_prim.mbt is the output of coqpp on g_prim.mlg.
async test "g_prim.mbt is up to date" {
  check_generated("g_prim")
}

///|
/// The committed g_constr.mbt is the output of coqpp on g_constr.mlg.
async test "g_constr.mbt is up to date" {
  check_generated("g_constr")
}
