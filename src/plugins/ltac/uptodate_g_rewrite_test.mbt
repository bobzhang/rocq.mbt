// Checks that g_rewrite.mbt is the output of coqpp on g_rewrite.mlg (see
// uptodate_test.mbt).

///|
async test "g_rewrite.mbt is up to date" {
  ltac_check_generated("g_rewrite", extra=config => {
    config.set_qualid("Procq.Constr", "@parsing.")
  })
}
