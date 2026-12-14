// Checks that the committed g_ring.mbt is the output of coqpp on
// g_ring.mlg (file system access: native and wasm only). The configuration
// is the command line given in the header of the .mlg file:
//
//   moon run src/coqpp -- -o src/plugins/ring/g_ring.mbt \
//     --init g_ring_init src/plugins/ring/g_ring.mlg

///|
async test "g_ring.mbt is up to date" {
  let name = "g_ring"
  let mlg = "src/plugins/ring/" + name + ".mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("src/plugins/ring/" + name + ".mbt")
  let config = @coqpplib.Config::default()
  config.set_init_fn(name + "_init")
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}
