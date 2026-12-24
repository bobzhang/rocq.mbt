// Checks that every committed .mbt file generated from a grammar file (.mlg)
// is the output of coqpp on that file (file system access: native and wasm
// only). The configuration of each file is the command line given in the
// header of its .mlg file:
//
//   moon run src/coqpp -- -o DIR/NAME.mbt [--api M=P]... [--qualid M=P]... \
//     --init NAME_init DIR/NAME.mlg

///|
/// Checks [dir]/[name].mbt; [api] and [qualid] are the [--api] and
/// [--qualid] options, [init] tells whether [--init] is given.
async fn check_generated(
  dir : String,
  name : String,
  api~ : Array[(String, String)] = [],
  qualid~ : Array[(String, String)] = [],
  init~ : Bool = true,
) -> Unit {
  let mlg = "\{dir}/\{name}.mlg"
  let src = @fs.read_text(mlg)
  let expected = @fs.read_text("\{dir}/\{name}.mbt")
  let config = @coqpplib.Config::default()
  for binding in api {
    config.set_api(binding.0, binding.1)
  }
  for binding in qualid {
    config.set_qualid(binding.0, binding.1)
  }
  if init {
    config.set_init_fn(name + "_init")
  }
  let out = @coqpplib.translate(src, fname=mlg, config~)
  assert_eq(out, expected)
}

///|
/// The [--api] options of the files outside src/parsing.
let parsing_api : Array[(String, String)] = [
  ("Procq", "@parsing.Procq::"),
  ("Tok", "@parsing.Tok::"),
  ("CLexer", "@parsing.CLexer::"),
]

///|
/// The [--api] options of the VERNAC EXTEND files of src/vernac.
let vernac_extend_api : Array[(String, String)] = [
  ..parsing_api,
  ("Vernacextend", "Vernacextend::"),
  ("Vernactypes", "Vernactypes::"),
  ("Attributes", "Attributes::"),
  ("Egramml", "Egramml::"),
]

///|
async fn check_parsing(name : String) -> Unit {
  check_generated(
    "src/parsing",
    name,
    api=[
      ("Procq", "Procq::"),
      ("Tok", "Tok::"),
      ("CLexer", "CLexer::"),
      ("NumTok", "numtok_"),
    ],
    qualid=[("Prim", ""), ("Constr", "constr_")],
  )
}

///|
async fn check_ltac(
  name : String,
  qualid~ : Array[(String, String)] = [],
) -> Unit {
  check_generated(
    "src/plugins/ltac",
    name,
    api=[..parsing_api, ("Tacentries", "Tacentries::")],
    qualid=[
      ("Constr", "@parsing."),
      ("Prim", "@parsing."),
      ("Pltac", ""),
      ..qualid,
    ],
  )
}

///|
async test "coqpp/e2e/arith.mbt is up to date" {
  check_generated(
    "src/coqpp/e2e",
    "arith",
    api=[("Procq", "Procq::"), ("Tok", "Tok::")],
    init=false,
  )
}

///|
async test "parsing/g_prim.mbt is up to date" {
  check_parsing("g_prim")
}

///|
async test "parsing/g_constr.mbt is up to date" {
  check_parsing("g_constr")
}

///|
async test "vernac/g_vernac.mbt is up to date" {
  check_generated("src/vernac", "g_vernac", api=parsing_api, qualid=[
    ("Constr", "@parsing."),
  ])
}

///|
async test "vernac/g_redexpr.mbt is up to date" {
  check_generated("src/vernac", "g_redexpr", api=parsing_api, qualid=[
    ("Constr", "@parsing."),
  ])
}

///|
async test "vernac/g_proofs.mbt is up to date" {
  check_generated("src/vernac", "g_proofs", api=vernac_extend_api, qualid=[
    ("Constr", "@parsing."),
    ("Attributes", "attr_"),
    ("G_vernac", ""),
    ("Synterp", ""),
  ])
}

///|
async test "vernac/g_obligations.mbt is up to date" {
  check_generated("src/vernac", "g_obligations", api=vernac_extend_api, qualid=[
    ("Constr", "@parsing."),
    ("Attributes", "attr_"),
    ("Tactic_option", ""),
  ])
}

///|
async test "toplevel/g_toplevel.mbt is up to date" {
  check_generated("src/toplevel", "g_toplevel", api=parsing_api, qualid=[
    ("Pvernac.Vernac_", "@vernac.vernac_"),
  ])
}

///|
async test "ltac/g_ltac.mbt is up to date" {
  check_ltac("g_ltac")
}

///|
async test "ltac/g_tactic.mbt is up to date" {
  check_ltac("g_tactic")
}

///|
async test "ltac/extraargs.mbt is up to date" {
  check_ltac("extraargs")
}

///|
async test "ltac/coretactics.mbt is up to date" {
  check_ltac("coretactics")
}

///|
async test "ltac/extratactics.mbt is up to date" {
  check_ltac("extratactics")
}

///|
async test "ltac/g_auto.mbt is up to date" {
  check_ltac("g_auto")
}

///|
async test "ltac/g_class.mbt is up to date" {
  check_ltac("g_class")
}

///|
async test "ltac/g_eqdecide.mbt is up to date" {
  check_ltac("g_eqdecide")
}

///|
async test "ltac/g_rewrite.mbt is up to date" {
  check_ltac("g_rewrite", qualid=[("Procq.Constr", "@parsing.")])
}

///|
async test "ltac/profile_ltac_tactics.mbt is up to date" {
  check_ltac("profile_ltac_tactics")
}

///|
async test "btauto/g_btauto.mbt is up to date" {
  check_generated("src/plugins/btauto", "g_btauto")
}

///|
async test "cc/g_congruence.mbt is up to date" {
  check_generated("src/plugins/cc", "g_congruence")
}

///|
async test "derive/g_derive.mbt is up to date" {
  check_generated("src/plugins/derive", "g_derive", qualid=[
    ("Vernacentries.DefAttributes", "gderive_"),
  ])
}

///|
async test "extraction/g_extraction.mbt is up to date" {
  check_generated("src/plugins/extraction", "g_extraction")
}

///|
async test "firstorder/g_ground.mbt is up to date" {
  check_generated("src/plugins/firstorder", "g_ground", qualid=[
    ("Attributes", "@vernac.attr_"),
    ("Tactic_option", "@vernac."),
  ])
}

///|
async test "funind/g_indfun.mbt is up to date" {
  check_generated("src/plugins/funind", "g_indfun", qualid=[
    ("Vernac", "@vernac."),
  ])
}

///|
async test "ltac2/g_ltac2.mbt is up to date" {
  check_generated("src/plugins/ltac2", "g_ltac2", qualid=[
    ("Prim", "@parsing."),
    ("Constr", "@parsing."),
    ("Procq.Constr", "@parsing."),
  ])
}

///|
async test "ltac2_ltac1/g_ltac2_ltac1.mbt is up to date" {
  check_generated("src/plugins/ltac2_ltac1", "g_ltac2_ltac1")
}

///|
async test "micromega/g_micromega.mbt is up to date" {
  check_generated("src/plugins/micromega", "g_micromega")
}

///|
async test "micromega_plugin/g_micromega.mbt is up to date" {
  check_generated("src/plugins/micromega_plugin", "g_micromega")
}

///|
async test "micromega_tify/g_tify.mbt is up to date" {
  check_generated("src/plugins/micromega_tify", "g_tify")
}

///|
async test "nsatz/g_nsatz.mbt is up to date" {
  check_generated("src/plugins/nsatz", "g_nsatz")
}

///|
async test "ring/g_ring.mbt is up to date" {
  check_generated("src/plugins/ring", "g_ring")
}

///|
async test "rtauto/g_rtauto.mbt is up to date" {
  check_generated("src/plugins/rtauto", "g_rtauto")
}

///|
async test "ssr/ssrparser.mbt is up to date" {
  check_generated("src/plugins/ssr", "ssrparser", qualid=[
    ("Prim", "@parsing."),
    ("Procq.Constr", "@parsing."),
  ])
}

///|
async test "ssr/ssrtacs.mbt is up to date" {
  check_generated("src/plugins/ssr", "ssrtacs", qualid=[("Prim", "@parsing.")])
}

///|
async test "ssr/ssrvernac.mbt is up to date" {
  check_generated("src/plugins/ssr", "ssrvernac", qualid=[
    ("Attributes", "@vernac.attr_"),
  ])
}

///|
async test "ssrmatching/g_ssrmatching.mbt is up to date" {
  check_generated("src/plugins/ssrmatching", "g_ssrmatching")
}

///|
async test "ssrrewrite/ssrrewrite.mbt is up to date" {
  check_generated("src/plugins/ssrrewrite", "ssrrewrite")
}

///|
async test "syntax/g_number_string.mbt is up to date" {
  check_generated("src/plugins/syntax", "g_number_string", qualid=[
    ("Attributes", "@vernac.attr_"),
  ])
}

///|
async test "zify/g_zify.mbt is up to date" {
  check_generated("src/plugins/zify", "g_zify")
}
