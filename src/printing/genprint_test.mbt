// Tests of genprint.mbt and pputils.mbt.

///|
let gpt_wit : @pretyping.GenargType[Int32, Int32, @pretyping.Empty] = @pretyping.Genarg::make0(
  "gpt_test_arg",
)

///|
let gpt_unregistered_wit : @pretyping.GenargType[Int32, Int32, @pretyping.Empty] = @pretyping.Genarg::make0(
  "gpt_unregistered_arg",
)

///|
let gpt_registered : Ref[Bool] = Ref(false)

///|
fn gpt_setup() -> @kernel.Env raise {
  let env = it_setup()
  if !gpt_registered.val {
    gpt_registered.val = true
    @printing.register_noval_print0(
      gpt_wit,
      n => PrinterBasic((_, _) => @lib.str("#" + n.to_string())),
      n => {
        PrinterNeedsLevel({
          default_already_surrounded: LevelLe(200),
          default_ensure_surrounded: LevelLt(0),
          printer: (_, _, lev) => {
            match lev {
              LevelLe(200) => @lib.str("g" + n.to_string())
              _ => @lib.str("(g" + n.to_string() + ")")
            }
          },
        })
      },
    )
  }
  env
}

///|
test "genprint: generic printers" {
  let env = gpt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let raw = (n : Int32) => {
    @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(gpt_wit), n)
  }
  let pr = (g : @pretyping.GenericArgument[@pretyping.RLevel]) => {
    @lib.string_of_ppcmds(@printing.pr_raw_generic(env, sigma, g))
  }
  assert_eq(pr(raw(3)), "#3")
  // lists are printed as sequences, options with nothing for None
  let l = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::rawwit(@pretyping.Genarg::wit_list(gpt_wit)),
    @list.List([1, 2, 3]),
  )
  assert_eq(pr(l), "#1 #2 #3")
  // glob printers needing a level
  let glb = @pretyping.Genarg::in_gen(@pretyping.Genarg::glbwit(gpt_wit), 4)
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_glb_generic(env, sigma, glb)),
    "g4",
  )
  assert_eq(
    @lib.string_of_ppcmds(
      @printing.pr_glb_generic(env, sigma, level=LevelLt(0), glb),
    ),
    "(g4)",
  )
  // an argument type without printer
  let u = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::rawwit(gpt_unregistered_wit),
    0,
  )
  assert_eq(pr(u), "<genarg:gpt_unregistered_arg>")
}

///|
test "pputils: names" {
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_lname(@lib.CAst::make(Name("x")))),
    "x",
  )
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_lname(@lib.CAst::make(Anonymous))),
    "_",
  )
  assert_eq(
    @lib.string_of_ppcmds(@printing.pr_lident(@lib.CAst::make("y"))),
    "y",
  )
}
