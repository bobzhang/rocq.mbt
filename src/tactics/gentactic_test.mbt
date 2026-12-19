// Tests of gentactic.mbt: tags, registries (printing, substitution,
// interning, interpretation), [Gentactic.Map] and the printer of
// [wit_generic_tactic].

///|
/// A generic tactic with raw values [String] and globalized values [Int].
let gtac_test_tag : @tactics.GentacticTag[String, Int32] = @tactics.Gentactic::make(
  "gtac_test:len",
)

///|
let gtac_test_interp_log : Array[String] = []

///|
let gtac_test_registered : Ref[Bool] = Ref(false)

///|
fn gtac_test_register() -> Unit {
  if gtac_test_registered.val {
    return
  }
  gtac_test_registered.val = true
  @tactics.Gentactic::register_print(
    gtac_test_tag,
    s => PrinterBasic((_, _) => @lib.str("raw:") + @lib.str(s)),
    n => {
      PrinterNeedsLevel({
        default_already_surrounded: LevelSome,
        default_ensure_surrounded: LevelSome,
        printer: (_, _, lev) => {
          @lib.str("glb:") +
          @lib.int(n) +
          @lib.str(
            match lev {
              LevelSome => "@some"
              _ => "@other"
            },
          )
        },
      })
    },
  )
  @tactics.Gentactic::register_subst(gtac_test_tag, (_, n) => n * 10)
  @tactics.Gentactic::register_intern(gtac_test_tag, (ist, s) => {
    if !ist.strict_check {
      fail("expected a strict glob_sign")
    }
    (ist, s.length() + ist.ltacvars.length())
  })
  @tactics.Gentactic::register_interp(gtac_test_tag, (lfun, n) => {
    gtac_test_interp_log.push("interp \{n} with \{lfun.length()} vars")
    @engine.tcl_unit(())
  })
}

///|
test "gentactic: tags" {
  let t = gtac_test_tag
  inspect(@tactics.Gentactic::repr(t), content="gtac_test:len")
  inspect(@tactics.Gentactic::equal(t, t), content="true")
  let e = @tactics.Gentactic::empty()
  inspect(@tactics.Gentactic::repr(e), content="empty")
  inspect(@tactics.Gentactic::equal(t, e), content="false")
  match @tactics.Gentactic::name("gtac_test:len") {
    Some(a) => {
      inspect(a.repr(), content="gtac_test:len")
      inspect(a.id() == t.to_any().id(), content="true")
    }
    None => fail("tag not found by name")
  }
  inspect(@tactics.Gentactic::name("gtac_test:unknown") is None, content="true")
  let raw = @tactics.Gentactic::of_raw(t, "abc")
  inspect(raw.tag().repr(), content="gtac_test:len")
  inspect(raw.prj(t).unwrap(), content="abc")
  inspect(raw.prj(e) is None, content="true")
}

///|
test "gentactic: Map" {
  let t = gtac_test_tag
  let e = @tactics.Gentactic::empty()
  let m : @tactics.GentacticMap[String] = @tactics.GentacticMap::empty()
  let m = m.add(t, "t")
  inspect(m.mem(t), content="true")
  inspect(m.mem(e), content="false")
  inspect(m.find(t), content="t")
  let r : String = m.find(e) catch { @library.NotFound => "not found" }
  inspect(r, content="not found")
}

///|
test "gentactic: intern, subst, print, interp" {
  gtac_test_register()
  let env = @kernel.env_of_safe_env(@kernel.empty_environment())
  let sigma = @engine.EvarMap::from_env(env)
  let raw = @tactics.Gentactic::of_raw(gtac_test_tag, "abcd")
  inspect(
    @lib.string_of_ppcmds(@tactics.Gentactic::print_raw(env, sigma, raw)),
    content="raw:abcd",
  )
  let glb = @tactics.Gentactic::intern(env, raw)
  inspect(glb.prj(gtac_test_tag).unwrap(), content="4")
  let glb2 = @tactics.Gentactic::intern(
    env,
    ltacvars=@sorted_set.SortedSet(["x", "y"]),
    raw,
  )
  inspect(glb2.prj(gtac_test_tag).unwrap(), content="6")
  inspect(
    @lib.string_of_ppcmds(@tactics.Gentactic::print_glob(env, sigma, glb)),
    content="glb:4@some",
  )
  inspect(
    @lib.string_of_ppcmds(
      @tactics.Gentactic::print_glob(env, sigma, level=LevelLe(3), glb),
    ),
    content="glb:4@other",
  )
  let glb3 = @tactics.Gentactic::subst(@kernel.empty_subst, glb)
  inspect(glb3.prj(gtac_test_tag).unwrap(), content="40")
  ignore(@tactics.Gentactic::interp(glb3))
  ignore(
    @tactics.Gentactic::interp(
      lfun=@sorted_map.SortedMap([
        (
          "x",
          @pretyping.Geninterp::val_inject(
            @pretyping.Geninterp::val_tag(
              @pretyping.Genarg::topwit(@tactics.wit_int),
            ),
            1,
          ),
        ),
      ]),
      glb,
    ),
  )
  inspect(
    gtac_test_interp_log.join("; "),
    content="interp 40 with 0 vars; interp 4 with 1 vars",
  )
  // the printer of [wit_generic_tactic] is [print_raw]
  let pr = @printing.raw_print(@tactics.wit_generic_tactic)(raw)
  match pr {
    PrinterBasic(f) =>
      inspect(@lib.string_of_ppcmds(f(env, sigma)), content="raw:abcd")
    _ => fail("expected a basic printer")
  }
}
