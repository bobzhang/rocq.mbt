// The decoders of the generic tactics and user reductions of compiled
// libraries check that each payload has the tag (and level) implied by the
// enclosing value: a malformed segment is a VoDecodeError, not an
// ill-typed value that aborts when projected.

///|
let vdtt_tac_a : GentacticTag[Int, String] = Gentactic::make("vo_dyn_test_ta")

///|
let vdtt_tac_b : GentacticTag[Int, String] = Gentactic::make("vo_dyn_test_tb")

///|
fn vdtt_spec() -> UserRedSpec[Int, String] {
  {
    ured_intern: (_, n) => n.to_string(),
    ured_subst: (_, s) => s,
    ured_eval: _ => abort("vdtt_spec: eval"),
    ured_rprint: (_, _, _) => @lib.mt(),
    ured_gprint: (_, _, _) => @lib.mt(),
  }
}

///|
let vdtt_red_a : UserRed[Int, String] = RedexprUser::create(
  "vo_dyn_test_ra",
  vdtt_spec(),
)

///|
let vdtt_red_b : UserRed[Int, String] = RedexprUser::create(
  "vo_dyn_test_rb",
  vdtt_spec(),
)

///|
/// "ok", or the message of the [VoDecodeError] raised by [f].
fn vdtt_err(f : () -> Unit raise @clib.VoDecodeError) -> String {
  try {
    f()
    "ok"
  } catch {
    @clib.VoDecodeError(s) => s
  }
}

///|
test "generic tactics: payloads of another tag are rejected" {
  let raw = Gentactic::of_raw(vdtt_tac_a, 3)
  let r : RawGenericTactic = @clib.vo_of_bytes(@clib.vo_to_bytes(raw))
  assert_eq(gtac_prj_raw(vdtt_tac_a, r.value), 3)
  let forged : RawGenericTactic = {
    tag: vdtt_tac_a.to_any(),
    value: @clib.Dyn::inj(3, vdtt_tac_b.raw),
  }
  inspect(
    vdtt_err(() => {
      ignore((@clib.vo_of_bytes(@clib.vo_to_bytes(forged)) : RawGenericTactic))
    }),
    content="ill-typed generic tactic: vo_dyn_test_tb instead of vo_dyn_test_ta",
  )
  let forged : GlobGenericTactic = {
    tag: vdtt_tac_b.to_any(),
    value: @clib.Dyn::inj("x", vdtt_tac_a.glb),
  }
  inspect(
    vdtt_err(() => {
      ignore(
        (@clib.vo_of_bytes(@clib.vo_to_bytes(forged)) : GlobGenericTactic),
      )
    }),
    content="ill-typed generic tactic: vo_dyn_test_ta instead of vo_dyn_test_tb",
  )
}

///|
test "user reductions: payloads of another reduction or level are rejected" {
  let raw = RedexprUser::make(vdtt_red_a, 3)
  let b = @clib.vo_to_bytes(raw)
  let r : UserRedExpr[@pretyping.RLevel] = @clib.vo_of_bytes(b)
  assert_eq(r.tag, vdtt_red_a.tag.id())
  // a raw expression read as a glob one
  inspect(
    vdtt_err(() => {
      ignore((@clib.vo_of_bytes(b) : UserRedExpr[@pretyping.GLevel]))
    }),
    content="ill-typed user reduction: vo_dyn_test_ra(raw) instead of vo_dyn_test_ra(glb)",
  )
  let forged : UserRedExpr[@pretyping.RLevel] = {
    tag: vdtt_red_a.tag.id(),
    v: @clib.Dyn::inj(3, vdtt_red_b.rtag),
  }
  inspect(
    vdtt_err(() => {
      ignore(
        (
          @clib.vo_of_bytes(@clib.vo_to_bytes(forged)) : UserRedExpr[
            @pretyping.RLevel,
          ]
        ),
      )
    }),
    content="ill-typed user reduction: vo_dyn_test_rb(raw) instead of vo_dyn_test_ra(raw)",
  )
}
