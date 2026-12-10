// Noncritical OCaml exceptions ([Not_found], [Failure], [Invalid_argument])
// raised by the printers are catchable errors (not [abort]): a handler can
// observe them, as [try ... with] can in OCaml, and the vernac toplevel
// prints them. The helpers [it_*] are defined in printing_env_test.mbt.

///|
fn prtnc_name(f : () -> Unit raise) -> String {
  f() catch {
    @library.NotFound => "Not_found"
    @clib.InvalidArgument(msg) => "Invalid_argument(" + msg + ")"
    Failure(msg) => "Failure(" + msg + ")"
    _ => "other"
  } noraise {
    _ => "ok"
  }
}

///|
test "Ppextend.find_notation_printing_rule: no rule raises Not_found" {
  let ntn : @interp.Notation = {
    ntn_entry: InConstrEntry,
    ntn_key: "_ noncritical_test_unknown_notation _",
  }
  assert_eq(
    prtnc_name(() => ignore(@printing.find_notation_printing_rule(None, ntn))),
    "Not_found",
  )
  assert_eq(
    prtnc_name(() => {
      ignore(
        @printing.find_notation_printing_rule(Some(LastLonelyNotation), ntn),
      )
    }),
    "Not_found",
  )
}

///|
test "pr_context_limit_compact: a negative Hyps Limit raises Failure" {
  // [Set Hyps Limit -1]: [CList.chop (-1)] fails (uncaught upstream)
  let env = it_setup()
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(
    prtnc_name(() => {
      ignore(@printing.pr_context_limit_compact(n=-1, env, sigma))
    }),
    "Failure(List.chop)",
  )
  assert_eq(
    prtnc_name(() => {
      ignore(@printing.pr_context_limit_compact(n=0, env, sigma))
    }),
    "ok",
  )
}
