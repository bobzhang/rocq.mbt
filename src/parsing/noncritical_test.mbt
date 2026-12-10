// Noncritical OCaml exceptions raised by parsing are catchable errors (not
// [abort]): [CLexer.terminal] on an empty token fails with
// [Failure "empty token."], which the vernac toplevel prints (e.g. a
// notation whose terminal is only blanks).

///|
test "CLexer.terminal_exn: an empty token raises Failure" {
  let r = try {
    ignore(@parsing.CLexer::terminal_exn("  "))
    "ok"
  } catch {
    Failure(msg) => "Failure(" + msg + ")"
    _ => "other"
  }
  assert_eq(r, "Failure(empty token.)")
  // blanks are removed; identifiers and symbols are fine
  let r = try {
    ignore(@parsing.CLexer::terminal_exn(" foo "))
    ignore(@parsing.CLexer::terminal_exn("+ +"))
    "ok"
  } catch {
    _ => "error"
  }
  assert_eq(r, "ok")
}
