// Noncritical OCaml exceptions ([Not_found], [Failure], [Invalid_argument])
// raised by interp are catchable errors (not [abort]): a handler can observe
// them, as [try ... with] can in OCaml. The helpers [it_*] are defined in
// interp_env_test.mbt.

///|
fn inc_name(f : () -> Unit raise) -> String {
  try f() catch {
    @clib.NotFound => "Not_found"
    @clib.InvalidArgument(msg) => "Invalid_argument(" + msg + ")"
    Failure(msg) => "Failure(" + msg + ")"
    _ => "other"
  } noraise {
    _ => "ok"
  }
}

///|
test "compare_notation_constr: List.hd on an empty tail stack raises Failure" {
  // [t1] is compared with the iterator of a recursive pattern and no ".."
  // was met: [List.hd !tail] fails (uncaught by compare_notation_constr).
  let t1 = @interp.NotationConstr::NRef(ConstructRef(it_o_c()), None)
  let t2 = @interp.NotationConstr::NList(
    "x",
    "y",
    NHole(GInternalHole),
    NHole(GInternalHole),
    false,
  )
  let vars = (@list.List([]), @list.List(["x", "y"]))
  assert_eq(
    inc_name(() => ignore(@interp.strictly_finer_notation_constr(vars, t1, t2))),
    "Failure(hd)",
  )
  assert_eq(
    inc_name(() => {
      ignore(
        @interp.strictly_finer_interpretation_than(
          (@list.List([]), t1),
          (@list.List([]), t2),
        ),
      )
    }),
    "Failure(hd)",
  )
  // equality ([lt = false]) never reaches [List.hd]
  assert_false(@interp.eq_notation_constr(vars, t1, t2))
  // the other errors of the comparison are still caught: [false]
  assert_eq(
    inc_name(() => {
      assert_false(@interp.strictly_finer_notation_constr(vars, t2, t1))
    }),
    "ok",
  )
}
