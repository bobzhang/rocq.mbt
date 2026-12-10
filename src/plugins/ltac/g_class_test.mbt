// Tests of g_class.mlg: typeclasses eauto and the tactics of type classes,
// parsed, printed back and run on goals (helpers of extratactics_test.mbt).

///|
test "g_class: parsing and printing" {
  extac_test_with("GClassParse", _ => {
    inspect(
      extac_test_raw("typeclasses eauto"),
      content=(
        #|typeclasses eauto
      ),
    )
    inspect(
      extac_test_raw("typeclasses eauto 3"),
      content=(
        #|typeclasses eauto  3
      ),
    )
    inspect(
      extac_test_raw("typeclasses eauto bfs"),
      content=(
        #|typeclasses eauto bfs
      ),
    )
    inspect(
      extac_test_raw("typeclasses eauto dfs 2 with db1 db2"),
      content=(
        #|typeclasses eauto dfs  2 with db1 db2
      ),
    )
    inspect(
      extac_test_raw("typeclasses eauto best_effort with db"),
      content=(
        #|typeclasses eauto best_effort with db
      ),
    )
    inspect(
      extac_test_raw("typeclasses eauto with db"),
      content=(
        #|typeclasses eauto with db
      ),
    )
    inspect(
      extac_test_raw("not_evar O"),
      content=(
        #|not_evar O
      ),
    )
    inspect(
      extac_test_raw("is_ground O"),
      content=(
        #|is_ground O
      ),
    )
    inspect(
      extac_test_raw("autoapply O with typeclass_instances"),
      content=(
        #|autoapply O with typeclass_instances
      ),
    )
  })
}

///|
test "g_class: typeclasses eauto, is_ground, not_evar" {
  extac_test_with("GClassRun", t => {
    ignore(t.run("Class C := { c : nat }."))
    ignore(t.run("Instance iC : C := { c := O }."))
    t.goal("C")
    inspect(t.tac("typeclasses eauto"), content="")
    inspect(
      t.show(),
      content=(
        #||No more goals.
      ),
    )
    t.quiet(["Abort."])
    t.goal("True")
    inspect(t.tac("is_ground O"), content="")
    inspect(t.tac("not_evar O"), content="")
    inspect(
      t.tac_err("typeclasses eauto with nodb"),
      content=(
        #|[0-27] Tactic failure: Proof search failed.
      ),
    )
    t.quiet(["Abort."])
  })
}
