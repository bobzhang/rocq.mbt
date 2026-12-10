// Tests of g_auto.mlg: the tactics of auto / eauto / autounfold and the
// arguments [hintbases] / [auto_using], parsed, printed back and run on
// goals (helpers of extratactics_test.mbt).

///|
test "g_auto: parsing and printing" {
  extac_test_with("GAutoParse", _ => {
    inspect(
      extac_test_raw("eassumption"),
      content=(
        #|eassumption
      ),
    )
    inspect(
      extac_test_raw("eexact O"),
      content=(
        #|eexact O
      ),
    )
    inspect(
      extac_test_raw("trivial"),
      content=(
        #|trivial
      ),
    )
    inspect(
      extac_test_raw("trivial with *"),
      content=(
        #|trivial with *
      ),
    )
    inspect(
      extac_test_raw("info_trivial using I with core"),
      content=(
        #|info_trivial using I with core
      ),
    )
    inspect(
      extac_test_raw("debug trivial"),
      content=(
        #|debug trivial
      ),
    )
    inspect(
      extac_test_raw("auto"),
      content=(
        #|auto
      ),
    )
    inspect(
      extac_test_raw("auto 3 using I, O with db1 db2"),
      content=(
        #|auto  3 using I, O with db1 db2
      ),
    )
    inspect(
      extac_test_raw("auto with *"),
      content=(
        #|auto with *
      ),
    )
    inspect(
      extac_test_raw("debug auto n"),
      content=(
        #|debug auto  n
      ),
    )
    inspect(
      extac_test_raw("info_auto"),
      content=(
        #|info_auto
      ),
    )
    inspect(
      extac_test_raw("eauto"),
      content=(
        #|eauto
      ),
    )
    inspect(
      extac_test_raw("eauto 5 with core"),
      content=(
        #|eauto  5 with core
      ),
    )
    inspect(
      extac_test_raw("debug eauto using I"),
      content=(
        #|debug eauto using I
      ),
    )
    inspect(
      extac_test_raw("info_eauto 2"),
      content=(
        #|info_eauto  2
      ),
    )
    inspect(
      extac_test_raw("autounfold"),
      content=(
        #|autounfold
      ),
    )
    inspect(
      extac_test_raw("autounfold with db in H |- *"),
      content=(
        #|autounfold with db in H |- *
      ),
    )
    inspect(
      extac_test_raw("autounfold_one with db in H"),
      content=(
        #|autounfold_one with db in H
      ),
    )
    inspect(
      extac_test_raw("autounfold_one"),
      content=(
        #|autounfold_one
      ),
    )
    inspect(
      extac_test_raw("unify O O"),
      content=(
        #|unify O O
      ),
    )
    inspect(
      extac_test_raw("unify O O with core"),
      content=(
        #|unify O O with core
      ),
    )
    inspect(
      extac_test_raw("convert O O"),
      content=(
        #|convert O O
      ),
    )
  })
}

///|
test "g_auto: glob printing" {
  extac_test_with("GAutoGlob", _ => {
    inspect(
      extac_test_glob("auto 3 using I, O with db1 db2"),
      content=(
        #|auto  3 using I, O with db1 db2
      ),
    )
    inspect(
      extac_test_glob("eauto using I"),
      content=(
        #|eauto using I
      ),
    )
    inspect(
      extac_test_glob("trivial with *"),
      content=(
        #|trivial with *
      ),
    )
  })
}

///|
test "g_auto: auto, eauto, trivial, unify" {
  extac_test_with("GAutoRun", t => {
    t.goal("True")
    inspect(
      t.tac_err("auto with nodb"),
      content=(
        #|[0-14] No such Hint database: nodb.
      ),
    )
    inspect(t.tac("auto using I"), content="")
    inspect(
      t.show(),
      content=(
        #||No more goals.
      ),
    )
    t.quiet(["Abort."])
    inspect(t.run("Create HintDb mydb."), content="")
    inspect(t.run("Hint Resolve I : mydb."), content="")
    t.goal("True")
    inspect(t.tac("trivial"), content="")
    inspect(
      t.show(),
      content=(
        #||1 goal
        #|  
        #|  ============================
        #|  True
      ),
    )
    inspect(t.tac("trivial with mydb"), content="")
    inspect(
      t.show(),
      content=(
        #||No more goals.
      ),
    )
    t.quiet(["Abort."])
    t.goal("forall A B : Prop, A -> (A -> B) -> B")
    inspect(t.tac("eauto"), content="")
    inspect(
      t.show(),
      content=(
        #||No more goals.
      ),
    )
    t.quiet(["Abort."])
    t.goal("True")
    inspect(
      t.tac_err("unify O (S O) with nodb"),
      content=(
        #|[0-23] Hint table nodb not found
      ),
    )
    inspect(
      t.tac_err("unify O (S O)"),
      content=(
        #|[0-13] Unable to unify "O" with "S O".
      ),
    )
    inspect(t.tac("unify O O with mydb"), content="")
    t.quiet(["Abort."])
  })
}
