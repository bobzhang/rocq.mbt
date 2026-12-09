///|
test "summary: freeze / unfreeze of references" {
  let r = @library.Summary::ref_(name="test-summary-r1", 1)
  let (s, tag) = @library.Summary::ref_tag(name="test-summary-r2", "a")
  let frozen = @library.InterpFrozen::freeze_summaries()
  assert_eq(frozen.project_from_summary(tag), "a")
  r.val = 42
  s.val = "b"
  frozen.unfreeze_summaries()
  assert_eq(r.val, 1)
  assert_eq(s.val, "a")
  // modify a snapshot
  let frozen2 = frozen.modify_summary(tag, "c")
  frozen2.unfreeze_summaries()
  assert_eq(s.val, "c")
  assert_eq(frozen.project_from_summary(tag), "a")
  // init restores initial values
  r.val = 7
  s.val = "d"
  @library.InterpFrozen::init_summaries()
  assert_eq(r.val, 1)
  assert_eq(s.val, "a")
  // removing from a snapshot: partial unfreeze leaves the table alone
  let frozen3 = frozen.remove_from_summary(tag)
  s.val = "e"
  frozen3.unfreeze_summaries(partial=true)
  assert_eq(s.val, "e")
  let missing = try {
    ignore(frozen3.project_from_summary(tag))
    false
  } catch {
    @library.NotFound => true
  }
  assert_true(missing)
}

///|
test "summary: stages are independent" {
  let ri = @library.Summary::ref_(name="test-summary-interp", 0)
  let rs = @library.Summary::ref_(stage=Synterp, name="test-summary-synterp", 0)
  @library.Summary::declare_ml_modules_summary({
    stage: Synterp,
    freeze_function: () => [],
    unfreeze_function: _ => (),
    init_function: () => (),
  })
  let fi = @library.InterpFrozen::freeze_summaries()
  let fs = @library.SynterpFrozen::freeze_summaries()
  ri.val = 1
  rs.val = 1
  fi.unfreeze_summaries()
  assert_eq(ri.val, 0)
  assert_eq(rs.val, 1)
  fs.unfreeze_summaries()
  assert_eq(rs.val, 0)
}

///|
test "summary: local refs and marshalling" {
  let (r, tag) = @library.Summary::ref_tag(name="test-summary-m1", 5)
  let l = @library.Summary::local_ref(name="test-summary-local", 3)
  l.val = 4
  let frozen = @library.InterpFrozen::freeze_summaries()
  let marsh = frozen.make_marshallable()
  assert_eq(marsh.project_from_summary(tag), 5)
  l.val = 10
  r.val = 6
  marsh.unfreeze_summaries()
  // the local ref was dropped by marshalling and goes back to its initial value
  assert_eq(l.val, 3)
  assert_eq(r.val, 5)
  frozen.unfreeze_summaries()
  assert_eq(l.val, 4)
}

///|
test "summary: observables" {
  let obs : @library.Observable[Int32] = @library.Observable::new(
    stage=Interp,
    is_local=false,
    name="test-summary-observers",
  )
  let t1 = obs.register(name="one", 1)
  let t2 = obs.register(name="two", 2)
  assert_false(obs.is_active(t1))
  let frozen = @library.InterpFrozen::freeze_summaries()
  obs.activate(t1)
  obs.activate(t2)
  assert_eq(obs.all_active(), [("two", 2), ("one", 1)])
  obs.deactivate(t1)
  assert_eq(obs.all_active(), [("two", 2)])
  frozen.unfreeze_summaries()
  assert_eq(obs.all_active(), [])
}

///|
test "summary: dump lists the declared tables" {
  let names = @library.Summary::dump().map(p => p.1)
  assert_true(names.contains("test-summary-r1-SUMMARY"))
  assert_true(names.contains("xreftab-SUMMARY"))
}
