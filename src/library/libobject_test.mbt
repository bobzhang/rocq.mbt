///|
test "libobject: declare, cache, classify, discharge" {
  let log : Array[String] = []
  let decl : @library.ObjectDeclaration[Int32, Int32, Int32] = {
    ..@library.default_object("test-libobject-int"),
    cache_function: n => log.push("cache " + n.to_string()),
    load_function: (i, n) => {
      log.push("load " + i.to_string() + " " + n.to_string())
    },
    classify_function: n => if n > 0 { Substitute } else { Dispose },
    subst_function: (_, n) => n + 100,
    discharge_function: n => if n > 1 { Some(n * 10) } else { None },
  }
  let inj = @library.declare_object(decl)
  let o = inj(5)
  assert_eq(@library.object_name(o), "test-libobject-int")
  assert_eq(@library.object_stage(o), Interp)
  @library.cache_object(lo_dummy_prefix(), o)
  @library.load_object(2, lo_dummy_prefix(), o)
  assert_eq(log, ["cache 5", "load 2 5"])
  assert_eq(@library.classify_object(o), Substitute)
  assert_eq(@library.classify_object(inj(0)), Dispose)
  let o2 = @library.subst_object(@kernel.empty_subst, o)
  @library.cache_object(lo_dummy_prefix(), o2)
  assert_eq(log[2], "cache 105")
  match @library.discharge_object(o) {
    Some(d) => {
      let o3 = @library.rebuild_object(d)
      @library.cache_object(lo_dummy_prefix(), o3)
      assert_eq(log[3], "cache 50")
    }
    None => fail("expected a discharged object")
  }
  assert_true(@library.discharge_object(inj(1)) is None)
}

///|
test "libobject: named objects and filters" {
  let seen : Array[String] = []
  let decl : @library.ObjectDeclaration[
    Int32,
    (@library.ObjectName, Int32),
    Int32,
  ] = {
    ..@library.default_object("test-libobject-named"),
    cache_function: arg => {
      seen.push(@library.string_of_path(arg.0.0) + ":" + arg.0.1.to_string())
    },
    classify_function: _ => Keep,
  }
  let inj = @library.declare_named_object(decl)
  let prefix : @library.ObjectPrefix = {
    obj_path: @library.path_of_string("Top.M"),
    obj_mp: MPfile({ ids: ["Top"], }),
  }
  @library.cache_object(prefix, inj("x", 1))
  assert_eq(seen, ["Top.M.x:Top.x"])
  let cat = @library.create_category("test-libobject-cat")
  assert_true(@library.in_filter(cat=Some(cat), @library.unfiltered))
  let f = @library.make_filter(finite=true, [
    @lib.CAst::make("test-libobject-cat"),
  ])
  assert_true(@library.in_filter(cat=Some(cat), f))
  assert_false(@library.in_filter(cat=None, f))
  let nf = @library.make_filter(finite=false, [
    @lib.CAst::make("test-libobject-cat"),
  ])
  assert_false(@library.in_filter(cat=Some(cat), nf))
  assert_true(@library.in_filter(cat=None, nf))
  assert_true(@library.filter_and(f, nf) is None)
  assert_true(
    @library.filter_eq(@library.filter_or(f, nf), @library.filter_or(nf, f)),
  )
  let unknown = try {
    ignore(@library.make_filter(finite=true, [@lib.CAst::make("no-such-cat")]))
    false
  } catch {
    @lib.UserError(_) => true
  }
  assert_true(unknown)
}

///|
test "libobject: object_with_locality" {
  let cached : Array[Int32] = []
  let inj = @library.declare_object(
    @library.object_with_locality(
      "test-libobject-locality",
      cache=n => cached.push(n),
      subst=None,
      discharge=n => n,
    ),
  )
  let p = lo_dummy_prefix()
  @library.cache_object(p, inj((Local, 1)))
  assert_eq(@library.classify_object(inj((Local, 1))), Dispose)
  assert_eq(@library.classify_object(inj((Export, 1))), Keep)
  // loading: only SuperGlobal objects
  @library.load_object(1, p, inj((Export, 2)))
  @library.load_object(1, p, inj((SuperGlobal, 3)))
  // opening: only Export objects, at depth 1
  @library.open_object(@library.unfiltered, 1, p, inj((Export, 4)))
  @library.open_object(@library.unfiltered, 2, p, inj((Export, 5)))
  @library.open_object(@library.unfiltered, 1, p, inj((SuperGlobal, 6)))
  assert_eq(cached, [1, 3, 4])
  assert_true(@library.discharge_object(inj((Local, 1))) is None)
}

///|
/// The prefix of objects cached outside any library segment.
fn lo_dummy_prefix() -> @library.ObjectPrefix {
  { obj_path: @library.dummy_full_path, obj_mp: @kernel.ModPath::dummy(), }
}
