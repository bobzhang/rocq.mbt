// Tests for the generic argument encoding (Genarg / Geninterp / Gensubst).

///|
let wit_int_t : @pretyping.GenargType[Int32, Int32, Int32] = @pretyping.Genarg::make0(
  "test_int",
)

///|
let wit_str_t : @pretyping.GenargType[String, String, Bool] = @pretyping.Genarg::make0(
  "test_str",
)

///|
test "genarg: base witnesses at each level" {
  let raw = @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit_int_t), 1)
  let glb = @pretyping.Genarg::in_gen(@pretyping.Genarg::glbwit(wit_int_t), 2)
  let top = @pretyping.Genarg::in_gen(@pretyping.Genarg::topwit(wit_int_t), 3)
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wit_int_t), raw),
    1,
  )
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::glbwit(wit_int_t), glb),
    2,
  )
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::topwit(wit_int_t), top),
    3,
  )
  // Different levels of a witness may have different types.
  let s = @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit_str_t), "x")
  let b = @pretyping.Genarg::in_gen(@pretyping.Genarg::topwit(wit_str_t), true)
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wit_str_t), s),
    "x",
  )
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::topwit(wit_str_t), b),
    true,
  )
  assert_true(@pretyping.Genarg::argt_name("test_int") is Some(_))
}

///|
test "genarg: list, option and pair witnesses" {
  let wl = @pretyping.Genarg::wit_list(wit_int_t)
  let wo = @pretyping.Genarg::wit_opt(wit_str_t)
  let wp = @pretyping.Genarg::wit_pair(wit_int_t, wit_str_t)
  let gl = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::rawwit(wl),
    @list.List([1, 2, 3]),
  )
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wl), gl),
    @list.List([1, 2, 3]),
  )
  let go = @pretyping.Genarg::in_gen(@pretyping.Genarg::topwit(wo), Some(false))
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::topwit(wo), go),
    Some(false),
  )
  let go2 = @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wo), None)
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wo), go2),
    None,
  )
  let gp = @pretyping.Genarg::in_gen(@pretyping.Genarg::glbwit(wp), (4, "y"))
  assert_eq(
    @pretyping.Genarg::out_gen(@pretyping.Genarg::glbwit(wp), gp),
    (4, "y"),
  )
  // Views
  match gl.view() {
    GAList(elt, l) => {
      assert_true(
        @pretyping.Genarg::argument_type_eq(
          elt,
          @pretyping.Genarg::unquote(@pretyping.Genarg::rawwit(wit_int_t)),
        ),
      )
      let xs = l.map(x => {
        @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wit_int_t), x)
      })
      assert_eq(xs, @list.List([1, 2, 3]))
      // Rebuild from the components.
      let gl2 = @pretyping.Genarg::list_of_genargs(elt, l)
      assert_eq(
        @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wl), gl2),
        @list.List([1, 2, 3]),
      )
    }
    _ => fail("expected a list view")
  }
  match gp.view() {
    GAPair(a, b) => {
      assert_eq(
        @pretyping.Genarg::out_gen(@pretyping.Genarg::glbwit(wit_int_t), a),
        4,
      )
      assert_eq(
        @pretyping.Genarg::out_gen(@pretyping.Genarg::glbwit(wit_str_t), b),
        "y",
      )
    }
    _ => fail("expected a pair view")
  }
  match go.view() {
    GAOpt(_, Some(x)) =>
      assert_eq(
        @pretyping.Genarg::out_gen(@pretyping.Genarg::topwit(wit_str_t), x),
        false,
      )
    _ => fail("expected an option view")
  }
}

///|
test "genarg: type mismatch detection" {
  let g = @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit_int_t), 1)
  assert_false(
    @pretyping.Genarg::has_type(g, @pretyping.Genarg::rawwit(wit_str_t)),
  )
  assert_true(
    @pretyping.Genarg::has_type(g, @pretyping.Genarg::rawwit(wit_int_t)),
  )
  assert_eq(
    @pretyping.Genarg::out_gen_opt(@pretyping.Genarg::rawwit(wit_str_t), g),
    None,
  )
  // A list of ints is not a list of strings, nor an int.
  let gl = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::rawwit(@pretyping.Genarg::wit_list(wit_int_t)),
    @list.List([1]),
  )
  assert_false(
    @pretyping.Genarg::has_type(
      gl,
      @pretyping.Genarg::rawwit(@pretyping.Genarg::wit_list(wit_str_t)),
    ),
  )
  assert_false(
    @pretyping.Genarg::has_type(gl, @pretyping.Genarg::rawwit(wit_int_t)),
  )
  assert_false(@pretyping.Genarg::genarg_type_eq(wit_int_t, wit_str_t))
  assert_true(@pretyping.Genarg::genarg_type_eq(wit_int_t, wit_int_t))
}

///|
test "panic genarg: out_gen with the wrong witness" {
  let g = @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit_int_t), 1)
  ignore(@pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wit_str_t), g))
}

///|
test "panic genarg: duplicate argument name" {
  let _ : @pretyping.GenargType[Int32, Int32, Int32] = @pretyping.Genarg::make0(
    "test_int",
  )
}

///|
test "geninterp: values and tags" {
  let ty : @pretyping.ValTyp[Int32] = @pretyping.Geninterp::val_create(
    "test_val_int",
  )
  let tag = @pretyping.Geninterp::val_base(ty)
  let v = @pretyping.Geninterp::val_inject(tag, 42)
  assert_eq(@pretyping.Geninterp::val_project(tag, v), Some(42))
  let ltag = @pretyping.Geninterp::val_list(tag)
  let lv = @pretyping.Geninterp::val_inject(ltag, @list.List([1, 2]))
  assert_eq(
    @pretyping.Geninterp::val_project(ltag, lv),
    Some(@list.List([1, 2])),
  )
  assert_eq(@pretyping.Geninterp::val_project(tag, lv), None)
  let ptag = @pretyping.Geninterp::val_pair(
    tag,
    @pretyping.Geninterp::val_opt(tag),
  )
  let pv = @pretyping.Geninterp::val_inject(ptag, (1, Some(2)))
  assert_eq(@pretyping.Geninterp::val_project(ptag, pv), Some((1, Some(2))))
}

///|
test "geninterp: val_tag of base and composite witnesses" {
  let wit : @pretyping.GenargType[Int32, Int32, Int32] = @pretyping.Genarg::make0(
    "test_val_tag",
  )
  // witnesses built before the registration see the registered tag
  let top = @pretyping.Genarg::topwit(wit)
  let nested = @pretyping.Genarg::topwit(
    @pretyping.Genarg::wit_pair(
      @pretyping.Genarg::wit_list(wit),
      @pretyping.Genarg::wit_opt(wit),
    ),
  )
  let ty : @pretyping.ValTyp[Int32] = @pretyping.Geninterp::val_create(
    "test_val_tag_repr",
  )
  let tag = @pretyping.Geninterp::val_base(ty)
  @pretyping.Geninterp::register_val0(wit, Some(tag))
  let base = @pretyping.Geninterp::val_tag(top)
  assert_eq(base.repr(), tag.repr())
  assert_eq(@pretyping.Geninterp::val_inject(base, 3).prj(ty), Some(3))
  // a witness rebuilt from its base tag shares the registration
  let again = @pretyping.Genarg::extra_arg(@pretyping.Genarg::get_arg_tag(wit))
  assert_eq(
    @pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(again)).repr(),
    tag.repr(),
  )
  // composite tags are the compositions of the registered ones
  let by_hand = @pretyping.Geninterp::val_pair(
    @pretyping.Geninterp::val_list(tag),
    @pretyping.Geninterp::val_opt(tag),
  )
  let composite = @pretyping.Geninterp::val_tag(nested)
  assert_eq(composite.repr(), by_hand.repr())
  for x in [(@list.List([1, 2]), Some(3)), (@list.List([]), None)] {
    let v = @pretyping.Geninterp::val_inject(composite, x)
    assert_eq(@pretyping.Geninterp::val_project(by_hand, v), Some(x))
    let v = @pretyping.Geninterp::val_inject(by_hand, x)
    assert_eq(@pretyping.Geninterp::val_project(composite, v), Some(x))
  }
  // a value of another shape is not projected
  let v = @pretyping.Geninterp::val_inject(tag, 1)
  assert_eq(@pretyping.Geninterp::val_project(composite, v), None)
}

///|
test "geninterp: a base type represented by a composite tag" {
  let wit : @pretyping.GenargType[Int32, Int32, @list.List[Int32]] = @pretyping.Genarg::make0(
    "test_val_tag_list",
  )
  let ty : @pretyping.ValTyp[Int32] = @pretyping.Geninterp::val_create(
    "test_val_tag_elt",
  )
  let tag = @pretyping.Geninterp::val_list(@pretyping.Geninterp::val_base(ty))
  @pretyping.Geninterp::register_val0(wit, Some(tag))
  let t = @pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit))
  assert_eq(t.repr(), tag.repr())
  let v = @pretyping.Geninterp::val_inject(t, @list.List([1, 2]))
  assert_eq(@pretyping.Geninterp::val_project(tag, v), Some(@list.List([1, 2])))
}

///|
test "panic geninterp: val_tag of an unregistered type" {
  let wit : @pretyping.GenargType[Int32, Int32, Int32] = @pretyping.Genarg::make0(
    "test_val_tag_missing",
  )
  ignore(@pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit)))
}

///|
test "panic geninterp: duplicate registration" {
  let wit : @pretyping.GenargType[Int32, Int32, Int32] = @pretyping.Genarg::make0(
    "test_val_tag_dup",
  )
  let ty : @pretyping.ValTyp[Int32] = @pretyping.Geninterp::val_create(
    "test_val_tag_dup_repr",
  )
  let tag = Some(@pretyping.Geninterp::val_base(ty))
  @pretyping.Geninterp::register_val0(wit, tag)
  @pretyping.Geninterp::register_val0(wit, tag)
}
