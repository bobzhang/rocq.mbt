// Tests of the pure helpers of ssrcommon.mbt (internal names, hints,
// hypotheses, builders, MakeState).

///|
fn ssrc_test_ctx(ids : Array[String]) -> @kernel.NamedContextVal {
  let ty : @kernel.Constr = Sort(Prop)
  ids.fold(init=@kernel.empty_named_context_val, (ctx, id) => {
    ctx.push(ProofVar, NLocalAssum(id, Relevant, ty))
  })
}

///|
fn ssrc_test_error(f : () -> Unit raise) -> Error? {
  try {
    f()
    None
  } catch {
    e => Some(e)
  }
}

///|
test "tagged and discharged names" {
  inspect(@ssr.mk_tagged_id("‗evar_", 3), content="‗evar_3‗")
  assert_true(@ssr.mk_evar_name(2) is Name("‗evar_2‗"))
  assert_true(@ssr.is_tagged("‗evar_", "‗evar_12‗"))
  assert_false(@ssr.is_tagged("‗evar_", "‗evar_‗"))
  assert_false(@ssr.is_tagged("‗evar_", "‗evar_1x‗"))
  assert_false(@ssr.is_tagged("‗evar_", "evar_1"))
  assert_true(@ssr.is_dll("‗x", 0))
  assert_true(@ssr.is_dll("x‗", 1))
  assert_false(@ssr.is_dll("x‗", 0))
  let d = @ssr.mk_discharged_id("H")
  inspect(d, content="‗discharged_H‗")
  assert_true(@ssr.is_discharged_id(d))
  assert_true(@ssr.has_discharged_tag(d))
  assert_false(@ssr.is_discharged_id("H"))
}

///|
test "internal names" {
  let id = @ssr.mk_internal_id("my internal name")
  inspect(id, content="‗my_internal_name‗")
  assert_true(@ssr.is_internal_name(id))
  assert_false(@ssr.is_internal_name("‗my_other_name‗"))
  @ssr.add_internal_name(s => s == "‗custom‗")
  assert_true(@ssr.is_internal_name("‗custom‗"))
  inspect(@ssr.top_id, content="‗top_assumption‗")
}

///|
test "mk_anon_id" {
  inspect(@ssr.mk_anon_id("x", ssrc_test_ctx([])), content="‗x‗")
  inspect(@ssr.mk_anon_id("x", ssrc_test_ctx(["‗x‗"])), content="‗x1‗")
  inspect(
    @ssr.mk_anon_id("x", ssrc_test_ctx(["‗x‗", "‗x1‗", "y"])),
    content="‗x2‗",
  )
  inspect(
    @ssr.mk_anon_id("x", ssrc_test_ctx(["‗x‗", "‗x9‗"])),
    content="‗x10‗",
  )
  inspect(
    @ssr.mk_anon_id("x9", ssrc_test_ctx(["‗x9‗"])),
    content="‗x10‗",
  )
  inspect(
    @ssr.mk_anon_id("Hyp", ssrc_test_ctx(["‗Hyp‗", "‗Hyp0‗"])),
    content="‗Hyp1‗",
  )
  // an internal name gets an extra '‗'
  let _ = @ssr.mk_internal_id("int")
  inspect(@ssr.mk_anon_id("int", ssrc_test_ctx([])), content="‗‗int‗")
}

///|
test "mk_anon_id: has_wildcard_tag raises on short names like upstream" {
  @ssr.init_ssrcommon_2()
  let r = ssrc_test_error(() => {
    ignore(@ssr.mk_anon_id("the_", ssrc_test_ctx([])))
  })
  assert_true(r is Some(@clib.InvalidArgument(_)))
}

///|
test "hypotheses" {
  let h = @ssr.SsrHyp((None, "H"))
  let x = @ssr.SsrHyp((None, "x"))
  inspect(@ssr.hyp_id(h), content="H")
  assert_eq(@ssr.hyps_ids(@list.List([h, x])).to_array(), ["H", "x"])
  inspect(@ssr.hoi_id(Hyp(h)), content="H")
  inspect(@ssr.hoi_id(Id_(x)), content="x")
  @ssr.check_hyps_uniq(@list.List([]), @list.List([h, x]))
  let r = ssrc_test_error(() => {
    @ssr.check_hyps_uniq(@list.List([]), @list.List([h, x, h]))
  })
  match r {
    Some(@lib.UserError(_, msg)) =>
      inspect(@lib.string_of_ppcmds(msg), content="Duplicate assumption H")
    _ => fail("expected a user error")
  }
  let ctx = @list.List([
    @kernel.NamedDecl::NLocalAssum("H", Relevant, Sort(Prop)),
  ])
  assert_true(@ssr.test_hyp_exists(ctx, h))
  assert_false(@ssr.test_hyp_exists(ctx, x))
  @ssr.check_hyp_exists(ctx, h)
  let r = ssrc_test_error(() => @ssr.check_hyp_exists(ctx, x))
  match r {
    Some(@lib.UserError(_, msg)) =>
      inspect(@lib.string_of_ppcmds(msg), content="No assumption is named x")
    _ => fail("expected a user error")
  }
}

///|
test "hints" {
  let (b, l) = @ssr.mk_hint(3)
  assert_false(b)
  debug_inspect(
    l,
    content=(
      #|<List: [Some(3)]>
    ),
  )
  let (b, l) : (Bool, @list.List[Int32]) = @ssr.nullhint()
  assert_true(b && l.is_empty())
  let (b, l) : @ssr.SsrHint[Int32] = @ssr.nohint()
  assert_true(!b && l.is_empty())
  debug_inspect(@ssr.mk_orhint(1), content="(true, 1)")
}

///|
test "arrays" {
  debug_inspect(
    @ssr.array_app_tl([1, 2, 3], @list.List([4])),
    content=(
      #|<List: [2, 3, 4]>
    ),
  )
  debug_inspect(
    @ssr.array_list_of_tl([1, 2, 3]),
    content=(
      #|<List: [2, 3]>
    ),
  )
  let r = ssrc_test_error(() => {
    ignore(@ssr.array_list_of_tl(([] : Array[Int32])))
  })
  assert_true(r is Some(@clib.InvalidArgument("array_list_of_tl")))
  // [f] is applied from the last element
  let seen = []
  let _ = @ssr.array_fold_right_from(
    1,
    (x, acc) => {
      seen.push(x)
      acc + x
    },
    [10, 20, 30],
    0,
  )
  debug_inspect(seen, content="[30, 20]")
  inspect(@ssr.option_assert_get(Some(1), @lib.str("no")), content="1")
}

///|
test "glob_constr and constr_expr builders" {
  let holes = @ssr.mk_r_holes(3)
  inspect(holes.length(), content="3")
  assert_true(@ssr.is_r_holes(holes))
  assert_false(@ssr.is_r_holes(@list.List([@ssr.mk_r_var("x")])))
  assert_true(
    @ssr.mk_r_app(@ssr.mk_r_var("f"), @list.List([])).get()
    is GRef(VarRef("f"), _),
  )
  assert_true(@ssr.mk_rltac_var("x").get() is GVar("x"))
  let choles = @ssr.mk_c_holes(2)
  assert_true(@ssr.is_c_holes(choles))
  assert_true(@ssr.is_c_holes(@list.List([])))
  assert_false(@ssr.is_c_holes(@list.List([@ssr.mk_c_var("x")])))
  // [false] on the empty list, hence on every list, as upstream
  assert_false(
    @ssr.is_cx_holes(@list.List([(@ssr.mk_c_hole(None), (None : Int32?))])),
  )
  assert_false(
    @ssr.is_cx_holes(
      (@list.List([]) : @list.List[(@interp.ConstrExpr, Int32?)]),
    ),
  )
}

///|
test "ast closure terms" {
  let t = @ssr.mk_ast_closure_term(AParens, @ssr.mk_c_var("x"))
  assert_true(t.interp_env is None && t.glob_env is None)
  let (k, (_, c)) = @ssr.ssrterm_of_ast_closure_term(t)
  debug_inspect(k, content="InParens")
  assert_true(c is Some(_))
  let (k, _) = @ssr.ssrterm_of_ast_closure_term(
    @ssr.mk_ast_closure_term(AAt, @ssr.mk_c_var("x")),
  )
  debug_inspect(k, content="WithAt")
  let (k, _) = @ssr.ssrterm_of_ast_closure_term(
    @ssr.mk_ast_closure_term(ADoubleParens, @ssr.mk_c_var("x")),
  )
  debug_inspect(k, content="NoFlag")
  let (k, (g, _)) = @ssr.mk_lterm(@ssr.mk_c_var("y"))
  debug_inspect(k, content="NoFlag")
  assert_true(g.get() is GHole(_))
}

///|
test "ssrdgens_of_parsed_dgens" {
  let g = @ssr.ssrdgens_of_parsed_dgens((@list.List([]), @list.List([])))
  assert_true(g.dgens.is_empty() && g.gens.is_empty())
  let gen = ((None, None), @ssrmatching.cpattern_of_id("x"))
  let g = @ssr.ssrdgens_of_parsed_dgens(
    (@list.List([@list.List([gen])]), @list.List([])),
  )
  assert_true(g.dgens.is_empty() && g.gens.length() == 1)
  let g = @ssr.ssrdgens_of_parsed_dgens(
    (@list.List([@list.List([gen, gen]), @list.List([gen])]), @list.List([])),
  )
  assert_true(g.dgens.length() == 2 && g.gens.length() == 1)
}

///|
test "mk_eta_app" {
  let f : @kernel.Constr = Var("f")
  inspect(@ssr.mk_eta_app(f, 0, 1) == f, content="true")
  assert_true(@ssr.mk_eta_app(f, 2, 1) is App(Var("f"), [Rel(2), Rel(1)]))
  assert_true(@ssr.mk_eta_app(f, -2, 1) is App(Var("f"), [Rel(1), Rel(2)]))
}

///|
test "interp_clr" {
  let sigma = @engine.EvarMap::from_env(@kernel.Env::empty())
  let h = @ssr.SsrHyp((None, "H"))
  let clr = @list.List([h])
  let v : @kernel.Constr = Var("x")
  assert_eq(
    @ssr.hyps_ids(@ssr.interp_clr(sigma, (Some(clr), (NoFlag, v)))).to_array(),
    ["x", "H"],
  )
  assert_eq(
    @ssr.hyps_ids(@ssr.interp_clr(sigma, (Some(clr), (InParens, v)))).to_array(),
    ["H"],
  )
  assert_true(@ssr.interp_clr(sigma, (None, (NoFlag, v))).is_empty())
}

///|
test "is_*_ref and constr_name" {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  let v : @kernel.Constr = Var("x")
  assert_true(@ssr.constr_name(sigma, v) is Name("x"))
  let app : @kernel.Constr = App(v, [Rel(1)])
  assert_true(@ssr.constr_name(sigma, app) is Name("x"))
  assert_true(@ssr.constr_name(sigma, Rel(1)) is Anonymous)
  assert_false(@ssr.is_const_ref(env, sigma, v, VarRef("x")))
  assert_false(@ssr.is_ind_ref(env, sigma, v, VarRef("x")))
  assert_false(@ssr.is_construct_ref(env, sigma, v, VarRef("x")))
}

///|
/// Runs [tac] on one goal [Prop] in the empty environment.
fn ssrc_test_run(tac : @engine.Tactic[Unit]) -> Unit raise {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  let (_, pv) = @engine.proofview_init(sigma, @list.List([(env, Sort(Prop))]))
  let _ = @engine.apply(
    name="ssrcommon_test",
    poly=@engine.PolyFlags::default(),
    env,
    tac,
    pv,
  )
}

///|
test "MakeState" {
  let st = @ssr.make_state({ init: 42, name: "ssrcommon_test_state", })
  let seen = []
  let record : (Int32) -> @engine.Tactic[Unit] raise = n => {
    seen.push(n)
    @engine.tcl_unit(())
  }
  ssrc_test_run(st.tcl_get(record))
  ssrc_test_run(@engine.tcl_then(st.tcl_set(7), st.tcl_get(record)))
  ssrc_test_run(
    @engine.tcl_then(
      st.tac_update(n => @engine.tcl_unit(n + 1)),
      @engine.tcl_bind(st.tcl_get1(n => @engine.tcl_unit(n)), n => record(n)),
    ),
  )
  ssrc_test_run(
    @engine.Goal::enter(gl => {
      seen.push(st.get(gl))
      @engine.tcl_unit(())
    }),
  )
  debug_inspect(seen, content="[42, 7, 43, 42]")
}

///|
test "tcl0g, tcl_firsta and tcl_firsti" {
  let seen = []
  ssrc_test_run(
    @engine.tcl_bind(
      @ssr.tcl_firsta(
        @list.List([
          @tactics.tcl_zeromsg(@lib.str("a")),
          @engine.tcl_unit(1),
          @engine.tcl_unit(2),
        ]),
      ),
      n => {
        seen.push(n)
        @engine.tcl_unit(())
      },
    ),
  )
  ssrc_test_run(
    @engine.tcl_bind(
      @ssr.tcl_firsti(
        i => {
          if i == 0 {
            @tactics.tcl_zeromsg(@lib.str("zero"))
          } else {
            @engine.tcl_unit(10 + i)
          }
        },
        2,
      ),
      n => {
        seen.push(n)
        @engine.tcl_unit(())
      },
    ),
  )
  ssrc_test_run(
    @engine.tcl_bind(@ssr.tcl0g(default=5, @engine.tcl_unit(6)), n => {
      seen.push(n)
      @engine.tcl_unit(())
    }),
  )
  debug_inspect(seen, content="[1, 11, 6]")
}
