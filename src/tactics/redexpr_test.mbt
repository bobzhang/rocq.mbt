// Tests of redops.mbt, ppred.mbt and redexpr*.mbt.

///|
fn redexpr_t_msg(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
fn redexpr_t_err(f : () -> Unit raise) -> String {
  try {
    f()
    "no error"
  } catch {
    e => redexpr_t_msg(e)
  }
}

///|
fn redexpr_t_pp(pp : @lib.Pp) -> String {
  @lib.string_of_ppcmds(pp)
}

///|
fn redexpr_t_flag(
  beta~ : Bool = true,
  match_~ : Bool = true,
  fix~ : Bool = true,
  cofix~ : Bool = true,
  zeta~ : Bool = true,
  delta~ : Bool = true,
  consts~ : Array[String] = [],
) -> @tactics.GlobRedFlag[String] {
  {
    r_strength: Norm,
    r_beta: beta,
    r_match: match_,
    r_fix: fix,
    r_cofix: cofix,
    r_zeta: zeta,
    r_delta: delta,
    r_const: @list.List(consts),
  }
}

///|
/// Prints a reduction expression on strings, with [str] as keyword printer.
fn redexpr_t_pr(
  e : @tactics.RedExprGen[String, String, String, Int32, String],
) -> String raise {
  let pr = (s : String) => @lib.str(s)
  let pr_c : (String) -> @lib.Pp raise = s => pr(s)
  let pr_i : (Int32) -> @lib.Pp raise = n => @lib.int(n)
  redexpr_t_pp(
    @tactics.pr_red_expr(
      (
        pr_c,
        s => pr("(" + s + ")"),
        pr_c,
        s => pr("?" + s),
        pr_i,
        s => pr("<" + s + ">"),
      ),
      s => @lib.str(s),
      e,
    ),
  )
}

///|
test "redops: make_red_flag" {
  let atoms : @list.List[@tactics.RedAtom[String]] = @list.List([FHead])
  let f = @tactics.make_red_flag(atoms)
  assert_true(f.r_strength is Head)
  assert_true(f.r_beta && f.r_delta && f.r_const.is_empty())
  let f = @tactics.make_red_flag(
    @list.List([
      FBeta,
      FConst(@list.List(["a", "b"])),
      FConst(@list.List(["b", "c"])),
    ]),
  )
  assert_true(f.r_beta && !f.r_match && !f.r_delta && f.r_strength is Norm)
  // CList.union: the elements of l1 not in l2, then l2
  debug_inspect(
    f.r_const.to_array(),
    content=(
      #|["a", "b", "c"]
    ),
  )
  let f = @tactics.make_red_flag(
    @list.List([FDeltaBut(@list.List(["x"])), FZeta, FHead, FMatch]),
  )
  assert_true(f.r_delta && f.r_zeta && f.r_match && f.r_strength is Head)
  debug_inspect(
    f.r_const.to_array(),
    content=(
      #|["x"]
    ),
  )
  inspect(
    redexpr_t_err(() => {
      ignore(
        @tactics.make_red_flag(
          @list.List([FDeltaBut(@list.List(["x"])), FConst(@list.List(["y"]))]),
        ),
      )
    }),
    content="Cannot set both constants to unfold and constants not to unfold",
  )
  inspect(
    redexpr_t_err(() => {
      ignore(
        @tactics.make_red_flag(
          @list.List([FConst(@list.List(["y"])), FDeltaBut(@list.List(["x"]))]),
        ),
      )
    }),
    content="Cannot set both constants to unfold and constants not to unfold",
  )
  // map_red_expr_gen
  let e : @tactics.RedExprGen[String, String, String, Int32, String] = Simpl(
    redexpr_t_flag(consts=["a"]),
    Some((AllOccurrences, Inr("p"))),
  )
  let e2 = @tactics.map_red_expr_gen(
    (s : String) => s.length(),
    (s : String) => s + "!",
    (s : String) => s + "?",
    (s : String) => s,
    e,
  )
  match e2 {
    Simpl(f, Some((_, Inr(p)))) => {
      debug_inspect(
        f.r_const.to_array(),
        content=(
          #|["a!"]
        ),
      )
      inspect(p, content="p?")
    }
    _ => fail("unexpected map_red_expr_gen result")
  }
}

///|
test "ppred: printing reduction expressions" {
  let all = redexpr_t_flag()
  inspect(redexpr_t_pr(Red), content="red")
  inspect(redexpr_t_pr(Hnf), content="hnf")
  inspect(redexpr_t_pr(Cbv(all)), content="compute")
  inspect(
    redexpr_t_pr(
      Cbv(
        redexpr_t_flag(
          match_=false,
          fix=false,
          cofix=false,
          zeta=false,
          delta=false,
        ),
      ),
    ),
    content="cbv beta",
  )
  inspect(
    redexpr_t_pr(Cbv(redexpr_t_flag(delta=false, consts=["a", "b"]))),
    content="cbv[a b]",
  )
  inspect(redexpr_t_pr(Cbn(redexpr_t_flag(consts=["a"]))), content="cbn-[a]")
  inspect(redexpr_t_pr(Cbn(all)), content="cbn")
  inspect(
    redexpr_t_pr(Lazy(redexpr_t_flag(cofix=false, delta=false))),
    content="lazy beta match fix zeta",
  )
  inspect(
    redexpr_t_pr(Lazy(redexpr_t_flag(beta=false))),
    content="lazy iota zeta delta",
  )
  inspect(
    redexpr_t_pr(
      Lazy(redexpr_t_flag(zeta=false, delta=false, consts=["f", "g"])),
    ),
    content="lazy beta iota delta [f g]",
  )
  inspect(
    redexpr_t_pr(Lazy(redexpr_t_flag(match_=false, consts=["f"]))),
    content="lazy beta fix cofix zeta delta -[f]",
  )
  inspect(redexpr_t_pr(Simpl(all, None)), content="simpl")
  inspect(
    redexpr_t_pr(
      Simpl(all, Some((OnlyOccurrences(@list.List([1, 2])), Inl("x")))),
    ),
    content="simpl x at 1 2",
  )
  inspect(
    redexpr_t_pr(
      Simpl(redexpr_t_flag(consts=["c"]), Some((AllOccurrences, Inr("p")))),
    ),
    content="simpl-[c] ?p",
  )
  // ComplexRedFlag escapes from the Simpl case
  inspect(
    redexpr_t_err(() => {
      ignore(redexpr_t_pr(Simpl(redexpr_t_flag(beta=false), None)))
    }) !=
    "no error",
    content="true",
  )
  inspect(
    redexpr_t_pr(
      Unfold(
        @list.List([
          (AllOccurrences, "f"),
          (AllOccurrencesBut(@list.List([1])), "g"),
        ]),
      ),
    ),
    content="unfold f, g at - 1",
  )
  inspect(redexpr_t_pr(Fold(@list.List(["a", "b"]))), content="fold a b")
  inspect(
    redexpr_t_pr(
      Pattern(@list.List([(AtLeastOneOccurrence, "t"), (AllOccurrences, "u")])),
    ),
    content="pattern t at +, u",
  )
  inspect(redexpr_t_pr(ExtraRedExpr("myred")), content="myred")
  inspect(redexpr_t_pr(CbvVm(None)), content="vm_compute")
  inspect(
    redexpr_t_pr(CbvVm(Some((OnlyOccurrences(@list.List([3])), Inl("h"))))),
    content="vm_compute h at 3",
  )
  inspect(
    redexpr_t_pr(CbvNative(Some((AllOccurrences, Inr("p"))))),
    content="native_compute ?p",
  )
  inspect(redexpr_t_pr(UserRed("u")), content="<u>")
}

///|
test "redexpr: out_occurrences" {
  let occs : @pretyping.OccurrencesExpr = OnlyOccurrences(
    @list.List([ArgArg(-1), ArgArg(3)]),
  )
  assert_true(
    @tactics.out_occurrences(occs)
    is AllOccurrencesBut(More(1, tail=More(3, tail=Empty))),
  )
  let occs : @pretyping.OccurrencesExpr = OnlyOccurrences(
    @list.List([ArgArg(1), ArgArg(-3)]),
  )
  inspect(
    redexpr_t_err(() => ignore(@tactics.out_occurrences(occs))),
    content="Illegal negative occurrence number.",
  )
  let occs : @pretyping.OccurrencesExpr = OnlyOccurrences(
    @list.List([ArgArg(2)]),
  )
  assert_true(
    @tactics.out_with_occurrences((occs, "c"))
    is (OnlyOccurrences(More(2, tail=Empty)), "c"),
  )
  let occs : @pretyping.OccurrencesExpr = OnlyOccurrences(
    @list.List([ArgVar(@lib.CAst::make("n"))]),
  )
  inspect(
    redexpr_t_err(() => ignore(@tactics.out_occurrences(occs))) != "no error",
    content="true",
  )
}

// Tests in the shared environment ----------------------------------------------

///|
let redexpr_t_started : Ref[Bool] = Ref(false)

///|
fn redexpr_t_gr(s : String) -> @kernel.GlobRef raise {
  @library.Nametab::global(@library.qualid_of_ident(s))
}

///|
fn redexpr_t_c(s : String) -> @kernel.Constr raise {
  match redexpr_t_gr(s) {
    IndRef(i) => @kernel.mk_ind(i)
    ConstructRef(c) => @kernel.mk_construct(c)
    ConstRef(k) => @kernel.mk_const(k)
    VarRef(id) => @kernel.Constr::Var(id)
  }
}

///|
fn redexpr_t_kn(s : String) -> @kernel.Constant raise {
  match redexpr_t_gr(s) {
    ConstRef(k) => k
    _ => fail("not a constant: " + s)
  }
}

///|
fn redexpr_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn redexpr_t_define(name : String, body : @kernel.Constr) -> Unit raise {
  let kn = @library.Global::add_constant(
    name,
    DefinitionEntry({
      definition_entry_body: body,
      definition_entry_secctx: None,
      definition_entry_type: None,
      definition_entry_universes: Monomorphic_entry,
      definition_entry_inline_code: false,
    }),
  )
  @library.Nametab::push(Until(1), @library.Lib::make_path(name), ConstRef(kn))
}

///|
/// [tt_setup ()] plus:
///   Definition rt_succ := fun n : nat => S n.
///   Definition rt_two := rt_succ (rt_succ O).
///   Definition rt_opq := fun n : nat => S n.
fn redexpr_t_setup() -> @kernel.Env raise {
  ignore(tt_setup())
  if !redexpr_t_started.val {
    redexpr_t_started.val = true
    let s = redexpr_t_c("S")
    let nat = redexpr_t_c("nat")
    let succ_body = @kernel.Constr::Lambda(
      redexpr_t_na("n"),
      nat,
      @kernel.mk_app(s, [Rel(1)]),
    )
    redexpr_t_define("rt_succ", succ_body)
    let rt_succ = redexpr_t_c("rt_succ")
    redexpr_t_define(
      "rt_two",
      @kernel.mk_app(rt_succ, [@kernel.mk_app(rt_succ, [redexpr_t_c("O")])]),
    )
    redexpr_t_define("rt_opq", succ_body)
  }
  @library.Global::env()
}

///|
fn redexpr_t_check(
  name : String,
  got : @kernel.Constr,
  expected : @kernel.Constr,
) -> Unit raise {
  if got != expected {
    fail(
      name +
      ": got " +
      @lib.string_of_ppcmds(got.debug_print()) +
      ", expected " +
      @lib.string_of_ppcmds(expected.debug_print()),
    )
  }
}

///|
/// Applies the reduction function of [r] to [c].
fn redexpr_t_reduce(
  env : @kernel.Env,
  r : @tactics.RedExpr,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let sigma = @engine.EvarMap::from_env(env)
  let (f, _) = @tactics.reduction_of_red_expr(env, r)
  f(env, sigma, c).1
}

///|
fn redexpr_t_all() -> @tactics.GlobRedFlag[@pretyping.EvaluableRef] {
  @tactics.all_flags()
}

///|
test "redexpr: reduction_of_red_expr on red, hnf, simpl, cbv, lazy" {
  let env = redexpr_t_setup()
  let o = redexpr_t_c("O")
  let s = redexpr_t_c("S")
  let nat = redexpr_t_c("nat")
  let rt_succ = redexpr_t_c("rt_succ")
  let rt_two = redexpr_t_c("rt_two")
  let s_o = @kernel.mk_app(s, [o])
  let s_s_o = @kernel.mk_app(s, [s_o])
  let succ_o = @kernel.mk_app(rt_succ, [o])
  // red: one delta step of the head constant, then beta
  redexpr_t_check("red", redexpr_t_reduce(env, Red, succ_o), s_o)
  inspect(
    redexpr_t_err(() => ignore(redexpr_t_reduce(env, Red, s_o))),
    content="No head constant to reduce.",
  )
  // hnf
  redexpr_t_check(
    "hnf",
    redexpr_t_reduce(env, Hnf, rt_two),
    @kernel.mk_app(s, [succ_o]),
  )
  // simpl does not unfold constants that do not lead to an iota-reduction
  redexpr_t_check(
    "simpl",
    redexpr_t_reduce(env, Simpl(redexpr_t_all(), None), rt_two),
    rt_two,
  )
  // cbv / lazy normalise
  redexpr_t_check(
    "compute",
    redexpr_t_reduce(env, Cbv(redexpr_t_all()), rt_two),
    s_s_o,
  )
  redexpr_t_check(
    "lazy",
    redexpr_t_reduce(env, Lazy(redexpr_t_all()), rt_two),
    s_s_o,
  )
  // head strength: weak call by value, not under binders
  let lam = @kernel.Constr::Lambda(redexpr_t_na("x"), nat, succ_o)
  redexpr_t_check(
    "cbv head",
    redexpr_t_reduce(env, Cbv({ ..redexpr_t_all(), r_strength: Head, }), lam),
    lam,
  )
  redexpr_t_check(
    "cbv norm",
    redexpr_t_reduce(env, Cbv(redexpr_t_all()), lam),
    Lambda(redexpr_t_na("x"), nat, s_o),
  )
  redexpr_t_check(
    "lazy head",
    redexpr_t_reduce(
      env,
      Lazy({ ..redexpr_t_all(), r_strength: Head, }),
      rt_two,
    ),
    @kernel.mk_app(s, [succ_o]),
  )
  // beta only: no delta
  let beta_only = {
    ..redexpr_t_all(),
    r_match: false,
    r_fix: false,
    r_cofix: false,
    r_zeta: false,
    r_delta: false,
  }
  let id_app = @kernel.mk_app(Lambda(redexpr_t_na("x"), nat, Rel(1)), [succ_o])
  redexpr_t_check(
    "cbv beta",
    redexpr_t_reduce(env, Cbv(beta_only), id_app),
    succ_o,
  )
  redexpr_t_check(
    "lazy beta",
    redexpr_t_reduce(env, Lazy(beta_only), id_app),
    succ_o,
  )
  redexpr_t_check(
    "simpl beta",
    redexpr_t_reduce(env, Simpl(redexpr_t_all(), None), id_app),
    succ_o,
  )
  redexpr_t_check(
    "simpl head",
    redexpr_t_reduce(
      env,
      Simpl({ ..redexpr_t_all(), r_strength: Head, }, None),
      @kernel.mk_app(s, [id_app]),
    ),
    @kernel.mk_app(s, [id_app]),
  )
  // delta only on rt_succ, without beta
  let delta_succ = {
    ..beta_only,
    r_beta: false,
    r_const: @list.List([EvalConstRef(redexpr_t_kn("rt_succ"))]),
  }
  redexpr_t_check(
    "cbv delta [rt_succ]",
    redexpr_t_reduce(env, Cbv(delta_succ), succ_o),
    @kernel.mk_app(
      Lambda(redexpr_t_na("n"), nat, @kernel.mk_app(s, [Rel(1)])),
      [o],
    ),
  )
  // delta on everything but rt_succ
  let delta_but_succ = { ..redexpr_t_all(), r_const: delta_succ.r_const, }
  redexpr_t_check(
    "cbv -[rt_succ]",
    redexpr_t_reduce(env, Cbv(delta_but_succ), rt_two),
    @kernel.mk_app(rt_succ, [succ_o]),
  )
}

///|
test "redexpr: unfold, fold, pattern" {
  let env = redexpr_t_setup()
  let o = redexpr_t_c("O")
  let s = redexpr_t_c("S")
  let nat = redexpr_t_c("nat")
  let rt_succ = redexpr_t_c("rt_succ")
  let rt_two = redexpr_t_c("rt_two")
  let s_o = @kernel.mk_app(s, [o])
  let succ_o = @kernel.mk_app(rt_succ, [o])
  let succ_kn = redexpr_t_kn("rt_succ")
  // unfold
  redexpr_t_check(
    "unfold rt_two",
    redexpr_t_reduce(
      env,
      Unfold(
        @list.List([(AllOccurrences, EvalConstRef(redexpr_t_kn("rt_two")))]),
      ),
      rt_two,
    ),
    @kernel.mk_app(rt_succ, [succ_o]),
  )
  redexpr_t_check(
    "unfold rt_succ",
    redexpr_t_reduce(
      env,
      Unfold(@list.List([(AllOccurrences, EvalConstRef(succ_kn))])),
      succ_o,
    ),
    s_o,
  )
  // unfold rt_succ at 2 in (rt_succ (rt_succ O))
  redexpr_t_check(
    "unfold at 2",
    redexpr_t_reduce(
      env,
      Unfold(
        @list.List([(OnlyOccurrences(@list.List([2])), EvalConstRef(succ_kn))]),
      ),
      @kernel.mk_app(rt_succ, [succ_o]),
    ),
    @kernel.mk_app(rt_succ, [s_o]),
  )
  // fold: S O is the reduct of rt_succ O
  redexpr_t_check(
    "fold",
    redexpr_t_reduce(env, Fold(@list.List([succ_o])), @kernel.mk_app(s, [s_o])),
    @kernel.mk_app(s, [succ_o]),
  )
  // pattern O in S O
  redexpr_t_check(
    "pattern",
    redexpr_t_reduce(env, Pattern(@list.List([(AllOccurrences, o)])), s_o),
    @kernel.mk_app(
      Lambda(redexpr_t_na("n"), nat, @kernel.mk_app(s, [Rel(1)])),
      [o],
    ),
  )
  // negative occurrence numbers in an unfold clause
  redexpr_t_check(
    "unfold at -1",
    redexpr_t_reduce(
      env,
      Unfold(
        @list.List([(OnlyOccurrences(@list.List([-1])), EvalConstRef(succ_kn))]),
      ),
      @kernel.mk_app(rt_succ, [succ_o]),
    ),
    @kernel.mk_app(rt_succ, [s_o]),
  )
  inspect(
    redexpr_t_err(() => {
      ignore(
        redexpr_t_reduce(
          env,
          Unfold(
            @list.List([
              (OnlyOccurrences(@list.List([1, -2])), EvalConstRef(succ_kn)),
            ]),
          ),
          succ_o,
        ),
      )
    }),
    content="Illegal negative occurrence number.",
  )
  // vm_compute at the second occurrence of rt_succ (by head)
  redexpr_t_check(
    "vm_compute rt_succ at 2",
    redexpr_t_reduce(
      env,
      CbvVm(
        Some((OnlyOccurrences(@list.List([2])), Inl(EvalConstRef(succ_kn)))),
      ),
      @kernel.mk_app(rt_succ, [succ_o]),
    ),
    @kernel.mk_app(rt_succ, [s_o]),
  )
  // vm_compute on a pattern
  redexpr_t_check(
    "vm_compute pattern",
    redexpr_t_reduce(
      env,
      CbvVm(Some((AllOccurrences, Inr(PRef(ConstRef(succ_kn)))))),
      @kernel.mk_app(s, [succ_o]),
    ),
    @kernel.mk_app(s, [
      @kernel.mk_app(
        Lambda(redexpr_t_na("n"), nat, @kernel.mk_app(s, [Rel(1)])),
        [o],
      ),
    ]),
  )
  inspect(
    redexpr_t_err(() => {
      ignore(
        redexpr_t_reduce(
          env,
          CbvVm(
            Some((OnlyOccurrences(@list.List([3])), Inl(EvalConstRef(succ_kn)))),
          ),
          @kernel.mk_app(rt_succ, [succ_o]),
        ),
      )
    }) !=
    "no error",
    content="true",
  )
  // cbv_vm computes the normal form with the VM
  let (f, k) = @tactics.reduction_of_red_expr(env, CbvVm(None))
  assert_true(k is VMcast)
  redexpr_t_check(
    "vm_compute",
    f(env, @engine.EvarMap::from_env(env), rt_two).1,
    @kernel.mk_app(s, [s_o]),
  )
  let (_, k) = @tactics.reduction_of_red_expr(env, CbvNative(None))
  assert_true(k is NATIVEcast)
}

///|
test "redexpr: occurrence clauses" {
  let env = redexpr_t_setup()
  let o = redexpr_t_c("O")
  let rt_succ = redexpr_t_c("rt_succ")
  let succ_kn = redexpr_t_kn("rt_succ")
  let succ_o = @kernel.mk_app(rt_succ, [o])
  let sigma = @engine.EvarMap::from_env(env)
  let at2 : @pretyping.Occurrences = OnlyOccurrences(@list.List([2]))
  let red_val = (r : @tactics.RedExpr, occs : (@pretyping.Occurrences, Int32)) => {
    let v = @tactics.eval_red_expr(env, r)
    @tactics.reduction_of_red_expr_val(occs~, v)
  }
  let unf1 : @tactics.RedExpr = Unfold(
    @list.List([(AllOccurrences, EvalConstRef(succ_kn))]),
  )
  let (f, _) = red_val(unf1, (at2, 1))
  redexpr_t_check(
    "unfold with occurrence clause",
    f(env, sigma, @kernel.mk_app(rt_succ, [succ_o])).1,
    @kernel.mk_app(rt_succ, [@kernel.mk_app(redexpr_t_c("S"), [o])]),
  )
  inspect(
    redexpr_t_err(() => ignore(red_val(Hnf, (at2, 1)))),
    content="\"at\" clause not supported for this reduction tactic.",
  )
  inspect(
    redexpr_t_err(() => {
      ignore(
        red_val(
          Unfold(
            @list.List([
              (AllOccurrences, EvalConstRef(succ_kn)),
              (AllOccurrences, EvalConstRef(succ_kn)),
            ]),
          ),
          (at2, 1),
        ),
      )
    }),
    content="\"at\" clause in occurences not supported with multiple patterns or references.",
  )
  inspect(
    redexpr_t_err(() => {
      ignore(
        red_val(Unfold(@list.List([(at2, EvalConstRef(succ_kn))])), (at2, 1)),
      )
    }),
    content="\"at\" clause not supported in presence of an occurrence clause.",
  )
  inspect(
    redexpr_t_err(() => {
      ignore(red_val(Pattern(@list.List([(at2, o)])), (AllOccurrences, 2)))
    }),
    content="\"at\" clause not supported in presence of a non atomic \"in\" clause.",
  )
  // AllOccurrences on a single clause leaves the expression unchanged
  let (f, _) = red_val(
    Unfold(@list.List([(at2, EvalConstRef(succ_kn))])),
    (AllOccurrences, 1),
  )
  redexpr_t_check(
    "unfold at 2 with a single clause",
    f(env, sigma, @kernel.mk_app(rt_succ, [succ_o])).1,
    @kernel.mk_app(rt_succ, [@kernel.mk_app(redexpr_t_c("S"), [o])]),
  )
}

///|
test "redexpr: custom reductions and Declare Reduction" {
  let env = redexpr_t_setup()
  let o = redexpr_t_c("O")
  let rt_succ = redexpr_t_c("rt_succ")
  let succ_o = @kernel.mk_app(rt_succ, [o])
  inspect(
    redexpr_t_err(() => {
      ignore(redexpr_t_reduce(env, ExtraRedExpr("rt_nosuchred"), succ_o))
    }),
    content="Unknown user-defined reduction \"rt_nosuchred\".",
  )
  // an ML reduction
  @tactics.declare_reduction("rt_mlred", (_, _, _) => o)
  redexpr_t_check(
    "ML reduction",
    redexpr_t_reduce(env, ExtraRedExpr("rt_mlred"), succ_o),
    o,
  )
  inspect(
    redexpr_t_err(() => @tactics.declare_reduction("rt_mlred", (_, _, c) => c)),
    content="There is already a reduction expression of name rt_mlred.",
  )
  // Declare Reduction rt_hnf := hnf.
  @tactics.declare_red_expr(false, "rt_hnf", Hnf)
  assert_true(@tactics.eval_red_expr(env, ExtraRedExpr("rt_hnf")) is Hnf)
  redexpr_t_check(
    "declared reduction",
    redexpr_t_reduce(env, ExtraRedExpr("rt_hnf"), succ_o),
    @kernel.mk_app(redexpr_t_c("S"), [o]),
  )
  inspect(
    redexpr_t_err(() => @tactics.declare_red_expr(false, "rt_hnf", Red)),
    content="There is already a reduction expression of name rt_hnf.",
  )
  inspect(
    redexpr_t_err(() => @tactics.declare_reduction("rt_hnf", (_, _, c) => c)),
    content="There is already a reduction expression of name rt_hnf.",
  )
  inspect(
    redexpr_t_err(() => {
      @tactics.declare_red_expr(false, "rt_bad", ExtraRedExpr("rt_undefined"))
    }),
    content="Reference to undefined reduction expression rt_undefined.",
  )
  // a declared reduction may refer to an ML one, evaluated at runtime
  @tactics.declare_red_expr(true, "rt_alias", ExtraRedExpr("rt_mlred"))
  assert_true(
    @tactics.eval_red_expr(env, ExtraRedExpr("rt_alias"))
    is ExtraRedExpr("rt_mlred"),
  )
}

///|
test "redexpr: strategies" {
  let env = redexpr_t_setup()
  let opq_kn = redexpr_t_kn("rt_opq")
  let opq_o = @kernel.mk_app(redexpr_t_c("rt_opq"), [redexpr_t_c("O")])
  redexpr_t_check(
    "transparent",
    redexpr_t_reduce(env, Cbv(redexpr_t_all()), opq_o),
    @kernel.mk_app(redexpr_t_c("S"), [redexpr_t_c("O")]),
  )
  @tactics.set_strategy(
    false,
    @list.List([(Opaque, @list.List([EvalConstRef(opq_kn)]))]),
  )
  let env = @library.Global::env()
  assert_true(env.oracle().get_strategy(EvalConstRef(opq_kn)) is Opaque)
  // cbv only unfolds transparent constants
  redexpr_t_check(
    "opaque",
    redexpr_t_reduce(env, Cbv(redexpr_t_all()), opq_o),
    opq_o,
  )
  // but an explicit delta flag still unfolds it
  redexpr_t_check(
    "explicit delta",
    redexpr_t_reduce(
      env,
      Cbv({
        ..redexpr_t_all(),
        r_delta: false,
        r_const: @list.List([EvalConstRef(opq_kn)]),
      }),
      opq_o,
    ),
    @kernel.mk_app(redexpr_t_c("S"), [redexpr_t_c("O")]),
  )
  @tactics.set_strategy(
    false,
    @list.List([(Level(0), @list.List([EvalConstRef(opq_kn)]))]),
  )
  let env = @library.Global::env()
  assert_true(env.oracle().get_strategy(EvalConstRef(opq_kn)) is Level(0))
}

///|
test "redexpr: interning and interpretation" {
  let env = redexpr_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let qid = (s : String) => @library.qualid_of_ident(s)
  let rc = (s : String) => @lib.CAst::make(@interp.AN(qid(s)))
  let succ_kn = redexpr_t_kn("rt_succ")
  // unfold rt_succ, rt_two at 1
  let raw : @tactics.RawRedExpr = Unfold(
    @list.List([
      (AllOccurrences, rc("rt_succ")),
      (OnlyOccurrences(@list.List([ArgArg(1)])), rc("rt_two")),
    ]),
  )
  let (_, r) = @tactics.interp_redexp_no_ltac(env, sigma, raw)
  match r {
    Unfold(
      More(
        (AllOccurrences, EvalConstRef(k1)),
        tail=More(
          (OnlyOccurrences(More(1, tail=Empty)), EvalConstRef(k2)),
          tail=Empty,
        ),
      ),
    ) => {
      assert_true(k1 == succ_kn)
      assert_true(k2 == redexpr_t_kn("rt_two"))
    }
    _ => fail("unexpected interpretation of unfold")
  }
  // cbv delta [rt_succ]
  let raw : @tactics.RawRedExpr = Cbv({
    ..@tactics.all_flags(),
    r_delta: false,
    r_const: @list.List([rc("rt_succ")]),
  })
  let (_, r) = @tactics.interp_redexp_no_ltac(env, sigma, raw)
  match r {
    Cbv(f) => assert_true(f.r_const == @list.List([EvalConstRef(succ_kn)]))
    _ => fail("unexpected interpretation of cbv")
  }
  // pattern O; fold (rt_succ O)
  let raw : @tactics.RawRedExpr = Pattern(
    @list.List([(AllOccurrences, @lib.CAst::make(@interp.CRef(qid("O"), None)))]),
  )
  let (_, r) = @tactics.interp_redexp_no_ltac(env, sigma, raw)
  match r {
    Pattern(More((AllOccurrences, c), tail=Empty)) =>
      redexpr_t_check("pattern O", c, redexpr_t_c("O"))
    _ => fail("unexpected interpretation of pattern")
  }
  let raw : @tactics.RawRedExpr = Fold(
    @list.List([
      @lib.CAst::make(
        @interp.CApp(
          @lib.CAst::make(@interp.CRef(qid("rt_succ"), None)),
          @list.List([(@lib.CAst::make(@interp.CRef(qid("O"), None)), None)]),
        ),
      ),
    ]),
  )
  let (_, r) = @tactics.interp_redexp_no_ltac(env, sigma, raw)
  match r {
    Fold(More(c, tail=Empty)) =>
      redexpr_t_check(
        "fold (rt_succ O)",
        c,
        @kernel.mk_app(redexpr_t_c("rt_succ"), [redexpr_t_c("O")]),
      )
    _ => fail("unexpected interpretation of fold")
  }
  // simpl rt_succ: a reference; simpl (S _): a pattern
  let raw : @tactics.RawRedExpr = Simpl(
    @tactics.all_flags(),
    Some((AllOccurrences, Inl(rc("rt_succ")))),
  )
  let (_, r) = @tactics.interp_redexp_no_ltac(env, sigma, raw)
  assert_true(r is Simpl(_, Some((AllOccurrences, Inl(EvalConstRef(_))))))
  let raw : @tactics.RawRedExpr = Simpl(
    @tactics.all_flags(),
    Some(
      (
        AllOccurrences,
        Inr(
          @lib.CAst::make(
            @interp.CApp(
              @lib.CAst::make(@interp.CRef(qid("S"), None)),
              @list.List([(@lib.CAst::make(@interp.CHole(None)), None)]),
            ),
          ),
        ),
      ),
    ),
  )
  let (_, r) = @tactics.interp_redexp_no_ltac(env, sigma, raw)
  assert_true(r is Simpl(_, Some((AllOccurrences, Inr(_)))))
  // an unknown reference
  let unknown = try {
    ignore(
      @tactics.interp_redexp_no_ltac(
        env,
        sigma,
        Unfold(@list.List([(AllOccurrences, rc("rt_nonexistent"))])),
      ),
    )
    "no error"
  } catch {
    @library.GlobalizationError(q) => @library.string_of_qualid(q)
    e => redexpr_t_msg(e)
  }
  inspect(unknown, content="rt_nonexistent")
  // a constructor is not evaluable
  inspect(
    redexpr_t_err(() => {
      ignore(
        @tactics.interp_redexp_no_ltac(
          env,
          sigma,
          Unfold(@list.List([(AllOccurrences, rc("S"))])),
        ),
      )
    }) !=
    "no error",
    content="true",
  )
  // an occurrence variable cannot be interpreted without Ltac
  inspect(
    redexpr_t_err(() => {
      ignore(
        @tactics.interp_redexp_no_ltac(
          env,
          sigma,
          Unfold(
            @list.List([
              (
                OnlyOccurrences(@list.List([ArgVar(@lib.CAst::make("k"))])),
                rc("rt_succ"),
              ),
            ]),
          ),
        ),
      )
    }),
    content="Unbound variable k.",
  )
  // Intern with a non-strict environment: unknown identifiers are variables
  let ist = {
    ..@tactics.RedexprIntern::from_env(env),
    strict_check: false,
    global_ref: (short, r) => {
      assert_true(short is Some(_))
      r
    },
  }
  let r = @tactics.RedexprIntern::intern_red_expr(
    ist,
    Unfold(@list.List([(AllOccurrences, rc("rt_somevar"))])),
  )
  assert_true(r is Unfold(More((_, EvalVarRef("rt_somevar")), tail=Empty)))
}

///|
test "redexpr: user-defined reductions" {
  let env = redexpr_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let o = redexpr_t_c("O")
  let s = redexpr_t_c("S")
  // a reduction applying S [n] times; raw payload: a string, glob: an Int
  let spec : @tactics.UserRedSpec[String, Int32] = {
    ured_intern: (_, raw) => raw.length(),
    ured_subst: (_, n) => n,
    ured_eval: n => {
      (
        (_, sigma, c) => {
          let mut c = c
          for _ in 0..<n {
            c = @kernel.mk_app(s, [c])
          }
          (sigma, c)
        },
        DEFAULTcast,
      )
    },
    ured_rprint: (_, _, raw) => @lib.str("addS \"" + raw + "\""),
    ured_gprint: (_, _, n) => @lib.str("addS ") + @lib.int(n),
  }
  let tag = @tactics.RedexprUser::create("rt_addS", spec)
  let raw = @tactics.RedexprUser::make(tag, "xyz")
  inspect(
    @lib.string_of_ppcmds(@tactics.pr_raw_user_red_expr(env, sigma, raw)),
    content="addS \"xyz\"",
  )
  let (_, r) = @tactics.interp_redexp_no_ltac(env, sigma, UserRed(raw))
  match r {
    UserRed(g) => {
      inspect(
        @lib.string_of_ppcmds(@tactics.pr_glob_user_red_expr(env, sigma, g)),
        content="addS 3",
      )
      let g2 = @tactics.subst_user_red_expr(@kernel.empty_subst, g)
      inspect(
        @lib.string_of_ppcmds(@tactics.pr_glob_user_red_expr(env, sigma, g2)),
        content="addS 3",
      )
    }
    _ => fail("unexpected interpretation of a user reduction")
  }
  redexpr_t_check(
    "user reduction",
    redexpr_t_reduce(env, r, o),
    @kernel.mk_app(s, [@kernel.mk_app(s, [@kernel.mk_app(s, [o])])]),
  )
  // the user reduction is printed by pr_red_expr_env with its printer
  let pr_c : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @lib.Pp raise = (
    env,
    sigma,
    c,
  ) => @printing.pr_econstr_env(env, sigma, c)
  let pr_r : (@pretyping.EvaluableRef) -> @lib.Pp raise = r => {
    @printing.pr_evaluable_reference(env, r)
  }
  let pr_p : (@kernel.Env, @engine.EvarMap, @pretyping.ConstrPattern) -> @lib.Pp raise = (
    env,
    sigma,
    p,
  ) => @printing.pr_constr_pattern_env(env, sigma, p)
  let pr_i : (Int32) -> @lib.Pp raise = n => @lib.int(n)
  let pr_u : (
    @kernel.Env,
    @engine.EvarMap,
    @tactics.UserRedExpr[@pretyping.GLevel],
  ) -> @lib.Pp raise = (env, sigma, u) => {
    @tactics.pr_glob_user_red_expr(env, sigma, u)
  }
  let prs = (pr_c, pr_c, pr_r, pr_p, pr_i, pr_u)
  inspect(
    @lib.string_of_ppcmds(
      @tactics.pr_red_expr_env(env, sigma, prs, s => @lib.str(s), r),
    ),
    content="addS 3",
  )
  let succ_kn = redexpr_t_kn("rt_succ")
  let e : @tactics.RedExpr = Unfold(
    @list.List([
      (AllOccurrences, EvalConstRef(succ_kn)),
      (
        OnlyOccurrences(@list.List([1, 2])),
        EvalConstRef(redexpr_t_kn("rt_two")),
      ),
    ]),
  )
  inspect(
    @lib.string_of_ppcmds(
      @tactics.pr_red_expr_env(env, sigma, prs, s => @lib.str(s), e),
    ),
    content="unfold rt_succ, rt_two at 1 2",
  )
  let e : @tactics.RedExpr = Pattern(
    @list.List([(AllOccurrences, @kernel.mk_app(s, [o]))]),
  )
  inspect(
    @lib.string_of_ppcmds(
      @tactics.pr_red_expr_env(env, sigma, prs, s => @lib.str(s), e),
    ),
    content="pattern (S O)",
  )
  // the generic argument
  inspect(
    @pretyping.Genarg::pr_argument_type(@tactics.wit_red_expr.argument_type())
    |> @lib.string_of_ppcmds,
    content="redexpr",
  )
}
