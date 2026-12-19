// Noncritical OCaml exceptions ([Not_found], [Failure], [Invalid_argument],
// [Constr.DestKO], [Nameops.Name.IsAnonymous]) raised by pretyping are
// catchable errors (not [abort]): a handler can observe them, as
// [try ... with] can in OCaml, and the tactic monad turns them into tactic
// failures. The helpers [pt_*] are defined in pretyping_ops_test.mbt.

///|
fn pnc_name(f : () -> Unit raise) -> String {
  try f() catch {
    @clib.NotFound => "Not_found"
    @kernel.DestKO => "DestKO"
    @clib.InvalidArgument(msg) => "Invalid_argument(" + msg + ")"
    @engine.IsAnonymous => "IsAnonymous"
    Failure(msg) => "Failure(" + msg + ")"
    _ => "other"
  } noraise {
    _ => "ok"
  }
}

///|
test "whd_all / whd_betaiota on an unbound Rel / Var raise NotFound" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(
    pnc_name(() => ignore(@pretyping.whd_all(env, sigma, Rel(5)))),
    "Not_found",
  )
  assert_eq(
    pnc_name(() => ignore(@pretyping.whd_all(env, sigma, Var("zz")))),
    "Not_found",
  )
  // the error is the one of [@library.NotFound] too
  let caught = try {
    ignore(@pretyping.whd_all(env, sigma, Rel(5)))
    false
  } catch {
    @library.NotFound => true
    _ => false
  }
  assert_true(caught)
  // a well-scoped term reduces
  assert_eq(
    pnc_name(() => ignore(@pretyping.whd_all(env, sigma, pt_s(pt_o())))),
    "ok",
  )
  // [find_rectype]'s [None] is OCaml's [Not_found], that of the reduction
  // included
  assert_true(@pretyping.find_rectype(env, sigma, Rel(5)) is None)
  // [whd_betaiota] does not unfold variables: no lookup, no error
  assert_eq(
    pnc_name(() => ignore(@pretyping.whd_betaiota(env, sigma, Var("zz")))),
    "ok",
  )
}

///|
test "Heads.is_rigid on an unbound variable raises NotFound" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  assert_eq(
    pnc_name(() => ignore(@pretyping.is_rigid(env, sigma, Var("zz")))),
    "Not_found",
  )
  assert_eq(
    pnc_name(() => ignore(@pretyping.is_rigid(env, sigma, pt_o()))),
    "ok",
  )
}

///|
test "Reductionops.Stack.tail on a too short stack raises InvalidArgument" {
  let s = @pretyping.stack_append_app([pt_o()], @pretyping.stack_empty())
  assert_eq(
    pnc_name(() => ignore(@pretyping.stack_tail(2, s))),
    "Invalid_argument(Reductionops.Stack.tail)",
  )
  assert_eq(pnc_name(() => ignore(@pretyping.stack_tail(1, s))), "ok")
}

///|
test "Genarg.out_gen on a type mismatch raises Failure" {
  let g = @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit_int_t), 1)
  assert_eq(
    pnc_name(() => {
      ignore(
        @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wit_str_t), g),
      )
    }),
    "Failure(out_gen)",
  )
  assert_eq(
    pnc_name(() => {
      ignore(
        @pretyping.Genarg::out_gen(@pretyping.Genarg::rawwit(wit_int_t), g),
      )
    }),
    "ok",
  )
}

///|
test "Meta.meta_assign / pose_all_metas_as_evars on an undeclared meta raise NotFound" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let metas = @pretyping.Meta::empty()
  assert_eq(
    pnc_name(() => {
      ignore(
        @pretyping.Meta::meta_assign(
          42,
          (pt_o(), TypeNotProcessed),
          metas,
          sigma,
        ),
      )
    }),
    "Not_found",
  )
  assert_eq(
    pnc_name(() => {
      ignore(@pretyping.pose_all_metas_as_evars(metas~, env, sigma, Meta(42)))
    }),
    "Not_found",
  )
}

///|
test "map_glob_constr_left_to_right_with_names raises IsAnonymous" {
  let ty = @lib.DAst::make(@pretyping.GlobConstrR::GVar("T"))
  let bd = @lib.DAst::make(@pretyping.GlobConstrR::GVar("b"))
  let c = @lib.DAst::make(
    @pretyping.GlobConstrR::GRec(GCoFix(0), ["f"], [@list.List([])], [ty], [bd]),
  )
  let to_anon = (_ : @kernel.Name) => @kernel.Name::Anonymous
  assert_eq(
    pnc_name(() => {
      ignore(
        @pretyping.map_glob_constr_left_to_right_with_names(x => x, to_anon, c),
      )
    }),
    "IsAnonymous",
  )
  assert_eq(
    pnc_name(() => {
      ignore(
        @pretyping.map_glob_constr_left_to_right_with_names(x => x, na => na, c),
      )
    }),
    "ok",
  )
}

///|
test "is_matching lets errors other than PatternMatchingFailure through" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  // a non-matching term: [false]
  assert_eq(
    @pretyping.is_matching(env, sigma, PRef(ConstructRef(pt_s_c())), pt_o()),
    false,
  )
  // an error of the matcher: [?e@{x}] against an evar with another instance
  // length ([List.fold_left2], Invalid_argument in OCaml)
  let (sigma2, ev) = @engine.new_evar(env, sigma, pt_nat())
  guard ev is Evar(evk, _) else { fail("not an evar") }
  let pat : @pretyping.ConstrPattern = PEvar(
    evk,
    @list.List([PRef(ConstructRef(pt_o_c())), PRef(ConstructRef(pt_o_c()))]),
  )
  assert_eq(
    pnc_name(() => ignore(@pretyping.is_matching(env, sigma2, pat, ev))),
    "Invalid_argument(List.fold_left2)",
  )
}
