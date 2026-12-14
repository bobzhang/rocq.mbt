///|
fn ind_t_kn(s : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile({ ids: ["IndTest"], }), s)
}

///|
fn ind_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
let ind_t_nat_ind : @kernel.Inductive = { mind: ind_t_kn("nat"), idx: 0, }

///|
let ind_t_stream_ind : @kernel.Inductive = { mind: ind_t_kn("stream"), idx: 0, }

///|
let ind_t_nat : @kernel.Constr = @kernel.mk_ind(ind_t_nat_ind)

///|
let ind_t_stream : @kernel.Constr = @kernel.mk_ind(ind_t_stream_ind)

///|
fn ind_t_o() -> @kernel.Constr {
  @kernel.mk_construct({ ind: ind_t_nat_ind, idx: 1, })
}

///|
fn ind_t_s() -> @kernel.Constr {
  @kernel.mk_construct({ ind: ind_t_nat_ind, idx: 2, })
}

///|
/// Builds the recargs tree the way indtypes does: [mk_rec_calls] provides
/// the variable standing for the inductive, recursive arguments get it and
/// the other ones get [mk_norec]; then [mk_rec] closes the tree, and the
/// automaton is the compacted automaton of the tree.
fn ind_t_oib(
  name : String,
  ind : @kernel.Inductive,
  consnames : Array[String],
  user_lc : Array[@kernel.Constr],
  nf_lc : Array[(@kernel.RelContext, @kernel.Constr)],
  consnrealargs : Array[Int32],
  recargs_of : (@kernel.WfPaths) -> Array[Array[@kernel.WfPaths]],
) -> @kernel.OneInductiveBody {
  let rc : Array[@kernel.WfPaths] = @kernel.Rtree::mk_rec_calls(1)
  let paths = @kernel.mk_paths(Mrec(RecArgInd(ind)), recargs_of(rc[0]))
  let recargs = @kernel.Rtree::mk_rec([paths])[0] catch { _ => abort("mk_rec") }
  let automaton = @kernel.Automaton::make(recargs).compact(
    @kernel.compare_recarg,
  )
  {
    mind_typename: name,
    mind_arity_ctxt: @kernel.empty_rel_context,
    mind_sort: Set,
    mind_user_arity: @kernel.mk_set,
    mind_record: NotRecord,
    mind_consnames: consnames,
    mind_user_lc: user_lc,
    mind_nrealargs: 0,
    mind_nrealdecls: 0,
    mind_squashed: None,
    mind_nf_lc: nf_lc,
    mind_consnrealargs: consnrealargs,
    mind_consnrealdecls: consnrealargs,
    mind_recargs: recargs,
    mind_automaton: automaton,
    mind_relevance: Relevant,
    mind_relies_on_indices_not_mattering: false,
    mind_nb_constant: consnrealargs.iter().filter(n => n == 0).count(),
    mind_nb_args: consnrealargs.iter().filter(n => n != 0).count(),
  }
}

///|
fn ind_t_mib(
  oib : @kernel.OneInductiveBody,
  finite : @kernel.RecursivityKind,
) -> @kernel.MutualInductiveBody {
  {
    mind_aliasing: None,
    mind_packets: [oib],
    mind_finite: finite,
    mind_hyps: @list.List([]),
    mind_univ_hyps: @kernel.empty_instance,
    mind_nparams: 0,
    mind_nparams_rec: 0,
    mind_params_ctxt: @kernel.empty_rel_context,
    mind_universes: Monomorphic,
    mind_template: None,
    mind_variance: None,
    mind_sec_variance: None,
    mind_private: None,
    mind_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
  }
}

///|
/// An environment with [nat] (O, S) and [stream] (Cons : nat -> stream ->
/// stream, coinductive).
fn ind_t_env() -> @kernel.Env {
  let nat_ctx = @kernel.empty_rel_context.push(
    LocalAssum(ind_t_na("n"), ind_t_nat),
  )
  let nat_oib = ind_t_oib(
    "nat",
    ind_t_nat_ind,
    ["O", "S"],
    [ind_t_nat, Prod(ind_t_na("n"), ind_t_nat, ind_t_nat)],
    [(@kernel.empty_rel_context, ind_t_nat), (nat_ctx, ind_t_nat)],
    [0, 1],
    self_ => [[], [self_]],
  )
  let st_ctx = @kernel.empty_rel_context
    .push(LocalAssum(ind_t_na("h"), ind_t_nat))
    .push(LocalAssum(ind_t_na("t"), ind_t_stream))
  let st_oib = ind_t_oib(
    "stream",
    ind_t_stream_ind,
    ["Cons"],
    [
      Prod(
        ind_t_na("h"),
        ind_t_nat,
        Prod(ind_t_na("t"), ind_t_stream, ind_t_stream),
      ),
    ],
    [(st_ctx, ind_t_stream)],
    [2],
    self_ => [[@kernel.mk_norec(), self_]],
  )
  @kernel.Env::empty()
  .add_mind(ind_t_kn("nat"), ind_t_mib(nat_oib, Finite))
  .add_mind(ind_t_kn("stream"), ind_t_mib(st_oib, CoFinite))
}

///|
fn ind_t_nat_case(
  scrut : @kernel.Constr,
  br_o : @kernel.Constr,
  br_s_name : String,
  br_s : @kernel.Constr,
  ret : @kernel.Constr,
) -> @kernel.Constr {
  Case(
    {
      ind: ind_t_nat_ind,
      npar: 0,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [@kernel.anon_relevant()], body: ret, relevance: Relevant, },
    NoInvert,
    scrut,
    [{ names: [], body: br_o, }, { names: [ind_t_na(br_s_name)], body: br_s, }],
  )
}

///|
fn ind_t_fix(
  name : String,
  ty : @kernel.Constr,
  recarg : Int32,
  body : @kernel.Constr,
) -> @kernel.Fixpoint {
  {
    recindxs: [recarg],
    index: 0,
    decl: { names: [ind_t_na(name)], types: [ty], bodies: [body], },
  }
}

///|
fn ind_t_guard_error(f : () -> Unit raise) -> String {
  try {
    f()
    "ok"
  } catch {
    @kernel.TypeError(_, IllFormedRecBody(FixGuardError(e), _, _, _, _)) =>
      match e {
        NotEnoughAbstractionInFixBody(_) => "NotEnoughAbstractionInFixBody"
        RecCallInFixBinderType => "RecCallInFixBinderType"
        RecursionNotOnInductiveType(_) => "RecursionNotOnInductiveType"
        RecursionOnIllegalTerm(_, _, _) => "RecursionOnIllegalTerm"
        NotEnoughArgumentsForFixCall(_) => "NotEnoughArgumentsForFixCall"
        FixpointOnNonEliminable(_, _) => "FixpointOnNonEliminable"
      }
    @kernel.TypeError(_, IllFormedRecBody(CoFixGuardError(e), _, _, _, _)) =>
      match e {
        UnguardedRecursiveCall(_) => "UnguardedRecursiveCall"
        NotGuardedForm(_) => "NotGuardedForm"
        CodomainNotInductiveType(_) => "CodomainNotInductiveType"
        RecCallInNonRecArgOfConstructor(_) => "RecCallInNonRecArgOfConstructor"
        _ => "OtherCoFixGuardError"
      }
    @kernel.TypeError(_, k) => k.name()
    e => "\{e}"
  }
}

///|
/// fix plus (n m : nat) {struct n} : nat :=
///   match n with O => m | S p => S (plus p m) end
fn ind_t_plus() -> @kernel.Fixpoint {
  let nat = ind_t_nat
  let body = @kernel.Constr::Lambda(
    ind_t_na("n"),
    nat,
    Lambda(
      ind_t_na("m"),
      nat,
      ind_t_nat_case(
        Rel(2),
        Rel(1),
        "p",
        App(ind_t_s(), [App(Rel(4), [Rel(1), Rel(2)])]),
        nat,
      ),
    ),
  )
  ind_t_fix(
    "plus",
    Prod(ind_t_na("n"), nat, Prod(ind_t_na("m"), nat, nat)),
    0,
    body,
  )
}

///|
test "check_fix accepts plus" {
  let env = ind_t_env()
  assert_eq(ind_t_guard_error(() => @kernel.check_fix(env, ind_t_plus())), "ok")
}

///|
test "check_fix rejects fix f n := f n" {
  let env = ind_t_env()
  let fix = ind_t_fix(
    "f",
    Prod(ind_t_na("n"), ind_t_nat, ind_t_nat),
    0,
    Lambda(ind_t_na("n"), ind_t_nat, App(Rel(2), [Rel(1)])),
  )
  assert_eq(
    ind_t_guard_error(() => @kernel.check_fix(env, fix)),
    "RecursionOnIllegalTerm",
  )
}

///|
test "check_fix rejects recursion on the matched term itself" {
  // fix f n := match n with O => O | S p => f n end
  let env = ind_t_env()
  let fix = ind_t_fix(
    "f",
    Prod(ind_t_na("n"), ind_t_nat, ind_t_nat),
    0,
    Lambda(
      ind_t_na("n"),
      ind_t_nat,
      ind_t_nat_case(Rel(1), ind_t_o(), "p", App(Rel(3), [Rel(2)]), ind_t_nat),
    ),
  )
  assert_eq(
    ind_t_guard_error(() => @kernel.check_fix(env, fix)),
    "RecursionOnIllegalTerm",
  )
}

///|
test "check_fix accepts recursion through a let-bound subterm" {
  // fix f n := match n with O => O | S p => let q := p in f q end
  let env = ind_t_env()
  let fix = ind_t_fix(
    "f",
    Prod(ind_t_na("n"), ind_t_nat, ind_t_nat),
    0,
    Lambda(
      ind_t_na("n"),
      ind_t_nat,
      ind_t_nat_case(
        Rel(1),
        ind_t_o(),
        "p",
        LetIn(ind_t_na("q"), Rel(1), ind_t_nat, App(Rel(5), [Rel(1)])),
        ind_t_nat,
      ),
    ),
  )
  assert_eq(ind_t_guard_error(() => @kernel.check_fix(env, fix)), "ok")
}

///|
test "check_fix rejects a partially applied recursive call" {
  // fix f (n m : nat) {struct n} := fun n => f  (not enough arguments)
  let env = ind_t_env()
  let fix2 = ind_t_fix(
    "f",
    Prod(ind_t_na("n"), ind_t_nat, Prod(ind_t_na("m"), ind_t_nat, ind_t_nat)),
    0,
    Lambda(ind_t_na("n"), ind_t_nat, Rel(2)),
  )
  assert_eq(
    ind_t_guard_error(() => @kernel.check_fix(env, fix2)),
    "NotEnoughArgumentsForFixCall",
  )
}

///|
test "check_fix rejects recursion on a non-inductive argument" {
  let env = ind_t_env()
  let fix = ind_t_fix(
    "f",
    Prod(ind_t_na("A"), @kernel.mk_set, ind_t_nat),
    0,
    Lambda(ind_t_na("A"), @kernel.mk_set, ind_t_o()),
  )
  assert_eq(
    ind_t_guard_error(() => @kernel.check_fix(env, fix)),
    "RecursionNotOnInductiveType",
  )
}

///|
fn ind_t_cofix(name : String, body : @kernel.Constr) -> @kernel.CoFixpoint {
  {
    index: 0,
    decl: { names: [ind_t_na(name)], types: [ind_t_stream], bodies: [body], },
  }
}

///|
fn ind_t_cons() -> @kernel.Constr {
  @kernel.mk_construct({ ind: ind_t_stream_ind, idx: 1, })
}

///|
test "check_cofix accepts zeros" {
  // cofix zeros := Cons O zeros
  let env = ind_t_env()
  let cofix = ind_t_cofix("zeros", App(ind_t_cons(), [ind_t_o(), Rel(1)]))
  assert_eq(ind_t_guard_error(() => @kernel.check_cofix(env, cofix)), "ok")
}

///|
test "check_cofix rejects an unguarded call" {
  // cofix bad := bad
  let env = ind_t_env()
  let cofix = ind_t_cofix("bad", Rel(1))
  assert_eq(
    ind_t_guard_error(() => @kernel.check_cofix(env, cofix)),
    "UnguardedRecursiveCall",
  )
}

///|
test "check_cofix rejects a recursive call in a non-recursive argument" {
  // cofix bad := Cons (match bad with Cons h _ => h end) bad  -- simplified:
  // the head argument is a nat position and mentions the cofixpoint.
  let env = ind_t_env()
  let cofix = ind_t_cofix(
    "bad",
    App(ind_t_cons(), [App(ind_t_s(), [Rel(1)]), Rel(1)]),
  )
  assert_eq(
    ind_t_guard_error(() => @kernel.check_cofix(env, cofix)),
    "RecCallInNonRecArgOfConstructor",
  )
}

///|
test "type_of_constructor and build_branches_type" {
  let env = ind_t_env()
  let spec = @kernel.lookup_mind_specif(env, ind_t_nat_ind)
  let u = @kernel.empty_instance
  let ty = @kernel.type_of_constructor({ ind: ind_t_nat_ind, idx: 2, }, u, spec)
  assert_eq(ty, Prod(ind_t_na("n"), ind_t_nat, ind_t_nat))
  assert_eq(@kernel.type_of_inductive(spec, u), @kernel.mk_set)
  // p := fun (x : nat) => nat
  let p = @kernel.Constr::Lambda(@kernel.anon_relevant(), ind_t_nat, ind_t_nat)
  let brs = @kernel.build_branches_type(ind_t_nat_ind, u, spec, [], p)
  assert_eq(brs, [ind_t_nat, Prod(ind_t_na("n"), ind_t_nat, ind_t_nat)])
}

///|
test "expand_case / contract_case roundtrip" {
  let env = ind_t_env()
  let c = ind_t_nat_case(
    Rel(1),
    ind_t_o(),
    "p",
    App(ind_t_s(), [Rel(1)]),
    ind_t_nat,
  )
  guard c is Case(ci, u, pms, p, iv, scrut, br) else { abort("not a case") }
  let ec = @kernel.expand_case(env, ci, u, pms, p, iv, scrut, br)
  assert_eq(ec.branches, [
    ind_t_o(),
    Lambda(ind_t_na("p"), ind_t_nat, App(ind_t_s(), [Rel(1)])),
  ])
  let (ci2, u2, pms2, p2, _, scrut2, br2) = @kernel.contract_case(env, ec)
  assert_eq(@kernel.Constr::Case(ci2, u2, pms2, p2, NoInvert, scrut2, br2), c)
  @kernel.check_case_info(env, ind_t_nat_ind, u, ci) catch {
    _ => abort("check_case_info should succeed")
  }
}

///|
test "check_fix accepts minus (recursion on pattern variables of two matches)" {
  // fix minus n m {struct n} :=
  //   match n with O => O | S k => match m with O => n | S l => minus k l end end
  let env = ind_t_env()
  let inner = ind_t_nat_case(
    Rel(2),
    Rel(3),
    "l",
    App(Rel(5), [Rel(2), Rel(1)]),
    ind_t_nat,
  )
  let body = @kernel.Constr::Lambda(
    ind_t_na("n"),
    ind_t_nat,
    Lambda(
      ind_t_na("m"),
      ind_t_nat,
      ind_t_nat_case(Rel(2), ind_t_o(), "k", inner, ind_t_nat),
    ),
  )
  let fix = ind_t_fix(
    "minus",
    Prod(ind_t_na("n"), ind_t_nat, Prod(ind_t_na("m"), ind_t_nat, ind_t_nat)),
    0,
    body,
  )
  assert_eq(ind_t_guard_error(() => @kernel.check_fix(env, fix)), "ok")
}

///|
/// fix f n {struct n} := match n with O => O | S p =>
///   (fix g (m : nat) {struct m} := match m with O => f [arg] | S q => g q end) p
/// end, where [arg] is given in the context (q-less) of the inner O branch:
/// m = Rel 1, g = Rel 2, p = Rel 3, n = Rel 4, f = Rel 5.
fn ind_t_nested_fix(arg : @kernel.Constr) -> @kernel.Fixpoint {
  let g = ind_t_fix(
    "g",
    Prod(ind_t_na("m"), ind_t_nat, ind_t_nat),
    0,
    Lambda(
      ind_t_na("m"),
      ind_t_nat,
      ind_t_nat_case(
        Rel(1),
        App(Rel(5), [arg]),
        "q",
        App(Rel(3), [Rel(1)]),
        ind_t_nat,
      ),
    ),
  )
  let body = @kernel.Constr::Lambda(
    ind_t_na("n"),
    ind_t_nat,
    ind_t_nat_case(Rel(1), ind_t_o(), "p", App(Fix(g), [Rel(1)]), ind_t_nat),
  )
  ind_t_fix("f", Prod(ind_t_na("n"), ind_t_nat, ind_t_nat), 0, body)
}

///|
test "check_fix handles nested fixpoints" {
  let env = ind_t_env()
  // f p: p is a strict subterm of n
  assert_eq(
    ind_t_guard_error(() => @kernel.check_fix(env, ind_t_nested_fix(Rel(3)))),
    "ok",
  )
  // f n: not decreasing
  assert_eq(
    ind_t_guard_error(() => @kernel.check_fix(env, ind_t_nested_fix(Rel(4)))),
    "RecursionOnIllegalTerm",
  )
}
