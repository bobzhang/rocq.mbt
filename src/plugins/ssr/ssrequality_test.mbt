// Tests of ssrequality.mbt and ssrelim.mbt: the rewrite argument values and
// [mk_rwarg]'s checks, [dir_org], and tactics run on a one-goal proof state
// in the empty environment (no library: the steps that need the ssreflect
// or the core library fail with the upstream messages).

///|
fn ssreq_test_error(f : () -> Unit raise) -> Error? {
  try {
    f()
    None
  } catch {
    e => Some(e)
  }
}

///|
/// The message of a user error (looking through located errors and tactic
/// failures).
fn ssreq_test_msg(e : Error?) -> String {
  match e {
    Some(e) =>
      match @lib.Loc::strip(e) {
        @lib.UserError(_, msg) => @lib.string_of_ppcmds(msg)
        @engine.TacticFailure(e) => ssreq_test_msg(Some(e))
        e => "other: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
      }
    None => "no error"
  }
}

///|
/// Runs [tac] on one goal [Prop] in the empty environment.
fn ssreq_test_run(tac : @engine.Tactic[Unit]) -> Unit raise {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  let (_, pv) = @engine.proofview_init(sigma, @list.List([(env, Sort(Prop))]))
  let _ = @engine.apply(
    name="ssrequality_test",
    poly=@engine.PolyFlags::default(),
    env,
    tac,
    pv,
  )
}

///|
fn ssreq_test_term() -> @ssr.SsrTerm {
  @ssr.mk_lterm(@ssr.mk_c_var("x"))
}

///|
test "rewrite argument values" {
  inspect(@ssr.notimes, content="0")
  let (n, m) = @ssr.nomult
  inspect(n, content="1")
  assert_true(m == Once)
  let (d, (n, m)) = @ssr.norwmult
  debug_inspect(d, content="L2R")
  assert_true(n == 1 && m == Once)
  let ((clr, occ), rx) = @ssr.norwocc
  assert_true(clr is None && occ is None && rx is None)
  assert_true(@ssr.noclr is (None, None))
  assert_true(@ssr.nodocc is (Some(Empty), None))
  assert_true(
    @ssr.mkocc(Some((true, @list.List([1, 2])))) is (None, Some((true, _))),
  )
  let h = @ssr.SsrHyp((None, "H"))
  match @ssr.mkclr(@list.List([h])) {
    (Some(More(SsrHyp((_, "H")), tail=Empty)), None) => ()
    _ => fail("mkclr")
  }
  inspect(@ssr.dir_org(L2R), content="1")
  inspect(@ssr.dir_org(R2L), content="2")
}

///|
test "mk_rwarg" {
  let t = ssreq_test_term()
  // an equation, any switch
  let ((d, m), ((docc, rx), (k, _))) = @ssr.mk_rwarg(
    (R2L, (3, May)),
    ((None, Some((false, @list.List([2])))), None),
    (RWeq, t),
  )
  debug_inspect(d, content="R2L")
  assert_true(m == (3, May) && rx is None && k == RWeq)
  assert_true(docc is (None, Some((false, _))))
  // an unfolding may be right-to-left (a fold)
  let ((d, _), (_, (k, _))) = @ssr.mk_rwarg(
    @ssr.norwmult,
    @ssr.norwocc,
    (RWdef, t),
  )
  debug_inspect(d, content="L2R")
  assert_true(k == RWdef)
  let _ = @ssr.mk_rwarg((R2L, @ssr.nomult), @ssr.norwocc, (RWdef, t))
  // a simplification cannot
  inspect(
    ssreq_test_msg(
      ssreq_test_error(() => {
        ignore(
          @ssr.mk_rwarg((R2L, @ssr.nomult), @ssr.norwocc, (RWred(Simpl(-1)), t)),
        )
      }),
    ),
    content="Right-to-left switch on simplification",
  )
  inspect(
    ssreq_test_msg(
      ssreq_test_error(() => {
        ignore(
          @ssr.mk_rwarg((L2R, (2, Must)), @ssr.norwocc, (RWred(Cut(-1)), t)),
        )
      }),
    ),
    content="Bad or useless multiplier",
  )
  inspect(
    ssreq_test_msg(
      ssreq_test_error(() => {
        ignore(
          @ssr.mk_rwarg(
            @ssr.norwmult,
            ((None, Some((false, @list.List([1])))), None),
            (RWred(Simpl(-1)), t),
          ),
        )
      }),
    ),
    content="Missing redex for simplification occurrence",
  )
  // an empty rule with a multiplier and no (or an empty) clear switch is an
  // anomaly
  let r = ssreq_test_error(() => {
    ignore(@ssr.mk_rwarg((L2R, (2, Must)), @ssr.norwocc, (RWred(Nop), t)))
  })
  assert_true(r is Some(@lib.Anomaly(_)))
  // ... but not with a non-empty clear switch
  let h = @ssr.SsrHyp((None, "H"))
  let _ = @ssr.mk_rwarg(
    (L2R, (2, Must)),
    ((Some(@list.List([h])), None), None),
    (RWred(Nop), t),
  )
  let _ = @ssr.mk_rwarg(@ssr.norwmult, @ssr.norwocc, (RWred(Nop), t))
}

///|
test "simpltac: no-op switch" {
  ssreq_test_run(@ssr.simpltac(Nop))
}

///|
test "ssr_is_setoid: no RewriteRelation class" {
  let env = @kernel.Env::empty()
  let sigma = @engine.EvarMap::from_env(env)
  let p : @kernel.Constr = Sort(Prop)
  assert_false(@ssr.ssr_is_setoid(env, sigma, p, [p, p]))
}

///|
test "ssrelim: indeterminate pattern" {
  let wild = @ssrmatching.mk_lterm(@ssr.mk_c_hole(None), None)
  assert_true(@ssrmatching.is_wildcard(wild))
  let k : (
    Array[@list.List[@kernel.Name]]?,
    @ssr.ElimWhat,
    @ssr.SsrIpat?,
    @engine.Tactic[Unit],
    Bool,
    @ssr.SsrHyps,
  ) -> @engine.Tactic[Unit] raise = (_, _, _, t, _, _) => t
  let r = ssreq_test_error(() => {
    ssreq_test_run(
      @ssr.ssrelim(@list.List([]), EGen(((None, None), wild)), None, k),
    )
  })
  inspect(ssreq_test_msg(r), content="Indeterminate pattern and no eliminator")
}

///|
test "unlocktac and newssrcongrtac: no ssreflect library" {
  let ist : @ssr.Ist = {
    lfun: @sorted_map.SortedMap::empty(),
    poly: @engine.PolyFlags::default(),
    extra: @ltac.TacStore::empty(),
  }
  let r = ssreq_test_error(() => {
    ssreq_test_run(@ssr.unlocktac(ist, @list.List([])))
  })
  inspect(
    ssreq_test_msg(r),
    content="Small scale reflection library not loaded (locked)",
  )
  let r = ssreq_test_error(() => {
    ssreq_test_run(@ssr.newssrcongrtac((0, ssreq_test_term()), ist))
  })
  inspect(
    ssreq_test_msg(r),
    content="Small scale reflection library not loaded (ssr_congr_arrow)",
  )
}

///|
/// [Inductive ssreq_bool : Set := ssreq_true | ssreq_false.], declared
/// once in the global environment (in a compilation unit started if none
/// is: the tests share the process).
let ssreq_test_bool : Ref[@kernel.Inductive?] = Ref(None)

///|
fn ssreq_test_setup() -> @kernel.Inductive raise {
  match ssreq_test_bool.val {
    Some(ind) => return ind
    None => ()
  }
  if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
    let dp = @kernel.DirPath::make(["SsrequalityTest"])
    @library.Lib::init()
    @library.Lib::start_compilation(dp, MPfile(dp))
    ignore(@library.Global::start_library(dp))
  }
  let e : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: "ssreq_bool",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["ssreq_true", "ssreq_false"],
        mind_entry_lc: [Rel(1), Rel(1)],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (kn, _) = @library.Global::add_mind("ssreq_bool", e)
  let ind : @kernel.Inductive = { mind: kn, idx: 0, }
  let push = (name : String, gr : @kernel.GlobRef) => {
    @library.Nametab::push(
      Until(1),
      @library.make_path(@library.Lib::library_dp(), name),
      gr,
    )
  }
  push("ssreq_bool", IndRef(ind))
  push("ssreq_true", ConstructRef({ ind, idx: 1, }))
  push("ssreq_false", ConstructRef({ ind, idx: 2, }))
  ssreq_test_bool.val = Some(ind)
  ind
}

///|
/// Runs [tac] on the goal [concl] in the global environment extended with
/// the local assumptions [hyps]; returns the conclusions of the resulting
/// goals, printed.
fn ssreq_test_goals(
  hyps : Array[(String, @kernel.Constr)],
  concl : @kernel.Constr,
  tac : @engine.Tactic[Unit],
) -> Array[String] raise {
  let env = hyps.fold(init=@library.Global::env(), (env, h) => {
    env.push_named(ProofVar, NLocalAssum(h.0, Relevant, h.1))
  })
  let sigma = @engine.EvarMap::from_env(env)
  let (_, pv) = @engine.proofview_init(sigma, @list.List([(env, concl)]))
  let (_, pv, _, _, _) = @engine.apply(
    name="ssrequality_test",
    poly=@engine.PolyFlags::default(),
    env,
    tac,
    pv,
  )
  let (goals, sigma) = @engine.proofview(pv)
  goals
  .map(g => {
    let c = @engine.nf_evar(sigma, @engine.evar_concl(sigma.find(g)))
    @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, c))
  })
  .to_array()
}

///|
test "casetac on a variable of an enumerated type" {
  let ind = ssreq_test_setup()
  let b_ty = @kernel.mk_ind(ind)
  let p_ty : @kernel.Constr = Prod(
    { name: Anonymous, relevance: Relevant, },
    b_ty,
    Sort(Prop),
  )
  let concl : @kernel.Constr = App(Var("P"), [Var("b")])
  let seeds = []
  let goals = ssreq_test_goals(
    [("b", b_ty), ("P", p_ty)],
    concl,
    @ssr.casetac(Var("b"), (seed, k) => {
      match seed {
        Some(s) => seeds.push(s.length())
        None => ()
      }
      k
    }),
  )
  debug_inspect(
    goals,
    content=(
      #|["(P ssreq_true)", "(P ssreq_false)"]
    ),
  )
  // one (empty) list of name seeds per constructor
  debug_inspect(seeds, content="[2]")
  // [ssrscase_or_inj_tac] does the same on a term that is not an equation
  let goals = ssreq_test_goals(
    [("b", b_ty), ("P", p_ty)],
    concl,
    @ssr.ssrscase_or_inj_tac(Var("b")),
  )
  debug_inspect(
    goals,
    content=(
      #|["(P ssreq_true)", "(P ssreq_false)"]
    ),
  )
}
