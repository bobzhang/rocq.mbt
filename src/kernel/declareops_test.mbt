///|
fn declareops_t_kn(s : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile({ ids: ["Test"], }), s)
}

///|
fn declareops_t_oib(record : @kernel.RecordInfo) -> @kernel.OneInductiveBody {
  let norec = @kernel.mk_norec()
  {
    mind_typename: "R",
    mind_arity_ctxt: @kernel.empty_rel_context,
    mind_sort: Set,
    mind_user_arity: @kernel.mk_set,
    mind_record: record,
    mind_consnames: ["Build_R"],
    mind_user_lc: [],
    mind_nrealargs: 0,
    mind_nrealdecls: 0,
    mind_squashed: None,
    mind_nf_lc: [],
    mind_consnrealargs: [2],
    mind_consnrealdecls: [2],
    mind_recargs: norec,
    mind_automaton: @kernel.Automaton::make(norec),
    mind_relevance: Relevant,
    mind_relies_on_indices_not_mattering: false,
    mind_nb_constant: 0,
    mind_nb_args: 1,
  }
}

///|
fn declareops_t_mib(
  oib : @kernel.OneInductiveBody,
  universes : @kernel.Universes,
) -> @kernel.MutualInductiveBody {
  {
    mind_aliasing: None,
    mind_packets: [oib],
    mind_finite: BiFinite,
    mind_hyps: @list.List([]),
    mind_univ_hyps: @kernel.empty_instance,
    mind_nparams: 1,
    mind_nparams_rec: 1,
    mind_params_ctxt: @kernel.empty_rel_context,
    mind_universes: universes,
    mind_template: None,
    mind_variance: None,
    mind_sec_variance: None,
    mind_private: None,
    mind_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
  }
}

///|
fn declareops_t_prim(
  eta : @kernel.HasEta,
  rels : Array[@kernel.Relevance],
) -> @kernel.RecordInfo {
  PrimRecord(
    id="R",
    projections=rels.mapi((i, _) => "p\{i}"),
    relevances=rels,
    tys=[],
    has_eta=eta,
  )
}

///|
test "is_record_with_eta" {
  let u = @kernel.empty_instance
  let check = (rec_ : @kernel.RecordInfo) => {
    let oib = declareops_t_oib(rec_)
    let mib = declareops_t_mib(oib, Monomorphic)
    @kernel.is_record_with_eta((mib, oib), u)
  }
  assert_true(!check(NotRecord))
  assert_true(!check(FakeRecord))
  assert_true(check(declareops_t_prim(AlwaysEta, [Irrelevant])))
  assert_true(!check(declareops_t_prim(NoEta, [Relevant])))
  // postponed eta: a relevant record needs at least one relevant field
  assert_true(check(declareops_t_prim(MaybeEta, [Irrelevant, Relevant])))
  assert_true(!check(declareops_t_prim(MaybeEta, [Irrelevant, Irrelevant])))
  assert_true(!check(declareops_t_prim(MaybeEta, [])))
}

///|
test "has_valid_relevance" {
  let q = @kernel.QVar::QV(0)
  let q2 = @kernel.QVar::QV(1)
  // identity instance for the two sort variables
  let u : @kernel.Instance = { quals: [QVar(q), QVar(q2)], univs: [], }
  assert_true(@kernel.has_valid_relevance(u, Irrelevant, []))
  assert_true(!@kernel.has_valid_relevance(u, Relevant, []))
  assert_true(@kernel.has_valid_relevance(u, RelevanceVar(q), []))
  assert_true(
    @kernel.has_valid_relevance(u, RelevanceVar(q), [Relevant, RelevanceVar(q)]),
  )
  assert_true(!@kernel.has_valid_relevance(u, RelevanceVar(q), [Irrelevant]))
  assert_true(
    !@kernel.has_valid_relevance(u, RelevanceVar(q), [RelevanceVar(q2)]),
  )
  // instantiating the sort variable with SProp makes the record irrelevant
  let u_sprop : @kernel.Instance = {
    quals: [QConstant(QSProp), QVar(q2)],
    univs: [],
  }
  assert_true(
    @kernel.has_valid_relevance(u_sprop, RelevanceVar(q), [Irrelevant]),
  )
}

///|
test "inductive_make_projections" {
  let ind : @kernel.Inductive = { mind: declareops_t_kn("R"), idx: 0, }
  let oib = declareops_t_oib(
    declareops_t_prim(AlwaysEta, [Relevant, Irrelevant]),
  )
  let mib = declareops_t_mib(oib, Monomorphic)
  let projs = @kernel.inductive_make_projections(ind, mib).unwrap()
  assert_eq(projs.length(), 2)
  assert_eq(projs[1].0, { ind, npars: 1, arg: 1, })
  assert_eq(projs[1].1, Irrelevant)
  assert_eq(
    @kernel.inductive_make_projection(ind, mib, proj_arg=0),
    ({ ind, npars: 1, arg: 0, }, Relevant),
  )
  let mib2 = declareops_t_mib(declareops_t_oib(NotRecord), Monomorphic)
  assert_eq(@kernel.inductive_make_projections(ind, mib2), None)
  assert_eq(@kernel.mind_ntypes(mib), 1)
  assert_true(!@kernel.inductive_is_polymorphic(mib))
  assert_true(!@kernel.inductive_is_cumulative(mib))
  let mib3 = {
    ..declareops_t_mib(oib, Polymorphic(@kernel.empty_abstract_context)),
    mind_variance: Some([]),
  }
  assert_true(@kernel.inductive_is_polymorphic(mib3))
  assert_true(@kernel.inductive_is_cumulative(mib3))
}

///|
test "constant predicates" {
  let cb : @kernel.ConstantBody = {
    const_hyps: @list.List([]),
    const_univ_hyps: @kernel.empty_instance,
    const_aliasing: None,
    const_body: Undef(None),
    const_type: @kernel.mk_set,
    const_relevance: Relevant,
    const_universes: Monomorphic,
    const_inline_code: false,
    const_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
    const_def_height: None,
  }
  assert_true(!@kernel.constant_has_body(cb))
  assert_true(!@kernel.is_opaque(cb))
  assert_true(!@kernel.constant_is_polymorphic(cb))
  let d = { ..cb, const_body: Def(@kernel.mk_prop), }
  assert_true(@kernel.constant_has_body(d))
  assert_true(!@kernel.is_opaque(d))
  let o = {
    ..cb,
    const_body: OpaqueDef(
      @kernel.OpaqueProof::make(
        None,
        (@sorted_set.SortedSet([]), @sorted_set.SortedSet([])),
        None,
      ),
    ),
  }
  assert_true(@kernel.constant_has_body(o))
  assert_true(@kernel.is_opaque(o))
  assert_true(
    !@kernel.constant_has_body({ ..cb, const_body: Primitive(Int63add), }),
  )
  assert_true(!@kernel.constant_has_body({ ..cb, const_body: Symbol(true), }))
}

///|
test "recargs" {
  let i0 : @kernel.Inductive = { mind: declareops_t_kn("A"), idx: 0, }
  let i1 : @kernel.Inductive = { mind: declareops_t_kn("A"), idx: 1, }
  assert_eq(@kernel.compare_recarg(Norec, Norec), 0)
  assert_true(@kernel.compare_recarg(Norec, Mrec(RecArgInd(i0))) < 0)
  assert_true(
    @kernel.compare_recarg(Mrec(RecArgInd(i1)), Mrec(RecArgInd(i0))) > 0,
  )
  assert_true(
    @kernel.compare_recarg(
      Mrec(RecArgInd(i1)),
      Mrec(RecArgPrim(declareops_t_kn("a"))),
    ) <
    0,
  )
  assert_true(@kernel.eq_recarg(Mrec(RecArgInd(i0)), Mrec(RecArgInd(i0))))
  assert_eq(@kernel.recarg_to_string(Mrec(RecArgInd(i1))), "Mrec[Test.A, 1]")
  let p = @kernel.mk_paths(Mrec(RecArgInd(i0)), [[@kernel.mk_norec()], []])
  assert_eq(@kernel.dest_recarg(p), Mrec(RecArgInd(i0)))
  let subs = @kernel.dest_subterms(p)
  assert_eq(subs.length(), 2)
  assert_eq(subs[0].length(), 1)
  assert_eq(@kernel.dest_recarg(subs[0][0]), Norec)
}
