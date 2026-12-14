// White-box tests of the package-private commands of vernacentries.mbt
// (vernac/vernacentries.ml, lines 1-725): [Print Universes] (subgraphs,
// constraint sources, sorted universes, dump to a file) and the "Show"
// commands. Helpers carry the prefix [vew_].

///|
let vew_ml_declared : Ref[Bool] = Ref(false)

///|
fn vew_fresh(name : String) -> @kernel.DirPath raise {
  if !vew_ml_declared.val {
    vew_ml_declared.val = true
    @library.Summary::declare_ml_modules_summary({
      stage: Synterp,
      freeze_function: () => [],
      unfreeze_function: _ => (),
      init_function: () => (),
    })
  }
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  dp
}

///|
fn vew_level(s : String) -> @kernel.Level raise {
  @kernel.Level::make(
    @library.Nametab::locate_universe(@library.qualid_of_ident(s)),
  )
}

///|
/// Declares [u < v] in the global graph, with the constant [src] (pushed
/// in the name table) as its source.
fn vew_lt_from(
  dp : @kernel.DirPath,
  u : String,
  v : String,
  src : String,
) -> Unit raise {
  let c : @kernel.UnivConstraint = {
    left: vew_level(u),
    kind: Lt,
    right: vew_level(v),
  }
  let csts = @sorted_set.SortedSet::singleton(c)
  @library.Global::add_univ_constraints(csts)
  let kn = @kernel.KerPair::make2(MPfile(dp), src)
  @library.Nametab::push(Until(1), @library.make_path(dp, src), ConstRef(kn))
  add_constraint_source(ConstRef(kn), {
    levels: @sorted_set.SortedSet::empty(),
    constraints: csts,
  })
}

///|
fn vew_subgraph(l : Array[String]) -> PrintUniverses {
  {
    sort: false,
    subgraph: Some(
      @list.List(l.map(s => NamedUniv(@library.qualid_of_ident(s)))),
    ),
    with_sources: None,
    file: None,
  }
}

///|
test "vernacentries: Print Universes Subgraph with sources" {
  // test-suite/output/PrintUnivsSubgraph.v
  let dp = vew_fresh("PrintUnivsSubgraph")
  do_universe(poly=false, ["i", "j", "k", "l"].map(s => @lib.CAst::make(s)))
  vew_lt_from(dp, "i", "j", "foo")
  vew_lt_from(dp, "l", "k", "baz")
  assert_eq(
    @lib.string_of_ppcmds(print_universes(vew_subgraph(["i", "j"]))),
    (
      #|Set < i
      #|    < j
      #|i < j (because i <(from foo) j)
      #|
    ),
  )
  vew_lt_from(dp, "j", "l", "connect")
  assert_eq(
    @lib.string_of_ppcmds(print_universes(vew_subgraph(["i", "k"]))),
    (
      #|Set < i
      #|    < k
      #|i < k (because i <(from foo) j <(from connect) l <(from baz) k)
      #|
    ),
  )
  // without sources
  assert_eq(
    @lib.string_of_ppcmds(
      print_universes({ ..vew_subgraph(["i", "k"]), with_sources: Some(false), }),
    ),
    (
      #|Set < i
      #|    < k
      #|i < k
      #|
    ),
  )
  // the whole graph, sources only on demand
  assert_eq(
    @lib.string_of_ppcmds(
      print_universes({
        sort: false,
        subgraph: None,
        with_sources: None,
        file: None,
      }),
    ),
    (
      #|Set < i
      #|    < j
      #|    < k
      #|    < l
      #|i < j
      #|j < l
      #|l < k
      #|
    ),
  )
  // sorted: the universes are replaced by aliases of their level
  assert_eq(
    @lib.string_of_ppcmds(
      print_universes({
        sort: true,
        subgraph: None,
        with_sources: None,
        file: None,
      }),
    ),
    (
      #|Set < Type:0
      #|Type:0 < Type:1
      #|i = Type:0
      #|Type:1 < Type:2
      #|j = Type:1
      #|Type:2 < Type:3
      #|k = Type:3
      #|l = Type:2
      #|
    ),
  )
}

///|
test "vernacentries: Print Universes to a file" {
  let dp = vew_fresh("VewDump")
  do_universe(poly=false, ["a", "b"].map(s => @lib.CAst::make(s)))
  vew_lt_from(dp, "a", "b", "f")
  let written : Array[(String, String)] = []
  set_dump_universes_writer((name, contents) => written.push((name, contents)))
  let pu : PrintUniverses = {
    ..vew_subgraph(["a", "b"]),
    file: Some("univs.dot"),
  }
  assert_eq(
    @lib.string_of_ppcmds(print_universes(pu)),
    "Universes written to file \"univs.dot\".",
  )
  assert_eq(
    @lib.string_of_ppcmds(print_universes({ ..pu, file: Some("univs.txt"), })),
    "Universes written to file \"univs.txt\".",
  )
  assert_eq(written[0].0, "univs.dot")
  assert_eq(
    written[0].1,
    (
      #|digraph universes {
      #|  "a" -> "Set" [style=bold];
      #|  "b" -> "Set" [style=bold];
      #|  "b" -> "a" [style=bold];
      #|}
      #|
    ),
  )
  assert_eq(
    written[1].1,
    (
      #|Set < a ;
      #|Set < b ;
      #|a < b ;
      #|
    ),
  )
}

///|
fn vew_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
/// A proof of [forall (A : Set) (x : A) (_ : A), A].
fn vew_start() -> @proofs.Proof raise {
  ignore(vew_fresh("VewShow"))
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let goal = @kernel.Constr::Prod(
    vew_na("A"),
    @kernel.mk_set,
    Prod(
      vew_na("x"),
      Rel(1),
      Prod({ name: Anonymous, relevance: Relevant, }, Rel(2), Rel(3)),
    ),
  )
  @proofs.Proof::start(
    name="vew",
    poly=@engine.PolyFlags::default(),
    sigma,
    @list.List([(env, goal)]),
  )
}

///|
test "vernacentries: Show Intro(s), Show Existentials, Show Universes" {
  let p = vew_start()
  assert_eq(@lib.string_of_ppcmds(show_intro(proof=p, true)), "A x H")
  assert_eq(@lib.string_of_ppcmds(show_intro(proof=p, false)), "A")
  assert_eq(
    @lib.string_of_ppcmds(show_top_evars(proof=p)),
    (
      #|Existential 1 =
      #|?Goal : [ |- forall (A : Set) (_ : A) (_ : A), A] (only printing)
    ),
  )
  assert_eq(
    @lib.string_of_ppcmds(show_universes(proof=p)),
    (
      #|
      #|Normalized constraints:
      #| 
    ),
  )
  // no proof: Show Proof fails
  assert_eq(
    try {
      ignore(show_proof(pstate=None))
      "no error"
    } catch {
      e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
    },
    "No goals to show.",
  )
}

///|
test "vernacentries: Print Strategies, Show Match" {
  vew_strat() catch {
    e => fail(@lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
}

///|
fn vew_strat() -> Unit raise {
  let dp = vew_fresh("VewStrat")
  let def = (name : String, body : @kernel.Constr) => {
    let entry : @kernel.ConstantEntry = DefinitionEntry({
      definition_entry_body: body,
      definition_entry_secctx: None,
      definition_entry_type: None,
      definition_entry_universes: Monomorphic_entry,
      definition_entry_inline_code: false,
    })
    let kn = @library.Global::add_constant(name, entry)
    @library.Nametab::push(Until(1), @library.make_path(dp, name), ConstRef(kn))
    kn
  }
  let c1 = def("c1", @kernel.mk_set)
  let c2 = def("c2", @kernel.mk_prop)
  @library.Global::set_strategy(EvalConstRef(c1), Opaque)
  @library.Global::set_strategy(EvalConstRef(c2), Level(3))
  let out = @lib.string_of_ppcmds(print_strategy(None))
  assert_true(out.has_prefix("Constant strategies\n"))
  assert_true(out.contains("c1 : opaque"))
  assert_true(out.contains("c2 : level 3"))
  let qc1 = @lib.CAst::make(
    @interp.OrByNotationR::AN(@library.qualid_of_ident("c1")),
  )
  assert_eq(@lib.string_of_ppcmds(print_strategy(Some(qc1))), "c1 : opaque")
  // an inductive type with two constructors
  let na = (s : String) => {
    ({ name: Name(s), relevance: Relevant, } : @kernel.BinderAnnot)
  }
  let (mind, _) = @library.Global::add_mind("t", {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: "t",
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: ["A", "B"],
        mind_entry_lc: [
          Rel(1),
          Prod(na("n"), Rel(1), Prod(na("m"), Rel(2), Rel(3))),
        ],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  })
  let ind : @kernel.Inductive = { mind, idx: 0, }
  @library.Nametab::push(Until(1), @library.make_path(dp, "t"), IndRef(ind))
  @library.Nametab::push(
    Until(1),
    @library.make_path(dp, "A"),
    ConstructRef({ ind, idx: 1, }),
  )
  @library.Nametab::push(
    Until(1),
    @library.make_path(dp, "B"),
    ConstructRef({ ind, idx: 2, }),
  )
  assert_eq(
    @lib.string_of_ppcmds(show_match(@library.qualid_of_ident("t"))),
    (
      #|match # with
      #| | A =>
      #| | B n m =>
      #| end
      #| 
    ),
  )
  assert_eq(
    try {
      ignore(show_match(@library.qualid_of_ident("c1")))
      "no error"
    } catch {
      e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
    },
    "c1 is not an inductive type.",
  )
  assert_eq(
    try {
      ignore(show_match(@library.qualid_of_ident("nope")))
      "no error"
    } catch {
      e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
    },
    "The reference nope was not found in the current environment.",
  )
}
