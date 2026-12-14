// Tests for printmod.mbt: [Print Module] / [Print Module Type] on modules
// built with Declaremods (each command run in the synterp then the interp
// phase, as Vernacentries does), compared with the upstream outputs of
// test-suite/output/PrintModule.v, ModulePrintingFallback.v and bug_9555.v.
// The helpers (prefix [pmt_]) are shared with prettyp_test.mbt.

///|
fn pmt_parse(s : String) -> @vernac.VernacControl raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
}

///|
/// Declares the arrow notation of Corelib's Init/Notations.v (as a lonely
/// notation, see com_inductive_test.mbt), which all the upstream outputs
/// use to print non-dependent products.
fn pmt_arrow_notation() -> Unit raise {
  guard pmt_parse(
      "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
    ).v.expr
    is VernacSynterp(VernacReservedNotation(infix, d)) else {
    fail("Reserved Notation")
  }
  @vernac.add_reserved_notation(local_=false, infix~, d)
  guard pmt_parse("Notation \"A -> B\" := (forall (_ : A), B).").v.expr
    is VernacSynterp(VernacNotation(infix, decl)) else {
    fail("Notation")
  }
  let d = @vernac.add_notation_syntax(local_=false, infix~, None, decl)
  @vernac.add_notation_interpretation(local_=false, @library.Global::env(), d)
}

///|
/// Starts the library [name] and declares the arrow notation.
fn pmt_fresh(name : String) -> @kernel.DirPath raise {
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @vernac.start_library(dp)
  pmt_arrow_notation()
  dp
}

///|
fn pmt_anon() -> @kernel.BinderAnnot {
  { name: Anonymous, relevance: Relevant, }
}

///|
fn pmt_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn pmt_global(s : String) -> @kernel.GlobRef raise {
  @library.Nametab::global(@library.qualid_of_string(s))
}

///|
fn pmt_const(s : String) -> @kernel.Constr raise {
  match pmt_global(s) {
    ConstRef(kn) => Const(kn, @kernel.empty_instance)
    IndRef(ind) => Ind(ind, @kernel.empty_instance)
    ConstructRef(c) => Construct(c, @kernel.empty_instance)
    VarRef(id) => Var(id)
  }
}

///|
/// [Parameter id : typ.]
fn pmt_param(id : String, typ : @kernel.Constr) -> @kernel.Constant raise {
  @vernac.declare_constant(
    name=id,
    kind=IsAssumption(Definitional),
    ParameterEntry(@vernac.parameter_entry(typ)),
  )
}

///|
/// [Parameter id : Type.] (with a fresh global universe)
fn pmt_param_type(id : String) -> @kernel.Constant raise {
  let u = @kernel.Level::make(@engine.new_univ_global())
  let univs : @engine.NamedUniversesEntry = (
    MonomorphicEntry(
      @kernel.ContextSet::singleton(u),
      @sorted_map.SortedMap::empty(),
    ),
    @engine.empty_binders,
  )
  @vernac.declare_constant(
    name=id,
    kind=IsAssumption(Definitional),
    ParameterEntry(
      @vernac.parameter_entry(
        univs~,
        @kernel.mk_type(@kernel.Universe::make(u)),
      ),
    ),
  )
}

///|
/// [Definition id : typ := body.]
fn pmt_def(
  id : String,
  typ? : @kernel.Constr,
  opaque_~ : Bool = false,
  body : @kernel.Constr,
) -> @kernel.Constant raise {
  @vernac.declare_constant(
    name=id,
    kind=IsDefinition(Definition),
    DefinitionEntry(@vernac.definition_entry(opaque_~, types?=typ, body)),
  )
}

///|
/// [Inductive name : Set := c1 : t1 | ...] (non-polymorphic, no schemes;
/// in the types of the constructors [Rel 1] is the inductive).
fn pmt_ind(
  name : String,
  cons : Array[(String, @kernel.Constr)],
  finite~ : @kernel.RecursivityKind = Finite,
) -> @kernel.Constant raise {
  let mie : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
    mind_entry_inds: [
      {
        mind_entry_typename: name,
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: cons.map(c => c.0),
        mind_entry_lc: cons.map(c => c.1),
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  @vernac.declare_mutual_inductive_with_eliminations(
    schemes=NoSchemes,
    poly=@engine.PolyFlags::default(),
    mie,
    (
      MonomorphicEntry(
        @kernel.empty_context_set,
        @sorted_map.SortedMap::empty(),
      ),
      @engine.empty_binders,
    ),
    @list.List([(@list.List([]), @list.List(cons.map(_ => @list.List([]))))]),
  )
}

///|
/// [Inductive nat : Set := O : nat | S : nat -> nat.]
fn pmt_nat() -> Unit raise {
  ignore(
    pmt_ind("nat", [("O", Rel(1)), ("S", Prod(pmt_anon(), Rel(1), Rel(2)))]),
  )
}

///|
fn pmt_ast(s : String) -> @vernac.ModuleAstInl raise {
  (@lib.CAst::make(CMident(@library.qualid_of_string(s))), DefaultInline)
}

///|
fn pmt_with_def(
  s : String,
  field : String,
  body : String,
) -> @vernac.ModuleAstInl raise {
  (
    @lib.CAst::make(
      CMwith(
        @lib.CAst::make(CMident(@library.qualid_of_string(s))),
        CWith_Definition(
          @lib.CAst::make(@list.List([field])),
          None,
          @lib.CAst::make(CRef(@library.qualid_of_string(body), None)),
        ),
      ),
    ),
    DefaultInline,
  )
}

///|
fn pmt_with_mod(
  s : String,
  field : String,
  m : String,
) -> @vernac.ModuleAstInl raise {
  (
    @lib.CAst::make(
      CMwith(
        @lib.CAst::make(CMident(@library.qualid_of_string(s))),
        CWith_Module(
          @lib.CAst::make(@list.List([field])),
          @library.qualid_of_string(m),
        ),
      ),
    ),
    DefaultInline,
  )
}

///|
fn pmt_params(
  l : Array[(String, @vernac.ModuleAstInl)],
) -> @vernac.ModuleParams {
  @list.List(l.map(p => (@list.List([@lib.CAst::make(p.0)]), p.1)))
}

///|
/// [Module id args.] ... [End id.] with [body] in between.
fn pmt_module(
  id : String,
  args : Array[(String, @vernac.ModuleAstInl)],
  body : () -> Unit raise,
) -> @kernel.ModPath raise {
  let (_, argsexpr, res) = @vernac.DeclaremodsSynterp::start_module(
    None,
    id,
    pmt_params(args),
    Check(@list.List([])),
  )
  let mp = @vernac.DeclaremodsInterp::start_module(None, id, argsexpr, res)
  body()
  ignore(@vernac.DeclaremodsSynterp::end_module())
  ignore(@vernac.DeclaremodsInterp::end_module())
  mp
}

///|
/// [Module Type id args.] ... [End id.]
fn pmt_modtype(
  id : String,
  args : Array[(String, @vernac.ModuleAstInl)],
  body : () -> Unit raise,
) -> @kernel.ModPath raise {
  let (_, argsexpr, mtys) = @vernac.DeclaremodsSynterp::start_modtype(
    id,
    pmt_params(args),
    @list.List([]),
  )
  ignore(@vernac.DeclaremodsInterp::start_modtype(id, argsexpr, mtys))
  body()
  ignore(@vernac.DeclaremodsSynterp::end_modtype())
  @vernac.DeclaremodsInterp::end_modtype()
}

///|
/// [Module Type id args := mtys.]
fn pmt_declare_modtype(
  id : String,
  args : Array[(String, @vernac.ModuleAstInl)],
  mtys : Array[@vernac.ModuleAstInl],
) -> @kernel.ModPath raise {
  let (_, argsexpr, bodies, sign) = @vernac.DeclaremodsSynterp::declare_modtype(
    id,
    pmt_params(args),
    @list.List([]),
    @list.List(mtys),
  )
  @vernac.DeclaremodsInterp::declare_modtype(id, argsexpr, sign, bodies)
}

///|
/// [Module id : res := me.], or [Declare Module id : res.] without [me].
fn pmt_declare_module(
  id : String,
  res : @vernac.ModuleSignature[@vernac.ModuleAstInl],
  me : Array[@vernac.ModuleAstInl],
) -> @kernel.ModPath raise {
  let (_, argsexpr, mexpr, mtys) = @vernac.DeclaremodsSynterp::declare_module(
    id,
    @list.List([]),
    res,
    @list.List(me),
  )
  @vernac.DeclaremodsInterp::declare_module(id, argsexpr, mtys, mexpr)
}

///|
fn pmt_set_short(b : Bool) -> Unit raise {
  @library.set_bool_option_value(["Short", "Module", "Printing"], b)
}

///|
fn pmt_print_module(s : String, with_body~ : Bool = true) -> String raise {
  let mp = @library.Nametab::locate_module(@library.qualid_of_string(s))
  @lib.string_of_ppcmds(@vernac.print_module(with_body~, mp))
}

///|
fn pmt_print_modtype(s : String) -> String raise {
  let mp = @library.Nametab::locate_modtype(@library.qualid_of_string(s))
  @lib.string_of_ppcmds(@vernac.print_modtype(mp))
}

///|
/// Runs [f] and returns the warnings it printed.
fn pmt_warnings(f : () -> String raise) -> (String, Array[String]) raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Warning, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let res = f()
  (res, msgs)
}

///|
test "printmod: with Definition (PrintModule.v, module FOO)" {
  ignore(pmt_fresh("PrintModule"))
  pmt_nat()
  ignore(
    pmt_module("FOO", [], () => {
      ignore(pmt_module("M", [], () => ignore(pmt_def("T", pmt_const("nat")))))
      ignore(pmt_modtype("S", [], () => ignore(pmt_param("T", @kernel.mk_set))))
      ignore(
        pmt_declare_module("N", Enforce(pmt_with_def("S", "T", "nat")), [
          pmt_ast("M"),
        ]),
      )
      inspect(
        pmt_print_module("N"),
        content="Module N : S with Definition T := nat := M",
      )
      pmt_set_short(true)
      inspect(
        pmt_print_module("N"),
        content="Module N : S with Definition T := M",
      )
      pmt_set_short(false)
    }),
  )
}

///|
test "printmod: with Module (PrintModule.v, module BAR)" {
  ignore(pmt_fresh("PrintModule"))
  ignore(
    pmt_module("BAR", [], () => {
      ignore(pmt_module("K", [], () => ()))
      ignore(pmt_modtype("KS", [], () => ()))
      ignore(
        pmt_module("M", [], () => {
          ignore(pmt_declare_module("T", Check(@list.List([])), [pmt_ast("K")]))
        }),
      )
      ignore(
        pmt_modtype("S", [], () => {
          ignore(pmt_declare_module("T", Enforce(pmt_ast("KS")), []))
        }),
      )
      ignore(
        pmt_declare_module("N", Enforce(pmt_with_mod("S", "T", "K")), [
          pmt_ast("M"),
        ]),
      )
      inspect(
        pmt_print_module("N"),
        content="Module N : S with Module T := K := M",
      )
      pmt_set_short(true)
      inspect(pmt_print_module("N"), content="Module N : S with Module T := M")
      pmt_set_short(false)
    }),
  )
}

///|
test "printmod: functor signature with a renamed parameter (PrintModule.v, module QUX)" {
  ignore(pmt_fresh("PrintModule"))
  ignore(
    pmt_module("QUX", [], () => {
      ignore(pmt_modtype("Test", [], () => ignore(pmt_param_type("t"))))
      ignore(
        pmt_modtype("Func", [("T", pmt_ast("Test"))], () => {
          ignore(pmt_param("x", pmt_const("T.t")))
        }),
      )
      ignore(
        pmt_module("Shortest_path", [("T", pmt_ast("Test"))], () => {
          inspect(
            pmt_print_modtype("Func"),
            content="Module Type Func = Funsig (T0:Test) Sig Parameter x : T0.t. End",
          )
        }),
      )
    }),
  )
}

///|
test "printmod: structure of a module (PrintModule.v, module A)" {
  ignore(pmt_fresh("PrintModule"))
  pmt_nat()
  ignore(
    pmt_module("A", [], () => {
      ignore(
        pmt_ind(
          "I",
          [("C", Prod(pmt_anon(), pmt_const("nat"), Rel(2)))],
          finite=BiFinite,
        ),
      )
      ignore(pmt_def("n", Lambda(pmt_na("i"), pmt_const("I"), pmt_const("O"))))
    }),
  )
  // the structure fits on the line: only the outer box breaks
  inspect(
    pmt_print_module("A"),
    content=(
      #|Module
      #|A
      #|:= Struct Variant I : Set :=  C : nat -> I. Definition n : I -> nat. End
    ),
  )
  // a structure that does not fit is printed one field per line, as the
  // three fields of PrintModule.out
  ignore(
    pmt_module("A2", [], () => {
      ignore(
        pmt_ind(
          "I",
          [("C", Prod(pmt_anon(), pmt_const("nat"), Rel(2)))],
          finite=BiFinite,
        ),
      )
      ignore(pmt_def("n", Lambda(pmt_na("i"), pmt_const("I"), pmt_const("O"))))
      ignore(pmt_def("m", Lambda(pmt_na("i"), pmt_const("I"), Rel(1))))
    }),
  )
  inspect(
    pmt_print_module("A2"),
    content=(
      #|Module
      #|A2
      #|:= Struct
      #|     Variant I : Set :=  C : nat -> I.
      #|     Definition n : I -> nat.
      #|     Definition m : I -> I.
      #|   End
    ),
  )
  // without the body, nothing but the name is printed for a module whose
  // implementation is its type ([FullStruct])
  inspect(pmt_print_module("A", with_body=false), content="Module A")
}

///|
test "printmod: module types, functors and short printing (ModulePrintingFallback.v)" {
  ignore(pmt_fresh("ModulePrintingFallback"))
  ignore(
    pmt_modtype("S", [], () => {
      ignore(pmt_param_type("t"))
      ignore(pmt_param("x", pmt_const("t")))
    }),
  )
  ignore(
    pmt_module("F", [("X", pmt_ast("S"))], () => {
      ignore(pmt_param_type("t"))
      ignore(pmt_param("x", pmt_const("t")))
    }),
  )
  pmt_set_short(true)
  // Requesting short output explicitly does not emit the warning.
  let (s, w) = pmt_warnings(() => pmt_print_modtype("S"))
  inspect(s, content="Module Type S = Sig Parameter t Parameter x End")
  assert_eq(w, [])
  let (s, w) = pmt_warnings(() => pmt_print_module("F"))
  inspect(
    s,
    content="Module F := Functor (X:S) Struct Parameter t Parameter x End",
  )
  assert_eq(w, [])
  pmt_set_short(false)
  ignore(
    pmt_module("M", [], () => {
      ignore(pmt_param_type("t"))
      ignore(pmt_param("x", pmt_const("t")))
    }),
  )
  // Successful rich printing remains quiet.
  let (s, w) = pmt_warnings(() => pmt_print_module("M"))
  inspect(
    s,
    content="Module M := Struct Parameter t : Type. Parameter x : t. End",
  )
  assert_eq(w, [])
}

///|
test "printmod: functorial module type (bug_9555.v)" {
  ignore(pmt_fresh("Bug9555"))
  ignore(
    pmt_modtype("S", [], () => {
      ignore(pmt_param_type("T"))
      ignore(pmt_param("a", pmt_const("T")))
    }),
  )
  ignore(pmt_declare_modtype("F", [("X", pmt_ast("S"))], [pmt_ast("S")]))
  inspect(
    pmt_print_modtype("F"),
    content="Module Type F = Funsig (X:S) Sig Parameter T : Type. Parameter a : T. End",
  )
  // the nametab is restored after printing
  let r = try @library.Nametab::locate(@library.qualid_of_string("a")) catch {
    @library.NotFound => None
    e => raise e
  } noraise {
    gr => Some(gr)
  }
  assert_eq(r, None)
}

///|
test "printmod: Print Module of a functor and of an application" {
  ignore(pmt_fresh("PmFun"))
  ignore(pmt_modtype("S", [], () => ignore(pmt_param("t", @kernel.mk_set))))
  ignore(pmt_module("M", [], () => ignore(pmt_param("t", @kernel.mk_set))))
  ignore(
    pmt_module("F", [("X", pmt_ast("S"))], () => {
      ignore(pmt_def("u", pmt_const("X.t")))
    }),
  )
  inspect(
    pmt_print_module("F"),
    content="Module F := Functor (X:S) Struct Definition u : Set. End",
  )
  ignore(
    pmt_declare_module("G", Check(@list.List([])), [
      (
        @lib.CAst::make(
          CMapply(
            @lib.CAst::make(CMident(@library.qualid_of_string("F"))),
            @library.qualid_of_string("M"),
          ),
        ),
        DefaultInline,
      ),
    ]),
  )
  // an algebraic module without a declared type: the signature is
  // printed, then the expression
  inspect(
    pmt_print_module("G"),
    content="Module G : Sig Definition u : Set. End := (F M)",
  )
  ignore(pmt_declare_module("N", Enforce(pmt_ast("S")), [pmt_ast("M")]))
  inspect(pmt_print_module("N"), content="Module N : S := M")
}
