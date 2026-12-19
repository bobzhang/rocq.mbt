// Shared test environment for the src/interp tests. [it_setup()] starts
// the compilation unit [InterpTest] (once per test process) and declares,
// in the global environment and the name table:
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive bool : Set := true : bool | false : bool.
//   Inductive list (A : Type@{Set}) : Set := nil : list A | cons : A -> list A -> list A.
//   Definition id : forall (A : Set) (x : A), A := fun A x => x.
//   Definition plus_one : nat -> nat := fun n => S n.
// Tests may declare more objects but must use names unique to the test.

///|
let it_started : Ref[Bool] = Ref(false)

///|
fn it_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn it_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["InterpTest"])
}

///|
fn it_kn(s : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(it_dp()), s)
}

///|
fn it_nat_ind() -> @kernel.Inductive {
  { mind: it_kn("nat"), idx: 0, }
}

///|
fn it_bool_ind() -> @kernel.Inductive {
  { mind: it_kn("bool"), idx: 0, }
}

///|
fn it_list_ind() -> @kernel.Inductive {
  { mind: it_kn("list"), idx: 0, }
}

///|
fn it_o_c() -> @kernel.Constructor {
  { ind: it_nat_ind(), idx: 1, }
}

///|
fn it_s_c() -> @kernel.Constructor {
  { ind: it_nat_ind(), idx: 2, }
}

///|
fn it_nat() -> @kernel.Constr {
  @kernel.mk_ind(it_nat_ind())
}

///|
fn it_id_kn() -> @kernel.Constant {
  it_kn("id")
}

///|
fn it_plus_one_kn() -> @kernel.Constant {
  it_kn("plus_one")
}

///|
fn it_push(name : String, gr : @kernel.GlobRef) -> Unit raise {
  @library.Nametab::push(Until(1), @library.make_path(it_dp(), name), gr)
}

///|
fn it_def(body : @kernel.Constr) -> @kernel.ConstantEntry {
  DefinitionEntry({
    definition_entry_body: body,
    definition_entry_secctx: None,
    definition_entry_type: None,
    definition_entry_universes: Monomorphic_entry,
    definition_entry_inline_code: false,
  })
}

///|
fn it_simple_ind(
  name : String,
  params : Array[@kernel.RelDecl],
  cons : Array[String],
  lc : Array[@kernel.Constr],
) -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first(params),
    mind_entry_inds: [
      {
        mind_entry_typename: name,
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: cons,
        mind_entry_lc: lc,
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
}

///|
/// Start the [InterpTest] library and declare the objects listed above;
/// returns the global environment.
fn it_setup() -> @kernel.Env raise {
  if !it_started.val {
    it_started.val = true
    @library.Lib::init()
    @library.Lib::start_compilation(it_dp(), MPfile(it_dp()))
    ignore(@library.Global::start_library(it_dp()))
    ignore(
      @library.Global::add_mind(
        "nat",
        it_simple_ind("nat", [], ["O", "S"], [
          Rel(1),
          Prod(it_na("n"), Rel(1), Rel(2)),
        ]),
      ),
    )
    ignore(
      @library.Global::add_mind(
        "bool",
        it_simple_ind("bool", [], ["true", "false"], [Rel(1), Rel(1)]),
      ),
    )
    ignore(
      @library.Global::add_mind(
        "list",
        it_simple_ind(
          "list",
          [LocalAssum(it_na("A"), @kernel.mk_set)],
          ["nil", "cons"],
          [
            App(Rel(2), [Rel(1)]),
            Prod(
              it_na("a"),
              Rel(1),
              Prod(it_na("l"), App(Rel(3), [Rel(2)]), App(Rel(4), [Rel(3)])),
            ),
          ],
        ),
      ),
    )
    it_push("nat", IndRef(it_nat_ind()))
    it_push("O", ConstructRef(it_o_c()))
    it_push("S", ConstructRef(it_s_c()))
    it_push("bool", IndRef(it_bool_ind()))
    it_push("true", ConstructRef({ ind: it_bool_ind(), idx: 1, }))
    it_push("false", ConstructRef({ ind: it_bool_ind(), idx: 2, }))
    it_push("list", IndRef(it_list_ind()))
    it_push("nil", ConstructRef({ ind: it_list_ind(), idx: 1, }))
    it_push("cons", ConstructRef({ ind: it_list_ind(), idx: 2, }))
    let id_body = @kernel.Constr::Lambda(
      it_na("A"),
      @kernel.mk_set,
      Lambda(it_na("x"), Rel(1), Rel(1)),
    )
    ignore(@library.Global::add_constant("id", it_def(id_body)))
    it_push("id", ConstRef(it_id_kn()))
    let plus_one_body = @kernel.Constr::Lambda(
      it_na("n"),
      it_nat(),
      App(@kernel.mk_construct(it_s_c()), [Rel(1)]),
    )
    ignore(@library.Global::add_constant("plus_one", it_def(plus_one_body)))
    it_push("plus_one", ConstRef(it_plus_one_kn()))
  }
  @library.Global::env()
}

///|
test "interp test environment" {
  let env = it_setup()
  let gr = @library.Nametab::global(@library.qualid_of_ident("S"))
  assert_eq(gr, ConstructRef(it_s_c()))
  let (_, oib) = @library.Global::lookup_inductive(it_list_ind())
  assert_eq(oib.mind_consnames.length(), 2)
  ignore(env)
}
