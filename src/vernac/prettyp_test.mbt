// Tests for prettyp.mbt / prettyp_part2.mbt: [Print], [About],
// [Print Implicit], [Locate] and [Inspect] on constants, inductives and
// modules built with the helpers of printmod_test.mbt ([pmt_]); the
// expected texts follow test-suite/output/PrintInfos.out (formats of the
// [About]/[Print] blocks) and locate.out.

///|
let ppt_accessor : @library.IndirectAccessor = {
  access_proof: o => {
    o
    .local_body()
    .map(c => {
      (
        c,
        @kernel.DelayedUniverses::PrivateMonomorphic(@kernel.empty_context_set),
      )
    })
  },
  access_unchecked: _ => false,
}

///|
fn ppt_qid(s : String) -> @interp.OrByNotation[@library.Qualid] raise {
  @lib.CAst::make(AN(@library.qualid_of_string(s)))
}

///|
/// [Print s.]
fn ppt_print(s : String) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @lib.string_of_ppcmds(
    @vernac.print_name(ppt_accessor, env, sigma, ppt_qid(s), None),
  )
}

///|
/// [About s.]
fn ppt_about(s : String) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @lib.string_of_ppcmds(@vernac.print_about(env, sigma, ppt_qid(s), None))
}

///|
/// [Print Implicit s.]
fn ppt_implicit(s : String) -> String raise {
  let env = @library.Global::env()
  @lib.string_of_ppcmds(@vernac.print_impargs(env, pmt_global(s)))
}

///|
/// [Locate s.]
fn ppt_locate(s : String) -> String raise {
  let env = @library.Global::env()
  @lib.string_of_ppcmds(
    @vernac.print_located_qualid(env, @library.qualid_of_string(s)),
  )
}

///|
fn ppt_err(f : () -> String raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  } noraise {
    s => "no error: " + s
  }
}

///|
test "prettyp: Print and About an inductive type and its constructors" {
  ignore(pmt_fresh("PP"))
  pmt_nat()
  inspect(
    ppt_print("nat"),
    content="Inductive nat : Set :=  O : nat | S : nat -> nat.",
  )
  // printing a constructor prints its inductive type
  inspect(
    ppt_print("S"),
    content="Inductive nat : Set :=  O : nat | S : nat -> nat.",
  )
  inspect(
    ppt_about("nat"),
    content=(
      #|nat : Set
      #|
      #|nat is not universe polymorphic
      #|Expands to: Inductive PP.nat
    ),
  )
  inspect(
    ppt_about("S"),
    content=(
      #|S : nat -> nat
      #|
      #|S is not universe polymorphic
      #|Expands to: Constructor PP.S
    ),
  )
  // the three constructors of comparison do not fit on one line
  ignore(
    pmt_ind("comparison", [("Eq", Rel(1)), ("Lt", Rel(1)), ("Gt", Rel(1))]),
  )
  inspect(
    ppt_print("comparison"),
    content=(
      #|Inductive comparison : Set :=
      #|    Eq : comparison | Lt : comparison | Gt : comparison.
    ),
  )
}

///|
test "prettyp: Print and About constants" {
  ignore(pmt_fresh("PP"))
  pmt_nat()
  let nat = pmt_const("nat")
  ignore(
    pmt_def(
      "idn",
      typ=Prod(pmt_anon(), nat, nat),
      Lambda(pmt_na("x"), nat, Rel(1)),
    ),
  )
  inspect(
    ppt_print("idn"),
    content=(
      #|idn = fun x : nat => x
      #|     : nat -> nat
    ),
  )
  inspect(
    ppt_about("idn"),
    content=(
      #|idn : nat -> nat
      #|
      #|idn is not universe polymorphic
      #|idn is transparent
      #|Expands to: Constant PP.idn
    ),
  )
  ignore(pmt_def("zero", opaque_=true, typ=nat, pmt_const("O")))
  inspect(
    ppt_about("zero"),
    content=(
      #|zero : nat
      #|
      #|zero is not universe polymorphic
      #|zero is opaque
      #|Expands to: Constant PP.zero
    ),
  )
  ignore(pmt_param("bar", nat))
  inspect(ppt_print("bar"), content="*** [ bar : nat ]")
  inspect(
    ppt_about("bar"),
    content=(
      #|bar : nat
      #|
      #|bar is not universe polymorphic
      #|Expands to: Constant PP.bar
    ),
  )
  // unknown names
  inspect(ppt_about("baz"), content="baz not a defined object.")
  inspect(ppt_err(() => ppt_print("baz")), content="baz not a defined object.")
}

///|
test "prettyp: implicit arguments (Print Implicit, About)" {
  ignore(pmt_fresh("PP"))
  pmt_nat()
  let nat = pmt_const("nat")
  // Parameter P : nat -> Set. Parameter f : forall {x : nat}, P x.
  ignore(pmt_param("P", Prod(pmt_anon(), nat, @kernel.mk_set)))
  ignore(pmt_param("f", Prod(pmt_na("x"), nat, App(pmt_const("P"), [Rel(1)]))))
  @interp.declare_manual_implicits(
    false,
    pmt_global("f"),
    @list.List([@lib.CAst::make(Some((Name("x"), true)))]),
  )
  inspect(
    ppt_implicit("f"),
    content=(
      #|f : forall {x : nat}, P x
      #|
      #|Argument x is implicit and maximally inserted
    ),
  )
  inspect(
    ppt_about("f"),
    content=(
      #|f : forall {x : nat}, P x
      #|
      #|f is not universe polymorphic
      #|Arguments f {x}
      #|Expands to: Constant PP.f
    ),
  )
  inspect(
    ppt_print("f"),
    content=(
      #|*** [ f : forall {x : nat}, P x ]
      #|
      #|Arguments f {x}
    ),
  )
  // the names of the binders are arguments of [Arguments] even without
  // implicit arguments
  ignore(pmt_param("g", Prod(pmt_na("n"), nat, nat)))
  inspect(
    ppt_about("g"),
    content=(
      #|g : nat -> nat
      #|
      #|g is not universe polymorphic
      #|Arguments g n
      #|Expands to: Constant PP.g
    ),
  )
  // no implicit argument
  // (as upstream, the empty list of implicit arguments leaves an empty
  // last line)
  inspect(ppt_implicit("nat"), content="nat : Set\n")
}

///|
test "prettyp: Locate, About and Print of modules" {
  ignore(pmt_fresh("PP"))
  pmt_nat()
  let m = pmt_module("M", [], () => ignore(pmt_param("t", pmt_const("nat"))))
  ignore(m)
  inspect(ppt_locate("nat"), content="Inductive PP.nat")
  inspect(ppt_locate("M.t"), content="Constant PP.M.t")
  // Locate finds the objects whose name has [t] as a suffix
  inspect(
    ppt_locate("t"),
    content="Constant PP.M.t (shorter name to refer to it in current context is M.t)",
  )
  inspect(ppt_locate("u"), content="No object of basename u")
  inspect(ppt_locate("N.t"), content="No object of suffix N.t")
  inspect(ppt_locate("M"), content="Module PP.M")
  inspect(
    @lib.string_of_ppcmds(
      @vernac.print_located_module(
        @library.Global::env(),
        @library.qualid_of_string("M"),
      ),
    ),
    content="Module PP.M",
  )
  inspect(ppt_about("M"), content="Module PP.M")
  inspect(ppt_print("M"), content="Module M := Struct Parameter t : nat. End")
}

///|
test "prettyp: Print Section of an unknown section" {
  ignore(pmt_fresh("PP"))
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  inspect(
    ppt_err(() => {
      @lib.string_of_ppcmds(
        @vernac.print_sec_context(
          ppt_accessor,
          env,
          sigma,
          @library.qualid_of_string("Sec"),
        ),
      )
    }),
    content="Unknown section.",
  )
}
