// Tests of vernac/himsg: errors raised by the kernel, the pretyper, the
// interpretation and the refiner are printed by [CErrors.print] through the
// handlers registered by Himsg, with the messages of upstream. The library
// [HimsgTest] declares:
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive bool : Set := true : bool | false : bool.

///|
fn himsg_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn himsg_t_dp() -> @kernel.DirPath {
  @kernel.DirPath::make(["HimsgTest"])
}

///|
fn himsg_t_ind(name : String) -> @kernel.Inductive {
  { mind: @kernel.KerPair::make2(MPfile(himsg_t_dp()), name), idx: 0, }
}

///|
fn himsg_t_nat() -> @kernel.Constr {
  @kernel.mk_ind(himsg_t_ind("nat"))
}

///|
fn himsg_t_cstr(ind : String, i : Int32) -> @kernel.Constr {
  @kernel.mk_construct({ ind: himsg_t_ind(ind), idx: i, })
}

///|
fn himsg_t_ind_entry(
  name : String,
  cons : Array[String],
  lc : Array[@kernel.Constr],
) -> @kernel.MutualInductiveEntry {
  {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first([]),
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
fn himsg_t_push(name : String, gr : @kernel.GlobRef) -> Unit raise {
  @library.Nametab::push(Until(1), @library.make_path(himsg_t_dp(), name), gr)
}

///|
/// Start the [HimsgTest] library with [nat] and [bool]; returns the global
/// environment.
fn himsg_t_setup() -> @kernel.Env raise {
  @library.Lib::init()
  let dp = himsg_t_dp()
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  ignore(
    @library.Global::add_mind(
      "nat",
      himsg_t_ind_entry("nat", ["O", "S"], [
        Rel(1),
        Prod(himsg_t_na("n"), Rel(1), Rel(2)),
      ]),
    ),
  )
  ignore(
    @library.Global::add_mind(
      "bool",
      himsg_t_ind_entry("bool", ["true", "false"], [Rel(1), Rel(1)]),
    ),
  )
  himsg_t_push("nat", IndRef(himsg_t_ind("nat")))
  himsg_t_push("O", ConstructRef({ ind: himsg_t_ind("nat"), idx: 1, }))
  himsg_t_push("S", ConstructRef({ ind: himsg_t_ind("nat"), idx: 2, }))
  himsg_t_push("bool", IndRef(himsg_t_ind("bool")))
  himsg_t_push("true", ConstructRef({ ind: himsg_t_ind("bool"), idx: 1, }))
  himsg_t_push("false", ConstructRef({ ind: himsg_t_ind("bool"), idx: 2, }))
  @library.Global::env()
}

///|
fn himsg_t_print(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(e))
}

///|
/// The message of the error raised by interpreting [s] (with the expected
/// type [expected_type]), or ["no error"].
fn himsg_t_interp(
  expected_type? : @pretyping.TypingConstraint,
  s : String,
) -> String raise {
  let env = himsg_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  let c = @parsing.Procq::parse_string(
    @parsing.Procq::eoi_entry(@parsing.lconstr),
    s,
  )
  ignore(@interp.interp_constr(env, sigma, c, expected_type?)) catch {
    e => return himsg_t_print(e)
  }
  "no error"
}

///|
/// The message of the error raised by the kernel typing [c].
fn himsg_t_infer(c : @kernel.Constr) -> String raise {
  let env = himsg_t_setup()
  ignore(@kernel.infer(env, c)) catch {
    e => return himsg_t_print(e)
  }
  "no error"
}

///|
test "himsg: pretyping, a term of the wrong type" {
  inspect(
    himsg_t_interp(expected_type=OfType(himsg_t_nat()), "true"),
    content="The term \"true\" has type \"bool\" while it is expected to have type \"nat\".",
  )
}

///|
test "himsg: pretyping, an ill-typed application" {
  inspect(
    himsg_t_interp("S true"),
    content=(
      #|The term "true" has type "bool" while it is expected to have type "nat".
    ),
  )
}

///|
test "himsg: pretyping, applying a non-function" {
  inspect(
    himsg_t_interp("O O"),
    content=(
      #|Illegal application (Non-functional construction): 
      #|The expression "O" of type "nat" cannot be applied to the term
      #| "O" : "nat"
    ),
  )
}

///|
test "himsg: pretyping, errors in a non-empty context" {
  inspect(
    himsg_t_interp("fun x : nat => x x"),
    content=(
      #|Illegal application (Non-functional construction): 
      #|The expression "x" of type "nat" cannot be applied to the term
      #| "x" : "nat"
    ),
  )
  inspect(
    himsg_t_interp("fun (x : nat) (b : bool) => S b"),
    content=(
      #|In environment
      #|x : nat
      #|b : bool
      #|The term "b" has type "bool" while it is expected to have type "nat".
    ),
  )
}

///|
test "himsg: pretyping, an unsolvable placeholder" {
  inspect(
    himsg_t_interp("_"),
    content=(
      #|Could not find an instance for the following existential variables:
      #|?y : ?T
    ),
  )
  inspect(
    himsg_t_interp("fun x : nat => ?[y]"),
    content=(
      #|In environment:
      #|x : nat
      #|Could not find an instance for the following existential variables:
      #|?y : ?T
    ),
  )
}

///|
test "himsg: interpretation, an unknown reference" {
  inspect(
    himsg_t_interp("foo"),
    content="The reference foo was not found in the current environment.",
  )
}

///|
test "himsg: interpretation, an unknown reference with suggestions" {
  inspect(
    himsg_t_interp("fals"),
    content=(
      #|The reference fals was not found in the current environment. Did you mean
      #|false?
    ),
  )
}

///|
test "himsg: kernel, an ill-typed application" {
  inspect(
    himsg_t_infer(App(himsg_t_cstr("nat", 2), [himsg_t_cstr("bool", 1)])),
    content=(
      #|Illegal application: 
      #|The term "S" of type "forall _ : nat, nat"
      #|cannot be applied to the term
      #| "true" : "bool"
      #|This term has type "bool" which should be a subtype of 
      #|"nat".
    ),
  )
}

///|
test "himsg: kernel, a free de Bruijn index" {
  inspect(
    himsg_t_infer(Rel(1)),
    content=(
      #|Unbound reference: The reference 1 is free.
    ),
  )
}

///|
test "himsg: kernel, a non strictly positive inductive" {
  let _ = himsg_t_setup()
  // Inductive bad : Set := mk : (bad -> nat) -> bad.
  let entry = himsg_t_ind_entry("bad", ["mk"], [
    Prod(
      himsg_t_na("f"),
      Prod(Anonymous |> himsg_t_anon, Rel(1), himsg_t_nat()),
      Rel(2),
    ),
  ])
  let msg = try {
    ignore(@library.Global::add_mind("bad", entry))
    "no error"
  } catch {
    e => himsg_t_print(e)
  }
  inspect(
    msg,
    content=(
      #|Non strictly positive occurrence of "bad" in
      #| "forall _ : forall _ : bad, nat, bad".
    ),
  )
}

///|
fn himsg_t_anon(na : @kernel.Name) -> @kernel.BinderAnnot {
  { name: na, relevance: Relevant, }
}

///|
test "himsg: errors raised directly" {
  let env = himsg_t_setup()
  let sigma = @engine.EvarMap::from_env(env)
  inspect(
    himsg_t_print(@proofs.RefinerError(env, sigma, NoSuchHyp("H"))),
    content="No such hypothesis: H",
  )
  inspect(
    himsg_t_print(
      @interp.ModuleInternalizationError(
        NotAModule(@library.qualid_of_ident("M")),
      ),
    ),
    content="M is not a module.",
  )
  inspect(
    himsg_t_print(@library.GlobalizationError(@library.qualid_of_ident("x"))),
    content="The reference x was not found in the current environment.",
  )
  let parse_error = try {
    ignore(
      @parsing.Procq::parse_string(
        @parsing.Procq::eoi_entry(@parsing.lconstr),
        "S (",
      ),
    )
    "no error"
  } catch {
    e => himsg_t_print(e)
  }
  inspect(
    parse_error,
    content=(
      #|Syntax error: [term level 200] expected after '(' (in [term]).
    ),
  )
  inspect(himsg_t_print(@lib.Break), content="User interrupt.")
  // located errors are explained as the error they wrap
  inspect(
    himsg_t_print(
      @lib.LocatedError(
        @lib.Loc::make_loc(0, 3),
        @proofs.RefinerError(env, sigma, IntroNeedsProduct),
      ),
    ),
    content="Introduction tactics needs products.",
  )
}

///|
test "himsg: explainers" {
  let env = himsg_t_setup()
  inspect(
    @lib.string_of_ppcmds(
      @vernac.explain_module_error(LabelAlreadyDeclared("x")),
    ),
    content="The label x is already declared.",
  )
  inspect(
    @lib.string_of_ppcmds(
      @vernac.explain_inductive_error(env, SameNamesOverlap(["A", "B"])),
    ),
    content="The following names are used both as type names and constructor names: A, B.",
  )
  inspect(
    @lib.string_of_ppcmds(
      @vernac.explain_recursion_scheme_error(
        env,
        NotMutualInScheme(himsg_t_ind("nat"), himsg_t_ind("bool")),
      ),
    ),
    content="The inductive types nat and bool are not mutually defined.",
  )
  inspect(
    @lib.string_of_ppcmds(
      @vernac.explain_type_error(
        env,
        @engine.EvarMap::from_env(env),
        NotAType({ uj_val: himsg_t_cstr("nat", 1), uj_type: himsg_t_nat(), }),
      ),
    ),
    content=(
      #|The term "O" has type "nat" which should be Set, Prop or Type.
    ),
  )
}
