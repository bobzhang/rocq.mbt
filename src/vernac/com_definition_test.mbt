// Tests of com_definition.mbt (vernac/comDefinition.ml): [Definition]
// with and without a type, with binders, with [Eval], the interactive
// [Definition ... : T.] and [#[refine] Definition], and the errors of
// ill-typed definitions. The sentences are parsed with the vernacular
// grammar and the commands called as Vernacentries.vernac_definition does.
// The environment (nat, bool, the arrow notation) is built with the
// helpers of com_inductive_test.mbt ([cit_setup], [cit_run]); the other
// helpers of the four com_*_test.mbt files of DEF are defined here.

///|
fn cdeft_parse(s : String) -> @vernac.VernacControl raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
}

///|
/// Runs [f] and returns the messages it printed, one per line.
fn cdeft_msgs(f : () -> Unit raise) -> String raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, _, _, pp) =>
        msgs.push(lvl.prefix() + @lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  errdefer @lib.Feedback::del_feeder(id)
  f()
  @lib.Feedback::del_feeder(id)
  msgs.join("\n")
}

///|
/// The error raised by [f], printed.
fn cdeft_err(f : () -> Unit raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  } noraise {
    _ => "no error"
  }
}

///|
fn cdeft_global(s : String) -> @kernel.GlobRef raise {
  @library.Nametab::global(@library.qualid_of_string(s))
}

///|
fn cdeft_exists(s : String) -> Bool {
  try cdeft_global(s) catch {
    _ => false
  } noraise {
    _ => true
  }
}

///|
/// The type of the global [s], printed.
fn cdeft_type(s : String) -> String raise {
  let env = @library.Global::env()
  let (t, _) = @kernel.type_of_global_in_context(env, cdeft_global(s))
  @lib.string_of_ppcmds(
    @printing.pr_ltype_env(env, @engine.EvarMap::from_env(env), t),
  )
}

///|
fn cdeft_ind(s : String) -> @kernel.Inductive raise {
  guard cdeft_global(s) is IndRef(ind) else { fail("\{s}: not an inductive") }
  ind
}

///|
fn cdeft_poly(b : Bool) -> @engine.PolyFlags {
  @engine.PolyFlags::of_univ_poly(b)
}

///|
/// The environment of the tests: nat and bool.
fn cdeft_setup(name : String) -> Unit raise {
  let _ = cit_setup(name)
  cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
  cit_run("Inductive bool : Set := true : bool | false : bool.")
}

///|
fn cdeft_name(lid : @lib.CAst[@kernel.Name]) -> String raise {
  match lid.v {
    Name(id) => id
    Anonymous => fail("anonymous definition")
  }
}

///|
/// [Definition] with a body, as [Vernacentries.vernac_definition].
fn cdeft_def(s : String, poly~ : Bool = false) -> Unit raise {
  guard cdeft_parse(s).v.expr
    is VernacSynPure(
      VernacDefinition((_, kind), (lid, udecl), DefineBody(bl, red, c, typ)),
    ) else {
    fail("\{s}: not a definition with a body")
  }
  let red_option = match red {
    None => None
    Some(r) => {
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      Some(@tactics.interp_redexp_no_ltac(env, sigma, r).1)
    }
  }
  @vernac.do_definition(
    loc?=lid.loc,
    name=cdeft_name(lid),
    sealed_=false,
    poly=cdeft_poly(poly),
    kind~,
    udecl,
    bl,
    red_option,
    c,
    typ,
  )
}

///|
/// [Definition ... : T.], as [Vernacentries.vernac_definition_interactive].
fn cdeft_start(s : String) -> @vernac.DeclareProof raise {
  guard cdeft_parse(s).v.expr
    is VernacSynPure(
      VernacDefinition((_, kind), (lid, udecl), ProveBody(bl, t)),
    ) else {
    fail("\{s}: not an interactive definition")
  }
  @vernac.do_definition_interactive(
    loc?=lid.loc,
    program_mode=false,
    name=cdeft_name(lid),
    scope=Global(ImportDefaultBehavior),
    poly=cdeft_poly(false),
    typing_flags=None,
    kind=IsDefinition(kind),
    udecl,
    bl,
    t,
  )
}

///|
/// [#[refine] Definition ...], as [Vernacentries.vernac_definition_refine].
fn cdeft_refine(s : String) -> @vernac.DeclareProof raise {
  guard cdeft_parse(s).v.expr
    is VernacSynPure(
      VernacDefinition((_, kind), (lid, udecl), DefineBody(bl, None, c, typ)),
    ) else {
    fail("\{s}: not a definition with a body")
  }
  @vernac.do_definition_refine(
    loc?=lid.loc,
    name=cdeft_name(lid),
    scope=Global(ImportDefaultBehavior),
    poly=cdeft_poly(false),
    typing_flags=None,
    kind=IsDefinition(kind),
    udecl,
    bl,
    c,
    typ,
  )
}

///|
/// The body of the constant [s], printed.
fn cdeft_body(s : String) -> String raise {
  guard cdeft_global(s) is ConstRef(kn) else { fail("\{s}: not a constant") }
  let cb = @library.Global::lookup_constant(kn)
  guard cb.const_body is Def(c) else { fail("\{s}: no body") }
  let env = @library.Global::env()
  @lib.string_of_ppcmds(
    @printing.pr_lconstr_env(env, @engine.EvarMap::from_env(env), c),
  )
}

///|
fn cdeft_is_opaque(s : String) -> Bool raise {
  guard cdeft_global(s) is ConstRef(kn) else { fail("\{s}: not a constant") }
  @library.Global::lookup_constant(kn).const_body is OpaqueDef(_)
}

///|
test "Definition with a type, without a type, with binders" {
  cdeft_setup("CdeftBasic")
  let msgs = cdeft_msgs(() => cdeft_def("Definition one : nat := S O."))
  inspect(
    msgs,
    content=(
      #|Info: one is defined
    ),
  )
  inspect(cdeft_type("one"), content="nat")
  inspect(cdeft_body("one"), content="S O")
  // without a type, the type is inferred
  cdeft_def("Definition two := S one.")
  inspect(cdeft_type("two"), content="nat")
  inspect(cdeft_body("two"), content="S one")
  // binders are abstracted in the body and the type
  cdeft_def(
    "Definition pred (n : nat) : nat := match n with O => O | S m => m end.",
  )
  inspect(cdeft_type("pred"), content="nat -> nat")
  inspect(
    cdeft_body("pred"),
    content=(
      #|fun n : nat => match n with
      #|               | O => O
      #|               | S m => m
      #|               end
    ),
  )
  cdeft_def("Definition k (A B : Type) (a : A) (_ : B) := a.")
  inspect(cdeft_type("k"), content="forall A B : Type, A -> B -> A")
  // a let binder
  cdeft_def("Definition l (n : nat) (m := S n) : nat := m.")
  inspect(
    cdeft_type("l"),
    content=(
      #|forall n : nat, let m := S n in nat
    ),
  )
  inspect(cdeft_body("l"), content="fun n : nat => let m := S n in m")
}

///|
test "Definition with implicit binders and with Eval" {
  cdeft_setup("CdeftImplicits")
  cdeft_def("Definition id {A : Type} (a : A) : A := a.")
  inspect(cdeft_type("id"), content="forall A : Type, A -> A")
  let imps = @interp.implicits_of_global(cdeft_global("id"))
  inspect(imps.length() > 0, content="true")
  // the body is reduced, then the binders are abstracted
  cdeft_def("Definition two := Eval compute in id (S (S O)).")
  inspect(cdeft_body("two"), content="S (S O)")
  // reduction under the binders of the definition
  cdeft_def("Definition f (n : nat) := Eval compute in id (S n).")
  inspect(cdeft_body("f"), content="fun n : nat => S n")
  // implicit binders in the term without the type
  let msgs = cdeft_msgs(() => {
    cdeft_def("Definition g : forall A : Type, A -> A := fun {A} (a : A) => a.")
  })
  inspect(
    msgs,
    content=(
      #|Warning: Implicit arguments declaration relies on type. Discarding incompatible
      #|declaration in term. [implicits-in-term,implicits,default]
      #|Info: g is defined
    ),
  )
}

///|
test "Definition errors" {
  cdeft_setup("CdeftErrors")
  inspect(
    cdeft_err(() => cdeft_def("Definition x : nat := true.")),
    content=(
      #|The term "true" has type "bool" while it is expected to have type "nat".
    ),
  )
  inspect(
    cdeft_err(() => cdeft_def("Definition y := S true.")),
    content=(
      #|The term "true" has type "bool" while it is expected to have type "nat".
    ),
  )
  inspect(
    cdeft_err(() => cdeft_def("Definition z := fun x => x.")),
    content=(
      #|The following term contains unresolved implicit arguments:
      #|  (fun x : ?T => x)
      #|More precisely: 
      #|- ?T: Cannot infer the type of x.
    ),
  )
  inspect(
    cdeft_err(() => cdeft_def("Definition w := unbound_name.")),
    content=(
      #|The reference unbound_name was not found in the current environment.
    ),
  )
  cdeft_def("Definition a := O.")
  inspect(
    cdeft_err(() => cdeft_def("Definition a := O.")),
    content=(
      #|a already exists.
    ),
  )
}

///|
test "Definition ... : T. opens a proof" {
  cdeft_setup("CdeftInteractive")
  let lemma = cdeft_start("Definition three : nat.")
  inspect(@vernac.DeclareProof::get_name(lemma), content="three")
  inspect(@vernac.DeclareProof::get_open_goals(lemma), content="1")
  let env = @library.Global::env()
  let lemma = @vernac.DeclareProof::by(
      env,
      @tactics.exact_no_check(
        cdeft_construct("nat", 2, [cdeft_construct("nat", 1, [])]),
      ),
      lemma,
    ).0
  inspect(@vernac.DeclareProof::get_open_goals(lemma), content="0")
  let msgs = cdeft_msgs(() => {
    let _ = @vernac.DeclareProof::save_regular(
      proof=lemma,
      opaque_=Transparent,
      idopt=None,
    )
  })
  inspect(
    msgs,
    content=(
      #|Info: three is defined
    ),
  )
  inspect(cdeft_body("three"), content="S O")
  // with binders, the goal is under the binders
  let lemma = cdeft_start("Definition idn (n : nat) : nat.")
  let lemma = @vernac.DeclareProof::by(
      @library.Global::env(),
      @tactics.tcl_then(@tactics.intros(), @tactics.assumption()),
      lemma,
    ).0
  let _ = @vernac.DeclareProof::save_regular(
    proof=lemma,
    opaque_=Opaque,
    idopt=None,
  )
  inspect(
    cdeft_type("idn"),
    content=(
      #|nat -> nat
    ),
  )
  inspect(cdeft_is_opaque("idn"), content="true")
}

///|
/// The constructor [idx] of the inductive [ind] applied to [args].
fn cdeft_construct(
  ind : String,
  idx : Int32,
  args : Array[@kernel.Constr],
) -> @kernel.Constr raise {
  @kernel.mk_app(
    Construct({ ind: cdeft_ind(ind), idx, }, @kernel.empty_instance),
    args,
  )
}

///|
test "#[refine] Definition: the holes become goals" {
  cdeft_setup("CdeftRefine")
  let lemma = cdeft_refine("Definition four : nat := S _.")
  inspect(@vernac.DeclareProof::get_open_goals(lemma), content="1")
  let lemma = @vernac.DeclareProof::by(
      @library.Global::env(),
      @tactics.exact_no_check(cdeft_construct("nat", 1, [])),
      lemma,
    ).0
  inspect(@vernac.DeclareProof::get_open_goals(lemma), content="0")
  let _ = @vernac.DeclareProof::save_regular(
    proof=lemma,
    opaque_=Transparent,
    idopt=None,
  )
  inspect(cdeft_body("four"), content="S O")
  // a complete term leaves no goal
  let lemma = cdeft_refine("Definition five : nat := S O.")
  inspect(@vernac.DeclareProof::get_open_goals(lemma), content="0")
}
