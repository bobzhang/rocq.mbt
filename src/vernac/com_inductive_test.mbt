// Tests of com_inductive.mbt / com_inductive_part2.mbt and declare_ind.mbt:
// Inductive/CoInductive/Variant declarations parsed with the vernacular
// grammar and declared through ComInductive.do_mutual_inductive (as
// Vernacentries.vernac_inductive does for inductives without records),
// their default schemes, and the errors of ill-formed declarations
// (compared with test-suite/output/*.out).
//
// [cit_setup name] starts the compilation unit [name] and declares the
// arrow notation of Corelib's Init/Notations.v:
//   Reserved Notation "x -> y" (at level 99, right associativity,
//     y at level 200).
//   Notation "A -> B" := (forall (_ : A), B).
// after [Global.set_indices_matter false], as Coqinit does by default.
// (Upstream, the notation lives in [type_scope]; here it is a lonely
// notation, which prints the same: the scope table survives
// [Summary.init_summaries] (Notation.init_scope_map only resets the
// default scope) while the uninterpretation table does not, so a scoped
// notation could not be declared again by the next test.)

///|
fn cit_parse(s : String) -> @vernac.VernacControl raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
}

///|
/// Declares the arrow notation as Corelib's Init/Notations.v does.
fn cit_arrow_notation() -> Unit raise {
  guard cit_parse(
      "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
    ).v.expr
    is VernacSynterp(VernacReservedNotation(infix, d)) else {
    fail("Reserved Notation")
  }
  @vernac.add_reserved_notation(local_=false, infix~, d)
  guard cit_parse("Notation \"A -> B\" := (forall (_ : A), B).").v.expr
    is VernacSynterp(VernacNotation(infix, decl)) else {
    fail("Notation")
  }
  let d = @vernac.add_notation_syntax(local_=false, infix~, None, decl)
  @vernac.add_notation_interpretation(local_=false, @library.Global::env(), d)
}

///|
fn cit_setup(name : String) -> @kernel.DirPath raise {
  let dp = asm_t_fresh(name)
  @library.Global::set_indices_matter(false)
  cit_arrow_notation()
  dp
}

///|
/// Interprets an [Inductive]/[CoInductive]/[Variant] command with
/// constructors as [Vernacentries.vernac_inductive] does (monomorphic, no
/// template attribute, non-uniform parameters).
fn cit_run(
  s : String,
  poly~ : Bool = false,
  template? : Bool,
  uniform~ : @vernac.UniformInductiveFlag = NonUniformParameters,
  schemes~ : @vernac.DeclareSchemes = DefaultSchemes,
) -> Unit raise {
  guard cit_parse(s).v.expr is VernacSynPure(VernacInductive(kind, l)) else {
    fail("\{s}: not an inductive")
  }
  let finite : @kernel.RecursivityKind = match kind {
    Inductive_kw => Finite
    CoInductive => CoFinite
    Variant => BiFinite
    _ => fail("\{s}: record")
  }
  let mut udecl = None
  let indl = l.map(x => {
    let (((_, (lid, univs)), params, arity, body), ntns) = x
    if udecl is None {
      udecl = univs
    }
    guard body is Constructors(lc) else { fail("\{s}: record") }
    ((lid, params, arity, lc), ntns)
  })
  let flags : @vernac.ComInductiveFlags = {
    poly: @engine.PolyFlags::of_univ_poly(poly),
    template,
    finite,
    mode: None,
    schemes,
  }
  @vernac.do_mutual_inductive(flags~, udecl, indl, private_ind=false, uniform~)
}

///|
/// Runs [f] and returns the messages it printed, one per line.
fn cit_msgs(f : () -> Unit raise) -> String raise {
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
fn cit_err(f : () -> Unit raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  } noraise {
    _ => "no error"
  }
}

///|
fn cit_global(s : String) -> @kernel.GlobRef raise {
  @library.Nametab::global(@library.qualid_of_string(s))
}

///|
fn cit_exists(s : String) -> Bool {
  try cit_global(s) catch {
    _ => false
  } noraise {
    _ => true
  }
}

///|
/// The type of the global [s], printed as [About]/[Check] do.
fn cit_type(s : String) -> String raise {
  let env = @library.Global::env()
  let (t, _) = @kernel.type_of_global_in_context(env, cit_global(s))
  @lib.string_of_ppcmds(
    @printing.pr_ltype_env(env, @engine.EvarMap::from_env(env), t),
  )
}

///|
fn cit_ind(s : String) -> @kernel.Inductive raise {
  guard cit_global(s) is IndRef(ind) else { fail("\{s}: not an inductive") }
  ind
}

///|
test "Inductive nat: declaration, constructors and default schemes" {
  let _ = cit_setup("CitNat")
  let msgs = cit_msgs(() => {
    cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
  })
  inspect(
    msgs,
    content=(
      #|Info: nat is defined
      #|Info: nat_rect is defined
      #|Info: nat_ind is defined
      #|Info: nat_rec is defined
      #|Info: nat_sind is defined
    ),
  )
  inspect(cit_type("nat"), content="Set")
  inspect(cit_type("O"), content="nat")
  inspect(cit_type("S"), content="nat -> nat")
  inspect(
    cit_type("nat_ind"),
    content=(
      #|forall P : nat -> Prop,
      #|P O -> (forall n : nat, P n -> P (S n)) -> forall n : nat, P n
    ),
  )
  inspect(
    cit_type("nat_rec"),
    content=(
      #|forall P : nat -> Set,
      #|P O -> (forall n : nat, P n -> P (S n)) -> forall n : nat, P n
    ),
  )
  inspect(
    cit_type("nat_sind"),
    content=(
      #|forall P : nat -> SProp,
      #|P O -> (forall n : nat, P n -> P (S n)) -> forall n : nat, P n
    ),
  )
  // the schemes are registered for the tactics
  let nat = cit_ind("nat")
  assert_true(
    @tactics.lookup_scheme(
      @tactics.elim_scheme(dep=true, to_kind=@engine.quality_or_set_prop),
      nat,
    )
    is Some(_),
  )
  // nat is recursive, finite
  let (mib, _) = @library.Global::lookup_inductive(nat)
  assert_true(mib.mind_finite is Finite)
}

///|
test "Inductive list with a parameter and implicit-free constructors" {
  let _ = cit_setup("CitList")
  cit_run(
    "Inductive list (A : Type) : Type := nil : list A | cons : A -> list A -> list A.",
  )
  inspect(cit_type("nil"), content="forall A : Type, list A")
  inspect(cit_type("cons"), content="forall A : Type, A -> list A -> list A")
  inspect(
    cit_type("list_ind"),
    content="forall (A : Type) (P : list A -> Prop),\nP (nil A) ->\n(forall (a : A) (l : list A), P l -> P (cons A a l)) ->\nforall l : list A, P l",
  )
  let (mib, _) = @library.Global::lookup_inductive(cit_ind("list"))
  inspect(mib.mind_nparams, content="1")
  // list is template polymorphic (auto template, as upstream)
  assert_true(mib.mind_template is Some(_))
}

///|
test "Mutual inductives: even/odd and their schemes" {
  let _ = cit_setup("CitMutual")
  cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
  let msgs = cit_msgs(() => {
    cit_run(
      "Inductive even : nat -> Prop := even_O : even O | even_S : forall n, odd n -> even (S n) with odd : nat -> Prop := odd_S : forall n, even n -> odd (S n).",
    )
  })
  inspect(
    msgs,
    content=(
      #|Info: even, odd are defined
      #|Info: even_ind is defined
      #|Info: even_sind is defined
      #|Info: odd_ind is defined
      #|Info: odd_sind is defined
    ),
  )
  inspect(cit_type("odd_S"), content="forall n : nat, even n -> odd (S n)")
  inspect(
    cit_type("even_ind"),
    content="forall P : nat -> Prop,\nP O -> (forall n : nat, odd n -> P (S n)) -> forall n : nat, even n -> P n",
  )
  let even = cit_ind("even")
  let odd = cit_ind("odd")
  assert_eq(even.mind, odd.mind)
  inspect(odd.idx, content="1")
}

///|
test "Prop inductives: eq, and, False" {
  let _ = cit_setup("CitProp")
  let msgs = cit_msgs(() => {
    cit_run(
      "Inductive eq (A : Type) (x : A) : A -> Prop := eq_refl : eq A x x.",
    )
  })
  inspect(
    msgs,
    content=(
      #|Info: eq is defined
      #|Info: eq_rect is defined
      #|Info: eq_ind is defined
      #|Info: eq_rec is defined
      #|Info: eq_sind is defined
    ),
  )
  inspect(
    cit_type("eq_ind"),
    content=(
      #|forall (A : Type) (x : A) (P : A -> Prop),
      #|P x -> forall a : A, eq A x a -> P a
    ),
  )
  let msgs = cit_msgs(() => {
    cit_run(
      "Inductive or (A B : Prop) : Prop := or_introl : A -> or A B | or_intror : B -> or A B.",
    )
  })
  // or does not eliminate into Type/Set: only _ind and _sind
  inspect(
    msgs,
    content=(
      #|Info: or is defined
      #|Info: or_ind is defined
      #|Info: or_sind is defined
    ),
  )
  let msgs = cit_msgs(() => cit_run("Inductive False : Prop := ."))
  inspect(
    msgs,
    content=(
      #|Info: False is defined
      #|Info: False_rect is defined
      #|Info: False_ind is defined
      #|Info: False_rec is defined
      #|Info: False_sind is defined
    ),
  )
  // an inductive without explicit arity with at most one constructor is
  // lowered to Prop
  cit_run("Inductive unit_like := tt_like.")
  inspect(cit_type("unit_like"), content="Prop")
  let (_, mip) = @library.Global::lookup_inductive(cit_ind("unit_like"))
  assert_true(mip.mind_sort is Prop)
  // ... but the dependent elimination is kept (PropButDepElim)
  assert_true(@tactics.is_prop_but_default_dependent_elim(cit_ind("unit_like")))
}

///|
test "CoInductive and Variant" {
  let _ = cit_setup("CitCoind")
  cit_run("Inductive bool : Set := true | false.")
  // no elimination schemes for coinductive types
  let msgs = cit_msgs(() => {
    cit_run("CoInductive stream : Set := Cons : bool -> stream -> stream.")
  })
  inspect(
    msgs,
    content=(
      #|Info: stream is defined
    ),
  )
  let (mib, _) = @library.Global::lookup_inductive(cit_ind("stream"))
  assert_true(mib.mind_finite is CoFinite)
  // no elimination schemes for variants unless Nonrecursive Elimination
  // Schemes is set
  let msgs = cit_msgs(() => cit_run("Variant two : Set := A | B."))
  inspect(
    msgs,
    content=(
      #|Info: two is defined
    ),
  )
  @library.set_bool_option_value(
    ["Nonrecursive", "Elimination", "Schemes"],
    true,
  )
  let msgs = cit_msgs(() => cit_run("Variant three : Set := C | D | E."))
  inspect(
    msgs,
    content=(
      #|Info: three is defined
      #|Info: three_rect is defined
      #|Info: three_ind is defined
      #|Info: three_rec is defined
      #|Info: three_sind is defined
    ),
  )
  @library.set_bool_option_value(
    ["Nonrecursive", "Elimination", "Schemes"],
    false,
  )
  // a recursive variant is rejected
  inspect(
    cit_err(() => cit_run("Variant bad : Set := X : bad -> bad.")),
    content=(
      #|Types declared with the keyword Variant cannot be recursive. Recursive types
      #|are defined with the Inductive and CoInductive command.
    ),
  )
  // #[schemes=none] (DeclareInd.schemes_attr)
  let msgs = cit_msgs(() => {
    cit_run("Inductive nosch : Set := ns : nosch -> nosch.", schemes=NoSchemes)
  })
  inspect(
    msgs,
    content=(
      #|Info: nosch is defined
    ),
  )
  assert_false(cit_exists("nosch_ind"))
}

///|
test "Unset Elimination Schemes and Case Analysis Schemes" {
  let _ = cit_setup("CitFlags")
  @library.set_bool_option_value(["Elimination", "Schemes"], false)
  let msgs = cit_msgs(() => cit_run("Inductive bool : Set := true | false."))
  inspect(
    msgs,
    content=(
      #|Info: bool is defined
    ),
  )
  @library.set_bool_option_value(["Case", "Analysis", "Schemes"], true)
  let msgs = cit_msgs(() => cit_run("Inductive nat : Set := O | S (n : nat)."))
  inspect(
    msgs,
    content=(
      #|Info: nat is defined
      #|Info: nat_case is defined
    ),
  )
  inspect(
    cit_type("nat_case"),
    content=(
      #|forall P : nat -> Type,
      #|P O -> (forall n : nat, P (S n)) -> forall n : nat, P n
    ),
  )
  @library.set_bool_option_value(["Case", "Analysis", "Schemes"], false)
  @library.set_bool_option_value(["Elimination", "Schemes"], true)
}

///|
test "errors of ill-formed inductives" {
  let _ = cit_setup("CitErrors")
  cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
  // same names
  inspect(
    cit_err(() => cit_run("Inductive A : Set := a with A : Set := b.")),
    content="The name A is used more than once.",
  )
  inspect(
    cit_err(() => cit_run("Inductive A : Set := a | a.")),
    content="The constructor name a is used more than once.",
  )
  inspect(
    cit_err(() => cit_run("Inductive A : Set := A | B.")),
    content="The following names are used both as type names and constructor names: A.",
  )
  // a constructor whose conclusion is not the inductive
  inspect(
    cit_err(() => cit_run("Inductive A : Set := a : nat.")),
    content=(
      #|In environment
      #|A : Set
      #|Unable to unify "nat" with "A".
    ),
  )
  // non strictly positive occurrence
  inspect(
    cit_err(() => cit_run("Inductive T : Set := t : (T -> nat) -> T.")),
    content="Non strictly positive occurrence of \"T\" in \"(T -> nat) -> T\".",
  )
  // Inductive.v: a non-uniform recursive argument (upstream with
  // [list' (A*A)])
  inspect(
    cit_err(() => {
      cit_run(
        "Inductive list' (A:Set) : Set := nil' : list' A | cons' : A -> list' A -> list' (list' A).",
      )
    }),
    content="In environment\nlist' : Set -> Set\nA : Set\na : A\nl : list' A\nUnable to unify \"list' (list' A)\" with \"list' A\".",
  )
  // not an arity
  inspect(
    cit_err(() => cit_run("Inductive A : nat := a.")),
    content="Not an arity",
  )
  // Inductive.v (DiffParams)
  inspect(
    cit_err(() => {
      cit_run(
        "Inductive B: Type := | F: A -> B with A (x : nat) : Type := mkA.",
      )
    }),
    content="Parameters should be syntactically the same for each inductive type.\nType \"B\" has no parameters\nbut type \"A\" has parameters \"(x : nat)\".",
  )
  // parameters must be named
  inspect(
    cit_err(() => cit_run("Inductive A (_ : nat) : Set := a.")),
    content="Parameters must be named.",
  )
  // template and universe polymorphism
  inspect(
    cit_err(() => {
      cit_run(
        "Inductive box (A : Type) : Type := Box : A -> box A.",
        poly=true,
        template=true,
      )
    }),
    content="Template-polymorphism and universe polymorphism are not compatible.",
  )
  inspect(
    cit_err(() => {
      cit_run(
        "Inductive tm (A : Type) : Type := tm1 : A -> tm A with tm' (A : Type) : Type := tm2 : A -> tm' A.",
        template=true,
      )
    }),
    content="Template-polymorphism not allowed with mutual inductives.",
  )
  // already declared
  inspect(
    cit_err(() => cit_run("Inductive nat : Set := Z.")),
    content="nat already exists.",
  )
  // nothing was declared by the failed commands
  assert_false(cit_exists("A"))
  assert_false(cit_exists("T"))
}

///|
test "uniform parameters and notations" {
  let _ = cit_setup("CitUniform")
  cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
  // Inductive vec (A : Type) | : nat -> Type: A is uniform
  cit_run(
    "Inductive vec (A : Type) : nat -> Type := vnil : vec O | vcons : forall n, A -> vec n -> vec (S n).",
    uniform=UniformParameters,
  )
  inspect(cit_type("vnil"), content="forall A : Type, vec A O")
  inspect(
    cit_type("vcons"),
    content="forall (A : Type) (n : nat), A -> vec A n -> vec A (S n)",
  )
  // explicit | separator: A is uniform, B is not
  cit_run(
    "Inductive tree2 (A : Type) | (B : Type) : Type := leaf2 : A -> tree2 B | node2 : B -> tree2 B -> tree2 B.",
  )
  inspect(
    cit_type("node2"),
    content=(
      #|forall A B : Type, B -> tree2 A B -> tree2 A B
    ),
  )
  // a where-notation is available while interpreting the constructors
  // (the grammar is global to the test binary: restore it afterwards)
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  guard cit_parse(
      "Reserved Notation \"x ** y\" (at level 40, left associativity).",
    ).v.expr
    is VernacSynterp(VernacReservedNotation(infix, d)) else {
    fail("Reserved Notation")
  }
  @vernac.add_reserved_notation(local_=false, infix~, d)
  cit_run(
    "Inductive myprod A B := mypair : A -> B -> A ** B where \"A ** B\" := (myprod A B) (only parsing).",
  )
  inspect(cit_type("mypair"), content="forall A B : Type, A -> B -> myprod A B")
}

///|
test "make_cases" {
  let _ = cit_setup("CitCases")
  cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
  cit_run(
    "Inductive list (A : Type) : Type := nil : list A | cons (a : A) (l : list A) : list A.",
  )
  let cases = (ind : @kernel.Inductive) => {
    @vernac.make_cases(ind)
    .to_array()
    .map(l => l.to_array().join(" "))
    .join(" | ")
  }
  inspect(cases(cit_ind("nat")), content="O | S x")
  inspect(cases(cit_ind("list")), content="nil | cons a l")
}
