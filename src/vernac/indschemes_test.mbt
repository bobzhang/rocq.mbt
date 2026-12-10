// Tests of indschemes.mbt: the Scheme, Scheme Equality and Combined Scheme
// commands (parsed with the vernacular grammar and run as Vernacentries
// does: [vernac_scheme], [vernac_scheme_equality],
// [vernac_combined_scheme]), the generated names and types (compared with
// test-suite/output/SchemeNames.out), and the default schemes declared
// with each inductive type ("Boolean Equality Schemes", "Decidable
// Equality Schemes", "Rewriting Schemes", "Depth Scheme All"). The
// environments come from [cit_setup] (com_inductive_test.mbt) and
// [aidt_setup] (auto_ind_decl_test.mbt).

///|
/// Runs a Scheme / Scheme Equality / Combined Scheme / Scheme All command.
fn isct_run(s : String) -> Unit raise {
  match cit_parse(s).v.expr {
    VernacSynPure(VernacScheme(l)) =>
      @vernac.do_scheme(register=true, @library.Global::env(), l)
    VernacSynPure(VernacSchemeEquality(sch, id)) =>
      @vernac.do_scheme_equality(
        poly=@engine.PolyFlags::of_univ_poly(false),
        locmap=@tactics.Locmap::default(None),
        sch,
        id,
      )
    VernacSynPure(VernacCombinedScheme(lid, l)) => {
      let l = l.map(id => {
        match
          @library.Nametab::global(@library.qualid_of_ident(loc?=id.loc, id.v)) {
          ConstRef(c) => c
          _ =>
            @lib.user_err(
              loc?=id.loc,
              @lib.str(id.v) + @lib.str(" is not a constant."),
            )
        }
      })
      @vernac.do_combined_scheme(lid, l)
    }
    VernacSynPure(VernacSchemeAll(id, strpos)) =>
      @vernac.DeclareInd::do_scheme_all(id, strpos)
    _ => fail("\{s}: not a scheme command")
  }
}

///|
test "Scheme Induction/Minimality/Elimination/Case: names (SchemeNames.v)" {
  let _ = cit_setup("IsctNames")
  @library.set_bool_option_value(["Elimination", "Schemes"], false)
  cit_run("Inductive fooSet : Set := aS | bS.")
  cit_run("Inductive fooSet' : Set := aS' | bS'.")
  cit_run("Inductive fooProp : Prop := aP | bP.")
  cit_run("Inductive fooSProp : SProp := aSP | bSP.")
  let msgs = cit_msgs(() => {
    isct_run("Scheme Induction for fooSet Sort SProp.")
    isct_run("Scheme Induction for fooSet Sort Prop.")
    isct_run("Scheme Induction for fooSet Sort Set.")
    isct_run("Scheme Induction for fooSet Sort Type.")
  })
  inspect(
    msgs,
    content=(
      #|Info: fooSet_sind is defined
      #|Info: fooSet_sind is recursively defined
      #|Info: fooSet_ind is defined
      #|Info: fooSet_ind is recursively defined
      #|Info: fooSet_rec is defined
      #|Info: fooSet_rec is recursively defined
      #|Info: fooSet_rect is defined
      #|Info: fooSet_rect is recursively defined
    ),
  )
  inspect(
    cit_type("fooSet_sind"),
    content="forall P : fooSet -> SProp, P aS -> P bS -> forall f : fooSet, P f",
  )
  inspect(
    cit_type("fooSet_rec"),
    content="forall P : fooSet -> Set, P aS -> P bS -> forall f : fooSet, P f",
  )
  isct_run("Scheme Minimality for fooSet Sort Prop.")
  isct_run("Scheme Minimality for fooSet Sort Type.")
  inspect(
    cit_type("fooSet_ind_nodep"),
    content="forall P : Prop, P -> P -> fooSet -> P",
  )
  inspect(
    cit_type("fooSet_rect_nodep"),
    content="forall P : Type, P -> P -> fooSet -> P",
  )
  isct_run("Scheme Elimination for fooSet Sort SProp.")
  isct_run("Scheme Elimination for fooSet Sort Prop.")
  isct_run("Scheme Elimination for fooSet' Sort Set.")
  isct_run("Scheme Elimination for fooSet' Sort Type.")
  assert_true(cit_exists("fooSet_scase"))
  assert_true(cit_exists("fooSet_case"))
  assert_true(cit_exists("fooSet'_case"))
  assert_true(cit_exists("fooSet'_caset"))
  isct_run("Scheme Case for fooSet Sort Prop.")
  isct_run("Scheme Case for fooSet' Sort Type.")
  inspect(
    cit_type("fooSet_case_nodep"),
    content="forall P : Prop, P -> P -> fooSet -> P",
  )
  assert_true(cit_exists("fooSet'_caset_nodep"))
  // Prop: the dependent ones get _dep
  isct_run("Scheme Induction for fooProp Sort Prop.")
  isct_run("Scheme Minimality for fooProp Sort Prop.")
  isct_run("Scheme Elimination for fooProp Sort Prop.")
  isct_run("Scheme Case for fooProp Sort Prop.")
  inspect(
    cit_type("fooProp_ind_dep"),
    content="forall P : fooProp -> Prop, P aP -> P bP -> forall f : fooProp, P f",
  )
  inspect(
    cit_type("fooProp_ind"),
    content="forall P : Prop, P -> P -> fooProp -> P",
  )
  inspect(
    cit_type("fooProp_case_dep"),
    content="forall P : fooProp -> Prop, P aP -> P bP -> forall f : fooProp, P f",
  )
  inspect(
    cit_type("fooProp_case"),
    content="forall P : Prop, P -> P -> fooProp -> P",
  )
  // SProp
  isct_run("Scheme Induction for fooSProp Sort SProp.")
  isct_run("Scheme Minimality for fooSProp Sort SProp.")
  inspect(
    cit_type("fooSProp_sind"),
    content="forall P : fooSProp -> SProp, P aSP -> P bSP -> forall f : fooSProp, P f",
  )
  inspect(
    cit_type("fooSProp_sind_nodep"),
    content="forall P : SProp, P -> P -> fooSProp -> P",
  )
  // [Fail Scheme Induction for fooSProp Sort Prop.] (SchemeNames.out)
  inspect(
    cit_err(() => isct_run("Scheme Induction for fooSProp Sort Prop.")),
    content=(
      #|Incorrect elimination in the inductive type "fooSProp":
      #|the return type has sort "Prop" while it should be SProp.
      #|Elimination of an inductive object of sort SProp
      #|is not allowed on a predicate in sort "Prop"
      #|because strict proofs can be eliminated only to build strict proofs.
    ),
  )
}

///|
test "Scheme with explicit names, mutual schemes and their errors" {
  let _ = cit_setup("IsctMutual")
  @library.set_bool_option_value(["Elimination", "Schemes"], false)
  cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
  cit_run(
    "Inductive tree : Set := node : forest -> tree with forest : Set := leaf : forest | cons : tree -> forest -> forest.",
  )
  let msgs = cit_msgs(() => {
    isct_run(
      "Scheme tree_forest_rec := Induction for tree Sort Set with forest_tree_rec := Induction for forest Sort Set.",
    )
  })
  inspect(
    msgs,
    content=(
      #|Info: tree_forest_rec is defined
      #|Info: forest_tree_rec is defined
      #|Info: tree_forest_rec, forest_tree_rec are recursively defined
    ),
  )
  inspect(
    cit_type("tree_forest_rec"),
    content=(
      #|forall (P : tree -> Set) (P0 : forest -> Set),
      #|(forall f : forest, P0 f -> P (node f)) ->
      #|P0 leaf ->
      #|(forall t : tree, P t -> forall f : forest, P0 f -> P0 (cons t f)) ->
      #|forall t : tree, P t
    ),
  )
  // mutual schemes must be recursive
  inspect(
    cit_err(() => {
      isct_run(
        "Scheme a := Induction for tree Sort Set with b := Elimination for forest Sort Set.",
      )
    }),
    content="Mutually defined schemes should be recursive.",
  )
  // a single scheme with an explicit name
  let msgs = cit_msgs(() => {
    isct_run("Scheme my_nat_ind := Induction for nat Sort Prop.")
  })
  inspect(
    msgs,
    content=(
      #|Info: my_nat_ind is defined
      #|Info: my_nat_ind is recursively defined
    ),
  )
}

///|
test "Combined Scheme" {
  let _ = aidt_setup("IsctCombined")
  @library.set_bool_option_value(["Elimination", "Schemes"], false)
  cit_run(
    "Inductive even : nat -> Prop := even_O : even O | even_S : forall n, odd n -> even (S n) with odd : nat -> Prop := odd_S : forall n, even n -> odd (S n).",
  )
  isct_run(
    "Scheme even_ind' := Induction for even Sort Prop with odd_ind' := Induction for odd Sort Prop.",
  )
  let msgs = cit_msgs(() => {
    isct_run("Combined Scheme even_odd_ind from even_ind', odd_ind'.")
  })
  inspect(
    msgs,
    content=(
      #|Info: even_odd_ind is defined
      #|Info: even_odd_ind is recursively defined
    ),
  )
  inspect(
    cit_type("even_odd_ind"),
    content="forall (P : forall n : nat, even n -> Prop)\n  (P0 : forall n : nat, odd n -> Prop),\nP O even_O ->\n(forall (n : nat) (o : odd n), P0 n o -> P (S n) (even_S n o)) ->\n(forall (n : nat) (e : even n), P n e -> P0 (S n) (odd_S n e)) ->\nand (forall (n : nat) (e : even n), P n e)\n  (forall (n : nat) (o : odd n), P0 n o)",
  )
  // the type of a combined scheme must end with an inductive
  inspect(
    cit_err(() => isct_run("Combined Scheme bad from not.")),
    content="Combined Scheme: the type of not does not end with a quantification over an inductive type.",
  )
}

///|
test "Scheme Equality and Boolean Equality Schemes" {
  let p = aidt_setup("IsctEquality")
  ignore(p)
  cit_run("Inductive fooSet : Set := aS | bS.")
  let msgs = cit_msgs(() => isct_run("Scheme Equality for fooSet."))
  inspect(
    msgs,
    content=(
      #|Info: fooSet_beq is defined
      #|Info: internal_fooSet_dec_bl is defined
      #|Info: internal_fooSet_dec_lb is defined
      #|Info: fooSet_eq_dec is defined
    ),
  )
  inspect(cit_type("fooSet_beq"), content="fooSet -> fooSet -> bool")
  inspect(
    cit_type("fooSet_eq_dec"),
    content="forall x y : fooSet, sumbool (eq fooSet x y) (not (eq fooSet x y))",
  )
  assert_true(cit_exists("internal_fooSet_dec_bl"))
  assert_true(cit_exists("internal_fooSet_dec_lb"))
  // Scheme Equality on a proposition
  cit_run("Inductive fooProp : Prop := aP | bP.")
  inspect(
    cit_err(() => isct_run("Scheme Equality for fooProp.")),
    content="Cannot extract computational content from proposition \"fooProp\".",
  )
  // Scheme Boolean Equality on a type with a functional argument
  cit_run("Inductive fn_ : Set := mk : (bool -> bool) -> fn_.")
  inspect(
    cit_err(() => isct_run("Scheme Boolean Equality for fn_.")),
    content="Unable to decide equality of functional arguments.",
  )
  // the flag Boolean Equality Schemes declares the beq with the inductive
  @library.set_bool_option_value(["Boolean", "Equality", "Schemes"], true)
  let msgs = cit_msgs(() => cit_run("Inductive color : Set := red | green."))
  assert_true(msgs.contains("Info: color_beq is defined"))
  // ... and silently fails on functional arguments
  cit_run("Inductive fn2 : Set := mk2 : (bool -> bool) -> fn2.")
  assert_false(cit_exists("fn2_beq"))
  @library.set_bool_option_value(["Boolean", "Equality", "Schemes"], false)
  // the flag Decidable Equality Schemes
  @library.set_bool_option_value(["Decidable", "Equality", "Schemes"], true)
  cit_run("Inductive shade : Set := light | dark.")
  assert_true(cit_exists("shade_eq_dec"))
  @library.set_bool_option_value(["Decidable", "Equality", "Schemes"], false)
}

///|
test "Scheme Rewriting and Rewriting Schemes" {
  let _ = aidt_setup("IsctRewriting")
  cit_run(
    "Inductive myeq (A : Type) (x : A) : A -> Prop := myrefl : myeq A x x.",
  )
  let msgs = cit_msgs(() => isct_run("Scheme Rewriting for myeq."))
  inspect(
    msgs,
    content=(
      #|Info: myeq_sym is defined
      #|Info: myeq_rew is defined
      #|Info: myeq_rew_dep is defined
      #|Info: myeq_rew_fwd_dep is defined
      #|Info: myeq_rew_r is defined
      #|Info: myeq_sym_involutive is defined
      #|Info: myeq_rew_r_dep is defined
      #|Info: myeq_rew_fwd_r_dep is defined
    ),
  )
  // not an equality: nothing declared
  cit_run("Inductive nope : Set := np.")
  isct_run("Scheme Rewriting for nope.")
  assert_false(cit_exists("internal_nope_rew_r"))
}
