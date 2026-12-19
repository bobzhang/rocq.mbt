// End-to-end tests of equality.mbt / equality_part2.mbt / equality_part3.mbt
// (tactics/equality.ml): rewrite (-> and <-, in the goal and in a
// hypothesis, with a lemma needing instantiation), the eliminator chosen
// for rewriting, discriminate, injection, subst, replace, and the error
// messages. The environment is the shared [tt_setup()] of
// tactics_env_test.mbt, extended (once) with:
//   Definition eqt_eq_ind_r (A : Type@{u}) (x : A) (P : A -> Prop) (H : P x)
//     (y : A) (H0 : eq A y x) : P y := eq_ind A x P H y (eq_sym A y x H0).
//   Axiom eqt_plus_n_O : forall n : nat, eq nat n (plus n O).
//   Inductive eqt_sigT (A : Type@{u}) (P : A -> Type@{u}) : Type@{u} :=
//     eqt_existT : forall x : A, P x -> eqt_sigT A P.
//   with its dependent eliminator eqt_sigT_rect and projections eqt_projT1,
//   eqt_projT2 (defined with eqt_sigT_rect).
// [core.eq.ind_r] and [core.sigT.*] are registered
// when no other test registered them first; the expected outputs use the
// names actually registered.

///|
let eqt_ready : Ref[Bool] = Ref(false)

///|
fn eqt_setup() -> @kernel.Env raise {
  ignore(tt_setup())
  if !eqt_ready.val {
    let prop = @kernel.mk_prop
    // eqt_eq_ind_r: A x P H y H0 (Rel 6 .. Rel 1)
    let body = @kernel.mk_app(tt_c("eq_ind"), [
      Rel(6),
      Rel(5),
      Rel(4),
      Rel(3),
      Rel(2),
      @kernel.mk_app(tt_c("eq_sym"), [Rel(6), Rel(2), Rel(5), Rel(1)]),
    ])
    let lam : @kernel.Constr = Lambda(
      tt_na("A"),
      tt_type_u(),
      Lambda(
        tt_na("x"),
        Rel(1),
        Lambda(
          tt_na("P"),
          Prod(tt_anon(), Rel(2), prop),
          Lambda(
            tt_na("H"),
            App(Rel(1), [Rel(2)]),
            Lambda(
              tt_na("y"),
              Rel(4),
              Lambda(
                tt_na("H0"),
                @kernel.mk_app(tt_c("eq"), [Rel(5), Rel(1), Rel(4)]),
                body,
              ),
            ),
          ),
        ),
      ),
    )
    let kn = tt_add_def("eqt_eq_ind_r", lam)
    if @library.lib_ref_opt("core.eq.ind_r") is None {
      @library.register_ref(Local, "core.eq.ind_r", ConstRef(kn))
    }
    // eqt_plus_n_O
    let ax = @library.Global::add_constant(
      "eqt_plus_n_O",
      ParameterEntry({
        parameter_entry_secctx: None,
        parameter_entry_type: Prod(
          tt_na("n"),
          tt_nat(),
          tt_eq_nat(Rel(1), tt_app(tt_c("plus"), [Rel(1), tt_c("O")])),
        ),
        parameter_entry_universes: Monomorphic_entry,
        parameter_entry_inline_code: None,
      }),
    )
    tt_push("eqt_plus_n_O", ConstRef(ax))
    // eqt_sigT
    let sigt = tt_add_ind(
      "eqt_sigT",
      [
        LocalAssum(tt_na("A"), tt_type_u()),
        LocalAssum(tt_na("P"), Prod(tt_anon(), Rel(1), tt_type_u())),
      ],
      tt_type_u(),
      ["eqt_existT"],
      [
        Prod(
          tt_na("x"),
          Rel(2),
          Prod(tt_anon(), App(Rel(2), [Rel(1)]), App(Rel(5), [Rel(4), Rel(3)])),
        ),
      ],
    )
    @tactics.define_individual_scheme(
      poly=tt_mono,
      @tactics.elim_scheme(dep=true, to_kind=@engine.quality_or_set_qtype),
      Some("eqt_sigT_rect"),
      sigt,
    )
    // eqt_projT1 A P p := match p with eqt_existT _ _ x _ => x end
    ignore(tt_add_def("eqt_projT1", eqt_sigt_proj(sigt, Rel(4), Rel(2))))
    // eqt_projT2 A P p :=
    //   match p return P (eqt_projT1 A P p) with eqt_existT _ _ _ h => h end
    let proj2 = eqt_sigt_proj(
      sigt,
      App(Rel(3), [App(tt_c("eqt_projT1"), [Rel(4), Rel(3), Rel(1)])]),
      Rel(1),
    )
    ignore(tt_add_def("eqt_projT2", proj2))
    if @library.lib_ref_opt("core.sigT.type") is None {
      @library.register_ref(Local, "core.sigT.type", IndRef(sigt))
      @library.register_ref(
        Local,
        "core.sigT.intro",
        ConstructRef({ ind: sigt, idx: 1, }),
      )
      @library.register_ref(Local, "core.sigT.rect", tt_ref("eqt_sigT_rect"))
      @library.register_ref(Local, "core.sigT.proj1", tt_ref("eqt_projT1"))
      @library.register_ref(Local, "core.sigT.proj2", tt_ref("eqt_projT2"))
    }
    eqt_ready.val = true
  }
  @library.Global::env()
}

///|
/// [fun (A : Type@{u}) (P : A -> Type@{u}) (p : eqt_sigT A P) =>
///    match p return ret with eqt_existT _ _ x h => branch end]
/// ([ret] under A P p and the return binder, [branch] under A P p x h).
fn eqt_sigt_proj(
  sigt : @kernel.Inductive,
  ret : @kernel.Constr,
  branch : @kernel.Constr,
) -> @kernel.Constr {
  let sigt_c = @kernel.mk_ind(sigt)
  Lambda(
    tt_na("A"),
    tt_type_u(),
    Lambda(
      tt_na("P"),
      Prod(tt_anon(), Rel(1), tt_type_u()),
      Lambda(
        tt_na("p"),
        App(sigt_c, [Rel(2), Rel(1)]),
        Case(
          {
            ind: sigt,
            npar: 2,
            cstr_ndecls: [2],
            cstr_nargs: [2],
            style: MatchStyle,
          },
          @kernel.empty_instance,
          [Rel(3), Rel(2)],
          { names: [tt_na("p")], body: ret, relevance: Relevant, },
          NoInvert,
          Rel(1),
          [{ names: [tt_na("x"), tt_na("h")], body: branch, }],
        ),
      ),
    ),
  )
}

///|
/// The printed name of the constant registered as [name].
fn eqt_registered(name : String) -> String raise {
  @lib.string_of_ppcmds(@printing.pr_global(@library.lib_ref(name)))
}

///|
fn eqt_msg(e : Error) -> String {
  match e {
    @lib.LocatedError(_, e) => eqt_msg(e)
    @engine.TacticFailure(e) => eqt_msg(e)
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
fn eqt_run(
  pr : @proofs.Proof,
  tac : @engine.Tactic[Unit],
) -> @proofs.Proof raise {
  tt_run(pr, tac) catch {
    e => fail("tactic failed: " + eqt_msg(e))
  }
}

///|
fn eqt_run_err(pr : @proofs.Proof, tac : @engine.Tactic[Unit]) -> String {
  ignore(tt_run(pr, tac)) catch {
    e => return eqt_msg(e)
  }
  "no error"
}

///|
fn eqt_var(id : String) -> @kernel.Constr {
  @engine.mk_var(id)
}

///|
fn eqt_s(c : @kernel.Constr) -> @kernel.Constr raise {
  tt_app(tt_c("S"), [c])
}

///|
/// [forall x y : nat, eq nat x y -> concl], [concl] under the three
/// binders.
fn eqt_xy_goal(concl : @kernel.Constr) -> @kernel.Constr raise {
  let nat = tt_nat()
  Prod(
    tt_na("x"),
    nat,
    Prod(tt_na("y"), nat, Prod(tt_na("H"), tt_eq_nat(Rel(2), Rel(1)), concl)),
  )
}

///|
/// [forall x y : nat, eq nat x y -> eq nat (S x) (S y)], introduced.
fn eqt_start_sxsy() -> @proofs.Proof raise {
  ignore(eqt_setup())
  let goal = eqt_xy_goal(tt_eq_nat(eqt_s(Rel(3)), eqt_s(Rel(2))))
  eqt_run(tt_start(goal), @tactics.intros())
}

///|
fn eqt_contains(s : String, sub : String) -> Bool {
  s.contains(sub)
}

///|
test "equality: rewrite -> H in the conclusion uses core.eq.ind_r" {
  let pr = eqt_start_sxsy()
  inspect(
    tt_goals(pr),
    content=(
      #|x : nat, y : nat, H : (eq nat x y) |- (eq nat (S x) (S y))
    ),
  )
  let pr = eqt_run(pr, @tactics.rewrite_lr(eqt_var("H")))
  inspect(
    tt_goals(pr),
    content=(
      #|x : nat, y : nat, H : (eq nat x y) |- (eq nat (S y) (S y))
    ),
  )
  let ind_r = eqt_registered("core.eq.ind_r")
  let term = tt_term(pr)
  assert_true(eqt_contains(term, ind_r + " nat y"))
  assert_true(eqt_contains(term, "H"))
}

///|
test "equality: rewrite <- H in the conclusion uses eq_ind" {
  let pr = eqt_start_sxsy()
  let pr = eqt_run(pr, @tactics.rewrite_rl(eqt_var("H")))
  inspect(
    tt_goals(pr),
    content=(
      #|x : nat, y : nat, H : (eq nat x y) |- (eq nat (S x) (S x))
    ),
  )
  let term = tt_term(pr)
  assert_true(eqt_contains(term, "eq_ind nat x"))
  // closing the goal
  let pr = eqt_run(
    pr,
    @tactics.apply(tt_app(tt_c("eq_refl"), [tt_nat(), eqt_s(eqt_var("x"))])),
  )
  inspect(tt_goals(pr), content="")
  inspect(
    tt_term(pr),
    content=(
      #|(fun (x y : nat) (H : eq nat x y) =>
      #| eq_ind nat x (fun y0 : nat => eq nat (S x) (S y0)) (eq_refl nat (S x)) y H)
    ),
  )
}

///|
test "equality: rewrite in a hypothesis, both directions" {
  ignore(eqt_setup())
  // forall x y : nat, x = y -> S x = O -> S y = O
  let goal = eqt_xy_goal(
    Prod(
      tt_na("H0"),
      tt_eq_nat(eqt_s(Rel(3)), tt_c("O")),
      tt_eq_nat(eqt_s(Rel(3)), tt_c("O")),
    ),
  )
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  inspect(
    tt_goals(pr),
    content=(
      #|x : nat, y : nat, H : (eq nat x y), H0 : (eq nat (S x) O) |- (eq nat (S y) O)
    ),
  )
  let in_h0 : @pretyping.Clause = {
    onhyps: Some(@list.List([((AllOccurrences, "H0"), InHyp)])),
    concl_occs: NoOccurrences,
  }
  let pr1 = eqt_run(
    pr,
    @tactics.general_rewrite_clause(
      true,
      false,
      (eqt_var("H"), NoBindings),
      in_h0,
    ),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #|x : nat, y : nat, H : (eq nat x y), H0 : (eq nat (S y) O) |- (eq nat (S y) O)
    ),
  )
  // -> in a hypothesis uses eq_ind (forward rewriting)
  assert_true(eqt_contains(tt_term(pr1), "eq_ind nat x"))
  let pr2 = eqt_run(pr1, @tactics.assumption())
  inspect(tt_goals(pr2), content="")
  // <- in the hypothesis (nothing to rewrite: x does not occur in S x = O
  // after rewriting -> ... so rewrite y back into x)
  let pr3 = eqt_run(
    pr1,
    @tactics.general_rewrite_clause(
      false,
      false,
      (eqt_var("H"), NoBindings),
      in_h0,
    ),
  )
  inspect(
    tt_goals(pr3),
    content=(
      #|x : nat, y : nat, H : (eq nat x y), H0 : (eq nat (S x) O) |- (eq nat (S y) O)
    ),
  )
  assert_true(eqt_contains(tt_term(pr3), eqt_registered("core.eq.ind_r")))
}

///|
test "equality: rewrite with a lemma needing instantiation" {
  ignore(eqt_setup())
  // forall a : nat, eq nat (plus a O) a
  let goal : @kernel.Constr = Prod(
    tt_na("a"),
    tt_nat(),
    tt_eq_nat(tt_app(tt_c("plus"), [Rel(1), tt_c("O")]), Rel(1)),
  )
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  let pr = eqt_run(pr, @tactics.rewrite_rl(tt_c("eqt_plus_n_O")))
  inspect(
    tt_goals(pr),
    content=(
      #|a : nat |- (eq nat a a)
    ),
  )
  let term = tt_term(pr)
  assert_true(eqt_contains(term, "eq_ind nat a"))
  assert_true(eqt_contains(term, "eqt_plus_n_O a"))
  // general_rewrite with explicit bindings
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  let pr = eqt_run(
    pr,
    @tactics.general_rewrite(
      where_=None,
      l2r=false,
      AllOccurrences,
      freeze=true,
      dep=true,
      with_evars=false,
      (tt_c("eqt_plus_n_O"), ImplicitBindings(@list.List([eqt_var("a")]))),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|a : nat |- (eq nat a a)
    ),
  )
}

///|
test "equality: rewrite errors" {
  let pr = eqt_start_sxsy()
  // rewriting in every hypothesis: nothing can be rewritten
  let everywhere : @pretyping.Clause = {
    onhyps: None,
    concl_occs: NoOccurrences,
  }
  inspect(
    eqt_run_err(
      pr,
      @tactics.general_rewrite_clause(
        true,
        false,
        (eqt_var("H"), NoBindings),
        everywhere,
      ),
    ),
    content="Nothing to rewrite.",
  )
  // the hypothesis is not an equality: H itself is not a relation
  inspect(
    eqt_run_err(pr, @tactics.rewrite_in_concl(true, eqt_var("x"))),
    content="Not a primitive equality here.",
  )
}

///|
test "equality: rewriteInConcl (cutSubst)" {
  let pr = eqt_start_sxsy()
  let pr = eqt_run(pr, @tactics.rewrite_in_concl(true, eqt_var("H")))
  inspect(
    tt_goals(pr),
    content=(
      #|x : nat, y : nat, H : (eq nat x y) |- (eq nat (S y) (S y))
    ),
  )
}

///|
test "equality: discriminate O = S n" {
  ignore(eqt_setup())
  // forall n : nat, eq nat O (S n) -> False
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), tt_eq_nat(tt_c("O"), eqt_s(Rel(1))), tt_c("False")),
  )
  // discriminate H
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  let pr1 = eqt_run(pr, @tactics.discr_hyp("H"))
  inspect(tt_goals(pr1), content="")
  let term = tt_term(pr1)
  assert_true(eqt_contains(term, "eq_ind nat O"))
  assert_true(eqt_contains(term, "False_ind"))
  // discriminate on the negated equality in the conclusion
  let pr = eqt_run(tt_start(goal), @tactics.intro())
  inspect(tt_goals(pr), content="n : nat |- (forall _ : eq nat O (S n), False)")
  let pr2 = eqt_run(pr, @tactics.discr_concl())
  inspect(tt_goals(pr2), content="")
  // discriminate everywhere
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  let pr3 = eqt_run(pr, @tactics.discr_tac(false, None))
  inspect(tt_goals(pr3), content="")
}

///|
test "equality: discriminate errors" {
  let pr = eqt_start_sxsy()
  inspect(
    eqt_run_err(pr, @tactics.discr_hyp("H")),
    content="Not a discriminable equality.",
  )
  inspect(
    eqt_run_err(pr, @tactics.discr_concl()),
    content="Not a negated primitive equality.",
  )
}

///|
test "equality: injection S n = S m" {
  ignore(eqt_setup())
  // forall n m : nat, eq nat (S n) (S m) -> eq nat n m
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(
      tt_na("m"),
      tt_nat(),
      Prod(
        tt_na("H"),
        tt_eq_nat(eqt_s(Rel(2)), eqt_s(Rel(1))),
        tt_eq_nat(Rel(3), Rel(2)),
      ),
    ),
  )
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  let pr1 = eqt_run(
    pr,
    @tactics.inj(None, None, false, None, (eqt_var("H"), NoBindings)),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #|n : nat, m : nat, H : (eq nat (S n) (S m)) |- (forall _ : eq nat n m, eq nat n m)
    ),
  )
  let term = tt_term(pr1)
  assert_true(eqt_contains(term, "f_equal nat nat"))
  // with the "Structural Injection" behaviour: the equation is introduced
  let pr2 = eqt_run(
    pr,
    @tactics.inj(
      None,
      injection_in_context=true,
      None,
      false,
      None,
      (eqt_var("H"), NoBindings),
    ),
  )
  inspect(
    tt_goals(pr2),
    content=(
      #|n : nat, m : nat, H : (eq nat n m) |- (eq nat n m)
    ),
  )
  // nothing to inject
  let pr = eqt_start_sxsy()
  inspect(
    eqt_run_err(
      pr,
      @tactics.inj(None, None, false, None, (eqt_var("H"), NoBindings)),
    ),
    content="Nothing to inject.",
  )
}

///|
test "equality: injection errors" {
  ignore(eqt_setup())
  // forall n : nat, eq nat O (S n) -> False: discriminable, not injectable
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), tt_eq_nat(eqt_s(Rel(1)), eqt_s(Rel(1))), tt_c("False")),
  )
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  inspect(
    eqt_run_err(
      pr,
      @tactics.inj(None, None, false, None, (eqt_var("H"), NoBindings)),
    ),
    content=(
      #|No information can be deduced from this equality and the injectivity of
      #|constructors. This may be because the terms are convertible, or due to
      #|pattern matching restrictions in the sort Prop. You can try to use option Set
      #|Keep Proof Equalities.
    ),
  )
}

///|
test "equality: subst" {
  let pr = eqt_start_sxsy()
  let pr1 = eqt_run(pr, @tactics.subst(@list.List(["x"])))
  inspect(
    tt_goals(pr1),
    content=(
      #|y : nat |- (eq nat (S y) (S y))
    ),
  )
  let pr2 = eqt_run(pr, @tactics.subst(@list.List(["y"])))
  inspect(
    tt_goals(pr2),
    content=(
      #|x : nat |- (eq nat (S x) (S x))
    ),
  )
  let pr3 = eqt_run(pr, @tactics.subst_all())
  inspect(
    tt_goals(pr3),
    content=(
      #|y : nat |- (eq nat (S y) (S y))
    ),
  )
  // no equation over a variable
  ignore(eqt_setup())
  let goal : @kernel.Constr = Prod(
    tt_na("z"),
    tt_nat(),
    tt_eq_nat(Rel(1), Rel(1)),
  )
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  inspect(
    eqt_run_err(pr, @tactics.subst(@list.List(["z"]))),
    content="Cannot find any non-recursive equality over z.",
  )
}

///|
test "equality: subst with a dependent hypothesis" {
  ignore(eqt_setup())
  // forall x y : nat, x = y -> S x = O -> S y = O
  let goal = eqt_xy_goal(
    Prod(
      tt_na("H0"),
      tt_eq_nat(eqt_s(Rel(3)), tt_c("O")),
      tt_eq_nat(eqt_s(Rel(3)), tt_c("O")),
    ),
  )
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  let pr = eqt_run(pr, @tactics.subst(@list.List(["y"])))
  inspect(
    tt_goals(pr),
    content=(
      #|x : nat, H0 : (eq nat (S x) O) |- (eq nat (S x) O)
    ),
  )
}

///|
test "equality: replace" {
  let pr = eqt_start_sxsy()
  // replace x with y: the equation y = x is proved by symmetry of H
  let pr1 = eqt_run(pr, @tactics.replace(eqt_var("x"), eqt_var("y")))
  inspect(
    tt_goals(pr1),
    content=(
      #|x : nat, y : nat, H : (eq nat x y) |- (eq nat (S y) (S y))
    ),
  )
  assert_true(eqt_contains(tt_term(pr1), "eq_sym nat x y H"))
  // replace_by with a failing tactic keeps the failure
  inspect(
    eqt_run_err(
      pr,
      @tactics.replace_by(eqt_var("x"), eqt_var("y"), @tactics.tcl_idtac()),
    ),
    content="Proof is not complete.",
  )
  // replace_term: rewrite with the first hypothesis about x
  let pr2 = eqt_run(
    pr,
    @tactics.replace_term(Some(true), eqt_var("x"), @pretyping.on_concl()),
  )
  inspect(
    tt_goals(pr2),
    content=(
      #|x : nat, y : nat, H : (eq nat x y) |- (eq nat (S y) (S y))
    ),
  )
  // terms of different types
  inspect(
    eqt_run_err(pr, @tactics.replace(eqt_var("x"), tt_c("True"))),
    content="Tactic failure: Terms do not have convertible types.",
  )
}

///|
test "equality: dEq (simplify_eq) and options" {
  ignore(eqt_setup())
  let goal : @kernel.Constr = Prod(
    tt_na("n"),
    tt_nat(),
    Prod(tt_na("H"), tt_eq_nat(tt_c("O"), eqt_s(Rel(1))), tt_c("False")),
  )
  let pr = eqt_run(tt_start(goal), @tactics.intros())
  let pr = eqt_run(
    pr,
    @tactics.d_eq(
      keep_proofs=None,
      false,
      Some((None, ElimOnConstr((eqt_var("H"), NoBindings)))),
    ),
  )
  inspect(tt_goals(pr), content="")
  // the options are declared
  assert_true(
    @library.get_option_value(["Keep", "Proof", "Equalities"]) is Some(_),
  )
  assert_true(@library.get_option_value(["Structural", "Injection"]) is Some(_))
}
