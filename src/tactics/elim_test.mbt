// End-to-end tests of elim.mbt: case_tac, decompose (and / or / a list of
// inductive types).

///|
fn elim_t_ind(name : String) -> @kernel.Inductive raise {
  match tt_ref(name) {
    IndRef(i) => i
    _ => fail("not an inductive: " + name)
  }
}

///|
/// [forall A B C : Prop, H -> C] where [H] is built from [Rel]s
/// A = Rel(3), B = Rel(2), C = Rel(1) (in the body of the products).
fn elim_t_goal(
  h : (@kernel.Constr, @kernel.Constr, @kernel.Constr) -> @kernel.Constr raise,
) -> @kernel.Constr raise {
  let prop = @engine.mk_prop
  Prod(
    tt_na("A"),
    prop,
    Prod(
      tt_na("B"),
      prop,
      Prod(
        tt_na("C"),
        prop,
        Prod(tt_na("H"), h(Rel(3), Rel(2), Rel(1)), Rel(2)),
      ),
    ),
  )
}

///|
test "elim: decompose and / or" {
  ignore(tt_setup())
  // H : A /\ B
  let pr = tt_run(
    tt_start(elim_t_goal((a, b, _) => tt_app(tt_c("and"), [a, b]))),
    @tactics.intros(),
  )
  let pr1 = tt_run(pr, @tactics.h_decompose_and(@engine.mk_var("H")))
  inspect(
    tt_goals(pr1),
    content=(
      #|A : Prop, B : Prop, C : Prop, H : (and A B), H0 : A, H1 : B |- C
    ),
  )
  inspect(
    tt_term(pr1),
    content=(
      #|(fun (A B C : Prop) (H : and A B) =>
      #| let H0 : and A B := H in
      #| (fun _TmpHyp : and A B =>
      #|  and_ind A B C (fun (H1 : A) (H2 : B) => ?Goal@{H0:=H1; H1:=H2}) _TmpHyp) H0)
    ),
  )
  // decompose_and does nothing on a disjunction but clears the temporary
  let pr = tt_run(
    tt_start(elim_t_goal((a, b, _) => tt_app(tt_c("or"), [a, b]))),
    @tactics.intros(),
  )
  let pr2 = tt_run(pr, @tactics.h_decompose_and(@engine.mk_var("H")))
  inspect(
    tt_goals(pr2),
    content=(
      #|A : Prop, B : Prop, C : Prop, H : (or A B) |- C
    ),
  )
  // H : A \/ B
  let pr3 = tt_run(pr, @tactics.h_decompose_or(@engine.mk_var("H")))
  inspect(
    tt_goals(pr3),
    content=(
      #|A : Prop, B : Prop, C : Prop, H : (or A B), H0 : A |- C
      #|A : Prop, B : Prop, C : Prop, H : (or A B), H0 : B |- C
    ),
  )
  // H : (A /\ B) \/ C with decompose [and or]
  let pr = tt_run(
    tt_start(
      elim_t_goal((a, b, c) => {
        tt_app(tt_c("or"), [tt_app(tt_c("and"), [a, b]), c])
      }),
    ),
    @tactics.intros(),
  )
  let pr4 = tt_run(
    pr,
    @tactics.h_decompose(
      @list.List([elim_t_ind("and"), elim_t_ind("or")]),
      @engine.mk_var("H"),
    ),
  )
  inspect(
    tt_goals(pr4),
    content=(
      #|A : Prop, B : Prop, C : Prop, H : (or (and A B) C), H1 : A, H2 : B |- C
      #|A : Prop, B : Prop, C : Prop, H : (or (and A B) C), H0 : C |- C
    ),
  )
  // only [or]
  let pr5 = tt_run(
    pr,
    @tactics.h_decompose(@list.List([elim_t_ind("or")]), @engine.mk_var("H")),
  )
  inspect(
    tt_goals(pr5),
    content=(
      #|A : Prop, B : Prop, C : Prop, H : (or (and A B) C), H0 : (and A B) |- C
      #|A : Prop, B : Prop, C : Prop, H : (or (and A B) C), H0 : C |- C
    ),
  )
}

///|
test "elim: case_tac" {
  ignore(tt_setup())
  let pr = tt_run(
    tt_start(elim_t_goal((a, b, _) => tt_app(tt_c("or"), [a, b]))),
    @tactics.intros(),
  )
  let seen : Array[String] = []
  let tac = @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let hyp = @proofs.pf_get_hyp_typ("H", gl)
    let (_, args) = @engine.decompose_app_e(sigma, hyp)
    @tactics.case_tac(
      false,
      None,
      (pats, hyps) => {
        seen.push(
          pats.length().to_string() +
          ":" +
          hyps.map(d => d.id()).to_array().join(","),
        )
        @tactics.tcl_idtac()
      },
      (elim_t_ind("or"), @engine.EInstance::empty(), args),
      "H",
    )
  })
  let pr1 = tt_run(pr, tac)
  inspect(
    tt_goals(pr1),
    content=(
      #|A : Prop, B : Prop, C : Prop, H : (or A B), H0 : A |- C
      #|A : Prop, B : Prop, C : Prop, H : (or A B), H0 : B |- C
    ),
  )
  inspect(
    seen.join(";"),
    content=(
      #|0:H0;0:H0
    ),
  )
  inspect(
    tt_term(pr1),
    content=(
      #|(fun (A B C : Prop) (H : or A B) =>
      #| match H with
      #| | or_introl _ _ x => (fun H0 : A => ?Goal) x
      #| | or_intror _ _ x => (fun H0 : B => ?Goal0) x
      #| end)
    ),
  )
}
