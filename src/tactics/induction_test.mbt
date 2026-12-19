// End-to-end tests of induction.mbt / induction_part2.mbt: induction and
// destruct (on variables, quantified hypotheses and terms), intro patterns,
// [eqn:], [using], multiple arguments and the error messages.

///|
fn ind_t_nat_prod(name : String, body : @kernel.Constr) -> @kernel.Constr raise {
  Prod(tt_na(name), tt_nat(), body)
}

///|
fn ind_t_id(id : String) -> @proofs.IntroPattern {
  @lib.CAst::make(@proofs.IntroNaming(IntroIdentifier(id)))
}

///|
/// [as [p11 .. p1n | ... | pm1 .. pmk]]
fn ind_t_or(names : Array[Array[String]]) -> @proofs.OrAndIntroPattern {
  let branches = names.map(b => @list.List(b.map(ind_t_id)))
  @lib.CAst::make(@proofs.IntroOrPattern(@list.List(branches)))
}

///|
/// The delayed term of a closed constr (no bindings).
fn ind_t_delayed(
  c : @kernel.Constr,
) -> @tactics.DestructionArg[@proofs.DelayedOpenConstrWithBindings] {
  (None, ElimOnConstr((_env, sigma) => (sigma, (c, NoBindings))))
}

///|
/// [my_nat_ind := nat_ind : forall P : nat -> Prop, P O -> (forall n, P n ->
/// P (S n)) -> forall n, P n], declared once.
fn ind_t_my_nat_ind() -> @kernel.Constr raise {
  let exists = (tt_ref("my_nat_ind") is ConstRef(_)) catch { _ => false }
  if !exists {
    let env = @library.Global::env()
    let nat_ind_ty = @pretyping.get_type_of(
      env,
      @engine.EvarMap::from_env(env),
      tt_c("nat_ind"),
    )
    ignore(tt_add_def("my_nat_ind", ty=nat_ind_ty, tt_c("nat_ind")))
  }
  tt_c("my_nat_ind")
}

///|
test "induction: induction n on plus n O = n (nat_ind)" {
  ignore(tt_setup())
  // forall n : nat, plus n O = n
  let goal = ind_t_nat_prod(
    "n",
    tt_eq_nat(tt_app(tt_c("plus"), [Rel(1), tt_c("O")]), Rel(1)),
  )
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr = tt_run(
    pr,
    @tactics.induction(false, None, @engine.mk_var("n"), None, None),
  )
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat (plus O O) O)
      #|n : nat, IHn : (eq nat (plus n O) n) |- (eq nat (plus (S n) O) (S n))
    ),
  )
  inspect(
    tt_term(pr),
    content=(
      #|(fun n : nat =>
      #| nat_ind (fun n0 : nat => eq nat (plus n0 O) n0) ?Goal
      #|   (fun (n0 : nat) (IHn : eq nat (plus n0 O) n0) => ?Goal0@{n:=n0}) n)
    ),
  )
}

///|
test "induction: induction on a quantified hypothesis and with names" {
  ignore(tt_setup())
  let goal = ind_t_nat_prod(
    "n",
    tt_eq_nat(tt_app(tt_c("plus"), [Rel(1), tt_c("O")]), Rel(1)),
  )
  // induction n as [|m IH] (n not yet introduced)
  let pr = tt_run(
    tt_start(goal),
    @tactics.induction_destruct(
      true,
      false,
      (
        @list.List([
          (
            (None, ElimOnIdent(@lib.CAst::make("n"))),
            (None, Some(ind_t_or([[], ["m", "IH"]]))),
            None,
          ),
        ]),
        None,
      ),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat (plus O O) O)
      #|m : nat, IH : (eq nat (plus m O) m) |- (eq nat (plus (S m) O) (S m))
    ),
  )
  // induction 1: the first non-dependent hypothesis of the goal
  let err = tt_err(() => {
    ignore(
      tt_run(
        tt_start(goal),
        @tactics.induction_destruct(
          true,
          false,
          (@list.List([((None, ElimOnAnonHyp(1)), (None, None), None)]), None),
        ),
      ),
    )
  })
  inspect(
    err,
    content="No 1st non dependent hypothesis in current goal even after head-reduction.",
  )
  let le = tt_c("le")
  let goal = ind_t_nat_prod(
    "n",
    ind_t_nat_prod(
      "m",
      Prod(
        tt_na("H"),
        tt_app(le, [Rel(2), Rel(1)]),
        tt_app(le, [Rel(3), tt_app(tt_c("S"), [Rel(2)])]),
      ),
    ),
  )
  let pr = tt_run(
    tt_start(goal),
    @tactics.induction_destruct(
      true,
      false,
      (@list.List([((None, ElimOnAnonHyp(1)), (None, None), None)]), None),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat |- (le n (S n))
      #|n : nat, m : nat, H : (le n m), IHle : (le n (S m)) |- (le n (S (S m)))
    ),
  )
}

///|
test "induction: destruct on bool, nat, and, or, ex" {
  ignore(tt_setup())
  let prop = @engine.mk_prop
  // forall b : bool, eq bool b b
  let bool_ = tt_c("bool")
  let goal : @kernel.Constr = Prod(
    tt_na("b"),
    bool_,
    tt_app(tt_c("eq"), [bool_, Rel(1), Rel(1)]),
  )
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr = tt_run(
    pr,
    @tactics.destruct(false, None, @engine.mk_var("b"), None, None),
  )
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq bool true true)
      #| |- (eq bool false false)
    ),
  )
  inspect(
    tt_term(pr),
    content=(
      #|(fun b : bool => if b as b0 return eq bool b0 b0 then ?Goal else ?Goal0)
    ),
  )
  // forall n : nat, eq nat n n; destruct n as [|p]
  let goal = ind_t_nat_prod("n", tt_eq_nat(Rel(1), Rel(1)))
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr = tt_run(
    pr,
    @tactics.destruct(
      false,
      None,
      @engine.mk_var("n"),
      Some(ind_t_or([[], ["p"]])),
      None,
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat O O)
      #|p : nat |- (eq nat (S p) (S p))
    ),
  )
  // forall A B : Prop, and A B -> and B A; destruct H as [HA HB]
  let goal : @kernel.Constr = Prod(
    tt_na("A"),
    prop,
    Prod(
      tt_na("B"),
      prop,
      Prod(
        tt_na("H"),
        tt_app(tt_c("and"), [Rel(2), Rel(1)]),
        tt_app(tt_c("and"), [Rel(2), Rel(3)]),
      ),
    ),
  )
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.destruct(
      false,
      None,
      @engine.mk_var("H"),
      Some(ind_t_or([["HA", "HB"]])),
      None,
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|A : Prop, B : Prop, HA : A, HB : B |- (and B A)
    ),
  )
  // or: destruct H as [H1|H2]
  let goal : @kernel.Constr = Prod(
    tt_na("A"),
    prop,
    Prod(
      tt_na("B"),
      prop,
      Prod(
        tt_na("H"),
        tt_app(tt_c("or"), [Rel(2), Rel(1)]),
        tt_app(tt_c("or"), [Rel(2), Rel(3)]),
      ),
    ),
  )
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.destruct(
      false,
      None,
      @engine.mk_var("H"),
      Some(ind_t_or([["H1"], ["H2"]])),
      None,
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|A : Prop, B : Prop, H1 : A |- (or B A)
      #|A : Prop, B : Prop, H2 : B |- (or B A)
    ),
  )
  // without names
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.destruct(false, None, @engine.mk_var("H"), None, None),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|A : Prop, B : Prop, H : A |- (or B A)
      #|A : Prop, B : Prop, H : B |- (or B A)
    ),
  )
  // ex: forall P : nat -> Prop, ex nat P -> True; destruct H as [x Hx]
  let goal : @kernel.Constr = Prod(
    tt_na("P"),
    Prod(tt_anon(), tt_nat(), prop),
    Prod(tt_na("H"), tt_app(tt_c("ex"), [tt_nat(), Rel(1)]), tt_c("True")),
  )
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.destruct(
      false,
      None,
      @engine.mk_var("H"),
      Some(ind_t_or([["x", "Hx"]])),
      None,
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|P : (forall _ : nat, Prop), x : nat, Hx : (P x) |- True
    ),
  )
}

///|
test "induction: destruct ... eqn:" {
  ignore(tt_setup())
  // forall n : nat, eq nat n n; destruct n eqn:E
  let goal = ind_t_nat_prod("n", tt_eq_nat(Rel(1), Rel(1)))
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr = tt_run(
    pr,
    @tactics.induction_destruct(
      false,
      false,
      (
        @list.List([
          (
            ind_t_delayed(@engine.mk_var("n")),
            (Some(@lib.CAst::make(IntroIdentifier("E"))), None),
            None,
          ),
        ]),
        None,
      ),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, E : (eq nat n O) |- (eq nat O O)
      #|n : nat, n0 : nat, E : (eq nat n (S n0)) |- (eq nat (S n0) (S n0))
    ),
  )
  // the name of the equation is already used
  let err = tt_err(() => {
    ignore(
      tt_run(
        tt_run(
          tt_start(
            Prod(
              tt_na("H"),
              tt_c("True"),
              ind_t_nat_prod("n", tt_eq_nat(Rel(1), Rel(1))),
            ),
          ),
          @tactics.intros(),
        ),
        @tactics.induction_destruct(
          false,
          false,
          (
            @list.List([
              (
                ind_t_delayed(@engine.mk_var("n")),
                (Some(@lib.CAst::make(IntroIdentifier("H"))), None),
                None,
              ),
            ]),
            None,
          ),
        ),
      ),
    )
  })
  inspect(err, content="H is already used.")
  // destruct on a term which is not a variable: destruct (plus n O)
  let goal = ind_t_nat_prod(
    "n",
    tt_eq_nat(
      tt_app(tt_c("plus"), [Rel(1), tt_c("O")]),
      tt_app(tt_c("plus"), [Rel(1), tt_c("O")]),
    ),
  )
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr = tt_run(
    pr,
    @tactics.induction_destruct(
      false,
      false,
      (
        @list.List([
          (
            ind_t_delayed(
              tt_app(tt_c("plus"), [@engine.mk_var("n"), tt_c("O")]),
            ),
            (Some(@lib.CAst::make(IntroAnonymous)), None),
            None,
          ),
        ]),
        None,
      ),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat, Heqn0 : (eq nat (plus n O) O) |- (eq nat O O)
      #|n : nat, n0 : nat, Heqn0 : (eq nat (plus n O) (S n0)) |- (eq nat (S n0) (S n0))
    ),
  )
}

///|
test "induction: lists and le" {
  ignore(tt_setup())
  let set = @engine.mk_set
  // forall (A : Set) (l : list A), eq (list A) l l
  let list_a = tt_app(tt_c("list"), [Rel(1)])
  let goal : @kernel.Constr = Prod(
    tt_na("A"),
    set,
    Prod(
      tt_na("l"),
      list_a,
      tt_app(tt_c("eq"), [tt_app(tt_c("list"), [Rel(2)]), Rel(1), Rel(1)]),
    ),
  )
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.induction(false, None, @engine.mk_var("l"), None, None),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|A : Set |- (eq (list A) (nil A) (nil A))
      #|A : Set, a : A, l : (list A), IHl : (eq (list A) l l) |- (eq (list A) (cons A a l) (cons A a l))
    ),
  )
  inspect(
    tt_term(pr),
    content=(
      #|(fun (A : Set) (l : list A) =>
      #| list_ind A (fun l0 : list A => eq (list A) l0 l0) ?Goal
      #|   (fun (a : A) (l0 : list A) (IHl : eq (list A) l0 l0) => ?Goal0@{l:=l0}) l)
    ),
  )
  // forall n m : nat, le n m -> le n (S m); induction H
  let le = tt_c("le")
  let goal = ind_t_nat_prod(
    "n",
    ind_t_nat_prod(
      "m",
      Prod(
        tt_na("H"),
        tt_app(le, [Rel(2), Rel(1)]),
        tt_app(le, [Rel(3), tt_app(tt_c("S"), [Rel(2)])]),
      ),
    ),
  )
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.induction(false, None, @engine.mk_var("H"), None, None),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|n : nat |- (le n (S n))
      #|n : nat, m : nat, H : (le n m), IHle : (le n (S m)) |- (le n (S (S m)))
    ),
  )
  inspect(
    tt_term(pr),
    content=(
      #|(fun (n m : nat) (H : le n m) =>
      #| le_ind n (fun m0 : nat => le n (S m0)) ?Goal
      #|   (fun (m0 : nat) (H0 : le n m0) (IHle : le n (S m0)) =>
      #|    ?Goal0@{m:=m0; H:=H0})
      #|   m H)
    ),
  )
}

///|
test "induction: using a user scheme, and errors" {
  ignore(tt_setup())
  // my_nat_ind : forall P : nat -> Prop, P O -> (forall n, P n -> P (S n))
  //   -> forall n, P n, defined as nat_ind
  let my_ind = ind_t_my_nat_ind()
  let goal = ind_t_nat_prod(
    "n",
    tt_eq_nat(tt_app(tt_c("plus"), [Rel(1), tt_c("O")]), Rel(1)),
  )
  let pr = tt_run(tt_start(goal), @tactics.intro())
  let pr1 = tt_run(
    pr,
    @tactics.induction(
      false,
      None,
      @engine.mk_var("n"),
      None,
      Some((my_ind, NoBindings)),
    ),
  )
  inspect(
    tt_goals(pr1),
    content=(
      #| |- (eq nat (plus O O) O)
      #|n : nat, IHn : (eq nat (plus n O) n) |- (eq nat (plus (S n) O) (S n))
    ),
  )
  inspect(
    tt_term(pr1),
    content=(
      #|(fun n : nat =>
      #| my_nat_ind (fun n0 : nat => eq nat (plus n0 O) n0) ?Goal
      #|   (fun (n0 : nat) (IHn : eq nat (plus n0 O) n0) => ?Goal0@{n:=n0}) n)
    ),
  )
  // the same through induction_destruct (non functional scheme)
  let pr2 = tt_run(
    pr,
    @tactics.induction_destruct(
      true,
      false,
      (
        @list.List([(ind_t_delayed(@engine.mk_var("n")), (None, None), None)]),
        Some((my_ind, NoBindings)),
      ),
    ),
  )
  inspect(tt_goals(pr2) == tt_goals(pr1), content="true")
  // [plus] is not an induction scheme
  let err = tt_err(() => {
    ignore(
      tt_run(
        pr,
        @tactics.induction(
          false,
          None,
          @engine.mk_var("n"),
          None,
          Some((tt_c("plus"), NoBindings)),
        ),
      ),
    )
  })
  inspect(err, content="Cannot recognize an induction scheme.")
  // destruct on a hypothesis whose type is not inductive
  let goal : @kernel.Constr = Prod(
    tt_na("P"),
    @engine.mk_prop,
    Prod(tt_na("H"), Rel(1), Rel(2)),
  )
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let err = tt_err(() => {
    ignore(
      tt_run(
        pr,
        @tactics.induction_destruct(
          false,
          false,
          (
            @list.List([
              ((None, ElimOnIdent(@lib.CAst::make("H"))), (None, None), None),
            ]),
            None,
          ),
        ),
      ),
    )
  })
  inspect(err, content="Not an inductive definition.")
  // 'eqn' on several arguments with a scheme
  let goal = ind_t_nat_prod("n", ind_t_nat_prod("m", tt_eq_nat(Rel(2), Rel(1))))
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let err = tt_err(() => {
    ignore(
      tt_run(
        pr,
        @tactics.induction_destruct(
          true,
          false,
          (
            @list.List([
              (ind_t_delayed(@engine.mk_var("n")), (None, None), None),
              (
                ind_t_delayed(@engine.mk_var("m")),
                (Some(@lib.CAst::make(IntroAnonymous)), None),
                None,
              ),
            ]),
            Some((my_ind, NoBindings)),
          ),
        ),
      ),
    )
  })
  inspect(err, content="'eqn' clause not supported here.")
  // 'as' on a non-last argument with a scheme
  let err = tt_err(() => {
    ignore(
      tt_run(
        pr,
        @tactics.induction_destruct(
          true,
          false,
          (
            @list.List([
              (
                ind_t_delayed(@engine.mk_var("n")),
                (None, Some(ind_t_or([[], ["p"]]))),
                None,
              ),
              (ind_t_delayed(@engine.mk_var("m")), (None, None), None),
            ]),
            Some((my_ind, NoBindings)),
          ),
        ),
      ),
    )
  })
  inspect(
    err,
    content="'as' clause with multiple arguments and 'using' clause can only occur last.",
  )
  // wrong number of arguments for the scheme
  let err = tt_err(() => {
    ignore(
      tt_run(
        pr,
        @tactics.induction_destruct(
          true,
          false,
          (
            @list.List([
              (ind_t_delayed(@engine.mk_var("n")), (None, None), None),
              (ind_t_delayed(@engine.mk_var("m")), (None, None), None),
            ]),
            Some((my_ind, NoBindings)),
          ),
        ),
      ),
    )
  })
  inspect(
    err,
    content="Not the right number of induction arguments (expected 1 argument).",
  )
}

///|
test "induction: several arguments without scheme" {
  ignore(tt_setup())
  // forall n m : nat, eq nat n m; destruct n, m
  let goal = ind_t_nat_prod("n", ind_t_nat_prod("m", tt_eq_nat(Rel(2), Rel(1))))
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.induction_destruct(
      false,
      false,
      (
        @list.List([
          (ind_t_delayed(@engine.mk_var("n")), (None, None), None),
          (ind_t_delayed(@engine.mk_var("m")), (None, None), None),
        ]),
        None,
      ),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #| |- (eq nat O O)
      #|m : nat |- (eq nat O (S m))
      #|n : nat |- (eq nat (S n) O)
      #|n : nat, m : nat |- (eq nat (S n) (S m))
    ),
  )
}

///|
test "induction: compute_elim_sig" {
  ignore(tt_setup())
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let ty = @pretyping.get_type_of(env, sigma, tt_c("nat_ind"))
  let s = @tactics.compute_elim_sig(sigma, ty)
  let indarg = s.indarg is Some(_)
  let is_nat = s.indref == Some(tt_ref("nat"))
  inspect(
    "\{s.nparams} \{s.npredicates} \{s.nbranches} \{s.nargs} \{indarg} \{s.indarg_in_concl} \{s.farg_in_concl} \{is_nat}",
    content="0 1 2 0 true true false true",
  )
  let ty = @pretyping.get_type_of(env, sigma, tt_c("le_ind"))
  let s = @tactics.compute_elim_sig(sigma, ty)
  let indarg = s.indarg is Some(_)
  inspect(
    "\{s.nparams} \{s.npredicates} \{s.nbranches} \{s.nargs} \{indarg} \{s.indarg_in_concl}",
    content="1 1 2 1 true false",
  )
  let ty = @pretyping.get_type_of(env, sigma, tt_c("plus"))
  inspect(
    tt_err(() => ignore(@tactics.compute_elim_sig(sigma, ty))),
    content="Cannot recognize an induction scheme.",
  )
}

///|
test "induction: in clause" {
  ignore(tt_setup())
  // forall n : nat, eq nat n n -> True; induction n in H
  let goal = ind_t_nat_prod(
    "n",
    Prod(tt_na("H"), tt_eq_nat(Rel(1), Rel(1)), tt_c("True")),
  )
  let pr = tt_run(tt_start(goal), @tactics.intros())
  let cls : @pretyping.Clause = {
    onhyps: Some(@list.List([((AllOccurrences, "H"), InHyp)])),
    concl_occs: NoOccurrences,
  }
  let pr = tt_run(
    pr,
    @tactics.induction_destruct(
      true,
      false,
      (
        @list.List([
          ((None, ElimOnIdent(@lib.CAst::make("n"))), (None, None), Some(cls)),
        ]),
        None,
      ),
    ),
  )
  inspect(
    tt_goals(pr),
    content=(
      #|H : (eq nat O O) |- True
      #|n : nat, H : (eq nat (S n) (S n)), IHn : (forall _ : eq nat n n, True) |- True
    ),
  )
}
