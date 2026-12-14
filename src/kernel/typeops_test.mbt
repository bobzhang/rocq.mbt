///|
fn tbind(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
test "typeops: sorts and products" {
  let env = @kernel.Env::empty()
  // Prop : Type@{Set+1}
  let j = @kernel.infer(env, Sort(Prop))
  assert_eq(j.uj_type, @kernel.mk_type(@kernel.type1))
  // forall (A:Prop), A : Prop   (impredicativity)
  let t = @kernel.Constr::Prod(tbind("A"), Sort(Prop), Rel(1))
  assert_eq(@kernel.infer(env, t).uj_type, Sort(Prop))
  // Set -> Set : Type@{Set+1}
  let t2 = @kernel.Constr::Prod(tbind("x"), Sort(Set), Sort(Set))
  assert_eq(@kernel.infer(env, t2).uj_type, @kernel.mk_type(@kernel.type1))
}

///|
test "typeops: polymorphic identity and application" {
  let env = @kernel.Env::empty()
  // id := fun (A:Prop) (x:A) => x
  let id = @kernel.Constr::Lambda(
    tbind("A"),
    Sort(Prop),
    Lambda(tbind("x"), Rel(1), Rel(1)),
  )
  let idt = @kernel.infer(env, id).uj_type
  assert_eq(idt, Prod(tbind("A"), Sort(Prop), Prod(tbind("x"), Rel(1), Rel(2))))
  // id (forall P:Prop, P) : (forall P:Prop,P) -> forall P:Prop, P
  let f = @kernel.Constr::Prod(tbind("P"), Sort(Prop), Rel(1))
  let app = @kernel.Constr::App(id, [f])
  let at = @kernel.infer(env, app).uj_type
  assert_true(@kernel.conv(env, at, Prod(tbind("x"), f, f)))
  // let-in: let y := Prop in y  : Type
  let li = @kernel.Constr::LetIn(
    tbind("y"),
    Sort(Prop),
    @kernel.mk_type(@kernel.type1),
    Rel(1),
  )
  assert_eq(@kernel.infer(env, li).uj_type, @kernel.mk_type(@kernel.type1))
}

///|
test "typeops: errors" {
  let env = @kernel.Env::empty()
  let bad = @kernel.Constr::App(Sort(Prop), [Sort(Prop)])
  let r = try @kernel.infer(env, bad) |> Some catch {
    @kernel.TypeError(_, CantApplyNonFunctional(_, _)) => None
    e => fail("unexpected \{e}")
  }
  assert_true(r is None)
  let unbound = try @kernel.infer(env, Rel(3)) |> Some catch {
    @kernel.TypeError(_, UnboundRel(3)) => None
    e => fail("unexpected \{e}")
  }
  assert_true(unbound is None)
  // (fun (x:Prop) => x) Set : ill-typed argument
  let f = @kernel.Constr::Lambda(tbind("x"), Sort(Prop), Rel(1))
  let r2 = try @kernel.infer(env, App(f, [Sort(Set)])) |> Some catch {
    @kernel.TypeError(_, CantApplyBadType((1, _, _), _, _)) => None
    e => fail("unexpected \{e}")
  }
  assert_true(r2 is None)
}

///|
test "typeops: inductives, match and fixpoints" {
  let env = ind_t_env()
  let nat = ind_t_nat
  // constructors and inductive
  assert_true(@kernel.conv(env, @kernel.infer(env, ind_t_o()).uj_type, nat))
  let st = @kernel.infer(env, ind_t_s()).uj_type
  assert_true(@kernel.conv(env, st, Prod(ind_t_na("x"), nat, nat)))
  // plus : nat -> nat -> nat, and plus 1 1 : nat
  let plus = @kernel.Constr::Fix(ind_t_plus())
  let pt = @kernel.infer(env, plus).uj_type
  assert_eq(pt, Prod(ind_t_na("n"), nat, Prod(ind_t_na("m"), nat, nat)))
  let one = @kernel.Constr::App(ind_t_s(), [ind_t_o()])
  let two = @kernel.infer(env, App(plus, [one, one]))
  assert_true(@kernel.conv(env, two.uj_type, nat))
  assert_true(
    @kernel.conv(env, two.uj_val, App(ind_t_s(), [App(ind_t_s(), [ind_t_o()])])),
  )
  // a match whose S branch has the wrong type
  let bad = ind_t_nat_case(ind_t_o(), ind_t_o(), "p", Sort(Prop), nat)
  let r = try {
    ignore(@kernel.infer(env, bad))
    "ok"
  } catch {
    @kernel.TypeError(_, IllFormedBranch(_, _, _, _, _)) => "ill-formed branch"
    e => "other: \{e}"
  }
  assert_eq(r, "ill-formed branch")
  // applying S to a type
  let r2 = try {
    ignore(@kernel.infer(env, App(ind_t_s(), [nat])))
    "ok"
  } catch {
    @kernel.TypeError(_, CantApplyBadType(_, _, _)) => "bad type"
    e => "other: \{e}"
  }
  assert_eq(r2, "bad type")
}

///|
/// [Term.decompose_prod_n_decls] / [decompose_lambda_n_decls] look through
/// casts (they do not count as declarations).
test "decompose_prod_n_decls and decompose_lambda_n_decls strip casts" {
  let x = tbind("x")
  let y = tbind("y")
  let p : @kernel.Constr = Prod(
    x,
    Rel(10),
    Cast(LetIn(y, Rel(11), Rel(12), Rel(13)), DEFAULTcast, Rel(14)),
  )
  let (ctx, c) = @kernel.decompose_prod_n_decls(2, p)
  assert_eq(ctx.length(), 2)
  assert_true(c is Rel(13))
  let l : @kernel.Constr = Cast(
    Lambda(x, Rel(10), Cast(Lambda(y, Rel(11), Rel(12)), VMcast, Rel(13))),
    DEFAULTcast,
    Rel(14),
  )
  let (ctx, c) = @kernel.decompose_lambda_n_decls(2, l)
  assert_eq(ctx.length(), 2)
  assert_true(c is Rel(12))
  // the casts after the [n] declarations are kept
  let (ctx, c) = @kernel.decompose_prod_n_decls(1, p)
  assert_eq(ctx.length(), 1)
  assert_true(c is Cast(_, _, _))
}
