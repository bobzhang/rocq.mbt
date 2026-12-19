// Tests for lib_binding.mbt (uses [pt_env] / [pt_nat] from
// pretyping_ops_test.mbt).

///|
fn lb_t_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
test "lib_binding: binders and access keys" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let nat = pt_nat()
  // fun (x : nat) (y : nat) => x
  let t : @pretyping.LibBindingT[@kernel.Constr] = @pretyping.LibBinding::make_binder(
    @pretyping.LibBinding::fid,
    BinderLambda,
    @pretyping.LibBinding::naming_id,
    lb_t_na("x"),
    nat,
    key_x => {
      @pretyping.LibBinding::make_binder(
        @pretyping.LibBinding::fid,
        BinderLambda,
        @pretyping.LibBinding::naming_id,
        lb_t_na("y"),
        nat,
        _ => @pretyping.LibBindingState::get_term(key_x),
      )
    },
  )
  let (_, c) = @pretyping.LibBindingState::run(env, sigma, t)
  let expected : @kernel.Constr = Lambda(
    lb_t_na("x"),
    nat,
    Lambda(lb_t_na("y"), nat, Rel(2)),
  )
  assert_eq(c, expected)
  // forall (x : nat), opt x is ill-typed but keys still resolve: build
  // [forall (A : Set) (a : A), A] and read the type of [a].
  let t2 = @pretyping.LibBinding::make_binder(
    @pretyping.LibBinding::fid,
    BinderProd,
    @pretyping.LibBinding::naming_id,
    lb_t_na("A"),
    @kernel.mk_set,
    key_a => {
      (s, sigma) => {
        let (sigma, ta) = @pretyping.LibBindingState::get_term(key_a)(s, sigma)
        @pretyping.LibBinding::make_binder(
          @pretyping.LibBinding::fid,
          BinderProd,
          @pretyping.LibBinding::naming_id,
          lb_t_na("a"),
          ta,
          key_v => {
            (s, sigma) => {
              let (sigma, ty) = @pretyping.LibBindingState::get_type(key_v)(
                s, sigma,
              )
              let (sigma, an) = @pretyping.LibBindingState::get_aname(key_v)(
                s, sigma,
              )
              assert_eq(an.name, Name("a"))
              let (sigma, pos) = @pretyping.LibBindingState::check_key_in(
                1,
                @list.List([key_a, key_v]),
              )(s, sigma)
              assert_eq(pos, Some(1))
              (sigma, ty)
            }
          },
        )(s, sigma)
      }
    },
  )
  let (_, c2) = @pretyping.LibBindingState::run(env, sigma, t2)
  let expected2 : @kernel.Constr = Prod(
    lb_t_na("A"),
    @kernel.mk_set,
    Prod(lb_t_na("a"), Rel(1), Rel(2)),
  )
  assert_eq(c2, expected2)
}

///|
test "lib_binding: contexts, keep_binder and naming" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let nat = pt_nat()
  // Keep the binders of [fun (a : nat) (b : nat) => b] and rebuild with a
  // new body [a].
  let ctx = @kernel.RelContext::of_oldest_first([
    LocalAssum(lb_t_na("a"), nat),
    LocalAssum(lb_t_na("b"), nat),
  ])
  let t = @pretyping.LibBinding::closure_context(
    @pretyping.LibBinding::fid,
    BinderLambda,
    Old,
    @pretyping.LibBinding::naming_id,
    ctx,
    keys => @pretyping.LibBindingState::geti_term(keys, 0),
  )
  let (_, c) = @pretyping.LibBindingState::run(env, sigma, t)
  let expected : @kernel.Constr = Lambda(
    lb_t_na("a"),
    nat,
    Lambda(lb_t_na("b"), nat, Rel(2)),
  )
  assert_eq(c, expected)
  // add_context_sep splits assumptions and let-ins.
  let ctx2 = @kernel.RelContext::of_oldest_first([
    LocalAssum(lb_t_na("a"), nat),
    LocalDef(lb_t_na("d"), pt_o(), nat),
  ])
  let t2 = @pretyping.LibBinding::add_context_sep(
    Fresh,
    @pretyping.LibBinding::naming_id,
    ctx2,
    keys => {
      let (vars, letins, both) = keys
      @pretyping.LibBindingState::return_(
        (vars.length(), letins.length(), both.length()),
      )
    },
  )
  let (_, lens) = @pretyping.LibBindingState::run(env, sigma, t2)
  assert_eq(lens, (1, 1, 2))
  // naming_hd_fresh names anonymous binders (from the head of their type;
  // a sort here, since [nat] is not in the name table).
  let t3 = @pretyping.LibBinding::make_binder(
    @pretyping.LibBinding::fid,
    BinderLambda,
    @pretyping.LibBinding::naming_hd_fresh,
    { name: Anonymous, relevance: Relevant, },
    @kernel.mk_set,
    key => {
      (s, sigma) => {
        let (sigma, an) = @pretyping.LibBindingState::get_aname(key)(s, sigma)
        assert_true(an.name is Name(_))
        (sigma, Rel(1))
      }
    },
  )
  let (_, c3) = @pretyping.LibBindingState::run(env, sigma, t3)
  assert_true(c3 is Lambda({ name: Name(_), .. }, _, Rel(1)))
}

///|
test "lib_binding: make_ind and make_case_or_projections" {
  let env = pt_env()
  let sigma = @engine.EvarMap::from_env(env)
  let nat = pt_nat()
  let nat_ind = pt_nat_ind()
  let (mib, indb) = @kernel.lookup_mind_specif(env, nat_ind)
  let u = @engine.EInstance::empty()
  // fun (n : nat) => match n with O => O | S m => m end
  let t = @pretyping.LibBinding::make_binder(
    @pretyping.LibBinding::fid,
    BinderLambda,
    @pretyping.LibBinding::naming_id,
    lb_t_na("n"),
    nat,
    key_n => {
      (s, sigma) => {
        let (sigma, tm) = @pretyping.LibBindingState::get_term(key_n)(s, sigma)
        let (sigma, ind_term) = @pretyping.LibBinding::make_ind(
          (nat_ind, u),
          @list.List([]),
          @list.List([]),
          @list.List([]),
        )(s, sigma)
        assert_eq(ind_term, nat)
        @pretyping.LibBinding::make_case_or_projections(
          @pretyping.LibBinding::naming_id,
          mib,
          nat_ind,
          indb,
          u,
          @list.List([]),
          @list.List([]),
          [],
          [],
          (_, _) => @pretyping.LibBindingState::return_(nat),
          Relevant,
          tm,
          keys => {
            let (key_args, _, _, pos) = keys
            if pos == 0 {
              @pretyping.LibBindingState::return_(pt_o())
            } else {
              @pretyping.LibBindingState::geti_term(key_args, 0)
            }
          },
        )(s, sigma)
      }
    },
  )
  let (sigma, c) = @pretyping.LibBindingState::run(env, sigma, t)
  guard c is Lambda(_, _, Case(_, _, _, ret, NoInvert, Rel(1), branches)) else {
    fail("expected a match")
  }
  assert_eq(ret.body, nat)
  assert_eq(branches.length(), 2)
  assert_eq(branches[0].body, pt_o())
  assert_eq(branches[1].body, Rel(1))
  // The result is well-typed: nat -> nat.
  let ty = @pretyping.get_type_of(env, sigma, c)
  let expected_ty : @kernel.Constr = Prod(lb_t_na("n"), nat, nat)
  assert_eq(ty, expected_ty)
  let j = @kernel.infer(env, c)
  assert_eq(j.uj_type, expected_ty)
}
