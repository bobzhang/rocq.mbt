// Tests of rewrite_part3.mbt / rewrite_part4.mbt: setoid rewriting end to
// end.
//
// The environment declares, with the upstream structure (Program.Basics,
// Classes.RelationClasses, Classes.Morphisms) and under the Rocqlib names
// rewrite.ml looks up (core.impl, core.flip, core.arrow, core.all,
// rewrite.prop.*), the constants of generalized rewriting:
//   impl, flip, arrow, all, relation, pointwise_relation, forall_relation,
//   respectful, forall_def, apply_subrelation (an inductive with the
//   constructor do_subrelation),
// the definitional classes Proper (method proper_prf), ProperProxy,
// Reflexive (reflexivity), Symmetric (symmetry), Transitive (transitivity),
// subrelation (is_subrelation, with the instance subrelation_refl),
// registered in the [typeclass_instances] database (opaque for
// resolution), and the "rewrite" hint database. The test objects are
// axioms:
//   rew2_t_P : nat -> Prop, rew2_t_f : nat -> nat,
//   rew2_t_R : nat -> nat -> Prop (an "equivalence": Reflexive, Symmetric
//   and Transitive instances),
//   rew2_t_lem : forall n, rew2_t_f n = S n,
// with the Proper / ProperProxy instances the tests need, Symmetric /
// Transitive instances for [eq nat] and a Transitive instance for
// [flip impl].

///|
let rew2_t_started : Ref[Bool] = Ref(false)

///|
fn rew2_t_ax(name : String, ty : @kernel.Constr) -> @kernel.Constant raise {
  let kn = @library.Global::add_constant(
    name,
    ParameterEntry({
      parameter_entry_secctx: None,
      parameter_entry_type: ty,
      parameter_entry_universes: Monomorphic_entry,
      parameter_entry_inline_code: None,
    }),
  )
  tt_push(name, ConstRef(kn))
  kn
}

///|
fn rew2_t_reg(s : String, gr : @kernel.GlobRef) -> Unit raise {
  if @library.lib_ref_opt(s) is None {
    tt_register(s, gr)
  }
}

///|
/// Declares the definitional class [kn] with parameters [ctx] (oldest
/// first) and the single method [meth] of type [meth_ty] (in the context
/// of the parameters), as the [Class] command does.
fn rew2_t_class(
  kn : @kernel.Constant,
  ctx : Array[@kernel.RelDecl],
  meth : String,
  meth_ty : @kernel.Constr,
  meth_kn : @kernel.Constant,
) -> Unit raise {
  let cl : @pretyping.Typeclass = {
    cl_univs: @kernel.empty_abstract_context,
    cl_impl: ConstRef(kn),
    cl_context: @kernel.RelContext::of_oldest_first(ctx),
    cl_trivial: false,
    cl_props: @kernel.empty_rel_context.push(LocalAssum(tt_na(meth), meth_ty)),
    cl_projs: @list.List([{ meth_name: Name(meth), meth_const: Some(meth_kn), }]),
    cl_strict: false,
    cl_unique: false,
  }
  @pretyping.load_class(@library.Global::env(), cl)
  @tactics.add_hints(
    locality=SuperGlobal,
    @list.List([@tactics.typeclasses_db]),
    HintsTransparencyEntry(
      HintsReferences(@list.List([EvalConstRef(kn)])),
      false,
    ),
  )
}

///|
fn rew2_t_instance(
  cls : @kernel.Constant,
  inst : @kernel.Constant,
) -> Unit raise {
  let info : @pretyping.HintInfo = @tactics.empty_hint_info()
  @pretyping.load_instance(@library.Global::env(), {
    is_class: ConstRef(cls),
    is_info: info,
    is_impl: ConstRef(inst),
  })
  @tactics.add_hints(
    locality=SuperGlobal,
    @list.List([@tactics.typeclasses_db]),
    HintsResolveEntry(@list.List([(info, false, ConstRef(inst))])),
  )
}

///|
fn rew2_t_setup() -> @kernel.Env raise {
  ignore(tt_setup())
  if rew2_t_started.val {
    return @library.Global::env()
  }
  rew2_t_started.val = true
  if !@tactics.current_db_names().contains(@tactics.typeclasses_db) {
    @tactics.create_hint_db(
      false, @tactics.typeclasses_db, @kernel.transparent_state_full, true,
    )
  }
  @tactics.check_typeclasses_db()
  if !@tactics.current_db_names().contains("rewrite") {
    @tactics.create_hint_db(
      false, "rewrite", @kernel.transparent_state_full, true,
    )
  }
  let ty = tt_type_u()
  let prop = @kernel.mk_prop
  let nat = tt_nat()
  let c = (kn : @kernel.Constant) => @kernel.mk_const(kn)
  let anon = tt_anon()
  // Program.Basics
  let impl_kn = tt_add_def(
    "rew2_t_impl",
    Lambda(
      tt_na("A"),
      prop,
      Lambda(tt_na("B"), prop, Prod(anon, Rel(2), Rel(2))),
    ),
  )
  rew2_t_reg("core.impl", ConstRef(impl_kn))
  let flip = tt_add_def(
    "rew2_t_flip",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("B"),
        ty,
        Lambda(
          tt_na("C"),
          ty,
          Lambda(
            tt_na("f"),
            Prod(anon, Rel(3), Prod(anon, Rel(3), Rel(3))),
            Lambda(
              tt_na("x"),
              Rel(3),
              Lambda(tt_na("y"), Rel(5), tt_app(Rel(3), [Rel(1), Rel(2)])),
            ),
          ),
        ),
      ),
    ),
  )
  rew2_t_reg("core.flip", ConstRef(flip))
  let arrow = tt_add_def(
    "rew2_t_arrow",
    Lambda(tt_na("A"), ty, Lambda(tt_na("B"), ty, Prod(anon, Rel(2), Rel(2)))),
  )
  rew2_t_reg("core.arrow", ConstRef(arrow))
  let all_body : @kernel.Constr = Lambda(
    tt_na("A"),
    ty,
    Lambda(
      tt_na("P"),
      Prod(anon, Rel(1), prop),
      Prod(tt_na("x"), Rel(2), tt_app(Rel(2), [Rel(1)])),
    ),
  )
  let all = tt_add_def("rew2_t_all", all_body)
  rew2_t_reg("core.all", ConstRef(all))
  // Classes.RelationClasses
  let relation = tt_add_def(
    "rew2_t_relation",
    Lambda(tt_na("A"), ty, Prod(anon, Rel(1), Prod(anon, Rel(2), prop))),
  )
  rew2_t_reg("rewrite.prop.relation", ConstRef(relation))
  let rel = (a : @kernel.Constr) => tt_app(c(relation), [a])
  let subrelation = tt_add_def(
    "rew2_t_subrelation",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("R"),
        rel(Rel(1)),
        Lambda(
          tt_na("R'"),
          rel(Rel(2)),
          Prod(
            tt_na("x"),
            Rel(3),
            Prod(
              tt_na("y"),
              Rel(4),
              Prod(
                anon,
                tt_app(Rel(4), [Rel(2), Rel(1)]),
                tt_app(Rel(4), [Rel(3), Rel(2)]),
              ),
            ),
          ),
        ),
      ),
    ),
  )
  let subrel_prop : @kernel.Constr = Prod(
    tt_na("x"),
    Rel(3),
    Prod(
      tt_na("y"),
      Rel(4),
      Prod(
        anon,
        tt_app(Rel(4), [Rel(2), Rel(1)]),
        tt_app(Rel(4), [Rel(3), Rel(2)]),
      ),
    ),
  )
  let subrel_cls = tt_app(c(subrelation), [Rel(3), Rel(2), Rel(1)])
  let is_subrelation = tt_add_def(
    "rew2_t_is_subrelation",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("R"),
        rel(Rel(1)),
        Lambda(tt_na("R'"), rel(Rel(2)), Lambda(tt_na("H"), subrel_cls, Rel(1))),
      ),
    ),
    ty=Prod(
      tt_na("A"),
      ty,
      Prod(
        tt_na("R"),
        rel(Rel(1)),
        Prod(
          tt_na("R'"),
          rel(Rel(2)),
          Prod(tt_na("H"), subrel_cls, @kernel.lift(1, subrel_prop)),
        ),
      ),
    ),
  )
  rew2_t_class(
    subrelation,
    [
      LocalAssum(tt_na("A"), ty),
      LocalAssum(tt_na("R"), rel(Rel(1))),
      LocalAssum(tt_na("R'"), rel(Rel(2))),
    ],
    "rew2_t_is_subrelation",
    subrel_prop,
    is_subrelation,
  )
  rew2_t_reg("rewrite.prop.subrelation", ConstRef(subrelation))
  // subrelation_refl
  let subrel_refl = rew2_t_ax(
    "rew2_t_subrelation_refl",
    Prod(
      tt_na("A"),
      ty,
      Prod(
        tt_na("R"),
        rel(Rel(1)),
        tt_app(c(subrelation), [Rel(2), Rel(1), Rel(1)]),
      ),
    ),
  )
  rew2_t_instance(subrelation, subrel_refl)
  // Reflexive / reflexivity
  let refl_prop : @kernel.Constr = Prod(
    tt_na("x"),
    Rel(2),
    tt_app(Rel(2), [Rel(1), Rel(1)]),
  )
  let reflexive = tt_add_def(
    "rew2_t_Reflexive",
    Lambda(tt_na("A"), ty, Lambda(tt_na("R"), rel(Rel(1)), refl_prop)),
  )
  let reflexivity = tt_add_def(
    "rew2_t_reflexivity",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("R"),
        rel(Rel(1)),
        Lambda(tt_na("H"), tt_app(c(reflexive), [Rel(2), Rel(1)]), Rel(1)),
      ),
    ),
    ty=Prod(
      tt_na("A"),
      ty,
      Prod(
        tt_na("R"),
        rel(Rel(1)),
        Prod(
          tt_na("H"),
          tt_app(c(reflexive), [Rel(2), Rel(1)]),
          Prod(tt_na("x"), Rel(3), tt_app(Rel(3), [Rel(1), Rel(1)])),
        ),
      ),
    ),
  )
  let ar_ctx : Array[@kernel.RelDecl] = [
    LocalAssum(tt_na("A"), ty),
    LocalAssum(tt_na("R"), rel(Rel(1))),
  ]
  rew2_t_class(reflexive, ar_ctx, "rew2_t_reflexivity", refl_prop, reflexivity)
  rew2_t_reg("rewrite.prop.Reflexive", ConstRef(reflexive))
  rew2_t_reg("rewrite.prop.reflexivity", ConstRef(reflexivity))
  // Symmetric / symmetry
  let sym_prop : @kernel.Constr = Prod(
    tt_na("x"),
    Rel(2),
    Prod(
      tt_na("y"),
      Rel(3),
      Prod(
        anon,
        tt_app(Rel(3), [Rel(2), Rel(1)]),
        tt_app(Rel(4), [Rel(2), Rel(3)]),
      ),
    ),
  )
  let symmetric = tt_add_def(
    "rew2_t_Symmetric",
    Lambda(tt_na("A"), ty, Lambda(tt_na("R"), rel(Rel(1)), sym_prop)),
  )
  let symmetry = tt_add_def(
    "rew2_t_symmetry",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("R"),
        rel(Rel(1)),
        Lambda(tt_na("H"), tt_app(c(symmetric), [Rel(2), Rel(1)]), Rel(1)),
      ),
    ),
    ty=Prod(
      tt_na("A"),
      ty,
      Prod(
        tt_na("R"),
        rel(Rel(1)),
        Prod(
          tt_na("H"),
          tt_app(c(symmetric), [Rel(2), Rel(1)]),
          @kernel.lift(1, sym_prop),
        ),
      ),
    ),
  )
  rew2_t_class(symmetric, ar_ctx, "rew2_t_symmetry", sym_prop, symmetry)
  rew2_t_reg("rewrite.prop.Symmetric", ConstRef(symmetric))
  rew2_t_reg("rewrite.prop.symmetry", ConstRef(symmetry))
  // Transitive / transitivity
  let trans_prop : @kernel.Constr = Prod(
    tt_na("x"),
    Rel(2),
    Prod(
      tt_na("y"),
      Rel(3),
      Prod(
        tt_na("z"),
        Rel(4),
        Prod(
          anon,
          tt_app(Rel(4), [Rel(3), Rel(2)]),
          Prod(
            anon,
            tt_app(Rel(5), [Rel(3), Rel(2)]),
            tt_app(Rel(6), [Rel(5), Rel(3)]),
          ),
        ),
      ),
    ),
  )
  let transitive = tt_add_def(
    "rew2_t_Transitive",
    Lambda(tt_na("A"), ty, Lambda(tt_na("R"), rel(Rel(1)), trans_prop)),
  )
  let transitivity = tt_add_def(
    "rew2_t_transitivity",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("R"),
        rel(Rel(1)),
        Lambda(tt_na("H"), tt_app(c(transitive), [Rel(2), Rel(1)]), Rel(1)),
      ),
    ),
    ty=Prod(
      tt_na("A"),
      ty,
      Prod(
        tt_na("R"),
        rel(Rel(1)),
        Prod(
          tt_na("H"),
          tt_app(c(transitive), [Rel(2), Rel(1)]),
          @kernel.lift(1, trans_prop),
        ),
      ),
    ),
  )
  rew2_t_class(
    transitive, ar_ctx, "rew2_t_transitivity", trans_prop, transitivity,
  )
  rew2_t_reg("rewrite.prop.Transitive", ConstRef(transitive))
  rew2_t_reg("rewrite.prop.transitivity", ConstRef(transitivity))
  // Classes.Morphisms
  let pointwise = tt_add_def(
    "rew2_t_pointwise_relation",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("B"),
        ty,
        Lambda(
          tt_na("R"),
          rel(Rel(1)),
          Lambda(
            tt_na("f"),
            Prod(anon, Rel(3), Rel(3)),
            Lambda(
              tt_na("g"),
              Prod(anon, Rel(4), Rel(4)),
              Prod(
                tt_na("a"),
                Rel(5),
                tt_app(Rel(4), [
                  tt_app(Rel(3), [Rel(1)]),
                  tt_app(Rel(2), [Rel(1)]),
                ]),
              ),
            ),
          ),
        ),
      ),
    ),
  )
  rew2_t_reg("rewrite.prop.pointwise_relation", ConstRef(pointwise))
  let forall_relation = tt_add_def(
    "rew2_t_forall_relation",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("B"),
        Prod(anon, Rel(1), ty),
        Lambda(
          tt_na("R"),
          Prod(tt_na("a"), Rel(2), rel(tt_app(Rel(2), [Rel(1)]))),
          Lambda(
            tt_na("f"),
            Prod(tt_na("a"), Rel(3), tt_app(Rel(3), [Rel(1)])),
            Lambda(
              tt_na("g"),
              Prod(tt_na("a"), Rel(4), tt_app(Rel(4), [Rel(1)])),
              Prod(
                tt_na("a"),
                Rel(5),
                tt_app(Rel(4), [
                  Rel(1),
                  tt_app(Rel(3), [Rel(1)]),
                  tt_app(Rel(2), [Rel(1)]),
                ]),
              ),
            ),
          ),
        ),
      ),
    ),
  )
  rew2_t_reg("rewrite.prop.forall_relation", ConstRef(forall_relation))
  let respectful = tt_add_def(
    "rew2_t_respectful",
    Lambda(
      tt_na("A"),
      ty,
      Lambda(
        tt_na("B"),
        ty,
        Lambda(
          tt_na("R"),
          rel(Rel(2)),
          Lambda(
            tt_na("R'"),
            rel(Rel(2)),
            Lambda(
              tt_na("f"),
              Prod(anon, Rel(4), Rel(4)),
              Lambda(
                tt_na("g"),
                Prod(anon, Rel(5), Rel(5)),
                Prod(
                  tt_na("x"),
                  Rel(6),
                  Prod(
                    tt_na("y"),
                    Rel(7),
                    Prod(
                      anon,
                      tt_app(Rel(6), [Rel(2), Rel(1)]),
                      tt_app(Rel(6), [
                        tt_app(Rel(5), [Rel(3)]),
                        tt_app(Rel(4), [Rel(2)]),
                      ]),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      ),
    ),
  )
  rew2_t_reg("rewrite.prop.respectful", ConstRef(respectful))
  let forall_def = tt_add_def("rew2_t_forall_def", all_body)
  rew2_t_reg("rewrite.prop.forall_def", ConstRef(forall_def))
  let apply_sub = tt_add_ind(
    "rew2_t_apply_subrelation",
    [],
    prop,
    ["rew2_t_do_subrelation"],
    [Rel(1)],
  )
  rew2_t_reg("rewrite.prop.apply_subrelation", IndRef(apply_sub))
  rew2_t_reg(
    "rewrite.prop.do_subrelation",
    ConstructRef({ ind: apply_sub, idx: 1, }),
  )
  // Proper / ProperProxy
  let amr_ctx : Array[@kernel.RelDecl] = [
    LocalAssum(tt_na("A"), ty),
    LocalAssum(tt_na("R"), rel(Rel(1))),
    LocalAssum(tt_na("m"), Rel(2)),
  ]
  let rmm = tt_app(Rel(2), [Rel(1), Rel(1)])
  let amr_lam = fn(body : @kernel.Constr) -> @kernel.Constr {
    Lambda(
      tt_na("A"),
      ty,
      Lambda(tt_na("R"), rel(Rel(1)), Lambda(tt_na("m"), Rel(2), body)),
    )
  }
  let amr_prod = fn(body : @kernel.Constr) -> @kernel.Constr {
    Prod(
      tt_na("A"),
      ty,
      Prod(tt_na("R"), rel(Rel(1)), Prod(tt_na("m"), Rel(2), body)),
    )
  }
  let proper = tt_add_def("rew2_t_Proper", amr_lam(rmm))
  let proper_cls = tt_app(c(proper), [Rel(3), Rel(2), Rel(1)])
  let proper_prf = tt_add_def(
    "rew2_t_proper_prf",
    amr_lam(Lambda(tt_na("H"), proper_cls, Rel(1))),
    ty=amr_prod(Prod(tt_na("H"), proper_cls, tt_app(Rel(3), [Rel(2), Rel(2)]))),
  )
  rew2_t_class(proper, amr_ctx, "rew2_t_proper_prf", rmm, proper_prf)
  rew2_t_reg("rewrite.prop.Proper", ConstRef(proper))
  rew2_t_reg("rewrite.prop.proper_prf", ConstRef(proper_prf))
  let proxy = tt_add_def("rew2_t_ProperProxy", amr_lam(rmm))
  let proxy_cls = tt_app(c(proxy), [Rel(3), Rel(2), Rel(1)])
  let proxy_prf = tt_add_def(
    "rew2_t_proper_proxy",
    amr_lam(Lambda(tt_na("H"), proxy_cls, Rel(1))),
    ty=amr_prod(Prod(tt_na("H"), proxy_cls, tt_app(Rel(3), [Rel(2), Rel(2)]))),
  )
  rew2_t_class(proxy, amr_ctx, "rew2_t_proper_proxy", rmm, proxy_prf)
  rew2_t_reg("rewrite.prop.ProperProxy", ConstRef(proxy))
  // the test objects
  let nat_prop : @kernel.Constr = Prod(anon, nat, prop)
  let nat_nat : @kernel.Constr = Prod(anon, nat, nat)
  let p = rew2_t_ax("rew2_t_P", nat_prop)
  let f = rew2_t_ax("rew2_t_f", nat_nat)
  let r = rew2_t_ax("rew2_t_R", Prod(anon, nat, Prod(anon, nat, prop)))
  ignore(
    rew2_t_ax(
      "rew2_t_lem",
      Prod(
        tt_na("n"),
        nat,
        tt_eq_nat(tt_app(c(f), [Rel(1)]), tt_app(tt_c("S"), [Rel(1)])),
      ),
    ),
  )
  let eq_nat = tt_app(tt_c("eq"), [nat])
  let flip_impl = tt_app(c(flip), [prop, prop, prop, c(impl_kn)])
  let resp = (
    a : @kernel.Constr,
    b : @kernel.Constr,
    ra : @kernel.Constr,
    rb : @kernel.Constr,
  ) => tt_app(c(respectful), [a, b, ra, rb])
  let proper_inst = (
    name : String,
    a : @kernel.Constr,
    sig_ : @kernel.Constr,
    m : @kernel.Constr,
  ) => {
    let kn = rew2_t_ax(name, tt_app(c(proper), [a, sig_, m]))
    rew2_t_instance(proper, kn)
  }
  proper_inst(
    "rew2_t_P_eq_flip",
    nat_prop,
    resp(nat, prop, eq_nat, flip_impl),
    c(p),
  )
  proper_inst(
    "rew2_t_P_eq_impl",
    nat_prop,
    resp(nat, prop, eq_nat, c(impl_kn)),
    c(p),
  )
  proper_inst("rew2_t_f_eq", nat_nat, resp(nat, nat, eq_nat, eq_nat), c(f))
  proper_inst("rew2_t_S_eq", nat_nat, resp(nat, nat, eq_nat, eq_nat), tt_c("S"))
  proper_inst("rew2_t_f_R", nat_nat, resp(nat, nat, c(r), c(r)), c(f))
  proper_inst(
    "rew2_t_R_R",
    Prod(anon, nat, nat_prop),
    resp(nat, nat_prop, c(r), resp(nat, prop, c(r), flip_impl)),
    c(r),
  )
  // Leibniz equality is symmetric and transitive
  let eq_sym = rew2_t_ax("rew2_t_eq_Sym", tt_app(c(symmetric), [nat, eq_nat]))
  rew2_t_instance(symmetric, eq_sym)
  let eq_trans = rew2_t_ax(
    "rew2_t_eq_Trans",
    tt_app(c(transitive), [nat, eq_nat]),
  )
  rew2_t_instance(transitive, eq_trans)
  // flip impl is transitive (rewriting steps in the goal composed by seq)
  let flip_impl_trans = rew2_t_ax(
    "rew2_t_flip_impl_Trans",
    tt_app(c(transitive), [prop, flip_impl]),
  )
  rew2_t_instance(transitive, flip_impl_trans)
  // partial applications of R (rewriting only its second argument)
  let r_partial = rew2_t_ax(
    "rew2_t_R_partial",
    Prod(
      tt_na("x"),
      nat,
      tt_app(c(proper), [
        nat_prop,
        resp(nat, prop, c(r), flip_impl),
        tt_app(c(r), [Rel(1)]),
      ]),
    ),
  )
  rew2_t_instance(proper, r_partial)
  let r_proxy = rew2_t_ax(
    "rew2_t_R_proxy",
    Prod(tt_na("x"), nat, tt_app(c(proxy), [nat, c(r), Rel(1)])),
  )
  rew2_t_instance(proxy, r_proxy)
  let r_refl = rew2_t_ax("rew2_t_R_refl", tt_app(c(reflexive), [nat, c(r)]))
  rew2_t_instance(reflexive, r_refl)
  let r_sym = rew2_t_ax("rew2_t_R_sym", tt_app(c(symmetric), [nat, c(r)]))
  rew2_t_instance(symmetric, r_sym)
  let r_trans = rew2_t_ax("rew2_t_R_trans", tt_app(c(transitive), [nat, c(r)]))
  rew2_t_instance(transitive, r_trans)
  @library.Global::env()
}

///|
/// [fun _ sigma -> (sigma, (c, NoBindings))]
fn rew2_t_cb(
  c : @kernel.Constr,
) -> @proofs.DelayedOpen[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])] {
  (_, sigma) => (sigma, (c, NoBindings))
}

///|
/// [forall x y : nat, x = y -> concl] where [concl] may use [x] (Rel 3)
/// and [y] (Rel 2).
fn rew2_t_xy_goal(concl : @kernel.Constr) -> @kernel.Constr raise {
  let nat = tt_nat()
  Prod(
    tt_na("x"),
    nat,
    Prod(tt_na("y"), nat, Prod(tt_na("H"), tt_eq_nat(Rel(2), Rel(1)), concl)),
  )
}

///|
test "rewrite: setoid_rewrite with Leibniz equality in the goal" {
  ignore(rew2_t_setup())
  let p = tt_c("rew2_t_P")
  // forall x y, x = y -> P y -> P x
  let goal = rew2_t_xy_goal(
    Prod(tt_na("Hp"), tt_app(p, [Rel(2)]), tt_app(p, [Rel(4)])),
  )
  let pr = tt_start(goal)
  let pr = tt_run(pr, @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.cl_rewrite_clause(
      rew2_t_cb(@engine.mk_var("H")),
      true,
      AllOccurrences,
      None,
    ),
  )
  inspect(
    tt_goals(pr),
    content="x : nat, y : nat, H : (eq nat x y), Hp : (rew2_t_P y) |- (rew2_t_P y)",
  )
  let pr = tt_run(pr, @tactics.assumption())
  inspect(tt_goals(pr), content="")
  // the proof term applies the Proper instance (found by resolution) to
  // the rewriting lemma
  let term = tt_term(pr)
  assert_true(term.contains("rew2_t_P_eq_flip"))
  // the proof is well typed
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  ignore(@pretyping.check(env, sigma, tt_term_constr(pr), goal))
}

///|
test "rewrite: setoid_rewrite right to left and in a hypothesis" {
  ignore(rew2_t_setup())
  let p = tt_c("rew2_t_P")
  // forall x y, x = y -> P x -> P y
  let goal = rew2_t_xy_goal(
    Prod(tt_na("Hp"), tt_app(p, [Rel(3)]), tt_app(p, [Rel(3)])),
  )
  let pr = tt_start(goal)
  let pr = tt_run(pr, @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.cl_rewrite_clause(
      rew2_t_cb(@engine.mk_var("H")),
      true,
      AllOccurrences,
      Some("Hp"),
    ),
  )
  inspect(
    tt_goals(pr),
    content="x : nat, y : nat, H : (eq nat x y), Hp : (rew2_t_P y) |- (rew2_t_P y)",
  )
  let pr = tt_run(pr, @tactics.assumption())
  inspect(tt_goals(pr), content="")
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  ignore(@pretyping.check(env, sigma, tt_term_constr(pr), goal))
  // right to left in the goal: P x becomes P y ... from H : x = y, <- H
  // rewrites y into x
  let goal2 = rew2_t_xy_goal(tt_app(p, [Rel(2)]))
  let pr = tt_start(goal2)
  let pr = tt_run(pr, @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.cl_rewrite_clause(
      rew2_t_cb(@engine.mk_var("H")),
      false,
      AllOccurrences,
      None,
    ),
  )
  inspect(
    tt_goals(pr),
    content="x : nat, y : nat, H : (eq nat x y) |- (rew2_t_P x)",
  )
}

///|
test "rewrite: setoid_rewrite errors" {
  ignore(rew2_t_setup())
  let p = tt_c("rew2_t_P")
  // forall x y, x = y -> P O: nothing to rewrite
  let pr = tt_start(rew2_t_xy_goal(tt_app(p, [tt_num(0)])))
  let pr = tt_run(pr, @tactics.intros())
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          pr,
          @tactics.cl_rewrite_clause(
            rew2_t_cb(@engine.mk_var("H")),
            true,
            AllOccurrences,
            None,
          ),
        ),
      )
    }),
    content="Tactic failure: setoid rewrite failed: Nothing to rewrite.",
  )
  // the lemma is not a relation
  inspect(
    tt_err(() => {
      ignore(
        tt_run(
          pr,
          @tactics.cl_rewrite_clause(
            rew2_t_cb(@engine.mk_var("x")),
            true,
            AllOccurrences,
            None,
          ),
        ),
      )
    }),
    content="Cannot find a relation to rewrite.",
  )
}

///|
test "rewrite: setoid_rewrite under a morphism for a declared relation" {
  ignore(rew2_t_setup())
  let nat = tt_nat()
  let r = tt_c("rew2_t_R")
  let f = tt_c("rew2_t_f")
  // forall x y, R x y -> R (f x) (f y)
  let goal : @kernel.Constr = Prod(
    tt_na("x"),
    nat,
    Prod(
      tt_na("y"),
      nat,
      Prod(
        tt_na("H"),
        tt_app(r, [Rel(2), Rel(1)]),
        tt_app(r, [tt_app(f, [Rel(3)]), tt_app(f, [Rel(2)])]),
      ),
    ),
  )
  let pr = tt_start(goal)
  let pr = tt_run(pr, @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.cl_rewrite_clause(
      rew2_t_cb(@engine.mk_var("H")),
      true,
      AllOccurrences,
      None,
    ),
  )
  inspect(
    tt_goals(pr),
    content="x : nat, y : nat, H : (rew2_t_R x y) |- (rew2_t_R (rew2_t_f y) (rew2_t_f y))",
  )
  // the proof uses the Proper instances of R and f
  let pr = tt_run(pr, @tactics.reflexivity())
  inspect(tt_goals(pr), content="")
  let term = tt_term(pr)
  assert_true(term.contains("rew2_t_f_R"))
  assert_true(term.contains("rew2_t_R_R"))
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  ignore(@pretyping.check(env, sigma, tt_term_constr(pr), goal))
  // the same with "rewrite" on a setoid relation (general_s_rewrite, called
  // by Equality for relations other than eq), right to left
  let pr = tt_start(goal)
  let pr = tt_run(pr, @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.general_s_rewrite(
      None,
      false,
      AllOccurrences,
      (@engine.mk_var("H"), NoBindings),
      new_goals=@list.List([]),
    ),
  )
  inspect(
    tt_goals(pr),
    content="x : nat, y : nat, H : (rew2_t_R x y) |- (rew2_t_R (rew2_t_f x) (rew2_t_f x))",
  )
  let pr = tt_run(pr, @tactics.reflexivity())
  inspect(tt_goals(pr), content="")
  ignore(@pretyping.check(env, sigma, tt_term_constr(pr), goal))
  // left to right
  let pr = tt_start(goal)
  let pr = tt_run(pr, @tactics.intros())
  let pr = tt_run(
    pr,
    @tactics.general_s_rewrite(
      None,
      true,
      AllOccurrences,
      (@engine.mk_var("H"), NoBindings),
      new_goals=@list.List([]),
    ),
  )
  inspect(
    tt_goals(pr),
    content="x : nat, y : nat, H : (rew2_t_R x y) |- (rew2_t_R (rew2_t_f y) (rew2_t_f y))",
  )
}

///|
test "rewrite: setoid reflexivity, symmetry, transitivity" {
  ignore(rew2_t_setup())
  let r = tt_c("rew2_t_R")
  let rn = (a : Int32, b : Int32) => tt_app(r, [tt_num(a), tt_num(b)])
  // reflexivity (Tactics falls back to setoid_reflexivity)
  let pr = tt_run(tt_start(rn(2, 2)), @tactics.reflexivity())
  inspect(tt_goals(pr), content="")
  inspect(
    tt_term(pr),
    content="(rew2_t_reflexivity nat rew2_t_R rew2_t_R_refl (S (S O)))",
  )
  // symmetry
  let pr = tt_run(tt_start(rn(1, 2)), @tactics.symmetry())
  inspect(tt_goals(pr), content=" |- (rew2_t_R (S (S O)) (S O))")
  // transitivity
  let pr = tt_run(tt_start(rn(1, 2)), @tactics.transitivity(tt_num(3)))
  inspect(
    tt_goals(pr),
    content=(
      #| |- (rew2_t_R (S O) (S (S (S O))))
      #| |- (rew2_t_R (S (S (S O))) (S (S O)))
    ),
  )
  // etransitivity
  let pr = tt_run(tt_start(rn(1, 2)), @tactics.setoid_transitivity(None))
  inspect(
    tt_goals(pr),
    content=(
      #| |- (rew2_t_R (S O) ?y)
      #| |- (rew2_t_R ?y (S (S O)))
    ),
  )
  // symmetry in a hypothesis
  let pr = tt_start(Prod(tt_na("H"), rn(1, 2), rn(2, 1)))
  let pr = tt_run(pr, @tactics.intros())
  let pr = tt_run(pr, @tactics.setoid_symmetry_in("H"))
  inspect(
    tt_goals(pr),
    content="H : (rew2_t_R (S (S O)) (S O)) |- (rew2_t_R (S (S O)) (S O))",
  )
  let pr = tt_run(pr, @tactics.assumption())
  inspect(tt_goals(pr), content="")
  // get_reflexive_proof
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, c) = @tactics.get_reflexive_proof(env, sigma, tt_nat(), r)
  inspect(
    @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, c)),
    content="(rew2_t_reflexivity nat rew2_t_R rew2_t_R_refl)",
  )
}

///|
test "rewrite: setoid_reflexivity on an undeclared relation" {
  ignore(rew2_t_setup())
  let le = tt_c("le")
  let pr = tt_start(tt_app(le, [tt_num(1), tt_num(1)]))
  inspect(
    tt_err(() => ignore(tt_run(pr, @tactics.reflexivity()))),
    content=" The relation le is not a declared reflexive relation. Maybe you need to require the Corelib.Classes.RelationClasses library",
  )
}

///|
fn rew2_t_strat(s : @tactics.Strategy) -> String raise {
  let p = tt_c("rew2_t_P")
  let f = tt_c("rew2_t_f")
  // P (f (f O))
  let pr = tt_start(tt_app(p, [tt_app(f, [tt_app(f, [tt_num(0)])])]))
  let pr = tt_run(pr, @tactics.cl_rewrite_clause_strat(s, None))
  tt_goals(pr)
}

///|
test "rewrite: rewrite_strat strategies" {
  ignore(rew2_t_setup())
  let lem : @proofs.DelayedOpenConstr = (_, sigma) => {
    (sigma, tt_c("rew2_t_lem"))
  }
  let lemmas = @tactics.Strategies::lemmas(@list.List([(lem, true, None)]))
  inspect(
    rew2_t_strat(@tactics.Strategies::outermost(lemmas)),
    content=" |- (rew2_t_P (S (rew2_t_f O)))",
  )
  inspect(
    rew2_t_strat(@tactics.Strategies::innermost(lemmas)),
    content=" |- (rew2_t_P (rew2_t_f (S O)))",
  )
  inspect(
    rew2_t_strat(@tactics.Strategies::topdown(lemmas)),
    content=" |- (rew2_t_P (S (S O)))",
  )
  inspect(
    rew2_t_strat(@tactics.Strategies::bottomup(lemmas)),
    content=" |- (rew2_t_P (S (S O)))",
  )
  inspect(
    rew2_t_strat(
      @tactics.Strategies::seq(
        @tactics.Strategies::outermost(lemmas),
        @tactics.Strategies::outermost(lemmas),
      ),
    ),
    content=" |- (rew2_t_P (S (S O)))",
  )
  inspect(
    rew2_t_strat(
      @tactics.Strategies::repeat(@tactics.Strategies::outermost(lemmas)),
    ),
    content=" |- (rew2_t_P (S (S O)))",
  )
  // the identity leaves the goal unchanged; fail fails
  inspect(
    rew2_t_strat(@tactics.Strategies::id()),
    content=" |- (rew2_t_P (rew2_t_f (rew2_t_f O)))",
  )
  inspect(
    tt_err(() => ignore(rew2_t_strat(@tactics.Strategies::fail()))),
    content="Tactic failure: setoid rewrite failed: Nothing to rewrite.",
  )
  // setoid_rewrite with occurrences: only the second instance of the lemma
  let pr = tt_start(
    tt_app(tt_c("rew2_t_P"), [
      tt_app(tt_c("rew2_t_f"), [tt_app(tt_c("rew2_t_f"), [tt_num(0)])]),
    ]),
  )
  let pr = tt_run(
    pr,
    @tactics.cl_rewrite_clause(
      rew2_t_cb(tt_c("rew2_t_lem")),
      true,
      OnlyOccurrences(@list.List([2])),
      None,
    ),
  )
  inspect(tt_goals(pr), content=" |- (rew2_t_P (rew2_t_f (S O)))")
}
