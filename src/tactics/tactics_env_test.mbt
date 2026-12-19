// Shared test environment for the src/tactics tests. [tt_setup()] starts
// the compilation unit [TacticsTest] (once per test process; if another
// test already started a unit, it is reused) and declares, in the global
// environment, the name table and Rocqlib (with the usual [core.*] /
// [num.*] registrations):
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive bool : Set := true | false.
//   Inductive unit : Set := tt.
//   Inductive list (A : Set) : Set := nil | cons : A -> list A -> list A.
//   Inductive True : Prop := I.
//   Inductive False : Prop := .
//   Inductive eq (A : Type@{u}) (x : A) : A -> Prop := eq_refl : eq A x x.
//   Inductive and (A B : Prop) : Prop := conj : A -> B -> and A B.
//   Inductive or (A B : Prop) : Prop := or_introl : A -> .. | or_intror : B -> ..
//   Inductive ex (A : Type@{u}) (P : A -> Prop) : Prop :=
//     ex_intro : forall x, P x -> ex A P.
//   Inductive sumbool (A B : Prop) : Set := left : A -> .. | right : B -> ..
//   Inductive le (n : nat) : nat -> Prop :=
//     le_n : le n n | le_S : forall m, le n m -> le n (S m).
//   Definition not (A : Prop) := A -> False.
//   Fixpoint plus (n m : nat) : nat := match n with O => m | S p => S (plus p m) end.
//   Definition eq_sym, eq_trans, f_equal (via eq_ind).
// and the default elimination schemes of every inductive, as the
// [Inductive] command does (X_rect/X_ind/X_rec/X_sind, dependent for the
// types in Set, non-dependent for the propositions; only _ind/_sind for
// [or], [ex] and [le] which have no large elimination).
// [Global.set_indices_matter false] as the toplevel does by default.
// Tests may declare more objects but must use names unique to the test.

///|
let tt_started : Ref[Bool] = Ref(false)

///|
let tt_univ : Ref[@kernel.Universe?] = Ref(None)

///|
fn tt_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn tt_anon() -> @kernel.BinderAnnot {
  { name: Anonymous, relevance: Relevant, }
}

///|
fn tt_dp() -> @kernel.DirPath {
  @library.Lib::library_dp()
}

///|
fn tt_push(name : String, gr : @kernel.GlobRef) -> Unit raise {
  @library.Nametab::push(Until(1), @library.make_path(tt_dp(), name), gr)
}

///|
fn tt_register(s : String, gr : @kernel.GlobRef) -> Unit raise {
  @library.register_ref(SuperGlobal, s, gr)
}

///|
/// [Type@{u}] for the global universe [u] of the test library.
fn tt_type_u() -> @kernel.Constr {
  match tt_univ.val {
    Some(u) => @kernel.mk_type(u)
    None => abort("tt_type_u: tt_setup() not run")
  }
}

///|
/// Declares a one-inductive monomorphic block and pushes the names of the
/// type and of its constructors; returns the inductive.
fn tt_add_ind(
  name : String,
  params : Array[@kernel.RelDecl],
  arity : @kernel.Constr,
  cons : Array[String],
  lc : Array[@kernel.Constr],
) -> @kernel.Inductive raise {
  let e : @kernel.MutualInductiveEntry = {
    mind_entry_record: None,
    mind_entry_finite: Finite,
    mind_entry_params: @kernel.RelContext::of_oldest_first(params),
    mind_entry_inds: [
      {
        mind_entry_typename: name,
        mind_entry_arity: arity,
        mind_entry_consnames: cons,
        mind_entry_lc: lc,
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (kn, _) = @library.Global::add_mind(name, e)
  let ind : @kernel.Inductive = { mind: kn, idx: 0, }
  tt_push(name, IndRef(ind))
  for i, c in cons {
    tt_push(c, ConstructRef({ ind, idx: i + 1, }))
  }
  ind
}

///|
/// Declares a transparent monomorphic definition (type inferred unless
/// given).
fn tt_add_def(
  name : String,
  body : @kernel.Constr,
  ty? : @kernel.Constr,
) -> @kernel.Constant raise {
  let kn = @library.Global::add_constant(
    name,
    DefinitionEntry({
      definition_entry_body: body,
      definition_entry_secctx: None,
      definition_entry_type: ty,
      definition_entry_universes: Monomorphic_entry,
      definition_entry_inline_code: false,
    }),
  )
  tt_push(name, ConstRef(kn))
  kn
}

///|
let tt_mono : @engine.PolyFlags = @engine.PolyFlags::of_univ_poly(false)

///|
/// The default schemes of the [Inductive] command.
fn tt_default_schemes(
  name : String,
  ind : @kernel.Inductive,
  is_prop : Bool,
  large : Bool,
) -> Unit raise {
  let dep = !is_prop
  let kinds : Array[(@engine.QualityOrSet, String)] = if large {
    [
      (@engine.quality_or_set_qtype, "_rect"),
      (@engine.quality_or_set_prop, "_ind"),
      (QSet, "_rec"),
      (@engine.quality_or_set_sprop, "_sind"),
    ]
  } else {
    [
      (@engine.quality_or_set_prop, "_ind"),
      (@engine.quality_or_set_sprop, "_sind"),
    ]
  }
  for k in kinds {
    @tactics.define_individual_scheme(
      poly=tt_mono,
      @tactics.elim_scheme(dep~, to_kind=k.0),
      Some(name + k.1),
      ind,
    )
  }
}

///|
/// [match n return nat with O => o | S p => s end] (in [s], Rel 1 = p).
fn tt_nat_case(
  nat_ind : @kernel.Inductive,
  scrut : @kernel.Constr,
  o_branch : @kernel.Constr,
  s_branch : @kernel.Constr,
) -> @kernel.Constr {
  Case(
    {
      ind: nat_ind,
      npar: 0,
      cstr_ndecls: [0, 1],
      cstr_nargs: [0, 1],
      style: MatchStyle,
    },
    @kernel.empty_instance,
    [],
    { names: [tt_anon()], body: @kernel.mk_ind(nat_ind), relevance: Relevant, },
    NoInvert,
    scrut,
    [{ names: [], body: o_branch, }, { names: [tt_na("p")], body: s_branch, }],
  )
}

///|
/// Start the test library and declare the objects listed above; returns
/// the global environment.
fn tt_setup() -> @kernel.Env raise {
  if !tt_started.val {
    tt_started.val = true
    if @library.Lib::library_dp() == @kernel.DirPath::dummy() {
      let dp = @kernel.DirPath::make(["TacticsTest"])
      @library.Lib::init()
      @library.Lib::start_compilation(dp, MPfile(dp))
      ignore(@library.Global::start_library(dp))
    }
    @library.Global::set_indices_matter(false)
    let u = @engine.new_univ_global()
    let lu = @kernel.Level::make(u)
    @library.Global::push_context_set(@kernel.ContextSet::singleton(lu))
    tt_univ.val = Some(@kernel.Universe::make(lu))
    let set = @kernel.mk_set
    let prop = @kernel.mk_prop
    // nat
    let nat_ind = tt_add_ind("nat", [], set, ["O", "S"], [
      Rel(1),
      Prod(tt_na("n"), Rel(1), Rel(2)),
    ])
    let nat = @kernel.mk_ind(nat_ind)
    let s_c = @kernel.mk_construct({ ind: nat_ind, idx: 2, })
    tt_register("core.nat.type", IndRef(nat_ind))
    tt_register("core.nat.O", ConstructRef({ ind: nat_ind, idx: 1, }))
    tt_register("core.nat.S", ConstructRef({ ind: nat_ind, idx: 2, }))
    tt_register("num.nat.type", IndRef(nat_ind))
    tt_register("num.nat.O", ConstructRef({ ind: nat_ind, idx: 1, }))
    tt_register("num.nat.S", ConstructRef({ ind: nat_ind, idx: 2, }))
    // bool
    let bool_ind = tt_add_ind("bool", [], set, ["true", "false"], [
      Rel(1),
      Rel(1),
    ])
    tt_register("core.bool.type", IndRef(bool_ind))
    tt_register("core.bool.true", ConstructRef({ ind: bool_ind, idx: 1, }))
    tt_register("core.bool.false", ConstructRef({ ind: bool_ind, idx: 2, }))
    // unit
    let unit_ind = tt_add_ind("unit", [], set, ["tt"], [Rel(1)])
    tt_register("core.unit.type", IndRef(unit_ind))
    tt_register("core.unit.tt", ConstructRef({ ind: unit_ind, idx: 1, }))
    // list (A : Set) : Set
    let list_ind = tt_add_ind(
      "list",
      [LocalAssum(tt_na("A"), set)],
      set,
      ["nil", "cons"],
      [
        App(Rel(2), [Rel(1)]),
        Prod(
          tt_na("a"),
          Rel(1),
          Prod(tt_na("l"), App(Rel(3), [Rel(2)]), App(Rel(4), [Rel(3)])),
        ),
      ],
    )
    tt_register("core.list.type", IndRef(list_ind))
    tt_register("core.list.nil", ConstructRef({ ind: list_ind, idx: 1, }))
    tt_register("core.list.cons", ConstructRef({ ind: list_ind, idx: 2, }))
    // True, False
    let true_ind = tt_add_ind("True", [], prop, ["I"], [Rel(1)])
    tt_register("core.True.type", IndRef(true_ind))
    tt_register("core.True.I", ConstructRef({ ind: true_ind, idx: 1, }))
    let false_ind = tt_add_ind("False", [], prop, [], [])
    tt_register("core.False.type", IndRef(false_ind))
    // eq (A : Type@{u}) (x : A) : A -> Prop
    let eq_ind = tt_add_ind(
      "eq",
      [LocalAssum(tt_na("A"), tt_type_u()), LocalAssum(tt_na("x"), Rel(1))],
      Prod(tt_anon(), Rel(2), prop),
      ["eq_refl"],
      [App(Rel(3), [Rel(2), Rel(1), Rel(1)])],
    )
    tt_register("core.eq.type", IndRef(eq_ind))
    tt_register("core.eq.refl", ConstructRef({ ind: eq_ind, idx: 1, }))
    // and (A B : Prop) : Prop
    let and_ind = tt_add_ind(
      "and",
      [LocalAssum(tt_na("A"), prop), LocalAssum(tt_na("B"), prop)],
      prop,
      ["conj"],
      [
        Prod(
          tt_anon(),
          Rel(2),
          Prod(tt_anon(), Rel(2), App(Rel(5), [Rel(4), Rel(3)])),
        ),
      ],
    )
    tt_register("core.and.type", IndRef(and_ind))
    tt_register("core.and.conj", ConstructRef({ ind: and_ind, idx: 1, }))
    // or (A B : Prop) : Prop
    let or_ind = tt_add_ind(
      "or",
      [LocalAssum(tt_na("A"), prop), LocalAssum(tt_na("B"), prop)],
      prop,
      ["or_introl", "or_intror"],
      [
        Prod(tt_anon(), Rel(2), App(Rel(4), [Rel(3), Rel(2)])),
        Prod(tt_anon(), Rel(1), App(Rel(4), [Rel(3), Rel(2)])),
      ],
    )
    tt_register("core.or.type", IndRef(or_ind))
    tt_register("core.or.introl", ConstructRef({ ind: or_ind, idx: 1, }))
    tt_register("core.or.intror", ConstructRef({ ind: or_ind, idx: 2, }))
    // ex (A : Type@{u}) (P : A -> Prop) : Prop
    let ex_ind = tt_add_ind(
      "ex",
      [
        LocalAssum(tt_na("A"), tt_type_u()),
        LocalAssum(tt_na("P"), Prod(tt_anon(), Rel(1), prop)),
      ],
      prop,
      ["ex_intro"],
      [
        Prod(
          tt_na("x"),
          Rel(2),
          Prod(tt_anon(), App(Rel(2), [Rel(1)]), App(Rel(5), [Rel(4), Rel(3)])),
        ),
      ],
    )
    tt_register("core.ex.type", IndRef(ex_ind))
    tt_register("core.ex.intro", ConstructRef({ ind: ex_ind, idx: 1, }))
    // sumbool (A B : Prop) : Set
    let sumbool_ind = tt_add_ind(
      "sumbool",
      [LocalAssum(tt_na("A"), prop), LocalAssum(tt_na("B"), prop)],
      set,
      ["left", "right"],
      [
        Prod(tt_anon(), Rel(2), App(Rel(4), [Rel(3), Rel(2)])),
        Prod(tt_anon(), Rel(1), App(Rel(4), [Rel(3), Rel(2)])),
      ],
    )
    tt_register("core.sumbool.type", IndRef(sumbool_ind))
    tt_register(
      "core.sumbool.left",
      ConstructRef({ ind: sumbool_ind, idx: 1, }),
    )
    tt_register(
      "core.sumbool.right",
      ConstructRef({ ind: sumbool_ind, idx: 2, }),
    )
    // le (n : nat) : nat -> Prop
    let le_ind = tt_add_ind(
      "le",
      [LocalAssum(tt_na("n"), nat)],
      Prod(tt_anon(), nat, prop),
      ["le_n", "le_S"],
      [
        App(Rel(2), [Rel(1), Rel(1)]),
        Prod(
          tt_na("m"),
          nat,
          Prod(
            tt_anon(),
            App(Rel(3), [Rel(2), Rel(1)]),
            App(Rel(4), [Rel(3), App(s_c, [Rel(2)])]),
          ),
        ),
      ],
    )
    // default schemes
    tt_default_schemes("nat", nat_ind, false, true)
    tt_default_schemes("bool", bool_ind, false, true)
    tt_default_schemes("unit", unit_ind, false, true)
    tt_default_schemes("list", list_ind, false, true)
    tt_default_schemes("True", true_ind, true, true)
    tt_default_schemes("False", false_ind, true, true)
    tt_default_schemes("eq", eq_ind, true, true)
    tt_default_schemes("and", and_ind, true, true)
    tt_default_schemes("or", or_ind, true, false)
    tt_default_schemes("ex", ex_ind, true, false)
    tt_default_schemes("sumbool", sumbool_ind, false, true)
    tt_default_schemes("le", le_ind, true, false)
    let eq = @kernel.mk_ind(eq_ind)
    let eq_refl = @kernel.mk_construct({ ind: eq_ind, idx: 1, })
    let eq_ind_c = tt_c("eq_ind")
    tt_register("core.eq.ind", tt_ref("eq_ind"))
    tt_register("core.eq.rect", tt_ref("eq_rect"))
    tt_register("core.eq.rec", tt_ref("eq_rec"))
    tt_register("core.False.rect", tt_ref("False_rect"))
    tt_register("core.False.ind", tt_ref("False_ind"))
    // not
    let not_kn = tt_add_def(
      "not",
      Lambda(
        tt_na("A"),
        prop,
        Prod(tt_anon(), Rel(1), @kernel.mk_ind(false_ind)),
      ),
    )
    tt_register("core.not.type", ConstRef(not_kn))
    // plus
    let plus_body : @kernel.Constr = Fix({
      recindxs: [0],
      index: 0,
      decl: {
        names: [tt_na("plus")],
        types: [Prod(tt_na("n"), nat, Prod(tt_na("m"), nat, nat))],
        bodies: [
          // under [plus; n; m]: in the S branch Rel 1 = p, Rel 2 = m,
          // Rel 4 = plus
          Lambda(
            tt_na("n"),
            nat,
            Lambda(
              tt_na("m"),
              nat,
              tt_nat_case(
                nat_ind,
                Rel(2),
                Rel(1),
                App(s_c, [App(Rel(4), [Rel(1), Rel(2)])]),
              ),
            ),
          ),
        ],
      },
    })
    ignore(tt_add_def("plus", plus_body))
    // eq_sym A x y (H : x = y) : y = x
    let tu = tt_type_u()
    let eq_sym_kn = tt_add_def(
      "eq_sym",
      ty=Prod(
        tt_na("A"),
        tu,
        Prod(
          tt_na("x"),
          Rel(1),
          Prod(
            tt_na("y"),
            Rel(2),
            Prod(
              tt_anon(),
              App(eq, [Rel(3), Rel(2), Rel(1)]),
              App(eq, [Rel(4), Rel(2), Rel(3)]),
            ),
          ),
        ),
      ),
      Lambda(
        tt_na("A"),
        tu,
        Lambda(
          tt_na("x"),
          Rel(1),
          Lambda(
            tt_na("y"),
            Rel(2),
            Lambda(
              tt_na("H"),
              App(eq, [Rel(3), Rel(2), Rel(1)]),
              App(eq_ind_c, [
                Rel(4),
                Rel(3),
                Lambda(tt_na("y0"), Rel(4), App(eq, [Rel(5), Rel(1), Rel(4)])),
                App(eq_refl, [Rel(4), Rel(3)]),
                Rel(2),
                Rel(1),
              ]),
            ),
          ),
        ),
      ),
    )
    tt_register("core.eq.sym", ConstRef(eq_sym_kn))
    // eq_trans A x y z (H1 : x = y) (H2 : y = z) : x = z
    let eq_trans_kn = tt_add_def(
      "eq_trans",
      ty=Prod(
        tt_na("A"),
        tu,
        Prod(
          tt_na("x"),
          Rel(1),
          Prod(
            tt_na("y"),
            Rel(2),
            Prod(
              tt_na("z"),
              Rel(3),
              Prod(
                tt_anon(),
                App(eq, [Rel(4), Rel(3), Rel(2)]),
                Prod(
                  tt_anon(),
                  App(eq, [Rel(5), Rel(3), Rel(2)]),
                  App(eq, [Rel(6), Rel(5), Rel(3)]),
                ),
              ),
            ),
          ),
        ),
      ),
      Lambda(
        tt_na("A"),
        tu,
        Lambda(
          tt_na("x"),
          Rel(1),
          Lambda(
            tt_na("y"),
            Rel(2),
            Lambda(
              tt_na("z"),
              Rel(3),
              Lambda(
                tt_na("H1"),
                App(eq, [Rel(4), Rel(3), Rel(2)]),
                Lambda(
                  tt_na("H2"),
                  App(eq, [Rel(5), Rel(3), Rel(2)]),
                  App(eq_ind_c, [
                    Rel(6),
                    Rel(4),
                    Lambda(
                      tt_na("z0"),
                      Rel(6),
                      App(eq, [Rel(7), Rel(6), Rel(1)]),
                    ),
                    Rel(2),
                    Rel(3),
                    Rel(1),
                  ]),
                ),
              ),
            ),
          ),
        ),
      ),
    )
    tt_register("core.eq.trans", ConstRef(eq_trans_kn))
    // f_equal A B (f : A -> B) x y (H : x = y) : f x = f y
    let f_equal_kn = tt_add_def(
      "f_equal",
      ty=Prod(
        tt_na("A"),
        tu,
        Prod(
          tt_na("B"),
          tu,
          Prod(
            tt_na("f"),
            Prod(tt_anon(), Rel(2), Rel(2)),
            Prod(
              tt_na("x"),
              Rel(3),
              Prod(
                tt_na("y"),
                Rel(4),
                Prod(
                  tt_anon(),
                  App(eq, [Rel(5), Rel(2), Rel(1)]),
                  App(eq, [Rel(5), App(Rel(4), [Rel(3)]), App(Rel(4), [Rel(2)])]),
                ),
              ),
            ),
          ),
        ),
      ),
      Lambda(
        tt_na("A"),
        tu,
        Lambda(
          tt_na("B"),
          tu,
          Lambda(
            tt_na("f"),
            Prod(tt_anon(), Rel(2), Rel(2)),
            Lambda(
              tt_na("x"),
              Rel(3),
              Lambda(
                tt_na("y"),
                Rel(4),
                Lambda(
                  tt_na("H"),
                  App(eq, [Rel(5), Rel(2), Rel(1)]),
                  App(eq_ind_c, [
                    Rel(6),
                    Rel(3),
                    Lambda(
                      tt_na("y0"),
                      Rel(6),
                      App(eq, [
                        Rel(6),
                        App(Rel(5), [Rel(4)]),
                        App(Rel(5), [Rel(1)]),
                      ]),
                    ),
                    App(eq_refl, [Rel(5), App(Rel(4), [Rel(3)])]),
                    Rel(2),
                    Rel(1),
                  ]),
                ),
              ),
            ),
          ),
        ),
      ),
    )
    tt_register("core.eq.congr", ConstRef(f_equal_kn))
  }
  @library.Global::env()
}

// Helpers ------------------------------------------------------------------------

///|
/// The global reference named [s] in the test library.
fn tt_ref(s : String) -> @kernel.GlobRef raise {
  @library.Nametab::global(@library.qualid_of_ident(s))
}

///|
/// The (monomorphic) term of the global reference named [s].
fn tt_c(s : String) -> @kernel.Constr raise {
  match tt_ref(s) {
    IndRef(i) => @kernel.mk_ind(i)
    ConstructRef(c) => @kernel.mk_construct(c)
    ConstRef(c) => @kernel.mk_const(c)
    VarRef(id) => @engine.mk_var(id)
  }
}

///|
fn tt_app(f : @kernel.Constr, args : Array[@kernel.Constr]) -> @kernel.Constr {
  @kernel.mk_app(f, args)
}

///|
fn tt_nat() -> @kernel.Constr raise {
  tt_c("nat")
}

///|
/// The numeral [n] as [S (... O)].
fn tt_num(n : Int32) -> @kernel.Constr raise {
  let mut c = tt_c("O")
  for _ in 0..<n {
    c = tt_app(tt_c("S"), [c])
  }
  c
}

///|
/// [@eq nat x y]
fn tt_eq_nat(x : @kernel.Constr, y : @kernel.Constr) -> @kernel.Constr raise {
  tt_app(tt_c("eq"), [tt_nat(), x, y])
}

///|
/// Starts a proof of [goal] (closed, in the global environment).
fn tt_start(goal : @kernel.Constr) -> @proofs.Proof raise {
  let env = tt_setup()
  let sigma = @engine.EvarMap::from_env(env)
  @proofs.Proof::start(
    name="tt_goal",
    poly=tt_mono,
    sigma,
    @list.List::singleton((env, goal)),
  )
}

///|
/// Runs [tac] on the focused goals of [pr].
fn tt_run(
  pr : @proofs.Proof,
  tac : @engine.Tactic[Unit],
) -> @proofs.Proof raise {
  let (pr, _, _) = @proofs.Proof::run_tactic(@library.Global::env(), tac, pr)
  pr
}

///|
/// The message of the error raised by [f], or ["no error"].
fn tt_err(f : () -> Unit raise) -> String {
  f() catch {
    e => return @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  "no error"
}

///|
/// The focused goals of [pr], one per line, as
/// ["h1 : T1, h2 : T2 |- concl"] (hypotheses oldest first).
fn tt_goals(pr : @proofs.Proof) -> String raise {
  let { goals, sigma, .. } = pr.data()
  let lines = []
  for g in goals {
    let (env, concl) = @printing.debug_goal_repr(sigma, g)
    let hyps = env.named_context().to_array().rev()
    let hs = hyps.map(d => {
      let ty = @lib.string_of_ppcmds(
        @printing.pr_econstr_env(env, sigma, d.get_type()),
      )
      match d.get_value() {
        None => d.id() + " : " + ty
        Some(v) =>
          d.id() +
          " := " +
          @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, v)) +
          " : " +
          ty
      }
    })
    let c = @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, concl))
    lines.push(hs.join(", ") + " |- " + c)
  }
  lines.join("\n")
}

///|
/// The (evar-normalised) proof term of [pr], printed.
fn tt_term(pr : @proofs.Proof) -> String raise {
  let { sigma, .. } = pr.data()
  match pr.partial_proof() {
    More(p, tail=Empty) =>
      @lib.string_of_ppcmds(
        @printing.pr_econstr_env(
          @library.Global::env(),
          sigma,
          @engine.nf_evar(sigma, p),
        ),
      )
    _ => abort("tt_term: expected one proof")
  }
}

///|
/// The (evar-normalised) proof term of [pr].
fn tt_term_constr(pr : @proofs.Proof) -> @kernel.Constr {
  let { sigma, .. } = pr.data()
  match pr.partial_proof() {
    More(p, tail=Empty) => @engine.nf_evar(sigma, p)
    _ => abort("tt_term_constr: expected one proof")
  }
}

///|
test "tactics test environment" {
  let env = tt_setup()
  let gr = tt_ref("S")
  guard gr is ConstructRef(_) else { fail("S") }
  // the generated schemes are declared
  guard tt_ref("nat_rect") is ConstRef(_) else { fail("nat_rect") }
  guard tt_ref("eq_ind") is ConstRef(_) else { fail("eq_ind") }
  // the auxiliary definitions are well typed
  let sigma = @engine.EvarMap::from_env(env)
  let (_, t) = @pretyping.type_of(env, sigma, tt_c("eq_sym"))
  inspect(
    @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, t)),
    content="(forall (A : Type) (x y : A) (_ : eq A x y), eq A y x)",
  )
  let (_, t) = @pretyping.type_of(env, sigma, tt_c("f_equal"))
  inspect(
    @lib.string_of_ppcmds(@printing.pr_econstr_env(env, sigma, t)),
    content=(
      #|(forall (A B : Type) (f : forall _ : A, B) (x y : A) (_ : eq A x y),
      #| eq B (f x) (f y))
    ),
  )
}
