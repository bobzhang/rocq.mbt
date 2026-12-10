// Tests of com_hints.mbt: [Hint] commands parsed with the vernacular
// grammar, interpreted by [interp_hints] and added to a hint database as
// [vernac_hints] does. The helpers of com_assumption_test.mbt ([casst_]) and
// com_coercion_test.mbt ([ccoet_]) are shared.

///|
let chintt_db : String = "chintt_db"

///|
fn chintt_setup(name : String) -> Unit raise {
  ignore(casst_fresh(name))
  if !@tactics.current_db_names().contains(chintt_db) {
    @tactics.create_hint_db(
      false, chintt_db, @kernel.transparent_state_full, true,
    )
  }
  casst_run(
    "Parameters (A : Set) (a : A) (f : forall _ : A, A) (Q : forall _ : Set, Set).",
  )
  ccoet_define("D", "A")
  ignore(ccoet_inductive("bool", ["true", "false"]))
}

///|
/// [Hint ...] interpreted and added to its databases.
fn chintt_hint(s : String) -> Unit raise {
  match casst_parse(s) {
    VernacHints(dbs, h) => {
      let entry = @vernac.interp_hints(poly=@engine.PolyFlags::default(), h)
      @tactics.add_hints(locality=SuperGlobal, dbs, entry)
    }
    _ => fail("\{s}: not a Hint command")
  }
}

///|
fn chintt_print() -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @lib.string_of_ppcmds(@tactics.pr_hint_db_by_name(env, sigma, chintt_db))
}

///|
test "com_hints: Hint Resolve, Immediate, Constructors" {
  chintt_setup("ChintT1")
  chintt_hint("Hint Resolve f : chintt_db.")
  chintt_hint("Hint Resolve a | 3 : chintt_db.")
  chintt_hint("Hint Immediate a : chintt_db.")
  chintt_hint("Hint Constructors bool : chintt_db.")
  inspect(
    chintt_print(),
    content=(
      #|Discriminated database
      #|Unfoldable variable definitions: all
      #|Unfoldable constant definitions: all
      #|Unfoldable projection definitions: all
      #|Cut: emp
      #|For any goal ->   
      #|For A ->   simple apply a ; trivial (cost 1, pattern A, id 0)
      #|           simple apply f (cost 1, pattern A, id 0)
      #|           exact a (cost 3, pattern A, id 0)
      #|For bool ->   exact false (cost 0, pattern bool, id 0)
      #|              exact true (cost 0, pattern bool, id 0)
      #|
    ),
  )
}

///|
test "com_hints: Hint Unfold, Opaque, Mode" {
  chintt_setup("ChintT2")
  chintt_hint("Hint Unfold D : chintt_db.")
  let d = match casst_global("D") {
    ConstRef(kn) => kn
    _ => fail("D")
  }
  let db = @tactics.searchtable_map(chintt_db)
  let (_, csts, _) = db.unfolds()
  assert_true(csts.contains(d))
  chintt_hint("Hint Opaque D : chintt_db.")
  let db = @tactics.searchtable_map(chintt_db)
  assert_false(db.transparent_state().is_transparent_constant(d))
  chintt_hint("Hint Transparent D : chintt_db.")
  let db = @tactics.searchtable_map(chintt_db)
  assert_true(db.transparent_state().is_transparent_constant(d))
  chintt_hint("Hint Mode Q + : chintt_db.")
  let db = @tactics.searchtable_map(chintt_db)
  assert_true(db.modes().modes.get(casst_global("Q")) is Some(_))
}

///|
test "com_hints: arbitrary terms are not hints" {
  chintt_setup("ChintT3")
  inspect(
    casst_err(() => chintt_hint("Hint Resolve (fun x : A => x) : chintt_db.")),
    content=(
      #|Declaring arbitrary terms as hints is forbidden. You must declare a toplevel
      #|constant instead.
    ),
  )
  // the lenient syntax: an explicit application without arguments
  chintt_hint("Hint Resolve @f : chintt_db.")
  inspect(
    casst_err(() => chintt_hint("Hint Unfold f : chintt_db.")),
    content=(
      #|no error
    ),
  )
}

///|
test "com_hints: Hint Resolve -> and <- on an iff lemma" {
  chintt_setup("ChintT4")
  // and : Prop -> Prop -> Prop, iff A B := and (A -> B) (B -> A), and the
  // projections proj1 / proj2 registered as core.iff.*
  casst_run("Parameter and : forall (_ : Prop) (_ : Prop), Prop.")
  casst_run(
    "Parameters (proj1 : forall (A B : Prop) (_ : and A B), A) (proj2 : forall (A B : Prop) (_ : and A B), B).",
  )
  let and_ = match casst_global("and") {
    ConstRef(kn) => @kernel.mk_const(kn)
    _ => fail("and")
  }
  let prop = @kernel.mk_prop
  let (iff, _) = @vernac.declare_global(
    coe=NoCoercion,
    try_assum_as_instance=false,
    local_=ImportDefaultBehavior,
    kind=IsDefinition(Definition),
    univs=ccoet_mono_univs(),
    impargs=@list.List([]),
    inline=NoInline,
    name=@lib.CAst::make("iff"),
    Some(
      Lambda(
        clst_na("A"),
        prop,
        Lambda(
          clst_na("B"),
          prop,
          @kernel.mk_app(and_, [
            Prod(clst_na("a"), Rel(2), Rel(2)),
            Prod(clst_na("b"), Rel(1), Rel(3)),
          ]),
        ),
      ),
    ),
    Prod(clst_na("A"), prop, Prod(clst_na("B"), prop, prop)),
  )
  @library.register_ref(SuperGlobal, "core.iff.type", iff)
  @library.register_ref(SuperGlobal, "core.iff.proj1", casst_global("proj1"))
  @library.register_ref(SuperGlobal, "core.iff.proj2", casst_global("proj2"))
  casst_run("Parameters (P R : Prop) (pr : forall n : A, iff P R).")
  chintt_hint("Hint Resolve -> pr : chintt_db.")
  chintt_hint("Hint Resolve <- pr 2 : chintt_db.")
  inspect(
    casst_type("pr_proj_l2r"),
    content=(
      #|forall (_ : A) (_ : P), R
    ),
  )
  inspect(
    clst_body("pr_proj_l2r"),
    content=(
      #|fun n : A => proj1 (forall _ : P, R) (forall _ : R, P) (pr n)
    ),
  )
  inspect(
    casst_type("pr_proj_r2l"),
    content=(
      #|forall (_ : A) (_ : R), P
    ),
  )
  inspect(
    chintt_print(),
    content=(
      #|Discriminated database
      #|Unfoldable variable definitions: all
      #|Unfoldable constant definitions: all
      #|Unfoldable projection definitions: all
      #|Cut: emp
      #|For any goal ->   
      #|For P ->   simple apply pr_proj_r2l (cost 2, pattern P, id 0)
      #|For R ->   simple apply pr_proj_l2r (cost 2, pattern R, id 0)
      #|
    ),
  )
}
