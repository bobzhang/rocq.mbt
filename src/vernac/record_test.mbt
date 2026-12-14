// Tests for record.mbt / record_part2.mbt: Record/Structure/Class
// declarations parsed with the vernacular grammar, converted to
// [Record.Ast.t] as [Vernacentries.vernac_record] /
// [preprocess_defclass] do (without attributes), and declared with
// [definition_structure]. [rect_setup name] starts the compilation unit
// [name] and declares
//   Inductive nat : Set := O : nat | S : nat -> nat.
//   Inductive eq (A : Set) (x : A) : A -> Prop := eq_refl : eq A x x.

///|
fn rect_na(s : String) -> @kernel.BinderAnnot {
  { name: Name(s), relevance: Relevant, }
}

///|
fn rect_ind(
  dp : @kernel.DirPath,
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
  rect_push(dp, name, IndRef(ind))
  for i, c in cons {
    rect_push(dp, c, ConstructRef({ ind, idx: i + 1, }))
  }
  ind
}

///|
fn rect_push(
  dp : @kernel.DirPath,
  name : String,
  gr : @kernel.GlobRef,
) -> Unit raise {
  @library.Nametab::push(Until(1), @library.make_path(dp, name), gr)
}

///|
fn rect_setup(name : String) -> Unit raise {
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  rect_arrow_notation()
  let set = @kernel.mk_set
  let prop = @kernel.mk_prop
  ignore(
    rect_ind(dp, "nat", [], set, ["O", "S"], [
      Rel(1),
      Prod(rect_na("n"), Rel(1), Rel(2)),
    ]),
  )
  ignore(
    rect_ind(
      dp,
      "eq",
      [LocalAssum(rect_na("A"), set), LocalAssum(rect_na("x"), Rel(1))],
      Prod({ name: Anonymous, relevance: Relevant, }, Rel(2), prop),
      ["eq_refl"],
      [App(Rel(3), [Rel(2), Rel(1), Rel(1)])],
    ),
  )
}

///|
/// [Notation "A -> B" := (forall (_ : A), B)] (Init.Notations), for the
/// printing of non-dependent products.
fn rect_arrow_notation() -> Unit raise {
  guard rect_parse_control(
      "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
    ).v.expr
    is VernacSynterp(VernacReservedNotation(infix, d)) else {
    fail("Reserved Notation")
  }
  @vernac.add_reserved_notation(local_=false, infix~, d)
  guard rect_parse_control("Notation \"A -> B\" := (forall (_ : A), B).").v.expr
    is VernacSynterp(VernacNotation(infix, decl)) else {
    fail("Notation")
  }
  let d = @vernac.add_notation_syntax(local_=false, infix~, None, decl)
  @vernac.add_notation_interpretation(local_=false, @library.Global::env(), d)
}

///|
fn rect_parse_control(s : String) -> @vernac.VernacControl raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
}

///|
fn rect_parse(s : String) -> @vernac.SynpureVernacExpr raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some({ v: { expr: VernacSynPure(e), .. }, .. }) => e
    _ => fail("\{s}: not a synpure command")
  }
}

///|
/// The projection flags of a field without attributes
/// ([Vernacentries.check_proj_flags]).
fn rect_proj_flags(
  f : @vernac.RecordFieldAttrUnparsed,
) -> @vernac.RecordProjectionFlags {
  let pf_coercion : @vernac.RecordCoercionFlags? = match f.rfu_coercion {
    AddCoercion => Some({ coe_local: false, coe_reversible: true, })
    NoCoercion => None
  }
  let pf_instance : @vernac.RecordInstanceFlags? = match f.rfu_instance {
    BackInstance =>
      Some({ inst_locality: Export, inst_priority: f.rfu_priority, })
    NoInstance => None
  }
  { pf_coercion, pf_instance, pf_canonical: true, }
}

///|
/// [vernac_record] / [preprocess_defclass] on a parsed [Record],
/// [Structure] or [Class] command.
fn rect_records(
  s : String,
) -> (@vernac.InductiveKind, @list.List[@vernac.RecordAst]) raise {
  guard rect_parse(s) is VernacInductive(kind, indl) else {
    fail("\{s}: not an inductive")
  }
  let records = indl.map(p => {
    let (((is_coercion, (name, _)), (binders, _), sort, body), _) = p
    match body {
      RecordDecl(nameopt, cfs, ido) => {
        let idbuild = match nameopt {
          None => name.map(id => "Build_" + id)
          Some(lid) => lid
        }
        let cfs = cfs.map(c => (c.0, rect_proj_flags(c.1), c.1.rfu_notation))
        @vernac.RecordAst::{
          name,
          is_coercion,
          binders,
          cfs,
          idbuild,
          sort,
          default_inhabitant_id: ido.map(i => i.v),
        }
      }
      Constructors(More(((_, rf_coercion, rf_instance), (lid, ce)), tail=Empty)) => {
        let f = (
          @vernac.LocalDeclExpr::AssumExpr(
            @lib.CAst::make(loc?=lid.loc, @kernel.Name::Name(lid.v)),
            @list.List([]),
            ce,
          ),
          rect_proj_flags({
            rfu_attrs: @list.List([]),
            rfu_coercion: rf_coercion,
            rfu_instance: rf_instance,
            rfu_priority: None,
            rfu_notation: @list.List([]),
          }),
          @list.List([]),
        )
        @vernac.RecordAst::{
          name,
          is_coercion,
          binders,
          cfs: @list.List([f]),
          idbuild: name,
          sort,
          default_inhabitant_id: None,
        }
      }
      _ => abort("rect_records: unexpected inductive body")
    }
  })
  // [preprocess_record]: a class with fields is a record class
  let kind : @vernac.InductiveKind = match (kind, indl) {
    (Class(_), More(((_, _, _, RecordDecl(_, _, _)), _), ..)) => Class(false)
    _ => kind
  }
  (kind, records)
}

///|
fn rect_flags(
  poly~ : Bool = false,
  schemes~ : @vernac.DeclareSchemes = NoSchemes,
) -> @vernac.ComInductiveFlags {
  {
    poly: @engine.PolyFlags::of_univ_poly(poly),
    template: None,
    finite: BiFinite,
    mode: None,
    schemes,
  }
}

///|
/// Declares the records of [s].
fn rect_declare(
  s : String,
  primitive_proj~ : Bool = false,
  poly~ : Bool = false,
) -> @list.List[@kernel.GlobRef] raise {
  let (kind, records) = rect_records(s)
  @vernac.definition_structure(
    flags=rect_flags(poly~),
    None,
    kind,
    primitive_proj~,
    records,
  )
}

///|
fn rect_pr(c : @kernel.Constr) -> String raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @lib.string_of_ppcmds(@printing.pr_lconstr_env(env, sigma, c))
}

///|
fn rect_locate(s : String) -> @kernel.GlobRef raise {
  @library.Nametab::global(@library.qualid_of_string(s))
}

///|
fn rect_const(s : String) -> @kernel.Constant raise {
  guard rect_locate(s) is ConstRef(kn) else { fail("\{s}: not a constant") }
  kn
}

///|
/// The type of the constant [s], printed.
fn rect_type(s : String) -> String raise {
  let env = @library.Global::env()
  rect_pr(env.lookup_constant(rect_const(s)).const_type)
}

///|
/// The name of the [skip+1]-th product binder of the type of the constant
/// [s] (the inhabitant of the record in the type of a projection).
fn rect_binder(s : String, skip~ : Int32 = 0) -> String raise {
  let env = @library.Global::env()
  let mut t = env.lookup_constant(rect_const(s)).const_type
  for _ in 0..<skip {
    guard t is Prod(_, _, b) else { fail("\{s}: not a product") }
    t = b
  }
  match t {
    Prod({ name: Name(x), .. }, _, _) => x
    _ => fail("\{s}: no named binder")
  }
}

///|
/// The body of the constant [s].
fn rect_body(s : String) -> @kernel.Constr raise {
  let env = @library.Global::env()
  guard env.lookup_constant(rect_const(s)).const_body is Def(c) else {
    fail("\{s}: no body")
  }
  c
}

///|
/// The error message raised by [f].
fn rect_err(f : () -> Unit raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
  } noraise {
    _ => "no error"
  }
}

///|
/// Runs [f] and returns the warnings it printed.
fn rect_warnings(f : () -> Unit raise) -> Array[String] raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Warning, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  f()
  msgs
}

///|
test "record: canonical_inhabitant_id" {
  // [Unicode.lowercase_first_char] keeps only the first character
  assert_eq(@vernac.canonical_inhabitant_id(isclass=false, "Point"), "p")
  assert_eq(@vernac.canonical_inhabitant_id(isclass=false, "ABC"), "a")
  assert_eq(@vernac.canonical_inhabitant_id(isclass=false, "Élan"), "é")
  assert_eq(@vernac.canonical_inhabitant_id(isclass=true, "Point"), "Point")
}

///|
test "record: non-primitive record with projections" {
  rect_setup("RecA")
  let inds = rect_declare(
    "Record R (A : Set) := mkR { f1 : A ; f2 : eq A f1 f1 ; f3 := f1 }.",
  )
  guard inds.to_array() is [IndRef(ind)] else { fail("one inductive") }
  let env = @library.Global::env()
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  assert_true(mip.mind_record is FakeRecord)
  assert_eq(mip.mind_consnames, ["mkR"])
  // the projections, as constants
  assert_eq(rect_type("f1"), "forall A : Set, R A -> A")
  assert_eq(
    rect_type("f2"),
    "forall (A : Set) (r : R A), eq A (f1 A r) (f1 A r)",
  )
  assert_eq(rect_type("f3"), "forall A : Set, R A -> A")
  // a non-primitive projection is a match
  guard rect_body("f1") is Lambda(_, _, Lambda(_, _, Case(_, _, _, _, _, _, _))) else {
    fail("f1: not a match")
  }
  // the structure
  guard @pretyping.Structure::find(env, ind) is Some(s) else {
    fail("no structure")
  }
  assert_eq(s.nparams, 1)
  let projs = s.projections.to_array()
  assert_eq(projs.map(p => p.proj_name), [Name("f1"), Name("f2"), Name("f3")])
  assert_eq(projs.map(p => p.proj_true), [true, true, false])
  assert_eq(projs.map(p => p.proj_canonical), [true, true, true])
  assert_eq(projs.map(p => p.proj_body), [
    Some(rect_const("f1")),
    Some(rect_const("f2")),
    Some(rect_const("f3")),
  ])
}

///|
test "record: primitive record" {
  rect_setup("RecB")
  let inds = rect_declare(
    "Record P := { p1 : nat ; p2 : eq nat p1 p1 }.",
    primitive_proj=true,
  )
  guard inds.to_array() is [IndRef(ind)] else { fail("one inductive") }
  let env = @library.Global::env()
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  guard mip.mind_record is PrimRecord(id~, projections~, ..) else {
    fail("not a primitive record")
  }
  assert_eq(id, "p")
  assert_eq(projections, ["p1", "p2"])
  assert_eq(mip.mind_consnames, ["Build_P"])
  guard rect_body("p1") is Lambda(_, _, Proj(p, _, Rel(1))) else {
    fail("p1: not a primitive projection")
  }
  assert_eq(p.repr.arg, 0)
  assert_eq(rect_type("p2"), "forall p : P, eq nat (p1 p) (p1 p)")
}

///|
test "record: Structure with an explicit inhabitant name and a name clash" {
  rect_setup("RecC")
  // [n] is bound in the type of [g]: the inhabitant is renamed [n0]
  ignore(rect_declare("Structure n := { g : forall n : nat, nat }."))
  assert_eq(rect_type("g"), "n -> nat -> nat")
  assert_eq(rect_binder("g"), "n0")
  // [as x]
  ignore(rect_declare("Structure s := { h : nat } as x."))
  assert_eq(rect_binder("h"), "x")
  // the inhabitant is used in the type of a dependent field
  ignore(rect_declare("Structure u := { k : nat ; l : eq nat k k }."))
  assert_eq(rect_type("l"), "forall u : u, eq nat (k u) (k u)")
}

///|
test "record: non-definable projections" {
  rect_setup("RecD")
  // a Prop record with informative fields: warnings
  let w = rect_warnings(() => {
    ignore(
      rect_declare(
        "Record sq : Prop := { x : nat ; y : eq nat x O ; z : eq nat x x }.",
      ),
    )
  })
  // as upstream, a projection is listed once per occurrence
  assert_eq(w, [
    "x cannot be defined because it is informative and sq is not.\n[cannot-define-projection,records,default]",
    "y cannot be defined because the projection x was not defined.\n[cannot-define-projection,records,default]",
    "z cannot be defined because the projections x, x were not defined.\n[cannot-define-projection,records,default]",
  ])
  let env = @library.Global::env()
  guard rect_locate("sq") is IndRef(ind) else { fail("sq") }
  guard @pretyping.Structure::find(env, ind) is Some(s) else {
    fail("no structure")
  }
  assert_eq(s.projections.to_array().map(p => p.proj_body), [None, None, None])
  // ... and an error when the projection is a coercion
  assert_eq(
    rect_err(() => ignore(rect_declare("Record sq2 : Prop := { z :> nat }."))),
    "z cannot be defined because it is informative and sq2 is not.",
  )
}

///|
test "record: errors" {
  rect_setup("RecE")
  assert_eq(
    rect_err(() => ignore(rect_declare("Record T := { a : nat ; a : nat }."))),
    "Two objects have the same name \"a\".",
  )
  assert_eq(
    rect_err(() => ignore(rect_declare("Record T := T { a : nat }."))),
    "Two objects have the same name \"T\".",
  )
  assert_eq(
    rect_err(() => ignore(rect_declare("Record T (_ : nat) := { a : nat }."))),
    "Record parameters must be named.",
  )
  assert_eq(
    rect_err(() => ignore(rect_declare("Record T : nat := { a : nat }."))),
    "Sort expected.",
  )
}

///|
test "record: Class as a record and definitional class" {
  rect_setup("RecF")
  // [Create HintDb typeclass_instances discriminated.] (Init.Tactics)
  if !@tactics.current_db_names().contains(@tactics.typeclasses_db) {
    @tactics.create_hint_db(
      false, @tactics.typeclasses_db, @kernel.transparent_state_full, true,
    )
  }
  ignore(rect_declare("Class C (A : Set) := { m : A ; m2 : nat }."))
  let c = rect_locate("C")
  guard c is IndRef(_) else { fail("C") }
  assert_true(@pretyping.is_class(@library.Global::env(), c))
  // the inhabitant of a class is named after the class
  assert_eq(rect_type("m"), "forall A : Set, C A -> A")
  assert_eq(rect_binder("m", skip=1), "C")
  // definitional class
  ignore(rect_declare("Class D (A : Set) := d : A."))
  let dref = rect_locate("D")
  guard dref is ConstRef(_) else { fail("D") }
  assert_true(@pretyping.is_class(@library.Global::env(), dref))
  assert_eq(rect_type("D"), "Set -> Set")
  assert_eq(rect_type("d"), "forall A : Set, D A -> A")
  assert_eq(rect_binder("d", skip=1), "D")
  // Existing Class
  let w = rect_warnings(() => @vernac.declare_existing_class(dref))
  assert_eq(w, [
    "D is already declared as a typeclass.\n[already-existing-class,automation,default]",
  ])
  assert_eq(
    rect_err(() => @vernac.declare_existing_class(rect_locate("O"))),
    "Unsupported class type, only constants and inductives are allowed.",
  )
  let natref = rect_locate("nat")
  @vernac.declare_existing_class(natref)
  assert_true(@pretyping.is_class(@library.Global::env(), natref))
}

///|
/// [Inductive name : Set := cname : lc] as a non-primitive record (no
/// parameters), added directly to the global environment.
fn rect_record_mind(
  name : String,
  cname : String,
  lc : @kernel.Constr,
) -> @kernel.Inductive raise {
  let e : @kernel.MutualInductiveEntry = {
    mind_entry_record: Some(None),
    mind_entry_finite: BiFinite,
    mind_entry_params: { decls: @list.List([]), },
    mind_entry_inds: [
      {
        mind_entry_typename: name,
        mind_entry_arity: @kernel.mk_set,
        mind_entry_consnames: [cname],
        mind_entry_lc: [lc],
      },
    ],
    mind_entry_universes: Monomorphic_ind_entry,
    mind_entry_variance: None,
    mind_entry_private: None,
  }
  let (kn, _) = @library.Global::add_mind(name, e)
  { mind: kn, idx: 0, }
}

///|
test "record: Internal.declare_projections and anonymous fields" {
  rect_setup("RecG")
  let flags : @vernac.RecordProjectionFlags = {
    pf_coercion: None,
    pf_instance: None,
    pf_canonical: true,
  }
  let no_impls : @list.List[@interp.ManualImplicits] = @list.List([
    @list.List([]),
    @list.List([]),
  ])
  guard rect_locate("nat") is IndRef(nat_ind) else { fail("nat") }
  guard rect_locate("eq") is IndRef(eq_ind) else { fail("eq") }
  let nat = @kernel.mk_ind(nat_ind)
  // mkT : forall (_ : nat) (f : eq nat <the anonymous field> ..), T
  let t = rect_record_mind(
    "T",
    "mkT",
    Prod(
      { name: Anonymous, relevance: Relevant, },
      nat,
      Prod(
        rect_na("f"),
        App(@kernel.mk_ind(eq_ind), [nat, Rel(1), Rel(1)]),
        Rel(3),
      ),
    ),
  )
  assert_eq(
    rect_err(() => {
      ignore(
        @vernac.RecordInternal::declare_projections(
          t,
          kind=StructureComponent,
          inhabitant_id="t",
          @list.List([flags, flags]),
          no_impls,
        ),
      )
    }),
    "Field f depends on the 1st field which has no name.",
  )
  // mkU : forall (_ : nat) (g : nat), U: the anonymous field is skipped
  let u = rect_record_mind(
    "U",
    "mkU",
    Prod(
      { name: Anonymous, relevance: Relevant, },
      nat,
      Prod(rect_na("g"), nat, Rel(3)),
    ),
  )
  rect_push(@kernel.DirPath::make(["RecG"]), "U", IndRef(u))
  let projs = @vernac.RecordInternal::declare_projections(
    u,
    kind=StructureComponent,
    inhabitant_id="u",
    @list.List([flags, flags]),
    no_impls,
  )
  assert_eq(projs.to_array().map(p => p.proj_name), [Anonymous, Name("g")])
  assert_eq(projs.to_array().map(p => p.proj_body is Some(_)), [false, true])
  assert_eq(rect_type("g"), "U -> nat")
  let env = @library.Global::env()
  assert_true(@pretyping.Structure::find(env, u) is None)
  @vernac.RecordInternal::declare_structure_entry(
    @pretyping.Structure::make(env, u, projs),
  )
  assert_true(@pretyping.Structure::find(@library.Global::env(), u) is Some(_))
}
