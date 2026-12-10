// Tests of the exported part of vernacentries.mbt / vernacentries_part2.mbt
// (vernac/vernacentries.ml, lines 1-1460): the validation of inductive and
// record declarations ([preprocess_inductive_decl]), the definition
// attributes ([DefAttributes]) and [universe_subgraph]. Sentences are
// parsed with the real grammar.

///|
fn ve_t_parse(s : String) -> @vernac.VernacControl raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
}

///|
fn ve_t_err(e : Error) -> String {
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
/// Start a fresh compilation unit [name].
fn ve_t_fresh(name : String) -> @kernel.DirPath raise {
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @library.Lib::start_compilation(dp, MPfile(dp))
  ignore(@library.Global::start_library(dp))
  dp
}

///|
/// [preprocess_inductive_decl] on the parsed [Inductive]/[Record]/...
/// sentence [s].
fn ve_t_preprocess(s : String) -> @vernac.PreprocessedMindDecl raise {
  let v = ve_t_parse(s)
  guard v.v.expr is VernacSynPure(VernacInductive(kind, indl)) else {
    fail("\{s}: not an inductive")
  }
  @vernac.preprocess_inductive_decl(atts=v.v.attrs, kind, indl)
}

///|
/// The error raised by [ve_t_preprocess s].
fn ve_t_preprocess_err(s : String) -> String raise {
  ignore(ve_t_preprocess(s) catch { e => return ve_t_err(e) })
  fail("\{s}: no error")
}

///|
test "vernacentries: preprocess_inductive_decl errors" {
  ignore(ve_t_fresh("VeT1"))
  inspect(
    ve_t_preprocess_err("Inductive I := C | D with J := { a : I }."),
    content="Mixed record-inductive definitions are not allowed.",
  )
  inspect(
    ve_t_preprocess_err("Record R := C | D."),
    content="The Record keyword is for types defined using the syntax { ... }.",
  )
  inspect(
    ve_t_preprocess_err("Structure R := C."),
    content="The Record keyword is for types defined using the syntax { ... }.",
  )
  inspect(
    ve_t_preprocess_err("Class C := A | B."),
    content="Inductive classes not supported.",
  )
  inspect(
    ve_t_preprocess_err("Variant R := { a : R }."),
    content="The Variant keyword does not support syntax { ... }.",
  )
  inspect(
    ve_t_preprocess_err("Record R := { a : R } where \"'X'\" := R."),
    content="\"where\" clause not supported for records.",
  )
  inspect(
    ve_t_preprocess_err("Inductive I := C with J@{u} := D."),
    content="Universe binders must be on the first inductive of the block.",
  )
  inspect(
    ve_t_preprocess_err("Inductive > I := C."),
    content="Variant types do not handle the \"> Name\" syntax, which is reserved for records. Use the \":>\" syntax on constructors instead.",
  )
  inspect(
    ve_t_preprocess_err("Record R (A : Type) | := { a : A }."),
    content="Records do not support the \"|\" syntax.",
  )
  inspect(
    ve_t_preprocess_err("Class C (A : Type) | := m : A."),
    content="Definitional classes do not support the \"|\" syntax.",
  )
  inspect(
    ve_t_preprocess_err("Class > C (A : Type) := m : A."),
    content="Definitional classes do not support the \">\" syntax.",
  )
  inspect(
    ve_t_preprocess_err("Record R := { a : R | 2 }."),
    content="Priority not allowed without \"::\".",
  )
}

///|
test "vernacentries: preprocess_inductive_decl results" {
  ignore(ve_t_fresh("VeT2"))
  // a definitional class: one record with a single canonical field
  guard ve_t_preprocess("Class C (A : Type) := m : A.")
    is Record({ kind: Class(true), primitive_proj: false, records, flags, .. }) else {
    fail("definitional class")
  }
  assert_true(flags.schemes is NoSchemes)
  assert_true(flags.finite is BiFinite)
  guard records is More(r, tail=Empty) else { fail("one record") }
  inspect(r.name.v, content="C")
  inspect(r.idbuild.v, content="Build_C")
  guard r.cfs is More((AssumExpr({ v: Name(m), .. }, _, _), pf, _), tail=Empty) else {
    fail("one field")
  }
  inspect(m, content="m")
  assert_true(pf.pf_canonical)
  assert_true(pf.pf_coercion is None && pf.pf_instance is None)
  // an inductive class with fields is a record of kind [Class false]
  guard ve_t_preprocess("Class D (A : Type) := { d1 : A ; d2 :: C A }.")
    is Record({ kind: Class(false), records: More(r, tail=Empty), .. }) else {
    fail("record class")
  }
  guard r.cfs is More(_, tail=More((_, pf, _), tail=Empty)) else {
    fail("two fields")
  }
  guard pf.pf_instance is Some({ inst_locality: Export, inst_priority: None, }) else {
    fail("instance field")
  }
  // a record with a coercion field and an explicit constructor name
  guard ve_t_preprocess(
      "#[projections(primitive)] Record P := mk { p :> Type }.",
    )
    is Record(
      { kind: Record, primitive_proj: true, records: More(r, tail=Empty), .. },
    ) else {
    fail("record")
  }
  inspect(r.idbuild.v, content="mk")
  guard r.cfs is More((_, pf, _), tail=Empty) else { fail("one field") }
  guard pf.pf_coercion is Some({ coe_local: false, coe_reversible: true, }) else {
    fail("coercion field")
  }
  // an inductive type: private, with its constructors
  guard ve_t_preprocess("#[private(matching)] Inductive I := C | D : I.")
    is Inductive(
      {
        private_ind: true,
        uniform: NonUniformParameters,
        inductives,
        flags,
        ..
      },
    ) else {
    fail("inductive")
  }
  assert_true(flags.finite is Finite)
  assert_true(flags.schemes is DefaultSchemes)
  guard inductives is More(((id, _, _, cstrs), Empty), tail=Empty) else {
    fail("one inductive")
  }
  inspect(id.v, content="I")
  inspect(cstrs.length(), content="2")
  guard ve_t_preprocess("CoInductive S := cons : forall _ : S, S.")
    is Inductive({ flags: { finite: CoFinite, .. }, private_ind: false, .. }) else {
    fail("coinductive")
  }
}

///|
test "vernacentries: record field attributes" {
  ignore(ve_t_fresh("VeT3"))
  inspect(
    ve_t_preprocess_err("Record R := { #[local] a : R }."),
    content=(
      #|This command does not support this attribute: local.
      #|[unsupported-attributes,parsing,default]
    ),
  )
  inspect(
    ve_t_preprocess_err("Record R := { #[export] a :> R }."),
    content=(
      #|This command does not support this attribute: export (without ::).
      #|[unsupported-attributes,parsing,default]
    ),
  )
  inspect(
    ve_t_preprocess_err("Record R := { #[reversible] a : R }."),
    content=(
      #|This command does not support this attribute: reversible.
      #|[unsupported-attributes,parsing,default]
    ),
  )
  guard ve_t_preprocess(
      "Record R := { #[local, reversible=no] a :> R ; #[global] b :: R | 3 }.",
    )
    is Record({ records: More(r, tail=Empty), .. }) else {
    fail("record")
  }
  guard r.cfs is More((_, pa, _), tail=More((_, pb, _), tail=Empty)) else {
    fail("two fields")
  }
  guard pa.pf_coercion is Some({ coe_local: true, coe_reversible: false, }) else {
    fail("local coercion")
  }
  guard pb.pf_instance
    is Some({ inst_locality: SuperGlobal, inst_priority: Some(3), }) else {
    fail("global instance")
  }
}

///|
/// [DefAttributes.parse] on the attributes of the parsed sentence [s].
fn ve_t_def_atts(
  discharge? : (@vernac.Discharge, String, String),
  mayseal? : Bool,
  s : String,
) -> @vernac.DefAttributes raise {
  @vernac.DefAttributes::parse(discharge?, mayseal?, ve_t_parse(s).v.attrs)
}

///|
fn ve_t_def_atts_err(
  discharge? : (@vernac.Discharge, String, String),
  mayseal? : Bool,
  s : String,
) -> String raise {
  ignore(
    ve_t_def_atts(discharge?, mayseal?, s) catch {
      e => return ve_t_err(e)
    },
  )
  fail("\{s}: no error")
}

///|
test "vernacentries: DefAttributes" {
  ignore(ve_t_fresh("VeT4"))
  let a = ve_t_def_atts("#[local, program] Definition x := x.")
  assert_true(a.program && a.locality is Some(true))
  assert_true(a.scope is Global(ImportNeedQualified))
  assert_true(!a.sealed_ && a.clearbody is None && !a.reversible)
  let a = ve_t_def_atts("Definition x := x.")
  assert_true(a.scope is Global(ImportDefaultBehavior) && a.locality is None)
  let a = ve_t_def_atts(mayseal=true, "#[sealed] Definition x := x.")
  assert_true(a.sealed_)
  let a = ve_t_def_atts(mayseal=true, "#[defined] Definition x := x.")
  assert_true(!a.sealed_)
  inspect(
    ve_t_def_atts_err(mayseal=false, "#[sealed] Definition x := x."),
    content=(
      #|Attribute sealed is not supported by this command when it opens a proof.
      #|Terminate the proof with Qed instead.
    ),
  )
  inspect(
    ve_t_def_atts_err(mayseal=false, "#[defined] Definition x := x."),
    content=(
      #|Attribute defined is not supported by this command when it opens a proof.
      #|Terminate the proof with Defined instead.
    ),
  )
  inspect(
    ve_t_def_atts_err("#[sealed] Definition x := x."),
    content=(
      #|This command does not support this attribute: sealed.
      #|[unsupported-attributes,parsing,default]
    ),
  )
  // [Let] outside sections
  let dis = (@vernac.Discharge::DoDischarge, "Let", "Local Definition")
  inspect(
    ve_t_def_atts_err(discharge=dis, "Definition x := x."),
    content="Use of Let outside sections behaves as Local Definition.\n[declaration-outside-section,vernacular,default]",
  )
  inspect(
    ve_t_def_atts_err(discharge=dis, "#[local] Definition x := x."),
    content="Local not allowed in this case",
  )
  inspect(
    ve_t_def_atts_err(discharge=dis, "#[global] Definition x := x."),
    content="Global not allowed in this case",
  )
  inspect(
    ve_t_def_atts_err(discharge=dis, "#[clearbody] Definition x := x."),
    content="Cannot use attribute clearbody outside sections.",
  )
  inspect(
    ve_t_def_atts_err("#[clearbody] Definition x := x."),
    content=(
      #|This command does not support this attribute: clearbody.
      #|[unsupported-attributes,parsing,default]
    ),
  )
}

///|
test "vernacentries: universe_subgraph errors" {
  ignore(ve_t_fresh("VeT5"))
  let univ = @library.Global::universes()
  let err = (l : @list.List[@vernac.DebugUnivName]) => {
    ignore(@vernac.universe_subgraph(l, univ) catch { e => return ve_t_err(e) })
    "no error"
  }
  inspect(
    err(@list.singleton(NamedUniv(@library.qualid_of_ident("nope")))),
    content="Undeclared universe nope.",
  )
  inspect(
    err(@list.singleton(RawUniv(@lib.CAst::make("Foo.Bar")))),
    content="Invalid raw universe.",
  )
  inspect(
    err(@list.singleton(RawUniv(@lib.CAst::make("Foo:x1")))),
    content="Invalid raw universe.",
  )
  inspect(
    err(@list.singleton(RawUniv(@lib.CAst::make("Foo:1:2")))),
    content="Invalid raw universe.",
  )
  inspect(
    err(@list.singleton(RawUniv(@lib.CAst::make("Foo.Bar:12")))),
    content="Undeclared universe Foo.Bar:12.",
  )
  // the empty subgraph only has Set
  let g = @vernac.universe_subgraph(@list.List([]), univ)
  inspect(g.domain().length(), content="1")
}
