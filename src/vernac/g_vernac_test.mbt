// Tests of the vernacular grammar (g_vernac.mlg, g_redexpr.mlg): real
// sentences parsed with the main entry ([Pvernac.main_entry None]) or with
// the exported entries, and the resulting ASTs.

///|
fn gvt_parse(s : String) -> @vernac.VernacControl raise {
  match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
}

///|
fn gvt_pure(s : String) -> @vernac.SynpureVernacExpr raise {
  match gvt_parse(s).v.expr {
    VernacSynPure(e) => e
    VernacSynterp(_) => fail("\{s}: unexpected synterp command")
  }
}

///|
fn gvt_synterp(s : String) -> @vernac.SynterpVernacExpr raise {
  match gvt_parse(s).v.expr {
    VernacSynterp(e) => e
    VernacSynPure(_) => fail("\{s}: unexpected synpure command")
  }
}

///|
fn gvt_qid(q : @library.Qualid) -> String {
  @library.string_of_qualid(q)
}

///|
fn gvt_ref(c : @interp.ConstrExpr) -> String raise {
  match c.v {
    CRef(q, _) => gvt_qid(q)
    _ => fail("not a reference")
  }
}

///|
fn gvt_smart(c : @interp.OrByNotation[@library.Qualid]) -> String raise {
  match c.v {
    AN(q) => gvt_qid(q)
    ByNotation((ntn, _)) => "\"" + ntn + "\""
  }
}

///|
fn gvt_name(n : @lib.CAst[@kernel.Name]) -> String {
  match n.v {
    Name(id) => id
    Anonymous => "_"
  }
}

///|
fn gvt_binder_names(bl : @list.List[@interp.LocalBinderExpr]) -> String {
  let names = []
  for b in bl {
    match b {
      CLocalAssum(nal, _, _, _) =>
        for na in nal {
          names.push(gvt_name(na))
        }
      CLocalDef(na, _, _, _) => names.push(gvt_name(na))
      CLocalPattern(_) => names.push("<pattern>")
    }
  }
  names.join(" ")
}

///|
fn gvt_error(s : String) -> String {
  ignore(
    gvt_parse(s) catch {
      e => return @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
    },
  )
  "no error"
}

///|
test "g_vernac: Definition" {
  guard gvt_pure("Definition foo (x y : nat) : nat := x.")
    is VernacDefinition((NoDischarge, Definition), (na, None), body) else {
    fail("Definition")
  }
  assert_eq(gvt_name(na), "foo")
  guard body is DefineBody(bl, None, c, Some(t)) else { fail("body") }
  assert_eq(gvt_binder_names(bl), "x y")
  assert_eq(gvt_ref(c), "x")
  assert_eq(gvt_ref(t), "nat")
  // A cast body is split into body and type
  guard gvt_pure("Example e := O : nat.")
    is VernacDefinition(
      (NoDischarge, Example),
      _,
      DefineBody(_, None, c, Some(t)),
    ) else {
    fail("Example")
  }
  assert_eq(gvt_ref(c), "O")
  assert_eq(gvt_ref(t), "nat")
  // Eval in the body, and proved bodies
  guard gvt_pure("Definition d := Eval compute in O.")
    is VernacDefinition(_, _, DefineBody(_, Some(Cbv(f)), _, None)) else {
    fail("Eval")
  }
  assert_true(f.r_beta && f.r_delta && f.r_zeta)
  guard gvt_pure("Definition p : True.")
    is VernacDefinition(_, _, ProveBody(@list.Empty, t)) else {
    fail("ProveBody")
  }
  assert_eq(gvt_ref(t), "True")
  guard gvt_pure("Let l := O.") is VernacDefinition((DoDischarge, Let), _, _) else {
    fail("Let")
  }
}

///|
test "g_vernac: Theorem and universe declarations" {
  guard gvt_pure("Theorem t (n : nat) : P n with u : True.")
    is VernacStartTheoremProof(Theorem, l) else {
    fail("Theorem")
  }
  assert_eq(l.length(), 2)
  guard l.nth(1) is Some(((id, None), (@list.Empty, c))) else { fail("with") }
  assert_eq(id.v, "u")
  assert_eq(gvt_ref(c), "True")
  guard gvt_pure("Lemma id@{u v | u < v} (A : Type@{u}) : Type@{v}.")
    is VernacStartTheoremProof(Lemma, More(((id, Some(ud)), _), tail=Empty)) else {
    fail("Lemma")
  }
  assert_eq(id.v, "id")
  assert_eq(ud.univdecl_instance.map(x => x.v).to_array(), ["u", "v"])
  assert_eq(ud.univdecl_univ_constraints.length(), 1)
  assert_false(ud.univdecl_extensible_constraints)
  guard gvt_pure("Corollary c@{s ; u +} : True.")
    is VernacStartTheoremProof(Corollary, More(((_, Some(ud)), _), tail=Empty)) else {
    fail("Corollary")
  }
  assert_eq(ud.univdecl_qualities.map(x => x.v).to_array(), ["s"])
  assert_true(ud.univdecl_extensible_instance)
  assert_true(ud.univdecl_extensible_constraints)
  guard gvt_pure("Constraint u < v, Prop -> s.") is VernacConstraint(cs) else {
    fail("Constraint")
  }
  guard cs.to_array()
    is [UnivCst((_, Lt, _)), ElimCst((CQConstant(QProp), _, _))] else {
    fail("constraints")
  }
}

///|
test "g_vernac: assumptions" {
  guard gvt_pure("Variable A : Type.")
    is VernacAssumption((DoDischarge, Definitional), NoInline, l) else {
    fail("Variable")
  }
  guard l is More((NoCoercion, (More((id, None), tail=Empty), _)), tail=Empty) else {
    fail("assumption")
  }
  assert_eq(id.v, "A")
  guard gvt_pure("Axioms (a b : nat) (f :> nat).")
    is VernacAssumption((NoDischarge, Logical), NoInline, l) else {
    fail("Axioms")
  }
  guard l.to_array() is [(NoCoercion, (ids, _)), (AddCoercion, _)] else {
    fail("assumptions")
  }
  assert_eq(ids.length(), 2)
  guard gvt_pure("Parameter Inline(3) p : nat.")
    is VernacAssumption((NoDischarge, Definitional), InlineAt(3), _) else {
    fail("Parameter Inline")
  }
  guard gvt_pure("Conjecture c : False.")
    is VernacAssumption((NoDischarge, Conjectural), _, _) else {
    fail("Conjecture")
  }
}

///|
test "g_vernac: Inductive with constructors and notations" {
  guard gvt_pure(
      "Inductive nat : Set := O | S (n : nat) : nat where \"n .+1\" := (S n) : nat_scope.",
    )
    is VernacInductive(Inductive_kw, More((ind, ntns), tail=Empty)) else {
    fail("Inductive")
  }
  let ((oc, (id, univs)), (params, extra), sort, body) = ind
  assert_true(oc is NoCoercion)
  assert_eq(id.v, "nat")
  assert_true(univs is None)
  assert_true(params.is_empty())
  assert_true(extra is None)
  guard sort is Some({ v: CSort(_), .. }) else { fail("sort") }
  guard body is Constructors(ctors) else { fail("constructors") }
  let names = ctors.map(c => c.1.0.v).to_array()
  assert_eq(names, ["O", "S"])
  // [S (n : nat) : nat] is [forall (n : nat), nat]
  guard ctors.nth(1) is Some(((_, NoCoercion, NoInstance), (_, t))) else {
    fail("S")
  }
  guard t.v is CProdN(More(CLocalAssum(_, _, _, _), tail=Empty), _) else {
    fail("S type")
  }
  guard ntns is More(ntn, tail=Empty) else { fail("where") }
  assert_eq(ntn.ntn_decl_string.v, "n .+1")
  assert_eq(ntn.ntn_decl_scope, Some("nat_scope"))
  // mutual inductives, parameters, "of" constructors, coinductives
  guard gvt_pure(
      "Inductive even : forall n : nat, Prop := ev0 : even O with odd (n : nat) | p : forall m : nat, Prop := .",
    )
    is VernacInductive(Inductive_kw, More(_, tail=More((ind2, _), tail=Empty))) else {
    fail("mutual")
  }
  let (_, (params2, extra2), _, body2) = ind2
  assert_eq(gvt_binder_names(params2), "n")
  guard extra2 is Some(p) else { fail("extra params") }
  assert_eq(gvt_binder_names(p), "p")
  guard body2 is Constructors(@list.Empty) else { fail("empty") }
  guard gvt_pure("Variant v := A | B of nat & bool.")
    is VernacInductive(
      Variant,
      More((((_, _), _, _, Constructors(cs)), _), tail=Empty),
    ) else {
    fail("Variant")
  }
  guard cs.nth(1) is Some((_, (_, t))) else { fail("B") }
  guard t.v is CProdN(bl, _) else { fail("B type") }
  assert_eq(gvt_binder_names(bl), "_ _")
  guard gvt_pure("CoInductive stream := Cons (n : nat) (s : stream) : stream.")
    is VernacInductive(CoInductive, _) else {
    fail("CoInductive")
  }
}

///|
test "g_vernac: Record and Class" {
  guard gvt_pure(
      "Record point (A : Type) := mk { px :> A ; #[canonical=no] py : A | 2 ; pz := px }.",
    )
    is VernacInductive(Record, More((ind, _), tail=Empty)) else {
    fail("Record")
  }
  let (_, (params, _), _, body) = ind
  assert_eq(gvt_binder_names(params), "A")
  guard body is RecordDecl(Some(mk), fields, None) else { fail("RecordDecl") }
  assert_eq(mk.v, "mk")
  guard fields.to_array()
    is [
      (AssumExpr(px, _, _), f1),
      (AssumExpr(py, _, _), f2),
      (DefExpr(pz, _, b, None), _),
    ] else {
    fail("fields")
  }
  assert_eq(gvt_name(px), "px")
  assert_true(f1.rfu_coercion is AddCoercion)
  assert_eq(gvt_name(py), "py")
  assert_eq(f2.rfu_priority, Some(2))
  assert_eq(f2.rfu_attrs.length(), 1)
  assert_eq(gvt_name(pz), "pz")
  assert_eq(gvt_ref(b), "px")
  guard gvt_pure("Class C (A : Type) := { m : A ; n :: D A }.")
    is VernacInductive(Class(true), More((ind, _), tail=Empty)) else {
    fail("Class")
  }
  guard ind.3 is RecordDecl(None, fields, None) else { fail("Class fields") }
  guard fields.to_array() is [(_, f1), (_, f2)] else { fail("2 fields") }
  assert_true(f1.rfu_instance is NoInstance)
  assert_true(f2.rfu_instance is BackInstance)
  guard gvt_pure("Structure s := { x : nat } as y.")
    is VernacInductive(
      Structure,
      More((((_, _), _, _, RecordDecl(None, _, Some(y))), _), tail=Empty),
    ) else {
    fail("Structure")
  }
  assert_eq(y.v, "y")
  // ":= name {" is a record; a constructor type after it is an error
  assert_eq(
    gvt_error("Inductive t := C { x : nat } : t.").replace_all(
      old="\n",
      new=" ",
    ),
    "Inductive body starting with \":= name {\" is interpreted as a record, use \":= | name {\" for a constructor whose first argument is implicit.",
  )
}

///|
test "g_vernac: Fixpoint and CoFixpoint" {
  guard gvt_pure(
      "Fixpoint plus (n m : nat) {struct n} : nat := match n with O => m | S p => S (plus p m) end with f x := x.",
    )
    is VernacFixpoint(NoDischarge, (orders, recs)) else {
    fail("Fixpoint")
  }
  guard orders.to_array() is [Some({ v: CStructRec(n), .. }), None] else {
    fail("orders")
  }
  assert_eq(n.v, "n")
  guard recs.to_array() is [r1, r2] else { fail("recs") }
  assert_eq(r1.fname.v, "plus")
  assert_eq(gvt_binder_names(r1.binders), "n m")
  assert_eq(gvt_ref(r1.rtype), "nat")
  assert_true(r1.body_def is Some(_))
  assert_eq(r2.fname.v, "f")
  guard r2.rtype.v is CHole(_) else { fail("no type") }
  guard gvt_pure("Let Fixpoint g (n : nat) : nat.")
    is VernacFixpoint(
      DoDischarge,
      (_, More({ body_def: None, .. }, tail=Empty)),
    ) else {
    fail("Let Fixpoint")
  }
  guard gvt_pure("CoFixpoint ones : stream := Cons 1 ones.")
    is VernacCoFixpoint(NoDischarge, More(r, tail=Empty)) else {
    fail("CoFixpoint")
  }
  assert_eq(r.fname.v, "ones")
}

///|
test "g_vernac: Notation, Infix, Abbreviation and scopes" {
  guard gvt_synterp(
      "Notation \"x + y\" := (plus x y) (at level 50, left associativity, y at next level) : nat_scope.",
    )
    is VernacNotation(false, decl) else {
    fail("Notation")
  }
  assert_eq(decl.ntn_decl_string.v, "x + y")
  assert_eq(decl.ntn_decl_scope, Some("nat_scope"))
  guard decl.ntn_decl_modifiers.map(m => m.v).to_array()
    is [
      SetLevel(50),
      SetAssoc(LeftA),
      SetItemLevel(More("y", tail=Empty), None, NextLevel),
    ] else {
    fail("modifiers")
  }
  guard gvt_synterp(
      "Reserved Notation \"[ x ; .. ; y ]\" (x, y at level 99, format \"[ x ; .. ; y ]\", only parsing).",
    )
    is VernacReservedNotation(false, (s, mods)) else {
    fail("Reserved Notation")
  }
  assert_eq(s.v, "[ x ; .. ; y ]")
  guard mods.map(m => m.v).to_array()
    is [
      SetItemLevel(More("x", tail=More("y", tail=Empty)), None, NumLevel(99)),
      SetFormat(TextFormat(_)),
      SetOnlyParsing,
    ] else {
    fail("reserved modifiers")
  }
  guard gvt_synterp("Infix \"++\" := app (at level 60) : list_scope.")
    is VernacNotation(true, _) else {
    fail("Infix")
  }
  guard gvt_pure("Notation succ x := (S x) (only parsing).")
    is VernacAbbreviation(
      id,
      (More("x", tail=Empty), _),
      More({ v: SetOnlyParsing, .. }, tail=Empty),
      Some(_),
    ) else {
    fail("Abbreviation")
  }
  assert_eq(id.v, "succ")
  guard gvt_synterp(
      "Notation \"'λ' x\" := (fun x => x) (x binder, in custom foo at level 3).",
    )
    is VernacNotation(_, decl) else {
    fail("custom")
  }
  guard decl.ntn_decl_modifiers.map(m => m.v).to_array()
    is [SetEntryType("x", ETBinder(true)), SetCustomEntry(q, Some(3))] else {
    fail("custom modifiers")
  }
  assert_eq(gvt_qid(q), "foo")
  guard gvt_pure("Open Scope nat_scope.")
    is VernacOpenCloseScope(true, "nat_scope") else {
    fail("Open Scope")
  }
  guard gvt_pure("Delimit Scope nat_scope with nat.")
    is VernacDelimiters("nat_scope", Some("nat")) else {
    fail("Delimit")
  }
  guard gvt_pure("Bind Scope nat_scope with nat Funclass.")
    is VernacBindScope(
      "nat_scope",
      More(RefClass(_), tail=More(FunClass, tail=Empty)),
    ) else {
    fail("Bind Scope")
  }
  guard gvt_pure("Disable Notation \"_ + _\" (all) : nat_scope.")
    is VernacEnableNotation(
      false,
      Some(Inl("_ + _")),
      None,
      More(EnableNotationAll, tail=Empty),
      Some(NotationInScope("nat_scope")),
    ) else {
    fail("Disable Notation")
  }
  guard gvt_synterp("Declare Custom Entry foo.")
    is VernacDeclareCustomEntry("foo") else {
    fail("Declare Custom Entry")
  }
}

///|
test "g_vernac: sections and modules" {
  guard gvt_synterp("Section S.") is VernacBeginSection(id) else {
    fail("Section")
  }
  assert_eq(id.v, "S")
  // [starredidentreflist_to_expr [a; b]] is [SsUnion (b, a)]
  guard gvt_pure("Collection all := Type* - (a b).")
    is VernacNameSectionHypSet(
      _,
      SsSubstr(SsFwdClose(SsType), SsUnion(SsSingl(b), SsSingl(a))),
    ) else {
    fail("Collection")
  }
  assert_eq(a.v, "a")
  assert_eq(b.v, "b")
  guard gvt_synterp("End S.") is VernacEndSegment(id) else { fail("End") }
  assert_eq(id.v, "S")
  guard gvt_synterp("Module M.")
    is VernacDefineModule(
      None,
      id,
      @list.Empty,
      Check(@list.Empty),
      @list.Empty,
    ) else {
    fail("Module")
  }
  assert_eq(id.v, "M")
  guard gvt_synterp("Module Export N (X : T) <: U := F X <+ G [no inline].")
    is VernacDefineModule(
      Some((Export, None)),
      _,
      More(binder, tail=Empty),
      Check(More(_, tail=Empty)),
      body,
    ) else {
    fail("Module N")
  }
  let (_, idl, (mty, _)) = binder
  assert_eq(idl.map(x => x.v).to_array(), ["X"])
  guard mty.v is CMident(t) else { fail("binder type") }
  assert_eq(gvt_qid(t), "T")
  guard body.to_array()
    is [
      ({ v: CMapply({ v: CMident(f), .. }, x), .. }, DefaultInline),
      (_, NoInline),
    ] else {
    fail("module body")
  }
  assert_eq(gvt_qid(f), "F")
  assert_eq(gvt_qid(x), "X")
  guard gvt_synterp("Module Type T := U with Definition x := O.")
    is VernacDeclareModuleType(
      _,
      _,
      @list.Empty,
      More(({ v: CMwith(_, CWith_Definition(_, None, _)), .. }, _), tail=Empty),
    ) else {
    fail("Module Type")
  }
  guard gvt_synterp("Declare Module D : T.")
    is VernacDeclareModule(None, _, _, _) else {
    fail("Declare Module")
  }
  guard gvt_synterp("Include M <+ N.") is VernacInclude(l) else {
    fail("Include")
  }
  assert_eq(l.length(), 2)
}

///|
test "g_vernac: Require and Import" {
  guard gvt_synterp("Require Import Arith.PeanoNat List.")
    is VernacRequire(None, Some((Import, None)), l) else {
    fail("Require Import")
  }
  guard l.to_array() is [(q1, ImportAll), (q2, ImportAll)] else { fail("libs") }
  assert_eq(gvt_qid(q1), "Arith.PeanoNat")
  assert_eq(gvt_qid(q2), "List")
  guard gvt_synterp("From Stdlib Require Export -(notations) Lists.List.")
    is VernacRequire(Some(ns), Some((Export, Some(cats))), _) else {
    fail("From Require")
  }
  assert_eq(gvt_qid(ns), "Stdlib")
  assert_true(cats.negative)
  assert_eq(cats.import_cats.map(x => x.v).to_array(), ["notations"])
  guard gvt_synterp("Require Lib.") is VernacRequire(None, None, _) else {
    fail("Require")
  }
  guard gvt_synterp("Import M(foo, bar(..)).")
    is VernacImport((Import, None), More((_, ImportNames(ns)), tail=Empty)) else {
    fail("Import filtered")
  }
  guard ns.to_array() is [(_, false), (_, true)] else { fail("filters") }
}

///|
test "g_vernac: queries" {
  guard gvt_pure("Check S O.") is VernacCheckMayEval(None, None, c) else {
    fail("Check")
  }
  guard c.v is CApp(_, _) else { fail("app") }
  guard gvt_pure("Compute 1.") is VernacCheckMayEval(Some(CbvVm(None)), None, _) else {
    fail("Compute")
  }
  guard gvt_pure("Eval cbv beta delta [f] in x.")
    is VernacCheckMayEval(Some(Cbv(flags)), _, _) else {
    fail("Eval")
  }
  assert_true(flags.r_beta && !flags.r_zeta && !flags.r_delta)
  assert_eq(flags.r_const.length(), 1)
  guard gvt_pure("Print nat.")
    is VernacPrint(PrintName(More((q, None), tail=Empty))) else {
    fail("Print")
  }
  assert_eq(gvt_smart(q), "nat")
  guard gvt_pure("Print Module M.") is VernacPrint(PrintModule(_)) else {
    fail("Print Module")
  }
  guard gvt_pure("Print Universes Subgraph (u \"v\") \"file\".")
    is VernacPrint(
      PrintUniverses(
        {
          sort: false,
          subgraph: Some(l),
          with_sources: None,
          file: Some("file"),
        },
      ),
    ) else {
    fail("Print Universes")
  }
  guard l.to_array() is [NamedUniv(_), RawUniv({ v: "v", .. })] else {
    fail("subgraph")
  }
  guard gvt_pure("Print Grammar constr.")
    is VernacPrint(PrintGrammar(flatten=true, ent=More("constr", tail=Empty))) else {
    fail("Print Grammar")
  }
  guard gvt_pure("Print Options.") is VernacPrint(PrintTables) else {
    fail("Print Options")
  }
  guard gvt_pure("About plus@{u}.")
    is VernacPrint(PrintAbout(More((q, Some(unl)), tail=Empty), None)) else {
    fail("About")
  }
  assert_eq(gvt_smart(q), "plus")
  assert_eq(unl.univlevels.length(), 1)
  guard gvt_pure("Locate \"+\".") is VernacLocate(LocateAny(q)) else {
    fail("Locate")
  }
  assert_eq(gvt_smart(q), "\"+\"")
  guard gvt_pure("Locate Library Arith.") is VernacLocate(LocateLibrary(_)) else {
    fail("Locate Library")
  }
  guard gvt_pure("Search nat -bool \"add\" head:S is:Lemma inside M.")
    is VernacSearch(Search(qs), None, SearchInside(More(_, tail=Empty))) else {
    fail("Search")
  }
  guard qs.to_array()
    is [
      (true, SearchLiteral(SearchSubPattern((Anywhere, false), _))),
      (false, SearchLiteral(SearchSubPattern(_, _))),
      (true, SearchLiteral(SearchString((Anywhere, false), "add", None))),
      (true, SearchLiteral(SearchSubPattern((Anywhere, true), _))),
      (true, SearchLiteral(SearchKind((NoDischarge, IsProof(Lemma))))),
    ] else {
    fail("search queries")
  }
  guard gvt_pure("SearchPattern (f _).")
    is VernacSearch(SearchPattern(_), None, SearchOutside(@list.Empty)) else {
    fail("SearchPattern")
  }
}

///|
test "g_vernac: Arguments" {
  guard gvt_pure("Arguments f {A} [B] x%nat / & : simpl never, rename.")
    is VernacArguments(q, args, @list.Empty, mods) else {
    fail("Arguments")
  }
  assert_eq(gvt_smart(q), "f")
  guard args.to_array()
    is [
      RealArg({ name: Name("A"), implicit_status: MaxImplicit, .. }),
      RealArg({ name: Name("B"), implicit_status: NonMaxImplicit, .. }),
      RealArg(
        {
          name: Name("x"),
          implicit_status: Explicit,
          notation_scope: More(_, tail=Empty),
          ..
        },
      ),
      VolatileArg,
      BidiArg,
    ] else {
    fail("argument statuses")
  }
  assert_eq(mods.to_array(), [SimplNeverUnfold, Rename])
  guard gvt_pure("Arguments g !n , [m] : clear implicits and scopes.")
    is VernacArguments(_, args, more, mods) else {
    fail("Arguments 2")
  }
  guard args is More(RealArg({ recarg_like: true, .. }), tail=Empty) else {
    fail("recarg")
  }
  guard more is More(More((Name("m"), NonMaxImplicit), tail=Empty), tail=Empty) else {
    fail("more implicits")
  }
  assert_eq(mods.to_array(), [ClearImplicits, ClearScopes])
}

///|
test "g_vernac: options" {
  guard gvt_synterp("Set Implicit Arguments.")
    is VernacSetOption(false, table, OptionSetTrue) else {
    fail("Set")
  }
  assert_eq(table, ["Implicit", "Arguments"])
  guard gvt_synterp("Unset Printing All.")
    is VernacSetOption(false, ["Printing", "All"], OptionUnset) else {
    fail("Unset")
  }
  guard gvt_synterp("Set Default Timeout 10.")
    is VernacSetOption(false, _, OptionSetInt(10)) else {
    fail("Set int")
  }
  guard gvt_synterp("Set Warnings \"-notation\".")
    is VernacSetOption(false, ["Warnings"], OptionSetString("-notation")) else {
    fail("Set string")
  }
  guard gvt_synterp("Export Set Foo Bar.")
    is VernacSetOption(true, ["Foo", "Bar"], OptionSetTrue) else {
    fail("Export Set")
  }
  guard gvt_pure("Add Search Blacklist \"foo\".")
    is VernacAddOption(
      ["Search", "Blacklist"],
      More(StringRefValue("foo"), tail=Empty),
    ) else {
    fail("Add")
  }
  guard gvt_pure("Test Search Blacklist for \"foo\".") is VernacMemOption(_, _) else {
    fail("Test")
  }
  guard gvt_pure("Print Table Search Blacklist.")
    is VernacPrintOption(["Search", "Blacklist"]) else {
    fail("Print Table")
  }
  guard gvt_synterp("Debug On.")
    is VernacSetOption(false, ["Ltac", "Debug"], OptionSetTrue) else {
    fail("Debug On")
  }
}

///|
test "g_vernac: instances, coercions and other extensions" {
  guard gvt_pure("Instance inst : C nat | 2 := { m := O }.")
    is VernacInstance((na, None), @list.Empty, _, Some((true, body)), info) else {
    fail("Instance")
  }
  assert_eq(gvt_name(na), "inst")
  guard body.v is CRecord(None, More(_, tail=Empty)) else { fail("record") }
  assert_eq(info.hint_priority, Some(2))
  guard gvt_pure("Instance : C nat := c.")
    is VernacInstance((na, None), _, _, Some((false, _)), _) else {
    fail("anonymous Instance")
  }
  assert_eq(gvt_name(na), "_")
  guard gvt_pure("Existing Instances a b | 3.") is VernacExistingInstance(l) else {
    fail("Existing Instances")
  }
  guard l.to_array() is [(_, { hint_priority: Some(3), .. }), (_, _)] else {
    fail("instances")
  }
  guard gvt_pure("Existing Class C.") is VernacExistingClass(_) else {
    fail("Existing Class")
  }
  guard gvt_pure("Coercion f : A >-> Sortclass.")
    is VernacCoercion(q, Some((RefClass(_), SortClass))) else {
    fail("Coercion")
  }
  assert_eq(gvt_smart(q), "f")
  guard gvt_pure("Coercion g := h.")
    is VernacDefinition(
      (NoDischarge, Coercion),
      (na, None),
      DefineBody(_, _, _, _),
    ) else {
    fail("Coercion definition")
  }
  assert_eq(gvt_name(na), "g")
  guard gvt_pure("Canonical Structure s.") is VernacCanonical(_) else {
    fail("Canonical")
  }
  guard gvt_pure("Opaque! f g.")
    is VernacSetOpacity((Opaque, More(_, tail=More(_, tail=Empty))), true) else {
    fail("Opaque")
  }
  guard gvt_pure("Transparent f.") is VernacSetOpacity((Level(0), _), false) else {
    fail("Transparent")
  }
  guard gvt_pure("Strategy 10 [f] expand [g].")
    is VernacSetStrategy(
      More((Level(10), _), tail=More((Expand, _), tail=Empty)),
    ) else {
    fail("Strategy")
  }
  guard gvt_pure("Context {A : Type} (x : A).") is VernacContext(bl) else {
    fail("Context")
  }
  assert_eq(gvt_binder_names(bl), "A x")
  guard gvt_pure("Implicit Types m n : nat.")
    is VernacReserve(More((ids, _), tail=Empty)) else {
    fail("Implicit Types")
  }
  assert_eq(ids.length(), 2)
  guard gvt_pure("Generalizable All Variables.")
    is VernacGeneralizable(Some(@list.Empty)) else {
    fail("Generalizable")
  }
  guard gvt_pure("Generalizable No Variables.") is VernacGeneralizable(None) else {
    fail("Generalizable No")
  }
  guard gvt_pure("Primitive int : Set := #int63_type.")
    is VernacPrimitive(_, OT_type(PT_int63), Some(_)) else {
    fail("Primitive")
  }
  assert_eq(gvt_error("Primitive p := #foo."), "Built-in #foo does not exist.")
  guard gvt_pure(
      "Scheme ind := Induction for nat Sort Prop with Case for bool Sort Type.",
    )
    is VernacScheme(l) else {
    fail("Scheme")
  }
  guard l.to_array()
    is [
      (Some(_), { sch_type: SchemeInduction, .. }),
      (None, { sch_type: SchemeCase, .. }),
    ] else {
    fail("schemes")
  }
  guard gvt_pure("Register foo as core.foo.")
    is VernacRegister(_, RegisterCoqlib(_)) else {
    fail("Register")
  }
  guard gvt_pure("Comments \"a\" 3 x.") is VernacComments(l) else {
    fail("Comments")
  }
  guard l.to_array() is [_, _, CommentConstr(_)] else { fail("comments") }
  guard gvt_pure("Declare Scope my_scope.") is VernacDeclareScope("my_scope") else {
    fail("Declare Scope")
  }
  guard gvt_synterp("Load Verbose \"f.v\".") is VernacLoad(true, "f.v") else {
    fail("Load")
  }
  guard gvt_synterp("Pwd.") is VernacChdir(None) else { fail("Pwd") }
  guard gvt_pure("Reset Initial.") is VernacResetInitial else { fail("Reset") }
  guard gvt_pure("Back 2.") is VernacBack(2) else { fail("Back") }
}

///|
test "g_vernac: attributes and control flags" {
  let v = gvt_parse("#[local, universes(polymorphic=yes)] Definition x := O.")
  guard v.v.attrs.to_array()
    is [
      { v: ("local", VernacFlagEmpty), .. },
      {
        v: (
          "universes",
          VernacFlagList(
            More(
              { v: ("polymorphic", VernacFlagLeaf(FlagQualid(_))), .. },
              tail=Empty,
            ),
          ),
        ),
        ..
      },
    ] else {
    fail("attributes")
  }
  let v = gvt_parse("Local Polymorphic Program Definition x := O.")
  guard v.v.attrs.to_array()
    is [
      { v: ("local", VernacFlagEmpty), .. },
      { v: ("universes", _), .. },
      { v: ("program", VernacFlagEmpty), .. },
    ] else {
    fail("legacy attributes")
  }
  let v = gvt_parse("#[deprecated(since=\"8.0\", note=\"x\")] Notation n := O.")
  guard v.v.attrs
    is More({ v: ("deprecated", VernacFlagList(l)), .. }, tail=Empty) else {
    fail("deprecated")
  }
  guard l.to_array()
    is [
      { v: ("since", VernacFlagLeaf(FlagString("8.0"))), .. },
      { v: ("note", VernacFlagLeaf(FlagString("x"))), .. },
    ] else {
    fail("deprecated payload")
  }
  let v = gvt_parse("Time Fail Timeout 5 Redirect \"out\" Check O.")
  guard v.v.control.map(c => c.v).to_array()
    is [ControlTime, ControlFail, ControlTimeout(5), ControlRedirect("out")] else {
    fail("control flags")
  }
  let v = gvt_parse("AllocLimit 2 Mw Check O.")
  guard v.v.control is More({ v: ControlAllocLimit(2000L), .. }, tail=Empty) else {
    fail("AllocLimit")
  }
  // the end of input
  assert_true(
    @parsing.Procq::parse_string(@vernac.main_entry(None), "") is None,
  )
}

///|
test "g_vernac: proof-mode entries" {
  guard @parsing.Procq::parse_string(@vernac.subprf, "--")
    is VernacBullet(Dash(2)) else {
    fail("bullet")
  }
  guard @parsing.Procq::parse_string(
      @vernac.subprf, "[: transparent abstract using foo ]: {",
    )
    is VernacSubproof(
      AbstractSubproof({ transparent: true, using_: Some("foo"), }),
    ) else {
    fail("abstract subproof")
  }
  let f = @parsing.Procq::parse_string(@vernac.subprf_with_selector, "{")
  guard f(None) is VernacSubproof(GoalSubproof(None)) else { fail("brace") }
  guard @parsing.Procq::parse_string(@vernac.toplevel_selector, "1-2, [x], 4:")
    is SelectList(l) else {
    fail("selector")
  }
  guard l.to_array() is [RangeSelector((1, 2)), IdSelector(_), NthSelector(4)] else {
    fail("ranges")
  }
  guard @parsing.Procq::parse_string(@vernac.toplevel_selector, "all:")
    is SelectAll else {
    fail("all:")
  }
  guard @parsing.Procq::parse_string(
      @vernac.section_subset_expr, "(a + b) - c .",
    )
    is SsSubstr(SsUnion(SsSingl(_), SsSingl(_)), SsSingl({ v: "c", .. })) else {
    fail("section subset")
  }
  guard @parsing.Procq::parse_string(@vernac.section_subset_expr, "a b* Type .")
    is SsUnion(
      SsFwdClose(SsSingl({ v: "b", .. })),
      SsUnion(SsType, SsSingl({ v: "a", .. })),
    ) else {
    fail("starred list")
  }
}

///|
test "g_redexpr: reduction expressions" {
  let p = (s : String) => @parsing.Procq::parse_string(@vernac.red_expr, s)
  guard p("unfold plus at 2, minus") is Unfold(l) else { fail("unfold") }
  guard l.to_array()
    is [(OnlyOccurrences(More(ArgArg(2), tail=Empty)), _), (AllOccurrences, _)] else {
    fail("unfold occurrences")
  }
  guard p("pattern x at - 1 n, y") is Pattern(l) else { fail("pattern") }
  guard l.to_array()
    is [
      (AllOccurrencesBut(More(ArgArg(1), tail=More(ArgVar(_), tail=Empty))), _),
      (AllOccurrences, _),
    ] else {
    fail("pattern occurrences")
  }
  guard p("simpl head -[f] g at 1") is Simpl(flags, Some((_, Inl(_)))) else {
    fail("simpl")
  }
  assert_true(flags.r_strength is Head && flags.r_delta && flags.r_beta)
  guard p("cbn iota zeta") is Cbn(flags) else { fail("cbn") }
  assert_true(flags.r_match && flags.r_fix && flags.r_cofix && flags.r_zeta)
  assert_false(flags.r_beta)
  guard p("lazy head") is Lazy(flags) else { fail("lazy") }
  assert_true(flags.r_strength is Head && flags.r_delta)
  guard p("vm_compute (f x)") is CbvVm(Some((AllOccurrences, Inr(_)))) else {
    fail("vm_compute")
  }
  guard p("fold a b") is Fold(More(_, tail=More(_, tail=Empty))) else {
    fail("fold")
  }
  guard p("hnf") is Hnf else { fail("hnf") }
  guard p("myred") is ExtraRedExpr("myred") else { fail("extra") }
  guard @parsing.Procq::parse_string(@vernac.nat_or_var, "n")
    is ArgVar({ v: "n", .. }) else {
    fail("nat_or_var")
  }
}
