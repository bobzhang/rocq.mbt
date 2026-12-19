// White-box tests of Extraction (extraction.mbt, extraction_part2.mbt):
// small global environments are built through the vernacular (parsed with
// the real grammar and run through [Vernacinterp.interp], with the harness
// of src/plugins/cc/cc_e2e_test.mbt), then the raw MiniML produced by
// [extract_constant], [extraction_extract_inductive], [extract_constant_spec],
// [extract_fixpoint], [extract_constr] and [extract_with_type] (before any
// simplification of Mlutil/Modutil) is printed structurally with the small
// printer below. The expected results follow the OCaml code (the
// simplified versions are checked against upstream's printed extractions
// by the end-to-end tests of the extraction commands).
//
// Printer: [#n] is [MLrel n], [__T] / [__P] are the dummies of [Ktype] /
// [Kprop] (terms and types), ['an] is [Tvar n], ['an'] is [Tvar' n],
// [?n] an unresolved meta, [~x] a [Tmp] identifier; constructors are
// printed [C(args)], cases [(match e : type with | C x y -> e ...)].

///|
struct ExtrE2e {
  mut lst : @vernac.Vernacstate
  mut offset : Int32
}

///|
fn extre2e_loc(loc : @lib.Loc?, start : Int32) -> String {
  match loc {
    Some(loc) => "[\{loc.bp - start}-\{loc.ep - start}] "
    None => ""
  }
}

///|
fn extre2e_no_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  @lib.user_err(
    @lib.str("extraction e2e: no library ") + @lib.str(dp.to_string()),
  )
}

///|
fn extre2e_msg(e : Error, start : Int32) -> String {
  extre2e_loc(@lib.Loc::get_loc(e), start) +
  @lib.string_of_ppcmds(@lib.CErrors::print(@lib.Loc::strip(e)))
}

///|
fn ExtrE2e::exec(self : ExtrE2e, s : String) -> (Array[String], Error?) {
  let start = self.offset
  self.offset = start + s.length() + 1
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(lvl, loc, _, pp) =>
        msgs.push(
          lvl.prefix() +
          "|" +
          extre2e_loc(loc, start) +
          @lib.string_of_ppcmds(pp),
        )
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  let pa = @parsing.Procq::parsable_make(
    loc=@lib.Loc::create(ToplevelInput, 1, 0, start, start),
    @gramlib.Stream::of_string(offset=start, s),
  )
  try {
    while true {
      let mode = if self.lst.interp.lemmas is Some(_) {
        Some(@vernac.get_default_proof_mode())
      } else {
        None
      }
      match @parsing.Procq::entry_parse(@vernac.main_entry(mode), pa) {
        Some(cmd) =>
          self.lst = @vernac.interp(intern=extre2e_no_intern, st=self.lst, cmd)
        None => break
      }
    }
  } catch {
    e => return (msgs, Some(e))
  }
  (msgs, None)
}

///|
/// Run sentences that must not fail (their messages are ignored).
fn ExtrE2e::ok(self : ExtrE2e, sentences : Array[String]) -> Unit raise {
  for s in sentences {
    let start = self.offset
    match self.exec(s) {
      (_, None) => ()
      (_, Some(e)) => fail("\{s}: " + extre2e_msg(e, start))
    }
  }
}

///|
/// The prelude: the notations of Corelib's Notations.v that the tests use
/// and the inductive types of Logic.v / Datatypes.v / Specif.v they need
/// (no Ltac: no proofs).
let extre2e_prelude : Array[String] = [
  "Reserved Notation \"x -> y\" (at level 99, right associativity, y at level 200).",
  "Declare Scope core_scope.", "Delimit Scope core_scope with core.", "Declare Scope function_scope.",
  "Delimit Scope function_scope with function.", "Bind Scope function_scope with Funclass.",
  "Declare Scope type_scope.", "Delimit Scope type_scope with type.", "Bind Scope type_scope with Sortclass.",
  "Open Scope core_scope.", "Open Scope function_scope.", "Open Scope type_scope.",
  "Notation \"A -> B\" := (forall (_ : A), B) : type_scope.", "Inductive True : Prop := I : True.",
  "Inductive and (A B:Prop) : Prop := conj : A -> B -> and A B.", "Inductive bool : Set := true : bool | false : bool.",
  "Inductive nat : Set := O : nat | S : nat -> nat.", "Inductive list (A : Type) : Type := nil : list A | cons : A -> list A -> list A.",
  "Arguments nil {A}.", "Arguments cons {A} _ _.", "Inductive sig (A:Type) (P:A -> Prop) : Type := exist : forall x:A, P x -> sig A P.",
  "Arguments exist {A} P _ _.",
]

///|
let extre2e_dir : Array[String] = ["Extr", "Test"]

///|
/// A new compilation unit with the prelude, in Rocq's test mode; [f] runs
/// in it, then the state and the test mode are restored.
fn extre2e_with(f : (ExtrE2e) -> Unit raise) -> Unit raise {
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let test_mode = @lib.test_mode.val
  @lib.test_mode.val = true
  defer {
    @lib.test_mode.val = test_mode
  }
  @library.Lib::init()
  @vernac.start_library(@kernel.DirPath::make(extre2e_dir))
  @vernac.OpaquesSummary::init()
  @library.Global::set_indices_matter(false)
  let t : ExtrE2e = { lst: @vernac.freeze_full_state(), offset: 0, }
  t.ok(extre2e_prelude)
  f(t)
}

// Structural printer of MiniML.

///|
fn xt_kn(name : String) -> @kernel.Constant {
  @kernel.KerPair::make2(MPfile(@kernel.DirPath::make(extre2e_dir)), name)
}

///|
fn xt_global(r : Global) -> String {
  let env = @library.Global::env()
  match r.glob {
    VarRef(id) => id
    ConstRef(kn) => kn.label
    IndRef(ind) => env.lookup_mind(ind.mind).mind_packets[ind.idx].mind_typename
    ConstructRef(c) =>
      env.lookup_mind(c.ind.mind).mind_packets[c.ind.idx].mind_consnames[c.idx -
      1]
  }
}

///|
fn xt_kill(k : KillReason) -> String {
  match k {
    Ktype => "T"
    Kprop => "P"
    Kimplicit(r, i) => "I(\{xt_global(r)},\{i})"
  }
}

///|
fn xt_sign(s : Signature) -> String {
  "[" +
  s
  .map(x => {
    match x {
      Keep => "K"
      Kill(k) => "X" + xt_kill(k)
    }
  })
  .to_array()
  .join(";") +
  "]"
}

///|
fn xt_type(t : MlType) -> String {
  match t {
    Tarr(a, b) => "(" + xt_type(a) + " -> " + xt_type(b) + ")"
    Tglob(r, Empty) => xt_global(r)
    Tglob(r, l) =>
      xt_global(r) + "[" + l.map(xt_type).to_array().join(", ") + "]"
    Tvar(i) => "'a\{i}"
    TvarPrime(i) => "'a\{i}'"
    Tmeta({ contents: Some(t), .. }) => xt_type(t)
    Tmeta({ id, contents: None, }) => "?\{id}"
    Tdummy(k) => "__" + xt_kill(k)
    Tunknown => "Tunknown"
    Taxiom => "Taxiom"
  }
}

///|
fn xt_id(id : MlIdent) -> String {
  match id {
    Dummy => "_"
    Id(s) => s
    Tmp(s) => "~" + s
  }
}

///|
fn xt_pat(p : MlPattern, ids : @list.List[MlIdent]) -> String {
  match p {
    Pusual(r) => ([xt_global(r)] + ids.map(xt_id).to_array()).join(" ")
    Pcons(r, l) =>
      xt_global(r) +
      "(" +
      l.map(p => xt_pat(p, @list.List([]))).to_array().join(", ") +
      ")"
    Ptuple(l) =>
      "(" + l.map(p => xt_pat(p, @list.List([]))).to_array().join(", ") + ")"
    Prel(n) => "#\{n}"
    Pwild => "_"
  }
}

///|
fn xt_ast(a : MlAst) -> String {
  match a {
    MLrel(n) => "#\{n}"
    MLapp(f, l) =>
      "(" + ([xt_ast(f)] + l.map(xt_ast).to_array()).join(" ") + ")"
    MLlam(id, b) => "(fun " + xt_id(id) + " -> " + xt_ast(b) + ")"
    MLletin(id, a, b) =>
      "(let " + xt_id(id) + " = " + xt_ast(a) + " in " + xt_ast(b) + ")"
    MLglob(r) => xt_global(r)
    MLcons(_, r, Empty) => xt_global(r)
    MLcons(_, r, l) =>
      xt_global(r) + "(" + l.map(xt_ast).to_array().join(", ") + ")"
    MLtuple(l) => "(" + l.map(xt_ast).to_array().join(", ") + ")"
    MLcase(t, a, brs) =>
      "(match " +
      xt_ast(a) +
      " : " +
      xt_type(t) +
      " with" +
      brs.map(b => " | " + xt_pat(b.1, b.0) + " -> " + xt_ast(b.2)).join("") +
      ")"
    MLfix(i, ids, bodies) =>
      "(fix\{i} " +
      ids.mapi((k, id) => id + " = " + xt_ast(bodies[k])).join(" and ") +
      ")"
    MLexn(s) => "(exn \"\{s}\")"
    MLdummy(k) => "__" + xt_kill(k)
    MLaxiom(s) => "(axiom \{s})"
    MLmagic(a) => "(magic " + xt_ast(a) + ")"
    MLuint(i) => "\{i}u"
    MLfloat(f) => "\{f}f"
    MLstring(_) => "<string>"
    MLparray(l, d) => "[|" + l.map(xt_ast).join("; ") + " | " + xt_ast(d) + "|]"
  }
}

///|
fn xt_ind(i : MlInd) -> String {
  let kind = match i.ind_kind {
    Singleton => "Singleton"
    Coinductive => "Coinductive"
    Standard => "Standard"
    Record(l) =>
      "Record(" +
      l
      .map(x => {
        match x {
          Some(r) => xt_global(r)
          None => "_"
        }
      })
      .to_array()
      .join(", ") +
      ")"
  }
  let packets = i.ind_packets.map(p => {
    let head = p.ip_typename +
      (if p.ip_logical { " logical" } else { "" }) +
      " sign=" +
      xt_sign(p.ip_sign) +
      " vars=[" +
      p.ip_vars.to_array().join(", ") +
      "]"
    let cons = p.ip_types.mapi((j, l) => {
      p.ip_consnames[j] + "[" + l.map(xt_type).to_array().join(", ") + "]"
    })
    head + " := " + cons.join(" | ")
  })
  "Dind " + kind + " nparams=\{i.ind_nparams}: " + packets.join(" with ")
}

///|
fn xt_decl(d : MlDecl) -> String {
  match d {
    Dterm(r, a, t) =>
      "Dterm " + xt_global(r) + " = " + xt_ast(a) + " : " + xt_type(t)
    Dtype(r, vl, t) =>
      "Dtype " + ([xt_global(r)] + vl.to_array()).join(" ") + " = " + xt_type(t)
    Dfix(rs, as_, ts) =>
      "Dfix " +
      rs
      .mapi((k, r) => {
        xt_global(r) + " = " + xt_ast(as_[k]) + " : " + xt_type(ts[k])
      })
      .join(" and ")
    Dind(i) => xt_ind(i)
  }
}

///|
fn xt_spec(s : MlSpec) -> String {
  match s {
    Sind(i) => "S" + xt_ind(i)
    Stype(r, vl, t) =>
      "Stype " +
      ([xt_global(r)] + vl.to_array()).join(" ") +
      (match t {
        Some(t) => " = " + xt_type(t)
        None => ""
      })
    Sval(r, t) => "Sval " + xt_global(r) + " : " + xt_type(t)
  }
}

///|
fn xt_state() -> State {
  State::make(modular=false, library=false, keywords=@sorted_set.SortedSet([]))
}

///|
/// [extract_constant] of the constant [name] of the test library.
fn xt_constant(st : State, name : String) -> String raise {
  let env = @library.Global::env()
  let kn = xt_kn(name)
  let d = extract_constant(
    st,
    @vernac.Library::indirect_accessor(),
    env,
    kn,
    InfvInst::empty(),
    env.lookup_constant(kn),
  )
  xt_decl(d) + (if logical_decl(d) { " (logical)" } else { "" })
}

///|
/// [extraction_extract_inductive] of the inductive [name] of the test
/// library.
fn xt_inductive(st : State, name : String) -> String raise {
  let env = @library.Global::env()
  let ind = extraction_extract_inductive(
    st,
    env,
    xt_kn(name),
    InfvInst::empty(),
  )
  let d = Dind(ind)
  xt_decl(d) + (if logical_decl(d) { " (logical)" } else { "" })
}

///|
fn xt_spec_of(st : State, name : String) -> String raise {
  let env = @library.Global::env()
  let kn = xt_kn(name)
  let s = extract_constant_spec(
    st,
    env,
    kn,
    InfvInst::empty(),
    env.lookup_constant(kn),
  )
  xt_spec(s) + (if logical_spec(s) { " (logical)" } else { "" })
}

///|
test "extraction: inductive types (nat, bool, list, True, and, sig)" {
  extre2e_with(t => {
    let st = xt_state()
    inspect(
      [
        xt_inductive(st, "nat"),
        xt_inductive(st, "bool"),
        xt_inductive(st, "list"),
        xt_inductive(st, "True"),
        xt_inductive(st, "and"),
        xt_inductive(st, "sig"),
      ].join("\n"),
      content=(
        #|Dind Standard nparams=0: nat sign=[] vars=[] := O[] | S[nat]
        #|Dind Standard nparams=0: bool sign=[] vars=[] := true[] | false[]
        #|Dind Standard nparams=1: list sign=[K] vars=[A] := nil[] | cons['a1, list['a1]]
        #|Dind Standard nparams=0: True logical sign=[] vars=[] := I[] (logical)
        #|Dind Standard nparams=2: and logical sign=[] vars=[] := conj[] (logical)
        #|Dind Singleton nparams=2: sig sign=[K;XP] vars=[A] := exist['a1]
      ),
    )
    t.ok([
      "CoInductive stream (A : Type) : Type := Cons : A -> stream A -> stream A.",
      "Inductive tree : Set := Node : forest -> tree with forest : Set := Nil : forest | Cons2 : tree -> forest -> forest.",
      "Record prod (A B : Type) : Type := pair { fst : A; snd : B }.", "Record wrap (A : Type) : Type := mkwrap { unwrap : A }.",
      "Inductive sumbool (A B : Prop) : Set := left : A -> sumbool A B | right : B -> sumbool A B.",
    ])
    inspect(
      [
        xt_inductive(st, "stream"),
        xt_inductive(st, "tree"),
        xt_inductive(st, "prod"),
        xt_inductive(st, "wrap"),
        xt_inductive(st, "sumbool"),
      ].join("\n"),
      content=(
        #|Dind Coinductive nparams=1: stream sign=[K] vars=[A] := Cons['a1, stream['a1]]
        #|Dind Standard nparams=0: tree sign=[] vars=[] := Node[forest] with forest sign=[] vars=[] := Nil[] | Cons2[tree, forest]
        #|Dind Record(fst, snd) nparams=2: prod sign=[K;K] vars=[A, B] := pair['a1, 'a2]
        #|Dind Singleton nparams=1: wrap sign=[K] vars=[A] := mkwrap['a1]
        #|Dind Standard nparams=2: sumbool sign=[XP;XP] vars=[] := left[] | right[]
      ),
    )
  })
}

///|
test "extraction: constants (definitions, fixpoints, logical parts, axioms, types)" {
  extre2e_with(t => {
    t.ok([
      "Definition negb (b : bool) := match b with true => false | false => true end.",
      "Fixpoint length {A} (l : list A) : nat := match l with nil => O | cons _ l' => S (length l') end.",
      "Definition id_prop (P : Prop) (p : P) (n : nat) : nat := n.", "Definition g := id_prop True I.",
      "Definition u (p : True) : nat := O.", "Definition v := u I.", "Definition w := u.",
      "Definition mkcons := @cons nat O.", "Definition proj1_sig {A} {P : A -> Prop} (e : sig A P) : A := match e with exist _ a _ => a end.",
      "Definition tt := I.", "Definition PP := True.", "Definition natlist := list nat.",
      "Definition arrow (A B : Type) := A -> B.", "Parameter ax : nat.", "Parameter T : Type.",
      "Parameter F : Type -> Type.", "Record prod (A B : Type) : Type := pair { fst : A; snd : B }.",
      "Definition swap {A B} (p : prod A B) : prod B A := pair B A (snd A B p) (fst A B p).",
      "Set Primitive Projections.", "Record pprod (A B : Type) : Type := ppair { pfst : A; psnd : B }.",
      "Unset Primitive Projections.", "Definition usep (p : pprod nat bool) := pfst _ _ p.",
    ])
    let st = xt_state()
    inspect(
      [
        "negb", "length", "id_prop", "g", "u", "v", "w", "mkcons", "proj1_sig", "tt",
        "PP", "natlist", "arrow", "ax", "T", "F", "fst", "swap", "pfst", "usep",
      ]
      .map(n => xt_constant(st, n))
      .join("\n"),
      content=(
        #|Dterm negb = (fun b -> (match #1 : bool with | true -> false | false -> true)) : (bool -> bool)
        #|Dterm length = (fun l -> ((fix0 length = (fun _ -> (fun l -> (match #1 : list['a1'] with | nil -> O | cons a l' -> S((#5 __T #1)))))) __T #1)) : (list['a1] -> nat)
        #|Dterm id_prop = (fun n -> #1) : (nat -> nat)
        #|Dterm g = id_prop : (nat -> nat)
        #|Dterm u = (fun _ -> O) : (__P -> nat)
        #|Dterm v = (u __P) : nat
        #|Dterm w = (fun _ -> (u __P)) : (__P -> nat)
        #|Dterm mkcons = (fun x -> cons(O, #1)) : (list[nat] -> list[nat])
        #|Dterm proj1_sig = (fun e -> (let ~a = #1 in #1)) : (sig['a1] -> 'a1)
        #|Dterm tt = __P : __P (logical)
        #|Dtype PP = __T (logical)
        #|Dtype natlist = list[nat]
        #|Dtype arrow A B = ('a1 -> 'a2)
        #|Dterm ax = (axiom Extr.Test.ax) : nat
        #|Dtype T = Taxiom
        #|Dtype F x = Taxiom
        #|Dterm fst = (fun p -> (match #1 : prod['a1', 'a2'] with | pair fst snd -> #2)) : (prod['a1, 'a2] -> 'a1)
        #|Dterm swap = (fun p -> pair((snd #1), (fst #1))) : (prod['a1, 'a2] -> prod['a2, 'a1])
        #|Dterm pfst = (fun p -> (match #1 : pprod['a1', 'a2'] with | ppair pfst psnd -> #2)) : (pprod['a1, 'a2] -> 'a1)
        #|Dterm usep = (fun p -> (match #1 : pprod[nat, bool] with | ppair pfst psnd -> #2)) : (pprod[nat, bool] -> nat)
      ),
    )
    inspect(
      ["length", "natlist", "T", "tt", "PP", "arrow"]
      .map(n => xt_spec_of(st, n))
      .join("\n"),
      content=(
        #|Sval length : (list['a1] -> nat)
        #|Stype natlist = list[nat]
        #|Stype T
        #|Sval tt : __P (logical)
        #|Stype PP = __T (logical)
        #|Stype arrow A B = ('a1 -> 'a2)
      ),
    )
  })
}

///|
test "extraction: extract_fixpoint, extract_constr, extract_with_type, Extraction Implicit" {
  extre2e_with(t => {
    t.ok([
      "Fixpoint length {A} (l : list A) : nat := match l with nil => O | cons _ l' => S (length l') end.",
      "Definition k (n m : nat) := m.", "Definition k2 := k O (S O).", "Definition k3 := k O.",
    ])
    let env = @library.Global::env()
    let sg = @engine.EvarMap::from_env(env)
    let st = xt_state()
    // the fixpoint of [length], its recursive calls replaced by the constant
    let kn = xt_kn("length")
    let recd = match env.lookup_constant(kn).const_body {
      Def(Fix({ decl, .. })) => decl
      _ => fail("length is not a fixpoint")
    }
    inspect(
      xt_decl(extract_fixpoint(st, env, sg, [kn], InfvInst::empty(), recd)),
      content="Dfix length = (fun l -> (match #1 : list['a1'] with | nil -> O | cons a l' -> S((length #1)))) : (list['a1] -> nat)",
    )
    assert_true(current_fixpoints.val.is_empty())
    // Extraction Compute / Show Extraction
    let nat : @kernel.Constr = Ind(
      { mind: xt_kn("nat"), idx: 0, },
      @kernel.empty_instance,
    )
    let list : @kernel.Constr = Ind(
      { mind: xt_kn("list"), idx: 0, },
      @kernel.empty_instance,
    )
    let o : @kernel.Constr = Construct(
      { ind: { mind: xt_kn("nat"), idx: 0, }, idx: 1, },
      @kernel.empty_instance,
    )
    let s : @kernel.Constr = Construct(
      { ind: { mind: xt_kn("nat"), idx: 0, }, idx: 2, },
      @kernel.empty_instance,
    )
    let i : @kernel.Constr = Construct(
      { ind: { mind: xt_kn("True"), idx: 0, }, idx: 1, },
      @kernel.empty_instance,
    )
    let constr = (c : @kernel.Constr) => {
      let (a, t) = extract_constr(st, env, sg, c)
      xt_ast(a) + " : " + xt_type(t)
    }
    inspect(
      [constr(App(s, [o])), constr(i), constr(nat), constr(list)].join("\n"),
      content=(
        #|S(O) : nat
        #|__P : __P
        #|__T : __T
        #|__T : __T
      ),
    )
    let with_type = (c : @kernel.Constr) => {
      match extract_with_type(st, env, sg, c) {
        Some((vl, t)) =>
          "Some([" + vl.to_array().join(", ") + "], " + xt_type(t) + ")"
        None => "None"
      }
    }
    inspect(
      [
        with_type(nat),
        with_type(list),
        with_type(App(list, [nat])),
        with_type(o),
      ].join("\n"),
      content=(
        #|Some([], nat)
        #|Some([A], list['a1])
        #|Some([], list[nat])
        #|None
      ),
    )
    // Extraction Implicit k [1]
    extraction_implicit(@library.qualid_of_ident("k"), @list.List([ArgInt(1)]))
    inspect(
      ["k", "k2", "k3"].map(n => xt_constant(st, n)).join("\n"),
      content=(
        #|Dterm k = (fun m -> #1) : (nat -> nat)
        #|Dterm k2 = (k S(O)) : nat
        #|Dterm k3 = k : (nat -> nat)
      ),
    )
    // the hook of Table, set by init_order.mbt: [list : Type -> Type],
    // [sig : forall (A : Type) (P : A -> Prop), Type] (one type scheme
    // argument each)
    let nb = tbl_get_type_scheme_nb_args()
    inspect(
      nb(
        env,
        @kernel.lookup_mind_specif(env, { mind: xt_kn("list"), idx: 0, }).1.mind_user_arity,
      ),
      content="1",
    )
    inspect(
      nb(
        env,
        @kernel.lookup_mind_specif(env, { mind: xt_kn("sig"), idx: 0, }).1.mind_user_arity,
      ),
      content="1",
    )
  })
}
