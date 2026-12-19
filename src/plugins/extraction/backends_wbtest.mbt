// Unit tests of the backends (ocaml.mbt, haskell.mbt, scheme.mbt,
// json.mbt) on hand-built MiniML structures. The printing follows
// Extract_env: [bkt_print_structure] is [print_structure_to_file] without
// files (reset, dry [Pre] run of [pp_struct], then preamble and structure
// in the [Impl] phase on a formatter of margin 78 / max indent 68), and
// [bkt_print_one_decl] is [print_one_decl] ([v 0] of the [pp_decl] of the
// declaration after a dry run on the structure). Where an upstream
// test-suite/output/*.out shows the printed form of an equivalent
// declaration, the expected text is taken from it (the name of the file
// is given); the other expected texts are derived from the printers.
// (The empty first line of a printed structure is the [then_nl] of the
// empty [prlist] of opened modules: [Pp.prlist] gives a [Ppcmd_glue []],
// which is not [Pp.ismt], as in the upstream outputs.)

///|
fn bkt_mp() -> @kernel.ModPath {
  MPfile(@kernel.DirPath::make(["Bkt", "Top"]))
}

///|
fn bkt_kn(mp : @kernel.ModPath, name : String) -> @kernel.Constant {
  @kernel.KerPair::make2(mp, name)
}

///|
fn bkt_const_in(mp : @kernel.ModPath, name : String) -> Global {
  { glob: ConstRef(bkt_kn(mp, name)), inst: InfvInst::empty(), }
}

///|
fn bkt_const(name : String) -> Global {
  bkt_const_in(bkt_mp(), name)
}

///|
fn bkt_ind_in(mp : @kernel.ModPath, name : String) -> Global {
  {
    glob: IndRef({ mind: bkt_kn(mp, name), idx: 0, }),
    inst: InfvInst::empty(),
  }
}

///|
fn bkt_cons_in(mp : @kernel.ModPath, name : String, j : Int32) -> Global {
  {
    glob: ConstructRef({ ind: { mind: bkt_kn(mp, name), idx: 0, }, idx: j, }),
    inst: InfvInst::empty(),
  }
}

///|
fn bkt_l(a : Array[MlAst]) -> @list.List[MlAst] {
  @list.List(a)
}

///|
fn bkt_ids(a : Array[String]) -> @list.List[MlIdent] {
  @list.List(a.map(s => Id(s)))
}

///|
fn bkt_glob(r : Global) -> MlType {
  Tglob(r, @list.List([]))
}

///|
fn bkt_arr(ts : Array[MlType]) -> MlType {
  let n = ts.length()
  let mut t = ts[n - 1]
  for i = n - 2; i >= 0; i = i - 1 {
    t = Tarr(ts[i], t)
  }
  t
}

///|
fn bkt_lams(ids : Array[String], body : MlAst) -> MlAst {
  let mut t = body
  for i = ids.length() - 1; i >= 0; i = i - 1 {
    t = MLlam(if ids[i] == "_" { Dummy } else { Id(ids[i]) }, t)
  }
  t
}

///|
fn bkt_cons(typ : MlType, r : Global, args : Array[MlAst]) -> MlAst {
  MLcons(typ, r, @list.List(args))
}

///|
fn bkt_app(f : MlAst, args : Array[MlAst]) -> MlAst {
  MLapp(f, @list.List(args))
}

///|
/// A mutual inductive body that is never looked at (the table only uses
/// the ML inductive).
fn bkt_mib() -> @kernel.MutualInductiveBody {
  {
    mind_aliasing: None,
    mind_packets: [],
    mind_finite: Finite,
    mind_hyps: @list.List([]),
    mind_univ_hyps: @kernel.empty_instance,
    mind_nparams: 0,
    mind_nparams_rec: 0,
    mind_params_ctxt: @kernel.empty_rel_context,
    mind_universes: Monomorphic,
    mind_template: None,
    mind_variance: None,
    mind_sec_variance: None,
    mind_private: None,
    mind_typing_flags: @kernel.safe_flags(@kernel.oracle_empty),
  }
}

///|
/// A one-packet ML inductive [name] of module [mp], with constructors
/// [cons] (their argument types) and type variables [vars].
fn bkt_ind1(
  mp : @kernel.ModPath,
  kind : InductiveKind,
  name : String,
  vars : Array[String],
  cons : Array[(String, Array[MlType])],
  logical~ : Bool = false,
) -> MlInd {
  {
    ind_kind: kind,
    ind_nparams: vars.length(),
    ind_packets: [
      {
        ip_typename: name,
        ip_typename_ref: bkt_ind_in(mp, name),
        ip_consnames: cons.map(c => c.0),
        ip_consnames_ref: cons.mapi((j, _) => bkt_cons_in(mp, name, j + 1)),
        ip_logical: logical,
        ip_sign: @list.List([]),
        ip_vars: @list.List(vars),
        ip_types: cons.map(c => @list.List(c.1)),
      },
    ],
    ind_equiv: NoEquiv,
  }
}

///|
/// Records the ML inductive in the table of the state, as [Extraction]
/// does ([add_ind], [add_inductive_kind]).
fn bkt_register(st : State, ind : MlInd) -> Unit {
  let kn = match ind.ind_packets[0].ip_typename_ref.glob {
    IndRef(i) => i.mind
    _ => abort("bkt_register")
  }
  add_ind(st.get_table(), kn, InfvInst::empty(), bkt_mib(), ind)
  add_inductive_kind(st.get_table(), kn, InfvInst::empty(), ind.ind_kind)
}

///|
fn bkt_descr(l : Lang) -> LanguageDescr[State] {
  match l {
    Ocaml => ocaml_descr
    Haskell => haskell_descr
    Scheme => scheme_descr
    JSON => json_descr
    External(_) => abort("bkt_descr")
  }
}

///|
/// Runs [f] with the extraction language [l] (registered if needed) and
/// the given custom extractions, restoring the summaries afterwards.
fn[A] bkt_with_lang(l : Lang, f : () -> A raise) -> A raise {
  if !is_registered_language(l) {
    register_language(l, bkt_descr(l))
  }
  let saved_lang = lang_ref.val
  let saved_customs = customs.val
  let saved_matchs = custom_matchs.val
  let saved_inline = inline_table.val
  let saved_foreign = foreign_set.val
  let saved_callback = callback_map.val
  lang_ref.val = l
  let restore = () => {
    lang_ref.val = saved_lang
    customs.val = saved_customs
    custom_matchs.val = saved_matchs
    inline_table.val = saved_inline
    foreign_set.val = saved_foreign
    callback_map.val = saved_callback
  }
  errdefer restore()
  let res = f()
  restore()
  res
}

///|
/// [Extract Inlined Constant r => s] / the constructors and type of an
/// [Extract Inductive].
fn bkt_custom_inline(r : Global, s : String) -> Unit {
  add_inline_entries(true, @list.List([r]))
  add_custom(r, @list.List([]), s)
}

///|
fn bkt_state(l : Lang, modular~ : Bool = false) -> State {
  State::make(modular~, library=false, keywords=bkt_descr(l).keywords)
}

///|
/// Prints a document as Extract_env's formatter does (margin 78, max
/// indent 68, no ellipsis).
fn bkt_render(pps : Array[@lib.Pp], margin~ : Int32 = 78) -> String {
  let buf = StringBuilder()
  for pp in pps {
    pp.print_with_formatter(
      margin~,
      max_indent=margin - 10,
      max_boxes=2147483647,
      ellipsis=".",
      out_string=s => buf.write_string(s),
      out_newline=() => buf.write_char('\n'),
    )
  }
  buf.to_string()
}

///|
/// [print_structure_to_file] without files.
fn bkt_print_structure(st : State, struc : MlStructure) -> String raise {
  let d = descr()
  st.reset()
  let usf = {
    mldummy: struct_ast_search(isMLdummy, struc),
    tdummy: struct_type_search(isTdummy, struc),
    tunknown: struct_type_search(t => t is Tunknown, struc),
    magic: if !(lang() is Haskell) {
      false
    } else {
      struct_ast_search(a => a is MLmagic(_), struc)
    },
  }
  let pre = st.set_phase(Pre)
  ignore((d.pp_struct)(pre, struc))
  let opened = opened_libraries(pre)
  let st_impl = st.set_phase(Impl)
  let p1 = (d.preamble)(st_impl, "Main", None, opened, usf)
  let p2 = (d.pp_struct)(st_impl, struc)
  bkt_render([p1, p2])
}

///|
/// [print_one_decl]
fn bkt_print_one_decl(
  st : State,
  struc : MlStructure,
  mp : @kernel.ModPath,
  decl : MlDecl,
  margin~ : Int32 = 78,
) -> String raise {
  let d = descr()
  st.reset()
  let pre = st.set_phase(Pre)
  ignore((d.pp_struct)(pre, struc))
  let st_impl = st.set_phase(Impl)
  let ans = st_impl.with_visibility(mp, @list.List([]), t => {
    (d.pp_decl)(t, decl)
  })
  bkt_render([@lib.v(0, ans)], margin~)
}

///|
/// A monolithic structure of declarations of [bkt_mp ()].
fn bkt_struc(decls : Array[(String, MlDecl)]) -> MlStructure {
  @list.List([(bkt_mp(), @list.List(decls.map(x => (x.0, SEdecl(x.1)))))])
}

// Common inductives

///|
fn bkt_unit(mp : @kernel.ModPath) -> MlInd {
  bkt_ind1(mp, Standard, "unit", [], [("tt", [])])
}

///|
fn bkt_bool(mp : @kernel.ModPath) -> MlInd {
  bkt_ind1(mp, Standard, "bool", [], [("true", []), ("false", [])])
}

///|
fn bkt_nat(mp : @kernel.ModPath) -> MlInd {
  let nat = bkt_glob(bkt_ind_in(mp, "nat"))
  bkt_ind1(mp, Standard, "nat", [], [("O", []), ("S", [nat])])
}

///|
fn bkt_option(mp : @kernel.ModPath) -> MlInd {
  bkt_ind1(mp, Standard, "option", ["A"], [("Some", [Tvar(1)]), ("None", [])])
}

// OCaml

///|
/// The declarations of extraction_projection.v for the prefix [p]
/// ("non_prim" or "prim") and the digit [k] of the definitions, in module
/// [mp]; [projs] adds the projection functions (extraction inside a
/// module).
fn bkt_projection_decls(
  mp : @kernel.ModPath,
  top : @kernel.ModPath,
  p : String,
  k : Int32,
  projs : Bool,
) -> Array[(String, MlDecl)] {
  let bool = bkt_glob(bkt_ind_in(top, "bool"))
  let unit = bkt_glob(bkt_ind_in(top, "unit"))
  let r2n = p + "_record_two_fields"
  let r1n = p + "_record_one_field"
  let r2 = bkt_ind_in(mp, r2n)
  let r1 = bkt_ind_in(mp, r1n)
  let p12 = bkt_const_in(mp, p + "_proj1_of_2")
  let p22 = bkt_const_in(mp, p + "_proj2_of_2")
  let p11 = bkt_const_in(mp, p + "_proj1_of_1")
  let ind2 = bkt_ind1(mp, Record(@list.List([Some(p12), Some(p22)])), r2n, [], [
    ("Build_" + r2n, [bool, bool]),
  ])
  let ind1 = bkt_ind1(mp, Singleton, r1n, [], [("Build_" + r1n, [bool])])
  // match x with Build x1 x2 -> x1
  let proj = (head : MlAst) => {
    MLcase(bkt_glob(r2), head, [
      (bkt_ids(["x1", "x2"]), Pusual(bkt_cons_in(mp, r2n, 1)), MLrel(2)),
    ])
  }
  let tt = bkt_cons(unit, bkt_cons_in(top, "unit", 1), [])
  let decls = [(r2n, Dind(ind2))]
  if projs {
    decls.push(
      (
        p + "_proj1_of_2",
        Dterm(
          p12,
          bkt_lams([String::make(1, p.get_char(0).unwrap())], proj(MLrel(1))),
          bkt_arr([bkt_glob(r2), bool]),
        ),
      ),
    )
  }
  decls.push((r1n, Dind(ind1)))
  if projs {
    decls.push(
      (
        p + "_proj1_of_1",
        Dterm(
          p11,
          bkt_lams([String::make(1, p.get_char(0).unwrap())], MLrel(1)),
          bkt_arr([bkt_glob(r1), bool]),
        ),
      ),
    )
  }
  decls.push(
    (
      "d\{k}1",
      Dterm(
        bkt_const_in(mp, "d\{k}1"),
        bkt_lams(["x"], proj(MLrel(1))),
        bkt_arr([bkt_glob(r2), bool]),
      ),
    ),
  )
  decls.push(
    (
      "d\{k}2",
      Dterm(
        bkt_const_in(mp, "d\{k}2"),
        bkt_lams(["x"], proj(bkt_app(MLrel(1), [tt]))),
        bkt_arr([bkt_arr([unit, bkt_glob(r2)]), bool]),
      ),
    ),
  )
  decls.push(
    (
      "e\{k}1",
      Dterm(
        bkt_const_in(mp, "e\{k}1"),
        bkt_lams(["x"], MLrel(1)),
        bkt_arr([bkt_glob(r1), bool]),
      ),
    ),
  )
  decls.push(
    (
      "e\{k}2",
      Dterm(
        bkt_const_in(mp, "e\{k}2"),
        bkt_lams(["x"], bkt_app(MLrel(1), [tt])),
        bkt_arr([bkt_arr([unit, bkt_glob(r1)]), bool]),
      ),
    ),
  )
  decls
}

///|
fn bkt_projection_register(
  st : State,
  mp : @kernel.ModPath,
  decls : Array[(String, MlDecl)],
) -> Unit {
  ignore(mp)
  for d in decls {
    match d.1 {
      Dind(i) => bkt_register(st, i)
      _ => ()
    }
  }
}

///|
test "ocaml: records, singletons and projections (extraction_projection.out)" {
  let top = bkt_mp()
  let st = bkt_state(Ocaml)
  let unit = bkt_unit(top)
  let bool = bkt_bool(top)
  bkt_register(st, unit)
  bkt_register(st, bool)
  let decls = [("unit", Dind(unit)), ("bool", Dind(bool))]
  let d1 = bkt_projection_decls(top, top, "non_prim", 1, false)
  let d2 = bkt_projection_decls(top, top, "prim", 2, false)
  bkt_projection_register(st, top, d1)
  bkt_projection_register(st, top, d2)
  let s = bkt_with_lang(Ocaml, () => {
    bkt_print_structure(st, bkt_struc(decls + d1 + d2))
  })
  inspect(
    s,
    content=(
      #|
      #|type unit0 =
      #|| Tt
      #|
      #|type bool =
      #|| True
      #|| False
      #|
      #|type non_prim_record_two_fields = { non_prim_proj1_of_2 : bool;
      #|                                    non_prim_proj2_of_2 : bool }
      #|
      #|type non_prim_record_one_field =
      #|  bool
      #|  (* singleton inductive, whose constructor was Build_non_prim_record_one_field *)
      #|
      #|(** val d11 : non_prim_record_two_fields -> bool **)
      #|
      #|let d11 x =
      #|  x.non_prim_proj1_of_2
      #|
      #|(** val d12 : (unit0 -> non_prim_record_two_fields) -> bool **)
      #|
      #|let d12 x =
      #|  (x Tt).non_prim_proj1_of_2
      #|
      #|(** val e11 : non_prim_record_one_field -> bool **)
      #|
      #|let e11 x =
      #|  x
      #|
      #|(** val e12 : (unit0 -> non_prim_record_one_field) -> bool **)
      #|
      #|let e12 x =
      #|  x Tt
      #|
      #|type prim_record_two_fields = { prim_proj1_of_2 : bool; prim_proj2_of_2 : bool }
      #|
      #|type prim_record_one_field =
      #|  bool
      #|  (* singleton inductive, whose constructor was Build_prim_record_one_field *)
      #|
      #|(** val d21 : prim_record_two_fields -> bool **)
      #|
      #|let d21 x =
      #|  x.prim_proj1_of_2
      #|
      #|(** val d22 : (unit0 -> prim_record_two_fields) -> bool **)
      #|
      #|let d22 x =
      #|  (x Tt).prim_proj1_of_2
      #|
      #|(** val e21 : prim_record_one_field -> bool **)
      #|
      #|let e21 x =
      #|  x
      #|
      #|(** val e22 : (unit0 -> prim_record_one_field) -> bool **)
      #|
      #|let e22 x =
      #|  x Tt
      #|
    ),
  )
}

///|
test "ocaml: modules, functors and applications (extraction_projection.out)" {
  let top = bkt_mp()
  let mp_a = @kernel.ModPath::MPdot(top, "A")
  let mp_nop = @kernel.ModPath::MPdot(top, "Nop")
  let mp_empty = @kernel.ModPath::MPdot(top, "Empty")
  let mp_m = @kernel.ModPath::MPdot(top, "M")
  let mp_n = @kernel.ModPath::MPdot(top, "N")
  let x : @kernel.MBId = {
    uid: 1,
    id: "X",
    dp: @kernel.DirPath::make(["Bkt", "Top"]),
  }
  let st = bkt_state(Ocaml)
  let unit = bkt_unit(top)
  let bool = bkt_bool(top)
  bkt_register(st, unit)
  bkt_register(st, bool)
  // module A: the record, its first projection, d11
  let da = bkt_projection_decls(mp_a, top, "non_prim", 1, true)
  bkt_projection_register(st, mp_a, da)
  let sel_a = @list.List([da[0], da[1], da[4]].map(x => (x.0, SEdecl(x.1))))
  let me_a = MEstruct(mp_a, sel_a)
  // functor M (X : Nop): the singleton record, its projection, e11
  let dm = bkt_projection_decls(mp_m, top, "non_prim", 1, true)
  bkt_projection_register(st, mp_m, dm)
  let sel_m = @list.List([dm[2], dm[3], dm[6]].map(x => (x.0, SEdecl(x.1))))
  let me_m = MEfunctor(x, MTident(mp_nop), MEstruct(mp_m, sel_m))
  let me_empty = MEstruct(mp_empty, @list.List([]))
  let struc = @list.List([
    (
      top,
      @list.List([
        ("unit", SEdecl(Dind(unit))),
        ("bool", SEdecl(Dind(bool))),
        (
          "A",
          SEmodule({ ml_mod_expr: me_a, ml_mod_type: mtyp_of_mexpr(me_a), }),
        ),
        ("Nop", SEmodtype(MTsig(mp_nop, @list.List([])))),
        (
          "Empty",
          SEmodule({
            ml_mod_expr: me_empty,
            ml_mod_type: mtyp_of_mexpr(me_empty),
          }),
        ),
        (
          "M",
          SEmodule({ ml_mod_expr: me_m, ml_mod_type: mtyp_of_mexpr(me_m), }),
        ),
        (
          "N",
          SEmodule({
            ml_mod_expr: MEapply(MEident(mp_m), MEident(mp_empty)),
            ml_mod_type: MTsig(mp_n, @list.List([])),
          }),
        ),
      ]),
    ),
  ])
  let s = bkt_with_lang(Ocaml, () => bkt_print_structure(st, struc))
  inspect(
    s,
    content=(
      #|
      #|type unit0 =
      #|| Tt
      #|
      #|type bool =
      #|| True
      #|| False
      #|
      #|module A =
      #| struct
      #|  type non_prim_record_two_fields = { non_prim_proj1_of_2 : bool;
      #|                                      non_prim_proj2_of_2 : bool }
      #|
      #|  (** val non_prim_proj1_of_2 : non_prim_record_two_fields -> bool **)
      #|
      #|  let non_prim_proj1_of_2 n =
      #|    n.non_prim_proj1_of_2
      #|
      #|  (** val d11 : non_prim_record_two_fields -> bool **)
      #|
      #|  let d11 x =
      #|    x.non_prim_proj1_of_2
      #| end
      #|
      #|module type Nop =
      #| sig
      #| end
      #|
      #|module Empty =
      #| struct
      #| end
      #|
      #|module M =
      #| functor (X:Nop) ->
      #| struct
      #|  type non_prim_record_one_field =
      #|    bool
      #|    (* singleton inductive, whose constructor was Build_non_prim_record_one_field *)
      #|
      #|  (** val non_prim_proj1_of_1 : non_prim_record_one_field -> bool **)
      #|
      #|  let non_prim_proj1_of_1 n =
      #|    n
      #|
      #|  (** val e11 : non_prim_record_one_field -> bool **)
      #|
      #|  let e11 x =
      #|    x
      #| end
      #|
      #|module N = M(Empty)
      #|
    ),
  )
}

///|
/// The structure of bug7348.v ([Set Extraction KeepSingleton]: the
/// one-field records are records).
fn bkt_bug7348_case(
  top : @kernel.ModPath,
  name : String,
  st : State,
  fty : MlType,
  field_use : (MlAst) -> MlAst,
) -> (String, MlStructureElem) {
  let mp = @kernel.ModPath::MPdot(top, name)
  let bool = bkt_glob(bkt_ind_in(top, "bool"))
  let unit = bkt_glob(bkt_ind_in(top, "unit"))
  let f = bkt_const_in(mp, "f")
  let rec_ = bkt_ind_in(mp, "rec")
  let ind = bkt_ind1(mp, Record(@list.List([Some(f)])), "rec", [], [
    ("Build_rec", [fty]),
  ])
  bkt_register(st, ind)
  let proj = (head : MlAst) => {
    MLcase(bkt_glob(rec_), head, [
      (bkt_ids(["f"]), Pusual(bkt_cons_in(mp, "rec", 1)), MLrel(1)),
    ])
  }
  let df = Dterm(
    f,
    bkt_lams(["_", "r"], proj(MLrel(1))),
    bkt_arr([bool, bkt_glob(rec_), fty]),
  )
  let silly = Dterm(
    bkt_const_in(mp, "silly"),
    bkt_lams(
      ["x", "b"],
      MLcase(bool, MLrel(2), [
        (
          @list.List([]),
          Pusual(bkt_cons_in(top, "bool", 1)),
          field_use(proj(MLrel(1))),
        ),
        (
          @list.List([]),
          Pusual(bkt_cons_in(top, "bool", 2)),
          MLmagic(bkt_cons(unit, bkt_cons_in(top, "unit", 1), [])),
        ),
      ]),
    ),
    bkt_arr([bool, bkt_glob(rec_), Tdummy(Ktype)]),
  )
  let me = MEstruct(
    mp,
    @list.List([
      ("rec", SEdecl(Dind(ind))),
      ("f", SEdecl(df)),
      ("silly", SEdecl(silly)),
    ]),
  )
  (name, SEmodule({ ml_mod_expr: me, ml_mod_type: mtyp_of_mexpr(me), }))
}

///|
test "ocaml: keyword renaming, Obj.magic and type __ (bug7348.out)" {
  let top = bkt_mp()
  let st = bkt_state(Ocaml)
  let unit = bkt_unit(top)
  let bool = bkt_bool(top)
  bkt_register(st, unit)
  bkt_register(st, bool)
  let boolt = bkt_glob(bkt_ind_in(top, "bool"))
  let false_ = bkt_cons(boolt, bkt_cons_in(top, "bool", 2), [])
  let c1 = bkt_bug7348_case(top, "Case1", st, boolt, e => MLmagic(e))
  let c2 = bkt_bug7348_case(top, "Case2", st, bkt_arr([boolt, boolt]), e => {
    bkt_app(MLmagic(e), [false_])
  })
  let struc = @list.List([
    (
      top,
      @list.List([
        ("unit", SEdecl(Dind(unit))),
        ("bool", SEdecl(Dind(bool))),
        c1,
        c2,
      ]),
    ),
  ])
  let s = bkt_with_lang(Ocaml, () => bkt_print_structure(st, struc))
  inspect(
    s,
    content=(
      #|
      #|type __ = Obj.t
      #|
      #|type unit0 =
      #|| Tt
      #|
      #|type bool =
      #|| True
      #|| False
      #|
      #|module Case1 =
      #| struct
      #|  type rocq_rec = { f : bool }
      #|
      #|  (** val f : bool -> rocq_rec -> bool **)
      #|
      #|  let f _ r =
      #|    r.f
      #|
      #|  (** val silly : bool -> rocq_rec -> __ **)
      #|
      #|  let silly x b =
      #|    match x with
      #|    | True -> Obj.magic b.f
      #|    | False -> Obj.magic Tt
      #| end
      #|
      #|module Case2 =
      #| struct
      #|  type rocq_rec = { f : (bool -> bool) }
      #|
      #|  (** val f : bool -> rocq_rec -> bool -> bool **)
      #|
      #|  let f _ r =
      #|    r.f
      #|
      #|  (** val silly : bool -> rocq_rec -> __ **)
      #|
      #|  let silly x b =
      #|    match x with
      #|    | True -> Obj.magic b.f False
      #|    | False -> Obj.magic Tt
      #| end
      #|
    ),
  )
}

///|
test "ocaml: matches (Extraction_matchs_2413.out)" {
  let top = bkt_mp()
  let st = bkt_state(Ocaml)
  let nat = bkt_nat(top)
  let option = bkt_option(top)
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let indu = bkt_ind1(top, Standard, "indu", [], [
    ("A", [natt]),
    ("B", []),
    ("C", []),
  ])
  let indu_ = bkt_ind1(top, Standard, "indu'", [], [
    ("A'", [natt]),
    ("B'", []),
    ("C'", []),
    ("D'", []),
    ("E'", []),
    ("F'", []),
  ])
  let dr = bkt_ind1(top, Standard, "decoder_result", ["inst"], [
    ("DecUndefined", []),
    ("DecUnpredictable", []),
    ("DecInst", [Tvar(1)]),
    ("DecError", [bkt_glob(bkt_const("message"))]),
  ])
  for i in [nat, option, indu, indu_, dr] {
    bkt_register(st, i)
  }
  let it = bkt_glob(bkt_ind_in(top, "indu"))
  let it_ = bkt_glob(bkt_ind_in(top, "indu'"))
  let c = (n : String, j : Int32, args : Array[MlAst]) => {
    let r = bkt_cons_in(top, n, j)
    bkt_cons(bkt_glob(bkt_ind_in(top, n)), r, args)
  }
  let pu = (n : String, j : Int32) => Pusual(bkt_cons_in(top, n, j))
  let nil : @list.List[MlIdent] = @list.List([])
  let test4 = Dterm(
    bkt_const("test4"),
    bkt_lams(
      ["n"],
      MLcase(it, MLrel(1), [
        (bkt_ids(["m"]), pu("indu", 1), c("indu", 1, [c("nat", 2, [MLrel(1)])])),
        (bkt_ids(["x"]), Prel(1), MLrel(1)),
      ]),
    ),
    bkt_arr([it, it]),
  )
  let test5 = Dterm(
    bkt_const("test5"),
    bkt_lams(
      ["n"],
      MLcase(it, MLrel(1), [
        (bkt_ids(["m"]), pu("indu", 1), c("indu", 1, [c("nat", 2, [MLrel(1)])])),
        (nil, Pwild, c("indu", 2, [])),
      ]),
    ),
    bkt_arr([it, it]),
  )
  let test6 = Dterm(
    bkt_const("test6"),
    bkt_lams(
      ["n"],
      MLcase(it_, MLrel(1), [
        (
          bkt_ids(["m"]),
          pu("indu'", 1),
          c("indu'", 1, [c("nat", 2, [MLrel(1)])]),
        ),
        (nil, pu("indu'", 5), c("indu'", 2, [])),
        (nil, pu("indu'", 6), c("indu'", 2, [])),
        (nil, Pwild, c("indu'", 3, [])),
      ]),
    ),
    bkt_arr([it_, it_]),
  )
  let optt = (t : MlType) => Tglob(bkt_ind_in(top, "option"), @list.List([t]))
  let test7 = Dterm(
    bkt_const("test7"),
    bkt_lams(
      ["n"],
      MLcase(it, MLrel(1), [
        (bkt_ids(["m"]), pu("indu", 1), c("option", 1, [MLrel(1)])),
        (nil, Pwild, c("option", 2, [])),
      ]),
    ),
    bkt_arr([it, optt(natt)]),
  )
  let word = bkt_glob(bkt_const("word"))
  let opcode = bkt_glob(bkt_const("opcode"))
  let drt = (t : MlType) => {
    Tglob(bkt_ind_in(top, "decoder_result"), @list.List([t]))
  }
  // fun condition f w g => match condition w with
  //   Some oc => match f w with ... | None => DecUndefined
  let inner = MLcase(drt(Tvar(1)), bkt_app(MLrel(4), [MLrel(3)]), [
    (nil, pu("decoder_result", 1), c("decoder_result", 1, [])),
    (nil, pu("decoder_result", 2), c("decoder_result", 2, [])),
    (
      bkt_ids(["i"]),
      pu("decoder_result", 3),
      c("decoder_result", 3, [bkt_app(MLrel(3), [MLrel(1), MLrel(2)])]),
    ),
    (
      bkt_ids(["m"]),
      pu("decoder_result", 4),
      c("decoder_result", 4, [MLrel(1)]),
    ),
  ])
  let dcm = Dterm(
    bkt_const("decode_cond_mode"),
    bkt_lams(
      ["condition", "f", "w", "g"],
      MLcase(optt(opcode), bkt_app(MLrel(4), [MLrel(2)]), [
        (bkt_ids(["oc"]), pu("option", 1), inner),
        (nil, pu("option", 2), c("decoder_result", 1, [])),
      ]),
    ),
    bkt_arr([
      bkt_arr([word, optt(opcode)]),
      bkt_arr([word, drt(Tvar(1))]),
      word,
      bkt_arr([Tvar(1), opcode, Tvar(2)]),
      drt(Tvar(2)),
    ]),
  )
  let struc = bkt_struc([
    ("nat", Dind(nat)),
    ("option", Dind(option)),
    ("indu", Dind(indu)),
    ("indu'", Dind(indu_)),
    ("decoder_result", Dind(dr)),
    ("test4", test4),
    ("test5", test5),
    ("test6", test6),
    ("test7", test7),
    ("decode_cond_mode", dcm),
  ])
  let p = (d : MlDecl) => {
    bkt_with_lang(Ocaml, () => bkt_print_one_decl(st, struc, top, d))
  }
  inspect(
    p(test4),
    content=(
      #|(** val test4 : indu -> indu **)
      #|
      #|let test4 = function
      #|| A m -> A (S m)
      #|| x -> x
    ),
  )
  inspect(
    p(test5),
    content=(
      #|(** val test5 : indu -> indu **)
      #|
      #|let test5 = function
      #|| A m -> A (S m)
      #|| _ -> B
    ),
  )
  inspect(
    p(test6),
    content=(
      #|(** val test6 : indu' -> indu' **)
      #|
      #|let test6 = function
      #|| A' m -> A' (S m)
      #|| E' -> B'
      #|| F' -> B'
      #|| _ -> C'
    ),
  )
  inspect(
    p(test7),
    content=(
      #|(** val test7 : indu -> nat option **)
      #|
      #|let test7 = function
      #|| A m -> Some m
      #|| _ -> None
    ),
  )
  inspect(
    p(dcm),
    content=(
      #|(** val decode_cond_mode :
      #|    (word -> opcode option) -> (word -> 'a1 decoder_result) -> word -> ('a1
      #|    -> opcode -> 'a2) -> 'a2 decoder_result **)
      #|
      #|let decode_cond_mode condition f w g =
      #|  match condition w with
      #|  | Some oc ->
      #|    (match f w with
      #|     | DecUndefined -> DecUndefined
      #|     | DecUnpredictable -> DecUnpredictable
      #|     | DecInst i -> DecInst (g i oc)
      #|     | DecError m -> DecError m)
      #|  | None -> DecUndefined
    ),
  )
}

///|
test "ocaml: infix custom constructors (Extraction_infix.out)" {
  let top = bkt_mp()
  let st = bkt_state(Ocaml)
  let bool = bkt_bool(top)
  let i = bkt_ind1(top, Standard, "I", [], [
    (
      "C",
      [bkt_glob(bkt_ind_in(top, "bool")), bkt_glob(bkt_ind_in(top, "bool"))],
    ),
  ])
  bkt_register(st, bool)
  bkt_register(st, i)
  let boolt = bkt_glob(bkt_ind_in(top, "bool"))
  let it = bkt_glob(bkt_ind_in(top, "I"))
  let dtest = Dterm(
    bkt_const("test"),
    bkt_cons(it, bkt_cons_in(top, "I", 1), [
      bkt_cons(boolt, bkt_cons_in(top, "bool", 1), []),
      bkt_cons(boolt, bkt_cons_in(top, "bool", 2), []),
    ]),
    it,
  )
  let struc = bkt_struc([("bool", Dind(bool)), ("I", Dind(i)), ("test", dtest)])
  let p = (c : String) => {
    bkt_with_lang(Ocaml, () => {
      bkt_custom_inline(bkt_ind_in(top, "I"), "foo")
      bkt_custom_inline(bkt_cons_in(top, "I", 1), c)
      bkt_print_one_decl(st, struc, top, dtest)
    })
  }
  inspect(
    p("(fun (b, p) -> bar)"),
    content=(
      #|(** val test : foo **)
      #|
      #|let test =
      #|  (fun (b, p) -> bar) (True, False)
    ),
  )
  inspect(
    p("(@@?)"),
    content=(
      #|(** val test : foo **)
      #|
      #|let test =
      #|  True@@?False
    ),
  )
  inspect(
    p("(#^^)"),
    content=(
      #|(** val test : foo **)
      #|
      #|let test =
      #|  True#^^False
    ),
  )
  inspect(
    p("(@?:::)"),
    content=(
      #|(** val test : foo **)
      #|
      #|let test =
      #|  True@?:::False
    ),
  )
  inspect(
    p("(  @?:::  )"),
    content=(
      #|(** val test : foo **)
      #|
      #|let test =
      #|  True  @?:::  False
    ),
  )
  // the hack of Extract Inductive prod: an empty constructor name
  inspect(
    p(""),
    content=(
      #|(** val test : foo **)
      #|
      #|let test =
      #|  (True, False)
    ),
  )
  // the custom inductive itself prints nothing
  inspect(
    bkt_with_lang(Ocaml, () => {
      bkt_custom_inline(bkt_ind_in(top, "I"), "foo")
      bkt_print_one_decl(st, struc, top, Dind(i))
    }),
    content="",
  )
}

///|
/// [nat] with [even] / [odd] / [recursive_callback] as in
/// Extraction_callback_regressions.v.
fn bkt_nat_fixes(top : @kernel.ModPath) -> (MlDecl, MlDecl) {
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let boolt = bkt_glob(bkt_ind_in(top, "bool"))
  let nil : @list.List[MlIdent] = @list.List([])
  let o = Pusual(bkt_cons_in(top, "nat", 1))
  let s = Pusual(bkt_cons_in(top, "nat", 2))
  let rc = bkt_const("recursive_callback")
  let drc = Dfix(
    [rc],
    [
      bkt_lams(
        ["n"],
        MLcase(natt, MLrel(1), [
          (nil, o, bkt_cons(natt, bkt_cons_in(top, "nat", 1), [])),
          (bkt_ids(["k"]), s, bkt_app(MLglob(rc), [MLrel(1)])),
        ]),
      ),
    ],
    [bkt_arr([natt, natt])],
  )
  let even = bkt_const("even")
  let odd = bkt_const("odd")
  let body = (b : Int32, other : Global) => {
    bkt_lams(
      ["n"],
      MLcase(natt, MLrel(1), [
        (nil, o, bkt_cons(boolt, bkt_cons_in(top, "bool", b), [])),
        (bkt_ids(["k"]), s, bkt_app(MLglob(other), [MLrel(1)])),
      ]),
    )
  }
  let deo = Dfix([even, odd], [body(1, odd), body(2, even)], [
    bkt_arr([natt, boolt]),
    bkt_arr([natt, boolt]),
  ])
  (drc, deo)
}

///|
test "ocaml: fixpoints and callbacks (Extraction_callback_regressions.out)" {
  let top = bkt_mp()
  let st = bkt_state(Ocaml)
  let nat = bkt_nat(top)
  let bool = bkt_bool(top)
  bkt_register(st, nat)
  bkt_register(st, bool)
  let (drc, deo) = bkt_nat_fixes(top)
  let struc = bkt_struc([
    ("nat", Dind(nat)),
    ("bool", Dind(bool)),
    ("recursive_callback", drc),
    ("even", deo),
  ])
  let s = bkt_with_lang(Ocaml, () => {
    add_callback_entry("recursive_alias", bkt_const("recursive_callback"))
    add_callback_entry("even_alias", bkt_const("even"))
    add_callback_entry("odd_alias", bkt_const("odd"))
    bkt_print_one_decl(st, struc, top, drc) +
    "\n" +
    bkt_print_one_decl(st, struc, top, deo)
  })
  inspect(
    s,
    content=(
      #|(** val recursive_callback : nat -> nat **)
      #|
      #|let rec recursive_callback = function
      #|| O -> O
      #|| S k -> recursive_callback k
      #|
      #|let () = Stdlib.Callback.register "recursive_alias" recursive_callback
      #|(** val even : nat -> bool **)
      #|
      #|let rec even = function
      #|| O -> True
      #|| S k -> odd k
      #|
      #|(** val odd : nat -> bool **)
      #|
      #|and odd = function
      #|| O -> False
      #|| S k -> even k
      #|
      #|let () = Stdlib.Callback.register "even_alias" even
      #|
      #|let () = Stdlib.Callback.register "odd_alias" odd
    ),
  )
}

///|
test "ocaml: axioms, foreign constants and callbacks (Extraction_ffi.out)" {
  let top = bkt_mp()
  let st = bkt_state(Ocaml)
  let nat = bkt_nat(top)
  bkt_register(st, nat)
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let ax_fun = bkt_const("ax_fun")
  let dax = Dterm(
    ax_fun,
    MLaxiom("Extraction_ffi.ax_fun"),
    bkt_arr([natt, natt]),
  )
  let body = bkt_lams(
    ["a"],
    bkt_app(MLglob(bkt_const("add")), [
      bkt_app(MLglob(ax_fun), [MLrel(1)]),
      bkt_cons(natt, bkt_cons_in(top, "nat", 2), [
        bkt_cons(natt, bkt_cons_in(top, "nat", 1), []),
      ]),
    ]),
  )
  let dex = Dterm(bkt_const("exact_fun"), body, bkt_arr([natt, natt]))
  let dex2 = Dterm(bkt_const("exact_fun2"), body, bkt_arr([natt, natt]))
  let dadd = Dterm(
    bkt_const("add"),
    MLexn("UNUSED"),
    bkt_arr([natt, natt, natt]),
  )
  let struc = bkt_struc([
    ("nat", Dind(nat)),
    ("ax_fun", dax),
    ("add", dadd),
    ("exact_fun", dex),
    ("exact_fun2", dex2),
  ])
  let p = (d : MlDecl) => bkt_print_one_decl(st, struc, top, d)
  let s = bkt_with_lang(Ocaml, () => {
    let s1 = p(dax)
    add_foreign_entries(@list.List([ax_fun]))
    add_custom(ax_fun, @list.List([]), "my_c_fun")
    let s2 = p(dax)
    let s3 = p(dex)
    add_foreign_entries(@list.List([bkt_const("exact_fun")]))
    add_custom(bkt_const("exact_fun"), @list.List([]), "my_exact_c_fun")
    let s4 = p(dex)
    add_callback_entry("call_exact_fun", bkt_const("exact_fun2"))
    let s5 = p(dex2)
    callback_map.val = @sorted_map.SortedMap::empty()
    let s6 = p(dex2)
    [s1, s2, s3, s4, s5, s6].join("\n")
  })
  inspect(
    s,
    content=(
      #|(** val ax_fun : nat -> nat **)
      #|
      #|let ax_fun =
      #|  failwith "AXIOM TO BE REALIZED (Extraction_ffi.ax_fun)"
      #|(** val ax_fun : nat -> nat **)
      #|
      #|external ax_fun: nat -> nat = "my_c_fun"
      #|(** val exact_fun : nat -> nat **)
      #|
      #|let exact_fun a =
      #|  add (ax_fun a) (S O)
      #|(** val exact_fun : nat -> nat **)
      #|
      #|external exact_fun: nat -> nat = "my_exact_c_fun"
      #|(** val exact_fun2 : nat -> nat **)
      #|
      #|let exact_fun2 a =
      #|  add (ax_fun a) (S O)
      #|
      #|let () = Stdlib.Callback.register "call_exact_fun" exact_fun2
      #|(** val exact_fun2 : nat -> nat **)
      #|
      #|let exact_fun2 a =
      #|  add (ax_fun a) (S O)
    ),
  )
}

///|
test "ocaml: custom matches, if-then-else, let-in, local fixpoints, literals" {
  let top = bkt_mp()
  let st = bkt_state(Ocaml)
  let nat = bkt_nat(top)
  let bool = bkt_bool(top)
  bkt_register(st, nat)
  bkt_register(st, bool)
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let boolt = bkt_glob(bkt_ind_in(top, "bool"))
  let nil : @list.List[MlIdent] = @list.List([])
  let add = bkt_const("add")
  let dadd = Dfix(
    [add],
    [
      bkt_lams(
        ["n", "m"],
        MLcase(natt, MLrel(2), [
          (nil, Pusual(bkt_cons_in(top, "nat", 1)), MLrel(1)),
          (
            bkt_ids(["p"]),
            Pusual(bkt_cons_in(top, "nat", 2)),
            bkt_cons(natt, bkt_cons_in(top, "nat", 2), [
              bkt_app(MLglob(add), [MLrel(1), MLrel(2)]),
            ]),
          ),
        ]),
      ),
    ],
    [bkt_arr([natt, natt, natt])],
  )
  let andb = Dterm(
    bkt_const("andb"),
    bkt_lams(
      ["b", "c"],
      MLcase(boolt, MLrel(2), [
        (nil, Pusual(bkt_cons_in(top, "bool", 1)), MLrel(1)),
        (
          nil,
          Pusual(bkt_cons_in(top, "bool", 2)),
          bkt_cons(boolt, bkt_cons_in(top, "bool", 2), []),
        ),
      ]),
    ),
    bkt_arr([boolt, boolt, boolt]),
  )
  let double = Dterm(
    bkt_const("double"),
    bkt_lams(
      ["x"],
      MLletin(
        Id("y"),
        bkt_app(MLglob(add), [MLrel(1), MLrel(1)]),
        bkt_app(MLglob(add), [MLrel(1), MLrel(1)]),
      ),
    ),
    bkt_arr([natt, natt]),
  )
  let h = Dterm(
    bkt_const("h"),
    bkt_lams(
      ["n"],
      bkt_app(
        MLfix(0, ["loop"], [bkt_lams(["m"], bkt_app(MLrel(2), [MLrel(1)]))]),
        [MLrel(1)],
      ),
    ),
    bkt_arr([natt, natt]),
  )
  let e = Dterm(
    bkt_const("e"),
    bkt_lams(
      ["x"],
      bkt_app(MLglob(add), [MLexn("absurd case"), MLdummy(Kprop)]),
    ),
    bkt_arr([natt, natt]),
  )
  let lit1 = Dterm(bkt_const("lit1"), MLuint(5L), Tunknown)
  let lit2 = Dterm(bkt_const("lit2"), MLfloat(1.5), Tunknown)
  let lit3 = Dterm(bkt_const("lit3"), MLstring(b"a\"b"), Tunknown)
  let lit4 = Dterm(
    bkt_const("lit4"),
    MLparray([MLuint(1L), MLuint(2L)], MLuint(0L)),
    Tunknown,
  )
  let tup = Dterm(
    bkt_const("tup"),
    MLtuple(bkt_l([MLuint(1L), MLmagic(MLuint(2L))])),
    Tunknown,
  )
  let struc = bkt_struc([
    ("nat", Dind(nat)),
    ("bool", Dind(bool)),
    ("add", dadd),
    ("andb", andb),
    ("double", double),
    ("h", h),
    ("e", e),
    ("lit1", lit1),
    ("lit2", lit2),
    ("lit3", lit3),
    ("lit4", lit4),
    ("tup", tup),
  ])
  let s = bkt_with_lang(Ocaml, () => {
    let p = (d : MlDecl) => bkt_print_one_decl(st, struc, top, d)
    let s1 = [p(double), p(h), p(e), p(lit1), p(lit2), p(lit3), p(lit4), p(tup)]
    // Extract Inductive bool => "bool" [ "true" "false" ]
    bkt_custom_inline(bkt_ind_in(top, "bool"), "bool")
    bkt_custom_inline(bkt_cons_in(top, "bool", 1), "true")
    bkt_custom_inline(bkt_cons_in(top, "bool", 2), "false")
    // Extract Inductive nat => "int" [ "0" "succ" ] "(fun fO fS n -> ...)"
    bkt_custom_inline(bkt_ind_in(top, "nat"), "int")
    bkt_custom_inline(bkt_cons_in(top, "nat", 1), "0")
    bkt_custom_inline(bkt_cons_in(top, "nat", 2), "succ")
    add_custom_match(
      bkt_ind_in(top, "nat"),
      "(fun fO fS n -> if n=0 then fO () else fS (n-1))",
    )
    (s1 + [p(dadd), p(andb), p(Dind(nat))]).join("\n")
  })
  inspect(
    s,
    content=(
      #|(** val double : nat -> nat **)
      #|
      #|let double x =
      #|  let y = add x x in add y y
      #|(** val h : nat -> nat **)
      #|
      #|let h n =
      #|  let rec loop m =
      #|    loop m
      #|  in loop n
      #|(** val e : nat -> nat **)
      #|
      #|let e x =
      #|  add (assert false (* absurd case *)) __
      #|(** val lit1 : __ **)
      #|
      #|let lit1 =
      #|  (Uint63.of_int (5))
      #|(** val lit2 : __ **)
      #|
      #|let lit2 =
      #|  (Float64.of_float (0x1.8p+0))
      #|(** val lit3 : __ **)
      #|
      #|let lit3 =
      #|  (Pstring.unsafe_of_string "a\"b")
      #|(** val lit4 : __ **)
      #|
      #|let lit4 =
      #|  (ExtrNative.of_array [|(Uint63.of_int (1)); (Uint63.of_int (2))|]
      #|    (Uint63.of_int (0)))
      #|(** val tup : __ **)
      #|
      #|let tup =
      #|  ((Uint63.of_int (1)), (Obj.magic (Uint63.of_int (2))))
      #|(** val add : int -> int -> int **)
      #|
      #|let rec add n m =
      #|  (fun fO fS n -> if n=0 then fO () else fS (n-1))
      #|    (fun _ -> m)
      #|    (fun p -> succ (add p m))
      #|    n
      #|(** val andb : bool -> bool -> bool **)
      #|
      #|let andb b c =
      #|  if b then c else false
      #|
    ),
  )
}

///|
test "ocaml: coinductives, type definitions, logical, mutual and empty inductives" {
  let top = bkt_mp()
  let st = bkt_state(Ocaml)
  let nat = bkt_nat(top)
  bkt_register(st, nat)
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let streamt = (t : MlType) => {
    Tglob(bkt_ind_in(top, "stream"), @list.List([t]))
  }
  let stream = bkt_ind1(top, Coinductive, "stream", ["A"], [
    ("Cons", [Tvar(1), streamt(Tvar(1))]),
  ])
  bkt_register(st, stream)
  let ones = Dterm(
    bkt_const("ones"),
    bkt_cons(streamt(natt), bkt_cons_in(top, "stream", 1), [
      bkt_cons(natt, bkt_cons_in(top, "nat", 2), [
        bkt_cons(natt, bkt_cons_in(top, "nat", 1), []),
      ]),
      MLglob(bkt_const("ones")),
    ]),
    streamt(natt),
  )
  let hd = Dterm(
    bkt_const("hd"),
    bkt_lams(
      ["s"],
      MLcase(streamt(Tvar(1)), MLrel(1), [
        (bkt_ids(["a", "tl"]), Pusual(bkt_cons_in(top, "stream", 1)), MLrel(2)),
      ]),
    ),
    bkt_arr([streamt(Tvar(1)), Tvar(1)]),
  )
  let pair = Dtype(
    bkt_const("pair"),
    @list.List(["A"]),
    Tglob(bkt_ind_in(top, "prod"), @list.List([Tvar(1), Tvar(1)])),
  )
  let ax = Dtype(bkt_const("ax"), @list.List([]), Taxiom)
  let ct = Dtype(bkt_const("ct"), @list.List(["A"]), Tunknown)
  // P (logical) and t, u mutual
  let tt = bkt_glob(bkt_ind_in(top, "t"))
  let mutual : MlInd = {
    ind_kind: Standard,
    ind_nparams: 0,
    ind_packets: [
      {
        ip_typename: "P",
        ip_typename_ref: {
          glob: IndRef({ mind: bkt_kn(top, "t"), idx: 0, }),
          inst: InfvInst::empty(),
        },
        ip_consnames: ["p1", "p2"],
        ip_consnames_ref: [],
        ip_logical: true,
        ip_sign: @list.List([]),
        ip_vars: @list.List([]),
        ip_types: [],
      },
      {
        ip_typename: "t",
        ip_typename_ref: {
          glob: IndRef({ mind: bkt_kn(top, "t"), idx: 1, }),
          inst: InfvInst::empty(),
        },
        ip_consnames: ["A"],
        ip_consnames_ref: [
          {
            glob: ConstructRef({
              ind: { mind: bkt_kn(top, "t"), idx: 1, },
              idx: 1,
            }),
            inst: InfvInst::empty(),
          },
        ],
        ip_logical: false,
        ip_sign: @list.List([]),
        ip_vars: @list.List([]),
        ip_types: [
          @list.List([
            Tglob(
              {
                glob: IndRef({ mind: bkt_kn(top, "t"), idx: 2, }),
                inst: InfvInst::empty(),
              },
              @list.List([]),
            ),
          ]),
        ],
      },
      {
        ip_typename: "u",
        ip_typename_ref: {
          glob: IndRef({ mind: bkt_kn(top, "t"), idx: 2, }),
          inst: InfvInst::empty(),
        },
        ip_consnames: ["B", "C"],
        ip_consnames_ref: [
          {
            glob: ConstructRef({
              ind: { mind: bkt_kn(top, "t"), idx: 2, },
              idx: 1,
            }),
            inst: InfvInst::empty(),
          },
          {
            glob: ConstructRef({
              ind: { mind: bkt_kn(top, "t"), idx: 2, },
              idx: 2,
            }),
            inst: InfvInst::empty(),
          },
        ],
        ip_logical: false,
        ip_sign: @list.List([]),
        ip_vars: @list.List([]),
        ip_types: [
          @list.List([
            Tglob(
              {
                glob: IndRef({ mind: bkt_kn(top, "t"), idx: 1, }),
                inst: InfvInst::empty(),
              },
              @list.List([]),
            ),
            natt,
          ]),
          @list.List([]),
        ],
      },
    ],
    ind_equiv: NoEquiv,
  }
  ignore(tt)
  bkt_register(st, mutual)
  let empty = bkt_ind1(top, Standard, "empty", [], [])
  bkt_register(st, empty)
  let ren = {
    ..bkt_ind1(top, Standard, "r", [], [("R", [])]),
    ind_equiv: RenEquiv("M"),
  }
  bkt_register(st, ren)
  let struc = bkt_struc([
    ("nat", Dind(nat)),
    ("stream", Dind(stream)),
    ("ones", ones),
    ("hd", hd),
    ("pair", pair),
    ("ax", ax),
    ("ct", ct),
    ("t", Dind(mutual)),
    ("empty", Dind(empty)),
    ("r", Dind(ren)),
  ])
  let s = bkt_with_lang(Ocaml, () => {
    let p = (d : MlDecl) => bkt_print_one_decl(st, struc, top, d)
    let s1 = [
      p(Dind(stream)),
      p(ones),
      p(hd),
      p(pair),
      p(ax),
      p(Dind(mutual)),
      p(Dind(empty)),
      p(Dind(ren)),
    ]
    // Extract Constant ct "'a" => "'a list"
    add_custom(bkt_const("ct"), @list.List(["'a"]), "'a list")
    (s1 + [p(ct)]).join("\n")
  })
  inspect(
    s,
    content=(
      #|type 'a stream = 'a __stream Lazy.t
      #|and 'a __stream =
      #|| Cons of 'a * 'a stream
      #|(** val ones : nat stream **)
      #|
      #|let ones =
      #|  lazy (Cons ((S O), ones))
      #|(** val hd : 'a1 stream -> 'a1 **)
      #|
      #|let hd s =
      #|  let Cons (a, tl) = Lazy.force s in a
      #|type 'a pair = ('a, 'a) prod
      #|type ax (* AXIOM TO BE REALIZED *)
      #|(* P : logical inductive *)
      #|(* with constructors : p1 p2 *)
      #|type t =
      #|| A of u
      #|and u =
      #|| B of t * nat
      #|| C
      #|type empty = |
      #|type r = M.r =
      #|| R
      #|type 'a ct = 'a list
    ),
  )
}

///|
test "ocaml: signatures (pp_sig)" {
  let top = bkt_mp()
  let mp_m = @kernel.ModPath::MPdot(top, "M")
  let mp_s = @kernel.ModPath::MPdot(top, "S")
  let mp_f = @kernel.ModPath::MPdot(top, "F")
  let x : @kernel.MBId = {
    uid: 7,
    id: "X",
    dp: @kernel.DirPath::make(["Bkt", "Top"]),
  }
  let st = bkt_state(Ocaml)
  let nat = bkt_nat(top)
  bkt_register(st, nat)
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let sign : MlSignature = @list.List([
    (
      top,
      @list.List([
        ("nat", Spec(Sind(nat))),
        ("add", Spec(Sval(bkt_const("add"), bkt_arr([natt, natt, natt])))),
        ("t", Spec(Stype(bkt_const("t"), @list.List(["A"]), None))),
        ("ax", Spec(Stype(bkt_const("ax"), @list.List([]), Some(Taxiom)))),
        ("two", Spec(Stype(bkt_const("two"), @list.List([]), Some(natt)))),
        (
          "M",
          Smodule(
            MTsig(
              mp_m,
              @list.List([("x", Spec(Sval(bkt_const_in(mp_m, "x"), natt)))]),
            ),
          ),
        ),
        (
          "S",
          Smodtype(
            MTsig(
              mp_s,
              @list.List([
                (
                  "u",
                  Spec(Stype(bkt_const_in(mp_s, "u"), @list.List([]), None)),
                ),
              ]),
            ),
          ),
        ),
        (
          "F",
          Smodtype(
            MTfunsig(
              x,
              MTident(mp_s),
              MTsig(
                mp_f,
                @list.List([("y", Spec(Sval(bkt_const_in(mp_f, "y"), natt)))]),
              ),
            ),
          ),
        ),
        (
          "W",
          Smodule(
            MTwith(
              MTident(mp_s),
              ML_With_type(
                InfvInst::empty(),
                @list.List(["u"]),
                @list.List([]),
                natt,
              ),
            ),
          ),
        ),
        (
          "V",
          Smodule(
            MTwith(MTident(mp_s), ML_With_module(@list.List(["Z"]), mp_m)),
          ),
        ),
      ]),
    ),
  ])
  let s = bkt_with_lang(Ocaml, () => {
    st.reset()
    let si = st.set_phase(Intf)
    let d = descr()
    let usf = { mldummy: false, tdummy: false, tunknown: true, magic: false, }
    bkt_render([
      (d.sig_preamble)(
        si,
        "Main",
        Some(@lib.str("a comment")),
        @sorted_set.SortedSet::empty(),
        usf,
      ),
      (d.pp_sig)(si, sign),
    ])
  })
  inspect(
    s,
    content=(
      #|(* a comment *)
      #|
      #|
      #|type __ = Obj.t
      #|
      #|type nat =
      #|| O
      #|| S of nat
      #|
      #|val add : nat -> nat -> nat
      #|
      #|type 'a t
      #|
      #|type ax (* AXIOM TO BE REALIZED *)
      #|
      #|type two = nat
      #|
      #|module M :
      #| sig
      #|  val x : nat
      #| end
      #|
      #|module type S =
      #| sig
      #|  type u
      #| end
      #|
      #|module type F =
      #| functor (X:S) ->
      #| sig
      #|  val y : nat
      #| end
      #|
      #|module W :
      #| S with type u = nat
      #|
      #|module V :
      #| S with module Z = M
      #|
    ),
  )
}

// Haskell

///|
test "haskell: type definitions and singletons (bug_20711.out)" {
  let top = bkt_mp()
  let st = bkt_state(Haskell)
  let bool = bkt_bool(top)
  bkt_register(st, bool)
  let foo = Dtype(
    bkt_const("foo"),
    @list.List([]),
    bkt_glob(bkt_ind_in(top, "bool")),
  )
  let wrapper = bkt_ind1(top, Singleton, "Wrapper", [], [
    ("Build_Wrapper", [bkt_glob(bkt_const("foo"))]),
  ])
  bkt_register(st, wrapper)
  let struc = bkt_struc([
    ("bool", Dind(bool)),
    ("foo", foo),
    ("Wrapper", Dind(wrapper)),
  ])
  let s = bkt_with_lang(Haskell, () => bkt_print_structure(st, struc))
  inspect(
    s,
    content=(
      #|module Main where
      #|
      #|import qualified Prelude
      #|
      #|data Bool =
      #|   True
      #| | False
      #|
      #|type Foo = Bool
      #|
      #|type Wrapper = Foo
      #|  -- singleton inductive, whose constructor was Build_Wrapper
      #|  
      #|
    ),
  )
}

///|
test "haskell: logical inductives (bug_17369.out, Printing Width 60)" {
  let top = bkt_mp()
  let st = bkt_state(Haskell)
  let p = bkt_ind1(
    top,
    Standard,
    "my_inductive_prop",
    [],
    [1, 2, 3, 4, 5, 6, 7].map(i => ("constr_\{i}", [])),
    logical=true,
  )
  let struc = bkt_struc([("my_inductive_prop", Dind(p))])
  let s = bkt_with_lang(Haskell, () => {
    bkt_print_one_decl(st, struc, top, Dind(p), margin=60)
  })
  inspect(
    s,
    content=(
      #|{- my_inductive_prop : logical inductive
      #|   with constructors : constr_1 constr_2 constr_3 constr_4
      #|   constr_5 constr_6 constr_7 -}
    ),
  )
}

///|
test "haskell: functions, cases, let-in, unsafeCoerce and the preamble" {
  let top = bkt_mp()
  let st = bkt_state(Haskell)
  let nat = bkt_nat(top)
  let option = bkt_option(top)
  bkt_register(st, nat)
  bkt_register(st, option)
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let optt = (t : MlType) => Tglob(bkt_ind_in(top, "option"), @list.List([t]))
  let nil : @list.List[MlIdent] = @list.List([])
  let add = bkt_const("add")
  let dadd = Dfix(
    [add],
    [
      bkt_lams(
        ["n", "m"],
        MLcase(natt, MLrel(2), [
          (nil, Pusual(bkt_cons_in(top, "nat", 1)), MLrel(1)),
          (
            bkt_ids(["p"]),
            Pusual(bkt_cons_in(top, "nat", 2)),
            bkt_cons(natt, bkt_cons_in(top, "nat", 2), [
              bkt_app(MLglob(add), [MLrel(1), MLrel(2)]),
            ]),
          ),
        ]),
      ),
    ],
    [bkt_arr([natt, natt, natt])],
  )
  let double = Dterm(
    bkt_const("double"),
    bkt_lams(
      ["x"],
      MLletin(
        Id("y"),
        bkt_app(MLglob(add), [MLrel(1), MLrel(1)]),
        bkt_app(MLglob(add), [MLrel(1), MLrel(1)]),
      ),
    ),
    bkt_arr([natt, natt]),
  )
  let get = Dterm(
    bkt_const("get"),
    bkt_lams(
      ["o", "d"],
      MLcase(optt(Tvar(1)), MLrel(2), [
        (bkt_ids(["x"]), Pusual(bkt_cons_in(top, "option", 1)), MLrel(1)),
        (nil, Pusual(bkt_cons_in(top, "option", 2)), MLrel(1)),
      ]),
    ),
    bkt_arr([optt(Tvar(1)), Tvar(1), Tvar(1)]),
  )
  let c = Dterm(
    bkt_const("c"),
    bkt_lams(["x"], MLmagic(MLrel(1))),
    bkt_arr([natt, Tunknown]),
  )
  let ax = Dtype(bkt_const("ax"), @list.List([]), Taxiom)
  let e = Dterm(bkt_const("e"), MLexn("absurd case"), natt)
  let struc = bkt_struc([
    ("nat", Dind(nat)),
    ("option", Dind(option)),
    ("add", dadd),
    ("double", double),
    ("get", get),
    ("c", c),
    ("ax", ax),
    ("e", e),
  ])
  let s = bkt_with_lang(Haskell, () => bkt_print_structure(st, struc))
  inspect(
    s,
    content=(
      #|{-# OPTIONS_GHC -cpp -XMagicHash #-}
      #|{- For Hugs, use the option -F"cpp -P -traditional" -}
      #|
      #|module Main where
      #|
      #|import qualified Prelude
      #|
      #|#ifdef __GLASGOW_HASKELL__
      #|import qualified GHC.Base
      #|#if __GLASGOW_HASKELL__ >= 900
      #|import qualified GHC.Exts
      #|#endif
      #|#else
      #|-- HUGS
      #|import qualified IOExts
      #|#endif
      #|
      #|#ifdef __GLASGOW_HASKELL__
      #|unsafeCoerce :: a -> b
      #|#if __GLASGOW_HASKELL__ >= 900
      #|unsafeCoerce = GHC.Exts.unsafeCoerce#
      #|#else
      #|unsafeCoerce = GHC.Base.unsafeCoerce#
      #|#endif
      #|#else
      #|-- HUGS
      #|unsafeCoerce :: a -> b
      #|unsafeCoerce = IOExts.unsafeCoerce
      #|#endif
      #|
      #|#ifdef __GLASGOW_HASKELL__
      #|type Any = GHC.Base.Any
      #|#else
      #|-- HUGS
      #|type Any = ()
      #|#endif
      #|
      #|data Nat =
      #|   O
      #| | S Nat
      #|
      #|data Option a =
      #|   Some a
      #| | None
      #|
      #|add :: Nat -> Nat -> Nat
      #|add n m =
      #|  case n of {
      #|   O -> m;
      #|   S p -> S (add p m)}
      #|
      #|double :: Nat -> Nat
      #|double x =
      #|  let {y = add x x} in add y y
      #|
      #|get :: (Option a1) -> a1 -> a1
      #|get o d =
      #|  case o of {
      #|   Some x -> x;
      #|   None -> d}
      #|
      #|c :: Nat -> Any
      #|c x =
      #|  unsafeCoerce x
      #|
      #|type Ax = () -- AXIOM TO BE REALIZED
      #|  
      #|
      #|e :: Nat
      #|e =
      #|  Prelude.error "absurd case"
      #|
      #|
    ),
  )
}

///|
test "haskell: invalid file names" {
  let msg = try haskell_id_of_filename("not-an-id") catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => ""
  }
  assert_eq(msg, "Extraction: provided filename is not a valid identifier")
  assert_eq(haskell_id_of_filename("Main") catch { _ => "" }, "Main")
}

// Scheme

///|
test "scheme: inlined customs (bug_19806.out)" {
  let top = bkt_mp()
  let st = bkt_state(Scheme)
  let y = Dterm(
    bkt_const("y"),
    MLglob(bkt_const("x")),
    bkt_glob(bkt_const("X")),
  )
  let struc = bkt_struc([("y", y)])
  let s = bkt_with_lang(Scheme, () => {
    add_custom(bkt_const("X"), @list.List([]), "X")
    bkt_custom_inline(bkt_const("x"), "test")
    bkt_print_one_decl(st, struc, top, y)
  })
  inspect(
    s,
    content=(
      #|(define y test)
      #|
      #|
    ),
  )
}

///|
test "scheme: lambdas, matches, letrec, let, quasi-quoted constructors, delay/force" {
  let top = bkt_mp()
  let st = bkt_state(Scheme)
  let nat = bkt_nat(top)
  bkt_register(st, nat)
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let streamt = Tglob(bkt_ind_in(top, "stream"), @list.List([]))
  let stream = bkt_ind1(top, Coinductive, "stream", [], [
    ("Cons", [natt, streamt]),
  ])
  bkt_register(st, stream)
  let nil : @list.List[MlIdent] = @list.List([])
  let add = bkt_const("add")
  let add_body = bkt_lams(
    ["n", "m"],
    MLcase(natt, MLrel(2), [
      (nil, Pusual(bkt_cons_in(top, "nat", 1)), MLrel(1)),
      (
        bkt_ids(["p"]),
        Pusual(bkt_cons_in(top, "nat", 2)),
        bkt_cons(natt, bkt_cons_in(top, "nat", 2), [
          bkt_app(MLglob(add), [MLrel(1), MLrel(2)]),
        ]),
      ),
    ]),
  )
  let dadd = Dfix([add], [add_body], [bkt_arr([natt, natt, natt])])
  let double = Dterm(
    bkt_const("double"),
    bkt_lams(
      ["x'"],
      MLletin(
        Id("y"),
        bkt_app(MLglob(add), [MLrel(1), MLrel(1)]),
        bkt_app(MLglob(add), [MLrel(1), MLdummy(Kprop)]),
      ),
    ),
    bkt_arr([natt, natt]),
  )
  let h = Dterm(
    bkt_const("h"),
    bkt_lams(
      ["n"],
      bkt_app(
        MLfix(0, ["loop"], [bkt_lams(["m"], bkt_app(MLrel(2), [MLrel(1)]))]),
        [MLrel(1)],
      ),
    ),
    bkt_arr([natt, natt]),
  )
  let zeros = Dterm(
    bkt_const("zeros"),
    bkt_cons(streamt, bkt_cons_in(top, "stream", 1), [
      bkt_cons(natt, bkt_cons_in(top, "nat", 1), []),
      MLglob(bkt_const("zeros")),
    ]),
    streamt,
  )
  let shd = Dterm(
    bkt_const("shd"),
    bkt_lams(
      ["s"],
      MLcase(streamt, MLrel(1), [
        (bkt_ids(["a", "tl"]), Pusual(bkt_cons_in(top, "stream", 1)), MLrel(2)),
      ]),
    ),
    bkt_arr([streamt, natt]),
  )
  let e = Dterm(bkt_const("e"), MLexn("absurd case"), natt)
  let a = Dterm(bkt_const("a"), MLaxiom("M.a"), natt)
  let unused = Dfix([bkt_const("unused")], [MLexn("UNUSED")], [natt])
  let struc = bkt_struc([
    ("nat", Dind(nat)),
    ("stream", Dind(stream)),
    ("add", dadd),
    ("double", double),
    ("h", h),
    ("zeros", zeros),
    ("shd", shd),
    ("e", e),
    ("a", a),
    ("unused", unused),
  ])
  let s = bkt_with_lang(Scheme, () => bkt_print_structure(st, struc))
  inspect(
    s,
    content=(
      #|;; This extracted scheme code relies on some additional macros
      #|;; available at http://www.pps.univ-paris-diderot.fr/~letouzey/scheme
      #|(load "macros_extr.scm")
      #|
      #|(define __ (lambda (_) __))
      #|
      #|(define add (lambdas (n m) (match n
      #|                              ((O) m)
      #|                              ((S p) `(S ,(@ add p m))))))
      #|  
      #|(define double (lambda (x~) (let ((y (@ add x~ x~))) (@ add y __))))
      #|
      #|(define h (lambda (n) (letrec ((loop
      #|                              (lambda (m)
      #|                              (loop m))))
      #|                              (loop n))))
      #|
      #|(define zeros (delay `(Cons ,`(O) ,zeros)))
      #|
      #|(define shd (lambda (s) (match (force
      #|                           s)
      #|                           ((Cons a0 tl) a0))))
      #|
      #|(define e (error "absurd case"))
      #|
      #|(define a (error "AXIOM TO BE REALIZED (M.a)"))
      #|
      #|
    ),
  )
}

///|
test "scheme: unsupported tuples and custom matches" {
  let top = bkt_mp()
  let st = bkt_state(Scheme)
  let nat = bkt_nat(top)
  bkt_register(st, nat)
  let natt = bkt_glob(bkt_ind_in(top, "nat"))
  let nil : @list.List[MlIdent] = @list.List([])
  let tup = Dterm(bkt_const("tup"), MLtuple(bkt_l([MLdummy(Kprop)])), Tunknown)
  let pred = Dterm(
    bkt_const("pred"),
    bkt_lams(
      ["n"],
      MLcase(natt, MLrel(1), [
        (nil, Pusual(bkt_cons_in(top, "nat", 1)), MLrel(1)),
        (bkt_ids(["p"]), Pusual(bkt_cons_in(top, "nat", 2)), MLrel(1)),
      ]),
    ),
    bkt_arr([natt, natt]),
  )
  // [print_one_decl] first runs [pp_struct] on the whole structure
  let struc = bkt_struc([("nat", Dind(nat)), ("tup", tup)])
  let msg = bkt_with_lang(Scheme, () => {
    bkt_print_one_decl(st, struc, top, tup) catch {
      e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
    }
  })
  assert_eq(msg, "Cannot handle tuples in Scheme yet.")
  let s = bkt_with_lang(Scheme, () => {
    add_custom_match(bkt_ind_in(top, "nat"), "(lambda (fO fS n) ...)")
    bkt_print_one_decl(
      st,
      bkt_struc([("nat", Dind(nat)), ("pred", pred)]),
      top,
      pred,
    )
  })
  inspect(
    s,
    content=(
      #|(define pred (lambda (n)
      #|  ((lambda (fO fS n) ...)
      #|     (lambda (_) n)
      #|     (lambda (p) p)
      #|     n)))
      #|
      #|
    ),
  )
}

// JSON

///|
test "json: preamble, inductives, types, terms and patterns" {
  let top = bkt_mp()
  let st = bkt_state(JSON)
  let bool = bkt_bool(top)
  bkt_register(st, bool)
  let boolt = bkt_glob(bkt_ind_in(top, "bool"))
  let nil : @list.List[MlIdent] = @list.List([])
  let ty = Dtype(
    bkt_const("pr"),
    @list.List(["A"]),
    bkt_arr([Tvar(1), Tvar(2)]),
  )
  let neg = Dterm(
    bkt_const("neg"),
    bkt_lams(
      ["b"],
      MLcase(boolt, MLrel(1), [
        (nil, Pusual(bkt_cons_in(top, "bool", 1)), MLstring(b"a\"b")),
        (bkt_ids(["x"]), Prel(1), MLmagic(MLdummy(Kprop))),
      ]),
    ),
    bkt_arr([boolt, Tunknown]),
  )
  let struc = bkt_struc([("bool", Dind(bool)), ("pr", ty), ("neg", neg)])
  let s = bkt_with_lang(JSON, () => bkt_print_structure(st, struc))
  inspect(
    s,
    content=(
      #|{
      #|  "what": "module", "name": "Main", "need_magic": false, "need_dummy": true,
      #|  "used_modules": [
      #|    
      #|  ],
      #|  "declarations": [
      #|    {
      #|      "what": "decl:ind", "name": "bool", "argnames": [
      #|        
      #|      ],
      #|      "constructors": [
      #|        {
      #|          "name": "True", "argtypes": [
      #|            
      #|          ]
      #|        }, {
      #|          "name": "False", "argtypes": [
      #|            
      #|          ]
      #|        }
      #|      ]
      #|    },
      #|    {
      #|      "what": "decl:type", "name": "pr", "argnames": [
      #|        "A"
      #|      ],
      #|      "value": {
      #|        "what": "type:arrow", "left": {
      #|          "what": "type:var", "name": "A"
      #|        }, "right": {
      #|          "what": "type:varidx", "name": 2
      #|        }
      #|      }
      #|    },
      #|    {
      #|      "what": "decl:term", "name": "neg",
      #|      "type": {
      #|        "what": "type:arrow",
      #|        "left": {
      #|          "what": "type:glob", "name": "bool", "args": [
      #|            
      #|          ]
      #|        }, "right": {
      #|          "what": "type:unknown"
      #|        }
      #|      },
      #|      "value": {
      #|        "what": "expr:lambda", "argnames": [
      #|          "b"
      #|        ],
      #|        "body": {
      #|          "what": "expr:case", "expr": {
      #|            "what": "expr:rel", "name": "b"
      #|          },
      #|          "cases": [
      #|            {
      #|              "what": "case",
      #|              "pat": {
      #|                "what": "pat:constructor", "name": "True", "argnames": [
      #|                  
      #|                ]
      #|              }, "body": {
      #|                "what": "expr:string", "string": "a""b"
      #|              }
      #|            },
      #|            {
      #|              "what": "case", "pat": {
      #|                "what": "pat:rel", "name": "x"
      #|              },
      #|              "body": {
      #|                "what": "expr:coerce", "value": {
      #|                  "what": "expr:dummy"
      #|                }
      #|              }
      #|            }
      #|          ]
      #|        }
      #|      }
      #|    }
      #|  ]
      #|}
      #|
    ),
  )
}
