// Port of plugins/micromega/zify.ml (+ zify.mli): the [zify] tables
// ([Add Zify InjTyp], [Add Zify BinOp], ..., [Show Zify ...]) and the
// tactics [zify_op], [zify_saturate], [zify_iter_specs], [zify_iter_let],
// [zify_elim_let]. This file holds the library references, the tables and
// their declaration ([MakeTable]); zify_part2.mbt holds the translation
// ([CstrTable] on) and the tactics; zify_hashtbl.mbt the [Hashtbl]s of
// [CstrTable].
//
// Deviations:
// - Names. The references [rocq_InjTyp ()], [mkapp ()], [op_and ()], ...
//   (thunks upstream) are functions of no argument raising
//   [@library.NotFoundRef] ([Rocqlib.lib_ref]); they are named in
//   snake case ([rocq_injtyp], [op_true], [op_i], ...). The submodules
//   [EInjT], [EBinOpT], ... are the structs of the same names (record
//   literals are written [T::{ .. }] since several share field names);
//   the [decl_kind] constructors keep their names. The two [pp_prf] and
//   [interp_prf] are [pp_prf0] / [pp_prf] and [interp_prf0] /
//   [interp_prf], the inner [trans_expr], [app_unop], [trans_binrel],
//   [mkprf], [trans_bin_prop] (wrapped by a debug message) are
//   [trans_expr0], ...; the summary [saturate] is [saturate_ref] (the
//   tactic [saturate] is the function [saturate()]); [register_constr]
//   of [MakeTable] is [table_register_constr], the one of the [spec_env]
//   is [spec_register_constr].
// - The functor [MakeTable (E : Elt)] is the function [make_table] taking
//   the record [Elt] (its [mk_elt] and [cast] are combined into
//   [mk_decl], its [dest] is a predicate) and returning a [ZifyTable];
//   the instances [InjTable], [BinOp], ... are the top-level values
//   [inj_table], [binop_table], ... (their library objects are declared
//   when they are evaluated: they are kept alive in init_order.mbt, with
//   the CDebug flag and the summaries, in upstream's order).
// - [ConstrMap] ([Environ.QGlobRef.Map] of lists) is a sorted map on
//   [GlobRef] whose keys are canonized at every operation, as [QMap] does
//   (so [Show Zify] lists the keys in upstream's order); [HConstr]
//   ([Map.Make] on [Termops.ConstrData.compare], only added to and looked
//   up) is a sorted map keyed by [ZConstrKey]; [CstrTable.HConstr] is
//   [ZHashtbl] (zify_hashtbl.mbt), whose folds visit the bindings in
//   OCaml's order.
// - Errors. [Not_found] (from [QGlobRef.Map.find], [find_option],
//   [Nametab.locate], [HConstr.find]) is [@clib.NotFound] and [DestKO]
//   [@kernel.DestKO], matched through [@lib.Loc::strip]; [assert false]
//   aborts; [raise (CErrors.anomaly ..)] is [@lib.anomaly]; [failwith] is
//   [Failure]. Out-of-bounds array accesses ([a.(i)] on the projections
//   of an instance or the arguments of a term) raise
//   [@clib.InvalidArgument("index out of bounds")] and [Array.sub]
//   [@clib.InvalidArgument("Array.sub")] as in OCaml (noncritical errors,
//   see PORTING.md, "Errors"), [List.for_all2] on lists of different
//   lengths [@clib.InvalidArgument("List.for_all2")].
// - Evaluation order. OCaml evaluates the fields of records, the
//   components of tuples and the arguments of functions right to left:
//   this is kept where a lookup that may fail ([lib_ref] of a
//   [ZifyClasses] name, an out-of-bounds projection) or a side effect
//   (the registration of terms in [CstrTable], debug messages) can
//   observe it: the [mk_elt] functions compute their fields from the
//   last one, [eq_proof] looks up [ZifyClasses.eq] before
//   [ZifyClasses.eq_refl], [mkprf] builds the cast before looking up
//   [ZifyClasses.eq_iff], [sat_constr] searches the proof of the second
//   hypothesis first, [zify_tac] builds the tactic on the hypotheses
//   before the one on the conclusion (their debug messages).
// - [Proofview.Goal.enter] and the tactics are [@engine.Tactic]s; the
//   tactic values [zify_tac], [saturate], [iter_specs], [elim_let] are
//   functions of no argument.

///|
/// [debug_zify]
let debug_zify : @lib.CDebugT = @lib.CDebug::create(name="zify") catch {
  _ => abort("Zify: the debug name zify is already used")
}

///|
/// [zify str]: the constant registered as [ZifyClasses.str].
fn zify(str : String) -> @kernel.Constr raise {
  let r = @library.lib_ref("ZifyClasses." + str)
  @engine.constr_of_monomorphic_global(@library.Global::env(), r)
}

// classes

///|
fn rocq_injtyp() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.InjTyp")
}

///|
fn rocq_binop() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.BinOp")
}

///|
fn rocq_unop() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.UnOp")
}

///|
fn rocq_cstop() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.CstOp")
}

///|
fn rocq_binrel() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.BinRel")
}

///|
fn rocq_propbinop() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.PropBinOp")
}

///|
fn rocq_propuop() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.PropUOp")
}

///|
fn rocq_binopspec() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.BinOpSpec")
}

///|
fn rocq_unopspec() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.UnOpSpec")
}

///|
fn rocq_saturate() -> @kernel.GlobRef raise {
  @library.lib_ref("ZifyClasses.Saturate")
}

// morphism like lemma

///|
fn mkapp2() -> @kernel.Constr raise {
  zify("mkapp2")
}

///|
fn mkapp() -> @kernel.Constr raise {
  zify("mkapp")
}

///|
fn eq_refl() -> @kernel.Constr raise {
  zify("eq_refl")
}

///|
fn eq() -> @kernel.Constr raise {
  zify("eq")
}

///|
fn mkrel() -> @kernel.Constr raise {
  zify("mkrel")
}

///|
fn iff_refl() -> @kernel.Constr raise {
  zify("iff_refl")
}

///|
fn eq_iff() -> @kernel.Constr raise {
  zify("eq_iff")
}

///|
fn rew_iff() -> @kernel.Constr raise {
  zify("rew_iff")
}

///|
fn rew_iff_rev() -> @kernel.Constr raise {
  zify("rew_iff_rev")
}

// propositional logic

///|
fn op_and() -> @kernel.Constr raise {
  zify("and")
}

///|
fn op_and_morph() -> @kernel.Constr raise {
  zify("and_morph")
}

///|
fn op_or() -> @kernel.Constr raise {
  zify("or")
}

///|
fn op_or_morph() -> @kernel.Constr raise {
  zify("or_morph")
}

///|
fn op_impl_morph() -> @kernel.Constr raise {
  zify("impl_morph")
}

///|
fn op_iff() -> @kernel.Constr raise {
  zify("iff")
}

///|
fn op_iff_morph() -> @kernel.Constr raise {
  zify("iff_morph")
}

///|
fn op_not() -> @kernel.Constr raise {
  zify("not")
}

///|
fn op_not_morph() -> @kernel.Constr raise {
  zify("not_morph")
}

///|
fn op_true() -> @kernel.Constr raise {
  zify("True")
}

///|
fn op_i() -> @kernel.Constr raise {
  zify("I")
}

///|
/// [pr_constr env evd e]
fn pr_constr(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  e : @kernel.Constr,
) -> @lib.Pp raise {
  @printing.pr_econstr_env(env, evd, e)
}

///|
/// [gl_pr_constr e]
fn gl_pr_constr(e : @kernel.Constr) -> @lib.Pp raise {
  let genv = @library.Global::env()
  let evd = @engine.EvarMap::from_env(genv)
  pr_constr(genv, evd, e)
}

///|
/// [whd = Reductionops.clos_whd_flags RedFlags.all]
fn whd(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.clos_whd_flags(@kernel.red_all, env, evd, c)
}

///|
/// [is_convertible env evd t1 t2]
fn is_convertible(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool raise {
  @pretyping.is_conv(env, evd, t1, t2)
}

///|
/// [get_type_of env evd e]: [Retyping.get_type_of] followed by beta
/// reduction.
fn get_type_of(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  e : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.cbv_beta(env, evd, @pretyping.get_type_of(env, evd, e))
}

///|
/// [find_option pred l]
fn[A, R] find_option(pred : (A) -> R? raise, l : @list.List[A]) -> R raise {
  match l {
    Empty => raise @clib.NotFound
    More(e, tail=l) =>
      match pred(e) {
        Some(r) => r
        None => find_option(pred, l)
      }
  }
}

///|
/// [a.(i)]: [Invalid_argument "index out of bounds"] outside the array.
fn[A] aget(a : Array[A], i : Int32) -> A raise @clib.InvalidArgument {
  if i < 0 || i >= a.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  a[i]
}

///|
/// [Array.sub a ofs len]
fn[A] array_sub(
  a : Array[A],
  ofs : Int32,
  len : Int32,
) -> Array[A] raise @clib.InvalidArgument {
  if ofs < 0 || len < 0 || ofs > a.length() - len {
    raise @clib.InvalidArgument("Array.sub")
  }
  Array::makei(len, i => a[ofs + i])
}

// ConstrMap

///|
/// [ConstrMap.t] ([Environ.QGlobRef.Map] of lists, keys canonized)
type ConstrMap[A] = @sorted_map.SortedMap[@kernel.GlobRef, @list.List[A]]

///|
/// [ConstrMap.add env gr e m]
fn[A] cmap_add(
  _env : @kernel.Env,
  gr : @kernel.GlobRef,
  e : A,
  m : ConstrMap[A],
) -> ConstrMap[A] {
  let gr = gr.canonize()
  match m.get(gr) {
    None => m.insert(gr, @list.List([e]))
    Some(l) => m.insert(gr, l.prepend(e))
  }
}

///|
/// [ConstrMap.find_all env evd h m]
fn[A] cmap_find_all(
  _env : @kernel.Env,
  evd : @engine.EvarMap,
  h : @kernel.Constr,
  m : ConstrMap[A],
) -> @list.List[A] raise {
  let gr = @engine.dest_ref(evd, h).0
  match m.get(gr.canonize()) {
    Some(l) => l
    None => raise @clib.NotFound
  }
}

///|
/// [ConstrMap.find env evd h m]
fn[A] cmap_find(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  h : @kernel.Constr,
  m : ConstrMap[A],
) -> A raise {
  match cmap_find_all(env, evd, h, m) {
    More(e, tail=_) => e
    Empty => abort("Zify.ConstrMap.find: assertion failed")
  }
}

///|
/// [ConstrMap.fold f m acc]
fn[A, B] cmap_fold(
  f : (@kernel.GlobRef, A, B) -> B raise,
  m : ConstrMap[A],
  acc : B,
) -> B raise {
  m.fold(init=acc, (acc, k, l) => l.fold(init=acc, (acc, e) => f(k, e, acc)))
}

// HConstr

///|
/// A key of [HConstr] ([Map.Make] with [Termops.ConstrData.compare]).
priv struct ZConstrKey(@kernel.Constr)

///|
impl Eq for ZConstrKey with fn equal(a, b) {
  @engine.ConstrData::compare(a.0, b.0) == 0
}

///|
impl Compare for ZConstrKey with fn compare(a, b) {
  @engine.ConstrData::compare(a.0, b.0)
}

///|
/// [get_projections_from_constant (evd, i)]: the arguments of the
/// constructor application [i] reduces to.
fn get_projections_from_constant(
  evd : @engine.EvarMap,
  i : @kernel.Constr,
) -> Array[@kernel.Constr] raise {
  match @engine.kind(evd, whd(@library.Global::env(), evd, i)) {
    App(_, a) => a
    _ => {
      let pi = pr_constr(@library.Global::env(), evd, i)
      @lib.user_err(
        @lib.str("The hnf of term ") +
        pi +
        @lib.str(" should be an application i.e. (c a1 ... an)"),
      )
    }
  }
}

///|
/// ['a decl]
priv struct Decl[T] {
  /// Registered type instance
  decl : @kernel.Constr
  /// Projections of interest
  deriv : T
}

///|
/// [EInjT.t]
#warnings("-unused_field-unused_constructor")
priv struct EInjT {
  /// S = T -> inj = fun x -> x
  isid : Bool
  /// S
  source : @kernel.Constr
  /// T
  target : @kernel.Constr
  /// S -> T
  inj : @kernel.Constr
  /// T -> Prop
  pred : @kernel.Constr
  /// forall x, pred (inj x)
  cstr : @kernel.Constr?
}

///|
/// [EInjT.eq_inj evd i1 i2]
fn eq_inj(evd : @engine.EvarMap, i1 : EInjT, i2 : EInjT) -> Bool {
  i1.isid == i2.isid && @engine.eq_constr_e(evd, i1.inj, i2.inj)
}

///|
/// [classify_op]: classification of injected operators.
priv enum ClassifyOp {
  /// e.g. Z.of_nat -> \x.x
  OpInj
  /// e.g. Z.add -> Z.add
  OpSame
  /// e.g. Pos.ge == \x.y. Z.ge (Z.pos x) (Z.pos y)
  OpConv
  OpOther
}

///|
/// [name x]
fn name(x : String) -> @kernel.BinderAnnot {
  { name: Name(x), relevance: Relevant, }
}

///|
/// [mkconvert_unop i1 i2 op top]
fn mkconvert_unop(
  i1 : EInjT,
  i2 : EInjT,
  op : @kernel.Constr,
  top : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr) {
  // fun x => inj (op x)
  let op = @engine.mk_lambda(
    name("x"),
    i1.source,
    @kernel.mk_app(i2.inj, [@kernel.mk_app(op, [@engine.mk_rel(1)])]),
  )
  // fun x => top (inj x)
  let top = @engine.mk_lambda(
    name("x"),
    i1.source,
    @kernel.mk_app(top, [@kernel.mk_app(i1.inj, [@engine.mk_rel(1)])]),
  )
  (op, top)
}

///|
/// [mkconvert_binop i1 i2 i3 op top]
fn mkconvert_binop(
  i1 : EInjT,
  i2 : EInjT,
  i3 : EInjT,
  op : @kernel.Constr,
  top : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr) {
  // fun x y => inj (op x y)
  let op = @engine.mk_lambda(
    name("x"),
    i1.source,
    @engine.mk_lambda(
      name("y"),
      i1.source,
      @kernel.mk_app(i3.inj, [
        @kernel.mk_app(op, [@engine.mk_rel(2), @engine.mk_rel(1)]),
      ]),
    ),
  )
  // fun x y => top (inj x) (inj y)
  let top = @engine.mk_lambda(
    name("x"),
    i1.source,
    @engine.mk_lambda(
      name("y"),
      i2.source,
      @kernel.mk_app(top, [
        @kernel.mk_app(i1.inj, [@engine.mk_rel(2)]),
        @kernel.mk_app(i2.inj, [@engine.mk_rel(1)]),
      ]),
    ),
  )
  (op, top)
}

///|
/// [mkconvert_rel i r tr]
fn mkconvert_rel(
  i : EInjT,
  r : @kernel.Constr,
  tr : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr) {
  let tr = @engine.mk_lambda(
    name("x"),
    i.source,
    @engine.mk_lambda(
      name("y"),
      i.source,
      @kernel.mk_app(tr, [
        @kernel.mk_app(i.inj, [@engine.mk_rel(2)]),
        @kernel.mk_app(i.inj, [@engine.mk_rel(1)]),
      ]),
    ),
  )
  (r, tr)
}

///|
/// [classify_op mkconvert inj op top]: [op] and [top] are closed terms.
fn classify_op(
  mkconvert : (@kernel.Constr, @kernel.Constr) -> (
    @kernel.Constr,
    @kernel.Constr,
  ),
  inj : @kernel.Constr,
  op : @kernel.Constr,
  top : @kernel.Constr,
) -> ClassifyOp raise {
  let env = @library.Global::env()
  let evd = @engine.EvarMap::from_env(env)
  if is_convertible(env, evd, inj, op) {
    OpInj
  } else if @engine.eq_constr_e(evd, op, top) {
    OpSame
  } else {
    let (op, top) = mkconvert(op, top)
    if is_convertible(env, evd, op, top) {
      OpConv
    } else {
      OpOther
    }
  }
}

///|
/// [EBinOpT.t]: Op : source1 -> source2 -> source3
#warnings("-unused_field-unused_constructor")
priv struct EBinOpT {
  source1 : @kernel.Constr
  source2 : @kernel.Constr
  source3 : @kernel.Constr
  target1 : @kernel.Constr
  target2 : @kernel.Constr
  target3 : @kernel.Constr
  /// InjTyp source1 target1
  inj1 : EInjT
  /// InjTyp source2 target2
  inj2 : EInjT
  /// InjTyp source3 target3
  inj3 : EInjT
  /// BOP
  bop : @kernel.Constr
  /// TBOP
  tbop : @kernel.Constr
  /// TBOpInj
  tbopinj : @kernel.Constr
  classify_binop : ClassifyOp
}

///|
/// [ECstOpT.t]
#warnings("-unused_field-unused_constructor")
priv struct ECstOpT {
  source : @kernel.Constr
  target : @kernel.Constr
  inj : EInjT
  cst : @kernel.Constr
  cstinj : @kernel.Constr
  is_construct : Bool
}

///|
/// [EUnOpT.t]
#warnings("-unused_field-unused_constructor")
priv struct EUnOpT {
  source1 : @kernel.Constr
  source2 : @kernel.Constr
  target1 : @kernel.Constr
  target2 : @kernel.Constr
  uop : @kernel.Constr
  inj1_t : EInjT
  inj2_t : EInjT
  tuop : @kernel.Constr
  tuopinj : @kernel.Constr
  classify_unop : ClassifyOp
  is_construct : Bool
}

///|
/// [EBinRelT.t]
#warnings("-unused_field-unused_constructor")
priv struct EBinRelT {
  source : @kernel.Constr
  target : @kernel.Constr
  inj : EInjT
  brel : @kernel.Constr
  tbrel : @kernel.Constr
  brelinj : @kernel.Constr
  classify_rel : ClassifyOp
}

///|
/// [EPropBinOpT.t]
#warnings("-unused_field-unused_constructor")
priv struct EPropBinOpT {
  op : @kernel.Constr
  op_iff : @kernel.Constr
}

///|
/// [EPropUnOpT.t]
#warnings("-unused_field-unused_constructor")
priv struct EPropUnOpT {
  op : @kernel.Constr
  op_iff : @kernel.Constr
}

///|
/// [ESatT.t]
#warnings("-unused_field-unused_constructor")
priv struct ESatT {
  parg1 : @kernel.Constr
  parg2 : @kernel.Constr
  satOK : @kernel.Constr
}

///|
/// [ESpecT.t]
priv struct ESpecT {
  spec : @kernel.Constr
}

///|
/// [decl_kind]: the different types of declarations.
#warnings("-unused_field-unused_constructor")
priv enum DeclKind {
  PropOp(Decl[EPropBinOpT])
  PropUnOp(Decl[EPropUnOpT])
  InjTyp(Decl[EInjT])
  BinRel(Decl[EBinRelT])
  BinOp(Decl[EBinOpT])
  UnOp(Decl[EUnOpT])
  CstOp(Decl[ECstOpT])
  Saturate(Decl[ESatT])
  UnOpSpec(Decl[ESpecT])
  BinOpSpec(Decl[ESpecT])
}

///|
/// [target_inj d]
fn target_inj(d : DeclKind) -> EInjT? {
  match d {
    BinOp(d) => Some(d.deriv.inj3)
    UnOp(d) => Some(d.deriv.inj2_t)
    CstOp(d) => Some(d.deriv.inj)
    _ => None
  }
}

///|
/// [term_kind]
priv enum TermKind {
  Application(@kernel.Constr)
  OtherTerm(@kernel.Constr)
}

///|
/// The tables of declarations ([(term_kind * decl_kind) ConstrMap.t]).
type ZTable = ConstrMap[(TermKind, DeclKind)]

///|
/// [module type Elt]
priv struct Elt {
  /// name
  name : String
  gref : () -> @kernel.GlobRef raise
  table : Ref[ZTable]
  /// [dest d <> None]
  dest : (DeclKind) -> Bool
  /// the type-index used as key for the instance
  get_key : Int32
  /// [cast {decl = c; deriv = mk_elt evd c a}]: the element of the table
  /// built from the type-instance [c] and the arguments [a] (type indexes
  /// and projections) of the type-class constructor.
  mk_decl : (@engine.EvarMap, @kernel.Constr, Array[@kernel.Constr]) -> DeclKind raise
}

///|
/// [table]
let table : Ref[ZTable] = @library.Summary::ref_(
  name="zify_table",
  @sorted_map.SortedMap::empty(),
)

///|
/// [saturate] (the summary)
let saturate_ref : Ref[ZTable] = @library.Summary::ref_(
  name="zify_saturate",
  @sorted_map.SortedMap::empty(),
)

///|
/// [specs]
let specs : Ref[ZTable] = @library.Summary::ref_(
  name="zify_specs",
  @sorted_map.SortedMap::empty(),
)

///|
/// [table_cache]
let table_cache : Ref[ZTable] = Ref(@sorted_map.SortedMap::empty())

///|
/// [saturate_cache]
let saturate_cache : Ref[ZTable] = Ref(@sorted_map.SortedMap::empty())

///|
/// [specs_cache]
let specs_cache : Ref[ZTable] = Ref(@sorted_map.SortedMap::empty())

///|
/// [EInj.is_cstr_true evd c]
fn is_cstr_true(evd : @engine.EvarMap, c : @kernel.Constr) -> Bool raise {
  match @engine.kind(evd, c) {
    Lambda(_, _, c) => @engine.eq_constr_nounivs(evd, c, op_true())
    _ => false
  }
}

///|
/// [EInj.mk_elt evd i a]
fn einj_mk_elt(
  evd : @engine.EvarMap,
  _i : @kernel.Constr,
  a : Array[@kernel.Constr],
) -> EInjT raise {
  let a1 = aget(a, 1)
  let a0 = aget(a, 0)
  let isid = @engine.eq_constr_nounivs(evd, a0, a1)
  // the fields, from the last one
  let cstr = {
    let a3 = aget(a, 3)
    if is_cstr_true(evd, a3) {
      None
    } else {
      Some(aget(a, 4))
    }
  }
  let pred = aget(a, 3)
  let inj = aget(a, 2)
  let target = aget(a, 1)
  let source = aget(a, 0)
  EInjT::{ isid, source, target, inj, pred, cstr, }
}

///|
/// [EInj]
let einj : Elt = {
  name: "EInj",
  gref: () => rocq_injtyp(),
  table,
  dest: d => d is InjTyp(_),
  get_key: 0,
  mk_decl: (evd, i, a) => InjTyp({ decl: i, deriv: einj_mk_elt(evd, i, a), }),
}

///|
/// [get_inj evd c]
fn get_inj(evd : @engine.EvarMap, c : @kernel.Constr) -> EInjT raise {
  let a = get_projections_from_constant(evd, c)
  einj_mk_elt(evd, c, a)
}

///|
/// [decomp_type evd ty]
fn decomp_type(
  evd : @engine.EvarMap,
  ty : @kernel.Constr,
) -> @list.List[@kernel.Constr] raise {
  match @engine.kind_of_type(evd, ty) {
    ProdType(_, t1, rst) => decomp_type(evd, rst).prepend(t1)
    _ => @list.List([ty])
  }
}

///|
/// [pp_type env evd l]
fn pp_type(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> @lib.Pp raise {
  let docs = []
  for c in l {
    docs.push(pr_constr(env, evd, c))
  }
  @lib.prlist_with_sep(
    () => @lib.str(" -> "),
    (d : @lib.Pp) => d,
    @list.List(docs),
  )
}

///|
/// [List.for_all2 p l1 l2]
fn for_all2(
  p : (@kernel.Constr, @kernel.Constr) -> Bool,
  l1 : @list.List[@kernel.Constr],
  l2 : @list.List[@kernel.Constr],
) -> Bool raise @clib.InvalidArgument {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(a1, tail=l1), More(a2, tail=l2)) => p(a1, a2) && for_all2(p, l1, l2)
    _ => raise @clib.InvalidArgument("List.for_all2")
  }
}

///|
/// [check_typ evd expty op]
fn check_typ(
  evd : @engine.EvarMap,
  expty : @list.List[@kernel.Constr],
  op : @kernel.Constr,
) -> Unit raise {
  let env = @library.Global::env()
  let ty = @pretyping.get_type_of(env, evd, op)
  let ty = decomp_type(evd, ty)
  if for_all2((a, b) => @engine.eq_constr_nounivs(evd, a, b), ty, expty) {
    ()
  } else {
    // the operands of [++] are evaluated right to left
    let pexp = pp_type(env, evd, expty)
    let pty = pp_type(env, evd, ty)
    let pop = pr_constr(env, evd, op)
    @lib.user_err(
      @lib.str(": Cannot register operator ") +
      pop +
      @lib.str(". It has type ") +
      pty +
      @lib.str(" instead of expected type ") +
      pexp,
    )
  }
}

///|
/// [EBinOp.mk_elt evd i a]
fn ebinop_mk_elt(
  evd : @engine.EvarMap,
  _i : @kernel.Constr,
  a : Array[@kernel.Constr],
) -> EBinOpT raise {
  let i1 = get_inj(evd, aget(a, 7))
  let i2 = get_inj(evd, aget(a, 8))
  let i3 = get_inj(evd, aget(a, 9))
  let bop = aget(a, 6)
  let tbop = aget(a, 10)
  check_typ(evd, @list.List([i1.source, i2.source, i3.source]), bop)
  // the fields, from the last one
  let classify_binop = classify_op(
    (op, top) => mkconvert_binop(i1, i2, i3, op, top),
    i3.inj,
    aget(a, 6),
    tbop,
  )
  let tbopinj = aget(a, 11)
  let target3 = aget(a, 5)
  let target2 = aget(a, 4)
  let target1 = aget(a, 3)
  let source3 = aget(a, 2)
  let source2 = aget(a, 1)
  let source1 = aget(a, 0)
  EBinOpT::{
    source1,
    source2,
    source3,
    target1,
    target2,
    target3,
    inj1: i1,
    inj2: i2,
    inj3: i3,
    bop,
    tbop,
    tbopinj,
    classify_binop,
  }
}

///|
/// [EBinOp]
let ebinop : Elt = {
  name: "BinOp",
  gref: () => rocq_binop(),
  table,
  dest: d => d is BinOp(_),
  get_key: 6,
  mk_decl: (evd, i, a) => BinOp({ decl: i, deriv: ebinop_mk_elt(evd, i, a), }),
}

///|
/// [ECstOp.isConstruct evd c]
fn ecstop_is_construct(evd : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  match @engine.kind(evd, c) {
    Construct(_) | Int(_) | Float(_) => true
    _ => false
  }
}

///|
/// [ECstOp.mk_elt evd i a]
fn ecstop_mk_elt(
  evd : @engine.EvarMap,
  _i : @kernel.Constr,
  a : Array[@kernel.Constr],
) -> ECstOpT raise {
  // the fields, from the last one
  let is_construct = ecstop_is_construct(evd, aget(a, 2))
  let cstinj = aget(a, 5)
  let cst = aget(a, 4)
  let inj = get_inj(evd, aget(a, 3))
  let target = aget(a, 1)
  let source = aget(a, 0)
  ECstOpT::{ source, target, inj, cst, cstinj, is_construct, }
}

///|
/// [ECstOp]
let ecstop : Elt = {
  name: "CstOp",
  gref: () => rocq_cstop(),
  table,
  dest: d => d is CstOp(_),
  get_key: 2,
  mk_decl: (evd, i, a) => CstOp({ decl: i, deriv: ecstop_mk_elt(evd, i, a), }),
}

///|
/// [EUnOp.mk_elt evd i a]
fn eunop_mk_elt(
  evd : @engine.EvarMap,
  _i : @kernel.Constr,
  a : Array[@kernel.Constr],
) -> EUnOpT raise {
  let i1 = get_inj(evd, aget(a, 5))
  let i2 = get_inj(evd, aget(a, 6))
  let uop = aget(a, 4)
  check_typ(evd, @list.List([i1.source, i2.source]), uop)
  let tuop = aget(a, 7)
  // the fields, from the last one
  let classify_unop = classify_op(
    (op, top) => mkconvert_unop(i1, i2, op, top),
    i2.inj,
    uop,
    tuop,
  )
  let is_construct = @engine.is_construct(evd, uop)
  let tuopinj = aget(a, 8)
  let target2 = aget(a, 3)
  let target1 = aget(a, 2)
  let source2 = aget(a, 1)
  let source1 = aget(a, 0)
  EUnOpT::{
    source1,
    source2,
    target1,
    target2,
    uop,
    inj1_t: i1,
    inj2_t: i2,
    tuop,
    tuopinj,
    is_construct,
    classify_unop,
  }
}

///|
/// [EUnOp]
let eunop : Elt = {
  name: "UnOp",
  gref: () => rocq_unop(),
  table,
  dest: d => d is UnOp(_),
  get_key: 4,
  mk_decl: (evd, i, a) => UnOp({ decl: i, deriv: eunop_mk_elt(evd, i, a), }),
}

///|
/// [EBinRel.mk_elt evd i a]
fn ebinrel_mk_elt(
  evd : @engine.EvarMap,
  _i : @kernel.Constr,
  a : Array[@kernel.Constr],
) -> EBinRelT raise {
  let i = get_inj(evd, aget(a, 3))
  let brel = aget(a, 2)
  let tbrel = aget(a, 4)
  check_typ(evd, @list.List([i.source, i.source, @engine.mk_prop]), brel)
  // the fields, from the last one
  let classify_rel = classify_op(
    (r, tr) => mkconvert_rel(i, r, tr),
    i.inj,
    brel,
    tbrel,
  )
  let brelinj = aget(a, 5)
  let inj = get_inj(evd, aget(a, 3))
  let target = aget(a, 1)
  let source = aget(a, 0)
  EBinRelT::{ source, target, inj, brel, tbrel, brelinj, classify_rel, }
}

///|
/// [EBinRel]
let ebinrel : Elt = {
  name: "BinRel",
  gref: () => rocq_binrel(),
  table,
  dest: d => d is BinRel(_),
  get_key: 2,
  mk_decl: (evd, i, a) => BinRel({ decl: i, deriv: ebinrel_mk_elt(evd, i, a), }),
}

///|
/// [EPropBinOp]
let epropbinop : Elt = {
  name: "PropBinOp",
  gref: () => rocq_propbinop(),
  table,
  dest: d => d is PropOp(_),
  get_key: 0,
  mk_decl: (_, i, a) => {
    let op_iff = aget(a, 1)
    let op = aget(a, 0)
    PropOp({ decl: i, deriv: EPropBinOpT::{ op, op_iff, }, })
  },
}

///|
/// [EPropUnOp]
let epropunop : Elt = {
  name: "PropUOp",
  gref: () => rocq_propuop(),
  table,
  dest: d => d is PropUnOp(_),
  get_key: 0,
  mk_decl: (_, i, a) => {
    let op_iff = aget(a, 1)
    let op = aget(a, 0)
    PropUnOp({ decl: i, deriv: EPropUnOpT::{ op, op_iff, }, })
  },
}

///|
/// [constr_of_term_kind]
fn constr_of_term_kind(k : TermKind) -> @kernel.Constr {
  match k {
    Application(c) => c
    OtherTerm(c) => c
  }
}

///|
/// [zify_register_locality]: the locality of [Add Zify] ([Local] in
/// sections, [SuperGlobal] otherwise; [Export] or [SuperGlobal] are not
/// allowed in sections).
pub let zify_register_locality : @vernac.Attribute[@library.Locality] = @vernac.Attributes::bind(
  @vernac.attr_explicit_hint_locality,
  v => {
    match v {
      Some(v) => {
        @library.check_locality_nodischarge(v)
        @vernac.Attributes::return_(v)
      }
      None =>
        @vernac.Attributes::return_(
          if @library.Lib::sections_are_opened() {
            @library.Locality::Local
          } else {
            @library.Locality::SuperGlobal
          },
        )
    }
  },
)

///|
/// [module type S]: a table of [zify] declarations ([MakeTable (E)]), with
/// its library object.
struct ZifyTable {
  elt : Elt
  register_obj : ((@library.Locality, @kernel.Constr)) -> @clib.Dyn
}

///|
/// [MakeTable(E).make_elt (evd, i)]
fn make_elt(
  e : Elt,
  evd : @engine.EvarMap,
  i : @kernel.Constr,
) -> DeclKind raise {
  let a = get_projections_from_constant(evd, i)
  (e.mk_decl)(evd, i, a)
}

///|
/// [MakeTable(E).safe_ref evd c]
fn safe_ref(
  e : Elt,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.GlobRef raise {
  @engine.dest_ref(evd, c).0 catch {
    @kernel.DestKO => {
      let pc = gl_pr_constr(c)
      @lib.user_err(
        @lib.str("Add Zify ") +
        @lib.str(e.name) +
        @lib.str(": the term ") +
        pc +
        @lib.str(" should be a global reference"),
      )
    }
  }
}

///|
/// [MakeTable(E).register_hint env evd t elt]
fn register_hint(
  e : Elt,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
  elt : DeclKind,
) -> Unit raise {
  match @engine.kind(evd, t) {
    App(c, _) => {
      let gr = safe_ref(e, evd, c)
      e.table.val = cmap_add(env, gr, (Application(t), elt), e.table.val)
    }
    _ => {
      let gr = safe_ref(e, evd, t)
      e.table.val = cmap_add(env, gr, (OtherTerm(t), elt), e.table.val)
    }
  }
}

///|
/// [MakeTable(E).register_constr env evd c]
fn table_register_constr(
  e : Elt,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> Unit raise {
  let t = get_type_of(env, evd, c)
  let gref_app = match @engine.kind(evd, t) {
    App(intyp, args) =>
      if @engine.is_ref_x(env, evd, (e.gref)(), intyp) {
        Some(args)
      } else {
        None
      }
    _ => None
  }
  match gref_app {
    Some(args) => {
      let styp = aget(args, e.get_key)
      let elt = make_elt(e, evd, c)
      register_hint(e, env, evd, styp, elt)
    }
    None => {
      let env = @library.Global::env()
      // the operands of [++] are evaluated right to left
      let pg = @printing.pr_global((e.gref)())
      let pt = pr_constr(env, evd, t)
      let pc = pr_constr(env, evd, c)
      @lib.user_err(
        @lib.str("Cannot register ") +
        pc +
        @lib.str(". It has type ") +
        pt +
        @lib.str(" instead of type ") +
        pg +
        @lib.str(" X1 ... Xn"),
      )
    }
  }
}

///|
/// [MakeTable (E)]: the table of [E], with its library object
/// "register-zify-<E.name>" (cached when loaded or imported according to
/// its locality, substituted, never discharged: [Local] objects are
/// disposed of at the end of sections).
fn make_table(e : Elt) -> ZifyTable {
  let cache_constr = (c : @kernel.Constr) => {
    let env = @library.Global::env()
    let evd = @engine.EvarMap::from_env(env)
    table_register_constr(e, env, evd, c)
  }
  let register_obj = @library.declare_object(
    @library.object_with_locality(
      "register-zify-" + e.name,
      cache=cache_constr,
      subst=Some((subst, c) => @kernel.subst_mps(subst, c)),
      discharge=_ => abort("Zify.MakeTable.register_obj: assertion failed"),
    ),
  )
  { elt: e, register_obj, }
}

///|
/// [MakeTable(E).register local c]: called by [Add Zify <name> c]; the
/// reference [c] is interpreted and registered with the library object of
/// the table.
pub fn ZifyTable::register(
  self : ZifyTable,
  local_ : @library.Locality,
  c : @library.Qualid,
) -> Unit raise {
  try {
    let r = @library.Nametab::locate(c)
    let c = @engine.constr_of_monomorphic_global(@library.Global::env(), r)
    @library.Lib::add_leaf((self.register_obj)((local_, c)))
  } catch {
    e if @lib.Loc::strip(e) is @clib.NotFound =>
      @lib.user_err(@library.pr_qualid(c) + @lib.str(" does not exist."))
    e => raise e
  }
}

///|
/// [MakeTable(E).pp_keys ()]
fn ZifyTable::pp_keys(self : ZifyTable) -> @lib.Pp raise {
  let env = @library.Global::env()
  let evd = @engine.EvarMap::from_env(env)
  cmap_fold(
    (_, kd, acc) => {
      let (k, d) = kd
      if (self.elt.dest)(d) {
        pr_constr(env, evd, constr_of_term_kind(k)) + @lib.str(" ") + acc
      } else {
        acc
      }
    },
    self.elt.table.val,
    @lib.str(""),
  )
}

///|
/// [MakeTable(E).print ()]: [Show Zify <name>].
pub fn ZifyTable::print(self : ZifyTable) -> Unit raise {
  @lib.Feedback::msg_info(self.pp_keys())
}

///|
/// [InjTable]
pub let inj_table : ZifyTable = make_table(einj)

///|
/// [ESat]
let esat : Elt = {
  name: "Saturate",
  gref: () => rocq_saturate(),
  table: saturate_ref,
  dest: d => d is Saturate(_),
  get_key: 1,
  mk_decl: (_, i, a) => {
    let satOK = aget(a, 5)
    let parg2 = aget(a, 3)
    let parg1 = aget(a, 2)
    Saturate({ decl: i, deriv: ESatT::{ parg1, parg2, satOK, }, })
  },
}

///|
/// [EUnopSpec]
let eunopspec : Elt = {
  name: "UnopSpec",
  gref: () => rocq_unopspec(),
  table: specs,
  dest: d => d is UnOpSpec(_),
  get_key: 2,
  mk_decl: (_, i, a) => {
    UnOpSpec({ decl: i, deriv: ESpecT::{ spec: aget(a, 4), }, })
  },
}

///|
/// [EBinOpSpec]
let ebinopspec : Elt = {
  name: "BinOpSpec",
  gref: () => rocq_binopspec(),
  table: specs,
  dest: d => d is BinOpSpec(_),
  get_key: 3,
  mk_decl: (_, i, a) => {
    BinOpSpec({ decl: i, deriv: ESpecT::{ spec: aget(a, 5), }, })
  },
}

///|
/// [BinOp]
pub let binop_table : ZifyTable = make_table(ebinop)

///|
/// [UnOp]
pub let unop_table : ZifyTable = make_table(eunop)

///|
/// [CstOp]
pub let cstop_table : ZifyTable = make_table(ecstop)

///|
/// [BinRel]
pub let binrel_table : ZifyTable = make_table(ebinrel)

///|
/// [PropBinOp]
pub let prop_binop_table : ZifyTable = make_table(epropbinop)

///|
/// [PropUnOp]
pub let prop_unop_table : ZifyTable = make_table(epropunop)

///|
/// [Saturate]
pub let saturate_table : ZifyTable = make_table(esat)

///|
/// [UnOpSpec]
pub let unop_spec_table : ZifyTable = make_table(eunopspec)

///|
/// [BinOpSpec]
pub let binop_spec_table : ZifyTable = make_table(ebinopspec)

///|
/// [init_cache ()]
fn init_cache() -> Unit {
  table_cache.val = table.val
  saturate_cache.val = saturate_ref.val
  specs_cache.val = specs.val
}
