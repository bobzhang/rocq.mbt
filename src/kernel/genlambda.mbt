// Port of kernel/genlambda.ml: the intermediate lambda language shared by
// the bytecode VM (vmlambda.mbt, vmbytegen.mbt) and the native compiler
// (the Wasm backend), the translation of kernel terms into it and its
// simplification.
//
// The IR is independent of the evaluator: a lambda term is parameterised
// by the type [V] of the precomputed values it may embed ([Lval]). The VM
// instantiates [V] with its structured values (vmlambda.mbt); another
// backend chooses its own [V] and its own [as_value].
//
// Deviations:
// - [Genlambda.Make (Val : S)] (a functor) is the record [GenlambdaVal[V]]
//   of the two functions of [S], passed to [lambda_of_constr].
// - [mind_reloc_tbl] is not stored in [one_inductive_body] (the port's
//   declarations have no VM fields, see PORTING.md "Virtual machine"); it
//   is recomputed from [mind_consnrealargs] by [mind_reloc_tbl] below, as
//   Indtypes computes it upstream.
// - [get_alias] reads the VM code of a constant body through
//   [constant_body_code] (vmlibrary.mbt): the VM code of constants is
//   compiled on demand instead of being stored in the declaration.
// - [Cache.ConstrTable] (a hash table keyed by [Construct.UserOrd]) is keyed
//   by the canonical constructor; both give the same constructor info.
// - [Invalid_argument] is [@clib.InvalidArgument]; the [assert false]s of
//   [get_fix_struct] are aborts.

///|
/// Genlambda.reloc_table: for each constructor, its tag and its arity.
pub type LamRelocTable = Array[(Int32, Int32)]

///|
/// Genlambda.case_annot
pub(all) struct CaseAnnot {
  ci : CaseInfo
  rtbl : Array[(Int32, Int32)]
  finite : RecursivityKind
}

///|
/// Genlambda.node
pub(all) enum LamNode[V] {
  Lrel(Name, Int32)
  Lvar(String)
  Levar(Int32, Array[Lambda[V]]) // arguments
  Lprod(Lambda[V], Lambda[V])
  Llam(Array[BinderAnnot], Lambda[V])
  Llet(BinderAnnot, Lambda[V], Lambda[V])
  Lapp(Lambda[V], Array[Lambda[V]])
  Lconst(Constant, Instance)
  Lproj(ProjRepr, Lambda[V])
  Lprim(Constant, Instance, CPrimitive, Array[Lambda[V]])
  /// annotations, term being matched, accu, branches
  Lcase(CaseAnnot, Lambda[V], Lambda[V], LamBranches[V])
  /// ((rec args, inductives, index), declarations)
  Lfix(Array[Int32], Array[Inductive], Int32, FixDecl[V])
  Lcofix(Int32, FixDecl[V])
  Lint(Int32)
  Lparray(Array[Lambda[V]], Lambda[V])
  /// inductive name, constructor tag, arguments
  Lmakeblock(Inductive, Int32, Array[Lambda[V]])
  Luint(Int64)
  Lfloat(Double)
  Lstring(Bytes)
  Lval(V)
  Lsort(Sort)
  Lind(Inductive, Instance)
}

///|
/// Genlambda.lam_branches
pub(all) struct LamBranches[V] {
  constant_branches : Array[Lambda[V]]
  nonconstant_branches : Array[(Array[BinderAnnot], Lambda[V])]
}

///|
/// Genlambda.fix_decl: names, types, bodies.
pub(all) struct FixDecl[V] {
  names : Array[BinderAnnot]
  types : Array[Lambda[V]]
  bodies : Array[Lambda[V]]
}

///|
/// Genlambda.lambda (a record with one field, as upstream; physical
/// identity is used to preserve sharing).
pub(all) struct Lambda[V] {
  node : LamNode[V]
}

///|
/// Genlambda.evars
pub(all) struct GenlambdaEvars {
  evars_val : EvarHandler
}

///|
/// Genlambda.empty_evars
pub fn empty_evars(env : Env) -> GenlambdaEvars {
  { evars_val: default_evar_handler(env), }
}

///|
/// Indtypes' computation of [mind_reloc_tbl]: constant constructors get the
/// tags 0, 1, ..., the others 1, 2, ... (tag 0 is the accumulator).
pub fn mind_reloc_tbl(oib : OneInductiveBody) -> Array[(Int32, Int32)] {
  let mut nconst = 0
  let mut nblock = 0
  oib.mind_consnrealargs.map(arity => {
    if arity == 0 {
      let p = (nconst, 0)
      nconst += 1
      p
    } else {
      let p = (nblock + 1, arity)
      nblock += 1
      p
    }
  })
}

// Printing ------------------------------------------------------------------

///|
fn gl_pr_name(na : Name) -> @lib.Pp {
  match na {
    Anonymous => @lib.str("_")
    Name(id) => @lib.str(id)
  }
}

///|
fn gl_pr_annot(x : BinderAnnot) -> @lib.Pp {
  gl_pr_name(x.name)
}

///|
fn gl_pp_names(ids : Array[BinderAnnot]) -> @lib.Pp {
  @lib.prlist_with_sep(() => @lib.brk(1, 1), gl_pr_annot, @list.List(ids))
}

///|
fn gl_pp_rel(name : Name, n : Int32) -> @lib.Pp {
  gl_pr_name(name) + @lib.str("##") + @lib.int(n)
}

///|
fn gl_pr_con(sp : Constant) -> @lib.Pp {
  @lib.str(sp.get_label())
}

///|
/// Sorts.raw_pr
fn gl_pr_sort(s : Sort) -> @lib.Pp {
  vm_sort_raw_pr(s)
}

///|
/// Projection.Repr.print
fn gl_pr_proj_repr(p : ProjRepr) -> @lib.Pp {
  p.ind.mind.print() +
  @lib.str(".") +
  @lib.int(p.ind.idx) +
  @lib.str(".") +
  @lib.str("(") +
  @lib.int(p.arg) +
  @lib.str(")")
}

///|
/// [Printf.sprintf "%S"] of a primitive string ([Pstring.compile] without
/// its prefix [Pstring.unsafe_of_string ]).
fn gl_quoted(s : Bytes) -> String {
  let c = pstring_compile(s)
  c.exact_view(start=25, end=c.length()).to_owned()
}

///|
fn[V] gl_pp_list(l : Array[Lambda[V]]) -> @lib.Pp {
  @lib.prlist_with_sep(@lib.spc, x => pp_lam(x), @list.List(l))
}

///|
/// Genlambda.pp_lam
pub fn[V] pp_lam(lam : Lambda[V]) -> @lib.Pp {
  match lam.node {
    Lrel(id, n) => gl_pp_rel(id, n)
    Lvar(id) => @lib.str(id)
    Levar(evk, args) =>
      @lib.hov(
        1,
        @lib.str("evar(") +
        @lib.str("?X" + evk.to_string()) +
        @lib.str(",") +
        @lib.spc() +
        gl_pp_list(args) +
        @lib.str(")"),
      )
    Lprod(dom, codom) =>
      @lib.hov(
        1,
        @lib.str("forall(") +
        pp_lam(dom) +
        @lib.str(",") +
        @lib.spc() +
        pp_lam(codom) +
        @lib.str(")"),
      )
    Llam(ids, body) =>
      @lib.hov(
        1,
        @lib.str("(fun ") +
        gl_pp_names(ids) +
        @lib.str(" =>") +
        @lib.spc() +
        pp_lam(body) +
        @lib.str(")"),
      )
    Llet(id, def, body) =>
      @lib.hov(
        0,
        @lib.str("let ") +
        gl_pr_annot(id) +
        @lib.str(":=") +
        pp_lam(def) +
        @lib.str(" in") +
        @lib.spc() +
        pp_lam(body),
      )
    Lapp(f, args) =>
      @lib.hov(
        1,
        @lib.str("(") +
        pp_lam(f) +
        @lib.spc() +
        gl_pp_list(args) +
        @lib.str(")"),
      )
    Lconst(kn, _) => gl_pr_con(kn)
    Lcase(_, t, a, branches) => {
      let mut ic = -1
      let mut ib = 0
      let consts = @lib.prlist_with_sep(
        () => @lib.str(""),
        c => {
          ic += 1
          @lib.cut() +
          @lib.str("| ") +
          @lib.int(ic) +
          @lib.str(" => ") +
          pp_lam(c)
        },
        @list.List(branches.constant_branches),
      )
      let blocks = @lib.prlist_with_sep(
        () => @lib.str(""),
        b => {
          let (ids, c) = b
          ib += 1
          @lib.cut() +
          @lib.str("| ") +
          @lib.int(ib) +
          @lib.str(" ") +
          gl_pp_names(ids) +
          @lib.str(" => ") +
          pp_lam(c)
        },
        @list.List(branches.nonconstant_branches),
      )
      @lib.v(
        0,
        @lib.str("<") +
        pp_lam(t) +
        @lib.str(">") +
        @lib.cut() +
        @lib.str("Case") +
        @lib.spc() +
        pp_lam(a) +
        @lib.spc() +
        @lib.str("of") +
        @lib.cut() +
        @lib.v(0, consts + blocks) +
        @lib.cut() +
        @lib.str("end"),
      )
    }
    Lfix(t, _, i, decl) => {
      let fixl = Array::makei(decl.names.length(), j => j)
      @lib.hov(
        1,
        @lib.str("fix ") +
        @lib.int(i) +
        @lib.spc() +
        @lib.str("{") +
        @lib.v(
          0,
          @lib.prlist_with_sep(
            @lib.spc,
            j => {
              gl_pr_annot(decl.names[j]) +
              @lib.str("/") +
              @lib.int(t[j]) +
              @lib.str(":") +
              pp_lam(decl.types[j]) +
              @lib.cut() +
              @lib.str(":=") +
              pp_lam(decl.bodies[j])
            },
            @list.List(fixl),
          ),
        ) +
        @lib.str("}"),
      )
    }
    Lcofix(i, decl) => {
      let fixl = Array::makei(decl.names.length(), j => j)
      @lib.hov(
        1,
        @lib.str("cofix ") +
        @lib.int(i) +
        @lib.spc() +
        @lib.str("{") +
        @lib.v(
          0,
          @lib.prlist_with_sep(
            @lib.spc,
            j => {
              gl_pr_annot(decl.names[j]) +
              @lib.str(":") +
              pp_lam(decl.types[j]) +
              @lib.cut() +
              @lib.str(":=") +
              pp_lam(decl.bodies[j])
            },
            @list.List(fixl),
          ),
        ) +
        @lib.str("}"),
      )
    }
    Lparray(args, def) =>
      @lib.hov(
        1,
        @lib.str("(array ") +
        @lib.spc() +
        gl_pp_list(args) +
        @lib.spc() +
        @lib.str("|") +
        @lib.spc() +
        pp_lam(def) +
        @lib.str(")"),
      )
    Lmakeblock(_, tag, args) =>
      @lib.hov(
        1,
        @lib.str("(makeblock ") +
        @lib.int(tag) +
        @lib.spc() +
        gl_pp_list(args) +
        @lib.str(")"),
      )
    Luint(i) => @lib.str(uint63_to_string(i))
    Lfloat(f) => @lib.str(float64_to_string(f))
    Lstring(s) => @lib.str(gl_quoted(s))
    Lval(_) => @lib.str("values")
    Lsort(s) => gl_pr_sort(s)
    Lind(ind, _) => ind.mind.print() + @lib.str("#") + @lib.int(ind.idx)
    Lprim(kn, _, _, args) =>
      @lib.hov(
        1,
        @lib.str("(PRIM ") +
        gl_pr_con(kn) +
        @lib.spc() +
        gl_pp_list(args) +
        @lib.str(")"),
      )
    Lproj(p, arg) =>
      @lib.hov(
        1,
        @lib.str("(proj ") +
        @lib.str("{") +
        gl_pr_proj_repr(p) +
        @lib.str("}") +
        @lib.spc() +
        pp_lam(arg) +
        @lib.str(")"),
      )
    Lint(i) => @lib.str("(int:") + @lib.int(i) + @lib.str(")")
  }
}

// Constructors ----------------------------------------------------------------

///|
fn[V] mknode(t : LamNode[V]) -> Lambda[V] {
  { node: t, }
}

///|
/// Genlambda.node
pub fn[V] Lambda::node(self : Lambda[V]) -> LamNode[V] {
  self.node
}

///|
/// Genlambda.mkLapp
pub fn[V] mk_lapp(f : Lambda[V], args : Array[Lambda[V]]) -> Lambda[V] {
  if args.is_empty() {
    f
  } else {
    match f.node {
      Lapp(f1, args1) => mknode(Lapp(f1, args1 + args))
      _ => mknode(Lapp(f, args))
    }
  }
}

///|
/// Genlambda.mkLlam
pub fn[V] mk_llam(ids : Array[BinderAnnot], body : Lambda[V]) -> Lambda[V] {
  if ids.is_empty() {
    body
  } else {
    match body.node {
      Llam(ids1, body) => mknode(Llam(ids + ids1, body))
      _ => mknode(Llam(ids, body))
    }
  }
}

///|
fn gl_dummy_inductive() -> Inductive {
  let dummy = KerName::make(MPfile(DirPath::empty()), "dummy")
  { mind: KerPair::make1(dummy), idx: 0, }
}

///|
/// Genlambda.unsafe_mkPArray. Hack: brutally pierce through the abstraction
/// of PArray.
pub fn[V] unsafe_mk_parray(
  args : Array[Lambda[V]],
  def : Lambda[V],
) -> Lambda[V] {
  let dummy = gl_dummy_inductive()
  let ar = mknode(Lmakeblock(dummy, 0, args))
  let kind = mknode(Lmakeblock(dummy, 0, [ar, def])) // Parray.Array
  mknode(Lmakeblock(dummy, 0, [kind])) // the reference
}

///|
/// Genlambda.unsafe_mkPArray_val: same as above but with a blob instead of
/// a block.
pub fn[V] unsafe_mk_parray_val(v : V, def : Lambda[V]) -> Lambda[V] {
  let dummy = gl_dummy_inductive()
  let ar = mknode(Lval(v))
  let kind = mknode(Lmakeblock(dummy, 0, [ar, def])) // Parray.Array
  mknode(Lmakeblock(dummy, 0, [kind])) // the reference
}

///|
/// Genlambda.decompose_Llam
pub fn[V] decompose_llam(lam : Lambda[V]) -> (Array[BinderAnnot], Lambda[V]) {
  match lam.node {
    Llam(ids, body) => (ids, body)
    _ => ([], lam)
  }
}

// A generic map function --------------------------------------------------------

///|
fn[V, A] gl_smart_map(
  f : (A, Lambda[V]) -> Lambda[V],
  n : A,
  args : Array[Lambda[V]],
) -> Array[Lambda[V]] {
  @clib.CArray::smart_map(x => f(n, x), args)
}

///|
fn[V, A] map_lam_with_binders(
  g : (Int32, A) -> A,
  f : (A, Lambda[V]) -> Lambda[V],
  n : A,
  lam : Lambda[V],
) -> Lambda[V] {
  match lam.node {
    Lrel(_)
    | Lvar(_)
    | Lconst(_)
    | Lval(_)
    | Lsort(_)
    | Lind(_)
    | Lint(_)
    | Luint(_)
    | Lfloat(_)
    | Lstring(_) => lam
    Levar(evk, args) => {
      let args1 = gl_smart_map(f, n, args)
      if physical_equal(args, args1) {
        lam
      } else {
        mknode(Levar(evk, args1))
      }
    }
    Lprod(dom, codom) => {
      let dom1 = f(n, dom)
      let codom1 = f(n, codom)
      if physical_equal(dom, dom1) && physical_equal(codom, codom1) {
        lam
      } else {
        mknode(Lprod(dom1, codom1))
      }
    }
    Llam(ids, body) => {
      let body1 = f(g(ids.length(), n), body)
      if physical_equal(body, body1) {
        lam
      } else {
        mk_llam(ids, body1)
      }
    }
    Llet(id, def, body) => {
      let def1 = f(n, def)
      let body1 = f(g(1, n), body)
      if physical_equal(body, body1) && physical_equal(def, def1) {
        lam
      } else {
        mknode(Llet(id, def1, body1))
      }
    }
    Lapp(fct, args) => {
      let fct1 = f(n, fct)
      let args1 = gl_smart_map(f, n, args)
      if physical_equal(fct, fct1) && physical_equal(args, args1) {
        lam
      } else {
        mk_lapp(fct1, args1)
      }
    }
    Lcase(annot, t, a, branches) => {
      let const_ = branches.constant_branches
      let nonconst = branches.nonconstant_branches
      let t1 = f(n, t)
      let a1 = f(n, a)
      let const1 = gl_smart_map(f, n, const_)
      // Array.Smart.map on_b: a branch is kept when its body is unchanged
      let mut nonconst1 = nonconst
      for i, b in nonconst {
        let (ids, body) = b
        let body1 = f(g(ids.length(), n), body)
        if !physical_equal(body, body1) {
          if physical_equal(nonconst1, nonconst) {
            nonconst1 = nonconst.copy()
          }
          nonconst1[i] = (ids, body1)
        }
      }
      let branches1 = if physical_equal(const_, const1) &&
        physical_equal(nonconst, nonconst1) {
        branches
      } else {
        { constant_branches: const1, nonconstant_branches: nonconst1, }
      }
      if physical_equal(t, t1) &&
        physical_equal(a, a1) &&
        physical_equal(branches, branches1) {
        lam
      } else {
        mknode(Lcase(annot, t1, a1, branches1))
      }
    }
    Lfix(rargs, inds, init, decl) => {
      let ltypes1 = gl_smart_map(f, n, decl.types)
      let lbodies1 = gl_smart_map(f, g(decl.names.length(), n), decl.bodies)
      if physical_equal(decl.types, ltypes1) &&
        physical_equal(decl.bodies, lbodies1) {
        lam
      } else {
        mknode(
          Lfix(rargs, inds, init, {
            names: decl.names,
            types: ltypes1,
            bodies: lbodies1,
          }),
        )
      }
    }
    Lcofix(init, decl) => {
      let ltypes1 = gl_smart_map(f, n, decl.types)
      let lbodies1 = gl_smart_map(f, g(decl.names.length(), n), decl.bodies)
      if physical_equal(decl.types, ltypes1) &&
        physical_equal(decl.bodies, lbodies1) {
        lam
      } else {
        mknode(
          Lcofix(init, { names: decl.names, types: ltypes1, bodies: lbodies1, }),
        )
      }
    }
    Lparray(args, def) => {
      let args1 = gl_smart_map(f, n, args)
      let def1 = f(n, def)
      if physical_equal(args, args1) && physical_equal(def, def1) {
        lam
      } else {
        mknode(Lparray(args1, def1))
      }
    }
    Lmakeblock(inds, tag, args) => {
      let args1 = gl_smart_map(f, n, args)
      if physical_equal(args, args1) {
        lam
      } else {
        mknode(Lmakeblock(inds, tag, args1))
      }
    }
    Lprim(kn, u, op, args) => {
      let args1 = gl_smart_map(f, n, args)
      if physical_equal(args, args1) {
        lam
      } else {
        mknode(Lprim(kn, u, op, args1))
      }
    }
    Lproj(p, arg) => {
      let arg1 = f(n, arg)
      if physical_equal(arg, arg1) {
        lam
      } else {
        mknode(Lproj(p, arg1))
      }
    }
  }
}

// Free rels ---------------------------------------------------------------------

///|
fn[V] free_rels_aux(
  k : Int32,
  accu : @sorted_set.SortedSet[Int32],
  lam : Lambda[V],
) -> @sorted_set.SortedSet[Int32] {
  let fold = (
    k : Int32,
    accu : @sorted_set.SortedSet[Int32],
    l : Array[Lambda[V]],
  ) => {
    let mut accu = accu
    for x in l {
      accu = free_rels_aux(k, accu, x)
    }
    accu
  }
  match lam.node {
    Lrel(_, n) => if n >= k { accu.insert(n - k + 1) } else { accu }
    Lvar(_)
    | Lconst(_)
    | Lval(_)
    | Lsort(_)
    | Lind(_)
    | Lint(_)
    | Luint(_)
    | Lfloat(_)
    | Lstring(_) => accu
    Levar(_, args) => fold(k, accu, args)
    Lprod(dom, codom) => free_rels_aux(k, free_rels_aux(k, accu, dom), codom)
    Llam(ids, body) => free_rels_aux(k + ids.length(), accu, body)
    Llet(_, def, body) =>
      free_rels_aux(k + 1, free_rels_aux(k, accu, def), body)
    Lapp(fct, args) => fold(k, free_rels_aux(k, accu, fct), args)
    Lcase(_, t, a, branches) => {
      let mut accu = free_rels_aux(k, accu, t)
      accu = free_rels_aux(k, accu, a)
      accu = fold(k, accu, branches.constant_branches)
      for b in branches.nonconstant_branches {
        let (ids, lam) = b
        accu = free_rels_aux(k + ids.length(), accu, lam)
      }
      accu
    }
    Lfix(_, _, _, decl) | Lcofix(_, decl) => {
      let accu = fold(k, accu, decl.types)
      fold(k + decl.names.length(), accu, decl.bodies)
    }
    Lparray(args, def) => free_rels_aux(k, fold(k, accu, args), def)
    Lmakeblock(_, _, args) => fold(k, accu, args)
    Lprim(_, _, _, args) => fold(k, accu, args)
    Lproj(_, arg) => free_rels_aux(k, accu, arg)
  }
}

///|
/// Genlambda.free_rels
pub fn[V] free_rels(lam : Lambda[V]) -> @sorted_set.SortedSet[Int32] {
  free_rels_aux(1, @sorted_set.SortedSet::empty(), lam)
}

// Lift and substitution -----------------------------------------------------------

///|
fn[V] lam_exlift(el : Lift, lam : Lambda[V]) -> Lambda[V] {
  match lam.node {
    Lrel(id, i) => {
      let i1 = reloc_rel(i, el)
      if i == i1 {
        lam
      } else {
        mknode(Lrel(id, i1))
      }
    }
    _ => map_lam_with_binders(el_liftn, lam_exlift, el, lam)
  }
}

///|
/// Genlambda.lam_lift
pub fn[V] lam_lift(k : Int32, lam : Lambda[V]) -> Lambda[V] {
  if k == 0 {
    lam
  } else {
    lam_exlift(el_shft(k, el_id), lam)
  }
}

///|
fn[V] lam_subst_rel(
  lam : Lambda[V],
  id : Name,
  n : Int32,
  subst : Subs[Lambda[V]],
) -> Lambda[V] {
  match expand_rel(n, subst) {
    Ok((k, v)) => lam_lift(k, v)
    Err((n1, _)) => if n == n1 { lam } else { mknode(Lrel(id, n1)) }
  }
}

///|
fn[V] lam_exsubst(subst : Subs[Lambda[V]], lam : Lambda[V]) -> Lambda[V] {
  match lam.node {
    Lrel(id, i) => lam_subst_rel(lam, id, i, subst)
    _ => map_lam_with_binders(subs_liftn, lam_exsubst, subst, lam)
  }
}

///|
fn[V] lam_subst_args(
  subst : Subs[Lambda[V]],
  args : Array[Lambda[V]],
) -> Array[Lambda[V]] {
  if is_subs_id(subst) {
    args
  } else {
    @clib.CArray::smart_map(x => lam_exsubst(subst, x), args)
  }
}

///|
fn[A] gl_shift(subst : Subs[A]) -> Subs[A] {
  subs_shft(1, subst)
}

// [simplify subst lam] simplifies the expression [lam_subst subst lam] by:
// - Reducing [let] is the definition can be substituted
// - Transforming beta redex into [let] expression
// - Moving arguments under [let]
// Invariant: Terms in [subst] are already simplified and can be substituted

///|
fn[V] can_subst(lam : Lambda[V]) -> Bool {
  match lam.node {
    Lrel(_) | Lvar(_) | Lconst(_) | Luint(_) | Lval(_) | Lsort(_) | Lind(_) =>
      true
    Levar(_)
    | Lprod(_)
    | Llam(_)
    | Llet(_)
    | Lapp(_)
    | Lcase(_)
    | Lfix(_)
    | Lcofix(_)
    | Lparray(_)
    | Lmakeblock(_)
    | Lfloat(_)
    | Lstring(_)
    | Lprim(_)
    | Lproj(_) => false
    Lint(_) => false // TODO: allow substitution of integers
  }
}

///|
fn[V] simplify_rec(subst : Subs[Lambda[V]], lam : Lambda[V]) -> Lambda[V] {
  match lam.node {
    Lrel(id, i) => lam_subst_rel(lam, id, i, subst)
    Llet(id, def, body) => {
      let def1 = simplify_rec(subst, def)
      if can_subst(def1) {
        simplify_rec(subs_cons(def1, subst), body)
      } else {
        let body1 = simplify_rec(subs_lift(subst), body)
        if physical_equal(def, def1) && physical_equal(body, body1) {
          lam
        } else {
          mknode(Llet(id, def1, body1))
        }
      }
    }
    Lapp(f, args) => {
      let lam1 = simplify_app(subst, f, subst, args)
      match lam1.node {
        Lapp(f1, args1) if physical_equal(f, f1) && physical_equal(args, args1) =>
          lam
        _ => lam1
      }
    }
    _ => map_lam_with_binders(subs_liftn, simplify_rec, subst, lam)
  }
}

///|
fn[V] simplify_app(
  substf : Subs[Lambda[V]],
  f : Lambda[V],
  substa : Subs[Lambda[V]],
  args : Array[Lambda[V]],
) -> Lambda[V] {
  match f.node {
    Lrel(id, i) =>
      match lam_subst_rel(f, id, i, substf) {
        { node: Llam(ids, body), } =>
          reduce_lapp(subs_id(0), ids, 0, body, substa, args, 0)
        f1 => mk_lapp(f1, simplify_args(substa, args))
      }
    Llam(ids, body) => reduce_lapp(substf, ids, 0, body, substa, args, 0)
    Llet(id, def, body) => {
      let def1 = simplify_rec(substf, def)
      if can_subst(def1) {
        simplify_app(subs_cons(def1, substf), body, substa, args)
      } else {
        mknode(
          Llet(
            id,
            def1,
            simplify_app(subs_lift(substf), body, gl_shift(substa), args),
          ),
        )
      }
    }
    Lapp(f, args1) => {
      let args = lam_subst_args(substf, args1) + lam_subst_args(substa, args)
      simplify_app(substf, f, subs_id(0), args)
    }
    _ => mk_lapp(simplify_rec(substf, f), simplify_args(substa, args))
  }
}

///|
fn[V] simplify_args(
  subst : Subs[Lambda[V]],
  args : Array[Lambda[V]],
) -> Array[Lambda[V]] {
  @clib.CArray::smart_map(c => simplify_rec(subst, c), args)
}

///|
/// [reduce_lapp substf lids body substa largs] where [lids] and [largs] are
/// the suffixes of the arrays starting at [i] and [j].
fn[V] reduce_lapp(
  substf : Subs[Lambda[V]],
  lids : Array[BinderAnnot],
  i : Int32,
  body : Lambda[V],
  substa : Subs[Lambda[V]],
  largs : Array[Lambda[V]],
  j : Int32,
) -> Lambda[V] {
  let nids = lids.length() - i
  let nargs = largs.length() - j
  if nids > 0 && nargs > 0 {
    let id = lids[i]
    let a = simplify_rec(substa, largs[j])
    if can_subst(a) {
      reduce_lapp(subs_cons(a, substf), lids, i + 1, body, substa, largs, j + 1)
    } else {
      let body = reduce_lapp(
        subs_lift(substf),
        lids,
        i + 1,
        body,
        gl_shift(substa),
        largs,
        j + 1,
      )
      mknode(Llet(id, a, body))
    }
  } else if nids == 0 && nargs == 0 {
    simplify_rec(substf, body)
  } else if nids > 0 {
    mknode(
      Llam(lids[i:].to_owned(), simplify_rec(subs_liftn(nids, substf), body)),
    )
  } else {
    simplify_app(substf, body, substa, largs[j:].to_owned())
  }
}

///|
fn[V] simplify(lam : Lambda[V]) -> Lambda[V] {
  simplify_rec(subs_id(0), lam)
}

// [occurrence kind k lam]:
// If [kind] is [true] return [true] if the variable [k] does not appear in
// [lam], return [false] if the variable appear one time and not
// under a lambda, a fixpoint, a cofixpoint; else raise Not_found.
// If [kind] is [false] return [false] if the variable does not appear in [lam]
// else raise [Not_found]

///|
priv suberror GlNotFound

///|
fn[V] occurrence(
  k : Int32,
  kind : Bool,
  lam : Lambda[V],
) -> Bool raise GlNotFound {
  match lam.node {
    Lrel(_, n) =>
      if n == k {
        if kind {
          false
        } else {
          raise GlNotFound
        }
      } else {
        kind
      }
    Lvar(_)
    | Lconst(_)
    | Lval(_)
    | Lsort(_)
    | Lind(_)
    | Lint(_)
    | Luint(_)
    | Lfloat(_)
    | Lstring(_) => kind
    Levar(_, args) => occurrence_args(k, kind, args)
    Lprod(dom, codom) => occurrence(k, occurrence(k, kind, dom), codom)
    Llam(ids, body) => {
      let _ = occurrence(k + ids.length(), false, body)
      kind
    }
    Llet(_, def, body) => occurrence(k + 1, occurrence(k, kind, def), body)
    Lapp(f, args) => occurrence_args(k, occurrence(k, kind, f), args)
    Lparray(args, def) => occurrence_args(k, occurrence(k, kind, def), args)
    Lprim(_, _, _, args) | Lmakeblock(_, _, args) =>
      occurrence_args(k, kind, args)
    Lcase(_, t, a, branches) => {
      let kind = occurrence(k, occurrence(k, kind, t), a)
      let mut r = kind
      for c in branches.constant_branches {
        r = occurrence(k, kind, c) && r
      }
      for b in branches.nonconstant_branches {
        let (ids, c) = b
        r = occurrence(k + ids.length(), kind, c) && r
      }
      r
    }
    Lfix(_, _, _, decl) | Lcofix(_, decl) => {
      let kind = occurrence_args(k, kind, decl.types)
      let _ = occurrence_args(k + decl.names.length(), false, decl.bodies)
      kind
    }
    Lproj(_, arg) => occurrence(k, kind, arg)
  }
}

///|
fn[V] occurrence_args(
  k : Int32,
  kind : Bool,
  args : Array[Lambda[V]],
) -> Bool raise GlNotFound {
  let mut kind = kind
  for a in args {
    kind = occurrence(k, kind, a)
  }
  kind
}

///|
fn[V] occur_once(lam : Lambda[V]) -> Bool {
  try {
    let _ = occurrence(1, true, lam)
    true
  } catch {
    GlNotFound => false
  }
}

// [remove_let lam] remove let expression in [lam] if the variable is
// used at most once time in the body, and does not appear under
// a lambda or a fix or a cofix

///|
fn[V] gl_is_value(lam : Lambda[V]) -> Bool {
  match lam.node {
    Lrel(_)
    | Lvar(_)
    | Lconst(_)
    | Luint(_)
    | Lval(_)
    | Lsort(_)
    | Lind(_)
    | Lint(_)
    | Llam(_)
    | Lfix(_)
    | Lcofix(_)
    | Lfloat(_)
    | Lstring(_) => true
    Levar(_)
    | Lprod(_)
    | Llet(_)
    | Lapp(_)
    | Lcase(_)
    | Lparray(_)
    | Lmakeblock(_)
    | Lprim(_)
    | Lproj(_) => false
  }
}

///|
fn[V] remove_let(subst : Subs[Lambda[V]], lam : Lambda[V]) -> Lambda[V] {
  match lam.node {
    Lrel(id, i) => lam_subst_rel(lam, id, i, subst)
    Llet(id, def, body) => {
      let def1 = remove_let(subst, def)
      if gl_is_value(body) && occur_once(body) {
        remove_let(subs_cons(def1, subst), body)
      } else {
        let body1 = remove_let(subs_lift(subst), body)
        if physical_equal(def, def1) && physical_equal(body, body1) {
          lam
        } else {
          mknode(Llet(id, def1, body1))
        }
      }
    }
    _ => map_lam_with_binders(subs_liftn, remove_let, subst, lam)
  }
}

///|
/// Genlambda.optimize
pub fn[V] optimize(lam : Lambda[V]) -> Lambda[V] {
  let lam = simplify(lam)
  let lam = remove_let(subs_id(0), lam)
  lam
}

// Compiling constants -------------------------------------------------------------

///|
/// Genlambda.get_alias: the constant whose code is used for [kn] (following
/// the aliases of the VM code) and the mask of the arguments it uses.
pub fn get_alias(
  env : Env,
  sigma : GenlambdaEvars,
  kn : Constant,
) -> (Constant, Array[Bool]) raise {
  let mut kn = kn
  while true {
    let cb = lookup_constant_handler(env, sigma.evars_val, kn)
    match constant_body_code(env, sigma, kn, cb) {
      BCalias(kn1) => kn = kn1
      BCconstant | BCuncompiled => return (kn, [])
      BCdefined(mask, _, _) => return (kn, mask)
    }
  }
  abort("unreachable")
}

///|
/// CClosure.lookup_constant_handler
pub fn lookup_constant_handler(
  env : Env,
  sigma : EvarHandler,
  cst : Constant,
) -> ConstantBody {
  match env.lookup_constant_opt(cst) {
    Some(cb) => cb
    None => (sigma.abstr_const)(cst)
  }
}

// Translation of constructors ---------------------------------------------------------

///|
fn[V] make_args(start : Int32, end_ : Int32) -> Array[Lambda[V]] {
  Array::makei(start - end_ + 1, i => mknode(Lrel(Anonymous, start - i)))
}

///|
fn[V] expand_constructor(
  ind : Inductive,
  tag : Int32,
  nparams : Int32,
  arity : Int32,
) -> Lambda[V] {
  let anon = BinderAnnot::make(Anonymous, Relevant) // TODO relevance
  let ids = Array::make(nparams + arity, anon)
  if arity == 0 {
    mk_llam(ids, mknode(Lint(tag)))
  } else {
    let args = make_args(arity, 1)
    mknode(Llam(ids, mknode(Lmakeblock(ind, tag, args))))
  }
}

///|
fn[V] gl_makeblock(
  as_val : (Int32, Array[Lambda[V]]) -> V?,
  ind : Inductive,
  tag : Int32,
  nparams : Int32,
  arity : Int32,
  args : Array[Lambda[V]],
) -> Lambda[V] {
  let nargs = args.length()
  if nparams > 0 || nargs < arity {
    mk_lapp(expand_constructor(ind, tag, nparams, arity), args)
  } else if arity == 0 {
    // The constructor is fully applied
    mknode(Lint(tag))
  } else {
    match as_val(tag, args) {
      Some(v) => mknode(Lval(v))
      None => mknode(Lmakeblock(ind, tag, args))
    }
  }
}

// Compilation of primitive ------------------------------------------------------------

///|
fn[V] gl_prim(
  kn : Constant,
  u : Instance,
  p : CPrimitive,
  args : Array[Lambda[V]],
) -> Lambda[V] {
  mknode(Lprim(kn, u, p, args))
}

///|
fn[V] expand_prim(
  kn : Constant,
  u : Instance,
  op : CPrimitive,
  arity : Int32,
) -> Lambda[V] {
  // primitives are always Relevant
  let ids = Array::make(arity, anon_relevant())
  let args = make_args(arity, 1)
  mknode(Llam(ids, gl_prim(kn, u, op, args)))
}

///|
fn[V] lambda_of_prim(
  kn : Constant,
  u : Instance,
  op : CPrimitive,
  args : Array[Lambda[V]],
) -> Lambda[V] {
  let arity = op.arity()
  let n = args.length()
  if n == arity {
    gl_prim(kn, u, op, args)
  } else if n > arity {
    let prim_args = args[0:arity].to_owned()
    let extra_args = args[arity:].to_owned()
    mk_lapp(gl_prim(kn, u, op, prim_args), extra_args)
  } else {
    mk_lapp(expand_prim(kn, u, op, arity), args)
  }
}

///|
/// Genlambda.S: the values a backend embeds in lambda terms.
pub(all) struct GenlambdaVal[V] {
  /// [as_value tag args]: the structured value of the block [tag] with
  /// fields [args], when they are all values.
  as_value : (Int32, Array[Lambda[V]]) -> V?
  check_inductive : (Inductive, MutualInductiveBody) -> Unit raise
}

///|
priv struct GlCtx[V] {
  val : GenlambdaVal[V]
  /// Cache.ConstrTable: tag, number of parameters, arity
  cache : @hashmap.HashMap[(KerPair, Int32, Int32), (Int32, Int32, Int32)]
}

///|
/// Cache.get_construct_info
fn[V] get_construct_info(
  ctx : GlCtx[V],
  env : Env,
  c : Constructor,
) -> (Int32, Int32, Int32) raise {
  let key = (c.ind.mind, c.ind.idx, c.idx)
  match ctx.cache.get(key) {
    Some(r) => r
    None => {
      let mind = c.ind.mind
      let j = c.ind.idx
      let i = c.idx
      let oib = env.lookup_mind(mind)
      let oip = oib.mind_packets[j]
      (ctx.val.check_inductive)(c.ind, oib)
      let (tag, arity) = mind_reloc_tbl(oip)[i - 1]
      let nparams = oib.mind_nparams
      let r = (tag, nparams, arity)
      ctx.cache.set(key, r)
      r
    }
  }
}

///|
/// Extract the inductive type over which a fixpoint is decreasing and the
/// context prefix before the recursive argument.
fn get_fix_struct(
  env : Env,
  evars : EvarHandler,
  i : Int32,
  t : Constr,
  accu : @list.List[BinderAnnot],
) -> (Inductive, @list.List[BinderAnnot]) raise {
  let mut env = env
  let mut i = i
  let mut t = t
  let mut accu = accu
  while true {
    match env.whd_all(evars~, t) {
      Prod(na, dom, t1) =>
        if i == 0 {
          let dom = env.whd_all(evars~, dom)
          let (dom, _) = decompose_app(dom)
          match dom {
            Ind(ind, _) => return (ind, accu.prepend(na))
            _ => abort("Genlambda.get_fix_struct: not an inductive")
          }
        } else {
          env = env.push_rel(LocalAssum(na, dom))
          i = i - 1
          t = t1
          accu = accu.prepend(na)
        }
      _ => abort("Genlambda.get_fix_struct: not a product")
    }
  }
  abort("unreachable")
}

///|
fn[V] gl_lambda_of_constr(
  ctx : GlCtx[V],
  env : Env,
  sigma : GenlambdaEvars,
  c : Constr,
) -> Lambda[V] raise {
  match c {
    Meta(_) => raise @clib.InvalidArgument("lambda_of_constr: Meta")
    Evar(evk, args) =>
      match (sigma.evars_val.evar_expand)(evk, args) {
        EvarUndefined(evk, args) => {
          let args = args.map(c => gl_lambda_of_constr(ctx, env, sigma, c))
          mknode(Levar(evk, args))
        }
        EvarDefined(t) => gl_lambda_of_constr(ctx, env, sigma, t)
      }
    Cast(c, _, _) => gl_lambda_of_constr(ctx, env, sigma, c)
    Rel(i) => mknode(Lrel(env.lookup_rel(i).annot().name, i))
    Var(id) => mknode(Lvar(id))
    Sort(s) => mknode(Lsort(s))
    Ind(ind, u) => mknode(Lind(ind, u))
    Prod(id, dom, codom) => {
      let ld = gl_lambda_of_constr(ctx, env, sigma, dom)
      let env = env.push_rel(LocalAssum(id, dom))
      let lc = gl_lambda_of_constr(ctx, env, sigma, codom)
      mknode(Lprod(ld, mknode(Llam([id], lc))))
    }
    Lambda(_) => {
      let (params, body) = decompose_lambda(c)
      // List.fold_right: the outermost binder is pushed first
      let ps = params.to_array()
      let mut env = env
      for k = ps.length() - 1; k >= 0; k = k - 1 {
        let (na, t) = ps[k]
        env = env.push_rel(LocalAssum(na, t))
      }
      let lb = gl_lambda_of_constr(ctx, env, sigma, body)
      let ids = ps.rev().map(p => p.0)
      mk_llam(ids, lb)
    }
    LetIn(id, def, t, body) => {
      let ld = gl_lambda_of_constr(ctx, env, sigma, def)
      let env = env.push_rel(LocalDef(id, def, t))
      let lb = gl_lambda_of_constr(ctx, env, sigma, body)
      mknode(Llet(id, ld, lb))
    }
    App(f, args) => gl_lambda_of_app(ctx, env, sigma, f, args)
    Const(_) => gl_lambda_of_app(ctx, env, sigma, c, [])
    Construct(_) => gl_lambda_of_app(ctx, env, sigma, c, [])
    Proj(p, _, c) => {
      let c = gl_lambda_of_constr(ctx, env, sigma, c)
      mknode(Lproj(p.repr, c))
    }
    Case(ci, u, pms, t, iv, a, br) => {
      // XXX handle iv
      let ec = expand_case(env, ci, u, pms, t, iv, a, br)
      let ci = ec.ci
      let t = ec.ret
      let a = ec.scrutinee
      let branches = ec.branches
      let mind = ci.ind.mind
      let i = ci.ind.idx
      let mib = env.lookup_mind(mind)
      let oib = mib.mind_packets[i]
      let rtbl = mind_reloc_tbl(oib)
      // Building info
      let annot_sw = { ci, rtbl, finite: mib.mind_finite, }
      // translation of the argument
      let la = gl_lambda_of_constr(ctx, env, sigma, a)
      // translation of the type
      let lt = gl_lambda_of_constr(ctx, env, sigma, t)
      // translation of branches
      let dummy = mknode(Lrel(Anonymous, 0))
      let consts = Array::make(oib.mind_nb_constant, dummy)
      let blocks : Array[(Array[BinderAnnot], Lambda[V])] = Array::make(
        oib.mind_nb_args,
        ([], dummy),
      )
      for i in 0..<rtbl.length() {
        let (tag, arity) = rtbl[i]
        let b = gl_lambda_of_constr(ctx, env, sigma, branches[i])
        if arity == 0 {
          consts[tag] = b
        } else {
          let b = match b.node {
            Llam(ids, body) if arity <= ids.length() => {
              let ids1 = ids[0:arity].to_owned()
              let rem = ids[arity:].to_owned()
              (ids1, mk_llam(rem, body))
            }
            _ => {
              // happens when the branch contains let-bindings
              let anon = BinderAnnot::make(Anonymous, Relevant) // TODO relevance
              let ids = Array::make(arity, anon)
              let args = make_args(arity, 1)
              let ll = lam_lift(arity, b)
              (ids, mk_lapp(ll, args))
            }
          }
          blocks[tag - 1] = b
        }
      }
      let branches = {
        constant_branches: consts,
        nonconstant_branches: blocks,
      }
      mknode(Lcase(annot_sw, lt, la, branches))
    }
    Fix(fx) => {
      let pos = fx.recindxs
      let i = fx.index
      let names = fx.decl.names
      let type_bodies = fx.decl.types
      let rec_bodies = fx.decl.bodies
      let ltypes = gl_lambda_of_args(ctx, env, sigma, 0, type_bodies)
      let structs = Array::makei(pos.length(), j => {
        get_fix_struct(
          env,
          sigma.evars_val,
          pos[j],
          type_bodies[j],
          @list.List([]),
        )
      })
      let inds = structs.map(s => s.0)
      let nas = structs.map(s => s.1)
      let env = env.push_rec_types(fx.decl)
      let lbodies = gl_lambda_of_args(ctx, env, sigma, 0, rec_bodies)
      let lbodies = Array::makei(lbodies.length(), j => {
        let nas = nas[j].rev().to_array()
        let lfix = lbodies[j]
        let (ids, lbody) = decompose_llam(lfix)
        // Perform an eta-expansion on the fly to ensure we have enough
        // abstractions
        if ids.length() >= nas.length() {
          lfix
        } else {
          let rem = nas[ids.length():].to_owned()
          let len = rem.length()
          let args = Array::makei(len, k => mknode(Lrel(rem[k].name, len - k)))
          let lbody = mk_lapp(lam_lift(len, lbody), args)
          mk_llam(ids + rem, lbody)
        }
      })
      mknode(Lfix(pos, inds, i, { names, types: ltypes, bodies: lbodies, }))
    }
    CoFix(cfx) => {
      let init = cfx.index
      let names = cfx.decl.names
      let type_bodies = cfx.decl.types
      let rec_bodies = cfx.decl.bodies
      let ltypes = gl_lambda_of_args(ctx, env, sigma, 0, type_bodies)
      let env = env.push_rec_types(cfx.decl)
      let ndef = type_bodies.length()
      let rec_bodies = Array::makei(ndef, j => {
        env.eta_expand(
          evars=sigma.evars_val,
          rec_bodies[j],
          lift(ndef, type_bodies[j]),
        )
      })
      let lbodies = gl_lambda_of_args(ctx, env, sigma, 0, rec_bodies)
      mknode(Lcofix(init, { names, types: ltypes, bodies: lbodies, }))
    }
    Int(i) => mknode(Luint(i))
    Float(f) => mknode(Lfloat(f))
    String(s) => mknode(Lstring(s))
    Array(_, t, def, _) => {
      let def = gl_lambda_of_constr(ctx, env, sigma, def)
      mknode(Lparray(gl_lambda_of_args(ctx, env, sigma, 0, t), def))
    }
  }
}

///|
/// [lambda_of_app]. Not as upstream, which compiles every argument by a
/// recursive call: when the last argument is an application ([S (S ...)],
/// a list), what remains to do with its compiled form is kept in [pending]
/// and the argument is compiled by this loop, so that deep terms do not
/// exhaust a small stack (a browser's). The steps are the same, in the same
/// order.
fn[V] gl_lambda_of_app(
  ctx : GlCtx[V],
  env : Env,
  sigma : GenlambdaEvars,
  f : Constr,
  args : Array[Constr],
) -> Lambda[V] raise {
  let pending : Array[(Lambda[V]) -> Lambda[V] raise] = []
  let mut r = for f = f, args = args {
    match gl_lambda_of_app_step(ctx, env, sigma, f, args) {
      GlAppDone(l) => break l
      GlAppInline(f, args) => continue f, args
      GlAppLast(App(f, args), k) => {
        pending.push(k)
        continue f, args
      }
      GlAppLast(c, k) => {
        pending.push(k)
        break gl_lambda_of_constr(ctx, env, sigma, c)
      }
    }
  }
  for i = pending.length() - 1; i >= 0; i = i - 1 {
    r = pending[i](r)
  }
  r
}

///|
/// A step of [gl_lambda_of_app]: the compiled application; or the inlined
/// body of its head, applied to the arguments; or its last argument and
/// what remains to do with its compiled form (the other arguments are
/// compiled).
priv enum GlAppStep[V] {
  GlAppDone(Lambda[V])
  GlAppInline(Constr, Array[Constr])
  GlAppLast(Constr, (Lambda[V]) -> Lambda[V] raise)
}

///|
/// [gl_lambda_of_args ctx env sigma start args] but the last argument, and
/// [k] applied to the compiled arguments with the compiled last one
/// ([start < args.length()]).
fn[V] gl_lambda_of_args_last(
  ctx : GlCtx[V],
  env : Env,
  sigma : GenlambdaEvars,
  start : Int32,
  args : Array[Constr],
  k : (Array[Lambda[V]]) -> Lambda[V] raise,
) -> GlAppStep[V] raise {
  let nargs = args.length()
  let pre = gl_lambda_of_args(
    ctx,
    env,
    sigma,
    start,
    args[:nargs - 1].to_owned(),
  )
  GlAppLast(args[nargs - 1], l => {
    pre.push(l)
    k(pre)
  })
}

///|
/// A step of [gl_lambda_of_app] (upstream's [lambda_of_app]).
fn[V] gl_lambda_of_app_step(
  ctx : GlCtx[V],
  env : Env,
  sigma : GenlambdaEvars,
  f : Constr,
  args : Array[Constr],
) -> GlAppStep[V] raise {
  let nargs = args.length()
  match f {
    Const(kn0, u) => {
      let (kn, mask) = get_alias(env, sigma, kn0)
      let cb = lookup_constant_handler(env, sigma.evars_val, kn)
      match cb.const_body {
        Primitive(op) =>
          if nargs > 0 {
            gl_lambda_of_args_last(ctx, env, sigma, 0, args, args => {
              lambda_of_prim(kn0, u, op, args)
            })
          } else {
            GlAppDone(lambda_of_prim(kn0, u, op, []))
          }
        Def(csubst) =>
          // TODO optimize if f is a proj and argument is known
          if cb.const_inline_code {
            let csubst = subst_instance_constr(u, csubst)
            GlAppInline(csubst, args)
          } else {
            // Erase unused arguments
            let keep = (i : Int32) => {
              if i < mask.length() {
                mask[i]
              } else {
                true
              }
            }
            let arg = (i : Int32) => {
              if keep(i) {
                gl_lambda_of_constr(ctx, env, sigma, args[i])
              } else {
                mknode(Lint(0)) // dummy
              }
            }
            if nargs > 0 && keep(nargs - 1) {
              let pre = Array::makei(nargs - 1, arg)
              GlAppLast(args[nargs - 1], l => {
                pre.push(l)
                mk_lapp(mknode(Lconst(kn, u)), pre)
              })
            } else {
              GlAppDone(
                mk_lapp(mknode(Lconst(kn, u)), Array::makei(nargs, arg)),
              )
            }
          }
        OpaqueDef(_) | Undef(_) | Symbol(_) =>
          if nargs > 0 {
            gl_lambda_of_args_last(ctx, env, sigma, 0, args, args => {
              mk_lapp(mknode(Lconst(kn, u)), args)
            })
          } else {
            GlAppDone(mk_lapp(mknode(Lconst(kn, u)), []))
          }
      }
    }
    Construct(c, _) => {
      let ind = c.ind
      let (tag, nparams, arity) = get_construct_info(ctx, env, c)
      if nparams < nargs {
        // got all parameters
        gl_lambda_of_args_last(ctx, env, sigma, nparams, args, args => {
          gl_makeblock(ctx.val.as_value, ind, tag, 0, arity, args)
        })
      } else {
        GlAppDone(
          gl_makeblock(ctx.val.as_value, ind, tag, nparams - nargs, arity, []),
        )
      }
    }
    _ => {
      let f = gl_lambda_of_constr(ctx, env, sigma, f)
      if nargs > 0 {
        gl_lambda_of_args_last(ctx, env, sigma, 0, args, args => {
          mk_lapp(f, args)
        })
      } else {
        GlAppDone(mk_lapp(f, []))
      }
    }
  }
}

///|
fn[V] gl_lambda_of_args(
  ctx : GlCtx[V],
  env : Env,
  sigma : GenlambdaEvars,
  start : Int32,
  args : Array[Constr],
) -> Array[Lambda[V]] raise {
  let nargs = args.length()
  if start < nargs {
    Array::makei(nargs - start, i => {
      gl_lambda_of_constr(ctx, env, sigma, args[start + i])
    })
  } else {
    []
  }
}

///|
/// Genlambda.Make(Val).lambda_of_constr: the (unoptimized) lambda term of
/// a kernel term.
pub fn[V] lambda_of_constr(
  val : GenlambdaVal[V],
  env : Env,
  sigma : GenlambdaEvars,
  c : Constr,
) -> Lambda[V] raise {
  let ctx = { val, cache: @hashmap.HashMap([], capacity=91), }
  gl_lambda_of_constr(ctx, env, sigma, c)
}
