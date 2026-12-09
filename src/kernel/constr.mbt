// Port of kernel/constr.ml: the type of kernel terms.

///|
#derive(Eq, Debug)
pub(all) enum CaseStyle {
  LetStyle
  IfStyle
  LetPatternStyle
  MatchStyle
}

///|
/// Constr.case_info
#derive(Eq, Debug)
pub(all) struct CaseInfo {
  ind : Inductive
  npar : Int
  cstr_ndecls : Array[Int]
  cstr_nargs : Array[Int]
  style : CaseStyle
}

///|
/// Context.pbinder_annot: a binder name with its relevance.
#derive(Eq, Debug)
pub(all) struct BinderAnnot {
  name : Name
  relevance : Relevance
}

///|
pub fn BinderAnnot::make(name : Name, relevance : Relevance) -> BinderAnnot {
  { name, relevance }
}

///|
pub fn anon_relevant() -> BinderAnnot {
  { name: Anonymous, relevance: Relevant }
}

///|
/// Constr.cast_kind
#derive(Eq, Debug)
pub(all) enum CastKind {
  VMcast
  NATIVEcast
  DEFAULTcast
}

///|
/// Constr.pcase_invert
#derive(Eq, Debug)
pub(all) enum CaseInvert {
  NoInvert
  CaseInvert(Array[Constr])
}

///|
/// Constr.t
#derive(Eq, Debug)
pub(all) enum Constr {
  Rel(Int)
  Var(String)
  Meta(Int)
  Evar(Int, @clib.SList[Constr])
  Sort(Sort)
  Cast(Constr, CastKind, Constr)
  Prod(BinderAnnot, Constr, Constr)
  Lambda(BinderAnnot, Constr, Constr)
  LetIn(BinderAnnot, Constr, Constr, Constr)
  App(Constr, Array[Constr])
  Const(KerName, Instance)
  Ind(Inductive, Instance)
  Construct(Constructor, Instance)
  /// Case(ci, u, params, return clause, invert, scrutinee, branches)
  Case(
    CaseInfo,
    Instance,
    Array[Constr],
    CaseReturn,
    CaseInvert,
    Constr,
    Array[CaseBranch]
  )
  Fix(Fixpoint)
  CoFix(CoFixpoint)
  Proj(Projection, Relevance, Constr)
  Int(Int64)
  Float(Double)
  String(Bytes)
  Array(Instance, Array[Constr], Constr, Constr)
}

///|
/// Constr.pcase_return: names (with relevances) of the indices and of the
/// matched term, the return clause in that context, and its relevance.
#derive(Eq, Debug)
pub(all) struct CaseReturn {
  names : Array[BinderAnnot]
  body : Constr
  relevance : Relevance
}

///|
/// Constr.pcase_branch: names bound by the constructor and the branch body.
#derive(Eq, Debug)
pub(all) struct CaseBranch {
  names : Array[BinderAnnot]
  body : Constr
}

///|
/// Constr.prec_declaration
#derive(Eq, Debug)
pub(all) struct RecDecl {
  names : Array[BinderAnnot]
  types : Array[Constr]
  bodies : Array[Constr]
}

///|
/// Fix((recindxs, i), decl)
#derive(Eq, Debug)
pub(all) struct Fixpoint {
  recindxs : Array[Int]
  index : Int
  decl : RecDecl
}

///|
#derive(Eq, Debug)
pub(all) struct CoFixpoint {
  index : Int
  decl : RecDecl
}

///|
pub let mk_sprop : Constr = Sort(SProp)

///|
pub let mk_prop : Constr = Sort(Prop)

///|
pub let mk_set : Constr = Sort(Set)

///|
pub fn mk_type(u : Universe) -> Constr {
  Sort(Sort::of_univ(u))
}

///|
pub fn mk_const(c : KerName) -> Constr {
  Const(c, empty_instance)
}

///|
pub fn mk_ind(i : Inductive) -> Constr {
  Ind(i, empty_instance)
}

///|
pub fn mk_construct(c : Constructor) -> Constr {
  Construct(c, empty_instance)
}

///|
/// Constr.mkRef
pub fn mk_ref(gr : GlobRef, u : Instance) -> Constr {
  match gr {
    VarRef(id) => Var(id)
    ConstRef(c) => Const(c, u)
    IndRef(i) => Ind(i, u)
    ConstructRef(c) => Construct(c, u)
  }
}

///|
/// Constr.mkApp: flattens nested applications.
pub fn mk_app(f : Constr, args : Array[Constr]) -> Constr {
  if args.length() == 0 {
    f
  } else {
    match f {
      App(g, args0) => App(g, args0 + args)
      _ => App(f, args)
    }
  }
}

///|
pub fn mk_arrow(a : Constr, r : Relevance, b : Constr) -> Constr {
  Prod({ name: Anonymous, relevance: r }, a, b)
}

///|
pub fn decompose_app(c : Constr) -> (Constr, Array[Constr]) {
  match c {
    App(f, args) => (f, args)
    _ => (c, [])
  }
}

///|
pub fn is_sort(c : Constr) -> Bool {
  c is Sort(_)
}

///|
/// Constr.kind_nocast
pub fn strip_outer_cast(c : Constr) -> Constr {
  match c {
    Cast(c, _, _) => strip_outer_cast(c)
    App(h, args) =>
      match h {
        Cast(_, _, _) => mk_app(strip_outer_cast(h), args)
        _ => c
      }
    _ => c
  }
}

///|
// ------------------------------------------------------------------------
// Generic traversals
// ------------------------------------------------------------------------

///|
/// Array.Smart.map
pub fn smart_map_array(f : (Constr) -> Constr raise?, a : Array[Constr]) -> Array[Constr] raise? {
  let mut out : Array[Constr]? = None
  for i, x in a {
    let y = f(x)
    match out {
      Some(o) => o.push(y)
      None =>
        if !physical_equal(x, y) {
          let o = a[0:i].to_owned()
          o.push(y)
          out = Some(o)
        }
    }
  }
  match out {
    Some(o) => o
    None => a
  }
}

///|
fn[A] iterate(g : (A) -> A raise?, n : Int, l : A) -> A raise? {
  let mut l = l
  for _ in 0..<n {
    l = g(l)
  }
  l
}

///|
fn[A] smart_map_array_l(
  f : (A, Constr) -> Constr raise?,
  l : A,
  a : Array[Constr],
) -> Array[Constr] raise? {
  let mut out : Array[Constr]? = None
  for i, x in a {
    let y = f(l, x)
    match out {
      Some(o) => o.push(y)
      None =>
        if !physical_equal(x, y) {
          let o = a[0:i].to_owned()
          o.push(y)
          out = Some(o)
        }
    }
  }
  match out {
    Some(o) => o
    None => a
  }
}

///|
fn[A] slist_smart_map_l(
  f : (A, Constr) -> Constr raise?,
  l : A,
  sl : @clib.SList[Constr],
) -> @clib.SList[Constr] raise? {
  match sl {
    Nil => sl
    Cons(x, r) => {
      let x2 = f(l, x)
      let r2 = slist_smart_map_l(f, l, r)
      if physical_equal(x, x2) && physical_equal(r, r2) {
        sl
      } else {
        Cons(x2, r2)
      }
    }
    Default(n, r) => {
      let r2 = slist_smart_map_l(f, l, r)
      if physical_equal(r, r2) {
        sl
      } else {
        Default(n, r2)
      }
    }
  }
}

///|
fn[A] map_invert(
  f : (A, Constr) -> Constr raise?,
  l : A,
  iv : CaseInvert,
) -> CaseInvert raise? {
  match iv {
    NoInvert => iv
    CaseInvert(indices) => {
      let i2 = smart_map_array_l(f, l, indices)
      if physical_equal(i2, indices) {
        iv
      } else {
        CaseInvert(i2)
      }
    }
  }
}

///|
/// Constr.map_return_predicate_with_binders
pub fn[A] map_return_with_binders(
  g : (A) -> A raise?,
  f : (A, Constr) -> Constr raise?,
  l : A,
  p : CaseReturn,
) -> CaseReturn raise? {
  let body = f(iterate(g, p.names.length(), l), p.body)
  if physical_equal(body, p.body) {
    p
  } else {
    { ..p, body, }
  }
}

///|
/// Constr.map_branches_with_binders
pub fn[A] map_branches_with_binders(
  g : (A) -> A raise?,
  f : (A, Constr) -> Constr raise?,
  l : A,
  bl : Array[CaseBranch],
) -> Array[CaseBranch] raise? {
  let mut changed = false
  let bl2 = []
  for br in bl {
    let body = f(iterate(g, br.names.length(), l), br.body)
    if physical_equal(body, br.body) {
      bl2.push(br)
    } else {
      changed = true
      bl2.push({ names: br.names, body })
    }
  }
  if changed {
    bl2
  } else {
    bl
  }
}

///|
/// Constr.map_with_binders: [g] is applied to the accumulator under binders.
pub fn[A] map_with_binders(
  g : (A) -> A raise?,
  f : (A, Constr) -> Constr raise?,
  l : A,
  c : Constr,
) -> Constr raise? {
  match c {
    Rel(_)
    | Var(_)
    | Meta(_)
    | Sort(_)
    | Const(_, _)
    | Ind(_, _)
    | Construct(_, _)
    | Int(_)
    | Float(_)
    | String(_) => c
    Cast(b, k, t) => {
      let b2 = f(l, b)
      let t2 = f(l, t)
      if physical_equal(b, b2) && physical_equal(t, t2) {
        c
      } else {
        Cast(b2, k, t2)
      }
    }
    Prod(na, t, b) => {
      let t2 = f(l, t)
      let b2 = f(g(l), b)
      if physical_equal(b, b2) && physical_equal(t, t2) {
        c
      } else {
        Prod(na, t2, b2)
      }
    }
    Lambda(na, t, b) => {
      let t2 = f(l, t)
      let b2 = f(g(l), b)
      if physical_equal(b, b2) && physical_equal(t, t2) {
        c
      } else {
        Lambda(na, t2, b2)
      }
    }
    LetIn(na, b, t, k) => {
      let b2 = f(l, b)
      let t2 = f(l, t)
      let k2 = f(g(l), k)
      if physical_equal(b, b2) && physical_equal(t, t2) && physical_equal(k, k2) {
        c
      } else {
        LetIn(na, b2, t2, k2)
      }
    }
    App(h, args) => {
      let h2 = f(l, h)
      let args2 = smart_map_array_l(f, l, args)
      if physical_equal(h, h2) && physical_equal(args, args2) {
        c
      } else {
        mk_app(h2, args2)
      }
    }
    Proj(p, r, t) => {
      let t2 = f(l, t)
      if physical_equal(t, t2) {
        c
      } else {
        Proj(p, r, t2)
      }
    }
    Evar(e, al) => {
      let al2 = slist_smart_map_l(f, l, al)
      if physical_equal(al, al2) {
        c
      } else {
        Evar(e, al2)
      }
    }
    Case(ci, u, pms, p, iv, b, bl) => {
      let pms2 = smart_map_array_l(f, l, pms)
      let p2 = map_return_with_binders(g, f, l, p)
      let iv2 = map_invert(f, l, iv)
      let b2 = f(l, b)
      let bl2 = map_branches_with_binders(g, f, l, bl)
      if physical_equal(pms, pms2) &&
        physical_equal(p, p2) &&
        physical_equal(iv, iv2) &&
        physical_equal(b, b2) &&
        physical_equal(bl, bl2) {
        c
      } else {
        Case(ci, u, pms2, p2, iv2, b2, bl2)
      }
    }
    Fix(fx) => {
      let d = fx.decl
      let tl = smart_map_array_l(f, l, d.types)
      let l2 = iterate(g, d.names.length(), l)
      let bl = smart_map_array_l(f, l2, d.bodies)
      if physical_equal(tl, d.types) && physical_equal(bl, d.bodies) {
        c
      } else {
        Fix({ ..fx, decl: { names: d.names, types: tl, bodies: bl } })
      }
    }
    CoFix(fx) => {
      let d = fx.decl
      let tl = smart_map_array_l(f, l, d.types)
      let l2 = iterate(g, d.names.length(), l)
      let bl = smart_map_array_l(f, l2, d.bodies)
      if physical_equal(tl, d.types) && physical_equal(bl, d.bodies) {
        c
      } else {
        CoFix({ ..fx, decl: { names: d.names, types: tl, bodies: bl } })
      }
    }
    Array(u, t, def, ty) => {
      let t2 = smart_map_array_l(f, l, t)
      let def2 = f(l, def)
      let ty2 = f(l, ty)
      if physical_equal(t, t2) &&
        physical_equal(def, def2) &&
        physical_equal(ty, ty2) {
        c
      } else {
        Array(u, t2, def2, ty2)
      }
    }
  }
}

///|
/// Constr.map
pub fn map_constr(f : (Constr) -> Constr, c : Constr) -> Constr {
  map_with_binders(_ => (), (_, x) => f(x), (), c)
}

///|
/// Constr.fold_constr_with_binders
pub fn[L, A] fold_with_binders(
  g : (L) -> L raise?,
  f : (L, A, Constr) -> A raise?,
  l : L,
  acc : A,
  c : Constr,
) -> A raise? {
  match c {
    Rel(_)
    | Var(_)
    | Meta(_)
    | Sort(_)
    | Const(_, _)
    | Ind(_, _)
    | Construct(_, _)
    | Int(_)
    | Float(_)
    | String(_) => acc
    Cast(b, _, t) => f(l, f(l, acc, b), t)
    Prod(_, t, b) | Lambda(_, t, b) => f(g(l), f(l, acc, t), b)
    LetIn(_, b, t, k) => f(g(l), f(l, f(l, acc, b), t), k)
    App(h, args) => {
      let mut a = f(l, acc, h)
      for x in args {
        a = f(l, a, x)
      }
      a
    }
    Proj(_, _, t) => f(l, acc, t)
    Evar(_, al) => {
      let mut acc = acc
      let mut r = al
      while true {
        match r {
          Nil => break
          Cons(x, rest) => {
            acc = f(l, acc, x)
            r = rest
          }
          Default(_, rest) => r = rest
        }
      }
      acc
    }
    Case(_, _, pms, p, iv, b, bl) => {
      let mut acc = acc
      for x in pms {
        acc = f(l, acc, x)
      }
      if iv is CaseInvert(indices) {
        for x in indices {
          acc = f(l, acc, x)
        }
      }
      acc = f(iterate(g, p.names.length(), l), acc, p.body)
      acc = f(l, acc, b)
      for br in bl {
        acc = f(iterate(g, br.names.length(), l), acc, br.body)
      }
      acc
    }
    Fix({ decl: d, .. }) | CoFix({ decl: d, .. }) => {
      let mut acc = acc
      for x in d.types {
        acc = f(l, acc, x)
      }
      let l2 = iterate(g, d.names.length(), l)
      for x in d.bodies {
        acc = f(l2, acc, x)
      }
      acc
    }
    Array(_, t, def, ty) => {
      let mut acc = acc
      for x in t {
        acc = f(l, acc, x)
      }
      f(l, f(l, acc, def), ty)
    }
  }
}

///|
/// Constr.fold
pub fn[A] fold_constr(f : (A, Constr) -> A, acc : A, c : Constr) -> A {
  fold_with_binders(_ => (), (_, acc, x) => f(acc, x), (), acc, c)
}

///|
/// Constr.iter_with_binders
pub fn[L] iter_with_binders(
  g : (L) -> L,
  f : (L, Constr) -> Unit,
  l : L,
  c : Constr,
) -> Unit {
  fold_with_binders(g, (l, _, x) => f(l, x), l, (), c)
}

///|
/// Constr.iter
pub fn iter_constr(f : (Constr) -> Unit, c : Constr) -> Unit {
  iter_with_binders(_ => (), (_, x) => f(x), (), c)
}

///|
// ------------------------------------------------------------------------
// Equality (Constr.compare_head_gen_leq_with and friends)
// ------------------------------------------------------------------------

///|
fn eq_array_norefl(
  eq : (Constr, Constr) -> Bool raise?,
  a : Array[Constr],
  b : Array[Constr],
) -> Bool raise? {
  if a.length() != b.length() {
    return false
  }
  for i in 0..<a.length() {
    if !eq(a[i], b[i]) {
      return false
    }
  }
  true
}

///|
/// Constr.compare_head_gen_leq_with
pub fn compare_head_gen_leq_with(
  leq_universes : ((GlobRef, Int)?, Instance, Instance) -> Bool raise?,
  leq_sorts : (Sort, Sort) -> Bool raise?,
  eq_evars : ((Int, @clib.SList[Constr]), (Int, @clib.SList[Constr])) -> Bool raise?,
  eq : (Int, Constr, Constr) -> Bool raise?,
  leq : (Int, Constr, Constr) -> Bool raise?,
  nargs : Int,
  t1 : Constr,
  t2 : Constr,
) -> Bool raise? {
  match (t1, t2) {
    (Rel(n1), Rel(n2)) => n1 == n2
    (Meta(m1), Meta(m2)) => m1 == m2
    (Var(id1), Var(id2)) => id1 == id2
    (Int(i1), Int(i2)) => i1 == i2
    (Float(f1), Float(f2)) => float64_equal(f1, f2)
    (String(s1), String(s2)) => s1 == s2
    (Sort(s1), Sort(s2)) => leq_sorts(s1, s2)
    (Cast(c1, k1, t1), Cast(c2, k2, t2)) =>
      leq(nargs, c1, c2) && k1 == k2 && leq(0, t1, t2)
    (Prod(_, t1, c1), Prod(_, t2, c2)) => eq(0, t1, t2) && leq(0, c1, c2)
    (Lambda(_, t1, c1), Lambda(_, t2, c2)) => eq(0, t1, t2) && eq(0, c1, c2)
    (LetIn(_, b1, t1, c1), LetIn(_, b2, t2, c2)) =>
      eq(0, b1, b2) && eq(0, t1, t2) && leq(nargs, c1, c2)
    (App(c1, l1), App(c2, l2)) => {
      let len = l1.length()
      len == l2.length() &&
      leq(nargs + len, c1, c2) &&
      eq_array_norefl((a, b) => eq(0, a, b), l1, l2)
    }
    (Proj(p1, _, c1), Proj(p2, _, c2)) => p1 == p2 && eq(0, c1, c2)
    (Evar(e1, l1), Evar(e2, l2)) => eq_evars((e1, l1), (e2, l2))
    (Const(c1, u1), Const(c2, u2)) =>
      c1 == c2 && leq_universes(Some((ConstRef(c1), nargs)), u1, u2)
    (Ind(c1, u1), Ind(c2, u2)) =>
      c1 == c2 && leq_universes(Some((IndRef(c1), nargs)), u1, u2)
    (Construct(c1, u1), Construct(c2, u2)) =>
      c1 == c2 && leq_universes(Some((ConstructRef(c1), nargs)), u1, u2)
    (Case(ci1, u1, pms1, p1, iv1, c1, bl1), Case(ci2, u2, pms2, p2, iv2, c2, bl2)) => {
      if !(ci1.ind == ci2.ind &&
        leq_universes(Some((IndRef(ci1.ind), 0)), u1, u2) &&
        eq_array_norefl((a, b) => eq(0, a, b), pms1, pms2) &&
        eq(0, p1.body, p2.body)) {
        return false
      }
      let inv_ok = match (iv1, iv2) {
        (NoInvert, NoInvert) => true
        (CaseInvert(i1), CaseInvert(i2)) =>
          eq_array_norefl((a, b) => eq(0, a, b), i1, i2)
        _ => false
      }
      if !inv_ok || !eq(0, c1, c2) || bl1.length() != bl2.length() {
        return false
      }
      for i in 0..<bl1.length() {
        if !eq(0, bl1[i].body, bl2[i].body) {
          return false
        }
      }
      true
    }
    (Fix(f1), Fix(f2)) =>
      f1.index == f2.index &&
      f1.recindxs == f2.recindxs &&
      eq_array_norefl((a, b) => eq(0, a, b), f1.decl.types, f2.decl.types) &&
      eq_array_norefl((a, b) => eq(0, a, b), f1.decl.bodies, f2.decl.bodies)
    (CoFix(f1), CoFix(f2)) =>
      f1.index == f2.index &&
      eq_array_norefl((a, b) => eq(0, a, b), f1.decl.types, f2.decl.types) &&
      eq_array_norefl((a, b) => eq(0, a, b), f1.decl.bodies, f2.decl.bodies)
    (Array(u1, t1, def1, ty1), Array(u2, t2, def2, ty2)) =>
      leq_universes(None, u1, u2) &&
      eq_array_norefl((a, b) => eq(0, a, b), t1, t2) &&
      eq(0, def1, def2) &&
      eq(0, ty1, ty2)
    _ => false
  }
}

///|
/// Float64.equal: bitwise equality on floats (distinguishes 0 and -0, NaNs
/// equal).
pub fn float64_equal(f1 : Double, f2 : Double) -> Bool {
  f1.reinterpret_as_int64() == f2.reinterpret_as_int64() ||
  (f1.is_nan() && f2.is_nan())
}

///|
/// Constr.compare_head_gen
pub fn compare_head_gen(
  eq_universes : ((GlobRef, Int)?, Instance, Instance) -> Bool raise?,
  eq_sorts : (Sort, Sort) -> Bool raise?,
  eq_evars : ((Int, @clib.SList[Constr]), (Int, @clib.SList[Constr])) -> Bool raise?,
  eq : (Int, Constr, Constr) -> Bool raise?,
  nargs : Int,
  t1 : Constr,
  t2 : Constr,
) -> Bool raise? {
  compare_head_gen_leq_with(
    eq_universes, eq_sorts, eq_evars, eq, eq, nargs, t1, t2,
  )
}

///|
/// Constr.eq_existential
pub fn eq_existential(
  eq : (Constr, Constr) -> Bool raise?,
  e1 : (Int, @clib.SList[Constr]),
  e2 : (Int, @clib.SList[Constr]),
) -> Bool raise? {
  e1.0 == e2.0 && slist_equal(eq, e1.1, e2.1)
}

///|
fn slist_equal(
  eq : (Constr, Constr) -> Bool raise?,
  a : @clib.SList[Constr],
  b : @clib.SList[Constr],
) -> Bool raise? {
  match (a, b) {
    (Nil, Nil) => true
    (Cons(x, r1), Cons(y, r2)) => eq(x, y) && slist_equal(eq, r1, r2)
    (Default(n, r1), Default(m, r2)) =>
      if n == m {
        slist_equal(eq, r1, r2)
      } else if n < m {
        slist_equal(eq, r1, Default(m - n, r2))
      } else {
        slist_equal(eq, Default(n - m, r1), r2)
      }
    _ => false
  }
}

///|
fn eq_constr_n(nargs : Int, m : Constr, n : Constr) -> Bool {
  physical_equal(m, n) ||
  compare_head_gen(
    (_, u1, u2) => u1 == u2,
    (s1, s2) => s1 == s2,
    (e1, e2) => eq_existential((a, b) => eq_constr_n(0, a, b), e1, e2),
    eq_constr_n,
    nargs,
    m,
    n,
  )
}

///|
/// Constr.equal: syntactic equality ignoring binder names and case annotations.
pub fn eq_constr(t1 : Constr, t2 : Constr) -> Bool {
  eq_constr_n(0, t1, t2)
}

///|
/// UGraph.check_eq_instances
pub fn UGraph::check_eq_instances(
  self : UGraph,
  qeq : QualityEq,
  t1 : Instance,
  t2 : Instance,
) -> Bool {
  if t1.quals.length() != t2.quals.length() ||
    t1.univs.length() != t2.univs.length() {
    return false
  }
  for i in 0..<t1.quals.length() {
    if !qeq(t1.quals[i], t2.quals[i]) {
      return false
    }
  }
  for i in 0..<t1.univs.length() {
    if !self.check_eq_level(t1.univs[i], t2.univs[i]) {
      return false
    }
  }
  true
}

///|
/// Constr.eq_constr_univs
pub fn eq_constr_univs(g : UGraph, m : Constr, n : Constr) -> Bool {
  fn eq_universes(_x : (GlobRef, Int)?, u1 : Instance, u2 : Instance) -> Bool {
    g.check_eq_instances(quality_eq, u1, u2)
  }

  fn eq_sorts(s1 : Sort, s2 : Sort) -> Bool {
    s1 == s2 || g.check_eq_sort(quality_eq, s1, s2)
  }

  fn eq(nargs : Int, m : Constr, n : Constr) -> Bool {
    physical_equal(m, n) ||
    compare_head_gen(
      eq_universes,
      eq_sorts,
      (e1, e2) => eq_existential((a, b) => eq(0, a, b), e1, e2),
      eq,
      nargs,
      m,
      n,
    )
  }

  eq(0, m, n)
}

///|
/// Constr.leq_constr_univs
pub fn leq_constr_univs(g : UGraph, m : Constr, n : Constr) -> Bool {
  fn eq_universes(_x : (GlobRef, Int)?, u1 : Instance, u2 : Instance) -> Bool {
    g.check_eq_instances(quality_eq, u1, u2)
  }

  fn eq_sorts(s1 : Sort, s2 : Sort) -> Bool {
    s1 == s2 || g.check_eq_sort(quality_eq, s1, s2)
  }

  fn leq_sorts(s1 : Sort, s2 : Sort) -> Bool {
    s1 == s2 || g.check_leq_sort(quality_eq, s1, s2)
  }

  fn eq(nargs : Int, m : Constr, n : Constr) -> Bool {
    physical_equal(m, n) ||
    compare_head_gen(
      eq_universes,
      eq_sorts,
      (e1, e2) => eq_existential((a, b) => eq(0, a, b), e1, e2),
      eq,
      nargs,
      m,
      n,
    )
  }

  fn leq(nargs : Int, m : Constr, n : Constr) -> Bool {
    physical_equal(m, n) ||
    compare_head_gen_leq_with(
      eq_universes,
      leq_sorts,
      (e1, e2) => eq_existential((a, b) => eq(0, a, b), e1, e2),
      eq,
      leq,
      nargs,
      m,
      n,
    )
  }

  leq(0, m, n)
}
