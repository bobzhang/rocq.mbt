// Port of kernel/constr.ml: the type of kernel terms.

///|
/// Constr.DestKO: raised by the destructors when the term has not the
/// expected shape (re-exported as [@engine.DestKO]).
#derive(Debug)
pub(all) suberror DestKO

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
  npar : Int32
  cstr_ndecls : Array[Int32]
  cstr_nargs : Array[Int32]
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
  { name, relevance, }
}

///|
pub fn anon_relevant() -> BinderAnnot {
  { name: Anonymous, relevance: Relevant, }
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
  Rel(Int32)
  Var(String)
  Meta(Int32)
  Evar(Int32, @clib.SList[Constr])
  Sort(Sort)
  Cast(Constr, CastKind, Constr)
  Prod(BinderAnnot, Constr, Constr)
  Lambda(BinderAnnot, Constr, Constr)
  LetIn(BinderAnnot, Constr, Constr, Constr)
  App(Constr, Array[Constr])
  Const(Constant, Instance)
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
    Array[CaseBranch],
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
  recindxs : Array[Int32]
  index : Int32
  decl : RecDecl
}

///|
#derive(Eq, Debug)
pub(all) struct CoFixpoint {
  index : Int32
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
pub fn mk_const(c : Constant) -> Constr {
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
  Prod({ name: Anonymous, relevance: r, }, a, b)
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
pub fn smart_map_array(
  f : (Constr) -> Constr raise?,
  a : Array[Constr],
) -> Array[Constr] raise? {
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
fn[A] iterate(g : (A) -> A raise?, n : Int32, l : A) -> A raise? {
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
      bl2.push({ names: br.names, body, })
    }
  }
  if changed {
    bl2
  } else {
    bl
  }
}

///|
/// Not in upstream: the case of applications of [map]/[map_with_binders]
/// in a traversal [f] that maps every application this way (its head, then
/// its arguments from left to right, rebuilding it with [mk_app] if
/// something changed). The last argument, when it is an application
/// ([S (S ...)], a list), is followed by a loop instead of a call of [f],
/// so that deep terms do not exhaust a small stack (a browser's): [f] is
/// applied to the same subterms in the same order, and the result is the
/// same (with the same sharing).
pub fn map_app_spine(
  c : Constr,
  f : (Constr) -> Constr raise?,
) -> Constr raise? {
  // the applications met, with their mapped head and arguments but the last
  let spine : Array[(Constr, Constr, Array[Constr])] = []
  let leaf = for c = c {
    match c {
      App(h, args) if args.length() > 0 => {
        let h2 = f(h)
        let n = args.length()
        let pre_args = Array::Array(capacity=n)
        for i in 0..<(n - 1) {
          pre_args.push(f(args[i]))
        }
        spine.push((c, h2, pre_args))
        continue args[n - 1]
      }
      // (as [map_constr]; not met in well-formed terms)
      App(h, []) => {
        let h2 = f(h)
        break if physical_equal(h2, h) { c } else { mk_app(h2, []) }
      }
      _ => break f(c)
    }
  }
  rebuild_app_spine(spine, leaf)
}

///|
/// The applications of [spine] (each with its mapped head and arguments
/// but the last), from the last to the first, around [leaf]; an
/// application is kept if nothing changed (see [map_app_spine]).
fn rebuild_app_spine(
  spine : Array[(Constr, Constr, Array[Constr])],
  leaf : Constr,
) -> Constr {
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (c, h2, pre_args) = spine[i]
    guard c is App(h, args) else { abort("map_app_spine") }
    let n = args.length()
    let mut same = physical_equal(h, h2) && physical_equal(args[n - 1], r)
    for j in 0..<(n - 1) {
      if !physical_equal(args[j], pre_args[j]) {
        same = false
        break
      }
    }
    r = if same {
      c
    } else {
      pre_args.push(r)
      mk_app(h2, pre_args)
    }
  }
  r
}

///|
/// Not in upstream: the case of applications of [fold_constr] in a fold
/// [f] that folds every application this way (its head, then its arguments
/// from left to right), the terms being seen through [view] (the identity,
/// or [whd_evar sigma] for the folds of EConstr). The last argument, when
/// it is an application, is followed by a loop instead of a call of [f], so
/// that deep terms do not exhaust a small stack: [f] is applied to the same
/// subterms in the same order.
pub fn[A] fold_app_spine(
  view : (Constr) -> Constr,
  f : (A, Constr) -> A raise?,
  acc : A,
  c : Constr,
) -> A raise? {
  for acc = acc, c = c {
    match view(c) {
      App(h, args) if args.length() > 0 => {
        let mut acc = f(acc, h)
        for i in 0..<(args.length() - 1) {
          acc = f(acc, args[i])
        }
        continue acc, args[args.length() - 1]
      }
      // (as [fold_constr]; not met in well-formed terms)
      App(h, []) => break f(acc, h)
      _ => break f(acc, c)
    }
  }
}

///|
/// [map_app_spine] for a traversal [f] that first transforms a term with
/// [pre] (e.g. a weak-head reduction, then a view up to evars) and then
/// maps the result with [node] ([f t = node (pre t)]); [c] is the result of
/// [pre] on an application.
pub fn map_app_spine_pre(
  c : Constr,
  pre : (Constr) -> Constr raise?,
  f : (Constr) -> Constr raise?,
  node : (Constr) -> Constr raise?,
) -> Constr raise? {
  // the applications met, with their mapped head and arguments but the last
  let spine : Array[(Constr, Constr, Array[Constr])] = []
  let leaf = for c = c {
    match c {
      App(h, args) if args.length() > 0 => {
        let h2 = f(h)
        let n = args.length()
        let pre_args = Array::Array(capacity=n)
        for i in 0..<(n - 1) {
          pre_args.push(f(args[i]))
        }
        spine.push((c, h2, pre_args))
        continue pre(args[n - 1])
      }
      // (as [map_constr]; not met in well-formed terms)
      App(h, []) => {
        let h2 = f(h)
        break if physical_equal(h2, h) { c } else { mk_app(h2, []) }
      }
      _ => break node(c)
    }
  }
  rebuild_app_spine(spine, leaf)
}

///|
/// Not in upstream: the case of applications of a map [f] over terms seen
/// through [view] (e.g. [fun c -> map_e sigma f c] in a function [f] that
/// matches [kind sigma c]) whose case of applications is the generic one
/// for the applications [u] such that [spine_ok(u)]: [c] is such an
/// application, seen through [view]. The last argument, when it is such an
/// application, is followed by a loop instead of a call of [f]; [f] is
/// applied to the other arguments (and heads) in the same order, and to
/// the last argument met that is not such an application (as it is, not
/// seen through [view], as [f] would be); the applications are rebuilt as
/// [map_constr] does.
pub fn map_app_spine_view(
  c : Constr,
  view : (Constr) -> Constr,
  spine_ok : (Constr) -> Bool,
  f : (Constr) -> Constr raise?,
) -> Constr raise? {
  // the applications met, with their mapped head and arguments but the last
  let spine : Array[(Constr, Constr, Array[Constr])] = []
  let leaf = for raw = c, top = true {
    let c = if top { raw } else { view(raw) }
    match c {
      App(h, args) if args.length() > 0 && (top || spine_ok(c)) => {
        let h2 = f(h)
        let n = args.length()
        let pre_args = Array::Array(capacity=n)
        for i in 0..<(n - 1) {
          pre_args.push(f(args[i]))
        }
        spine.push((c, h2, pre_args))
        continue args[n - 1], false
      }
      // (as [map_constr]; not met in well-formed terms)
      App(h, []) if top => {
        let h2 = f(h)
        break if physical_equal(h2, h) { c } else { mk_app(h2, []) }
      }
      _ => {
        guard !top else { abort("map_app_spine_view") }
        break f(raw)
      }
    }
  }
  rebuild_app_spine(spine, leaf)
}

///|
/// [map_app_spine_pre], where an application [u] met as a last argument
/// (seen through [pre]) is followed by the loop only if [spine(u)], and is
/// given to [node] otherwise ([c] is followed whatever [spine(c)]).
pub fn map_app_spine_if(
  c : Constr,
  pre : (Constr) -> Constr raise,
  spine_ok : (Constr) -> Bool raise,
  f : (Constr) -> Constr raise,
  node : (Constr) -> Constr raise,
) -> Constr raise {
  // the applications met, with their mapped head and arguments but the last
  let spine : Array[(Constr, Constr, Array[Constr])] = []
  let leaf = for c = c, top = true {
    match c {
      App(h, args) if args.length() > 0 && (top || spine_ok(c)) => {
        let h2 = f(h)
        let n = args.length()
        let pre_args = Array::Array(capacity=n)
        for i in 0..<(n - 1) {
          pre_args.push(f(args[i]))
        }
        spine.push((c, h2, pre_args))
        continue pre(args[n - 1]), false
      }
      // (as [map_constr]; not met in well-formed terms; a last argument is
      // given to [node])
      App(h, []) if top => {
        let h2 = f(h)
        break if physical_equal(h2, h) { c } else { mk_app(h2, []) }
      }
      _ => break node(c)
    }
  }
  rebuild_app_spine(spine, leaf)
}

///|
/// [is_app_spine(args)]: whether the last of the arguments [args] of an
/// application is an application (see [map_app_spine]).
pub fn is_app_spine(args : Array[Constr]) -> Bool {
  args.length() > 0 && args[args.length() - 1] is App(_)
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
        Fix({ ..fx, decl: { names: d.names, types: tl, bodies: bl, }, })
      }
    }
    CoFix(fx) => {
      let d = fx.decl
      let tl = smart_map_array_l(f, l, d.types)
      let l2 = iterate(g, d.names.length(), l)
      let bl = smart_map_array_l(f, l2, d.bodies)
      // upstream rebuilds the cofixpoint unconditionally
      CoFix({ ..fx, decl: { names: d.names, types: tl, bodies: bl, }, })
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
/// Constr.map: [f] on the immediate subterms of [c], in the order of
/// OCaml's [Constr.map] (which differs from [map_with_binders]: the body of
/// a product/abstraction is visited before its type, and a [Case] visits
/// parameters, matched term, indices, return predicate, branches).
pub fn map_constr(f : (Constr) -> Constr raise?, c : Constr) -> Constr raise? {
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
      let b2 = f(b)
      let t2 = f(t)
      if physical_equal(b2, b) && physical_equal(t2, t) {
        c
      } else {
        Cast(b2, k, t2)
      }
    }
    Prod(na, t, b) => {
      let b2 = f(b)
      let t2 = f(t)
      if physical_equal(b2, b) && physical_equal(t2, t) {
        c
      } else {
        Prod(na, t2, b2)
      }
    }
    Lambda(na, t, b) => {
      let b2 = f(b)
      let t2 = f(t)
      if physical_equal(b2, b) && physical_equal(t2, t) {
        c
      } else {
        Lambda(na, t2, b2)
      }
    }
    LetIn(na, b, t, k) => {
      let b2 = f(b)
      let t2 = f(t)
      let k2 = f(k)
      if physical_equal(b2, b) && physical_equal(t2, t) && physical_equal(k2, k) {
        c
      } else {
        LetIn(na, b2, t2, k2)
      }
    }
    App(h, args) => {
      let h2 = f(h)
      let args2 = smart_map_array(f, args)
      if physical_equal(h2, h) && physical_equal(args2, args) {
        c
      } else {
        mk_app(h2, args2)
      }
    }
    Proj(p, r, t) => {
      let t2 = f(t)
      if physical_equal(t2, t) {
        c
      } else {
        Proj(p, r, t2)
      }
    }
    Evar(e, al) => {
      let al2 = slist_smart_map_l((_, x) => f(x), (), al)
      if physical_equal(al2, al) {
        c
      } else {
        Evar(e, al2)
      }
    }
    Case(ci, u, pms, p, iv, b, bl) => {
      let pms2 = smart_map_array(f, pms)
      let b2 = f(b)
      let iv2 = map_invert((_, x) => f(x), (), iv)
      // map_return_predicate
      let pbody = f(p.body)
      let p2 = if physical_equal(pbody, p.body) {
        p
      } else {
        { ..p, body: pbody, }
      }
      // map_branches (Array.map, then [Array.for_all2 (==)])
      let bl1 = bl.map(br => {
        let body = f(br.body)
        if physical_equal(body, br.body) {
          br
        } else {
          { names: br.names, body, }
        }
      })
      let mut same = true
      for i, br in bl1 {
        if !physical_equal(br, bl[i]) {
          same = false
          break
        }
      }
      let bl2 = if same { bl } else { bl1 }
      if physical_equal(b2, b) &&
        physical_equal(iv2, iv) &&
        physical_equal(p2, p) &&
        physical_equal(bl2, bl) &&
        physical_equal(pms2, pms) {
        c
      } else {
        Case(ci, u, pms2, p2, iv2, b2, bl2)
      }
    }
    Fix(fx) => {
      let d = fx.decl
      let tl = smart_map_array(f, d.types)
      let bl = smart_map_array(f, d.bodies)
      if physical_equal(tl, d.types) && physical_equal(bl, d.bodies) {
        c
      } else {
        Fix({ ..fx, decl: { names: d.names, types: tl, bodies: bl, }, })
      }
    }
    CoFix(fx) => {
      let d = fx.decl
      let tl = smart_map_array(f, d.types)
      let bl = smart_map_array(f, d.bodies)
      if physical_equal(tl, d.types) && physical_equal(bl, d.bodies) {
        c
      } else {
        CoFix({ ..fx, decl: { names: d.names, types: tl, bodies: bl, }, })
      }
    }
    Array(u, t, def, ty) => {
      let t2 = smart_map_array(f, t)
      let def2 = f(def)
      let ty2 = f(ty)
      if physical_equal(def2, def) &&
        physical_equal(t, t2) &&
        physical_equal(ty, ty2) {
        c
      } else {
        Array(u, t2, def2, ty2)
      }
    }
  }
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
    // OCaml evaluates [f (g n) (f n acc t) c] right to left: [t] is folded
    // before [g] is applied
    Prod(_, t, b) | Lambda(_, t, b) => {
      let acc = f(l, acc, t)
      f(g(l), acc, b)
    }
    LetIn(_, b, t, k) => {
      let acc = f(l, f(l, acc, b), t)
      f(g(l), acc, k)
    }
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
      // parameters, return predicate, indices, matched term, branches
      let mut acc = acc
      for x in pms {
        acc = f(l, acc, x)
      }
      acc = f(iterate(g, p.names.length(), l), acc, p.body)
      if iv is CaseInvert(indices) {
        for x in indices {
          acc = f(l, acc, x)
        }
      }
      acc = f(l, acc, b)
      for br in bl {
        acc = f(iterate(g, br.names.length(), l), acc, br.body)
      }
      acc
    }
    Fix({ decl: d, .. }) | CoFix({ decl: d, .. }) => {
      // [n'] first, then each type followed by its body
      let l2 = iterate(g, d.types.length(), l)
      if d.types.length() != d.bodies.length() {
        abort("Invalid_argument: Array.map2")
      }
      let mut acc = acc
      for i, t in d.types {
        acc = f(l2, f(l, acc, t), d.bodies[i])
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
pub fn[A] fold_constr(
  f : (A, Constr) -> A raise?,
  acc : A,
  c : Constr,
) -> A raise? {
  let g : (Unit) -> Unit raise? = _ => ()
  fold_with_binders(g, (_, acc, x) => f(acc, x), (), acc, c)
}

///|
/// Constr.iter_with_binders (unlike the folds, a fixpoint visits all its
/// types, then all its bodies)
pub fn[L] iter_with_binders(
  g : (L) -> L raise?,
  f : (L, Constr) -> Unit raise?,
  l : L,
  c : Constr,
) -> Unit raise? {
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
    | String(_) => ()
    Cast(b, _, t) => {
      f(l, b)
      f(l, t)
    }
    Prod(_, t, b) | Lambda(_, t, b) => {
      f(l, t)
      f(g(l), b)
    }
    LetIn(_, b, t, k) => {
      f(l, b)
      f(l, t)
      f(g(l), k)
    }
    App(h, args) => {
      f(l, h)
      for x in args {
        f(l, x)
      }
    }
    Evar(_, al) => {
      let mut r = al
      while true {
        match r {
          Nil => break
          Cons(x, rest) => {
            f(l, x)
            r = rest
          }
          Default(_, rest) => r = rest
        }
      }
    }
    Case(_, _, pms, p, iv, b, bl) => {
      for x in pms {
        f(l, x)
      }
      f(iterate(g, p.names.length(), l), p.body)
      if iv is CaseInvert(indices) {
        for x in indices {
          f(l, x)
        }
      }
      f(l, b)
      for br in bl {
        f(iterate(g, br.names.length(), l), br.body)
      }
    }
    Proj(_, _, t) => f(l, t)
    Fix({ decl: d, .. }) | CoFix({ decl: d, .. }) => {
      for x in d.types {
        f(l, x)
      }
      let l2 = iterate(g, d.types.length(), l)
      for x in d.bodies {
        f(l2, x)
      }
    }
    Array(_, t, def, ty) => {
      for x in t {
        f(l, x)
      }
      f(l, def)
      f(l, ty)
    }
  }
}

///|
/// Constr.iter
pub fn iter_constr(f : (Constr) -> Unit raise?, c : Constr) -> Unit raise? {
  let g : (Unit) -> Unit raise? = _ => ()
  iter_with_binders(g, (_, x) => f(x), (), c)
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
  leq_universes : ((GlobRef, Int32)?, Instance, Instance) -> Bool raise?,
  leq_sorts : (Sort, Sort) -> Bool raise?,
  eq_evars : ((Int32, @clib.SList[Constr]), (Int32, @clib.SList[Constr])) -> Bool raise?,
  eq : (Int32, Constr, Constr) -> Bool raise?,
  leq : (Int32, Constr, Constr) -> Bool raise?,
  nargs : Int32,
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
    (
      Case(ci1, u1, pms1, p1, iv1, c1, bl1),
      Case(ci2, u2, pms2, p2, iv2, c2, bl2),
    ) => {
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
/// Not in upstream: a comparison [eq] of the form [eq nargs m n = (refl &&
/// m == n) || node nargs m n], where [node] is [compare_head_gen] (with
/// [eq] for subterms, applications included) on the terms seen through
/// [view1] and [view2]. Two applications (so seen) with as many arguments
/// are compared as [compare_head_gen] does (the heads with [nargs] plus
/// their number of arguments, then the arguments from left to right), the
/// last arguments by a loop instead of a call of [eq], so that deep terms
/// do not exhaust a small stack; [node] is given the other pairs of terms
/// (not seen through the views).
pub fn eq_app_spine(
  view1 : (Constr) -> Constr,
  view2 : (Constr) -> Constr,
  refl : Bool,
  eq : (Int32, Constr, Constr) -> Bool raise?,
  node : (Int32, Constr, Constr) -> Bool raise?,
  nargs : Int32,
  m : Constr,
  n : Constr,
) -> Bool raise? {
  for nargs = nargs, m = m, n = n {
    if refl && physical_equal(m, n) {
      break true
    }
    match (view1(m), view2(n)) {
      (App(c1, l1), App(c2, l2)) if l1.length() > 0 => {
        let len = l1.length()
        if len != l2.length() || !eq(nargs + len, c1, c2) {
          return false
        }
        for i in 0..<(len - 1) {
          if !eq(0, l1[i], l2[i]) {
            return false
          }
        }
        continue 0, l1[len - 1], l2[len - 1]
      }
      _ => break node(nargs, m, n)
    }
  }
}

///|
/// Constr.compare_head_gen
pub fn compare_head_gen(
  eq_universes : ((GlobRef, Int32)?, Instance, Instance) -> Bool raise?,
  eq_sorts : (Sort, Sort) -> Bool raise?,
  eq_evars : ((Int32, @clib.SList[Constr]), (Int32, @clib.SList[Constr])) -> Bool raise?,
  eq : (Int32, Constr, Constr) -> Bool raise?,
  nargs : Int32,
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
  e1 : (Int32, @clib.SList[Constr]),
  e2 : (Int32, @clib.SList[Constr]),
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
fn eq_constr_n(nargs : Int32, m : Constr, n : Constr) -> Bool {
  // (not in upstream: deep applications by a loop)
  eq_app_spine(c => c, c => c, true, eq_constr_n, eq_constr_n_node, nargs, m, n)
}

///|
fn eq_constr_n_node(nargs : Int32, m : Constr, n : Constr) -> Bool {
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
/// Constr.eq_constr_univs
pub fn eq_constr_univs(g : UGraph, m : Constr, n : Constr) -> Bool {
  fn eq_universes(
    _x : (GlobRef, Int32)?,
    u1 : Instance,
    u2 : Instance,
  ) -> Bool {
    g.check_eq_instances(quality_eq, u1, u2)
  }

  fn eq_sorts(s1 : Sort, s2 : Sort) -> Bool {
    physical_equal(s1, s2) || s1 == s2 || g.check_eq_sort(quality_eq, s1, s2)
  }

  fn eq(nargs : Int32, m : Constr, n : Constr) -> Bool {
    // (not in upstream: deep applications by a loop)
    eq_app_spine(
      c => c,
      c => c,
      true,
      eq,
      (nargs, m, n) => {
        compare_head_gen(
          eq_universes,
          eq_sorts,
          (e1, e2) => eq_existential((a, b) => eq(0, a, b), e1, e2),
          eq,
          nargs,
          m,
          n,
        )
      },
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
  fn eq_universes(
    _x : (GlobRef, Int32)?,
    u1 : Instance,
    u2 : Instance,
  ) -> Bool {
    g.check_eq_instances(quality_eq, u1, u2)
  }

  fn eq_sorts(s1 : Sort, s2 : Sort) -> Bool {
    physical_equal(s1, s2) || s1 == s2 || g.check_eq_sort(quality_eq, s1, s2)
  }

  fn leq_sorts(s1 : Sort, s2 : Sort) -> Bool {
    physical_equal(s1, s2) || s1 == s2 || g.check_leq_sort(quality_eq, s1, s2)
  }

  fn eq(nargs : Int32, m : Constr, n : Constr) -> Bool {
    // (not in upstream: deep applications by a loop)
    eq_app_spine(
      c => c,
      c => c,
      true,
      eq,
      (nargs, m, n) => {
        compare_head_gen(
          eq_universes,
          eq_sorts,
          (e1, e2) => eq_existential((a, b) => eq(0, a, b), e1, e2),
          eq,
          nargs,
          m,
          n,
        )
      },
      nargs,
      m,
      n,
    )
  }

  fn leq(nargs : Int32, m : Constr, n : Constr) -> Bool {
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

// ------------------------------------------------------------------------
// The view of a term node parameterised by the type of its children
// (Constr.kind_of_term), used by [HConstr] and by hash-consing.
// ------------------------------------------------------------------------

///|
/// Constr.pcase_invert, with children of type [T].
pub(all) enum KindInvert[T] {
  KNoInvert
  KCaseInvert(Array[T])
}

///|
/// Constr.kind_of_term, with children of type [T]. The constructors are
/// those of [Constr] prefixed with [K]; [KCase] carries the return clause as
/// its binders, its body and its relevance, and each branch as its binders
/// and its body; [KFix] carries [(recindxs, index)] and the declaration
/// [(names, types, bodies)], [KCoFix] the index and the declaration.
pub(all) enum KindOfTerm[T] {
  KRel(Int32)
  KVar(String)
  KMeta(Int32)
  KEvar(Int32, @clib.SList[T])
  KSort(Sort)
  KCast(T, CastKind, T)
  KProd(BinderAnnot, T, T)
  KLambda(BinderAnnot, T, T)
  KLetIn(BinderAnnot, T, T, T)
  KApp(T, Array[T])
  KConst(Constant, Instance)
  KInd(Inductive, Instance)
  KConstruct(Constructor, Instance)
  KCase(
    CaseInfo,
    Instance,
    Array[T],
    (Array[BinderAnnot], T),
    Relevance,
    KindInvert[T],
    T,
    Array[(Array[BinderAnnot], T)],
  )
  KFix(Array[Int32], Int32, Array[BinderAnnot], Array[T], Array[T])
  KCoFix(Int32, Array[BinderAnnot], Array[T], Array[T])
  KProj(Projection, Relevance, T)
  KInt(Int64)
  KFloat(Double)
  KString(Bytes)
  KArray(Instance, Array[T], T, T)
}

///|
/// Constr.kind
pub fn Constr::kind(self : Constr) -> KindOfTerm[Constr] {
  match self {
    Rel(n) => KRel(n)
    Var(id) => KVar(id)
    Meta(n) => KMeta(n)
    Evar(e, l) => KEvar(e, l)
    Sort(s) => KSort(s)
    Cast(c, k, t) => KCast(c, k, t)
    Prod(na, t, c) => KProd(na, t, c)
    Lambda(na, t, c) => KLambda(na, t, c)
    LetIn(na, b, t, c) => KLetIn(na, b, t, c)
    App(f, args) => KApp(f, args)
    Const(c, u) => KConst(c, u)
    Ind(i, u) => KInd(i, u)
    Construct(c, u) => KConstruct(c, u)
    Case(ci, u, pms, p, iv, c, bl) =>
      KCase(
        ci,
        u,
        pms,
        (p.names, p.body),
        p.relevance,
        match iv {
          NoInvert => KNoInvert
          CaseInvert(indices) => KCaseInvert(indices)
        },
        c,
        bl.map(br => (br.names, br.body)),
      )
    Fix(f) =>
      KFix(f.recindxs, f.index, f.decl.names, f.decl.types, f.decl.bodies)
    CoFix(f) => KCoFix(f.index, f.decl.names, f.decl.types, f.decl.bodies)
    Proj(p, r, c) => KProj(p, r, c)
    Int(i) => KInt(i)
    Float(f) => KFloat(f)
    String(s) => KString(s)
    Array(u, t, def, ty) => KArray(u, t, def, ty)
  }
}

// ------------------------------------------------------------------------
// Hash-consing (constr.ml)
//
// As in OCaml, terms are not hash-consed with the generic [Hashcons]
// tables: the hash is computed incrementally while hash-consing the
// children ([sh_rec] returns the canonical term and its hash), and the
// canonical terms (resp. term arrays) live in [term_table] (resp.
// [term_array_table]), compared with [hasheq], i.e. physical equality of
// the (already hash-consed) children.
// ------------------------------------------------------------------------

///|
/// Constr.hash_cast_kind
pub fn hash_cast_kind(k : CastKind) -> Int32 {
  match k {
    VMcast => 0
    NATIVEcast => 1
    DEFAULTcast => 2
  }
}

///|
/// Physical equality of binder annotation arrays.
fn hasheq_ctx(
  nas1 : Array[BinderAnnot],
  c1 : Constr,
  nas2 : Array[BinderAnnot],
  c2 : Constr,
) -> Bool {
  array_eqeq(nas1, nas2) && physical_equal(c1, c2)
}

///|
fn hasheq_slist(l1 : @clib.SList[Constr], l2 : @clib.SList[Constr]) -> Bool {
  l1.equal(l2, (x, y) => physical_equal(x, y))
}

///|
/// Constr.hasheq: equality of the head constructors, with physical equality
/// on the sub-terms (which are hash-consed before the comparison).
pub fn constr_hasheq(t1 : Constr, t2 : Constr) -> Bool {
  match (t1, t2) {
    (Rel(n1), Rel(n2)) => n1 == n2
    (Meta(m1), Meta(m2)) => m1 == m2
    (Var(id1), Var(id2)) => physical_equal(id1, id2)
    (Sort(s1), Sort(s2)) => physical_equal(s1, s2)
    (Cast(c1, k1, t1), Cast(c2, k2, t2)) =>
      physical_equal(c1, c2) && k1 == k2 && physical_equal(t1, t2)
    (Prod(n1, t1, c1), Prod(n2, t2, c2))
    | (Lambda(n1, t1, c1), Lambda(n2, t2, c2)) =>
      physical_equal(n1, n2) && physical_equal(t1, t2) && physical_equal(c1, c2)
    (LetIn(n1, b1, t1, c1), LetIn(n2, b2, t2, c2)) =>
      physical_equal(n1, n2) &&
      physical_equal(b1, b2) &&
      physical_equal(t1, t2) &&
      physical_equal(c1, c2)
    (App(c1, l1), App(c2, l2)) => physical_equal(c1, c2) && array_eqeq(l1, l2)
    (Proj(p1, r1, c1), Proj(p2, r2, c2)) =>
      physical_equal(p1, p2) && r1 == r2 && physical_equal(c1, c2)
    (Evar(e1, l1), Evar(e2, l2)) => e1 == e2 && hasheq_slist(l1, l2)
    (Const(c1, u1), Const(c2, u2)) =>
      physical_equal(c1, c2) && physical_equal(u1, u2)
    (Ind(c1, u1), Ind(c2, u2)) =>
      physical_equal(c1, c2) && physical_equal(u1, u2)
    (Construct(c1, u1), Construct(c2, u2)) =>
      physical_equal(c1, c2) && physical_equal(u1, u2)
    (
      Case(ci1, u1, pms1, p1, iv1, c1, bl1),
      Case(ci2, u2, pms2, p2, iv2, c2, bl2),
    ) =>
      // FIXME (upstream): use deeper equality for contexts
      physical_equal(u1, u2) &&
      array_eqeq(pms1, pms2) &&
      physical_equal(ci1, ci2) &&
      hasheq_ctx(p1.names, p1.body, p2.names, p2.body) &&
      p1.relevance == p2.relevance &&
      (match (iv1, iv2) {
        (NoInvert, NoInvert) => true
        (CaseInvert(i1), CaseInvert(i2)) => physical_equal(i1, i2)
        _ => false
      }) &&
      physical_equal(c1, c2) &&
      bl1.length() == bl2.length() &&
      @clib.CArray::for_all2(
        (b1 : CaseBranch, b2 : CaseBranch) => {
          hasheq_ctx(b1.names, b1.body, b2.names, b2.body)
        },
        bl1,
        bl2,
      )
    (Fix(f1), Fix(f2)) =>
      f1.index == f2.index &&
      f1.recindxs == f2.recindxs &&
      array_eqeq(f1.decl.names, f2.decl.names) &&
      array_eqeq(f1.decl.types, f2.decl.types) &&
      array_eqeq(f1.decl.bodies, f2.decl.bodies)
    (CoFix(f1), CoFix(f2)) =>
      f1.index == f2.index &&
      array_eqeq(f1.decl.names, f2.decl.names) &&
      array_eqeq(f1.decl.types, f2.decl.types) &&
      array_eqeq(f1.decl.bodies, f2.decl.bodies)
    (Int(i1), Int(i2)) => i1 == i2
    (Float(f1), Float(f2)) => float64_equal(f1, f2)
    (String(s1), String(s2)) => pstring_equal(s1, s2)
    (Array(u1, t1, def1, ty1), Array(u2, t2, def2, ty2)) =>
      physical_equal(u1, u2) &&
      physical_equal(def1, def2) &&
      physical_equal(ty1, ty2) &&
      array_eqeq(t1, t2)
    _ => false
  }
}

///|
fn[T] hasheq_kctx(
  p1 : (Array[BinderAnnot], T),
  p2 : (Array[BinderAnnot], T),
) -> Bool {
  array_eqeq(p1.0, p2.0) && physical_equal(p1.1, p2.1)
}

///|
/// Constr.hasheq_kind on kinds with children of type [T] (compared
/// physically).
pub fn[T] hasheq_kind(t1 : KindOfTerm[T], t2 : KindOfTerm[T]) -> Bool {
  match (t1, t2) {
    (KRel(n1), KRel(n2)) => n1 == n2
    (KMeta(m1), KMeta(m2)) => m1 == m2
    (KVar(id1), KVar(id2)) => physical_equal(id1, id2)
    (KSort(s1), KSort(s2)) => physical_equal(s1, s2)
    (KCast(c1, k1, t1), KCast(c2, k2, t2)) =>
      physical_equal(c1, c2) && k1 == k2 && physical_equal(t1, t2)
    (KProd(n1, t1, c1), KProd(n2, t2, c2))
    | (KLambda(n1, t1, c1), KLambda(n2, t2, c2)) =>
      physical_equal(n1, n2) && physical_equal(t1, t2) && physical_equal(c1, c2)
    (KLetIn(n1, b1, t1, c1), KLetIn(n2, b2, t2, c2)) =>
      physical_equal(n1, n2) &&
      physical_equal(b1, b2) &&
      physical_equal(t1, t2) &&
      physical_equal(c1, c2)
    (KApp(c1, l1), KApp(c2, l2)) => physical_equal(c1, c2) && array_eqeq(l1, l2)
    (KProj(p1, r1, c1), KProj(p2, r2, c2)) =>
      physical_equal(p1, p2) && r1 == r2 && physical_equal(c1, c2)
    (KEvar(e1, l1), KEvar(e2, l2)) =>
      e1 == e2 && l1.equal(l2, (x, y) => physical_equal(x, y))
    (KConst(c1, u1), KConst(c2, u2)) =>
      physical_equal(c1, c2) && physical_equal(u1, u2)
    (KInd(c1, u1), KInd(c2, u2)) =>
      physical_equal(c1, c2) && physical_equal(u1, u2)
    (KConstruct(c1, u1), KConstruct(c2, u2)) =>
      physical_equal(c1, c2) && physical_equal(u1, u2)
    (
      KCase(ci1, u1, pms1, p1, r1, iv1, c1, bl1),
      KCase(ci2, u2, pms2, p2, r2, iv2, c2, bl2),
    ) =>
      physical_equal(u1, u2) &&
      array_eqeq(pms1, pms2) &&
      physical_equal(ci1, ci2) &&
      hasheq_kctx(p1, p2) &&
      r1 == r2 &&
      (match (iv1, iv2) {
        (KNoInvert, KNoInvert) => true
        (KCaseInvert(i1), KCaseInvert(i2)) => physical_equal(i1, i2)
        _ => false
      }) &&
      physical_equal(c1, c2) &&
      bl1.length() == bl2.length() &&
      @clib.CArray::for_all2(hasheq_kctx, bl1, bl2)
    (KFix(ln1, i1, lna1, tl1, bl1), KFix(ln2, i2, lna2, tl2, bl2)) =>
      i1 == i2 &&
      ln1 == ln2 &&
      array_eqeq(lna1, lna2) &&
      array_eqeq(tl1, tl2) &&
      array_eqeq(bl1, bl2)
    (KCoFix(ln1, lna1, tl1, bl1), KCoFix(ln2, lna2, tl2, bl2)) =>
      ln1 == ln2 &&
      array_eqeq(lna1, lna2) &&
      array_eqeq(tl1, tl2) &&
      array_eqeq(bl1, bl2)
    (KInt(i1), KInt(i2)) => i1 == i2
    (KFloat(f1), KFloat(f2)) => float64_equal(f1, f2)
    (KString(s1), KString(s2)) => pstring_equal(s1, s2)
    (KArray(u1, t1, def1, ty1), KArray(u2, t2, def2, ty2)) =>
      physical_equal(u1, u2) &&
      physical_equal(def1, def2) &&
      physical_equal(ty1, ty2) &&
      array_eqeq(t1, t2)
    _ => false
  }
}

///|
/// The associative table to hash-cons terms.
let term_table : @clib.Hashset[Constr] = {
  let t = @clib.Hashset::create(19991, constr_hasheq)
  @clib.register_hashcons_table(() => t.clear())
  t
}

///|
/// The associative table to hash-cons term arrays.
let term_array_table : @clib.Hashset[Array[Constr]] = {
  let t = @clib.Hashset::create(4999, array_eqeq)
  @clib.register_hashcons_table(() => t.clear())
  t
}

///|
/// Constr.CaseinfoHash.hash
fn caseinfo_hash(hind : Int32, ci : CaseInfo) -> Int32 {
  let h1 = hind
  let h2 = int_hash(ci.npar)
  let h3 = ci.cstr_ndecls.fold(init=0, combine)
  let h4 = ci.cstr_nargs.fold(init=0, combine)
  let h5 = match ci.style {
    LetStyle => 0
    IfStyle => 1
    LetPatternStyle => 2
    MatchStyle => 3
  }
  combine5(h1, h2, h3, h4, h5)
}

///|
let caseinfo_hcons_fn : (CaseInfo) -> (Int32, CaseInfo) = @clib.simple_hcons(
  @clib.Hashcons::make(
    ci => {
      let (hind, ind) = hcons_ind(ci.ind)
      (
        caseinfo_hash(hind, ci),
        if physical_equal(ind, ci.ind) {
          ci
        } else {
          { ..ci, ind, }
        },
      )
    },
    (ci1, ci2) => {
      physical_equal(ci1.ind, ci2.ind) &&
      ci1.npar == ci2.npar &&
      ci1.cstr_ndecls == ci2.cstr_ndecls &&
      ci1.cstr_nargs == ci2.cstr_nargs &&
      ci1.style == ci2.style
    },
  ),
)

///|
/// Constr.hcons_caseinfo
pub fn hcons_caseinfo(ci : CaseInfo) -> (Int32, CaseInfo) {
  caseinfo_hcons_fn(ci)
}

///|
/// Context.hash_annot Name.hash
pub fn BinderAnnot::hash(self : BinderAnnot) -> Int32 {
  combinesmall(self.relevance.hash(), self.name.hash())
}

///|
let annot_hcons_fn : (BinderAnnot) -> (Int32, BinderAnnot) = @clib.simple_hcons(
  @clib.Hashcons::make(
    a => {
      let (hna, na) = a.name.hcons()
      let h = combinesmall(a.relevance.hash(), hna)
      (
        h,
        if physical_equal(na, a.name) {
          a
        } else {
          { name: na, relevance: a.relevance, }
        },
      )
    },
    (a1, a2) => physical_equal(a1.name, a2.name) && a1.relevance == a2.relevance,
  ),
)

///|
/// Constr.hcons_annot
pub fn hcons_annot(a : BinderAnnot) -> (Int32, BinderAnnot) {
  annot_hcons_fn(a)
}

///|
/// The nodes the generic hash-consing ([GenHCons]) can traverse: plain
/// terms (each subterm counted once, no table) and [HConstr]s.
priv trait HConsNode {
  fn hc_kind(Self) -> KindOfTerm[Self]
  fn hc_self(Self) -> Constr
  fn hc_refcount(Self) -> Int32
}

///|
impl HConsNode for Constr with fn hc_kind(self) {
  self.kind()
}

///|
impl HConsNode for Constr with fn hc_self(self) {
  self
}

///|
impl HConsNode for Constr with fn hc_refcount(_) {
  1
}

///|
/// [dbg]
let constr_dbg : @lib.CDebugT = @lib.CDebug::create(name="hcons") catch {
  _ => abort("CDebug.create hcons")
}

///|
/// The parameters of the [GenHCons] functor: a table of the already
/// hash-consed nodes occurring more than once, and [via_hconstr]. [steps]
/// is the counter of the functor instance.
priv struct GenHCons[T] {
  find_opt : (T) -> (Int32, Constr)?
  add : (T, (Int32, Constr)) -> Unit
  via_hconstr : Bool
  steps : Ref[Int32]
}

///|
fn[A, B] hashcons_array2(
  hcons : (B) -> (Int32, A),
  a : Array[A],
  a2 : Array[B],
) -> (Int32, Array[A]) {
  guard a.length() == a2.length() else { abort("hashcons_array2") }
  let mut h = 0
  let mut res = a
  for i in 0..<a.length() {
    let (hx, x) = hcons(a2[i])
    h = combine(hx, h)
    if !physical_equal(x, a[i]) {
      if physical_equal(res, a) {
        res = a.copy()
      }
      res[i] = x
    }
  }
  (h, res)
}

///|
fn[T : HConsNode] hash_term_array(
  g : GenHCons[T],
  ct : Array[Constr],
  t : Array[T],
) -> (Int32, Array[Constr]) {
  let (h, ct) = hashcons_array2(x => sh_rec(g, x), ct, t)
  (h, term_array_table.repr(h, ct))
}

///|
fn[T : HConsNode] sh_rec_main(g : GenHCons[T], t : T) -> (Int32, Constr) {
  let (h, y) = hash_term(g, t)
  (h, term_table.repr(h, y))
}

///|
fn[T : HConsNode] sh_rec(g : GenHCons[T], t : T) -> (Int32, Constr) {
  // Not as upstream, which recurses into every subterm: the last argument
  // of an application (the case [App] of [hash_term]) is hash-consed by a
  // loop, so that deep terms do not exhaust a small stack (a browser's);
  // the steps are the same, in the same order.
  let spine : Array[ShRecFrame[T]] = []
  let leaf = for t = t {
    g.steps.val += 1
    if t.hc_refcount() != 1 {
      match (g.find_opt)(t) {
        Some(res) => break res
        None => ()
      }
    }
    match t.hc_kind() {
      KApp(c, l) if l.length() > 0 => {
        guard t.hc_self() is App(_, cl) else { abort("hash_term: App") }
        guard cl.length() == l.length() else { abort("hashcons_array2") }
        let (hc, c) = sh_rec(g, c)
        // [hashcons_array2], but for the last argument
        let n = l.length()
        let mut h = 0
        let mut res = cl
        for i in 0..<(n - 1) {
          let (hx, x) = sh_rec(g, l[i])
          h = combine(hx, h)
          if !physical_equal(x, cl[i]) {
            if physical_equal(res, cl) {
              res = cl.copy()
            }
            res[i] = x
          }
        }
        spine.push({ t, hc, c, cl, res, h, })
        continue l[n - 1]
      }
      _ => {
        let res = sh_rec_main(g, t)
        if t.hc_refcount() != 1 {
          (g.add)(t, res)
        }
        break res
      }
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let { t, hc, c, cl, res, h, } = spine[i]
    let (hx, x) = r
    let h = combine(hx, h)
    let n = cl.length()
    let res = if physical_equal(x, cl[n - 1]) {
      res
    } else {
      let res = if physical_equal(res, cl) { cl.copy() } else { res }
      res[n - 1] = x
      res
    }
    // [hash_term_array], [hash_term] and [sh_rec_main]
    let l = term_array_table.repr(h, res)
    let hy = combinesmall(7, combine(h, hc))
    r = (hy, term_table.repr(hy, App(c, l)))
    if t.hc_refcount() != 1 {
      (g.add)(t, r)
    }
  }
  r
}

///|
/// An application being hash-consed by [sh_rec]: its head, hash-consed,
/// with its hash; the arguments, hash-consed but for the last one; the hash
/// of those.
priv struct ShRecFrame[T] {
  t : T
  hc : Int32
  c : Constr
  cl : Array[Constr]
  res : Array[Constr]
  h : Int32
}

///|
fn[T : HConsNode] hcons_ctx(
  g : GenHCons[T],
  orig : Array[BinderAnnot],
  lna : Array[BinderAnnot],
  c : T,
) -> (Int32, Array[BinderAnnot], Constr) {
  let (hna, lna) = hashcons_array2(hcons_annot, orig, lna)
  let (hc, c) = sh_rec(g, c)
  (combine(hna, hc), lna, c)
}

///|
fn[T : HConsNode] hash_term(g : GenHCons[T], t : T) -> (Int32, Constr) {
  match t.hc_kind() {
    KVar(i) => {
      let (hi, i) = id_hcons(i)
      (combinesmall(1, hi), Var(i))
    }
    KSort(s) => {
      let (hs, s) = s.hcons()
      (combinesmall(2, hs), Sort(s))
    }
    KCast(c, k, ty) => {
      let (hc, c) = sh_rec(g, c)
      let (ht, ty) = sh_rec(g, ty)
      (combinesmall(3, combine3(hc, hash_cast_kind(k), ht)), Cast(c, k, ty))
    }
    KProd(na, ty, c) => {
      let (hna, na) = hcons_annot(na)
      let (ht, ty) = sh_rec(g, ty)
      let (hc, c) = sh_rec(g, c)
      (combinesmall(4, combine3(hna, ht, hc)), Prod(na, ty, c))
    }
    KLambda(na, ty, c) => {
      let (hna, na) = hcons_annot(na)
      let (ht, ty) = sh_rec(g, ty)
      let (hc, c) = sh_rec(g, c)
      (combinesmall(5, combine3(hna, ht, hc)), Lambda(na, ty, c))
    }
    KLetIn(na, b, ty, c) => {
      let (hna, na) = hcons_annot(na)
      let (hb, b) = sh_rec(g, b)
      let (ht, ty) = sh_rec(g, ty)
      let (hc, c) = sh_rec(g, c)
      (combinesmall(6, combine4(hna, hb, ht, hc)), LetIn(na, b, ty, c))
    }
    KApp(c, l) => {
      guard t.hc_self() is App(_, cl) else { abort("hash_term: App") }
      let (hc, c) = sh_rec(g, c)
      let (hl, l) = hash_term_array(g, cl, l)
      (combinesmall(7, combine(hl, hc)), App(c, l))
    }
    KEvar(_, _) => abort("hash_term: Evar")
    KConst(c, u) => {
      let (hc, c) = c.hcons()
      let (hu, u) = u.hcons()
      (combinesmall(9, combine(hc, hu)), Const(c, u))
    }
    KInd(ind, u) => {
      let (hind, ind) = hcons_ind(ind)
      let (hu, u) = u.hcons()
      (combinesmall(10, combine(hind, hu)), Ind(ind, u))
    }
    KConstruct(c, u) => {
      let (hc, c) = hcons_construct(c)
      let (hu, u) = u.hcons()
      (combinesmall(11, combine(hc, hu)), Construct(c, u))
    }
    KCase(ci, u, pms, p, r, iv, c, bl) => {
      guard t.hc_self() is Case(_, _, cpms, cp, civ, _, cbl) else {
        abort("hash_term: Case")
      }
      // XXX (upstream) use hci?
      let (_, ci) = hcons_caseinfo(ci)
      let (hu, u) = u.hcons()
      let (hpms, pms) = hash_term_array(g, cpms, pms)
      let (hp, pnas, pbody) = hcons_ctx(g, cp.names, p.0, p.1)
      let p = if physical_equal(pnas, cp.names) &&
        physical_equal(pbody, cp.body) {
        cp
      } else {
        { names: pnas, body: pbody, relevance: r, }
      }
      let (hiv, iv) = match (civ, iv) {
        (NoInvert, KNoInvert) => (0, civ)
        (CaseInvert(cindices), KCaseInvert(indices)) => {
          let (ha, indices) = hash_term_array(g, cindices, indices)
          (combinesmall(1, ha), CaseInvert(indices))
        }
        _ => abort("hash_term: CaseInvert")
      }
      let (hc, c) = sh_rec(g, c)
      let (hbl, cbl) = hashcons_array2(
        (ib : (CaseBranch, (Array[BinderAnnot], T))) => {
          let (cbr, br) = ib
          let (h, nas, body) = hcons_ctx(g, cbr.names, br.0, br.1)
          if physical_equal(nas, cbr.names) && physical_equal(body, cbr.body) {
            (h, cbr)
          } else {
            (h, { names: nas, body, })
          }
        },
        cbl,
        Array::makei(bl.length(), i => (cbl[i], bl[i])),
      )
      let hbl = combine(
        combine(hc, combine(hiv, combine(hpms, combine(hu, hp)))),
        hbl,
      )
      (combinesmall(12, hbl), Case(ci, u, pms, p, iv, c, cbl))
    }
    KFix(ln, i, lna, tl, bl) => {
      guard t.hc_self() is Fix(cfix) else { abort("hash_term: Fix") }
      let (hbl, bl) = hash_term_array(g, cfix.decl.bodies, bl)
      let (htl, tl) = hash_term_array(g, cfix.decl.types, tl)
      let (hna, lna) = @clib.hashcons_array(hcons_annot, lna)
      let h = combine3(hna, hbl, htl)
      (
        combinesmall(13, h),
        Fix({
          recindxs: ln,
          index: i,
          decl: { names: lna, types: tl, bodies: bl, },
        }),
      )
    }
    KCoFix(ln, lna, tl, bl) => {
      guard t.hc_self() is CoFix(cfix) else { abort("hash_term: CoFix") }
      let (hbl, bl) = hash_term_array(g, cfix.decl.bodies, bl)
      let (htl, tl) = hash_term_array(g, cfix.decl.types, tl)
      let (hna, lna) = @clib.hashcons_array(hcons_annot, lna)
      let h = combine3(hna, hbl, htl)
      (
        combinesmall(14, h),
        CoFix({ index: ln, decl: { names: lna, types: tl, bodies: bl, }, }),
      )
    }
    KMeta(n) => (combinesmall(15, n), Meta(n))
    KRel(n) => (combinesmall(16, n), Rel(n))
    KProj(p, r, c) => {
      let (hc, c) = sh_rec(g, c)
      let (hp, p) = p.hcons()
      (combinesmall(17, combine(hp, hc)), Proj(p, r, c))
    }
    KInt(i) =>
      // Uint63.to_int2 of a 32-bit OCaml: the high and low halves
      (combinesmall(18, combine((i >> 32).to_int(), i.to_int())), Int(i))
    KFloat(f) => (combinesmall(19, float64_hash(f)), Float(f))
    KString(s) => (combinesmall(20, pstring_hash(s)), String(s))
    KArray(u, ar, def, ty) => {
      guard t.hc_self() is Array(_, car, _, _) else {
        abort("hash_term: Array")
      }
      let (hu, u) = u.hcons()
      let (ht, ar) = hash_term_array(g, car, ar)
      let (hdef, def) = sh_rec(g, def)
      let (hty, ty) = sh_rec(g, ty)
      let h = combine4(hu, ht, hdef, hty)
      (combinesmall(21, h), Array(u, ar, def, ty))
    }
  }
}

///|
/// [GenHCons(C).hcons]: hash-conses [t], then prints the statistics of the
/// table with the debug flag "hcons". The message cannot raise (it is
/// discarded if it does: [CDebug.t] is typed [raise]).
fn[T : HConsNode] gen_hcons(g : GenHCons[T], t : T) -> (Int32, Constr) {
  g.steps.val = 0
  let res = sh_rec(g, t)
  constr_dbg(() => {
    let stats = term_table.stats()
    @lib.v(
      0,
      @lib.str("via hconstr = ") +
      @lib.bool(g.via_hconstr) +
      @lib.spc() +
      @lib.str("steps = ") +
      @lib.int(g.steps.val) +
      @lib.spc() +
      @lib.str("num_bindings = ") +
      @lib.int(stats.num_bindings) +
      @lib.spc() +
      @lib.str("num_buckets = ") +
      @lib.int(stats.num_buckets) +
      @lib.spc() +
      @lib.str("max_bucket_length = ") +
      @lib.int(stats.max_bucket_length),
    )
  }) catch {
    _ => ()
  }
  res
}

///|
/// The [GenHCons] instance on plain terms: every subterm counts once, so
/// there is no table of already hash-consed nodes.
let plain_hcons : GenHCons[Constr] = {
  find_opt: _ => None,
  add: (_, _) => abort("Constr.hcons: add"),
  via_hconstr: false,
  steps: { val: 0, },
}

///|
/// Constr.hcons: the canonical representative of [c] (shared with every
/// structurally equal term hash-consed before) together with its hash.
/// Evars are not supported (as in OCaml).
pub fn Constr::hcons_with_hash(self : Constr) -> (Int32, Constr) {
  gen_hcons(plain_hcons, self)
}

///|
/// Constr.hcons
pub fn Constr::hcons(self : Constr) -> Constr {
  gen_hcons(plain_hcons, self).1
}

///|
/// The hash computed by [Constr::hcons] (a function of the term only, so
/// structurally equal terms have the same hash). As a side effect, [c] is
/// hash-consed.
pub fn Constr::hash(self : Constr) -> Int32 {
  sh_rec(plain_hcons, self).0
}
