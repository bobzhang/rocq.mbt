// Port of kernel/context.ml (rel declarations and contexts).

///|
/// Context.Rel.Declaration.t
#derive(Eq, Debug)
pub(all) enum RelDecl {
  LocalAssum(BinderAnnot, Constr)
  LocalDef(BinderAnnot, Constr, Constr)
}

///|
pub fn RelDecl::annot(self : RelDecl) -> BinderAnnot {
  match self {
    LocalAssum(na, _) | LocalDef(na, _, _) => na
  }
}

///|
pub fn RelDecl::name(self : RelDecl) -> Name {
  self.annot().name
}

///|
pub fn RelDecl::relevance(self : RelDecl) -> Relevance {
  self.annot().relevance
}

///|
pub fn RelDecl::get_type(self : RelDecl) -> Constr {
  match self {
    LocalAssum(_, t) | LocalDef(_, _, t) => t
  }
}

///|
pub fn RelDecl::get_value(self : RelDecl) -> Constr? {
  match self {
    LocalAssum(_, _) => None
    LocalDef(_, b, _) => Some(b)
  }
}

///|
pub fn RelDecl::is_local_assum(self : RelDecl) -> Bool {
  self is LocalAssum(_, _)
}

///|
pub fn RelDecl::map(
  self : RelDecl,
  f : (Constr) -> Constr raise?,
) -> RelDecl raise? {
  match self {
    LocalAssum(na, t) => {
      let t2 = f(t)
      if physical_equal(t, t2) {
        self
      } else {
        LocalAssum(na, t2)
      }
    }
    LocalDef(na, b, t) => {
      let b2 = f(b)
      let t2 = f(t)
      if physical_equal(b, b2) && physical_equal(t, t2) {
        self
      } else {
        LocalDef(na, b2, t2)
      }
    }
  }
}

///|
/// Context.Rel.t: most recent declaration first, like the OCaml list.
#derive(Eq, Debug)
pub(all) struct RelContext {
  decls : @list.List[RelDecl]
}

///|
pub let empty_rel_context : RelContext = { decls: @list.List([]), }

///|
pub fn RelContext::push(self : RelContext, d : RelDecl) -> RelContext {
  { decls: self.decls.prepend(d), }
}

///|
pub fn RelContext::length(self : RelContext) -> Int32 {
  self.decls.length()
}

///|
/// Most recent first.
pub fn RelContext::to_array(self : RelContext) -> Array[RelDecl] {
  self.decls.to_array()
}

///|
pub fn RelContext::of_oldest_first(a : Array[RelDecl]) -> RelContext {
  let mut l = @list.List([])
  for d in a {
    l = l.prepend(d)
  }
  { decls: l, }
}

///|
pub fn RelContext::oldest_first(self : RelContext) -> Array[RelDecl] {
  self.decls.to_array().rev()
}

///|
/// [c1.append(c2)]: c2 is pushed on top of c1 (c2 more recent).
pub fn RelContext::append(self : RelContext, c2 : RelContext) -> RelContext {
  { decls: c2.decls.concat(self.decls), }
}

///|
/// Context.Rel.nhyps: number of assumptions.
pub fn RelContext::nhyps(self : RelContext) -> Int32 {
  self.decls.fold(init=0, (n, d) => if d.is_local_assum() { n + 1 } else { n })
}

///|
/// Context.Rel.instance: [Rel n; ...; Rel 1] skipping let-ins, shifted by [n].
pub fn RelContext::instance(self : RelContext, n : Int32) -> Array[Constr] {
  let out : Array[Constr] = []
  let decls = self.to_array()
  for i, d in decls {
    if d.is_local_assum() {
      out.push(Rel(n + i + 1))
    }
  }
  out.rev()
}

///|
/// Term.it_mkProd_or_LetIn
pub fn it_mk_prod_or_letin(c : Constr, ctx : RelContext) -> Constr {
  ctx.decls.fold(init=c, (acc, d) => {
    match d {
      LocalAssum(na, t) => Prod(na, t, acc)
      LocalDef(na, b, t) => LetIn(na, b, t, acc)
    }
  })
}

///|
/// Term.it_mkLambda_or_LetIn
pub fn it_mk_lambda_or_letin(c : Constr, ctx : RelContext) -> Constr {
  ctx.decls.fold(init=c, (acc, d) => {
    match d {
      LocalAssum(na, t) => Lambda(na, t, acc)
      LocalDef(na, b, t) => LetIn(na, b, t, acc)
    }
  })
}

///|
/// Term.decompose_prod_n_decls: peel [n] declarations (including let-ins),
/// looking through casts.
pub fn decompose_prod_n_decls(n : Int32, c : Constr) -> (RelContext, Constr) {
  if n < 0 {
    abort(
      "Anomaly: decompose_prod_n_decls: integer parameter must be positive.",
    )
  }
  let mut ctx = empty_rel_context
  let mut c = c
  let mut n = n
  while n != 0 {
    match c {
      Prod(na, t, b) => {
        ctx = ctx.push(LocalAssum(na, t))
        c = b
        n -= 1
      }
      LetIn(na, b, t, k) => {
        ctx = ctx.push(LocalDef(na, b, t))
        c = k
        n -= 1
      }
      Cast(t, _, _) => c = t
      _ => abort("Anomaly: decompose_prod_n_decls: not enough declarations.")
    }
  }
  (ctx, c)
}

///|
/// Term.decompose_lambda_n_decls: peel [n] abstractions (including
/// let-ins), looking through casts.
pub fn decompose_lambda_n_decls(n : Int32, c : Constr) -> (RelContext, Constr) {
  if n < 0 {
    abort(
      "Anomaly: decompose_lambda_n_decls: integer parameter must be positive.",
    )
  }
  let mut ctx = empty_rel_context
  let mut c = c
  let mut n = n
  while n != 0 {
    match c {
      Lambda(na, t, b) => {
        ctx = ctx.push(LocalAssum(na, t))
        c = b
        n -= 1
      }
      LetIn(na, b, t, k) => {
        ctx = ctx.push(LocalDef(na, b, t))
        c = k
        n -= 1
      }
      Cast(t, _, _) => c = t
      _ => abort("Anomaly: decompose_lambda_n_decls: not enough declarations.")
    }
  }
  (ctx, c)
}

///|
/// Term.decompose_prod_decls: all products and let-ins.
pub fn decompose_prod_decls(c : Constr) -> (RelContext, Constr) {
  let mut ctx = empty_rel_context
  let mut c = c
  while true {
    match c {
      Prod(na, t, b) => {
        ctx = ctx.push(LocalAssum(na, t))
        c = b
      }
      LetIn(na, b, t, k) => {
        ctx = ctx.push(LocalDef(na, b, t))
        c = k
      }
      Cast(t, _, _) => c = t
      _ => break
    }
  }
  (ctx, c)
}

///|
/// Term.destArity
pub fn dest_arity(c : Constr) -> (RelContext, Sort)? {
  let (ctx, c) = decompose_prod_decls(c)
  match c {
    Sort(s) => Some((ctx, s))
    _ => None
  }
}

///|
pub fn mk_arity(ctx : RelContext, s : Sort) -> Constr {
  it_mk_prod_or_letin(Sort(s), ctx)
}

///|
/// Term.isArity
pub fn is_arity(c : Constr) -> Bool {
  dest_arity(c) is Some(_)
}

///|
/// Term.prod_applist: instantiate products with arguments.
pub fn prod_applist(t : Constr, args : Array[Constr]) -> Constr {
  let mut t = t
  let subst : Array[Constr] = []
  for a in args {
    match t {
      Prod(_, _, b) => {
        subst.insert(0, a)
        t = b
      }
      LetIn(_, _, _, _) => abort("prod_applist: letin")
      _ => abort("prod_applist")
    }
  }
  substl(subst, t)
}

///|
/// Term.prod_applist_decls: instantiate [n] declarations of [t] (let-ins
/// included) with [args] for the assumptions.
pub fn prod_applist_decls(
  n : Int32,
  t : Constr,
  args : Array[Constr],
) -> Constr {
  let mut t = t
  let subst : Array[Constr] = []
  let mut k = 0
  for _ in 0..<n {
    match t {
      Prod(_, _, b) => {
        subst.insert(0, args[k])
        k += 1
        t = b
      }
      LetIn(_, b, _, body) => {
        subst.insert(0, substl(subst, b))
        t = body
      }
      _ => abort("prod_applist_decls")
    }
  }
  substl(subst, t)
}

///|
/// Context.Named.Declaration.t
#derive(Eq, Debug)
pub(all) enum NamedDecl {
  NLocalAssum(String, Relevance, Constr)
  NLocalDef(String, Relevance, Constr, Constr)
}

///|
pub fn NamedDecl::id(self : NamedDecl) -> String {
  match self {
    NLocalAssum(id, _, _) | NLocalDef(id, _, _, _) => id
  }
}

///|
pub fn NamedDecl::relevance(self : NamedDecl) -> Relevance {
  match self {
    NLocalAssum(_, r, _) | NLocalDef(_, r, _, _) => r
  }
}

///|
pub fn NamedDecl::get_type(self : NamedDecl) -> Constr {
  match self {
    NLocalAssum(_, _, t) | NLocalDef(_, _, _, t) => t
  }
}

///|
pub fn NamedDecl::get_value(self : NamedDecl) -> Constr? {
  match self {
    NLocalAssum(_, _, _) => None
    NLocalDef(_, _, b, _) => Some(b)
  }
}

///|
pub fn NamedDecl::map(
  self : NamedDecl,
  f : (Constr) -> Constr raise?,
) -> NamedDecl raise? {
  match self {
    NLocalAssum(id, r, t) => {
      let t2 = f(t)
      if physical_equal(t, t2) {
        self
      } else {
        NLocalAssum(id, r, t2)
      }
    }
    NLocalDef(id, r, b, t) => {
      let b2 = f(b)
      let t2 = f(t)
      if physical_equal(b, b2) && physical_equal(t, t2) {
        self
      } else {
        NLocalDef(id, r, b2, t2)
      }
    }
  }
}

///|
/// Context.Named.t: most recent declaration first.
pub type NamedContext = @list.List[NamedDecl]
