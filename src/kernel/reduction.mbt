// Port of kernel/reduction.ml: special-purpose reduction functions.

///|
fn whd_with(
  flags : Reds,
  evars : EvarHandler?,
  env : Env,
  t : Constr,
) -> Constr raise {
  let infos = match evars {
    Some(e) => create_clos_infos(evars=e, flags, env)
    None => create_clos_infos(flags, env)
  }
  whd_val(infos, create_tab(), inject(t))
}

///|
/// Reduction.whd_all: weak head normal form for all reductions.
pub fn Env::whd_all(
  self : Env,
  evars? : EvarHandler,
  t : Constr,
) -> Constr raise {
  match t {
    Sort(_)
    | Meta(_)
    | Ind(_, _)
    | Construct(_, _)
    | Prod(_, _, _)
    | Lambda(_, _, _)
    | Fix(_)
    | CoFix(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_, _, _, _) => t
    App(c, _) =>
      match c {
        Ind(_, _)
        | Construct(_, _)
        | Meta(_)
        | Int(_)
        | Float(_)
        | String(_)
        | Array(_, _, _, _) => t
        _ => whd_with(red_all, evars, self, t)
      }
    _ => whd_with(red_all, evars, self, t)
  }
}

///|
/// Reduction.whd_allnolet: like [whd_all] but without zeta at the head.
pub fn Env::whd_allnolet(
  self : Env,
  evars? : EvarHandler,
  t : Constr,
) -> Constr raise {
  match t {
    Sort(_)
    | Meta(_)
    | Ind(_, _)
    | Construct(_, _)
    | Prod(_, _, _)
    | Lambda(_, _, _)
    | Fix(_)
    | CoFix(_)
    | LetIn(_, _, _, _)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_, _, _, _) => t
    App(c, _) =>
      match c {
        Ind(_, _)
        | Construct(_, _)
        | Meta(_)
        | LetIn(_, _, _, _)
        | Int(_)
        | Float(_)
        | String(_)
        | Array(_, _, _, _) => t
        _ => whd_with(red_allnolet, evars, self, t)
      }
    _ => whd_with(red_allnolet, evars, self, t)
  }
}

///|
/// Reduction.beta_applist: application with on-the-fly beta reduction.
pub fn beta_appvect(c : Constr, v : Array[Constr]) -> Constr {
  let mut subst = @list.List([])
  let mut c = c
  let mut i = 0
  while i < v.length() {
    match c {
      Lambda(_, _, b) => {
        subst = subst.prepend(v[i])
        c = b
        i += 1
      }
      _ => break
    }
  }
  mk_app(substl(subst.to_array(), c), v[i:].to_owned())
}

///|
pub fn beta_app(c : Constr, a : Constr) -> Constr {
  beta_appvect(c, [a])
}

///|
/// Term.lambda_appvect_decls (Reduction.betazeta_appvect): apply [n]
/// lambdas/lets of [c] to [v].
pub fn betazeta_appvect(n : Int32, c : Constr, v : Array[Constr]) -> Constr {
  let mut subst : @list.List[Constr] = @list.List([])
  let mut t = c
  let mut n = n
  let mut i = 0
  while n > 0 {
    match t {
      Lambda(_, _, b) if i < v.length() => {
        subst = subst.prepend(v[i])
        i += 1
        t = b
      }
      LetIn(_, b, _, c) => {
        subst = subst.prepend(substl(subst.to_array(), b))
        t = c
      }
      _ =>
        if i >= v.length() {
          abort("Not enough arguments.")
        } else {
          abort("Not enough lambda/let's.")
        }
    }
    n -= 1
  }
  if i < v.length() {
    abort("Too many arguments.")
  }
  substl(subst.to_array(), t)
}

///|
/// Reduction.hnf_prod_app
pub fn Env::hnf_prod_app(
  self : Env,
  evars? : EvarHandler,
  t : Constr,
  n : Constr,
) -> Constr raise {
  match self.whd_all(evars?, t) {
    Prod(_, _, b) => subst1(n, b)
    _ => @lib.anomaly(@lib.str("Need a product."), label="hnf_prod_app")
  }
}

///|
pub fn Env::hnf_prod_applist(
  self : Env,
  evars? : EvarHandler,
  t : Constr,
  nl : Array[Constr],
) -> Constr raise {
  let mut t = t
  for n in nl {
    t = self.hnf_prod_app(evars?, t, n)
  }
  t
}

///|
/// Reduction.hnf_prod_applist_decls
pub fn Env::hnf_prod_applist_decls(
  self : Env,
  evars? : EvarHandler,
  n : Int32,
  c : Constr,
  l : Array[Constr],
) -> Constr raise {
  let mut subst : @list.List[Constr] = @list.List([])
  let mut t = c
  let mut n = n
  let mut i = 0
  while n > 0 {
    match self.whd_allnolet(evars?, t) {
      Prod(_, _, c) if i < l.length() => {
        subst = subst.prepend(l[i])
        i += 1
        t = c
      }
      LetIn(_, b, _, c) => {
        subst = subst.prepend(substl(subst.to_array(), b))
        t = c
      }
      _ =>
        if i >= l.length() {
          @lib.anomaly(@lib.str("Not enough arguments."))
        } else {
          @lib.anomaly(@lib.str("Not enough prod/let's."))
        }
    }
    n -= 1
  }
  if i < l.length() {
    @lib.anomaly(@lib.str("Too many arguments."))
  }
  substl(subst.to_array(), t)
}

///|
/// Reduction.whd_decompose_prod
pub fn Env::whd_decompose_prod(
  self : Env,
  evars? : EvarHandler,
  c : Constr,
) -> (RelContext, Constr) raise {
  let mut env = self
  let mut m = empty_rel_context
  let mut c = c
  while true {
    let t = env.whd_all(evars?, c)
    match t {
      Prod(n, a, c0) => {
        let d = LocalAssum(n, a)
        env = env.push_rel(d)
        m = m.push(d)
        c = c0
      }
      _ => return (m, t)
    }
  }
  abort("unreachable")
}

///|
/// Reduction.whd_decompose_lambda
pub fn Env::whd_decompose_lambda(
  self : Env,
  evars? : EvarHandler,
  c : Constr,
) -> (RelContext, Constr) raise {
  let mut env = self
  let mut m = empty_rel_context
  let mut c = c
  while true {
    let t = env.whd_all(evars?, c)
    match t {
      Lambda(n, a, c0) => {
        let d = LocalAssum(n, a)
        env = env.push_rel(d)
        m = m.push(d)
        c = c0
      }
      _ => return (m, t)
    }
  }
  abort("unreachable")
}

///|
/// Reduction.whd_decompose_prod_decls: preserves lets in the context.
pub fn Env::whd_decompose_prod_decls(
  self : Env,
  evars? : EvarHandler,
  ty : Constr,
) -> (RelContext, Constr) raise {
  let mut env = self
  let mut l = empty_rel_context
  let mut ty = ty
  while true {
    let rty = env.whd_allnolet(evars?, ty)
    match rty {
      Prod(x, t, c) => {
        let d = LocalAssum(x, t)
        env = env.push_rel(d)
        l = l.push(d)
        ty = c
      }
      LetIn(x, b, t, c) => {
        let d = LocalDef(x, b, t)
        env = env.push_rel(d)
        l = l.push(d)
        ty = c
      }
      _ => {
        let rty2 = env.whd_all(evars?, rty)
        if rty2 is (Prod(_, _, _) | LetIn(_, _, _, _)) {
          ty = rty2
        } else {
          return (l, rty)
        }
      }
    }
  }
  abort("unreachable")
}

///|
/// Reduction.whd_decompose_lambda_decls
pub fn Env::whd_decompose_lambda_decls(
  self : Env,
  evars? : EvarHandler,
  ty : Constr,
) -> (RelContext, Constr) raise {
  let mut env = self
  let mut l = empty_rel_context
  let mut ty = ty
  while true {
    let rty = env.whd_allnolet(evars?, ty)
    match rty {
      Lambda(x, t, c) => {
        let d = LocalAssum(x, t)
        env = env.push_rel(d)
        l = l.push(d)
        ty = c
      }
      LetIn(x, b, t, c) => {
        let d = LocalDef(x, b, t)
        env = env.push_rel(d)
        l = l.push(d)
        ty = c
      }
      _ => {
        let rty2 = env.whd_all(evars?, rty)
        if rty2 is (Lambda(_, _, _) | LetIn(_, _, _, _)) {
          ty = rty2
        } else {
          return (l, rty)
        }
      }
    }
  }
  abort("unreachable")
}

///|
/// Reduction.whd_decompose_lambda_n_assum
pub fn Env::whd_decompose_lambda_n_assum(
  self : Env,
  evars? : EvarHandler,
  n : Int32,
  c : Constr,
) -> (RelContext, Constr) raise {
  let mut env = self
  let mut l = empty_rel_context
  let mut c = c
  let mut n = n
  while n > 0 {
    let rc = env.whd_allnolet(evars?, c)
    match rc {
      Lambda(x, t, c2) => {
        let d = LocalAssum(x, t)
        env = env.push_rel(d)
        l = l.push(d)
        n -= 1
        c = c2
      }
      LetIn(x, b, t, c2) => {
        let d = LocalDef(x, b, t)
        env = env.push_rel(d)
        l = l.push(d)
        c = c2
      }
      _ => {
        let c2 = env.whd_all(evars?, c)
        if !(c2 is (Lambda(_, _, _) | LetIn(_, _, _, _))) {
          @lib.anomaly(
            @lib.str("whd_decompose_lambda_n_assum: not enough abstractions"),
          )
        }
        c = c2
      }
    }
  }
  (l, c)
}

///|
pub suberror NotArity

///|
/// Reduction.dest_arity: decompose an arity up to reduction.
pub fn Env::dest_arity(
  self : Env,
  evars? : EvarHandler,
  c : Constr,
) -> (RelContext, Sort) raise {
  let (l, c) = self.whd_decompose_prod_decls(evars?, c)
  match c {
    Sort(s) => (l, s)
    _ => raise NotArity
  }
}

///|
pub fn Env::is_arity(
  self : Env,
  evars? : EvarHandler,
  c : Constr,
) -> Bool raise {
  try {
    ignore(self.dest_arity(evars?, c))
    true
  } catch {
    NotArity => false
    e => raise e
  }
}

///|
/// Reduction.eta_expand
pub fn Env::eta_expand(
  self : Env,
  evars? : EvarHandler,
  t : Constr,
  ty : Constr,
) -> Constr raise {
  let (ctxt, _) = self.whd_decompose_prod(evars?, ty)
  let (ctxt2, t) = self.whd_decompose_lambda(evars?, t)
  let d = ctxt.nhyps() - ctxt2.nhyps()
  let eta_args = Array::makei(d, i => Constr::Rel(d - i))
  let t = mk_app(lift(d, t), eta_args)
  let t = it_mk_lambda_or_letin(t, ctxt.firstn(d))
  it_mk_lambda_or_letin(t, ctxt2)
}
