// Port of kernel/relevanceops.ml: relevance of terms, read off the typing
// information stored in the environment.

///|
pub fn relevance_of_rel(env : Env, n : Int32) -> Relevance raise @clib.NotFound {
  env.lookup_rel(n).relevance()
}

///|
pub fn relevance_of_var(
  env : Env,
  x : String,
) -> Relevance raise @clib.NotFound {
  match env.lookup_named(x) {
    Some(d) => d.relevance()
    None => raise @clib.NotFound
  }
}

///|
pub fn relevance_of_constant(
  env : Env,
  c : Constant,
  u : Instance,
) -> Relevance {
  subst_instance_relevance(u, env.lookup_constant(c).const_relevance)
}

///|
/// The relevance of a constructor is the one of its inductive type.
pub fn relevance_of_constructor(
  env : Env,
  c : Constructor,
  u : Instance,
) -> Relevance {
  let mib = env.lookup_mind(c.ind.mind)
  subst_instance_relevance(u, mib.mind_packets[c.ind.idx].mind_relevance)
}

///|
pub fn relevance_of_projection_repr(
  env : Env,
  p : ProjRepr,
  u : Instance,
) -> Relevance {
  let mib = env.lookup_mind(p.ind.mind)
  match mib.mind_packets[p.ind.idx].mind_record {
    NotRecord | FakeRecord => abort("relevance_of_projection: not a projection")
    PrimRecord(relevances~, ..) =>
      subst_instance_relevance(u, relevances[p.arg])
  }
}

///|
pub fn relevance_of_projection(
  env : Env,
  p : Projection,
  u : Instance,
) -> Relevance {
  relevance_of_projection_repr(env, p.repr, u)
}

///|
/// Relevanceops.relevance_of_term_extra: [extra] holds the relevances of the
/// [lft] innermost binders crossed so far.
fn relevance_of_term_extra(
  env : Env,
  extra : @clib.Range[Relevance],
  lft : Int32,
  c : Constr,
) -> Relevance raise @clib.NotFound {
  match c {
    Rel(n) =>
      if n <= lft {
        extra.get(n - 1)
      } else {
        relevance_of_rel(env, n - lft)
      }
    Var(x) => relevance_of_var(env, x)
    // types are always relevant
    Sort(_) | Ind(_, _) | Prod(_, _, _) => Relevant
    Cast(c, _, _) => relevance_of_term_extra(env, extra, lft, c)
    Lambda(na, _, bdy) | LetIn(na, _, _, bdy) =>
      relevance_of_term_extra(
        env,
        @clib.Range::cons(na.relevance, extra),
        lft + 1,
        bdy,
      )
    App(c, _) => relevance_of_term_extra(env, extra, lft, c)
    Const(c, u) => relevance_of_constant(env, c, u)
    Construct(c, u) => relevance_of_constructor(env, c, u)
    Case(_, _, _, p, _, _, _) => p.relevance
    Fix(f) => f.decl.names[f.index].relevance
    CoFix(f) => f.decl.names[f.index].relevance
    Proj(_, r, _) => r
    Int(_) | Float(_) | String(_) | Array(_, _, _, _) => Relevant
    // let's assume metas and evars are relevant for now
    Meta(_) | Evar(_, _) => Relevant
  }
}

///|
pub fn relevance_of_term(
  env : Env,
  c : Constr,
) -> Relevance raise @clib.NotFound {
  relevance_of_term_extra(env, @clib.Range::empty(), 0, c)
}
