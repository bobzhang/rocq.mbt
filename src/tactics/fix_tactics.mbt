// Port of tactics/fixTactics.ml: fixpoint and co-fixpoint tactics.
//
// Deviations:
// * [Inductiveops.find_inductive] / [find_coinductive] return options
//   ([Not_found] is [None]).
// * Lists of other (co)fixpoints are [@list.List]s of tuples.

///|
fn fixtac_mk_holes(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  match l {
    Empty => (sigma, @list.List([]))
    More(arg, tail=rem) => {
      let (sigma, arg) = @engine.new_evar(env, sigma, arg)
      let (sigma, rem) = fixtac_mk_holes(env, sigma, rem)
      (sigma, rem.prepend(arg))
    }
  }
}

///|
fn fixtac_check_mutind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  k : Int32,
  cl : @kernel.Constr,
) -> Unit raise {
  match @engine.kind(sigma, @engine.strip_outer_cast(sigma, cl)) {
    Prod(na, c1, b) =>
      if k == 1 {
        match @pretyping.find_inductive(env, sigma, c1) {
          Some(_) => ()
          None => fixpoint_on_non_inductive_type()
        }
      } else {
        fixtac_check_mutind(
          @engine.push_rel(LocalAssum(na, c1), env),
          sigma,
          k - 1,
          b,
        )
      }
    LetIn(na, c1, t, b) =>
      fixtac_check_mutind(
        @engine.push_rel(LocalDef(na, c1, t), env),
        sigma,
        k,
        b,
      )
    _ => not_enough_products()
  }
}

///|
/// [mutual_fix f idx fs] refines the goal using a mutual fixpoint.
/// - [f] and [idx] are the name and recursive argument index for the first
///   fixpoint. The type of [f] is simply the conclusion of the goal.
/// - [fs] contains the name, recursive argument index, and type of every
///   other fixpoint in the mutual block.
pub fn mutual_fix(
  f : String,
  n : Int32,
  others : @list.List[(String, Int32, @kernel.Constr)],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    fixtac_check_mutind(env, sigma, n, concl)
    let all = others.prepend((f, n, concl))
    let all = all.map(fnar => {
      let (f, n, ar) = fnar
      let r = @pretyping.relevance_of_type(env, sigma, ar)
      (f, r, n, ar)
    })
    let mut sign = env.named_context_val()
    for e in all {
      let (f, r, n, ar) = e
      fixtac_check_mutind(env, sigma, n, ar)
      if @engine.mem_named_context_val(f, sign) {
        intro_already_declared(f)
      }
      sign = sign.push(ProofVar, NLocalAssum(f, r, ar))
    }
    let nenv = env.reset_with_named_context(sign)
    @proofs.refine(typecheck=false, sigma => {
      let (sigma, evs) = fixtac_mk_holes(nenv, sigma, all.map(e => e.3))
      let ids = all.map(e => e.0)
      let rs = all.map(e => e.1)
      let ars = all.map(e => e.3)
      let rev_ids = ids.rev().to_array()
      let evs = evs.map(ev => @engine.Vars::subst_vars(sigma, rev_ids, ev))
      let indxs = all.map(e => e.2 - 1).to_array()
      let funnames = ids
        .zip(rs)
        .map(ir => {
          ({ name: Name(ir.0), relevance: ir.1, } : @kernel.BinderAnnot)
        })
        .to_array()
      let bodies = evs.to_array()
      let typarray = ars.to_array()
      let oterm = @engine.mk_fix({
        recindxs: indxs,
        index: 0,
        decl: { names: funnames, types: typarray, bodies, },
      })
      (sigma, oterm)
    })
  })
}

///|
/// [fix f idx] refines the goal using a fixpoint.
/// - [f] is the name of the variable which represents the fixpoint.
/// - [idx] is the index of the structurally recursive argument (starting at
///   1).
pub fn fix(id : String, n : Int32) -> @engine.Tactic[Unit] {
  mutual_fix(id, n, @list.List([]))
}

///|
fn fixtac_check_is_mutcoind(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : @kernel.Constr,
) -> Unit raise {
  let b = @pretyping.whd_all(env, sigma, cl)
  match @engine.kind(sigma, b) {
    Prod(na, c1, b) =>
      fixtac_check_is_mutcoind(
        @engine.push_rel(LocalAssum(na, c1), env),
        sigma,
        b,
      )
    _ =>
      match @pretyping.find_coinductive(env, sigma, b) {
        Some(_) => ()
        None => all_methods_in_coinductive_type()
      }
  }
}

///|
/// [mutual_cofix f fs] refines the goal using a mutual cofixpoint.
/// - [f] is the name of the first cofixpoint. The type of [f] is simply the
///   conclusion of the goal.
/// - [fs] contains the name and type of every other cofixpoint in the
///   mutual block.
pub fn mutual_cofix(
  f : String,
  others : @list.List[(String, @kernel.Constr)],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let concl = gl.concl()
    let all = others.prepend((f, concl))
    for e in all {
      fixtac_check_is_mutcoind(env, sigma, e.1)
    }
    let all = all.map(it => {
      let (id, t) = it
      (id, @pretyping.relevance_of_type(env, sigma, t), t)
    })
    let mut sign = env.named_context_val()
    for e in all {
      let (f, r, ar) = e
      if @engine.mem_named_context_val(f, sign) {
        already_used(f)
      }
      sign = sign.push(ProofVar, NLocalAssum(f, r, ar))
    }
    let nenv = env.reset_with_named_context(sign)
    @proofs.refine(typecheck=false, sigma => {
      let ids = all.map(e => e.0)
      let rs = all.map(e => e.1)
      let types = all.map(e => e.2)
      let (sigma, evs) = fixtac_mk_holes(nenv, sigma, types)
      let rev_ids = ids.rev().to_array()
      let evs = evs.map(ev => @engine.Vars::subst_vars(sigma, rev_ids, ev))
      // TODO relevance
      let funnames = ids
        .zip(rs)
        .map(ir => {
          ({ name: Name(ir.0), relevance: ir.1, } : @kernel.BinderAnnot)
        })
        .to_array()
      let typarray = types.to_array()
      let bodies = evs.to_array()
      let oterm = @engine.mk_cofix({
        index: 0,
        decl: { names: funnames, types: typarray, bodies, },
      })
      (sigma, oterm)
    })
  })
}

///|
/// [cofix f] refines the goal using a cofixpoint.
/// - [f] is the name of the variable which represents the cofixpoint.
pub fn cofix(id : String) -> @engine.Tactic[Unit] {
  mutual_cofix(id, @list.List([]))
}
