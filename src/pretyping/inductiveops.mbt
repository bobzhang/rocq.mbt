// Port of pretyping/inductiveops.ml: partial — completed in stage 2.
//
// Only the functions needed by the stage-1 files (glob_ops, retyping,
// structures) are ported here: [inductive_nparams], [inductive_nrealdecls],
// [e_type_of_inductive], [e_type_of_constructor], the [inductive_family] /
// [inductive_type] types, [find_mrectype(_vect)], [find_rectype],
// [type_of_projection_constant], [type_of_projection_knowing_arg], and
// [EConstr.check_hyps_inclusion] (an engine function absent from
// src/engine).
//
// Deviations: [Not_found] (find_* functions) and [Invalid_argument]
// ([type_of_projection_knowing_arg]) are expressed with options;
// [whd_all] is the Reductionops partial port.

///|
/// [inductive_nparams]: number of parameters (without local definitions).
pub fn inductive_nparams(env : @kernel.Env, ind : @kernel.Inductive) -> Int {
  let (mib, _) = @kernel.lookup_mind_specif(env, ind)
  mib.mind_nparams
}

///|
/// [inductive_nrealdecls]: number of real arguments (with local
/// definitions).
pub fn inductive_nrealdecls(env : @kernel.Env, ind : @kernel.Inductive) -> Int {
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  mip.mind_nrealdecls
}

///|
/// [EConstr.check_hyps_inclusion env c sign]
pub fn check_hyps_inclusion(
  env : @kernel.Env,
  c : @kernel.GlobRef,
  sign : @list.List[@kernel.NamedDecl],
) -> Unit raise @kernel.TypeError {
  for d in sign {
    let id = d.id()
    let ok = match env.var_status(id) {
      SecVar => true
      ProofVar => false
    }
    if !ok {
      @kernel.error_reference_variables(env, id, c)
    }
  }
}

///|
/// [e_type_of_inductive env sigma (ind, u)]
pub fn e_type_of_inductive(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  u : @kernel.Instance,
) -> @kernel.Constr raise @kernel.TypeError {
  let (mib, _) as specif = @kernel.lookup_mind_specif(env, ind)
  check_hyps_inclusion(env, IndRef(ind), mib.mind_hyps)
  let t = @kernel.type_of_inductive(specif, u)
  rename_type(env, t, IndRef(ind))
}

///|
/// [e_type_of_constructor env sigma (cstr, u)]
pub fn e_type_of_constructor(
  env : @kernel.Env,
  _sigma : @engine.EvarMap,
  cstr : @kernel.Constructor,
  u : @kernel.Instance,
) -> @kernel.Constr raise @kernel.TypeError {
  let (mib, _) as specif = @kernel.lookup_mind_specif(env, cstr.ind)
  check_hyps_inclusion(env, ConstructRef(cstr), mib.mind_hyps)
  let t = @kernel.type_of_constructor(cstr, u, specif)
  rename_type(env, t, ConstructRef(cstr))
}

///|
/// [inductive_family]
pub type InductiveFamily = (
  (@kernel.Inductive, @kernel.Instance),
  @list.List[@kernel.Constr],
)

///|
/// [inductive_type]
#derive(Debug)
pub(all) enum InductiveType {
  IndType(InductiveFamily, @list.List[@kernel.Constr])
}

///|
/// [make_ind_family]
pub fn make_ind_family(
  mis : (@kernel.Inductive, @kernel.Instance),
  params : @list.List[@kernel.Constr],
) -> InductiveFamily {
  (mis, params)
}

///|
/// [dest_ind_family]
pub fn dest_ind_family(indf : InductiveFamily) -> InductiveFamily {
  indf
}

///|
/// [make_ind_type]
pub fn make_ind_type(
  indf : InductiveFamily,
  realargs : @list.List[@kernel.Constr],
) -> InductiveType {
  IndType(indf, realargs)
}

///|
/// [dest_ind_type]
pub fn dest_ind_type(
  t : InductiveType,
) -> (InductiveFamily, @list.List[@kernel.Constr]) {
  let IndType(indf, realargs) = t
  (indf, realargs)
}

///|
/// [find_mrectype_vect env sigma c]: [None] stands for [Not_found].
pub fn find_mrectype_vect(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), Array[@kernel.Constr])? {
  let (t, l) = @engine.decompose_app_e(sigma, whd_all(env, sigma, c))
  match @engine.kind(sigma, t) {
    Ind(ind, u) => Some(((ind, u), l))
    _ => None
  }
}

///|
/// [find_mrectype env sigma c]: [None] stands for [Not_found].
pub fn find_mrectype(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])? {
  find_mrectype_vect(env, sigma, c).map(p => (p.0, @list.List(p.1)))
}

///|
/// [find_rectype env sigma c]: [None] stands for [Not_found].
pub fn find_rectype(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> InductiveType? {
  let (t, l) = @engine.decompose_app_list(sigma, whd_all(env, sigma, c))
  match @engine.kind(sigma, t) {
    Ind(ind, u) => {
      let (mib, _) = @kernel.lookup_mind_specif(env, ind)
      if mib.mind_nparams > l.length() {
        return None
      }
      let par = l.take(mib.mind_nparams)
      let rargs = l.drop(mib.mind_nparams)
      Some(IndType(((ind, u), par), rargs))
    }
    _ => None
  }
}

///|
/// [type_of_projection_constant env (p, u)]
pub fn type_of_projection_constant(
  env : @kernel.Env,
  p : @kernel.Projection,
  u : @kernel.Instance,
) -> @kernel.Constr {
  let (_, pty) = env.lookup_projection(p)
  @kernel.subst_instance_constr(u, pty)
}

///|
/// [type_of_projection_knowing_arg env sigma p c ty]: [None] stands for
/// OCaml's [Invalid_argument "type_of_projection_knowing_arg_type: not an
/// inductive type"].
pub fn type_of_projection_knowing_arg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Projection,
  c : @kernel.Constr,
  ty : @kernel.Constr,
) -> @kernel.Constr? {
  guard find_rectype(env, sigma, ty) is Some(IndType(pars, _)) else {
    return None
  }
  let ((_, u), pars) = dest_ind_family(pars)
  let subst = [c] + pars.rev().to_array()
  Some(@kernel.substl(subst, type_of_projection_constant(env, p, u)))
}
