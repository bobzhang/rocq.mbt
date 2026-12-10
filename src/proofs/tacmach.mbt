// Port of proofs/tacmach.ml: operations for handling terms under a local
// typing context (the [pf_*] accessors on [Proofview.Goal.t]).
//
// Deviations:
// - [pf_last_hyp] on a goal without hypotheses ([List.hd] raising
//   [Failure "hd"], an uncaught exception in OCaml) aborts.
// - [pr_gls] propagates the [@library.NotFound] of the evar-map printer.

///|
/// Tacmach.project
pub fn project(gl : @engine.Goal) -> @engine.EvarMap {
  @engine.Goal::sigma(gl)
}

///|
/// Tacmach.pf_apply
pub fn[A] pf_apply(
  f : (@kernel.Env, @engine.EvarMap) -> A raise?,
  gl : @engine.Goal,
) -> A raise? {
  f(@engine.Goal::env(gl), project(gl))
}

///|
/// Tacmach.pf_env
pub fn pf_env(gl : @engine.Goal) -> @kernel.Env {
  @engine.Goal::env(gl)
}

///|
/// Tacmach.pf_concl
pub fn pf_concl(gl : @engine.Goal) -> @kernel.Constr {
  @engine.Goal::concl(gl)
}

///|
/// Tacmach.pf_type_of: type-checks the term entirely and computes its type
/// and the implied universe constraints.
pub fn pf_type_of(
  gl : @engine.Goal,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  @pretyping.type_of(pf_env(gl), project(gl), t)
}

///|
/// Tacmach.pf_conv_x
pub fn pf_conv_x(
  gl : @engine.Goal,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool {
  @pretyping.is_conv(pf_env(gl), project(gl), t1, t2)
}

///|
/// Tacmach.pf_ids_of_hyps: the identifiers of the hypotheses only.
pub fn pf_ids_of_hyps(gl : @engine.Goal) -> @list.List[String] {
  let hyps = @engine.Goal::hyps(gl)
  @engine.ids_of_named_context(hyps)
}

///|
/// Tacmach.pf_ids_set_of_hyps
pub fn pf_ids_set_of_hyps(gl : @engine.Goal) -> @sorted_set.SortedSet[String] {
  let env = @engine.Goal::env(gl)
  env.named_context_val().ids()
}

///|
/// Tacmach.pf_get_new_id
pub fn pf_get_new_id(id : String, gl : @engine.Goal) -> String {
  let ids = pf_ids_set_of_hyps(gl)
  @engine.next_ident_away(id, ids)
}

///|
/// Tacmach.pf_get_hyp
pub fn pf_get_hyp(
  id : String,
  gl : @engine.Goal,
) -> @kernel.NamedDecl raise RefinerError {
  let hyps = @engine.Goal::env(gl)
  let sigma = project(gl)
  match @engine.lookup_named(id, hyps) {
    Some(d) => d
    None => raise RefinerError(hyps, sigma, NoSuchHyp(id))
  }
}

///|
/// Tacmach.pf_get_hyp_typ
pub fn pf_get_hyp_typ(
  id : String,
  gl : @engine.Goal,
) -> @kernel.Constr raise RefinerError {
  pf_get_hyp(id, gl).get_type()
}

///|
/// Tacmach.pf_hyps_types
pub fn pf_hyps_types(gl : @engine.Goal) -> @list.List[(String, @kernel.Constr)] {
  let env = @engine.Goal::env(gl)
  let sign = @engine.named_context(env)
  sign.map(d => (d.id(), d.get_type()))
}

///|
/// Tacmach.pf_last_hyp
pub fn pf_last_hyp(gl : @engine.Goal) -> @kernel.NamedDecl {
  match @engine.Goal::hyps(gl) {
    More(d, ..) => d
    Empty => abort("Tacmach.pf_last_hyp: no hypothesis (List.hd)")
  }
}

///|
/// Tacmach.pf_nf_concl: the conclusion, evar-normalised.
pub fn pf_nf_concl(gl : @engine.Goal) -> @kernel.Constr {
  let concl = @engine.Goal::concl(gl)
  let sigma = project(gl)
  @pretyping.nf_evar(sigma, concl)
}

///|
fn pf_whd_all(gl : @engine.Goal, t : @kernel.Constr) -> @kernel.Constr raise {
  @pretyping.whd_all(pf_env(gl), project(gl), t)
}

///|
/// Tacmach.pf_get_type_of: no type inference, expects an already
/// well-typed term.
pub fn pf_get_type_of(
  gl : @engine.Goal,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.get_type_of(pf_env(gl), project(gl), t)
}

///|
/// Tacmach.pf_hnf_constr
pub fn pf_hnf_constr(
  gl : @engine.Goal,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.hnf_constr(pf_env(gl), project(gl), t)
}

///|
/// Tacmach.pf_hnf_type_of
pub fn pf_hnf_type_of(
  gl : @engine.Goal,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  pf_whd_all(gl, pf_get_type_of(gl, t))
}

///|
/// Tacmach.pf_compute
pub fn pf_compute(gl : @engine.Goal, t : @kernel.Constr) -> @kernel.Constr raise {
  @pretyping.compute(pf_env(gl), project(gl), t)
}

///|
/// Tacmach.pf_whd_compute
pub fn pf_whd_compute(
  gl : @engine.Goal,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.whd_compute(pf_env(gl), project(gl), t)
}

///|
/// Tacmach.pf_nf_evar
pub fn pf_nf_evar(gl : @engine.Goal, t : @kernel.Constr) -> @kernel.Constr {
  @pretyping.nf_evar(project(gl), t)
}

///|
/// Tacmach.pr_gls
pub fn pr_gls(gl : @engine.Goal) -> @lib.Pp raise {
  let sigma = project(gl)
  let env = pf_env(gl)
  let concl = @engine.Goal::concl(gl)
  let penv = @engine.Internal::print_named_context(env, sigma)
  let pc = @engine.Internal::print_constr_env(env, sigma, concl)
  let g = @lib.str("  ") +
    @lib.hv(
      0,
      penv +
      @lib.fnl() +
      @lib.str("============================") +
      @lib.fnl() +
      @lib.str(" ") +
      pc,
    ) +
    @lib.fnl()
  @lib.hov(0, @engine.pr_evar_map(Some(2), env, sigma) + @lib.fnl() + g)
}
