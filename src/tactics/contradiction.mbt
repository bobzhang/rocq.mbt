// Port of tactics/contradiction.ml: the [absurd] and [contradiction]
// tactics.
//
// Deviations:
// * The internal [Proofview.tclZERO Not_found] of [filter_hyp] /
//   [contradiction_term] is [tcl_zero(@library.NotFound)], and the handlers
//   catch [@library.NotFound] exactly where OCaml catches [Not_found].
//   [Exninfo] is dropped.
// * [mk_absurd_proof], [filter_hyp], [contradiction_context],
//   [is_negation_of] and [contradiction_term] carry the prefix [contra_].
// * [destInd] failing (impossible: the head was recognised as an
//   inductive) aborts.

///|
fn contra_mk_absurd_proof(
  env : @kernel.Env,
  r : @kernel.Relevance,
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] raise {
  @engine.tcl_bind(pf_constr_of_global(@library.lib_ref("core.not.type")), rocq_not => {
    @proofs.refine(typecheck=true, sigma => {
      let (sigma, negev) = @engine.new_evar(
        env,
        sigma,
        @kernel.mk_app(rocq_not, [t]),
      )
      let (sigma, ev) = @engine.new_evar(relevance=r, env, sigma, t)
      (sigma, @kernel.mk_app(negev, [ev]))
    })
  })
}

///|
/// [absurd c]: proves the goal from [~c] and [c].
pub fn absurd(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let j = @pretyping.get_judgment_of(env, sigma, c)
    let (sigma, j) = @pretyping.inh_coerce_to_sort(env, sigma, j)
    let t = @pretyping.nf_betaiota(env, sigma, j.utj_val)
    let r = @engine.ESorts::relevance_of_sort(j.utj_type)
    @engine.tcl_then(
      @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), exfalso()),
      contra_mk_absurd_proof(env, r, t),
    )
  })
}

// Contradiction

///|
/// [f] does not assume its argument to be [nf_evar]-ed.
fn contra_filter_hyp(
  f : (@kernel.Constr) -> Bool raise,
  tac : (String) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  fn seek(l : @list.List[@kernel.NamedDecl]) -> @engine.Tactic[Unit] raise {
    match l {
      Empty => @engine.tcl_zero(@library.NotFound)
      More(d, tail=rest) =>
        if f(d.get_type()) {
          tac(d.id())
        } else {
          seek(rest)
        }
    }
  }

  @engine.Goal::enter(gl => {
    let hyps = gl.hyps()
    seek(hyps)
  })
}

///|
fn contra_seek_neg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.NamedDecl],
) -> @engine.Tactic[Unit] raise {
  match l {
    Empty => tcl_zeromsg(@lib.str("No such contradiction"))
    More(d, tail=rest) => {
      let id = d.id()
      let typ = @engine.nf_evar(sigma, d.get_type())
      let typ = @pretyping.whd_all(env, sigma, typ)
      if is_empty_type(env, sigma, typ) {
        simplest_elim(@engine.mk_var(id))
      } else {
        match @engine.kind(sigma, typ) {
          Prod(_, t, u) if is_empty_type(env, sigma, u) => {
            let is_unit_or_eq = match_with_unit_or_eq_type(env, sigma, t)
            tcl_orelse(
              match is_unit_or_eq {
                Some(_) => {
                  let (hd, args) = @engine.decompose_app_list(sigma, t)
                  let (ind, u) = @engine.dest_ind(sigma, hd) catch {
                    _ => abort("Contradiction: destInd")
                  }
                  let nparams = @pretyping.inductive_nparams(env, ind)
                  if args.length() < nparams {
                    raise Failure("firstn")
                  }
                  let params = args.take(nparams)
                  let p = @engine.applist(
                    @engine.mk_construct_ui(ind, u, 1),
                    params,
                  )
                  // Checking on the fly that it type-checks
                  simplest_elim(@kernel.mk_app(@engine.mk_var(id), [p]))
                }
                None => tcl_zeromsg(@lib.str("Not a negated unit type."))
              },
              @engine.tcl_orelse(
                @engine.Goal::enter(gl => {
                  let sigma = gl.sigma()
                  let env = gl.env()
                  contra_filter_hyp(
                    typ => @pretyping.is_conv_leq(env, sigma, typ, t),
                    id2 => {
                      simplest_elim(
                        @kernel.mk_app(@engine.mk_var(id), [@engine.mk_var(id2)]),
                      )
                    },
                  )
                }),
                e => {
                  match e {
                    @library.NotFound => contra_seek_neg(env, sigma, rest)
                    e => @engine.tcl_zero(e)
                  }
                },
              ),
            )
          }
          _ => contra_seek_neg(env, sigma, rest)
        }
      }
    }
  }
}

///|
fn contra_contradiction_context() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let hyps = gl.hyps()
    contra_seek_neg(env, sigma, hyps)
  })
}

///|
fn contra_is_negation_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  t : @kernel.Constr,
) -> Bool raise {
  match @engine.kind(sigma, @pretyping.whd_all(env, sigma, t)) {
    Prod(_, t, u) =>
      is_empty_type(env, sigma, u) && @pretyping.is_conv_leq(env, sigma, typ, t)
    _ => false
  }
}

///|
fn contra_contradiction_term(
  cl : @proofs.WithBindings[@kernel.Constr],
) -> @engine.Tactic[Unit] {
  let (c, lbind) = cl
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let typ = @pretyping.get_type_of(env, sigma, c)
    let (_, ccl) = @pretyping.whd_decompose_prod(env, sigma, typ)
    if is_empty_type(env, sigma, ccl) {
      tcl_then(elim(false, None, cl, None), tcl_try(assumption()))
    } else {
      @engine.tcl_orelse(
        if lbind is NoBindings {
          contra_filter_hyp(c => contra_is_negation_of(env, sigma, typ, c), id => {
            simplest_elim(@kernel.mk_app(@engine.mk_var(id), [c]))
          })
        } else {
          @engine.tcl_zero(@library.NotFound)
        },
        e => {
          match e {
            @library.NotFound => tcl_zeromsg(@lib.str("Not a contradiction."))
            e => @engine.tcl_zero(e)
          }
        },
      )
    }
  })
}

///|
/// [contradiction None] looks for a contradiction in the context (after
/// [intros]); [contradiction (Some c)] uses [c], of an empty type or the
/// negation of a hypothesis.
pub fn contradiction(
  c : @proofs.WithBindings[@kernel.Constr]?,
) -> @engine.Tactic[Unit] {
  match c {
    None => tcl_then(intros(), contra_contradiction_context())
    Some(c) => contra_contradiction_term(c)
  }
}
