// Port of plugins/funind/indfun.ml (+ indfun.mli): the tactic
// [functional induction].
//
// Deviations:
// - [Int.Set.exists] on the free relations is a loop over the sorted set;
//   [List.fold_left_i ... 1 false] is a loop with an index starting at 1
//   (the [||] short-circuits as upstream: no [free_rels] after the first
//   recursive branch).
// - [Proofview.Goal.enter_one] is [@engine.Goal::enter_one]; the tuple
//   returned to the second phase is a private struct-less 4-tuple.
// - [destVar]'s [DestKO] is caught as upstream ([@kernel.DestKO]);
//   [List.fold_right Id.Set.add] builds the same sets (order irrelevant).
// - [List.make n None @ [pat]] with [n < 0] cannot happen: the length is
//   checked to be positive just before. [List.map2] on lists of the same
//   length.

///|
/// [is_rec_info sigma scheme_info]
fn indfun_is_rec_info(
  sigma : @engine.EvarMap,
  scheme_info : @tactics.ElimScheme,
) -> Bool {
  let test_branche = (min : Int32, acc : Bool, decl : @kernel.RelDecl) => {
    acc ||
    ({
      let new_branche = @kernel.it_mk_prod_or_letin(
        @engine.mk_prop,
        @engine.decompose_prod_decls_e(sigma, decl.get_type()).0,
      )
      let free_rels_in_br = @engine.free_rels(sigma, new_branche)
      let max = min + scheme_info.npredicates
      free_rels_in_br.iter().any(i => i >= min && i < max)
    })
  }
  let mut acc = false
  let mut i = 1
  for decl in scheme_info.branches.decls.rev() {
    acc = test_branche(i, acc, decl)
    i = i + 1
  }
  acc
}

///|
/// [choose_dest_or_ind scheme_info args]
fn indfun_choose_dest_or_ind(
  scheme_info : @tactics.ElimScheme,
  args : (
    @list.List[
      (
        (
          Bool?,
          @tactics.CoreDestructionArg[
            (@kernel.Env, @engine.EvarMap) -> (
              @engine.EvarMap,
              (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
            ) raise,
          ],
        ),
        (@lib.CAst[@engine.IntroPatternNamingExpr]?, @proofs.OrAndIntroPattern?),
        @pretyping.ClauseExpr[String]?,
      ),
    ],
    (@kernel.Constr, @proofs.Bindings[@kernel.Constr])?,
  ),
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
    @tactics.induction_destruct(
      indfun_is_rec_info(sigma, scheme_info),
      false,
      args,
    )
  })
}

///|
/// [fun env sigma -> (sigma, (c, Tactypes.NoBindings))]
fn indfun_elim_on(
  c : @kernel.Constr,
) -> (@kernel.Env, @engine.EvarMap) -> (
  @engine.EvarMap,
  (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) raise {
  (_env, sigma) => (sigma, (c, @proofs.Bindings::NoBindings))
}

///|
/// [functional_induction with_clean c princl pat]
pub fn functional_induction(
  with_clean : Bool,
  c : @kernel.Constr,
  princl : (@kernel.Constr, @proofs.Bindings[@kernel.Constr])?,
  pat : @proofs.OrAndIntroPattern?,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(
    @engine.Goal::enter_one(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let concl = gl.concl()
      let (f, args) = @engine.decompose_app_list(sigma, c)
      match princl {
        None =>
          // No principle is given let's find the good one
          match @engine.kind(sigma, f) {
            Const(c2, _u) => {
              let princ_option = {
                let finfo = match find_function_infos(c2) {
                  // we first try to find out a graph on f
                  Some(finfo) => finfo
                  None =>
                    @lib.user_err(
                      @lib.str("Cannot find induction information on ") +
                      @engine.pr_global_env(env, ConstRef(c2)),
                    )
                }
                match @pretyping.get_sort_quality_or_set_of(env, sigma, concl) {
                  Qual(QConstant(QSProp)) => finfo.sprop_lemma
                  Qual(QConstant(QProp)) => finfo.prop_lemma
                  QSet => finfo.rec_lemma
                  Qual(QConstant(QType)) | Qual(QVar(_)) => finfo.rect_lemma
                  Qual(QGlobal(_)) =>
                    @lib.user_err(@lib.str("Cannot handle global sort."))
                }
              }
              let (sigma, princ) = match princ_option {
                // then we get the principle
                Some(princ) => sigma.fresh_global(env, ConstRef(princ))
                None => {
                  // If there is not default lemma defined then, we cross
                  // our finger and try to find a lemma named f_ind (or
                  // f_rec, f_rect)
                  let princ_name = @tactics.make_elimination_ident(
                    c2.get_label(),
                    @pretyping.get_sort_quality_or_set_of(env, sigma, concl),
                  )
                  let princ_ref = match
                    @interp.locate_reference(
                      @library.qualid_of_ident(princ_name),
                    ) {
                    Some(r) => r
                    None =>
                      @lib.user_err(
                        @lib.str("Cannot find induction principle for ") +
                        @engine.pr_global_env(env, ConstRef(c2)),
                      )
                  }
                  sigma.fresh_global(env, princ_ref)
                }
              }
              let princt = @pretyping.get_type_of(env, sigma, princ)
              @engine.tcl_then(
                @engine.PvUnsafe::tcl_evars(sigma),
                @engine.tcl_unit(
                  (princ, @proofs.Bindings::NoBindings, princt, args),
                ),
              )
            }
            _ =>
              @lib.user_err(
                @lib.str("functional induction must be used with a function"),
              )
          }
        Some((princ, binding)) => {
          let (sigma, princt) = @pretyping.type_of(env, sigma, princ)
          @engine.tcl_then(
            @engine.PvUnsafe::tcl_evars(sigma),
            @engine.tcl_unit((princ, binding, princt, args)),
          )
        }
      }
    }),
    pba => {
      let (princ, bindings, princ_type, args) = pba
      @engine.Goal::enter(gl => {
        let sigma = gl.sigma()
        let princ_infos = @tactics.compute_elim_sig(sigma, princ_type)
        let args_as_induction_constr = {
          let c_list = if princ_infos.farg_in_concl {
            @list.List([c])
          } else {
            @list.List([])
          }
          if args.length() + c_list.length() == 0 {
            @lib.user_err(
              @lib.str("Cannot recognize a valid functional scheme"),
            )
          }
          let encoded_pat_as_patlist = @list.List(
            Array::make(args.length() + c_list.length() - 1, None),
          ).concat(@list.List([pat]))
          args
          .concat(c_list)
          .zip(encoded_pat_as_patlist)
          .map(cp => {
            let (c, pat) = cp
            (
              (
                None,
                @tactics.CoreDestructionArg::ElimOnConstr(indfun_elim_on(c)),
              ),
              (None, pat),
              None,
            )
          })
        }
        let args_as_induction_constr : @list.List[
          (
            (
              Bool?,
              @tactics.CoreDestructionArg[
                (@kernel.Env, @engine.EvarMap) -> (
                  @engine.EvarMap,
                  (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
                ) raise,
              ],
            ),
            (
              @lib.CAst[@engine.IntroPatternNamingExpr]?,
              @proofs.OrAndIntroPattern?,
            ),
            @pretyping.ClauseExpr[String]?,
          ),
        ] = args_as_induction_constr
        let princ2 = Some((princ, bindings))
        let princ_vars = args
          .rev()
          .fold(init=@sorted_set.SortedSet::empty(), (acc, a) => {
            acc.insert(@engine.dest_var(sigma, a)) catch {
              @kernel.DestKO => acc
            }
          })
        let old_idl = @proofs.pf_ids_of_hyps(gl)
          .rev()
          .fold(init=@sorted_set.SortedSet::empty(), (acc, id) => acc.insert(id))
        let old_idl = old_idl.difference(princ_vars)
        let subst_and_reduce : (@engine.Goal) -> @engine.Tactic[Unit] raise = gl => {
          if with_clean {
            let idl = @proofs.pf_ids_of_hyps(gl).filter(id => {
              !old_idl.contains(id)
            })
            let flag : @tactics.GlobRedFlag[@pretyping.EvaluableRef] = {
              ..@tactics.all_flags(),
              r_delta: false,
            }
            @tactics.tcl_then(
              @tactics.tcl_map(
                id => {
                  @tactics.tcl_try(
                    @tactics.subst_gen(do_rewrite_dependent(), @list.List([id])),
                  )
                },
                idl,
              ),
              @tactics.reduce(Cbv(flag), @pretyping.all_hyps_and_concl()),
            )
          } else {
            @tactics.tcl_idtac()
          }
        }
        @tactics.tcl_then(
          indfun_choose_dest_or_ind(
            princ_infos,
            (args_as_induction_constr, princ2),
          ),
          @engine.Goal::enter(subst_and_reduce),
        )
      })
    },
  )
}
