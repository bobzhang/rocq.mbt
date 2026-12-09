// Port of pretyping/find_subterm.ml: finding subterms, possibly up to some
// unification function, possibly at some given occurrences.
//
// Deviations:
// * [exception SubtermUnificationError] is the suberror
//   [SubtermUnificationErrorExn] (constructor [SubtermUnificationError]),
//   since the payload type keeps the OCaml name [SubtermUnificationError].
// * The engine traversal [map_constr_with_binders_left_to_right] takes a
//   non-raising function: errors raised while visiting a subterm are
//   stored and the remaining traversal is short-circuited (subterms are
//   returned unchanged, without calling the tst), then the error is
//   re-raised once the traversal returns. This is observationally the same
//   as the OCaml exception aborting the traversal: no tst, counter or
//   state update happens after the error.
// * [Option.get tst.last_found] on [None] is an [abort].
// * [make_eq_univs_test] only catches [UniversesDiffer] and
//   [UniverseInconsistency] (as in OCaml); other errors propagate.

///|
fn explain_incorrect_in_value_occurrence(id : String) -> @lib.Pp {
  @lib.str(id) + @lib.str(" has no value.")
}

///|
/// [proceed_with_occurrences f occs x]
pub fn[A] proceed_with_occurrences(
  f : (OccurrencesCount, A) -> (OccurrencesCount, A) raise,
  occs : Occurrences,
  x : A,
) -> A raise {
  match occs {
    NoOccurrences => x
    occs => {
      let (occs, x) = f(initialize_occurrence_counter(occs), x)
      check_used_occurrences(occs)
      x
    }
  }
}

///|
/// [map_named_declaration_with_hyploc f hyploc acc decl]
pub fn[A] map_named_declaration_with_hyploc(
  f : (Position, A, @kernel.Constr) -> (A, @kernel.Constr) raise,
  hyploc : HypLocationFlag,
  acc : A,
  decl : @kernel.NamedDecl,
) -> (A, @kernel.NamedDecl) raise {
  let f = (acc : A, typ : @kernel.Constr) => f(Some((decl.id(), hyploc)), acc, typ)
  match (decl, hyploc) {
    (NLocalAssum(id, _, _), InHypValueOnly) =>
      @lib.user_err(explain_incorrect_in_value_occurrence(id))
    (NLocalAssum(id, r, typ), _) => {
      let (acc, typ) = f(acc, typ)
      (acc, NLocalAssum(id, r, typ))
    }
    (NLocalDef(id, r, body, typ), InHypTypeOnly) => {
      let (acc, typ) = f(acc, typ)
      (acc, NLocalDef(id, r, body, typ))
    }
    (NLocalDef(id, r, body, typ), InHypValueOnly) => {
      let (acc, body) = f(acc, body)
      (acc, NLocalDef(id, r, body, typ))
    }
    (NLocalDef(id, r, body, typ), InHyp) => {
      let (acc, body) = f(acc, body)
      let (acc, typ) = f(acc, typ)
      (acc, NLocalDef(id, r, body, typ))
    }
  }
}

///|
/// [exception SubtermUnificationError of subterm_unification_error]
pub(all) suberror SubtermUnificationErrorExn {
  SubtermUnificationError(SubtermUnificationError)
}

///|
/// [testing_function]
pub(all) struct TestingFunction[A, B] {
  match_fun : (Int, A, @kernel.Constr) -> Result[B, Unit] raise
  merge_fun : (B, A) -> Result[A, Unit] raise
  mut testing_state : A
  mut last_found : PositionReporting?
}

///|
fn[A, B] last_found_get(tst : TestingFunction[A, B]) -> PositionReporting {
  match tst.last_found {
    Some(x) => x
    None => abort("Invalid_argument: option is None (Find_subterm.last_found)")
  }
}

///|
/// The environment of [replace_term_occ_gen_modulo]'s local functions.
priv struct ReplaceCtx[A, B] {
  env : @kernel.Env
  sigma : @engine.EvarMap
  like_first : Bool
  tst : TestingFunction[A, B]
  bywhat : () -> @kernel.Constr
  cl : Position
  count : Ref[OccurrencesCount]
  failed : Ref[Error?]
}

///|
fn[A, B] replace_substrec(
  ctx : ReplaceCtx[A, B],
  nk : (Bool, Int),
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let (nested, k) = nk
  let tst = ctx.tst
  let count = ctx.count
  let cl = ctx.cl
  if occurrences_done(count.val) {
    return t
  }
  match (tst.match_fun)(k, tst.testing_state, t) {
    Ok(subst) => {
      let (selected, count2) = update_occurrence_counter(count.val)
      count.val = count2
      if selected {
        let pos = current_occurrence(count.val)
        if nested {
          // in case it is nested but not later detected as unconvertible,
          // as when matching "id _" in "id (id 0)"
          let lastpos = last_found_get(tst)
          raise SubtermUnificationError((nested, ((cl, pos), t), lastpos))
        } else {
          match (tst.merge_fun)(subst, tst.testing_state) {
            Ok(state) => {
              tst.testing_state = state
              tst.last_found = Some(((cl, pos), t))
              // Check nested matching subterms
              if more_specific_occurrences(count.val) {
                ignore(replace_subst_below(ctx, (true, k), t))
              }
              @kernel.lift(k, (ctx.bywhat)())
            }
            Err(_) =>
              if ctx.like_first {
                replace_subst_below(ctx, (nested, k), t)
              } else {
                let lastpos = last_found_get(tst)
                raise SubtermUnificationError((nested, ((cl, pos), t), lastpos))
              }
          }
        }
      } else {
        replace_subst_below(ctx, (nested, k), t)
      }
    }
    Err(_) => replace_subst_below(ctx, (nested, k), t)
  }
}

///|
fn[A, B] replace_subst_below(
  ctx : ReplaceCtx[A, B],
  nk : (Bool, Int),
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let failed = ctx.failed
  let r = @engine.map_constr_with_binders_left_to_right(
    ctx.env,
    ctx.sigma,
    (_, nk) => (nk.0, nk.1 + 1),
    (nk, t) => if failed.val is Some(_) {
      t
    } else {
      replace_substrec(ctx, nk, t) catch {
        e => {
          failed.val = Some(e)
          t
        }
      }
    },
    nk,
    t,
  )
  match failed.val {
    Some(e) => raise e
    None => r
  }
}

///|
/// Find subterms using a testing function, but only at a list of
/// locations or excluding a list of locations.
fn[A, B] replace_term_occ_gen_modulo(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  like_first : Bool,
  tst : TestingFunction[A, B],
  bywhat : () -> @kernel.Constr,
  cl : Position,
  count : OccurrencesCount,
  t : @kernel.Constr,
) -> (OccurrencesCount, @kernel.Constr) raise {
  let ctx = {
    env,
    sigma,
    like_first,
    tst,
    bywhat,
    cl,
    count: Ref(count),
    failed: Ref(None),
  }
  let t2 = replace_substrec(ctx, (false, 0), t)
  (ctx.count.val, t2)
}

///|
/// [replace_term_occ_modulo env evd occs tst bywhat t]
pub fn[A, B] replace_term_occ_modulo(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  occs : OrLikeFirst[Occurrences],
  tst : TestingFunction[A, B],
  bywhat : () -> @kernel.Constr,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let (occs2, like_first) = match occs {
    AtOccs(occs) => (occs, false)
    LikeFirst => (AllOccurrences, true)
  }
  proceed_with_occurrences(
    (count, t) => replace_term_occ_gen_modulo(
      env, evd, like_first, tst, bywhat, None, count, t,
    ),
    occs2,
    t,
  )
}

///|
/// [replace_term_occ_decl_modulo env evd occs tst bywhat d]
pub fn[A, B] replace_term_occ_decl_modulo(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  occs : OrLikeFirst[(Occurrences, HypLocationFlag)],
  tst : TestingFunction[A, B],
  bywhat : () -> @kernel.Constr,
  d : @kernel.NamedDecl,
) -> @kernel.NamedDecl raise {
  let ((plocs, hyploc), like_first) = match occs {
    AtOccs(occs) => (occs, false)
    LikeFirst => ((AllOccurrences, InHyp), true)
  }
  proceed_with_occurrences(
    (count, d) => map_named_declaration_with_hyploc(
      (cl, count, t) => replace_term_occ_gen_modulo(
        env, evd, like_first, tst, bywhat, cl, count, t,
      ),
      hyploc,
      count,
      d,
    ),
    plocs,
    d,
  )
}

///|
/// [make_eq_univs_test env evd c]: finding an exact subterm (up to
/// universes).
pub fn make_eq_univs_test(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> TestingFunction[@engine.EvarMap, @engine.EvarMap] {
  {
    match_fun: (_, evd, c2) => match
      @engine.eq_constr_universes_proj(env, evd, c, c2) {
      None => Err(())
      Some(cst) =>
        Ok(evd.add_constraints(cst)) catch {
          @engine.UniversesDiffer => Err(())
          @kernel.UniverseInconsistency(_) => Err(())
          e => raise e
        }
    },
    merge_fun: (evd, _) => Ok(evd),
    testing_state: evd,
    last_found: None,
  }
}

///|
/// [subst_closed_term_occ env evd occs c t]
pub fn subst_closed_term_occ(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  occs : OrLikeFirst[Occurrences],
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> (@kernel.Constr, @engine.EvarMap) raise {
  let tst = make_eq_univs_test(env, evd, c)
  let bywhat = () => @engine.mk_rel(1)
  let t2 = replace_term_occ_modulo(env, evd, occs, tst, bywhat, t)
  (t2, tst.testing_state)
}

///|
/// [subst_closed_term_occ_decl env evd occs c d]
pub fn subst_closed_term_occ_decl(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  occs : OrLikeFirst[(Occurrences, HypLocationFlag)],
  c : @kernel.Constr,
  d : @kernel.NamedDecl,
) -> (@kernel.NamedDecl, @engine.EvarMap) raise {
  let tst = make_eq_univs_test(env, evd, c)
  let ((plocs, hyploc), like_first) = match occs {
    AtOccs(occs) => (occs, false)
    LikeFirst => ((AllOccurrences, InHyp), true)
  }
  let bywhat = () => @engine.mk_rel(1)
  let d2 = proceed_with_occurrences(
    (count, d) => map_named_declaration_with_hyploc(
      (_, count, t) => replace_term_occ_gen_modulo(
        env, evd, like_first, tst, bywhat, None, count, t,
      ),
      hyploc,
      count,
      d,
    ),
    plocs,
    d,
  )
  (d2, tst.testing_state)
}
