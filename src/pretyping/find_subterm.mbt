// Port of pretyping/find_subterm.ml: finding subterms, possibly up to some
// unification function, possibly at some given occurrences.
//
// Deviations:
// * [exception SubtermUnificationError] is the suberror
//   [SubtermUnificationErrorExn] (constructor [SubtermUnificationError]),
//   since the payload type keeps the OCaml name [SubtermUnificationError].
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
  let f = (acc : A, typ : @kernel.Constr) => {
    f(Some((decl.id(), hyploc)), acc, typ)
  }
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
  match_fun : (Int32, A, @kernel.Constr) -> Result[B, Unit] raise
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
  bywhat : () -> @kernel.Constr raise
  cl : Position
  count : Ref[OccurrencesCount]
}

///|
fn[A, B] replace_substrec_step(
  ctx : ReplaceCtx[A, B],
  nk : (Bool, Int32),
  t : @kernel.Constr,
) -> ReplaceStep raise {
  let (nested, k) = nk
  let tst = ctx.tst
  let count = ctx.count
  let cl = ctx.cl
  if occurrences_done(count.val) {
    return ReplaceDone(t)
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
              ReplaceDone(@kernel.lift(k, (ctx.bywhat)()))
            }
            Err(_) =>
              if ctx.like_first {
                ReplaceBelow((nested, k), t)
              } else {
                let lastpos = last_found_get(tst)
                raise SubtermUnificationError((nested, ((cl, pos), t), lastpos))
              }
          }
        }
      } else {
        ReplaceBelow((nested, k), t)
      }
    }
    Err(_) => ReplaceBelow((nested, k), t)
  }
}

///|
/// A step of [replace_substrec]: its result, or the subterms of a term to
/// go on with ([replace_subst_below]).
priv enum ReplaceStep {
  ReplaceDone(@kernel.Constr)
  ReplaceBelow((Bool, Int32), @kernel.Constr)
}

///|
/// Not as upstream, which recurses into every subterm: [replace_subst_below]
/// on an application (the case of applications of
/// [map_constr_with_binders_left_to_right]: the application without its
/// last argument, then the last argument) follows the last argument by a
/// loop, so that deep terms do not exhaust a small stack (a browser's); the
/// steps are the same, in the same order.
fn[A, B] replace_substrec(
  ctx : ReplaceCtx[A, B],
  nk : (Bool, Int32),
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  // the applications met, with the application without its last argument
  // and its replacement, and the last argument
  let spine : Array[
    (@kernel.Constr, @kernel.Constr, @kernel.Constr, @kernel.Constr),
  ] = []
  let leaf = for nk = nk, t = t {
    match replace_substrec_step(ctx, nk, t) {
      ReplaceDone(r) => break r
      ReplaceBelow(nk, t) =>
        match @engine.kind(ctx.sigma, t) {
          App(h, al) as c if al.length() > 0 => {
            let a = al[al.length() - 1]
            let app = @engine.mk_app_e(h, al[0:al.length() - 1].to_owned())
            let app2 = replace_substrec(ctx, nk, app)
            spine.push((c, app, app2, a))
            continue nk, a
          }
          _ => break replace_subst_below(ctx, nk, t)
        }
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (c, app, app2, a) = spine[i]
    r = if physical_equal(app2, app) && physical_equal(r, a) {
      c
    } else {
      @engine.mk_app_e(app2, [r])
    }
  }
  r
}

///|
fn[A, B] replace_subst_below(
  ctx : ReplaceCtx[A, B],
  nk : (Bool, Int32),
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let g : (@kernel.RelDecl, (Bool, Int32)) -> (Bool, Int32) raise = (_, nk) => {
    (nk.0, nk.1 + 1)
  }
  @engine.map_constr_with_binders_left_to_right(
    ctx.env,
    ctx.sigma,
    g,
    (nk, t) => replace_substrec(ctx, nk, t),
    nk,
    t,
  )
}

///|
/// Find subterms using a testing function, but only at a list of
/// locations or excluding a list of locations.
fn[A, B] replace_term_occ_gen_modulo(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  like_first : Bool,
  tst : TestingFunction[A, B],
  bywhat : () -> @kernel.Constr raise,
  cl : Position,
  count : OccurrencesCount,
  t : @kernel.Constr,
) -> (OccurrencesCount, @kernel.Constr) raise {
  let ctx = { env, sigma, like_first, tst, bywhat, cl, count: Ref(count), }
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
  bywhat : () -> @kernel.Constr raise,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let (occs2, like_first) = match occs {
    AtOccs(occs) => (occs, false)
    LikeFirst => (AllOccurrences, true)
  }
  proceed_with_occurrences(
    (count, t) => {
      replace_term_occ_gen_modulo(
        env,
        evd,
        like_first,
        tst,
        bywhat,
        None,
        count,
        t,
      )
    },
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
  bywhat : () -> @kernel.Constr raise,
  d : @kernel.NamedDecl,
) -> @kernel.NamedDecl raise {
  let ((plocs, hyploc), like_first) = match occs {
    AtOccs(occs) => (occs, false)
    LikeFirst => ((AllOccurrences, InHyp), true)
  }
  proceed_with_occurrences(
    (count, d) => {
      map_named_declaration_with_hyploc(
        (cl, count, t) => {
          replace_term_occ_gen_modulo(
            env, evd, like_first, tst, bywhat, cl, count, t,
          )
        },
        hyploc,
        count,
        d,
      )
    },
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
    match_fun: (_, evd, c2) => {
      match @engine.eq_constr_universes_proj(env, evd, c, c2) {
        None => Err(())
        Some(cst) =>
          Ok(evd.add_constraints(cst)) catch {
            @engine.UniversesDiffer => Err(())
            @kernel.UniverseInconsistency(_) => Err(())
            e => raise e
          }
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
  let bywhat : () -> @kernel.Constr raise = () => @engine.mk_rel(1)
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
  let bywhat : () -> @kernel.Constr raise = () => @engine.mk_rel(1)
  let d2 = proceed_with_occurrences(
    (count, d) => {
      map_named_declaration_with_hyploc(
        (_, count, t) => {
          replace_term_occ_gen_modulo(
            env,
            evd,
            like_first,
            tst,
            bywhat,
            None,
            count,
            t,
          )
        },
        hyploc,
        count,
        d,
      )
    },
    plocs,
    d,
  )
  (d2, tst.testing_state)
}
