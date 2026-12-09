// Port of interp/implicit_quantifiers.ml (part 2): [free_vars_of_constr_expr]
// and [implicit_application], which use
// [Constrexpr_ops.fold_constr_expr_with_binders].
//
// (They depend on [is_constructor], see constrexpr_ops.mbt.)
//
// Deviations:
// * [free_vars_of_constr_expr c ?bound l] is
//   [implicit_quantifiers_free_vars_of_constr_expr(c, l, bound?)] (the
//   Constrexpr_ops function of the same name keeps the OCaml name).
// * The [try ... with Not_found] of [implicit_application] catches
//   [@library.NotFound] (from [Nametab.locate]) and the [None] of
//   [iq_dest_class_app_expl]; other errors propagate.

///|
/// [free_vars_of_constr_expr c ?bound l] (Implicit_quantifiers): fragile,
/// should be used only for constructing a set of identifiers to avoid.
pub fn implicit_quantifiers_free_vars_of_constr_expr(
  c : ConstrExpr,
  l : @list.List[String],
  bound? : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty(),
) -> @list.List[String] raise {
  iq_free_vars_aux(bound, l, c)
}

///|
fn iq_free_vars_found(
  loc : @lib.Loc?,
  id : String,
  bdvars : @sorted_set.SortedSet[String],
  l : @list.List[String],
) -> @list.List[String] raise {
  if l.contains(id) {
    l
  } else if iq_is_freevar(bdvars, @library.Global::env(), id) {
    if iq_find_generalizable_ident(id) {
      l.prepend(id)
    } else {
      iq_ungeneralizable(loc, id)
    }
  } else {
    l
  }
}

///|
fn iq_free_vars_aux(
  bdvars : @sorted_set.SortedSet[String],
  l : @list.List[String],
  c : ConstrExpr,
) -> @list.List[String] raise {
  match c.v {
    CRef(qid, _) if @library.qualid_is_ident(qid) =>
      iq_free_vars_found(c.loc, @library.qualid_basename(qid), bdvars, l)
    _ => {
      let g : (String, @sorted_set.SortedSet[String]) -> @sorted_set.SortedSet[
          String,
        ] raise = (a, l) => l.insert(a)
      fold_constr_expr_with_binders(
        g,
        (bdvars, l, c) => iq_free_vars_aux(bdvars, l, c),
        bdvars,
        l,
        c,
      )
    }
  }
}

///|
/// [implicit_application env ty]
pub fn implicit_application(
  env : @sorted_set.SortedSet[String],
  ty : ConstrExpr,
) -> (ConstrExpr, @sorted_set.SortedSet[String]) raise {
  let is_class = match iq_dest_class_app_expl(ty) {
    None => None
    Some(clapp) => {
      let (qid, _, _) = clapp.v
      if @library.idset_mem_qualid(qid, env) {
        None
      } else {
        try {
          let gr = @library.Nametab::locate(qid)
          match @pretyping.class_info(@library.Global::env(), gr) {
            None => None
            Some(cl) => Some((cl, clapp))
          }
        } catch {
          @library.NotFound => None
          e => raise e
        }
      }
    }
  }
  match is_class {
    None => (ty, env)
    Some((c, { loc, v: (id, par, inst) })) => {
      let fvs = implicit_quantifiers_free_vars_of_constr_expr(
        ty,
        @list.List([]),
        bound=env,
      )
      let avoid = env.union(@sorted_set.SortedSet(fvs.to_array()))
      let (args, avoid) = iq_combine_params(
        @library.Global::env(),
        avoid,
        par,
        @list.List(c.cl_context.oldest_first()),
      )
      (@lib.CAst::make(loc?, CAppExpl((id, inst), args)), avoid)
    }
  }
}
