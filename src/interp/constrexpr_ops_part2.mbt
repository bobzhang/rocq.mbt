// Port of interp/constrexpr_ops.ml (part 2): the folds and maps with
// binders, which depend on [is_constructor].
//
// [is_constructor] is defined in constrexpr_ops.mbt (with smartlocate's
// [global_of_extended_global]).
//
// Deviations:
// * Callbacks are [raise?] (PORTING.md "Higher-order functions").
// * [fold_map_cases_pattern] keeps the OCaml behaviour of rebuilding
//   [CPatAlias] / [CPatDelimiters] with the original sub-pattern (the
//   mapped one is discarded, as in OCaml).
// * Where OCaml computes an environment by partial application
//   ([Option.fold_left (f env) acc o]), the environment is computed
//   eagerly even when the option is [None], as in OCaml (this matters for
//   effectful binder functions such as the one of [names_of_constr_expr]).

///|
/// [cases_pattern_fold_names g f eacc pt]: [eacc] is a pair [(e,acc)] where
/// [e] is updated at traversal of a variable by [g] and [acc] is the result
/// of map-folding constr subterms (i.e. basically subterms in Cast and
/// Notation) using [f]; by map-folding is meant that [f] updates both [e]
/// and [acc].
fn[E, A] cops_cases_pattern_fold_names(
  g : (String, E) -> E raise?,
  f : ((E, A), ConstrExpr) -> (E, A) raise?,
  eacc : (E, A),
  pt : CasesPatternExpr,
) -> (E, A) raise? {
  match pt.v {
    CPatRecord(l) =>
      l.fold(init=eacc, (eacc, x) => {
        cops_cases_pattern_fold_names(g, f, eacc, x.1)
      })
    CPatAlias(pat, { v: na, .. }) =>
      @engine.name_fold_right(
        (na, ea : (E, A)) => (g(na, ea.0), ea.1),
        na,
        cops_cases_pattern_fold_names(g, f, eacc, pat),
      )
    CPatOr(patl) =>
      patl.fold(init=eacc, (eacc, p) => {
        cops_cases_pattern_fold_names(g, f, eacc, p)
      })
    CPatCstr(_, patl1, patl2) => {
      let eacc = match patl1 {
        None => eacc
        Some(l) =>
          l.fold(init=eacc, (eacc, p) => {
            cops_cases_pattern_fold_names(g, f, eacc, p)
          })
      }
      patl2.fold(init=eacc, (eacc, p) => {
        cops_cases_pattern_fold_names(g, f, eacc, p)
      })
    }
    CPatNotation(_, _, subst, patl2) => {
      let eacc = subst
        .rev()
        .fold(init=eacc, (x, a) => {
          notation_arg_type_fold(
            f,
            (eacc, p) => cops_cases_pattern_fold_names(g, f, eacc, p),
            (eacc, _) => eacc,
            x,
            a,
          )
        })
      patl2.fold(init=eacc, (eacc, p) => {
        cops_cases_pattern_fold_names(g, f, eacc, p)
      })
    }
    CPatDelimiters(_, _, pat) => cops_cases_pattern_fold_names(g, f, eacc, pat)
    CPatAtom(Some(qid)) if @library.qualid_is_ident(qid) &&
      !is_constructor(@library.qualid_basename(qid)) => {
      let (e, acc) = eacc
      (g(@library.qualid_basename(qid), e), acc)
    }
    CPatPrim(_) | CPatAtom(_) => eacc
    CPatCast(p, t) => cops_cases_pattern_fold_names(g, f, f(eacc, t), p)
  }
}

///|
/// [ids_of_pattern_list]
fn cops_ids_of_pattern_list(
  p : @list.List[@list.List[CasesPatternExpr]],
) -> @sorted_set.SortedSet[String] {
  p.fold(init=(@sorted_set.SortedSet::empty(), ()), (eacc, l) => {
    l.fold(init=eacc, (eacc, pat) => {
      cops_cases_pattern_fold_names(
        (id, s : @sorted_set.SortedSet[String]) => s.insert(id),
        (eacc, _) => eacc,
        eacc,
        pat,
      )
    })
  }).0
}

///|
/// [ids_of_cases_tomatch]
fn cops_ids_of_cases_tomatch(
  tms : @list.List[CaseExpr],
) -> @sorted_set.SortedSet[String] {
  tms
  .rev()
  .fold(init=@sorted_set.SortedSet::empty(), (l, tm) => {
    let (_, ona, indnal) = tm
    let l = match ona {
      None => l
      Some(na) =>
        @engine.name_fold_right(
          (id, s : @sorted_set.SortedSet[String]) => s.insert(id),
          na.v,
          l,
        )
    }
    match indnal {
      None => l
      Some(t) =>
        cops_cases_pattern_fold_names(
          (id, s : @sorted_set.SortedSet[String]) => s.insert(id),
          (eacc, _) => eacc,
          (l, ()),
          t,
        ).0
    }
  })
}

///|
/// [fold_local_binder k g f e acc decl]: [e] collects data from binders
/// using [g]; [acc] accumulates over "constr" subterms using [f]; [k] is a
/// continuation, working on the updated [e].
fn[E, A] cops_fold_local_binder(
  k : (E, A) -> A raise?,
  g : (String, E) -> E raise?,
  f : (E, A, ConstrExpr) -> A raise?,
  e : E,
  acc : A,
  decl : LocalBinderExpr,
) -> A raise? {
  match decl {
    CLocalAssum(nal, _, _, t) => {
      let e2 = nal
        .rev()
        .fold(init=e, (e, na) => @engine.name_fold_right(g, na.v, e))
      k(e2, f(e, acc, t))
    }
    CLocalDef({ v: na, .. }, _, c, t) => {
      let e2 = @engine.name_fold_right(g, na, e)
      let acc1 = f(e, acc, c)
      let acc2 = match t {
        None => acc1
        Some(t) => f(e, acc1, t)
      }
      k(e2, acc2)
    }
    CLocalPattern(pat) => {
      let (e, acc) = cops_cases_pattern_fold_names(
        g,
        (ea : (E, A), t) => (ea.0, f(ea.0, ea.1, t)),
        (e, acc),
        pat,
      )
      k(e, acc)
    }
  }
}

///|
/// [fold_local_binders g f e acc b l]
fn[E, A] cops_fold_local_binders(
  g : (String, E) -> E raise?,
  f : (E, A, ConstrExpr) -> A raise?,
  e : E,
  acc : A,
  b : ConstrExpr,
  l : @list.List[LocalBinderExpr],
) -> A raise? {
  match l {
    More(decl, tail=l) =>
      cops_fold_local_binder(
        (e, acc) => cops_fold_local_binders(g, f, e, acc, b, l),
        g,
        f,
        e,
        acc,
        decl,
      )
    Empty => f(e, acc, b)
  }
}

///|
/// [fold_constr_expr_with_binders g f e acc c]: [e] collects data from
/// binders using [g]; [acc] accumulates over subterms using [f]. Used in
/// typeclasses.
pub fn[E, A] fold_constr_expr_with_binders(
  g : (String, E) -> E raise?,
  f : (E, A, ConstrExpr) -> A raise?,
  e : E,
  acc : A,
  c : ConstrExpr,
) -> A raise? {
  match c.v {
    CAppExpl(_, l) => l.fold(init=acc, (acc, x) => f(e, acc, x))
    CApp(t, l) => l.fold(init=f(e, acc, t), (acc, x) => f(e, acc, x.0))
    CProj(_, _, l, t) => f(e, l.fold(init=acc, (acc, x) => f(e, acc, x.0)), t)
    CProdN(l, b) | CLambdaN(l, b) => cops_fold_local_binders(g, f, e, acc, b, l)
    CLetIn(na, a, t, b) => {
      let acc1 = f(e, acc, a)
      let acc2 = match t {
        None => acc1
        Some(t) => f(e, acc1, t)
      }
      f(@engine.name_fold_right(g, na.v, e), acc2, b)
    }
    CCast(a, _, b) => f(e, f(e, acc, a), b)
    CNotation(_, _, subst) =>
      subst.fold(init=acc, (acc, x) => {
        notation_arg_type_fold(
          (acc, c) => f(e, acc, c),
          (acc, a) => {
            cops_cases_pattern_fold_names(
              g,
              (ea : (E, A), t) => (ea.0, f(ea.0, ea.1, t)),
              (e, acc),
              a,
            ).1
          },
          (acc, a) => {
            cops_fold_local_binders(
              g,
              f,
              e,
              acc,
              @lib.CAst::make(CHole(None)),
              a,
            )
          },
          acc,
          x,
        )
      })
    CGeneralization(_, c) => f(e, acc, c)
    CDelimiters(_, _, a) => f(e, acc, a)
    CRecord(def, l) => {
      let acc = match def {
        None => acc
        Some(d) => f(e, acc, d)
      }
      l.fold(init=acc, (acc, x) => f(e, acc, x.1))
    }
    CCases(_, rtnpo, al, bl) => {
      let ids = cops_ids_of_cases_tomatch(al)
      let e_rtn = ids.fold(init=e, (e, id) => g(id, e))
      let acc = match rtnpo {
        None => acc
        Some(r) => f(e_rtn, acc, r)
      }
      let acc = al.fold(init=acc, (acc, x) => f(e, acc, x.0))
      bl
      .rev()
      .fold(init=acc, (acc, br) => {
        let (patl, rhs) = br.v
        let (e, acc) = patl.fold(init=(e, acc), (eacc, l) => {
          l.fold(init=eacc, (eacc, p) => {
            cops_cases_pattern_fold_names(
              g,
              (ea : (E, A), t) => (ea.0, f(ea.0, ea.1, t)),
              eacc,
              p,
            )
          })
        })
        f(e, acc, rhs)
      })
    }
    CLetTuple(nal, (ona, _), b, c) => {
      let e2 = nal
        .rev()
        .fold(init=e, (e, na) => @engine.name_fold_right(g, na.v, e))
      let e3 = match ona {
        None => e2
        Some(na) => @engine.name_fold_right(g, na.v, e2)
      }
      f(e3, f(e, acc, b), c)
    }
    CIf(c, (ona, po), b1, b2) => {
      let acc = f(e, f(e, f(e, acc, b1), b2), c)
      let e2 = match ona {
        None => e
        Some(na) => @engine.name_fold_right(g, na.v, e)
      }
      match po {
        None => acc
        Some(p) => f(e2, acc, p)
      }
    }
    CFix(_, l) => {
      let e2 = l.rev().fold(init=e, (e, fx) => g(fx.0.v, e))
      l
      .rev()
      .fold(init=acc, (acc, fx) => {
        let (_, _, _, lb, t, c) = fx
        cops_fold_local_binders(
          g,
          f,
          e2,
          cops_fold_local_binders(g, f, e, acc, t, lb),
          c,
          lb,
        )
      })
    }
    CCoFix(_, _) => {
      @lib.Feedback::msg_warning(
        @lib.strbrk("Capture check in multiple binders not done"),
      )
      acc
    }
    CArray(_, t, def, ty) => {
      let mut acc = acc
      for x in t {
        acc = f(e, acc, x)
      }
      f(e, f(e, acc, def), ty)
    }
    CHole(_)
    | CGenarg(_)
    | CGenargGlob(_)
    | CEvar(_)
    | CPatVar(_)
    | CSort(_)
    | CPrim(_)
    | CRef(_) => acc
  }
}

///|
/// [free_vars_of_constr_expr_gen bdvars ids c]
fn cops_free_vars_of_constr_expr_gen(
  bdvars : @list.List[String],
  ids : @sorted_set.SortedSet[String],
  c : ConstrExpr,
) -> @sorted_set.SortedSet[String] {
  match c.v {
    CRef(qid, _) if @library.qualid_is_ident(qid) => {
      let id = @library.qualid_basename(qid)
      if bdvars.contains(id) {
        ids
      } else {
        ids.insert(id)
      }
    }
    _ =>
      fold_constr_expr_with_binders(
        (a, ids : @list.List[String]) => ids.prepend(a),
        (bdvars, ids, c) => cops_free_vars_of_constr_expr_gen(bdvars, ids, c),
        bdvars,
        ids,
        c,
      )
  }
}

///|
/// [free_vars_of_constr_expr] (Constrexpr_ops). See also
/// [implicit_quantifiers_free_vars_of_constr_expr].
pub fn free_vars_of_constr_expr(
  c : ConstrExpr,
) -> @sorted_set.SortedSet[String] {
  cops_free_vars_of_constr_expr_gen(
    @list.List([]),
    @sorted_set.SortedSet::empty(),
    c,
  )
}

///|
/// [free_vars_of_cases_pattern_expr]
pub fn free_vars_of_cases_pattern_expr(
  c : CasesPatternExpr,
) -> @sorted_set.SortedSet[String] {
  cops_cases_pattern_fold_names(
    (a, ids : @list.List[String]) => ids.prepend(a),
    (bi : (@list.List[String], @sorted_set.SortedSet[String]), t) => {
      (bi.0, cops_free_vars_of_constr_expr_gen(bi.0, bi.1, t))
    },
    (@list.List([]), @sorted_set.SortedSet::empty()),
    c,
  ).1
}

///|
/// [free_vars_of_local_binders]
pub fn free_vars_of_local_binders(
  bl : @list.List[LocalBinderExpr],
) -> @sorted_set.SortedSet[String] {
  cops_fold_local_binders(
    (a, ids : @list.List[String]) => ids.prepend(a),
    (bdvars, ids, c) => cops_free_vars_of_constr_expr_gen(bdvars, ids, c),
    @list.List([]),
    @sorted_set.SortedSet::empty(),
    @lib.CAst::make(CHole(None)),
    bl,
  )
}

///|
/// [names_of_constr_expr]: all (non-qualified) names treating binders as
/// names.
pub fn names_of_constr_expr(c : ConstrExpr) -> @sorted_set.SortedSet[String] {
  let vars : Ref[@sorted_set.SortedSet[String]] = Ref(
    @sorted_set.SortedSet::empty(),
  )
  fn aux(_u : Unit, _v : Unit, c : ConstrExpr) -> Unit {
    match c.v {
      CRef(qid, _) if @library.qualid_is_ident(qid) => {
        let id = @library.qualid_basename(qid)
        vars.val = vars.val.insert(id)
      }
      _ =>
        fold_constr_expr_with_binders(
          (a, _) => vars.val = vars.val.insert(a),
          (u, v, c) => aux(u, v, c),
          (),
          (),
          c,
        )
    }
  }

  aux((), (), c)
  vars.val
}

///|
/// [occur_var_constr_expr]
pub fn occur_var_constr_expr(id : String, c : ConstrExpr) -> Bool {
  free_vars_of_constr_expr(c).contains(id)
}

///|
/// [fold_map_cases_pattern g f e p]: applies [f] on a cases pattern, where
/// [f] depends on an "environment" [e] which is updated by [g] at each
/// traversal of a binder.
fn[E] cops_fold_map_cases_pattern(
  g : (String, E) -> E raise?,
  f : (E, ConstrExpr) -> ConstrExpr raise?,
  e : E,
  p : CasesPatternExpr,
) -> (E, CasesPatternExpr) raise? {
  let loc = p.loc
  match p.v {
    CPatRecord(l) => {
      let (e, l) = cops_list_fold_left_map(
        (e, x : (@library.Qualid, CasesPatternExpr)) => {
          let (e, cp) = cops_fold_map_cases_pattern(g, f, e, x.1)
          (e, (x.0, cp))
        },
        e,
        l,
      )
      (e, @lib.CAst::make(loc?, CPatRecord(l)))
    }
    CPatAlias(pat, { v: na, .. } as lna) => {
      // OCaml rebuilds the alias with the original [pat].
      let (e, _) = cops_fold_map_cases_pattern(g, f, e, pat)
      let e = @engine.name_fold_right(g, na, e)
      (e, @lib.CAst::make(loc?, CPatAlias(pat, lna)))
    }
    CPatOr(patl) => {
      let (e, patl) = cops_list_fold_left_map(
        (e, p) => cops_fold_map_cases_pattern(g, f, e, p),
        e,
        patl,
      )
      (e, @lib.CAst::make(loc?, CPatOr(patl)))
    }
    CPatCstr(c, patl1, patl2) => {
      let (e, patl1) = match patl1 {
        None => (e, None)
        Some(l) => {
          let (e, l) = cops_list_fold_left_map(
            (e, p) => cops_fold_map_cases_pattern(g, f, e, p),
            e,
            l,
          )
          (e, Some(l))
        }
      }
      let (e, patl2) = cops_list_fold_left_map(
        (e, p) => cops_fold_map_cases_pattern(g, f, e, p),
        e,
        patl2,
      )
      (e, @lib.CAst::make(loc?, CPatCstr(c, patl1, patl2)))
    }
    CPatNotation(sc, ntn, subst, patl2) => {
      let (e, subst) = cops_list_fold_left_map(
        (e, x) => {
          notation_arg_type_fold_map(
            (e, c) => (e, f(e, c)),
            (e, p) => cops_fold_map_cases_pattern(g, f, e, p),
            (_, _) => {
              abort(
                "Anomaly: fold_map_cases_pattern: binders in pattern notation (assert false)",
              )
            },
            e,
            x,
          )
        },
        e,
        subst,
      )
      let (e, patl2) = cops_list_fold_left_map(
        (e, p) => cops_fold_map_cases_pattern(g, f, e, p),
        e,
        patl2,
      )
      (e, @lib.CAst::make(loc?, CPatNotation(sc, ntn, subst, patl2)))
    }
    CPatDelimiters(depth, d, pat) => {
      // OCaml rebuilds the node with the original [pat].
      let (e, _) = cops_fold_map_cases_pattern(g, f, e, pat)
      (e, @lib.CAst::make(loc?, CPatDelimiters(depth, d, pat)))
    }
    CPatAtom(Some(qid)) if @library.qualid_is_ident(qid) &&
      !is_constructor(@library.qualid_basename(qid)) =>
      (g(@library.qualid_basename(qid), e), p)
    CPatPrim(_) | CPatAtom(_) => (e, p)
    CPatCast(pat, t) => {
      let (e, pat) = cops_fold_map_cases_pattern(g, f, e, pat)
      let t = f(e, t)
      (e, @lib.CAst::make(loc?, CPatCast(pat, t)))
    }
  }
}

///|
/// [fold_map_local_binder g f e b]: applies [f] on a local binder, where
/// [f] depends on an "environment" [e] which is updated by [g] at each
/// traversal of a binder.
fn[E] cops_fold_map_local_binder(
  g : (String, E) -> E raise?,
  f : (E, ConstrExpr) -> ConstrExpr raise?,
  e : E,
  b : LocalBinderExpr,
) -> (E, LocalBinderExpr) raise? {
  match b {
    // TODO (OCaml): avoid variable capture in [t] by some [na] in
    // [List.tl nal]
    CLocalAssum(nal, r, k, ty) =>
      (cops_map_binder(g, e, nal), CLocalAssum(nal, r, k, f(e, ty)))
    CLocalDef({ v: na, .. } as cna, r, c, ty) => {
      let ty = match ty {
        None => None
        Some(t) => Some(f(e, t))
      }
      (@engine.name_fold_right(g, na, e), CLocalDef(cna, r, f(e, c), ty))
    }
    CLocalPattern(pat) => {
      let (e, pat) = cops_fold_map_cases_pattern(g, f, e, pat)
      (e, CLocalPattern(pat))
    }
  }
}

///|
/// [fold_map_local_binders g f e bl]
fn[E] cops_fold_map_local_binders(
  g : (String, E) -> E raise?,
  f : (E, ConstrExpr) -> ConstrExpr raise?,
  e : E,
  bl : @list.List[LocalBinderExpr],
) -> (E, @list.List[LocalBinderExpr]) raise? {
  // TODO (OCaml): avoid variable capture in [t] by some [na] in
  // [List.tl nal]
  cops_list_fold_left_map(
    (e, b) => cops_fold_map_local_binder(g, f, e, b),
    e,
    bl,
  )
}

///|
/// [map_constr_expr_with_binders g f e c]: applies [f] on a constr_expr,
/// where [f] depends on an "environment" [e] which is updated by [g] at
/// each traversal of a binder. Used in correctness and interface; absence
/// of var capture not guaranteed in pattern-matching clauses and in
/// binders of the form [x,y:T(x)].
pub fn[E] map_constr_expr_with_binders(
  g : (String, E) -> E raise?,
  f : (E, ConstrExpr) -> ConstrExpr raise?,
  e : E,
  c : ConstrExpr,
) -> ConstrExpr raise? {
  c.map(v => {
    match v {
      CAppExpl(r, l) => CAppExpl(r, l.map(x => f(e, x)))
      CApp(a, l) => CApp(f(e, a), l.map(x => (f(e, x.0), x.1)))
      CProj(expl, p, l, a) =>
        CProj(expl, p, l.map(x => (f(e, x.0), x.1)), f(e, a))
      CProdN(bl, b) => {
        let (e, bl) = cops_fold_map_local_binders(g, f, e, bl)
        CProdN(bl, f(e, b))
      }
      CLambdaN(bl, b) => {
        let (e, bl) = cops_fold_map_local_binders(g, f, e, bl)
        CLambdaN(bl, f(e, b))
      }
      CLetIn(na, a, t, b) => {
        let t = match t {
          None => None
          Some(t) => Some(f(e, t))
        }
        CLetIn(na, f(e, a), t, f(@engine.name_fold_right(g, na.v, e), b))
      }
      CCast(a, k, c) => CCast(f(e, a), k, f(e, c))
      CNotation(inscope, n, subst) =>
        // This is an approximation because we don't know what binds what
        CNotation(
          inscope,
          n,
          subst.map(x => {
            notation_arg_type_map(
              c => f(e, c),
              a => cops_fold_map_cases_pattern(g, f, e, a).1,
              a => cops_fold_map_local_binders(g, f, e, a).1,
              x,
            )
          }),
        )
      CGeneralization(b, c) => CGeneralization(b, f(e, c))
      CDelimiters(depth, s, a) => CDelimiters(depth, s, f(e, a))
      CRecord(def, l) => {
        let def = match def {
          None => None
          Some(d) => Some(f(e, d))
        }
        CRecord(def, l.map(x => (x.0, f(e, x.1))))
      }
      CCases(sty, rtnpo, a, bl) => {
        let bl = bl.map(br => {
          let (patl, rhs) = br.v
          let ids = cops_ids_of_pattern_list(patl)
          @lib.CAst::make(
            loc?=br.loc,
            (patl, f(ids.fold(init=e, (e, id) => g(id, e)), rhs)),
          )
        })
        let ids = cops_ids_of_cases_tomatch(a)
        let e_rtn = ids.fold(init=e, (e, id) => g(id, e))
        let po = match rtnpo {
          None => None
          Some(r) => Some(f(e_rtn, r))
        }
        CCases(sty, po, a.map(x => (f(e, x.0), x.1, x.2)), bl)
      }
      CLetTuple(nal, (ona, po), b, c) => {
        let e2 = nal
          .rev()
          .fold(init=e, (e, na) => @engine.name_fold_right(g, na.v, e))
        let e3 = match ona {
          None => e
          Some(na) => @engine.name_fold_right(g, na.v, e)
        }
        let po = match po {
          None => None
          Some(p) => Some(f(e3, p))
        }
        CLetTuple(nal, (ona, po), f(e, b), f(e2, c))
      }
      CIf(c, (ona, po), b1, b2) => {
        let e2 = match ona {
          None => e
          Some(na) => @engine.name_fold_right(g, na.v, e)
        }
        let po = match po {
          None => None
          Some(p) => Some(f(e2, p))
        }
        CIf(f(e, c), (ona, po), f(e, b1), f(e, b2))
      }
      CFix(id, dl) =>
        CFix(
          id,
          dl.map(fx => {
            let (id, r, n, bl, t, d) = fx
            let (e2, bl2) = cops_fold_map_local_binders(g, f, e, bl)
            let t2 = f(e2, t)
            // Note: fix names should be inserted before the arguments...
            let e3 = dl.fold(init=e2, (e, fx) => g(fx.0.v, e))
            let d2 = f(e3, d)
            (id, r, n, bl2, t2, d2)
          }),
        )
      CCoFix(id, dl) =>
        CCoFix(
          id,
          dl.map(fx => {
            let (id, r, bl, t, d) = fx
            let (e2, bl2) = cops_fold_map_local_binders(g, f, e, bl)
            let t2 = f(e2, t)
            let e3 = dl.fold(init=e2, (e, fx) => g(fx.0.v, e))
            let d2 = f(e3, d)
            (id, r, bl2, t2, d2)
          }),
        )
      CArray(u, t, def, ty) => {
        let t2 = []
        for x in t {
          t2.push(f(e, x))
        }
        CArray(u, t2, f(e, def), f(e, ty))
      }
      CHole(_)
      | CGenarg(_)
      | CGenargGlob(_)
      | CEvar(_)
      | CPatVar(_)
      | CSort(_)
      | CPrim(_)
      | CRef(_) as x => x
    }
  })
}

///|
/// [replace_vars_constr_expr l r]: used in constrintern.
pub fn replace_vars_constr_expr(
  l : @sorted_map.SortedMap[String, String],
  r : ConstrExpr,
) -> ConstrExpr {
  match r {
    { loc, v: CRef(qid, us), } if @library.qualid_is_ident(qid) => {
      let id = @library.qualid_basename(qid)
      match l.get(id) {
        Some(id2) =>
          @lib.CAst::make(loc?, CRef(@library.qualid_of_ident(loc?, id2), us))
        None => r
      }
    }
    cn =>
      map_constr_expr_with_binders(
        (id, l : @sorted_map.SortedMap[String, String]) => l.remove(id),
        (l, c) => replace_vars_constr_expr(l, c),
        l,
        cn,
      )
  }
}
