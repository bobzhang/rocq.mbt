// Port of interp/constrextern.ml (part 2): the main [extern] recursion from
// glob_constr to constr_expr, the public entry points (from glob_constr,
// constr, closed glob terms, patterns, rel contexts, sorts) and
// [glob_of_pat].
//
// Deviations: see constrextern.mbt. In addition:
// * The mutually recursive [extern], [extern_typ], [sub_extern],
//   [factorize_prod], [factorize_lambda], [extern_local_binder],
//   [extern_eqn], [extern_notations], [extern_notation],
//   [extern_notation_substitution(_arg)] and [extern_applied_proj] are
//   top-level [cext_*] functions; the partial applications of OCaml
//   ([extern_typ depth scopes] as a function of [eenv] and the term) are
//   written with all their arguments.
// * The private [glob_of_pat] is generic in the avoid set ([G]) and in the
//   extra leaves of the pattern ([I]); OCaml's [of_extra] returns a
//   [glob_constr_r].

// ---------------------------------------------------------------------------
// Max printing depth

///|
/// [depth]: max printing depth is handled by a combination of this and
/// Format's max box depth. Strictly speaking we will print an ellipsis for
/// everything which has bigger extern depth and everything which has bigger
/// Pp box depth than the limit, but in practice extern depth is always
/// smaller than box depth. As such extern depth acts as an optimization to
/// avoid work on subterms which will anyway be ellipsis'd out.
priv enum CextDepth {
  CextUnlimited
  CextUntil(Int32, Int32) // current, max
}

///|
/// [max_depth]
let cext_max_depth : Ref[Int32?] = Ref(None)

///|
/// [set_max_depth d]
pub fn set_max_depth(d : Int32?) -> Unit {
  cext_max_depth.val = d
}

///|
/// [init_depth flags]
fn cext_init_depth(flags : @pretyping.ExternFlags) -> CextDepth {
  match flags.depth {
    None => CextUnlimited
    Some(max) => CextUntil(0, max)
  }
}

///|
/// [succ_depth d]
fn cext_succ_depth(d : CextDepth) -> CextDepth? {
  match d {
    CextUnlimited => Some(CextUnlimited)
    CextUntil(current, max) => {
      let current = current + 1
      if current == max {
        None
      } else {
        Some(CextUntil(current, max))
      }
    }
  }
}

///|
/// [ellipsis]
fn cext_ellipsis() -> ConstrExprR {
  CRef(@library.qualid_of_ident("..."), None)
}

///|
/// [extern_args extern env args]
fn cext_extern_args(
  depth : CextDepth,
  eenv : ExternEnv,
  args : @list.List[(@pretyping.GlobConstr, CextAllScopes)],
) -> @list.List[CextLazy] {
  args.map(x => {
    let (arg, argscopes) = x
    CextLazy::make(() => cext_extern(depth, true, argscopes, eenv, arg))
  })
}

// ---------------------------------------------------------------------------
// The main recursion

///|
/// [extern depth0 inctx scopes eenv r]
fn cext_extern(
  depth0 : CextDepth,
  inctx : Bool,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  r : @pretyping.GlobConstr,
) -> ConstrExpr raise {
  let flags = eenv.flags
  guard cext_succ_depth(depth0) is Some(depth) else {
    return cext_cmk(r.loc, cext_ellipsis())
  }
  match cext_remove_one_coercion(flags, inctx, cext_flatten_application(r)) {
    Some((nargs, inctx, r_)) =>
      return cext_extern_notations(depth, inctx, scopes, eenv, Some(nargs), r) catch {
        NoMatch => cext_extern(depth0, inctx, scopes, eenv, r_)
        e => raise e
      }
    None => ()
  }
  let r_ = match r.get() {
    GInt(_) if @library.has_ref("num.int63.wrap_int") => {
      let wrap = @library.lib_ref("num.int63.wrap_int") catch {
        _ => abort("Constrextern: num.int63.wrap_int")
      }
      cext_gmk(None, GApp(cext_gmk(None, GRef(wrap, None)), @list.List([r])))
    }
    GFloat(_) if @library.has_ref("num.float.wrap_float") => {
      let wrap = @library.lib_ref("num.float.wrap_float") catch {
        _ => abort("Constrextern: num.float.wrap_float")
      }
      cext_gmk(None, GApp(cext_gmk(None, GRef(wrap, None)), @list.List([r])))
    }
    _ => r
  }
  cext_extern_notations(depth, inctx, scopes, eenv, None, r_) catch {
    NoMatch => cext_extern_no_notation(depth, inctx, scopes, eenv, r)
    e => raise e
  }
}

///|
/// The part of [extern] after the notations have been tried.
fn cext_extern_no_notation(
  depth : CextDepth,
  inctx : Bool,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  r : @pretyping.GlobConstr,
) -> ConstrExpr raise {
  let flags = eenv.flags
  let loc = r.loc
  let custom = scopes.0.0
  match r.get() {
    GRef(ref_, us) if entry_has_global(custom) =>
      return cext_cmk(loc, cext_extern_ref(eenv, ref_, us))
    GVar(id) if entry_has_global(custom) || entry_has_ident(custom) =>
      return cext_cmk(loc, cext_extern_var(loc, id))
    _ => ()
  }
  guard availability_of_entry_coercion(custom, constr_lowest_level)
    is Some(coercion) else {
    raise NoMatch
  }
  let scopes : CextAllScopes = ((constr_some_level, None), scopes.1)
  let c : ConstrExprR = match r.get() {
    // The remaining cases are only for the constr entry
    GRef(ref_, us) => cext_extern_ref(eenv, ref_, us)
    GVar(id) => cext_extern_var(loc, id)
    GEvar(n, l) =>
      cext_extern_evar(
        n,
        l.map(x => (x.0, cext_extern(depth, false, scopes, eenv, x.1))),
      )
    GPatVar(kind) =>
      match kind {
        SecondOrderPatVar(n) => CPatVar(n)
        FirstOrderPatVar(n) => CEvar(@lib.CAst::make(n), @list.List([]))
      }
    GApp(f, args) =>
      match f.get() {
        GRef(ref_, us) => {
          let subscopes = find_arguments_scope(@library.Global::env(), ref_)
          let args = cext_fill_arg_scopes(args, subscopes, scopes.1)
          let args = cext_extern_args(depth, eenv, args)
          // Try a "{|...|}" record notation
          match cext_extern_record(flags, ref_, args) {
            Some(l) => CRecord(None, l)
            None =>
              // Otherwise...
              cext_extern_applied_ref(
                flags,
                inctx,
                select_stronger_impargs(implicits_of_global(ref_)),
                (ref_, extern_reference(eenv.vars, ref_, loc?)),
                cext_extern_instance(eenv.uvars, us),
                args,
              )
          }
        }
        GProj(f, params, c) =>
          cext_extern_applied_proj(
            depth, inctx, scopes, eenv, f, params, c, args,
          )
        _ => {
          let args = args.map(c => {
            (
              cext_sub_extern(depth, true, scopes, eenv, c),
              (None : @lib.CAst[Explicitation]?),
            )
          })
          let head = cext_sub_extern(depth, false, scopes, eenv, f)
          cext_mk_flattened_capp(head, args)
        }
      }
    GProj(f, params, c) =>
      cext_extern_applied_proj(
        depth,
        inctx,
        scopes,
        eenv,
        f,
        params,
        c,
        @list.List([]),
      )
    GLetIn(na, _, b, t, c) =>
      CLetIn(
        @lib.CAst::make(na, loc?),
        cext_sub_extern(depth, t is Some(_), scopes, eenv, b),
        match t {
          None => None
          Some(t) => Some(cext_extern_typ(depth, scopes, eenv, t))
        },
        cext_extern(depth, inctx, scopes, cext_add_vname(eenv, na), c),
      )
    GProd(na, r, bk, t, c) =>
      cext_factorize_prod(depth, scopes, eenv, na, r, bk, t, c)
    GLambda(na, r, bk, t, c) =>
      cext_factorize_lambda(depth, inctx, scopes, eenv, na, r, bk, t, c)
    GCases(sty, rtntypopt, tml, eqns) => {
      let vars_ = @pretyping.cases_predicate_names(tml).fold(init=eenv.vars, (
        s,
        na,
      ) => cext_add_name_to_set(na, s))
      let eenv_ = { ..eenv, vars: vars_, }
      let rtntypopt_ = match rtntypopt {
        None => None
        Some(t) => Some(cext_extern_typ(depth, scopes, eenv_, t))
      }
      let tml = tml.map(x => {
        let (tm, (na, x)) = x
        let na_ : @lib.CAst[@kernel.Name]? = match (na, tm.get()) {
          (Anonymous, GVar(id)) =>
            match rtntypopt {
              None => None
              Some(ntn) =>
                if @pretyping.occur_glob_constr(id, ntn) {
                  Some(@lib.CAst::make(Anonymous))
                } else {
                  None
                }
            }
          (Anonymous, _) => None
          (Name(id), GVar(id_)) if id == id_ => None
          (Name(_), _) => Some(@lib.CAst::make(na))
        }
        let tm_ = cext_sub_extern(depth, false, scopes, eenv, tm)
        let x_ = match x {
          None => None
          Some({ v: (ind, nal), .. }) => {
            let args = nal.map(x => cext_patmk(None, PatVar(x)))
            let fullargs = cext_add_cpatt_for_params(ind, args)
            Some(
              cext_extern_ind_pattern_in_scope(
                flags,
                scopes,
                eenv.vars,
                ind,
                fullargs,
              ),
            )
          }
        }
        (tm_, na_, x_)
      })
      let eqns = @pretyping.factorize_eqns(
        flags=eenv.flags.factorize_eqns,
        eqns,
      ).map(e => {
        cext_extern_eqn(depth, inctx || rtntypopt is Some(_), scopes, eenv, e)
      })
      CCases(sty, rtntypopt_, tml, eqns)
    }
    GLetTuple(nal, (na, typopt), tm, b) => {
      let inctx = inctx || typopt is Some(_)
      CLetTuple(
        nal.map(na => @lib.CAst::make(na)),
        (
          match typopt {
            None => None
            Some(_) => Some(@lib.CAst::make(na))
          },
          match typopt {
            None => None
            Some(t) =>
              Some(cext_extern_typ(depth, scopes, cext_add_vname(eenv, na), t))
          },
        ),
        cext_sub_extern(depth, false, scopes, eenv, tm),
        cext_extern(
          depth,
          inctx,
          scopes,
          nal.fold(init=eenv, cext_add_vname),
          b,
        ),
      )
    }
    GIf(c, (na, typopt), b1, b2) => {
      let inctx = inctx || typopt is Some(_)
      CIf(
        cext_sub_extern(depth, false, scopes, eenv, c),
        (
          match typopt {
            None => None
            Some(_) => Some(@lib.CAst::make(na))
          },
          match typopt {
            None => None
            Some(t) =>
              Some(cext_extern_typ(depth, scopes, cext_add_vname(eenv, na), t))
          },
        ),
        cext_sub_extern(depth, inctx, scopes, eenv, b1),
        cext_sub_extern(depth, inctx, scopes, eenv, b2),
      )
    }
    GRec(fk, idv, blv, tyv, bv) => {
      let eenv_ = cext_on_eenv_vars(
        s => idv.rev_fold(init=s, (s, id) => s.insert(id)),
        eenv,
      )
      let add_ids = (ids : @list.List[@kernel.Name], e : ExternEnv) => {
        cext_on_eenv_vars(
          s => ids.fold(init=s, (s, na) => cext_add_name_to_set(na, s)),
          e,
        )
      }
      match fk {
        GFix(nv, n) => {
          let listdecl : Array[FixExpr] = []
          for i, fi in idv {
            let (bl, ty, def) = (blv[i], tyv[i], bv[i])
            let bl = bl.map(d => cext_extended_glob_local_binder_of_decl(loc, d))
            let (assums, ids, bl) = cext_extern_local_binder(
              depth, scopes, eenv, bl,
            )
            let eenv0 = add_ids(ids, eenv)
            let eenv1 = add_ids(ids, eenv_)
            let n : FixpointOrderExpr? = match nv[i] {
              None => None
              Some(x) => {
                // Name.get_id (List.nth assums x): IsAnonymous / Failure "nth"
                let id = match assums.nth(x) {
                  Some(Name(id)) => id
                  Some(Anonymous) => raise @engine.IsAnonymous
                  None => raise Failure("nth")
                }
                Some(@lib.CAst::make(CStructRec(@lib.CAst::make(id))))
              }
            }
            listdecl.push(
              (
                @lib.CAst::make(fi),
                None,
                n,
                bl,
                cext_extern_typ(depth, scopes, eenv0, ty),
                cext_sub_extern(depth, true, scopes, eenv1, def),
              ),
            )
          }
          CFix(@lib.CAst::make(idv[n], loc?), @list.List(listdecl))
        }
        GCoFix(n) => {
          let listdecl : Array[CofixExpr] = []
          for i, fi in idv {
            let bl = blv[i].map(d => {
              cext_extended_glob_local_binder_of_decl(loc, d)
            })
            let (_, ids, bl) = cext_extern_local_binder(depth, scopes, eenv, bl)
            let eenv0 = add_ids(ids, eenv)
            let eenv1 = add_ids(ids, eenv_)
            listdecl.push(
              (
                @lib.CAst::make(fi),
                None,
                bl,
                cext_extern_typ(depth, scopes, eenv0, tyv[i]),
                cext_sub_extern(depth, true, scopes, eenv1, bv[i]),
              ),
            )
          }
          CCoFix(@lib.CAst::make(idv[n], loc?), @list.List(listdecl))
        }
      }
    }
    GSort(s) => CSort(cext_extern_glob_sort(eenv.uvars, s))
    GHole(e) => CHole(Some(e))
    GGenarg(arg) => CGenargGlob(arg)
    GCast(c, k, c_) => {
      let scl = subscopes_mk_tmp(compute_glob_type_scope(c_))
      let c_ = cext_extern_typ(depth, scopes, eenv, c_)
      let c = cext_extern(
        depth,
        true,
        (scopes.0, scl.concat(subscopes_unbounded(scopes.1))),
        eenv,
        c,
      )
      CCast(c, k, c_)
    }
    GInt(i) =>
      cext_extern_prim_token_delimiter_if_required(
        Number(
          signed_of_bigint(
            CHex,
            @bigint.BigInt::from_int64(@kernel.uint63_to_int64(i)),
          ),
        ),
        "uint63",
        "uint63_scope",
        scopes.1,
      )
    GFloat(f) => cext_extern_float(f, scopes.1)
    GString(s) =>
      cext_extern_prim_token_delimiter_if_required(
        PrimToken::String(@utf8.decode_lossy(@kernel.pstring_to_string(s))),
        "pstring",
        "pstring_scope",
        scopes.1,
      )
    GArray(u, t, def, ty) =>
      CArray(
        cext_extern_instance(eenv.uvars, u),
        t.map(x => cext_extern(depth, inctx, scopes, eenv, x)),
        cext_extern(depth, inctx, scopes, eenv, def),
        cext_extern_typ(depth, scopes, eenv, ty),
      )
  }
  cext_insert_entry_coercion(None, coercion, cext_cmk(loc, c))
}

///|
/// [extern_typ depth (subentry, scopes) eenv r]
fn cext_extern_typ(
  depth : CextDepth,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  r : @pretyping.GlobConstr,
) -> ConstrExpr raise {
  let (subentry, scopes) = scopes
  let ty_sc = subscopes_mk_tmp(current_type_scope_names())
  cext_extern(
    depth,
    true,
    (subentry, ty_sc.concat(subscopes_unbounded(scopes))),
    eenv,
    r,
  )
}

///|
/// [sub_extern depth inctx (subentry, scopes) eenv r]
fn cext_sub_extern(
  depth : CextDepth,
  inctx : Bool,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  r : @pretyping.GlobConstr,
) -> ConstrExpr raise {
  let (subentry, scopes) = scopes
  cext_extern(depth, inctx, (subentry, subscopes_unbounded(scopes)), eenv, r)
}

///|
/// The common [when] clause of [factorize_prod] / [factorize_lambda]: a
/// binder [na] whose body is a [let 'pat := na in ...] with a single
/// factorized equation; returns that equation.
fn cext_single_let_pattern_eqn(
  eenv : ExternEnv,
  na : @kernel.Name,
  c : @pretyping.GlobConstr,
) -> (String, @pretyping.DisjunctiveCasesClause)? {
  match (na, c.get()) {
    (
      Name(id),
      GCases(
        LetPatternStyle,
        None,
        More((e, (Anonymous, None)), tail=Empty),
        More(_, tail=_) as eqns,
      ),
    ) if cext_is_gvar(id, e) =>
      match @pretyping.factorize_eqns(flags=eenv.flags.factorize_eqns, eqns) {
        More(eqn, tail=Empty) => Some((id, eqn))
        _ => None
      }
    _ => None
  }
}

///|
/// The disjunctive pattern of the binder of [factorize_prod] /
/// [factorize_lambda].
fn cext_let_pattern_binder(
  eenv : ExternEnv,
  scopes : CextAllScopes,
  id : String,
  disj_of_patl : @list.List[@list.List[@pretyping.CasesPattern]],
  b : @pretyping.GlobConstr,
) -> LocalBinderExpr raise {
  let disjpat = disj_of_patl.map(l => {
    match l {
      More(pat, tail=Empty) => pat
      _ => abort("Constrextern: factorize")
    }
  })
  let disjpat = if @pretyping.occur_glob_constr(id, b) {
    disjpat.map(p => @pretyping.set_pat_alias(id, p))
  } else {
    disjpat
  }
  let p = mk_cpat_or(
    disjpat.map(p => {
      cext_extern_cases_pattern_in_scope(eenv.flags, scopes, eenv.vars, p)
    }),
  )
  CLocalPattern(p)
}

///|
/// [factorize_prod depth scopes eenv na r bk t c]
fn cext_factorize_prod(
  depth : CextDepth,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  na : @kernel.Name,
  r : @pretyping.GlobRelevance?,
  bk : @pretyping.BindingKind,
  t : @pretyping.GlobConstr,
  c : @pretyping.GlobConstr,
) -> ConstrExprR raise {
  let implicit_type = cext_is_reserved_type(eenv.flags, na, t)
  let r = cext_extern_relevance_info(eenv.uvars, r)
  let aty = cext_extern_typ(depth, scopes, eenv, t)
  let eenv = cext_add_vname(eenv, na)
  match cext_single_let_pattern_eqn(eenv, na, c) {
    Some((id, { v: (_, disj_of_patl, b), .. })) => {
      let b_ = cext_extern_typ(depth, scopes, eenv, b)
      let binder = cext_let_pattern_binder(eenv, scopes, id, disj_of_patl, b)
      match b_.v {
        CProdN(bl, b) => CProdN(bl.prepend(binder), b)
        _ => CProdN(@list.List([binder]), b_)
      }
    }
    None => {
      let c_ = cext_extern_typ(depth, scopes, eenv, c)
      match (na, c_.v) {
        (
          Name(id),
          CProdN(More(CLocalAssum(nal, r_, Default(bk_), ty), tail=bl), b),
        ) if relevance_info_expr_eq(r, r_) &&
          @pretyping.binding_kind_eq(bk, bk_) &&
          !occur_var_constr_expr(id, ty) && // avoid na in ty escapes scope
          (
            constr_expr_eq(aty, ty) ||
            (
              constr_expr_eq(ty, cext_hole()) &&
              cext_same_binder_type(t, nal, c)
            )
          ) => {
          let ty = if implicit_type { ty } else { aty }
          CProdN(
            bl.prepend(
              CLocalAssum(nal.prepend(@lib.CAst::make(na)), r, Default(bk), ty),
            ),
            b,
          )
        }
        (_, CProdN(bl, b)) => {
          let ty = if implicit_type { cext_hole() } else { aty }
          CProdN(
            bl.prepend(
              CLocalAssum(@list.List([@lib.CAst::make(na)]), r, Default(bk), ty),
            ),
            b,
          )
        }
        _ => {
          let ty = if implicit_type { cext_hole() } else { aty }
          CProdN(
            @list.List([
              CLocalAssum(@list.List([@lib.CAst::make(na)]), r, Default(bk), ty),
            ]),
            c_,
          )
        }
      }
    }
  }
}

///|
/// [factorize_lambda depth inctx scopes eenv na r bk t c]
fn cext_factorize_lambda(
  depth : CextDepth,
  inctx : Bool,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  na : @kernel.Name,
  r : @pretyping.GlobRelevance?,
  bk : @pretyping.BindingKind,
  t : @pretyping.GlobConstr,
  c : @pretyping.GlobConstr,
) -> ConstrExprR raise {
  let implicit_type = cext_is_reserved_type(eenv.flags, na, t)
  let r = cext_extern_relevance_info(eenv.uvars, r)
  let aty = cext_extern_typ(depth, scopes, eenv, t)
  let eenv = cext_add_vname(eenv, na)
  match cext_single_let_pattern_eqn(eenv, na, c) {
    Some((id, { v: (_, disj_of_patl, b), .. })) => {
      let b_ = cext_sub_extern(depth, inctx, scopes, eenv, b)
      let binder = cext_let_pattern_binder(eenv, scopes, id, disj_of_patl, b)
      match b_.v {
        CLambdaN(bl, b) => CLambdaN(bl.prepend(binder), b)
        _ => CLambdaN(@list.List([binder]), b_)
      }
    }
    None => {
      let c_ = cext_sub_extern(depth, inctx, scopes, eenv, c)
      match c_.v {
        CLambdaN(More(CLocalAssum(nal, r_, Default(bk_), ty), tail=bl), b) if relevance_info_expr_eq(
            r, r_,
          ) &&
          @pretyping.binding_kind_eq(bk, bk_) &&
          !cext_occur_name(na, ty) && // avoid na in ty escapes scope
          (
            constr_expr_eq(aty, ty) ||
            (
              constr_expr_eq(ty, cext_hole()) &&
              cext_same_binder_type(t, nal, c)
            )
          ) => {
          let aty = if implicit_type { ty } else { aty }
          CLambdaN(
            bl.prepend(
              CLocalAssum(nal.prepend(@lib.CAst::make(na)), r, Default(bk), aty),
            ),
            b,
          )
        }
        CLambdaN(bl, b) => {
          let ty = if implicit_type { cext_hole() } else { aty }
          CLambdaN(
            bl.prepend(
              CLocalAssum(@list.List([@lib.CAst::make(na)]), r, Default(bk), ty),
            ),
            b,
          )
        }
        _ => {
          let ty = if implicit_type { cext_hole() } else { aty }
          CLambdaN(
            @list.List([
              CLocalAssum(@list.List([@lib.CAst::make(na)]), r, Default(bk), ty),
            ]),
            c_,
          )
        }
      }
    }
  }
}

///|
/// [extern_local_binder depth scopes eenv l]: returns the assumption
/// names, the bound names and the binders.
fn cext_extern_local_binder(
  depth : CextDepth,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  l : @list.List[@pretyping.ExtendedGlobLocalBinder],
) -> (
  @list.List[@kernel.Name],
  @list.List[@kernel.Name],
  @list.List[LocalBinderExpr],
) raise {
  match l {
    Empty => (@list.List([]), @list.List([]), @list.List([]))
    More(b, tail=l) =>
      match b.get() {
        GLocalDef(na, r, bd, ty) => {
          let (assums, ids, l) = cext_extern_local_binder(
            depth,
            scopes,
            cext_on_eenv_vars(s => cext_add_name_to_set(na, s), eenv),
            l,
          )
          (
            assums,
            ids.prepend(na),
            l.prepend(
              CLocalDef(
                @lib.CAst::make(na),
                cext_extern_relevance_info(eenv.uvars, r),
                cext_extern(depth, false, scopes, eenv, bd),
                match ty {
                  None => None
                  Some(ty) => Some(cext_extern_typ(depth, scopes, eenv, ty))
                },
              ),
            ),
          )
        }
        GLocalAssum(na, r, bk, ty) => {
          let implicit_type = cext_is_reserved_type(eenv.flags, na, ty)
          let ty = cext_extern_typ(depth, scopes, eenv, ty)
          match
            cext_extern_local_binder(
              depth,
              scopes,
              cext_on_eenv_vars(s => cext_add_name_to_set(na, s), eenv),
              l,
            ) {
            (assums, ids, More(CLocalAssum(nal, r_, k, ty_), tail=l)) if (
                constr_expr_eq(ty, ty_) ||
                (implicit_type && constr_expr_eq(ty_, cext_hole()))
              ) &&
              binder_kind_eq(k, Default(bk)) &&
              (match na {
                Name(id) => !occur_var_constr_expr(id, ty_)
                _ => true
              }) =>
              (
                assums.prepend(na),
                ids.prepend(na),
                l.prepend(
                  CLocalAssum(nal.prepend(@lib.CAst::make(na)), r_, k, ty_),
                ),
              )
            (assums, ids, l) => {
              let ty = if implicit_type { cext_hole() } else { ty }
              (
                assums.prepend(na),
                ids.prepend(na),
                l.prepend(
                  CLocalAssum(
                    @list.List([@lib.CAst::make(na)]),
                    cext_extern_relevance_info(eenv.uvars, r),
                    Default(bk),
                    ty,
                  ),
                ),
              )
            }
          }
        }
        GLocalPattern((p, _), _, _, _) => {
          let p = mk_cpat_or(
            p.map(p => extern_cases_pattern(flags=eenv.flags, eenv.vars, p)),
          )
          let (assums, ids, l) = cext_extern_local_binder(
            depth, scopes, eenv, l,
          )
          (assums, ids, l.prepend(CLocalPattern(p)))
        }
      }
  }
}

///|
/// [extern_eqn depth inctx scopes eenv {loc; v = (ids, pll, c)}]
fn cext_extern_eqn(
  depth : CextDepth,
  inctx : Bool,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  eqn : @pretyping.DisjunctiveCasesClause,
) -> BranchExpr raise {
  let (_, pll, c) = eqn.v
  let pll = pll.map(pl => {
    pl.map(p => {
      cext_extern_cases_pattern_in_scope(eenv.flags, scopes, eenv.vars, p)
    })
  })
  @lib.CAst::make(
    (pll, cext_extern(depth, inctx, scopes, eenv, c)),
    loc?=eqn.loc,
  )
}

///|
/// [extern_notations depth inctx scopes eenv nargs t]
fn cext_extern_notations(
  depth : CextDepth,
  inctx : Bool,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  nargs : Int32?,
  t : @pretyping.GlobConstr,
) -> ConstrExpr raise {
  cext_extern_possible_prim_token(eenv.flags, scopes, t) catch {
    NoMatch => {
      if !eenv.flags.notations {
        raise NoMatch
      }
      let t = cext_flatten_application(t)
      cext_extern_notation(
        depth,
        inctx,
        scopes,
        eenv,
        t,
        cext_filter_enough_applied(
          nargs,
          uninterp_notations(@library.Global::env(), t),
        ),
      )
    }
    e => raise e
  }
}

///|
/// [extern_notation depth inctx allscopes eenv t rules]
fn cext_extern_notation(
  depth : CextDepth,
  inctx : Bool,
  allscopes : CextAllScopes,
  eenv : ExternEnv,
  t : @pretyping.GlobConstr,
  rules : @list.List[NotationRule],
) -> ConstrExpr raise {
  for rule in rules {
    let r = cext_extern_notation_rule(depth, inctx, allscopes, eenv, t, rule) catch {
      NoMatch => continue
      e => raise e
    }
    return r
  }
  raise NoMatch
}

///|
/// One rule of [extern_notation] (raises [NoMatch] to try the next rule).
fn cext_extern_notation_rule(
  depth : CextDepth,
  inctx : Bool,
  allscopes : CextAllScopes,
  eenv : ExternEnv,
  t : @pretyping.GlobConstr,
  rule : NotationRule,
) -> ConstrExpr raise {
  let ((custom, lev_after), scopes) = allscopes
  let keyrule = rule.not_rule
  let pat = rule.not_patt
  let n = rule.not_status
  let loc = @pretyping.loc_of_glob_constr(t)
  if is_printing_inactive_rule(keyrule, pat) {
    raise NoMatch
  }
  let (f, args) = match t.get() {
    GApp(f, args) => (f, args)
    _ => (t, @list.List([]))
  }
  let nallargs = args.length()
  let (argsscopes, argsimpls) = match f.get() {
    GRef(ref_, _) => {
      let subscopes = find_arguments_scope(@library.Global::env(), ref_)
      let impls = select_stronger_impargs(implicits_of_global(ref_))
      (subscopes, impls)
    }
    _ => (@list.List([]), @list.List([]))
  }
  // Adjust to the number of arguments expected by the notation
  let (t, args, argsscopes, argsimpls) = match n {
    AppBoundedNotation(n) if nallargs >= n => {
      let (args1, args2) = cext_chop(n, args)
      let args2scopes = cext_skipn_opt(n, argsscopes)
      let args2impls = if n == 0 {
        // Note: NApp(NRef f,[]), hence n=0, encodes @f and conventionally
        // deactivates implicit arguments
        @list.List([])
      } else {
        cext_skipn_opt(n, argsimpls)
      }
      (cext_gmk(None, GApp(f, args1)), args2, args2scopes, args2impls)
    }
    AppUnboundedNotation => (t, @list.List([]), @list.List([]), @list.List([]))
    NotAppNotation =>
      match f.get() {
        GRef(_, _) => (f, args, argsscopes, argsimpls)
        _ => (t, @list.List([]), @list.List([]), @list.List([]))
      }
    AppBoundedNotation(_) => raise NoMatch
  }
  // Try matching ...
  let subst = match_notation_constr(
    print_parentheses=eenv.flags.parentheses,
    factorize_eqns=eenv.flags.factorize_eqns,
    t,
    vars=eenv.vars,
    pat,
  )
  let lev_after = if args.is_empty() { lev_after } else { Some(app_level) }
  // Try externing extra args...
  let extra_args = {
    let args = cext_fill_arg_scopes(args, argsscopes, scopes)
    let args = cext_extern_args(depth, eenv, args)
    UseCApp(
      cext_adjust_implicit_arguments(
        eenv.flags,
        inctx,
        nallargs,
        args,
        argsimpls,
      ),
    ) catch {
      CextExpl => UseCAppExpl(args)
      e => raise e
    }
  }
  // Try availability of interpretation ...
  match keyrule {
    NotationRule(specific_ntn) => {
      let (_, ntn) = specific_ntn
      let entry = level_of_notation(ntn).0
      let non_included = cext_overlap_right_left(entry, lev_after, pat)
      let (coercion, appcoercion) = cext_find_entry_coercion_with_application(
        non_included,
        custom,
        entry,
        cext_is_empty_extra_args(extra_args),
      )
      let closed = !coercion.is_empty()
      match availability_of_notation(specific_ntn, scopes) {
        // Uninterpretation is not allowed in current context
        None => raise NoMatch
        // Uninterpretation is allowed in current context
        Some((scopt, key)) => {
          let scopes_ = scopt.concat(subscopes_unbounded(scopes))
          let fullscopes = (entry, lev_after, closed, scopes_, eenv)
          let subst = pat.0.map(x => {
            let (id, typ) = x
            let a = match subst.get(id) {
              Some(a) => a
              None => raise NoMatch
            }
            cext_extern_notation_substitution(depth, fullscopes, typ, a)
          })
          let c = cext_make_notation(loc, specific_ntn, subst)
          let c = cext_insert_entry_coercion(
            None,
            coercion,
            cext_insert_delimiters(c, key),
          )
          cext_insert_entry_coercion(
            None,
            appcoercion,
            cext_cmk(loc, cext_extern_applied_notation(c, extra_args)),
          )
        }
      }
    }
    AbbrevRule(kn) => {
      let fullscopes = (
        constr_lowest_level,
        lev_after,
        false,
        subscopes_unbounded(scopes),
        eenv,
      )
      let subst = pat.0.map(x => {
        let (id, typ) = x
        let a = match subst.get(id) {
          Some(a) => a
          None => raise NoMatch
        }
        cext_extern_notation_substitution(depth, fullscopes, typ, a)
      })
      let l = subst.map(a => {
        match a {
          NtnTypeArg(NtnTypeArgConstr(c)) => c
          _ => abort("Constrextern.extern_notation: abbreviation argument")
        }
      })
      let cf = @library.Nametab::shortest_qualid_of_abbreviation(
        loc?,
        eenv.vars,
        kn,
      )
      let a = CRef(cf, None)
      let c = cext_cmk(
        loc,
        cext_extern_applied_abbreviation((a, cf), l, extra_args),
      )
      if cext_is_cref_no_univ(c.v) && entry_has_global(custom) {
        c
      } else {
        match availability_of_entry_coercion(custom, constr_lowest_level) {
          None => raise NoMatch
          Some(coercion) => cext_insert_entry_coercion(None, coercion, c)
        }
      }
    }
  }
}

///|
/// The arguments of a substitution returned by [match_notation_constr].
type CextGlobSubstArg = NotationArgKind[
  (
    @sorted_set.SortedSet[String],
    @list.List[(@kernel.Name, String)],
    @pretyping.GlobConstr,
  ),
  (
    @sorted_set.SortedSet[String],
    @list.List[(@kernel.Name, String)],
    @list.List[@pretyping.CasesPattern],
  ),
  (
    @sorted_set.SortedSet[String],
    @list.List[(@kernel.Name, String)],
    @list.List[@pretyping.ExtendedGlobLocalBinder],
  ),
]

///|
/// [extern_notation_substitution_arg depth (entry, lev_after, closed,
/// scopes', eenv) subscopes typ arg]: from interpretation types to parsing
/// types.
fn cext_extern_notation_substitution_arg(
  depth : CextDepth,
  fullscopes : (NotationEntryLevel, Int32?, Bool, Subscopes, ExternEnv),
  subscopes : ExtendedSubscopes,
  typ : NotationVarKind,
  arg : CextGlobSubstArg,
) -> NotationArgTypeExpr raise {
  let (entry, lev_after, closed, scopes_, eenv) = fullscopes
  let scopes = cext_update_with_subscope(
    eenv.flags,
    entry,
    subscopes,
    lev_after,
    closed,
    scopes_,
  )
  match (typ, arg) {
    (NtnTypeVarConstr(_), NtnTypeArgConstr((vars, _, c))) =>
      // assuming no overloading:
      NtnTypeArg(
        NtnTypeArgConstr(cext_extern(depth, true, scopes, { ..eenv, vars, }, c)),
      )
    (NtnTypeVarPattern(k), NtnTypeArgPattern((vars, _, patl))) => {
      let b : NotationArgKind[
        ConstrExpr,
        KindedCasesPatternExpr,
        @list.List[LocalBinderExpr],
      ] = match k {
        NtnBinderParsedAsBinder | NtnBinderParsedAsSomeBinderKind(_) =>
          NtnTypeArgPattern(
            (
              mk_cpat_or(
                patl.map(p => {
                  cext_extern_cases_pattern_in_scope(
                    eenv.flags,
                    scopes,
                    vars,
                    p,
                  )
                }),
              ),
              Explicit,
            ),
          )
        NtnBinderParsedAsConstr(_) => {
          let c = cext_glob_constr_of_disjunctive_cases_pattern(patl)
          NtnTypeArgConstr(
            cext_extern(depth, true, scopes, { ..eenv, vars, }, c),
          )
        }
      }
      NtnTypeArg(b)
    }
    (NtnTypeVarBinders(k), NtnTypeArgBinders((vars, _, bl))) =>
      match k {
        NtnBinderParsedAsBinder | NtnBinderParsedAsSomeBinderKind(_) =>
          NtnTypeArg(
            NtnTypeArgBinders(
              cext_extern_local_binder(depth, scopes, { ..eenv, vars, }, bl).2,
            ),
          )
        NtnBinderParsedAsConstr(_) => {
          let l : Array[@pretyping.GlobConstr] = []
          for b in bl {
            for c in cext_glob_constr_of_local_binder_expr(b) {
              l.push(c)
            }
          }
          NtnTypeArgList(
            @list.List(
              l.map(c => {
                NtnTypeArg(
                  NtnTypeArgConstr(
                    cext_extern(depth, true, scopes, { ..eenv, vars, }, c),
                  ),
                )
              }),
            ),
          )
        }
      }
    _ => abort("Constrextern: ill-typed notation substitution")
  }
}

///|
/// [extern_notation_substitution depth fullscopes typ arg]
fn cext_extern_notation_substitution(
  depth : CextDepth,
  fullscopes : (NotationEntryLevel, Int32?, Bool, Subscopes, ExternEnv),
  typ : NotationVarType,
  arg : NotationArgType[
    (
      @sorted_set.SortedSet[String],
      @list.List[(@kernel.Name, String)],
      @pretyping.GlobConstr,
    ),
    (
      @sorted_set.SortedSet[String],
      @list.List[(@kernel.Name, String)],
      @list.List[@pretyping.CasesPattern],
    ),
    (
      @sorted_set.SortedSet[String],
      @list.List[(@kernel.Name, String)],
      @list.List[@pretyping.ExtendedGlobLocalBinder],
    ),
  ],
) -> NotationArgTypeExpr raise {
  match (typ, arg) {
    (NtnTypeVar((scopes, _), typ), NtnTypeArg(c)) =>
      cext_extern_notation_substitution_arg(depth, fullscopes, scopes, typ, c)
    (NtnTypeVarList(typ), NtnTypeArgList(l)) =>
      NtnTypeArgList(
        l.map(a => cext_extern_notation_substitution(depth, fullscopes, typ, a)),
      )
    (NtnTypeVarTuple(typl), NtnTypeArgTuple(l)) =>
      NtnTypeArgTuple(
        cext_map2(
          (t, a) => cext_extern_notation_substitution(depth, fullscopes, t, a),
          typl,
          l,
        ),
      )
    _ => abort("Constrextern: ill-typed notation substitution")
  }
}

///|
/// [extern_applied_proj depth inctx scopes eenv (cst, us) params c
/// extraargs]
fn cext_extern_applied_proj(
  depth : CextDepth,
  inctx : Bool,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  f : (@kernel.Constant, @pretyping.GlobInstance?),
  params : @list.List[@pretyping.GlobConstr],
  c : @pretyping.GlobConstr,
  extraargs : @list.List[@pretyping.GlobConstr],
) -> ConstrExprR raise {
  let (cst, us) = f
  let ref_ : @kernel.GlobRef = ConstRef(cst)
  let subscopes = find_arguments_scope(@library.Global::env(), ref_)
  let nparams = params.length()
  let args = params.concat(extraargs.prepend(c))
  let args = cext_fill_arg_scopes(args, subscopes, scopes.1)
  let args = cext_extern_args(depth, eenv, args)
  let imps = select_stronger_impargs(implicits_of_global(ref_))
  let f = extern_reference(eenv.vars, ref_)
  let us = cext_extern_instance(eenv.uvars, us)
  cext_extern_projection(eenv.flags, inctx, (f, us), nparams, args, imps)
}

// ---------------------------------------------------------------------------
// Entry points from glob_constr

///|
/// [extern inctx scopes eenv c] (with the initial depth).
fn cext_extern_top(
  inctx : Bool,
  scopes : CextAllScopes,
  eenv : ExternEnv,
  c : @pretyping.GlobConstr,
) -> ConstrExpr raise {
  cext_extern(cext_init_depth(eenv.flags), inctx, scopes, eenv, c)
}

///|
/// [extern_glob_constr eenv c]
pub fn extern_glob_constr(
  eenv : ExternEnv,
  c : @pretyping.GlobConstr,
) -> ConstrExpr raise {
  cext_extern_top(false, ((constr_some_level, None), @list.List([])), eenv, c)
}

///|
/// [extern_glob_type ?impargs eenv c]
pub fn extern_glob_type(
  eenv : ExternEnv,
  c : @pretyping.GlobConstr,
  impargs? : @list.List[@pretyping.BindingKind],
) -> ConstrExpr raise {
  let c = match impargs {
    None => c
    Some(impargs) => cext_insert_impargs(impargs, c)
  }
  cext_extern_typ(
    cext_init_depth(eenv.flags),
    ((constr_some_level, None), @list.List([])),
    eenv,
    c,
  )
}

// ---------------------------------------------------------------------------
// Main translation function from constr -> constr_expr

///|
/// [extern_constr ?inctx ?scope ~flags env sigma t]
pub fn extern_constr(
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  inctx~ : Bool = false,
  scope? : String,
) -> ConstrExpr raise {
  let r = @pretyping.detype(
    Later,
    flags=flags.detype,
    avoid?=(None : (@engine.Generator[@engine.Fresh], @engine.Fresh)?),
    env,
    sigma,
    t,
  )
  let eenv = extern_env(flags=flags.extern_, env, sigma)
  let scope : Subscopes = match scope {
    None => @list.List([])
    Some(x) => @list.List([(DelimOnlyTmpScope, x)])
  }
  @pretyping.with_detype_errors(() => {
    cext_extern_top(inctx, ((constr_some_level, None), scope), eenv, r)
  })
}

///|
/// [extern_constr_in_scope ?inctx scope ~flags env sigma t]
pub fn extern_constr_in_scope(
  scope : String,
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  inctx? : Bool,
) -> ConstrExpr raise {
  extern_constr(flags~, env, sigma, t, inctx?, scope~)
}

///|
/// [make_avoid goal_concl_style env]
fn cext_make_avoid(
  goal_concl_style : Bool,
  env : @kernel.Env,
) -> (@engine.Generator[@engine.Fresh], @engine.Fresh) {
  if goal_concl_style {
    // TODO: this is linear in the size of the environment, maybe we can do
    // better
    (
      @engine.Generator::fresh(),
      @engine.Fresh::of_set(@engine.vars_of_env(env)),
    )
  } else {
    (@engine.Generator::fresh(), @engine.Fresh::empty())
  }
}

///|
/// [extern_type ?goal_concl_style ~flags env sigma ?impargs t].
/// "goal_concl_style" means do alpha-conversion using the "goal"
/// convention, i.e.: avoid using the names of goal/section/rel variables
/// and the short names of global definitions of current module when
/// computing names for bound variables. Not "goal_concl_style" means do
/// alpha-conversion avoiding only those goal/section/rel variables that
/// occurs in the subterm under consideration; see namegen.ml for further
/// details.
pub fn extern_type(
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  goal_concl_style~ : Bool = false,
  impargs? : @list.List[@pretyping.BindingKind],
) -> ConstrExpr raise {
  let avoid = cext_make_avoid(goal_concl_style, env)
  let r = @pretyping.detype(
    Later,
    isgoal=goal_concl_style,
    avoid~,
    flags=flags.detype,
    env,
    sigma,
    t,
  )
  @pretyping.with_detype_errors(() => {
    extern_glob_type(extern_env(flags=flags.extern_, env, sigma), r, impargs?)
  })
}

///|
/// [extern_sort ~universes ~qualities sigma s]
pub fn extern_sort(
  universes~ : Bool,
  qualities~ : Bool,
  sigma : @engine.EvarMap,
  s : @kernel.Sort,
) -> SortExpr {
  cext_extern_glob_sort(
    sigma.universe_binders(),
    @pretyping.detype_sort(universes~, qualities~, sigma, s),
  )
}

///|
/// [extern_closed_glob ?goal_concl_style ?inctx ?scope ~flags env sigma t]
pub fn extern_closed_glob(
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @pretyping.ClosedGlobConstr,
  goal_concl_style~ : Bool = false,
  inctx~ : Bool = false,
  scope? : String,
) -> ConstrExpr raise {
  let avoid = cext_make_avoid(goal_concl_style, env)
  let r = @pretyping.detype_closed_glob(
    isgoal=goal_concl_style,
    avoid~,
    flags=flags.detype,
    env,
    sigma,
    t,
  )
  let eenv = extern_env(env, sigma, flags=flags.extern_)
  let scope : Subscopes = match scope {
    None => @list.List([])
    Some(x) => @list.List([(DelimOnlyTmpScope, x)])
  }
  cext_extern_top(inctx, ((constr_some_level, None), scope), eenv, r)
}

// ---------------------------------------------------------------------------
// Main translation function from pattern -> constr_expr

///|
/// [any_any_branch ()]: | _ => _
fn cext_any_any_branch() -> @pretyping.CasesClause {
  @lib.CAst::make(
    (
      @list.List([]),
      @list.List([cext_patmk(None, PatVar(Anonymous))]),
      cext_gmk(None, GHole(GInternalHole)),
    ),
  )
}

///|
/// [next_name_away na (gen, avoid)]
fn[G] cext_next_name_away(
  na : @kernel.Name,
  avoid : (@engine.Generator[G], G),
) -> (String, (@engine.Generator[G], G)) {
  let (gen, av) = avoid
  let (id, av) = gen.next_name_away(na, av)
  (id, (gen, av))
}

///|
/// [compute_displayed_let_name_in env sigma flags (gen, avoid) na]
fn[G] cext_compute_displayed_let_name_in(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : @engine.RenamingFlags,
  avoid : (@engine.Generator[G], G),
  na : @kernel.Name,
) -> (@kernel.Name, (@engine.Generator[G], G)) raise @library.NotFound {
  let (gen, av) = avoid
  let (na, av) = @engine.compute_displayed_let_name_in(
    gen, env, sigma, flags, av, na,
  )
  (na, (gen, av))
}

///|
/// [compute_displayed_name_in_pattern env sigma (gen, avoid) na c]: see the
/// file header for the use of [compute_displayed_name_in_gen].
fn[G, I] cext_compute_displayed_name_in_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  avoid : (@engine.Generator[G], G),
  na : @kernel.Name,
  c : @pretyping.ConstrPatternR[I],
) -> (@kernel.Name, (@engine.Generator[G], G)) {
  let (gen, av) = avoid
  let noccur = @pretyping.noccurn_pattern(1, c)
  let (na, av) = @engine.compute_displayed_name_in_gen(
    gen,
    (_, _, _) => noccur,
    env,
    sigma,
    av,
    na,
    @kernel.mk_set,
  )
  (na, (gen, av))
}

///|
/// [glob_of_pat_under_context glob_of_pat avoid env sigma (nas, pat)]
fn[G, I] cext_glob_of_pat_under_context(
  of_extra : (I) -> @pretyping.GlobConstrR,
  avoid : (@engine.Generator[G], G),
  env : @list.List[@kernel.Name],
  sigma : @engine.EvarMap,
  nas_pat : (Array[@kernel.Name], @pretyping.ConstrPatternR[I]),
) -> (Array[@kernel.Name], @pretyping.GlobConstr) raise {
  let (nas, pat) = nas_pat
  let mut epat = pat
  for i = nas.length() - 1; i >= 0; i = i - 1 {
    epat = PLambda(nas[i], PMeta(None), epat)
  }
  let mut avoid = avoid
  let mut env = env
  let acc : Array[@kernel.Name] = []
  for na in nas {
    let (na, avoid_) = cext_compute_displayed_name_in_pattern(
      @library.Global::env(),
      sigma,
      avoid,
      na,
      epat,
    )
    avoid = avoid_
    env = @engine.add_name(na, env)
    epat = match epat {
      PLambda(_, _, p) => p
      _ => abort("Constrextern.glob_of_pat_under_context")
    }
    acc.push(na)
  }
  let pat = cext_glob_of_pat(of_extra, avoid, env, sigma, pat)
  (acc, pat)
}

///|
/// [glob_of_pat of_extra avoid env sigma pat]
fn[G, I] cext_glob_of_pat(
  of_extra : (I) -> @pretyping.GlobConstrR,
  avoid : (@engine.Generator[G], G),
  env : @list.List[@kernel.Name],
  sigma : @engine.EvarMap,
  pat : @pretyping.ConstrPatternR[I],
) -> @pretyping.GlobConstr raise {
  let rec_ = (p : @pretyping.ConstrPatternR[I]) => {
    cext_glob_of_pat(of_extra, avoid, env, sigma, p)
  }
  let g : @pretyping.GlobConstrR = match pat {
    PRef(ref_) => GRef(ref_, None)
    PVar(id) => GVar(id)
    PEvar(evk, l) => {
      let evi = sigma.find(evk)
      let hyps = @engine.evar_filtered_context(evi)
      let l = cext_map2(
        (decl : @kernel.NamedDecl, pat) => (decl.id(), pat),
        hyps,
        l,
      )
      let l = l.filter(x => {
        match x.1 {
          PVar(id_) => x.0 == id_
          _ => true
        }
      })
      let id = match sigma.evar_ident(evk) {
        None => "__"
        Some(id) => @library.string_of_path(id)
      }
      GEvar(@lib.CAst::make(id), l.map(x => (@lib.CAst::make(x.0), rec_(x.1))))
    }
    PRel(n) => {
      let id = try {
        match @engine.lookup_name_of_rel(n, env) {
          Name(id) => id
          Anonymous =>
            abort("glob_constr_of_pattern: index to an anonymous variable.")
        }
      } catch {
        @library.NotFound => "_UNBOUND_REL_" + n.to_string()
      }
      GVar(id)
    }
    PMeta(None) => GHole(GInternalHole)
    PMeta(Some(n)) => GPatVar(FirstOrderPatVar(n))
    PExtra(g) => of_extra(g)
    PProj(p, c) =>
      GApp(
        cext_gmk(
          None,
          GRef(
            ConstRef(@library.Global::env().projection_repr_constant(p.repr)),
            None,
          ),
        ),
        @list.List([rec_(c)]),
      )
    PApp(f, args) => GApp(rec_(f), @list.List(args.map(rec_)))
    PSoApp(n, args) =>
      GApp(cext_gmk(None, GPatVar(SecondOrderPatVar(n))), args.map(rec_))
    PProd(na, t, c) => {
      let (na_, avoid_) = cext_compute_displayed_name_in_pattern(
        @library.Global::env(),
        sigma,
        avoid,
        na,
        c,
      )
      let env_ = @engine.add_name(na_, env)
      GProd(
        na_,
        None,
        Explicit,
        rec_(t),
        cext_glob_of_pat(of_extra, avoid_, env_, sigma, c),
      )
    }
    PLetIn(na, b, t, c) => {
      let (na_, avoid_) = cext_compute_displayed_let_name_in(
        @library.Global::env(),
        sigma,
        RenamingForGoal,
        avoid,
        na,
      )
      let env_ = @engine.add_name(na_, env)
      GLetIn(
        na_,
        None,
        rec_(b),
        t.map(rec_),
        cext_glob_of_pat(of_extra, avoid_, env_, sigma, c),
      )
    }
    PLambda(na, t, c) => {
      let (na_, avoid_) = cext_compute_displayed_name_in_pattern(
        @library.Global::env(),
        sigma,
        avoid,
        na,
        c,
      )
      let env_ = @engine.add_name(na_, env)
      GLambda(
        na_,
        None,
        Explicit,
        rec_(t),
        cext_glob_of_pat(of_extra, avoid_, env_, sigma, c),
      )
    }
    PIf(c, b1, b2) => GIf(rec_(c), (Anonymous, None), rec_(b1), rec_(b2))
    PCase({ cip_style: LetStyle, .. }, None, tm, More((0, n, b), tail=Empty)) => {
      let (n, b) = cext_glob_of_pat_under_context(
        of_extra,
        avoid,
        env,
        sigma,
        (n, b),
      )
      let nal = @list.List(n)
      GLetTuple(nal, (Anonymous, None), rec_(tm), b)
    }
    PCase(info, p, tm, bl) => {
      let mat : @list.List[@pretyping.CasesClause] = match (bl, info.cip_ind) {
        (Empty, _) => @list.List([])
        (_, Some(ind)) =>
          bl.map(x => {
            let (i, n, c) = x
            let (n, c) = cext_glob_of_pat_under_context(
              of_extra,
              avoid,
              env,
              sigma,
              (n, c),
            )
            let nal = @list.List(n)
            let p = cext_patmk(
              None,
              PatCstr(
                { ind, idx: i + 1, },
                nal.map(na => cext_patmk(None, PatVar(na))),
                Anonymous,
              ),
            )
            let ids = nal.filter_map(na => {
              match na {
                Name(id) => Some(id)
                Anonymous => None
              }
            })
            @lib.CAst::make((ids, @list.List([p]), c))
          })
        (_, None) => abort("PCase with some branches but unknown inductive.")
      }
      let mat = if info.cip_extensible {
        mat.concat(@list.List([cext_any_any_branch()]))
      } else {
        mat
      }
      let (indnames, rtn) : (
        @pretyping.PredicatePattern,
        @pretyping.GlobConstr?,
      ) = match (p, info.cip_ind) {
        (None, _) => ((Anonymous, None), None)
        (Some(p), Some(ind)) => {
          let (nas, p) = cext_glob_of_pat_under_context(
            of_extra, avoid, env, sigma, p,
          )
          let nas = @list.List(nas).rev()
          let (hd, tl) = match nas {
            More(hd, tail=tl) => (hd, tl)
            Empty => abort("Constrextern.glob_of_pat: List.hd")
          }
          ((hd, Some(@lib.CAst::make((ind, tl)))), Some(p))
        }
        _ => abort("PCase with non-trivial predicate but unknown inductive.")
      }
      GCases(MatchStyle, rtn, @list.List([(rec_(tm), indnames)]), mat)
    }
    PFix((ln, i), (lna, tl, bl)) => {
      let mut def_avoid = avoid
      let mut def_env = env
      let lfi : Array[String] = []
      for na in lna {
        let (id, av) = cext_next_name_away(na, def_avoid)
        def_avoid = av
        def_env = def_env.prepend(Name(id))
        lfi.push(id)
      }
      let n = tl.length()
      let v = []
      for k in 0..<bl.length() {
        v.push(
          cext_share_pattern_names(
            of_extra,
            ln[k] + 1,
            def_avoid,
            def_env,
            sigma,
            bl[k],
            @pretyping.lift_pattern(n, tl[k]),
          ),
        )
      }
      GRec(
        GFix(ln.map(i => Some(i)), i),
        lfi,
        v.map(x => x.0),
        v.map(x => x.2),
        v.map(x => x.1),
      )
    }
    PCoFix(ln, (lna, tl, bl)) => {
      let mut def_avoid = avoid
      let mut def_env = env
      let lfi : Array[String] = []
      for na in lna {
        let (id, av) = cext_next_name_away(na, def_avoid)
        def_avoid = av
        def_env = def_env.prepend(Name(id))
        lfi.push(id)
      }
      let ntys = tl.length()
      let v = []
      for k in 0..<bl.length() {
        v.push(
          cext_share_pattern_names(
            of_extra,
            0,
            def_avoid,
            def_env,
            sigma,
            bl[k],
            @pretyping.lift_pattern(ntys, tl[k]),
          ),
        )
      }
      GRec(GCoFix(ln), lfi, v.map(x => x.0), v.map(x => x.2), v.map(x => x.1))
    }
    PSort(Qual(QConstant(QSProp))) => GSort(@pretyping.glob_sprop_sort)
    PSort(Qual(QConstant(QProp))) => GSort(@pretyping.glob_prop_sort)
    PSort(Qual(QConstant(QType) | QVar(_))) => GSort(@pretyping.glob_type_sort)
    PSort(Qual(QGlobal(_) as q)) =>
      GSort((Some(GQuality(q)), @pretyping.glob_rigid_univ()))
    PSort(QSet) => GSort(@pretyping.glob_set_sort)
    PInt(i) => GInt(i)
    PFloat(f) => GFloat(f)
    PString(s) => GString(s)
    PArray(t, def, ty) => GArray(None, t.map(rec_), rec_(def), rec_(ty))
  }
  cext_gmk(None, g)
}

///|
/// [Detyping.share_pattern_names (glob_of_pat of_extra) n [] avoid env
/// sigma c t]: returns the binders, the body and the type.
fn[G, I] cext_share_pattern_names(
  of_extra : (I) -> @pretyping.GlobConstrR,
  n : Int32,
  avoid : (@engine.Generator[G], G),
  env : @list.List[@kernel.Name],
  sigma : @engine.EvarMap,
  c : @pretyping.ConstrPatternR[I],
  t : @pretyping.ConstrPatternR[I],
) -> (
  @list.List[@pretyping.GlobDecl],
  @pretyping.GlobConstr,
  @pretyping.GlobConstr,
) raise {
  let l : @list.List[@pretyping.GlobDecl] = @list.List([])
  @pretyping.share_pattern_names(
    (avoid, env, sigma, p) => cext_glob_of_pat(of_extra, avoid, env, sigma, p),
    n,
    l,
    avoid,
    env,
    sigma,
    c,
    t,
  )
}

///|
/// [extern_constr_pattern_gen of_extra ~flags env sigma pat]
fn[I] cext_extern_constr_pattern_gen(
  of_extra : (I) -> @pretyping.GlobConstrR,
  flags : @pretyping.ExternFlags,
  env : @list.List[@kernel.Name],
  sigma : @engine.EvarMap,
  pat : @pretyping.ConstrPatternR[I],
) -> ConstrExpr raise {
  cext_extern_top(
    true,
    ((constr_some_level, None), @list.List([])),
    // XXX no vars?
    {
      vars: @sorted_set.SortedSet::empty(),
      uvars: sigma.universe_binders(),
      flags,
    },
    cext_glob_of_pat(
      of_extra,
      (@engine.Generator::idset(), @sorted_set.SortedSet::empty()),
      env,
      sigma,
      pat,
    ),
  )
}

///|
/// [extern_constr_pattern ~flags env sigma pat]
pub fn extern_constr_pattern(
  flags~ : @pretyping.ExternFlags,
  env : @list.List[@kernel.Name],
  sigma : @engine.EvarMap,
  pat : @pretyping.ConstrPattern,
) -> ConstrExpr raise {
  cext_extern_constr_pattern_gen(
    (e : @pretyping.Empty) => e.abort(),
    flags,
    env,
    sigma,
    pat,
  )
}

///|
/// [extern_uninstantiated_pattern ~flags env sigma pat]
pub fn extern_uninstantiated_pattern(
  flags~ : @pretyping.ExternFlags,
  env : @list.List[@kernel.Name],
  sigma : @engine.EvarMap,
  pat : @pretyping.UninstantiatedPattern,
) -> ConstrExpr raise {
  cext_extern_constr_pattern_gen(g => GGenarg(g), flags, env, sigma, pat)
}

///|
/// [extern_rel_context ~flags env sigma sign]
pub fn extern_rel_context(
  flags~ : @pretyping.PrintingFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @kernel.RelContext,
) -> @list.List[LocalBinderExpr] raise {
  let a = @pretyping.detype_rel_context(
    Later,
    flags=flags.detype,
    avoid?=(None : (@engine.Generator[@engine.Fresh], @engine.Fresh)?),
    (@list.List([]), env),
    sigma,
    sign,
  )
  let eenv = extern_env(env, sigma, flags=flags.extern_)
  @pretyping.with_detype_errors(() => {
    let a = a.map(d => cext_extended_glob_local_binder_of_decl(None, d))
    cext_extern_local_binder(
      cext_init_depth(eenv.flags),
      ((constr_some_level, None), @list.List([])),
      eenv,
      a,
    ).2
  })
}
