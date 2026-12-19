// Port of plugins/ltac2/tac2intern.ml (part 3): term internalization
// ([intern_rec] and friends). See tac2intern.mbt for the deviations.

///|
/// [check ?loc env tycon (e, t)]
fn t2intern_check(
  loc? : @lib.Loc,
  env : TypingEnv,
  tycon : GlbTypexpr[Int32]?,
  et : (GlbTacexpr, GlbTypexpr[Int32]),
) -> (GlbTacexpr, GlbTypexpr[Int32]) raise {
  match tycon {
    None => et
    Some(tycon) => {
      let (e, t) = et
      typing_env_unify(loc?, env, t, tycon)
      (e, tycon)
    }
  }
}

///|
/// [tycon_fun_body ?loc env tycon dom]
fn t2intern_tycon_fun_body(
  loc? : @lib.Loc,
  env : TypingEnv,
  tycon : GlbTypexpr[Int32],
  dom : GlbTypexpr[Int32],
) -> GlbTypexpr[Int32] raise {
  match kind(env, tycon) {
    GTypVar(_) => {
      let codom = GTypVar(fresh_id(env))
      typing_env_unify(loc?, env, GTypArrow(dom, codom), tycon)
      codom
    }
    GTypArrow(_, codom) => {
      typing_env_unify(loc?, env, GTypArrow(dom, codom), tycon)
      codom
    }
    GTypRef(_) => {
      add_error(
        env,
        loc?,
        @lib.str(
          "This expression should not be a function, the expected type is",
        ) +
        @lib.spc() +
        typing_env_pr_glbtype(env, tycon) +
        @lib.str("."),
      )
      GTypVar(fresh_id(env))
    }
  }
}

///|
/// [tycon_app ?loc env ~ft t]
fn t2intern_tycon_app(
  loc? : @lib.Loc,
  env : TypingEnv,
  ft~ : GlbTypexpr[Int32],
  t : GlbTypexpr[Int32],
) -> (GlbTypexpr[Int32], GlbTypexpr[Int32]) raise {
  match kind(env, t) {
    GTypVar(_) => {
      let dom = GTypVar(fresh_id(env))
      let codom = GTypVar(fresh_id(env))
      typing_env_unify(loc?, env, GTypArrow(dom, codom), t)
      (dom, codom)
    }
    GTypArrow(dom, codom) => (dom, codom)
    GTypRef(_) => {
      let is_fun = kind(env, ft) is GTypArrow(_)
      if is_fun {
        add_error(
          env,
          loc?,
          @lib.str("This function has type") +
          @lib.spc() +
          typing_env_pr_glbtype(env, ft) +
          @lib.spc() +
          @lib.str("and is applied to too many arguments."),
        )
      } else {
        add_error(
          env,
          loc?,
          @lib.str("This expression has type") +
          @lib.spc() +
          typing_env_pr_glbtype(env, ft) +
          @lib.str(".") +
          @lib.spc() +
          @lib.str("It is not a function and cannot be applied."),
        )
      }
      // OCaml evaluates the tuple components right-to-left
      let codom = GTypVar(fresh_id(env))
      let dom = GTypVar(fresh_id(env))
      (dom, codom)
    }
  }
}

///|
/// [warn_useless_record_with]
let t2intern_warn_useless_record_with : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="ltac2-useless-record-with",
  default=AsError,
  category=@lib.CoreCategories::ltac2(),
  _ => {
    @lib.str("All the fields are explicitly listed in this record:") +
    @lib.spc() +
    @lib.str("the 'with' clause is useless.")
  },
)

///|
/// [expand_abbrev ?loc kn]
fn t2intern_expand_abbrev(loc? : @lib.Loc, kn : @kernel.KerName) -> RawTacexpr {
  let e = interp_abbrev(kn) catch {
    @library.NotFound =>
      abort("Anomaly: Missing hardwired abbrev " + kn.to_string())
  }
  @lib.CAst::make(
    CTacGlb(e.abbrev_prms, @list.List([]), e.abbrev_body, e.abbrev_ty),
    loc?,
  )
}

///|
/// [expand_notation ?loc scopes syn]
fn t2intern_expand_notation(
  loc? : @lib.Loc,
  scopes : @list.List[@kernel.KerName],
  syn : TacSyn,
) -> RawTacexpr raise {
  let (data, el) = interp_notation(loc?, scopes, syn)
  match data {
    UntypedNota(body) => {
      let el = el.map(pe => {
        let (pat, e) = pe
        (pat.map(na => CPatVar(na)), e)
      })
      let v = if el.is_empty() {
        body
      } else {
        @lib.CAst::make(CTacLet(false, el, body), loc?)
      }
      v
    }
    TypedNota(nota_prms=prms, nota_argtys=argtys, nota_ty=ty, nota_body=body) => {
      let mut argtys = argtys
      let el = el.map(pe => {
        let (na, arg) = pe
        let argty = match na.v {
          Anonymous => None
          Name(id) => {
            let ty = match argtys.get(id) {
              Some(ty) => ty
              None => abort("Tac2intern.expand_notation: CMap.get")
            }
            argtys = argtys.remove(id)
            Some(ty)
          }
        }
        (na.v, arg, argty)
      })
      guard argtys.is_empty() else {
        abort("Tac2intern.expand_notation: assertion failed")
      }
      @lib.CAst::make(CTacGlb(prms, el, body, ty), loc?)
    }
  }
}

///|
/// [warn_unused_variables]
let t2intern_warn_unused_variables : @lib.WarnMsg[@list.List[String]] = @lib.CWarnings::create(
  name="ltac2-unused-variable",
  category=@lib.CoreCategories::ltac2(),
  ids => {
    @lib.str("Unused ") +
    @lib.str(@clib.CString::lplural(ids.to_array(), "variable")) +
    @lib.str(":") +
    @lib.spc() +
    @lib.prlist_with_sep(@lib.spc, (id : String) => @lib.str(id), ids) +
    @lib.str(".")
  },
)

///|
/// [list_unused_variables env bnd]
fn t2intern_list_unused_variables(
  env : TypingEnv,
  bnd : @list.List[@kernel.Name],
) -> @list.List[String] raise {
  let bnd = bnd.to_array()
  let mut unused = @list.List([])
  let mut seen = @sorted_set.SortedSet::empty()
  for i = bnd.length() - 1; i >= 0; i = i - 1 {
    match bnd[i] {
      Anonymous => ()
      Name(id) => {
        // if [id] occurred in the tail of the list, this occurrence is
        // unused (eg in [fun x x => x] the first [x] is unused)
        if @clib.CString::is_prefix("_", id) ||
          (!seen.contains(id) && is_used_var(id, env)) {
          ()
        } else {
          unused = @list.List::cons(id, unused)
        }
        seen = seen.insert(id)
      }
    }
  }
  unused
}

///|
/// [check_unused_variables ?loc env bnd]
fn t2intern_check_unused_variables(
  loc? : @lib.Loc,
  env : TypingEnv,
  bnd : @list.List[@kernel.Name],
) -> Unit raise {
  let unused = t2intern_list_unused_variables(env, bnd)
  if unused.is_empty() {
    ()
  } else {
    t2intern_warn_unused_variables.warn(unused, loc?)
  }
}

///|
/// [List.fold_right (fun t accu -> GTypArrow (t, accu)) tl t]
fn t2intern_arrows(
  tl : @list.List[GlbTypexpr[Int32]],
  t : GlbTypexpr[Int32],
) -> GlbTypexpr[Int32] {
  let tl = tl.to_array()
  let mut accu = t
  for i = tl.length() - 1; i >= 0; i = i - 1 {
    accu = GTypArrow(tl[i], accu)
  }
  accu
}

///|
/// [intern_rec env tycon e]
fn t2intern_intern_rec(
  env : TypingEnv,
  tycon : GlbTypexpr[Int32]?,
  e : RawTacexpr,
) -> (GlbTacexpr, GlbTypexpr[Int32]) raise {
  let loc = e.loc
  let check = (et : (GlbTacexpr, GlbTypexpr[Int32])) => {
    t2intern_check(loc?, env, tycon, et)
  }
  match e.v {
    CTacAtm(atm) => check(t2intern_intern_atm(env, atm))
    CTacRef(qid) =>
      match get_variable(env, qid) {
        ArgVar({ v: id, .. }) => {
          let sch = find_var(id, env)
          check((GTacVar(id), t2intern_fresh_mix_type_scheme(env, sch)))
        }
        ArgArg(TacConstant(kn)) => {
          let { gdata_type: sch, .. } = interp_global(kn) catch {
            @library.NotFound =>
              abort("Anomaly: Missing hardwired primitive " + kn.to_string())
          }
          t2intern_check_deprecated_ltac2(loc?, qid, TacConstant(kn))
          check((GTacRef(kn), t2intern_fresh_type_scheme(env, sch)))
        }
        ArgArg(TacAbbrev(kn)) => {
          let e = t2intern_expand_abbrev(loc?, kn)
          t2intern_check_deprecated_ltac2(loc?, qid, TacAbbrev(kn))
          t2intern_intern_rec(env, tycon, e)
        }
      }
    CTacCst(qid) => {
      let kn = t2intern_get_constructor(env, qid)
      t2intern_intern_constructor(env, loc, tycon, kn, @list.List([]))
    }
    CTacFun(bnd, e) => {
      let bnd = bnd.map(t2intern_extract_pattern_type)
      let map = (pt : (RawPatexpr, RawTypexpr?)) => {
        match pt.1 {
          None => GTypVar(fresh_id(env))
          Some(t) => t2intern_intern_type(env, t)
        }
      }
      let tl = bnd.map(map)
      let (nas, exp) = t2intern_expand_pattern(bound_vars(env), bnd)
      let nas_a = nas.to_array()
      let tl_a = tl.to_array()
      guard nas_a.length() == tl_a.length() else {
        raise @clib.InvalidArgument("List.fold_left2")
      }
      let mut env_ = env
      let mut tycon = tycon
      for i in 0..<nas_a.length() {
        let na = nas_a[i]
        let t = tl_a[i]
        tycon = match tycon {
          None => None
          Some(tycon) => Some(t2intern_tycon_fun_body(loc?, env_, tycon, t))
        }
        env_ = push_name(na, monomorphic(t), env_)
      }
      let env = env_
      let (e, t) = t2intern_intern_rec(env, tycon, exp(e))
      // TODO better loc?
      t2intern_check_unused_variables(loc?, env, nas)
      let t = match tycon {
        None => t2intern_arrows(tl, t)
        Some(tycon) => tycon
      }
      (GTacFun(nas, e), t)
    }
    CTacApp({ loc: floc, v: CTacCst(qid), }, args) => {
      let kn = t2intern_get_constructor(env, qid)
      t2intern_intern_constructor(env, floc, tycon, kn, args)
    }
    CTacApp({ v: CTacRef(qid), loc: aloc, }, args) if t2intern_is_abbrev(
        env, qid,
      ) => {
      let kn = match get_variable(env, qid) {
        ArgArg(TacAbbrev(kn)) => kn
        ArgVar(_) | ArgArg(TacConstant(_)) =>
          abort("Tac2intern.intern_rec: assertion failed")
      }
      let e = t2intern_expand_abbrev(loc?=aloc, kn)
      t2intern_check_deprecated_ltac2(loc?=aloc, qid, TacAbbrev(kn))
      let map = (arg : RawTacexpr) => {
        // Thunk abbrev arguments
        let loc = arg.loc
        let t_unit = @lib.CAst::make(
          CTypRef(AbsKn(Tuple(0)), @list.List([])),
          loc?,
        )
        let var_ = @lib.CAst::make(
          CPatCnv(@lib.CAst::make(CPatVar(Anonymous), loc?), t_unit),
          loc?,
        )
        @lib.CAst::make(CTacFun(@list.List::singleton(var_), arg), loc?)
      }
      let args = args.map(map)
      t2intern_intern_rec(env, tycon, @lib.CAst::make(CTacApp(e, args), loc?))
    }
    CTacApp(f, args) => {
      let loc = f.loc
      let (f, ft) = t2intern_intern_rec(env, None, f)
      let mut t = ft
      let args_ = []
      for arg in args {
        let (dom, codom) = t2intern_tycon_app(loc?, env, ft~, t)
        let arg = t2intern_intern_rec_with_constraint(env, arg, dom)
        t = codom
        args_.push(arg)
      }
      check((GTacApp(f, @list.List(args_)), t))
    }
    CTacLet(is_rec, el, e) => {
      let el = el.map(pe => {
        let (pat, e) = pe
        let (pat, ty) = t2intern_extract_pattern_type(pat)
        (pat, ty, e)
      })
      let fold = (
        accu : @sorted_set.SortedSet[String],
        x : (RawPatexpr, RawTypexpr?, RawTacexpr),
      ) => {
        let (pat, _, _) = x
        let ids = ids_of_pattern(@sorted_set.SortedSet::empty(), pat)
        let common = ids.intersection(accu)
        if common.is_empty() {
          ids.union(accu)
        } else {
          let id = @kernel.id_set_elements(common)[0]
          @lib.user_err(
            @lib.str("Variable ") +
            @lib.str(id) +
            @lib.str(" is bound several times in this matching"),
            loc?=pat.loc,
          )
        }
      }
      let ids = el.fold(init=@sorted_set.SortedSet::empty(), fold)
      if is_rec {
        t2intern_intern_let_rec(env, loc, el, tycon, e)
      } else {
        t2intern_intern_let(env, loc, ids, el, tycon, e)
      }
    }
    CTacSyn(syn) => {
      let v = t2intern_expand_notation(loc?, scopes(env), syn)
      t2intern_intern_rec(env, tycon, v)
    }
    CTacCnv(e, tc) => {
      let tc = t2intern_intern_type(env, tc)
      let e = t2intern_intern_rec_with_constraint(env, e, tc)
      check((e, tc))
    }
    CTacSeq(e1, e2) => {
      let loc1 = e1.loc
      let (e1, t1) = t2intern_intern_rec(env, None, e1)
      let (e2, t2) = t2intern_intern_rec(env, tycon, e2)
      t2intern_check_elt_unit(loc1, env, t1)
      (GTacLet(false, @list.List::singleton((Anonymous, e1)), e2), t2)
    }
    CTacIft(e, e1, e2) => {
      let e = t2intern_intern_rec_with_constraint(
        env,
        e,
        GTypRef(Other(t2intern_t_bool), @list.List([])),
      )
      let (e1, t1) = t2intern_intern_rec(env, tycon, e1)
      let t = tycon.unwrap_or(t1)
      let e2 = t2intern_intern_rec_with_constraint(env, e2, t)
      (GTacCse(e, Other(t2intern_t_bool), [e1, e2], []), t)
    }
    CTacCse(e, pl) => {
      let (e, brs, rt) = t2intern_intern_case(env, loc, e, tycon, pl)
      let cse = t2intern_to_simple_case(env, loc?, e, brs) catch {
        T2internHardCase => {
          let (e, _) = e
          let brs = brs.map(pb => (t2intern_glb_of_wip_pat(pb.0), pb.1))
          return (GTacFullMatch(e, brs), rt)
        }
        err => raise err
      }
      (cse, rt)
    }
    CTacRec(def, fs) => {
      let (kn, tparam, args) = t2intern_intern_record(env, loc, fs)
      let (def, args) : (
        (String?, GlbTacexpr)?,
        Array[T2internField[(RawTacexpr, GlbTypexpr[Int32]), Int32]],
      ) = match def {
        None => {
          let args = args.map(arg => {
            match arg {
              PresentField(arg) => PresentField(arg)
              MissingField((_, field, _, _)) =>
                @lib.user_err(
                  @lib.str("Field ") +
                  @lib.str(field) +
                  @lib.str(" is undefined"),
                  loc?,
                )
            }
          })
          (None, args)
        }
        Some(def) => {
          // To get the best locs on type errors, the order of operations
          // must be
          // - unify deftyp expectedtyp
          // - intern_rec_with_constraint def
          // - intern_rec_with_constraint present fields
          let deftparam = Array::makei(tparam.length(), _ => {
            GTypVar(fresh_id(env))
          })
          let mut used = false
          let args = args.map(arg => {
            match arg {
              PresentField(arg) => PresentField(arg)
              MissingField((i, _, ftyp, expectedtyp)) => {
                used = true
                let deftyp = typing_env_subst_type(
                  (i : Int32) => deftparam[i],
                  ftyp,
                )
                // Can this fail? ie does loc matter?
                typing_env_unify(loc?, env, deftyp, expectedtyp)
                MissingField(i)
              }
            }
          })
          if !used {
            t2intern_warn_useless_record_with.warn((), loc?)
          }
          let def = t2intern_intern_rec_with_constraint(
            env,
            def,
            GTypRef(Other(kn), @list.List(deftparam)),
          )
          let var_ = match def {
            GTacVar(_) | GTacRef(_) => None
            _ => Some(t2intern_fresh_var(bound_vars(env)))
          }
          (Some((var_, def)), args)
        }
      }
      let args = @list.List(
        args.map(arg => {
          match arg {
            PresentField((arg, argty)) =>
              t2intern_intern_rec_with_constraint(env, arg, argty)
            MissingField(i) =>
              match def {
                None => abort("Tac2intern.intern_rec: assertion failed")
                Some((None, def)) => GTacPrj(kn, def, i)
                Some((Some(var_), _)) => GTacPrj(kn, GTacVar(var_), i)
              }
          }
        }),
      )
      let e = GTacCst(Other(kn), 0, args)
      let e = match def {
        None => e
        Some((None, _)) => e
        Some((Some(var_), def)) =>
          GTacLet(false, @list.List::singleton((Name(var_), def)), e)
      }
      check((e, GTypRef(Other(kn), tparam)))
    }
    CTacPrj(e, proj) => {
      let pinfo = t2intern_get_projection(proj)
      let loc = e.loc
      let (e, t) = t2intern_intern_rec(env, None, e)
      let subst = Array::makei(pinfo.pdata_prms, _ => fresh_id(env))
      let params = @list.List(subst.map(i => GTypVar(i)))
      let exp = GTypRef(Other(pinfo.pdata_type), params)
      typing_env_unify(loc?, env, t, exp)
      let substf = (i : Int32) => GTypVar(subst[i])
      let ret = typing_env_subst_type(substf, pinfo.pdata_ptyp)
      check((GTacPrj(pinfo.pdata_type, e, pinfo.pdata_indx), ret))
    }
    CTacSet(e, proj, r) => {
      let pinfo = t2intern_get_projection(proj)
      if !pinfo.pdata_mutb {
        let loc = match proj {
          RelId(qid) => qid.loc
          AbsKn(_) => None
        }
        @lib.user_err(@lib.str("Field is not mutable"), loc?)
      }
      let subst = Array::makei(pinfo.pdata_prms, _ => fresh_id(env))
      let params = @list.List(subst.map(i => GTypVar(i)))
      let exp = GTypRef(Other(pinfo.pdata_type), params)
      let e = t2intern_intern_rec_with_constraint(env, e, exp)
      let substf = (i : Int32) => GTypVar(subst[i])
      let ret = typing_env_subst_type(substf, pinfo.pdata_ptyp)
      let r = t2intern_intern_rec_with_constraint(env, r, ret)
      check(
        (
          GTacSet(pinfo.pdata_type, e, pinfo.pdata_indx, r),
          GTypRef(Tuple(0), @list.List([])),
        ),
      )
    }
    CTacExt(arg) => {
      let obj = interp_ml_object_id(arg.tag_id(), arg.tag_repr())
      // External objects do not have access to the named context because
      // this is not stable by dynamic semantics.
      let genv = @library.Global::env_of_context(
        @kernel.empty_named_context_val,
      )
      let ist = @interp.empty_glob_sign(
        strict=env_strict(env),
        genv,
        env_univs(env),
      )
      let ist = { ..ist, extra: ist.extra.set(t2intern_ltac2_env, env), }
      let (arg, tpe) = (obj.ml_intern)(ist, arg)
      // [ml_intern] returns a closed type
      let tpe = typing_env_subst_type(
        (_ : Int32) => abort("Tac2intern: ml_intern returned an open type"),
        tpe,
      )
      let e = match arg {
        GlbVal(arg) => GTacExt(arg)
        GlbTacexpr(e) => e
      }
      check((e, tpe))
    }
    CTacGlb(prms, args, body, ty) => {
      let tysubst = Array::makei(prms, _ => fresh_id(env))
      let tysubst = (i : Int32) => GTypVar(tysubst[i])
      let ty = typing_env_subst_type(tysubst, ty)
      let ty = match tycon {
        None => ty
        Some(tycon) => {
          typing_env_unify(loc?, env, ty, tycon)
          tycon
        }
      }
      let args = args.map(x => {
        let (na, arg, ty) = x
        let ty = ty.map(ty => typing_env_subst_type(tysubst, ty))
        match (na, ty) {
          (Anonymous, None) | (Name(_), Some(_)) => ()
          (Anonymous, Some(_)) | (Name(_), None) =>
            abort("Tac2intern.intern_rec: assertion failed")
        }
        let (e, _) = t2intern_intern_rec(env, ty, arg)
        (na, e)
      })
      if args.is_empty() {
        (body, ty)
      } else {
        (GTacLet(false, args, body), ty)
      }
    }
  }
}

///|
/// [intern_rec_with_constraint env e exp]
fn t2intern_intern_rec_with_constraint(
  env : TypingEnv,
  e : RawTacexpr,
  exp : GlbTypexpr[Int32],
) -> GlbTacexpr raise {
  let (er, _) = t2intern_intern_rec(env, Some(exp), e)
  er
}

///|
/// [intern_let env loc ids el tycon e]
fn t2intern_intern_let(
  env : TypingEnv,
  loc : @lib.Loc?,
  ids : @sorted_set.SortedSet[String],
  el : @list.List[(RawPatexpr, RawTypexpr?, RawTacexpr)],
  tycon : GlbTypexpr[Int32]?,
  e : RawTacexpr,
) -> (GlbTacexpr, GlbTypexpr[Int32]) raise {
  let avoid = ids.union(bound_vars(env))
  let mut avoid = avoid
  let el_ = []
  for x in el {
    let (pat, t, e) = x
    let (nas, exp) = t2intern_expand_pattern(
      avoid,
      @list.List::singleton((pat, t)),
    )
    let na = match nas {
      More(x, tail=Empty) => x
      _ => abort("Tac2intern.intern_let: assertion failed")
    }
    avoid = nas.fold(init=avoid, t2intern_add_name)
    el_.push((na, exp, t, e))
  }
  let mut body = e
  let elp = []
  for x in el_ {
    let (na, exp, tc, e) = x
    let tc = match tc {
      None => None
      Some(tc) => Some(t2intern_intern_type(env, tc))
    }
    let (e, t) = t2intern_intern_rec(env, tc, e)
    let t = if check_value(e) is None {
      abstract_var(env, t)
    } else {
      monomorphic(t)
    }
    body = exp(body)
    elp.push((na, e, t))
  }
  let e = body
  let env = elp.fold(init=env, (accu, x) => push_name(x.0, x.2, accu))
  let (e, t) = t2intern_intern_rec(env, tycon, e)
  t2intern_check_unused_variables(loc?, env, @list.List(elp.map(x => x.0)))
  let el = @list.List(elp.map(x => (x.0, x.1)))
  (GTacLet(false, el, e), t)
}

///|
/// [intern_let_rec env loc el tycon e]
fn t2intern_intern_let_rec(
  env : TypingEnv,
  loc : @lib.Loc?,
  el : @list.List[(RawPatexpr, RawTypexpr?, RawTacexpr)],
  tycon : GlbTypexpr[Int32]?,
  e : RawTacexpr,
) -> (GlbTacexpr, GlbTypexpr[Int32]) raise {
  let mut env_ = env
  let el1 = []
  for x in el {
    let (pat, t, e) = x
    let na = match pat.v {
      CPatVar(na) => na
      CPatAtm(_)
      | CPatRef(_)
      | CPatCnv(_)
      | CPatOr(_)
      | CPatAs(_)
      | CPatRecord(_) =>
        @lib.user_err(
          @lib.str("This kind of pattern is forbidden in let-rec bindings"),
          loc?=pat.loc,
        )
    }
    let t = match t {
      None => GTypVar(fresh_id(env_))
      Some(t) => t2intern_intern_type(env_, t)
    }
    env_ = push_name(na, monomorphic(t), env_)
    el1.push((na, t, e))
  }
  let env = env_
  // Get easily accessible type information about the recursive bindings
  // before they are used. Typically "let rec foo (x:int) : bool := ... in
  // ..." gets desugared to "let rec foo := fun (x:int) => ... : bool in
  // ..." and we want to have "foo : int -> bool" before we see any uses of
  // foo.
  //
  // This produces nicer type errors but is otherwise semantically
  // equivalent.
  let map = (x : (@kernel.Name, GlbTypexpr[Int32], RawTacexpr)) => {
    let (na, t, e) = x
    match e.v {
      CTacCnv(e_, t_) => {
        let t_ = t2intern_intern_type(env, t_)
        typing_env_unify(loc?=e.loc, env, t_, t)
        (na, t_, e_)
      }
      CTacFun(bnd, e_) => {
        let bnd = bnd.map(t2intern_extract_pattern_type)
        let map = (pt : (RawPatexpr, RawTypexpr?)) => {
          match pt.1 {
            None => GTypVar(fresh_id(env))
            Some(t) => t2intern_intern_type(env, t)
          }
        }
        let tl = bnd.map(map)
        let (nas, exp) = t2intern_expand_pattern(bound_vars(env), bnd)
        let nas_a = nas.to_array()
        let tl_a = tl.to_array()
        guard nas_a.length() == tl_a.length() else {
          raise @clib.InvalidArgument("List.fold_left2")
        }
        let mut t = t
        for i in 0..<nas_a.length() {
          t = t2intern_tycon_fun_body(loc?=e.loc, env, t, tl_a[i])
        }
        let (e_, t_) = match e_.v {
          CTacCnv(e_1, t_) => {
            let t_ = t2intern_intern_type(env, t_)
            typing_env_unify(loc?=e_1.loc, env, t_, t)
            (e_1, t_)
          }
          _ => (e_, t)
        }
        let t_ = t2intern_arrows(tl, t_)
        let pats = nas.map(na => @lib.CAst::make(CPatVar(na)))
        let e_ = exp(e_)
        (na, t_, @lib.CAst::make(CTacFun(pats, e_), loc?=e.loc))
      }
      _ => (na, t, e)
    }
  }
  let el = el1.map(map)
  let el = el.map(x => {
    let (na, tc, e) = x
    let loc_e = e.loc
    let e = t2intern_intern_rec_with_constraint(env, e, tc)
    if !t2intern_is_rec_rhs(e) {
      @lib.user_err(
        @lib.str(
          "This kind of expression is not allowed as right-hand side of a recursive binding",
        ),
        loc?=loc_e,
      )
    }
    (na, e)
  })
  let (e, t) = t2intern_intern_rec(env, tycon, e)
  // TODO better loc?
  t2intern_check_unused_variables(loc?, env, @list.List(el.map(x => x.0)))
  (GTacLet(true, @list.List(el), e), t)
}

///|
/// [intern_constructor env loc tycon kn args]
fn t2intern_intern_constructor(
  env : TypingEnv,
  loc : @lib.Loc?,
  tycon : GlbTypexpr[Int32]?,
  kn : OrTuple[@kernel.KerName],
  args : @list.List[RawTacexpr],
) -> (GlbTacexpr, GlbTypexpr[Int32]) raise {
  match kn {
    Other(kn) => {
      let cstr = interp_constructor(kn)
      let nargs = cstr.cdata_args.length()
      if nargs == args.length() {
        let subst = Array::makei(cstr.cdata_prms, _ => fresh_id(env))
        let substf = (i : Int32) => GTypVar(subst[i])
        let types = cstr.cdata_args.map(t => typing_env_subst_type(substf, t))
        let targs = @list.List(
          Array::makei(cstr.cdata_prms, i => GTypVar(subst[i])),
        )
        let ans = GTypRef(Other(cstr.cdata_type), targs)
        let ans = match tycon {
          None => ans
          Some(tycon) => {
            typing_env_unify(loc?, env, ans, tycon)
            tycon
          }
        }
        let map = (arg : RawTacexpr, tpe : GlbTypexpr[Int32]) => {
          t2intern_intern_rec_with_constraint(env, arg, tpe)
        }
        let args = t2intern_map2(map, args, types)
        match cstr.cdata_indx {
          Some(idx) => (GTacCst(Other(cstr.cdata_type), idx, args), ans)
          None => (GTacOpn(kn, args), ans)
        }
      } else {
        error_nargs_mismatch(loc?, kn, nargs, args.length())
      }
    }
    Tuple(n) =>
      if n != args.length() {
        guard n == 0 else {
          abort("Tac2intern.intern_constructor: assertion failed")
        }
        // parsing [() bla] produces [CTacApp (Tuple 0, [bla])] but parsing
        // [((), ()) bla] produces [CTacApp (CTacApp (Tuple 2, [(); ()]),
        // [bla])] so we only need to produce a sensible error for [Tuple 0]
        let t = GTypRef(Tuple(0), @list.List([]))
        add_error(
          env,
          loc?,
          @lib.str("This expression has type") +
          @lib.spc() +
          typing_env_pr_glbtype(env, t) +
          @lib.spc() +
          @lib.str("and is not a function."),
        )
        let args = args.map(arg => t2intern_intern_rec(env, None, arg).0)
        (
          GTacApp(GTacCst(Tuple(0), 0, @list.List([])), args),
          GTypVar(fresh_id(env)),
        )
      } else {
        let types = @list.List(Array::makei(n, _ => GTypVar(fresh_id(env))))
        let ans = GTypRef(Tuple(n), types)
        let ans = match tycon {
          None => ans
          Some(tycon) => {
            typing_env_unify(loc?, env, ans, tycon)
            tycon
          }
        }
        let map = (arg : RawTacexpr, tpe : GlbTypexpr[Int32]) => {
          t2intern_intern_rec_with_constraint(env, arg, tpe)
        }
        let args = t2intern_map2(map, args, types)
        (GTacCst(Tuple(n), 0, args), ans)
      }
  }
}

///|
/// [intern_case env loc e tycon pl]
fn t2intern_intern_case(
  env : TypingEnv,
  loc : @lib.Loc?,
  e : RawTacexpr,
  tycon : GlbTypexpr[Int32]?,
  pl : @list.List[RawTaccase],
) -> (
  (GlbTacexpr, GlbTypexpr[Int32]),
  @list.List[(T2internWipPat, GlbTacexpr)],
  GlbTypexpr[Int32],
) raise {
  let (e, et) = t2intern_intern_rec(env, None, e)
  let rt = match tycon {
    Some(t) => t
    None => GTypVar(fresh_id(env))
  }
  let pl = pl.map(pb => {
    let (cpat, cbr) = pb
    // intern_pat: check type of pattern = type of discriminee, check or
    // patterns bind same vars to same types, return bound vars + pattern
    // representation with casts removed and names globalized
    let (patvars, pat) = t2intern_intern_pat(env, cpat, et)
    let patenv = push_ids(patvars, env)
    let br = t2intern_intern_rec_with_constraint(patenv, cbr, rt)
    t2intern_check_unused_variables(
      loc?,
      patenv,
      @list.List(
        @kernel.id_map_bindings(patvars).map(b => @kernel.Name::Name(b.0)),
      ),
    )
    (pat, br)
  })
  let just_patterns = pl.map(x => x.0)
  t2intern_check_no_missing_pattern(env, et, just_patterns)
  t2intern_check_redundant_clauses(env, et, just_patterns)
  ((e, et), pl, rt)
}
