// Port of src/tify.ml of the rocq-micromega-plugin package, continued (a
// copy of src/plugins/zify/zify_part2.mbt with upstream's changes; see
// tify.mbt for them and for the deviations): [CstrTable], the
// translation of terms and propositions, and the tactics.

// CstrTable: the terms [x] injected into [inj x] together with the
// corresponding type constraint. The terms are stored by side effect
// during the traversal of the goal; the table is cleared by [get].

///|
/// [CstrTable.table]
let cstr_table : ZHashtbl[@kernel.Constr] = ZHashtbl::create(10)

///|
/// [CstrTable.register evd t i]
fn cstr_table_register(
  _evd : @engine.EvarMap,
  t : @kernel.Constr,
  i : @kernel.Constr,
) -> Unit {
  cstr_table.add(t, i)
}

///|
/// [CstrTable.get ()]
fn cstr_table_get() -> @list.List[(@kernel.Constr, @kernel.Constr)] {
  let l = cstr_table.fold(
    (k, i, acc : @list.List[(@kernel.Constr, @kernel.Constr)]) => {
      acc.prepend((k, i))
    },
    @list.List([]),
  )
  cstr_table.clear()
  l
}

///|
/// [CstrTable.gen_cstr table]: asserts [cstr k] for each element [(k, cstr)]
/// of the table, unless it is already in the context.
fn gen_cstr(
  table : @list.List[(@kernel.Constr, @kernel.Constr)],
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let evd = gl.sigma()
    // the table of the existing hypotheses
    let hyps_table : ZHashtbl[Unit] = ZHashtbl::create(20)
    @engine.named_context(env).each(decl => hyps_table.add(decl.get_type(), ()))
    let has_hyp = (c : @kernel.Constr) => {
      let m = hyps_table.mem(c)
      if !m {
        hyps_table.add(c, ())
      }
      m
    }
    // adds the constraint [cstr k] if it is not already present
    let gen = (k : @kernel.Constr, cstr : @kernel.Constr) => {
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let term = @kernel.mk_app(cstr, [k])
        let types = get_type_of(env, evd, term)
        if has_hyp(types) {
          @tactics.tcl_idtac()
        } else {
          let n = @tactics.fresh_id_in_env(
            @sorted_set.SortedSet::empty(),
            "cstr",
            env,
          )
          @tactics.pose_proof(Name(n), term)
        }
      })
    }
    table.fold(init=@tactics.tcl_idtac(), (acc, ki) => {
      @tactics.tcl_then(gen(ki.0, ki.1), acc)
    })
  })
}

///|
/// [prf]
priv enum Prf {
  /// source is built from constructors; target = compute (inj source);
  /// inj source == target
  Term
  /// target = source; inj source == inj target
  Same
  /// inj source == target
  Conv(@kernel.Constr)
  Prf(@kernel.Constr, @kernel.Constr)
}

///|
/// [eq_proof typ source target]: [(eq_refl target : source = target)]
fn eq_proof(
  typ : @kernel.Constr,
  source : @kernel.Constr,
  target : @kernel.Constr,
) -> @kernel.Constr raise {
  // the components of the tuple are evaluated right to left
  let ty = @kernel.mk_app(eq(), [typ, source, target])
  let c = @kernel.mk_app(eq_refl(), [typ, target])
  @engine.mk_cast(c, DEFAULTcast, ty)
}

///|
/// [interp_prf evd inj source prf] (the first one)
fn interp_prf0(
  evd : @engine.EvarMap,
  inj : EInjT,
  source : @kernel.Constr,
  prf : Prf,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let inj_source = if inj.isid {
    source
  } else {
    @kernel.mk_app(inj.inj, [source])
  }
  match prf {
    Term => {
      let target = @pretyping.compute(@library.Global::env(), evd, inj_source)
      (target, @kernel.mk_app(eq_refl(), [inj.target, target]))
    }
    Same => (inj_source, @kernel.mk_app(eq_refl(), [inj.target, inj_source]))
    Conv(trm) => (trm, eq_proof(inj.target, inj_source, trm))
    Prf(target, prf) => (target, prf)
  }
}

///|
/// [pp_prf prf] (the first one)
fn pp_prf0(prf : Prf) -> @lib.Pp raise {
  match prf {
    Term => @lib.str("Term")
    Same => @lib.str("Same")
    Conv(t) => @lib.str("Conv ") + gl_pr_constr(t)
    Prf(_, _) => @lib.str("Prf ")
  }
}

///|
/// [interp_prf evd inj source prf], with a debug message
fn interp_prf(
  evd : @engine.EvarMap,
  inj : EInjT,
  source : @kernel.Constr,
  prf : Prf,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let (t, prf2) = interp_prf0(evd, inj, source, prf)
  debug_zify(() => {
    @lib.str("interp_prf ") +
    gl_pr_constr(inj.inj) +
    @lib.str(" ") +
    gl_pr_constr(source) +
    @lib.str(" = ") +
    gl_pr_constr(t) +
    @lib.str(" by ") +
    gl_pr_constr(prf2) +
    @lib.str(" from ") +
    pp_prf0(prf) +
    @lib.fnl()
  })
  (t, prf2)
}

///|
/// [mkvar evd inj e]
fn mkvar(evd : @engine.EvarMap, inj : EInjT, e : @kernel.Constr) -> Prf {
  match inj.cstr {
    None => ()
    Some(ctr) => cstr_table_register(evd, e, ctr)
  }
  Same
}

///|
/// [pp_prf evd inj src prf] (the second one)
fn pp_prf(
  evd : @engine.EvarMap,
  inj : EInjT,
  src : @kernel.Constr,
  prf : Prf,
) -> @lib.Pp raise {
  let (t, _) = interp_prf(evd, inj, src, prf)
  gl_pr_constr(inj.inj) +
  @lib.str(" ") +
  gl_pr_constr(src) +
  @lib.str(" = ") +
  gl_pr_constr(t) +
  @lib.str(" by ") +
  (match prf {
    Term => @lib.str("Term")
    Same => @lib.str("Same")
    Conv(_) => @lib.str("Conv")
    Prf(_, p) => @lib.str("Prf ") + gl_pr_constr(p)
  })
}

///|
/// [conv_of_term evd op isid arg]
fn conv_of_term(
  evd : @engine.EvarMap,
  op : @kernel.Constr,
  isid : Bool,
  arg : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.compute(
    @library.Global::env(),
    evd,
    if isid {
      arg
    } else {
      @kernel.mk_app(op, [arg])
    },
  )
}

///|
/// [app_unop env evd src unop arg prf] (the first one)
fn app_unop0(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  _src : @kernel.Constr,
  unop : EUnOpT,
  arg : @kernel.Constr,
  prf : Prf,
) -> (@engine.EvarMap, Prf) raise {
  let cunop = unop.classify_unop
  let default = (a2 : @kernel.Constr, prf2 : @kernel.Constr) => {
    let target = @kernel.mk_app(unop.tuop, [a2])
    let (evd, h) = @pretyping.checked_appvect(env, evd, mkapp(), [
      unop.source1,
      unop.source2,
      unop.target1,
      unop.target2,
    ])
    (
      evd,
      Prf(
        target,
        @kernel.mk_app(h, [
          unop.uop,
          unop.inj1_t.inj,
          unop.inj2_t.inj,
          unop.tuop,
          unop.tuopinj,
          arg,
          a2,
          prf2,
        ]),
      ),
    )
  }
  match prf {
    Term =>
      if unop.is_construct {
        (evd, Term) // keep rebuilding
      } else {
        match cunop {
          OpInj => (evd, Conv(conv_of_term(evd, unop.uop, false, arg)))
          OpSame => (evd, Same)
          _ => {
            let (a2, prf) = interp_prf(evd, unop.inj1_t, arg, prf)
            default(a2, prf)
          }
        }
      }
    Same =>
      match cunop {
        OpSame => (evd, Same)
        OpInj => (evd, Same)
        OpConv =>
          (
            evd,
            Conv(
              @kernel.mk_app(unop.tuop, [@kernel.mk_app(unop.inj1_t.inj, [arg])]),
            ),
          )
        OpOther => {
          let (a2, prf2) = interp_prf(evd, unop.inj1_t, arg, prf)
          default(a2, prf2)
        }
      }
    Conv(a2) =>
      match cunop {
        OpSame | OpConv => (evd, Conv(@kernel.mk_app(unop.tuop, [a2])))
        OpInj => (evd, Conv(a2))
        _ => {
          let (a2, prf) = interp_prf(evd, unop.inj1_t, arg, prf)
          default(a2, prf)
        }
      }
    Prf(a2, prf2) => default(a2, prf2)
  }
}

///|
/// [app_unop env evd src unop arg prf], with a debug message
fn app_unop(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  src : @kernel.Constr,
  unop : EUnOpT,
  arg : @kernel.Constr,
  prf : Prf,
) -> (@engine.EvarMap, Prf) raise {
  let res = app_unop0(env, evd, src, unop, arg, prf)
  let (evd2, r) = res
  debug_zify(() => {
    // OCaml evaluates the operands of [++] right to left ([pp_prf] prints
    // the debug message of [interp_prf])
    let p2 = pp_prf(evd2, unop.inj2_t, src, r)
    let p1 = pp_prf(evd, unop.inj1_t, arg, prf)
    @lib.str("\napp_unop ") + p1 + @lib.str(" => ") + p2
  })
  res
}

///|
/// [app_binop env evd src binop arg1 prf1 arg2 prf2]
fn app_binop(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  _src : @kernel.Constr,
  binop : EBinOpT,
  arg1 : @kernel.Constr,
  prf1 : Prf,
  arg2 : @kernel.Constr,
  prf2 : Prf,
) -> (@engine.EvarMap, Prf) raise {
  let mk_app = (a1 : @kernel.Constr, a2 : @kernel.Constr) => {
    @kernel.mk_app(binop.tbop, [a1, a2])
  }
  let to_conv = (inj : EInjT, arg : @kernel.Constr, p : Prf) => {
    match p {
      Term => conv_of_term(evd, inj.inj, inj.isid, arg)
      Same => if inj.isid { arg } else { @kernel.mk_app(inj.inj, [arg]) }
      Conv(t) => t
      Prf(_) => raise Failure("Prf is not convertible")
    }
  }
  let default = (
    a1 : @kernel.Constr,
    prf1 : @kernel.Constr,
    a2 : @kernel.Constr,
    prf2 : @kernel.Constr,
  ) => {
    let res = mk_app(a1, a2)
    let (evd, head) = @pretyping.checked_appvect(env, evd, mkapp2(), [
      binop.source1,
      binop.source2,
      binop.source3,
      binop.target1,
      binop.target2,
      binop.target3,
    ])
    let prf = @kernel.mk_app(head, [
      binop.bop,
      binop.inj1.inj,
      binop.inj2.inj,
      binop.inj3.inj,
      binop.tbop,
      binop.tbopinj,
      arg1,
      a1,
      prf1,
      arg2,
      a2,
      prf2,
    ])
    (evd, Prf(res, prf))
  }
  match (binop.classify_binop, prf1, prf2) {
    (OpSame, Same, Same) => (evd, Same)
    (OpSame, Term, Same) | (OpSame, Same, Term) => (evd, Same)
    (OpSame, Term | Same | Conv(_), Term | Same | Conv(_)) => {
      let t1 = to_conv(binop.inj1, arg1, prf1)
      let t2 = to_conv(binop.inj1, arg2, prf2)
      (evd, Conv(mk_app(t1, t2)))
    }
    _ => {
      let (a1, prf1) = interp_prf(evd, binop.inj1, arg1, prf1)
      let (a2, prf2) = interp_prf(evd, binop.inj2, arg2, prf2)
      default(a1, prf1, a2, prf2)
    }
  }
}

///|
/// [typed_constr]
priv struct TypedConstr {
  constr : @kernel.Constr
  typ : @kernel.Constr
  inj : EInjT
}

///|
/// [arrow]: the term [fun (x:Prop) (y : Prop) => x -> y]
let arrow : @kernel.Constr = @engine.mk_lambda(
  name("x"),
  @engine.mk_prop,
  @engine.mk_lambda(
    name("y"),
    @engine.mk_prop,
    @engine.mk_prod(
      { name: Anonymous, relevance: Relevant, },
      @engine.mk_rel(2),
      @engine.mk_rel(2),
    ),
  ),
)

///|
/// [is_prop env sigma term]
fn is_prop(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> Bool raise {
  let sort = @pretyping.get_sort_of(env, sigma, term)
  @engine.ESorts::is_prop(sigma, sort)
}

///|
/// [is_arrow env evd a p1 p2]
fn is_arrow(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  a : @kernel.BinderAnnot,
  p1 : @kernel.Constr,
  p2 : @kernel.Constr,
) -> Bool raise {
  is_prop(env, evd, p1) &&
  is_prop(@engine.push_rel(LocalAssum(a, p1), env), evd, p2) &&
  (a.name is Anonymous || @engine.Vars::noccurn(evd, 1, p2))
}

///|
/// [get_operator barrow env evd e]: [e] as an application [(c a)] where
/// [c] is the head symbol and [a] the array of arguments, and whether [e]
/// is a constant; [(x -> y)] is [(arrow x y)] when [barrow].
fn get_operator(
  barrow : Bool,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  e : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr], Bool) raise {
  let e2 = @engine.whd_evar(evd, e)
  match @engine.kind(evd, e2) {
    Prod(a, p1, p2) =>
      if barrow && is_arrow(env, evd, a, p1, p2) {
        (arrow, [p1, p2], false)
      } else {
        raise @clib.NotFound
      }
    App(c, a) => {
      let c2 = @engine.whd_evar(evd, c)
      match @engine.kind(evd, c2) {
        // e.g. Z0, Z.pos | e.g. Z.max | e.g. projections | e.g. eq
        Construct(_) | Const(_) | Proj(_) | Lambda(_) | Ind(_) => (c2, a, false)
        _ => raise @clib.NotFound
      }
    }
    Const(_) => (e2, [], false)
    Construct(_) => (e2, [], true)
    Int(_) | Float(_) => (e2, [], true)
    _ => raise @clib.NotFound
  }
}

///|
/// [decompose_app env evd e]
fn decompose_app(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  e : @kernel.Constr,
) -> (@kernel.Constr, Array[@kernel.Constr]) raise {
  match @engine.kind(evd, e) {
    Prod(a, p1, p2) if is_arrow(env, evd, a, p1, p2) => (arrow, [p1, p2])
    App(c, a) => (c, a)
    _ => (@engine.whd_evar(evd, e), [])
  }
}

///|
/// ['op propop]
#warnings("-unused_field-unused_constructor")
priv struct PropOpR[Op] {
  op : Op
  op_constr : @kernel.Constr
  op_iff : @kernel.Constr
}

///|
/// [mk_propop op c1 c2]
fn[Op] mk_propop(
  op : Op,
  c1 : @kernel.Constr,
  c2 : @kernel.Constr,
) -> PropOpR[Op] {
  { op, op_constr: c1, op_iff: c2, }
}

///|
/// [prop_binop]
#warnings("-unused_field-unused_constructor")
priv enum PropBinop {
  AND
  OR
  IFF
  IMPL
}

///|
/// [prop_unop]
#warnings("-unused_field-unused_constructor")
priv enum PropUnop {
  NOT
}

///|
/// [prop_op]
priv enum PropOpKind {
  BINOP(PropOpR[PropBinop], @kernel.Constr, @kernel.Constr)
  UNOP(PropOpR[PropUnop], @kernel.Constr)
  OTHEROP(@kernel.Constr, Array[@kernel.Constr])
}

///|
/// [classify_prop env evd e]
fn classify_prop(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  e : @kernel.Constr,
) -> PropOpKind raise {
  match @engine.kind(evd, e) {
    Prod(a, p1, p2) if is_arrow(env, evd, a, p1, p2) =>
      BINOP(mk_propop(IMPL, arrow, op_impl_morph()), p1, p2)
    App(c, a) =>
      match a.length() {
        1 =>
          if @engine.eq_constr_nounivs(evd, op_not(), c) {
            UNOP(mk_propop(NOT, c, op_not_morph()), a[0])
          } else {
            OTHEROP(c, a)
          }
        2 =>
          if @engine.eq_constr_nounivs(evd, op_and(), c) {
            BINOP(mk_propop(AND, c, op_and_morph()), a[0], a[1])
          } else if @engine.eq_constr_nounivs(evd, op_or(), c) {
            BINOP(mk_propop(OR, c, op_or_morph()), a[0], a[1])
          } else if @engine.eq_constr_nounivs(evd, op_iff(), c) {
            BINOP(mk_propop(IFF, c, op_iff_morph()), a[0], a[1])
          } else {
            OTHEROP(c, a)
          }
        _ => OTHEROP(c, a)
      }
    _ => OTHEROP(e, [])
  }
}

///|
/// [check_target_inj evd inj d]
fn check_target_inj(evd : @engine.EvarMap, inj : EInjT?, d : DeclKind) -> Bool {
  match (inj, target_inj(d)) {
    (None, _) => true
    (Some(_), None) => false
    (Some(i1), Some(i2)) => eq_inj(evd, i1, i2)
  }
}

///|
/// [score]
#derive(Eq)
priv enum Score {
  FullMatch
  PartialMatch
  NoMatch
}

///|
/// [le_score s1 s2]
fn le_score(s1 : Score, s2 : Score) -> Bool {
  match (s1, s2) {
    (_, FullMatch) => true
    (FullMatch, _) => false
    (_, PartialMatch) => true
    (PartialMatch, _) => false
    (NoMatch, NoMatch) => true
  }
}

///|
/// [score_operator pref evd d]
fn score_operator(
  pref : @kernel.Constr,
  evd : @engine.EvarMap,
  d : DeclKind,
) -> Score {
  match d {
    BinRel(d) =>
      if @engine.eq_constr_e(evd, pref, d.deriv.target) {
        FullMatch
      } else {
        NoMatch
      }
    BinOp(d) =>
      match
        (
          @engine.eq_constr_e(evd, pref, d.deriv.target1),
          @engine.eq_constr_e(evd, pref, d.deriv.target2),
        ) {
        (false, false) => NoMatch
        (false, true) | (true, false) => PartialMatch
        (true, true) => FullMatch
      }
    UnOp(d) =>
      if @engine.eq_constr_e(evd, pref, d.deriv.target1) {
        FullMatch
      } else {
        NoMatch
      }
    CstOp(_) => FullMatch
    _ => FullMatch
  }
}

///|
/// [match_operator pref env evd hd args inj (t, d)]: [hd] is the head
/// operator of [t]; if [t = OtherTerm _], then [t = hd]; if [t =
/// Application _], the relevant number of arguments is extracted from
/// [args] and checked for convertibility. The match is scored by
/// [score_operator pref].
fn match_operator(
  pref : @kernel.Constr,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  hd : @kernel.Constr,
  args : Array[@kernel.Constr],
  inj : EInjT?,
  td : (TermKind, DeclKind),
) -> (Score, (DeclKind, @kernel.Constr))? raise {
  let (t, d) = td
  let decomp = (s : Score, t : @kernel.Constr, i : Int32) => {
    let n = args.length()
    let t2 = @kernel.mk_app(hd, array_sub(args, 0, n - i))
    if is_convertible(env, evd, t2, t) {
      Some((s, (d, t)))
    } else {
      None
    }
  }
  if check_target_inj(evd, inj, d) {
    let s = score_operator(pref, evd, d)
    match t {
      OtherTerm(t) => Some((s, (d, t)))
      Application(t) =>
        match d {
          CstOp(_) => decomp(s, t, 0)
          UnOp(_) => decomp(s, t, 1)
          BinOp(_) => decomp(s, t, 2)
          BinRel(_) => decomp(s, t, 2)
          PropOp(_) => decomp(s, t, 2)
          PropUnOp(_) => decomp(s, t, 1)
          _ => None
        }
    }
  } else {
    None
  }
}

///|
/// [find_best p l]: the first element of [l] whose result by [p] is a
/// [FullMatch], otherwise the first one with the best score
/// ([@clib.NotFound] if there is none).
fn[A, R] find_best(p : (A) -> (Score, R)? raise, l : @list.List[A]) -> R raise {
  // [best s r v]
  fn best(s : Score, r : R, v : (Score, R)?) -> (Score, R)? {
    match v {
      None => Some((s, r))
      Some((s2, _)) => if le_score(s, s2) { v } else { Some((s, r)) }
    }
  }

  // [get_result v]
  fn get_result(v : (Score, R)?) -> R raise {
    match v {
      None => raise @clib.NotFound
      Some((_, r)) => r
    }
  }

  // [find res l]
  fn find(res : (Score, R)?, l : @list.List[A]) -> R raise {
    match l {
      Empty => get_result(res)
      More(e, tail=l) =>
        match p(e) {
          None => find(res, l)
          Some((s2, r2)) =>
            if s2 == FullMatch {
              r2
            } else {
              find(best(s2, r2, res), l)
            }
        }
    }
  }

  find(None, l)
}

///|
/// [pp_trans_expr env evd e res]
fn pp_trans_expr(
  _env : @kernel.Env,
  evd : @engine.EvarMap,
  e : TypedConstr,
  res : Prf,
) -> Prf raise {
  debug_zify(() => @lib.str("\ntrans_expr ") + pp_prf(evd, e.inj, e.constr, res))
  res
}

///|
/// [trans_expr dtyp env evd e] (the first, recursive one)
fn trans_expr0(
  dtyp : @kernel.Constr,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  e : TypedConstr,
) -> (@engine.EvarMap, Prf) raise {
  let inj = e.inj
  let e = e.constr
  try {
    let (c, a, is_constant) = get_operator(false, env, evd, e)
    if is_constant {
      (evd, Term)
    } else {
      let (k, _) = find_best(
        x => match_operator(dtyp, env, evd, c, a, Some(inj), x),
        cmap_find_all(env, evd, c, table_cache.val),
      )
      let n = a.length()
      match k {
        CstOp({ deriv: c2, .. }) =>
          if c2.is_construct {
            (evd, Term)
          } else {
            (evd, Prf(c2.cst, c2.cstinj))
          }
        UnOp({ deriv: unop, .. }) => {
          let (evd, prf) = trans_expr0(dtyp, env, evd, {
            constr: aget(a, n - 1),
            typ: unop.source1,
            inj: unop.inj1_t,
          })
          app_unop(env, evd, e, unop, aget(a, n - 1), prf)
        }
        BinOp({ deriv: binop, .. }) => {
          let (evd, prf1) = trans_expr0(dtyp, env, evd, {
            constr: aget(a, n - 2),
            typ: binop.source1,
            inj: binop.inj1,
          })
          let (evd, prf2) = trans_expr0(dtyp, env, evd, {
            constr: aget(a, n - 1),
            typ: binop.source2,
            inj: binop.inj2,
          })
          app_binop(
            env,
            evd,
            e,
            binop,
            aget(a, n - 2),
            prf1,
            aget(a, n - 1),
            prf2,
          )
        }
        _ => (evd, mkvar(evd, inj, e))
      }
    }
  } catch {
    err =>
      match @lib.Loc::strip(err) {
        @clib.NotFound | @kernel.DestKO => (evd, mkvar(evd, inj, e))
        _ => raise err
      }
  }
}

///|
/// [trans_expr dtyp env evd e]
fn trans_expr(
  dtyp : @kernel.Constr,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  e : TypedConstr,
) -> (@engine.EvarMap, Prf) raise {
  try {
    let (evd, prf) = trans_expr0(dtyp, env, evd, e)
    (evd, pp_trans_expr(env, evd, e, prf))
  } catch {
    err if @lib.Loc::strip(err) is @clib.NotFound =>
      @lib.user_err(
        @lib.str("Missing injection for type ") +
        @printing.pr_leconstr_env(env, evd, e.typ),
      )
    err => raise err
  }
}

///|
/// [prfp]
priv enum Prfp {
  /// Proof of the transformed proposition
  TProof(@kernel.Constr, @kernel.Constr)
  /// The transformed proposition is convertible
  CProof(@kernel.Constr)
  /// The transformed proposition is identical
  IProof
}

///|
/// [pp_prfp]
fn pp_prfp(p : Prfp) -> @lib.Pp raise {
  match p {
    TProof(t, prf) =>
      @lib.str("TProof ") +
      gl_pr_constr(t) +
      @lib.str(" by ") +
      gl_pr_constr(prf)
    CProof(t) => @lib.str("CProof ") + gl_pr_constr(t)
    IProof => @lib.str("IProof")
  }
}

///|
/// [trans_binrel env evd src rop a1 prf1 a2 prf2] (the first one)
fn trans_binrel0(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  _src : @kernel.Constr,
  rop : EBinRelT,
  a1 : @kernel.Constr,
  prf1 : Prf,
  a2 : @kernel.Constr,
  prf2 : Prf,
) -> (@engine.EvarMap, Prfp) raise {
  match (rop.classify_rel, prf1, prf2) {
    (OpSame, Same, Same) => (evd, IProof)
    (OpSame | OpConv, Conv(t1), Conv(t2)) =>
      (evd, CProof(@kernel.mk_app(rop.tbrel, [t1, t2])))
    (OpSame | OpConv, Same | Term | Conv(_), Same | Term | Conv(_)) => {
      let (a1_, _) = interp_prf(evd, rop.inj, a1, prf1)
      let (a2_, _) = interp_prf(evd, rop.inj, a2, prf2)
      (evd, CProof(@kernel.mk_app(rop.tbrel, [a1_, a2_])))
    }
    _ => {
      let (a1_, prf1) = interp_prf(evd, rop.inj, a1, prf1)
      let (a2_, prf2) = interp_prf(evd, rop.inj, a2, prf2)
      // XXX (upstream) do we need to check more of this application or
      // check other applications? This one found necessary in #16803
      let (evd, h) = @pretyping.checked_appvect(env, evd, mkrel(), [
        rop.source,
        rop.target,
      ])
      (
        evd,
        TProof(
          @kernel.mk_app(rop.tbrel, [a1_, a2_]),
          @kernel.mk_app(h, [
            rop.brel,
            rop.inj.inj,
            rop.tbrel,
            rop.brelinj,
            a1,
            a1_,
            prf1,
            a2,
            a2_,
            prf2,
          ]),
        ),
      )
    }
  }
}

///|
/// [trans_binrel env evd src rop a1 prf1 a2 prf2], with a debug message
fn trans_binrel(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  src : @kernel.Constr,
  rop : EBinRelT,
  a1 : @kernel.Constr,
  prf1 : Prf,
  a2 : @kernel.Constr,
  prf2 : Prf,
) -> (@engine.EvarMap, Prfp) raise {
  let (evd, res) = trans_binrel0(env, evd, src, rop, a1, prf1, a2, prf2)
  debug_zify(() => @lib.str("\ntrans_binrel ") + pp_prfp(res))
  (evd, res)
}

///|
/// [mkprf t p] (the first one)
fn mkprf0(
  t : @kernel.Constr,
  p : Prfp,
) -> (@kernel.Constr, @kernel.Constr) raise {
  match p {
    IProof => (t, @kernel.mk_app(iff_refl(), [t]))
    CProof(t2) => {
      // the arguments of [mkApp] are evaluated before its head
      let prf = eq_proof(@engine.mk_prop, t, t2)
      (t2, @kernel.mk_app(eq_iff(), [t, t2, prf]))
    }
    TProof(t2, p) => (t2, p)
  }
}

///|
/// [mkprf t p], with a debug message
fn mkprf(
  t : @kernel.Constr,
  p : Prfp,
) -> (@kernel.Constr, @kernel.Constr) raise {
  let (t2, p) = mkprf0(t, p)
  debug_zify(() => {
    @lib.str("mkprf ") +
    gl_pr_constr(t) +
    @lib.str(" <-> ") +
    gl_pr_constr(t2) +
    @lib.str(" by ") +
    gl_pr_constr(p)
  })
  (t2, p)
}

///|
/// [trans_bin_prop op_constr op_iff t1 p1 t2 p2] (the first one)
fn trans_bin_prop0(
  op_constr : @kernel.Constr,
  op_iff : @kernel.Constr,
  t1 : @kernel.Constr,
  p1 : Prfp,
  t2 : @kernel.Constr,
  p2 : Prfp,
) -> Prfp raise {
  match (p1, p2) {
    (IProof, IProof) => IProof
    (CProof(t1_), IProof) => CProof(@kernel.mk_app(op_constr, [t1_, t2]))
    (IProof, CProof(t2_)) => CProof(@kernel.mk_app(op_constr, [t1, t2_]))
    (CProof(t1_), CProof(t2_)) => CProof(@kernel.mk_app(op_constr, [t1_, t2_]))
    _ => {
      let (t1_, p1) = mkprf(t1, p1)
      let (t2_, p2) = mkprf(t2, p2)
      TProof(
        @kernel.mk_app(op_constr, [t1_, t2_]),
        @kernel.mk_app(op_iff, [t1, t2, t1_, t2_, p1, p2]),
      )
    }
  }
}

///|
/// [trans_bin_prop op_constr op_iff t1 p1 t2 p2], with a debug message
fn trans_bin_prop(
  op_constr : @kernel.Constr,
  op_iff : @kernel.Constr,
  t1 : @kernel.Constr,
  p1 : Prfp,
  t2 : @kernel.Constr,
  p2 : Prfp,
) -> Prfp raise {
  let prf = trans_bin_prop0(op_constr, op_iff, t1, p1, t2, p2)
  debug_zify(() => pp_prfp(prf))
  prf
}

///|
/// [trans_un_prop op_constr op_iff p1 prf1]
fn trans_un_prop(
  op_constr : @kernel.Constr,
  op_iff : @kernel.Constr,
  p1 : @kernel.Constr,
  prf1 : Prfp,
) -> Prfp {
  match prf1 {
    IProof => IProof
    CProof(p1_) => CProof(@kernel.mk_app(op_constr, [p1_]))
    TProof(p1_, prf) =>
      TProof(
        @kernel.mk_app(op_constr, [p1_]),
        @kernel.mk_app(op_iff, [p1, p1_, prf]),
      )
  }
}

///|
/// [trans_prop dtyp env evd e]
fn trans_prop(
  dtyp : @kernel.Constr,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  e : @kernel.Constr,
) -> (@engine.EvarMap, Prfp) raise {
  match classify_prop(env, evd, e) {
    BINOP({ op_constr, op_iff, .. }, p1, p2) => {
      let (evd, prf1) = trans_prop(dtyp, env, evd, p1)
      let (evd, prf2) = trans_prop(dtyp, env, evd, p2)
      (evd, trans_bin_prop(op_constr, op_iff, p1, prf1, p2, prf2))
    }
    UNOP({ op_constr, op_iff, .. }, p1) => {
      let (evd, prf1) = trans_prop(dtyp, env, evd, p1)
      (evd, trans_un_prop(op_constr, op_iff, p1, prf1))
    }
    OTHEROP(c, a) =>
      try {
        let (k, _) = find_best(
          x => match_operator(dtyp, env, evd, c, a, None, x),
          cmap_find_all(env, evd, c, table_cache.val),
        )
        let n = a.length()
        match k {
          BinRel({ decl: _, deriv: rop, }) => {
            let (evd, a1) = trans_expr(dtyp, env, evd, {
              constr: aget(a, n - 2),
              typ: rop.source,
              inj: rop.inj,
            })
            let (evd, a2) = trans_expr(dtyp, env, evd, {
              constr: aget(a, n - 1),
              typ: rop.source,
              inj: rop.inj,
            })
            trans_binrel(
              env,
              evd,
              e,
              rop,
              aget(a, n - 2),
              a1,
              aget(a, n - 1),
              a2,
            )
          }
          _ => (evd, IProof)
        }
      } catch {
        err =>
          match @lib.Loc::strip(err) {
            @clib.NotFound | @kernel.DestKO => (evd, IProof)
            _ => raise err
          }
      }
  }
}

///|
/// [trans_check_prop dtyp env evd t]
fn trans_check_prop(
  dtyp : @kernel.Constr,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@engine.EvarMap, Prfp?) raise {
  if is_prop(env, evd, t) {
    let (evd, p) = trans_prop(dtyp, env, evd, t)
    (evd, Some(p))
  } else {
    (evd, None)
  }
}

///|
/// [get_hyp_typ decl]
fn get_hyp_typ(decl : @kernel.NamedDecl) -> (String, @kernel.Constr) {
  match decl {
    NLocalDef(h, _, _, ty) | NLocalAssum(h, _, ty) => (h, ty)
  }
}

///|
/// [trans_hyps dtyp env evd l]
fn trans_hyps(
  dtyp : @kernel.Constr,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  l : @list.List[@kernel.NamedDecl],
) -> (@engine.EvarMap, @list.List[(String, @kernel.Constr, Prfp)]) raise {
  l.fold(init=(evd, @list.List([])), (acc, decl) => {
    let (evd, acc) = acc
    let (h, ty) = get_hyp_typ(decl)
    match trans_check_prop(dtyp, env, evd, ty) {
      (evd, None) => (evd, acc)
      (evd, Some(p2)) => (evd, acc.prepend((h, ty, p2)))
    }
  })
}

///|
/// [trans_hyp h t0 prfp]
fn trans_hyp(
  h : String,
  t0 : @kernel.Constr,
  prfp : Prfp,
) -> @engine.Tactic[Unit] raise {
  debug_zify(() => @lib.str("trans_hyp: ") + pp_prfp(prfp) + @lib.fnl())
  match prfp {
    IProof => @tactics.tcl_idtac() // Should detect before
    CProof(t2) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let evd = gl.sigma()
        let t2 = @pretyping.nf_betaiota(env, evd, t2)
        @tactics.change_in_hyp(
          check=true,
          None,
          @tactics.make_change_arg(t2),
          (h, InHypTypeOnly),
        )
      })
    TProof(t2, prf) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let evd = gl.sigma()
        let target = @pretyping.nf_betaiota(env, evd, t2)
        let h2 = @tactics.fresh_id_in_env(
          @sorted_set.SortedSet::empty(),
          h,
          env,
        )
        let prf = @kernel.mk_app(rew_iff(), [t0, target, prf, @engine.mk_var(h)])
        @tactics.tcl_then(
          @tactics.pose_proof(Name(h2), prf),
          @tactics.tcl_try(
            @tactics.tcl_then(
              @tactics.clear(@list.List([h])),
              @tactics.rename_hyp(@list.List([(h2, h)])),
            ),
          ),
        )
      })
  }
}

///|
/// [trans_concl prfp]
fn trans_concl(prfp : Prfp) -> @engine.Tactic[Unit] raise {
  debug_zify(() => @lib.str("trans_concl: ") + pp_prfp(prfp) + @lib.fnl())
  match prfp {
    IProof => @tactics.tcl_idtac()
    CProof(t) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let evd = gl.sigma()
        let t2 = @pretyping.nf_betaiota(env, evd, t)
        @tactics.change_concl(t2)
      })
    TProof(_, prf) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let evd = gl.sigma()
        let typ = get_type_of(env, evd, prf)
        match @engine.kind(evd, typ) {
          App(_, a) if a.length() == 2 =>
            @tactics.apply(@kernel.mk_app(rew_iff_rev(), [a[0], a[1], prf]))
          _ => @lib.anomaly(@lib.str("zify cannot transform conclusion"))
        }
      })
  }
}

///|
/// [tclTHENOpt e tac tac']
fn tcl_then_opt(
  e : Prfp?,
  tac : (Prfp) -> @engine.Tactic[Unit] raise,
  tac2 : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] raise {
  match e {
    None => tac2
    Some(e2) => @tactics.tcl_then(tac(e2), tac2)
  }
}

///|
/// [elim_binding x t ty]
fn elim_binding(
  x : String,
  t : @kernel.Constr,
  ty : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let h = @tactics.fresh_id_in_env(
      @sorted_set.SortedSet::empty(),
      @engine.add_prefix("heq_", x),
      env,
    )
    @tactics.tcl_then(
      @tactics.pose_proof(Name(h), eq_proof(ty, @engine.mk_var(x), t)),
      @tactics.tcl_try(@tactics.clear_body(@list.List([x]))),
    )
  })
}

///|
/// [do_let tac h]
fn do_let(
  tac : (String, @kernel.Constr, @kernel.Constr) -> @engine.Tactic[Unit] raise,
  h : @kernel.NamedDecl,
) -> @engine.Tactic[Unit] {
  match h {
    NLocalAssum(_) => @tactics.tcl_idtac()
    NLocalDef(id, _, t, ty) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let evd = gl.sigma()
        try {
          let x = id
          ignore(
            {
              let eq = eq()
              find_best(
                y => {
                  match_operator(
                    // (* eq ??? *) (upstream)
                    eq,
                    env,
                    evd,
                    eq,
                    [ty, @engine.mk_var(x), t],
                    None,
                    y,
                  )
                },
                cmap_find_all(env, evd, eq, table_cache.val),
              )
            },
          )
          tac(x, t, ty)
        } catch {
          e if @lib.Loc::strip(e) is @clib.NotFound => @tactics.tcl_idtac()
          e => raise e
        }
      })
  }
}

///|
/// [iter_let_aux tac]
fn iter_let_aux(
  tac : (String, @kernel.Constr, @kernel.Constr) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sign = env.named_context()
    init_cache()
    @tactics.tcl_map(h => do_let(tac, h), sign)
  })
}

///|
/// [iter_let tac]: applies the Ltac function [tac] to [x], [t] and [ty]
/// for each local definition [x := t : ty] whose type has an equality
/// declared with [Add Zify BinRel].
pub fn iter_let(tac : @ltac.TacValue) -> @engine.Tactic[Unit] {
  iter_let_aux((id, t, ty) => {
    @ltac.Value::apply(
      tac,
      @list.List([
        @ltac.Value::of_constr(@engine.mk_var(id)),
        @ltac.Value::of_constr(t),
        @ltac.Value::of_constr(ty),
      ]),
    )
  })
}

///|
/// [elim_let]: replaces the local definitions [x := t : ty] (as
/// [iter_let]) by a hypothesis [heq_x : x = t].
pub fn elim_let() -> @engine.Tactic[Unit] {
  iter_let_aux((x, t, ty) => elim_binding(x, t, ty))
}

///|
/// [tify_op ty]: the translation of the goal towards the type [ty] (the
/// operators whose target is [ty] are preferred, see [score_operator]).
pub fn tify_op(ty : @kernel.GlobRef) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    @library.check_required_library(["Stdlib", "micromega", "ZifyClasses"])
    init_cache()
    let evd = gl.sigma()
    let env = gl.env()
    let sign = @engine.named_context(env)
    let dtyp = @engine.constr_of_monomorphic_global(env, ty)
    let (evd, concl) = trans_check_prop(dtyp, env, evd, gl.concl())
    let (evd, hyps) = trans_hyps(dtyp, env, evd, sign)
    let l = cstr_table_get()
    // the arguments are evaluated right to left: the tactic on the
    // hypotheses is built (and its debug messages printed) before the one
    // on the conclusion
    let gen = gen_cstr(l)
    let tac_hyps = @tactics.tcl_thenlist(
      hyps.rev_map(hpt => trans_hyp(hpt.0, hpt.1, hpt.2)),
    )
    let tac = tcl_then_opt(
      concl,
      p => trans_concl(p),
      @tactics.tcl_then(tac_hyps, gen),
    )
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(evd), tac)
  })
}

///|
/// [zify_op ()]: [tify_op (Lazy.force rocq_Z)].
pub fn zify_op() -> @engine.Tactic[Unit] raise {
  tify_op(rocq_z())
}

///|
/// [pscript]
priv enum PScript {
  Set(String, @kernel.Constr)
  Pose(String, @kernel.Constr)
}

///|
/// [spec_env]
priv struct SpecEnv {
  map : @sorted_map.SortedMap[ZConstrKey, String]
  spec_name : String
  term_name : String
  fresh : @engine.Subscript
  proofs : @list.List[PScript]
}

///|
/// [register_constr senv c thm] (of the [spec_env])
fn spec_register_constr(
  senv : SpecEnv,
  c : @kernel.Constr,
  thm : @kernel.Constr,
) -> (@kernel.Constr, SpecEnv) {
  let tname = @engine.add_subscript(senv.term_name, senv.fresh)
  let sname = @engine.add_subscript(senv.spec_name, senv.fresh)
  (
    @engine.mk_var(tname),
    {
      map: senv.map.insert(ZConstrKey(c), tname),
      spec_name: senv.spec_name,
      term_name: senv.term_name,
      fresh: senv.fresh.succ(),
      proofs: senv.proofs.prepend(Pose(sname, thm)).prepend(Set(tname, c)),
    },
  )
}

///|
/// [fresh_subscript env]: the successor of the largest subscript of the
/// names of the context.
fn fresh_subscript(env : @kernel.Env) -> @engine.Subscript {
  let ctx = env.named_context_val().ids()
  ctx
  .fold(init=@engine.subscript_zero, (s, id) => {
    let (_, s2) = @engine.get_subscript(id)
    let cmp = Compare::compare(s, s2)
    if cmp == 0 {
      s
    } else if cmp < 0 {
      s2
    } else {
      s
    }
  })
  .succ()
}

///|
/// [init_env sname tname s]
fn init_env(sname : String, tname : String, s : @engine.Subscript) -> SpecEnv {
  {
    map: @sorted_map.SortedMap::empty(),
    spec_name: sname,
    term_name: tname,
    fresh: s,
    proofs: @list.List([]),
  }
}

///|
/// [spec_of_term env evd senv t]
fn spec_of_term(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  senv : SpecEnv,
  t : @kernel.Constr,
) -> (@kernel.Constr, SpecEnv) raise {
  // [get_name t env] looks [t] up in the map of [senv] (its second
  // argument is ignored, as upstream)
  let get_name = (t : @kernel.Constr) => {
    match senv.map.get(ZConstrKey(t)) {
      Some(id) => @engine.mk_var(id)
      None => t
    }
  }
  let (c, a) = decompose_app(env, evd, t)
  if a.length() == 0 {
    // the term cannot be decomposed
    (get_name(t), senv)
  } else {
    // recursively analyse the sub-terms ([Array.fold_right])
    let mut l : @list.List[@kernel.Constr] = @list.List([])
    let mut senv1 = senv
    for i = a.length() - 1; i >= 0; i = i - 1 {
      let (r, s) = spec_of_term(env, evd, senv1, a[i])
      l = l.prepend(r)
      senv1 = s
    }
    let a2 = l.to_array()
    let t2 = @kernel.mk_app(c, a2)
    match senv1.map.get(ZConstrKey(t2)) {
      Some(id) => (@engine.mk_var(id), senv1)
      None =>
        try {
          match cmap_find(env, evd, c, specs_cache.val).1 {
            UnOpSpec(s) | BinOpSpec(s) => {
              let thm = @kernel.mk_app(s.deriv.spec, a2)
              spec_register_constr(senv1, t2, thm)
            }
            _ => (get_name(t2), senv1)
          }
        } catch {
          err =>
            match @lib.Loc::strip(err) {
              @clib.NotFound | @kernel.DestKO => (t2, senv1)
              _ => raise err
            }
        }
    }
  }
}

///|
/// [interp_pscript s]
fn interp_pscript(s : PScript) -> @engine.Tactic[Unit] {
  match s {
    Set(id, c) =>
      @tactics.tcl_then(
        @tactics.letin_tac(None, Name(id), c, None, {
          onhyps: None,
          concl_occs: AllOccurrences,
        }),
        @tactics.tcl_try(@tactics.clear_body(@list.List([id]))),
      )
    Pose(id, c) => @tactics.pose_proof(Name(id), c)
  }
}

///|
/// [interp_pscripts l]
fn interp_pscripts(l : @list.List[PScript]) -> @engine.Tactic[Unit] {
  match l {
    Empty => @tactics.tcl_idtac()
    More(s, tail=l) => @tactics.tcl_then(interp_pscript(s), interp_pscripts(l))
  }
}

///|
/// [spec_of_hyps]
fn spec_of_hyps() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let concl = gl.concl()
    let evd = gl.sigma()
    let terms = @engine.named_context(env)
      .map(decl => decl.get_type())
      .prepend(concl)
    let s = fresh_subscript(env)
    let senv = terms.fold(init=init_env("H", "z", s), (acc, t) => {
      spec_of_term(env, evd, acc, t).1
    })
    interp_pscripts(senv.proofs.rev())
  })
}

///|
/// [iter_specs]: [zify_iter_specs].
pub fn iter_specs() -> @engine.Tactic[Unit] {
  spec_of_hyps()
}

///|
/// [find_hyp evd t l]
fn find_hyp(
  evd : @engine.EvarMap,
  t : @kernel.Constr,
  l : @list.List[(String, @kernel.Constr)],
) -> @kernel.Constr? {
  match l.find(ht => @engine.eq_constr_e(evd, t, ht.1)) {
    Some((h, _)) => Some(@engine.mk_var(h))
    None => None
  }
}

///|
/// [find_proof evd t l]
fn find_proof(
  evd : @engine.EvarMap,
  t : @kernel.Constr,
  l : @list.List[@kernel.NamedDecl],
) -> @kernel.Constr? raise {
  if @engine.eq_constr_e(evd, t, op_true()) {
    Some(op_i())
  } else {
    let l = l.map(decl => (decl.id(), decl.get_type()))
    find_hyp(evd, t, l)
  }
}

///|
/// [sat_constr env evd hyps (sub, taclist, prfs) c d]: [(sub', taclist',
/// prfs')] where [sub'] is a fresh subscript obtained from [sub],
/// [taclist'] is [taclist] with the pose of the lemma [d] applied to [c],
/// [prfs'] the types of the posed lemmas (threaded to avoid duplicates).
fn sat_constr(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  hyps : @list.List[@kernel.NamedDecl],
  acc : (
    @engine.Subscript,
    @list.List[@engine.Tactic[Unit]],
    @list.List[(String, @kernel.Constr)],
  ),
  c : @kernel.Constr,
  d : ESatT,
) -> (
  @engine.Subscript,
  @list.List[@engine.Tactic[Unit]],
  @list.List[(String, @kernel.Constr)],
) raise {
  let (sub, taclist, prfs) = acc
  match @engine.kind(evd, c) {
    App(_, args) =>
      if args.length() == 2 {
        let h1 = @pretyping.cbv_beta(
          env,
          evd,
          @kernel.mk_app(d.parg1, [args[0]]),
        )
        let h2 = @pretyping.cbv_beta(
          env,
          evd,
          @kernel.mk_app(d.parg2, [args[1]]),
        )
        let n = @engine.add_subscript("__sat", sub)
        // [match (find_proof evd h1 hyps, find_proof evd h2 hyps) with]:
        // the scrutinee of a match on a tuple is evaluated from the left
        let fp1 = find_proof(evd, h1, hyps)
        let fp2 = find_proof(evd, h2, hyps)
        let trm = match (fp1, fp2) {
          (Some(h1), Some(h2)) =>
            @kernel.mk_app(d.satOK, [args[0], args[1], h1, h2])
          (Some(h1), _) => @kernel.mk_app(d.satOK, [args[0], args[1], h1])
          _ => @kernel.mk_app(d.satOK, [args[0], args[1]])
        }
        let rtrm = @pretyping.cbv_beta(env, evd, trm)
        let typ = @pretyping.get_type_of(env, evd, rtrm)
        match find_hyp(evd, typ, prfs) {
          None =>
            (
              sub.succ(),
              taclist.prepend(@tactics.pose_proof(Name(n), rtrm)),
              prfs.prepend((n, typ)),
            )
          Some(_) => (sub, taclist, prfs)
        }
      } else {
        (sub, taclist, prfs)
      }
    _ => (sub, taclist, prfs)
  }
}

///|
/// [get_all_sat env evd c]
fn get_all_sat(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  c : @kernel.Constr,
) -> @list.List[Decl[ESatT]] raise {
  let l = cmap_find_all(env, evd, c, saturate_cache.val) catch {
    err =>
      match @lib.Loc::strip(err) {
        @kernel.DestKO | @clib.NotFound => @list.List([])
        _ => raise err
      }
  }
  l.fold(init=@list.List([]), (acc, e) => {
    match e {
      (_, Saturate(s)) => acc.prepend(s)
      _ => acc
    }
  })
}

///|
/// [saturate]: [zify_saturate].
pub fn saturate() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    init_cache()
    let table : ZHashtbl[ESatT] = ZHashtbl::create(20)
    let concl = gl.concl()
    let env = gl.env()
    let hyps = @engine.named_context(env)
    let evd = gl.sigma()
    fn sat(t : @kernel.Constr) -> Unit raise {
      match @engine.kind(evd, t) {
        App(c, args) => {
          sat(c)
          args.each(sat)
          if args.length() == 2 {
            let ds = get_all_sat(env, evd, c)
            if ds.is_empty() || table.mem(t) {
              ()
            } else {
              ds.each(x => table.add(t, x.deriv))
            }
          }
        }
        Prod(a, t1, t2) if a.name is Anonymous => {
          sat(t1)
          sat(t2)
        }
        _ => ()
      }
    }

    // collect all the potential saturation lemmas
    sat(concl)
    hyps.each(decl => sat(decl.get_type()))
    let s0 = fresh_subscript(env)
    let (_, tacs, _) = table.fold(
      (c, d, acc) => sat_constr(env, evd, hyps, acc, c, d),
      (s0, @list.List([]), @list.List([])),
    )
    @tactics.tcl_thenlist(tacs)
  })
}
