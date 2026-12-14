// Port of vernac/comRewriteRule.ml (+ comRewriteRule.mli): the commands
// [Symbol] (declaration of rewrite-rule symbols) and [Rewrite Rule]
// (interpretation of rules into kernel patterns).
//
// Deviations:
// - The [state] of the pattern translation (hole/sort/level counters with
//   their inverse tables) is the private alias [CrrState]; [Evar.Map]/
//   [Int.Map] are sorted maps on integers (the same order).
// - Patterns are built with arrays of eliminations ([HeadElimination]
//   holds an [Array]) instead of lists; [test_pattern_redex] walks the
//   eliminations with an index.
// - [Sorts.QVar.repr]'s [Var i]/[Unif]/[Secvar] are the constructors
//   [QV]/[QUnif]/[QSecvar] of [@kernel.QVar]; [Environ.QInd.equal] is the
//   structural equality of inductives (see PORTING.md, "Names").
// - [Id.of_string_soft] is [crr_id_of_string_soft] (the same soft
//   validity check with [Unicode::ident_refutation]).
// - [assert] failures abort; [CErrors.anomaly] raises an [Anomaly] as
//   upstream.

///|
fn crr_maybe_error_many_udecls(x : @interp.IdentDecl) -> Unit raise {
  match x {
    ({ loc, .. }, Some(_)) =>
      @lib.CErrors::user_err(
        loc?,
        @lib.strbrk("When declaring multiple symbols in one command, ") +
        @lib.strbrk("only the first is allowed a universe binder ") +
        @lib.strbrk("(which will be shared by the whole block)."),
      )
    (_, None) => ()
  }
}

///|
/// [preprocess_symbols l]
fn crr_preprocess_symbols(
  l : @list.List[
    WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
  ],
) -> (@interp.UniverseDeclExpr?, @list.List[(Lident, @interp.ConstrExpr)]) raise {
  if @library.Global::sections_are_opened() {
    @lib.CErrors::user_err(
      @lib.str("Declaring a symbol is not allowed in sections."),
    )
  }
  let udecl = match l {
    More((_, (More((_, udecl), tail=rest), _)), tail=rest_) => {
      for x in rest {
        crr_maybe_error_many_udecls(x)
      }
      for p in rest_ {
        let (_, (idl, _)) = p
        for x in idl {
          crr_maybe_error_many_udecls(x)
        }
      }
      udecl
    }
    More((_, (Empty, _)), ..) | Empty => abort("assert false")
  }
  let no_coercion_msg = @lib.str("Cannot deal with coercions in symbols")
  for p in l {
    match p {
      (AddCoercion, (More(({ loc, .. }, _), ..), _)) =>
        @lib.CErrors::user_err(loc?, no_coercion_msg)
      (AddCoercion, _) => abort("assert false")
      _ => ()
    }
  }
  let res = []
  for p in l {
    let (_, (idl, c)) = p
    for x in idl {
      res.push((x.0, c))
    }
  }
  (udecl, @list.List(res))
}

///|
/// [do_symbol ~poly ~unfold_fix udecl (id, typ)]
fn crr_do_symbol(
  poly~ : @engine.PolyFlags,
  unfold_fix~ : Bool,
  udecl : @interp.UniverseDeclExpr?,
  x : (Lident, @interp.ConstrExpr),
) -> Unit raise {
  let (id, typ) = x
  if @interp.dump() {
    @interp.dump_definition(id, false, "symb")
  }
  let loc = id.loc
  let id = id.v
  let env = @library.Global::env()
  let (evd, udecl) = @interp.interp_univ_decl_opt(env, udecl)
  let flags : @pretyping.InferenceFlags = {
    ..@pretyping.all_no_fail_flags,
    poly,
  }
  let (evd, (typ, impls)) = @interp.interp_type_evars_impls(
    flags~,
    impls=@interp.empty_internalization_env,
    env,
    evd,
    typ,
  )
  @pretyping.check_evars_are_solved(program_mode=false, env, evd)
  let evd = evd.minimize_universes(poly~)
  let (_qvars, uvars) = @engine.universes_of_constr_e(evd, typ)
  let evd = evd.restrict_ustate(uvars)
  let typ = @engine.to_constr(evd, typ)
  let univs = evd.check_univ_decl(poly~, udecl)
  let entry = symbol_entry(univs~, unfold_fix~, typ)
  let kn = declare_constant(loc?, name=id, kind=IsSymbol, SymbolEntry(entry))
  @interp.maybe_declare_manual_implicits(false, ConstRef(kn), impls)
  assumption_message(id)
}

///|
/// [ComRewriteRule.do_symbols ~poly ~unfold_fix l]: [Symbol] declarations.
pub fn do_symbols(
  poly~ : @engine.PolyFlags,
  unfold_fix~ : Bool,
  l : @list.List[
    WithCoercion[(@list.List[@interp.IdentDecl], @interp.ConstrExpr)],
  ],
) -> Unit raise {
  let env = @library.Global::env()
  if !env.rewrite_rules_allowed {
    raise @kernel.RewriteRulesNotAllowed(true)
  }
  let (udecl, l) = crr_preprocess_symbols(l)
  for x in l {
    crr_do_symbol(poly~, unfold_fix~, udecl, x)
  }
}

// Rewrite rules ----------------------------------------------------------------

///|
/// [state]: (next hole number, evar -> hole), (next sort variable, sort
/// variable -> pattern sort variable), (next level, level -> pattern
/// level).
type CrrState = (
  (Int32, @sorted_map.SortedMap[Int32, Int32]),
  (Int32, @sorted_map.SortedMap[Int32, Int32]),
  (Int32, @sorted_map.SortedMap[Int32, Int32]),
)

///|
/// [(maxq, maxu, usubst)]
type CrrUsubst = (Int32, Int32, @kernel.SortLevelSubst)

///|
/// [is_rel_inst k inst]
fn crr_is_rel_inst(k : Int32, l : @clib.SList[@kernel.Constr]) -> Bool {
  match l {
    Nil => true
    Default(_) => false
    Cons(t, l) => (t is Rel(n) && n == k) && crr_is_rel_inst(k + 1, l)
  }
}

///|
/// [update_invtbl ~loc env evd evk (curvar, tbl)]
fn crr_update_invtbl(
  loc~ : @lib.Loc?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  evk : Int32,
  st : (Int32, @sorted_map.SortedMap[Int32, Int32]),
) -> (Int32, (Int32, @sorted_map.SortedMap[Int32, Int32])) raise {
  let (curvar, tbl) = st
  let tbl = match tbl.get(evk) {
    None => tbl.insert(evk, curvar)
    Some(k) if k == curvar => tbl
    Some(k) =>
      @lib.CErrors::user_err(
        loc?,
        @lib.str("Variable ") +
        @engine.pr_existential_key(env, evd, evk) +
        @lib.str(" is bound multiple times in the pattern (holes number ") +
        @lib.int(k) +
        @lib.str(" and ") +
        @lib.int(curvar) +
        @lib.str(")."),
      )
  }
  (curvar, (curvar + 1, tbl))
}

///|
/// [update_invtblu1 ~loc evd lvlold lvl (curvaru, tbl)]
fn crr_update_invtblu1(
  loc~ : @lib.Loc?,
  evd : @engine.EvarMap,
  lvlold : @kernel.Level,
  lvl : Int32,
  st : (Int32, @sorted_map.SortedMap[Int32, Int32]),
) -> (Int32, @sorted_map.SortedMap[Int32, Int32]) raise {
  let (curvaru, tbl) = st
  let tbl = match tbl.get(lvl) {
    None => tbl.insert(lvl, curvaru)
    Some(k) if k == curvaru => tbl
    Some(k) =>
      @lib.CErrors::user_err(
        loc?,
        @lib.str("Universe variable ") +
        @engine.pr_evd_level(evd, lvlold) +
        @lib.str(" is bound multiple times in the pattern (holes number ") +
        @lib.int(k) +
        @lib.str(" and ") +
        @lib.int(curvaru) +
        @lib.str(")."),
      )
  }
  (curvaru + 1, tbl)
}

///|
/// [update_invtblq1 ~loc evd qold qvar (curvarq, tbl)]
fn crr_update_invtblq1(
  loc~ : @lib.Loc?,
  evd : @engine.EvarMap,
  qold : @kernel.Quality,
  qvar : Int32,
  st : (Int32, @sorted_map.SortedMap[Int32, Int32]),
) -> (Int32, @sorted_map.SortedMap[Int32, Int32]) raise {
  let (curvarq, tbl) = st
  let tbl = match tbl.get(qvar) {
    None => tbl.insert(qvar, curvarq)
    Some(k) if k == curvarq => tbl
    Some(k) =>
      @lib.CErrors::user_err(
        loc?,
        @lib.str("Sort variable ") +
        @engine.pr_quality(evd.quality_printer(), qold) +
        @lib.str(" is bound multiple times in the pattern (holes number ") +
        @lib.int(k) +
        @lib.str(" and ") +
        @lib.int(curvarq) +
        @lib.str(")."),
      )
  }
  (curvarq + 1, tbl)
}

///|
/// [safe_quality_pattern_of_quality ~loc evd maxq qsubst stateq q]
fn crr_safe_quality_pattern_of_quality(
  loc~ : @lib.Loc?,
  evd : @engine.EvarMap,
  maxq : Int32,
  qsubst : @kernel.SortLevelSubst,
  stateq : (Int32, @sorted_map.SortedMap[Int32, Int32]),
  q : @kernel.Quality,
) -> ((Int32, @sorted_map.SortedMap[Int32, Int32]), @kernel.QualityPattern) raise {
  match @kernel.subst_sort_level_quality(qsubst, q) {
    QConstant(qc) => (stateq, PQConstant(qc))
    QGlobal(qg) => (stateq, PQGlobal(qg))
    QVar(qv) =>
      match qv {
        QV(qi) if qi < maxq =>
          (crr_update_invtblq1(loc~, evd, q, qi, stateq), PQVar(Some(qi)))
        // Unif can happen when a quality is unified, it is then not
        // substituted
        QV(_) | QUnif(_) => (stateq, PQVar(None))
        QSecvar(_) =>
          @lib.CErrors::user_err(
            loc?,
            @lib.str("Section polymorphic sort not supported."),
          )
      }
  }
}

///|
/// [safe_level_pattern_of_level ~loc evd maxu usubst stateu lvlold]
fn crr_safe_level_pattern_of_level(
  loc~ : @lib.Loc?,
  evd : @engine.EvarMap,
  maxu : Int32,
  usubst : @kernel.SortLevelSubst,
  stateu : (Int32, @sorted_map.SortedMap[Int32, Int32]),
  lvlold : @kernel.Level,
) -> ((Int32, @sorted_map.SortedMap[Int32, Int32]), Int32?) raise {
  let lvlnew = @kernel.subst_univs_level_level(usubst, lvlold)
  match lvlnew.var_index() {
    Some(li) if li < maxu =>
      (crr_update_invtblu1(loc~, evd, lvlold, li, stateu), Some(li))
    _ => (stateu, None)
  }
}

///|
/// [update_invtblu ~loc evd (maxq, maxu, usubst) state u]
fn crr_update_invtblu(
  loc~ : @lib.Loc?,
  evd : @engine.EvarMap,
  usubst : CrrUsubst,
  state : CrrState,
  u : @kernel.Instance,
) -> (CrrState, @kernel.InstanceMask) raise {
  let (maxq, maxu, subst) = usubst
  let (state, stateq, stateu) = state
  let mut stateq = stateq
  let maskq = u.quals.map(q => {
    let (s, p) = crr_safe_quality_pattern_of_quality(
      loc~,
      evd,
      maxq,
      subst,
      stateq,
      q,
    )
    stateq = s
    p
  })
  let mut stateu = stateu
  let masku = u.univs.map(l => {
    let (s, p) = crr_safe_level_pattern_of_level(
      loc~,
      evd,
      maxu,
      subst,
      stateu,
      l,
    )
    stateu = s
    p
  })
  ((state, stateq, stateu), { quals: maskq, univs: masku, })
}

///|
/// [safe_sort_pattern_of_sort ~loc evd (maxq, maxu, usubst) state s]
fn crr_safe_sort_pattern_of_sort(
  loc~ : @lib.Loc?,
  evd : @engine.EvarMap,
  usubst : CrrUsubst,
  state : CrrState,
  s : @kernel.Sort,
) -> (CrrState, @kernel.SortPattern) raise {
  let (maxq, maxu, subst) = usubst
  let (st, sq, su) = state
  match s {
    Type(u) =>
      match u.level() {
        None => (state, PSType(None))
        Some(lvlold) => {
          let (su, lvl) = crr_safe_level_pattern_of_level(
            loc~,
            evd,
            maxu,
            subst,
            su,
            lvlold,
          )
          ((st, sq, su), PSType(lvl))
        }
      }
    SProp => (state, PSSProp)
    Prop => (state, PSProp)
    Set => (state, PSSet)
    GSort(qg, u) =>
      match u.level() {
        None => (state, PSGlobal(qg, None))
        Some(lvlold) => {
          let (su, lvl) = crr_safe_level_pattern_of_level(
            loc~,
            evd,
            maxu,
            subst,
            su,
            lvlold,
          )
          ((st, sq, su), PSGlobal(qg, lvl))
        }
      }
    VSort(qold, u) => {
      let (su, ba) = match u.level() {
        None => (su, None)
        Some(lvlold) =>
          crr_safe_level_pattern_of_level(loc~, evd, maxu, subst, su, lvlold)
      }
      let q = match subst.quals.get(qold) {
        Some(q) => q
        None => QVar(qold)
      }
      match q {
        QConstant(_) | QGlobal(_) => abort("assert false")
        QVar(qv) =>
          match qv {
            QV(qi) if qi < maxq =>
              (
                (st, crr_update_invtblq1(loc~, evd, QVar(qold), qi, sq), su),
                PSQSort(Some(qi), ba),
              )
            // Unif can happen when a quality is unified, it is then not
            // substituted
            QV(_) | QUnif(_) => ((st, sq, su), PSQSort(None, ba))
            QSecvar(_) =>
              @lib.CErrors::user_err(
                loc?,
                @lib.str("Section polymorphic sort not supported."),
              )
          }
      }
    }
  }
}

///|
let crr_warn_irrelevant_pattern : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="irrelevant-pattern",
  category=@lib.CoreCategories::rewrite_rules(),
  _ => {
    @lib.str("This subpattern is irrelevant and can never be matched against.")
  },
)

///|
let crr_warn_eta_in_pattern : @lib.WarnMsg[@lib.Pp] = @lib.CWarnings::create(
  name="eta-in-pattern",
  category=@lib.CoreCategories::rewrite_rules(),
  x => x,
)

///|
let crr_warn_redex_in_rewrite_rules : @lib.WarnMsg[@lib.Pp] = @lib.CWarnings::create(
  name="redex-in-rewrite-rules",
  category=@lib.CoreCategories::rewrite_rules(),
  redex => {
    @lib.str("This pattern contains a") +
    redex +
    @lib.str(" which may prevent this rule from being triggered.")
  },
)

///|
/// [check_may_eta ~loc env evd t]
fn crr_check_may_eta(
  loc~ : @lib.Loc?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> Unit raise {
  match @engine.kind(evd, @pretyping.whd_all(env, evd, t)) {
    Prod(_) =>
      crr_warn_eta_in_pattern.warn(
        loc?,
        @lib.str(
          "This subpattern has a product type, but pattern-matching is not done modulo eta, so this rule may not trigger at required times.",
        ),
      )
    Sort(_) => ()
    Ind(ind, _) => {
      let specif = @kernel.lookup_mind_specif(env, ind)
      if !@kernel.is_primitive_record(specif) {
        ()
      } else {
        crr_warn_eta_in_pattern.warn(
          loc?,
          @lib.str(
            "This subpattern has a primitive record type, but pattern-matching is not done modulo eta, so this rule may not trigger at required times.",
          ),
        )
      }
    }
    App(i, _) => crr_check_may_eta(loc~, env, evd, i)
    _ =>
      crr_warn_eta_in_pattern.warn(
        loc?,
        @lib.str(
          "This subpattern has a yet unknown type, which may be a product type, but pattern-matching is not done modulo eta, so this rule may not trigger at required times.",
        ),
      )
  }
}

///|
/// [test_may_eta ~loc env evd constr]
fn crr_test_may_eta(
  loc~ : @lib.Loc?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  constr : @kernel.Constr,
) -> Unit raise {
  let t = @pretyping.get_type_of(env, evd, constr)
  crr_check_may_eta(loc~, env, evd, t)
}

///|
/// [Term.decompose_prod]
fn crr_decompose_prod(
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  let mut l = @list.List([])
  let mut c = c
  while true {
    match c {
      Prod(na, t, b) => {
        l = l.prepend((na, t))
        c = b
      }
      Cast(t, _, _) => c = t
      _ => break
    }
  }
  (l, c)
}

///|
/// [safe_pattern_of_constr_aux ~loc env evd usubst depth state t]
fn crr_safe_pattern_of_constr_aux(
  loc~ : @lib.Loc?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  usubst : CrrUsubst,
  depth : Int32,
  state : CrrState,
  t : @kernel.Constr,
) -> (CrrState, (@kernel.HeadPattern, Array[@kernel.PatternElimination])) raise {
  match t {
    App(f, args) => {
      let (state, (head, elims)) = crr_safe_pattern_of_constr_aux(
        loc~,
        env,
        evd,
        usubst,
        depth,
        state,
        f,
      )
      let mut state = state
      let pargs = args.map(a => {
        let (s, p) = crr_safe_arg_pattern_of_constr(
          loc~,
          env,
          evd,
          usubst,
          depth,
          state,
          a,
        )
        state = s
        p
      })
      (state, (head, [..elims, PEApp(pargs)]))
    }
    Case(ci, u, params, ret, _, c, brs) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env, ci.ind)
      let (state, (head, elims)) = crr_safe_pattern_of_constr_aux(
        loc~,
        env,
        evd,
        usubst,
        depth,
        state,
        c,
      )
      let paramdecl = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
      let paramsubst = @kernel.subst_of_rel_context_instance(paramdecl, params)
      let (state, pret) = {
        let { names: nas, body: p, .. } = ret
        let realdecls = mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls)
        let self_ = {
          let args = mip.mind_arity_ctxt.instance(0)
          let (nq, nu) = u.length()
          let inst = @kernel.Instance::abstract_instance(nq, nu)
          @kernel.mk_app(Ind(ci.ind, inst), args)
        }
        let na : @kernel.BinderAnnot = {
          name: Anonymous,
          relevance: mip.mind_relevance,
        }
        let realdecls = realdecls.push(LocalAssum(na, self_))
        let realdecls = @kernel.instantiate_context(
          u, paramsubst, nas, realdecls,
        )
        let p_env = env.push_rel_context(realdecls)
        crr_safe_arg_pattern_of_constr(
          loc~,
          p_env,
          evd,
          usubst,
          depth + nas.length(),
          state,
          p,
        )
      }
      let mut state = state
      let pbrs = brs.mapi((i, br) => {
        let { names: nas, body: br, } = br
        let (ctx, _cty) = mip.mind_nf_lc[i]
        let bctx = ctx.firstn(mip.mind_consnrealdecls[i])
        let bctx = @kernel.instantiate_context(u, paramsubst, nas, bctx)
        let br_env = env.push_rel_context(bctx)
        let (s, p) = crr_safe_arg_pattern_of_constr(
          loc~,
          br_env,
          evd,
          usubst,
          depth + nas.length(),
          state,
          br,
        )
        state = s
        p
      })
      (state, (head, [..elims, PECase(ci.ind, pret, pbrs)]))
    }
    Proj(p, _, c) => {
      let (state, (head, elims)) = crr_safe_pattern_of_constr_aux(
        loc~,
        env,
        evd,
        usubst,
        depth,
        state,
        c,
      )
      (state, (head, [..elims, PEProj(p.repr)]))
    }
    _ => {
      let (state, head) = crr_safe_head_pattern_of_constr(
        loc~,
        env,
        evd,
        usubst,
        depth,
        state,
        t,
      )
      (state, (head, []))
    }
  }
}

///|
/// [safe_pattern_of_constr ~loc env evd usubst depth state t]
fn crr_safe_pattern_of_constr(
  loc~ : @lib.Loc?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  usubst : CrrUsubst,
  depth : Int32,
  state : CrrState,
  t : @kernel.Constr,
) -> (CrrState, (@kernel.HeadPattern, Array[@kernel.PatternElimination])) raise {
  match
    @engine.ERelevance::kind(evd, @pretyping.relevance_of_term(env, evd, t)) {
    Irrelevant => crr_warn_irrelevant_pattern.warn(loc?, ())
    // FIXME
    RelevanceVar(_) => ()
    Relevant => ()
  }
  crr_safe_pattern_of_constr_aux(loc~, env, evd, usubst, depth, state, t)
}

///|
/// The binder types of a [Lambda]/[Prod] pattern, from the outermost.
fn crr_binder_patterns(
  loc~ : @lib.Loc?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  usubst : CrrUsubst,
  depth : Int32,
  state : CrrState,
  tys : Array[(@kernel.BinderAnnot, @kernel.Constr)],
) -> ((CrrState, @kernel.Env), Array[@kernel.PatternArgument]) raise {
  let mut state = state
  let mut env = env
  let ptys = tys.mapi((i, nt) => {
    let (na, ty) = nt
    let (s, p) = crr_safe_arg_pattern_of_constr(
      loc~,
      env,
      evd,
      usubst,
      depth + i,
      state,
      ty,
    )
    state = s
    env = env.push_rel(LocalAssum(na, ty))
    p
  })
  ((state, env), ptys)
}

///|
/// [safe_head_pattern_of_constr ~loc env evd usubst depth state t]
fn crr_safe_head_pattern_of_constr(
  loc~ : @lib.Loc?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  usubst : CrrUsubst,
  depth : Int32,
  state : CrrState,
  t : @kernel.Constr,
) -> (CrrState, @kernel.HeadPattern) raise {
  match t {
    Const(c, u) if env.is_symbol(c) => {
      let (state, mask) = crr_update_invtblu(loc~, evd, usubst, state, u)
      (state, PHSymbol(c, mask))
    }
    Rel(i) => {
      if !(i <= depth) {
        abort("assert (i <= depth)")
      }
      (state, PHRel(i))
    }
    Sort(s) => {
      let (state, ps) = crr_safe_sort_pattern_of_sort(
        loc~,
        evd,
        usubst,
        state,
        s,
      )
      (state, PHSort(ps))
    }
    Ind(ind, u) => {
      let (state, mask) = crr_update_invtblu(loc~, evd, usubst, state, u)
      (state, PHInd(ind, mask))
    }
    Construct(c, u) => {
      let (state, mask) = crr_update_invtblu(loc~, evd, usubst, state, u)
      (state, PHConstr(c, mask))
    }
    Int(i) => (state, PHInt(i))
    Float(f) => (state, PHFloat(f))
    String(s) => (state, PHString(s))
    Lambda(_) => {
      let (ntys, b) = @kernel.decompose_lambda(t)
      let tys = ntys.to_array().rev()
      let ((state, env), ptys) = crr_binder_patterns(
        loc~,
        env,
        evd,
        usubst,
        depth,
        state,
        tys,
      )
      let (state, (head, elims)) = crr_safe_pattern_of_constr(
        loc~,
        env,
        evd,
        usubst,
        depth + tys.length(),
        state,
        b,
      )
      (state, PHLambda(ptys, { head, elims, }))
    }
    Prod(_) => {
      let (ntys, b) = crr_decompose_prod(t)
      let tys = ntys.to_array().rev()
      let ((state, env), ptys) = crr_binder_patterns(
        loc~,
        env,
        evd,
        usubst,
        depth,
        state,
        tys,
      )
      let (state, pbod) = crr_safe_arg_pattern_of_constr(
        loc~,
        env,
        evd,
        usubst,
        depth + tys.length(),
        state,
        b,
      )
      (state, PHProd(ptys, pbod))
    }
    _ =>
      @lib.CErrors::user_err(
        loc?,
        @lib.str("Subterm not recognised as pattern: ") +
        @printing.safe_pr_lconstr_env(env, evd, t),
      )
  }
}

///|
/// [safe_arg_pattern_of_constr ~loc env evd usubst depth state t]
fn crr_safe_arg_pattern_of_constr(
  loc~ : @lib.Loc?,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  usubst : CrrUsubst,
  depth : Int32,
  state : CrrState,
  t : @kernel.Constr,
) -> (CrrState, @kernel.PatternArgument) raise {
  let (st, stateq, stateu) = state
  match t {
    Evar(evk, inst) => {
      let evi = evd.find(evk)
      if evd.is_rewrite_rule_evar(evk) {
        let (holei, st) = crr_update_invtbl(loc~, env, evd, evk, st)
        if !crr_is_rel_inst(1, inst) {
          @lib.CErrors::user_err(
            loc?,
            @lib.str("In ") +
            @printing.safe_pr_lconstr_env(env, evd, Evar(evk, inst)) +
            @lib.str(", variable ") +
            @engine.pr_existential_key(env, evd, evk) +
            @lib.str(" appears with a non-trivial instantiation."),
          )
        }
        if @engine.evar_hyps(evi).env_named_ctx.length() != inst.length() {
          @lib.CErrors::user_err(
            loc?,
            @lib.str("Pattern variable cannot access the whole context: ") +
            @printing.safe_pr_lconstr_env(env, evd, t),
          )
        }
        ((st, stateq, stateu), EHole(holei))
      } else {
        match @engine.evar_source(evi).1 {
          // Dealt with just above
          RewriteRulePattern(_) => abort("assert false")
          NamedHole(_) =>
            @lib.CErrors::user_err(
              loc?,
              @lib.str(
                "Named holes are not supported, you must use regular evars: ",
              ) +
              @printing.safe_pr_lconstr_env(env, evd, t),
            )
          _ =>
            if evd.evar_ident(evk) is None {
              (state, EHoleIgnored)
            } else {
              @lib.CErrors::user_err(
                loc?,
                @lib.str("Named evar in unsupported context: ") +
                @printing.safe_pr_lconstr_env(env, evd, t),
              )
            }
        }
      }
    }
    _ => {
      crr_test_may_eta(loc~, env, evd, t)
      let (state, (head, elims)) = crr_safe_pattern_of_constr(
        loc~,
        env,
        evd,
        usubst,
        depth,
        state,
        t,
      )
      (state, ERigid({ head, elims, }))
    }
  }
}

///|
/// [evar_subst evmap evd k t]: relocation of evars into de Bruijn indices.
fn crr_evar_subst(
  evmap : @sorted_map.SortedMap[Int32, (Int32, Array[@kernel.Constr])],
  evd : @engine.EvarMap,
  k : Int32,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(evd, t) {
    Evar(evk, inst) =>
      match evmap.get(evk) {
        None => t
        Some((n, vars)) => {
          let head : @kernel.Constr = Rel(n + k)
          let evi = evd.find(evk)
          let body = @kernel.mk_app(head, vars)
          let inst = inst.smart_map(c => crr_evar_subst(evmap, evd, k, c))
          @engine.instantiate_evar_array(evd, evi, body, inst)
        }
      }
    _ => {
      let succ : (Int) -> Int raise = k => k + 1
      @engine.map_with_binders_e(
        evd,
        succ,
        (k, c) => crr_evar_subst(evmap, evd, k, c),
        k,
        t,
      )
    }
  }
}

///|
/// [test_projection_apps env evd ~loc ind args]
fn crr_test_projection_apps(
  env : @kernel.Env,
  loc~ : @lib.Loc?,
  ind : @kernel.Inductive,
  args : Array[@kernel.PatternArgument],
) -> Unit raise {
  let specif = @kernel.lookup_mind_specif(env, ind)
  if !@kernel.is_primitive_record(specif) {
    return
  }
  let mut all = true
  for i, arg in args {
    let ok = match arg {
      EHole(_) | EHoleIgnored => true
      ERigid({ elims: [], .. }) => false
      ERigid({ elims, .. }) =>
        match elims[elims.length() - 1] {
          PEProj(p) => p.ind == ind && p.arg == i
          _ => false
        }
    }
    if !ok {
      all = false
      break
    }
  }
  if all {
    crr_warn_redex_in_rewrite_rules.warn(
      loc?,
      @lib.str(" subpattern compatible with an eta-long form for ") +
      @lib.str(specif.1.mind_typename) +
      @lib.str(","),
    )
  }
}

///|
/// [test_pattern_redex env evd ~loc (head, elims)], [elims] starting at
/// index [i].
fn crr_test_pattern_redex(
  env : @kernel.Env,
  loc~ : @lib.Loc?,
  head : @kernel.HeadPattern,
  elims : Array[@kernel.PatternElimination],
  i : Int32,
) -> Unit raise {
  let e0 = elims.get(i)
  let e1 = elims.get(i + 1)
  match (head, e0, e1) {
    (PHLambda(_), Some(PEApp(_)), _) =>
      crr_warn_redex_in_rewrite_rules.warn(loc?, @lib.str(" beta redex"))
    (PHConstr(_), Some(PECase(_) | PEProj(_)), _) =>
      crr_warn_redex_in_rewrite_rules.warn(loc?, @lib.str(" iota redex"))
    (PHConstr(_), Some(PEApp(_)), Some(PECase(_) | PEProj(_))) =>
      crr_warn_redex_in_rewrite_rules.warn(loc?, @lib.str(" iota redex"))
    (PHLambda(_), _, _) =>
      crr_warn_redex_in_rewrite_rules.warn(loc?, @lib.str(" lambda pattern"))
    (PHConstr(c, _), Some(PEApp(args)), _) => {
      crr_test_projection_apps(env, loc~, c.ind, args)
      for a in args {
        crr_test_pattern_redex_aux(env, loc~, a)
      }
      crr_test_pattern_redex(env, loc~, head, elims, i + 1)
    }
    (_, Some(PEApp(args)), _) => {
      for a in args {
        crr_test_pattern_redex_aux(env, loc~, a)
      }
      crr_test_pattern_redex(env, loc~, head, elims, i + 1)
    }
    (_, Some(PECase(_, ret, brs)), _) => {
      crr_test_pattern_redex_aux(env, loc~, ret)
      for b in brs {
        crr_test_pattern_redex_aux(env, loc~, b)
      }
      crr_test_pattern_redex(env, loc~, head, elims, i + 1)
    }
    (_, Some(PEProj(_)), _) =>
      crr_test_pattern_redex(env, loc~, head, elims, i + 1)
    (PHProd(tys, bod), None, _) => {
      for t in tys {
        crr_test_pattern_redex_aux(env, loc~, t)
      }
      crr_test_pattern_redex_aux(env, loc~, bod)
    }
    (
      PHRel(_)
      | PHInt(_)
      | PHFloat(_)
      | PHString(_)
      | PHSort(_)
      | PHInd(_)
      | PHConstr(_)
      | PHSymbol(_),
      None,
      _,
    ) => ()
  }
}

///|
/// [test_pattern_redex_aux env evd ~loc p]
fn crr_test_pattern_redex_aux(
  env : @kernel.Env,
  loc~ : @lib.Loc?,
  p : @kernel.PatternArgument,
) -> Unit raise {
  match p {
    EHole(_) | EHoleIgnored => ()
    ERigid({ head, elims, }) =>
      crr_test_pattern_redex(env, loc~, head, elims, 0)
  }
}

///|
let crr_warn_rewrite_rules_break_sr : @lib.WarnMsg[@lib.Pp] = @lib.CWarnings::create(
  name="rewrite-rules-break-SR",
  category=@lib.CoreCategories::rewrite_rules(),
  reason => {
    @lib.str("This rewrite rule breaks subject reduction") + @lib.spc() + reason
  },
)

///|
/// [Id.of_string_soft s]
fn crr_id_of_string_soft(s : String) -> String raise {
  match @clib.Unicode::ident_refutation(s) {
    Some((true, msg)) => @lib.CErrors::user_err(@lib.str(msg))
    _ => s
  }
}

///|
/// [Context.Named.instance mkVar ctx]: the variables of a named context,
/// oldest first, local definitions skipped.
fn crr_named_instance(
  ctx : @list.List[@kernel.NamedDecl],
) -> Array[@kernel.Constr] {
  let out : Array[@kernel.Constr] = []
  for d in ctx.to_array().rev() {
    if d is NLocalAssum(_) {
      out.push(Var(d.id()))
    }
  }
  out
}

///|
/// The [evar_subst] of [originals]: replaces the evars of [evmap] by their
/// value.
fn crr_originals_evar_subst(
  evmap : @sorted_map.SortedMap[Int32, @kernel.Constr],
  evd : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(evd, t) {
    Evar(evk, inst) =>
      match evmap.get(evk) {
        None => t
        Some(def) => {
          let evi = evd.find(evk)
          let inst = inst.smart_map(c => crr_originals_evar_subst(evmap, evd, c))
          @engine.instantiate_evar_array(evd, evi, def, inst)
        }
      }
    _ => @engine.map_e(evd, c => crr_originals_evar_subst(evmap, evd, c), t)
  }
}

///|
/// [interp_rule ~collapse_sort_variables (udecl, lhs, rhs)]
fn crr_interp_rule(
  collapse_sort_variables~ : Bool,
  rule : (@interp.UniverseDeclExpr?, @interp.ConstrExpr, @interp.ConstrExpr),
) -> (@kernel.KerName, @kernel.MachineRewriteRule) raise {
  let (udecl, lhs, rhs) = rule
  let env = @library.Global::env()
  let evd = @engine.EvarMap::from_env(env)
  // 1. Read universe level binders, leaving out the constraints for now
  // Inlined the relevant part of Constrintern.interp_poly_decl
  let (evd, udecl) = match udecl {
    None => (evd, @engine.default_univ_decl)
    Some(udecl) => {
      let mut evd = evd
      let qualities = udecl.univdecl_qualities
        .to_array()
        .map(lid => {
          let (evd1, q) = evd.new_quality_variable(loc?=lid.loc, name=lid.v)
          evd = evd1
          q
        })
      let instance = udecl.univdecl_instance
        .to_array()
        .map(lid => {
          let (evd1, l) = evd.new_univ_level_variable(
            loc?=lid.loc,
            @engine.univ_rigid,
            name=lid.v,
          )
          evd = evd1
          l
        })
      let mut elim_cstrs : @kernel.ElimConstraints = @sorted_set.SortedSet::empty()
      for c in udecl.univdecl_elim_constraints {
        elim_cstrs = elim_cstrs.insert(@interp.interp_elim_constraint(evd, c))
      }
      let mut univ_cstrs : @kernel.UnivConstraints = @sorted_set.SortedSet::empty()
      for c in udecl.univdecl_univ_constraints {
        univ_cstrs = univ_cstrs.insert(@interp.interp_univ_constraint(evd, c))
      }
      let decl : @engine.UniverseDecl = {
        univdecl_qualities: qualities,
        univdecl_extensible_qualities: udecl.univdecl_extensible_qualities,
        univdecl_elim_constraints: elim_cstrs,
        univdecl_instance: instance,
        univdecl_extensible_instance: udecl.univdecl_extensible_instance,
        univdecl_univ_constraints: univ_cstrs,
        univdecl_extensible_constraints: udecl.univdecl_extensible_constraints,
      }
      (evd, decl)
    }
  }
  let nvarqs = udecl.univdecl_qualities.length()
  let nvarus = udecl.univdecl_instance.length()

  // 2. Read left hand side, into a pattern
  // The udecl constraints must be implied by the lhs (and not the reverse)
  let lhs_loc = lhs.loc
  let rhs_loc = rhs.loc
  let lhs = @interp.intern_gen(WithoutTypeConstraint, env, evd, lhs)
  let poly = @engine.PolyFlags::make(
    univ_poly=true,
    cumulative=false,
    collapse_sort_variables~,
  )
  let flags : @pretyping.InferenceFlags = {
    ..@pretyping.no_classes_no_fail_inference_flags,
    undeclared_evars_rr: true,
    expand_evars: false,
    solve_unification_constraints: false,
    poly,
  }
  let (evd, lhs, typ) = @pretyping.understand_tcc_ty(flags~, env, evd, lhs)
  let evd = evd.minimize_universes(poly~)
  let (_qvars, uvars) = @engine.universes_of_constr_e(evd, lhs)
  let evd = evd.restrict_ustate(uvars)
  let (uctx, uctx_) = evd.ustate().check_univ_decl_rev(udecl)
  let (usubst, auctx) = {
    let (inst, auctx) = @kernel.abstract_universes(uctx_)
    (@kernel.make_instance_subst(inst), auctx)
  }
  let (
    ((nvars_, invtbl), (nvarqs_, _invtblq), (nvarus_, _invtblu)),
    (head_pat, elims),
  ) = crr_safe_pattern_of_constr(
    loc=lhs_loc,
    env,
    evd,
    (nvarqs, nvarus, usubst),
    0,
    (
      (1, @sorted_map.SortedMap::empty()),
      (0, @sorted_map.SortedMap::empty()),
      (0, @sorted_map.SortedMap::empty()),
    ),
    lhs,
  )
  crr_test_pattern_redex(env, loc=lhs_loc, head_pat, elims, 0)
  let (head_symbol, head_umask) = match head_pat {
    PHSymbol(symb, mask) => (symb, mask)
    _ =>
      @lib.CErrors::user_err(
        loc?=lhs_loc,
        @lib.str("Head head-pattern is not a symbol."),
      )
  }
  if nvarus != nvarus_ {
    if !(nvarus_ < nvarus) {
      abort("assert (nvarus' < nvarus)")
    }
    @lib.CErrors::user_err(
      loc?=lhs_loc,
      @lib.str("Not all universe level variables appear in the pattern."),
    )
  }
  if nvarqs != nvarqs_ {
    if !(nvarqs_ < nvarqs) {
      abort("assert (nvarqs' < nvarqs)")
    }
    @lib.CErrors::user_err(
      loc?=lhs_loc,
      @lib.str("Not all sort variables appear in the pattern."),
    )
  }
  let update_invtbl = (evd : @engine.EvarMap, evk : Int32, n : Int32) => {
    let evi = evd.find(evk)
    let vars = crr_named_instance(@engine.evar_hyps(evi).env_named_ctx)
    (n, vars)
  }
  let mut invtbl_ : @sorted_map.SortedMap[Int32, (Int32, Array[@kernel.Constr])] = @sorted_map.SortedMap::empty()
  for evk, n in invtbl {
    invtbl_ = invtbl_.insert(evk, update_invtbl(evd, evk, n))
  }
  let invtbl = invtbl_

  // 3. Read right hand side
  // The udecl constraints (or, if none, the lhs constraints) must imply
  // those of the rhs
  let evd = evd.set_ustate(uctx)
  let rhs = @interp.intern_gen(WithoutTypeConstraint, env, evd, rhs)
  let flags : @pretyping.InferenceFlags = {
    ..@pretyping.no_classes_no_fail_inference_flags,
    poly,
  }
  let (evd_, rhs) = @pretyping.understand_tcc(
    flags~,
    env,
    evd,
    expected_type=OfType(typ),
    rhs,
  ) catch {
    e =>
      match @lib.Loc::strip(e) {
        @pretyping.PretypeError(env_, evd_, e) => {
          crr_warn_rewrite_rules_break_sr.warn(
            loc?=rhs_loc,
            @lib.surround(
              @lib.str(
                "the replacement term doesn't have the type of the pattern",
              ),
            ) +
            @lib.str(".") +
            @lib.fnl() +
            explain_pretype_error(env_, evd_, e),
          )
          @pretyping.understand_tcc(flags~, env, evd, rhs)
        }
        _ => raise e
      }
  }
  let evd_ = evd_.minimize_universes(poly~)
  let (_qvars_, uvars_) = @engine.universes_of_constr_e(evd_, rhs)
  let evd_ = evd_.restrict_ustate(uvars.union(uvars_))
  let fail : (@lib.Pp) -> Unit raise = pp => {
    crr_warn_rewrite_rules_break_sr.warn(
      loc?=rhs_loc,
      @lib.surround(@lib.str("universe inconsistency")) +
      @lib.str(".") +
      @lib.spc() +
      @lib.str("Missing constraints: ") +
      pp,
    )
  }
  evd.ustate().check_uctx_impl(fail~, evd_.ustate())
  let evd = evd_
  let originals = {
    let mut cnt = 0
    let mut ctx : @list.List[@kernel.NamedDecl] = @list.List([])
    let mut esubst : @sorted_map.SortedMap[Int32, @kernel.Constr] = @sorted_map.SortedMap::empty()
    for evk, evi in evd.undefined_map() {
      let evctx = @engine.evar_hyps(evi).env_named_ctx
      let vars = crr_named_instance(evctx)
      let id = crr_id_of_string_soft(
        "?" +
        (match @engine.evar_source(evi).1 {
          RewriteRulePattern(Name(id)) => id
          _ => {
            // OCaml evaluates the suffix (and the counter) first
            cnt = cnt + 1
            let suffix = "_" + cnt.to_string()
            let base = match evd.evar_ident(evk) {
              None => @engine.evar_suggested_name(env, evd, evk)
              // XXX: is this reasonable?
              Some(id) => @library.basename(id)
            }
            @engine.add_suffix(base, suffix)
          }
        }),
      )
      let ty = @engine.evar_concl(evi)
      let ty = @engine.it_mk_named_prod_or_letin(evd, ty, evctx)
      let decl : @kernel.NamedDecl = NLocalAssum(
        id,
        @engine.evar_relevance(evi),
        ty,
      )
      ctx = ctx.prepend(decl)
      esubst = esubst.insert(evk, @kernel.mk_app(Var(id), vars))
    }
    let ctx = ctx.map(d => {
      match d {
        NLocalAssum(id, r, t) =>
          @kernel.NamedDecl::NLocalAssum(
            id,
            @engine.ERelevance::kind(evd, r),
            @kernel.subst_univs_level_constr(
              usubst,
              @engine.to_constr(evd, crr_originals_evar_subst(esubst, evd, t)),
            ),
          )
        NLocalDef(id, r, b, t) =>
          NLocalDef(
            id,
            @engine.ERelevance::kind(evd, r),
            @kernel.subst_univs_level_constr(
              usubst,
              @engine.to_constr(evd, crr_originals_evar_subst(esubst, evd, b)),
            ),
            @kernel.subst_univs_level_constr(
              usubst,
              @engine.to_constr(evd, crr_originals_evar_subst(esubst, evd, t)),
            ),
          )
      }
    })
    let lhs = crr_originals_evar_subst(esubst, evd, lhs)
    let lhs = @engine.to_constr(evd, lhs)
    let lhs = @kernel.subst_univs_level_constr(usubst, lhs)
    let rhs = crr_originals_evar_subst(esubst, evd, rhs)
    let rhs = @engine.to_constr(evd, rhs)
    let rhs = @kernel.subst_univs_level_constr(usubst, rhs)
    // The universes of the pattern variables which are not bound by the
    // rule cannot stay unification levels in the declaration: name them
    // globally
    let mut levels : @sorted_set.SortedSet[@kernel.Level] = @sorted_set.SortedSet::empty()
    for c in ctx.map(d => d.get_type()).prepend(rhs).prepend(lhs) {
      levels = levels.union(@kernel.sort_and_universes_of_constr(c).1)
    }
    let (_, gsubst) = @engine.globalize_context_set({
      levels,
      constraints: @sorted_set.SortedSet::empty(),
    })
    let glob = (c : @kernel.Constr) => {
      @kernel.subst_univs_level_constr(
        @kernel.SortLevelSubst::of_levels(gsubst),
        c,
      )
    }
    (ctx.map(d => d.map(glob)), glob(lhs), glob(rhs))
  }
  let rhs = {
    let rhs_ = crr_evar_subst(invtbl, evd, 0, rhs)
    match @engine.to_constr_opt(evd, rhs_) {
      Some(rhs) => rhs
      None => {
        let pr_unresolved_evar = (e : Int32) => {
          @lib.hov(
            2,
            @lib.str("- ") +
            @printing.pr_existential_key(env, evd, e) +
            @lib.str(": ") +
            explain_pretype_error(env, evd, UnsolvableImplicit(e, None)),
          )
        }
        // OCaml evaluates the right operands of [++] first
        let evs : Array[@lib.Pp] = []
        for e in @engine.undefined_evars_of_term(evd, rhs_) {
          evs.push(pr_unresolved_evar(e))
        }
        let evs = @lib.prlist_with_sep(@lib.cut, x => x, @list.List(evs))
        let prhs = @printing.pr_econstr_env(env, evd, rhs)
        @lib.CErrors::user_err(
          loc?=rhs_loc,
          @lib.hov(
            0,
            @lib.str(
              "The replacement term contains unresolved implicit arguments:",
            ) +
            @lib.fnl() +
            @lib.str("  ") +
            prhs +
            @lib.fnl() +
            @lib.str("More precisely: ") +
            @lib.fnl() +
            @lib.v(0, evs),
          ),
        )
      }
    }
  }
  let rhs = @kernel.subst_univs_level_constr(usubst, rhs)
  let test_qvar = (q : @kernel.Quality) => {
    match q {
      QGlobal(_) => ()
      QConstant(_) => abort("assert false")
      QVar(q) =>
        match q.var_index() {
          Some(-1) =>
            @lib.CErrors::user_err(
              loc?=rhs_loc,
              @lib.str("Sort variable ") +
              @engine.pr_evd_qvar(evd, q) +
              @lib.str(
                " appears in the replacement but does not appear in the pattern.",
              ),
            )
          Some(n) if n < 0 || n > nvarqs_ =>
            @lib.CErrors::anomaly(
              @lib.str("Unknown sort variable in rewrite rule."),
            )
          Some(_) => ()
          None =>
            if !evd.sort_context_set().qvars.contains(q) {
              @lib.CErrors::user_err(
                loc?=rhs_loc,
                @lib.str("Sort variable ") +
                @engine.pr_evd_qvar(evd, q) +
                @lib.str(
                  " appears in the replacement but does not appear in the pattern.",
                ),
              )
            }
        }
    }
  }
  let test_level = (lvl : @kernel.Level) => {
    match lvl.var_index() {
      Some(-1) =>
        @lib.CErrors::user_err(
          loc?=rhs_loc,
          @lib.str("Universe level variable ") +
          @engine.pr_evd_level(evd, lvl) +
          @lib.str(
            " appears in the replacement but does not appear in the pattern.",
          ),
        )
      Some(n) if n < 0 || n > nvarus_ =>
        @lib.CErrors::anomaly(
          @lib.str("Unknown universe level variable in rewrite rule"),
        )
      Some(_) => ()
      None =>
        match
          env
          .universes()
          .check_declared_universes(@sorted_set.SortedSet::singleton(lvl)) {
          Ok(_) => ()
          Err(l) => {
            let l = @kernel.level_set_elements(l)
            @lib.CErrors::user_err(
              loc?=rhs_loc,
              @lib.str("Universe level ") +
              @lib.prlist_with_sep(
                @lib.spc,
                l => @engine.pr_evd_level(evd, l),
                @list.List(l),
              ) +
              @lib.str(
                " appears in the replacement but does not appear in the pattern.",
              ),
            )
          }
        }
    }
  }
  {
    let (qs, us) = @kernel.sort_and_universes_of_constr(rhs)
    for q in qs {
      test_qvar(q)
    }
    for u in us {
      test_level(u)
    }
  }
  (
    head_symbol,
    {
      nvars: (nvars_ - 1, nvarqs_, nvarus_),
      lhs_pat: (head_umask, elims),
      rhs,
      test_: originals,
      auctx,
    },
  )
}

///|
/// [ComRewriteRule.do_rules ?collapse_sort_variables id rules]: [Rewrite
/// Rule id := rules].
pub fn do_rules(
  collapse_sort_variables~ : Bool = true,
  id : String,
  rules : @list.List[
    (@interp.UniverseDeclExpr?, @interp.ConstrExpr, @interp.ConstrExpr),
  ],
) -> Unit raise {
  let env = @library.Global::env()
  if !env.rewrite_rules_allowed {
    raise @kernel.RewriteRulesNotAllowed(false)
  }
  let rules_ = []
  for r in rules {
    rules_.push(crr_interp_rule(collapse_sort_variables~, r))
  }
  let body : @kernel.RewriteRulesBody = { rewrules_rules: rules_, }
  @library.Global::add_rewrite_rules(id, body)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(crr_warn_irrelevant_pattern)
  @clib.keep_alive(crr_warn_eta_in_pattern)
  @clib.keep_alive(crr_warn_redex_in_rewrite_rules)
  @clib.keep_alive(crr_warn_rewrite_rules_break_sr)
}
