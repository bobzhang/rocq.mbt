// Port of plugins/ltac2/tac2core.ml (continued): terms, primitive integers,
// extra equalities and patterns.
//
// Deviations:
// * [constr_case]: the lower layers abort on an inductive missing from the
//   environment (OCaml: [Not_found], or [Invalid_argument] for a bad index,
//   caught as noncritical), so the inductive is looked up first and
//   [Not_found] thrown when it is missing.

///|
/// [constr_kind]
fn t2core_constr_kind(
  c : @kernel.Constr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> Valexpr {
  match @engine.kind(sigma, c) {
    Rel(n) => t2core_v_blk(0, [of_int(n)])
    Var(id) => t2core_v_blk(1, [of_ident(id)])
    Meta(n) => t2core_v_blk(2, [of_int(n)])
    Evar(evk, args) => {
      let args = @engine.expand_existential(sigma, (evk, args))
      t2core_v_blk(3, [of_evar(evk), of_array(of_constr, args)])
    }
    Sort(s) => t2core_v_blk(4, [of_sort(s)])
    Cast(c, k, t) => t2core_v_blk(5, [of_constr(c), of_cast(k), of_constr(t)])
    Prod(na, t, u) => t2core_v_blk(6, [of_binder((na, t)), of_constr(u)])
    Lambda(na, t, c) => t2core_v_blk(7, [of_binder((na, t)), of_constr(c)])
    LetIn(na, b, t, c) =>
      t2core_v_blk(8, [of_binder((na, t)), of_constr(b), of_constr(c)])
    App(c, cl) => t2core_v_blk(9, [of_constr(c), of_array(of_constr, cl)])
    Const(cst, u) => t2core_v_blk(10, [of_constant(cst), of_instance(u)])
    Ind(ind, u) => t2core_v_blk(11, [of_inductive(ind), of_instance(u)])
    Construct(cstr, u) =>
      t2core_v_blk(12, [of_constructor(cstr), of_instance(u)])
    Case(ci, u, pms, p, iv, c, bl) => {
      // FIXME upstream: also change representation Ltac2-side?
      let ec = @kernel.expand_case(env, ci, u, pms, p, iv, c, bl)
      let c = (ec.ret, @engine.ERelevance::kind(sigma, ec.ret_relevance))
      t2core_v_blk(13, [
        of_case(ec.ci),
        of_pair(of_constr, t2core_of_relevance, c),
        t2core_of_case_invert(ec.invert),
        of_constr(ec.scrutinee),
        of_array(of_constr, ec.branches),
      ])
    }
    Fix(fp) => {
      let (nas, cs) = t2core_of_rec_declaration(fp.decl)
      t2core_v_blk(14, [
        of_array(of_int, fp.recindxs),
        of_int(fp.index),
        nas,
        cs,
      ])
    }
    CoFix(cfp) => {
      let (nas, cs) = t2core_of_rec_declaration(cfp.decl)
      t2core_v_blk(15, [of_int(cfp.index), nas, cs])
    }
    Proj(p, r, c) =>
      t2core_v_blk(16, [
        of_projection(p),
        t2core_of_relevance(@engine.ERelevance::kind(sigma, r)),
        of_constr(c),
      ])
    Int(n) => t2core_v_blk(17, [of_uint63(n)])
    Float(f) => t2core_v_blk(18, [of_float(f)])
    String(s) => t2core_v_blk(19, [of_pstring(s)])
    Array(u, t, def, ty) =>
      t2core_v_blk(20, [
        of_instance(u),
        of_array(of_constr, t),
        of_constr(def),
        of_constr(ty),
      ])
  }
}

///|
/// [constr_make]
fn t2core_constr_make(
  knd : Valexpr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @kernel.Constr {
  match to_block(knd) {
    (0, [n]) => {
      let n = to_int(n)
      @engine.mk_rel(n)
    }
    (1, [id]) => {
      let id = to_ident(id)
      @engine.mk_var(id)
    }
    (2, [n]) => {
      let n = to_int(n)
      @engine.mk_meta(n)
    }
    (3, [evk, args]) => {
      let evk = to_evar(evk)
      let args = to_array(to_constr, args)
      @engine.mk_levar(sigma, evk, args)
    }
    (4, [s]) => {
      let s = to_sort(s)
      @engine.mk_sort(s)
    }
    (5, [c, k, t]) => {
      let c = to_constr(c)
      let k = to_cast(k)
      let t = to_constr(t)
      @engine.mk_cast(c, k, t)
    }
    (6, [na, u]) => {
      let (na, t) = to_binder(na)
      let u = to_constr(u)
      @engine.mk_prod(na, t, u)
    }
    (7, [na, c]) => {
      let (na, t) = to_binder(na)
      let u = to_constr(c)
      @engine.mk_lambda(na, t, u)
    }
    (8, [na, b, c]) => {
      let (na, t) = to_binder(na)
      let b = to_constr(b)
      let c = to_constr(c)
      @engine.mk_letin(na, b, t, c)
    }
    (9, [c, cl]) => {
      let c = to_constr(c)
      let cl = to_array(to_constr, cl)
      @engine.mk_app_e(c, cl)
    }
    (10, [cst, u]) => {
      let cst = to_constant(cst)
      let u = to_instance(u)
      @engine.mk_const_u(cst, u)
    }
    (11, [ind, u]) => {
      let ind = to_inductive(ind)
      let u = to_instance(u)
      @engine.mk_ind_u(ind, u)
    }
    (12, [cstr, u]) => {
      let cstr = to_constructor(cstr)
      let u = to_instance(u)
      @engine.mk_construct_u(cstr, u)
    }
    (13, [ci, c, iv, t, bl]) => {
      let ci = to_case(ci)
      let c = to_pair(to_constr, t2core_to_relevance, c)
      let c = (c.0, @engine.ERelevance::make(c.1))
      let iv = t2core_to_case_invert(iv)
      let t = to_constr(t)
      let bl = to_array(to_constr, bl)
      @engine.contract_case_e(env, sigma, {
        ci,
        ret: c.0,
        ret_relevance: c.1,
        invert: iv,
        scrutinee: t,
        branches: bl,
      })
    }
    (14, [recs, i, nas, cs]) => {
      let recs = to_array(to_int, recs)
      let i = to_int(i)
      let def = t2core_to_rec_declaration(nas, cs)
      @engine.mk_fix({ recindxs: recs, index: i, decl: def, })
    }
    (15, [i, nas, cs]) => {
      let i = to_int(i)
      let def = t2core_to_rec_declaration(nas, cs)
      @engine.mk_cofix({ index: i, decl: def, })
    }
    (16, [p, r, c]) => {
      let p = to_projection(p)
      let r = t2core_to_relevance(r)
      let c = to_constr(c)
      @engine.mk_proj(p, @engine.ERelevance::make(r), c)
    }
    (17, [n]) => {
      let n = to_uint63(n)
      Int(n)
    }
    (18, [f]) => {
      let f = to_float(f)
      Float(f)
    }
    (19, [s]) => {
      let s = to_pstring(s)
      String(s)
    }
    (20, [u, t, def, ty]) => {
      let t = to_array(to_constr, t)
      let def = to_constr(def)
      let ty = to_constr(ty)
      let u = to_instance(u)
      Array(u, t, def, ty)
    }
    _ => abort("Tac2core.constr_make: assertion failed")
  }
}

///|
/// The [constr_in_context] external.
fn t2core_constr_in_context(
  id : String,
  t : @kernel.Constr,
  c : (Unit) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[@kernel.Constr] {
  @engine.tcl_bind(@engine.Goal::goals(), gls => {
    match gls {
      More(gl, tail=Empty) =>
        @engine.tcl_bind(gl, gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          let has_var = env.lookup_named(id) is Some(_)
          if has_var {
            @tactics.tcl_zeromsg(@lib.str("Variable already exists"))
          } else {
            let (sigma, t_rel) = {
              let t_ty = @pretyping.get_type_of(env, sigma, t)
              // If the user passed eg ['_] for the type we force it to
              // indeed be a type
              let (sigma, j) = @pretyping.type_judgment(env, sigma, {
                uj_val: t,
                uj_type: t_ty,
              })
              (sigma, @engine.ESorts::relevance_of_sort(j.utj_type))
            }
            let nenv = @engine.push_named(
              ProofVar,
              NLocalAssum(id, t_rel, t),
              env,
            )
            let (sigma, (evt, s)) = @engine.new_type_evar(
              nenv, sigma, @engine.univ_flexible,
            )
            let relevance = @engine.ESorts::relevance_of_sort(s)
            let (sigma, evk) = @engine.new_pure_evar(
              nenv.named_context_val(),
              sigma,
              relevance~,
              evt,
            )
            @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
              @engine.tcl_bind(
                @engine.PvUnsafe::tcl_setgoals(
                  @list.List([@engine.with_empty_state(evk)]),
                ),
                _ => {
                  @engine.tcl_bind(t2core_thaw(c), _ => {
                    @engine.tcl_bind(
                      @engine.PvUnsafe::tcl_setgoals(
                        @list.List([
                          @engine.goal_with_state(gl.goal(), gl.state()),
                        ]),
                      ),
                      _ => {
                        let args = @engine.identity_subst_val(
                          env.named_context_val(),
                        )
                        let args = @clib.SList::cons(@engine.mk_rel(1), args)
                        let ans = @engine.mk_evar((evk, args))
                        t2core_return(
                          @engine.mk_lambda(
                            @kernel.BinderAnnot::make(Name(id), t_rel),
                            t,
                            ans,
                          ),
                        )
                      },
                    )
                  })
                },
              )
            })
          }
        })
      _ => throw_(err_notfocussed)
    }
  })
}

///|
/// [of_ans] of [pattern_matches_subterm] and [pattern_matches_subterm_vect].
fn[A] t2core_of_subterm_ans(
  s : @clib.IStream[@pretyping.MatchingResult],
  f : (@sorted_map.SortedMap[String, @kernel.Constr]) -> A,
) -> @engine.Tactic[(@pretyping.MatchingContext, A)] {
  match s.peek() {
    INil => t2core_fail(err_matchfailure)
    ICons({ m_sub: (_, sub), m_ctx, }, s) => {
      let ans = f(sub)
      @engine.tcl_or(t2core_return((m_ctx, ans)), _ => {
        t2core_of_subterm_ans(s, f)
      })
    }
  }
}

///|
/// [Constr_matching.matches env sigma pat c], [None] on
/// [PatternMatchingFailure].
fn t2core_matches_opt(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pat : @pretyping.ConstrPattern,
  c : @kernel.Constr,
) -> @sorted_map.SortedMap[String, @kernel.Constr]? raise {
  Some(@pretyping.matches(env, sigma, pat, c)) catch {
    e =>
      if @lib.Loc::strip(e) is @pretyping.PatternMatchingFailure {
        None
      } else {
        raise e
      }
  }
}

///|
/// [match_pattern]
let t2core_match_pattern : FfiRepr[MatchPattern] = map_repr(
  (p : (Bool, @pretyping.ConstrPattern)) => {
    let (b, pat) = p
    if b {
      MatchPattern(pat)
    } else {
      MatchContext(pat)
    }
  },
  p => {
    match p {
      MatchPattern(pat) => (true, pat)
      MatchContext(pat) => (false, pat)
    }
  },
  pair(bool, pattern),
)

///|
/// Terms, primitive integers, extra equalities and patterns.
fn init_tac2core_2() -> Unit {
  // Terms
  // constr -> constr
  t2core_define("constr_type", arrow(constr, tac(valexpr)), c => {
    let get_type = (env, sigma) => {
      let (sigma, t) = @pretyping.type_of(env, sigma, c)
      let t = of_constr(t)
      @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), @engine.tcl_unit(t))
    }
    pf_apply(catch_exceptions=true, get_type)
  })
  // constr -> constr
  t2core_define("constr_equal", arrow(constr, arrow(constr, tac(bool))), c1 => {
    c2 => {
      @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
        t2core_return(@engine.eq_constr_e(sigma, c1, c2))
      })
    }
  })
  t2core_define("constr_kind", arrow(constr, eret(valexpr)), c => {
    (env, sigma) => t2core_constr_kind(c, env, sigma)
  })
  t2core_define("constr_make", arrow(valexpr, eret(constr)), knd => {
    (env, sigma) => t2core_constr_make(knd, env, sigma)
  })
  t2core_define("constr_check", arrow(constr, tac(valexpr)), c => {
    pf_apply((env, sigma) => {
      let r : Result[(@engine.EvarMap, @kernel.Constr), Error] = Ok(
        @pretyping.type_of(env, sigma, c),
      ) catch {
        e => Err(e)
      }
      match r {
        Ok((sigma, _)) =>
          @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
            t2core_return(t2core_of_result(of_constr, Ok(c)))
          })
        Err(e) =>
          if @lib.CErrors::noncritical(e) {
            let e = exninfo_capture(e)
            t2core_return(t2core_of_result(of_constr, Err(e)))
          } else {
            raise e
          }
      }
    })
  })
  t2core_define(
    "constr_liftn",
    arrow(int, arrow(int, arrow(constr, ret(constr)))),
    n => k => c => @engine.Vars::liftn(n, k, c),
  )
  t2core_define(
    "constr_substnl",
    arrow(list(constr), arrow(int, arrow(constr, ret(constr)))),
    l => k => c => @engine.Vars::substnl(l.to_array(), k, c),
  )
  t2core_define(
    "constr_closenl",
    arrow(list(ident), arrow(int, arrow(constr, tac(constr)))),
    ids => {
      k => {
        c => {
          @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
            t2core_return(
              @engine.Vars::substn_vars(sigma, k, ids.to_array(), c),
            )
          })
        }
      }
    },
  )
  t2core_define("constr_closedn", arrow(int, arrow(constr, tac(bool))), n => {
    c => {
      @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
        t2core_return(@engine.Vars::closedn(sigma, n, c))
      })
    }
  })
  t2core_define(
    "constr_noccur_between",
    arrow(int, arrow(int, arrow(constr, tac(bool)))),
    n => {
      m => {
        c => {
          @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
            t2core_return(@engine.Vars::noccur_between(sigma, n, m, c))
          })
        }
      }
    },
  )
  t2core_define("constr_case", arrow(inductive, tac(valexpr)), ind => {
    @engine.tcl_bind(@engine.tcl_env(), env => {
      match env.lookup_mind_opt(ind.mind) {
        Some(mib) if ind.idx >= 0 && ind.idx < mib.mind_packets.length() => {
          let ans = @pretyping.make_case_info(env, ind, MatchStyle)
          t2core_return(of_case(ans))
        }
        _ => throw_(err_notfound)
      }
    })
  })
  t2core_define("case_to_inductive", arrow(case, ret(inductive)), case_ => {
    case_.ind
  })
  t2core_define("constr_cast_default", ret(valexpr), of_cast(DEFAULTcast))
  t2core_define("constr_cast_vm", ret(valexpr), of_cast(VMcast))
  t2core_define("constr_cast_native", ret(valexpr), of_cast(NATIVEcast))
  t2core_define(
    "constr_in_context",
    arrow(ident, arrow(constr, arrow(thunk(unit), tac(constr)))),
    id => t => c => t2core_constr_in_context(id, t, c),
  )
  // preterm -> constr
  t2core_define("constr_flags", ret(pretype_flags), constr_flags)
  t2core_define(
    "pretype_flags_set_use_coercions",
    arrow(bool, arrow(pretype_flags, ret(pretype_flags))),
    b => flags => { ..flags, use_coercions: b, },
  )
  t2core_define(
    "pretype_flags_set_use_typeclasses",
    arrow(bool, arrow(pretype_flags, ret(pretype_flags))),
    b => flags => { ..flags, use_typeclasses: if b { UseTC } else { NoUseTC }, },
  )
  t2core_define(
    "pretype_flags_set_allow_evars",
    arrow(bool, arrow(pretype_flags, ret(pretype_flags))),
    b => flags => { ..flags, fail_evar: !b, },
  )
  t2core_define(
    "pretype_flags_set_nf_evars",
    arrow(bool, arrow(pretype_flags, ret(pretype_flags))),
    b => flags => { ..flags, expand_evars: b, },
  )
  t2core_define("expected_istype", ret(expected_type), IsType)
  t2core_define("expected_oftype", arrow(constr, ret(expected_type)), c => {
    OfType(c)
  })
  t2core_define(
    "expected_without_type_constraint",
    ret(expected_type),
    WithoutTypeConstraint,
  )
  t2core_define(
    "constr_pretype",
    arrow(pretype_flags, arrow(expected_type, arrow(preterm, tac(constr)))),
    flags => {
      expected_type => {
        c => {
          let pretype = (env, sigma) => {
            let (sigma, t) = @pretyping.understand_uconstr(
              flags~,
              expected_type~,
              env,
              sigma,
              c,
            )
            @engine.tcl_then(
              @engine.PvUnsafe::tcl_evars(sigma),
              @engine.tcl_unit(t),
            )
          }
          pf_apply(catch_exceptions=true, pretype)
        }
      }
    },
  )
  t2core_define(
    "constr_binder_make",
    arrow(option(ident), arrow(constr, tac(binder))),
    na => {
      ty => {
        pf_apply((env, sigma) => {
          let r : Result[@kernel.Relevance, Error] = Ok(
            @pretyping.relevance_of_type(env, sigma, ty),
          ) catch {
            e => Err(e)
          }
          match r {
            Ok(rel) => {
              let na : @kernel.Name = match na {
                None => Anonymous
                Some(id) => Name(id)
              }
              t2core_return((@kernel.BinderAnnot::make(na, rel), ty))
            }
            Err(e) =>
              if @lib.Loc::strip(e) is @pretyping.RetypeError(_) {
                let (_, info) = exninfo_capture(e)
                t2core_fail(
                  info~,
                  @lib.UserError(None, @lib.str("Not a type.")),
                )
              } else {
                raise e
              }
          }
        })
      }
    },
  )
  t2core_define(
    "constr_binder_unsafe_make",
    arrow(option(ident), arrow(t2core_relevance, arrow(constr, ret(binder)))),
    na => {
      rel => {
        ty => {
          let na : @kernel.Name = match na {
            None => Anonymous
            Some(id) => Name(id)
          }
          (@kernel.BinderAnnot::make(na, @engine.ERelevance::make(rel)), ty)
        }
      }
    },
  )
  t2core_define("constr_binder_name", arrow(binder, ret(option(ident))), b => {
    match b.0.name {
      Anonymous => None
      Name(id) => Some(id)
    }
  })
  t2core_define("constr_binder_type", arrow(binder, ret(constr)), b => b.1)
  t2core_define(
    "constr_binder_relevance",
    arrow(binder, ret(t2core_relevance)),
    b => @engine.Unsafe::to_relevance(b.0.relevance),
  )
  t2core_define(
    "constr_relevance_equal",
    arrow(t2core_relevance, arrow(t2core_relevance, eret(bool))),
    r1 => {
      r2 => {
        (_, sigma) => {
          @engine.ERelevance::equal(
            sigma,
            @engine.ERelevance::make(r1),
            @engine.ERelevance::make(r2),
          )
        }
      }
    },
  )
  t2core_define("constr_relevance_relevant", ret(t2core_relevance), Relevant)
  t2core_define(
    "constr_relevance_irrelevant",
    ret(t2core_relevance),
    Irrelevant,
  )
  t2core_define("constr_has_evar", arrow(constr, tac(bool)), c => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      t2core_return(@engine.has_undefined_evars(sigma, c))
    })
  })
  // Uint63
  t2core_define("uint63_compare", arrow(uint63, arrow(uint63, ret(int))), a => {
    b => @kernel.uint63_compare(a, b)
  })
  t2core_define("uint63_of_int", arrow(int, ret(uint63)), n => {
    @kernel.uint63_of_int(n)
  })
  t2core_define("uint63_print", arrow(uint63, ret(pp)), i => {
    @lib.str(@kernel.uint63_to_string(i))
  })
  // Extra equalities
  t2core_define("evar_equal", arrow(evar, arrow(evar, ret(bool))), a => {
    b => a == b
  })
  t2core_define("float_equal", arrow(float, arrow(float, ret(bool))), a => {
    b => @kernel.float64_equal(a, b)
  })
  t2core_define("uint63_equal", arrow(uint63, arrow(uint63, ret(bool))), a => {
    b => @kernel.uint63_equal(a, b)
  })
  t2core_define("meta_equal", arrow(int, arrow(int, ret(bool))), a => {
    b => a == b
  })
  t2core_define("constr_cast_equal", arrow(cast, arrow(cast, ret(bool))), a => {
    b => @pretyping.cast_kind_eq(a, b)
  })
  t2core_define("constant_equal", arrow(constant, arrow(constant, ret(bool))), a => {
    b => a.user_equal(b)
  })
  t2core_define("constr_case_equal", arrow(case, arrow(case, ret(bool))), x => {
    y => x.ind.user_equal(y.ind)
  })
  t2core_define(
    "constructor_equal",
    arrow(constructor_, arrow(constructor_, ret(bool))),
    a => b => a.user_equal(b),
  )
  t2core_define(
    "projection_equal",
    arrow(projection, arrow(projection, ret(bool))),
    a => b => a.user_equal(b),
  )
  // Patterns
  t2core_define(
    "pattern_empty_context",
    ret(matching_context),
    @pretyping.empty_context(),
  )
  t2core_define(
    "pattern_matches",
    arrow(pattern, arrow(constr, tac(valexpr))),
    pat => {
      c => {
        pf_apply((env, sigma) => {
          let ans = t2core_matches_opt(env, sigma, pat, c)
          match ans {
            None => t2core_fail(err_matchfailure)
            Some(ans) => {
              let ans = @list.List(@kernel.id_map_bindings(ans))
              let of_pair = (p : (String, @kernel.Constr)) => {
                of_tuple([of_ident(p.0), of_constr(p.1)])
              }
              t2core_return(of_list(of_pair, ans))
            }
          }
        })
      }
    },
  )
  t2core_define(
    "pattern_matches_subterm",
    arrow(
      pattern,
      arrow(constr, tac(pair(matching_context, list(pair(ident, constr))))),
    ),
    pat => {
      c => {
        pf_apply((env, sigma) => {
          let ans = @pretyping.match_subterm(
            env,
            sigma,
            (@sorted_set.SortedSet::empty(), pat),
            c,
          )
          t2core_of_subterm_ans(ans, sub => {
            @list.List(@kernel.id_map_bindings(sub))
          })
        })
      }
    },
  )
  t2core_define(
    "pattern_matches_vect",
    arrow(pattern, arrow(constr, tac(valexpr))),
    pat => {
      c => {
        pf_apply((env, sigma) => {
          let ans = t2core_matches_opt(env, sigma, pat, c)
          match ans {
            None => t2core_fail(err_matchfailure)
            Some(ans) => {
              let ans = @kernel.id_map_bindings(ans)
              let ans = ans.map(p => p.1)
              t2core_return(of_array(of_constr, ans))
            }
          }
        })
      }
    },
  )
  t2core_define(
    "pattern_matches_subterm_vect",
    arrow(pattern, arrow(constr, tac(pair(matching_context, array(constr))))),
    pat => {
      c => {
        pf_apply((env, sigma) => {
          let ans = @pretyping.match_subterm(
            env,
            sigma,
            (@sorted_set.SortedSet::empty(), pat),
            c,
          )
          t2core_of_subterm_ans(ans, sub => {
            @kernel.id_map_bindings(sub).map(p => p.1)
          })
        })
      }
    },
  )
  t2core_define(
    "pattern_matches_goal",
    arrow(
      bool,
      arrow(
        list(pair(option(t2core_match_pattern), t2core_match_pattern)),
        arrow(t2core_match_pattern, tac(valexpr)),
      ),
    ),
    rev => {
      hp => {
        cp => {
          @engine.tcl_bind(t2core_assert_focussed(), _ => {
            @engine.Goal::enter_one(gl => {
              let env = gl.env()
              let sigma = gl.sigma()
              let concl = gl.concl()
              @engine.tcl_bind(match_goal(env, sigma, concl, rev~, (hp, cp)), r => {
                let (hyps, ctx, subst) = r
                let empty_context = @pretyping.empty_context()
                let of_ctxopt = (ctx : @pretyping.MatchingContext?) => {
                  of_matching_context(ctx.unwrap_or(empty_context))
                }
                let hids = of_array(of_ident, hyps.map(h => h.0).to_array())
                let hbctx = of_array(
                  of_ctxopt,
                  hyps.filter_map(h => h.1).to_array(),
                )
                let hctx = of_array(of_ctxopt, hyps.map(h => h.2).to_array())
                let subs = of_array(
                  of_constr,
                  @kernel.id_map_bindings(subst).map(p => p.1),
                )
                let cctx = of_ctxopt(ctx)
                let ans = of_tuple([hids, hbctx, hctx, subs, cctx])
                @engine.tcl_unit(ans)
              })
            })
          })
        }
      }
    },
  )
  t2core_define(
    "pattern_instantiate",
    arrow(matching_context, arrow(constr, ret(constr))),
    ctx => c => @pretyping.instantiate_context(ctx, c),
  )
}
