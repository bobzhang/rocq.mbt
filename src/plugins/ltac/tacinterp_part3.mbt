// Port of plugins/ltac/tacinterp.ml (third part): generic arguments and
// the interpreter proper ([val_interp], [eval_tactic_ist],
// [interp_tacarg], [interp_app], [tactic_of_value], matches,
// [interp_ltac_constr] and [interp_atomic]).
//
// Deviations: see tacinterp.mbt. Besides:
// * The mutually recursive [val_interp], [eval_tactic_ist],
//   [interp_ltac_constr] of this part are the private
//   [tinterp_val_interp], [tinterp_eval_tactic_ist],
//   [tinterp_interp_ltac_constr]; the public functions of the same names
//   (defined after them upstream) are in tacinterp_part4.mbt.
// * The optional [?loc'] of [interp_ltac_reference] is always [None]
//   upstream and is dropped.
// * [FailError] is looked for through located errors ([Loc::strip]); the
//   decremented error keeps the location and the Ltac trace of the original
//   one (as [info] is kept upstream).

// Generic arguments ---------------------------------------------------------------

///|
/// An erased interpretation function of [Register(InterpObj)]: interprets a
/// globalized generic argument into a toplevel value.
type TinterpErasedInterp = (InterpSign, @pretyping.GlobGenericArgument) -> Ftactic[
  @pretyping.Val,
] raise

///|
/// [Register(InterpObj)] ([InterpObj.name = "interp"], in the anomalies
/// of the registry)
let tinterp_interp_register : @pretyping.GenRegister[TinterpErasedInterp] = @pretyping.GenRegister::new(
  "interp",
)

///|
/// [interp_fun]
pub type InterpFun[G, T] = (InterpSign, G) -> Ftactic[T] raise

///|
/// [Register.register_interp0 wit f]
pub fn[R, G, T] register_interp0(
  wit : @pretyping.GenargType[R, G, T],
  f : InterpFun[G, T],
) -> Unit {
  let gw = @pretyping.Genarg::glbwit(wit)
  let tw = @pretyping.Genarg::topwit(wit)
  let interp : TinterpErasedInterp = (ist, g) => {
    let x = @pretyping.Genarg::out_gen(gw, g)
    ftactic_map(
      x => {
        @pretyping.Geninterp::val_inject(@pretyping.Geninterp::val_tag(tw), x)
      },
      f(ist, x),
    )
  }
  tinterp_interp_register.register0(wit, interp)
}

///|
/// [interp_genarg] on the erased generic arguments: interprets a globalized
/// generic argument into the toplevel value [Val.inject (val_tag wit) v].
fn tinterp_interp_genarg_erased(
  ist : InterpSign,
  x : @pretyping.GlobGenericArgument,
) -> Ftactic[@pretyping.Val] raise {
  let wit_hyp_list = @pretyping.Genarg::wit_list(@tactics.wit_hyp)
  let wit_constr_list = @pretyping.Genarg::wit_list(@tactics.wit_constr)
  // Ad-hoc handling of some types.
  match
    @pretyping.Genarg::out_gen_opt(@pretyping.Genarg::glbwit(wit_hyp_list), x) {
    Some(l) =>
      ftactic_map(
        l => {
          @pretyping.Geninterp::val_inject(
            @pretyping.Geninterp::val_tag(
              @pretyping.Genarg::topwit(wit_hyp_list),
            ),
            l,
          )
        },
        tinterp_interp_genarg_var_list(ist, l),
      )
    None =>
      match
        @pretyping.Genarg::out_gen_opt(
          @pretyping.Genarg::glbwit(wit_constr_list),
          x,
        ) {
        Some(l) =>
          ftactic_map(
            l => {
              @pretyping.Geninterp::val_inject(
                @pretyping.Geninterp::val_tag(
                  @pretyping.Genarg::topwit(wit_constr_list),
                ),
                l,
              )
            },
            tinterp_interp_genarg_constr_list(ist, l),
          )
        None =>
          match x.view() {
            GAList(_, l) =>
              ftactic_map(
                vs => {
                  @pretyping.Val::make(@pretyping.Geninterp::val_typ_list(), vs)
                },
                ftactic_list_map(x => tinterp_interp_genarg_erased(ist, x), l),
              )
            GAOpt(_, None) =>
              ftactic_return(
                @pretyping.Val::make(@pretyping.Geninterp::val_typ_opt(), None),
              )
            GAOpt(_, Some(x)) =>
              ftactic_bind(tinterp_interp_genarg_erased(ist, x), x => {
                ftactic_return(
                  @pretyping.Val::make(
                    @pretyping.Geninterp::val_typ_opt(),
                    Some(x),
                  ),
                )
              })
            GAPair(p, q) =>
              ftactic_bind(tinterp_interp_genarg_erased(ist, p), p => {
                ftactic_bind(tinterp_interp_genarg_erased(ist, q), q => {
                  ftactic_return(
                    @pretyping.Val::make(
                      @pretyping.Geninterp::val_typ_pair(),
                      (p, q),
                    ),
                  )
                })
              })
            GAExtra(tag) => {
              let f = tinterp_interp_register.obj_of_tag(tag)
              f(ist, x)
            }
          }
      }
  }
}

///|
/// [interp_genarg wit ist x]
pub fn[R, G, T] interp_genarg(
  wit : @pretyping.GenargType[R, G, T],
  ist : InterpSign,
  v : G,
) -> Ftactic[T] raise {
  let tw = @pretyping.Genarg::topwit(wit)
  let x = @pretyping.Genarg::in_gen(@pretyping.Genarg::glbwit(wit), v)
  ftactic_map(
    v => {
      match
        @pretyping.Geninterp::val_project(@pretyping.Geninterp::val_tag(tw), v) {
        Some(v) => v
        None => abort("Assert_failure: Tacinterp.interp_genarg")
      }
    },
    tinterp_interp_genarg_erased(ist, x),
  )
}

///|
/// [generic_interp_genarg ist x]: interprets extended tactic generic
/// arguments.
pub fn generic_interp_genarg(
  ist : InterpSign,
  v : @pretyping.GlobGenericArgument,
) -> Ftactic[@pretyping.Val] raise {
  tinterp_interp_genarg_erased(ist, v)
}

// Profiling ---------------------------------------------------------------------

///|
/// [do_profile trace ?count_call tac]
fn[A] tinterp_do_profile(
  trace : LtacStack,
  count_call~ : Bool = true,
  tac : @engine.Tactic[A],
) -> @engine.Tactic[A] {
  @engine.do_profile_gen(
    (t : LtacStack) => {
      match t {
        More((_, c), tail=_) =>
          Some(pp_ltac_call_kind(c) catch { e => @lib.CErrors::print(e) })
        Empty => None
      }
    },
    trace,
    count_call~,
    tac,
  )
}

// The interpreter -------------------------------------------------------------------

///|
/// [val_interp ist ?appl tac]: interprets an l-tac expression into a value.
fn tinterp_val_interp(
  ist : InterpSign,
  appl~ : TinterpAppl = UnnamedAppl,
  tac : GlobTacticExpr,
) -> Ftactic[@pretyping.Val] raise {
  // The name [appl] of applied top-level Ltac names is ignored in
  // [value_interp]. It is installed in the second step by a call to
  // [name_vfun], because it gives more opportunities to detect a [VFun].
  // Otherwise a [Ltac t := let x := .. in tac] would never register its
  // name since it is syntactically a let, not a function.
  let value_interp = (ist : InterpSign) => {
    match tac.v {
      TacFun((it, body)) =>
        ftactic_return(
          tinterp_of_tacvalue_val(
            VFun(
              UnnamedAppl,
              tinterp_extract_trace(ist),
              extract_loc(ist),
              ist.lfun,
              it,
              body,
            ),
          ),
        )
      TacLetIn(true, l, u) => tinterp_interp_letrec(ist, l, u)
      TacLetIn(false, l, u) => tinterp_interp_letin(ist, l, u)
      TacMatchGoal(lz, lr, lmr) => tinterp_interp_match_goal(ist, lz, lr, lmr)
      TacMatch(lz, c, lmr) => tinterp_interp_match(ist, lz, c, lmr)
      TacArg(v) => tinterp_interp_tacarg(ist, v)
      _ =>
        // Delayed evaluation
        ftactic_return(
          tinterp_of_tacvalue_val(
            VFun(
              UnnamedAppl,
              tinterp_extract_trace(ist),
              extract_loc(ist),
              ist.lfun,
              @list.List([]),
              tac,
            ),
          ),
        )
    }
  }
  @lib.Control::check_for_interrupt()
  match tinterp_curr_debug(ist) {
    DebugOn(lev) => {
      let eval = (v : DebugInfo) => {
        let ist = { ..ist, extra: ist.extra.set(f_debug, v), }
        ftactic_bind(value_interp(ist), v => {
          ftactic_return(tinterp_name_vfun(appl, v))
        })
      }
      debug_prompt(lev, tac, eval, ist.lfun, ist.extra.get(tinterp_f_trace))
    }
    _ =>
      ftactic_bind(value_interp(ist), v => {
        ftactic_return(tinterp_name_vfun(appl, v))
      })
  }
}

///|
/// [eval_tactic_ist ist tac]
fn tinterp_eval_tactic_ist(
  ist : InterpSign,
  tac : GlobTacticExpr,
) -> @engine.Tactic[Unit] raise {
  let loc = tac.loc
  match tac.v {
    TacAtom(t) => {
      let call = LtacAtomCall(t)
      let (stack, _) = tinterp_push_trace((loc, call), ist)
      tinterp_do_profile(
        stack,
        tinterp_catch_error_tac_loc(loc, stack, tinterp_interp_atomic(ist, t)),
      )
    }
    TacFun(_) | TacLetIn(_, _, _) | TacMatchGoal(_, _, _) | TacMatch(_, _, _) =>
      tinterp_interp_tactic(ist, tac)
    TacId(Empty) =>
      @engine.tcl_lift(db_breakpoint(tinterp_curr_debug(ist), @list.List([])))
    TacId(s) => {
      let msgnl = ftactic_bind(tinterp_interp_message(ist, s), msg => {
        ftactic_return((@lib.hov(0, msg), @lib.hov(0, msg)))
      })
      let print = (m : (@lib.Pp, @lib.Pp)) => {
        @engine.tcl_lift(@engine.NonLogical::print_info(m.1))
      }
      let log = (m : (@lib.Pp, @lib.Pp)) => @engine.PvTrace::log(() => m.0)
      let brk = @engine.tcl_lift(db_breakpoint(tinterp_curr_debug(ist), s))
      ftactic_run(msgnl, msgnl => {
        @engine.tcl_then(print(msgnl), @engine.tcl_then(log(msgnl), brk))
      })
    }
    TacFail(g, n, s) => {
      let msg = tinterp_interp_message(ist, s)
      let tac = (l : @lib.Pp) => {
        @tactics.tcl_failn(tinterp_interp_nat_or_var(ist, n), l)
      }
      let tac = match g {
        TacLocal => (l : @lib.Pp) => @engine.tcl_independent(tac(l))
        TacGlobal => tac
      }
      ftactic_run(msg, tac)
    }
    TacProgress(tac) => @tactics.tcl_progress(tinterp_interp_tactic(ist, tac))
    TacAbstract(t, ido) => {
      let call = LtacMLCall(tac)
      let (stack, _) = tinterp_push_trace((None, call), ist)
      tinterp_do_profile(
        stack,
        tinterp_catch_error_tac(
          stack,
          @engine.Goal::enter(gl => {
            let env = gl.env()
            let sigma = gl.sigma()
            let t = tinterp_interp_tactic(ist, t)
            let ido = match ido {
              None => None
              Some(id) => Some(interp_ident(ist, env, sigma, id))
            }
            @tactics.tcl_abstract(ido, t)
          }),
        ),
      )
    }
    TacThen(t1, t) => {
      let t = tinterp_interp_tactic(ist, t)
      let t1 = tinterp_interp_tactic(ist, t1)
      @tactics.tcl_then(t1, t)
    }
    TacDispatch(tl) =>
      @engine.tcl_dispatch(tl.map(t => tinterp_interp_tactic(ist, t)))
    TacExtendTac(tf, t, tl) => {
      let tl = tinterp_interp_tactic_array_to_list(ist, tl)
      let t = tinterp_interp_tactic(ist, t)
      let tf = tinterp_interp_tactic_array_to_list(ist, tf)
      @engine.tcl_extend(tf, t, tl)
    }
    TacThens(t1, tl) => {
      let tl = tl.map(t => tinterp_interp_tactic(ist, t))
      let t1 = tinterp_interp_tactic(ist, t1)
      @tactics.tcl_thens(t1, tl)
    }
    TacThens3parts(t1, tf, t, tl) => {
      let tl = tl.map(t => tinterp_interp_tactic(ist, t))
      let t = tinterp_interp_tactic(ist, t)
      let tf = tf.map(t => tinterp_interp_tactic(ist, t))
      let t1 = tinterp_interp_tactic(ist, t1)
      @tactics.tcl_thens3parts(t1, tf, t, tl)
    }
    TacDo(n, tac) => {
      let tac = tinterp_interp_tactic(ist, tac)
      @tactics.tcl_do(tinterp_interp_nat_or_var(ist, n), tac)
    }
    TacTimeout(n, tac) => {
      let tac = tinterp_interp_tactic(ist, tac)
      @tactics.tcl_timeout(tinterp_interp_nat_or_var(ist, n), tac)
    }
    TacTime(s, tac) => @tactics.tcl_time(s, tinterp_interp_tactic(ist, tac))
    TacTry(tac) => @tactics.tcl_try(tinterp_interp_tactic(ist, tac))
    TacRepeat(tac) => @tactics.tcl_repeat(tinterp_interp_tactic(ist, tac))
    TacOr(tac1, tac2) => {
      let tac2 = tinterp_interp_tactic(ist, tac2)
      let tac1 = tinterp_interp_tactic(ist, tac1)
      @tactics.tcl_or(tac1, tac2)
    }
    TacOnce(tac) => @tactics.tcl_once(tinterp_interp_tactic(ist, tac))
    TacExactlyOnce(tac) =>
      @tactics.tcl_exactly_once(tinterp_interp_tactic(ist, tac))
    TacIfThenCatch(t, tt, te) =>
      @tactics.tcl_ifcatch(
        tinterp_interp_tactic(ist, t),
        () => tinterp_interp_tactic(ist, tt),
        () => tinterp_interp_tactic(ist, te),
      )
    TacOrelse(tac1, tac2) => {
      let tac2 = tinterp_interp_tactic(ist, tac2)
      let tac1 = tinterp_interp_tactic(ist, tac1)
      @tactics.tcl_orelse(tac1, tac2)
    }
    TacFirst(l) => @tactics.tcl_first(l.map(t => tinterp_interp_tactic(ist, t)))
    TacSolve(l) => @tactics.tcl_solve(l.map(t => tinterp_interp_tactic(ist, t)))
    TacArg(_) =>
      ftactic_run(tinterp_val_interp(tinterp_ensure_loc(loc, ist), tac), v => {
        tactic_of_val(ist, v)
      })
    TacSelect(sel, tac) =>
      @proofs.tcl_select(sel, tinterp_interp_tactic(ist, tac))
    // For extensions
    TacAlias(s, l) => {
      let alias_ = interp_alias(s)
      @engine.tcl_bind(@engine.tcl_proof_info(), info => {
        let (_name, poly) = info
        let interp_vars = ftactic_list_map(
          v => tinterp_interp_tacarg(ist, v),
          l,
        )
        let tac = (l : @list.List[@pretyping.Val]) => {
          let lfun = tinterp_fold_right2_add(alias_.alias_args, l, ist.lfun)
          let trace = tinterp_push_trace((loc, LtacNotationCall(s)), ist)
          let ist : InterpSign = {
            lfun,
            poly,
            extra: tinterp_add_extra_loc(
              loc,
              tinterp_add_extra_trace(trace, ist.extra),
            ),
          }
          ftactic_bind(tinterp_val_interp(ist, alias_.alias_body), v => {
            ftactic_lift(tactic_of_val(ist, v))
          })
        }
        let tac = ftactic_bind(interp_vars, lr => {
          ftactic_bind(ftactic_lift(tinterp_name_env()), es => {
            let (env, sigma) = es
            let name = () => {
              pr_alias(v => tinterp_print_top_val(env, sigma, v), 0, s, lr)
            }
            // spiwack: this use of name_tactic is not robust to a change of
            // implementation of [Ftactic]. In such a situation, some more
            // elaborate solution will have to be used.
            @engine.PvTrace::name_tactic(tinterp_lazy_msg(name), tac(lr))
          })
        })
        let tac = {
          let len1 = alias_.alias_args.length()
          let len2 = l.length()
          if len1 == len2 {
            tac
          } else {
            @tactics.tcl_zeromsg(
              @lib.str("Arguments length mismatch: expected ") +
              @lib.int(len1) +
              @lib.str(", found ") +
              @lib.int(len2),
            )
          }
        }
        ftactic_run(tac, _ => @engine.tcl_unit(()))
      })
    }
    TacML(opn, l) => {
      let trace = tinterp_push_trace((loc, LtacMLCall(tac)), ist)
      let ist = { ..ist, extra: ist.extra.set(tinterp_f_trace, trace), }
      let tac = interp_ml_tactic(opn)
      let args = ftactic_list_map_right(a => tinterp_interp_tacarg(ist, a), l)
      let tac = fn(
        args : @list.List[@pretyping.Val],
      ) -> @engine.Tactic[Unit] raise {
        @engine.tcl_bind(tinterp_name_env(), es => {
          let (env, sigma) = es
          let name = () => {
            pr_extend(v => tinterp_print_top_val(env, sigma, v), 0, opn, args)
          }
          let (stack, _) = trace
          @engine.PvTrace::name_tactic(
            tinterp_lazy_msg(name),
            tinterp_catch_error_tac_loc(loc, stack, tac(args, ist)),
          )
        })
      }
      ftactic_run(args, tac)
    }
  }
}

///|
/// [Array.map_to_list (interp_tactic ist) a]
fn tinterp_interp_tactic_array_to_list(
  ist : InterpSign,
  a : Array[GlobTacticExpr],
) -> @list.List[@engine.Tactic[Unit]] raise {
  let res = []
  for t in a {
    res.push(tinterp_interp_tactic(ist, t))
  }
  @list.List(res)
}

///|
/// [List.fold_right2 (fun x v accu -> Id.Map.add x v accu) xs vs lfun]
fn tinterp_fold_right2_add(
  xs : @list.List[String],
  vs : @list.List[@pretyping.Val],
  lfun : @sorted_map.SortedMap[String, @pretyping.Val],
) -> @sorted_map.SortedMap[String, @pretyping.Val] raise {
  if xs.length() != vs.length() {
    raise @clib.InvalidArgument("List.fold_right2")
  }
  let mut acc = lfun
  for p in xs.zip(vs).rev() {
    acc = acc.insert(p.0, p.1)
  }
  acc
}

///|
/// [force_vrec ist v]
fn tinterp_force_vrec(
  ist : InterpSign,
  v : @pretyping.Val,
) -> Ftactic[@pretyping.Val] raise {
  match tinterp_to_tacvalue_val(v) {
    Some(VRec(lfun, body)) =>
      tinterp_val_interp({ ..ist, lfun: lfun.val, }, body)
    _ => ftactic_return(v)
  }
}

///|
/// [interp_ltac_reference mustbetac ist r]
fn tinterp_interp_ltac_reference(
  mustbetac : Bool,
  ist : InterpSign,
  r : GRef,
) -> Ftactic[@pretyping.Val] raise {
  match r {
    ArgVar({ loc, v: id, }) => {
      let v = match ist.lfun.get(id) {
        Some(v) => v
        None => tinterp_in_gen(@pretyping.Genarg::topwit(@tactics.wit_hyp), id)
      }
      ftactic_bind(tinterp_force_vrec(ist, v), v => {
        ftactic_bind(ftactic_lift(tinterp_propagate_trace(ist, loc, id, v)), v => {
          if mustbetac {
            ftactic_return(tinterp_coerce_to_tactic(loc, id, v))
          } else {
            ftactic_return(v)
          }
        })
      })
    }
    ArgArg((loc, r)) =>
      @engine.tcl_bind(@engine.tcl_proof_info(), info => {
        let (_name, poly) = info
        let ids = tinterp_extract_ids(
          @list.List([]),
          ist.lfun,
          @sorted_set.SortedSet::empty(),
        )
        let loc_info = (loc, LtacNameCall(r))
        let extra = ist.extra.set(f_avoid_ids, ids)
        let trace = tinterp_push_trace(loc_info, ist)
        let extra = extra.set(tinterp_f_trace, trace)
        let ist : InterpSign = {
          lfun: @sorted_map.SortedMap::empty(),
          poly,
          extra,
        }
        let appl = GlbAppl(@list.List::singleton((r, @list.List([]))))
        // We call a global ltac reference: add a loc on its executation only
        // if not already in another global reference
        let ist = tinterp_ensure_loc(loc, ist)
        let (stack, _) = trace
        tinterp_do_profile(
          stack,
          count_call=false,
          tinterp_catch_error_tac_loc(
            // loc for interpretation
            loc,
            stack,
            tinterp_val_interp(ist, appl~, interp_ltac(r)),
          ),
        )
      })
  }
}

///|
/// [interp_tacarg ist arg]
fn tinterp_interp_tacarg(
  ist : InterpSign,
  arg : GlobTacticArg,
) -> Ftactic[@pretyping.Val] raise {
  match arg {
    TacGeneric(_, arg) => generic_interp_genarg(ist, arg)
    Reference(r) => tinterp_interp_ltac_reference(false, ist, r)
    ConstrMayEval(c) =>
      ftactic_enter(gl => {
        let sigma = gl.sigma()
        let env = gl.env()
        let (sigma, c_interp) = tinterp_interp_constr_may_eval(
          ist, env, sigma, c,
        )
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          ftactic_return(Value::of_constr(c_interp)),
        )
      })
    TacCall({ v: (r, Empty), .. }) =>
      tinterp_interp_ltac_reference(true, ist, r)
    TacCall({ loc, v: (f, l), }) =>
      ftactic_bind(tinterp_interp_ltac_reference(true, ist, f), fv => {
        ftactic_bind(ftactic_list_map(a => tinterp_interp_tacarg(ist, a), l), largs => {
          tinterp_interp_app(loc, ist, fv, largs)
        })
      })
    TacFreshId(l) =>
      ftactic_enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let id = tinterp_interp_fresh_id(ist, env, sigma, l)
        ftactic_return(
          tinterp_in_gen(
            @pretyping.Genarg::topwit(wit_intropattern),
            @lib.CAst::make(IntroNaming(IntroIdentifier(id))),
          ),
        )
      })
    TacPretype(c) =>
      ftactic_enter(gl => {
        let sigma = gl.sigma()
        let env = gl.env()
        let c = interp_uconstr(ist, env, sigma, c)
        let (sigma, c) = type_uconstr(ist, c)(env, sigma)
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          ftactic_return(Value::of_constr(c)),
        )
      })
    TacNumgoals =>
      ftactic_lift(
        @engine.tcl_bind(@engine.numgoals(), i => {
          @engine.tcl_unit(Value::of_int(i))
        }),
      )
    Tacexp(t) => tinterp_val_interp(ist, t.0)
  }
}

///|
/// Whether the body of a closure without arguments was not delayed by
/// [val_interp] ([TacFun], [TacLetIn], [TacMatchGoal], [TacMatch] or
/// [TacArg]).
fn tinterp_is_value_body(body : GlobTacticExpr) -> Bool {
  match body.v {
    TacFun(_)
    | TacLetIn(_, _, _)
    | TacMatchGoal(_, _, _)
    | TacMatch(_, _, _)
    | TacArg(_) => true
    _ => false
  }
}

///|
/// [interp_app loc ist fv largs]: interprets an application node.
fn tinterp_interp_app(
  loc : @lib.Loc?,
  ist : InterpSign,
  fv : @pretyping.Val,
  largs : @list.List[@pretyping.Val],
) -> Ftactic[@pretyping.Val] raise {
  @engine.tcl_bind(@engine.tcl_proof_info(), info => {
    let (_name, poly) = info
    match tinterp_to_tacvalue_val(fv) {
      None | Some(VRec(_, _)) =>
        @tactics.tcl_zeromsg(@lib.str("Illegal tactic application."))
      // if var=[] and body has been delayed by val_interp, then body is not
      // a tactic that expects arguments. Otherwise Ltac goes into an
      // infinite loop (val_interp puts a VFun back on body, and then
      // interp_app is called again...)
      Some(VFun(appl, trace, _, olfun, vars, body)) if !vars.is_empty() ||
        tinterp_is_value_body(body) => {
        let (extfun, lvar, lval) = tinterp_head_with_value(vars, largs)
        let newlfun = extfun.fold(init=olfun, (accu, b) => accu.insert(b.0, b.1))
        if lvar.is_empty() {
          let evaluated = {
            let ist : InterpSign = {
              lfun: newlfun,
              poly,
              extra: ist.extra.set(tinterp_f_trace, trace),
            }
            let (stack, _) = trace
            ftactic_bind(
              tinterp_do_profile(
                stack,
                count_call=false,
                tinterp_catch_error_tac_loc(
                  loc,
                  stack,
                  tinterp_val_interp(tinterp_ensure_loc(loc, ist), body),
                ),
              ),
              v => {
                ftactic_return(
                  tinterp_name_vfun(tinterp_push_appl(appl, largs), v),
                )
              },
            )
          }
          ftactic_bind(
            tinterp_wrap_error(evaluated, e => {
              @engine.tcl_then(
                @engine.tcl_lift(
                  tinterp_debugging_exception_step(ist, false, e, () => {
                    @lib.str("evaluation")
                  }),
                ),
                @engine.tcl_zero(e),
              )
            }),
            v => {
              // No errors happened, we propagate the trace
              let v = tinterp_append_trace(trace, v)
              let call_debug = (env : (@kernel.Env, @engine.EvarMap)?) => {
                @engine.tcl_lift(
                  tinterp_debugging_step(ist, () => {
                    @lib.str("evaluation returns") +
                    @lib.fnl() +
                    taccoerce_pr_value(env, v)
                  }),
                )
              }
              // OCaml evaluates the right operand of [<*>] first
              let rest = if lval.is_empty() {
                ftactic_return(v)
              } else {
                tinterp_interp_app(loc, ist, v, lval)
              }
              let dbg = match @printing.generic_val_print(v) {
                TopPrinterBasic(_) => call_debug(None)
                TopPrinterNeedsContext(_) | TopPrinterNeedsContextAndLevel(_) =>
                  @engine.Goal::enter(gl => {
                    call_debug(Some((gl.env(), gl.sigma())))
                  })
              }
              @engine.tcl_then(dbg, rest)
            },
          )
        } else {
          ftactic_return(
            tinterp_of_tacvalue_val(
              VFun(
                tinterp_push_appl(appl, largs),
                trace,
                loc,
                newlfun,
                lvar,
                body,
              ),
            ),
          )
        }
      }
      Some(VFun(_, _, _, _, _, _)) => {
        let extra_args = largs.length()
        @tactics.tcl_zeromsg(
          @lib.str("Illegal tactic application: got ") +
          @lib.str(extra_args.to_string()) +
          @lib.str(" extra ") +
          @lib.str(@clib.CString::plural(extra_args, "argument")) +
          @lib.str("."),
        )
      }
    }
  })
}

///|
/// [tactic_of_val ist vle]: gives the tactic corresponding to the tactic
/// value.
pub fn tactic_of_val(
  ist : InterpSign,
  v : @pretyping.Val,
) -> @engine.Tactic[Unit] raise {
  match Value::to_tacvalue(v) {
    Some(vle) => tactic_of_value(ist, vle)
    None => {
      let name = v.typ_repr()
      @tactics.tcl_zeromsg(
        @lib.str("Expression does not evaluate to a tactic (got a ") +
        @lib.str(name) +
        @lib.str(")."),
      )
    }
  }
}

///|
/// [tactic_of_value ist v]
pub fn tactic_of_value(
  ist : InterpSign,
  v : TacValue,
) -> @engine.Tactic[Unit] raise {
  match tinterp_to_tacvalue_v(v) {
    VFun(appl, trace, loc, lfun, Empty, t) =>
      @engine.tcl_bind(@engine.tcl_proof_info(), info => {
        let (_name, poly) = info
        let ist : InterpSign = {
          lfun,
          poly,
          // todo: debug stack needs "trace" but that gives incorrect results
          // for profiling Couldn't figure out how to make them play together.
          // Currently no way both can be enabled. Perhaps profiling should
          // be redesigned as suggested in profile_ltac.mli
          extra: ist.extra.set(
            tinterp_f_trace,
            if @engine.get_profiling() {
              tinterp_empty_trace()
            } else {
              trace
            },
          ),
        }
        let tac = tinterp_name_if_glob(appl, tinterp_eval_tactic_ist(ist, t))
        let (stack, _) = trace
        tinterp_do_profile(stack, tinterp_catch_error_tac_loc(loc, stack, tac))
      })
    VFun(appl, (stack, _), _loc, vmap, vars, _) => {
      let tactic_nm = match appl {
        UnnamedAppl => "An unnamed user-defined tactic"
        GlbAppl(apps) => {
          let nms = apps.map(a => {
            @library.string_of_qualid(shortest_qualid_of_tactic(a.0))
          })
          match nms {
            Empty => abort("Assert_failure: Tacinterp.tactic_of_value")
            // TODO: when do we not have a singleton?
            More(kn, tail=_) => "The user-defined tactic \"" + kn + "\""
          }
        }
      }
      let numargs = vars.length()
      let givenargs = @kernel.id_map_bindings(vmap).map(b => b.0)
      let numgiven = givenargs.length()
      let first_var = match vars {
        More(na, tail=_) => na
        Empty => abort("Failure: hd")
      }
      let pr_name = match first_var {
        Name(id) => @lib.str(id)
        Anonymous => @lib.str("_")
      }
      tinterp_catch_error_tac(
        stack,
        @tactics.tcl_zeromsg(
          @lib.str(tactic_nm) +
          @lib.str(" was not fully applied:") +
          @lib.spc() +
          @lib.str("There is a missing argument for variable") +
          @lib.spc() +
          pr_name +
          (if numargs > 1 {
            @lib.spc() +
            @lib.str("and ") +
            @lib.int(numargs - 1) +
            @lib.str(" more")
          } else {
            @lib.mt()
          }) +
          @lib.pr_comma() +
          (match numgiven {
            0 => @lib.str("no arguments at all were provided.")
            1 => @lib.str("1 argument was provided.")
            _ => @lib.int(numgiven) + @lib.str(" arguments were provided.")
          }),
        ),
      )
    }
    VRec(_, _) =>
      @tactics.tcl_zeromsg(@lib.str("A fully applied tactic is expected."))
  }
}

///|
/// [interp_letrec ist llc u]: interprets the clauses of a recursive LetIn.
fn tinterp_interp_letrec(
  ist : InterpSign,
  llc : @list.List[(@lib.CAst[@kernel.Name], GlobTacticArg)],
  u : GlobTacticExpr,
) -> Ftactic[@pretyping.Val] raise {
  // delay for the effects of [lref], just in case.
  @engine.tcl_bind(@engine.tcl_unit(()), _ => {
    let lref = Ref(ist.lfun)
    let lfun = llc.fold(init=ist.lfun, (accu, nb) => {
      let (na, b) = nb
      let v = tinterp_of_tacvalue_val(VRec(lref, @lib.CAst::make(TacArg(b))))
      match na.v {
        Name(id) => accu.insert(id, v)
        Anonymous => accu
      }
    })
    lref.val = lfun
    let ist = { ..ist, lfun, }
    tinterp_val_interp(ist, u)
  })
}

///|
/// [interp_letin ist llc u]: interprets the clauses of a LetIn.
fn tinterp_interp_letin(
  ist : InterpSign,
  llc : @list.List[(@lib.CAst[@kernel.Name], GlobTacticArg)],
  u : GlobTacticExpr,
) -> Ftactic[@pretyping.Val] raise {
  fn fold(
    lfun : @sorted_map.SortedMap[String, @pretyping.Val],
    l : @list.List[(@lib.CAst[@kernel.Name], GlobTacticArg)],
  ) -> Ftactic[@pretyping.Val] raise {
    match l {
      Empty => {
        let ist = { ..ist, lfun, }
        tinterp_val_interp(ist, u)
      }
      More((na, body), tail=defs) =>
        ftactic_bind(tinterp_interp_tacarg(ist, body), v => {
          let lfun = match na.v {
            Name(id) => lfun.insert(id, v)
            Anonymous => lfun
          }
          fold(lfun, defs)
        })
    }
  }

  fold(ist.lfun, llc)
}

///|
/// [interp_match_success ist succ]: interprets a single matching success
/// (of type [Tactic_matching.t]).
fn tinterp_interp_match_success(
  ist : InterpSign,
  m : TacMatchResult[GlobTacticExpr],
) -> Ftactic[@pretyping.Val] raise {
  let { subst, context, terms, lhs, } = m
  @engine.tcl_bind(@engine.tcl_proof_info(), info => {
    let (_name, poly) = info
    let mut lctxt : @sorted_map.SortedMap[String, @pretyping.Val] = @sorted_map.SortedMap::empty()
    for id, c in context {
      lctxt = lctxt.insert(id, Value::of_constr_context(c))
    }
    let mut hyp_subst : @sorted_map.SortedMap[String, @pretyping.Val] = @sorted_map.SortedMap::empty()
    for id, c in terms {
      hyp_subst = hyp_subst.insert(id, Value::of_constr(c))
    }
    let lfun = tinterp_extend_values_with_bindings(
      subst,
      tinterp_union_lfun(tinterp_union_lfun(lctxt, hyp_subst), ist.lfun),
    )
    let ist = { ..ist, lfun, }
    ftactic_bind(tinterp_val_interp(ist, lhs), v => {
      match tinterp_to_tacvalue_val(v) {
        Some(VFun(appl, trace, loc, lfun, Empty, t)) => {
          let ist : InterpSign = {
            lfun,
            poly,
            extra: ist.extra.set(tinterp_f_trace, trace),
          }
          let tac = tinterp_eval_tactic_ist(ist, t)
          let dummy = VFun(
            appl,
            tinterp_extract_trace(ist),
            loc,
            @sorted_map.SortedMap::empty(),
            @list.List([]),
            @lib.CAst::make(TacId(@list.List([]))),
          )
          let (stack, _) = trace
          tinterp_catch_error_tac(
            stack,
            @engine.tcl_then(
              tac,
              ftactic_return(tinterp_of_tacvalue_val(dummy)),
            ),
          )
        }
        _ => ftactic_return(v)
      }
    })
  })
}

///|
/// The [break] function of [interp_match_successes]: a [FailError] of
/// level [n > 0] is decremented, the other errors stop the backtracking.
fn tinterp_match_break(e : Error) -> Error? {
  match @lib.Loc::strip(e) {
    @tactics.FailError(0, _) => None
    @tactics.FailError(n, s) => {
      let e2 : Error = @tactics.FailError(n - 1, s)
      let e2 = match @lib.Loc::get_loc(e) {
        Some(loc) => @lib.Loc::add_loc(e2, loc)
        None => e2
      }
      match ltac_trace_get(e) {
        Some(t) => ltac_trace_set(e2, t)
        None => ()
      }
      Some(e2)
    }
    _ => None
  }
}

///|
/// [interp_match_successes lz ist s]: interprets the stream of matching of
/// successes [s]. If [lz] is set to true, then only the first success is
/// considered, otherwise further successes are tried if the left-hand side
/// fails.
fn tinterp_interp_match_successes(
  lz : LazyFlag,
  ist : InterpSign,
  s : @engine.Tactic[TacMatchResult[GlobTacticExpr]],
) -> Ftactic[@pretyping.Val] {
  let general = @engine.tcl_bind(
    @engine.tcl_break(e => tinterp_match_break(e), s),
    ans => tinterp_interp_match_success(ist, ans),
  )
  match lz {
    General => general
    Select => {
      // Only keep the first matching result, we don't backtrack on it
      let s = @engine.tcl_once(s)
      @engine.tcl_bind(s, ans => tinterp_interp_match_success(ist, ans))
    }
    Once =>
      // Once a tactic has succeeded, do not backtrack anymore
      @engine.tcl_once(general)
  }
}

///|
/// [interp_match ist lz constr lmr]: interprets the Match expressions.
fn tinterp_interp_match(
  ist : InterpSign,
  lz : LazyFlag,
  constr : GlobTacticExpr,
  lmr : @list.List[MatchRule[GPat, GlobTacticExpr]],
) -> Ftactic[@pretyping.Val] raise {
  ftactic_bind(
    tinterp_wrap_error(tinterp_interp_ltac_constr(ist, constr), e => {
      @engine.tcl_then(
        @engine.tcl_lift(
          tinterp_debugging_exception_step(ist, true, e, () => {
            @lib.str("evaluation of the matched expression")
          }),
        ),
        @engine.tcl_zero(e),
      )
    }),
    constr => {
      ftactic_enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let ilr = tinterp_read_match_rule(ist, env, sigma, lmr)
        tinterp_interp_match_successes(
          lz,
          ist,
          match_term(env, sigma, constr, ilr),
        )
      })
    },
  )
}

///|
/// [interp_match_goal ist lz lr lmr]: interprets the Match Context
/// expressions.
fn tinterp_interp_match_goal(
  ist : InterpSign,
  lz : LazyFlag,
  lr : Bool,
  lmr : @list.List[MatchRule[GPat, GlobTacticExpr]],
) -> Ftactic[@pretyping.Val] {
  ftactic_enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let hyps = gl.hyps()
    let hyps = if lr { hyps.rev() } else { hyps }
    let concl = gl.concl()
    let ilr = tinterp_read_match_rule(ist, env, sigma, lmr)
    tinterp_interp_match_successes(
      lz,
      ist,
      match_goal(env, sigma, hyps, concl, ilr),
    )
  })
}

///|
/// [interp_ltac_constr ist e]: interprets tactic expressions, returns a
/// "constr".
fn tinterp_interp_ltac_constr(
  ist : InterpSign,
  e : GlobTacticExpr,
) -> Ftactic[@kernel.Constr] raise {
  ftactic_bind(
    tinterp_wrap_error(tinterp_val_interp(ist, e), err => {
      if tinterp_is_not_found(err) {
        ftactic_enter(gl => {
          let env = gl.env()
          @engine.tcl_then(
            @engine.tcl_lift(
              tinterp_debugging_step(ist, () => {
                @lib.str("evaluation failed for") +
                @lib.fnl() +
                pr_glob_tactic(env, e)
              }),
            ),
            @engine.tcl_zero(@library.NotFound),
          )
        })
      } else {
        @engine.tcl_zero(err)
      }
    }),
    result => {
      ftactic_enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        try {
          let cresult = coerce_to_closed_constr(env, result)
          @engine.tcl_then(
            @engine.tcl_lift(
              tinterp_debugging_step(ist, () => {
                pr_glob_tactic(env, e) +
                @lib.fnl() +
                @lib.str(" has value ") +
                @lib.fnl() +
                @printing.pr_econstr_env(env, sigma, cresult)
              }),
            ),
            ftactic_return(cresult),
          )
        } catch {
          exn if tinterp_is_cannot_coerce(exn) => {
            let env = gl.env()
            @tactics.tcl_zeromsg(
              @lib.str("Must evaluate to a closed term") +
              @lib.fnl() +
              @lib.str("offending expression: ") +
              @lib.fnl() +
              tinterp_pr_inspect(env, e, result),
            )
          }
          exn => raise exn
        }
      })
    },
  )
}

///|
/// [interp_tactic ist tac]: interprets tactic expressions, returns a
/// "tactic".
fn tinterp_interp_tactic(
  ist : InterpSign,
  tac : GlobTacticExpr,
) -> @engine.Tactic[Unit] raise {
  ftactic_run(tinterp_val_interp(ist, tac), v => tactic_of_val(ist, v))
}

///|
/// [name_atomic ?env tacexpr tac]: provides a "name" for the trace to
/// atomic tactics.
fn tinterp_name_atomic(
  env? : @kernel.Env,
  tacexpr : AtomicTacticExpr,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  let env = match env {
    Some(e) => @engine.tcl_unit(e)
    None => @engine.tcl_env()
  }
  @engine.tcl_bind(env, env => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let name = () => pr_atomic_tactic(env, sigma, tacexpr)
      @engine.PvTrace::name_tactic(tinterp_lazy_msg(name), tac)
    })
  })
}

///|
/// [Option.fold_left_map (interp_open_constr_with_bindings ist env) sigma
/// cbo]
fn tinterp_interp_open_constr_with_bindings_opt(
  ist : InterpSign,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cbo : @proofs.WithBindings[@interp.GlobConstrAndExpr]?,
) -> (@engine.EvarMap, @proofs.WithBindings[@kernel.Constr]?) raise {
  match cbo {
    None => (sigma, None)
    Some(cb) => {
      let (sigma, cb) = interp_open_constr_with_bindings(ist, env, sigma, cb)
      (sigma, Some(cb))
    }
  }
}

///|
/// [interp_atomic ist tac]: interprets a primitive tactic.
fn tinterp_interp_atomic(
  ist : InterpSign,
  tac : GlobAtomicTacticExpr,
) -> @engine.Tactic[Unit] raise {
  match tac {
    // Basic tactics
    TacIntroPattern(ev, l) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let l_ = tinterp_interp_intro_pattern_list_as_list(ist, env, sigma, l)
        tinterp_name_atomic(
          env~,
          TacIntroPattern(ev, l),
          // spiwack: print uninterpreted, not sure if it is the expected
          // behaviour.
          @tactics.intro_patterns(ev, l_),
        )
      })
    TacApply(a, ev, cb, cl) =>
      // spiwack: until the tactic is in the monad
      @engine.PvTrace::name_tactic(
        () => @lib.str("<apply>"),
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          let l = cb.map(kc => {
            let (k, c) = kc
            let (loc, f) = tinterp_interp_open_constr_with_bindings_loc(ist, c)
            let f = @tactics.tactic_of_delayed(f)
            (k, @lib.CAst::make(f, loc?))
          })
          match cl {
            Empty => @tactics.apply_with_delayed_bindings_gen(a, ev, l)
            cl => {
              let cl = cl.map(x => tinterp_interp_in_hyp_as(ist, env, sigma, x))
              cl
              .rev()
              .fold(init=@tactics.tcl_idtac(), (acc, hi) => {
                @tactics.apply_delayed_in(a, ev, hi.0, l, hi.1, acc)
              })
            }
          }
        }),
      )
    TacElim(ev, (keep, cb), cbo) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (sigma, cb) = interp_open_constr_with_bindings(ist, env, sigma, cb)
        let (sigma, cbo) = tinterp_interp_open_constr_with_bindings_opt(
          ist, env, sigma, cbo,
        )
        let named_tac = {
          let tac = @tactics.elim(ev, keep, cb, cbo)
          tinterp_name_atomic(env~, TacElim(ev, (keep, cb), cbo), tac)
        }
        @tactics.tcl_withholes(ev, named_tac, sigma)
      })
    TacCase(ev, (keep, cb)) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (sigma, cb) = interp_open_constr_with_bindings(ist, env, sigma, cb)
        let named_tac = {
          let tac = @tactics.general_case_analysis(ev, keep, cb)
          tinterp_name_atomic(env~, TacCase(ev, (keep, cb)), tac)
        }
        @tactics.tcl_withholes(ev, named_tac, sigma)
      })
    TacMutualFix(id, n, l) =>
      // spiwack: until the tactic is in the monad
      @engine.PvTrace::name_tactic(
        () => @lib.str("<mutual fix>"),
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          // [Evd.Monad.List.map_right]: the last element first
          let mut sigma = sigma
          let res = []
          for x in l.rev() {
            let (id, n, c) = x
            let (s, c_interp) = tinterp_interp_type(ist, env, sigma, c)
            sigma = s
            res.push((interp_ident(ist, env, sigma, id), n, c_interp))
          }
          res.rev_in_place()
          let l_interp = @list.List(res)
          let fix = @tactics.mutual_fix(
            interp_ident(ist, env, sigma, id),
            n,
            l_interp,
          )
          @tactics.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), fix)
        }),
      )
    TacMutualCofix(id, l) =>
      // spiwack: until the tactic is in the monad
      @engine.PvTrace::name_tactic(
        () => @lib.str("<mutual cofix>"),
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          let mut sigma = sigma
          let res = []
          for x in l.rev() {
            let (id, c) = x
            let (s, c_interp) = tinterp_interp_type(ist, env, sigma, c)
            sigma = s
            res.push((interp_ident(ist, env, sigma, id), c_interp))
          }
          res.rev_in_place()
          let l_interp = @list.List(res)
          let cofix = @tactics.mutual_cofix(
            interp_ident(ist, env, sigma, id),
            l_interp,
          )
          @tactics.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), cofix)
        }),
      )
    TacAssert(ev, b, t, ipat, c) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (sigma, c) = {
          let expected_type : @pretyping.TypingConstraint = if t is None {
            WithoutTypeConstraint
          } else {
            IsType
          }
          let flags = tinterp_open_constr_use_classes_flags()
          interp_open_constr(expected_type~, flags~, ist, env, sigma, c)
        }
        let ipat_ = tinterp_interp_intro_pattern_option(ist, env, sigma, ipat)
        let tac : @engine.Tactic[Unit]?? = match t {
          None => None
          Some(None) => Some(None)
          Some(Some(t)) => Some(Some(tinterp_interp_tactic(ist, t.0)))
        }
        let t_ : Unit?? = match t {
          None => None
          Some(None) => Some(None)
          Some(Some(_)) => Some(Some(()))
        }
        @tactics.tcl_withholes(
          ev,
          tinterp_name_atomic(
            env~,
            TacAssert(ev, b, t_, ipat, c),
            @tactics.forward(b, tac, ipat_, c),
          ),
          sigma,
        )
      })
    TacGeneralize(cl) =>
      @engine.Goal::enter(gl => {
        let sigma = gl.sigma()
        let env = gl.env()
        let (sigma, cl) = tinterp_interp_constr_with_occurrences_and_name_as_list(
          ist, env, sigma, cl,
        )
        @tactics.tcl_withholes(
          false,
          tinterp_name_atomic(
            env~,
            TacGeneralize(cl),
            @tactics.generalize_gen(cl),
          ),
          sigma,
        )
      })
    TacLetTac(ev, na, c, clp, b, eqpat) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let clp = tinterp_interp_clause(ist, env, sigma, clp)
        let eqpat = tinterp_interp_intro_pattern_naming_option(
          ist, env, sigma, eqpat,
        )
        if @pretyping.is_nowhere(clp) {
          // typically "pose"
          // We try to fully-typecheck the term
          let flags = tinterp_open_constr_use_classes_flags()
          let (sigma, c_interp) = interp_open_constr(flags~, ist, env, sigma, c)
          let na = tinterp_interp_name(ist, env, sigma, na)
          let let_tac = if b {
            @tactics.pose_tac(na, c_interp)
          } else {
            let id = match eqpat {
              Some(id) => id
              None => @lib.CAst::make(IntroAnonymous)
            }
            let with_eq = Some((true, id))
            @tactics.letin_tac(
              with_eq,
              na,
              c_interp,
              None,
              @pretyping.nowhere(),
            )
          }
          @tactics.tcl_withholes(
            ev,
            tinterp_name_atomic(
              env~,
              TacLetTac(ev, na, c_interp, clp, b, eqpat),
              let_tac,
            ),
            sigma,
          )
        } else {
          // We try to keep the pattern structure as much as possible
          let let_pat_tac = (
            b : Bool,
            na : @kernel.Name,
            c : (@engine.EvarMap?, @kernel.Constr),
            cl : @pretyping.Clause,
            eqpat : @lib.CAst[@engine.IntroPatternNamingExpr]?,
          ) => {
            let id = match eqpat {
              Some(id) => id
              None => @lib.CAst::make(IntroAnonymous)
            }
            let with_eq = if b { None } else { Some((true, id)) }
            @tactics.letin_pat_tac(ev, with_eq, na, c, cl)
          }
          let (sigma_, c) = tinterp_interp_pure_open_constr(ist, env, sigma, c)
          let inner = @tactics.tcl_withholes(
            ev,
            let_pat_tac(
              b,
              tinterp_interp_name(ist, env, sigma, na),
              (Some(sigma), c),
              clp,
              eqpat,
            ),
            sigma_,
          )
          tinterp_name_atomic(env~, TacLetTac(ev, na, c, clp, b, eqpat), inner)
        }
      })
    // Derived basic tactics
    TacInductionDestruct(isrec, ev, (l, el)) =>
      // spiwack: some unknown part of destruct needs the goal to be
      // prenormalised.
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let l = l.map(x => {
          let (c, (ipato, ipats), cls) = x
          // TODO: move sigma as a side-effect
          // spiwack: the [*p] variants are for printing
          let cp = c
          let c = tinterp_interp_destruction_arg(ist, gl, c)
          let ipato = tinterp_interp_intro_pattern_naming_option(
            ist, env, sigma, ipato,
          )
          let ipatsp = ipats
          let ipats = tinterp_interp_or_and_intro_pattern_option(
            ist, env, sigma, ipats,
          )
          let cls = match cls {
            None => None
            Some(cls) => Some(tinterp_interp_clause(ist, env, sigma, cls))
          }
          ((c, (ipato, ipats), cls), (cp, (ipato, ipatsp), cls))
        })
        let (l, lp) = l.unzip()
        let (sigma, el) = tinterp_interp_open_constr_with_bindings_opt(
          ist, env, sigma, el,
        )
        @tactics.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          tinterp_name_atomic(
            env~,
            TacInductionDestruct(isrec, ev, (lp, el)),
            @tactics.induction_destruct(isrec, ev, (l, el)),
          ),
        )
      })
    // Conversion
    TacReduce(r, cl) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (sigma, r_interp) = interp_red_expr(ist, env, sigma, r)
        @tactics.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @tactics.reduce(r_interp, tinterp_interp_clause(ist, env, sigma, cl)),
        )
      })
    TacChange(check, None, c, cl) =>
      // spiwack: until the tactic is in the monad
      @engine.PvTrace::name_tactic(
        () => @lib.str("<change>"),
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          let is_onhyps = match cl.onhyps {
            None | Some(Empty) => true
            _ => false
          }
          let is_onconcl = match cl.concl_occs {
            AtLeastOneOccurrence | AllOccurrences | NoOccurrences => true
            _ => false
          }
          let c_interp : @tactics.ChangeArg = (patvars, env, sigma) => {
            let mut lfun_ = ist.lfun
            for id, c in patvars {
              lfun_ = lfun_.insert(id, Value::of_constr(c))
            }
            let ist = { ..ist, lfun: lfun_, }
            if is_onhyps && is_onconcl {
              Changed(tinterp_interp_type(ist, env, sigma, c))
            } else {
              Changed(tinterp_interp_constr(ist, env, sigma, c))
            }
          }
          @tactics.change(
            check~,
            None,
            c_interp,
            tinterp_interp_clause(ist, env, sigma, cl),
          )
        }),
      )
    TacChange(check, Some(op), c, cl) =>
      // spiwack: until the tactic is in the monad
      @engine.PvTrace::name_tactic(
        () => @lib.str("<change>"),
        @engine.Goal::enter(gl => {
          let env = gl.env()
          let sigma = gl.sigma()
          let op = tinterp_interp_typed_pattern(ist, env, sigma, op)
          let to_catch = (e : Error) => {
            tinterp_is_not_found(e) || @lib.CErrors::is_sync_anomaly(e)
          }
          let c_interp : @tactics.ChangeArg = (patvars, env, sigma) => {
            let mut lfun_ = ist.lfun
            for id, c in patvars {
              lfun_ = lfun_.insert(id, Value::of_constr(c))
            }
            let env = tinterp_ensure_freshness(env)
            let ist = { ..ist, lfun: lfun_, }
            Changed(tinterp_interp_constr(ist, env, sigma, c)) catch {
              e if to_catch(e) =>
                // Hack
                @lib.user_err(
                  @lib.strbrk(
                    "Failed to get enough information from the left-hand side to type the right-hand side.",
                  ),
                )
              e => raise e
            }
          }
          @tactics.change(
            check~,
            Some(op),
            c_interp,
            tinterp_interp_clause(ist, env, sigma, cl),
          )
        }),
      )
    // Equality and inversion
    TacRewrite(ev, l, cl, by) =>
      @engine.Goal::enter(gl => {
        let l_ = l.map(x => {
          let (b, m, (keep, c)) = x
          let f : @proofs.DelayedOpenConstrWithBindings = (env, sigma) => {
            interp_open_constr_with_bindings(ist, env, sigma, c)
          }
          (b, m, keep, f)
        })
        let env = gl.env()
        let sigma = gl.sigma()
        let cl = tinterp_interp_clause(ist, env, sigma, cl)
        let by_ = match by {
          None => None
          Some(by) =>
            Some(
              (
                @tactics.tcl_complete(tinterp_interp_tactic(ist, by.0)),
                @tactics.Conditions::Naive,
              ),
            )
        }
        tinterp_name_atomic(
          env~,
          TacRewrite(ev, l, cl, if by is None { None } else { Some(()) }),
          @tactics.general_multi_rewrite(ev, l_, cl, by_),
        )
      })
    TacInversion(DepInversion(k, c, ids), hyp) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (sigma, c_interp) = match c {
          None => (sigma, None)
          Some(c) => {
            let (sigma, c_interp) = tinterp_interp_constr(ist, env, sigma, c)
            (sigma, Some(c_interp))
          }
        }
        let dqhyps = tinterp_interp_declared_or_quantified_hypothesis(
          ist, env, sigma, hyp,
        )
        let ids_interp = tinterp_interp_or_and_intro_pattern_option(
          ist, env, sigma, ids,
        )
        @tactics.tcl_withholes(
          false,
          tinterp_name_atomic(
            env~,
            TacInversion(DepInversion(k, c_interp, ids), dqhyps),
            @tactics.dinv(k, c_interp, ids_interp, dqhyps),
          ),
          sigma,
        )
      })
    TacInversion(NonDepInversion(k, idl, ids), hyp) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let hyps = tinterp_interp_hyp_list(ist, env, sigma, idl)
        let dqhyps = tinterp_interp_declared_or_quantified_hypothesis(
          ist, env, sigma, hyp,
        )
        let ids_interp = tinterp_interp_or_and_intro_pattern_option(
          ist, env, sigma, ids,
        )
        tinterp_name_atomic(
          env~,
          TacInversion(NonDepInversion(k, hyps, ids), dqhyps),
          @tactics.inv_clause(k, ids_interp, hyps, dqhyps),
        )
      })
    TacInversion(InversionUsing(c, idl), hyp) =>
      @engine.Goal::enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let (sigma, c_interp) = tinterp_interp_constr(ist, env, sigma, c)
        let dqhyps = tinterp_interp_declared_or_quantified_hypothesis(
          ist, env, sigma, hyp,
        )
        let hyps = tinterp_interp_hyp_list(ist, env, sigma, idl)
        @tactics.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          tinterp_name_atomic(
            env~,
            TacInversion(InversionUsing(c_interp, hyps), dqhyps),
            @vernac.lem_inv_clause(dqhyps, c_interp, hyps),
          ),
        )
      })
  }
}
