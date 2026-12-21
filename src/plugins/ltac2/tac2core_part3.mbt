// Port of plugins/ltac2/tac2core.ml (continued): errors, control, fresh
// names, environment, inductive types, schemes, projections and modules.
//
// Deviations:
// * [Proofview.tclOR] / [tclCASE] handlers receive the [Error] of the
//   port's monad: the info of the error is recovered with
//   [exninfo_capture]; the continuation of [case] records the info it is
//   given ([set_bt info]) for the error before calling the continuation
//   of [tclCASE].
// * [Environ.lookup_module] / [lookup_modtype] answer options (OCaml:
//   [Not_found]).
// * [clear_err_info] also removes the location of the error, which the
//   port's errors carry themselves ([@lib.LocatedError], [UserError],
//   [Anomaly]) and upstream's [Exninfo.null] drops with the rest of the
//   info.

///|
/// [is_permutation len l]: whether [l] (seen as a 1-indexed list) maps the
/// ints of [1; len] to [1; len] injectively (thanks to the pigeonhole
/// theorem, [l] is then a permutation of [1; len]).
fn t2core_is_permutation(len : Int32, l : Array[Int32]) -> Bool {
  if len != l.length() {
    false
  } else {
    let items = Array::make(len, false)
    l
    .iter()
    .all(x => {
      if 1 <= x && x <= len && !items[x - 1] {
        items[x - 1] = true
        true
      } else {
        false
      }
    })
  }
}

///|
/// [List.sep_last ids] followed by [Libnames.make_path] of the reversed
/// prefix (the [DirPath] is outermost-first).
fn t2core_sep_last(ids : @list.List[String]) -> (String, @kernel.DirPath) {
  let a = ids.to_array()
  let id = a[a.length() - 1]
  let path = @kernel.DirPath::make(Array::makei(a.length() - 1, i => a[i]))
  (id, path)
}

///|
/// [ModPath.subpath mp mp']
fn t2core_subpath(mp : @kernel.ModPath, mp2 : @kernel.ModPath) -> Bool {
  if mp == mp2 {
    true
  } else {
    match mp2 {
      MPdot(mp2, _) => t2core_subpath(mp, mp2)
      _ => false
    }
  }
}

///|
/// [is_openmod m]
fn t2core_is_openmod(m : @kernel.ModPath) -> Bool {
  t2core_subpath(m, @library.Global::current_modpath())
}

///|
/// [find_openmod m senv_m senv_l]: find info about the open module [m] in
/// [senv_l] describing the open modules of some safe env with current
/// module [senv_m]. Returns [None] if [m] is the library, [Some v] if [m] is
/// some inner open module.
fn[A] t2core_find_openmod(
  m : @kernel.ModPath,
  senv_m : @kernel.ModPath,
  senv_l : @list.List[A],
) -> A? {
  match (senv_m, senv_l) {
    (MPbound(_), _) => abort("Tac2core.find_openmod: assertion failed")
    (MPfile(_), Empty) => {
      guard m == senv_m else {
        abort("Tac2core.find_openmod: assertion failed")
      }
      None
    }
    (MPfile(_), More(_)) => abort("Tac2core.find_openmod: assertion failed")
    (MPdot(m0, _), More(is_modtype, tail=rest)) =>
      if m == senv_m {
        Some(is_modtype)
      } else {
        t2core_find_openmod(m, m0, rest)
      }
    (MPdot(_), Empty) => abort("Tac2core.find_openmod: assertion failed")
  }
}

///|
/// [open_module_is_modtype m]: assuming [m] is currently open, tell whether
/// it is a module type.
fn t2core_open_module_is_modtype(m : @kernel.ModPath) -> Bool {
  let senv = @library.Global::safe_env()
  match
    t2core_find_openmod(
      m,
      @kernel.current_modpath(senv),
      @list.List(@kernel.module_is_modtype(senv)),
    ) {
    None => false
    Some(b) => b
  }
}

///|
/// [open_module_is_functor m]
fn t2core_open_module_is_functor(m : @kernel.ModPath) -> Bool {
  let senv = @library.Global::safe_env()
  match
    t2core_find_openmod(
      m,
      @kernel.current_modpath(senv),
      @list.List(@kernel.module_num_parameters(senv)),
    ) {
    None => false
    Some(nparams) => nparams != 0
  }
}

///|
/// [Nametab.Modules.pr m] / [ModTypes.pr] / [OpenMods.pr], then the
/// anomaly of [module_to_message].
fn t2core_module_to_message(m : @kernel.ModPath) -> @lib.Pp {
  @library.pr_qualid(@library.Nametab::shortest_qualid_of_module(m)) catch {
    @library.NotFound =>
      @library.pr_qualid(@library.Nametab::shortest_qualid_of_modtype(m)) catch {
        @library.NotFound =>
          @library.pr_qualid(
            @library.Nametab::shortest_qualid_of_dir(DirOpenModule(m)),
          ) catch {
            @library.NotFound =>
              @library.pr_qualid(
                @library.Nametab::shortest_qualid_of_dir(DirOpenModtype(m)),
              ) catch {
                @library.NotFound =>
                  abort(
                    @lib.string_of_ppcmds(
                      @lib.str("Anomaly: Unknown module or modtype ") +
                      m.print(),
                    ),
                  )
              }
          }
      }
  }
}

///|
/// [openmod_revstruct m senv]
fn t2core_openmod_revstruct(
  m : @kernel.ModPath,
  senv : @kernel.SafeEnvironment,
) -> @list.List[(String, @kernel.StructureFieldBody)] raise {
  fn close(
    senv : @kernel.SafeEnvironment,
    modtype : @list.List[Bool],
  ) -> @kernel.SafeEnvironment raise {
    let curm = @kernel.current_modpath(senv)
    if m == curm {
      senv
    } else {
      let l = match curm {
        MPdot(_, l) => l
        _ => abort("Tac2core.openmod_revstruct: assertion failed")
      }
      match modtype {
        Empty => abort("Tac2core.openmod_revstruct: assertion failed")
        More(false, tail=modtype) =>
          // None: type constraint of submodule doesn't matter since we
          // will anyway only return "Submodule M" and not look at its
          // contents
          close(@kernel.end_module(l, None, senv).1, modtype)
        More(true, tail=modtype) =>
          close(@kernel.end_modtype(l, senv).1, modtype)
      }
    }
  }

  let modtype = @list.List(@kernel.module_is_modtype(senv))
  let senv = close(senv, modtype)
  @kernel.structure_body_of_safe_env(senv)
}

///|
/// [module_contents m]
fn t2core_module_contents(m : @kernel.ModPath) -> @list.List[ModField]? raise {
  let body : @list.List[(String, @kernel.StructureFieldBody)]? = if t2core_is_openmod(
      m,
    ) {
    // XXX upstream: not sure what this does with side effects
    Some(t2core_openmod_revstruct(m, @library.Global::safe_env()).rev())
  } else {
    match @library.Global::env().lookup_module(m) {
      None => None // modtype
      Some(body) =>
        match @kernel.mod_type(body) {
          MoreFunctor(_) => None // functor
          NoFunctor(body) => Some(@list.List(body))
        }
    }
  }
  let to_field = (f : (String, @kernel.StructureFieldBody)) => {
    let (lab, f) = f
    let field : ModField = match f {
      SFBconst(_) => {
        let kn = @kernel.KerName::make(m, lab)
        ModFieldRef(ConstRef(@library.Global::constant_of_kn(kn)))
      }
      SFBmind(_) => {
        let kn = @kernel.KerName::make(m, lab)
        ModFieldRef(IndRef({ mind: @library.Global::mind_of_kn(kn), idx: 0, }))
      }
      SFBrules(_) => Rewrule
      SFBmodule(_) => Submodule(MPdot(m, lab))
      SFBmodtype(_) => Submodule(MPdot(m, lab))
    }
    field
  }
  body.map(b => b.map(to_field))
}

///|
/// [module_field_handler]
let t2core_module_field_handler : FfiRepr[
  (
    Fun1[@kernel.ModPath, Valexpr],
    Fun1[@kernel.GlobRef, Valexpr],
    Fun1[Unit, Valexpr],
  ),
] = triple(
  fun1(modpath, valexpr),
  fun1(reference, valexpr),
  fun1(unit, valexpr),
)

///|
/// [e] without its location: upstream, the location is part of the
/// [Exninfo.info] that [clear_err_info] drops (see the header).
fn t2core_clear_loc(e : Error) -> Error {
  match e {
    @lib.LocatedError(_, e) => t2core_clear_loc(e)
    @lib.UserError(Some(_), pp) => @lib.UserError(None, pp)
    @lib.Anomaly(Some(_), label, pp) => @lib.Anomaly(None, label, pp)
    e => e
  }
}

///|
/// [define_scheme_kind name]
fn t2core_define_scheme_kind(name : String) -> Unit {
  t2core_define("scheme_kind_" + name, ret(scheme_kind), name)
}

///|
/// Errors, control, fresh names, environment, inductive types, schemes,
/// projections and modules.
fn init_tac2core_3() -> Unit {
  // Error
  t2core_define("throw", arrow(exn, tac(valexpr)), ie => {
    let (e, info) = ie
    throw_(info~, e)
  })
  t2core_define("throw_bt", arrow(exn, arrow(exninfo, tac(valexpr))), ie => {
    info => t2core_lift_raise(ie.0, info)
  })
  t2core_define("clear_err_info", arrow(err, ret(err)), ie => {
    (t2core_clear_loc(ie.0), exninfo_null)
  })
  t2core_define("current_exninfo", arrow(unit, tac(exninfo)), _ => {
    @engine.tcl_bind(t2core_return(()), _ => t2core_set_bt(exninfo_reify()))
  })
  t2core_define("message_of_exninfo", arrow(exninfo, ret(pp)), info => {
    t2core_print_extra(info)
  })
  t2core_define("print_err", arrow(err, ret(pp)), ie => {
    @lib.CErrors::print(ie.0)
  })
  // Control
  // exn -> 'a
  t2core_define("zero", arrow(exn, tac(valexpr)), ie => {
    let (e, info) = ie
    t2core_fail(info~, e)
  })
  t2core_define("zero_bt", arrow(exn, arrow(exninfo, tac(valexpr))), ie => {
    info => tcl_zero_info(ie.0, info)
  })
  // (unit -> 'a) -> (exn -> 'a) -> 'a
  t2core_define(
    "plus",
    arrow(thunk(valexpr), arrow(fun1(exn, valexpr), tac(valexpr))),
    x => k => @engine.tcl_or(t2core_thaw(x), e => k(exninfo_capture(e))),
  )
  t2core_define(
    "plus_bt",
    arrow(thunk(valexpr), arrow(fun2(exn, exninfo, valexpr), tac(valexpr))),
    run => {
      handle => {
        @engine.tcl_or(t2core_thaw(run), e => {
          let e = exninfo_capture(e)
          handle(e, e.1)
        })
      }
    },
  )
  // (unit -> 'a) -> 'a
  t2core_define("once", arrow(thunk(valexpr), tac(valexpr)), f => {
    @engine.tcl_once(t2core_thaw(f))
  })
  // (unit -> 'a) -> ('a * ('exn -> 'a)) result
  t2core_define(
    "case",
    arrow(thunk(valexpr), tac(result(pair(valexpr, fun1(exn, valexpr))))),
    f => {
      @engine.tcl_bind(@engine.tcl_case(t2core_thaw(f)), r => {
        match r {
          Ok((x, k)) => {
            let k : Fun1[IExn, Valexpr] = (ie : IExn) => {
              let (e, info) = ie
              @engine.tcl_bind(t2core_set_bt(info), info => {
                exninfo_record(e, info)
                k(e)
              })
            }
            t2core_return(Ok((x, k)))
          }
          Err(e) => t2core_return(Err(exninfo_capture(e)))
        }
      })
    },
  )
  t2core_define("numgoals", arrow(unit, tac(int)), _ => @engine.numgoals())
  // (unit -> unit) list -> unit
  t2core_define("dispatch", arrow(list(thunk(unit)), tac(unit)), l => {
    let l = l.map(f => t2core_thaw(f))
    @engine.tcl_dispatch(l)
  })
  // (unit -> unit) list -> (unit -> unit) -> (unit -> unit) list -> unit
  t2core_define(
    "extend",
    arrow(
      list(thunk(unit)),
      arrow(thunk(unit), arrow(list(thunk(unit)), tac(unit))),
    ),
    lft => {
      tac => {
        rgt => {
          let lft = lft.map(f => t2core_thaw(f))
          let tac = t2core_thaw(tac)
          let rgt = rgt.map(f => t2core_thaw(f))
          @engine.tcl_extend(lft, tac, rgt)
        }
      }
    },
  )
  // (unit -> unit) -> unit
  t2core_define("enter", arrow(thunk(unit), tac(unit)), f => {
    let f = @engine.tcl_ignore(t2core_thaw(f))
    @engine.tcl_independent(f)
  })
  // int -> int -> (unit -> 'a) -> 'a
  t2core_define(
    "focus",
    arrow(int, arrow(int, arrow(thunk(valexpr), tac(valexpr)))),
    i => j => tac => @engine.tcl_focus(i, j, t2core_thaw(tac)),
  )
  // int -> unit
  t2core_define("cycle", arrow(int, tac(unit)), i => @engine.cycle(i))
  // unit -> unit
  t2core_define("shelve", arrow(unit, tac(unit)), _ => @engine.shelve())
  // unit -> unit
  t2core_define("shelve_unifiable", arrow(unit, tac(unit)), _ => {
    @engine.shelve_unifiable()
  })
  t2core_define("new_goal", arrow(evar, tac(unit)), ev => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      if sigma.mem(ev) {
        let sigma = sigma.remove_future_goal(ev)
        let sigma = sigma.unshelve([ev])
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @engine.tcl_then(
            @engine.PvUnsafe::tcl_newgoals(
              @list.List([@engine.with_empty_state(ev)]),
            ),
            @engine.tcl_unit(()),
          ),
        )
      } else {
        throw_(err_notfound)
      }
    })
  })
  t2core_define("reorder_goals", arrow(list(int), tac(unit)), l => {
    @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), gls => {
      let len = gls.length()
      let l = l.to_array()
      if !t2core_is_permutation(len, l) {
        throw_(err_invalid_arg(@lib.str("reorder_goals")))
      } else {
        let gls = gls.to_array()
        let gls = @list.List(Array::makei(len, i => gls[l[i] - 1]))
        @engine.PvUnsafe::tcl_setgoals(gls)
      }
    })
  })
  t2core_define("unshelve", arrow(thunk(valexpr), tac(valexpr)), t => {
    @engine.tcl_bind(@engine.with_shelf(t2core_thaw(t)), r => {
      let (gls, v) = r
      let gls = gls.map(@engine.with_empty_state)
      @engine.tcl_bind(@engine.PvUnsafe::tcl_getgoals(), ogls => {
        @engine.tcl_bind(@engine.PvUnsafe::tcl_setgoals(gls.concat(ogls)), _ => {
          t2core_return(v)
        })
      })
    })
  })
  // unit -> constr
  t2core_define("goal", arrow(unit, tac(constr)), _ => {
    @engine.tcl_bind(t2core_assert_focussed(), _ => {
      @engine.Goal::enter_one(gl => {
        let sigma = gl.sigma()
        let concl = gl.concl()
        t2core_return(@engine.nf_evar(sigma, concl))
      })
    })
  })
  // ident -> constr
  t2core_define("hyp", arrow(ident, tac(constr)), id => {
    pf_apply((env, _) => {
      let mem = env.lookup_named(id) is Some(_)
      if mem {
        t2core_return(@engine.mk_var(id))
      } else {
        // FIXME upstream: Do something more sensible
        @tactics.tcl_zeromsg(
          @lib.str("Hypothesis ") +
          @lib.quote(@lib.str(id)) +
          @lib.str(" not found"),
        )
      }
    })
  })
  t2core_define("hyp_value", arrow(ident, tac(option(constr))), id => {
    pf_apply((env, _) => {
      match @engine.lookup_named(id, env) {
        Some(d) => t2core_return(d.get_value())
        None =>
          // FIXME upstream: Do something more sensible
          @tactics.tcl_zeromsg(
            @lib.str("Hypothesis ") +
            @lib.quote(@lib.str(id)) +
            @lib.str(" not found"),
          )
      }
    })
  })
  t2core_define("hyps", arrow(unit, tac(valexpr)), _ => {
    pf_apply((env, _) => {
      let hyps = env.named_context().rev()
      let map = (d : @kernel.NamedDecl) => {
        match d {
          NLocalAssum(id, _, t) =>
            of_tuple([of_ident(id), of_option(of_constr, None), of_constr(t)])
          NLocalDef(id, _, c, t) =>
            of_tuple([of_ident(id), of_option(of_constr, Some(c)), of_constr(t)])
        }
      }
      t2core_return(of_list(map, hyps))
    })
  })
  t2core_define("is_section_variable", arrow(ident, tac(bool)), id => {
    pf_apply((env, _) => {
      t2core_return(@engine.is_section_variable_env(check=false, env, id))
    })
  })
  // (unit -> constr) -> unit
  t2core_define("refine", arrow(thunk(constr), tac(unit)), c => {
    let c = @engine.tcl_bind(t2core_thaw(c), c => {
      @engine.tcl_unit(((), c, (None : Int32?)))
    })
    @engine.Goal::enter(gl => @proofs.generic_refine(typecheck=true, c, gl))
  })
  t2core_define("solve_constraints", arrow(unit, tac(unit)), _ => {
    @proofs.solve_constraints()
  })
  t2core_define(
    "with_holes",
    arrow(thunk(valexpr), arrow(fun1(valexpr, valexpr), tac(valexpr))),
    x => f => @tactics.tcl_runwithholes(false, t2core_thaw(x), f),
  )
  t2core_define("progress", arrow(thunk(valexpr), tac(valexpr)), f => {
    @engine.tcl_progress(t2core_thaw(f))
  })
  t2core_define(
    "abstract",
    arrow(option(ident), arrow(thunk(unit), tac(unit))),
    id => f => @tactics.tcl_abstract(id, t2core_thaw(f)),
  )
  t2core_define(
    "time",
    arrow(option(string), arrow(thunk(valexpr), tac(valexpr))),
    s => f => @engine.tcl_time(s, t2core_thaw(f)),
  )
  t2core_define("timeout", arrow(int, arrow(thunk(valexpr), tac(valexpr))), i => {
    f => @engine.tcl_timeout(i, t2core_thaw(f))
  })
  t2core_define("timeoutf", arrow(float, arrow(thunk(valexpr), tac(valexpr))), f64 => {
    f => @engine.tcl_timeoutf(f64, t2core_thaw(f))
  })
  t2core_define("check_interrupt", arrow(unit, tac(unit)), _ => {
    @engine.tcl_checkinterrupt()
  })
  // Fresh
  t2core_define("fresh_free_empty", ret(free), @engine.Fresh::empty())
  t2core_define("fresh_free_add", arrow(ident, arrow(free, ret(free))), id => {
    s => s.add(id)
  })
  t2core_define("fresh_free_union", arrow(free, arrow(free, ret(free))), a => {
    b => a.union(b)
  })
  t2core_define("fresh_free_of_ids", arrow(list(ident), ret(free)), ids => {
    ids.rev().fold(init=@engine.Fresh::empty(), (accu, id) => accu.add(id))
  })
  t2core_define("fresh_free_of_constr", arrow(constr, tac(free)), c => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      fn fold(accu : @engine.Fresh, c : @kernel.Constr) -> @engine.Fresh {
        match @engine.kind(sigma, c) {
          Var(id) => accu.add(id)
          _ => @engine.fold_e(sigma, fold, accu, c)
        }
      }

      t2core_return(fold(@engine.Fresh::empty(), c))
    })
  })
  // for backwards compat reasons the ocaml and ltac2 APIs exchange the
  // meaning of "fresh" and "next"
  t2core_define(
    "fresh_next",
    arrow(free, arrow(ident, ret(pair(ident, free)))),
    avoid => {
      id => {
        let id = @engine.mangle_id(id)
        avoid.fresh(id)
      }
    },
  )
  t2core_define("fresh_fresh", arrow(free, arrow(ident, ret(ident))), avoid => {
    id => {
      let id = @engine.mangle_id(id)
      avoid.next(id)
    }
  })
  // Env
  t2core_define("env_get", arrow(list(ident), ret(option(reference))), ids => {
    match ids {
      Empty => None
      More(_) => {
        let (id, path) = t2core_sep_last(ids)
        let fp = @library.make_path(path, id)
        Some(@library.Nametab::global_of_path(fp)) catch {
          e => if e is @library.NotFound { None } else { raise e }
        }
      }
    }
  })
  t2core_define("env_expand", arrow(list(ident), ret(list(reference))), ids => {
    match ids {
      Empty => @list.List([])
      More(_) => {
        let (id, path) = t2core_sep_last(ids)
        let qid = @library.make_qualid(path, id)
        @list.List(@library.Nametab::locate_all(qid))
      }
    }
  })
  t2core_define("env_path", arrow(reference, tac(list(ident))), r => {
    let fp = Ok(@library.Nametab::path_of_global(r)) catch { e => Err(e) }
    match fp {
      Ok(fp) => {
        let (path, id) = @library.repr_path(fp)
        let l = path.ids.copy()
        l.push(id)
        t2core_return(@list.List(l))
      }
      Err(_) => throw_(err_notfound)
    }
  })
  t2core_define("env_instantiate", arrow(reference, tac(constr)), r => {
    @engine.tcl_bind(@engine.tcl_env(), env => {
      @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
        let (sigma, c) = sigma.fresh_global(env, r)
        @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
          t2core_return(c)
        })
      })
    })
  })
  // Ind
  t2core_define("ind_equal", arrow(inductive, arrow(inductive, ret(bool))), a => {
    b => a.user_equal(b)
  })
  t2core_define("ind_data", arrow(inductive, tac(ind_data)), ind => {
    @engine.tcl_bind(@engine.tcl_env(), env => {
      if env.mem_mind(ind.mind) {
        t2core_return((ind, env.lookup_mind(ind.mind)))
      } else {
        throw_(err_notfound)
      }
    })
  })
  t2core_define("ind_repr", arrow(ind_data, ret(inductive)), d => d.0)
  t2core_define("ind_index", arrow(inductive, ret(int)), ind => ind.idx)
  t2core_define("ind_nblocks", arrow(ind_data, ret(int)), d => {
    d.1.mind_packets.length()
  })
  t2core_define("ind_nconstructors", arrow(ind_data, ret(int)), d => {
    let (ind, mib) = d
    mib.mind_packets[ind.idx].mind_consnames.length()
  })
  t2core_define("ind_get_block", arrow(ind_data, arrow(int, tac(ind_data))), d => {
    n => {
      let (ind, mib) = d
      if 0 <= n && n < mib.mind_packets.length() {
        t2core_return(({ mind: ind.mind, idx: n, }, mib))
      } else {
        throw_(err_notfound)
      }
    }
  })
  t2core_define(
    "ind_get_constructor",
    arrow(ind_data, arrow(int, tac(constructor_))),
    d => {
      i => {
        let (ind, mib) = d
        let ncons = mib.mind_packets[ind.idx].mind_consnames.length()
        if 0 <= i && i < ncons {
          // WARNING: In the ML API constructors are indexed from 1 for
          // historical reasons, but Ltac2 uses 0-indexing instead.
          t2core_return({ ind, idx: i + 1, })
        } else {
          throw_(err_notfound)
        }
      }
    },
  )
  t2core_define("ind_get_nparams", arrow(ind_data, ret(int)), d => {
    d.1.mind_nparams
  })
  t2core_define("ind_get_nparams_rec", arrow(ind_data, ret(int)), d => {
    d.1.mind_nparams_rec
  })
  t2core_define("constructor_inductive", arrow(constructor_, ret(inductive)), c => {
    c.ind
  })
  t2core_define("constructor_index", arrow(constructor_, ret(int)), c => {
    // WARNING: ML constructors are 1-indexed but Ltac2 constructors are
    // 0-indexed
    c.idx - 1
  })
  t2core_define("constructor_nargs", arrow(ind_data, ret(array(int))), d => {
    let (ind, mib) = d
    mib.mind_packets[ind.idx].mind_consnrealargs
  })
  t2core_define("constructor_ndecls", arrow(ind_data, ret(array(int))), d => {
    let (ind, mib) = d
    mib.mind_packets[ind.idx].mind_consnrealdecls
  })
  t2core_define(
    "ind_get_projections",
    arrow(ind_data, ret(option(array(projection)))),
    d => {
      let (ind, mib) = d
      @kernel.inductive_make_projections(ind, mib).map(ps => {
        ps.map(p => ({ repr: p.0, unfolded: false, } : @kernel.Projection))
      })
    },
  )
  // Schemes
  t2core_define(
    "scheme_lookup",
    arrow(scheme_kind, arrow(reference, ret(option(reference)))),
    k => r => @pretyping.lookup_scheme_opt(k, r),
  )
  t2core_define_scheme_kind("rect_dep")
  t2core_define_scheme_kind("rec_dep")
  t2core_define_scheme_kind("ind_dep")
  t2core_define_scheme_kind("sind_dep")
  t2core_define_scheme_kind("rect_nodep")
  t2core_define_scheme_kind("rec_nodep")
  t2core_define_scheme_kind("ind_nodep")
  t2core_define_scheme_kind("sind_nodep")
  t2core_define_scheme_kind("case_dep")
  t2core_define_scheme_kind("case_nodep")
  t2core_define_scheme_kind("casep_dep")
  t2core_define_scheme_kind("casep_nodep")
  t2core_define_scheme_kind("scase_dep")
  t2core_define_scheme_kind("scase_nodep")
  t2core_define_scheme_kind("sym")
  t2core_define_scheme_kind("sym_involutive")
  t2core_define_scheme_kind("rew")
  t2core_define_scheme_kind("rew_dep")
  t2core_define_scheme_kind("rew_fwd_dep")
  t2core_define_scheme_kind("rew_r")
  t2core_define_scheme_kind("rew_r_dep")
  t2core_define_scheme_kind("rew_fwd_r_dep")
  t2core_define_scheme_kind("congr")
  t2core_define_scheme_kind("beq")
  t2core_define_scheme_kind("dec_bl")
  t2core_define_scheme_kind("dec_lb")
  t2core_define_scheme_kind("eq_dec")
  // Proj
  t2core_define("projection_ind", arrow(projection, ret(inductive)), p => {
    p.inductive()
  })
  t2core_define("projection_index", arrow(projection, ret(int)), p => p.arg())
  t2core_define("projection_unfolded", arrow(projection, ret(bool)), p => {
    p.unfolded
  })
  t2core_define(
    "projection_set_unfolded",
    arrow(projection, arrow(bool, ret(projection))),
    p => b => ({ repr: p.repr, unfolded: b, } : @kernel.Projection),
  )
  t2core_define(
    "projection_of_constant",
    arrow(constant, ret(option(projection))),
    c => {
      @pretyping.PrimitiveProjections::find_opt(c).map(p => {
        ({ repr: p, unfolded: false, } : @kernel.Projection)
      })
    },
  )
  t2core_define(
    "projection_to_constant",
    arrow(projection, ret(option(constant))),
    p => Some(@library.Global::env().projection_repr_constant(p.repr)),
  )
  t2core_define("module_equal", arrow(modpath, arrow(modpath, ret(bool))), a => {
    b => a == b
  })
  t2core_define("module_to_message", arrow(modpath, ret(pp)), m => {
    // XXX upstream: use ModPath.print instead? (nametab is ambiguous since
    // there's no single nametab) or expose ModPath.print as a separate
    // external?
    t2core_module_to_message(m)
  })
  t2core_define("module_is_modtype", arrow(modpath, eret(bool)), m => {
    (env, _) => {
      if t2core_is_openmod(m) {
        t2core_open_module_is_modtype(m)
      } else {
        env.lookup_modtype(m) is Some(_)
      }
    }
  })
  t2core_define("module_is_functor", arrow(modpath, eret(bool)), m => {
    (env, _) => {
      if t2core_is_openmod(m) {
        t2core_open_module_is_functor(m)
      } else {
        let modbody_is_functor = (m : @kernel.GenericModuleBody) => {
          match @kernel.mod_type(m) {
            NoFunctor(_) => false
            MoreFunctor(_) => true
          }
        }
        match env.lookup_module(m) {
          Some(m) => modbody_is_functor(m)
          None =>
            match env.lookup_modtype(m) {
              Some(m) => modbody_is_functor(m)
              None => abort("Tac2core.module_is_functor: assertion failed")
            }
        }
      }
    }
  })
  t2core_define("module_is_bound_module", arrow(modpath, ret(bool)), m => {
    match m {
      MPbound(_) => true
      MPfile(_) | MPdot(_) => false
    }
  })
  t2core_define("module_is_library", arrow(modpath, ret(bool)), m => {
    match m {
      MPfile(_) => true
      MPbound(_) | MPdot(_) => false
    }
  })
  t2core_define("module_is_open", arrow(modpath, ret(bool)), m => {
    t2core_is_openmod(m)
  })
  t2core_define("module_parent_module", arrow(modpath, ret(option(modpath))), m => {
    match m {
      MPdot(m, _) => Some(m)
      MPbound(_) | MPfile(_) => None
    }
  })
  t2core_define("module_of_reference", arrow(reference, tac(modpath)), r => {
    match r {
      VarRef(_) => throw_(@clib.InvalidArgument("module_of_reference"))
      ConstRef(c) => t2core_return(c.get_modpath())
      IndRef(ind) => t2core_return(ind.mind.get_modpath())
      ConstructRef(cstr) => t2core_return(cstr.ind.mind.get_modpath())
    }
  })
  t2core_define("current_module", arrow(unit, ret(modpath)), _ => {
    @library.Global::current_modpath()
  })
  t2core_define("module_loaded_libraries", arrow(unit, ret(list(modpath))), _ => {
    @vernac.Library::loaded_libraries().map(dp => @kernel.ModPath::MPfile(dp))
  })
  t2core_define(
    "module_field_handle",
    arrow(module_field, arrow(t2core_module_field_handler, tac(valexpr))),
    f => {
      handler => {
        let (handle_submodule, handle_reference, handle_rewrule) = handler
        match f {
          ModFieldRef(x) => handle_reference(x)
          Submodule(x) => handle_submodule(x)
          Rewrule => handle_rewrule(())
        }
      }
    },
  )
  t2core_define(
    "module_contents",
    arrow(modpath, ret(option(list(module_field)))),
    m => t2core_module_contents(m),
  )
}
