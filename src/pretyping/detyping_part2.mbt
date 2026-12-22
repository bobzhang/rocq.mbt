// Port of pretyping/detyping.ml (part 2): entry points, closed glob terms,
// renaming lookups and module substitution. See detyping.mbt for the list
// of deviations.
//
// Additional deviations:
// * [?avoid : 'g Namegen.Generator.input] is [avoid? : (@engine.Generator[G],
//   G)]. A call that omits it leaves [G] unresolved (MoonBit warning 0013,
//   harmless: [G] defaults to [Unit]); pass [avoid?=None] with a type
//   annotation to silence it (see [dt_no_avoid]).
// * The smart maps ([List.Smart.map], [Option.Smart.map], [Array.Smart.map])
//   of [subst_glob_constr] keep the physical-equality sharing of OCaml.
//   [GlobRef] / [KerName] results of [subst_global] / [subst_mind] are
//   compared structurally (same result: the sharing is only an
//   optimisation).
// * [assert (t = None)] in the [GProj] case is an [abort].
// * [detype_closed_glob] and [subst_glob_constr] use the eager
//   [dast_map_eager] instead of the lazy [DAst.map] (whose function cannot
//   raise), so that the errors of [detype] propagate; OCaml's [DAst.map] is
//   eager on an evaluated node.

///|
/// [detype isgoal avoid ctx c] turns a closed [c], into a glob_constr de
/// Bruijn indexes are turned to bound names, avoiding names in [avoid];
/// [isgoal] tells if naming must avoid global-level synonyms as intro does.
pub fn[G] detype(
  d : Delay,
  flags~ : DetypeFlags,
  isgoal~ : Bool = false,
  avoid? : (@engine.Generator[G], G),
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> GlobConstr raise {
  let flags : DetypingFlg = { flg: flags, flg_isgoal: isgoal, }
  let avoid = dt_avoid_make(flags.flg.fast_names, avoid)
  dt_detype(d, flags, avoid, (@engine.names_of_rel_context(env), env), sigma, t)
}

///|
fn dt_detype_rel_context_aux(
  d : Delay,
  flags : DetypingFlg,
  avoid : DetypingAvoid,
  env : DtEnv,
  sigma : @engine.EvarMap,
  sign : @kernel.RelContext,
) -> @list.List[GlobDecl] raise {
  let out : Array[GlobDecl] = []
  let mut env = env
  for decl in sign.decls.rev() {
    let na = decl.name()
    let t = decl.get_type()
    let r = dt_detype_relevance_info(flags.flg, sigma, decl.annot())
    let b = match decl {
      LocalAssum(_) => None
      LocalDef(_, b, _) => Some(b)
    }
    let b_ = match b {
      None => None
      Some(b) => Some(dt_detype(d, flags, avoid, env, sigma, b))
    }
    let t_ = dt_detype(d, flags, avoid, env, sigma, t)
    out.push((na, r, Explicit, b_, t_))
    env = dt_add_name(dt_set_name(na, decl), env)
  }
  @list.List(out)
}

///|
/// [detype_rel_context d ~flags ?avoid (names, env) sigma sign]
pub fn[G] detype_rel_context(
  d : Delay,
  flags~ : DetypeFlags,
  avoid? : (@engine.Generator[G], G),
  env : (@list.List[@kernel.Name], @kernel.Env),
  sigma : @engine.EvarMap,
  sign : @kernel.RelContext,
) -> @list.List[GlobDecl] raise {
  let flags : DetypingFlg = { flg: flags, flg_isgoal: false, }
  let avoid = dt_avoid_make(flags.flg.fast_names, avoid)
  dt_detype_rel_context_aux(d, flags, avoid, env, sigma, sign)
}

///|
/// [detype_closed_glob ~flags ?isgoal ?avoid env sigma t]
pub fn[G] detype_closed_glob(
  flags~ : DetypeFlags,
  isgoal~ : Bool = false,
  avoid? : (@engine.Generator[G], G),
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : ClosedGlobConstr,
) -> GlobConstr raise {
  let convert_id = (cl : Closure, id : String) => {
    match cl.idents.get(id) {
      Some(id) => id
      None => id
    }
  }
  let convert_name = (cl : Closure, na : @kernel.Name) => {
    match na {
      Name(id) => @kernel.Name::Name(convert_id(cl, id))
      Anonymous => Anonymous
    }
  }
  fn aux(cl : Closure, cg : GlobConstr) -> GlobConstr raise {
    dast_map_eager(
      c => {
        match c {
          GVar(id) =>
            // if [id] is bound to a name.
            match cl.idents.get(id) {
              Some(id) => GVar(id)
              None =>
                // if [id] is bound to a typed term
                match cl.typed.get(id) {
                  Some((b, c)) => {
                    // spiwack: I'm not sure it is the right thing to do, but
                    // I'm computing the detyping environment like
                    // [Printer.pr_constr_under_binders_env] does.
                    let assums : @list.List[@kernel.RelDecl] = b.map(id => {
                      LocalAssum(
                        {
                          name: Name(id),
                          relevance: @engine.ERelevance::relevant(),
                        },
                        @engine.mk_prop, // dummy
                      )
                    })
                    let env = @engine.push_rel_context({ decls: assums, }, env)
                    detype(Now, flags~, isgoal~, avoid?, env, sigma, c).get()
                  }
                  None =>
                    // if [id] is bound to a [closed_glob_constr].
                    match cl.untyped.get(id) {
                      Some({ closure, term, }) => aux(closure, term).get()
                      // Otherwise [id] stands for itself
                      None => GVar(id)
                    }
                }
            }
          GLambda(id, r, k, t, c) => {
            let id = convert_name(cl, id)
            GLambda(id, r, k, aux(cl, t), aux(cl, c))
          }
          GProd(id, r, k, t, c) => {
            let id = convert_name(cl, id)
            GProd(id, r, k, aux(cl, t), aux(cl, c))
          }
          GLetIn(id, r, b, t, e) => {
            let id = convert_name(cl, id)
            let t = match t {
              None => None
              Some(t) => Some(aux(cl, t))
            }
            GLetIn(id, r, aux(cl, b), t, aux(cl, e))
          }
          GLetTuple(ids, (n, r), b, e) => {
            let ids = ids.map(na => convert_name(cl, na))
            let n = convert_name(cl, n)
            GLetTuple(ids, (n, r), aux(cl, b), aux(cl, e))
          }
          GCases(sty, po, tml, eqns) => {
            let (tml, eqns) = map_pattern_binders(
              na => convert_name(cl, na),
              tml,
              eqns,
            )
            let (tml, eqns) = map_pattern(c => aux(cl, c), tml, eqns)
            GCases(sty, po, tml, eqns)
          }
          _ => map_glob_constr(c => aux(cl, c), cg).get()
        }
      },
      cg,
    )
  }

  aux(t.closure, t.term)
}

///|
/// [lookup_name_as_displayed env sigma t s]: look for the index of a named
/// var or a nondep var as it is renamed.
pub fn lookup_name_as_displayed(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  s : String,
) -> Int32? {
  let genset = @engine.Generator::idset()
  let mut avoid = env.named_context_val().ids()
  let mut n = 1
  let mut c = t
  while true {
    match @engine.kind(sigma, c) {
      Prod(name, _, c_) | LetIn(name, _, _, c_) =>
        match
          @engine.compute_displayed_name_in_gen(
            genset,
            @engine.Vars::noccurn,
            @library.Global::env(),
            sigma,
            avoid,
            name.name,
            c_,
          ) {
          (Name(id), avoid_) =>
            if id == s {
              return Some(n)
            } else {
              avoid = avoid_
              n = n + 1
              c = c_
            }
          (Anonymous, avoid_) => {
            avoid = avoid_
            n = n + 1
            c = @engine.pop(c_)
          }
        }
      Cast(c_, _, _) => c = c_
      _ => return None
    }
  }
  None
}

///|
/// [lookup_index_as_renamed env sigma t n]
pub fn lookup_index_as_renamed(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  n : Int32,
) -> Int32? {
  let genset = @engine.Generator::idset()
  let mut n = n
  let mut d = 1
  let mut c = t
  while true {
    match @engine.kind(sigma, c) {
      Prod(name, _, c_) | LetIn(name, _, _, c_) =>
        match
          @engine.compute_displayed_name_in_gen(
            genset,
            @engine.Vars::noccurn,
            @library.Global::env(),
            sigma,
            @sorted_set.SortedSet::empty(),
            name.name,
            c_,
          ) {
          (Name(_), _) => {
            d = d + 1
            c = c_
          }
          (Anonymous, _) =>
            if n == 0 {
              return Some(d - 1)
            } else if n == 1 {
              return Some(d)
            } else {
              n = n - 1
              d = d + 1
              c = c_
            }
        }
      Cast(c_, _, _) => c = c_
      _ => return if n == 0 { Some(d - 1) } else { None }
    }
  }
  None
}

// ---------------------------------------------------------------------------
// Module substitution: relies on detyping

///|
/// [subst_cases_pattern subst pat]
pub fn subst_cases_pattern(
  subst : @kernel.Substitution,
  pat : CasesPattern,
) -> CasesPattern {
  pat.map(p => {
    match p {
      PatVar(_) => p
      PatCstr(cstr, cpl, n) => {
        let kn = cstr.ind.mind
        let kn_ = @kernel.subst_mind(subst, kn)
        let cpl_ = list_smart_map(p => subst_cases_pattern(subst, p), cpl)
        if kn_ == kn && physical_equal(cpl_, cpl) {
          p
        } else {
          PatCstr({ ..cstr, ind: { ..cstr.ind, mind: kn_, }, }, cpl_, n)
        }
      }
    }
  })
}

///|
fn[A] dt_option_smart_map(f : (A) -> A raise?, o : A?) -> A? raise? {
  match o {
    None => o
    Some(x) => {
      let x_ = f(x)
      if physical_equal(x, x_) {
        o
      } else {
        Some(x_)
      }
    }
  }
}

///|
fn[A] dt_array_smart_map(f : (A) -> A raise?, a : Array[A]) -> Array[A] raise? {
  let mut changed = false
  let out = a.map(x => {
    let x_ = f(x)
    if !physical_equal(x, x_) {
      changed = true
    }
    x_
  })
  if changed {
    out
  } else {
    a
  }
}

///|
/// [subst_glob_constr env subst c]
pub fn subst_glob_constr(
  env : @kernel.Env,
  subst : @kernel.Substitution,
  c : GlobConstr,
) -> GlobConstr raise {
  let sub = (c : GlobConstr) => subst_glob_constr(env, subst, c)
  dast_map_eager(
    raw => {
      match raw {
        GRef(ref_, u) => {
          let (ref__, t) = @library.subst_global(subst, ref_)
          if ref__ == ref_ {
            raw
          } else {
            match t {
              None => GRef(ref__, u)
              Some(t) => {
                let evd = @engine.EvarMap::from_env(env)
                let t = t.univ_abstracted_value
                // XXX This seems dangerous
                let flags = DetypeFlags::current()
                detype(Now, flags~, avoid?=dt_no_avoid, env, evd, t).get()
              }
            }
          }
        }
        GSort(_)
        | GVar(_)
        | GEvar(_)
        | GInt(_)
        | GFloat(_)
        | GString(_)
        | GPatVar(_) => raw
        GApp(r, rl) => {
          let r_ = sub(r)
          let rl_ = list_smart_map(sub, rl)
          if physical_equal(r_, r) && physical_equal(rl_, rl) {
            raw
          } else {
            GApp(r_, rl_)
          }
        }
        GProj((cst, u), rl, r) => {
          let rl_ = list_smart_map(sub, rl)
          let r_ = sub(r)
          let ref_ : @kernel.GlobRef = ConstRef(cst)
          let (ref__, t) = @library.subst_global(subst, ref_)
          if t is Some(_) {
            abort("Detyping.subst_glob_constr: assert (t = None)") // projection
          }
          if ref__ == ref_ && physical_equal(rl_, rl) && physical_equal(r_, r) {
            raw
          } else {
            let cst_ = match ref__ {
              ConstRef(c) => c
              _ => abort("Detyping.subst_glob_constr: destConstRef")
            }
            GProj((cst_, u), rl_, r_)
          }
        }
        GLambda(n, r, bk, r1, r2) => {
          let r1_ = sub(r1)
          let r2_ = sub(r2)
          if physical_equal(r1_, r1) && physical_equal(r2_, r2) {
            raw
          } else {
            GLambda(n, r, bk, r1_, r2_)
          }
        }
        GProd(n, r, bk, r1, r2) => {
          let r1_ = sub(r1)
          let r2_ = sub(r2)
          if physical_equal(r1_, r1) && physical_equal(r2_, r2) {
            raw
          } else {
            GProd(n, r, bk, r1_, r2_)
          }
        }
        GLetIn(n, r, r1, t, r2) => {
          let r1_ = sub(r1)
          let r2_ = sub(r2)
          let t_ = dt_option_smart_map(sub, t)
          if physical_equal(r1_, r1) &&
            physical_equal(t, t_) &&
            physical_equal(r2_, r2) {
            raw
          } else {
            GLetIn(n, r, r1_, t_, r2_)
          }
        }
        GCases(sty, rtno, rl, branches) => {
          let rtno_ = dt_option_smart_map(sub, rtno)
          let rl_ = list_smart_map(
            (y : TomatchTuple) => {
              let (a, x) = y
              let a_ = sub(a)
              let (n, topt) = x
              let topt_ = dt_option_smart_map(
                (t : @lib.CAst[(@kernel.Inductive, @list.List[@kernel.Name])]) => {
                  let (ind, y) = t.v
                  let sp = ind.mind
                  let sp_ = @kernel.subst_mind(subst, sp)
                  if sp == sp_ {
                    t
                  } else {
                    @lib.CAst::make(({ ..ind, mind: sp_, }, y), loc?=t.loc)
                  }
                },
                topt,
              )
              if physical_equal(a, a_) && physical_equal(topt, topt_) {
                y
              } else {
                (a_, (n, topt_))
              }
            },
            rl,
          )
          let branches_ = list_smart_map(
            (branch : CasesClause) => {
              let (idl, cpl, r) = branch.v
              let cpl_ = list_smart_map(p => subst_cases_pattern(subst, p), cpl)
              let r_ = sub(r)
              if physical_equal(cpl_, cpl) && physical_equal(r_, r) {
                branch
              } else {
                @lib.CAst::make((idl, cpl_, r_), loc?=branch.loc)
              }
            },
            branches,
          )
          if physical_equal(rtno_, rtno) &&
            physical_equal(rl_, rl) &&
            physical_equal(branches_, branches) {
            raw
          } else {
            GCases(sty, rtno_, rl_, branches_)
          }
        }
        GLetTuple(nal, (na, po), b, c) => {
          let po_ = dt_option_smart_map(sub, po)
          let b_ = sub(b)
          let c_ = sub(c)
          if physical_equal(po_, po) &&
            physical_equal(b_, b) &&
            physical_equal(c_, c) {
            raw
          } else {
            GLetTuple(nal, (na, po_), b_, c_)
          }
        }
        GIf(c, (na, po), b1, b2) => {
          let po_ = dt_option_smart_map(sub, po)
          let b1_ = sub(b1)
          let b2_ = sub(b2)
          let c_ = sub(c)
          if physical_equal(c_, c) &&
            physical_equal(po_, po) &&
            physical_equal(b1_, b1) &&
            physical_equal(b2_, b2) {
            raw
          } else {
            GIf(c_, (na, po_), b1_, b2_)
          }
        }
        GRec(fix, ida, bl, ra1, ra2) => {
          let ra1_ = dt_array_smart_map(sub, ra1)
          let ra2_ = dt_array_smart_map(sub, ra2)
          let bl_ = dt_array_smart_map(
            (l : @list.List[GlobDecl]) => {
              list_smart_map(
                (dcl : GlobDecl) => {
                  let (na, r, k, obd, ty) = dcl
                  let ty_ = sub(ty)
                  let obd_ = dt_option_smart_map(sub, obd)
                  if physical_equal(ty_, ty) && physical_equal(obd_, obd) {
                    dcl
                  } else {
                    (na, r, k, obd_, ty_)
                  }
                },
                l,
              )
            },
            bl,
          )
          if physical_equal(ra1_, ra1) &&
            physical_equal(ra2_, ra2) &&
            physical_equal(bl_, bl) {
            raw
          } else {
            GRec(fix, ida, bl_, ra1_, ra2_)
          }
        }
        GHole(knd) => {
          let nknd : @engine.GlobEvarKind = match knd {
            GImplicitArg(ref_, i, b) => {
              let (nref, _) = @library.subst_global(subst, ref_)
              if nref == ref_ {
                knd
              } else {
                GImplicitArg(nref, i, b)
              }
            }
            _ => knd
          }
          if physical_equal(nknd, knd) {
            raw
          } else {
            GHole(nknd)
          }
        }
        GGenarg(arg) => {
          let arg_ = Gensubst::constr_subst(subst, arg)
          if physical_equal(arg_, arg) {
            raw
          } else {
            GGenarg(arg_)
          }
        }
        GCast(r1, k, r2) => {
          let r1_ = sub(r1)
          let r2_ = sub(r2)
          if physical_equal(r1_, r1) && physical_equal(r2_, r2) {
            raw
          } else {
            GCast(r1_, k, r2_)
          }
        }
        GArray(u, t, def, ty) => {
          let def_ = sub(def)
          let t_ = dt_array_smart_map(sub, t)
          let ty_ = sub(ty)
          if physical_equal(def_, def) &&
            physical_equal(t_, t) &&
            physical_equal(ty_, ty) {
            raw
          } else {
            GArray(u, t_, def_, ty_)
          }
        }
      }
    },
    c,
  )
}

///|
/// No [?avoid] argument, with the generator type fixed.
let dt_no_avoid : (@engine.Generator[@engine.Fresh], @engine.Fresh)? = None
