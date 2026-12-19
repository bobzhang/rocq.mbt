// Port of plugins/funind/glob_termops.ml (+ glob_termops.mli): building,
// decomposing, alpha-converting and substituting in glob_constrs for the
// functional induction plugin.
//
// Deviations:
// - Names: [mkGRef], [mkGVar], [mkGApp], [mkGLambda], [mkGProd], [mkGLetIn],
//   [mkGCases], [mkGHole] are [mk_gref], [mk_gvar], [mk_gapp], [mk_glambda],
//   [mk_gprod], [mk_gletin], [mk_gcases], [mk_ghole]; their tuple arguments
//   are separate arguments. [glob_make_eq ?typ] has the optional argument
//   last ([typ?]). Private helpers carry the prefix [gtops_]; the private
//   exception [NotUnifiable] is the suberror [GtopsNotUnifiable].
// - [DAst.map] / [DAst.map_with_loc] with raising functions ([change_vars],
//   [replace_var_by_term], [expand_as]) are eager (as Glob_ops' maps, see
//   src/pretyping/glob_ops.mbt): OCaml's are eager on forced nodes.
// - Evaluation order: [change_vars] attaches the location of the [GRec]
//   node to its error, so it computes the components of each node right to
//   left as OCaml evaluates constructor arguments (the first [GRec] found is
//   the rightmost one), and so does [alpha_rt], which calls [change_vars].
//   [expand_as] raises different errors ("Not handled GRec", and the
//   errors of [pattern_to_term]), so it computes them right to left too.
//   The other traversals raise errors without location and are otherwise
//   pure, so their order is not observable.
// - [pattern_to_term]: [Array.init] with a negative length raises
//   [@clib.InvalidArgument("Array.init")] as in OCaml, so [pattern_to_term]
//   (and [expand_as]) raise. [List.combine] on lists of different lengths in
//   [are_unifiable_aux] / [eq_cases_pattern_aux] is the anomaly of the OCaml
//   handler directly. [assert false] is an [abort].
// - [Environ.QConstruct.equal] / [QGlobRef.equal] are [==] (the canonical
//   equality). [Id.Map.fold Id.Map.add m1 m2] (merging maps) iterates in
//   MoonBit's order, which does not change the resulting map.
// - [Detyping.detype Detyping.Now ~flags:(PrintingFlags.Detype.current ())]
//   is [gtops_detype_now] (also used by glob_term_to_relation.mbt).

///|
/// [exception NotUnifiable]
priv suberror GtopsNotUnifiable

///|
/// No [avoid] argument for [@pretyping.detype].
fn gtops_no_avoid() -> (@engine.Generator[@engine.Fresh], @engine.Fresh)? {
  None
}

///|
/// [Detyping.detype Detyping.Now ~flags:(PrintingFlags.Detype.current ())
/// env sigma c]
fn gtops_detype_now(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @pretyping.GlobConstr raise {
  @pretyping.detype(
    Now,
    flags=@pretyping.DetypeFlags::current(),
    avoid?=gtops_no_avoid(),
    env,
    sigma,
    c,
  )
}

///|
/// [DAst.make ?loc r] with a type-directed argument.
fn gtops_mk(
  r : @pretyping.GlobConstrR,
  loc? : @lib.Loc,
) -> @pretyping.GlobConstr {
  @lib.DAst::make(r, loc?)
}

///|
/// [DAst.make ?loc p] for patterns.
fn gtops_mk_pat(
  r : @pretyping.CasesPatternR,
  loc? : @lib.Loc,
) -> @pretyping.CasesPattern {
  @lib.DAst::make(r, loc?)
}

///|
/// Eager [DAst.map] (see the header).
fn[A, B] gtops_dast_map(
  f : (A) -> B raise?,
  x : @lib.DAst[A],
) -> @lib.DAst[B] raise? {
  @lib.DAst::make(f(x.get()), loc?=x.loc)
}

///|
/// Eager [DAst.map_with_loc] (see the header).
fn[A, B] gtops_dast_map_with_loc(
  f : (@lib.Loc?, A) -> B raise?,
  x : @lib.DAst[A],
) -> @lib.DAst[B] raise? {
  @lib.DAst::make(f(x.loc, x.get()), loc?=x.loc)
}

///|
/// [Option.map f o]
fn[A, B] gtops_option_map(f : (A) -> B raise?, o : A?) -> B? raise? {
  match o {
    None => None
    Some(x) => Some(f(x))
  }
}

///|
/// [Id.Set.of_list l]
fn gtops_id_set_of_list(
  l : @list.List[String],
) -> @sorted_set.SortedSet[String] {
  @sorted_set.SortedSet::from_iter(l.iter())
}

///|
/// [Id.Map.fold Id.Map.add m1 m2]: [m2] overridden by the bindings of [m1].
fn gtops_map_add_all(
  m1 : @sorted_map.SortedMap[String, String],
  m2 : @sorted_map.SortedMap[String, String],
) -> @sorted_map.SortedMap[String, String] {
  m1.fold(init=m2, (acc, k, v) => acc.insert(k, v))
}

///|
/// [mkGRef ref]
pub fn mk_gref(gr : @kernel.GlobRef) -> @pretyping.GlobConstr {
  gtops_mk(GRef(gr, None))
}

///|
/// [mkGVar id]
pub fn mk_gvar(id : String) -> @pretyping.GlobConstr {
  gtops_mk(GVar(id))
}

///|
/// [mkGApp (rt, rtl)]
pub fn mk_gapp(
  rt : @pretyping.GlobConstr,
  rtl : @list.List[@pretyping.GlobConstr],
) -> @pretyping.GlobConstr {
  gtops_mk(GApp(rt, rtl))
}

///|
/// [mkGLambda (n, t, b)]
pub fn mk_glambda(
  n : @kernel.Name,
  t : @pretyping.GlobConstr,
  b : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  gtops_mk(GLambda(n, None, Explicit, t, b))
}

///|
/// [mkGProd (n, t, b)]
pub fn mk_gprod(
  n : @kernel.Name,
  t : @pretyping.GlobConstr,
  b : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  gtops_mk(GProd(n, None, Explicit, t, b))
}

///|
/// [mkGLetIn (n, b, t, c)]
pub fn mk_gletin(
  n : @kernel.Name,
  b : @pretyping.GlobConstr,
  t : @pretyping.GlobConstr?,
  c : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  gtops_mk(GLetIn(n, None, b, t, c))
}

///|
/// [mkGCases (rto, l, brl)]
pub fn mk_gcases(
  rto : @pretyping.GlobConstr?,
  l : @pretyping.TomatchTuples,
  brl : @pretyping.CasesClauses,
) -> @pretyping.GlobConstr {
  gtops_mk(GCases(MatchStyle, rto, l, brl))
}

///|
/// [mkGHole ()]: we only build [GBinderType Anonymous] holes.
pub fn mk_ghole() -> @pretyping.GlobConstr {
  gtops_mk(GHole(GBinderType(Anonymous)))
}

///|
/// [glob_decompose_app rt]
pub fn glob_decompose_app(
  rt : @pretyping.GlobConstr,
) -> (@pretyping.GlobConstr, @list.List[@pretyping.GlobConstr]) {
  fn decompose_rapp(
    acc : @list.List[@pretyping.GlobConstr],
    rt : @pretyping.GlobConstr,
  ) -> (@pretyping.GlobConstr, @list.List[@pretyping.GlobConstr]) {
    match rt.get() {
      GApp(rt, rtl) =>
        decompose_rapp(rtl.fold(init=acc, (y, x) => y.prepend(x)), rt)
      _ => (rt, acc.rev())
    }
  }

  decompose_rapp(@list.List([]), rt)
}

///|
/// [glob_make_eq ?(typ = mkGHole ()) t1 t2]: the glob_constr corresponding
/// to [t2 = t1].
pub fn glob_make_eq(
  typ? : @pretyping.GlobConstr,
  t1 : @pretyping.GlobConstr,
  t2 : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  let typ = match typ {
    Some(t) => t
    None => mk_ghole()
  }
  mk_gapp(mk_gref(@library.lib_ref("core.eq.type")), @list.List([typ, t2, t1]))
}

///|
/// [glob_make_neq t1 t2]: the glob_constr corresponding to [t1 <> t2].
pub fn glob_make_neq(
  t1 : @pretyping.GlobConstr,
  t2 : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  // OCaml evaluates [glob_make_eq t1 t2] (the argument) before
  // [mkGRef (lib_ref "core.not.type")].
  let eq = glob_make_eq(t1, t2)
  mk_gapp(mk_gref(@library.lib_ref("core.not.type")), @list.List([eq]))
}

///|
/// [remove_name_from_mapping mapping na]
fn gtops_remove_name_from_mapping(
  mapping : @sorted_map.SortedMap[String, String],
  na : @kernel.Name,
) -> @sorted_map.SortedMap[String, String] {
  match na {
    Anonymous => mapping
    Name(id) => mapping.remove(id)
  }
}

///|
/// [change_vars mapping rt]: replace the variables mapped in [rt].
pub fn change_vars(
  mapping : @sorted_map.SortedMap[String, String],
  rt : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  fn change_vars_br(
    mapping : @sorted_map.SortedMap[String, String],
    br : @pretyping.CasesClause,
  ) -> @pretyping.CasesClause raise {
    let (idl, patl, res) = br.v
    let new_mapping = idl.rev().fold(init=mapping, (m, id) => m.remove(id))
    if new_mapping.is_empty() {
      br
    } else {
      @lib.CAst::make((idl, patl, change_vars(new_mapping, res)), loc?=br.loc)
    }
  }

  gtops_dast_map_with_loc(
    (loc, r : @pretyping.GlobConstrR) => {
      match r {
        GRef(_) as x => x
        GVar(id) => {
          let new_id = match mapping.get(id) {
            Some(i) => i
            None => id
          }
          GVar(new_id)
        }
        GEvar(_) as x => x
        GPatVar(_) as x => x
        GApp(rt1, rtl) => {
          let rtl = rtl.map(x => change_vars(mapping, x))
          let rt1 = change_vars(mapping, rt1)
          GApp(rt1, rtl)
        }
        GProj(f, rtl, rt1) => {
          let rt1 = change_vars(mapping, rt1)
          let rtl = rtl.map(x => change_vars(mapping, x))
          GProj(f, rtl, rt1)
        }
        GLambda(name, r, k, t, b) => {
          let b = change_vars(gtops_remove_name_from_mapping(mapping, name), b)
          let t = change_vars(mapping, t)
          GLambda(name, r, k, t, b)
        }
        GProd(name, r, k, t, b) => {
          let b = change_vars(gtops_remove_name_from_mapping(mapping, name), b)
          let t = change_vars(mapping, t)
          GProd(name, r, k, t, b)
        }
        GLetIn(name, r, def, typ, b) => {
          let b = change_vars(gtops_remove_name_from_mapping(mapping, name), b)
          let typ = gtops_option_map(x => change_vars(mapping, x), typ)
          let def = change_vars(mapping, def)
          GLetIn(name, r, def, typ, b)
        }
        GLetTuple(nal, (na, rto), b, e) => {
          let new_mapping = nal.fold(
            init=mapping,
            gtops_remove_name_from_mapping,
          )
          let e = change_vars(new_mapping, e)
          let b = change_vars(mapping, b)
          let rto = gtops_option_map(x => change_vars(mapping, x), rto)
          GLetTuple(nal, (na, rto), b, e)
        }
        GCases(sty, infos, el, brl) => {
          let brl = brl.map(br => change_vars_br(mapping, br))
          let el = el.map(ex => {
            let (e, x) = ex
            (change_vars(mapping, e), x)
          })
          GCases(sty, infos, el, brl)
        }
        GIf(b, (na, e_option), lhs, rhs) => {
          let rhs = change_vars(mapping, rhs)
          let lhs = change_vars(mapping, lhs)
          let e_option = gtops_option_map(
            x => change_vars(mapping, x),
            e_option,
          )
          let b = change_vars(mapping, b)
          GIf(b, (na, e_option), lhs, rhs)
        }
        GRec(_) =>
          @lib.user_err(@lib.str("Local (co)fixes are not supported"), loc?)
        GFloat(_) as x => x
        GCast(b, k, c) => {
          let c = change_vars(mapping, c)
          let b = change_vars(mapping, b)
          GCast(b, k, c)
        }
        GArray(u, t, def, ty) => {
          let ty = change_vars(mapping, ty)
          let def = change_vars(mapping, def)
          let t = t.map(x => change_vars(mapping, x))
          GArray(u, t, def, ty)
        }
        GSort(_) | GHole(_) | GGenarg(_) | GInt(_) | GString(_) as x => x
      }
    },
    rt,
  )
}

///|
/// [alpha_pat excluded pat]: rename all the variables of [pat] so that the
/// result does not share variables with [excluded] (a fresh variable for
/// each anonymous pattern). Also returns the concatenation of [excluded]
/// with the new variables and the renaming.
pub fn alpha_pat(
  excluded : @list.List[String],
  pat : @pretyping.CasesPattern,
) -> (
  @pretyping.CasesPattern,
  @list.List[String],
  @sorted_map.SortedMap[String, String],
) {
  let loc = pat.loc
  match pat.get() {
    PatVar(Anonymous) => {
      let new_id = fresh_id(excluded, "_x")
      (
        gtops_mk_pat(PatVar(Name(new_id)), loc?),
        excluded.prepend(new_id),
        @sorted_map.SortedMap::empty(),
      )
    }
    PatVar(Name(id)) =>
      if excluded.contains(id) {
        let new_id = @engine.next_ident_away(id, gtops_id_set_of_list(excluded))
        (
          gtops_mk_pat(PatVar(Name(new_id)), loc?),
          excluded.prepend(new_id),
          @sorted_map.SortedMap::singleton(id, new_id),
        )
      } else {
        (pat, excluded, @sorted_map.SortedMap::empty())
      }
    PatCstr(constr, patl, na) => {
      let (new_na, new_excluded, map) = match na {
        Name(id) if excluded.contains(id) => {
          let new_id = @engine.next_ident_away(
            id,
            gtops_id_set_of_list(excluded),
          )
          (
            @kernel.Name::Name(new_id),
            excluded.prepend(new_id),
            @sorted_map.SortedMap::singleton(id, new_id),
          )
        }
        _ => (na, excluded, @sorted_map.SortedMap::empty())
      }
      let (new_patl, new_excluded, new_map) = patl.fold(
        init=(@list.List([]), new_excluded, map),
        (acc, pat) => {
          let (patl, excluded, map) = acc
          let (new_pat, new_excluded, new_map) = alpha_pat(excluded, pat)
          (patl.prepend(new_pat), new_excluded, gtops_map_add_all(new_map, map))
        },
      )
      (
        gtops_mk_pat(PatCstr(constr, new_patl.rev(), new_na), loc?),
        new_excluded,
        new_map,
      )
    }
  }
}

///|
/// [alpha_patl excluded patl]
fn gtops_alpha_patl(
  excluded : @list.List[String],
  patl : @list.List[@pretyping.CasesPattern],
) -> (
  @list.List[@pretyping.CasesPattern],
  @list.List[String],
  @sorted_map.SortedMap[String, String],
) {
  let (patl, new_excluded, map) = patl.fold(
    init=(@list.List([]), excluded, @sorted_map.SortedMap::empty()),
    (acc, pat) => {
      let (patl, excluded, map) = acc
      let (new_pat, new_excluded, new_map) = alpha_pat(excluded, pat)
      (patl.prepend(new_pat), new_excluded, gtops_map_add_all(new_map, map))
    },
  )
  (patl.rev(), new_excluded, map)
}

///|
/// [raw_get_pattern_id pat acc]
fn gtops_raw_get_pattern_id(
  pat : @pretyping.CasesPattern,
  acc : @list.List[String],
) -> @list.List[String] {
  fn get_pattern_id(pat : @pretyping.CasesPattern) -> @list.List[String] {
    match pat.get() {
      PatVar(Anonymous) => abort("Glob_termops.get_pattern_id: assert false")
      PatVar(Name(id)) => @list.List([id])
      PatCstr(_, patternl, _) =>
        patternl
        .rev()
        .fold(init=@list.List([]), (idl, pat) => {
          let idl1 = get_pattern_id(pat)
          idl1.concat(idl)
        })
    }
  }

  get_pattern_id(pat).concat(acc)
}

///|
/// [get_pattern_id pat]: the list of all the variables of [pat].
pub fn get_pattern_id(pat : @pretyping.CasesPattern) -> @list.List[String] {
  gtops_raw_get_pattern_id(pat, @list.List([]))
}

///|
/// [alpha_rt excluded rt]: alpha-convert [rt] so that the result respects
/// Barendregt's convention and does not share bound variables with
/// [excluded].
pub fn alpha_rt(
  excluded : @list.List[String],
  rt : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  let loc = rt.loc
  let new_rt : @pretyping.GlobConstrR = match rt.get() {
    GRef(_) | GVar(_) | GEvar(_) | GPatVar(_) as rt => rt
    GLambda(Anonymous, r, k, t, b) => {
      let new_id = @engine.next_ident_away("_x", gtops_id_set_of_list(excluded))
      let new_excluded = excluded.prepend(new_id)
      let new_t = alpha_rt(new_excluded, t)
      let new_b = alpha_rt(new_excluded, b)
      GLambda(Name(new_id), r, k, new_t, new_b)
    }
    GProd(Anonymous, r, k, t, b) => {
      let new_t = alpha_rt(excluded, t)
      let new_b = alpha_rt(excluded, b)
      GProd(Anonymous, r, k, new_t, new_b)
    }
    GLetIn(Anonymous, r, b, t, c) => {
      let new_b = alpha_rt(excluded, b)
      let new_t = gtops_option_map(x => alpha_rt(excluded, x), t)
      let new_c = alpha_rt(excluded, c)
      GLetIn(Anonymous, r, new_b, new_t, new_c)
    }
    GLambda(Name(id), r, k, t, b) => {
      let new_id = @engine.next_ident_away(id, gtops_id_set_of_list(excluded))
      let (t, b) = if new_id == id {
        (t, b)
      } else {
        let b = change_vars(@sorted_map.SortedMap::singleton(id, new_id), b)
        (t, b)
      }
      let new_excluded = excluded.prepend(new_id)
      let new_t = alpha_rt(new_excluded, t)
      let new_b = alpha_rt(new_excluded, b)
      GLambda(Name(new_id), r, k, new_t, new_b)
    }
    GProd(Name(id), r, k, t, b) => {
      let new_id = @engine.next_ident_away(id, gtops_id_set_of_list(excluded))
      let new_excluded = excluded.prepend(new_id)
      let (t, b) = if new_id == id {
        (t, b)
      } else {
        let b = change_vars(@sorted_map.SortedMap::singleton(id, new_id), b)
        (t, b)
      }
      let new_t = alpha_rt(new_excluded, t)
      let new_b = alpha_rt(new_excluded, b)
      GProd(Name(new_id), r, k, new_t, new_b)
    }
    GLetIn(Name(id), r, b, t, c) => {
      let new_id = @engine.next_ident_away(id, gtops_id_set_of_list(excluded))
      let c = if new_id == id {
        c
      } else {
        change_vars(@sorted_map.SortedMap::singleton(id, new_id), c)
      }
      let new_excluded = excluded.prepend(new_id)
      let new_b = alpha_rt(new_excluded, b)
      let new_t = gtops_option_map(x => alpha_rt(new_excluded, x), t)
      let new_c = alpha_rt(new_excluded, c)
      GLetIn(Name(new_id), r, new_b, new_t, new_c)
    }
    GLetTuple(nal, (na, rto), t, b) => {
      let (rev_new_nal, new_excluded, mapping) = nal.fold(
        init=(@list.List([]), excluded, @sorted_map.SortedMap::empty()),
        (acc, na : @kernel.Name) => {
          let (nal, excluded, mapping) = acc
          match na {
            Anonymous => (nal.prepend(na), excluded, mapping)
            Name(id) => {
              let new_id = @engine.next_ident_away(
                id,
                gtops_id_set_of_list(excluded),
              )
              if new_id == id {
                (nal.prepend(na), excluded.prepend(id), mapping)
              } else {
                (
                  nal.prepend(@kernel.Name::Name(new_id)),
                  excluded.prepend(id),
                  mapping.insert(id, new_id),
                )
              }
            }
          }
        },
      )
      let new_nal = rev_new_nal.rev()
      let (new_rto, new_t, new_b) = if mapping.is_empty() {
        (rto, t, b)
      } else {
        let replace = x => change_vars(mapping, x)
        // OCaml evaluates the tuple right to left
        let new_b = replace(b)
        (gtops_option_map(replace, rto), t, new_b)
      }
      let new_t = alpha_rt(new_excluded, new_t)
      let new_b = alpha_rt(new_excluded, new_b)
      let new_rto = gtops_option_map(x => alpha_rt(new_excluded, x), new_rto)
      GLetTuple(new_nal, (na, new_rto), new_t, new_b)
    }
    GCases(sty, infos, el, brl) => {
      let new_el = el.map(x => {
        let (rt, i) = x
        (alpha_rt(excluded, rt), i)
      })
      GCases(sty, infos, new_el, brl.map(br => alpha_br(excluded, br)))
    }
    GIf(b, (na, e_o), lhs, rhs) => {
      let rhs = alpha_rt(excluded, rhs)
      let lhs = alpha_rt(excluded, lhs)
      let e_o = gtops_option_map(x => alpha_rt(excluded, x), e_o)
      GIf(alpha_rt(excluded, b), (na, e_o), lhs, rhs)
    }
    GRec(_) => @lib.user_err(@lib.str("Not handled GRec"))
    GSort(_) | GInt(_) | GFloat(_) | GString(_) | GHole(_) | GGenarg(_) as rt =>
      rt
    GCast(b, k, c) => {
      let c = alpha_rt(excluded, c)
      GCast(alpha_rt(excluded, b), k, c)
    }
    GApp(f, args) => {
      let args = args.map(x => alpha_rt(excluded, x))
      GApp(alpha_rt(excluded, f), args)
    }
    GProj(f, args, c) => {
      let c = alpha_rt(excluded, c)
      GProj(f, args.map(x => alpha_rt(excluded, x)), c)
    }
    GArray(u, t, def, ty) => {
      let ty = alpha_rt(excluded, ty)
      let def = alpha_rt(excluded, def)
      GArray(u, t.map(x => alpha_rt(excluded, x)), def, ty)
    }
  }
  gtops_mk(new_rt, loc?)
}

///|
/// [alpha_br excluded br]: [alpha_rt] for case branches.
pub fn alpha_br(
  excluded : @list.List[String],
  br : @pretyping.CasesClause,
) -> @pretyping.CasesClause raise {
  let (_, patl, res) = br.v
  let (new_patl, _, mapping) = gtops_alpha_patl(excluded, patl)
  let new_ids = new_patl
    .rev()
    .fold(init=@list.List([]), (acc, pat) => gtops_raw_get_pattern_id(pat, acc))
  let new_excluded = new_ids.concat(excluded)
  let renamed_res = change_vars(mapping, res)
  let new_res = alpha_rt(new_excluded, renamed_res)
  @lib.CAst::make((new_ids, new_patl, new_res), loc?=br.loc)
}

///|
/// [is_free_in id rt]: whether [id] is a free variable of [rt].
pub fn is_free_in(id : String, rt : @pretyping.GlobConstr) -> Bool raise {
  fn is_free_in_br(br : @pretyping.CasesClause) -> Bool raise {
    let (ids, _, rt) = br.v
    !ids.contains(id) && is_free_in(id, rt)
  }

  match rt.get() {
    GRef(_) => false
    GVar(id1) => id1 == id
    GEvar(_) => false
    GPatVar(_) => false
    GApp(rt, rtl) | GProj(_, rtl, rt) =>
      rtl.prepend(rt).any(x => is_free_in(id, x))
    GLambda(n, _, _, t, b) | GProd(n, _, _, t, b) => {
      let check_in_b = match n {
        Name(id1) => id1 != id
        _ => true
      }
      is_free_in(id, t) || (check_in_b && is_free_in(id, b))
    }
    GLetIn(n, _, b, t, c) => {
      let check_in_c = match n {
        Name(id1) => id1 != id
        _ => true
      }
      is_free_in(id, b) ||
      (match t {
        None => true
        Some(t) => is_free_in(id, t)
      }) ||
      (check_in_c && is_free_in(id, c))
    }
    GCases(_, _, el, brl) =>
      el.any(x => is_free_in(id, x.0)) || brl.any(is_free_in_br)
    GLetTuple(nal, _, b, t) => {
      let check_in_nal = !nal.any(na => {
        match na {
          Name(id1) => id1 == id
          _ => false
        }
      })
      is_free_in(id, t) || (check_in_nal && is_free_in(id, b))
    }
    GIf(cond, _, br1, br2) =>
      is_free_in(id, cond) || is_free_in(id, br1) || is_free_in(id, br2)
    GRec(_) => @lib.user_err(@lib.str("Not handled GRec"))
    GSort(_) => false
    GHole(_) => false
    // XXX isn't this incorrect?
    GGenarg(_) => false
    GCast(b, _, t) => is_free_in(id, b) || is_free_in(id, t)
    GInt(_) | GFloat(_) | GString(_) => false
    GArray(_, t, def, ty) =>
      t.iter().any(x => is_free_in(id, x)) ||
      is_free_in(id, def) ||
      is_free_in(id, ty)
  }
}

///|
/// [pattern_to_term pat]: the glob_constr corresponding to [pat] ([pat]
/// must not contain anonymous patterns).
pub fn pattern_to_term(
  pt : @pretyping.CasesPattern,
) -> @pretyping.GlobConstr raise {
  match pt.get() {
    PatVar(Anonymous) => abort("Glob_termops.pattern_to_term: assert false")
    PatVar(Name(id)) => mk_gvar(id)
    PatCstr(constr, patternl, _) => {
      let cst_narg = @pretyping.constructor_nallargs(
        @library.Global::env(),
        constr,
      )
      let n = cst_narg - patternl.length()
      if n < 0 {
        raise @clib.InvalidArgument("Array.init")
      }
      let implicit_args = @list.List(Array::makei(n, _ => mk_ghole()))
      let patl_as_term = patternl.map(pattern_to_term)
      mk_gapp(mk_gref(ConstructRef(constr)), implicit_args.concat(patl_as_term))
    }
  }
}

///|
/// [replace_var_by_term x_id term rt]
pub fn replace_var_by_term(
  x_id : String,
  term : @pretyping.GlobConstr,
  rt : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  fn replace_var_by_pattern_br(
    br : @pretyping.CasesClause,
  ) -> @pretyping.CasesClause raise {
    let (idl, patl, res) = br.v
    if idl.any(id => id == x_id) {
      br
    } else {
      @lib.CAst::make(
        (idl, patl, replace_var_by_term(x_id, term, res)),
        loc?=br.loc,
      )
    }
  }

  let replace_var_by_pattern = x => replace_var_by_term(x_id, term, x)
  gtops_dast_map(
    (r : @pretyping.GlobConstrR) => {
      match r {
        GVar(id) if id == x_id => term.get()
        GRef(_) | GVar(_) | GEvar(_) | GPatVar(_) as rt => rt
        GApp(rt1, rtl) =>
          GApp(replace_var_by_pattern(rt1), rtl.map(replace_var_by_pattern))
        GProj(f, rtl, rt1) =>
          GProj(f, rtl.map(replace_var_by_pattern), replace_var_by_pattern(rt1))
        GLambda(Name(id), _, _, _, _) as rt if id == x_id => rt
        GLambda(name, r, k, t, b) =>
          GLambda(
            name,
            r,
            k,
            replace_var_by_pattern(t),
            replace_var_by_pattern(b),
          )
        GProd(Name(id), _, _, _, _) as rt if id == x_id => rt
        GProd(name, r, k, t, b) =>
          GProd(
            name,
            r,
            k,
            replace_var_by_pattern(t),
            replace_var_by_pattern(b),
          )
        GLetIn(Name(id), _, _, _, _) as rt if id == x_id => rt
        GLetIn(name, r, def, typ, b) =>
          GLetIn(
            name,
            r,
            replace_var_by_pattern(def),
            gtops_option_map(replace_var_by_pattern, typ),
            replace_var_by_pattern(b),
          )
        GLetTuple(nal, _, _, _) as rt if nal.any(na => {
            match na {
              Name(id) => id == x_id
              _ => false
            }
          }) => rt
        GLetTuple(nal, (na, rto), def, b) =>
          GLetTuple(
            nal,
            (na, gtops_option_map(replace_var_by_pattern, rto)),
            replace_var_by_pattern(def),
            replace_var_by_pattern(b),
          )
        GCases(sty, infos, el, brl) =>
          GCases(
            sty,
            infos,
            el.map(ex => (replace_var_by_pattern(ex.0), ex.1)),
            brl.map(replace_var_by_pattern_br),
          )
        GIf(b, (na, e_option), lhs, rhs) =>
          GIf(
            replace_var_by_pattern(b),
            (na, gtops_option_map(replace_var_by_pattern, e_option)),
            replace_var_by_pattern(lhs),
            replace_var_by_pattern(rhs),
          )
        GRec(_) => @lib.user_err(@lib.str("Not handled GRec"))
        // is this correct for GGenarg?
        GSort(_) | GHole(_) | GGenarg(_) as rt => rt
        GInt(_) as rt => rt
        GFloat(_) as rt => rt
        GString(_) as rt => rt
        GArray(u, t, def, ty) =>
          GArray(
            u,
            t.map(replace_var_by_pattern),
            replace_var_by_pattern(def),
            replace_var_by_pattern(ty),
          )
        GCast(b, k, c) =>
          GCast(replace_var_by_pattern(b), k, replace_var_by_pattern(c))
      }
    },
    rt,
  )
}

///|
/// [List.combine cpl1 cpl2 @ eqs], the [Invalid_argument] handler being
/// [anomaly (str msg)].
fn gtops_combine_patterns(
  msg : String,
  cpl1 : @list.List[@pretyping.CasesPattern],
  cpl2 : @list.List[@pretyping.CasesPattern],
  eqs : @list.List[(@pretyping.CasesPattern, @pretyping.CasesPattern)],
) -> @list.List[(@pretyping.CasesPattern, @pretyping.CasesPattern)] raise {
  if cpl1.length() != cpl2.length() {
    @lib.anomaly(@lib.str(msg))
  }
  cpl1.zip(cpl2).concat(eqs)
}

///|
/// [are_unifiable_aux env eqs]
fn gtops_are_unifiable_aux(
  env : @kernel.Env,
  eqs : @list.List[(@pretyping.CasesPattern, @pretyping.CasesPattern)],
) -> Unit raise {
  match eqs {
    Empty => ()
    More((l, r), tail=eqs) =>
      match (l.get(), r.get()) {
        (PatVar(_), _) | (_, PatVar(_)) => gtops_are_unifiable_aux(env, eqs)
        (PatCstr(constructor1, cpl1, _), PatCstr(constructor2, cpl2, _)) =>
          if !(constructor2 == constructor1) {
            raise GtopsNotUnifiable
          } else {
            let eqs1 = gtops_combine_patterns(
              "are_unifiable_aux.", cpl1, cpl2, eqs,
            )
            gtops_are_unifiable_aux(env, eqs1)
          }
      }
  }
}

///|
/// [are_unifiable env pat1 pat2]
pub fn are_unifiable(
  env : @kernel.Env,
  pat1 : @pretyping.CasesPattern,
  pat2 : @pretyping.CasesPattern,
) -> Bool raise {
  gtops_are_unifiable_aux(env, @list.List([(pat1, pat2)])) catch {
    GtopsNotUnifiable => return false
    e => raise e
  }
  true
}

///|
/// [eq_cases_pattern_aux env eqs]
fn gtops_eq_cases_pattern_aux(
  env : @kernel.Env,
  eqs : @list.List[(@pretyping.CasesPattern, @pretyping.CasesPattern)],
) -> Unit raise {
  match eqs {
    Empty => ()
    More((l, r), tail=eqs) =>
      match (l.get(), r.get()) {
        (PatVar(_), PatVar(_)) => gtops_eq_cases_pattern_aux(env, eqs)
        (PatCstr(constructor1, cpl1, _), PatCstr(constructor2, cpl2, _)) =>
          if !(constructor2 == constructor1) {
            raise GtopsNotUnifiable
          } else {
            let eqs1 = gtops_combine_patterns(
              "eq_cases_pattern_aux.", cpl1, cpl2, eqs,
            )
            gtops_eq_cases_pattern_aux(env, eqs1)
          }
        _ => raise GtopsNotUnifiable
      }
  }
}

///|
/// [eq_cases_pattern env pat1 pat2]
pub fn eq_cases_pattern(
  env : @kernel.Env,
  pat1 : @pretyping.CasesPattern,
  pat2 : @pretyping.CasesPattern,
) -> Bool raise {
  gtops_eq_cases_pattern_aux(env, @list.List([(pat1, pat2)])) catch {
    GtopsNotUnifiable => return false
    e => raise e
  }
  true
}

///|
/// [ids_of_pat pat]: the set of variables of a pattern.
pub fn ids_of_pat(
  pat : @pretyping.CasesPattern,
) -> @sorted_set.SortedSet[String] {
  fn ids_of_pat_aux(
    ids : @sorted_set.SortedSet[String],
    pat : @pretyping.CasesPattern,
  ) -> @sorted_set.SortedSet[String] {
    match pat.get() {
      PatVar(Anonymous) => ids
      PatVar(Name(id)) => ids.insert(id)
      PatCstr(_, patl, _) => patl.fold(init=ids, ids_of_pat_aux)
    }
  }

  ids_of_pat_aux(@sorted_set.SortedSet::empty(), pat)
}

///|
/// [add_as map rt] (local to [expand_as])
fn gtops_add_as(
  map : @sorted_map.SortedMap[String, @pretyping.GlobConstr],
  rt : @pretyping.CasesPattern,
) -> @sorted_map.SortedMap[String, @pretyping.GlobConstr] raise {
  match rt.get() {
    PatVar(_) => map
    PatCstr(_, patl, Name(id)) => {
      let m = patl.fold(init=map, gtops_add_as)
      m.insert(id, pattern_to_term(rt))
    }
    PatCstr(_, patl, _) => patl.fold(init=map, gtops_add_as)
  }
}

///|
/// [expand_as map rt] (local to [expand_as])
fn gtops_expand_as(
  map : @sorted_map.SortedMap[String, @pretyping.GlobConstr],
  rt : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  let ex = x => gtops_expand_as(map, x)
  gtops_dast_map(
    (r : @pretyping.GlobConstrR) => {
      match r {
        GRef(_)
        | GEvar(_)
        | GPatVar(_)
        | GSort(_)
        | GHole(_)
        | GGenarg(_)
        | GInt(_)
        | GFloat(_)
        | GString(_) as rt => rt
        GVar(id) as rt =>
          match map.get(id) {
            Some(t) => t.get()
            None => rt
          }
        // the components of each node are computed right to left, as OCaml
        // evaluates constructor arguments (lists and arrays are mapped left
        // to right)
        GApp(f, args) => {
          let args = args.map(ex)
          let f = ex(f)
          GApp(f, args)
        }
        GProj(f, args, c) => {
          let c = ex(c)
          let args = args.map(ex)
          GProj(f, args, c)
        }
        GLambda(na, r, k, t, b) => {
          let b = ex(b)
          let t = ex(t)
          GLambda(na, r, k, t, b)
        }
        GProd(na, r, k, t, b) => {
          let b = ex(b)
          let t = ex(t)
          GProd(na, r, k, t, b)
        }
        GLetIn(na, r, v, typ, b) => {
          let b = ex(b)
          let typ = gtops_option_map(ex, typ)
          let v = ex(v)
          GLetIn(na, r, v, typ, b)
        }
        GLetTuple(nal, (na, po), v, b) => {
          let b = ex(b)
          let v = ex(v)
          let po = gtops_option_map(ex, po)
          GLetTuple(nal, (na, po), v, b)
        }
        GIf(e, (na, po), br1, br2) => {
          let br2 = ex(br2)
          let br1 = ex(br1)
          let po = gtops_option_map(ex, po)
          let e = ex(e)
          GIf(e, (na, po), br1, br2)
        }
        GRec(_) => @lib.user_err(@lib.str("Not handled GRec"))
        GCast(b, k, c) => {
          let c = ex(c)
          let b = ex(b)
          GCast(b, k, c)
        }
        GCases(sty, po, el, brl) => {
          let brl = brl.map(br => gtops_expand_as_br(map, br))
          let el = el.map(x => (ex(x.0), x.1))
          let po = gtops_option_map(ex, po)
          GCases(sty, po, el, brl)
        }
        GArray(u, t, def, ty) => {
          let ty = ex(ty)
          let def = ex(def)
          let t = t.map(ex)
          GArray(u, t, def, ty)
        }
      }
    },
    rt,
  )
}

///|
/// [expand_as_br map br] (local to [expand_as])
fn gtops_expand_as_br(
  map : @sorted_map.SortedMap[String, @pretyping.GlobConstr],
  br : @pretyping.CasesClause,
) -> @pretyping.CasesClause raise {
  let (idl, cpl, rt) = br.v
  @lib.CAst::make(
    (idl, cpl, gtops_expand_as(cpl.fold(init=map, gtops_add_as), rt)),
    loc?=br.loc,
  )
}

///|
/// [expand_as rt]: replace the variables bound by [as] in the patterns of
/// [rt] by the corresponding terms.
pub fn expand_as(rt : @pretyping.GlobConstr) -> @pretyping.GlobConstr raise {
  gtops_expand_as(@sorted_map.SortedMap::empty(), rt)
}

///|
/// [resolve_and_replace_implicits exptyp env sigma rt]: solve the implicits
/// of [rt] w.r.t. [env] and [sigma] and replace them by their solution.
pub fn resolve_and_replace_implicits(
  exptyp : @kernel.Constr,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rt : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  // we first (pseudo) understand [rt] and get back the computed evar_map
  let implicit_holes : Ref[
    @list.List[((@lib.Loc?, @kernel.GlobRef, (Int32, String), Bool), Int32)],
  ] = { val: @list.List([]), }
  let binder_holes : Ref[@list.List[((@lib.Loc?, @kernel.Name), Int32)]] = {
    val: @list.List([]),
  }
  let ctx = {
    // Intercept the pretyper for holes and record the generated evar
    let register_evar = (
      kind : @engine.GlobEvarKind,
      loc : @lib.Loc?,
      evk : Int32,
    ) => {
      match kind {
        GImplicitArg(grk, pk, bk) =>
          implicit_holes.val = implicit_holes.val.prepend(
            ((loc, grk, pk, bk), evk),
          )
        GBinderType(na) =>
          binder_holes.val = binder_holes.val.prepend(((loc, na), evk))
        _ => ()
      }
    }
    let pretype_hole = (
      self : @pretyping.Pretyper,
      kind : @engine.GlobEvarKind,
      loc : @lib.Loc?,
      flags : @pretyping.PretypeFlags,
      tycon : @kernel.Constr?,
      env : @pretyping.GlobEnv,
      sigma : @engine.EvarMap,
    ) => {
      let (sigma, j) = (@pretyping.default_pretyper.pretype_hole)(
        self, kind, loc, flags, tycon, env, sigma,
      )
      // The value is guaranteed to be an undefined evar at this point
      let (evk, _) = @engine.dest_evar(sigma, j.uj_val)
      register_evar(kind, loc, evk)
      (sigma, j)
    }
    let pretype_type = (
      self : @pretyping.Pretyper,
      c : @pretyping.GlobConstr,
      loc : @lib.Loc?,
      flags : @pretyping.PretypeFlags,
      valcon : @kernel.Constr?,
      env : @pretyping.GlobEnv,
      sigma : @engine.EvarMap,
    ) => {
      let (sigma, j) = (@pretyping.default_pretyper.pretype_type)(
        self, c, loc, flags, valcon, env, sigma,
      )
      match (c.get(), @engine.kind(sigma, j.utj_val)) {
        (GHole(kind), Evar(evk, _)) => register_evar(kind, c.loc, evk)
        _ => ()
      }
      (sigma, j)
    }
    let flags = @pretyping.all_and_fail_flags
    let pretype_flags : @pretyping.PretypeFlags = {
      program_mode: false,
      use_coercions: true,
      poly: @engine.PolyFlags::default(),
      resolve_tc: true,
      undeclared_evars_rr: false,
      unconstrained_sorts: false,
    }
    let genv = @pretyping.GlobEnv::make(env, sigma, @pretyping.empty_lvar)
    let pretyper = {
      ..@pretyping.default_pretyper,
      pretype_hole,
      pretype_type,
    }
    let (sigma1, _) = @pretyping.eval_pretyper(
      pretyper,
      flags=pretype_flags,
      Some(exptyp),
      genv,
      sigma,
      rt,
    )
    @pretyping.solve_remaining_evars(flags, env, initial=sigma, sigma1)
  }
  let ctx = ctx.minimize_universes()
  let f = c => @engine.nf_evars_universes(ctx, c)
  let expand_hole = (evopt : Int32?, default : @pretyping.GlobConstr) => {
    match evopt {
      None => default
      Some(evk) => {
        // we found the evar corresponding to this hole
        let evi = ctx.find(evk)
        match @engine.evar_body(evi) {
          // we just have to lift the solution in glob_term
          // XXX should we use full printing flags?
          EvarDefined(c) => gtops_detype_now(env, ctx, f(c))
          // the hole was not solved : we do nothing
          EvarEmpty => default
        }
      }
    }
  }
  // then we map [rt] to replace the implicit holes by their values
  fn change(rt : @pretyping.GlobConstr) -> @pretyping.GlobConstr raise {
    match rt.get() {
      GHole(GImplicitArg(grk, pk, bk)) => {
        let key = (rt.loc, grk, pk, bk)
        let evopt = implicit_holes.val
          .find(x => {
            let ((loc2, gr2, p2, b2), _) = x
            let (loc1, gr1, p1, b1) = key
            gr1 == gr2 && p1 == p2 && b1 == b2 && loc1 == loc2
          })
          .map(x => x.1)
        expand_hole(evopt, rt)
      }
      GHole(GBinderType(na)) => {
        let evopt = binder_holes.val
          .find(x => {
            let ((loc2, na2), _) = x
            na == na2 && rt.loc == loc2
          })
          .map(x => x.1)
        expand_hole(evopt, rt)
      }
      _ => @pretyping.map_glob_constr(change, rt)
    }
  }

  change(rt)
}
