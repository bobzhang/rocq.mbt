// Port of vernac/comHints.ml (+ comHints.mli): interpretation of the
// [Hint] command into a [Hints.hints_entry] (some more functionality still
// lives in tactics/hints.ml, i.e. @tactics).
//
// Deviations:
// - [assert false] (the type of an [iff] lemma not being an application to
//   two arguments after [reduce_to_quantified_ref]) aborts.
// - [Dumpglob.Inductive] is [@interp.RefInductive].

///|
fn chint_project_hint(
  poly~ : @engine.PolyFlags,
  pri : Int32?,
  l2r : Bool,
  r : @library.Qualid,
) -> (@pretyping.HintInfo, Bool, @kernel.GlobRef) raise {
  let gr = @interp.global_with_alias(r)
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, c) = sigma.fresh_global(env, gr)
  let t = @pretyping.get_type_of(env, sigma, c)
  let t = @pretyping.reduce_to_quantified_ref(
    env,
    sigma,
    @library.lib_ref("core.iff.type"),
    t,
  )
  let (sign, ccl) = @engine.decompose_prod_decls_e(sigma, t)
  let (a, b) = match @engine.decompose_app_e(sigma, ccl).1 {
    [a, b] => (a, b)
    _ => abort("ComHints.project_hint: not an iff")
  }
  let p = if l2r {
    @library.lib_ref("core.iff.proj1")
  } else {
    @library.lib_ref("core.iff.proj2")
  }
  let (sigma, p) = sigma.fresh_global(env, p)
  let c = @pretyping.whd_beta(env, sigma, @kernel.mk_app(c, sign.instance(0)))
  let c = @kernel.it_mk_lambda_or_letin(
    @kernel.mk_app(p, [
      @engine.mk_arrow(a, Relevant, @kernel.lift(1, b)),
      @engine.mk_arrow(b, Relevant, @kernel.lift(1, a)),
      c,
    ]),
    sign,
  )
  let name = @engine.add_suffix(
    @library.Nametab::basename_of_global(gr),
    "_proj_" + (if l2r { "l2r" } else { "r2l" }),
  )
  let ctx = sigma.univ_entry(poly~)
  let c = @engine.to_constr(sigma, c)
  let cb = DefinitionEntry(definition_entry(univs=ctx, opaque_=false, c))
  let c = declare_constant(
    local_=ImportDefaultBehavior,
    name~,
    kind=IsDefinition(Definition),
    cb,
  )
  let info : @pretyping.HintInfo = { hint_priority: pri, hint_pattern: None, }
  (info, true, ConstRef(c))
}

///|
/// Slightly more lenient global hint syntax for backwards compatibility
fn chint_rectify_hint_constr(h : ReferenceOrConstr) -> @library.Qualid? {
  match h {
    HintsReference(qid) => Some(qid)
    HintsConstr(c) =>
      match c.v {
        CAppExpl((qid, None), Empty) => Some(qid)
        _ => None
      }
  }
}

///|
fn chint_fref(r : @library.Qualid) -> @kernel.GlobRef raise {
  let gr = @interp.global_with_alias(r)
  @interp.add_glob(loc?=r.loc, gr)
  gr
}

///|
fn chint_fr(r : @library.Qualid) -> @pretyping.EvaluableRef raise {
  @pretyping.evaluable_of_global_reference(loc?=r.loc, chint_fref(r))
}

///|
fn chint_fi(c : ReferenceOrConstr) -> @kernel.GlobRef raise {
  match chint_rectify_hint_constr(c) {
    Some(c) => @interp.global_with_alias(c)
    None =>
      @lib.user_err(
        @lib.strbrk(
          "Declaring arbitrary terms as hints is forbidden. You must declare a toplevel constant instead.",
        ),
      )
  }
}

///|
/// [interp_hints ~poly h]: the hint entry described by the [Hint] command
/// [h].
pub fn interp_hints(
  poly~ : @engine.PolyFlags,
  h : HintsExpr,
) -> @tactics.HintsEntry raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let fp = c => @interp.interp_constr_pattern(env, sigma, c)
  let fres = (x : (HintInfoExpr, Bool, ReferenceOrConstr)) => {
    let (info, b, r) = x
    let gr = chint_fi(r)
    let info : @pretyping.HintInfo = {
      hint_priority: info.hint_priority,
      hint_pattern: match info.hint_pattern {
        None => None
        Some(p) => Some(fp(p))
      },
    }
    (info, b, gr)
  }
  let ft = (t : @tactics.HintsTransparencyTarget[@library.Qualid]) => {
    let r : @tactics.HintsTransparencyTarget[@pretyping.EvaluableRef] = match
      t {
      HintsVariables => HintsVariables
      HintsConstants => HintsConstants
      HintsProjections => HintsProjections
      HintsReferences(lhints) => HintsReferences(lhints.map(chint_fr))
    }
    r
  }
  match h {
    HintsResolve(lhints) => HintsResolveEntry(lhints.map(fres))
    HintsResolveIFF(l2r, lc, n) =>
      HintsResolveEntry(lc.map(r => chint_project_hint(poly~, n, l2r, r)))
    HintsImmediate(lhints) => HintsImmediateEntry(lhints.map(chint_fi))
    HintsUnfold(lhints) => HintsUnfoldEntry(lhints.map(chint_fr))
    HintsTransparency(t, b) => HintsTransparencyEntry(ft(t), b)
    HintsMode(r, l) => HintsModeEntry(chint_fref(r), l)
    HintsConstructors(lqid) => {
      let constr_hints_of_ind = (qid : @library.Qualid) => {
        let ind = @interp.global_inductive_with_alias(qid)
        @interp.dump_reference(
          loc?=qid.loc,
          @library.string_of_qualid(qid),
          RefInductive,
        )
        let n = @pretyping.nconstructors(env, ind)
        let l : Array[(@pretyping.HintInfo, Bool, @kernel.GlobRef)] = []
        for i in 0..<n {
          let c : @kernel.Constructor = { ind, idx: i + 1, }
          let gr : @kernel.GlobRef = ConstructRef(c)
          l.push((@tactics.empty_hint_info(), true, gr))
        }
        @list.List(l)
      }
      HintsResolveEntry(lqid.map(constr_hints_of_ind).flatten())
    }
    HintsExtern(pri, patcom, tacexp) => {
      let pat = match patcom {
        None => None
        Some(p) => Some(@interp.interp_constr_pattern(env, sigma, p))
      }
      let ltacvars = match pat {
        None => @sorted_set.SortedSet::empty()
        Some((l, _)) => l
      }
      let tacexp = @tactics.Gentactic::intern(env, ltacvars~, tacexp)
      HintsExternEntry({ hint_priority: Some(pri), hint_pattern: pat, }, tacexp)
    }
  }
}
