// Port of the substitution functions of kernel/declareops.ml (those that
// depend on Mod_subst), kept apart from declareops.mbt.
//
// Simplifications with respect to the OCaml code:
// * [subst_rel_context] and [subst_rel_declaration] already exist in the
//   package with another meaning (Vars), so the Declareops versions are named
//   [declareops_subst_rel_context] / [declareops_subst_rel_declaration].
// * Opaque proofs: as upstream ([Opaqueproof.subst_opaque]), the
//   substitution is pushed on the list of pending substitutions of the proof
//   ([OpaqueRepr]), applied when the body is forced.
// * There is no VM code ([const_body_code], [mind_reloc_tbl]) to substitute:
//   it is compiled on demand (PORTING.md, Virtual machine).
// * Aliases ([const_aliasing], [mind_aliasing]) are canonical kernel names;
//   substituting them is [subst_constant]/[subst_mind] (see mod_subst.mbt).
// * [mind_recargs] (absent from recent OCaml versions, which only keep the
//   automaton) is substituted with [subst_wf_paths].
// * Physical-equality sharing is kept as in OCaml (unchanged parts are
//   returned as is), see [list_smart_map].

///|
/// Declareops.subst_rel_declaration
pub fn declareops_subst_rel_declaration(
  subst : Substitution,
  d : RelDecl,
) -> RelDecl {
  d.map(c => subst_mps(subst, c))
}

///|
/// Declareops.subst_rel_context
pub fn declareops_subst_rel_context(
  subst : Substitution,
  ctx : RelContext,
) -> RelContext {
  let decls = list_smart_map(
    d => declareops_subst_rel_declaration(subst, d),
    ctx.decls,
  )
  if physical_equal(decls, ctx.decls) {
    ctx
  } else {
    { decls, }
  }
}

///|
/// List.Smart.map: returns [l] itself when [f] returns all its elements
/// unchanged (physically).
fn[A] list_smart_map(f : (A) -> A, l : @list.List[A]) -> @list.List[A] {
  let a = l.to_array()
  let a2 = @clib.CArray::smart_map(f, a)
  if physical_equal(a, a2) {
    l
  } else {
    @list.List(a2)
  }
}

///|
/// Declareops.subst_named_declaration
pub fn subst_named_declaration(
  subst : Substitution,
  d : NamedDecl,
) -> NamedDecl {
  d.map(c => subst_mps(subst, c))
}

///|
/// Declareops.subst_named_context
pub fn subst_named_context(
  subst : Substitution,
  ctx : NamedContext,
) -> NamedContext {
  list_smart_map(d => subst_named_declaration(subst, d), ctx)
}

// ---------------------------------------------------------------------------
// Constants

///|
/// Declareops.subst_const_aliasing
fn subst_const_aliasing(subst : Substitution, a : KerName) -> KerName {
  subst_constant(subst, KerPair::make1(a)).canonical
}

///|
/// Declareops.subst_const_type
pub fn subst_const_type(subst : Substitution, arity : Constr) -> Constr {
  if is_empty_subst(subst) {
    arity
  } else {
    subst_mps(subst, arity)
  }
}

///|
/// Opaqueproof.subst_opaque: the substitution is delayed (see header),
/// also on a proof of the current library that is not computed yet: its
/// body is written into [o] by [fill_opaque], and read through the
/// [Delayed] view.
pub fn subst_opaque(subst : Substitution, o : OpaqueProof) -> OpaqueProof {
  match o.repr {
    Here(_, _) =>
      {
        repr: Delayed(@list.List([subst]), o),
        private_univs: o.private_univs,
        handle: o.handle,
      }
    Delayed(substs, base) =>
      {
        repr: Delayed(substs.prepend(subst), base),
        private_univs: o.private_univs,
        handle: o.handle,
      }
    Indirect(substs) =>
      {
        repr: Indirect(substs.prepend(subst)),
        private_univs: o.private_univs,
        handle: o.handle,
      }
  }
}

///|
/// Declareops.subst_const_def
pub fn subst_const_def(subst : Substitution, def : ConstantDef) -> ConstantDef {
  match def {
    Undef(_) | Primitive(_) | Symbol(_) => def
    Def(c) => Def(subst_mps(subst, c))
    OpaqueDef(o) => OpaqueDef(subst_opaque(subst, o))
  }
}

///|
/// Declareops.subst_const_body (outside sections only).
pub fn subst_const_body(
  subst : Substitution,
  cb : ConstantBody,
) -> ConstantBody {
  guard cb.const_hyps.is_empty() && cb.const_univ_hyps.is_empty() else {
    abort("subst_const_body: constant inside a section")
  }
  if is_empty_subst(subst) {
    return cb
  }
  let aliasing = match cb.const_aliasing {
    None => cb.const_aliasing
    Some(a) => {
      let a2 = subst_const_aliasing(subst, a)
      if physical_equal(a, a2) {
        cb.const_aliasing
      } else {
        Some(a2)
      }
    }
  }
  let body = subst_const_def(subst, cb.const_body)
  let type_ = subst_const_type(subst, cb.const_type)
  if physical_equal(aliasing, cb.const_aliasing) &&
    physical_equal(body, cb.const_body) &&
    physical_equal(type_, cb.const_type) {
    cb
  } else {
    {
      ..cb,
      const_hyps: @list.List([]),
      const_univ_hyps: empty_instance,
      const_aliasing: aliasing,
      const_body: body,
      const_type: type_,
    }
  }
}

// ---------------------------------------------------------------------------
// Recursive arguments

///|
/// Declareops.subst_recarg_type
pub fn subst_recarg_type(subst : Substitution, ty : RecargType) -> RecargType {
  match ty {
    RecArgInd(ind) => {
      let ind2 = subst_ind(subst, ind)
      if physical_equal(ind2, ind) {
        ty
      } else {
        RecArgInd(ind2)
      }
    }
    RecArgPrim(c) => {
      let (c2, _) = subst_con(subst, c)
      if physical_equal(c2, c) {
        ty
      } else {
        RecArgPrim(c2)
      }
    }
  }
}

///|
/// Declareops.subst_recarg
pub fn subst_recarg(subst : Substitution, r : Recarg) -> Recarg {
  match r {
    Norec => r
    Mrec(ty) => {
      let ty2 = subst_recarg_type(subst, ty)
      if physical_equal(ty, ty2) {
        r
      } else {
        Mrec(ty2)
      }
    }
  }
}

///|
/// Declareops.subst_wf_paths
pub fn subst_wf_paths(subst : Substitution, p : WfPaths) -> WfPaths {
  p.map(r => subst_recarg(subst, r))
}

///|
/// Declareops.subst_automaton
pub fn subst_automaton(
  subst : Substitution,
  a : Automaton[Recarg],
) -> Automaton[Recarg] {
  a.map(r => subst_recarg(subst, r))
}

// ---------------------------------------------------------------------------
// Inductives

///|
/// Declareops.subst_mind_aliasing
fn subst_mind_aliasing(subst : Substitution, a : KerName) -> KerName {
  subst_mind(subst, KerPair::make1(a)).canonical
}

///|
/// Declareops.subst_mind_record
pub fn subst_mind_record(subst : Substitution, r : RecordInfo) -> RecordInfo {
  match r {
    NotRecord | FakeRecord => r
    PrimRecord(id~, projections~, relevances~, tys~, has_eta~) => {
      let tys2 = smart_map_array(c => subst_mps(subst, c), tys)
      if physical_equal(tys, tys2) {
        r
      } else {
        PrimRecord(id~, projections~, relevances~, tys=tys2, has_eta~)
      }
    }
  }
}

///|
/// Declareops.subst_mind_packet
pub fn subst_mind_packet(
  subst : Substitution,
  mbp : OneInductiveBody,
) -> OneInductiveBody {
  let s = (c : Constr) => subst_mps(subst, c)
  {
    ..mbp,
    mind_nf_lc: mbp.mind_nf_lc.map(p => {
      (declareops_subst_rel_context(subst, p.0), s(p.1))
    }),
    mind_arity_ctxt: declareops_subst_rel_context(subst, mbp.mind_arity_ctxt),
    mind_user_arity: s(mbp.mind_user_arity),
    mind_record: subst_mind_record(subst, mbp.mind_record),
    mind_user_lc: mbp.mind_user_lc.map(s),
    mind_recargs: subst_wf_paths(subst, mbp.mind_recargs),
    mind_automaton: subst_automaton(subst, mbp.mind_automaton),
  }
}

///|
/// Declareops.subst_mind_body (outside sections only).
pub fn subst_mind_body(
  subst : Substitution,
  mib : MutualInductiveBody,
) -> MutualInductiveBody {
  guard mib.mind_hyps.is_empty() && mib.mind_univ_hyps.is_empty() else {
    abort("subst_mind_body: inductive inside a section")
  }
  {
    ..mib,
    mind_hyps: @list.List([]),
    mind_univ_hyps: empty_instance,
    mind_aliasing: mib.mind_aliasing.map(a => subst_mind_aliasing(subst, a)),
    mind_params_ctxt: declareops_subst_rel_context(subst, mib.mind_params_ctxt),
    mind_packets: mib.mind_packets.map(p => subst_mind_packet(subst, p)),
  }
}

// ---------------------------------------------------------------------------
// Rewrite rules

///|
/// Declareops.subst_machine_pattern (on [(head, eliminations)]).
pub fn subst_machine_pattern(
  subst : Substitution,
  p : HeadElimination,
) -> HeadElimination {
  smp_on_pat(subst, p)
}

///|
fn smp_on_head(subst : Substitution, p : HeadPattern) -> HeadPattern {
  match p {
    PHSymbol(cst, mask) => {
      let cst2 = subst_constant(subst, cst)
      if physical_equal(cst2, cst) {
        p
      } else {
        PHSymbol(cst2, mask)
      }
    }
    PHInd(ind, mask) => {
      let ind2 = subst_ind(subst, ind)
      if physical_equal(ind2, ind) {
        p
      } else {
        PHInd(ind2, mask)
      }
    }
    PHConstr(cstr, mask) => {
      let cstr2 = subst_constructor(subst, cstr)
      if cstr2 == cstr {
        p
      } else {
        PHConstr(cstr2, mask)
      }
    }
    PHLambda(tys, bod) =>
      PHLambda(tys.map(a => smp_on_arg_pat(subst, a)), smp_on_pat(subst, bod))
    PHProd(doms, codom) =>
      PHProd(
        doms.map(a => smp_on_arg_pat(subst, a)),
        smp_on_arg_pat(subst, codom),
      )
    PHRel(_) | PHSort(_) | PHInt(_) | PHFloat(_) | PHString(_) => p
  }
}

///|
fn smp_on_elim(
  subst : Substitution,
  e : PatternElimination,
) -> PatternElimination {
  match e {
    PEApp(args) => PEApp(args.map(a => smp_on_arg_pat(subst, a)))
    PECase(ind, r, brs) =>
      PECase(
        subst_ind(subst, ind),
        smp_on_arg_pat(subst, r),
        brs.map(a => smp_on_arg_pat(subst, a)),
      )
    PEProj(pr) => PEProj(subst_proj_repr(subst, pr))
  }
}

///|
fn smp_on_pat(subst : Substitution, p : HeadElimination) -> HeadElimination {
  {
    head: smp_on_head(subst, p.head),
    elims: p.elims.map(e => smp_on_elim(subst, e)),
  }
}

///|
fn smp_on_arg_pat(
  subst : Substitution,
  ap : PatternArgument,
) -> PatternArgument {
  match ap {
    ERigid(p) => ERigid(smp_on_pat(subst, p))
    EHole(_) | EHoleIgnored => ap
  }
}

///|
/// Declareops.subst_rewrite_rules
pub fn subst_rewrite_rules(
  subst : Substitution,
  rules : RewriteRulesBody,
) -> RewriteRulesBody {
  let body = rules.rewrules_rules.map(orig => {
    let (cst, rule) = orig
    let (u, e) = rule.lhs_pat
    let lhs_pat2 = subst_machine_pattern(subst, {
      head: PHSymbol(cst, u),
      elims: e,
    })
    let (cst2, u2, e2) = match lhs_pat2 {
      { head: PHSymbol(cst2, u2), elims: e2, } => (cst2, u2, e2)
      _ => abort("subst_rewrite_rules")
    }
    let (ctx, test_lhs, test_rhs) = rule.test_
    (
      cst2,
      {
        ..rule,
        lhs_pat: (u2, e2),
        rhs: subst_mps(subst, rule.rhs),
        test_: (
          subst_named_context(subst, ctx),
          subst_mps(subst, test_lhs),
          subst_mps(subst, test_rhs),
        ),
      },
    )
  })
  { rewrules_rules: body, }
}
