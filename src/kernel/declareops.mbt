// Port of kernel/declareops.ml: operations on the types of declarations.mbt.
//
// [safe_flags] lives in declarations.mbt; the substitution functions are in
// declareops_subst.mbt.

///|
/// Declareops.universes_context
pub fn universes_context(u : Universes) -> AbstractContext {
  match u {
    Monomorphic => empty_abstract_context
    Polymorphic(ctx) => ctx
  }
}

// ---------------------------------------------------------------------------
// Constants

///|
/// Declareops.constant_is_polymorphic
pub fn constant_is_polymorphic(cb : ConstantBody) -> Bool {
  match cb.const_universes {
    Monomorphic => false
    Polymorphic(_) => true
  }
}

///|
/// Declareops.constant_of_decl: the constant of user name [knu] declared by
/// [cb] (its canonical name is the [const_aliasing] of [cb], if any).
pub fn constant_of_decl(knu : KerName, cb : ConstantBody) -> Constant {
  match cb.const_aliasing {
    None => KerPair::make1(knu)
    Some(knc) => KerPair::make(knu, knc)
  }
}

///|
/// Declareops.mind_of_decl
pub fn mind_of_decl(knu : KerName, mib : MutualInductiveBody) -> MutInd {
  match mib.mind_aliasing {
    None => KerPair::make1(knu)
    Some(knc) => KerPair::make(knu, knc)
  }
}

///|
/// Declareops.constant_has_body
pub fn constant_has_body(cb : ConstantBody) -> Bool {
  match cb.const_body {
    Undef(_) | Primitive(_) | Symbol(_) => false
    Def(_) | OpaqueDef(_) => true
  }
}

///|
/// Declareops.constant_polymorphic_context
pub fn constant_polymorphic_context(cb : ConstantBody) -> AbstractContext {
  universes_context(cb.const_universes)
}

///|
/// Declareops.is_opaque
pub fn is_opaque(cb : ConstantBody) -> Bool {
  match cb.const_body {
    OpaqueDef(_) => true
    Undef(_) | Def(_) | Primitive(_) | Symbol(_) => false
  }
}

// ---------------------------------------------------------------------------
// Recursive arguments

///|
/// Declareops.compare_recarg_type: RecArgInd < RecArgPrim.
pub fn compare_recarg_type(t1 : RecargType, t2 : RecargType) -> Int32 {
  match (t1, t2) {
    (RecArgInd(ind1), RecArgInd(ind2)) => Compare::compare(ind1, ind2)
    (RecArgInd(_), RecArgPrim(_)) => -1
    (RecArgPrim(c1), RecArgPrim(c2)) => KerPair::raw_compare(c1, c2)
    (RecArgPrim(_), RecArgInd(_)) => 1
  }
}

///|
/// [compare_recarg_type] (kernel/declareops.ml:173).
pub impl Compare for RecargType with fn compare(t1, t2) {
  compare_recarg_type(t1, t2)
}

///|
/// [compare_recarg] (kernel/declareops.ml:179).
pub impl Compare for Recarg with fn compare(r1, r2) {
  compare_recarg(r1, r2)
}

///|
/// Declareops.compare_recarg: Norec < Mrec.
pub fn compare_recarg(r1 : Recarg, r2 : Recarg) -> Int32 {
  match (r1, r2) {
    (Norec, Norec) => 0
    (Norec, Mrec(_)) => -1
    (Mrec(t1), Mrec(t2)) => compare_recarg_type(t1, t2)
    (Mrec(_), Norec) => 1
  }
}

///|
/// Declareops.eq_recarg
pub fn eq_recarg(r1 : Recarg, r2 : Recarg) -> Bool {
  compare_recarg(r1, r2) == 0
}

///|
/// Declareops.pr_recarg_type (as a string)
pub fn recarg_type_to_string(t : RecargType) -> String {
  match t {
    RecArgInd(ind) =>
      "Mrec[" + ind.mind.to_string() + ", " + ind.idx.to_string() + "]"
    RecArgPrim(c) => "Prim[" + c.to_string() + "]"
  }
}

///|
/// Declareops.pr_recarg (as a string)
pub fn recarg_to_string(r : Recarg) -> String {
  match r {
    Norec => "Norec"
    Mrec(t) => recarg_type_to_string(t)
  }
}

///|
/// Declareops.mk_norec
pub fn mk_norec() -> WfPaths {
  Rtree::mk_node(Norec, [])
}

///|
/// Declareops.mk_paths
pub fn mk_paths(r : Recarg, recargs : Array[Array[WfPaths]]) -> WfPaths {
  Rtree::mk_node(r, recargs)
}

///|
/// Declareops.dest_recarg
pub fn dest_recarg(p : WfPaths) -> Recarg raise RtreeError {
  p.dest_head()
}

///|
/// Declareops.dest_subterms: the trees of each argument of each constructor
/// of an inductive object of tree [p]. Must not be called on Norec.
pub fn dest_subterms(p : WfPaths) -> Array[Array[WfPaths]] raise RtreeError {
  let (ra, cstrs) = p.dest_node()
  guard !(ra is Norec) else { abort("dest_subterms: Norec") }
  cstrs
}

// ---------------------------------------------------------------------------
// Inductives

///|
/// Declareops.mind_ntypes
pub fn mind_ntypes(mib : MutualInductiveBody) -> Int32 {
  mib.mind_packets.length()
}

///|
/// Declareops.inductive_polymorphic_context
pub fn inductive_polymorphic_context(
  mib : MutualInductiveBody,
) -> AbstractContext {
  universes_context(mib.mind_universes)
}

///|
/// Declareops.inductive_is_polymorphic
pub fn inductive_is_polymorphic(mib : MutualInductiveBody) -> Bool {
  match mib.mind_universes {
    Monomorphic => false
    Polymorphic(_) => true
  }
}

///|
/// Declareops.inductive_is_cumulative
pub fn inductive_is_cumulative(mib : MutualInductiveBody) -> Bool {
  mib.mind_variance is Some(_)
}

///|
/// Declareops.inductive_make_projection: the projection [proj_arg] of the
/// primitive record [ind], with its relevance. Anomaly if [ind] is not a
/// primitive record or [proj_arg] is out of range.
pub fn inductive_make_projection(
  ind : Inductive,
  mib : MutualInductiveBody,
  proj_arg~ : Int32,
) -> (ProjRepr, Relevance) {
  match mib.mind_packets[ind.idx].mind_record {
    NotRecord | FakeRecord =>
      abort("inductive_make_projection: not a primitive record.")
    PrimRecord(projections~, relevances~, ..) => {
      if proj_arg < 0 || projections.length() <= proj_arg {
        abort("inductive_make_projection: invalid proj_arg.")
      }
      ({ ind, npars: mib.mind_nparams, arg: proj_arg, }, relevances[proj_arg])
    }
  }
}

///|
/// Declareops.inductive_make_projections: all projections of the primitive
/// record [ind] with their relevances; None if not a primitive record.
pub fn inductive_make_projections(
  ind : Inductive,
  mib : MutualInductiveBody,
) -> Array[(ProjRepr, Relevance)]? {
  match mib.mind_packets[ind.idx].mind_record {
    NotRecord | FakeRecord => None
    PrimRecord(relevances~, ..) =>
      Some(
        relevances.mapi((proj_arg, r) => {
          ({ ind, npars: mib.mind_nparams, arg: proj_arg, }, r)
        }),
      )
  }
}

///|
/// Declareops.has_valid_relevance: after instantiating with [u], whether
/// the record's fields make eta valid for its relevance.
pub fn has_valid_relevance(
  u : Instance,
  ind_relevance : Relevance,
  flds : Array[Relevance],
) -> Bool {
  let ind_relevance = subst_instance_relevance(u, ind_relevance)
  let flds = flds.map(r => subst_instance_relevance(u, r))
  match ind_relevance {
    Irrelevant => true
    Relevant => flds.iter().any(r => r.is_relevant())
    RelevanceVar(qv) =>
      flds
      .iter()
      .all(r => {
        match r {
          Relevant => true
          Irrelevant => false
          RelevanceVar(qv_) => qv == qv_
        }
      })
  }
}

///|
/// Declareops.is_record_with_eta: NoEta never, AlwaysEta always, and
/// MaybeEta (postponed eta) depending on the relevance of the fields
/// instantiated at [u].
pub fn is_record_with_eta(specif : MindSpecif, u : Instance) -> Bool {
  let (_, mip) = specif
  match mip.mind_record {
    NotRecord | FakeRecord => false
    PrimRecord(has_eta~, relevances~, ..) =>
      match has_eta {
        NoEta => false
        MaybeEta => has_valid_relevance(u, mip.mind_relevance, relevances)
        AlwaysEta => true
      }
  }
}

// ---------------------------------------------------------------------------
// Hash-consing

///|
/// Declareops.hcons_template_universe
fn hcons_template_universe(ar : TemplateUniverses) -> TemplateUniverses {
  let args = @clib.CArray::smart_map(
    (o : Sort?) => {
      match o {
        None => o
        Some(s) => {
          let s2 = s.hcons().1
          if physical_equal(s, s2) {
            o
          } else {
            Some(s2)
          }
        }
      }
    },
    ar.template_param_arguments,
  )
  {
    template_param_arguments: args,
    template_concl: ar.template_concl.hcons().1,
    template_context: ar.template_context.hcons().1,
    template_defaults: ar.template_defaults.hcons().1,
  }
}

///|
/// [List.Smart.map] on rel contexts.
fn rel_context_smart_map(
  f : (RelDecl) -> RelDecl,
  ctx : RelContext,
) -> RelContext {
  let decls = ctx.decls.to_array()
  let decls2 = @clib.CArray::smart_map(f, decls)
  if physical_equal(decls, decls2) {
    ctx
  } else {
    { decls: @list.List(decls2), }
  }
}

///|
fn hcons_annot_name(na : BinderAnnot) -> BinderAnnot {
  let n = na.name.hcons().1
  if physical_equal(n, na.name) {
    na
  } else {
    { name: n, relevance: na.relevance, }
  }
}

///|
/// Declareops.hcons_rel_decl: hash-conses the name, the value and the type.
fn hcons_rel_decl(d : RelDecl) -> RelDecl {
  match d {
    LocalAssum(na, t) => {
      let na2 = hcons_annot_name(na)
      let t2 = t.hcons()
      if physical_equal(na, na2) && physical_equal(t, t2) {
        d
      } else {
        LocalAssum(na2, t2)
      }
    }
    LocalDef(na, b, t) => {
      let na2 = hcons_annot_name(na)
      let b2 = b.hcons()
      let t2 = t.hcons()
      if physical_equal(na, na2) &&
        physical_equal(b, b2) &&
        physical_equal(t, t2) {
        d
      } else {
        LocalDef(na2, b2, t2)
      }
    }
  }
}

///|
/// Declareops.hcons_rel_context
pub fn hcons_rel_context(l : RelContext) -> RelContext {
  rel_context_smart_map(hcons_rel_decl, l)
}

///|
/// Declareops.hcons_const_def: [hbody] hash-conses the body of a
/// definition (default: [Constr::hcons]). Opaque bodies are hash-consed when
/// they are filled.
fn hcons_const_def(hbody : (Constr) -> Constr, d : ConstantDef) -> ConstantDef {
  match d {
    Undef(_) | Primitive(_) | Symbol(_) => d
    Def(c) => Def(hbody(c))
    // hashconsed when turned indirect
    OpaqueDef(_) => d
  }
}

///|
/// Declareops.hcons_universes
fn hcons_universes(cbu : Universes) -> Universes {
  match cbu {
    Monomorphic => Monomorphic
    Polymorphic(ctx) => Polymorphic(ctx.hcons().1)
  }
}

///|
/// Declareops.hcons_const_body: hash-conses the body, the type and the
/// universes of a constant (this hash-consing is quite partial: only
/// internal fields are shared, not the record itself).
pub fn hcons_const_body(
  cb : ConstantBody,
  hbody~ : (Constr) -> Constr = Constr::hcons,
) -> ConstantBody {
  {
    ..cb,
    const_body: hcons_const_def(hbody, cb.const_body),
    const_type: cb.const_type.hcons(),
    const_universes: hcons_universes(cb.const_universes),
  }
}

///|
/// Declareops.hcons_mind_packet
fn hcons_mind_packet(oib : OneInductiveBody) -> OneInductiveBody {
  let user = @clib.CArray::smart_map(Constr::hcons, oib.mind_user_lc)
  let nf = @clib.CArray::smart_map(
    (p : (RelContext, Constr)) => {
      let (ctx, c) = p
      (rel_context_smart_map(d => d.map(Constr::hcons), ctx), c.hcons())
    },
    oib.mind_nf_lc,
  )
  {
    ..oib,
    mind_typename: id_hcons(oib.mind_typename).1,
    mind_arity_ctxt: hcons_rel_context(oib.mind_arity_ctxt),
    mind_user_arity: oib.mind_user_arity.hcons(),
    mind_sort: oib.mind_sort.hcons().1,
    mind_consnames: @clib.CArray::smart_map(
      id => id_hcons(id).1,
      oib.mind_consnames,
    ),
    mind_user_lc: user,
    mind_nf_lc: nf,
  }
}

///|
/// Declareops.hcons_mind (just as for constants, this hash-consing is
/// quite partial).
pub fn hcons_mind(mib : MutualInductiveBody) -> MutualInductiveBody {
  {
    ..mib,
    mind_packets: @clib.CArray::smart_map(hcons_mind_packet, mib.mind_packets),
    mind_params_ctxt: hcons_rel_context(mib.mind_params_ctxt),
    mind_template: match mib.mind_template {
      None => None
      Some(t) => Some(hcons_template_universe(t))
    },
    mind_universes: hcons_universes(mib.mind_universes),
  }
}
