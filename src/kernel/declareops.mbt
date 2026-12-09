// Port of kernel/declareops.ml: operations on the types of declarations.mbt.
//
// [safe_flags] lives in declarations.mbt. Hash-consing and substitution
// (Mod_subst) functions are not ported.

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
    (RecArgPrim(c1), RecArgPrim(c2)) => Compare::compare(c1, c2)
    (RecArgPrim(_), RecArgInd(_)) => 1
  }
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
