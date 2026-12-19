// Port of checker/checkInductive.ml: re-check a mutual inductive body by
// rebuilding its entry, running the kernel's [Indtypes.check_inductive] on
// it and comparing the result with the declaration of the library.
//
// Deviations:
// - [InductiveMismatch] is a suberror.
// - [mind_reloc_tbl] is not a field (the VM computes it from the other
//   fields, PORTING.md, Virtual machine), so it is not compared; every other field is.
// - [assert] failures (shape of the record information, template
//   parameters) abort, as uncaught [Assert_failure]s would end upstream's
//   checker; [mind_recargs] (not compared upstream either: the automaton
//   is) is left aside.
// - Terms and contexts are compared with the kernel's equality
//   ([Constr.equal], which ignores binder names and case annotations and
//   compares floats bitwise, and [Context.Rel.equal Sorts.relevance_equal
//   Constr.equal]), not with the derived structural [==].

///|
/// [ind_retroknowledge]
pub type IndRetroknowledge = (Int32, @kernel.PrimInd)?

///|
/// [exception InductiveMismatch of MutInd.t * string]
pub(all) suberror InductiveMismatch {
  InductiveMismatch(@kernel.KerPair, String)
}

///|
/// [check mind field b]
fn chk_check(mind : @kernel.KerPair, field : String, b : Bool) -> Unit raise {
  if !b {
    raise InductiveMismatch(mind, field)
  }
}

///|
/// [template_univ_entry]
fn chk_template_univ_entry(
  t : @kernel.TemplateUniverses,
) -> @kernel.InductiveUniversesEntry {
  Template_ind_entry(uctx=t.template_context, default_univs=t.template_defaults)
}

///|
/// [to_entry mind mb]
fn chk_to_entry(
  mind : @kernel.KerPair,
  mb : @kernel.MutualInductiveBody,
) -> @kernel.MutualInductiveEntry raise {
  let nparams = mb.mind_params_ctxt.length() // include letins
  // NB declarations support blocks with some records and some non-records,
  // but not yet entries
  // ([Array.for_all] holds on no packets; [mind_packets.(0)] then raises)
  for p in mb.mind_packets {
    let same = match (mb.mind_packets[0].mind_record, p.mind_record) {
      (NotRecord, NotRecord) | (FakeRecord, FakeRecord) => true
      (PrimRecord(..), PrimRecord(..)) => true
      _ => false
    }
    guard same else { abort("CheckInductive.to_entry: assert failure") }
  }
  guard mb.mind_packets.length() > 0 else {
    raise @clib.InvalidArgument("index out of bounds")
  }
  let first = mb.mind_packets[0].mind_record
  let mind_entry_record : Array[String]?? = match first {
    NotRecord => None
    FakeRecord => Some(None)
    PrimRecord(..) =>
      Some(
        Some(
          mb.mind_packets.map(p => {
            match p.mind_record {
              PrimRecord(id~, ..) => id
              _ => abort("CheckInductive.to_entry: assert false")
            }
          }),
        ),
      )
  }
  let template = mb.mind_template.map(chk_template_univ_entry)
  let mind_entry_universes : @kernel.InductiveUniversesEntry = match
    mb.mind_universes {
    Monomorphic =>
      match template {
        None => Monomorphic_ind_entry
        Some(template) => template
      }
    Polymorphic(auctx) => Polymorphic_ind_entry(auctx)
  }
  let ntyps = mb.mind_packets.length()
  let mind_entry_params = match mb.mind_template {
    None => mb.mind_params_ctxt
    Some(template) => {
      // [fix_params [] (List.rev params) template.template_param_arguments]
      let params = mb.mind_params_ctxt.oldest_first()
      let targs = template.template_param_arguments
      let mut acc = @kernel.RelContext::of_oldest_first([])
      let mut j = 0
      for d in params {
        match d {
          LocalDef(_, _, _) => acc = acc.push(d)
          LocalAssum(na, t) => {
            guard j < targs.length() else {
              abort("CheckInductive.to_entry: assert false")
            }
            match targs[j] {
              None => acc = acc.push(d)
              Some(s) => {
                let ctx = match @kernel.dest_arity(t) {
                  Some((ctx, _)) => ctx
                  None => abort("Term.destArity: not an arity")
                }
                acc = acc.push(LocalAssum(na, @kernel.mk_arity(ctx, s)))
              }
            }
            j += 1
          }
        }
      }
      guard j == targs.length() else {
        abort("CheckInductive.to_entry: assert false")
      }
      acc
    }
  }
  let mind_entry_inds = mb.mind_packets.map(ind => {
    let mind_entry_arity = match mb.mind_template {
      None => {
        // we will check that the produced user_arity is equal to the input
        let (_, arity) = @kernel.decompose_prod_n_decls(
          nparams,
          ind.mind_user_arity,
        )
        arity
      }
      Some(template) => {
        let ctx = ind.mind_arity_ctxt
        // [List.firstn] fails on a negative count
        let n = ctx.length() - nparams
        if n < 0 {
          raise Failure("firstn")
        }
        let ctx = ctx.firstn(n)
        @kernel.mk_arity(ctx, template.template_concl)
      }
    }
    @kernel.OneInductiveEntry::{
      mind_entry_typename: ind.mind_typename,
      mind_entry_arity,
      mind_entry_consnames: ind.mind_consnames,
      mind_entry_lc: ind.mind_user_lc.map(c => {
        let c = @kernel.abstract_constructor_type_relatively_to_inductive_types_context(
          ntyps, mind, c,
        )
        // we will check that the produced user_lc is equal to the input
        let (_, c) = @kernel.decompose_prod_n_decls(nparams, c)
        c
      }),
    }
  })
  let mind_entry_variance = mb.mind_variance.map(a => a.map(v => Some(v)))
  {
    mind_entry_record,
    mind_entry_finite: mb.mind_finite,
    mind_entry_params,
    mind_entry_inds,
    mind_entry_universes,
    mind_entry_variance,
    mind_entry_private: mb.mind_private,
  }
}

///|
/// [check_abstract_uctx a b]
fn chk_check_abstract_uctx(
  a : @kernel.AbstractContext,
  b : @kernel.AbstractContext,
) -> Bool {
  a.size() == b.size() && a.repr().constraints == b.repr().constraints
}

///|
/// [check_template ar1 ar2]
fn chk_check_template(
  ar1 : @kernel.TemplateUniverses?,
  ar2 : @kernel.TemplateUniverses?,
) -> Bool {
  match (ar1, ar2) {
    (None, None) => true
    (Some(ar), Some(t)) =>
      ar.template_param_arguments == t.template_param_arguments &&
      chk_check_abstract_uctx(t.template_context, ar.template_context) &&
      ar.template_concl == t.template_concl &&
      ar.template_defaults == t.template_defaults
    _ => false
  }
}

///|
/// [check_squashed orig generated]: if the generated inductive is squashed
/// the original one must be squashed.
fn chk_check_squashed(
  orig : @kernel.SquashInfo?,
  generated : @kernel.SquashInfo?,
) -> Bool {
  match (orig, generated) {
    (None, None) => true
    // the inductive is from functor instantiation which removed the need
    // for squash
    (Some(_), None) => true
    // missing squash
    (None, Some(_)) => false
    // functor instantiation can change sort qualities (from Type -> Prop).
    // Condition: every quality which can make the generated inductive
    // squashed must also make the original inductive squashed
    (Some(s1), Some(s2)) =>
      match (s1, s2) {
        (AlwaysSquashed, AlwaysSquashed) => true
        (AlwaysSquashed, SometimesSquashed(_)) => true
        (SometimesSquashed(_), AlwaysSquashed) => false
        (SometimesSquashed(s1), SometimesSquashed(s2)) =>
          s2.iter().all(q => s1.contains(q))
      }
  }
}

///|
/// [eq_recarg_type]: [UserOrd] because when we rebuild the recargs we have
/// lost the knowledge of who is the canonical version (see
/// test-suite/coqchk/include.v).
fn chk_eq_recarg_type(
  ty1 : @kernel.RecargType,
  ty2 : @kernel.RecargType,
) -> Bool {
  match (ty1, ty2) {
    (RecArgInd(ind1), RecArgInd(ind2)) => ind1.user_equal(ind2)
    (RecArgPrim(c1), RecArgPrim(c2)) => c1.user_equal(c2)
    _ => false
  }
}

///|
/// [eq_recarg]
fn chk_eq_recarg(r1 : @kernel.Recarg, r2 : @kernel.Recarg) -> Bool {
  match (r1, r2) {
    (Norec, Norec) => true
    (Mrec(ty1), Mrec(ty2)) => chk_eq_recarg_type(ty1, ty2)
    _ => false
  }
}

///|
/// [Array.equal Constr.equal]
fn chk_eq_constrs(a : Array[@kernel.Constr], b : Array[@kernel.Constr]) -> Bool {
  if a.length() != b.length() {
    return false
  }
  for i, x in a {
    if !@kernel.eq_constr(x, b[i]) {
      return false
    }
  }
  true
}

///|
/// [Context.Rel.equal Sorts.relevance_equal Constr.equal]: the binder
/// annotations of the declarations ([eq_annot Name.equal
/// Sorts.relevance_equal]) and their terms ([Constr.equal]).
fn chk_eq_rel_context(a : @kernel.RelContext, b : @kernel.RelContext) -> Bool {
  let a = a.to_array()
  let b = b.to_array()
  if a.length() != b.length() {
    return false
  }
  for i, d1 in a {
    let eq = match (d1, b[i]) {
      (LocalAssum(n1, ty1), LocalAssum(n2, ty2)) =>
        n1.name == n2.name &&
        n1.relevance == n2.relevance &&
        @kernel.eq_constr(ty1, ty2)
      (LocalDef(n1, v1, ty1), LocalDef(n2, v2, ty2)) =>
        n1.name == n2.name &&
        n1.relevance == n2.relevance &&
        @kernel.eq_constr(v1, v2) &&
        @kernel.eq_constr(ty1, ty2)
      _ => false
    }
    if !eq {
      return false
    }
  }
  true
}

///|
/// [eq_in_context]
fn chk_eq_in_context(
  a : (@kernel.RelContext, @kernel.Constr),
  b : (@kernel.RelContext, @kernel.Constr),
) -> Bool {
  chk_eq_rel_context(a.0, b.0) && @kernel.eq_constr(a.1, b.1)
}

///|
/// [check_same_record r1 r2]
fn chk_check_same_record(
  r1 : @kernel.RecordInfo,
  r2 : @kernel.RecordInfo,
) -> Bool {
  match (r1, r2) {
    (NotRecord, NotRecord) | (FakeRecord, FakeRecord) => true
    (
      PrimRecord(relevances=r1, tys=tys1, ..),
      PrimRecord(relevances=r2, tys=tys2, ..),
    ) =>
      // The kernel doesn't care about the names, we just need to check that
      // the saved types are correct.
      r1 == r2 && chk_eq_constrs(tys1, tys2)
    _ => false
  }
}

///|
/// [check_packet mind ind p]: [ind] is the packet of the library, [p] the
/// one produced by the kernel.
fn chk_check_packet(
  mind : @kernel.KerPair,
  ind : @kernel.OneInductiveBody,
  p : @kernel.OneInductiveBody,
) -> Unit raise {
  let check = (field : String, b : Bool) => chk_check(mind, field, b)
  // mind_typename: passed through
  check(
    "mind_arity_ctxt",
    chk_eq_rel_context(ind.mind_arity_ctxt, p.mind_arity_ctxt),
  )
  check("mind_arity", @kernel.eq_constr(ind.mind_user_arity, p.mind_user_arity))
  check("mind_sort", ind.mind_sort == p.mind_sort)
  // mind_consnames: passed through
  check("mind_record", chk_check_same_record(ind.mind_record, p.mind_record))
  check("mind_user_lc", chk_eq_constrs(ind.mind_user_lc, p.mind_user_lc))
  check("mind_nrealargs", ind.mind_nrealargs == p.mind_nrealargs)
  check("mind_nrealdecls", ind.mind_nrealdecls == p.mind_nrealdecls)
  check("mind_squashed", chk_check_squashed(ind.mind_squashed, p.mind_squashed))
  check(
    "mind_nf_lc",
    ind.mind_nf_lc.length() == p.mind_nf_lc.length() &&
    ind.mind_nf_lc
    .mapi((i, x) => chk_eq_in_context(x, p.mind_nf_lc[i]))
    .iter()
    .all(b => b),
  )
  // NB: here syntactic equality is not just an optimisation, we also care
  // about the shape of the terms
  check("mind_consnrealargs", ind.mind_consnrealargs == p.mind_consnrealargs)
  check("mind_consnrealdecls", ind.mind_consnrealdecls == p.mind_consnrealdecls)
  check(
    "mind_automaton",
    @kernel.Automaton::equal(
      chk_eq_recarg,
      ind.mind_automaton,
      p.mind_automaton,
    ),
  )
  check("mind_relevant", ind.mind_relevance == p.mind_relevance)
  // mind_relies_on_indices_not_mattering is computed using the universe
  // graph at type-checking time. During original compilation, the graph may
  // be incomplete (constructor constraints not yet added), making the check
  // conservative (true). During re-checking, the graph has all final
  // constraints, so the check may compute false. Accept when the original
  // is conservatively true but re-check computes false.
  check(
    "mind_relies_on_indices_not_mattering",
    ind.mind_relies_on_indices_not_mattering ||
    !p.mind_relies_on_indices_not_mattering,
  )
  check("mind_nb_args", ind.mind_nb_args == p.mind_nb_args)
  check("mind_nb_constant", ind.mind_nb_constant == p.mind_nb_constant)
  // mind_reloc_tbl: computed from mind_consnrealargs
}

///|
/// [check_inductive env mind mb retro]
pub fn check_inductive(
  env : @kernel.Env,
  mind : @kernel.KerPair,
  mb : @kernel.MutualInductiveBody,
  retro : IndRetroknowledge,
) -> @kernel.Env raise {
  let entry = chk_to_entry(mind, mb)
  let mib = {
    // Locally set typing flags for further typechecking
    let env = set_local_flags(mb.mind_typing_flags, env)
    let (mib, not_prim_record) = @kernel.check_inductive(
      env,
      sec_univs=None,
      mind,
      entry,
    )
    match retro {
      None => ()
      Some((i, retro)) => {
        // ([mib.mind_packets.(i)] is evaluated first)
        guard i >= 0 && i < mib.mind_packets.length() else {
          raise @clib.InvalidArgument("index out of bounds")
        }
        @kernel.check_register_ind(
          { mind, idx: i, },
          retro,
          (mib, mib.mind_packets[i]),
        )
      }
    }
    guard not_prim_record is None else {
      abort("CheckInductive.check_inductive: assert failure")
    }
    mib
  }
  let check = (field : String, b : Bool) => chk_check(mind, field, b)
  guard mb.mind_packets.length() == mib.mind_packets.length() else {
    raise @clib.InvalidArgument("Array.iter2: arrays must have the same length")
  }
  for i, p in mb.mind_packets {
    chk_check_packet(mind, p, mib.mind_packets[i])
  }
  check("mind_finite", mb.mind_finite == mib.mind_finite)
  check("mind_hyps", mib.mind_hyps.is_empty())
  check("mind_univ_hyps", mib.mind_univ_hyps.is_empty())
  check("mind_nparams", mb.mind_nparams == mib.mind_nparams)
  // module substitution can increase the real number of recursively
  // uniform parameters, so be tolerant and use [<=].
  check("mind_nparams_rec", mb.mind_nparams_rec <= mib.mind_nparams_rec)
  check(
    "mind_params_ctxt",
    chk_eq_rel_context(mb.mind_params_ctxt, mib.mind_params_ctxt),
  )
  // mind_universes: Indtypes did the necessary checking
  check(
    "mind_template",
    chk_check_template(mb.mind_template, mib.mind_template),
  )
  check("mind_variance", mb.mind_variance == mib.mind_variance)
  check("mind_sec_variance", mib.mind_sec_variance is None)
  // mind_private: passed through Indtypes
  // mind_aliasing: add_mind checks that mind_aliasing matches mind
  @kernel.check_inductive_alias(env, mind, mb)
  // mind_typing_flags: TODO non oracle flags
  env.add_mind(mind, mb)
}
