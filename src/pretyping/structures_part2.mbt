// Port of pretyping/structures.ml, second part: canonical structures
// ([ValuePattern], [Instance], [CanonicalSolution], [CSTable]) and
// [PrimitiveProjections.find_opt_with_relevance]. The first part
// (structures.mbt) holds [Structure] and the rest of [PrimitiveProjections].
//
// Deviations:
// * [Instance.t] is [StructureInstance] (a pair [(GlobRef, Inductive)]),
//   [CSTable.entry] is [CSTableEntry]; [CSTable] and [CanonicalSolution]
//   functions are static methods ([CSTable::entries()], ...).
// * The private record [obj_typ] has lower-case field names
//   ([o_ORIGIN] -> [o_origin], ...).
// * [CDebug] is not ported: [debug_canonical_structures] is a plain flag;
//   when set, the debug messages are printed with [Feedback.msg_debug].
// * [PatMap] / [GlobRefMap] / [ProjReprMap] are sorted maps whose keys are
//   canonized at every operation ([ValuePattern::canonize],
//   [GlobRef::canonize], ...), as [Environ.QMap] does.
// * [ValuePattern.compare] reproduces the order of OCaml's [Stdlib.compare]
//   between different constructors (constant constructors first, then
//   blocks by tag); within a constructor it uses the structural orders of
//   the payloads.
// * [ValuePattern.of_constr] raises [@engine.DestKO] as OCaml does
//   ([EConstr.destRef]).
// * [CanonicalSolution.find] returns [None] for [Not_found].
// * [CanonicalSolution.is_open_canonical_projection] takes [metas?] last.
//   OCaml catches [Failure _] around [whd_all]; the port's [whd_all] does
//   not raise.
// * The printer of the [projection-no-head-constant] warning cannot raise
//   (warning printers are non-raising closures): when a reference has no
//   name in the name table it is printed with [GlobRef::print] instead of
//   propagating [Not_found].
// * Uncaught [Not_found] / [assert false] / list-length failures in
//   [compute_canonical_projections] (which "is intended to always succeed")
//   abort.

///|
/// [obj_typ]
priv struct StructuresObj {
  o_origin : @kernel.GlobRef
  o_def : @kernel.Constr
  o_ctx : @kernel.AbstractContext
  o_inj : Int? // position of trivial argument if any
  o_tabs : @list.List[@kernel.Constr] // ordered
  o_tparams : @list.List[@kernel.Constr] // ordered
  o_nparams : Int
  o_tcomps : @list.List[@kernel.Constr] // ordered
}

///|
/// [debug_canonical_structures] (a plain flag: CDebug is not ported).
pub let debug_canonical_structures : Ref[Bool] = { val: false }

///|
fn structures_debug(pp : () -> @lib.Pp raise) -> Unit raise {
  if debug_canonical_structures.val {
    @lib.Feedback::msg_debug(pp())
  }
}

///|
/// [PrimitiveProjections.find_opt_with_relevance (c, u)]
pub fn PrimitiveProjections::find_opt_with_relevance(
  cu : (@kernel.Constant, @kernel.Instance),
) -> (@kernel.ProjRepr, @kernel.Relevance)? {
  let (c, u) = cu
  PrimitiveProjections::find_opt(c).map(p => (
    p,
    relevance_of_projection_repr(@library.Global::env(), p, u),
  ))
}

// ValuePattern --------------------------------------------------------------

///|
/// [ValuePattern.t]: the form of a component of a canonical instance.
#derive(Eq, Debug)
pub(all) enum ValuePattern {
  Const_cs(@kernel.GlobRef)
  Proj_cs(@kernel.ProjRepr)
  Prod_cs
  Sort_cs(@engine.QualityOrSet)
  Default_cs
}

///|
/// [ValuePattern.canonize env p]
fn ValuePattern::canonize(p : ValuePattern) -> ValuePattern {
  match p {
    Const_cs(gr) => Const_cs(gr.canonize())
    Proj_cs(p) => Proj_cs(p.canonize())
    Prod_cs | Sort_cs(_) | Default_cs => p
  }
}

///|
/// [ValuePattern.equal env p1 p2]
pub fn ValuePattern::equal(
  _env : @kernel.Env,
  p1 : ValuePattern,
  p2 : ValuePattern,
) -> Bool {
  match (p1, p2) {
    (Const_cs(gr1), Const_cs(gr2)) => gr1 == gr2
    (Proj_cs(p1), Proj_cs(p2)) => p1 == p2
    (Prod_cs, Prod_cs) => true
    (Sort_cs(s1), Sort_cs(s2)) => s1 == s2
    (Default_cs, Default_cs) => true
    _ => false
  }
}

///|
/// Rank of a constructor in OCaml's [Stdlib.compare] order: constant
/// constructors (immediates) before blocks, blocks by tag.
fn structures_vp_rank(p : ValuePattern) -> Int {
  match p {
    Prod_cs => 0
    Default_cs => 1
    Const_cs(_) => 2
    Proj_cs(_) => 3
    Sort_cs(_) => 4
  }
}

///|
/// [ValuePattern.compare]
pub impl Compare for ValuePattern with compare(p1, p2) {
  match (p1, p2) {
    // [GlobRef.UserOrd.compare], [Projection.Repr.UserOrd.compare]
    // (pretyping/structures.ml:216), not the HMap key orders
    (Const_cs(gr1), Const_cs(gr2)) => @kernel.GlobRef::raw_compare(gr1, gr2)
    (Proj_cs(p1), Proj_cs(p2)) => @kernel.ProjRepr::raw_compare(p1, p2)
    (Prod_cs, Prod_cs) => 0
    (Sort_cs(s1), Sort_cs(s2)) => Compare::compare(s1, s2)
    (Default_cs, Default_cs) => 0
    _ => structures_vp_rank(p1).compare(structures_vp_rank(p2))
  }
}

///|
/// [ValuePattern.of_app patt n args]: the application of the compatibility
/// constant of a primitive projection to its parameters and a record is the
/// same value as the projection of that record.
fn structures_vp_of_app(
  patt : ValuePattern,
  n : Int?,
  args : @list.List[@kernel.Constr],
) -> (ValuePattern, Int?, @list.List[@kernel.Constr]) {
  match patt {
    Const_cs(ConstRef(c)) =>
      match PrimitiveProjections::find_opt(c) {
        Some(p) if args.length() > p.npars =>
          (Proj_cs(p), n, args.drop(p.npars))
        _ => (patt, n, args)
      }
    _ => (patt, n, args)
  }
}

///|
/// [ValuePattern.of_constr sigma t]: the form of the component of a
/// canonical structure. Raises [DestKO] when it has no head constant.
pub fn ValuePattern::of_constr(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (ValuePattern, Int?, @list.List[@kernel.Constr]) raise @engine.DestKO {
  match @engine.kind(sigma, t) {
    App(f, vargs) => {
      let (patt, n, args) = ValuePattern::of_constr(sigma, f)
      structures_vp_of_app(patt, n, args.concat(@list.List(vargs)))
    }
    Rel(n) => (Default_cs, Some(n), @list.List([]))
    Lambda(_, _, b) => {
      let (patt, _, _) = ValuePattern::of_constr(sigma, b)
      (patt, None, @list.List([]))
    }
    Prod(_, _, _) => (Prod_cs, None, @list.List([t]))
    Proj(p, _, c) => (Proj_cs(p.repr), None, @list.List([c]))
    Sort(s) =>
      (Sort_cs(@engine.ESorts::quality_or_set(sigma, s)), None, @list.List([]))
    _ => (Const_cs(@engine.dest_ref(sigma, t).0), None, @list.List([]))
  }
}

///|
/// [ValuePattern.print]
pub fn ValuePattern::print(p : ValuePattern) -> @lib.Pp raise @library.NotFound {
  match p {
    Const_cs(c) => @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), c)
    Proj_cs(p) => {
      let ind = @library.Nametab::pr_global_env(
        @sorted_set.SortedSet::empty(),
        IndRef(p.ind),
      )
      ind + @lib.str(".(") + @lib.int(p.arg) + @lib.str(")")
    }
    Prod_cs => @lib.str("forall _, _")
    Default_cs => @lib.str("_")
    Sort_cs(s) => s.pr(@engine.raw_quality_printer)
  }
}

// Debug printing --------------------------------------------------------------

///|
fn structures_pr_debug_field(label : String, pp : @lib.Pp) -> @lib.Pp {
  @lib.hov(2, @lib.str(label) + @lib.str(":") + @lib.spc() + pp)
}

///|
fn structures_pr_debug_fields(fields : Array[@lib.Pp]) -> @lib.Pp {
  @lib.v(0, @lib.prlist_with_sep(() => @lib.fnl(), x => x, @list.List(fields)))
}

///|
fn structures_pr_econstr_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> @lib.Pp {
  @lib.hov(
    1,
    @lib.str("[") +
    @lib.prlist_with_sep(
      () => @lib.str(";") + @lib.spc(),
      c => @lib.hov(1, @engine.Internal::print_constr_env(env, sigma, c)),
      l,
    ) +
    @lib.str("]"),
  )
}

///|
fn structures_pr_global(gr : @kernel.GlobRef) -> @lib.Pp raise @library.NotFound {
  @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), gr)
}

// Tables ----------------------------------------------------------------------

///|
/// [object_table]
let structures_object_table : Ref[
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    @sorted_map.SortedMap[ValuePattern, (@kernel.Constr, StructuresObj)],
  ],
] = @library.Summary::ref_(
  name="record-canonical-structs",
  @sorted_map.SortedMap::empty(),
)

///|
/// [prim_projections_table]: the primitive projections which have an entry
/// in [object_table], through their compatibility constant.
let structures_prim_projections_table : Ref[
  @sorted_set.SortedSet[@kernel.ProjRepr],
] = @library.Summary::ref_(
  name="record-canonical-prim-projs",
  @sorted_set.SortedSet::empty(),
)

///|
fn structures_keep_true_projections(
  projs : @list.List[StructureProjection],
) -> @list.List[(@kernel.Constant?, Bool)] {
  projs.filter_map(p => if p.proj_true {
    Some((p.proj_body, p.proj_canonical))
  } else {
    None
  })
}

///|
let structures_warn_projection_no_head_constant : @lib.WarnMsg[
  (
    @kernel.RelContext,
    @kernel.Env,
    @kernel.Constr,
    @kernel.GlobRef,
    @kernel.Constant,
  ),
] = @lib.CWarnings::create(
  name="projection-no-head-constant",
  category=@lib.CoreCategories::records(),
  arg => {
    let (sign, env, t, ref_, proji_sp) = arg
    let env = env.push_rel_context(sign)
    let pr_gr = gr => structures_pr_global(gr) catch {
      _ => gr.print()
    }
    let con_pp = pr_gr(ref_)
    let proji_sp_pp = pr_gr(ConstRef(proji_sp))
    let term_pp = @engine.Internal::print_constr_env(
      env,
      @engine.EvarMap::from_env(env),
      t,
    )
    @lib.strbrk("Projection value has no head constant: ") +
    term_pp +
    @lib.strbrk(" in canonical instance ") +
    con_pp +
    @lib.str(" of ") +
    proji_sp_pp +
    @lib.strbrk(", ignoring it.")
  },
)

///|
/// [fold_projection env t]: folds the application of the compatibility
/// constant of a primitive projection at the head of [t] into that
/// projection.
fn structures_fold_projection(
  env : @kernel.Env,
  t : @kernel.Constr,
) -> @kernel.Constr {
  match t {
    App(f, args) =>
      match f {
        Const(c, u) =>
          match PrimitiveProjections::find_opt(c) {
            Some(p) if args.length() > p.npars => {
              let npars = p.npars
              let r = relevance_of_projection_repr(env, p, u)
              let hd = @engine.mk_proj({ repr: p, unfolded: false }, r, args[npars])
              @kernel.mk_app(hd, args[npars + 1:].to_owned())
            }
            _ => t
          }
        _ => t
      }
    _ => t
  }
}

///|
/// [eta_contract_projection env t]: [fun r : R params => r.(p)] is the
/// compatibility constant of [p] applied to [params].
fn structures_eta_contract_projection(
  env : @kernel.Env,
  t : @kernel.Constr,
) -> @kernel.Constr {
  match t {
    Lambda(_, ty, b) =>
      match b {
        Proj(p, _, Rel(1)) => {
          let (hd, params) = @kernel.decompose_app(ty)
          match hd {
            Ind(ind, u) if ind == p.repr.ind =>
              @kernel.mk_app(
                @engine.mk_const_u(env.projection_repr_constant(p.repr), u),
                params,
              )
            _ => t
          }
        }
        _ => t
      }
    _ => t
  }
}

///|
/// [compute_canonical_projections env sigma ~warn (gref, ind)]
fn structures_compute_canonical_projections(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  warn~ : Bool,
  o : StructureInstance,
) -> @list.List[
  ((@kernel.GlobRef, (ValuePattern, @kernel.Constr)), StructuresObj),
] raise {
  let StructureInstance(gref, ind) = o
  let o_ctx = env.universes_of_global(gref)
  let (o_def, c) = match gref {
    ConstRef(con) => {
      let u = @kernel.make_abstract_instance(o_ctx)
      (@engine.mk_const_u(con, u), env.constant_value_in(con, u))
    }
    VarRef(id) =>
      match env.named_body(id) {
        Some(b) => (@engine.mk_var(id), b)
        None => abort("Structures.compute_canonical_projections: no body")
      }
    ConstructRef(_) | IndRef(_) =>
      abort("Structures.compute_canonical_projections: assert false")
  }
  let (sign, t) = env.whd_decompose_lambda(c)
  let o_tabs = sign.decls.rev_map(d => d.get_type())
  let args = @list.List(@kernel.decompose_app(t).1)
  let s = match Structure::find(env, ind) {
    Some(s) => s
    None => abort("Structures.compute_canonical_projections: Not_found")
  }
  let p = s.nparams
  if args.length() < p {
    abort("Structures.compute_canonical_projections: List.chop")
  }
  let o_tparams = args.take(p)
  let projs = args.drop(p)
  let o_nparams = o_tparams.length()
  let lpj = structures_keep_true_projections(s.projections)
  if lpj.length() != projs.length() {
    abort("Structures.compute_canonical_projections: List.fold_left2")
  }
  let mut acc = @list.List([])
  for pair in lpj.zip(projs) {
    let ((spopt, canonical), raw_t) = pair
    let t = shrink_eta(sigma, raw_t)
    let t = structures_fold_projection(
      env,
      structures_eta_contract_projection(env, t),
    )
    guard canonical && spopt is Some(proji_sp) else { continue }
    let res = try ValuePattern::of_constr(sigma, t) catch {
      @engine.DestKO => None
    } noraise {
      r => Some(r)
    }
    match res {
      Some((patt, o_inj, o_tcomps)) => {
        structures_debug(() => {
          let env = env.push_rel_context(sign)
          let sigma = @engine.EvarMap::from_env(env)
          structures_pr_debug_fields([
            @lib.str("register canonical projection"),
            structures_pr_debug_field(
              "projection",
              structures_pr_global(ConstRef(proji_sp)),
            ),
            structures_pr_debug_field("instance", structures_pr_global(gref)),
            structures_pr_debug_field(
              "raw field",
              @engine.Internal::print_constr_env(env, sigma, raw_t),
            ),
            structures_pr_debug_field(
              "stored field",
              @engine.Internal::print_constr_env(env, sigma, t),
            ),
            structures_pr_debug_field(
              "eta-shrunk",
              @lib.str(if raw_t == t { "no" } else { "yes" }),
            ),
            structures_pr_debug_field("key", ValuePattern::print(patt)),
            structures_pr_debug_field(
              "stored key args",
              structures_pr_econstr_list(env, sigma, o_tcomps),
            ),
          ])
        })
        let obj : StructuresObj = {
          o_origin: gref,
          o_def,
          o_ctx,
          o_inj,
          o_tabs,
          o_tparams,
          o_nparams,
          o_tcomps,
        }
        let proj : @kernel.GlobRef = ConstRef(proji_sp)
        acc = acc.prepend(((proj, (patt, t)), obj))
      }
      None => {
        structures_debug(() => {
          let env = env.push_rel_context(sign)
          let sigma = @engine.EvarMap::from_env(env)
          structures_pr_debug_fields([
            @lib.str("ignore canonical projection with no head constant"),
            structures_pr_debug_field(
              "projection",
              structures_pr_global(ConstRef(proji_sp)),
            ),
            structures_pr_debug_field("instance", structures_pr_global(gref)),
            structures_pr_debug_field(
              "field",
              @engine.Internal::print_constr_env(env, sigma, t),
            ),
          ])
        })
        if warn {
          structures_warn_projection_no_head_constant.warn((
            sign, env, t, gref, proji_sp,
          ))
        }
      }
    }
  }
  acc
}

///|
let structures_warn_redundant_canonical_projection : @lib.WarnMsg[
  (@lib.Pp, @lib.Pp, @lib.Pp, @lib.Pp),
] = @lib.CWarnings::create(
  name="redundant-canonical-projection",
  category=@lib.CoreCategories::records(),
  arg => {
    let (hd_val, prj, new_can_s, old_can_s) = arg
    @lib.strbrk("Ignoring canonical projection to ") +
    hd_val +
    @lib.strbrk(" by ") +
    prj +
    @lib.strbrk(" in ") +
    new_can_s +
    @lib.strbrk(": redundant with ") +
    old_can_s
  },
)

// Instance --------------------------------------------------------------------

///|
/// [Instance.t]: a canonical instance [(gref, ind)].
#derive(Eq, Debug)
pub struct StructureInstance(@kernel.GlobRef, @kernel.Inductive)

///|
/// [Instance.repr]
pub fn StructureInstance::repr(o : StructureInstance) -> @kernel.GlobRef {
  o.0
}

///|
/// [Instance.subst subst (gref, ind)]
pub fn StructureInstance::subst(
  subst : @kernel.Substitution,
  obj : StructureInstance,
) -> StructureInstance {
  let StructureInstance(gref, ind) = obj
  // invariant: cst is an evaluable reference. Thus we can take the first
  // component of subst_con.
  match gref {
    ConstRef(cst) => {
      let cst2 = @kernel.subst_constant(subst, cst)
      let ind2 = @kernel.subst_ind(subst, ind)
      if physical_equal(cst2, cst) && physical_equal(ind2, ind) {
        obj
      } else {
        StructureInstance(ConstRef(cst2), ind2)
      }
    }
    _ => abort("Structures.Instance.subst: assert false")
  }
}

///|
fn[A] structures_error_not_structure(
  ref_ : @kernel.GlobRef,
  description : @lib.Pp,
) -> A raise {
  @lib.user_err(
    @lib.str("Could not declare a canonical structure ") +
    (
      @lib.str(@library.Nametab::basename_of_global(ref_)) +
      @lib.str(".") +
      @lib.spc() +
      description
    ) +
    @lib.str("."),
  )
}

///|
/// [Instance.make env sigma ref]: checks that [ref] can be registered as a
/// canonical instance.
pub fn StructureInstance::make(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : @kernel.GlobRef,
) -> StructureInstance raise {
  let vc = match ref_ {
    ConstRef(sp) => {
      let u = @kernel.make_abstract_instance(env.constant_context(sp))
      match env.constant_opt_value_in(sp, u) {
        Some(vc) => vc
        None =>
          structures_error_not_structure(
            ref_,
            @lib.str("Could not find its value in the global environment"),
          )
      }
    }
    VarRef(id) =>
      match env.named_body(id) {
        Some(b) => b
        None =>
          structures_error_not_structure(
            ref_,
            @lib.str("Could not find its value in the global environment"),
          )
      }
    IndRef(_) | ConstructRef(_) =>
      structures_error_not_structure(
        ref_,
        @lib.str("Expected an instance of a record or structure"),
      )
  }
  let body = whd_decompose_lambda(env, sigma, vc).1
  let (f, args) = match body {
    App(f, args) => (f, args)
    _ =>
      structures_error_not_structure(
        ref_,
        @lib.str("Expected a record or structure constructor applied to arguments"),
      )
  }
  let indsp = match f {
    Construct({ ind, idx: 1 }, _) => ind
    _ =>
      structures_error_not_structure(
        ref_,
        @lib.str("Expected an instance of a record or structure"),
      )
  }
  let s = match Structure::find(env, indsp) {
    Some(s) => s
    None =>
      structures_error_not_structure(
        ref_,
        @lib.str("Could not find the record or structure ") +
        @engine.pr_global_env(env, IndRef(indsp)),
      )
  }
  let ntrue_projs = s.projections.filter(p => p.proj_true).length()
  if s.nparams + ntrue_projs > args.length() {
    structures_error_not_structure(
      ref_,
      @lib.str("Got too few arguments to the record or structure constructor"),
    )
  }
  StructureInstance(ref_, indsp)
}

///|
/// [Instance.register ~warn env sigma o]: registers an instance as
/// canonical.
pub fn StructureInstance::register(
  warn~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  o : StructureInstance,
) -> Unit raise {
  let l = structures_compute_canonical_projections(env, sigma, warn~, o)
  for entry in l {
    let ((proj, (cs_pat, t)), s) = entry
    let l = structures_object_table.val
      .get(proj.canonize())
      .unwrap_or(@sorted_map.SortedMap::empty())
    match l.get(cs_pat.canonize()) {
      None => {
        structures_object_table.val = structures_object_table.val.insert(
          proj.canonize(),
          l.insert(cs_pat.canonize(), (t, s)),
        )
        match proj {
          ConstRef(c) =>
            match PrimitiveProjections::find_opt(c) {
              Some(p) =>
                structures_prim_projections_table.val = structures_prim_projections_table.val.insert(
                  p,
                )
              None => ()
            }
          _ => ()
        }
      }
      Some((_, cs)) =>
        if warn {
          let old_can_s = @engine.Internal::print_constr_env(
            env,
            sigma,
            cs.o_def,
          )
          let new_can_s = @engine.Internal::print_constr_env(env, sigma, s.o_def)
          let prj = structures_pr_global(proj)
          let hd_val = ValuePattern::print(cs_pat)
          structures_warn_redundant_canonical_projection.warn((
            hd_val, prj, new_can_s, old_can_s,
          ))
        }
    }
  }
}

// CanonicalSolution -----------------------------------------------------------

///|
/// [CanonicalSolution.t]: the canonical solution of a problem (proj,val) is
/// a global [constant = fun abs : abstractions_ty => body] with
/// [body = RecordConstructor params canon_values]; the canonical value
/// corresponding to val is [val cvalue_arguments]. It is possible that val
/// is one of the [abs] abstractions, eg [Default_cs], and in that case
/// [cvalue_abstraction = Some i].
#derive(Eq, Debug)
pub(all) struct CanonicalSolution {
  constant : @kernel.Constr
  abstractions_ty : @list.List[@kernel.Constr]
  body : @kernel.Constr
  nparams : Int
  params : @list.List[@kernel.Constr]
  cvalue_abstraction : Int?
  cvalue_arguments : @list.List[@kernel.Constr]
}

///|
/// [CanonicalSolution.find env sigma (proj, pat)]: returns [s] such that
/// [p s = v], with a fresh universe instance. [None] stands for
/// [Not_found].
pub fn CanonicalSolution::find(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  key : (@kernel.GlobRef, ValuePattern),
) -> (@engine.EvarMap, CanonicalSolution)? raise {
  let (proj, pat) = key
  guard structures_object_table.val.get(proj.canonize()) is Some(m) else {
    return None
  }
  guard m.get(pat.canonize()) is Some((t1, obj)) else { return None }
  let (sigma, u) = sigma.fresh_abstract_instance(obj.o_ctx)
  let u = @engine.EInstance::make(u)
  let sub = c => @engine.Vars::subst_instance_constr(u, c)
  let c1 = sub(obj.o_def)
  let t1 = sub(t1)
  let bs1 = obj.o_tabs.map(sub)
  let params = obj.o_tparams.map(sub)
  let us = obj.o_tcomps.map(sub)
  Some(
    (
      sigma,
      {
        body: t1,
        constant: c1,
        abstractions_ty: bs1,
        nparams: obj.o_nparams,
        params,
        cvalue_arguments: us,
        cvalue_abstraction: obj.o_inj,
      },
    ),
  )
}

///|
fn structures_get_nth(
  n : Int,
  args : @list.List[Array[@kernel.Constr]],
) -> @kernel.Constr? {
  let mut n = n
  for arg in args {
    let len = arg.length()
    if n < len {
      return Some(arg[n])
    }
    n = n - len
  }
  None
}

///|
fn structures_decompose_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  args : @list.List[Array[@kernel.Constr]],
  metas? : MetaHandler,
) -> @kernel.Constr? {
  match @engine.kind(sigma, c) {
    Meta(mv) =>
      match metas {
        None => None
        Some(m) =>
          match (m.meta_value)(mv) {
            None => None
            Some(v) => structures_decompose_projection(env, sigma, v, args, metas?)
          }
      }
    Cast(c, _, _) => structures_decompose_projection(env, sigma, c, args, metas?)
    App(c, arg) =>
      structures_decompose_projection(env, sigma, c, args.prepend(arg), metas?)
    Const(c, _) => {
      guard Structure::projection_nparams(env, c) is Some(n) else {
        return None
      }
      // Check if there is some canonical projection attached to this
      // structure
      guard structures_object_table.val.contains(ConstRef(c.canonize())) else {
        return None
      }
      structures_get_nth(n, args)
    }
    Proj(p, _, c) => {
      guard structures_object_table.val.contains(
          ConstRef(env.projection_repr_constant(p.repr).canonize()),
        ) else {
        return None
      }
      Some(c)
    }
    _ => None
  }
}

///|
/// [CanonicalSolution.is_open_canonical_projection env sigma t]: [t] is a
/// field name applied to a term which is not a constructor.
pub fn CanonicalSolution::is_open_canonical_projection(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  metas? : MetaHandler,
) -> Bool raise {
  match
    structures_decompose_projection(env, sigma, c, @list.List([]), metas?) {
    None => false
    Some(arg) => {
      let arg = whd_all(env, sigma, arg, metas?)
      let hd = match @engine.kind(sigma, arg) {
        App(hd, _) => hd
        _ => arg
      }
      !@engine.is_construct(sigma, hd)
    }
  }
}

///|
/// [CanonicalSolution.print env sigma s]
pub fn CanonicalSolution::print(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  s : CanonicalSolution,
) -> @lib.Pp {
  let pr_econstr = c => @engine.Internal::debug_print_constr(sigma, c)
  let pr_econstr_list = l => @lib.str("[ ") +
    @lib.prlist_with_sep(() => @lib.str("; "), pr_econstr, l) +
    @lib.str(" ]")
  @lib.str("{ constant = ") +
  pr_econstr(s.constant) +
  @lib.cut() +
  @lib.str("abstractions_ty = ") +
  pr_econstr_list(s.abstractions_ty) +
  @lib.cut() +
  @lib.str("body = ") +
  pr_econstr(s.body) +
  @lib.cut() +
  @lib.str("nparams = ") +
  @lib.int(s.nparams) +
  @lib.cut() +
  @lib.str("params = ") +
  pr_econstr_list(s.params) +
  @lib.cut() +
  @lib.str("cvalue_abstractions = ") +
  @lib.pr_opt(@lib.int, s.cvalue_abstraction) +
  @lib.cut() +
  @lib.str("cvalue_arguments = ") +
  pr_econstr_list(s.cvalue_arguments) +
  @lib.cut() +
  @lib.str("}")
}

// CSTable ---------------------------------------------------------------------

///|
/// [CSTable]: low level access to the canonical structure database.
pub enum CSTable {}

///|
/// [CSTable.entry]
#derive(Eq, Debug)
pub(all) struct CSTableEntry {
  projection : @kernel.GlobRef
  value : ValuePattern
  solution : @kernel.GlobRef
}

///|
fn structures_canonical_entry_of_object(
  projection : @kernel.GlobRef,
  value : ValuePattern,
  o : (@kernel.Constr, StructuresObj),
) -> CSTableEntry {
  { projection, value, solution: o.1.o_origin }
}

///|
/// [CSTable.entries ()]: all the tuples [{ p; v; s }] (note: [p s = v]).
pub fn CSTable::entries() -> @list.List[CSTableEntry] {
  structures_object_table.val.fold(init=@list.List([]), (acc, p, ol) => ol.fold(
    init=acc,
    (acc, pat, o) => acc.prepend(
      structures_canonical_entry_of_object(p, pat, o),
    ),
  ))
}

///|
fn structures_projection_has_instances(p : @kernel.ProjRepr) -> Bool {
  structures_prim_projections_table.val.contains(p)
}

///|
/// [CSTable.has_canonical_instances env sigma p c]: canonical structure
/// inference may have to solve a problem on the record [c] of the primitive
/// projection [p].
pub fn CSTable::has_canonical_instances(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : @kernel.Projection,
  c : @kernel.Constr,
) -> Bool {
  structures_projection_has_instances(p.repr) ||
  (match @engine.kind(sigma, @engine.decompose_app_e(sigma, c).0) {
    Proj(p, _, c) => CSTable::has_canonical_instances(env, sigma, p, c)
    _ => false
  })
}

///|
/// [CSTable.is_canonical_projection env c]: the projection constant [c] has
/// canonical instances.
pub fn CSTable::is_canonical_projection(
  _env : @kernel.Env,
  cst : @kernel.Constant,
) -> Bool {
  structures_object_table.val.contains(ConstRef(cst.canonize()))
}

///|
/// [CSTable.entries_for env ~projection]: the canonical entries that have
/// [projection] as their field name.
pub fn CSTable::entries_for(
  _env : @kernel.Env,
  projection~ : @kernel.GlobRef,
) -> @list.List[CSTableEntry] {
  match structures_object_table.val.get(projection.canonize()) {
    None => @list.List([])
    Some(m) =>
      m
      .fold(init=@list.List([]), (accu, pat, o) => accu.prepend(
        structures_canonical_entry_of_object(projection, pat, o),
      ))
      .rev()
  }
}
