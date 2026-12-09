// Port of vernac/assumptions.ml (and assumptions.mli).
//
// The following definitions are used by the function [assumptions] which
// gives as an output the set of all axioms and sections variables on which
// a given term depends in a context (expectingly the Global context).
//
// Initial author: Arnaud Spiwack. Module-traversing code: Pierre Letouzey.
//
// Deviations:
// * [GlobRef.Set] / [GlobRef.Map] (hash maps keyed by the canonical order
//   upstream) and [ModPath.Map] are immutable sorted sets/maps on the
//   derived structural orders. Their iteration order is therefore not the
//   OCaml one; it only affects the order in which [assumptions] visits the
//   dependency graph, not its result (a [ContextObjectMap], which uses the
//   OCaml order of src/printing).
// * [fold_with_full_binders] is specialised to its only use (binders are
//   pushed with [Context.Rel.add], the callback is [traverse]).
// * [Not_found] raised by the module lookups is [@library.NotFound]; it is
//   caught exactly where OCaml catches it. Every function that may raise
//   is [raise] (an uncaught [Not_found] of [Global.lookup_named], a
//   warning turned into an error, universe errors of
//   [UnivGen.fresh_global_instance] propagate as in OCaml).
//   [assert false], [List.skipn] failures and the [MEwith] case abort.
// * The printer of the [unreachable-opaque-body] warning cannot raise
//   (warning printers are non-raising closures): when the constant has no
//   name in the name table it is printed with [KerName::print] instead of
//   propagating [Not_found].
// * [traverse access grs] returns the triple of sorted set/maps; its
//   internal recursive [traverse] is the private [asm_traverse].
// * Optional arguments [?add_opaque] / [?add_transparent] are the MoonBit
//   optional arguments [add_opaque?] / [add_transparent?], placed first.

///|
/// The accumulator of the traversal: the references met in the current
/// object, the dependency graph, and the type of the uses of each axiom in
/// a match on an empty type.
type AsmAccu = (
  @sorted_set.SortedSet[@kernel.GlobRef],
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    @sorted_set.SortedSet[@kernel.GlobRef]?,
  ],
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    @list.List[(@kernel.GlobRef, @kernel.RelContext, @kernel.Constr)],
  ],
)

// For a constant c in a module sealed by an interface (M:T and not M<:T),
// [Global.lookup_constant] may return a [constant_body] without body. We
// fix this by looking in the implementation of the module.

///|
let asm_modcache : Ref[
  @sorted_map.SortedMap[@kernel.ModPath, @kernel.StructureBody],
] = Ref(@sorted_map.SortedMap::empty())

///|
fn asm_search_mod_label(
  lab : String,
  fields : @kernel.StructureBody,
) -> @kernel.ModuleBody raise @library.NotFound {
  for field in fields {
    match field {
      (l, SFBmodule(mb)) if l == lab => return mb
      _ => ()
    }
  }
  raise @library.NotFound
}

///|
fn asm_search_cst_label(
  lab : String,
  fields : @kernel.StructureBody,
) -> @kernel.ConstantBody raise @library.NotFound {
  for field in fields {
    match field {
      (l, SFBconst(cb)) if l == lab => return cb
      _ => ()
    }
  }
  raise @library.NotFound
}

///|
fn asm_search_mind_label(
  lab : String,
  fields : @kernel.StructureBody,
) -> @kernel.MutualInductiveBody raise @library.NotFound {
  for field in fields {
    match field {
      (l, SFBmind(mind)) if l == lab => return mind
      _ => ()
    }
  }
  raise @library.NotFound
}

// TODO (upstream): using [empty_delta_resolver] below is probably slightly
// incorrect. But:
//  a) I don't see currently what should be used instead
//  b) this shouldn't be critical for Print Assumption. At worse some
//     constants will have a canonical name which is non-canonical, leading
//     to failures in [Global.lookup_constant], but our own
//     [lookup_constant] should work.

///|
fn[A] asm_fields_of_functor(
  f : (@kernel.Substitution, @kernel.ModPath, @list.List[@kernel.ModPath], A) -> (
    @kernel.StructureBody,
    @kernel.ModPath,
    @kernel.Substitution,
  ) raise @library.NotFound,
  subs : @kernel.Substitution,
  mp0 : @kernel.ModPath,
  args : @list.List[@kernel.ModPath],
  e : @kernel.Functorize[@kernel.ModuleTypeBody, A],
) -> (@kernel.StructureBody, @kernel.ModPath, @kernel.Substitution) raise @library.NotFound {
  match e {
    NoFunctor(a) => f(subs, mp0, args, a)
    MoreFunctor(mbid, _, e) =>
      match args {
        // we should only encounter applied functors
        Empty =>
          abort("Assert_failure: Assumptions.fields_of_functor: no argument")
        More(mpa, tail=args) => {
          let subs = @kernel.join(
            @kernel.map_mbid(mbid, mpa, @kernel.empty_delta_resolver(mpa)),
            subs,
          )
          asm_fields_of_functor(f, subs, mp0, args, e)
        }
      }
  }
}

///|
fn asm_lookup_module_in_impl(
  mp : @kernel.ModPath,
) -> @kernel.ModuleBody raise @library.NotFound {
  match mp {
    MPfile(_) => @library.Global::lookup_module(mp)
    MPbound(_) => @library.Global::lookup_module(mp)
    MPdot(mp1, lab1) => {
      let fields = asm_memoize_fields_of_mp(mp1) catch {
        @library.NotFound => return @library.Global::lookup_module(mp)
      }
      asm_search_mod_label(lab1, fields)
    }
  }
}

///|
fn asm_memoize_fields_of_mp(
  mp : @kernel.ModPath,
) -> @kernel.StructureBody raise @library.NotFound {
  match asm_modcache.val.get(mp) {
    Some(l) => l
    None => {
      let l = asm_fields_of_mp(mp)
      asm_modcache.val = asm_modcache.val.insert(mp, l)
      l
    }
  }
}

///|
fn asm_fields_of_mp(
  mp : @kernel.ModPath,
) -> @kernel.StructureBody raise @library.NotFound {
  let mb = asm_lookup_module_in_impl(mp)
  let (fields, inner_mp, subs) = asm_fields_of_mb(
    @kernel.empty_subst,
    mp,
    mb,
    @list.List([]),
  )
  let delta_mb = @kernel.mod_delta(mb)
  // XXX (upstream) this code makes little sense, adding a delta_mb to subs
  // if the root does not coincide with mp used to be equivalent to a no-op
  // and now fails with an assertion failure. More likely than not, this
  // means that we have no idea about what we are doing.
  let subs = if inner_mp == mp {
    subs
  } else if @kernel.has_root_delta_resolver(mp, delta_mb) {
    @kernel.add_mp(inner_mp, mp, @kernel.of_body_delta_resolver(delta_mb), subs)
  } else {
    @kernel.add_mp(inner_mp, mp, @kernel.empty_delta_resolver(mp), subs)
  }
  @kernel.modops_subst_structure(subs, mp, fields)
}

///|
fn asm_fields_of_mb(
  subs : @kernel.Substitution,
  mp : @kernel.ModPath,
  mb : @kernel.ModuleBody,
  args : @list.List[@kernel.ModPath],
) -> (@kernel.StructureBody, @kernel.ModPath, @kernel.Substitution) raise @library.NotFound {
  match @kernel.mod_expr(mb) {
    Algebraic(expr) =>
      asm_fields_of_expression(subs, mp, args, @kernel.mod_type(mb), expr)
    Struct(_, sign) => {
      let sign = @kernel.annotate_struct_body(sign, @kernel.mod_type(mb))
      asm_fields_of_signature(subs, mp, args, sign)
    }
    // The Abstract case corresponds to [Declare Module]
    Abstract | FullStruct =>
      asm_fields_of_signature(subs, mp, args, @kernel.mod_type(mb))
  }
}

///|
fn asm_fields_of_signature(
  subs : @kernel.Substitution,
  mp : @kernel.ModPath,
  args : @list.List[@kernel.ModPath],
  sign : @kernel.ModuleSignature,
) -> (@kernel.StructureBody, @kernel.ModPath, @kernel.Substitution) raise @library.NotFound {
  asm_fields_of_functor(
    (subs, mp0, args, struc) => {
      if !args.is_empty() {
        abort("Assert_failure: Assumptions.fields_of_signature")
      }
      (struc, mp0, subs)
    },
    subs,
    mp,
    args,
    sign,
  )
}

///|
fn asm_fields_of_expr(
  subs : @kernel.Substitution,
  mp0 : @kernel.ModPath,
  args : @list.List[@kernel.ModPath],
  me : @kernel.ModuleAlgExpr,
) -> (@kernel.StructureBody, @kernel.ModPath, @kernel.Substitution) raise @library.NotFound {
  match me {
    MEident(mp) => {
      let mp = @kernel.subst_mp(subs, mp)
      let mb = asm_lookup_module_in_impl(mp)
      asm_fields_of_mb(subs, mp, mb, args)
    }
    MEapply(me1, mp2) => asm_fields_of_expr(subs, mp0, args.prepend(mp2), me1)
    // no 'with' in [mod_expr]
    MEwith(_, _) => abort("Assert_failure: Assumptions.fields_of_expr: MEwith")
  }
}

///|
fn asm_fields_of_expression(
  subs : @kernel.Substitution,
  mp : @kernel.ModPath,
  args : @list.List[@kernel.ModPath],
  mty : @kernel.ModuleSignature,
  me : @kernel.ModuleExpression,
) -> (@kernel.StructureBody, @kernel.ModPath, @kernel.Substitution) raise @library.NotFound {
  let me = @kernel.annotate_module_expression(me, mty)
  asm_fields_of_functor(
    (subs, mp0, args, me) => asm_fields_of_expr(subs, mp0, args, me),
    subs,
    mp,
    args,
    me,
  )
}

///|
fn asm_lookup_constant_in_impl(
  cst : @kernel.Constant,
  fallback : @kernel.ConstantBody?,
) -> @kernel.ConstantBody raise {
  {
    let mp = cst.modpath
    let lab = cst.label
    let fields = asm_memoize_fields_of_mp(mp)
    // A module found this way is necessarily closed, in particular our
    // constant cannot be in an opened section:
    asm_search_cst_label(lab, fields)
  } catch {
    @library.NotFound =>
      // Either:
      // - The module part of the constant isn't registered yet: we're
      //   still in it, so the [constant_body] found earlier (if any) was a
      //   true axiom.
      // - The label has not been found in the structure. This is an error.
      match fallback {
        Some(cb) => cb
        None =>
          @lib.CErrors::anomaly(
            @lib.str("Print Assumption: unknown constant ") +
            cst.print() +
            @lib.str("."),
          )
      }
  }
}

///|
fn asm_lookup_constant(cst : @kernel.Constant) -> @kernel.ConstantBody raise {
  let env = @library.Global::env()
  if !env.mem_constant(cst) {
    asm_lookup_constant_in_impl(cst, None)
  } else {
    let cb = env.lookup_constant(cst)
    if @kernel.constant_has_body(cb) {
      cb
    } else {
      asm_lookup_constant_in_impl(cst, Some(cb))
    }
  }
}

///|
fn asm_lookup_mind_in_impl(
  mind : @kernel.MutInd,
) -> @kernel.MutualInductiveBody raise {
  {
    let mp = mind.modpath
    let lab = mind.label
    let fields = asm_memoize_fields_of_mp(mp)
    asm_search_mind_label(lab, fields)
  } catch {
    @library.NotFound =>
      @lib.CErrors::anomaly(
        @lib.str("Print Assumption: unknown inductive ") +
        mind.print() +
        @lib.str("."),
      )
  }
}

///|
fn asm_lookup_mind(mind : @kernel.MutInd) -> @kernel.MutualInductiveBody raise {
  let env = @library.Global::env()
  if env.mem_mind(mind) {
    env.lookup_mind(mind)
  } else {
    asm_lookup_mind_in_impl(mind)
  }
}

// Graph traversal of an object, collecting on the way the dependencies of
// traversed objects.

///|
/// [fold_with_full_binders Context.Rel.add (traverse access current)]
fn asm_fold_with_full_binders(
  access : @library.IndirectAccessor,
  current : @kernel.GlobRef,
  n : @kernel.RelContext,
  acc : AsmAccu,
  c : @kernel.Constr,
) -> AsmAccu raise {
  let f = (n : @kernel.RelContext, acc : AsmAccu, c : @kernel.Constr) => asm_traverse(
    access, current, n, acc, c,
  )
  match c {
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_) => acc
    Cast(c, _, t) => f(n, f(n, acc, c), t)
    Prod(na, t, c) => f(n.push(LocalAssum(na, t)), f(n, acc, t), c)
    Lambda(na, t, c) => f(n.push(LocalAssum(na, t)), f(n, acc, t), c)
    LetIn(na, b, t, c) =>
      f(n.push(LocalDef(na, b, t)), f(n, f(n, acc, b), t), c)
    App(c, l) => {
      let mut acc = f(n, acc, c)
      for x in l {
        acc = f(n, acc, x)
      }
      acc
    }
    Proj(_, _, c) => f(n, acc, c)
    Evar(_, _) =>
      abort("Assert_failure: Assumptions.fold_with_full_binders: Evar")
    Case(ci, u, pms, p, iv, c, bl) => {
      let mib = asm_lookup_mind(ci.ind.mind)
      let ex = @kernel.expand_case_specif(mib, ci, u, pms, p, iv, c, bl)
      let mut acc = f(n, acc, ex.ret)
      match ex.invert {
        NoInvert => ()
        CaseInvert(indices) =>
          for x in indices {
            acc = f(n, acc, x)
          }
      }
      acc = f(n, acc, ex.scrutinee)
      for b in ex.branches {
        acc = f(n, acc, b)
      }
      acc
    }
    Fix({ decl: { names: lna, types: tl, bodies: bl }, .. })
    | CoFix({ decl: { names: lna, types: tl, bodies: bl }, .. }) => {
      if lna.length() != tl.length() || tl.length() != bl.length() {
        abort("Invalid_argument: arrays must have the same length")
      }
      let mut n1 = n
      for i in 0..<lna.length() {
        n1 = n1.push(LocalAssum(lna[i], @kernel.lift(i, tl[i])))
      }
      let mut acc = acc
      for i in 0..<tl.length() {
        acc = f(n1, f(n, acc, tl[i]), bl[i])
      }
      acc
    }
    Array(_u, t, def, ty) => {
      let mut acc = acc
      for x in t {
        acc = f(n, acc, x)
      }
      f(n, f(n, acc, def), ty)
    }
  }
}

///|
let asm_warn_unreachable_opaque_body : @lib.WarnMsg[@kernel.Constant] = @lib.CWarnings::create(
  name="unreachable-opaque-body",
  category=@lib.CoreCategories::vernacular(),
  kn => {
    let pr = @library.Nametab::pr_global_env(
      @sorted_set.SortedSet::empty(),
      ConstRef(kn),
    ) catch {
      @library.NotFound => kn.print()
    }
    @lib.str("Cannot access the opaque body of ") +
    pr +
    @lib.str(", its assumptions are unknown.")
  },
)

///|
/// Answers [None] both for a constant which has no body and for an opaque
/// constant whose body could not be read, for instance a delayed proof
/// missing in vok mode. The two are told apart by [Declareops.is_opaque] in
/// [assumptions] below.
fn asm_get_constant_body(
  access : @library.IndirectAccessor,
  kn : @kernel.Constant,
) -> @kernel.Constr? raise {
  let cb = asm_lookup_constant(kn)
  match cb.const_body {
    Undef(_) | Primitive(_) | Symbol(_) => None
    Def(c) => Some(c)
    OpaqueDef(o) =>
      try @library.Global::force_proof(access, o) catch {
        e =>
          if @lib.CErrors::noncritical(e) {
            asm_warn_unreachable_opaque_body.warn(kn)
            None
          } else {
            raise e
          }
      } noraise {
        (c, _) => Some(c)
      }
  }
}

///|
fn asm_traverse(
  access : @library.IndirectAccessor,
  current : @kernel.GlobRef,
  ctx : @kernel.RelContext,
  accu : AsmAccu,
  t : @kernel.Constr,
) -> AsmAccu raise {
  match t {
    Var(id) => {
      let body : () -> @kernel.Constr? raise = () => @library.Global::lookup_named(
        id,
      ).get_value()
      asm_traverse_object(access, accu, body, VarRef(id))
    }
    Const(kn, _) => {
      let body : () -> @kernel.Constr? raise = () => asm_get_constant_body(
        access, kn,
      )
      asm_traverse_object(access, accu, body, ConstRef(kn))
    }
    Ind(ind, _) => asm_traverse_inductive(access, accu, ind.mind, IndRef(ind))
    Construct(cst, _) =>
      asm_traverse_inductive(access, accu, cst.ind.mind, ConstructRef(cst))
    Meta(_) | Evar(_, _) =>
      abort("Assert_failure: Assumptions.traverse: Meta or Evar")
    Case(_, _, _, { names, body: oty, .. }, _, c, brs) if names.length() == 1 &&
      brs.length() == 0 &&
      @kernel.noccurn(1, oty) =>
      // non dependent match on an inductive with no constructors
      match c {
        Const(kn, _) if !@kernel.constant_has_body(asm_lookup_constant(kn)) => {
          let (curr, data, ax2ty) = accu
          let obj : @kernel.GlobRef = ConstRef(kn)
          let already_in = data.contains(obj)
          let data = if !already_in { data.insert(obj, None) } else { data }
          let ty = (current, ctx, @kernel.subst1(@kernel.mk_prop, oty))
          let ax2ty = match ax2ty.get(obj) {
            Some(l) => ax2ty.insert(obj, l.prepend(ty))
            None => ax2ty.insert(obj, @list.List([ty]))
          }
          (curr.insert(obj), data, ax2ty)
        }
        _ => asm_fold_with_full_binders(access, current, ctx, accu, t)
      }
    _ => asm_fold_with_full_binders(access, current, ctx, accu, t)
  }
}

///|
fn asm_traverse_object(
  access : @library.IndirectAccessor,
  accu : AsmAccu,
  body : () -> @kernel.Constr? raise,
  obj : @kernel.GlobRef,
) -> AsmAccu raise {
  let (curr, data, ax2ty) = accu
  let already_in = data.contains(obj)
  let (data, ax2ty) = if already_in {
    (data, ax2ty)
  } else {
    match body() { // Beware: this can be very costly
      None => {
        // This is an axiom. Always traverse its type to find dependencies
        let data = data.insert(obj, None)
        match obj {
          ConstRef(kn) => {
            let cb = asm_lookup_constant(kn)
            let typ = cb.const_type
            let (_, data, ax2ty) = asm_traverse(
              access,
              obj,
              @kernel.empty_rel_context,
              (@sorted_set.SortedSet::empty(), data, ax2ty),
              typ,
            )
            (data, ax2ty)
          }
          // VarRef, IndRef and ConstructRef don't need recursive type
          // traversal. For VarRef (section variables), the dependencies
          // are already tracked. For IndRef and ConstructRef, dependencies
          // are handled by traverse_inductive
          VarRef(_) | IndRef(_) | ConstructRef(_) => (data, ax2ty)
        }
      }
      Some(body) => {
        let (contents, data, ax2ty) = asm_traverse(
          access,
          obj,
          @kernel.empty_rel_context,
          (@sorted_set.SortedSet::empty(), data, ax2ty),
          body,
        )
        // Also traverse the type of globals, which may mention unrelated
        // references depending on axioms even if they convert to something
        // else.
        let (contents, data, ax2ty) = match obj {
          ConstRef(kn) => {
            let cb = asm_lookup_constant(kn)
            let typ = cb.const_type
            asm_traverse(
              access,
              obj,
              @kernel.empty_rel_context,
              (contents, data, ax2ty),
              typ,
            )
          }
          _ => (contents, data, ax2ty)
        }
        (data.insert(obj, Some(contents)), ax2ty)
      }
    }
  }
  (curr.insert(obj), data, ax2ty)
}

///|
/// Collects the references occurring in the declaration of mutual
/// inductive definitions. All the constructors and names of a mutual
/// inductive definition share exactly the same dependencies. Also, there
/// is no explicit dependency between mutually defined inductives and
/// constructors.
fn asm_traverse_inductive(
  access : @library.IndirectAccessor,
  accu : AsmAccu,
  mind : @kernel.MutInd,
  obj : @kernel.GlobRef,
) -> AsmAccu raise {
  let (curr, data, ax2ty) = accu
  let firstind_ref : @kernel.GlobRef = IndRef({ mind, idx: 0 })
  let (data, ax2ty) =
    // Invariant : I_0 \in data iff I_i \in data iff c_ij \in data
    // where I_0, I_1, ... are in the same mutual definition and c_ij
    // are all their constructors.
    if curr.contains(firstind_ref) || // recursive call
      data.contains(firstind_ref) { // already in
      (data, ax2ty)
    } else {
      // Take into account potential recursivity of ind in itself
      let curr = @sorted_set.SortedSet::empty().insert(firstind_ref)
      let accu = (curr, data, ax2ty)
      let mib = asm_lookup_mind(mind)
      // Collects references of parameters
      let param_ctx = mib.mind_params_ctxt
      let nparam = param_ctx.length()
      let accu = asm_traverse_context(
        access,
        obj,
        @kernel.empty_rel_context,
        accu,
        param_ctx,
      )
      // For each inductive, collects references in their arity and in the
      // type of constructors
      let mut accu = accu
      for oib in mib.mind_packets {
        let arity_len = oib.mind_arity_ctxt.length()
        if nparam > arity_len {
          abort("Failure: List.skipn")
        }
        let arity_wo_param = oib.mind_arity_ctxt.firstn(arity_len - nparam)
        accu = asm_traverse_context(access, obj, param_ctx, accu, arity_wo_param)
        for cst_typ in oib.mind_user_lc {
          let (param_ctx, cst_typ_wo_param) = @kernel.decompose_prod_n_decls(
            nparam, cst_typ,
          )
          accu = asm_traverse(access, obj, param_ctx, accu, cst_typ_wo_param)
        }
      }
      let (contents, data, ax2ty) = accu
      // Maps all these dependencies to inductives and constructors
      let contents = contents.remove(firstind_ref)
      let mut data = data
      for n, oib in mib.mind_packets {
        let ind : @kernel.Inductive = { mind, idx: n }
        data = data.insert(IndRef(ind), Some(contents))
        for k in 0..<oib.mind_consnames.length() {
          data = data.insert(ConstructRef({ ind, idx: k + 1 }), Some(contents))
        }
      }
      (data, ax2ty)
    }
  (curr.insert(obj), data, ax2ty)
}

///|
/// Collects references in a rel_context.
fn asm_traverse_context(
  access : @library.IndirectAccessor,
  current : @kernel.GlobRef,
  ctx : @kernel.RelContext,
  accu : AsmAccu,
  ctxt : @kernel.RelContext,
) -> AsmAccu raise {
  let mut ctx = ctx
  let mut accu = accu
  // [Context.Rel.fold_outside]: from the outermost declaration
  for decl in ctxt.oldest_first() {
    match decl {
      LocalDef(_, c, t) => {
        accu = asm_traverse(
          access,
          current,
          ctx,
          asm_traverse(access, current, ctx, accu, t),
          c,
        )
        ctx = ctx.push(decl)
      }
      LocalAssum(_, t) => {
        accu = asm_traverse(access, current, ctx, accu, t)
        ctx = ctx.push(decl)
      }
    }
  }
  accu
}

///|
/// [Assumptions.traverse access grs]: collects all the objects on which
/// terms directly rely, bypassing kernel opacity, together with the
/// recursive dependence DAG of objects.
///
/// WARNING: some terms may not make sense in the environment, because they
/// are sealed inside opaque modules. Do not try to do anything fancy with
/// those terms apart from printing them, otherwise demons may fly out of
/// your nose.
pub fn traverse(
  access : @library.IndirectAccessor,
  grs : @list.List[@kernel.GlobRef],
) -> (
  @sorted_set.SortedSet[@kernel.GlobRef],
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    @sorted_set.SortedSet[@kernel.GlobRef]?,
  ],
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    @list.List[(@kernel.GlobRef, @kernel.RelContext, @kernel.Constr)],
  ],
) raise {
  asm_modcache.val = @sorted_map.SortedMap::empty()
  let env = @library.Global::env()
  let mut accu : AsmAccu = (
    @sorted_set.SortedSet::empty(),
    @sorted_map.SortedMap::empty(),
    @sorted_map.SortedMap::empty(),
  )
  for gr in grs {
    let (_, (t, _)) = @engine.fresh_global_instance(
      @engine.Supply::empty(),
      env,
      gr,
    )
    accu = asm_traverse(access, gr, @kernel.empty_rel_context, accu, t)
  }
  accu
}

///|
/// Hopefully bullet-proof function to recover the type of a constant. It
/// just ignores all the universe stuff. There are many issues that can
/// arise when considering terms out of any valid environment, so use with
/// caution.
fn asm_type_of_constant(cb : @kernel.ConstantBody) -> @kernel.Constr {
  cb.const_type
}

///|
fn asm_uses_uip(mib : @kernel.MutualInductiveBody) -> Bool {
  mib.mind_packets.iter().any(mip => mip.mind_squashed is None &&
    mip.mind_relevance == Irrelevant &&
    mip.mind_nf_lc.length() == 1 &&
    mip.mind_nf_lc[0].0.length() == mib.mind_params_ctxt.length())
}

///|
fn asm_find_ax2ty(
  obj : @kernel.GlobRef,
  ax2ty : @sorted_map.SortedMap[
    @kernel.GlobRef,
    @list.List[(@kernel.GlobRef, @kernel.RelContext, @kernel.Constr)],
  ],
) -> @list.List[(@kernel.GlobRef, @kernel.RelContext, @kernel.Constr)] {
  match ax2ty.get(obj) {
    Some(l) => l
    None => @list.List([])
  }
}

///|
/// [Assumptions.assumptions ?add_opaque ?add_transparent access st grs]:
/// collects all the assumptions (optionally including opaque definitions)
/// on which terms rely (together with their type). The warning of
/// [traverse] also applies.
pub fn assumptions(
  add_opaque? : Bool = false,
  add_transparent? : Bool = false,
  access : @library.IndirectAccessor,
  st : @kernel.TransparentState,
  grs : @list.List[@kernel.GlobRef],
) -> (
  @printing.TheoryAssumptions,
  @sorted_map.SortedMap[@printing.ContextObject, @kernel.Constr],
) raise {
  // Only keep the transitive dependencies
  let (_, graph, ax2ty) = traverse(access, grs)
  let mut has_impredicative_set = false
  let mut has_rewrite_rules = false
  let mut has_type_in_type = false
  let mut has_unchecked_eliminations = false
  let collect_theory_flags = (tf : @kernel.TypingFlags) => {
    if tf.impredicative_set {
      has_impredicative_set = true
    }
    if !tf.check_universes {
      has_type_in_type = true
    }
    if !tf.check_eliminations {
      has_unchecked_eliminations = true
    }
  }
  let mut accu : @sorted_map.SortedMap[@printing.ContextObject, @kernel.Constr] = @sorted_map.SortedMap::empty()
  for obj, contents in graph {
    match obj {
      VarRef(id) => {
        let decl = @library.Global::lookup_named(id)
        if decl is NLocalAssum(_, _, _) {
          let t = decl.get_type()
          accu = accu.insert(Variable(id), t)
        }
      }
      ConstRef(kn) => {
        let cb = asm_lookup_constant(kn)
        collect_theory_flags(cb.const_typing_flags)
        match cb.const_body {
          Symbol(_) => has_rewrite_rules = true
          _ => ()
        }
        if !cb.const_typing_flags.check_guarded {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(Guarded(obj), l), @kernel.mk_prop)
        }
        if !cb.const_typing_flags.check_universes {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(TypeInType(obj), l), @kernel.mk_prop)
        }
        if !cb.const_typing_flags.check_eliminations {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(
            Axiom(UncheckedEliminations(obj), l),
            @kernel.mk_prop,
          )
        }
        if cb.const_typing_flags.impredicative_set {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(ImpredicativeSet(obj), l), @kernel.mk_prop)
        }
        match cb.const_body {
          OpaqueDef(o) if contents is Some(_) && (access.access_unchecked)(o) =>
            // The body was read above, so its table is available.
            accu = accu.insert(
              Axiom(UncheckedOpaque(kn), @list.List([])),
              @kernel.mk_prop,
            )
          _ => ()
        }
        if contents is None {
          let t = asm_type_of_constant(cb)
          // An opaque constant reaches this point only when its body could
          // not be read. It is not an axiom, we just do not know what it
          // assumes.
          if @kernel.is_opaque(cb) {
            accu = accu.insert(UnreachableOpaque(kn), t)
          } else {
            let l = asm_find_ax2ty(obj, ax2ty)
            accu = accu.insert(Axiom(Constant(kn), l), t)
          }
        } else if add_opaque &&
          (
            @kernel.is_opaque(cb) ||
            !@pretyping.PrimitiveProjections::is_transparent_constant(st, kn)
          ) {
          let t = asm_type_of_constant(cb)
          accu = accu.insert(Opaque(kn), t)
        } else if add_transparent {
          let t = asm_type_of_constant(cb)
          accu = accu.insert(Transparent(kn), t)
        }
      }
      IndRef({ mind: m, .. }) | ConstructRef({ ind: { mind: m, .. }, .. }) => {
        let mind = asm_lookup_mind(m)
        collect_theory_flags(mind.mind_typing_flags)
        if !mind.mind_typing_flags.check_positive {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(Positive(m), l), @kernel.mk_prop)
        }
        if !mind.mind_typing_flags.check_guarded {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(Guarded(obj), l), @kernel.mk_prop)
        }
        if !mind.mind_typing_flags.check_universes {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(TypeInType(obj), l), @kernel.mk_prop)
        }
        if !mind.mind_typing_flags.check_eliminations {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(
            Axiom(UncheckedEliminations(obj), l),
            @kernel.mk_prop,
          )
        }
        if asm_uses_uip(mind) {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(UIP(m), l), @kernel.mk_prop)
        }
        if mind.mind_packets
          .iter()
          .any(mip => mip.mind_relies_on_indices_not_mattering) {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(IndicesNotMattering(m), l), @kernel.mk_prop)
        }
        if mind.mind_typing_flags.impredicative_set {
          let l = asm_find_ax2ty(obj, ax2ty)
          accu = accu.insert(Axiom(ImpredicativeSet(obj), l), @kernel.mk_prop)
        }
      }
    }
  }
  let theory : @printing.TheoryAssumptions = {
    has_impredicative_set,
    has_rewrite_rules,
    has_type_in_type,
    has_unchecked_eliminations,
  }
  (theory, accu)
}
