// Port of checker/mod_checking.ml: re-checking of constants, rewrite rules
// and modules of a compiled library with the kernel.
//
// Deviations:
// - [BadConstant] is a suberror.
// - Opaque proofs: [indirect_accessor] fetches the proof from the opaque
//   table of its library (check_library.mbt) with the delayed
//   substitutions, as upstream, unless its body is in the record (a proof
//   cooked by discharge, which is eager in the port: PORTING.md, Kernel:
//   Opaque proofs). The private universes (those of the record, upstream:
//   those of the table entry) are pushed when the constant is polymorphic,
//   as upstream's [PrivatePolymorphic]; a monomorphic constant's private
//   universes are part of the library's universes ([PrivateMonomorphic
//   ()]), so they must be empty: non-empty ones on a monomorphic constant
//   are upstream's [PrivatePolymorphic _, Monomorphic] case, the [assert
//   false] (an empty set cannot be told from [PrivateMonomorphic ()], see
//   [chk_opaque_universes]).
// - [Modops.compile_signature] is never called (the bytecode of
//   implementations is only compiled with -bytecode-compiler yes upstream;
//   here the VM code of constants is compiled on demand, PORTING.md,
//   Virtual machine).
// - [Partial_subst] (whose implementation is private to the kernel port) is
//   [ChkLincheck] here: only the write-once discipline matters, the values
//   are units except the number of arguments of term holes. Its errors are
//   [WriteOnceArray]'s [Invalid_argument]s (a negative size, writing a slot
//   twice, an unfilled slot).
// - [KerName.Set]/[KerName.Map] are sorted sets/maps in the HMap order of
//   [KerName] (PORTING.md, Orders); [elements]/[fold ... kn :: acc] give
//   the reverse of that order, as upstream.
// - [NewProfile.profile] wrappers are dropped (no profiler).
// - [Not_found] from [Environ.lookup_module] is an [Option].

///|
/// [axioms]
pub(all) struct Axioms {
  undef : @sorted_set.SortedSet[@kernel.KerName]
  unsafe_flags : @sorted_map.SortedMap[@kernel.KerName, UnsafeFlags]
}

///|
/// [empty_axioms]
pub let empty_axioms : Axioms = {
  undef: @sorted_set.SortedSet::empty(),
  unsafe_flags: @sorted_map.SortedMap::empty(),
}

///|
fn axioms_add_undef(c : @kernel.KerName, ax : Axioms) -> Axioms {
  { ..ax, undef: ax.undef.insert(c), }
}

///|
/// [check_flags ~isind axioms kn flags]
fn chk_check_flags(
  isind~ : @kernel.MutualInductiveBody?,
  axioms : Axioms,
  kn : @kernel.KerName,
  flags : @kernel.TypingFlags,
) -> Axioms raise {
  match flags_are_safe(isind~, flags) {
    None => axioms
    Some(flags) =>
      if axiom_free.val {
        @lib.user_err(
          @lib.str("Axioms or unsafe features found (-axiom-free)."),
        )
      } else {
        { ..axioms, unsafe_flags: axioms.unsafe_flags.insert(kn, flags), }
      }
  }
}

///|
/// [is_axiom_free env axioms]
pub fn is_axiom_free(env : @kernel.Env, axioms : Axioms) -> Bool {
  let primitive = (c : @kernel.KerName) => {
    env.is_primitive_type(@kernel.KerPair::make1(c))
  }
  !env.rewrite_rules_allowed &&
  axioms.undef.iter().all(primitive) &&
  axioms.unsafe_flags.is_empty()
}

///|
/// [check_state]: the retroknowledge registrations not yet matched with a
/// declaration of the library.
priv struct CheckState {
  st_retro : (
    @sorted_map.SortedMap[@kernel.KerPair, (Int32, @kernel.PrimInd)],
    @sorted_map.SortedMap[@kernel.KerPair, @kernel.PrimType],
  )
}

///|
fn chk_empty_state() -> CheckState {
  {
    st_retro: (@sorted_map.SortedMap::empty(), @sorted_map.SortedMap::empty()),
  }
}

///|
/// [exception BadConstant of Constant.t * Pp.t]
pub(all) suberror BadConstant {
  BadConstant(@kernel.KerPair, @lib.Pp)
}

///|
/// [!indirect_accessor o] (see the header): the body of an opaque proof
/// and its private universes.
fn chk_indirect_accessor(
  o : @kernel.OpaqueProof,
) -> (@kernel.Constr, @kernel.ContextSet) raise {
  let body = o.force((dp, i) => {
    match chk_access_opaque_table(dp, i) {
      None => None
      Some(((c, _), _)) => Some(c)
    }
  })
  match body {
    None => @lib.user_err(@lib.str("Cannot access opaque delayed proof."))
    Some(c) => {
      let (levels, constraints) = o.get_private_univs()
      (c, { levels, constraints, })
    }
  }
}

///|
fn chk_if_verbose(pp : () -> @lib.Pp) -> Unit {
  if !@lib.quiet.val {
    @lib.Feedback::msg_notice(pp())
  }
}

///|
/// [match u, cb.const_universes with ...] of [check_constant_declaration]
/// on an opaque proof whose private universes are [u] (see the header):
/// [None] for upstream's [assert false].
fn chk_opaque_universes(
  env : @kernel.Env,
  u : @kernel.ContextSet,
  univs : @kernel.Universes,
) -> @kernel.Env? raise {
  match univs {
    // [PrivateMonomorphic (), Monomorphic]
    Monomorphic => if u.is_empty() { Some(env) } else { None }
    // [PrivatePolymorphic local, Polymorphic _]
    Polymorphic(_) => Some(env.push_subgraph(u))
  }
}

///|
/// [check_constant_declaration env st kn cb] (the inner one)
fn chk_check_constant_declaration_inner(
  env : @kernel.Env,
  st : CheckState,
  kn : @kernel.KerPair,
  cb : @kernel.ConstantBody,
) -> (@kernel.PrimType?, CheckState) raise {
  chk_if_verbose(() => @lib.str("  checking cst:") + kn.print())
  let env = set_local_flags(cb.const_typing_flags, env)
  let (poly, env) = match cb.const_universes {
    // Monomorphic universes are stored at the library level, the ones in
    // const_universes should not be needed
    Monomorphic => (false, env)
    Polymorphic(auctx) => {
      let ctx = auctx.repr()
      // [env] contains De Bruijn universe variables
      env.check_ucontext(ctx)
      let env = env.push_context(ctx, strict=false)
      (true, env)
    }
  }
  ignore(poly)
  let ty = cb.const_type
  let jty = @kernel.infer_type(env, ty)
  if cb.const_relevance != jty.utj_type.relevance() {
    raise BadConstant(kn, @lib.str("incorrect const_relevance"))
  }
  let (body, env) = match cb.const_body {
    Undef(_) | Primitive(_) | Symbol(_) => (None, env)
    Def(c) => (Some(c), env)
    OpaqueDef(o) => {
      let (c, u) = chk_indirect_accessor(o)
      let env = match chk_opaque_universes(env, u, cb.const_universes) {
        Some(env) => env
        None => abort("Mod_checking.check_constant_declaration: assert false")
      }
      (Some(c), env)
    }
  }
  match body {
    Some(bd) => {
      let j = @kernel.infer(env, bd)
      if !@kernel.conv_leq(env, j.uj_type, ty) {
        @kernel.error_actual_type(env, j, ty)
      }
    }
    None => ()
  }
  let (ind_retro, cst_retro) = st.st_retro
  match cst_retro.get(kn) {
    None => (None, st)
    Some(retro) => {
      let st = { st_retro: (ind_retro, cst_retro.remove(kn)), }
      (Some(retro), st)
    }
  }
}

///|
/// [check_constant_declaration env st kn cb]
fn chk_check_constant_declaration(
  env : @kernel.Env,
  st : CheckState,
  kn : @kernel.KerPair,
  cb : @kernel.ConstantBody,
) -> (@kernel.Env, CheckState) raise {
  let (retro, st) = chk_check_constant_declaration_inner(env, st, kn, cb)
  @kernel.check_constant_alias(env, kn, cb)
  // add_constant checks const_aliasing matches kn
  let env = env.add_constant(kn, cb)
  let env = match retro {
    None => env
    // TODO: Some checking is performed by this function, but it looks too
    // lightweight
    Some(prm) => @kernel.add_retroknowledge(env, Register_type(prm, kn))
  }
  (env, st)
}

// ---------------------------------------------------------------------------
// Rewrite rules

///|
/// [Partial_subst.t] for the linearity check of rewrite rules (see the
/// header): the number of arguments of each term hole, and the qualities
/// and universes seen.
priv struct ChkLincheck {
  terms : Array[Int32?]
  quals : Array[Unit?]
  univs : Array[Unit?]
}

///|
/// [Partial_subst.make nvars] ([Array.make] fails on a negative size)
fn ChkLincheck::make(n : (Int32, Int32, Int32)) -> ChkLincheck raise {
  if n.0 < 0 || n.1 < 0 || n.2 < 0 {
    raise @clib.InvalidArgument("Array.make")
  }
  {
    terms: Array::make(n.0, None),
    quals: Array::make(n.1, None),
    univs: Array::make(n.2, None),
  }
}

///|
/// [WriteOnceArray.add i v a]
fn[A] chk_write_once(a : Array[A?], i : Int32, v : A) -> Array[A?] raise {
  guard i >= 0 && i < a.length() else {
    raise @clib.InvalidArgument("index out of bounds")
  }
  guard a[i] is None else {
    raise @clib.InvalidArgument("Tried to add duplicate in NoDupArray.")
  }
  let a = a.copy()
  a[i] = Some(v)
  a
}

///|
/// [Partial_subst.add_term i t]
fn ChkLincheck::add_term(
  self : ChkLincheck,
  i : Int32,
  t : Int32,
) -> ChkLincheck raise {
  { ..self, terms: chk_write_once(self.terms, i - 1, t), }
}

///|
/// [Partial_subst.maybe_add_quality io ()]
fn ChkLincheck::maybe_add_quality(
  self : ChkLincheck,
  io : Int32?,
) -> ChkLincheck raise {
  match io {
    None => self
    Some(i) => { ..self, quals: chk_write_once(self.quals, i, ()), }
  }
}

///|
/// [Partial_subst.maybe_add_univ io ()]
fn ChkLincheck::maybe_add_univ(
  self : ChkLincheck,
  io : Int32?,
) -> ChkLincheck raise {
  match io {
    None => self
    Some(i) => { ..self, univs: chk_write_once(self.univs, i, ()), }
  }
}

///|
/// [Partial_subst.to_arrays] (the holes profile only); a missing slot is
/// [WriteOnceArray.to_array]'s [Invalid_argument].
fn ChkLincheck::holes_profile(self : ChkLincheck) -> Array[Int32] raise {
  let res = []
  for x in self.terms {
    match x {
      Some(v) => res.push(v)
      None => raise @clib.InvalidArgument("Tried to cast non-full NoDupArray.")
    }
  }
  for x in self.quals {
    guard x is Some(_) else {
      raise @clib.InvalidArgument("Tried to cast non-full NoDupArray.")
    }
  }
  for x in self.univs {
    guard x is Some(_) else {
      raise @clib.InvalidArgument("Tried to cast non-full NoDupArray.")
    }
  }
  res
}

///|
/// [check_quality_mask env qmask lincheck]
fn chk_check_quality_mask(
  env : @kernel.Env,
  qmask : @kernel.QualityPattern,
  lincheck : ChkLincheck,
) -> ChkLincheck raise {
  match qmask {
    PQConstant(QSProp) =>
      if env.sprop_allowed() {
        lincheck
      } else {
        @kernel.error_not_allowed_sprop(env)
        lincheck
      }
    PQConstant(QProp | QType) | PQGlobal(_) => lincheck
    PQVar(qio) => lincheck.maybe_add_quality(qio)
  }
}

///|
/// [check_instance_mask env udecl umask lincheck]
fn chk_check_instance_mask(
  env : @kernel.Env,
  udecl : @kernel.Universes,
  umask : @kernel.InstanceMask,
  lincheck : ChkLincheck,
) -> ChkLincheck raise {
  match udecl {
    Monomorphic if umask.quals.is_empty() && umask.univs.is_empty() => lincheck
    Polymorphic(uctx) => {
      let mut lincheck = lincheck
      for mask in umask.quals {
        lincheck = chk_check_quality_mask(env, mask, lincheck)
      }
      for mask in umask.univs {
        lincheck = lincheck.maybe_add_univ(mask)
      }
      if (umask.quals.length(), umask.univs.length()) != uctx.size() {
        @lib.anomaly(@lib.str("Bad univ mask length."))
      }
      lincheck
    }
    _ => @lib.anomaly(@lib.str("Bad univ mask length."))
  }
}

///|
/// [get_holes_profiles env nargs ndecls lincheck el]
fn chk_get_holes_profiles(
  env : @kernel.Env,
  nargs : Int32,
  ndecls : Int32,
  lincheck : ChkLincheck,
  el : Array[@kernel.PatternElimination],
) -> ChkLincheck raise {
  let mut lincheck = lincheck
  for e in el {
    lincheck = chk_get_holes_profiles_elim(env, nargs, ndecls, lincheck, e)
  }
  lincheck
}

///|
/// [get_holes_profiles_elim]
fn chk_get_holes_profiles_elim(
  env : @kernel.Env,
  nargs : Int32,
  ndecls : Int32,
  lincheck : ChkLincheck,
  e : @kernel.PatternElimination,
) -> ChkLincheck raise {
  match e {
    PEApp(args) => {
      let mut lincheck = lincheck
      for a in args {
        lincheck = chk_get_holes_profiles_parg(env, nargs, ndecls, lincheck, a)
      }
      lincheck
    }
    PECase(ind, ret, brs) => {
      let (_, mip) = @kernel.lookup_mind_specif(env, ind)
      let mut lincheck = chk_get_holes_profiles_parg(
        env,
        nargs + mip.mind_nrealargs + 1,
        ndecls + mip.mind_nrealdecls + 1,
        lincheck,
        ret,
      )
      // [Array.fold_left3]
      guard mip.mind_consnrealargs.length() == brs.length() &&
        mip.mind_consnrealdecls.length() == brs.length() else {
        raise @clib.InvalidArgument("Array.fold_left3")
      }
      for i, br in brs {
        lincheck = chk_get_holes_profiles_parg(
          env,
          nargs + mip.mind_consnrealargs[i],
          ndecls + mip.mind_consnrealdecls[i],
          lincheck,
          br,
        )
      }
      lincheck
    }
    PEProj(proj) => {
      ignore(env.lookup_projection({ repr: proj, unfolded: false, }))
      lincheck
    }
  }
}

///|
/// [get_holes_profiles_headelim]
fn chk_get_holes_profiles_headelim(
  env : @kernel.Env,
  nargs : Int32,
  ndecls : Int32,
  lincheck : ChkLincheck,
  hel : @kernel.HeadElimination,
) -> ChkLincheck raise {
  let lincheck = chk_get_holes_profiles_head(
    env,
    nargs,
    ndecls,
    lincheck,
    hel.head,
  )
  chk_get_holes_profiles(env, nargs, ndecls, lincheck, hel.elims)
}

///|
/// [get_holes_profiles_parg]
fn chk_get_holes_profiles_parg(
  env : @kernel.Env,
  nargs : Int32,
  ndecls : Int32,
  lincheck : ChkLincheck,
  a : @kernel.PatternArgument,
) -> ChkLincheck raise {
  match a {
    EHoleIgnored => lincheck
    EHole(i) => lincheck.add_term(i, nargs)
    ERigid(hel) =>
      chk_get_holes_profiles_headelim(env, nargs, ndecls, lincheck, hel)
  }
}

///|
/// [get_holes_profiles_head]
fn chk_get_holes_profiles_head(
  env : @kernel.Env,
  nargs : Int32,
  ndecls : Int32,
  lincheck : ChkLincheck,
  h : @kernel.HeadPattern,
) -> ChkLincheck raise {
  match h {
    PHRel(n) =>
      if n <= ndecls {
        lincheck
      } else {
        @kernel.error_unbound_rel(env, n)
        lincheck
      }
    PHSymbol(c, u) => {
      let cb = env.lookup_constant(c)
      chk_check_instance_mask(env, cb.const_universes, u, lincheck)
    }
    PHConstr(c, u) => {
      let (mib, _) = @kernel.lookup_mind_specif(env, c.ind)
      chk_check_instance_mask(env, mib.mind_universes, u, lincheck)
    }
    PHInd(ind, u) => {
      let (mib, _) = @kernel.lookup_mind_specif(env, ind)
      chk_check_instance_mask(env, mib.mind_universes, u, lincheck)
    }
    PHInt(_) | PHFloat(_) | PHString(_) => lincheck
    PHSort(PSSProp) =>
      if env.sprop_allowed() {
        lincheck
      } else {
        @kernel.error_not_allowed_sprop(env)
        lincheck
      }
    PHSort(PSGlobal(_, io)) | PHSort(PSType(io)) => lincheck.maybe_add_univ(io)
    PHSort(PSQSort(qio, uio)) =>
      lincheck.maybe_add_quality(qio).maybe_add_univ(uio)
    PHSort(_) => lincheck
    PHLambda(tys, bod) => {
      let mut lincheck = lincheck
      for i, ty in tys {
        lincheck = chk_get_holes_profiles_parg(
          env,
          nargs + i,
          ndecls + i,
          lincheck,
          ty,
        )
      }
      chk_get_holes_profiles_headelim(
        env,
        nargs + tys.length(),
        ndecls + tys.length(),
        lincheck,
        bod,
      )
    }
    PHProd(tys, bod) => {
      let mut lincheck = lincheck
      for i, ty in tys {
        lincheck = chk_get_holes_profiles_parg(
          env,
          nargs + i,
          ndecls + i,
          lincheck,
          ty,
        )
      }
      chk_get_holes_profiles_parg(
        env,
        nargs + tys.length(),
        ndecls + tys.length(),
        lincheck,
        bod,
      )
    }
  }
}

///|
fn[T] chk_malformed_rhs() -> T raise {
  @lib.anomaly(@lib.str("Malformed right-hand-side substitution site"))
}

///|
/// [check_rhs env holes_profile rhs]
fn chk_check_rhs(
  holes_profile : Array[Int32],
  rhs : @kernel.Constr,
) -> Unit raise {
  chk_check_rhs_at(holes_profile, 0, rhs)
}

///|
fn chk_check_rhs_at(
  holes_profile : Array[Int32],
  i : Int32,
  c : @kernel.Constr,
) -> Unit raise {
  match c {
    App(f, args) if f is Rel(n) =>
      if n <= i {
        ()
      } else {
        if n - i > holes_profile.length() {
          chk_malformed_rhs()
        }
        let d = holes_profile[n - i - 1]
        if args.length() >= d {
          ()
        } else {
          chk_malformed_rhs()
        }
      }
    Rel(n) if n > i => {
      if n - i > holes_profile.length() {
        chk_malformed_rhs()
      }
      let d = holes_profile[n - i - 1]
      if d == 0 {
        ()
      } else {
        chk_malformed_rhs()
      }
    }
    _ => {
      let succ : (Int32) -> Int32 raise = k => k + 1
      @kernel.iter_with_binders(
        succ,
        (k, c) => chk_check_rhs_at(holes_profile, k, c),
        i,
        c,
      )
    }
  }
}

///|
/// [check_rewrite_rule env lab i (symb, rule)]
fn chk_check_rewrite_rule(
  env : @kernel.Env,
  lab : String,
  i : Int32,
  symb : @kernel.KerPair,
  rule : @kernel.MachineRewriteRule,
) -> Unit raise {
  chk_if_verbose(() => {
    @lib.str("  checking rule:") + @lib.str(lab) + @lib.str("#") + @lib.int(i)
  })
  let symb_cb = env.lookup_constant(symb)
  match symb_cb.const_body {
    Symbol(_) => ()
    _ => raise @clib.InvalidArgument("Rule defined on non-symbol")
  }
  let lincheck = ChkLincheck::make(rule.nvars)
  let lincheck = chk_check_instance_mask(
    env,
    symb_cb.const_universes,
    rule.lhs_pat.0,
    lincheck,
  )
  let lincheck = chk_get_holes_profiles(env, 0, 0, lincheck, rule.lhs_pat.1)
  let holes_profile = lincheck.holes_profile()
  chk_check_rhs(holes_profile, rule.rhs)
}

///|
/// [check_rewrite_rules_body env lab rrb]
fn chk_check_rewrite_rules_body(
  env : @kernel.Env,
  lab : String,
  rrb : @kernel.RewriteRulesBody,
) -> Unit raise {
  for i, r in rrb.rewrules_rules {
    chk_check_rewrite_rule(env, lab, i, r.0, r.1)
  }
}

// ---------------------------------------------------------------------------
// Checking modules
//
// We currently ignore the [mod_type_alg] and [typ_expr_alg] fields. The only
// delicate part is when [mod_expr] is an algebraic expression: we need to
// expand it before checking it is indeed a subtype of [mod_type].
// Fortunately, [mod_expr] cannot contain any [MEwith].

///|
type ChkSignature = @kernel.ModuleSignature

///|
/// [lookup_module mp env]
fn chk_lookup_module(
  mp : @kernel.ModPath,
  env : @kernel.Env,
) -> @kernel.GenericModuleBody raise {
  match env.lookup_module(mp) {
    Some(mb) => mb
    None => raise Failure("Unknown module: " + mp.to_string())
  }
}

///|
/// [mk_mtb sign delta]
fn chk_mk_mtb(
  sign : ChkSignature,
  delta : @kernel.DeltaResolver,
) -> @kernel.GenericModuleBody {
  @kernel.make_module_type(sign, delta)
}

///|
fn chk_check_state(
  env : @kernel.Env,
) -> (
  @kernel.UGraph,
  @kernel.UniverseCompare[@kernel.UGraph, @kernel.GraphInconsistency],
) {
  (env.universes(), @kernel.checked_universes)
}

///|
/// [check_mexpr env mse mp_mse res]
fn chk_check_mexpr(
  env : @kernel.Env,
  mse : @kernel.ModuleAlgExpr,
  mp_mse : @kernel.ModPath,
  res : @kernel.DeltaResolver,
) -> (ChkSignature, @kernel.DeltaResolver) raise {
  match mse {
    MEident(mp) => {
      let mb = chk_lookup_module(mp, env)
      let mb = @kernel.strengthen_and_subst_module_body(mp, mb, mp_mse, false)
      (@kernel.mod_type(mb), @kernel.mod_delta(mb))
    }
    MEapply(f, mp) => {
      let (sign, delta) = chk_check_mexpr(env, f, mp_mse, res)
      let (farg_id, farg_b, fbody_b) = @kernel.destr_functor(sign)
      let state = chk_check_state(env)
      ignore(@kernel.check_subtypes(state, env, mp, MPbound(farg_id), farg_b))
      let mp_delta = {
        let mb = chk_lookup_module(mp, env)
        match @kernel.mod_type(mb) {
          NoFunctor(_) => @kernel.mod_delta(mb)
          MoreFunctor(_, _, _) => @kernel.empty_delta_resolver(mp)
        }
      }
      let subst = @kernel.map_mbid(
        farg_id,
        mp,
        @kernel.of_body_delta_resolver(mp_delta),
      )
      (
        @kernel.modops_subst_signature(subst, mp_mse, fbody_b),
        @kernel.subst_codom_delta_resolver(subst, delta),
      )
    }
    MEwith(_, _) =>
      @lib.user_err(
        @lib.str("Unsupported 'with' constraint in module implementation"),
      )
  }
}

///|
/// [check_mexpression env sign mbtyp mp_mse res]
fn chk_check_mexpression(
  env : @kernel.Env,
  sign : @kernel.ModuleExpression,
  mbtyp : ChkSignature,
  mp_mse : @kernel.ModPath,
  res : @kernel.DeltaResolver,
) -> (ChkSignature, @kernel.DeltaResolver) raise {
  match sign {
    MEMoreFunctor(body) => {
      let (arg_id, mtb, mbtyp) = @kernel.destr_functor(mbtyp)
      let env1 = @kernel.add_module_parameter(arg_id, mtb, env)
      let (body, delta) = chk_check_mexpression(env1, body, mbtyp, mp_mse, res)
      (MoreFunctor(arg_id, mtb, body), delta)
    }
    MENoFunctor(me) => chk_check_mexpr(env, me, mp_mse, res)
  }
}

///|
/// [check_module env st mp mb]
fn chk_check_module(
  env : @kernel.Env,
  st : CheckState,
  mp : @kernel.ModPath,
  mb : @kernel.GenericModuleBody,
) -> CheckState raise {
  chk_if_verbose(() => {
    @lib.str("  checking module: ") + @lib.str(mp.to_string())
  })
  let delta_mb = @kernel.mod_delta(mb)
  let st = chk_check_signature(env, st, @kernel.mod_type(mb), mp, delta_mb)
  let (optsign, st) = match @kernel.mod_expr(mb) {
    Struct(reso, sign_struct) => {
      // TODO: a bit wasteful, we recheck the types of parameters twice
      let sign_struct = @kernel.annotate_struct_body(
        sign_struct,
        @kernel.mod_type(mb),
      )
      // (the bytecode of the implementation is compiled on demand)
      let st = chk_check_signature(env, st, sign_struct, mp, reso)
      (Some((sign_struct, reso)), st)
    }
    Algebraic(me) =>
      (
        Some(chk_check_mexpression(env, me, @kernel.mod_type(mb), mp, delta_mb)),
        st,
      )
    Abstract | FullStruct => (None, st)
  }
  match optsign {
    None => ()
    Some((sign, delta)) => {
      let mtb1 = chk_mk_mtb(sign, @kernel.of_body_delta_resolver(delta))
      let mtb2 = chk_mk_mtb(
        @kernel.mod_type(mb),
        @kernel.of_body_delta_resolver(delta_mb),
      )
      let state = chk_check_state(env)
      let env = @kernel.add_module(mp, @kernel.module_body_of_type(mtb1), env)
      ignore(@kernel.check_subtypes(state, env, mp, mp, mtb2))
    }
  }
  st
}

///|
/// [check_module_type env mp mty]
fn chk_check_module_type(
  env : @kernel.Env,
  mp : @kernel.ModPath,
  mty : @kernel.GenericModuleBody,
) -> Unit raise {
  chk_if_verbose(() => {
    @lib.str("  checking module type: ") + @lib.str(mp.to_string())
  })
  ignore(
    chk_check_signature(
      env,
      chk_empty_state(),
      @kernel.mod_type(mty),
      mp,
      @kernel.mod_delta(mty),
    ),
  )
}

///|
/// [check_structure_field env st mp lab res field]
fn chk_check_structure_field(
  env : @kernel.Env,
  st : CheckState,
  mp : @kernel.ModPath,
  lab : String,
  res : @kernel.DeltaResolver,
  field : @kernel.StructureFieldBody,
) -> (@kernel.Env, CheckState) raise {
  match field {
    SFBconst(cb) => {
      let kn = @kernel.KerName::make(mp, lab)
      let kn = @kernel.constant_of_delta_kn(res, kn)
      chk_check_constant_declaration(env, st, kn, cb)
    }
    SFBmind(mib) => {
      let kn = @kernel.KerName::make(mp, lab)
      let kn = @kernel.mind_of_delta_kn(res, kn)
      let (ind_retro, cst_retro) = st.st_retro
      let retro = ind_retro.get(kn)
      let st = match retro {
        None => st
        Some(_) => { st_retro: (ind_retro.remove(kn), cst_retro), }
      }
      let env1 = check_inductive(env, kn, mib, retro)
      (env1, st)
    }
    SFBmodule(msb) => {
      let mp = @kernel.ModPath::MPdot(mp, lab)
      let st = chk_check_module(env, st, mp, msb)
      (@kernel.add_module(mp, msb, env), st)
    }
    SFBmodtype(mty) => {
      let mp = @kernel.ModPath::MPdot(mp, lab)
      chk_check_module_type(env, mp, mty)
      (env.add_modtype(mp, mty), st)
    }
    SFBrules(rrb) => {
      chk_check_rewrite_rules_body(env, lab, rrb)
      (env.add_rewrite_rules(rrb.rewrules_rules), st)
    }
  }
}

///|
/// [check_signature env st sign mp_mse res]
fn chk_check_signature(
  env : @kernel.Env,
  st : CheckState,
  sign : ChkSignature,
  mp_mse : @kernel.ModPath,
  res : @kernel.DeltaResolver,
) -> CheckState raise {
  match sign {
    MoreFunctor(arg_id, mtb, body) => {
      chk_check_module_type(env, MPbound(arg_id), mtb)
      let env1 = @kernel.add_module_parameter(arg_id, mtb, env)
      chk_check_signature(env1, st, body, mp_mse, res)
    }
    NoFunctor(struc) => {
      let mut env = env
      let mut st = st
      for f in struc {
        let (env1, st1) = chk_check_structure_field(
          env,
          st,
          mp_mse,
          f.0,
          res,
          f.1,
        )
        env = env1
        st = st1
      }
      st
    }
  }
}

///|
/// [collect_module_axioms axioms mp mb]
fn chk_collect_module_axioms(
  axioms : Axioms,
  mp : @kernel.ModPath,
  mb : @kernel.GenericModuleBody,
) -> Axioms raise {
  match @kernel.mod_expr(mb) {
    Struct(_, struc) => {
      // Module with implementation separate from its type: don't produce
      // axioms from the type
      let struc = @kernel.annotate_struct_body(struc, @kernel.mod_type(mb))
      chk_collect_signature_axioms(axioms, struc, mp)
    }
    // any axioms are already declared from the modules and functors
    // involved in the application (this means an axiom in a functor is
    // reported as coming from the functor rather than from the application)
    Algebraic(_) => axioms
    Abstract | FullStruct =>
      chk_collect_signature_axioms(axioms, @kernel.mod_type(mb), mp)
  }
}

///|
/// [collect_signature_axioms axioms sign mp]
fn chk_collect_signature_axioms(
  axioms : Axioms,
  sign : ChkSignature,
  mp : @kernel.ModPath,
) -> Axioms raise {
  match sign {
    MoreFunctor(_, _, body) => chk_collect_signature_axioms(axioms, body, mp)
    NoFunctor(struc) => {
      let mut axioms = axioms
      for f in struc {
        let (lab, field) = f
        axioms = match field {
          SFBconst(cb) => {
            let kn = @kernel.KerName::make(mp, lab)
            let axioms = chk_check_flags(
              isind=None,
              axioms,
              kn,
              cb.const_typing_flags,
            )
            match cb.const_body {
              Def(_) | OpaqueDef(_) | Primitive(_) => axioms
              Undef(_) | Symbol(_) => axioms_add_undef(kn, axioms)
            }
          }
          SFBmodule(mb) => {
            let mp = @kernel.ModPath::MPdot(mp, lab)
            chk_collect_module_axioms(axioms, mp, mb)
          }
          SFBmodtype(_) => axioms
          SFBmind(mib) => {
            let kn = @kernel.KerName::make(mp, lab)
            chk_check_flags(isind=Some(mib), axioms, kn, mib.mind_typing_flags)
          }
          SFBrules(_) => axioms
        }
      }
      axioms
    }
  }
}

///|
/// [collect_library_axioms axioms lib]
pub fn collect_library_axioms(
  axioms : Axioms,
  lib : @kernel.CompiledLibrary,
) -> Axioms raise {
  chk_collect_module_axioms(
    axioms,
    MPfile(@kernel.dirpath_of_library(lib)),
    @kernel.module_of_library(lib),
  )
}

///|
/// [get_retroknowlege env retro]
fn chk_get_retroknowledge(
  env : @kernel.Env,
  retro : @list.List[@kernel.RetroAction],
) -> (
  @sorted_map.SortedMap[@kernel.KerPair, (Int32, @kernel.PrimInd)],
  @sorted_map.SortedMap[@kernel.KerPair, @kernel.PrimType],
) raise {
  let mut imap = @sorted_map.SortedMap::empty()
  let mut cmap = @sorted_map.SortedMap::empty()
  let mut extind = @sorted_map.SortedMap::empty()
  for r in retro {
    match r {
      Register_ind(prm, ind) => {
        let { mind, idx: i, } = ind
        // Tolerate redeclarations because the kernel allows it somehow
        let check_prm = (
          map : @sorted_map.SortedMap[@kernel.KerPair, (Int32, @kernel.PrimInd)],
        ) => {
          match map.get(mind) {
            None => ()
            Some((_, prm1)) =>
              if prm1 != prm {
                @lib.user_err(
                  @lib.str("Inconsistent primitive registration for inductive ") +
                  mind.print() +
                  @lib.str("."),
                )
              }
          }
        }
        check_prm(imap)
        check_prm(extind)
        // It is allowed to register inductives coming from another library,
        // so we have to account for that.
        if env.mem_mind(mind) {
          let spec = @kernel.lookup_mind_specif(env, ind)
          @kernel.check_register_ind(ind, prm, spec)
          extind = extind.insert(mind, (i, prm))
        } else {
          imap = imap.insert(mind, (i, prm))
        }
      }
      Register_type(prm, cst) => {
        guard !cmap.contains(cst) else {
          abort("Mod_checking.get_retroknowledge: assert failure")
        }
        guard !env.mem_constant(cst) else {
          abort("Mod_checking.get_retroknowledge: assert failure")
        }
        cmap = cmap.insert(cst, prm)
      }
    }
  }
  (imap, cmap)
}

///|
/// [check_module env retro mp mb]
pub fn check_module(
  env : @kernel.Env,
  retro : @list.List[@kernel.RetroAction],
  mp : @kernel.ModPath,
  mb : @kernel.GenericModuleBody,
) -> Unit raise {
  let retro = chk_get_retroknowledge(env, retro)
  let st = { st_retro: retro, }
  let { st_retro: (imap, cmap), } = chk_check_module(env, st, mp, mb)
  match (imap.iter().head(), cmap.iter().head()) {
    (None, None) => ()
    (Some((ind, _)), _) =>
      @lib.user_err(
        @lib.str("Retroknowledge registration for unknown inductive ") +
        ind.print() +
        @lib.str("."),
      )
    (None, Some((cst, _))) =>
      @lib.user_err(
        @lib.str("Retroknowledge registration for unknown constant ") +
        cst.print() +
        @lib.str("."),
      )
  }
}
