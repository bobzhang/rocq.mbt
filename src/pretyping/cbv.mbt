// Port of pretyping/cbv.ml: call-by-value normalisation.
//
// Deviations / notes:
// * [cbv_value] / [cbv_stack] are the private enums [CbvValue] /
//   [CbvStack] (same constructors as OCaml); the record of [SYMBOL] is the
//   private struct [CbvSymbol]. [cbv_infos] is the abstract struct
//   [CbvInfos].
// * [KeyTable] is a [Map] keyed by [CbvTableKey] (a wrapper of the kernel
//   [TableKey] hashed with [TableKey::hash_key], i.e. on the constant name
//   only, as in OCaml; equality is structural, see PORTING.md). The cached
//   [Declarations.constant_def] is the private enum [CbvConstDef]
//   ([CbvDef] / [CbvPrimitive] / [CbvSymbolDef] / [CbvUndef]).
// * Every function that may unfold a constant is [raise]: the body of a
//   constant is obtained with [@engine.constant_value_in], whose
//   [NotEvaluableConst] is caught (as in OCaml) and whose other errors
//   propagate. Consequently [cbv_norm] is [raise]. The [try] of
//   [cbv_value_cache] only covers the computation of the body (OCaml also
//   covers its [cbv_stack_term], which cannot raise [Not_found] /
//   [NotEvaluableConst]: nested lookups catch their own).
// * The local [exception PatternFailure] of cbv.ml is the [PatternFailure]
//   suberror of reductionops.mbt (both are private to the rewrite-rule
//   matcher). [Partial_subst.t] is [CbvPSubst]: the term part holds
//   [CbvValue]s, the quality / universe part reuses [EPSubst] of
//   reductionops.mbt. [UVars.Instance.pattern_match] is
//   [cbv_match_instance] (no evar-map normalisation of the instance, as in
//   OCaml).
// * [Primred.RedNative(VNativeEntries)] is [@kernel.red_prim] applied to
//   the record [cbv_native_entries()]; [NativeDestKO] is [None].
// * [Environ.QInd.equal] & co. are structural equalities (see
//   evaluable.mbt).
// * Upstream quirks kept on purpose: [reify_value] on a [LAMBDA] folds the
//   (outermost-first) binder list with [fold_left], and [reify_stack] on a
//   [CASE] applies the substitution to the reified scrutinee as well.

///|
/// [debug_cbv]
let debug_cbv : @lib.CDebugT = @lib.CDebug::create(name="Cbv") catch {
  _ => abort("CDebug.create Cbv")
}

///|
/// [cbv_value]
priv enum CbvValue {
  VAL(Int32, @kernel.Constr)
  STACK(Int32, CbvValue, CbvStack)
  LAMBDA(
    Int32,
    @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
    @kernel.Constr,
    @kernel.Subs[CbvValue],
  )
  PROD(
    @kernel.BinderAnnot,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Subs[CbvValue],
  )
  LETIN(
    @kernel.BinderAnnot,
    CbvValue,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Subs[CbvValue],
  )
  FIX(@kernel.Fixpoint, @kernel.Subs[CbvValue], @list.List[CbvValue])
  COFIX(@kernel.CoFixpoint, @kernel.Subs[CbvValue], @list.List[CbvValue])
  CONSTRUCT((@kernel.Constructor, @kernel.Instance), @list.List[CbvValue])
  PRIMITIVE(
    @kernel.CPrimitive,
    (@kernel.Constant, @kernel.Instance),
    @list.List[CbvValue],
  )
  ARRAY(@kernel.Instance, @kernel.Parray[CbvValue], CbvValue)
  SYMBOL(CbvSymbol)
}

///|
/// The record of [SYMBOL].
priv struct CbvSymbol {
  cst : (@kernel.Constant, @kernel.Instance)
  unfoldfix : Bool
  rules : Array[@kernel.MachineRewriteRule]
  stk : CbvStack
}

///|
/// [cbv_stack]
priv enum CbvStack {
  TOP
  APP(@list.List[CbvValue], CbvStack)
  CASE(
    @kernel.Instance,
    Array[@kernel.Constr],
    @kernel.CaseReturn,
    Array[@kernel.CaseBranch],
    @kernel.CaseInvert,
    @kernel.CaseInfo,
    @kernel.Subs[CbvValue],
    CbvStack,
  )
  PROJ(@kernel.Projection, @kernel.Relevance, CbvStack)
}

///|
/// [shift_value] (unguarded)
fn cbv_shift_value_rec(n : Int32, v : CbvValue) -> CbvValue {
  match v {
    VAL(k, t) => VAL(k + n, t)
    STACK(k, v, stk) => STACK(k + n, v, stk)
    PROD(na, t, u, s) => PROD(na, t, u, @kernel.subs_shft(n, s))
    LETIN(na, b, t, c, s) =>
      LETIN(na, cbv_shift_value_rec(n, b), t, c, @kernel.subs_shft(n, s))
    LAMBDA(nlams, ctxt, b, s) => LAMBDA(nlams, ctxt, b, @kernel.subs_shft(n, s))
    FIX(fix, s, args) =>
      FIX(
        fix,
        @kernel.subs_shft(n, s),
        args.map(a => cbv_shift_value_rec(n, a)),
      )
    COFIX(cofix, s, args) =>
      COFIX(
        cofix,
        @kernel.subs_shft(n, s),
        args.map(a => cbv_shift_value_rec(n, a)),
      )
    CONSTRUCT(c, args) => CONSTRUCT(c, args.map(a => cbv_shift_value_rec(n, a)))
    PRIMITIVE(op, c, args) =>
      PRIMITIVE(op, c, args.map(a => cbv_shift_value_rec(n, a)))
    ARRAY(u, t, ty) =>
      ARRAY(
        u,
        t.map(a => cbv_shift_value_rec(n, a)),
        cbv_shift_value_rec(n, ty),
      )
    SYMBOL(s) => SYMBOL({ ..s, stk: cbv_shift_stack(n, s.stk), })
  }
}

///|
/// [shift_stack]
fn cbv_shift_stack(n : Int32, stk : CbvStack) -> CbvStack {
  match stk {
    TOP => TOP
    APP(args, stk) =>
      APP(args.map(a => cbv_shift_value_rec(n, a)), cbv_shift_stack(n, stk))
    CASE(u, pms, c, b, iv, i, s, stk) =>
      CASE(
        u,
        pms,
        c,
        b,
        iv,
        i,
        @kernel.subs_shft(n, s),
        cbv_shift_stack(n, stk),
      )
    PROJ(p, r, stk) => PROJ(p, r, cbv_shift_stack(n, stk))
  }
}

///|
/// [shift_value]
fn cbv_shift_value(n : Int32, v : CbvValue) -> CbvValue {
  if n == 0 {
    v
  } else {
    cbv_shift_value_rec(n, v)
  }
}

///|
/// [mk_fix_subs]
fn cbv_mk_fix_subs(
  make_body : (Int32) -> CbvValue,
  n : Int32,
  env : @kernel.Subs[CbvValue],
  i : Int32,
) -> @kernel.Subs[CbvValue] {
  let mut env = env
  for j in i..<n {
    env = @kernel.subs_cons(make_body(j), env)
  }
  env
}

///|
/// [contract_fixp]
fn cbv_contract_fixp(
  env : @kernel.Subs[CbvValue],
  fix : @kernel.Fixpoint,
) -> (@kernel.Subs[CbvValue], @kernel.Constr) {
  let bds = fix.decl.bodies
  let make_body = j => FIX({ ..fix, index: j, }, env, @list.List([]))
  (cbv_mk_fix_subs(make_body, bds.length(), env, 0), bds[fix.index])
}

///|
/// [contract_cofixp]
fn cbv_contract_cofixp(
  env : @kernel.Subs[CbvValue],
  cofix : @kernel.CoFixpoint,
) -> (@kernel.Subs[CbvValue], @kernel.Constr) {
  let bds = cofix.decl.bodies
  let make_body = j => COFIX({ ..cofix, index: j, }, env, @list.List([]))
  (cbv_mk_fix_subs(make_body, bds.length(), env, 0), bds[cofix.index])
}

///|
/// [make_constr_ref]
fn cbv_make_constr_ref(
  n : Int32,
  k : @kernel.TableKey,
  t : @kernel.Constr,
) -> @kernel.Constr {
  match k {
    RelKey(p) => Rel(n + p)
    VarKey(_) => t
    ConstKey(_, _) => t
  }
}

///|
/// [stack_app]: adds an application list. Collapse APPs!
fn cbv_stack_app(appl : @list.List[CbvValue], stack : CbvStack) -> CbvStack {
  if appl.is_empty() {
    stack
  } else {
    match stack {
      APP(args, stk) => APP(appl.concat(args), stk)
      _ => APP(appl, stack)
    }
  }
}

///|
/// [stack_concat]
fn cbv_stack_concat(stk1 : CbvStack, stk2 : CbvStack) -> CbvStack {
  match stk1 {
    TOP => stk2
    APP(v, stk1) => APP(v, cbv_stack_concat(stk1, stk2))
    CASE(u, pms, c, b, iv, i, s, stk1) =>
      CASE(u, pms, c, b, iv, i, s, cbv_stack_concat(stk1, stk2))
    PROJ(p, r, stk1) => PROJ(p, r, cbv_stack_concat(stk1, stk2))
  }
}

///|
/// [mkSTACK]: merge stacks when there is no shifts in between.
fn cbv_mk_stack(v : CbvValue, stk : CbvStack) -> CbvValue {
  match (v, stk) {
    (v, TOP) => v
    (STACK(0, v0, stk0), stk) => STACK(0, v0, cbv_stack_concat(stk0, stk))
    (v, stk) => STACK(0, v, stk)
  }
}

///|
/// [KeyTable] key: [TableKey] hashed on its constant name only.
priv struct CbvTableKey(@kernel.TableKey)

///|
impl Eq for CbvTableKey with fn equal(self, other) {
  self.0.eq_key(other.0)
}

///|
impl Hash for CbvTableKey with fn hash_combine(self, hasher) {
  hasher.combine_int(self.0.hash_key())
}

///|
/// [(cbv_value, Empty.t, bool * machine_rewrite_rule list)
/// Declarations.constant_def]
priv enum CbvConstDef {
  CbvDef(CbvValue)
  CbvPrimitive(@kernel.CPrimitive)
  CbvSymbolDef(Bool, Array[@kernel.MachineRewriteRule])
  CbvUndef
}

///|
/// [cbv_infos]
struct CbvInfos {
  env : @kernel.Env
  tab : Map[CbvTableKey, CbvConstDef]
  reds : @kernel.Reds
  sigma : @engine.EvarMap
  strong : Bool
}

///|
/// [red_set_ref]
fn cbv_red_set_ref(flags : @kernel.Reds, k : @kernel.TableKey) -> Bool {
  match k {
    RelKey(_) => flags.set(@kernel.fDELTA)
    VarKey(id) => flags.set(@kernel.RedKind::VAR(id))
    ConstKey(sp, _) => flags.set(@kernel.RedKind::CONST(sp))
  }
}

///|
/// [strip_appl]: transfer application lists from a value to the stack.
fn cbv_strip_appl(head : CbvValue, stack : CbvStack) -> (CbvValue, CbvStack) {
  match head {
    FIX(fix, env, app) =>
      (FIX(fix, env, @list.List([])), cbv_stack_app(app, stack))
    COFIX(cofix, env, app) =>
      (COFIX(cofix, env, @list.List([])), cbv_stack_app(app, stack))
    CONSTRUCT(c, app) =>
      (CONSTRUCT(c, @list.List([])), cbv_stack_app(app, stack))
    PRIMITIVE(op, c, app) =>
      (PRIMITIVE(op, c, @list.List([])), cbv_stack_app(app, stack))
    LETIN(_, ..)
    | VAL(_, ..)
    | STACK(_, ..)
    | PROD(_, ..)
    | LAMBDA(_, ..)
    | ARRAY(_, ..)
    | SYMBOL(_) => (head, stack)
  }
}

///|
/// [destack]
fn cbv_destack(head : CbvValue, stack : CbvStack) -> (CbvValue, CbvStack) {
  match head {
    FIX(fix, env, app) =>
      (FIX(fix, env, @list.List([])), cbv_stack_app(app, stack))
    COFIX(cofix, env, app) =>
      (COFIX(cofix, env, @list.List([])), cbv_stack_app(app, stack))
    CONSTRUCT(c, app) =>
      (CONSTRUCT(c, @list.List([])), cbv_stack_app(app, stack))
    PRIMITIVE(op, c, app) =>
      (PRIMITIVE(op, c, @list.List([])), cbv_stack_app(app, stack))
    STACK(k, v, stk) =>
      (cbv_shift_value(k, v), cbv_stack_concat(cbv_shift_stack(k, stk), stack))
    SYMBOL(s) => (SYMBOL({ ..s, stk: TOP, }), cbv_stack_concat(s.stk, stack))
    LETIN(_, ..) | VAL(_, ..) | PROD(_, ..) | LAMBDA(_, ..) | ARRAY(_, ..) =>
      (head, stack)
  }
}

///|
/// [fixp_reducible_symb_stk]
fn cbv_fixp_reducible_symb_stk(stk : CbvStack) -> Bool {
  match stk {
    TOP => true
    APP(_, stk) => cbv_fixp_reducible_symb_stk(stk)
    CASE(_, ..) | PROJ(_, ..) => false
  }
}

///|
/// [fixp_reducible]: tests if fixpoint reduction is possible.
fn cbv_fixp_reducible(
  flgs : @kernel.Reds,
  fix : @kernel.Fixpoint,
  stk : CbvStack,
) -> Bool {
  if flgs.set(@kernel.fFIX) {
    match stk {
      APP(appl, _) =>
        match appl.nth(fix.recindxs[fix.index]) {
          None => false
          Some(CONSTRUCT(_, ..)) => true
          Some(SYMBOL({ unfoldfix: true, stk, .. })) =>
            cbv_fixp_reducible_symb_stk(stk)
          Some(_) => false
        }
      _ => false
    }
  } else {
    false
  }
}

///|
/// [cofixp_reducible]
fn cbv_cofixp_reducible(flgs : @kernel.Reds, stk : CbvStack) -> Bool {
  if flgs.set(@kernel.fCOFIX) {
    match stk {
      CASE(_, ..) | PROJ(_, ..) | APP(_, CASE(_, ..)) | APP(_, PROJ(_, ..)) =>
        true
      _ => false
    }
  } else {
    false
  }
}

// Reduction of primitives ---------------------------------------------------

///|
fn cbv_construct0(c : @kernel.Constructor) -> CbvValue {
  CONSTRUCT((c, @kernel.empty_instance), @list.List([]))
}

///|
fn cbv_int_ty(env : @kernel.Env) -> CbvValue {
  VAL(0, @kernel.mk_const(@kernel.get_int_type(env)))
}

///|
fn cbv_float_ty(env : @kernel.Env) -> CbvValue {
  VAL(0, @kernel.mk_const(@kernel.get_float_type(env)))
}

///|
/// [VNativeEntries]
fn cbv_native_entries() -> @kernel.NativeEntries[CbvValue] {
  {
    get_int: e => {
      match e {
        VAL(_, Int(i)) => Some(i)
        _ => None
      }
    },
    get_float: e => {
      match e {
        VAL(_, Float(f)) => Some(f)
        _ => None
      }
    },
    get_string: e => {
      match e {
        VAL(_, String(s)) => Some(s)
        _ => None
      }
    },
    get_parray: e => {
      match e {
        ARRAY(_, t, _) => Some((0, t))
        _ => None
      }
    },
    trivial_lift: _ => true,
    lift: (_, v) => v,
    mk_int: (_, i) => VAL(0, Int(i)),
    mk_float: (_, f) => VAL(0, Float(f)),
    mk_string: (_, s) => VAL(0, String(s)),
    mk_bool: (env, b) => {
      let (ct, cf) = @kernel.get_bool_constructors(env)
      cbv_construct0(if b { ct } else { cf })
    },
    mk_carry: (env, b, e) => {
      let (c0, c1) = @kernel.get_carry_constructors(env)
      CONSTRUCT(
        (if b { c1 } else { c0 }, @kernel.empty_instance),
        @list.List([cbv_int_ty(env), e]),
      )
    },
    mk_int_pair: (env, e1, e2) => {
      let int_ty = cbv_int_ty(env)
      let c = @kernel.get_pair_constructor(env)
      CONSTRUCT(
        (c, @kernel.empty_instance),
        @list.List([int_ty, int_ty, e1, e2]),
      )
    },
    mk_float_int_pair: (env, f, i) => {
      let float_ty = cbv_float_ty(env)
      let int_ty = cbv_int_ty(env)
      let c = @kernel.get_pair_constructor(env)
      CONSTRUCT(
        (c, @kernel.empty_instance),
        @list.List([float_ty, int_ty, f, i]),
      )
    },
    mk_lt: env => cbv_construct0(@kernel.get_cmp_constructors(env).1),
    mk_eq: env => cbv_construct0(@kernel.get_cmp_constructors(env).0),
    mk_gt: env => cbv_construct0(@kernel.get_cmp_constructors(env).2),
    mk_flt: env => cbv_construct0(@kernel.get_f_cmp_constructors(env).1),
    mk_feq: env => cbv_construct0(@kernel.get_f_cmp_constructors(env).0),
    mk_fgt: env => cbv_construct0(@kernel.get_f_cmp_constructors(env).2),
    mk_fnot_comparable: env => {
      cbv_construct0(@kernel.get_f_cmp_constructors(env).3)
    },
    mk_pnormal: env => cbv_construct0(@kernel.get_f_class_constructors(env)[0]),
    mk_nnormal: env => cbv_construct0(@kernel.get_f_class_constructors(env)[1]),
    mk_psubn: env => cbv_construct0(@kernel.get_f_class_constructors(env)[2]),
    mk_nsubn: env => cbv_construct0(@kernel.get_f_class_constructors(env)[3]),
    mk_pzero: env => cbv_construct0(@kernel.get_f_class_constructors(env)[4]),
    mk_nzero: env => cbv_construct0(@kernel.get_f_class_constructors(env)[5]),
    mk_pinf: env => cbv_construct0(@kernel.get_f_class_constructors(env)[6]),
    mk_ninf: env => cbv_construct0(@kernel.get_f_class_constructors(env)[7]),
    mk_nan: env => cbv_construct0(@kernel.get_f_class_constructors(env)[8]),
    mk_array: (_, u, t, ty) => ARRAY(u, t, ty),
  }
}

///|
/// [debug_pr_key]
fn cbv_debug_pr_key(k : @kernel.TableKey) -> @lib.Pp {
  match k {
    ConstKey(sp, _) => sp.print()
    VarKey(id) => @lib.str(id)
    RelKey(n) => @lib.str("REL_") + @lib.int(n)
  }
}

///|
fn cbv_map_of_list(
  f : (CbvValue) -> @kernel.Constr raise?,
  l : @list.List[CbvValue],
) -> Array[@kernel.Constr] raise? {
  let a = []
  for v in l {
    a.push(f(v))
  }
  a
}

///|
/// [map_invert]
fn cbv_map_invert(
  f : (@kernel.Constr) -> @kernel.Constr raise?,
  iv : @kernel.CaseInvert,
) -> @kernel.CaseInvert raise? {
  match iv {
    NoInvert => NoInvert
    CaseInvert(indices) => CaseInvert(indices.map(f))
  }
}

///|
/// [reify_stack]
fn cbv_reify_stack(t : @kernel.Constr, stk : CbvStack) -> @kernel.Constr {
  match stk {
    TOP => t
    APP(args, st) =>
      cbv_reify_stack(
        @kernel.mk_app(t, cbv_map_of_list(cbv_reify_value, args)),
        st,
      )
    CASE(u, pms, ty, br, iv, ci, env, st) =>
      cbv_reify_stack(cbv_apply_env(env, Case(ci, u, pms, ty, iv, t, br)), st)
    PROJ(p, r, st) => cbv_reify_stack(Proj(p, r, t), st)
  }
}

///|
/// [reify_value]: reduction under binders.
fn cbv_reify_value(v : CbvValue) -> @kernel.Constr {
  match v {
    VAL(n, t) => @kernel.lift(n, t)
    STACK(0, v, stk) => cbv_reify_stack(cbv_reify_value(v), stk)
    STACK(n, v, stk) =>
      @kernel.lift(n, cbv_reify_stack(cbv_reify_value(v), stk))
    PROD(na, t, u, env) => cbv_apply_env(env, Prod(na, t, u))
    LETIN(na, b, t, c, env) =>
      cbv_apply_env(env, LetIn(na, cbv_reify_value(b), t, c))
    LAMBDA(_, ctxt, b, env) =>
      cbv_apply_env(env, ctxt.fold(init=b, (c, p) => Lambda(p.0, p.1, c)))
    FIX(fix, env, args) =>
      @kernel.mk_app(
        cbv_apply_env(env, Fix(fix)),
        cbv_map_of_list(cbv_reify_value, args),
      )
    COFIX(cofix, env, args) =>
      @kernel.mk_app(
        cbv_apply_env(env, CoFix(cofix)),
        cbv_map_of_list(cbv_reify_value, args),
      )
    CONSTRUCT(c, args) =>
      @kernel.mk_app(
        Construct(c.0, c.1),
        cbv_map_of_list(cbv_reify_value, args),
      )
    PRIMITIVE(_, c, args) =>
      @kernel.mk_app(Const(c.0, c.1), cbv_map_of_list(cbv_reify_value, args))
    ARRAY(u, t, ty) => {
      let (t, def) = t.to_array()
      Array(
        u,
        t.map(cbv_reify_value),
        cbv_reify_value(def),
        cbv_reify_value(ty),
      )
    }
    SYMBOL(s) => cbv_reify_stack(Const(s.cst.0, s.cst.1), s.stk)
  }
}

///|
/// [apply_env]
fn cbv_apply_env(
  env : @kernel.Subs[CbvValue],
  t : @kernel.Constr,
) -> @kernel.Constr {
  match t {
    Rel(i) =>
      match @kernel.expand_rel(i, env) {
        Ok((k, v)) => cbv_reify_value(cbv_shift_value(k, v))
        Err((k, _)) => Rel(k)
      }
    // (not in upstream: deep applications by a loop)
    App(_) => @kernel.map_app_spine(t, c => cbv_apply_env(env, c))
    _ =>
      @kernel.map_with_binders(e => @kernel.subs_lift(e), cbv_apply_env, env, t)
  }
}

///|
/// [apply_env_context]
fn cbv_apply_env_context(
  e : @kernel.Subs[CbvValue],
  ctx : @list.List[@kernel.RelDecl],
) -> @list.List[@kernel.RelDecl] {
  fn subst_context(
    ctx : @list.List[@kernel.RelDecl],
  ) -> (@kernel.Subs[CbvValue], @list.List[@kernel.RelDecl]) {
    match ctx {
      Empty => (e, @list.List([]))
      More(LocalAssum(na, ty), tail=ctx) => {
        let (e, ctx) = subst_context(ctx)
        let ty = cbv_apply_env(e, ty)
        (@kernel.subs_lift(e), ctx.prepend(LocalAssum(na, ty)))
      }
      More(LocalDef(na, bdy, ty), tail=ctx) => {
        let (e, ctx) = subst_context(ctx)
        let ty = cbv_apply_env(e, ty)
        let bdy = cbv_apply_env(e, bdy)
        (@kernel.subs_lift(e), ctx.prepend(LocalDef(na, bdy, ty)))
      }
    }
  }

  subst_context(ctx).1
}

///|
/// [strip_app]
fn cbv_strip_app(s : CbvStack) -> CbvStack {
  match s {
    APP(args, st) => APP(args, cbv_strip_app(st))
    _ => TOP
  }
}

///|
/// [expand_branch]
fn cbv_expand_branch(
  env : @kernel.Env,
  u : @kernel.Instance,
  pms : Array[@kernel.Constr],
  c : @kernel.Constructor,
  br : Array[@kernel.CaseBranch],
) -> @kernel.RelContext {
  let i = c.idx
  let nas = br[i - 1].names
  let (mib, mip) = @kernel.lookup_mind_specif(env, c.ind)
  let paramdecl = @kernel.subst_instance_context(u, mib.mind_params_ctxt)
  let paramsubst = @kernel.subst_of_rel_context_instance(paramdecl, pms)
  let (ctx, _) = mip.mind_nf_lc[i - 1]
  let ctx = ctx.firstn(mip.mind_consnrealdecls[i - 1])
  @kernel.instantiate_context(u, paramsubst, nas, ctx)
}

///|
/// [cbv_subst_of_rel_context_instance_list]
fn cbv_subst_of_rel_context_instance_list(
  mkclos : (@kernel.Subs[CbvValue], @kernel.Constr) -> CbvValue raise,
  sign : @kernel.RelContext,
  args : @list.List[CbvValue],
  env : @kernel.Subs[CbvValue],
) -> @kernel.Subs[CbvValue] raise {
  let mut subst = env
  let mut l = args
  for d in sign.oldest_first() {
    match (d, l) {
      (LocalAssum(_), More(a, tail=args)) => {
        subst = @kernel.subs_cons(a, subst)
        l = args
      }
      (LocalDef(_, c, _), _) =>
        subst = @kernel.subs_cons(mkclos(subst, c), subst)
      _ => abort("Instance and signature do not match.")
    }
  }
  guard l.is_empty() else { abort("Instance and signature do not match.") }
  subst
}

// The main recursive functions ----------------------------------------------
//
// Go under applications and cases/projections (pushed in the stack),
// expand head constants or substitued de Bruijn, and try to a make a
// constructor, a lambda or a fixp appear in the head. If not, it is a value
// and is completely computed here. The head redexes are NOT reduced:
// the function returns the pair of a cbv_value and its stack.
// Invariant: if the result of norm_head is CONSTRUCT or (CO)FIX, its last
// argument is []. Because we must put all the applied terms in the stack.

///|
/// [norm_head]
fn cbv_norm_head_node(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  t : @kernel.Constr,
  stack : CbvStack,
) -> (CbvValue, CbvStack) raise {
  // (the cases of applications, matches, casts, projections, let-ins and
  // defined evars are those of [cbv_run], which does not call this
  // function on them)
  match t {
    App(head, args) => {
      let (rem, stack) = match stack {
        APP(nargs, stack) => (nargs, stack)
        _ => (@list.List([]), stack)
      }
      let mut accu = rem
      for i = args.length() - 1; i >= 0; i = i - 1 {
        accu = accu.prepend(cbv_stack_term(info, TOP, env, args[i]))
      }
      cbv_norm_head(info, env, head, APP(accu, stack))
    }
    Case(ci, u, pms, p, iv, c, v) =>
      cbv_norm_head(info, env, c, CASE(u, pms, p, v, iv, ci, env, stack))
    Cast(ct, _, _) => cbv_norm_head(info, env, ct, stack)
    Proj(p, r, c) => {
      let p2 = if info.reds.set(@kernel.RedKind::PROJ(p.repr)) {
        p.unfold()
      } else {
        p
      }
      cbv_norm_head(info, env, c, PROJ(p2, r, stack))
    }
    Rel(i) =>
      match @kernel.expand_rel(i, env) {
        Ok((0, v)) => cbv_strip_appl(v, stack)
        Ok((n, v)) => cbv_strip_appl(cbv_shift_value(n, v), stack)
        Err((n, None)) => (VAL(0, Rel(n)), stack)
        Err((n, Some(p))) =>
          cbv_norm_head_ref(n - p, info, env, stack, RelKey(p), t)
      }
    Var(id) => cbv_norm_head_ref(0, info, env, stack, VarKey(id), t)
    Const(kn, u) => {
      reduction_effect_hook(info.env, info.sigma, kn, () => {
        cbv_reify_stack(t, cbv_strip_app(stack))
      })
      cbv_norm_head_ref(0, info, env, stack, ConstKey(kn, u), t)
    }
    LetIn(na, b, u, c) =>
      // zeta means letin are contracted; delta without zeta means we
      // allow bindings but leave let's in place
      if info.reds.set(@kernel.fZETA) {
        // New rule: for Cbv, Delta does not apply to locally bound variables
        let env2 = @kernel.subs_cons(cbv_stack_term(info, TOP, env, b), env)
        cbv_norm_head(info, env2, c, stack)
      } else {
        // Note: we may also consider a commutative cut!
        (LETIN(na, cbv_stack_term(info, TOP, env, b), u, c, env), stack)
      }
    Evar(e, args) =>
      match info.sigma.existential_opt_value0((e, args)) {
        Some(c) => cbv_norm_head(info, env, c, stack)
        None => {
          let ev2 = @engine.map_existential(
            info.sigma,
            c => cbv_apply_env(env, c),
            (e, args),
          )
          (VAL(0, @engine.mk_evar(ev2)), stack)
        }
      }
    // non-neutral cases
    Lambda(_) => {
      let (ctxt, b) = @kernel.decompose_lambda(t)
      (LAMBDA(ctxt.length(), ctxt.rev(), b, env), stack)
    }
    Fix(fix) => (FIX(fix, env, @list.List([])), stack)
    CoFix(cofix) => (COFIX(cofix, env, @list.List([])), stack)
    Construct(c, u) => (CONSTRUCT((c, u), @list.List([])), stack)
    Array(u, t, def, ty) => {
      let ty = cbv_stack_term(info, TOP, env, ty)
      let len = t.length()
      let def = cbv_stack_term(info, TOP, env, def)
      let t = @kernel.Parray::init(
        len.to_int64(),
        i => cbv_stack_term(info, TOP, env, t[i]),
        def,
      )
      (ARRAY(u, t, ty), stack)
    }
    // neutral cases
    Sort(_) | Meta(_) | Ind(_) | Int(_) | Float(_) | String(_) =>
      (VAL(0, t), stack)
    Prod(na, t, u) => (PROD(na, t, u, env), stack)
  }
}

///|
/// [norm_head_ref]
fn cbv_norm_head_ref(
  k : Int32,
  info : CbvInfos,
  _env : @kernel.Subs[CbvValue],
  stack : CbvStack,
  normt : @kernel.TableKey,
  t : @kernel.Constr,
) -> (CbvValue, CbvStack) raise {
  if cbv_red_set_ref(info.reds, normt) {
    match cbv_value_cache(info, normt) {
      CbvDef(body) => {
        debug_cbv(() => @lib.str("Unfolding ") + cbv_debug_pr_key(normt))
        cbv_strip_appl(cbv_shift_value(k, body), stack)
      }
      CbvPrimitive(op) => {
        let c = match normt {
          ConstKey(c, u) => (c, u)
          RelKey(_) | VarKey(_) => abort("assert false")
        }
        (PRIMITIVE(op, c, @list.List([])), stack)
      }
      CbvSymbolDef(unfoldfix, rules) => {
        guard k == 0 else { abort("assert failure: k = 0") }
        let cst = match normt {
          ConstKey(c, u) => (c, u)
          RelKey(_) | VarKey(_) => abort("assert false")
        }
        (SYMBOL({ cst, unfoldfix, rules, stk: TOP, }), stack)
      }
      CbvUndef => {
        debug_cbv(() => @lib.str("Not unfolding ") + cbv_debug_pr_key(normt))
        (VAL(0, cbv_make_constr_ref(k, normt, t)), stack)
      }
    }
  } else {
    debug_cbv(() => @lib.str("Not unfolding ") + cbv_debug_pr_key(normt))
    (VAL(0, cbv_make_constr_ref(k, normt, t)), stack)
  }
}

///|
/// [cbv_stack_term] performs weak reduction on constr t under the subs
/// env, with context stack, i.e. ([env]t stack). First computes weak
/// head normal form of t and checks if a redex appears with the stack.
/// If so, recursive call to reach the real head normal form. If not,
/// we build a value.
fn cbv_stack_term(
  info : CbvInfos,
  stack : CbvStack,
  env : @kernel.Subs[CbvValue],
  t : @kernel.Constr,
) -> CbvValue raise {
  guard cbv_run(info, CbvMHead(env, t, stack), [CbvKValue(env)]) is CbvRValue(v) else {
    abort("cbv_stack_term")
  }
  v
}

///|
/// [norm_head info env t stack]: the weak head normal form of [t] under
/// [env], with its stack (see [cbv_run]).
fn cbv_norm_head(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  t : @kernel.Constr,
  stack : CbvStack,
) -> (CbvValue, CbvStack) raise {
  guard cbv_run(info, CbvMHead(env, t, stack), []) is CbvRPair(p) else {
    abort("cbv_norm_head")
  }
  p
}

///|
/// [cbv_stack_value info env vs] (see [cbv_stack_value_step] and [cbv_run]).
fn cbv_stack_value(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  vs : (CbvValue, CbvStack),
) -> CbvValue raise {
  guard cbv_run(info, CbvMValue(env, vs), []) is CbvRValue(v) else {
    abort("cbv_stack_value")
  }
  v
}

///|
/// A step of [cbv_stack_value]: its value, or the [norm_head] of a term
/// (under an environment, with a stack) to go on with.
priv enum CbvStep {
  CbvDone(CbvValue)
  CbvHead(@kernel.Subs[CbvValue], @kernel.Constr, CbvStack)
}

///|
/// A state of [cbv_run]: [norm_head env t stack]; [stack_value env vs];
/// a result of [norm_head] or a value, for the continuation.
priv enum CbvMState {
  CbvMHead(@kernel.Subs[CbvValue], @kernel.Constr, CbvStack)
  CbvMValue(@kernel.Subs[CbvValue], (CbvValue, CbvStack))
  CbvMPair((CbvValue, CbvStack))
  CbvMRet(CbvValue)
}

///|
/// A continuation of [cbv_run]: [stack_value env] of the result of
/// [norm_head] ([cbv_stack_term]); the arguments of an application, from
/// right to left: the value received is that of argument [i], [accu] has
/// the values of the next ones (and of the arguments of the stack); the
/// body of a let-in, under its value (zeta); a let-in kept, with its value.
priv enum CbvK {
  CbvKValue(@kernel.Subs[CbvValue])
  CbvKArgs(
    @kernel.Subs[CbvValue],
    @kernel.Constr,
    Array[@kernel.Constr],
    Int32,
    @list.List[CbvValue],
    CbvStack,
  )
  CbvKLetIn(@kernel.Subs[CbvValue], @kernel.Constr, CbvStack)
  CbvKLetInKept(
    @kernel.BinderAnnot,
    @kernel.Constr,
    @kernel.Constr,
    @kernel.Subs[CbvValue],
    CbvStack,
  )
}

///|
/// The result of [cbv_run]: a result of [norm_head] or a value.
priv enum CbvResult {
  CbvRPair((CbvValue, CbvStack))
  CbvRValue(CbvValue)
}

///|
/// [norm_head], [cbv_stack_term] and [cbv_stack_value]. Not as upstream,
/// where they call each other (in tail position, except for the arguments
/// of applications and let-ins, evaluated by recursive calls of
/// [cbv_stack_term]): here they are a machine whose continuations are in
/// [ks], so that deep terms (unary numbers, lists) and deep call-by-value
/// recursions do not exhaust a small stack (a browser's). The reductions
/// are the same, in the same order (the arguments of an application from
/// right to left).
fn cbv_run(
  info : CbvInfos,
  st : CbvMState,
  ks : Array[CbvK],
) -> CbvResult raise {
  for st = st {
    @lib.Control::check_for_interrupt()
    match st {
      CbvMHead(env, t, stack) =>
        match t {
          App(head, args) => {
            let (rem, stack) = match stack {
              APP(nargs, stack) => (nargs, stack)
              _ => (@list.List([]), stack)
            }
            let n = args.length()
            if n == 0 {
              continue CbvMHead(env, head, APP(rem, stack))
            }
            ks.push(CbvKArgs(env, head, args, n - 1, rem, stack))
            ks.push(CbvKValue(env))
            continue CbvMHead(env, args[n - 1], TOP)
          }
          Case(ci, u, pms, p, iv, c, v) =>
            continue CbvMHead(env, c, CASE(u, pms, p, v, iv, ci, env, stack))
          Cast(ct, _, _) => continue CbvMHead(env, ct, stack)
          Proj(p, r, c) => {
            let p2 = if info.reds.set(@kernel.RedKind::PROJ(p.repr)) {
              p.unfold()
            } else {
              p
            }
            continue CbvMHead(env, c, PROJ(p2, r, stack))
          }
          LetIn(na, b, u, c) => {
            // zeta means letin are contracted; delta without zeta means we
            // allow bindings but leave let's in place
            if info.reds.set(@kernel.fZETA) {
              // New rule: for Cbv, Delta does not apply to locally bound
              // variables
              ks.push(CbvKLetIn(env, c, stack))
            } else {
              // Note: we may also consider a commutative cut!
              ks.push(CbvKLetInKept(na, u, c, env, stack))
            }
            ks.push(CbvKValue(env))
            continue CbvMHead(env, b, TOP)
          }
          Evar(e, args) =>
            match info.sigma.existential_opt_value0((e, args)) {
              Some(c) => continue CbvMHead(env, c, stack)
              None => continue CbvMPair(cbv_norm_head_node(info, env, t, stack))
            }
          _ => continue CbvMPair(cbv_norm_head_node(info, env, t, stack))
        }
      CbvMPair(p) =>
        match ks.pop() {
          None => break CbvRPair(p)
          Some(CbvKValue(env)) => continue CbvMValue(env, p)
          Some(_) => abort("cbv_run: a value is expected")
        }
      CbvMValue(env, vs) =>
        match cbv_stack_value_step(info, env, vs) {
          CbvDone(v) => continue CbvMRet(v)
          CbvHead(env, t, stk) => {
            ks.push(CbvKValue(env))
            continue CbvMHead(env, t, stk)
          }
        }
      CbvMRet(v) =>
        match ks.pop() {
          None => break CbvRValue(v)
          Some(CbvKArgs(env, head, args, i, accu, stack)) => {
            let accu = accu.prepend(v)
            if i > 0 {
              ks.push(CbvKArgs(env, head, args, i - 1, accu, stack))
              ks.push(CbvKValue(env))
              continue CbvMHead(env, args[i - 1], TOP)
            }
            continue CbvMHead(env, head, APP(accu, stack))
          }
          Some(CbvKLetIn(env, c, stack)) =>
            continue CbvMHead(@kernel.subs_cons(v, env), c, stack)
          Some(CbvKLetInKept(na, u, c, env, stack)) =>
            continue CbvMPair((LETIN(na, v, u, c, env), stack))
          Some(CbvKValue(_)) =>
            abort("cbv_run: a result of norm_head is expected")
        }
    }
  }
}

///|
/// [cbv_stack_value]
///
/// Upstream's [cbv_stack_term] and [cbv_stack_value] call each other in
/// tail position, once per reduction step (constant stack in OCaml).
/// MoonBit does not eliminate mutual tail calls: here [cbv_stack_value] is
/// a loop, and its tail calls [cbv_stack_term info stk env t] (that is,
/// [cbv_stack_value info env (norm_head info env t stk)]) and
/// [cbv_stack_value info env vs] go round it.
fn cbv_stack_value_step(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  vs : (CbvValue, CbvStack),
) -> CbvStep raise {
  let cur_env = env
  let mut vs = vs
  while true {
    @lib.Control::check_for_interrupt()
    match vs {
      // a lambda meets an application -> BETA
      (LAMBDA(nlams, ctxt, b, env), APP(args, stk)) if info.reds.set(
          @kernel.fBETA,
        ) => {
        let mut env = env
        let mut lams = nlams
        let mut args = args
        while lams != 0 {
          match args {
            Empty => {
              let ctxt2 = ctxt.drop(nlams - lams)
              return CbvDone(LAMBDA(lams, ctxt2, b, env))
            }
            More(v, tail=rest) => {
              env = @kernel.subs_cons(v, env)
              lams = lams - 1
              args = rest
            }
          }
        }
        let stk = if args.is_empty() { stk } else { APP(args, stk) }
        return CbvHead(env, b, stk)
      }
      // a Fix applied enough -> IOTA
      (FIX(fix, env, Empty), stk) if cbv_fixp_reducible(info.reds, fix, stk) => {
        let (envf, redfix) = cbv_contract_fixp(env, fix)
        return CbvHead(envf, redfix, stk)
      }
      // constructor guard satisfied or Cofix in a Case -> IOTA
      (COFIX(cofix, env, Empty), stk) if cbv_cofixp_reducible(info.reds, stk) => {
        let (envf, redfix) = cbv_contract_cofixp(env, cofix)
        return CbvHead(envf, redfix, stk)
      }
      // constructor in a Case -> IOTA
      (CONSTRUCT((c, _), Empty), APP(args, CASE(u, pms, _, br, _, ci, env, stk))
      ) if info.reds.set(@kernel.fMATCH) => {
        let n = c.idx
        let cargs = args.drop(ci.npar)
        let env = if ci.cstr_ndecls[n - 1] == ci.cstr_nargs[n - 1] {
          // no lets
          cargs.fold(init=env, (accu, v) => @kernel.subs_cons(v, accu))
        } else {
          let mkclos = (env, c) => cbv_stack_term(info, TOP, env, c)
          let ctx = cbv_expand_branch(info.env, u, pms, c, br)
          cbv_subst_of_rel_context_instance_list(mkclos, ctx, cargs, env)
        }
        return CbvHead(env, br[n - 1].body, stk)
      }
      // constructor of arity 0 in a Case -> IOTA
      (CONSTRUCT((c, _), Empty), CASE(u, pms, _, br, _, ci, env, stk)) if info.reds.set(
          @kernel.fMATCH,
        ) => {
        let n = c.idx
        let env = if ci.cstr_ndecls[n - 1] == ci.cstr_nargs[n - 1] {
          // no lets
          env
        } else {
          let mkclos = (env, c) => cbv_stack_term(info, TOP, env, c)
          let ctx = cbv_expand_branch(info.env, u, pms, c, br)
          cbv_subst_of_rel_context_instance_list(
            mkclos,
            ctx,
            @list.List([]),
            env,
          )
        }
        return CbvHead(env, br[n - 1].body, stk)
      }
      // constructor in a Projection -> IOTA
      (CONSTRUCT(_, Empty), APP(args, PROJ(p, _, stk))) if info.reds.set(
          @kernel.fMATCH,
        ) &&
        p.unfolded => {
        let arg = match args.nth(p.npars() + p.arg()) {
          Some(a) => a
          None => raise Failure("nth")
        }
        vs = cbv_strip_appl(arg, stk)
      }
      // may be reduced later by application
      (FIX(fix, env, Empty), APP(appl, TOP)) =>
        return CbvDone(FIX(fix, env, appl))
      (COFIX(cofix, env, Empty), APP(appl, TOP)) =>
        return CbvDone(COFIX(cofix, env, appl))
      (CONSTRUCT(c, Empty), APP(appl, TOP)) =>
        return CbvDone(CONSTRUCT(c, appl))
      // primitive apply to arguments
      (PRIMITIVE(op, c, Empty), APP(appl, stk)) => {
        let nargs = op.arity()
        if appl.length() >= nargs {
          let args = appl.take(nargs)
          let appl = appl.drop(nargs)
          let stk = if appl.is_empty() { stk } else { cbv_stack_app(appl, stk) }
          match
            @kernel.red_prim(
              cbv_native_entries(),
              info.env,
              op,
              c.1,
              args.to_array(),
            ) {
            Some(CONSTRUCT(c, args)) =>
              // args must be moved to the stack to allow future reductions
              vs = (CONSTRUCT(c, @list.List([])), cbv_stack_app(args, stk))
            Some(v) => vs = (v, stk)
            None => return CbvDone(cbv_mk_stack(PRIMITIVE(op, c, args), stk))
          }
        } else {
          // partial application
          guard stk is TOP else { abort("assert failure: stk = TOP") }
          return CbvDone(PRIMITIVE(op, c, appl))
        }
      }
      (SYMBOL(s), stk2) => {
        let stk = cbv_stack_concat(s.stk, stk2)
        // the call is inside the handler's scope, not a tail call
        return CbvDone(
          try {
            let (rhs, stack) = cbv_apply_rules(
              info,
              cur_env,
              s.cst.1,
              s.rules,
              stk,
            )
            cbv_stack_value(info, cur_env, cbv_destack(rhs, stack))
          } catch {
            PatternFailure => SYMBOL({ ..s, stk, })
            e => raise e
          },
        )
      }
      // definitely a value
      (head, stk) => return CbvDone(cbv_mk_stack(head, stk))
    }
  }
  panic()
}

///|
/// [cbv_value_cache]
fn cbv_value_cache(
  info : CbvInfos,
  ref_ : @kernel.TableKey,
) -> CbvConstDef raise {
  let key = CbvTableKey(ref_)
  match info.tab.get(key) {
    Some(v) => v
    None => {
      let body : Result[@kernel.Constr, CbvConstDef] = match ref_ {
        RelKey(n) =>
          match info.env.lookup_rel_opt(n) {
            Some(LocalDef(_, c, _)) => Ok(@kernel.lift(n, c))
            Some(LocalAssum(_)) | None => Err(CbvUndef)
          }
        VarKey(id) =>
          match info.env.lookup_named(id) {
            Some(NLocalDef(_, _, c, _)) => Ok(c)
            Some(NLocalAssum(_)) | None => Err(CbvUndef)
          }
        ConstKey(cst, u) =>
          try
            @engine.constant_value_in(
              info.env,
              info.sigma,
              (cst, @engine.EInstance::make(u)),
            )
          catch {
            @kernel.NotEvaluableConst(IsPrimitive(_, op)) =>
              Err(CbvPrimitive(op))
            @kernel.NotEvaluableConst(HasRules(_, b, r)) =>
              Err(CbvSymbolDef(b, r))
            @kernel.NotEvaluableConst(_) => Err(CbvUndef)
            e => raise e
          } noraise {
            c => Ok(c)
          }
      }
      let v = match body {
        Ok(body) => CbvDef(cbv_stack_term(info, TOP, @kernel.subs_id(0), body))
        Err(d) => d
      }
      info.tab.set(key, v)
      v
    }
  }
}

///|
/// [it_mkLambda_or_LetIn] of cbv.ml (on a context innermost-first).
fn cbv_it_mk_lambda_or_letin(
  info : CbvInfos,
  ctx : @list.List[@kernel.RelDecl],
  t : CbvValue,
) -> CbvValue raise {
  match ctx.rev() {
    Empty => t
    More(LocalAssum(n, ty), tail=ctx) => {
      // List.map_until
      let assums = []
      let mut rest = ctx
      while rest is More(LocalAssum(n, ty), tail=r) {
        assums.push((n, ty))
        rest = r
      }
      let assums = @list.List(assums).prepend((n, ty))
      LAMBDA(
        assums.length(),
        assums,
        @kernel.it_mk_lambda_or_letin(cbv_reify_value(t), { decls: rest.rev(), }),
        @kernel.subs_id(0),
      )
    }
    More(LocalDef(_), tail=_) =>
      cbv_stack_term(
        info,
        TOP,
        @kernel.subs_id(0),
        @kernel.it_mk_lambda_or_letin(cbv_reify_value(t), { decls: ctx, }),
      )
  }
}

///|
/// [Partial_subst.t] with [cbv_value] terms.
priv struct CbvPSubst {
  terms : Array[CbvValue?]
  qu : EPSubst
}

///|
fn cbv_psubst_make(n : (Int32, Int32, Int32)) -> CbvPSubst {
  { terms: Array::make(n.0, None), qu: epsubst_make((0, n.1, n.2)), }
}

///|
fn CbvPSubst::add_term(self : CbvPSubst, i : Int32, t : CbvValue) -> CbvPSubst {
  { ..self, terms: epsubst_write_once(self.terms, i - 1, t), }
}

///|
/// [match_instance] ([UVars.Instance.pattern_match])
fn cbv_match_instance(
  mask : @kernel.InstanceMask,
  u : @kernel.Instance,
  psubst : CbvPSubst,
) -> CbvPSubst raise {
  guard mask.univs.length() == u.univs.length() &&
    mask.quals.length() == u.quals.length() else {
    raise @clib.InvalidArgument("Array.fold_left2")
  }
  let mut s = psubst.qu
  for i, m in mask.univs {
    s = s.maybe_add_univ(m, u.univs[i])
  }
  for i, m in mask.quals {
    match equality_pattern_match(m, u.quals[i], s) {
      Some(s2) => s = s2
      None => raise PatternFailure
    }
  }
  { ..psubst, qu: s, }
}

///|
/// [match_sort]
fn cbv_match_sort(
  ps : @kernel.SortPattern,
  s : @kernel.Sort,
  psubst : CbvPSubst,
) -> CbvPSubst raise PatternFailure {
  match esort_pattern_match(ps, s, psubst.qu) {
    Some(qu) => { ..psubst, qu, }
    None => raise PatternFailure
  }
}

///|
/// [List.lastn n l]
fn[A] cbv_lastn(n : Int32, l : @list.List[A]) -> @list.List[A] {
  let len = l.length()
  guard len >= n else { abort("List.lastn") }
  l.drop(len - n)
}

///|
/// [cbv_match_arg_pattern]
fn cbv_match_arg_pattern(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  ctx : @list.List[@kernel.RelDecl],
  psubst : CbvPSubst,
  p : @kernel.PatternArgument,
  t : CbvValue,
) -> CbvPSubst raise {
  let t2 = cbv_it_mk_lambda_or_letin(info, ctx, t)
  match p {
    EHole(i) => psubst.add_term(i, t2)
    EHoleIgnored => psubst
    ERigid(he) => {
      let (t, stk) = cbv_destack(t, TOP)
      let psubst = cbv_match_rigid_arg_pattern(
        info,
        env,
        ctx,
        psubst,
        he.head,
        t,
      )
      let (psubst, stk) = cbv_apply_rule(
        info,
        env,
        ctx,
        psubst,
        @list.List(he.elims),
        stk,
      )
      match stk {
        TOP => psubst
        APP(_, ..) | CASE(_, ..) | PROJ(_, ..) => raise PatternFailure
      }
    }
  }
}

///|
/// [cbv_match_arg_pattern_lift]
fn cbv_match_arg_pattern_lift(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  ctx : @list.List[@kernel.RelDecl],
  n : Int32,
  psubst : CbvPSubst,
  p : @kernel.PatternArgument,
  t : @kernel.Constr,
) -> CbvPSubst raise {
  let env = @kernel.subs_liftn(n, env)
  cbv_match_arg_pattern(
    info,
    env,
    ctx,
    psubst,
    p,
    cbv_stack_term(info, TOP, env, t),
  )
}

///|
/// [Term.decompose_prod]
fn cbv_decompose_prod(
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  let mut l = @list.List([])
  let mut c = c
  while true {
    match c {
      Prod(na, t, b) => {
        l = l.prepend((na, t))
        c = b
      }
      Cast(t, _, _) => c = t
      _ => break
    }
  }
  (l, c)
}

///|
/// [Term.decompose_prod_n]
fn cbv_decompose_prod_n(
  n : Int32,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) {
  guard n >= 0 else {
    abort("decompose_prod_n: integer parameter must be positive")
  }
  let mut l = @list.List([])
  let mut c = c
  let mut n = n
  while n > 0 {
    match c {
      Prod(na, t, b) => {
        l = l.prepend((na, t))
        c = b
        n = n - 1
      }
      Cast(t, _, _) => c = t
      // cannot happen: callers check the number of products first
      _ => abort("decompose_prod_n: not enough products")
    }
  }
  (l, c)
}

///|
/// Matches the binder types [tys] (outermost first) against [ptys], the
/// [i]-th one in the context [contexts_upto[i]].
fn cbv_match_binder_types(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  ctx2 : @list.List[@kernel.RelDecl],
  ctx : @list.List[@kernel.RelDecl],
  psubst : CbvPSubst,
  ptys : Array[@kernel.PatternArgument],
  tys : Array[(@kernel.BinderAnnot, @kernel.Constr)],
) -> CbvPSubst raise {
  let np = tys.length()
  let contexts_upto = Array::makei(np, i => cbv_lastn(i, ctx2).concat(ctx))
  guard ptys.length() == np else {
    abort("Array.fold_left3_i: Invalid_argument")
  }
  let mut psubst = psubst
  for i in 0..<np {
    psubst = cbv_match_arg_pattern_lift(
      info,
      env,
      contexts_upto[i],
      i,
      psubst,
      ptys[i],
      tys[i].1,
    )
  }
  psubst
}

///|
/// [cbv_match_rigid_arg_pattern]
fn cbv_match_rigid_arg_pattern(
  info : CbvInfos,
  _env : @kernel.Subs[CbvValue],
  ctx : @list.List[@kernel.RelDecl],
  psubst : CbvPSubst,
  p : @kernel.HeadPattern,
  t : CbvValue,
) -> CbvPSubst raise {
  match (p, t) {
    (PHInd(ind, pu), VAL(0, t2)) =>
      match t2 {
        Ind(ind2, u) if ind == ind2 => cbv_match_instance(pu, u, psubst)
        _ => raise PatternFailure
      }
    (PHConstr(constr, pu), CONSTRUCT((constr2, u), Empty)) =>
      if constr == constr2 {
        cbv_match_instance(pu, u, psubst)
      } else {
        raise PatternFailure
      }
    (PHRel(i), VAL(k, t2)) =>
      match t2 {
        Rel(n) if i == k + n => psubst
        _ => raise PatternFailure
      }
    (PHSort(ps), VAL(0, t2)) =>
      match t2 {
        Sort(s) => cbv_match_sort(ps, s, psubst)
        _ => raise PatternFailure
      }
    (PHSymbol(c, pu), SYMBOL({ cst: (c2, u), .. })) =>
      if c == c2 {
        cbv_match_instance(pu, u, psubst)
      } else {
        raise PatternFailure
      }
    (PHInt(i), VAL(0, t2)) =>
      match t2 {
        Int(i2) if i == i2 => psubst
        _ => raise PatternFailure
      }
    (PHFloat(f), VAL(0, t2)) =>
      match t2 {
        Float(f2) if @kernel.float64_equal(f, f2) => psubst
        _ => raise PatternFailure
      }
    (PHString(s), VAL(0, t2)) =>
      match t2 {
        String(s2) if s == s2 => psubst
        _ => raise PatternFailure
      }
    (PHLambda(ptys, pbod), LAMBDA(nlam, ntys, body, env)) => {
      let np = ptys.length()
      if np > nlam {
        raise PatternFailure
      }
      let (ntys, body) = if np == nlam {
        (ntys, body)
      } else {
        // np < nlam
        (ntys.take(np), @kernel.compose_lam(ntys.drop(np).rev(), body))
      }
      let ctx2 = ntys.rev_map(p => @kernel.RelDecl::LocalAssum(p.0, p.1))
      let ctx2 = cbv_apply_env_context(env, ctx2)
      let tys = ntys.to_array()
      let psubst = cbv_match_binder_types(
        info, env, ctx2, ctx, psubst, ptys, tys,
      )
      cbv_match_arg_pattern_lift(
        info,
        env,
        ctx2.concat(ctx),
        np,
        psubst,
        ERigid(pbod),
        body,
      )
    }
    (PHProd(ptys, pbod), PROD(na, ty, body, env)) => {
      let (ntys, _) = cbv_decompose_prod(body)
      let np = ptys.length()
      let nprod = 1 + ntys.length()
      if np > nprod {
        raise PatternFailure
      }
      let (ntys, body) = cbv_decompose_prod_n(np - 1, body)
      let ctx2 = ntys
        .concat(@list.List([(na, ty)]))
        .map(p => @kernel.RelDecl::LocalAssum(p.0, p.1))
      let ctx2 = cbv_apply_env_context(env, ctx2)
      let tys = ntys.rev().prepend((na, ty)).to_array()
      let na = tys.length()
      let psubst = cbv_match_binder_types(
        info, env, ctx2, ctx, psubst, ptys, tys,
      )
      cbv_match_arg_pattern_lift(
        info,
        env,
        ctx2.concat(ctx),
        na,
        psubst,
        pbod,
        body,
      )
    }
    _ => raise PatternFailure
  }
}

///|
/// [cbv_apply_rule]
fn cbv_apply_rule(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  ctx : @list.List[@kernel.RelDecl],
  psubst : CbvPSubst,
  es : @list.List[@kernel.PatternElimination],
  stk : CbvStack,
) -> (CbvPSubst, CbvStack) raise {
  match (es, stk) {
    (Empty, _) => (psubst, stk)
    (More(PEApp(pargs), tail=e), APP(args, s)) => {
      let args = args.to_array()
      let np = pargs.length()
      let na = args.length()
      if np == na {
        let mut psubst = psubst
        for i in 0..<np {
          psubst = cbv_match_arg_pattern(
            info,
            env,
            ctx,
            psubst,
            pargs[i],
            args[i],
          )
        }
        cbv_apply_rule(info, env, ctx, psubst, e, s)
      } else if np < na {
        // more real arguments
        let mut psubst = psubst
        for i in 0..<np {
          psubst = cbv_match_arg_pattern(
            info,
            env,
            ctx,
            psubst,
            pargs[i],
            args[i],
          )
        }
        let remargs = @list.List(args[np:])
        cbv_apply_rule(info, env, ctx, psubst, e, APP(remargs, s))
      } else {
        // more pattern arguments
        let mut psubst = psubst
        for i in 0..<na {
          psubst = cbv_match_arg_pattern(
            info,
            env,
            ctx,
            psubst,
            pargs[i],
            args[i],
          )
        }
        let rempargs = pargs[na:].to_owned()
        cbv_apply_rule(info, env, ctx, psubst, e.prepend(PEApp(rempargs)), s)
      }
    }
    (More(PECase(pind, pret, pbrs), tail=e), CASE(u, pms, p, brs, _, ci, env, s)
    ) => {
      if pind != ci.ind {
        raise PatternFailure
      }
      let (mib, mip) = @kernel.lookup_mind_specif(info.env, ci.ind)
      let ntys_ret = @kernel.expand_arity(mib, mip, ci.ind, u, pms, p.names)
      let ntys_ret = cbv_apply_env_context(env, ntys_ret.decls)
      let ntys_brs = @kernel.expand_branch_contexts(mib, mip, u, pms, brs)
      let psubst = cbv_match_arg_pattern_lift(
        info,
        env,
        ntys_ret.concat(ctx),
        ntys_ret.length(),
        psubst,
        pret,
        p.body,
      )
      guard pbrs.length() == brs.length() else {
        raise @clib.InvalidArgument("Array.fold_left2")
      }
      let mut psubst = psubst
      for i, pat in pbrs {
        let ctx2 = ntys_brs[i].decls
        let n = ctx2.length()
        let bctx = ctx2.concat(ctx)
        psubst = cbv_match_arg_pattern_lift(
          info,
          env,
          cbv_apply_env_context(env, bctx),
          n,
          psubst,
          pat,
          brs[i].body,
        )
      }
      cbv_apply_rule(info, env, ctx, psubst, e, s)
    }
    (More(PEProj(proj), tail=e), PROJ(proj2, _, s)) => {
      if proj != proj2.repr {
        raise PatternFailure
      }
      cbv_apply_rule(info, env, ctx, psubst, e, s)
    }
    _ => raise PatternFailure
  }
}

///|
/// [cbv_apply_rules]
fn cbv_apply_rules(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  u : @kernel.Instance,
  r : Array[@kernel.MachineRewriteRule],
  stk : CbvStack,
) -> (CbvValue, CbvStack) raise {
  for rule in r {
    let (pu, elims) = rule.lhs_pat
    let result = try {
      let psubst = cbv_psubst_make(rule.nvars)
      let psubst = cbv_match_instance(pu, u, psubst)
      let (psubst, stk) = cbv_apply_rule(
        info,
        env,
        @list.List([]),
        psubst,
        @list.List(elims),
        stk,
      )
      let subst = epsubst_unwrap_all(psubst.terms)
      let qsubst = epsubst_unwrap_all(psubst.qu.quals)
      let usubst = epsubst_unwrap_all(psubst.qu.univs)
      // Array.fold_right subs_cons subst env
      let mut s = env
      for i = subst.length() - 1; i >= 0; i = i - 1 {
        s = @kernel.subs_cons(subst[i], s)
      }
      let usubst : @kernel.Instance = { quals: qsubst, univs: usubst, }
      let rhsu = @kernel.subst_instance_constr(usubst, rule.rhs)
      let rhs2 = cbv_stack_term(info, TOP, s, rhsu)
      Some((rhs2, stk))
    } catch {
      PatternFailure => None
      e => raise e
    }
    if result is Some(r) {
      return r
    }
  }
  raise PatternFailure
}

///|
/// [apply_stack]: when we are sure t will never produce a redex with its
/// stack, we normalize (even under binders) the applied terms and we build
/// the final term.
fn cbv_apply_stack(
  info : CbvInfos,
  t : @kernel.Constr,
  stk : CbvStack,
) -> @kernel.Constr raise {
  match stk {
    TOP => t
    APP(args, st) =>
      cbv_apply_stack(
        info,
        @kernel.mk_app(t, cbv_map_of_list(v => cbv_norm_value(info, v), args)),
        st,
      )
    CASE(u, pms, ty, br, iv, ci, env, st) => {
      let ec = @kernel.expand_case(
        info.env,
        ci,
        u,
        pms,
        ty,
        iv,
        @kernel.mk_prop,
        br,
      )
      let r = ec.ret_relevance
      let ty = {
        let (_, mip) = @kernel.lookup_mind_specif(info.env, ci.ind)
        @kernel.decompose_lambda_n_decls(mip.mind_nrealdecls + 1, ec.ret)
      }
      let brs = Array::makei(br.length(), i => {
        @kernel.decompose_lambda_n_decls(ci.cstr_ndecls[i], ec.branches[i])
      })
      let aux : (@kernel.Subs[CbvValue], @kernel.Constr) -> @kernel.Constr raise = if info.strong {
        (e, c) => cbv_norm_term(info, e, c)
      } else {
        (e, c) => cbv_apply_env(e, c)
      }
      let map_ctx = (nc : (@kernel.RelContext, @kernel.Constr)) => {
        let (nas, c) = nc
        // List.fold_right fold nas env
        let mut e = env
        for decl in nas.oldest_first() {
          e = match decl {
            LocalAssum(_) => @kernel.subs_lift(e)
            LocalDef(_, b, _) => {
              let b = cbv_stack_term(info, TOP, e, b)
              // The let-binding persists, so we have to shift
              @kernel.subs_shft(1, @kernel.subs_cons(b, e))
            }
          }
        }
        let nas = nas.oldest_first().map(d => d.annot())
        (nas, aux(e, c))
      }
      let (rnas, rbody) = map_ctx(ty)
      let pms2 = pms.map(c => aux(env, c))
      let iv2 = cbv_map_invert(c => aux(env, c), iv)
      let brs2 = brs.map(b => {
        let (names, body) = map_ctx(b)
        let cb : @kernel.CaseBranch = { names, body, }
        cb
      })
      cbv_apply_stack(
        info,
        Case(
          ci,
          u,
          pms2,
          { names: rnas, body: rbody, relevance: r, },
          iv2,
          t,
          brs2,
        ),
        st,
      )
    }
    PROJ(p, r, st) => cbv_apply_stack(info, Proj(p, r, t), st)
  }
}

///|
/// [cbv_norm_term]: performs the reduction on a constr, and returns a
/// constr.
fn cbv_norm_term(
  info : CbvInfos,
  env : @kernel.Subs[CbvValue],
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  // reduction under binders
  cbv_norm_value(info, cbv_stack_term(info, TOP, env, t))
}

///|
/// [cbv_norm_value]: reduction of a cbv_value to a constr. Not as
/// upstream, which recurses into every argument: the last argument of a
/// constructor is read back by a loop, so that deep values (unary numbers,
/// lists) do not exhaust a small stack (a browser's); the steps are the
/// same, in the same order.
fn cbv_norm_value(info : CbvInfos, v : CbvValue) -> @kernel.Constr raise {
  let spine : Array[(@kernel.Constr, Array[@kernel.Constr])] = []
  let leaf = for v = v {
    match v {
      CONSTRUCT(c, args) if !args.is_empty() => {
        let args = args.to_array()
        let n = args.length()
        let pre = Array::Array(capacity=n)
        for i in 0..<(n - 1) {
          pre.push(cbv_norm_value(info, args[i]))
        }
        spine.push((Construct(c.0, c.1), pre))
        continue args[n - 1]
      }
      _ => break cbv_norm_value_node(info, v)
    }
  }
  let mut r = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (hd, pre) = spine[i]
    pre.push(r)
    r = @kernel.mk_app(hd, pre)
  }
  r
}

///|
/// A step of [cbv_norm_value] (see there).
fn cbv_norm_value_node(info : CbvInfos, v : CbvValue) -> @kernel.Constr raise {
  let aux : (@kernel.Subs[CbvValue], @kernel.Constr) -> @kernel.Constr raise = if info.strong {
    (e, c) => cbv_norm_term(info, e, c)
  } else {
    (e, c) => cbv_apply_env(e, c)
  }
  let norm_args = (args : @list.List[CbvValue]) => {
    cbv_map_of_list(v => cbv_norm_value(info, v), args)
  }
  match v {
    VAL(n, t) => @kernel.lift(n, t)
    STACK(0, v, stk) => cbv_apply_stack(info, cbv_norm_value(info, v), stk)
    STACK(n, v, stk) =>
      @kernel.lift(n, cbv_apply_stack(info, cbv_norm_value(info, v), stk))
    PROD(na, t, u, env) =>
      Prod(
        na,
        cbv_norm_term(info, env, t),
        cbv_norm_term(info, @kernel.subs_lift(env), u),
      )
    LETIN(na, b, t, c, env) =>
      LetIn(
        na,
        cbv_norm_value(info, b),
        aux(env, t),
        aux(@kernel.subs_lift(env), c),
      )
    LAMBDA(n, ctxt, b, env) => {
      let nctxt = ctxt.mapi((i, p) => {
        (p.0, cbv_norm_term(info, @kernel.subs_liftn(i, env), p.1))
      })
      @kernel.compose_lam(nctxt.rev(), aux(@kernel.subs_liftn(n, env), b))
    }
    FIX(fix, env, args) => {
      let d = fix.decl
      let n = d.types.length()
      let decl : @kernel.RecDecl = {
        names: d.names,
        types: d.types.map(c => aux(env, c)),
        bodies: d.bodies.map(c => aux(@kernel.subs_liftn(n, env), c)),
      }
      @kernel.mk_app(Fix({ ..fix, decl, }), norm_args(args))
    }
    COFIX(cofix, env, args) => {
      let d = cofix.decl
      let n = d.types.length()
      let decl : @kernel.RecDecl = {
        names: d.names,
        types: d.types.map(c => cbv_norm_term(info, env, c)),
        bodies: d.bodies.map(c => {
          cbv_norm_term(info, @kernel.subs_liftn(n, env), c)
        }),
      }
      @kernel.mk_app(CoFix({ ..cofix, decl, }), norm_args(args))
    }
    CONSTRUCT(c, args) => @kernel.mk_app(Construct(c.0, c.1), norm_args(args))
    PRIMITIVE(_, c, args) => @kernel.mk_app(Const(c.0, c.1), norm_args(args))
    ARRAY(u, t, ty) => {
      let ty = cbv_norm_value(info, ty)
      let (t, def) = t.to_array()
      let def = cbv_norm_value(info, def)
      Array(u, t.map(v => cbv_norm_value(info, v)), def, ty)
    }
    SYMBOL(s) => cbv_apply_stack(info, Const(s.cst.0, s.cst.1), s.stk)
  }
}

///|
/// [cbv_norm infos c]: entry point for cbv normalization of a constr.
pub fn cbv_norm(
  infos : CbvInfos,
  constr : @kernel.Constr,
) -> @kernel.Constr raise {
  cbv_norm_term(infos, @kernel.subs_id(0), constr)
}

///|
/// [create_cbv_infos reds ~strong env sigma]: constant bodies are
/// normalized at the first expansion.
pub fn create_cbv_infos(
  reds : @kernel.Reds,
  strong~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> CbvInfos {
  { tab: Map([]), reds, env, sigma, strong, }
}
