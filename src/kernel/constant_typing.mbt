// Port of kernel/constant_typing.ml: the main entry points for
// type-checking basic declarations (definitions, axioms, opaque proofs,
// primitives, symbols, section variables).
//
// Opaque bodies are not delayed through an opaque table: [infer_opaque]
// returns an [OpaqueDef] whose body is not yet known, and [check_delayed]
// checks and returns it.

///|
/// CPrimitives.op_or_type_to_string
pub fn OpOrType::to_string(self : OpOrType) -> String {
  match self {
    OT_op(op) => op.to_string()
    OT_type(t) => t.to_string()
    OT_const(Arraymaxlength) => "arraymaxlength"
    OT_const(Stringmaxlength) => "stringmaxlength"
  }
}

///|
/// CPrimitives.body_of_prim_const
pub fn body_of_prim_const(c : CPrimConst) -> Constr {
  match c {
    Arraymaxlength => Int(parray_max_length)
    Stringmaxlength => Int(pstring_max_length)
  }
}

///|
/// Environ.check_ucontext: the qualities of [ctx] can be added to [env]
/// without creating forbidden elimination paths.
pub fn Env::check_ucontext(self : Env, ctx : UContext) -> Unit raise {
  let mut qgraph = self.qualities()
  for q in ctx.instance.quals.rev() {
    qgraph = qgraph.add_quality(q)
  }
  qgraph = qgraph.merge_constraints(ctx.constraints.elims)
  if !ctx.constraints.elims.is_empty() {
    qgraph.check_rigid_paths()
  }
}

///|
/// Environ.restrict_subgraph: constraints [c'] between the levels not in
/// [levels] implied by [univ_csts + (Set <= levels)], not mentioning
/// [levels].
fn restrict_subgraph(
  levels : @sorted_set.SortedSet[Level],
  univ_csts : UnivConstraints,
) -> UnivConstraints raise {
  // do not forget Set: if we have preexisting univ u and new univ v with
  // v < u, this implies Set < u.
  let mut mentioned = @sorted_set.SortedSet::singleton(Level::set())
  for c in univ_csts {
    mentioned = mentioned.insert(c.left).insert(c.right)
  }
  let mut g = UGraph::initial()
  for v in mentioned {
    if !(v.data is LSet) {
      g = g.add_universe(v, strict=false)
    }
  }
  g = g.merge_constraints(univ_csts)
  g.constraints_for(kept=mentioned.difference(levels))
}

///|
/// Environ.push_subgraph: add the levels and constraints of a private
/// universe context; the constraints must not imply new constraints between
/// the levels already in the graph.
pub fn Env::push_subgraph(self : Env, ctx : ContextSet) -> Env raise {
  let g = self.universes()
  let mut newg = g
  for v in ctx.levels {
    newg = newg.add_universe(v, strict=false)
  }
  newg = newg.merge_constraints(ctx.constraints)
  if !ctx.constraints.is_empty() {
    let restricted = restrict_subgraph(ctx.levels, ctx.constraints)
    if !g.check_constraints(restricted) {
      @lib.anomaly(@lib.str("Local constraints imply new transitive constraints."))
    }
  }
  self.set_universes(newg)
}

///|
/// Checks the section variables for the body. Returns the closure of the
/// union with the variables in the type.
fn check_section_variables(
  env : Env,
  declared_vars : @sorted_set.SortedSet[String],
  body : Constr?,
  typ : Constr,
) -> @sorted_set.SortedSet[String] raise TypeError {
  let env_ids = env.named_context_val().ids()
  // [Id.Set.iter] (kernel/constant_typing.ml:32): in [Id.compare] order
  for id in id_set_elements(declared_vars) {
    if !env_ids.contains(id) {
      raise TypeError(env, UnboundVar(id))
    }
  }
  if env.named_context().is_empty() {
    guard! declared_vars.is_empty()
    return declared_vars
  }
  let type_vars = env.global_vars_set(typ)
  let declared_vars = env.really_needed(declared_vars.union(type_vars))
  match body {
    None => ()
    Some(body) => {
      let ids_def = env.global_vars_set(body)
      let inferred_vars = env.really_needed(type_vars.union(ids_def))
      if !inferred_vars.subset(declared_vars) {
        raise TypeError(
          env,
          UndeclaredUsedVariables(
            declared_vars.to_array(),
            type_vars.to_array(),
            inferred_vars.to_array(),
          ),
        )
      }
    }
  }
  declared_vars
}

///|
fn compute_section_variables(
  env : Env,
  body : Constr?,
  typ : Constr,
) -> @sorted_set.SortedSet[String] {
  if env.named_context().is_empty() {
    // Empty section context: optimization
    @sorted_set.SortedSet::empty()
  } else {
    let ids = match body {
      None => env.global_vars_set(typ)
      Some(c) => env.global_vars_set(c).union(env.global_vars_set(typ))
    }
    env.really_needed(ids)
  }
}

///|
fn used_section_variables(
  env : Env,
  declared_hyps : @sorted_set.SortedSet[String]?,
  body : Constr?,
  typ : Constr,
) -> NamedContext raise TypeError {
  let hyps = match declared_hyps {
    None => compute_section_variables(env, body, typ)
    Some(declared) => check_section_variables(env, declared, body, typ)
  }
  // Order the variables
  env.named_context().filter(d => hyps.contains(d.id()))
}

///|
/// [effect_handler]: turns a body with side effects of type [A] into a
/// plain body, the universes it needs, and the number of trusted
/// side-effect binders at its head.
pub type EffectHandler[A] = (Env, Constr, A) -> (Constr, ContextSet, Int32) raise

///|
fn skip_trusted_seff(sl : Int32, b : HConstr, e : Env) -> (HConstr, Env) {
  let mut sl = sl
  let mut b = b
  let mut e = e
  while sl != 0 {
    match b.kind() {
      KLetIn(n, c, ty, bo) => {
        e = e.push_rel(LocalDef(n, c.self_(), ty.self_()))
        b = bo
      }
      KApp(hd, args) => {
        guard! args.length() == 1
        match hd.kind() {
          KLambda(n, ty, bo) => {
            e = e.push_rel(LocalAssum(n, ty.self_()))
            b = bo
          }
          _ => abort("skip_trusted_seff")
        }
      }
      _ => abort("skip_trusted_seff")
    }
    sl -= 1
  }
  (b, e)
}

///|
/// The typing context of a delayed opaque proof.
pub struct TypingContext {
  env : Env
  tyj : TypeJudgment
  declared : @sorted_set.SortedSet[String]
  univs : Universes
}

///|
fn process_universes(
  env : Env,
  e : UniversesEntry,
) -> (Env, Instance, Universes) raise {
  match e {
    Monomorphic_entry => (env, empty_instance, Monomorphic)
    Polymorphic_entry(auctx) => {
      // [ctx] must contain local universes, such that it has no impact on
      // the rest of the graph (up to transitivity).
      let ctx = auctx.repr()
      env.check_ucontext(ctx)
      let env = env.push_context(ctx, strict=false)
      (env, make_abstract_instance(auctx), Polymorphic(auctx))
    }
  }
}

///|
fn check_primitive_type(
  env : Env,
  op_t : OpOrType,
  u : Instance,
  t : Constr,
) -> Unit raise {
  let inft = type_of_prim_or_type(env, u, op_t)
  if !default_conv(CONV, env, inft, t) {
    raise TypeError(env, IncorrectPrimitive(op_t, inft, t))
  }
}

///|
fn adjust_primitive_univ_entry(
  p : OpOrType,
  auctx : AbstractContext,
  e : UniversesEntry,
) -> UniversesEntry raise @lib.UserError {
  match e {
    Monomorphic_entry => {
      // ensured by ComPrimitive
      guard! auctx.is_empty()
      Monomorphic_entry
    }
    Polymorphic_entry(uctx) => {
      // ensured by ComPrimitive
      guard! !auctx.is_empty()
      // [push_context] will check that the universes aren't repeated in the
      // instance so comparing the sizes works. No polymorphic primitive
      // uses constraints currently.
      if !(auctx.size() == uctx.size() && uctx.constraints.is_empty()) {
        @lib.user_err(
          @lib.str("Incorrect universes for primitive " + p.to_string()),
        )
      }
      Polymorphic_entry(uctx.refine_names(auctx.names))
    }
  }
}

///|
/// UVars.AbstractContext.refine_names: keep the old names where the new
/// ones are anonymous.
pub fn AbstractContext::refine_names(
  self : AbstractContext,
  names2 : BoundNames,
) -> AbstractContext {
  fn merge(old : Array[Name], refined : Array[Name]) -> Array[Name] {
    guard! old.length() == refined.length()
    old.mapi((i, o) => {
      match refined[i] {
        Anonymous => o
        Name(_) as n => n
      }
    })
  }

  {
    ..self,
    names: {
      quals: merge(self.names.quals, names2.quals),
      univs: merge(self.names.univs, names2.univs),
    },
  }
}

///|
fn new_constant_body(
  env : Env,
  hyps~ : NamedContext,
  univ_hyps~ : Instance,
  body~ : ConstantDef,
  typ~ : Constr,
  univs~ : Universes,
  relevance~ : Relevance,
  inline_code~ : Bool,
  def_height~ : Int32?,
) -> ConstantBody {
  {
    const_hyps: hyps,
    const_univ_hyps: univ_hyps,
    const_body: body,
    const_type: typ,
    const_aliasing: None,
    const_universes: univs,
    const_relevance: relevance,
    const_inline_code: inline_code,
    const_typing_flags: env.typing_flags(),
    const_def_height: def_height,
  }
}

///|
/// Constant_typing.infer_primitive
pub fn infer_primitive(env : Env, entry : PrimitiveEntry) -> ConstantBody raise {
  let p = entry.prim_entry_content
  let auctx = p.univs()
  let (univs, typ) = match entry.prim_entry_type {
    None => {
      let u = auctx.repr().instance
      let typ = type_of_prim_or_type(env, u, p)
      let univs = if auctx.is_empty() {
        Monomorphic
      } else {
        Polymorphic(auctx)
      }
      (univs, typ)
    }
    Some((typ, univ_entry)) => {
      let univ_entry = adjust_primitive_univ_entry(p, auctx, univ_entry)
      let (env, u, univs) = process_universes(env, univ_entry)
      let typ = infer_type(env, typ).utj_val
      check_primitive_type(env, p, u, typ)
      (univs, typ)
    }
  }
  let body : ConstantDef = match p {
    OT_op(op) => Primitive(op)
    OT_type(_) => Undef(None)
    OT_const(c) => Def(body_of_prim_const(c))
  }
  // Primitives not allowed in sections (checked in safe_typing)
  guard! env.named_context().is_empty()
  new_constant_body(
    env,
    hyps=@list.List([]),
    univ_hyps=empty_instance,
    body~,
    typ~,
    univs~,
    relevance=Relevant,
    inline_code=false,
    def_height=None,
  )
}

///|
/// Constant_typing.infer_symbol
pub fn infer_symbol(env : Env, entry : SymbolEntry) -> ConstantBody raise {
  let (env, _, univs) = process_universes(env, entry.symb_entry_universes)
  let j = infer(env, entry.symb_entry_type)
  let r = assumption_of_judgment(env, j)
  new_constant_body(
    env,
    hyps=@list.List([]),
    univ_hyps=empty_instance,
    body=Symbol(entry.symb_entry_unfold_fix),
    typ=j.uj_val,
    univs~,
    relevance=r,
    inline_code=false,
    def_height=None,
  )
}

///|
fn make_univ_hyps(us : Instance?) -> Instance {
  match us {
    None => empty_instance
    Some(us) => us
  }
}

///|
/// Constant_typing.infer_parameter
pub fn infer_parameter(
  sec_univs~ : Instance?,
  env : Env,
  entry : ParameterEntry,
) -> ConstantBody raise {
  let (env, _, univs) = process_universes(env, entry.parameter_entry_universes)
  let j = infer(env, entry.parameter_entry_type)
  let r = assumption_of_judgment(env, j)
  let typ = j.uj_val
  let hyps = used_section_variables(
    env,
    entry.parameter_entry_secctx,
    None,
    typ,
  )
  new_constant_body(
    env,
    hyps~,
    univ_hyps=make_univ_hyps(sec_univs),
    body=Undef(entry.parameter_entry_inline_code),
    typ~,
    univs~,
    relevance=r,
    inline_code=false,
    def_height=None,
  )
}

///|
/// Constant_typing.infer_definition: also returns the reified body, to be
/// reused when hash-consing it.
pub fn infer_definition(
  sec_univs~ : Instance?,
  env : Env,
  entry : DefinitionEntry,
) -> (HConstr?, ConstantBody) raise {
  let (env, _, univs) = process_universes(env, entry.definition_entry_universes)
  let body = entry.definition_entry_body
  let hbody = HConstr::of_constr(env, body)
  let j = infer_hconstr(env, hbody)
  let typ = match entry.definition_entry_type {
    None => j.uj_type
    Some(t) => {
      let tj = infer_type(env, t)
      check_cast(env, j, DEFAULTcast, tj)
      tj.utj_val
    }
  }
  let body = j.uj_val
  let def : ConstantDef = Def(body)
  let hyps = used_section_variables(
    env,
    entry.definition_entry_secctx,
    Some(body),
    typ,
  )
  let def_h = env.constant_definitional_height(def)
  let cb = new_constant_body(
    env,
    hyps~,
    univ_hyps=make_univ_hyps(sec_univs),
    body=def,
    typ~,
    univs~,
    relevance=relevance_of_term(env, body),
    inline_code=entry.definition_entry_inline_code,
    def_height=Some(def_h),
  )
  (Some(hbody), cb)
}

///|
/// Constant_typing.infer_opaque: the definition is opaque (Qed), so the
/// typing of its body is delayed (see [check_delayed]).
pub fn infer_opaque(
  sec_univs~ : Instance?,
  env : Env,
  entry : OpaqueEntry[Unit],
) -> (ConstantBody, TypingContext) raise {
  let (env, _, univs) = process_universes(env, entry.opaque_entry_universes)
  let typ = entry.opaque_entry_type
  let typj = infer_type(env, typ)
  let context = { env, tyj: typj, declared: entry.opaque_entry_secctx, univs, }
  let def : ConstantDef = OpaqueDef({
    body: None,
    private_univs: (
      @sorted_set.SortedSet::empty(),
      @sorted_set.SortedSet::empty(),
    ),
    handle: None,
  })
  let typ = typj.utj_val
  let hyps = used_section_variables(
    env,
    Some(entry.opaque_entry_secctx),
    None,
    typ,
  )
  let cb = new_constant_body(
    env,
    hyps~,
    univ_hyps=make_univ_hyps(sec_univs),
    body=def,
    typ~,
    univs~,
    relevance=typj.utj_type.relevance(),
    inline_code=false,
    def_height=None,
  )
  (cb, context)
}

///|
/// Private universes of an opaque proof (Opaqueproof.delayed_universes).
pub(all) enum DelayedUniverses {
  PrivateMonomorphic(ContextSet)
  PrivatePolymorphic(ContextSet)
}

///|
/// Constant_typing.check_delayed: check the delayed body of an opaque
/// definition; returns the reified body, the body and its private
/// universes.
pub fn[A] check_delayed(
  admit~ : Bool,
  handle : EffectHandler[A],
  tyenv : TypingContext,
  body : ProofOutput[A],
) -> (HConstr?, Constr, DelayedUniverses) raise {
  let { env, tyj, declared, univs, } = tyenv
  let ((body, uctx), side_eff) = body
  let (body, uctx2, valid_signatures) = handle(env, body, side_eff)
  let uctx = uctx.union(uctx2)
  let (env, univs) = match univs {
    Monomorphic =>
      (
        env.push_context_set_declared(uctx),
        PrivateMonomorphic(uctx),
      )
    Polymorphic(_) => {
      guard! valid_signatures == 0
      (env.push_subgraph(uctx), PrivatePolymorphic(uctx))
    }
  }
  let hbody = HConstr::of_constr(env, body)
  // Note: non-trivial trusted side-effects only in monomorphic case
  if !admit {
    let (eff_body, eff_env) = skip_trusted_seff(valid_signatures, hbody, env)
    let j = infer_hconstr(eff_env, eff_body)
    guard physical_equal(eff_body.self_(), j.uj_val) else {
      abort("check_delayed")
    }
    let j = { uj_val: hbody.self_(), uj_type: j.uj_type }
    check_cast(eff_env, j, DEFAULTcast, tyj)
  }
  let declared = if env.named_context().is_empty() {
    declared
  } else {
    env.really_needed(declared.union(env.global_vars_set(tyj.utj_val)))
  }
  let declared2 = check_section_variables(
    env,
    declared,
    Some(body),
    tyj.utj_val,
  )
  guard! declared == declared2
  let def = hbody.self_()
  (Some(hbody), def, univs)
}

///|
/// Constant_typing.infer_local_assum: a section variable.
pub fn infer_local_assum(env : Env, t : Constr) -> (Constr, Relevance) raise {
  let j = infer(env, t)
  let r = assumption_of_judgment(env, j)
  (j.uj_val, r)
}

///|
/// Constant_typing.infer_local_def: a section definition.
pub fn infer_local_def(
  env : Env,
  _id : String,
  entry : SectionDefEntry,
) -> (Constr, Relevance, Constr) raise {
  let j = infer(env, entry.secdef_body)
  let typ = match entry.secdef_type {
    None => j.uj_type
    Some(typ) => {
      let tj = infer_type(env, typ)
      check_cast(env, j, DEFAULTcast, tj)
      tj.utj_val
    }
  }
  let c = j.uj_val
  (c, relevance_of_term(env, c), typ)
}

///|
/// Environ.push_context_set as in OCaml: already declared levels are
/// rejected with [AlreadyDeclared] (the lenient [Env::push_context_set] is
/// kept for module typing).
pub fn Env::push_context_set_declared(
  self : Env,
  ctx : ContextSet,
  strict? : Bool = false,
) -> Env raise {
  let mut g = self.universes()
  for v in ctx.levels {
    g = g.add_universe(v, strict~)
  }
  self.set_universes(g.merge_constraints(ctx.constraints))
}
