// Port of kernel/environ.ml (without VM/native linking information).

///|
/// Environ.named_context_val
#derive(Debug)
pub(all) struct NamedContextVal {
  env_named_ctx : @list.List[NamedDecl]
  env_named_map : @sorted_map.SortedMap[String, NamedDecl]
  env_named_secvars : @sorted_set.SortedSet[String]
}

///|
/// Environ.rel_context_val
#derive(Debug)
pub(all) struct RelContextVal {
  env_rel_ctx : RelContext
  env_rel_len : Int32
}

///|
/// Environ.var_status
#derive(Eq, Debug)
pub(all) enum VarStatus {
  SecVar
  ProofVar
}

///|
/// Environ.env
pub(all) struct Env {
  env_constants : @sorted_map.SortedMap[Constant, ConstantBody]
  env_inductives : @sorted_map.SortedMap[MutInd, MutualInductiveBody]
  env_modules : @sorted_map.SortedMap[ModPath, ModuleBody]
  env_modtypes : @sorted_map.SortedMap[ModPath, ModuleTypeBody]
  env_named_context : NamedContextVal
  env_rel_context : RelContextVal
  env_universes : UGraph
  env_qualities : QGraph
  symb_pats : @sorted_map.SortedMap[Constant, Array[MachineRewriteRule]]
  env_typing_flags : TypingFlags
  retroknowledge : Retroknowledge
  rewrite_rules_allowed : Bool
  env_nb_rel : Int32
  irr_constants : @sorted_map.SortedMap[Constant, Relevance]
  irr_inds : @sorted_map.SortedMap[Inductive, Relevance]
  constant_hyps : @sorted_map.SortedMap[Constant, @sorted_set.SortedSet[String]]
  inductive_hyps : @sorted_map.SortedMap[MutInd, @sorted_set.SortedSet[String]]
}

///|
pub let empty_named_context_val : NamedContextVal = {
  env_named_ctx: @list.List([]),
  env_named_map: @sorted_map.SortedMap::empty(),
  env_named_secvars: @sorted_set.SortedSet([]),
}

///|
pub let empty_rel_context_val : RelContextVal = {
  env_rel_ctx: empty_rel_context,
  env_rel_len: 0,
}

///|
pub fn Env::empty() -> Env {
  {
    env_constants: @sorted_map.SortedMap::empty(),
    env_inductives: @sorted_map.SortedMap::empty(),
    env_modules: @sorted_map.SortedMap::empty(),
    env_modtypes: @sorted_map.SortedMap::empty(),
    env_named_context: empty_named_context_val,
    env_rel_context: empty_rel_context_val,
    env_universes: UGraph::initial(),
    env_qualities: QGraph::initial(),
    symb_pats: @sorted_map.SortedMap::empty(),
    env_typing_flags: safe_flags(oracle_empty),
    retroknowledge: retroknowledge_empty,
    rewrite_rules_allowed: false,
    env_nb_rel: 0,
    irr_constants: @sorted_map.SortedMap::empty(),
    irr_inds: @sorted_map.SortedMap::empty(),
    constant_hyps: @sorted_map.SortedMap::empty(),
    inductive_hyps: @sorted_map.SortedMap::empty(),
  }
}

///|
pub(all) suberror RewriteRulesNotAllowed {
  /// true: symbol, false: rule
  RewriteRulesNotAllowed(Bool)
}

///|
// ---------------- Rel context ----------------

///|
pub fn Env::push_rel(self : Env, d : RelDecl) -> Env {
  {
    ..self,
    env_rel_context: {
      env_rel_ctx: self.env_rel_context.env_rel_ctx.push(d),
      env_rel_len: self.env_rel_context.env_rel_len + 1,
    },
    env_nb_rel: self.env_nb_rel + 1,
  }
}

///|
pub fn Env::push_rel_context(self : Env, ctx : RelContext) -> Env {
  let mut env = self
  for d in ctx.oldest_first() {
    env = env.push_rel(d)
  }
  env
}

///|
/// Environ.lookup_rel: [n] is 1-based. [NotFound] if out of range.
pub fn Env::lookup_rel(self : Env, n : Int32) -> RelDecl raise @clib.NotFound {
  match self.lookup_rel_opt(n) {
    Some(d) => d
    None => raise @clib.NotFound
  }
}

///|
pub fn Env::lookup_rel_opt(self : Env, n : Int32) -> RelDecl? {
  if n < 1 {
    None
  } else {
    self.env_rel_context.env_rel_ctx.decls.nth(n - 1)
  }
}

///|
pub fn Env::nb_rel(self : Env) -> Int32 {
  self.env_nb_rel
}

///|
pub fn Env::rel_context(self : Env) -> RelContext {
  self.env_rel_context.env_rel_ctx
}

///|
pub fn Env::evaluable_rel(self : Env, n : Int32) -> Bool raise @clib.NotFound {
  self.lookup_rel(n) is LocalDef(_, _, _)
}

///|
/// Environ.env_of_rel: drop the [n] most recent rel declarations.
pub fn Env::env_of_rel(self : Env, n : Int32) -> Env {
  {
    ..self,
    env_rel_context: {
      env_rel_ctx: { decls: self.env_rel_context.env_rel_ctx.decls.drop(n), },
      env_rel_len: self.env_rel_context.env_rel_len - n,
    },
    env_nb_rel: self.env_nb_rel - n,
  }
}

///|
pub fn Env::pop_rel_context(self : Env, n : Int32) -> Env {
  self.env_of_rel(n)
}

///|
pub fn Env::set_rel_context(self : Env, ctx : RelContext) -> Env {
  let len = ctx.length()
  {
    ..self,
    env_rel_context: { env_rel_ctx: ctx, env_rel_len: len, },
    env_nb_rel: len,
  }
}

///|
/// Environ.push_rec_types
pub fn Env::push_rec_types(self : Env, d : RecDecl) -> Env {
  let mut env = self
  for i, na in d.names {
    env = env.push_rel(LocalAssum(na, lift(i, d.types[i])))
  }
  env
}

///|
// ---------------- Named context ----------------

///|
pub fn NamedContextVal::push(
  self : NamedContextVal,
  status : VarStatus,
  d : NamedDecl,
) -> NamedContextVal {
  let id = d.id()
  {
    env_named_ctx: self.env_named_ctx.prepend(d),
    env_named_map: self.env_named_map.insert(id, d),
    env_named_secvars: match status {
      ProofVar => self.env_named_secvars
      SecVar => self.env_named_secvars.insert(id)
    },
  }
}

///|
pub fn Env::push_named(self : Env, status : VarStatus, d : NamedDecl) -> Env {
  { ..self, env_named_context: self.env_named_context.push(status, d), }
}

///|
pub fn Env::lookup_named(self : Env, id : String) -> NamedDecl? {
  self.env_named_context.env_named_map.get(id)
}

///|
pub fn Env::mem_named(self : Env, id : String) -> Bool {
  self.env_named_context.env_named_map.contains(id)
}

///|
pub fn Env::named_context(self : Env) -> @list.List[NamedDecl] {
  self.env_named_context.env_named_ctx
}

///|
pub fn Env::var_status(self : Env, id : String) -> VarStatus {
  if self.env_named_context.env_named_secvars.contains(id) {
    SecVar
  } else {
    ProofVar
  }
}

///|
pub fn Env::named_type(self : Env, id : String) -> Constr? {
  self.lookup_named(id).map(d => d.get_type())
}

///|
pub fn Env::named_body(self : Env, id : String) -> Constr? {
  match self.lookup_named(id) {
    Some(d) => d.get_value()
    None => None
  }
}

///|
pub fn Env::evaluable_named(self : Env, id : String) -> Bool {
  self.named_body(id) is Some(_)
}

///|
pub fn Env::reset_with_named_context(self : Env, ctxt : NamedContextVal) -> Env {
  {
    ..self,
    env_named_context: ctxt,
    env_rel_context: empty_rel_context_val,
    env_nb_rel: 0,
  }
}

///|
pub fn Env::reset_context(self : Env) -> Env {
  self.reset_with_named_context(empty_named_context_val)
}

///|
pub fn Env::empty_context(self : Env) -> Bool {
  self.env_rel_context.env_rel_len == 0 &&
  self.env_named_context.env_named_ctx.is_empty()
}

///|
// ---------------- Globals ----------------

///|
pub fn Env::lookup_constant_opt(self : Env, kn : Constant) -> ConstantBody? {
  self.env_constants.get(kn)
}

///|
pub fn Env::lookup_constant(self : Env, kn : Constant) -> ConstantBody {
  match self.env_constants.get(kn) {
    Some(cb) => cb
    None =>
      abort("Constant \{kn.to_string()} does not appear in the environment.")
  }
}

///|
pub fn Env::mem_constant(self : Env, kn : Constant) -> Bool {
  self.env_constants.contains(kn)
}

///|
/// Environ.lookup_constant_canonical: the canonical name of the constant
/// whose user name is that of [kn]. OCaml stores it next to the body; it is
/// the [const_aliasing] of the body, or the user name ([add_constant_key]
/// checks that they agree).
pub fn Env::lookup_constant_canonical(self : Env, kn : Constant) -> KerName {
  match self.env_constants.get(kn) {
    Some(cb) => cb.const_aliasing.unwrap_or(kn.user)
    None =>
      abort("Constant \{kn.to_string()} does not appear in the environment.")
  }
}

///|
/// Environ.lookup_mind_canonical
pub fn Env::lookup_mind_canonical(self : Env, kn : MutInd) -> KerName {
  match self.env_inductives.get(kn) {
    Some(mib) => mib.mind_aliasing.unwrap_or(kn.user)
    None =>
      abort("Inductive \{kn.to_string()} does not appear in the environment.")
  }
}

///|
/// Environ.constant_of_kn: the constant whose user name is [kn], with its
/// canonical name. [lax]: raise [NotFound] instead of an anomaly when it is
/// missing.
pub fn Env::constant_of_kn(
  self : Env,
  lax~ : Bool = false,
  kn : KerName,
) -> Constant raise @clib.NotFound {
  let kn0 = KerPair::make1(kn)
  match self.env_constants.get(kn0) {
    Some(cb) => KerPair::make(kn, cb.const_aliasing.unwrap_or(kn))
    None =>
      if lax {
        raise @clib.NotFound
      } else {
        abort("Constant \{kn0.to_string()} does not appear in the environment.")
      }
  }
}

///|
/// Environ.mind_of_kn
pub fn Env::mind_of_kn(
  self : Env,
  lax~ : Bool = false,
  kn : KerName,
) -> MutInd raise @clib.NotFound {
  let kn0 = KerPair::make1(kn)
  match self.env_inductives.get(kn0) {
    Some(mib) => KerPair::make(kn, mib.mind_aliasing.unwrap_or(kn))
    None =>
      if lax {
        raise @clib.NotFound
      } else {
        abort(
          "Inductive \{kn0.to_string()} does not appear in the environment.",
        )
      }
  }
}

///|
pub fn Env::lookup_mind_opt(self : Env, kn : MutInd) -> MutualInductiveBody? {
  self.env_inductives.get(kn)
}

///|
pub fn Env::lookup_mind(self : Env, kn : MutInd) -> MutualInductiveBody {
  match self.env_inductives.get(kn) {
    Some(mib) => mib
    None =>
      abort("Inductive \{kn.to_string()} does not appear in the environment.")
  }
}

///|
pub fn Env::mem_mind(self : Env, kn : MutInd) -> Bool {
  self.env_inductives.contains(kn)
}

///|
pub fn Env::ind_relevance(self : Env, ind : Inductive) -> Relevance {
  self.irr_inds.get(ind).unwrap_or(Relevant)
}

///|
pub fn Env::constant_relevance(self : Env, kn : Constant) -> Relevance {
  self.irr_constants.get(kn).unwrap_or(Relevant)
}

///|
pub fn Env::add_rewrite_rules(
  self : Env,
  l : Array[(Constant, MachineRewriteRule)],
) -> Env raise RewriteRulesNotAllowed {
  if !self.rewrite_rules_allowed {
    raise RewriteRulesNotAllowed(false)
  }
  let mut symb_pats = self.symb_pats
  for p in l {
    let (c, r) = p
    match symb_pats.get(c) {
      None => abort("Trying to add a rule to non-symbol \{c.to_string()}.")
      Some(rs) => symb_pats = symb_pats.insert(c, [r] + rs)
    }
  }
  { ..self, symb_pats, }
}

///|
pub fn Env::lookup_rewrite_rules(
  self : Env,
  c : Constant,
) -> Array[MachineRewriteRule]? {
  self.symb_pats.get(c)
}

///|
fn named_context_vars(hyps : NamedContext) -> @sorted_set.SortedSet[String] {
  hyps.fold(init=@sorted_set.SortedSet([]), (s, d) => s.insert(d.id()))
}

///|
/// Environ.add_constant
pub fn Env::add_constant(
  self : Env,
  kn : Constant,
  cb : ConstantBody,
) -> Env raise RewriteRulesNotAllowed {
  // Environ.add_constant_key: the canonical name of [kn] is the one recorded
  // in [cb], and it is already in the environment when it differs.
  guard kn.canonical == cb.const_aliasing.unwrap_or(kn.user) else {
    abort("Environ.add_constant: canonical name mismatch")
  }
  if !(kn.user == kn.canonical) {
    guard self.lookup_constant_canonical(KerPair::make1(kn.canonical)) ==
      kn.canonical else {
      abort("Environ.add_constant: canonical name not canonical")
    }
  }
  let irr_constants = if cb.const_relevance != Relevant {
    self.irr_constants.insert(kn, cb.const_relevance)
  } else {
    self.irr_constants
  }
  let constant_hyps = if cb.const_hyps.is_empty() {
    self.constant_hyps
  } else {
    self.constant_hyps.insert(kn, named_context_vars(cb.const_hyps))
  }
  let symb_pats = match cb.const_body {
    Symbol(_) => {
      if !self.rewrite_rules_allowed {
        raise RewriteRulesNotAllowed(true)
      }
      self.symb_pats.insert(kn, [])
    }
    _ => self.symb_pats
  }
  {
    ..self,
    env_constants: self.env_constants.insert(kn, cb),
    irr_constants,
    constant_hyps,
    symb_pats,
  }
}

///|
/// Environ.add_mind
pub fn Env::add_mind(self : Env, kn : MutInd, mib : MutualInductiveBody) -> Env {
  // Environ.add_mind_key
  guard kn.canonical == mib.mind_aliasing.unwrap_or(kn.user) else {
    abort("Environ.add_mind: canonical name mismatch")
  }
  if !(kn.user == kn.canonical) {
    guard self.lookup_mind_canonical(KerPair::make1(kn.canonical)) ==
      kn.canonical else {
      abort("Environ.add_mind: canonical name not canonical")
    }
  }
  let mut irr_inds = self.irr_inds
  for i, mip in mib.mind_packets {
    if mip.mind_relevance != Relevant {
      irr_inds = irr_inds.insert({ mind: kn, idx: i, }, mip.mind_relevance)
    }
  }
  let inductive_hyps = if mib.mind_hyps.is_empty() {
    self.inductive_hyps
  } else {
    self.inductive_hyps.insert(kn, named_context_vars(mib.mind_hyps))
  }
  {
    ..self,
    env_inductives: self.env_inductives.insert(kn, mib),
    irr_inds,
    inductive_hyps,
  }
}

///|
/// Declareops.constant_polymorphic_context
pub fn ConstantBody::polymorphic_context(
  self : ConstantBody,
) -> AbstractContext {
  match self.const_universes {
    Monomorphic => empty_abstract_context
    Polymorphic(ctx) => ctx
  }
}

///|
pub fn ConstantBody::is_polymorphic(self : ConstantBody) -> Bool {
  self.const_universes is Polymorphic(_)
}

///|
/// Declareops.inductive_polymorphic_context
pub fn MutualInductiveBody::polymorphic_context(
  self : MutualInductiveBody,
) -> AbstractContext {
  match self.mind_universes {
    Monomorphic => empty_abstract_context
    Polymorphic(ctx) => ctx
  }
}

///|
pub fn MutualInductiveBody::is_polymorphic(self : MutualInductiveBody) -> Bool {
  self.mind_universes is Polymorphic(_)
}

///|
/// Environ.constant_type
pub fn Env::constant_type(
  self : Env,
  kn : Constant,
  u : Instance,
) -> (Constr, PConstraints) {
  let cb = self.lookup_constant(kn)
  let csts = cb.polymorphic_context().instantiate(u)
  (subst_instance_constr(u, cb.const_type), csts)
}

///|
/// Environ.const_evaluation_result
pub(all) enum ConstEvaluationResult {
  NoBody
  IsOpaque
  IsPrimitive(Instance, CPrimitive)
  HasRules(Instance, Bool, Array[MachineRewriteRule])
}

///|
pub(all) suberror NotEvaluableConst {
  NotEvaluableConst(ConstEvaluationResult)
}

///|
pub fn Env::constant_type_in(self : Env, kn : Constant, u : Instance) -> Constr {
  subst_instance_constr(u, self.lookup_constant(kn).const_type)
}

///|
/// Environ.constant_value_in
pub fn Env::constant_value_in(
  self : Env,
  kn : Constant,
  u : Instance,
) -> Constr raise NotEvaluableConst {
  let cb = self.lookup_constant(kn)
  match cb.const_body {
    Def(b) => subst_instance_constr(u, b)
    OpaqueDef(_) => raise NotEvaluableConst(IsOpaque)
    Undef(_) => raise NotEvaluableConst(NoBody)
    Primitive(p) => raise NotEvaluableConst(IsPrimitive(u, p))
    Symbol(b) =>
      match self.symb_pats.get(kn) {
        Some(r) => raise NotEvaluableConst(HasRules(u, b, r))
        None => abort("constant_value_in: symbol without rules")
      }
  }
}

///|
pub fn Env::constant_opt_value_in(
  self : Env,
  kn : Constant,
  u : Instance,
) -> Constr? {
  Some(self.constant_value_in(kn, u)) catch {
    _ => None
  }
}

///|
pub fn Env::evaluable_constant(self : Env, kn : Constant) -> Bool {
  self.lookup_constant(kn).const_body is Def(_)
}

///|
pub fn Env::is_primitive(self : Env, c : Constant) -> Bool {
  self.lookup_constant(c).const_body is Primitive(_)
}

///|
pub fn Env::is_symbol(self : Env, c : Constant) -> Bool {
  self.lookup_constant(c).const_body is Symbol(_)
}

///|
pub fn Env::get_primitive(self : Env, c : Constant) -> CPrimitive? {
  match self.lookup_constant(c).const_body {
    Primitive(p) => Some(p)
    _ => None
  }
}

///|
pub fn Env::is_int63_type(self : Env, c : Constant) -> Bool {
  self.retroknowledge.retro_int63 == Some(c)
}

///|
pub fn Env::is_float64_type(self : Env, c : Constant) -> Bool {
  self.retroknowledge.retro_float64 == Some(c)
}

///|
pub fn Env::is_string_type(self : Env, c : Constant) -> Bool {
  self.retroknowledge.retro_string == Some(c)
}

///|
pub fn Env::is_array_type(self : Env, c : Constant) -> Bool {
  self.retroknowledge.retro_array == Some(c)
}

///|
pub fn Env::is_primitive_type(self : Env, c : Constant) -> Bool {
  self.is_int63_type(c) ||
  self.is_float64_type(c) ||
  self.is_array_type(c) ||
  self.is_string_type(c)
}

///|
pub fn Env::polymorphic_constant(self : Env, c : Constant) -> Bool {
  self.lookup_constant(c).is_polymorphic()
}

///|
pub fn Env::polymorphic_ind(self : Env, ind : Inductive) -> Bool {
  self.lookup_mind(ind.mind).is_polymorphic()
}

///|
pub fn Env::template_polymorphic_ind(self : Env, ind : Inductive) -> Bool {
  self.lookup_mind(ind.mind).mind_template is Some(_)
}

///|
pub fn Env::template_polymorphic_pind(
  self : Env,
  ind : Inductive,
  u : Instance,
) -> Bool {
  if !u.is_empty() {
    false
  } else {
    self.template_polymorphic_ind(ind)
  }
}

///|
pub fn Env::type_in_type_ind(self : Env, ind : Inductive) -> Bool {
  !self.lookup_mind(ind.mind).mind_typing_flags.check_universes
}

///|
pub fn Env::type_in_type_constant(self : Env, c : Constant) -> Bool {
  !self.lookup_constant(c).const_typing_flags.check_universes
}

///|
/// Environ.lookup_projection: relevance and type (under params) of a
/// primitive projection.
pub fn Env::lookup_projection(
  self : Env,
  p : Projection,
) -> (Relevance, Constr) {
  let ind = p.inductive()
  let mib = self.lookup_mind(ind.mind)
  if mib.mind_nparams != p.npars() {
    abort("lookup_projection: Bad number of parameters on projection.")
  }
  match mib.mind_packets[ind.idx].mind_record {
    PrimRecord(relevances~, tys~, ..) => (relevances[p.arg()], tys[p.arg()])
    _ => abort("lookup_projection: not a projection")
  }
}

///|
pub fn Env::projection_repr_label(self : Env, p : ProjRepr) -> String {
  let mib = self.lookup_mind(p.ind.mind)
  match mib.mind_packets[p.ind.idx].mind_record {
    PrimRecord(projections~, ..) => projections[p.arg]
    _ => abort("lookup_projection: not a projection")
  }
}

///|
/// Environ.projection_repr_constant
pub fn Env::projection_repr_constant(self : Env, p : ProjRepr) -> Constant {
  let mind = p.ind.mind
  let label = self.projection_repr_label(p)
  KerPair::make(mind.user, mind.canonical).change_label(label)
}

///|
// ---------------- Typing flags, universes ----------------

///|
pub fn Env::oracle(self : Env) -> Oracle {
  self.env_typing_flags.conv_oracle
}

///|
pub fn Env::set_oracle(self : Env, o : Oracle) -> Env {
  { ..self, env_typing_flags: { ..self.env_typing_flags, conv_oracle: o, }, }
}

///|
pub fn Env::typing_flags(self : Env) -> TypingFlags {
  self.env_typing_flags
}

///|
pub fn Env::is_impredicative_set(self : Env) -> Bool {
  self.env_typing_flags.impredicative_set
}

///|
pub fn Env::is_impredicative_sort(self : Env, s : Sort) -> Bool {
  match s {
    SProp | Prop => true
    Set => self.is_impredicative_set()
    _ => false
  }
}

///|
pub fn Env::type_in_type(self : Env) -> Bool {
  !self.env_typing_flags.check_universes
}

///|
pub fn Env::ignore_elim_constraints(self : Env) -> Bool {
  !self.env_typing_flags.check_eliminations
}

///|
pub fn Env::deactivated_guard(self : Env) -> Bool {
  !self.env_typing_flags.check_guarded
}

///|
pub fn Env::indices_matter(self : Env) -> Bool {
  self.env_typing_flags.indices_matter
}

///|
pub fn Env::universes(self : Env) -> UGraph {
  self.env_universes
}

///|
pub fn Env::qualities(self : Env) -> QGraph {
  self.env_qualities
}

///|
pub fn Env::set_qualities(self : Env, g : QGraph) -> Env {
  { ..self, env_qualities: g, }
}

///|
pub fn Env::set_universes(self : Env, g : UGraph) -> Env {
  let tit = !self.env_typing_flags.check_universes
  let g = if g.type_in_type != tit { g.set_type_in_type(tit) } else { g }
  { ..self, env_universes: g, }
}

///|
pub fn Env::sprop_allowed(self : Env) -> Bool {
  self.env_typing_flags.sprop_allowed
}

///|
pub fn Env::set_typing_flags(self : Env, c : TypingFlags) -> Env {
  if self.env_typing_flags == c {
    return self
  }
  {
    ..self,
    env_typing_flags: c,
    env_universes: self.env_universes.set_type_in_type(!c.check_universes),
    env_qualities: self.env_qualities.set_ignore_constraints(
      !c.check_eliminations,
    ),
  }
}

///|
pub fn Env::set_impredicative_set(self : Env, b : Bool) -> Env {
  self.set_typing_flags({ ..self.env_typing_flags, impredicative_set: b, })
}

///|
pub fn Env::set_type_in_type(self : Env, b : Bool) -> Env {
  self.set_typing_flags({ ..self.env_typing_flags, check_universes: !b, })
}

///|
pub fn Env::set_allow_sprop(self : Env, b : Bool) -> Env {
  self.set_typing_flags({ ..self.env_typing_flags, sprop_allowed: b, })
}

///|
pub fn Env::allow_rewrite_rules(self : Env) -> Env {
  let env = self.set_typing_flags({
    ..self.env_typing_flags,
    enable_VM: false,
    enable_native_compiler: false,
  })
  { ..env, rewrite_rules_allowed: true, }
}

///|
pub fn Env::check_univ_constraints(
  self : Env,
  csts : @sorted_set.SortedSet[UnivConstraint],
) -> Bool {
  csts.iter().all(c => self.env_universes.check_constraint(c))
}

///|
pub fn Env::check_constraints(self : Env, csts : PConstraints) -> Bool {
  self.check_univ_constraints(csts.univs) &&
  self.env_qualities.check_constraints(csts.elims)
}

///|
/// Environ.push_context
pub fn Env::push_context(
  self : Env,
  ctx : UContext,
  strict~ : Bool = false,
) -> Env raise {
  let mut qg = self.env_qualities
  for q in ctx.instance.quals {
    qg = qg.add_quality(q)
  }
  qg = qg.merge_constraints(ctx.constraints.elims)
  let mut ug = self.env_universes
  for l in ctx.instance.univs {
    ug = ug.add_universe(l, strict~)
  }
  ug = ug.merge_constraints(ctx.constraints.univs)
  { ..self, env_qualities: qg, }.set_universes(ug)
}

///|
/// Environ.push_context_set
pub fn Env::push_context_set(
  self : Env,
  levels : @sorted_set.SortedSet[Level],
  csts : @sorted_set.SortedSet[UnivConstraint],
  strict~ : Bool = false,
) -> Env raise {
  let mut ug = self.env_universes
  // Lenient on already declared levels (module typing may reintroduce
  // universes), unlike the current OCaml add_universes_set.
  for l in levels {
    ug = ug.add_universe_strict(l, strict)
  }
  ug = ug.merge_constraints(csts)
  self.set_universes(ug)
}

///|
pub fn Env::set_retroknowledge(self : Env, r : Retroknowledge) -> Env {
  { ..self, retroknowledge: r, }
}

///|
pub fn Env::add_modtype(self : Env, mp : ModPath, mtb : ModuleTypeBody) -> Env {
  { ..self, env_modtypes: self.env_modtypes.insert(mp, mtb), }
}

///|
pub fn Env::shallow_add_module(
  self : Env,
  mp : ModPath,
  mb : ModuleBody,
) -> Env {
  { ..self, env_modules: self.env_modules.insert(mp, mb), }
}

///|
/// [Environ.Internal.shallow_overwrite_module]
pub fn Env::shallow_overwrite_module(
  self : Env,
  mp : ModPath,
  mb : ModuleBody,
) -> Env {
  { ..self, env_modules: self.env_modules.insert(mp, mb), }
}

///|
/// [Environ.Internal.overwrite_structure]: add (or replace) the fields of
/// [sign] living at [mp], constants and inductives under their user names.
pub fn Env::overwrite_structure(
  self : Env,
  mp : ModPath,
  sign : StructureBody,
) -> Env raise RewriteRulesNotAllowed {
  let mut env = self
  for field in sign {
    let (l, elem) = field
    env = match elem {
      SFBconst(cb) =>
        env.add_constant(constant_of_decl(KerName::make(mp, l), cb), cb)
      SFBmind(mib) => env.add_mind(mind_of_decl(KerName::make(mp, l), mib), mib)
      SFBmodule(mb) => env.overwrite_module(MPdot(mp, l), mb)
      SFBmodtype(mtb) => env.add_modtype(MPdot(mp, l), mtb)
      SFBrules(r) => env.add_rewrite_rules(r.rewrules_rules)
    }
  }
  env
}

///|
/// [Environ.Internal.overwrite_module]
pub fn Env::overwrite_module(
  self : Env,
  mp : ModPath,
  mb : ModuleBody,
) -> Env raise RewriteRulesNotAllowed {
  let env = self.shallow_overwrite_module(mp, mb)
  match mod_type(mb) {
    NoFunctor(struc) => env.overwrite_structure(mp, struc)
    MoreFunctor(_, _, _) => env
  }
}

///|
/// [Environ.Internal.overwrite_module_parameter]
pub fn Env::overwrite_module_parameter(
  self : Env,
  mbid : MBId,
  mtb : ModuleTypeBody,
) -> Env raise RewriteRulesNotAllowed {
  self.overwrite_module(mp_bound(mbid), module_body_of_type(mtb))
}

///|
pub fn Env::lookup_module(self : Env, mp : ModPath) -> ModuleBody? {
  self.env_modules.get(mp)
}

///|
pub fn Env::lookup_modtype(self : Env, mp : ModPath) -> ModuleTypeBody? {
  self.env_modtypes.get(mp)
}

///|
// ---------------- Inductive helpers (Environ) ----------------

///|
/// Environ.get_template_instance
pub fn get_template_instance(
  mib : MutualInductiveBody,
  u : Instance,
) -> Instance {
  match mib.mind_template {
    None => u
    Some(templ) => templ.template_defaults
  }
}

///|
/// Environ.instantiate_context: applies [u] and [subst] to [ctx] (most
/// recent first), replacing binder names with [nas] (in regular order).
pub fn instantiate_context(
  u : Instance,
  subst : Array[Constr],
  nas : Array[BinderAnnot],
  ctx : RelContext,
) -> RelContext {
  let decls = ctx.oldest_first()
  if decls.length() != nas.length() {
    abort("instantiate_context: length mismatch")
  }
  let out = []
  for i, d in decls {
    let na = {
      name: nas[i].name,
      relevance: subst_instance_relevance(u, d.relevance()),
    }
    match d {
      LocalAssum(_, ty) =>
        out.push(
          LocalAssum(na, substnl(subst, i, subst_instance_constr(u, ty))),
        )
      LocalDef(_, b, ty) =>
        out.push(
          LocalDef(
            na,
            substnl(subst, i, subst_instance_constr(u, b)),
            substnl(subst, i, subst_instance_constr(u, ty)),
          ),
        )
    }
  }
  RelContext::of_oldest_first(out)
}

///|
/// Takes the [n] most recent declarations of a context.
pub fn RelContext::firstn(self : RelContext, n : Int32) -> RelContext {
  { decls: self.decls.take(n), }
}

///|
pub fn RelContext::skipn(self : RelContext, n : Int32) -> RelContext {
  { decls: self.decls.drop(n), }
}

///|
/// Environ.expand_arity: the context of the return clause of a match.
pub fn expand_arity(
  mib : MutualInductiveBody,
  mip : OneInductiveBody,
  ind : Inductive,
  u : Instance,
  params : Array[Constr],
  nas : Array[BinderAnnot],
) -> RelContext {
  let u = get_template_instance(mib, u)
  let paramdecl = subst_instance_context(u, mib.mind_params_ctxt)
  let params = subst_of_rel_context_instance(paramdecl, params)
  let realdecls = mip.mind_arity_ctxt.firstn(mip.mind_nrealdecls)
  let self_ = {
    let u = if mib.mind_template is Some(_) {
      empty_instance
    } else {
      let (q, l) = u.length()
      Instance::abstract_instance(q, l)
    }
    let args = mip.mind_arity_ctxt.instance(0)
    mk_app(Ind(ind, u), args)
  }
  let na = { name: Anonymous, relevance: mip.mind_relevance, }
  let realdecls = realdecls.push(LocalAssum(na, self_))
  instantiate_context(u, params, nas, realdecls)
}

///|
/// Environ.expand_branch_contexts
pub fn expand_branch_contexts(
  mib : MutualInductiveBody,
  mip : OneInductiveBody,
  u : Instance,
  params : Array[Constr],
  br : Array[CaseBranch],
) -> Array[RelContext] {
  let u = get_template_instance(mib, u)
  let paramdecl = subst_instance_context(u, mib.mind_params_ctxt)
  let paramsubst = subst_of_rel_context_instance(paramdecl, params)
  Array::makei(br.length(), i => {
    let (ctx, _) = mip.mind_nf_lc[i]
    let ctx = ctx.firstn(mip.mind_consnrealdecls[i])
    instantiate_context(u, paramsubst, br[i].names, ctx)
  })
}

///|
/// Environ.unsafe_judgment
#derive(Debug)
pub(all) struct Judgment {
  uj_val : Constr
  uj_type : Constr
}

///|
pub fn make_judge(v : Constr, t : Constr) -> Judgment {
  { uj_val: v, uj_type: t, }
}

///|
/// Environ.unsafe_type_judgment
#derive(Debug)
pub(all) struct TypeJudgment {
  utj_val : Constr
  utj_type : Sort
}
