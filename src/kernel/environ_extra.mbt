// More of kernel/environ.ml: named-context values, section variables of
// globals, global queries and judgments. (The VM / native linking functions
// are not ported: there is no bytecode or native compiler.)

///|
pub fn NamedContextVal::ids(
  self : NamedContextVal,
) -> @sorted_set.SortedSet[String] {
  let mut s = @sorted_set.SortedSet::empty()
  for id, _ in self.env_named_map {
    s = s.insert(id)
  }
  s
}

///|
pub fn NamedContextVal::length(self : NamedContextVal) -> Int32 {
  self.env_named_ctx.length()
}

///|
pub fn NamedContextVal::var_status(
  self : NamedContextVal,
  id : String,
) -> VarStatus {
  if self.env_named_secvars.contains(id) {
    SecVar
  } else {
    ProofVar
  }
}

///|
/// Environ.match_named_context_val: the most recent declaration, with its
/// status, and the rest of the context.
pub fn NamedContextVal::destruct(
  self : NamedContextVal,
) -> (VarStatus, NamedDecl, NamedContextVal)? {
  match self.env_named_ctx {
    Empty => None
    More(decl, tail=ctx) => {
      let id = decl.id()
      let status = self.var_status(id)
      Some(
        (
          status,
          decl,
          {
            env_named_ctx: ctx,
            env_named_map: self.env_named_map.remove(id),
            env_named_secvars: self.env_named_secvars.remove(id),
          },
        ),
      )
    }
  }
}

///|
/// Environ.val_of_named_context: [ctxt] is most recent first.
pub fn val_of_named_context(
  ctxt : @list.List[(VarStatus, NamedDecl)],
) -> NamedContextVal {
  let mut v = empty_named_context_val
  for x in ctxt.to_array().rev() {
    v = v.push(x.0, x.1)
  }
  v
}

///|
/// Environ.map_named_val
pub fn NamedContextVal::map(
  self : NamedContextVal,
  f : (VarStatus, NamedDecl) -> (VarStatus, NamedDecl) raise?,
) -> NamedContextVal raise? {
  // As in OCaml, [f] is applied from the most recent declaration.
  let mapped = []
  let mut changed = false
  for d in self.env_named_ctx {
    let status0 = self.var_status(d.id())
    let (status, d2) = f(status0, d)
    guard! d2.id() == d.id()
    if !physical_equal(d, d2) || status != status0 {
      changed = true
    }
    mapped.push((status, d2))
  }
  if !changed {
    return self
  }
  let mut v = empty_named_context_val
  for x in mapped.rev() {
    v = v.push(x.0, x.1)
  }
  v
}

///|
pub fn NamedContextVal::named_context_with_status(
  self : NamedContextVal,
) -> @list.List[(VarStatus, NamedDecl)] {
  self.env_named_ctx.map(d => (self.var_status(d.id()), d))
}

///|
pub fn eq_named_context_val(c1 : NamedContextVal, c2 : NamedContextVal) -> Bool {
  physical_equal(c1, c2) || c1.env_named_ctx == c2.env_named_ctx
}

///|
pub fn Env::named_context_val(self : Env) -> NamedContextVal {
  self.env_named_context
}

///|
pub fn Env::nb_named(self : Env) -> Int32 {
  self.env_named_context.length()
}

///|
pub fn Env::section_variables(self : Env) -> @sorted_set.SortedSet[String] {
  self.env_named_context.env_named_secvars
}

///|
/// Environ.push_named_context: [ctx] is most recent first.
pub fn Env::push_named_context(
  self : Env,
  ctx : @list.List[(VarStatus, NamedDecl)],
) -> Env {
  let mut env = self
  for x in ctx.to_array().rev() {
    env = env.push_named(x.0, x.1)
  }
  env
}

///|
/// Environ.fold_named_context: from the oldest declaration, with the
/// environment holding the declarations below.
pub fn[A] Env::fold_named_context(
  self : Env,
  f : (Env, VarStatus, NamedDecl, A) -> A raise?,
  init~ : A,
) -> A raise? {
  let mut acc = init
  let mut sign = empty_named_context_val
  for d in self.env_named_context.env_named_ctx.to_array().rev() {
    let status = self.env_named_context.var_status(d.id())
    acc = f(self.reset_with_named_context(sign), status, d, acc)
    sign = sign.push(status, d)
  }
  acc
}

///|
/// Environ.fold_named_context_reverse: from the most recent declaration.
pub fn[A] Env::fold_named_context_reverse(
  self : Env,
  f : (A, NamedDecl) -> A raise?,
  init~ : A,
) -> A raise? {
  self.named_context().fold(init~, f)
}

///|
/// Environ.fold_rel_context: from the oldest declaration, with the
/// environment holding the declarations below.
pub fn[A] Env::fold_rel_context(
  self : Env,
  f : (Env, RelDecl, A) -> A raise?,
  init~ : A,
) -> A raise? {
  let mut acc = init
  let mut env = self.set_rel_context(empty_rel_context)
  for d in self.rel_context().oldest_first() {
    acc = f(env, d, acc)
    env = env.push_rel(d)
  }
  acc
}

///|
pub fn[A] Env::fold_constants(
  self : Env,
  f : (Constant, ConstantBody, A) -> A raise?,
  acc : A,
) -> A raise? {
  let mut acc = acc
  for kn, cb in self.env_constants {
    acc = f(kn, cb, acc)
  }
  acc
}

///|
pub fn[A] Env::fold_inductives(
  self : Env,
  f : (MutInd, MutualInductiveBody, A) -> A raise?,
  acc : A,
) -> A raise? {
  let mut acc = acc
  for kn, mib in self.env_inductives {
    acc = f(kn, mib, acc)
  }
  acc
}

///|
// ---------------- Section variables of globals ----------------

///|
pub fn Env::lookup_constant_variables(
  self : Env,
  c : Constant,
) -> @sorted_set.SortedSet[String] {
  self.constant_hyps.get(c).unwrap_or(@sorted_set.SortedSet::empty())
}

///|
pub fn Env::lookup_inductive_variables(
  self : Env,
  ind : Inductive,
) -> @sorted_set.SortedSet[String] {
  self.inductive_hyps.get(ind.mind).unwrap_or(@sorted_set.SortedSet::empty())
}

///|
/// Environ.vars_of_global
pub fn Env::vars_of_global(
  self : Env,
  gr : GlobRef,
) -> @sorted_set.SortedSet[String] {
  match gr {
    VarRef(id) => @sorted_set.SortedSet::singleton(id)
    ConstRef(kn) => self.lookup_constant_variables(kn)
    IndRef(ind) => self.lookup_inductive_variables(ind)
    ConstructRef(c) => self.lookup_inductive_variables(c.ind)
  }
}

///|
/// Environ.global_vars_set: the section variables a term depends on,
/// directly or through the globals it mentions.
pub fn Env::global_vars_set(
  self : Env,
  c : Constr,
) -> @sorted_set.SortedSet[String] {
  fn filtrec(
    acc : @sorted_set.SortedSet[String],
    c : Constr,
  ) -> @sorted_set.SortedSet[String] {
    match c {
      Var(id) => acc.insert(id)
      Const(kn, _) => self.lookup_constant_variables(kn).union(acc)
      Ind(ind, _) => self.lookup_inductive_variables(ind).union(acc)
      Construct(cs, _) => self.lookup_inductive_variables(cs.ind).union(acc)
      // (not in upstream: deep applications by a loop)
      App(_) => fold_app_spine(c => c, filtrec, acc, c)
      _ => fold_constr(filtrec, acc, c)
    }
  }

  filtrec(@sorted_set.SortedSet::empty(), c)
}

///|
/// Environ.really_needed: closes [needed] under the dependencies of the
/// types and bodies of the section variables.
pub fn Env::really_needed(
  self : Env,
  needed : @sorted_set.SortedSet[String],
) -> @sorted_set.SortedSet[String] {
  // fold_inside: from the most recent declaration
  self
  .named_context()
  .fold(init=needed, (need, decl) => {
    if need.contains(decl.id()) {
      let globc = match decl {
        NLocalAssum(_, _, _) => @sorted_set.SortedSet::empty()
        NLocalDef(_, _, c, _) => self.global_vars_set(c)
      }
      self.global_vars_set(decl.get_type()).union(globc.union(need))
    } else {
      need
    }
  })
}

///|
/// Environ.keep_hyps: the part of the section context needed by [needed].
pub fn Env::keep_hyps(
  self : Env,
  needed : @sorted_set.SortedSet[String],
) -> NamedContext {
  let really_needed = self.really_needed(needed)
  self.named_context().filter(d => really_needed.contains(d.id()))
}

///|
pub suberror HypNotFound

///|
/// Environ.apply_to_hyp: rebuild the context, replacing the declaration of
/// [id] by [f(ctxt below, status, d, declarations above (oldest first))].
pub fn apply_to_hyp(
  ctxt : NamedContextVal,
  id : String,
  f : (NamedContext, VarStatus, NamedDecl, @list.List[NamedDecl]) -> (
    VarStatus,
    NamedDecl,
  ),
) -> NamedContextVal raise HypNotFound {
  fn aux(
    rtail : @list.List[NamedDecl],
    ctxt : NamedContextVal,
  ) -> NamedContextVal raise HypNotFound {
    match ctxt.destruct() {
      Some((status, d, ctxt)) =>
        if d.id() == id {
          let (status, d2) = f(ctxt.env_named_ctx, status, d, rtail)
          ctxt.push(status, d2)
        } else {
          aux(rtail.prepend(d), ctxt).push(status, d)
        }
      None => raise HypNotFound
    }
  }

  aux(@list.List([]), ctxt)
}

///|
/// Environ.remove_hyps: remove the variables [ids] from the context,
/// re-checking (with [check_context]) the declarations above them.
pub fn remove_hyps(
  ids : @sorted_set.SortedSet[String],
  check_context : (VarStatus, NamedDecl) -> (VarStatus, NamedDecl) raise?,
  ctxt : NamedContextVal,
) -> NamedContextVal raise? {
  fn go(
    ids : @sorted_set.SortedSet[String],
    ctxt : NamedContextVal,
  ) -> (NamedContextVal, Bool) raise? {
    if ids.is_empty() {
      return (ctxt, false)
    }
    match ctxt.destruct() {
      None => (empty_named_context_val, false)
      Some((status, d, rctxt)) => {
        let id0 = d.id()
        let removed = ids.contains(id0)
        let ids = if removed { ids.remove(id0) } else { ids }
        let (ans, seen) = go(ids, rctxt)
        if removed {
          (ans, true)
        } else if !seen {
          (ctxt, false)
        } else {
          let (status2, d2) = check_context(status, d)
          (ans.push(status2, d2), true)
        }
      }
    }
  }

  go(ids, ctxt).0
}

///|
// ---------------- Globals ----------------

///|
pub fn Env::constant_context(self : Env, c : Constant) -> AbstractContext {
  constant_polymorphic_context(self.lookup_constant(c))
}

///|
pub fn Env::mind_context(self : Env, mind : MutInd) -> AbstractContext {
  inductive_polymorphic_context(self.lookup_mind(mind))
}

///|
pub fn Env::universes_of_global(self : Env, r : GlobRef) -> AbstractContext {
  match r {
    VarRef(_) => empty_abstract_context
    ConstRef(c) => self.constant_context(c)
    IndRef(ind) => self.mind_context(ind.mind)
    ConstructRef(c) => self.mind_context(c.ind.mind)
  }
}

///|
pub fn Env::is_polymorphic(self : Env, r : GlobRef) -> Bool {
  match r {
    VarRef(_) => false
    ConstRef(c) => self.polymorphic_constant(c)
    IndRef(ind) => self.polymorphic_ind(ind)
    ConstructRef(c) => self.polymorphic_ind(c.ind)
  }
}

///|
pub fn Env::is_template_polymorphic(self : Env, r : GlobRef) -> Bool {
  match r {
    VarRef(_) | ConstRef(_) => false
    IndRef(ind) => self.template_polymorphic_ind(ind)
    ConstructRef(c) => self.template_polymorphic_ind(c.ind)
  }
}

///|
pub fn Env::is_type_in_type(self : Env, r : GlobRef) -> Bool {
  match r {
    VarRef(_) => false
    ConstRef(c) => self.type_in_type_constant(c)
    IndRef(ind) => self.type_in_type_ind(ind)
    ConstructRef(c) => self.type_in_type_ind(c.ind)
  }
}

///|
/// Environ.constant_value_and_type
pub fn Env::constant_value_and_type(
  self : Env,
  kn : Constant,
  u : Instance,
) -> (Constr?, Constr, PConstraints) {
  let cb = self.lookup_constant(kn)
  let cst = constant_polymorphic_context(cb).instantiate(u)
  let b = match cb.const_body {
    Def(b) => Some(subst_instance_constr(u, b))
    OpaqueDef(_) | Undef(_) | Primitive(_) | Symbol(_) => None
  }
  (b, subst_instance_constr(u, cb.const_type), cst)
}

///|
pub fn Env::get_projection(
  self : Env,
  ind : Inductive,
  proj_arg~ : Int32,
) -> (ProjRepr, Relevance) {
  inductive_make_projection(ind, self.lookup_mind(ind.mind), proj_arg~)
}

///|
pub fn Env::get_projections(
  self : Env,
  ind : Inductive,
) -> Array[(ProjRepr, Relevance)]? {
  inductive_make_projections(ind, self.lookup_mind(ind.mind))
}

///|
pub fn Env::polymorphic_pconstant(
  self : Env,
  kn : Constant,
  _u : Instance,
) -> Bool {
  self.polymorphic_constant(kn)
}

///|
pub fn Env::polymorphic_pind(
  self : Env,
  ind : Inductive,
  _u : Instance,
) -> Bool {
  self.polymorphic_ind(ind)
}

///|
// ---------------- Typing flags ----------------

///|
pub fn same_flags(a : TypingFlags, b : TypingFlags) -> Bool {
  a == b
}

///|
pub fn Env::update_typing_flags(self : Env, typing_flags? : TypingFlags) -> Env {
  match typing_flags {
    None => self
    Some(flags) => self.set_typing_flags(flags)
  }
}

///|
// ---------------- Qualities ----------------

///|
pub fn Env::push_qualities(
  self : Env,
  qs : @sorted_set.SortedSet[Quality],
) -> Env raise {
  let mut g = self.env_qualities
  for q in qs {
    guard! !g.mem(q)
    g = g.add_quality(q)
  }
  self.set_qualities(g)
}

///|
pub fn Env::merge_elim_constraints(
  self : Env,
  rigid~ : Bool,
  qcsts : ElimConstraints,
) -> Env raise {
  let mut g = self.env_qualities.merge_constraints(qcsts)
  if rigid {
    for c in qcsts {
      g = g.add_rigid_path(c.left, c.right)
    }
  }
  self.set_qualities(g)
}

///|
// ---------------- Judgments ----------------

///|
pub fn on_judgment(
  f : (Constr) -> Constr raise?,
  j : Judgment,
) -> Judgment raise? {
  { uj_val: f(j.uj_val), uj_type: f(j.uj_type), }
}

///|
pub fn on_judgment_value(
  f : (Constr) -> Constr raise?,
  j : Judgment,
) -> Judgment raise? {
  { ..j, uj_val: f(j.uj_val), }
}

///|
pub fn on_judgment_type(
  f : (Constr) -> Constr raise?,
  j : Judgment,
) -> Judgment raise? {
  { ..j, uj_type: f(j.uj_type), }
}
