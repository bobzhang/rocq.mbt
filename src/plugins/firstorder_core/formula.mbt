// Port of plugins/firstorder/formula.ml (+ formula.mli): the formulas of
// the first-order solver, their patterns and atoms.
//
// Deviations:
// - [Formula.Env] is the type [FormulaEnv] ([Env.t]; [Env.uid] is [Int]):
//   persistent maps ([@sorted_map], since the state is part of the sequent
//   and is backtracked), the map [CM] keyed by kernel terms ordered by
//   [Termops.ConstrData.compare]. The [Lazy.t] of the normal forms is the
//   memo cell [FormulaLazy] (shared, as the OCaml lazy value).
// - The GADT-indexed types [_ side], [_ identifier], [_ pattern] and
//   ['a t] are plain types ([Side], [Identifier], [Pattern], [Formula]);
//   [any_formula] is [Formula] itself (the constructor [AnyFormula] is
//   gone). The relation between a side and its patterns/identifiers is not
//   checked statically; the impossible combinations abort where OCaml's
//   type checker rules them out.
// - The constructors of the private [kind_of_formula] are prefixed by [K]
//   ([KArrow], [KFalse], ...). [('a, 'b) sum] is [Sum[A, B]].
// - [uid] is a [Ref[Unit]] compared physically, as OCaml's [unit ref].
// - [formula_id env gr] does not canonize [gr]: names have no user /
//   canonical pair in this port (PORTING.md, Kernel, Names), so
//   [Environ.QGlobRef.canonize] is the identity.
// - [exception Is_atom] is the private suberror [FormulaIsAtom]; the
//   operators [(=?)] / [(==?)] are [lex_compare] / [lex_compare3].
// - [Int.Set] is [@sorted_set.SortedSet[Int]]; [metavariable] is [Int].

///|
/// [Formula.flags]
pub struct Flags {
  reds : @kernel.Reds
}

///|
/// [Flags { reds }]
pub fn Flags::new(reds : @kernel.Reds) -> Flags {
  { reds, }
}

///|
/// [(=?) f g i1 i2 j1 j2]
pub fn[A, B] lex_compare(
  f : (A, A) -> Int32 raise?,
  g : (B, B) -> Int32 raise?,
  i1 : A,
  i2 : A,
  j1 : B,
  j2 : B,
) -> Int32 raise? {
  let c = f(i1, i2)
  if c == 0 {
    g(j1, j2)
  } else {
    c
  }
}

///|
/// [(==?) fg h i1 i2 j1 j2 k1 k2]
pub fn[A, B, C] lex_compare3(
  fg : (A, A, B, B) -> Int32 raise?,
  h : (C, C) -> Int32 raise?,
  i1 : A,
  i2 : A,
  j1 : B,
  j2 : B,
  k1 : C,
  k2 : C,
) -> Int32 raise? {
  let c = fg(i1, i2, j1, j2)
  if c == 0 {
    h(k1, k2)
  } else {
    c
  }
}

///|
/// [('a, 'b) sum]
pub(all) enum Sum[A, B] {
  Left(A)
  Right(B)
}

///|
/// [counter = bool -> metavariable]
pub type Counter = (Bool) -> Int32

// Env ------------------------------------------------------------------------

///|
/// A kernel term ordered by [Termops.ConstrData.compare] (the key of [CM]).
priv struct ConstrKey(@kernel.Constr)

///|
impl Eq for ConstrKey with fn equal(a, b) {
  @engine.ConstrData::compare(a.0, b.0) == 0
}

///|
impl Compare for ConstrKey with fn compare(a, b) {
  @engine.ConstrData::compare(a.0, b.0)
}

///|
/// [Constr.t Lazy.t]
priv struct FormulaLazy {
  mut value : @kernel.Constr?
  compute : () -> @kernel.Constr
}

///|
fn FormulaLazy::force(self : FormulaLazy) -> @kernel.Constr {
  match self.value {
    Some(c) => c
    None => {
      let c = (self.compute)()
      self.value = Some(c)
      c
    }
  }
}

///|
/// [Formula.Env.t]
pub struct FormulaEnv {
  priv max_uid : Int32
  priv repr : @sorted_map.SortedMap[ConstrKey, Int32]
  priv data : @sorted_map.SortedMap[Int32, FormulaLazy]
}

///|
/// [Env.empty]
pub fn FormulaEnv::empty() -> FormulaEnv {
  {
    max_uid: 0,
    repr: @sorted_map.SortedMap::empty(),
    data: @sorted_map.SortedMap::empty(),
  }
}

///|
/// [Env.add flags env sigma c e]
fn FormulaEnv::add(
  e : FormulaEnv,
  flags : Flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (FormulaEnv, Int32) {
  let raw = @engine.to_constr(abort_on_undefined_evars=false, sigma, c)
  match e.repr.get(ConstrKey(raw)) {
    Some(i) => (e, i)
    None => {
      let i = e.max_uid
      // This is nonsense, but backwards compatibility mandates it
      let nf : FormulaLazy = {
        value: None,
        compute: () => {
          let c = @pretyping.clos_norm_flags(flags.reds, env, sigma, c)
          @engine.to_constr(abort_on_undefined_evars=false, sigma, c)
        },
      }
      let e = {
        max_uid: i + 1,
        repr: e.repr.insert(ConstrKey(raw), i),
        data: e.data.insert(i, nf),
      }
      (e, i)
    }
  }
}

///|
/// [Env.find id e]
fn FormulaEnv::find(e : FormulaEnv, id : Int32) -> @kernel.Constr {
  match e.data.get(id) {
    Some(l) => @engine.of_constr(l.force())
    None => abort("Not_found: Formula.Env.find") // uids come from [add]
  }
}

// Atoms ----------------------------------------------------------------------

///|
/// [Formula.atom]
pub struct Atom {
  priv atom : Int32
  /// set of metas appearing in the associated term
  priv vars : @sorted_set.SortedSet[Int32]
}

///|
/// [repr_atom state a]
pub fn repr_atom(state : FormulaEnv, a : Atom) -> @kernel.Constr {
  state.find(a.atom)
}

///|
/// [compare_atom a1 a2]
pub fn compare_atom(a1 : Atom, a2 : Atom) -> Int32 {
  a1.atom.compare(a2.atom)
}

///|
/// [meta_in_atom mv a]
pub fn meta_in_atom(mv : Int32, a : Atom) -> Bool {
  a.vars.contains(mv)
}

///|
fn meta_succ(m : Int32) -> Int32 {
  m + 1
}

///|
fn formula_nb_prod_after(n : Int32, c : @kernel.Constr) -> Int32 {
  match c {
    Prod(_, _, b) =>
      if n > 0 {
        formula_nb_prod_after(n - 1, b)
      } else {
        1 + formula_nb_prod_after(0, b)
      }
    _ => 0
  }
}

///|
/// [construct_nhyps env ind]
pub fn construct_nhyps(
  env : @kernel.Env,
  ind : (@kernel.Inductive, @kernel.Instance),
) -> Array[Int32] {
  let (ind, u) = ind
  let u = @engine.EInstance::make(u)
  let nparams = @library.Global::lookup_inductive(ind).0.mind_nparams
  let constr_types = @pretyping.arities_of_constructors(env, ind, u)
  let hyp = (c : @kernel.Constr) => {
    formula_nb_prod_after(nparams, @engine.Unsafe::to_constr(c))
  }
  constr_types.map(hyp)
}

///|
/// [ind_hyps env sigma nevar ind largs]: builds the array of arrays of
/// constructor hyps for (ind largs).
pub fn ind_hyps(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  nevar : Int32,
  ind : (@kernel.Inductive, @kernel.Instance),
  largs : @list.List[@kernel.Constr],
) -> Array[@kernel.RelContext] {
  let (ind, u) = ind
  let u = @engine.EInstance::make(u)
  let types = @pretyping.arities_of_constructors(env, ind, u)
  let myhyps = (t : @kernel.Constr) => {
    let nparam_decls = @library.Global::lookup_inductive(ind).0.mind_params_ctxt.length()
    let t1 = @engine.prod_applist_decls(
      sigma,
      nparam_decls,
      t,
      largs.to_array(),
    )
    let t2 = @engine.decompose_prod_n_decls_e(sigma, nevar, t1).1
    @engine.decompose_prod_decls_e(sigma, t2).0
  }
  types.map(myhyps)
}

///|
fn formula_special_whd(
  flags : Flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr {
  @pretyping.clos_whd_flags(flags.reds, env, sigma, t)
}

///|
/// [kind_of_formula]
priv enum KindOfFormula {
  KArrow(@kernel.Constr, @kernel.Constr)
  KFalse((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])
  KAnd((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr], Bool)
  KOr((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr], Bool)
  KExists((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])
  KForall(@kernel.Constr, @kernel.Constr)
  KAtom(@kernel.Constr)
}

///|
fn formula_pop(t : @kernel.Constr) -> @kernel.Constr {
  @kernel.lift(-1, t)
}

///|
fn formula_fresh_atom(
  flags : Flags,
  state : Ref[FormulaEnv],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  metas : @list.List[Int32],
  atm : @kernel.Constr,
) -> Atom {
  let (vars, atm) = if metas.is_empty() {
    (@sorted_set.SortedSet::empty(), atm)
  } else {
    let metas = metas.to_array()
    let nmetas = metas.length()
    let seen : Ref[@sorted_set.SortedSet[Int32]] = Ref(
      @sorted_set.SortedSet::empty(),
    )
    fn substrec(depth : Int32, c : @kernel.Constr) -> @kernel.Constr {
      match c {
        Rel(k) =>
          if k <= depth {
            c
          } else if k - depth <= nmetas {
            let mv = metas[k - depth - 1]
            seen.val = seen.val.insert(mv)
            @kernel.Constr::Meta(mv)
          } else {
            @kernel.Constr::Rel(k - nmetas)
          }
        _ => @kernel.map_with_binders(d => d + 1, substrec, depth, c)
      }
    }

    let ans = @engine.of_constr(substrec(0, @engine.Unsafe::to_constr(atm)))
    (seen.val, ans)
  }
  let (st, uid) = state.val.add(flags, env, sigma, atm)
  state.val = st
  { atom: uid, vars, }
}

///|
fn formula_kind_of_formula(
  flags : Flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  term : @kernel.Constr,
) -> KindOfFormula raise {
  let cciterm = formula_special_whd(flags, env, sigma, term)
  match @tactics.match_with_imp_term(env, sigma, cciterm) {
    Some((a, b)) => KArrow(a, formula_pop(b))
    _ =>
      match @tactics.match_with_forall_term(env, sigma, cciterm) {
        Some((_, a, b)) => KForall(a, b)
        _ =>
          match @tactics.match_with_nodep_ind(env, sigma, cciterm) {
            Some((i, l, n)) => {
              let (ind, u) = @engine.dest_ind(sigma, i)
              let u = @engine.EInstance::kind(sigma, u)
              let (_mib, mip) = @library.Global::lookup_inductive(ind)
              let nconstr = mip.mind_consnames.length()
              if nconstr == 0 {
                KFalse((ind, u), l)
              } else {
                let has_realargs = n > 0
                let is_trivial = mip.mind_consnrealargs.iter().any(n => n == 0)
                if @pretyping.mis_is_recursive(mip) ||
                  (has_realargs && !is_trivial) {
                  KAtom(cciterm)
                } else if nconstr == 1 {
                  KAnd((ind, u), l, is_trivial)
                } else {
                  KOr((ind, u), l, is_trivial)
                }
              }
            }
            _ =>
              match @tactics.match_with_sigma_type(env, sigma, cciterm) {
                Some((i, l)) => {
                  let (ind, u) = @engine.dest_ind(sigma, i)
                  let u = @engine.EInstance::kind(sigma, u)
                  KExists((ind, u), l)
                }
                _ => KAtom(cciterm)
              }
          }
      }
  }
}

///|
/// [Formula.atoms]
pub(all) struct Atoms {
  positive : @list.List[Atom]
  negative : @list.List[Atom]
}

///|
/// [_ side]
pub(all) enum Side {
  /// true if treated as hint
  Hyp(Bool)
  Concl
}

///|
/// [List.fold_left_i f i0 () l] for a function [f i decl] returning unit.
fn[A] formula_iter_i(
  f : (Int32, A) -> Unit raise?,
  i0 : Int32,
  l : @list.List[A],
) -> Unit raise? {
  let mut i = i0
  for x in l {
    f(i, x)
    i = i + 1
  }
}

///|
fn formula_build_atoms(
  flags : Flags,
  state : Ref[FormulaEnv],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  metagen : Counter,
  side : Side,
  cciterm : @kernel.Constr,
) -> (Bool, Atoms) raise {
  let trivial = Ref(false)
  let positive : Ref[@list.List[Atom]] = Ref(@list.List([]))
  let negative : Ref[@list.List[Atom]] = Ref(@list.List([]))
  fn build_rec(
    subst : @list.List[Int32],
    polarity : Bool,
    cciterm : @kernel.Constr,
  ) -> Unit raise {
    match formula_kind_of_formula(flags, env, sigma, cciterm) {
      KFalse(_, _) => if !polarity { trivial.val = true }
      KArrow(a, b) => {
        build_rec(subst, !polarity, a)
        build_rec(subst, polarity, b)
      }
      KAnd(i, l, b) | KOr(i, l, b) => {
        if b {
          let unsigned = formula_fresh_atom(
            flags, state, env, sigma, subst, cciterm,
          )
          if polarity {
            positive.val = positive.val.prepend(unsigned)
          } else {
            negative.val = negative.val.prepend(unsigned)
          }
        }
        let v = ind_hyps(env, sigma, 0, i, l)
        let g = (i : Int32, decl : @kernel.RelDecl) => {
          build_rec(subst, polarity, @kernel.lift(i, decl.get_type()))
        }
        let f = (l : @kernel.RelContext) => {
          formula_iter_i(g, 1 - l.length(), l.decls)
        }
        // we have a constant constructor
        if polarity && v.iter().any(l => l.decls.is_empty()) {
          trivial.val = true
        }
        for l in v {
          f(l)
        }
      }
      KExists(i, l) => {
        let mv = metagen(true)
        let v = ind_hyps(env, sigma, 1, i, l)[0]
        let g = (i : Int32, decl : @kernel.RelDecl) => {
          build_rec(
            subst.prepend(mv),
            polarity,
            @kernel.lift(i, decl.get_type()),
          )
        }
        formula_iter_i(g, 2 - l.length(), v.decls)
      }
      KForall(_, b) => {
        let mv = metagen(true)
        build_rec(subst.prepend(mv), polarity, b)
      }
      KAtom(t) => {
        let unsigned = formula_fresh_atom(flags, state, env, sigma, subst, t)
        // discarding wildcard atoms
        if !(@engine.is_rel(sigma, t) &&
          @engine.dest_rel(sigma, t) <= subst.length()) {
          if polarity {
            positive.val = positive.val.prepend(unsigned)
          } else {
            negative.val = negative.val.prepend(unsigned)
          }
        }
      }
    }
  }

  match side {
    Concl => build_rec(@list.List([]), true, cciterm)
    Hyp(false) => build_rec(@list.List([]), false, cciterm)
    Hyp(true) => {
      let (rels, head) = @engine.decompose_prod_e(sigma, cciterm)
      // [List.rev_map (fun _ -> metagen true) rels]
      let mut subst = @list.List([])
      for _ in rels {
        subst = subst.prepend(metagen(true))
      }
      build_rec(subst, false, head)
      trivial.val = false // special for hints
    }
  }
  (trivial.val, { positive: positive.val, negative: negative.val, })
}

///|
/// [right_pattern]
pub(all) enum RightPattern {
  Rarrow
  Rand
  Ror
  Rfalse
  Rforall
  Rexists(Int32, @kernel.Constr, Bool)
}

///|
/// [left_arrow_pattern]
pub(all) enum LeftArrowPattern {
  LLatom
  LLfalse((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])
  LLand((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])
  LLor((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])
  LLforall(@kernel.Constr)
  LLexists((@kernel.Inductive, @kernel.Instance), @list.List[@kernel.Constr])
  LLarrow(@kernel.Constr, @kernel.Constr, @kernel.Constr)
}

///|
/// [left_pattern]
pub(all) enum LeftPattern {
  Lfalse
  Land((@kernel.Inductive, @kernel.Instance))
  Lor((@kernel.Inductive, @kernel.Instance))
  Lforall(Int32, @kernel.Constr, Bool)
  Lexists((@kernel.Inductive, @kernel.Instance))
  LA(LeftArrowPattern)
}

///|
/// [_ identifier] ([private] upstream: built by [goal_id] / [formula_id])
pub enum Identifier {
  GoalId
  FormulaId(@kernel.GlobRef)
}

///|
/// [goal_id]
pub fn goal_id() -> Identifier {
  GoalId
}

///|
/// [formula_id env gr]
pub fn formula_id(_env : @kernel.Env, gr : @kernel.GlobRef) -> Identifier {
  FormulaId(gr)
}

///|
/// [_ pattern]
pub(all) enum Pattern {
  LeftPattern(LeftPattern)
  RightPattern(RightPattern)
}

///|
/// [uid]
pub struct Uid {
  priv cell : Ref[Unit]
}

///|
/// [eq_uid r1 r2]
pub fn eq_uid(r1 : Uid, r2 : Uid) -> Bool {
  physical_equal(r1.cell, r2.cell)
}

///|
/// ['a t] (and [any_formula])
pub struct Formula {
  id : Identifier
  uid : Uid
  pat : Pattern
  atoms : Atoms
}

///|
/// [exception Is_atom of EConstr.t]
priv suberror FormulaIsAtom {
  FormulaIsAtom(@kernel.Constr)
}

///|
fn formula_pattern(
  flags : Flags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  side : Side,
  typ : @kernel.Constr,
  m : Int32,
  trivial : Bool,
) -> Pattern raise {
  match side {
    Concl => {
      let pat = match formula_kind_of_formula(flags, env, sigma, typ) {
        KFalse(_, _) => Rfalse
        KAtom(a) => raise FormulaIsAtom(a)
        KAnd(_, _, _) => Rand
        KOr(_, _, _) => Ror
        KExists(i, l) => {
          let decls = ind_hyps(env, sigma, 0, i, l)[0].decls
          let d = match decls.last() {
            Some(d) => d.get_type()
            None => raise Failure("List.last")
          }
          Rexists(m, d, trivial)
        }
        KForall(_, _) => Rforall
        KArrow(_, _) => Rarrow
      }
      RightPattern(pat)
    }
    Hyp(_) => {
      let pat = match formula_kind_of_formula(flags, env, sigma, typ) {
        KFalse(_, _) => Lfalse
        KAtom(a) => raise FormulaIsAtom(a)
        KAnd(i, _, b) => if b { raise FormulaIsAtom(typ) } else { Land(i) }
        KOr(i, _, b) => if b { raise FormulaIsAtom(typ) } else { Lor(i) }
        KExists(ind, _) => Lexists(ind)
        KForall(d, _) => Lforall(m, d, trivial)
        KArrow(a, b) =>
          LA(
            match formula_kind_of_formula(flags, env, sigma, a) {
              KFalse(i, l) => LLfalse(i, l)
              KAtom(_) => LLatom
              KAnd(i, l, _) => LLand(i, l)
              KOr(i, l, _) => LLor(i, l)
              KArrow(a, c) => LLarrow(a, c, b)
              KExists(i, l) => LLexists(i, l)
              KForall(_, _) => LLforall(a)
            },
          )
      }
      LeftPattern(pat)
    }
  }
}

///|
/// [build_formula ~flags state env sigma side nam typ metagen]
pub fn build_formula(
  flags~ : Flags,
  state : FormulaEnv,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  side : Side,
  nam : Identifier,
  typ : @kernel.Constr,
  metagen : Counter,
) -> (FormulaEnv, Sum[Formula, Atom]) raise {
  let state0 = state
  try {
    let state = Ref(state)
    let m = meta_succ(metagen(false))
    let (trivial, atoms) = formula_build_atoms(
      flags, state, env, sigma, metagen, side, typ,
    )
    let pattern = formula_pattern(flags, env, sigma, side, typ, m, trivial)
    let uid = { cell: Ref(()), }
    (state.val, Left({ id: nam, uid, pat: pattern, atoms, }))
  } catch {
    FormulaIsAtom(a) => {
      let state = Ref(state0)
      let a = formula_fresh_atom(flags, state, env, sigma, @list.List([]), a)
      (state.val, Right(a)) // already in nf
    }
    e => raise e
  }
}
