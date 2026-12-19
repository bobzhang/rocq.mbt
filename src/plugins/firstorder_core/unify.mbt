// Port of plugins/firstorder/unify.ml (+ unify.mli): rigid-only
// Martelli-Montanari unification of closed terms with metavariables, and
// the instances it produces for quantified formulas.
//
// Deviations:
// - [exception UFAIL] is the private suberror [UFail]; errors raised by the
//   reduction functions propagate as in OCaml (the handlers of
//   [unif_atoms] / [more_general] only catch [UFAIL], and [unif_atoms]
//   also [Not_found], which here is the [None] of the final association
//   lookup or a [@clib.NotFound] raised below it).
// - The equation queue ([Queue.t]) is an array with a read index.
// - [Item.t] ([int * constr], abstract) is the struct [Item]; its [compare]
//   is the [Compare] instance, [Item.repr] is [Item::repr].
// - [instance] is [Instance] ([Real of Item.t * int | Phantom of constr]).

///|
/// [exception UFAIL]
priv suberror UFail

///|
fn unify_pop(t : @kernel.Constr) -> @kernel.Constr {
  @kernel.lift(-1, t)
}

///|
/// [subst_meta subst t] (on EConstr terms)
fn unify_subst_meta(
  subst : @list.List[(Int32, @kernel.Constr)],
  t : @kernel.Constr,
) -> @kernel.Constr {
  let subst = subst.map(p => (p.0, @engine.Unsafe::to_constr(p.1))).to_array()
  @engine.of_constr(@engine.subst_meta(subst, @engine.Unsafe::to_constr(t)))
}

///|
/// [Int.List.assoc i l]
fn[A] unify_assoc(i : Int32, l : @list.List[(Int32, A)]) -> A? {
  for p in l {
    if p.0 == i {
      return Some(p.1)
    }
  }
  None
}

///|
/// [unif env evd t1 t2]: [t1] and [t2] must NOT have ANY free deBruijn;
/// sigma is kept normal with respect to itself but is lazily applied to the
/// equation set. Raises [UFAIL].
fn unif(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> @list.List[(Int32, @kernel.Constr)] raise {
  let bige : Array[(@kernel.Constr, @kernel.Constr)] = []
  let mut next = 0
  let sigma : Ref[@list.List[(Int32, @kernel.Constr)]] = Ref(@list.List([]))
  let bind = (i : Int32, t : @kernel.Constr) => {
    sigma.val = sigma.val
      .map(p => (p.0, unify_subst_meta(@list.List([(i, t)]), p.1)))
      .prepend((i, t))
  }
  // forbids non-sigma-normal meta in head position
  fn head_reduce(t : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(evd, t) {
      Meta(i) =>
        match unify_assoc(i, sigma.val) {
          Some(t) => head_reduce(t)
          None => t
        }
      _ => t
    }
  }

  bige.push((t1, t2))
  while next < bige.length() {
    let (t1, t2) = bige[next]
    next = next + 1
    let nt1 = head_reduce(@pretyping.whd_betaiotazeta(env, evd, t1))
    let nt2 = head_reduce(@pretyping.whd_betaiotazeta(env, evd, t2))
    match (@engine.kind(evd, nt1), @engine.kind(evd, nt2)) {
      (Meta(i), Meta(j)) =>
        if i != j {
          if i < j {
            bind(j, nt1)
          } else {
            bind(i, nt2)
          }
        }
      (Meta(i), _) => {
        let t = unify_subst_meta(sigma.val, nt2)
        if @engine.free_rels(evd, t).is_empty() &&
          !@engine.occur_metavariable(evd, i, t) {
          bind(i, t)
        } else {
          raise UFail
        }
      }
      (_, Meta(i)) => {
        let t = unify_subst_meta(sigma.val, nt1)
        if @engine.free_rels(evd, t).is_empty() &&
          !@engine.occur_metavariable(evd, i, t) {
          bind(i, t)
        } else {
          raise UFail
        }
      }
      (Cast(_, _, _), _) => bige.push((@engine.strip_outer_cast(evd, nt1), nt2))
      (_, Cast(_, _, _)) => bige.push((nt1, @engine.strip_outer_cast(evd, nt2)))
      (Prod(_, a, b), Prod(_, c, d)) | (Lambda(_, a, b), Lambda(_, c, d)) => {
        bige.push((a, c))
        bige.push((unify_pop(b), unify_pop(d)))
      }
      (Case(_), Case(_)) => {
        let env = @library.Global::env()
        let ea = @engine.expand_case_e(env, evd, nt1)
        let eb = @engine.expand_case_e(env, evd, nt2)
        bige.push((ea.ret, eb.ret))
        bige.push((ea.scrutinee, eb.scrutinee))
        let va = ea.branches
        let vb = eb.branches
        let l = va.length()
        if l != vb.length() {
          raise UFail
        } else {
          for i in 0..<l {
            bige.push((va[i], vb[i]))
          }
        }
      }
      (App(ha, va), App(hb, vb)) => {
        bige.push((ha, hb))
        let l = va.length()
        if l != vb.length() {
          raise UFail
        } else {
          for i in 0..<l {
            bige.push((va[i], vb[i]))
          }
        }
      }
      _ => if !@engine.eq_constr_nounivs(evd, nt1, nt2) { raise UFail }
    }
  }
  sigma.val
}

///|
fn unify_value(evd : @engine.EvarMap, i : Int32, t : @kernel.Constr) -> Int32 {
  let add = (x : Int32, y : Int32) => {
    if x < 0 {
      y
    } else if y < 0 {
      x
    } else {
      x + y
    }
  }
  fn vaux(term : @kernel.Constr) -> Int32 {
    if @engine.kind(evd, term) is Meta(j) && j == i {
      0
    } else {
      let f = (v : Int32, t : @kernel.Constr) => add(v, vaux(t))
      let vr = @engine.fold_e(evd, f, -1, term)
      if vr < 0 {
        -1
      } else {
        vr + 1
      }
    }
  }

  vaux(t)
}

///|
/// [Unify.Item.t]: number of holes, term.
struct Item {
  nholes : Int32
  term : @kernel.Constr
}

///|
/// [Item.repr i]
pub fn Item::repr(self : Item) -> (Int32, @kernel.Constr) {
  (self.nholes, self.term)
}

///|
/// [Item.compare]
pub impl Compare for Item with fn compare(i1, i2) {
  let c = i1.nholes.compare(i2.nholes)
  if c == 0 {
    @engine.ConstrData::compare(
      @engine.Unsafe::to_constr(i1.term),
      @engine.Unsafe::to_constr(i2.term),
    )
  } else {
    c
  }
}

///|
pub impl Eq for Item with fn equal(i1, i2) {
  Compare::compare(i1, i2) == 0
}

///|
/// [Item.is_ground]
pub fn Item::is_ground(self : Item) -> Bool {
  self.nholes == 0
}

///|
/// [instance]
pub(all) enum Instance {
  /// term * heuristic value
  Real(Item, Int32)
  /// quantification domain
  Phantom(@kernel.Constr)
}

///|
fn unify_mk_rel_inst(evd : @engine.EvarMap, t : @kernel.Constr) -> Item {
  let new_rel = Ref(1)
  let rel_env : Ref[@list.List[(Int32, Int32)]] = Ref(@list.List([]))
  fn renum_rec(d : Int32, t : @kernel.Constr) -> @kernel.Constr {
    match @engine.kind(evd, t) {
      Meta(n) =>
        match unify_assoc(n, rel_env.val) {
          Some(m) => @engine.mk_rel(d + m)
          None => {
            let m = new_rel.val
            new_rel.val = new_rel.val + 1
            rel_env.val = rel_env.val.prepend((n, m))
            @engine.mk_rel(m + d)
          }
        }
      // (not in upstream: deep applications by a loop)
      App(_) as tv =>
        @kernel.map_app_spine_view(tv, c => @engine.kind(evd, c), _ => true, c => {
          renum_rec(d, c)
        })
      _ => @engine.map_with_binders_e(evd, d => d + 1, renum_rec, d, t)
    }
  }

  let nt = renum_rec(0, t)
  { nholes: new_rel.val - 1, term: nt, }
}

///|
/// [unif_atoms ~check state env evd i dom t1 t2]
pub fn unif_atoms(
  check~ : Bool,
  state : FormulaEnv,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  i : Int32,
  dom : @kernel.Constr,
  t1 : Atom,
  t2 : Atom,
) -> Instance? raise {
  try {
    // Fast path: the meta is definitely not in any of these atoms
    if !check && !meta_in_atom(i, t1) && !meta_in_atom(i, t2) {
      raise UFail
    }
    let t1 = repr_atom(state, t1)
    let t2 = repr_atom(state, t2)
    match unify_assoc(i, unif(env, evd, t1, t2)) {
      None => Some(Phantom(dom))
      Some(t) =>
        if @engine.is_meta(evd, t) {
          Some(Phantom(dom))
        } else {
          let v = unify_value(evd, i, t1)
          Some(Real(unify_mk_rel_inst(evd, t), v))
        }
    }
  } catch {
    UFail => None
    @clib.NotFound => Some(Phantom(dom))
    e => raise e
  }
}

///|
/// [renum_metas_from k n t] (requires n = max (free_rels t))
fn unify_renum_metas_from(
  k : Int32,
  n : Int32,
  t : @kernel.Constr,
) -> @kernel.Constr {
  let l = Array::makei(n, i => @engine.mk_meta(k + i))
  @kernel.substl(l, t)
}

///|
/// [more_general env evd (m1, t1) (m2, t2)]
pub fn more_general(
  env : @kernel.Env,
  evd : @engine.EvarMap,
  i1 : Item,
  i2 : Item,
) -> Bool raise {
  let (m1, t1) = i1.repr()
  let (m2, t2) = i2.repr()
  m1 > m2 &&
  ({
    let mt1 = unify_renum_metas_from(0, m1, t1)
    let mt2 = unify_renum_metas_from(m1, m2, t2)
    try {
      let sigma = unif(env, evd, mt1, mt2)
      let p = (nt : (Int32, @kernel.Constr)) => {
        nt.0 < m1 || @engine.is_meta(evd, nt.1)
      }
      sigma.iter().all(p)
    } catch {
      UFail => false
      e => raise e
    }
  })
}
