// Port of tactics/hints.ml (part 1: general functions, hint types, hint
// paths, the bounded discrimination nets and the hint databases
// [Hint_db]). See hints_part2.mbt (search table, hint entries, library
// objects, the [Hint] commands) and hints_part3.mbt (printing, [FullHint],
// [hint_res_pf]).
//
// Deviations:
// * Names. [Hint_db.t] is [HintDb] (its functions are methods / static
//   functions: [HintDb::empty(name?, st, use_dn)], [db.map_none(secvars~)],
//   [db.map_all(env, secvars~, gr)], ...; the database is always the
//   receiver), [Hints.Modes] is [HintModes], [Hints.FullHint] is the type
//   [FullHint] with methods, [Hints.debug] is [HintsDebug]. Private items
//   carry the prefix [hints_] / [Hints].
// * Hint ASTs. OCaml has the internal ['a Internal.hint_ast] (over raw hints
//   in hint entries and over instantiated hints in databases) and the public
//   [hint_ast] (= [hint Internal.hint_ast], converted by [to_user_ast], the
//   identity on constructors). Here both are the one generic type
//   [HintAstGen[A]]; [HintAst] is [HintAstGen[Hint]].
// * [with_metadata] is split into the private [HintsEntryData] (raw hints,
//   [db = ()]) and [FullHint] (instantiated hints, [db : String?]);
//   [instantiate_hint] builds a [FullHint] with [db = None] that [addkv]
//   fills, as OCaml's [{ v with db = ... }].
// * UIDs. [UID.t] (= [KerName.t]) is the private [HintsUid] wrapping a
//   [KerName]; its order is OCaml's [KerName.compare] (label first, with
//   [String.compare]); module paths of equal labels are compared with the
//   derived order (labels embed the module path, so they never tie).
// * Maps. [GlobRef.Map] is [@sorted_map.SortedMap[GlobRef, _]] (derived
//   order), [UID.Map]/[UID.Set] are sorted maps/sets of [HintsUid]. Only the
//   iteration order of [Hint_db.iter]/[fold] over heads depends on it.
// * Canonical names. [QGlobRef.canonize], [QConstant.canonize] and
//   [QProjection.Repr.canonize] are the [canonize] methods and
//   [QGlobRef.equal] is [==] (the canonical equality).
// * Physical equality. [remove] rebuilds the discrimination net of a search
//   entry when one of the removed uids belonged to it (OCaml: when the
//   [Set.remove]s were not physically the identity, which is the same
//   condition).
// * [Not_found]. [Hint_db.find_mode] raises [@library.NotFound] (callers may
//   catch it); [UID.Map.get] on a missing uid (an invariant violation)
//   aborts.
// * [Id.Pred.subset] does not exist in src/kernel: [hints_pred_subset] ports
//   [Predicate.subset].
// * [head_constr] reproduces an upstream quirk: its [try ... with Bound]
//   wraps a partial application, so [Bound] escapes [make_trivial] (a
//   [Hint Immediate] whose type has no global head) instead of the
//   "Head identifier must be ..." user error.

///|
/// [type debug = Debug | Info | Off]
#derive(Eq, Debug)
pub(all) enum HintsDebug {
  Debug
  Info
  Off
}

///|
/// [exception Bound]
pub(all) suberror Bound

///|
/// [head_bound env sigma t]
fn hints_head_bound(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.GlobRef raise Bound {
  match @engine.kind(sigma, t) {
    Prod(_, _, b) => hints_head_bound(env, sigma, b)
    LetIn(_, _, _, b) => hints_head_bound(env, sigma, b)
    App(c, _) => hints_head_bound(env, sigma, c)
    Case(_, _, _, _, _, c, _) => hints_head_bound(env, sigma, c)
    Ind(ind, _) => IndRef(ind)
    Const(c, _) => ConstRef(c)
    Construct(c, _) => ConstructRef(c)
    Var(id) => VarRef(id)
    Proj(p, _, _) => ConstRef(env.projection_repr_constant(p.repr))
    Cast(c, _, _) => hints_head_bound(env, sigma, c)
    Evar(_, _)
    | Rel(_)
    | Meta(_)
    | Sort(_)
    | Fix(_)
    | Lambda(_, _, _)
    | CoFix(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Array(_, _, _, _) => raise Bound
  }
}

///|
/// [head_constr env sigma c]. Upstream writes
/// [let head_constr sigma c = try head_bound sigma c with Bound -> user_err ...]:
/// the [try] only covers the partial application [head_bound env sigma], so
/// [Bound] escapes and the [user_err] is dead code. This reproduces it.
fn hints_head_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.GlobRef raise {
  hints_head_bound(env, sigma, c)
}

///|
/// [decompose_app_bound env sigma t]
pub fn decompose_app_bound(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.GlobRef, Array[@kernel.Constr]) raise Bound {
  let t = @engine.strip_outer_cast(sigma, t)
  let (_, ccl) = @engine.decompose_prod_decls_e(sigma, t)
  let (hd, args) = @engine.decompose_app_e(sigma, ccl)
  match @engine.kind(sigma, hd) {
    Const(c, _) => (ConstRef(c), args)
    Ind(i, _) => (IndRef(i), args)
    Construct(c, _) => (ConstructRef(c), args)
    Var(id) => (VarRef(id), args)
    Proj(p, _, c) => {
      let a = [c]
      a.append(args)
      (ConstRef(env.projection_repr_constant(p.repr)), a)
    }
    _ => raise Bound
  }
}

///|
/// [Predicate.subset] (for [Id.Pred.subset]).
fn[A : Compare] hints_pred_subset(
  p1 : @kernel.Pred[A],
  p2 : @kernel.Pred[A],
) -> Bool {
  match (p1, p2) {
    (Finite(s1), Finite(s2)) => s1.is_subset(s2)
    (Cofinite(s1), Cofinite(s2)) => s2.is_subset(s1)
    (Finite(s1), Cofinite(s2)) => s1.is_disjoint(s2)
    (Cofinite(_), Finite(_)) => false
  }
}

///|
/// [secvars_of_hyps hyps]: the set of section variables that remain in the
/// named context.
pub fn secvars_of_hyps(hyps : @kernel.NamedContextVal) -> @kernel.Pred[String] {
  let secctx = @library.Global::named_context()
  let mut pred : @kernel.Pred[String] = @kernel.Pred::empty()
  let mut all = true
  for decl in secctx {
    let id = decl.id()
    if @engine.is_section_variable_sign(check=false, hyps, id) {
      pred = pred.add(id)
    } else {
      all = false
    }
  }
  // NB: this is not just [forall is_secvar hyps] because we need to know
  // if secvars have been cleaned
  if all {
    @kernel.Pred::full()
  } else {
    pred
  }
}

///|
/// [empty_hint_info]
pub fn[A] empty_hint_info() -> @pretyping.HintInfoGen[A] {
  { hint_priority: None, hint_pattern: None, }
}

// ---------------------------------------------------------------------------
// The type of constructions autotactic hints

///|
/// [hint_ast] / [Internal.hint_ast]
pub(all) enum HintAstGen[A] {
  /// Hint Apply
  Res_pf(A)
  /// Hint EApply
  ERes_pf(A)
  Give_exact(A)
  /// Hint Immediate
  Res_pf_THEN_trivial_fail(A)
  /// Hint Unfold
  Unfold_nth(@pretyping.EvaluableRef)
  /// Hint Extern
  Extern(@pretyping.ConstrPattern?, GlobGenericTactic)
}

///|
/// [hints_path_atom_gen]
#derive(Eq, Debug)
pub(all) enum HintsPathAtomGen[A] {
  /// For forward hints, their names is the list of projections
  PathHints(@list.List[A])
  PathAny
}

///|
/// [hints_path_atom]
pub type HintsPathAtom = HintsPathAtomGen[@kernel.GlobRef]

///|
/// [hints_path_gen]
#derive(Eq, Debug)
pub(all) enum HintsPathGen[A] {
  PathAtom(HintsPathAtomGen[A])
  PathStar(HintsPathGen[A])
  PathSeq(HintsPathGen[A], HintsPathGen[A])
  PathOr(HintsPathGen[A], HintsPathGen[A])
  PathEmpty
  PathEpsilon
}

///|
/// [pre_hints_path]
pub type PreHintsPath = HintsPathGen[@library.Qualid]

///|
/// [hints_path]
pub type HintsPath = HintsPathGen[@kernel.GlobRef]

///|
/// [UID.t]: a kernel name, ordered as OCaml's [KerName.compare].
#derive(Eq, Hash, Debug)
struct HintsUid {
  kn : @kernel.KerName
}

///|
impl Compare for HintsUid with fn compare(u1, u2) {
  let c = @clib.CString::compare(u1.kn.label, u2.kn.label)
  if c != 0 {
    c
  } else {
    let mp1 = u1.kn.modpath
    let mp2 = u2.kn.modpath
    if mp1 < mp2 {
      -1
    } else if mp1 > mp2 {
      1
    } else {
      0
    }
  }
}

///|
/// [UID.fresh_key]'s counter
let hints_uid_counter : Ref[Int32] = @library.Summary::ref_(
  name="HINT-COUNTER",
  0,
)

///|
/// [UID.fresh_key ()]
fn hints_uid_fresh_key() -> HintsUid {
  hints_uid_counter.val = hints_uid_counter.val + 1
  let cur = hints_uid_counter.val
  let lbl = "_" + cur.to_string()
  let kn = @library.Lib::make_kn(lbl)
  let mp = kn.modpath
  // We embed the full path of the kernel name in the label so that the
  // identifier should be unique. This ensures that including two modules
  // together won't confuse the corresponding labels.
  let lbl = mp.to_string() + "#" + cur.to_string()
  { kn: @kernel.KerName::make(mp, lbl), }
}

///|
/// [UID.subst]
fn hints_uid_subst(subst : @kernel.Substitution, u : HintsUid) -> HintsUid {
  { kn: @kernel.subst_kn(subst, u.kn), }
}

///|
/// ['a with_uid]
struct HintsWithUid[A] {
  obj : A
  uid : HintsUid
}

///|
/// [raw_hint]
priv struct HintsRawHint {
  rhint_term : (@kernel.GlobRef, @kernel.Instance)
  rhint_type : @kernel.Constr
  rhint_uctx : @engine.SortContextSet?
  /// Number of goals generated by the intended tactic
  rhint_arty : Int32
}

///|
/// [hint]
pub struct Hint {
  hint_term : (@kernel.GlobRef, @kernel.Instance)
  hint_type : @kernel.Constr
  /// None if monomorphic
  hint_uctx : @engine.SortContextSet?
  hint_clnv : @proofs.Clausenv
  /// Number of goals generated by the intended tactic
  hint_arty : Int32
}

///|
/// [hint_ast] (the public view, [hint Internal.hint_ast])
pub type HintAst = HintAstGen[Hint]

///|
/// [hint_pattern]
enum HintsPattern {
  DefaultPattern
  ConstrPattern(@pretyping.ConstrPattern)
  SyntacticPattern(@pretyping.ConstrPattern)
}

///|
/// [hint_db_name]
pub type HintDbName = String

///|
/// [full_hint] = [(hint hint_ast with_uid, hint_db_name option) with_metadata]
/// ([FullHint.t]).
pub struct FullHint {
  /// A number lower is higher priority
  pri : Int32
  /// A pattern for the concl of the Goal
  priv pat : HintsPattern?
  /// A potential name to refer to the hint
  name : @kernel.GlobRef?
  /// The database from which the hint comes ([None] for a local database)
  db : String?
  /// The set of section variables the hint depends on
  secvars : @kernel.Pred[String]
  /// the tactic to apply when the concl matches pat
  priv code : HintsWithUid[HintAst]
}

///|
/// [(raw_hint hint_ast with_uid, unit) with_metadata]
priv struct HintsEntryData {
  pri : Int32
  pat : HintsPattern?
  name : @kernel.GlobRef?
  secvars : @kernel.Pred[String]
  code : HintsWithUid[HintAstGen[HintsRawHint]]
}

///|
/// [hint_entry]
type HintsEntryT = (@kernel.GlobRef?, HintsEntryData)

///|
/// [resolve_spec]
priv struct HintsResolveSpec {
  resolve_info : @pretyping.HintInfo
  resolve_hnf : Bool
  resolve_ref : @kernel.GlobRef
}

///|
/// [resolve_bundle]
priv struct HintsResolveBundle {
  resolve_spec : HintsResolveSpec
  resolve_entries : @list.List[HintsEntryT]
}

///|
/// [hint_mode]
#derive(Eq, Debug)
pub(all) enum HintMode {
  /// No evars
  ModeInput
  /// evars are allowed but will never be instantiated by hints
  ModeFrozen
  /// No evar at the head
  ModeNoHeadEvar
  /// Anything
  ModeOutput
}

///|
/// [Modes.t]
pub struct HintModes {
  modes : @sorted_map.SortedMap[@kernel.GlobRef, @list.List[Array[HintMode]]]
}

///|
/// [Modes.empty]
pub fn HintModes::empty() -> HintModes {
  { modes: @sorted_map.SortedMap::empty(), }
}

///|
/// [Modes.union]
pub fn HintModes::union(m1 : HintModes, m2 : HintModes) -> HintModes {
  let mut res = m1.modes
  for gr, l2 in m2.modes {
    match res.get(gr) {
      None => res = res.insert(gr, l2)
      Some(l1) => res = res.insert(gr, l1.concat(l2))
    }
  }
  { modes: res, }
}

///|
/// ['a hints_transparency_target]
#derive(Eq, Debug)
pub(all) enum HintsTransparencyTarget[A] {
  HintsVariables
  HintsConstants
  HintsProjections
  HintsReferences(@list.List[A])
}

///|
/// [hint_as_term h]
pub fn hint_as_term(h : Hint) -> (@engine.SortContextSet?, @kernel.Constr) {
  (h.hint_uctx, @engine.mk_ref_e(h.hint_term.0, h.hint_term.1))
}

///|
/// [pri_order_int]
fn hints_pri_order_int(a : (Int32, FullHint), b : (Int32, FullHint)) -> Int32 {
  let d = a.1.pri.compare(b.1.pri)
  if d == 0 {
    b.0.compare(a.0)
  } else {
    d
  }
}

///|
/// [get_default_pattern h]
fn hints_get_default_pattern(
  h : HintAst,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match h {
    Give_exact(h) => (@proofs.clenv_evd(h.hint_clnv), h.hint_type)
    Res_pf(h) | ERes_pf(h) | Res_pf_THEN_trivial_fail(h) =>
      (@proofs.clenv_evd(h.hint_clnv), @proofs.clenv_type(h.hint_clnv))
    Unfold_nth(_) | Extern(_, _) =>
      // These hints cannot contain DefaultPattern
      abort("assert false")
  }
}

// ---------------------------------------------------------------------------
// Small list helpers (CList.merge, List.stable_sort)

///|
/// [List.merge cmp l1 l2]
fn[A] hints_list_merge(
  cmp : (A, A) -> Int32,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> @list.List[A] {
  let res = []
  let mut l1 = l1
  let mut l2 = l2
  while true {
    match (l1, l2) {
      (Empty, l) | (l, Empty) => {
        for x in l {
          res.push(x)
        }
        break
      }
      (More(h1, tail=t1), More(h2, tail=t2)) =>
        if cmp(h1, h2) <= 0 {
          res.push(h1)
          l1 = t1
        } else {
          res.push(h2)
          l2 = t2
        }
    }
  }
  @list.List(res)
}

///|
/// Stable merge sort of an array ([List.stable_sort]).
fn[A] hints_stable_sort_array(
  a : Array[A],
  cmp : (A, A) -> Int32 raise?,
) -> Array[A] raise? {
  let n = a.length()
  if n <= 1 {
    return a.copy()
  }
  let mid = n / 2
  let left = hints_stable_sort_array(a[0:mid].to_owned(), cmp)
  let right = hints_stable_sort_array(a[mid:n].to_owned(), cmp)
  let res = []
  let mut i = 0
  let mut j = 0
  while i < left.length() && j < right.length() {
    if cmp(left[i], right[j]) <= 0 {
      res.push(left[i])
      i += 1
    } else {
      res.push(right[j])
      j += 1
    }
  }
  while i < left.length() {
    res.push(left[i])
    i += 1
  }
  while j < right.length() {
    res.push(right[j])
    j += 1
  }
  res
}

///|
/// [List.stable_sort cmp l]
fn[A] hints_stable_sort(
  cmp : (A, A) -> Int32 raise?,
  l : @list.List[A],
) -> @list.List[A] raise? {
  @list.List(hints_stable_sort_array(l.to_array(), cmp))
}

// ---------------------------------------------------------------------------
// Bounded discrimination nets

///|
/// [stored_data]: the first component is the index of insertion in the
/// table, to keep most recent first semantics.
type HintsStoredData = (Int32, FullHint)

///|
/// [Bounded_net.data]
priv enum HintsBnetData {
  Bnet(@kernel.TransparentState?, BtermdnSyntactic, Btermdn[HintsUid])
  Diff((HintsPattern, FullHint), Ref[HintsBnetData])
  Build(
    @kernel.TransparentState?,
    @sorted_set.SortedSet[HintsUid],
    @sorted_map.SortedMap[HintsUid, HintsStoredData],
  )
}

///|
/// [Bounded_net.t]: the first component is without approximation, the
/// second is with approximation.
priv struct HintsBoundedNet {
  plain : Ref[HintsBnetData]
  approx : Ref[HintsBnetData]
}

///|
/// [Bounded_net.empty st]
fn hints_bnet_empty(st : @kernel.TransparentState?) -> HintsBoundedNet {
  let mk = () => Ref(Bnet(st, btermdn_empty_syntactic, Btermdn::empty()))
  { plain: mk(), approx: mk(), }
}

///|
/// [Bounded_net.add net p v]
fn hints_bnet_add(
  net : HintsBoundedNet,
  p : HintsPattern,
  v : FullHint,
) -> HintsBoundedNet {
  {
    plain: Ref(Diff((p, v), net.plain)),
    approx: Ref(Diff((p, v), net.approx)),
  }
}

///|
/// [Bounded_net.build st uids data]
fn hints_bnet_build(
  st : @kernel.TransparentState?,
  uids : @sorted_set.SortedSet[HintsUid],
  data : @sorted_map.SortedMap[HintsUid, HintsStoredData],
) -> HintsBoundedNet {
  { plain: Ref(Build(st, uids, data)), approx: Ref(Build(st, uids, data)), }
}

///|
/// [Bounded_net.add0 ~approximate env st p v (syn, dn)]
fn hints_bnet_add0(
  approximate : BtermdnCache?,
  env : @kernel.Env,
  st : @kernel.TransparentState?,
  p : HintsPattern,
  v : FullHint,
  acc : (BtermdnSyntactic, Btermdn[HintsUid]),
) -> (BtermdnSyntactic, Btermdn[HintsUid]) raise {
  let (syn, dn) = acc
  let (syn, p) = match p {
    ConstrPattern(p) => (syn, btermdn_pattern(env, st, p))
    SyntacticPattern(p) => btermdn_pattern_syntactic(env, syn, p)
    DefaultPattern => {
      let (sigma, c) = hints_get_default_pattern(v.code.obj)
      (syn, btermdn_constr_pattern(approximate~, env, sigma, st, c))
    }
  }
  (syn, dn.add(p, v.code.uid))
}

///|
/// [Bounded_net.force ~approximate env net]
fn hints_bnet_force(
  approximate : BtermdnCache?,
  env : @kernel.Env,
  net : Ref[HintsBnetData],
) -> (@kernel.TransparentState?, BtermdnSyntactic, Btermdn[HintsUid]) raise {
  match net.val {
    Bnet(st, syn, dn) => (st, syn, dn)
    Diff((p, v), rem) => {
      let (st, syn, dn) = hints_bnet_force(approximate, env, rem)
      let (syn, dn) = hints_bnet_add0(approximate, env, st, p, v, (syn, dn))
      net.val = Bnet(st, syn, dn)
      (st, syn, dn)
    }
    Build(st, uids, data) => {
      let mut acc = (btermdn_empty_syntactic, Btermdn::empty())
      for uid in uids {
        let (_, v) = match data.get(uid) {
          Some(x) => x
          None => abort("Not_found: UID.Map.get")
        }
        acc = hints_bnet_add0(approximate, env, st, v.pat.unwrap(), v, acc)
      }
      let (syn, ans) = acc
      net.val = Bnet(st, syn, ans)
      (st, syn, ans)
    }
  }
}

///|
/// [Bounded_net.lookup ~approximate env sigma net p]
fn hints_bnet_lookup(
  approximate : BtermdnCache?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  net : HintsBoundedNet,
  p : @kernel.Constr,
) -> @list.List[HintsUid] raise {
  let n = match approximate {
    None => net.plain
    Some(_) => net.approx
  }
  let (st, syn, dn) = hints_bnet_force(approximate, env, n)
  let approximate = match approximate {
    None => None
    Some(cache) => Some((cache, syn))
  }
  dn.lookup(approximate~, env, sigma, st, p)
}

///|
/// [StoredData.t]
priv struct HintsStoredSet {
  data : @sorted_set.SortedSet[HintsUid]
}

///|
/// [search_entry]
priv struct HintsSearchEntry {
  sentry_nopat : HintsStoredSet
  sentry_pat : HintsStoredSet
  sentry_bnet : HintsBoundedNet
  sentry_mode : @list.List[Array[HintMode]]
}

///|
/// [empty_se st]
fn hints_empty_se(st : @kernel.TransparentState?) -> HintsSearchEntry {
  {
    sentry_nopat: { data: @sorted_set.SortedSet::empty(), },
    sentry_pat: { data: @sorted_set.SortedSet::empty(), },
    sentry_bnet: hints_bnet_empty(st),
    sentry_mode: @list.List([]),
  }
}

///|
/// [add_tac pat t se]
fn hints_add_tac(
  pat : HintsPattern?,
  t : FullHint,
  se : HintsSearchEntry,
) -> HintsSearchEntry {
  match pat {
    None => {
      let uid = t.code.uid
      if se.sentry_nopat.data.contains(uid) {
        se
      } else {
        { ..se, sentry_nopat: { data: se.sentry_nopat.data.insert(uid), }, }
      }
    }
    Some(pat) => {
      let uid = t.code.uid
      if se.sentry_pat.data.contains(uid) {
        se
      } else {
        {
          ..se,
          sentry_pat: { data: se.sentry_pat.data.insert(uid), },
          sentry_bnet: hints_bnet_add(se.sentry_bnet, pat, t),
        }
      }
    }
  }
}

///|
/// [rebuild_dn st data se]
fn hints_rebuild_dn(
  st : @kernel.TransparentState?,
  data : @sorted_map.SortedMap[HintsUid, HintsStoredData],
  se : HintsSearchEntry,
) -> HintsSearchEntry {
  let dn = hints_bnet_build(st, se.sentry_pat.data, data)
  { ..se, sentry_bnet: dn, }
}

///|
/// [UID.Map.get uid data]
fn hints_data_get(
  data : @sorted_map.SortedMap[HintsUid, HintsStoredData],
  uid : HintsUid,
) -> HintsStoredData {
  match data.get(uid) {
    Some(x) => x
    None => abort("Not_found: UID.Map.get")
  }
}

///|
/// [merge_set data s l]
fn hints_merge_set(
  data : @sorted_map.SortedMap[HintsUid, HintsStoredData],
  s : @sorted_set.SortedSet[HintsUid],
  l : @list.List[HintsStoredData],
) -> @list.List[HintsStoredData] {
  let elt = s.to_array().map(uid => hints_data_get(data, uid))
  let elt = @list.List(hints_stable_sort_array(elt, hints_pri_order_int))
  hints_list_merge(hints_pri_order_int, elt, l)
}

///|
/// [lookup_tacs ~approximate env sigma concl data se]
fn hints_lookup_tacs(
  approximate : BtermdnCache?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  concl : @kernel.Constr,
  data : @sorted_map.SortedMap[HintsUid, HintsStoredData],
  se : HintsSearchEntry,
) -> @list.List[HintsStoredData] raise {
  let l = hints_bnet_lookup(approximate, env, sigma, se.sentry_bnet, concl)
  let l = l.map(uid => hints_data_get(data, uid))
  let sl = hints_stable_sort(hints_pri_order_int, l)
  hints_merge_set(data, se.sentry_nopat.data, sl)
}

///|
/// [merge_context_set_opt sigma ctx]
fn hints_merge_context_set_opt(
  sigma : @engine.EvarMap,
  ctx : @engine.SortContextSet?,
) -> @engine.EvarMap raise {
  match ctx {
    None => sigma
    Some(ctx) =>
      sigma.merge_sort_context_set(src=Internal, @engine.univ_flexible, ctx)
  }
}

///|
/// [instantiate_hint env sigma p]
fn hints_instantiate_hint(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : HintsEntryData,
) -> FullHint raise {
  fn mk_clenv(r : HintsRawHint) -> Hint raise {
    let sigma = hints_merge_context_set_opt(sigma, r.rhint_uctx)
    let cl = @proofs.mk_clenv_from(
      env,
      sigma,
      (@engine.mk_ref_e(r.rhint_term.0, r.rhint_term.1), r.rhint_type),
    )
    let cl = @proofs.clenv_strip_proj_params(cl)
    {
      hint_term: r.rhint_term,
      hint_type: r.rhint_type,
      hint_uctx: r.rhint_uctx,
      hint_clnv: cl,
      hint_arty: r.rhint_arty,
    }
  }

  let code : HintAst = match p.code.obj {
    Res_pf(c) => Res_pf(mk_clenv(c))
    ERes_pf(c) => ERes_pf(mk_clenv(c))
    Res_pf_THEN_trivial_fail(c) => Res_pf_THEN_trivial_fail(mk_clenv(c))
    Give_exact(c) => Give_exact(mk_clenv(c))
    Unfold_nth(e) => Unfold_nth(e)
    Extern(pat, tac) => Extern(pat, tac)
  }
  {
    pri: p.pri,
    pat: p.pat,
    name: p.name,
    db: None,
    secvars: p.secvars,
    code: { obj: code, uid: p.code.uid, },
  }
}

///|
/// [hint_mode_eq]
fn hints_hint_mode_eq(m1 : HintMode, m2 : HintMode) -> Bool {
  m1 == m2
}

///|
/// [hints_path_atom_eq env h1 h2]
fn hints_path_atom_eq(
  _env : @kernel.Env,
  h1 : HintsPathAtom,
  h2 : HintsPathAtom,
) -> Bool {
  match (h1, h2) {
    (PathHints(l1), PathHints(l2)) => l1 == l2
    (PathAny, PathAny) => true
    _ => false
  }
}

///|
/// [hints_path_eq env h1 h2]
fn hints_path_eq(env : @kernel.Env, h1 : HintsPath, h2 : HintsPath) -> Bool {
  match (h1, h2) {
    (PathAtom(h1), PathAtom(h2)) => hints_path_atom_eq(env, h1, h2)
    (PathStar(h1), PathStar(h2)) => hints_path_eq(env, h1, h2)
    (PathSeq(l1, r1), PathSeq(l2, r2)) =>
      hints_path_eq(env, l1, l2) && hints_path_eq(env, r1, r2)
    (PathOr(l1, r1), PathOr(l2, r2)) =>
      hints_path_eq(env, l1, l2) && hints_path_eq(env, r1, r2)
    (PathEmpty, PathEmpty) => true
    (PathEpsilon, PathEpsilon) => true
    _ => false
  }
}

///|
/// The local [aux] of [path_matches].
fn hints_path_matches_aux(
  env : @kernel.Env,
  hp : HintsPath,
  hints : @list.List[HintsPathAtom],
  k : (@list.List[HintsPathAtom]) -> Bool,
) -> Bool {
  match (hp, hints) {
    (PathAtom(_), Empty) => false
    (PathAtom(PathAny), More(_, tail=hints1)) => k(hints1)
    (PathAtom(p), More(h, tail=hints1)) =>
      if hints_path_atom_eq(env, p, h) {
        k(hints1)
      } else {
        false
      }
    (PathStar(hp1), hints) =>
      k(hints) ||
      hints_path_matches_aux(env, hp1, hints, hints1 => {
        hints_path_matches_aux(env, hp, hints1, k)
      })
    (PathSeq(hp1, hp2), hints) =>
      hints_path_matches_aux(env, hp1, hints, hints1 => {
        hints_path_matches_aux(env, hp2, hints1, k)
      })
    (PathOr(hp1, hp2), hints) =>
      hints_path_matches_aux(env, hp1, hints, k) ||
      hints_path_matches_aux(env, hp2, hints, k)
    (PathEmpty, _) => false
    (PathEpsilon, hints) => k(hints)
  }
}

///|
/// [path_matches env hp hints]
fn hints_path_matches(
  env : @kernel.Env,
  hp : HintsPath,
  hints : @list.List[HintsPathAtom],
) -> Bool {
  hints_path_matches_aux(env, hp, hints, _ => true)
}

///|
/// [matches_epsilon]
fn[A] hints_matches_epsilon(p : HintsPathGen[A]) -> Bool {
  match p {
    PathAtom(_) => false
    PathStar(_) => true
    PathSeq(p, p1) => hints_matches_epsilon(p) && hints_matches_epsilon(p1)
    PathOr(p, p1) => hints_matches_epsilon(p) || hints_matches_epsilon(p1)
    PathEmpty => false
    PathEpsilon => true
  }
}

///|
/// [path_matches_epsilon]
pub fn path_matches_epsilon(p : HintsPath) -> Bool {
  hints_matches_epsilon(p)
}

///|
/// [is_empty]
fn[A] hints_path_is_empty(p : HintsPathGen[A]) -> Bool {
  match p {
    PathAtom(_) => false
    PathStar(_) => false
    PathSeq(p, p1) => hints_path_is_empty(p) || hints_path_is_empty(p1)
    PathOr(p, p1) => hints_matches_epsilon(p) && hints_matches_epsilon(p1)
    PathEmpty => true
    PathEpsilon => false
  }
}

///|
/// [path_seq p p']
fn[A] hints_path_seq(
  p : HintsPathGen[A],
  p1 : HintsPathGen[A],
) -> HintsPathGen[A] {
  match (p, p1) {
    (PathEpsilon, p1) => p1
    (p, PathEpsilon) => p
    (p, p1) => PathSeq(p, p1)
  }
}

///|
/// The local [derivate_atoms] of [path_derivate].
fn hints_derivate_atoms(
  env : @kernel.Env,
  hints : @list.List[@kernel.GlobRef],
  hints1 : @list.List[@kernel.GlobRef],
) -> HintsPath {
  match (hints, hints1) {
    (More(gr, tail=grs), More(gr1, tail=grs1)) if gr == gr1 =>
      hints_derivate_atoms(env, grs, grs1)
    (Empty, Empty) => PathEpsilon
    (Empty, _) => PathEmpty
    (grs, Empty) => PathAtom(PathHints(grs))
    (_, _) => PathEmpty
  }
}

///|
/// The unnormalized [path_derivate env hp hint].
fn hints_path_derivate_raw(
  env : @kernel.Env,
  hp : HintsPath,
  hint : HintsPathAtom,
) -> HintsPath {
  match hp {
    PathAtom(PathAny) => PathEpsilon
    PathAtom(PathHints(grs)) =>
      match (grs, hint) {
        (More(_, ..), PathAny) => PathEmpty
        (hints, PathHints(hints1)) => hints_derivate_atoms(env, hints, hints1)
        (_, _) => abort("assert false")
      }
    PathStar(p) =>
      if hints_path_matches(env, p, @list.List([hint])) {
        hp
      } else {
        PathEpsilon
      }
    PathSeq(hp1, hp2) => {
      let hpder = hints_path_derivate_raw(env, hp1, hint)
      if hints_matches_epsilon(hp1) {
        PathOr(
          hints_path_seq(hpder, hp2),
          hints_path_derivate_raw(env, hp2, hint),
        )
      } else if hints_path_is_empty(hpder) {
        PathEmpty
      } else {
        hints_path_seq(hpder, hp2)
      }
    }
    PathOr(hp1, hp2) =>
      PathOr(
        hints_path_derivate_raw(env, hp1, hint),
        hints_path_derivate_raw(env, hp2, hint),
      )
    PathEmpty => PathEmpty
    PathEpsilon => PathEmpty
  }
}

///|
/// [normalize_path env h]
pub fn normalize_path(env : @kernel.Env, h : HintsPath) -> HintsPath {
  match h {
    PathStar(PathEpsilon) => PathEpsilon
    PathOr(p, q) =>
      match normalize_path(env, p) {
        PathEmpty => normalize_path(env, q)
        p1 =>
          match normalize_path(env, q) {
            PathEmpty => p1
            q1 => if hints_path_eq(env, p1, q1) { p1 } else { PathOr(p1, q1) }
          }
      }
    PathSeq(p, q) =>
      match normalize_path(env, p) {
        PathEmpty => PathEmpty
        PathEpsilon => normalize_path(env, q)
        p1 =>
          match normalize_path(env, q) {
            PathEmpty => PathEmpty
            PathEpsilon => p1
            q1 => PathSeq(p1, q1)
          }
      }
    _ => h
  }
}

///|
/// [path_derivate env hp hint]
pub fn path_derivate(
  env : @kernel.Env,
  hp : HintsPath,
  hint : @kernel.GlobRef?,
) -> HintsPath {
  let hint : HintsPathAtom = match hint {
    None => PathAny
    Some(gr) => PathHints(@list.List([gr]))
  }
  normalize_path(env, hints_path_derivate_raw(env, hp, hint))
}

///|
/// [pp_hints_path_atom prg a]
fn[A] hints_pp_hints_path_atom(
  prg : (A) -> @lib.Pp raise?,
  a : HintsPathAtomGen[A],
) -> @lib.Pp raise? {
  match a {
    PathAny => @lib.str("_")
    PathHints(grs) => {
      let docs = grs.map(prg)
      @lib.pr_sequence(x => x, docs)
    }
  }
}

///|
/// [pp_hints_path_gen prg]
pub fn[A] pp_hints_path_gen(
  prg : (A) -> @lib.Pp raise?,
  p : HintsPathGen[A],
) -> @lib.Pp raise? {
  match p {
    PathAtom(pa) => hints_pp_hints_path_atom(prg, pa)
    PathStar(PathAtom(PathAny)) => @lib.str("_*")
    PathStar(p) => @lib.str("(") + pp_hints_path_gen(prg, p) + @lib.str(")*")
    // OCaml evaluates the operands of [++] right to left: [p'] first
    PathSeq(p, p1) => {
      let d2 = pp_hints_path_gen(prg, p1)
      let d1 = pp_hints_path_gen(prg, p)
      d1 + @lib.spc() + d2
    }
    PathOr(p, p1) => {
      let d2 = pp_hints_path_gen(prg, p1)
      let d1 = pp_hints_path_gen(prg, p)
      @lib.str("(") +
      d1 +
      @lib.spc() +
      @lib.str("|") +
      @lib.cut() +
      @lib.spc() +
      d2 +
      @lib.str(")")
    }
    PathEmpty => @lib.str("emp")
    PathEpsilon => @lib.str("eps")
  }
}

///|
/// [pp_hints_path]
fn hints_pp_hints_path(p : HintsPath) -> @lib.Pp raise {
  pp_hints_path_gen(gr => @printing.pr_global(gr), p)
}

///|
/// [glob_hints_path_atom p]
fn hints_glob_hints_path_atom(
  p : HintsPathAtomGen[@library.Qualid],
) -> HintsPathAtom raise {
  match p {
    PathHints(g) => PathHints(g.map(q => @library.Nametab::global(q)))
    PathAny => PathAny
  }
}

///|
/// [glob_hints_path]
pub fn glob_hints_path(p : PreHintsPath) -> HintsPath raise {
  match p {
    PathAtom(pa) => PathAtom(hints_glob_hints_path_atom(pa))
    PathStar(p) => PathStar(glob_hints_path(p))
    // OCaml evaluates constructor arguments right to left: [p'] first
    PathSeq(p, p1) => {
      let b = glob_hints_path(p1)
      let a = glob_hints_path(p)
      PathSeq(a, b)
    }
    PathOr(p, p1) => {
      let b = glob_hints_path(p1)
      let a = glob_hints_path(p)
      PathOr(a, b)
    }
    PathEmpty => PathEmpty
    PathEpsilon => PathEpsilon
  }
}

///|
/// [subst_path_atom subst p]
fn hints_subst_path_atom(
  subst : @kernel.Substitution,
  p : HintsPathAtom,
) -> HintsPathAtom {
  match p {
    PathAny => p
    PathHints(grs) =>
      PathHints(grs.map(gr => @library.subst_global(subst, gr).0))
  }
}

///|
/// [subst_hints_path subst hp]
fn hints_subst_hints_path(
  subst : @kernel.Substitution,
  hp : HintsPath,
) -> HintsPath {
  match hp {
    PathAtom(p) => PathAtom(hints_subst_path_atom(subst, p))
    PathStar(p) => PathStar(hints_subst_hints_path(subst, p))
    PathSeq(p, q) => {
      let p1 = hints_subst_hints_path(subst, p)
      let q1 = hints_subst_hints_path(subst, q)
      PathSeq(p1, q1)
    }
    PathOr(p, q) => {
      let p1 = hints_subst_hints_path(subst, p)
      let q1 = hints_subst_hints_path(subst, q)
      PathOr(p1, q1)
    }
    _ => hp
  }
}

///|
/// [mode_restriction]
pub(all) struct ModeRestriction {
  mode_match : @pretyping.AllowedEvars
  mode_frozen_evars : @sorted_set.SortedSet[Int32]
}

///|
/// ['a with_mode]
pub(all) enum WithMode[A] {
  /// [ModeMatch (None, _)] represents a match in the absence of defined
  /// modes, [ModeMatch (Some _, _)] represents a match corresponding to a
  /// defined mode.
  ModeMatch(@pretyping.AllowedEvars?, A)
  ModeMismatch
}
